/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.ProcrustesPerturbation
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic

import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Symmetric Davis--Kahan Subspace Perturbation

Top-`r` eigenvector bases (`Matrix.IsTopEigenvectorBasis`) for real Hermitian matrices, canonical
choice `Matrix.topEigenvectorBasis`, equivalence with top-`r` left singular bases of `M` on the
left Gram matrix `M * Mᵀ`, and the sharp symmetric Davis--Kahan `sin Θ` subspace perturbation
theorem inside `namespace Matrix`.

## Main declarations

* `Matrix.IsTopEigenvectorBasis`, `Matrix.isTopEigenvectorBasis_def`,
  `Matrix.exists_isTopEigenvectorBasis`, `Matrix.topEigenvectorBasis`,
  `Matrix.topEigenvectorBasis_def`, `Matrix.isTopEigenvectorBasis_topEigenvectorBasis`,
  `Matrix.sq_singularValue_eq_eigenvalues₀_mul_transpose`,
  `Matrix.sq_singularValue_eq_eigenvalues₀_mul_transpose_self`,
  `Matrix.isTopEigenvectorBasis_mul_transpose_iff_isTopLeftSingularBasis`: top-`r` eigenvector
  bases of real Hermitian matrices and their exact equivalence with top-`r` left singular bases of
  `M` on the Gram matrix `M * Mᵀ`.
* `Matrix.sinThetaDist_eq_zero_of_isOrthonormalCols_card_eq`,
  `Matrix.symmetric_davis_kahan_proj`, `Matrix.symmetric_davis_kahan`,
  `Matrix.symmetric_davis_kahan_symm`, `Matrix.symmetric_davis_kahan_weyl`: full-rank vanishing
  and sharp symmetric Davis--Kahan `sin Θ` subspace perturbation inequalities.
* `Matrix.isTopEigenvectorBasis_diag_fin_two_witness`,
  `Matrix.not_isTopEigenvectorBasis_diag_fin_two_witness`,
  `Matrix.symmetric_davis_kahan_sharp_fin_two_witness`: finite-dimensional non-vacuity and
  exact sharpness witnesses.
-/

public section

open scoped InnerProductSpace Matrix

namespace Matrix

/-! ### Private Euclidean Helpers -/

section PrivateHelpers

private lemma mul_toEuclideanLin_apply {l m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (A : Matrix l m ℝ) (B : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i; exact (congrFun (Matrix.mulVec_mulVec x.ofLp A B) i).symm

private lemma inner_toEuclideanLin_right {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ)
    (x : EuclideanSpace ℝ n) (y : EuclideanSpace ℝ m) :
    ⟪A.toEuclideanLin x, y⟫_ℝ = ⟪x, Aᵀ.toEuclideanLin y⟫_ℝ := by
  have hconj : Aᵀ = Aᴴ := by ext i j; simp [Matrix.conjTranspose_apply]
  rw [hconj, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

private lemma inner_toEuclideanLin_left {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ)
    (x : EuclideanSpace ℝ m) (y : EuclideanSpace ℝ n) :
    ⟪x, A.toEuclideanLin y⟫_ℝ = ⟪Aᵀ.toEuclideanLin x, y⟫_ℝ := by
  rw [real_inner_comm, inner_toEuclideanLin_right, real_inner_comm]

private lemma toEuclideanLin_coord {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) (i : m) :
    (A.toEuclideanLin x).ofLp i = (A *ᵥ x.ofLp) i := rfl

private lemma one_toEuclideanLin_apply {m : Type*} [Fintype m] [DecidableEq m]
    (x : EuclideanSpace ℝ m) :
    (1 : Matrix m m ℝ).toEuclideanLin x = x := by
  ext i; simp

private lemma spectralNorm_col_fin_two (c : Matrix (Fin 2) (Fin 1) ℝ) :
    spectralNorm c = Real.sqrt (c 0 0 ^ 2 + c 1 0 ^ 2) := by
  have hnn : 0 ≤ Real.sqrt (c 0 0 ^ 2 + c 1 0 ^ 2) := Real.sqrt_nonneg _
  refine le_antisymm ?_ ?_
  · refine (spectralNorm_le_iff hnn).mpr fun x ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hnn (norm_nonneg _))).mp ?_
    rw [mul_pow, Real.sq_sqrt (by positivity), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_one]
    simp only [toEuclideanLin_coord, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
      Real.norm_eq_abs, sq_abs]
    ring_nf; rfl
  · let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    have hle := norm_toEuclideanLin_le_spectralNorm c e₀
    rw [he₀, mul_one] at hle
    refine le_trans ?_ hle
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [e₀, toEuclideanLin_coord, Matrix.mulVec, dotProduct, Real.norm_eq_abs]

open scoped Matrix.Norms.L2Operator in
private lemma spectralNorm_diagonal_const {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (c : ℝ) : spectralNorm (Matrix.diagonal fun _ : n ↦ c) = |c| := by
  rw [spectralNorm_eq_l2OpNorm, l2_opNorm_diagonal, Pi.norm_def]
  have hconst : ((Finset.univ : Finset n).sup fun _ : n ↦ ‖c‖₊) = ‖c‖₊ := by
    refine le_antisymm (Finset.sup_le fun _ _ ↦ le_rfl) ?_
    obtain ⟨i₀⟩ := ‹Nonempty n›
    exact Finset.le_sup (f := fun _ : n ↦ ‖c‖₊) (Finset.mem_univ i₀)
  rw [hconst, coe_nnNorm, Real.norm_eq_abs]

end PrivateHelpers

/-! ### 1. Top-`r` Eigenvector Basis and Sharp Symmetric Davis--Kahan `sin Θ` Theorem -/

section TopEigenvectorAndDavisKahan

/-- `U : Matrix m (Fin r) ℝ` is a **top-`r` eigenvector basis** of `A : Matrix m m ℝ` if `A` is
Hermitian (symmetric), `U` has orthonormal columns (`Uᵀ * U = 1`), `L = range U.toEuclideanLin`
is `A`-invariant, `⟪x, A x⟫ ≥ λ_{r-1}(A) ‖x‖²` on `L` (when `0 < r ≤ |m|`), and
`⟪y, A y⟫ ≤ λ_r(A) ‖y‖²` on `Lᗮ` (when `r < |m|`), where `λ` is the decreasing enumeration
`eigenvalues₀`. -/
def IsTopEigenvectorBasis {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℝ) (r : ℕ) (U : Matrix m (Fin r) ℝ) : Prop :=
  ∃ hA : A.IsHermitian,
    U.IsOrthonormalCols ∧
    (∀ x ∈ LinearMap.range U.toEuclideanLin,
      A.toEuclideanLin x ∈ LinearMap.range U.toEuclideanLin) ∧
    (∀ (h0 : 0 < r) (hr : r ≤ Fintype.card m),
      ∀ x ∈ LinearMap.range U.toEuclideanLin,
        hA.eigenvalues₀ ⟨r - 1, by omega⟩ * ‖x‖ ^ 2 ≤ ⟪x, A.toEuclideanLin x⟫_ℝ) ∧
    (∀ (hr : r < Fintype.card m),
      ∀ y ∈ (LinearMap.range U.toEuclideanLin)ᗮ,
        ⟪y, A.toEuclideanLin y⟫_ℝ ≤ hA.eigenvalues₀ ⟨r, hr⟩ * ‖y‖ ^ 2)

/-- Definitional expansion of `Matrix.IsTopEigenvectorBasis`. -/
theorem isTopEigenvectorBasis_def {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℝ) (r : ℕ) (U : Matrix m (Fin r) ℝ) :
    IsTopEigenvectorBasis A r U ↔
      ∃ hA : A.IsHermitian,
        U.IsOrthonormalCols ∧
        (∀ x ∈ LinearMap.range U.toEuclideanLin,
          A.toEuclideanLin x ∈ LinearMap.range U.toEuclideanLin) ∧
        (∀ (h0 : 0 < r) (hr : r ≤ Fintype.card m),
          ∀ x ∈ LinearMap.range U.toEuclideanLin,
            hA.eigenvalues₀ ⟨r - 1, by omega⟩ * ‖x‖ ^ 2 ≤ ⟪x, A.toEuclideanLin x⟫_ℝ) ∧
        (∀ (hr : r < Fintype.card m),
          ∀ y ∈ (LinearMap.range U.toEuclideanLin)ᗮ,
            ⟪y, A.toEuclideanLin y⟫_ℝ ≤ hA.eigenvalues₀ ⟨r, hr⟩ * ‖y‖ ^ 2) :=
  Iff.rfl

/-- If `IsTopEigenvectorBasis A r U`, then `A` is Hermitian. -/
theorem IsTopEigenvectorBasis.isHermitian {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℝ} {r : ℕ} {U : Matrix m (Fin r) ℝ}
    (hU : IsTopEigenvectorBasis A r U) : A.IsHermitian :=
  hU.choose

/-- If `IsTopEigenvectorBasis A r U`, then the real matrix `A` is symmetric (`A.IsSymm`). -/
theorem IsTopEigenvectorBasis.isSymm {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℝ} {r : ℕ} {U : Matrix m (Fin r) ℝ}
    (hU : IsTopEigenvectorBasis A r U) : A.IsSymm := by
  simpa only [Matrix.IsSymm, Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using
    hU.isHermitian

/-- If `IsTopEigenvectorBasis A r U`, then `U` has orthonormal columns. -/
theorem IsTopEigenvectorBasis.isOrthonormalCols {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℝ} {r : ℕ} {U : Matrix m (Fin r) ℝ}
    (hU : IsTopEigenvectorBasis A r U) : U.IsOrthonormalCols :=
  hU.choose_spec.1

/-- If `IsTopEigenvectorBasis A r U`, then `r ≤ Fintype.card m`. -/
theorem IsTopEigenvectorBasis.card_le {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℝ} {r : ℕ} {U : Matrix m (Fin r) ℝ}
    (hU : IsTopEigenvectorBasis A r U) : r ≤ Fintype.card m := by
  simpa only [Fintype.card_fin] using hU.isOrthonormalCols.card_le

/-- Column-space invariance under `A.toEuclideanLin` for `Matrix.IsTopEigenvectorBasis`. -/
theorem IsTopEigenvectorBasis.invariant {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℝ} {r : ℕ} {U : Matrix m (Fin r) ℝ}
    (hU : IsTopEigenvectorBasis A r U) {x : EuclideanSpace ℝ m}
    (hx : x ∈ LinearMap.range U.toEuclideanLin) :
    A.toEuclideanLin x ∈ LinearMap.range U.toEuclideanLin :=
  hU.choose_spec.2.1 x hx

/-- Rayleigh lower bound on `range U.toEuclideanLin` for `Matrix.IsTopEigenvectorBasis`. -/
theorem IsTopEigenvectorBasis.rayleigh_lower {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℝ} {r : ℕ} {U : Matrix m (Fin r) ℝ}
    (hU : IsTopEigenvectorBasis A r U) (hA : A.IsHermitian) (h0 : 0 < r)
    (hr : r ≤ Fintype.card m) {x : EuclideanSpace ℝ m}
    (hx : x ∈ LinearMap.range U.toEuclideanLin) :
    hA.eigenvalues₀ ⟨r - 1, by omega⟩ * ‖x‖ ^ 2 ≤ ⟪x, A.toEuclideanLin x⟫_ℝ :=
  hU.choose_spec.2.2.1 h0 hr x hx

/-- Rayleigh upper bound on `(range U.toEuclideanLin)ᗮ` for `Matrix.IsTopEigenvectorBasis`. -/
theorem IsTopEigenvectorBasis.rayleigh_upper {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℝ} {r : ℕ} {U : Matrix m (Fin r) ℝ}
    (hU : IsTopEigenvectorBasis A r U) (hA : A.IsHermitian) (hr : r < Fintype.card m)
    {y : EuclideanSpace ℝ m} (hy : y ∈ (LinearMap.range U.toEuclideanLin)ᗮ) :
    ⟪y, A.toEuclideanLin y⟫_ℝ ≤ hA.eigenvalues₀ ⟨r, hr⟩ * ‖y‖ ^ 2 :=
  hU.choose_spec.2.2.2 hr y hy

/-- Reindexing the column count of `Matrix.IsTopEigenvectorBasis` along a propositional equality
`r₁ = r₂` via `Fin.cast`. -/
theorem IsTopEigenvectorBasis.submatrix_cast {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℝ} {r₁ r₂ : ℕ} (hr : r₁ = r₂) {U : Matrix m (Fin r₁) ℝ}
    (hU : IsTopEigenvectorBasis A r₁ U) :
    IsTopEigenvectorBasis A r₂ (U.submatrix id (Fin.cast hr.symm)) := by
  subst hr
  simpa only [show U.submatrix id (Fin.cast rfl) = U from by ext i j; rfl] using hU

/-- Every real Hermitian matrix `A : Matrix m m ℝ` admits a top-`r` eigenvector basis whenever
`r ≤ Fintype.card m`. -/
theorem exists_isTopEigenvectorBasis {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℝ) (hA : A.IsHermitian) {r : ℕ} (hr : r ≤ Fintype.card m) :
    ∃ U : Matrix m (Fin r) ℝ, IsTopEigenvectorBasis A r U := by
  let e : Fin (Fintype.card m) ≃ m := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card m))
  let b : OrthonormalBasis (Fin (Fintype.card m)) ℝ (EuclideanSpace ℝ m) :=
    hA.eigenvectorBasis.reindex e.symm
  have hb_eig :
      ∀ k : Fin (Fintype.card m), A.toEuclideanLin (b k) = hA.eigenvalues₀ k • b k := by
    intro k
    have hb_eq : b k = hA.eigenvectorBasis (e k) := by
      simp only [b, OrthonormalBasis.reindex_apply, Equiv.symm_symm]
    rw [hb_eq, ← hA.eigenvalues_apply_equivOfCardEq k]
    ext i
    have hmv := congrFun (hA.mulVec_eigenvectorBasis (e k)) i
    simpa only [e, toEuclideanLin_coord, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul] using hmv
  let idx : Fin r → Fin (Fintype.card m) := fun j ↦ ⟨j.1, lt_of_lt_of_le j.2 hr⟩
  let U : Matrix m (Fin r) ℝ := Matrix.of fun i j ↦ (b (idx j)).ofLp i
  have hUcol : ∀ j : Fin r, U.toEuclideanLin (EuclideanSpace.single j 1) = b (idx j) := by
    intro j; ext i; simp [toEuclideanLin_coord, Matrix.mulVec, dotProduct, U]
  have hUorth : U.IsOrthonormalCols := by
    rw [isOrthonormalCols_iff]; ext j k; rw [Matrix.one_apply]
    have hinner : (Uᵀ * U) j k = ⟪b (idx j), b (idx k)⟫_ℝ := by
      simp only [U, Matrix.mul_apply, transpose_apply, of_apply, PiLp.inner_apply,
        RCLike.inner_apply, conj_trivial]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hinner, orthonormal_iff_ite.mp b.orthonormal]; simp [idx, Fin.ext_iff]
  let S : Set (Fin (Fintype.card m)) := {k | (k : ℕ) < r}
  have hrange : LinearMap.range U.toEuclideanLin = b.spanIndices S := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨y, rfl⟩
      rw [show y = ∑ j, y.ofLp j • EuclideanSpace.single j (1 : ℝ) by
        ext k; simp [Finset.sum_apply, Pi.single_apply], map_sum]
      exact Submodule.sum_mem _ fun j _ ↦ by
        rw [map_smul, hUcol j]; exact Submodule.smul_mem _ _ (b.mem_spanIndices_of_mem j.2)
    · rw [b.spanIndices_eq_span, Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩; exact ⟨EuclideanSpace.single ⟨i.1, hi⟩ 1, hUcol ⟨i.1, hi⟩⟩
  have hinv : ∀ x ∈ LinearMap.range U.toEuclideanLin,
      A.toEuclideanLin x ∈ LinearMap.range U.toEuclideanLin := by
    rw [hrange, b.spanIndices_eq_span]; intro x hx
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ hu hv ↦ by rw [map_add]; exact add_mem hu hv)
      (fun _ _ _ hu ↦ by rw [map_smul]; exact Submodule.smul_mem _ _ hu) hx
    rintro _ ⟨k, hk, rfl⟩
    rw [hb_eig k, ← b.spanIndices_eq_span]
    exact Submodule.smul_mem _ _ (b.mem_spanIndices_of_mem hk)
  have hlow : ∀ (h0 : 0 < r) (hr' : r ≤ Fintype.card m),
      ∀ x ∈ LinearMap.range U.toEuclideanLin,
        hA.eigenvalues₀ ⟨r - 1, by omega⟩ * ‖x‖ ^ 2 ≤ ⟪x, A.toEuclideanLin x⟫_ℝ := by
    intro h0 hr' x hx; rw [hrange] at hx
    have hle := LinearMap.le_re_inner_of_eigenbasis A.toEuclideanLin b
      (fun k ↦ by simpa only [RCLike.ofReal_real_eq_id, id_eq] using hb_eig k)
      (s := S) (c := hA.eigenvalues₀ ⟨r - 1, by omega⟩)
      (fun k hk ↦ hA.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (by
        simp only [S, Set.mem_ofPred_eq] at hk; omega)))
      hx
    simpa only [RCLike.re_to_real, real_inner_comm] using hle
  have hup : ∀ (hr' : r < Fintype.card m),
      ∀ y ∈ (LinearMap.range U.toEuclideanLin)ᗮ,
        ⟪y, A.toEuclideanLin y⟫_ℝ ≤ hA.eigenvalues₀ ⟨r, hr'⟩ * ‖y‖ ^ 2 := by
    intro hr' y hy; rw [hrange, b.orthogonal_spanIndices] at hy
    have hle := LinearMap.re_inner_le_of_eigenbasis A.toEuclideanLin b
      (fun k ↦ by simpa only [RCLike.ofReal_real_eq_id, id_eq] using hb_eig k)
      (s := Sᶜ) (c := hA.eigenvalues₀ ⟨r, hr'⟩)
      (fun k hk ↦ hA.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (by
        simp only [S, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hk; exact hk)))
      hy
    simpa only [RCLike.re_to_real, real_inner_comm] using hle
  exact ⟨U, hA, hUorth, hinv, hlow, hup⟩

/-- Canonical top-`min r |m|` eigenvector basis of `A : Matrix m m ℝ` when `A` is Hermitian,
defaulting to `0` otherwise. -/
noncomputable def topEigenvectorBasis {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℝ) (r : ℕ) : Matrix m (Fin (min r (Fintype.card m))) ℝ :=
  if hA : A.IsHermitian then
    (exists_isTopEigenvectorBasis A hA (Nat.min_le_right r (Fintype.card m))).choose
  else 0

/-- Definitional expansion of `Matrix.topEigenvectorBasis`. -/
theorem topEigenvectorBasis_def {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℝ) (r : ℕ) :
    topEigenvectorBasis A r =
      if hA : A.IsHermitian then
        (exists_isTopEigenvectorBasis A hA (Nat.min_le_right r (Fintype.card m))).choose
      else 0 := by
  unfold topEigenvectorBasis; rfl

/-- Reduction of `Matrix.topEigenvectorBasis` when `A` is Hermitian. -/
theorem topEigenvectorBasis_of_isHermitian {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℝ} (hA : A.IsHermitian) (r : ℕ) :
    topEigenvectorBasis A r =
      (exists_isTopEigenvectorBasis A hA (Nat.min_le_right r (Fintype.card m))).choose := by
  rw [topEigenvectorBasis_def]; split_ifs; rfl

/-- Reduction of `Matrix.topEigenvectorBasis` to `0` when `A` is not Hermitian. -/
theorem topEigenvectorBasis_of_not_isHermitian {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℝ} (hA : ¬ A.IsHermitian) (r : ℕ) :
    topEigenvectorBasis A r = 0 := by
  rw [topEigenvectorBasis_def]; split_ifs; rfl

/-- For a Hermitian matrix `A`, `topEigenvectorBasis A r` is a top-`min r |m|` eigenvector basis.
-/
theorem isTopEigenvectorBasis_topEigenvectorBasis {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℝ} (hA : A.IsHermitian) (r : ℕ) :
    IsTopEigenvectorBasis A (min r (Fintype.card m)) (topEigenvectorBasis A r) := by
  rw [topEigenvectorBasis_of_isHermitian hA]
  exact (exists_isTopEigenvectorBasis A hA (Nat.min_le_right r (Fintype.card m))).choose_spec

/-- For a Hermitian matrix `A`, `topEigenvectorBasis A r` has orthonormal columns. -/
theorem isOrthonormalCols_topEigenvectorBasis {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℝ} (hA : A.IsHermitian) (r : ℕ) :
    (topEigenvectorBasis A r).IsOrthonormalCols :=
  (isTopEigenvectorBasis_topEigenvectorBasis hA r).isOrthonormalCols

/-- **Eigenvalue--singular value square identity**: for any real matrix `M : Matrix m n ℝ` and
`k < Fintype.card m`, `M.singularValue k ^ 2` equals the `k`-th sorted eigenvalue of `M * Mᴴ`
(equivalently `M * Mᵀ`). -/
theorem sq_singularValue_eq_eigenvalues₀_mul_transpose {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (M : Matrix m n ℝ) {k : ℕ} (hk : k < Fintype.card m) :
    M.singularValue k ^ 2 = (isHermitian_mul_conjTranspose_self M).eigenvalues₀ ⟨k, hk⟩ := by
  rw [singularValue_def,
    M.toEuclideanLin.sq_singularValues_eq_eigenvalues_self_comp_adjoint finrank_euclideanSpace hk]
  have hop : M.toEuclideanLin ∘ₗ LinearMap.adjoint M.toEuclideanLin = (M * Mᴴ).toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    exact LinearMap.ext fun x ↦ (mul_toEuclideanLin_apply M Mᴴ x).symm
  have hcongr := LinearMap.IsSymmetric.eigenvalues_congr hop
    M.toEuclideanLin.isSymmetric_self_comp_adjoint
    (isSymmetric_toEuclideanLin_iff.mpr (isHermitian_mul_conjTranspose_self M))
    finrank_euclideanSpace
  simpa only [Matrix.IsHermitian.eigenvalues₀] using congrFun hcongr ⟨k, hk⟩

/-- Gram-matrix version of `Matrix.sq_singularValue_eq_eigenvalues₀_mul_transpose` for `M * Mᵀ`. -/
theorem sq_singularValue_eq_eigenvalues₀_mul_transpose_self {m n : Type*} [Fintype m]
    [DecidableEq m] [Fintype n] [DecidableEq n] (M : Matrix m n ℝ)
    (hMM : (M * Mᵀ).IsHermitian) {k : ℕ} (hk : k < Fintype.card m) :
    M.singularValue k ^ 2 = hMM.eigenvalues₀ ⟨k, hk⟩ := by
  rw [sq_singularValue_eq_eigenvalues₀_mul_transpose M hk]
  have hMeq : M * Mᴴ = M * Mᵀ := by rw [conjTranspose_eq_transpose_of_trivial]
  have hcongr := LinearMap.IsSymmetric.eigenvalues_congr
    (congrArg Matrix.toEuclideanLin hMeq)
    (isSymmetric_toEuclideanLin_iff.mpr (isHermitian_mul_conjTranspose_self M))
    (isSymmetric_toEuclideanLin_iff.mpr hMM)
    finrank_euclideanSpace
  simpa only [Matrix.IsHermitian.eigenvalues₀] using congrFun hcongr ⟨k, hk⟩

/-- **Exact equivalence**: `U` is a top-`r` eigenvector basis of the left Gram matrix `M * Mᵀ`
if and only if `U` is a top-`r` left singular basis of `M`. -/
theorem isTopEigenvectorBasis_mul_transpose_iff_isTopLeftSingularBasis {m n : Type*} [Fintype m]
    [DecidableEq m] [Fintype n] [DecidableEq n] (M : Matrix m n ℝ) (r : ℕ)
    (U : Matrix m (Fin r) ℝ) :
    IsTopEigenvectorBasis (M * Mᵀ) r U ↔ M.IsTopLeftSingularBasis r U := by
  have hMM : (M * Mᵀ).IsHermitian := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using isHermitian_mul_conjTranspose_self M
  have hquad : ∀ x : EuclideanSpace ℝ m,
      ⟪x, (M * Mᵀ).toEuclideanLin x⟫_ℝ = ‖Mᵀ.toEuclideanLin x‖ ^ 2 := fun x ↦ by
    rw [mul_toEuclideanLin_apply, real_inner_comm, inner_toEuclideanLin_right,
      real_inner_self_eq_norm_sq]
  rw [isTopEigenvectorBasis_def, isTopLeftSingularBasis_def]
  constructor
  · rintro ⟨hMM', hUorth, hinv, hlow, hup⟩
    refine ⟨hUorth, hinv, ?_, ?_⟩
    · intro x hx
      split_ifs with hr0
      · simp
      · have hrpos : 0 < r := Nat.pos_of_ne_zero hr0
        have hrle : r ≤ Fintype.card m := by
          simpa only [Fintype.card_fin] using hUorth.card_le
        have hlowx := hlow hrpos hrle x hx
        rw [hquad, ← sq_singularValue_eq_eigenvalues₀_mul_transpose_self M hMM', ← mul_pow] at hlowx
        exact (pow_le_pow_iff_left₀
          (mul_nonneg (M.singularValue_nonneg _) (norm_nonneg _))
          (norm_nonneg _) two_ne_zero).mp hlowx
    · intro y hy
      have hrle : r ≤ Fintype.card m := by
        simpa only [Fintype.card_fin] using hUorth.card_le
      rcases eq_or_lt_of_le hrle with rfl | hrlt
      · have hfin : Module.finrank ℝ (LinearMap.range U.toEuclideanLin) =
            Module.finrank ℝ (EuclideanSpace ℝ m) := by
          rw [← Matrix.rank_eq_finrank_range_toEuclideanLin, hUorth.rank_eq_card,
            Fintype.card_fin, finrank_euclideanSpace]
        have horth0 : (LinearMap.range U.toEuclideanLin)ᗮ = ⊥ := by
          have hadd := Submodule.finrank_add_finrank_orthogonal (LinearMap.range U.toEuclideanLin)
          exact Submodule.finrank_eq_zero.mp (by omega)
        rw [horth0, Submodule.mem_bot] at hy
        simp [hy]
      · have hupy := hup hrlt y hy
        rw [hquad, ← sq_singularValue_eq_eigenvalues₀_mul_transpose_self M hMM', ← mul_pow] at hupy
        exact (pow_le_pow_iff_left₀ (norm_nonneg _)
          (mul_nonneg (M.singularValue_nonneg _) (norm_nonneg _)) two_ne_zero).mp hupy
  · rintro ⟨hUorth, hinv, hlow, hup⟩
    refine ⟨hMM, hUorth, hinv, ?_, ?_⟩
    · intro hrpos hrle x hx
      have hlowx := hlow x hx
      have hr0 : r ≠ 0 := by omega
      simp only [hr0, ↓reduceIte] at hlowx
      rw [hquad, ← sq_singularValue_eq_eigenvalues₀_mul_transpose_self M hMM, ← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg (M.singularValue_nonneg _) (norm_nonneg _)) hlowx 2
    · intro hrlt y hy
      have hupy := hup y hy
      rw [hquad, ← sq_singularValue_eq_eigenvalues₀_mul_transpose_self M hMM, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hupy 2

/-- When `U, V : Matrix m r ℝ` have orthonormal columns and `Fintype.card r = Fintype.card m`,
their column spaces span the whole ambient space and `sinThetaDist U V = 0`. -/
theorem sinThetaDist_eq_zero_of_isOrthonormalCols_card_eq {m r : Type*} [Fintype m] [Fintype r]
    [DecidableEq m] [DecidableEq r] {U V : Matrix m r ℝ} (hU : U.IsOrthonormalCols)
    (hV : V.IsOrthonormalCols) (hcard : Fintype.card r = Fintype.card m) :
    sinThetaDist U V = 0 := by
  let _ := hV
  obtain ⟨U_perp, _, _, hsum⟩ := exists_isOrthonormalCols_compl_of_fintype hU
  have hemp : IsEmpty (Fin (Fintype.card m - Fintype.card r)) := by
    rw [Nat.sub_eq_zero_of_le hcard.ge]; exact Fin.isEmpty
  have hzero : U_perp * U_perpᵀ = 0 := by ext i j; simp [Matrix.mul_apply]
  rw [hzero, add_zero] at hsum
  rw [sinThetaDist_def, hsum, sub_self, Matrix.zero_mul, spectralNorm_zero]

/-- **Sharp symmetric Davis--Kahan `sin Θ` theorem (projected perturbation)**: if `U, Uhat` are
top-`r` eigenvector bases (`1 ≤ r < |m|`) of Hermitian real matrices `A, B` with positive
spectral gap `δ = λ_{r-1}(A) - λ_r(B) > 0`, then
`sinThetaDist U Uhat ≤ spectralNorm ((B - A) * U) / δ`. -/
theorem symmetric_davis_kahan_proj {m : Type*} [Fintype m] [DecidableEq m] {r : ℕ}
    {A B : Matrix m m ℝ} {U Uhat : Matrix m (Fin r) ℝ} (hr0 : 1 ≤ r) (hr : r < Fintype.card m)
    (hU : IsTopEigenvectorBasis A r U) (hUhat : IsTopEigenvectorBasis B r Uhat)
    (hδ : 0 < hU.isHermitian.eigenvalues₀ ⟨r - 1, by omega⟩ -
      hUhat.isHermitian.eigenvalues₀ ⟨r, hr⟩) :
    sinThetaDist U Uhat ≤
      spectralNorm ((B - A) * U) /
        (hU.isHermitian.eigenvalues₀ ⟨r - 1, by omega⟩ -
          hUhat.isHermitian.eigenvalues₀ ⟨r, hr⟩) := by
  set hA := hU.isHermitian
  set hB := hUhat.isHermitian
  set δ := hA.eigenvalues₀ ⟨r - 1, by omega⟩ - hB.eigenvalues₀ ⟨r, hr⟩
  rw [sinThetaDist_comm hU.isOrthonormalCols hUhat.isOrthonormalCols]
  obtain ⟨Uhat_perp, hUhp, hUhUhp, hUhsum⟩ :=
    exists_isOrthonormalCols_compl_of_fintype hUhat.isOrthonormalCols
  set X := Uhat_perpᵀ * U
  have hsin_eq : sinThetaDist Uhat U = spectralNorm X := by
    rw [sinThetaDist_def, (eq_sub_of_add_eq' hUhsum).symm, Matrix.mul_assoc,
      hUhp.spectralNorm_mul_left]
  rw [hsin_eq]
  set s := spectralNorm X
  rcases eq_or_lt_of_le (spectralNorm_nonneg X) with hs0 | hspos
  · rw [show s = 0 from hs0.symm]
    exact div_nonneg (spectralNorm_nonneg _) hδ.le
  · have hsne : s ≠ 0 := hspos.ne'
    have hdim_pos : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin r)) := by
      rw [finrank_euclideanSpace, Fintype.card_fin]; omega
    let k₀ : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin r))) := ⟨0, hdim_pos⟩
    set v := X.toEuclideanLin.rightSingularBasis k₀
    have hv_norm : ‖v‖ = 1 := (X.toEuclideanLin.rightSingularBasis).norm_eq_one k₀
    have hXv_norm : ‖X.toEuclideanLin v‖ = s := by
      rw [X.toEuclideanLin.norm_apply_rightSingularBasis k₀]
      simpa only [k₀, singularValue_def] using X.singularValue_zero_eq_spectralNorm
    have hXtX : Xᵀ.toEuclideanLin (X.toEuclideanLin v) = (s ^ 2) • v := by
      have hadj := X.toEuclideanLin.adjoint_comp_self_rightSingularBasis k₀
      have hconj : Xᵀ = Xᴴ := by ext i j; simp [Matrix.conjTranspose_apply]
      have hadj_eq : LinearMap.adjoint X.toEuclideanLin = Xᵀ.toEuclideanLin := by
        rw [hconj, Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
      have hsing : X.toEuclideanLin.singularValues (k₀ : ℕ) = s := by
        simpa only [k₀, singularValue_def] using X.singularValue_zero_eq_spectralNorm
      simpa only [LinearMap.comp_apply, hadj_eq, hsing, RCLike.ofReal_real_eq_id, id_eq] using hadj
    set u := s⁻¹ • X.toEuclideanLin v
    have hXv_eq : X.toEuclideanLin v = s • u := by
      dsimp only [u]
      rw [smul_inv_smul₀ hsne]
    have hXtu : Xᵀ.toEuclideanLin u = s • v := by
      dsimp only [u]
      rw [map_smul, hXtX, smul_smul, sq, ← mul_assoc, inv_mul_cancel₀ hsne, one_mul]
    set x := U.toEuclideanLin v
    set y := Uhat_perp.toEuclideanLin u
    have hx_mem : x ∈ LinearMap.range U.toEuclideanLin := ⟨v, rfl⟩
    have hx_norm : ‖x‖ = 1 := by
      dsimp only [x]
      rw [hU.isOrthonormalCols.norm_toEuclideanLin, hv_norm]
    have hu_norm : ‖u‖ = 1 := by
      dsimp only [u]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hspos), hXv_norm,
        inv_mul_cancel₀ hsne]
    have hy_norm : ‖y‖ = 1 := by
      dsimp only [y]
      rw [hUhp.norm_toEuclideanLin, hu_norm]
    have hy_orth : y ∈ (LinearMap.range Uhat.toEuclideanLin)ᗮ := by
      rw [Submodule.mem_orthogonal]
      rintro _ ⟨w, rfl⟩
      dsimp only [y]
      rw [inner_toEuclideanLin_right, ← mul_toEuclideanLin_apply, hUhUhp, map_zero,
        LinearMap.zero_apply, inner_zero_right]
    have hAx_mem : A.toEuclideanLin x ∈ LinearMap.range U.toEuclideanLin := hU.invariant hx_mem
    have hUU_Ax : (U * Uᵀ).toEuclideanLin (A.toEuclideanLin x) = A.toEuclideanLin x := by
      change (LinearMap.toContinuousLinearMap (U * Uᵀ).toEuclideanLin) (A.toEuclideanLin x) = _
      rw [hU.isOrthonormalCols.toEuclideanLin_mul_transpose_eq_starProjection]
      exact Submodule.starProjection_eq_self_iff.mpr hAx_mem
    have hUt_y : Uᵀ.toEuclideanLin y = s • v := by
      dsimp only [y]
      rw [← mul_toEuclideanLin_apply,
        show Uᵀ * Uhat_perp = Xᵀ by simp [X, Matrix.transpose_mul, Matrix.transpose_transpose],
        hXtu]
    have hinnerA : ⟪y, A.toEuclideanLin x⟫_ℝ = s * ⟪x, A.toEuclideanLin x⟫_ℝ := by
      calc ⟪y, A.toEuclideanLin x⟫_ℝ
          = ⟪y, (U * Uᵀ).toEuclideanLin (A.toEuclideanLin x)⟫_ℝ := by rw [hUU_Ax]
        _ = ⟪Uᵀ.toEuclideanLin y, Uᵀ.toEuclideanLin (A.toEuclideanLin x)⟫_ℝ := by
            rw [mul_toEuclideanLin_apply, inner_toEuclideanLin_left]
        _ = ⟪s • v, Uᵀ.toEuclideanLin (A.toEuclideanLin x)⟫_ℝ := by rw [hUt_y]
        _ = s * ⟪U.toEuclideanLin v, A.toEuclideanLin x⟫_ℝ := by
            rw [inner_smul_left, conj_trivial, ← inner_toEuclideanLin_right]
        _ = s * ⟪x, A.toEuclideanLin x⟫_ℝ := rfl
    have hBy_orth : B.toEuclideanLin y ∈ (LinearMap.range Uhat.toEuclideanLin)ᗮ := by
      rw [Submodule.mem_orthogonal]
      rintro z hz
      have hBsym : B.toEuclideanLin.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hB
      rw [← hBsym z y]
      exact (Submodule.mem_orthogonal _ _).mp hy_orth _ (hUhat.invariant hz)
    have hUhp_By : (Uhat_perp * Uhat_perpᵀ).toEuclideanLin (B.toEuclideanLin y) =
        B.toEuclideanLin y := by
      have hsub := congrArg (fun M : Matrix m m ℝ ↦ M.toEuclideanLin (B.toEuclideanLin y))
        (eq_sub_of_add_eq' hUhsum)
      rw [map_sub, LinearMap.sub_apply, one_toEuclideanLin_apply] at hsub
      change (Uhat_perp * Uhat_perpᵀ).toEuclideanLin (B.toEuclideanLin y) =
        B.toEuclideanLin y - (LinearMap.toContinuousLinearMap (Uhat * Uhatᵀ).toEuclideanLin)
          (B.toEuclideanLin y) at hsub
      rw [hUhat.isOrthonormalCols.toEuclideanLin_mul_transpose_eq_starProjection,
        ← Submodule.starProjection_orthogonal_val,
        Submodule.starProjection_eq_self_iff.mpr hBy_orth] at hsub
      exact hsub
    have hinnerB : ⟪y, B.toEuclideanLin x⟫_ℝ = s * ⟪y, B.toEuclideanLin y⟫_ℝ := by
      have hBsym : B.toEuclideanLin.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hB
      calc ⟪y, B.toEuclideanLin x⟫_ℝ
          = ⟪B.toEuclideanLin y, U.toEuclideanLin v⟫_ℝ := (hBsym y x).symm
        _ = ⟪(Uhat_perp * Uhat_perpᵀ).toEuclideanLin (B.toEuclideanLin y),
              U.toEuclideanLin v⟫_ℝ := by rw [hUhp_By]
        _ = ⟪Uhat_perpᵀ.toEuclideanLin (B.toEuclideanLin y), X.toEuclideanLin v⟫_ℝ := by
            rw [mul_toEuclideanLin_apply, inner_toEuclideanLin_right]
            congr 1; rw [← mul_toEuclideanLin_apply]
        _ = ⟪Uhat_perpᵀ.toEuclideanLin (B.toEuclideanLin y), s • u⟫_ℝ := by rw [hXv_eq]
        _ = s * ⟪B.toEuclideanLin y, y⟫_ℝ := by
            rw [inner_smul_right]; congr 1
            rw [inner_toEuclideanLin_right, Matrix.transpose_transpose]
        _ = s * ⟪y, B.toEuclideanLin y⟫_ℝ := by rw [real_inner_comm]
    have hgap_inner : s * δ ≤ ⟪y, (A - B).toEuclideanLin x⟫_ℝ := by
      have hlowA : hA.eigenvalues₀ ⟨r - 1, by omega⟩ ≤ ⟪x, A.toEuclideanLin x⟫_ℝ := by
        simpa only [hx_norm, one_pow, mul_one] using hU.rayleigh_lower hA hr0 hr.le hx_mem
      have hupB : ⟪y, B.toEuclideanLin y⟫_ℝ ≤ hB.eigenvalues₀ ⟨r, hr⟩ := by
        simpa only [hy_norm, one_pow, mul_one] using hUhat.rayleigh_upper hB hr hy_orth
      rw [map_sub, LinearMap.sub_apply, inner_sub_right, hinnerA, hinnerB, ← mul_sub]
      exact mul_le_mul_of_nonneg_left (sub_le_sub hlowA hupB) hspos.le
    have hinner_upper : ⟪y, (A - B).toEuclideanLin x⟫_ℝ ≤ spectralNorm ((B - A) * U) := by
      calc ⟪y, (A - B).toEuclideanLin x⟫_ℝ
          = ⟪y, ((A - B) * U).toEuclideanLin v⟫_ℝ := by
              dsimp only [x]; rw [mul_toEuclideanLin_apply]
        _ ≤ ‖y‖ * ‖((A - B) * U).toEuclideanLin v‖ := real_inner_le_norm _ _
        _ ≤ spectralNorm ((B - A) * U) := by
            rw [hy_norm, one_mul]
            refine (norm_toEuclideanLin_le_spectralNorm _ _).trans_eq ?_
            rw [hv_norm, mul_one, ← neg_sub B A, Matrix.neg_mul, spectralNorm_neg]
    exact (le_div_iff₀ hδ).mpr (hgap_inner.trans hinner_upper)

/-- **Symmetric Davis--Kahan `sin Θ` theorem (unprojected norm)**:
`sinThetaDist U Uhat ≤ spectralNorm (B - A) / (λ_{r-1}(A) - λ_r(B))`. -/
theorem symmetric_davis_kahan {m : Type*} [Fintype m] [DecidableEq m] {r : ℕ}
    {A B : Matrix m m ℝ} {U Uhat : Matrix m (Fin r) ℝ} (hr0 : 1 ≤ r) (hr : r < Fintype.card m)
    (hU : IsTopEigenvectorBasis A r U) (hUhat : IsTopEigenvectorBasis B r Uhat)
    (hδ : 0 < hU.isHermitian.eigenvalues₀ ⟨r - 1, by omega⟩ -
      hUhat.isHermitian.eigenvalues₀ ⟨r, hr⟩) :
    sinThetaDist U Uhat ≤
      spectralNorm (B - A) /
        (hU.isHermitian.eigenvalues₀ ⟨r - 1, by omega⟩ -
          hUhat.isHermitian.eigenvalues₀ ⟨r, hr⟩) := by
  refine (symmetric_davis_kahan_proj hr0 hr hU hUhat hδ).trans ?_
  refine div_le_div_of_nonneg_right ?_ hδ.le
  exact (spectralNorm_mul_le (B - A) U).trans
    (mul_le_of_le_one_right (spectralNorm_nonneg _) hU.isOrthonormalCols.spectralNorm_le_one)

/-- **Symmetric Davis--Kahan `sin Θ` theorem (swapped bases)**:
`sinThetaDist U Uhat ≤ spectralNorm ((B - A) * Uhat) / (λ_{r-1}(B) - λ_r(A))`. -/
theorem symmetric_davis_kahan_symm {m : Type*} [Fintype m] [DecidableEq m] {r : ℕ}
    {A B : Matrix m m ℝ} {U Uhat : Matrix m (Fin r) ℝ} (hr0 : 1 ≤ r) (hr : r < Fintype.card m)
    (hU : IsTopEigenvectorBasis A r U) (hUhat : IsTopEigenvectorBasis B r Uhat)
    (hδ : 0 < hUhat.isHermitian.eigenvalues₀ ⟨r - 1, by omega⟩ -
      hU.isHermitian.eigenvalues₀ ⟨r, hr⟩) :
    sinThetaDist U Uhat ≤
      spectralNorm ((B - A) * Uhat) /
        (hUhat.isHermitian.eigenvalues₀ ⟨r - 1, by omega⟩ -
          hU.isHermitian.eigenvalues₀ ⟨r, hr⟩) := by
  rw [sinThetaDist_comm hU.isOrthonormalCols hUhat.isOrthonormalCols]
  simpa only [← neg_sub B A, Matrix.neg_mul, spectralNorm_neg] using
    symmetric_davis_kahan_proj hr0 hr hUhat hU hδ

open scoped Matrix.Norms.L2Operator in
/-- **Weyl-gap form of symmetric Davis--Kahan**: if
`spectralNorm (B - A) < λ_{r-1}(A) - λ_r(A)`, then
`sinThetaDist U Uhat ≤ spectralNorm ((B - A) * U) / (λ_{r-1}(A) - λ_r(A) - spectralNorm (B - A))`.
-/
theorem symmetric_davis_kahan_weyl {m : Type*} [Fintype m] [DecidableEq m] {r : ℕ}
    {A B : Matrix m m ℝ} {U Uhat : Matrix m (Fin r) ℝ} (hr0 : 1 ≤ r) (hr : r < Fintype.card m)
    (hU : IsTopEigenvectorBasis A r U) (hUhat : IsTopEigenvectorBasis B r Uhat)
    (hgap : spectralNorm (B - A) <
      hU.isHermitian.eigenvalues₀ ⟨r - 1, by omega⟩ - hU.isHermitian.eigenvalues₀ ⟨r, hr⟩) :
    sinThetaDist U Uhat ≤
      spectralNorm ((B - A) * U) /
        (hU.isHermitian.eigenvalues₀ ⟨r - 1, by omega⟩ -
          hU.isHermitian.eigenvalues₀ ⟨r, hr⟩ - spectralNorm (B - A)) := by
  have hweyl : hUhat.isHermitian.eigenvalues₀ ⟨r, hr⟩ - hU.isHermitian.eigenvalues₀ ⟨r, hr⟩ ≤
      spectralNorm (B - A) := by
    have hw := hU.isHermitian.abs_eigenvalues₀_sub_le_norm hUhat.isHermitian ⟨r, hr⟩
    rw [← spectralNorm_eq_l2OpNorm, spectralNorm_sub_rev] at hw
    have hneg : hUhat.isHermitian.eigenvalues₀ ⟨r, hr⟩ - hU.isHermitian.eigenvalues₀ ⟨r, hr⟩ ≤
        |hU.isHermitian.eigenvalues₀ ⟨r, hr⟩ - hUhat.isHermitian.eigenvalues₀ ⟨r, hr⟩| := by
      rw [← neg_sub (hU.isHermitian.eigenvalues₀ ⟨r, hr⟩)]
      exact neg_le_abs _
    exact hneg.trans hw
  have hδpos : 0 < hU.isHermitian.eigenvalues₀ ⟨r - 1, by omega⟩ -
      hU.isHermitian.eigenvalues₀ ⟨r, hr⟩ - spectralNorm (B - A) := sub_pos.mpr hgap
  have hδle : hU.isHermitian.eigenvalues₀ ⟨r - 1, by omega⟩ -
      hU.isHermitian.eigenvalues₀ ⟨r, hr⟩ - spectralNorm (B - A) ≤
      hU.isHermitian.eigenvalues₀ ⟨r - 1, by omega⟩ - hUhat.isHermitian.eigenvalues₀ ⟨r, hr⟩ := by
    linarith
  exact (symmetric_davis_kahan_proj hr0 hr hU hUhat (lt_of_lt_of_le hδpos hδle)).trans
    (div_le_div_of_nonneg_left (spectralNorm_nonneg _) hδpos hδle)

end TopEigenvectorAndDavisKahan

/-! ### 2. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma eigenvalues₀_diag_fin_two {a b : ℝ} (hab : b ≤ a)
    (hD : (Matrix.diagonal ![a, b]).IsHermitian) :
    hD.eigenvalues₀ 0 = a ∧ hD.eigenvalues₀ 1 = b := by
  let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![a, b]
  let idx2 : Fin (Fintype.card (Fin 2)) ≃ Fin 2 := finCongr (Fintype.card_fin 2)
  let e2 : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    EuclideanSpace.basisFun (Fin 2) ℝ
  let e : OrthonormalBasis (Fin (Fintype.card (Fin 2))) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    e2.reindex idx2.symm
  let μ2 : Fin 2 → ℝ := fun i ↦ if i = 0 then a else b
  have heig2 : ∀ i : Fin 2, D.toEuclideanLin (e2 i) = (μ2 i) • e2 i := fun i ↦ by
    ext j; fin_cases i <;> fin_cases j <;>
      simp [D, μ2, e2, toEuclideanLin_coord, Matrix.mulVec, dotProduct]
  let μ : Fin (Fintype.card (Fin 2)) → ℝ := fun i ↦ μ2 (idx2 i)
  have heig : ∀ i : Fin (Fintype.card (Fin 2)), D.toEuclideanLin (e i) = (μ i) • e i := fun i ↦ by
    simpa only [e, OrthonormalBasis.reindex_apply, Equiv.symm_symm, μ] using heig2 (idx2 i)
  have hanti2 : Antitone μ2 := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [μ2]
  have hanti : Antitone μ := fun i j hij ↦ hanti2 (show idx2 i ≤ idx2 j from hij)
  have hfun := (isSymmetric_toEuclideanLin_iff.mpr hD).eigenvalues_eq_of_eigenbasis
    finrank_euclideanSpace e hanti heig
  have h0 : hD.eigenvalues₀ 0 = a := by
    have heq := congrFun hfun 0
    have h0eq : (isSymmetric_toEuclideanLin_iff.mpr hD).eigenvalues finrank_euclideanSpace 0 =
        hD.eigenvalues₀ 0 := rfl
    rw [← h0eq, heq]
    simp [μ, μ2, idx2]
  have h1 : hD.eigenvalues₀ 1 = b := by
    have heq := congrFun hfun 1
    have h1eq : (isSymmetric_toEuclideanLin_iff.mpr hD).eigenvalues finrank_euclideanSpace 1 =
        hD.eigenvalues₀ 1 := rfl
    rw [← h1eq, heq]
    simp [μ, μ2, idx2]
  exact ⟨h0, h1⟩

/-- Positive `Fin 2` witness: `[1, 0]ᵀ` is a top-1 eigenvector basis of `diagonal ![4, 1]`. -/
theorem isTopEigenvectorBasis_diag_fin_two_witness :
    IsTopEigenvectorBasis (Matrix.diagonal ![4, 1]) 1
      (Matrix.of fun i (_ : Fin 1) ↦ if i = 0 then (1 : ℝ) else 0) := by
  set D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 1]
  set U : Matrix (Fin 2) (Fin 1) ℝ :=
    Matrix.of fun i (_ : Fin 1) ↦ if i = 0 then (1 : ℝ) else 0
  have hD : D.IsHermitian := by
    rw [Matrix.IsHermitian]; ext i j; fin_cases i <;> fin_cases j <;> simp [D]
  obtain ⟨hLam0, hLam1⟩ := eigenvalues₀_diag_fin_two (by norm_num : (1 : ℝ) ≤ 4) hD
  refine ⟨hD, ?_, ?_, ?_, ?_⟩
  · rw [isOrthonormalCols_iff]; ext i j; fin_cases i; fin_cases j
    simp [U, Matrix.mul_apply]
  · rintro _ ⟨v, rfl⟩
    refine ⟨(4 : ℝ) • v, ?_⟩
    ext i; fin_cases i <;> simp [D, U, toEuclideanLin_coord, Matrix.mulVec, dotProduct]
  · rintro _ _ _ ⟨v, rfl⟩
    have h0' : hD.eigenvalues₀ ⟨1 - 1, by decide⟩ = 4 := by simpa using hLam0
    rw [h0', EuclideanSpace.norm_sq_eq, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [D, U, toEuclideanLin_coord, Matrix.mulVec, dotProduct]
    ring_nf; rfl
  · intro hr y hy
    have h1' : hD.eigenvalues₀ ⟨1, hr⟩ = 1 := by
      simpa only [show (⟨1, hr⟩ : Fin (Fintype.card (Fin 2))) = 1 from Fin.ext (by simp)] using
        hLam1
    have hy0 : y.ofLp 0 = 0 := by
      have horth := (Submodule.mem_orthogonal _ y).mp hy
        (U.toEuclideanLin (EuclideanSpace.single 0 1)) ⟨EuclideanSpace.single 0 1, rfl⟩
      simpa [U, PiLp.inner_apply, Fin.sum_univ_two, toEuclideanLin_coord, Matrix.mulVec,
        dotProduct, Fin.sum_univ_one] using horth
    rw [h1', EuclideanSpace.norm_sq_eq, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [D, toEuclideanLin_coord, Matrix.mulVec, dotProduct, hy0]

/-- Negative `Fin 2` witness: `[0, 1]ᵀ` is not a top-1 eigenvector basis of `diagonal ![4, 1]`.
-/
theorem not_isTopEigenvectorBasis_diag_fin_two_witness :
    ¬ IsTopEigenvectorBasis (Matrix.diagonal ![4, 1]) 1
      (Matrix.of fun i (_ : Fin 1) ↦ if i = 1 then (1 : ℝ) else 0) := by
  set D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 1]
  set V : Matrix (Fin 2) (Fin 1) ℝ :=
    Matrix.of fun i (_ : Fin 1) ↦ if i = 1 then (1 : ℝ) else 0
  intro ⟨hD, _, _, hlow, _⟩
  obtain ⟨hLam0, _⟩ := eigenvalues₀_diag_fin_two (by norm_num : (1 : ℝ) ≤ 4) hD
  let v : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hbd := hlow (by omega) (by decide) (V.toEuclideanLin v) ⟨v, rfl⟩
  have h0' : hD.eigenvalues₀ ⟨1 - 1, by decide⟩ = 4 := by simpa using hLam0
  rw [h0', EuclideanSpace.norm_sq_eq, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two] at hbd
  simp [D, V, v, toEuclideanLin_coord, Matrix.mulVec, dotProduct] at hbd

/-- **Interior sharpness witness for symmetric Davis--Kahan on `Fin 2`**: for
`U = [1, 0]ᵀ`, `Uhat = [3/5, 4/5]ᵀ`, `A = U * Uᵀ = diagonal ![1, 0]`, and `B = Uhat * Uhatᵀ`,
both `U` and `Uhat` are top-1 eigenvector bases, `sinThetaDist U Uhat = 4 / 5 ∈ (0, 1)`, the gap
`λ₀(A) - λ₁(B)` equals `1`, and `Matrix.symmetric_davis_kahan_proj` and
`Matrix.symmetric_davis_kahan` simultaneously attain exact equality `4 / 5 = 4 / 5`. -/
theorem symmetric_davis_kahan_sharp_fin_two_witness :
    let U : Matrix (Fin 2) (Fin 1) ℝ :=
      Matrix.of fun i _ ↦ if i = 0 then (1 : ℝ) else 0
    let Uhat : Matrix (Fin 2) (Fin 1) ℝ :=
      Matrix.of fun i _ ↦ if i = 0 then (3 : ℝ) / 5 else (4 : ℝ) / 5
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
    let B : Matrix (Fin 2) (Fin 2) ℝ := Uhat * Uhatᵀ
    ∃ (hU : IsTopEigenvectorBasis A 1 U) (hUhat : IsTopEigenvectorBasis B 1 Uhat),
      0 < sinThetaDist U Uhat ∧ sinThetaDist U Uhat = 4 / 5 ∧ sinThetaDist U Uhat < 1 ∧
      hU.isHermitian.eigenvalues₀ ⟨0, by decide⟩ -
        hUhat.isHermitian.eigenvalues₀ ⟨1, by decide⟩ = 1 ∧
      sinThetaDist U Uhat =
        spectralNorm ((B - A) * U) /
          (hU.isHermitian.eigenvalues₀ ⟨0, by decide⟩ -
            hUhat.isHermitian.eigenvalues₀ ⟨1, by decide⟩) ∧
      sinThetaDist U Uhat =
        spectralNorm (B - A) /
          (hU.isHermitian.eigenvalues₀ ⟨0, by decide⟩ -
            hUhat.isHermitian.eigenvalues₀ ⟨1, by decide⟩) := by
  intro U Uhat A B
  have hA : A.IsHermitian := by
    rw [Matrix.IsHermitian]; ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hB : B.IsHermitian := by
    rw [Matrix.IsHermitian]; ext i j
    simp [B, Matrix.conjTranspose_apply, Matrix.mul_apply, mul_comm]
  obtain ⟨hLamA0, hLamA1⟩ := eigenvalues₀_diag_fin_two (by norm_num : (0 : ℝ) ≤ 1) hA
  have hU : IsTopEigenvectorBasis A 1 U := by
    refine ⟨hA, ?_, ?_, ?_, ?_⟩
    · rw [isOrthonormalCols_iff]; ext i j; fin_cases i; fin_cases j
      simp [U, Matrix.mul_apply]
    · rintro _ ⟨v, rfl⟩
      refine ⟨v, ?_⟩
      ext i; fin_cases i <;> simp [A, U, toEuclideanLin_coord, Matrix.mulVec, dotProduct]
    · rintro _ _ _ ⟨v, rfl⟩
      have h0' : hA.eigenvalues₀ ⟨1 - 1, by decide⟩ = 1 := by simpa using hLamA0
      rw [h0', EuclideanSpace.norm_sq_eq, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [A, U, toEuclideanLin_coord, Matrix.mulVec, dotProduct, Real.norm_eq_abs, sq_abs]
    · intro hr y hy
      have h1' : hA.eigenvalues₀ ⟨1, hr⟩ = 0 := by
        simpa only [show (⟨1, hr⟩ : Fin (Fintype.card (Fin 2))) = 1 from Fin.ext (by simp)] using
          hLamA1
      have hy0 : y.ofLp 0 = 0 := by
        have horth := (Submodule.mem_orthogonal _ y).mp hy
          (U.toEuclideanLin (EuclideanSpace.single 0 1)) ⟨EuclideanSpace.single 0 1, rfl⟩
        simpa [U, PiLp.inner_apply, Fin.sum_univ_two, toEuclideanLin_coord, Matrix.mulVec,
          dotProduct, Fin.sum_univ_one] using horth
      rw [h1', zero_mul, PiLp.inner_apply, Fin.sum_univ_two]
      simp [A, toEuclideanLin_coord, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hy0]
  have hUhat_orth : Uhat.IsOrthonormalCols := by
    rw [isOrthonormalCols_iff]; ext i j; fin_cases i; fin_cases j
    simp [Uhat, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  let bFun : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun k ↦
    if k = 0 then WithLp.toLp 2 ![3 / 5, 4 / 5] else WithLp.toLp 2 ![-4 / 5, 3 / 5]
  have hb_orth : Orthonormal ℝ bFun := by
    rw [orthonormal_iff_ite]; intro i j
    fin_cases i <;> fin_cases j <;>
      simp [bFun, EuclideanSpace.norm_eq, PiLp.inner_apply, Fin.sum_univ_two] <;> norm_num
  let b2 : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    OrthonormalBasis.mk hb_orth (hb_orth.linearIndependent.span_eq_top_of_card_eq_finrank
      (by simp [finrank_euclideanSpace])).ge
  have hb2_apply (k : Fin 2) : b2 k = bFun k := by
    simp [b2, OrthonormalBasis.coe_mk]
  let idx2 : Fin (Fintype.card (Fin 2)) ≃ Fin 2 := finCongr (Fintype.card_fin 2)
  let b : OrthonormalBasis (Fin (Fintype.card (Fin 2))) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    b2.reindex idx2.symm
  let μB2 : Fin 2 → ℝ := fun k ↦ if k = 0 then 1 else 0
  have hb2_eig (k : Fin 2) : B.toEuclideanLin (b2 k) = (μB2 k) • b2 k := by
    rw [hb2_apply]; ext j
    fin_cases k <;> fin_cases j <;>
      simp [bFun, μB2, B, Uhat, Matrix.mulVec, dotProduct, Matrix.vecHead,
        Matrix.vecTail] <;> norm_num
  let μB : Fin (Fintype.card (Fin 2)) → ℝ := fun k ↦ μB2 (idx2 k)
  have hb_eig (k : Fin (Fintype.card (Fin 2))) : B.toEuclideanLin (b k) = (μB k) • b k := by
    simpa only [b, OrthonormalBasis.reindex_apply, Equiv.symm_symm, μB] using hb2_eig (idx2 k)
  have hanti2 : Antitone μB2 := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [μB2]
  have hanti : Antitone μB := fun i j hij ↦ hanti2 (show idx2 i ≤ idx2 j from hij)
  have hfunB := (isSymmetric_toEuclideanLin_iff.mpr hB).eigenvalues_eq_of_eigenbasis
    finrank_euclideanSpace b hanti hb_eig
  have hLamB0 : hB.eigenvalues₀ 0 = 1 := by
    have heq := congrFun hfunB 0
    have h0eq : (isSymmetric_toEuclideanLin_iff.mpr hB).eigenvalues finrank_euclideanSpace 0 =
        hB.eigenvalues₀ 0 := rfl
    rw [← h0eq, heq]
    simp [μB, μB2, idx2]
  have hLamB1 : hB.eigenvalues₀ 1 = 0 := by
    have heq := congrFun hfunB 1
    have h1eq : (isSymmetric_toEuclideanLin_iff.mpr hB).eigenvalues finrank_euclideanSpace 1 =
        hB.eigenvalues₀ 1 := rfl
    rw [← h1eq, heq]
    simp [μB, μB2, idx2]
  have hUhat : IsTopEigenvectorBasis B 1 Uhat := by
    refine ⟨hB, hUhat_orth, ?_, ?_, ?_⟩
    · rintro _ ⟨v, rfl⟩
      refine ⟨v, ?_⟩
      ext i; fin_cases i <;> simp [B, Uhat, toEuclideanLin_coord, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two] <;> ring
    · rintro _ _ _ ⟨v, rfl⟩
      have h0' : hB.eigenvalues₀ ⟨1 - 1, by decide⟩ = 1 := by simpa using hLamB0
      rw [h0', EuclideanSpace.norm_sq_eq, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [B, Uhat, toEuclideanLin_coord, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Real.norm_eq_abs]
      linarith [sq_abs (v.ofLp 0)]
    · intro hr y hy
      have h1' : hB.eigenvalues₀ ⟨1, hr⟩ = 0 := by
        simpa only [show (⟨1, hr⟩ : Fin (Fintype.card (Fin 2))) = 1 from Fin.ext (by simp)] using
          hLamB1
      have horth := (Submodule.mem_orthogonal _ y).mp hy
        (Uhat.toEuclideanLin (EuclideanSpace.single 0 1)) ⟨EuclideanSpace.single 0 1, rfl⟩
      have hdot : y.ofLp 0 * (3 / 5 : ℝ) + y.ofLp 1 * (4 / 5) = 0 := by
        simpa [Uhat, PiLp.inner_apply, Fin.sum_univ_two, toEuclideanLin_coord, Matrix.mulVec,
          dotProduct, Fin.sum_univ_one] using horth
      have hBy : B.toEuclideanLin y = 0 := by
        ext i; fin_cases i
        · simp [B, Uhat, toEuclideanLin_coord, Matrix.mulVec, dotProduct]
          linarith
        · simp [B, Uhat, toEuclideanLin_coord, Matrix.mulVec, dotProduct]
          linarith
      rw [h1', zero_mul, hBy, inner_zero_right]
  have hsin : sinThetaDist U Uhat = 4 / 5 := by
    have hU_orth : U.IsOrthonormalCols := hU.isOrthonormalCols
    have hsin_sq : sinThetaDist U Uhat ^ 2 = 16 / 25 := by
      rw [sinThetaDist_def, ← spectralNorm_transpose_mul_self]
      have h1sub : ((1 - U * Uᵀ) * Uhat)ᵀ * ((1 - U * Uᵀ) * Uhat) =
          diagonal (fun _ : Fin 1 ↦ (16 / 25 : ℝ)) := by
        ext i j; fin_cases i; fin_cases j
        simp [U, Uhat, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
      rw [h1sub, spectralNorm_diagonal_const]
      norm_num
    exact (sq_eq_sq₀ (sinThetaDist_nonneg U Uhat) (by norm_num)).mp
      (hsin_sq.trans (by norm_num))
  have hgap : hU.isHermitian.eigenvalues₀ ⟨0, by decide⟩ -
      hUhat.isHermitian.eigenvalues₀ ⟨1, by decide⟩ = 1 := by
    have hA0 : hU.isHermitian.eigenvalues₀ ⟨0, by decide⟩ = 1 := hLamA0
    have hB1 : hUhat.isHermitian.eigenvalues₀ ⟨1, by decide⟩ = 0 := hLamB1
    rw [hA0, hB1, sub_zero]
  have hproj_norm : spectralNorm ((B - A) * U) = 4 / 5 := by
    rw [spectralNorm_col_fin_two]
    have h0 : ((B - A) * U) 0 0 = -16 / 25 := by
      simp [A, B, U, Uhat, Matrix.mul_apply]; norm_num
    have h1 : ((B - A) * U) 1 0 = 12 / 25 := by
      simp [A, B, U, Uhat, Matrix.mul_apply]; norm_num
    rw [h0, h1]
    refine (sq_eq_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp ?_
    rw [Real.sq_sqrt (by positivity)]; norm_num
  have hspec_norm : spectralNorm (B - A) = 4 / 5 := by
    have hsq : spectralNorm (B - A) ^ 2 = 16 / 25 := by
      rw [← spectralNorm_transpose_mul_self]
      have hdiag : (B - A)ᵀ * (B - A) = diagonal (fun _ : Fin 2 ↦ (16 / 25 : ℝ)) := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [A, B, Uhat, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
      rw [hdiag, spectralNorm_diagonal_const]
      norm_num
    exact (sq_eq_sq₀ (spectralNorm_nonneg _) (by norm_num)).mp (hsq.trans (by norm_num))
  exact ⟨hU, hUhat, by rw [hsin]; norm_num, hsin, by rw [hsin]; norm_num, hgap,
    by rw [hsin, hproj_norm, hgap, div_one], by rw [hsin, hspec_norm, hgap, div_one]⟩

end Witnesses

end Matrix

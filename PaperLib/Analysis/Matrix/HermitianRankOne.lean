module

public import PaperLib.Optimization.Conic.HermitianSemidefinite
public import Mathlib.Analysis.Matrix.Spectrum

import PaperLib.Analysis.Matrix.RankOneProjection

/-!
# Rank-One Positive Semidefinite Hermitian Matrices and Trace Pairings

This module develops characterizations of rank-one `RCLike` and complex positive semidefinite
matrices, spectral outer-product representations, rank-one trace inner product formulas, and
Frobenius coercivity / positive-definite quadratic bounds:

1. **Rank-one PSD characterizations**:
   `Matrix.PosSemidef.exists_vecMulVec_self_star_of_rank_le_one`,
   `Matrix.PosSemidef.rank_le_one_iff_exists_vecMulVec_self_star`,
   `Matrix.PosSemidef.exists_vecMulVec_self_star_of_rank_eq_one`, and
   `Matrix.HermFrobenius.mem_hermPsdCone_rank_le_one_iff`.
2. **Trace pairings and coercivity**:
   `Matrix.PosSemidef.re_trace_pos_of_ne_zero`,
   `Matrix.hermTraceInner_vecMulVec_self_star_right`,
   `Matrix.hermTraceInner_vecMulVec_self_star_left`,
   `Matrix.PosSemidef.trace_re_pos_of_ne_zero`, and
   `Matrix.PosDef.exists_pos_mul_trace_le_hermTraceInner`.

## Main declarations

- `Matrix.PosSemidef.exists_vecMulVec_self_star_of_rank_le_one`
- `Matrix.PosSemidef.rank_le_one_iff_exists_vecMulVec_self_star`
- `Matrix.PosSemidef.exists_vecMulVec_self_star_of_rank_eq_one`
- `Matrix.PosSemidef.re_trace_pos_of_ne_zero`
- `Matrix.HermFrobenius.mem_hermPsdCone_rank_le_one_iff`
- `Matrix.hermTraceInner_vecMulVec_self_star_right`
- `Matrix.hermTraceInner_vecMulVec_self_star_left`
- `Matrix.PosSemidef.trace_re_pos_of_ne_zero`
- `Matrix.PosDef.exists_pos_mul_trace_le_hermTraceInner`
-/

public section

open scoped ComplexOrder MatrixOrder

namespace Matrix

section RankOnePSD

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n]

/-- A positive semidefinite matrix `M : Matrix n n 𝕜` with `M.rank ≤ 1` factors as a rank-one
outer product `Matrix.vecMulVec u (star u)` for some `u : n → 𝕜`. -/
theorem PosSemidef.exists_vecMulVec_self_star_of_rank_le_one
    {M : Matrix n n 𝕜} (hM : M.PosSemidef) (hrank : M.rank ≤ 1) :
    ∃ u : n → 𝕜, M = Matrix.vecMulVec u (star u) := by
  classical
  by_cases hM0 : M = 0
  · refine ⟨0, ?_⟩
    subst hM0
    ext i j
    simp
  have hcard : Fintype.card {i : n // hM.isHermitian.eigenvalues i ≠ 0} ≤ 1 := by
    rwa [← hM.isHermitian.rank_eq_card_non_zero_eigs]
  have hne_eig : ∃ i₀ : n, hM.isHermitian.eigenvalues i₀ ≠ 0 := by
    by_contra! hall
    apply hM0
    exact hM.isHermitian.eigenvalues_eq_zero_iff.mp (funext hall)
  obtain ⟨i₀, hi₀⟩ := hne_eig
  have heig_unique : ∀ i : n, hM.isHermitian.eigenvalues i ≠ 0 → i = i₀ := by
    intro i hi
    have hsub : Subsingleton {j : n // hM.isHermitian.eigenvalues j ≠ 0} :=
      Fintype.card_le_one_iff_subsingleton.mp hcard
    exact congrArg Subtype.val (hsub.elim ⟨i, hi⟩ ⟨i₀, hi₀⟩)
  have heig_nonneg : 0 ≤ hM.isHermitian.eigenvalues i₀ := hM.eigenvalues_nonneg i₀
  let s : ℝ := Real.sqrt (hM.isHermitian.eigenvalues i₀)
  let u : n → 𝕜 := (s : 𝕜) • (hM.isHermitian.eigenvectorBasis i₀ : n → 𝕜)
  refine ⟨u, ?_⟩
  let U : Matrix n n 𝕜 := (hM.isHermitian.eigenvectorUnitary : Matrix n n 𝕜)
  let V : Matrix n n 𝕜 := (star (hM.isHermitian.eigenvectorUnitary : Matrix n n 𝕜))
  let D : Matrix n n 𝕜 := Matrix.diagonal (RCLike.ofReal ∘ hM.isHermitian.eigenvalues)
  let DV : Matrix n n 𝕜 := D * V
  have hcol : ∀ j : n, U j i₀ = (hM.isHermitian.eigenvectorBasis i₀) j := fun j ↦
    hM.isHermitian.eigenvectorUnitary_apply j i₀
  have hUstar : ∀ j : n, V i₀ j = star ((hM.isHermitian.eigenvectorBasis i₀) j) := fun j ↦ by
    change star (U j i₀) = _
    rw [hcol j]
  have hspec : M = U * DV := by
    simpa [U, V, D, DV, Unitary.conjStarAlgAut_apply, Matrix.mul_assoc] using
      hM.isHermitian.spectral_theorem
  rw [hspec]
  ext j k
  rw [Matrix.mul_apply]
  have hDV (l k : n) : DV l k = RCLike.ofReal (hM.isHermitian.eigenvalues l) * V l k := by
    simp [DV, D, Matrix.mul_apply, Matrix.diagonal_apply]
  have hsum :
      (∑ l : n, U j l * DV l k) =
        U j i₀ * (RCLike.ofReal (hM.isHermitian.eigenvalues i₀) * V i₀ k) := by
    rw [← hDV i₀ k]
    exact Finset.sum_eq_single i₀
      (fun l _ hli₀ ↦ by
        have hl0 : hM.isHermitian.eigenvalues l = 0 := by
          by_contra hne
          exact hli₀ (heig_unique l hne)
        rw [hDV l k, hl0]
        simp)
      (fun hi₀_mem ↦ absurd (Finset.mem_univ i₀) hi₀_mem)
  rw [hsum, hcol j, hUstar k]
  simp only [Matrix.vecMulVec_apply, u, Pi.smul_apply, Pi.star_apply, smul_eq_mul,
    RCLike.star_def, map_mul]
  have hs_mul : (s : 𝕜) * star (s : 𝕜) = RCLike.ofReal (hM.isHermitian.eigenvalues i₀) := by
    have hsre : star (s : 𝕜) = (s : 𝕜) := by simp [RCLike.star_def]
    rw [hsre, ← RCLike.ofReal_mul, Real.mul_self_sqrt heig_nonneg]
  calc
    (hM.isHermitian.eigenvectorBasis i₀) j *
        (RCLike.ofReal (hM.isHermitian.eigenvalues i₀) *
          star ((hM.isHermitian.eigenvectorBasis i₀) k))
      = RCLike.ofReal (hM.isHermitian.eigenvalues i₀) *
          ((hM.isHermitian.eigenvectorBasis i₀) j *
            star ((hM.isHermitian.eigenvectorBasis i₀) k)) := by ring
    _ = ((s : 𝕜) * star (s : 𝕜)) *
          ((hM.isHermitian.eigenvectorBasis i₀) j *
            star ((hM.isHermitian.eigenvectorBasis i₀) k)) := by rw [hs_mul]
    _ = (s : 𝕜) * (hM.isHermitian.eigenvectorBasis i₀) j *
          (star (s : 𝕜) * star ((hM.isHermitian.eigenvectorBasis i₀) k)) := by ring
    _ = (s : 𝕜) * (hM.isHermitian.eigenvectorBasis i₀) j *
          (starRingEnd 𝕜 (s : 𝕜) * starRingEnd 𝕜 ((hM.isHermitian.eigenvectorBasis i₀) k)) := by
        simp [RCLike.star_def]

/-- A positive semidefinite matrix `M : Matrix n n 𝕜` has rank at most `1` if and only if
`M = Matrix.vecMulVec u (star u)` for some `u : n → 𝕜`. -/
theorem PosSemidef.rank_le_one_iff_exists_vecMulVec_self_star
    {M : Matrix n n 𝕜} (hM : M.PosSemidef) :
    M.rank ≤ 1 ↔ ∃ u : n → 𝕜, M = Matrix.vecMulVec u (star u) := by
  refine ⟨fun hrank ↦ hM.exists_vecMulVec_self_star_of_rank_le_one hrank, ?_⟩
  rintro ⟨u, rfl⟩
  exact Matrix.rank_vecMulVec_le u (star u)

/-- A positive semidefinite matrix `M : Matrix n n 𝕜` of exact rank `1` factors as
`Matrix.vecMulVec u (star u)` with `u ≠ 0`. -/
theorem PosSemidef.exists_vecMulVec_self_star_of_rank_eq_one
    {M : Matrix n n 𝕜} (hM : M.PosSemidef) (hrank : M.rank = 1) :
    ∃ u : n → 𝕜, u ≠ 0 ∧ M = Matrix.vecMulVec u (star u) := by
  obtain ⟨u, rfl⟩ := hM.exists_vecMulVec_self_star_of_rank_le_one hrank.le
  refine ⟨u, fun hu ↦ ?_, rfl⟩
  subst hu
  simp at hrank

/-- A nonzero positive semidefinite matrix has strictly positive trace real part. -/
private theorem PosSemidef.re_trace_pos_of_ne_zero {A : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hAne : A ≠ 0) : 0 < RCLike.re A.trace := by
  classical
  have htr_eq : RCLike.re A.trace = ∑ i : n, hA.isHermitian.eigenvalues i := by
    rw [hA.isHermitian.trace_eq_sum_eigenvalues]
    simp
  rw [htr_eq]
  have hex : ∃ i₀ : n, hA.isHermitian.eigenvalues i₀ ≠ 0 := by
    by_contra! hall
    exact hAne (hA.isHermitian.eigenvalues_eq_zero_iff.mp (funext hall))
  obtain ⟨i₀, hi₀⟩ := hex
  exact Finset.sum_pos' (fun i _ ↦ hA.eigenvalues_nonneg i)
    ⟨i₀, Finset.mem_univ i₀, (hA.eigenvalues_nonneg i₀).lt_of_ne' hi₀⟩

end RankOnePSD

section HermTrace

variable {n : Type*} [Fintype n]

/-- In `Matrix.HermFrobenius n`, an element `X` lies in `ProperCone.hermPsdCone n` with
`X.toMatrix.rank ≤ 1` if and only if `X = Matrix.HermFrobenius.outerSelf v` for some
`v : EuclideanSpace ℂ n`. -/
theorem HermFrobenius.mem_hermPsdCone_rank_le_one_iff {X : Matrix.HermFrobenius n} :
    (X ∈ ProperCone.hermPsdCone n ∧ X.toMatrix.rank ≤ 1) ↔
      ∃ v : EuclideanSpace ℂ n, X = Matrix.HermFrobenius.outerSelf v := by
  constructor
  · rintro ⟨hpsd, hrank⟩
    obtain ⟨u, hu⟩ := hpsd.exists_vecMulVec_self_star_of_rank_le_one hrank
    refine ⟨WithLp.toLp 2 u, Matrix.HermFrobenius.toMatrix_injective ?_⟩
    rw [Matrix.HermFrobenius.toMatrix_outerSelf, WithLp.ofLp_toLp, hu]
  · rintro ⟨v, rfl⟩
    refine ⟨Matrix.HermFrobenius.posSemidef_toMatrix_outerSelf v, ?_⟩
    rw [Matrix.HermFrobenius.toMatrix_outerSelf]
    exact Matrix.rank_vecMulVec_le v.ofLp (star v.ofLp)

/-- Exact evaluation of `Matrix.hermTraceInner A (Matrix.vecMulVec u (star u))`. -/
@[simp, grind =]
theorem hermTraceInner_vecMulVec_self_star_right (A : Matrix n n ℂ) (u : n → ℂ) :
    hermTraceInner A (Matrix.vecMulVec u (star u)) = (star u ⬝ᵥ (A *ᵥ u)).re := by
  rw [hermTraceInner_def]
  have htr : (A * Matrix.vecMulVec u (star u)).trace = star u ⬝ᵥ (A *ᵥ u) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
      dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [htr]

/-- Exact evaluation of `Matrix.hermTraceInner (Matrix.vecMulVec u (star u)) B`. -/
@[simp, grind =]
theorem hermTraceInner_vecMulVec_self_star_left (u : n → ℂ) (B : Matrix n n ℂ) :
    hermTraceInner (Matrix.vecMulVec u (star u)) B = (star u ⬝ᵥ (B *ᵥ u)).re := by
  rw [hermTraceInner_comm, hermTraceInner_vecMulVec_self_star_right]

/-- A nonzero complex positive semidefinite matrix has strictly positive trace real part. -/
theorem PosSemidef.trace_re_pos_of_ne_zero {A : Matrix n n ℂ}
    (hA : A.PosSemidef) (hAne : A ≠ 0) : 0 < A.trace.re :=
  hA.re_trace_pos_of_ne_zero hAne

/-- Uniform trace coercivity for a complex positive definite matrix `P`: there exists `c > 0`
such that `c * B.trace.re ≤ Matrix.hermTraceInner P B` for every positive semidefinite `B`. -/
theorem PosDef.exists_pos_mul_trace_le_hermTraceInner {P : Matrix n n ℂ} (hP : P.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ B : Matrix n n ℂ, B.PosSemidef → c * B.trace.re ≤ hermTraceInner P B := by
  classical
  by_cases hne : IsEmpty n
  · refine ⟨1, zero_lt_one, fun B _ ↦ ?_⟩
    simp [Matrix.trace, Matrix.hermTraceInner_def]
  have : Nonempty n := not_isEmpty_iff.mp hne
  let eigs : Finset ℝ := Finset.univ.image hP.isHermitian.eigenvalues
  have heigs_ne : eigs.Nonempty := Finset.univ_nonempty.image _
  let c : ℝ := eigs.min' heigs_ne
  have hc_pos : 0 < c := by
    obtain ⟨i₀, _, hi₀⟩ := Finset.mem_image.mp (Finset.min'_mem eigs heigs_ne)
    exact (hP.eigenvalues_pos i₀).trans_eq hi₀
  refine ⟨c, hc_pos, fun B hB ↦ ?_⟩
  have hP_ge : ((c : ℂ) • (1 : Matrix n n ℂ)) ≤ P := by
    rw [Matrix.le_iff]
    let U := hP.isHermitian.eigenvectorUnitary
    have hdiag_le (i : n) : c ≤ hP.isHermitian.eigenvalues i :=
      Finset.min'_le eigs _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    have hdiag :
        diagonal (fun i : n ↦ ((hP.isHermitian.eigenvalues i - c : ℝ) : ℂ)) =
          diagonal (RCLike.ofReal ∘ hP.isHermitian.eigenvalues) -
            ((c : ℂ) • (1 : Matrix n n ℂ)) := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    have hsub :
        P - ((c : ℂ) • (1 : Matrix n n ℂ)) =
          Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) U
            (diagonal fun i : n ↦ ((hP.isHermitian.eigenvalues i - c : ℝ) : ℂ)) := by
      rw [hdiag, map_sub, map_smul, map_one, ← hP.isHermitian.spectral_theorem]
    rw [hsub, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star]
    have hD :
        (diagonal fun i : n ↦ ((hP.isHermitian.eigenvalues i - c : ℝ) : ℂ)).PosSemidef :=
      Matrix.posSemidef_diagonal_iff.2 fun i ↦
        RCLike.ofReal_nonneg.mpr (sub_nonneg.mpr (hdiag_le i))
    exact hD.mul_mul_conjTranspose_same (U : Matrix n n ℂ)
  have hmono := hB.hermTraceInner_mono_right hP_ge
  have hsmul : ((c : ℂ) • (1 : Matrix n n ℂ)) = c • (1 : Matrix n n ℂ) := by
    ext i j
    simp [Complex.real_smul]
  rw [hsmul, hermTraceInner_comm B (c • 1), hermTraceInner_smul_left,
    hermTraceInner_def, Matrix.one_mul, hermTraceInner_comm B P] at hmono
  exact hmono

end HermTrace

end Matrix

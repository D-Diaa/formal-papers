module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Leading Spectral Projectors and Subspace Alignment

For real symmetric matrices `A : Matrix (Fin d) (Fin d) ℝ` with `hA : A.IsHermitian`, this module
develops the leading rank-`r` orthogonal spectral projector, its Loewner-order (spectral Markov)
bound, and subspace principal-angle and top-eigenspace alignment scores.

## Main declarations

- `Matrix.IsHermitian.sortedEigenvalue`, `Matrix.IsHermitian.sortedEigenvalue_def`,
  `Matrix.IsHermitian.sortedEigenvalue_antitone`: eigenvalues indexed in nonincreasing order
  on `Fin d`.
- `Matrix.IsHermitian.HasSpectralGap`, `Matrix.IsHermitian.hasSpectralGap_iff`: strict spectral
  separation between the `r`-th and `(r + 1)`-st eigenvalues (`λ_r < λ_{r-1}` in zero-based
  indexing).
- `Matrix.IsHermitian.leadingSpectralProj`, `Matrix.IsHermitian.leadingSpectralProj_def`,
  `Matrix.IsHermitian.leadingSpectralProj_zero`, `Matrix.IsHermitian.leadingSpectralProj_of_le`,
  `Matrix.IsHermitian.leadingSpectralProj_eq_sum`,
  `Matrix.IsHermitian.leadingSpectralProj_isHermitian`,
  `Matrix.IsHermitian.leadingSpectralProj_mul_self`,
  `Matrix.IsHermitian.leadingSpectralProj_posSemidef`,
  `Matrix.IsHermitian.one_sub_leadingSpectralProj_posSemidef`,
  `Matrix.IsHermitian.leadingSpectralProj_commute`,
  `Matrix.IsHermitian.leadingSpectralProj_mulVec_of_eigenvector_ge`,
  `Matrix.IsHermitian.leadingSpectralProj_mulVec_of_eigenvector_lt`,
  `Matrix.IsHermitian.leadingSpectralProj_unique`,
  `Matrix.IsHermitian.leadingSpectralProj_eq_of_eq`,
  `Matrix.IsHermitian.trace_leadingSpectralProj`: definition, algebraic/order properties,
  uniqueness, and trace of the leading orthogonal spectral projector.
- `Matrix.IsHermitian.sortedEigenvalue_smul_pos`, `Matrix.IsHermitian.hasSpectralGap_smul_pos`,
  `Matrix.IsHermitian.leadingSpectralProj_smul_pos`: positive scale equivariance and invariance.
- `Matrix.IsHermitian.smul_leadingSpectralProj_le`,
  `Matrix.IsHermitian.leadingSpectralProj_le_inv_smul`: spectral Markov / Loewner bound for
  positive semidefinite matrices.
- `Matrix.minSubspaceAlignment`, `Matrix.meanSubspaceAlignment`,
  `Matrix.minSubspaceAlignment_eq_min_eigenvalue`, `Matrix.minSubspaceAlignment_nonneg`,
  `Matrix.minSubspaceAlignment_le_meanSubspaceAlignment`, `Matrix.meanSubspaceAlignment_le_one`:
  minimum and mean squared-cosine subspace alignment scores.
- `Matrix.topEigenspaceAlignment`, `Matrix.topEigenspaceAlignment_eq_sInf_eigenvector`,
  `Matrix.topEigenspaceAlignment_nonneg`, `Matrix.topEigenspaceAlignment_le_one`,
  `Matrix.topEigenspaceAlignment_smul_pos`,
  `Matrix.topEigenspaceAlignment_eq_minSubspaceAlignment_rank_one`: worst-case top-eigenspace
  alignment and its coincidence with rank-one subspace alignment under a spectral gap.
-/

public section

open scoped Matrix

namespace Matrix

/-! ### Private spectral-expansion helpers -/

section PrivateHelpers

variable {d : ℕ}

private lemma dotProduct_eigenvectorBasis {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    (i j : Fin d) :
    (⇑(hA.eigenvectorBasis i) : Fin d → ℝ) ⬝ᵥ (⇑(hA.eigenvectorBasis j) : Fin d → ℝ) =
      if i = j then 1 else 0 := by
  have horth := orthonormal_iff_ite.mp hA.eigenvectorBasis.orthonormal i j
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at horth
  exact horth

private lemma dotProduct_eigenvectorBasis_self {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    (i : Fin d) :
    (⇑(hA.eigenvectorBasis i) : Fin d → ℝ) ⬝ᵥ (⇑(hA.eigenvectorBasis i) : Fin d → ℝ) = 1 := by
  rw [dotProduct_eigenvectorBasis hA i i]
  simp

private lemma sum_vecMulVec_eigenvectorBasis {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian) :
    ∑ i : Fin d,
      vecMulVec (⇑(hA.eigenvectorBasis i) : Fin d → ℝ)
        (⇑(hA.eigenvectorBasis i) : Fin d → ℝ) = 1 := by
  have hmul :
      (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) *
        star (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) = 1 :=
    Unitary.coe_mul_star_self hA.eigenvectorUnitary
  ext a b
  have h := congr_fun (congr_fun hmul a) b
  rw [Matrix.mul_apply] at h
  rw [Matrix.sum_apply]
  simpa [star_eq_conjTranspose, conjTranspose_apply, star_trivial,
    IsHermitian.eigenvectorUnitary_apply, vecMulVec_apply] using h

private lemma vecMulVec_self_mulVec (u x : Fin d → ℝ) :
    vecMulVec u u *ᵥ x = (u ⬝ᵥ x) • u := by
  ext a
  simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

private lemma dotProduct_vecMulVec_self_mulVec (u x : Fin d → ℝ) :
    x ⬝ᵥ (vecMulVec u u *ᵥ x) = (u ⬝ᵥ x) ^ 2 := by
  rw [vecMulVec_self_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_comm x u, sq]

private lemma vecMulVec_mul_vecMulVec_real (u w : Fin d → ℝ) :
    vecMulVec u u * vecMulVec w w = (u ⬝ᵥ w) • vecMulVec u w := by
  ext a b
  rw [Matrix.mul_apply, Matrix.smul_apply]
  simp only [vecMulVec_apply, smul_eq_mul, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private lemma mul_vecMulVec_self (A : Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℝ) :
    A * vecMulVec u u = vecMulVec (A *ᵥ u) u := by
  ext a b
  rw [Matrix.mul_apply]
  simp only [vecMulVec_apply, mulVec, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private lemma vecMulVec_self_mul (A : Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℝ) :
    vecMulVec u u * A = vecMulVec u (Aᵀ *ᵥ u) := by
  ext a b
  rw [Matrix.mul_apply]
  simp only [vecMulVec_apply, mulVec, dotProduct, transpose_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private lemma trace_vecMulVec_self (u : Fin d → ℝ) : (vecMulVec u u).trace = u ⬝ᵥ u := by
  simp [Matrix.trace, Matrix.diag, vecMulVec_apply, dotProduct]

private lemma sum_mulVec_eq {ι : Type*} (s : Finset ι) (M : ι → Matrix (Fin d) (Fin d) ℝ)
    (x : Fin d → ℝ) :
    (∑ i ∈ s, M i) *ᵥ x = ∑ i ∈ s, M i *ᵥ x := by
  ext a
  simp only [mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul, Finset.sum_apply]
  exact Finset.sum_comm

private lemma spectral_sum_vecMulVec {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian) :
    A = ∑ i : Fin d,
      hA.eigenvalues i •
        vecMulVec (⇑(hA.eigenvectorBasis i) : Fin d → ℝ)
          (⇑(hA.eigenvectorBasis i) : Fin d → ℝ) := by
  calc
    A = A * 1 := (Matrix.mul_one A).symm
    _ = A * ∑ i : Fin d,
          vecMulVec (⇑(hA.eigenvectorBasis i) : Fin d → ℝ)
            (⇑(hA.eigenvectorBasis i) : Fin d → ℝ) := by
          rw [sum_vecMulVec_eigenvectorBasis hA]
    _ = ∑ i : Fin d,
          A * vecMulVec (⇑(hA.eigenvectorBasis i) : Fin d → ℝ)
            (⇑(hA.eigenvectorBasis i) : Fin d → ℝ) := Finset.mul_sum _ _ _
    _ = ∑ i : Fin d,
          hA.eigenvalues i •
            vecMulVec (⇑(hA.eigenvectorBasis i) : Fin d → ℝ)
              (⇑(hA.eigenvectorBasis i) : Fin d → ℝ) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [mul_vecMulVec_self, hA.mulVec_eigenvectorBasis i]
          ext a b
          simp [vecMulVec_apply, mul_assoc]

private lemma eq_sum_eigenvectorBasis {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    (x : Fin d → ℝ) :
    x = ∑ i : Fin d,
      ((⇑(hA.eigenvectorBasis i) : Fin d → ℝ) ⬝ᵥ x) •
        (⇑(hA.eigenvectorBasis i) : Fin d → ℝ) := by
  calc
    x = (1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ x := (one_mulVec x).symm
    _ = (∑ i : Fin d,
          vecMulVec (⇑(hA.eigenvectorBasis i) : Fin d → ℝ)
            (⇑(hA.eigenvectorBasis i) : Fin d → ℝ)) *ᵥ x := by
          rw [sum_vecMulVec_eigenvectorBasis hA]
    _ = ∑ i : Fin d,
          ((⇑(hA.eigenvectorBasis i) : Fin d → ℝ) ⬝ᵥ x) •
            (⇑(hA.eigenvectorBasis i) : Fin d → ℝ) := by
          rw [sum_mulVec_eq]
          refine Finset.sum_congr rfl fun i _ => vecMulVec_self_mulVec _ x

private lemma dotProduct_self_eq_sum_eigenvectorBasis {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) (x : Fin d → ℝ) :
    x ⬝ᵥ x = ∑ i : Fin d, ((⇑(hA.eigenvectorBasis i) : Fin d → ℝ) ⬝ᵥ x) ^ 2 := by
  calc
    x ⬝ᵥ x = x ⬝ᵥ ((1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ x) := by rw [one_mulVec]
    _ = x ⬝ᵥ ((∑ i : Fin d,
          vecMulVec (⇑(hA.eigenvectorBasis i) : Fin d → ℝ)
            (⇑(hA.eigenvectorBasis i) : Fin d → ℝ)) *ᵥ x) := by
          rw [sum_vecMulVec_eigenvectorBasis hA]
    _ = ∑ i : Fin d,
          x ⬝ᵥ (vecMulVec (⇑(hA.eigenvectorBasis i) : Fin d → ℝ)
            (⇑(hA.eigenvectorBasis i) : Fin d → ℝ) *ᵥ x) := by
          rw [sum_mulVec_eq, dotProduct_sum]
    _ = ∑ i : Fin d, ((⇑(hA.eigenvectorBasis i) : Fin d → ℝ) ⬝ᵥ x) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => dotProduct_vecMulVec_self_mulVec _ x

private lemma dotProduct_mulVec_eq_sum_eigenvalues {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) (x : Fin d → ℝ) :
    x ⬝ᵥ (A *ᵥ x) =
      ∑ i : Fin d, hA.eigenvalues i * ((⇑(hA.eigenvectorBasis i) : Fin d → ℝ) ⬝ᵥ x) ^ 2 := by
  conv_lhs => rw [spectral_sum_vecMulVec hA]
  rw [sum_mulVec_eq, dotProduct_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_vecMulVec_self_mulVec]

private lemma isHermitian_sum_vecMulVec {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    (S : Finset (Fin d)) :
    (∑ i ∈ S,
      vecMulVec (⇑(hA.eigenvectorBasis i) : Fin d → ℝ)
        (⇑(hA.eigenvectorBasis i) : Fin d → ℝ)).IsHermitian := by
  rw [IsHermitian]
  ext a b
  rw [conjTranspose_apply, star_trivial, Matrix.sum_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [vecMulVec_apply, mul_comm]

private lemma sum_vecMulVec_mul_self {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    (S : Finset (Fin d)) :
    (∑ i ∈ S,
      vecMulVec (⇑(hA.eigenvectorBasis i) : Fin d → ℝ)
        (⇑(hA.eigenvectorBasis i) : Fin d → ℝ)) *
      (∑ j ∈ S,
        vecMulVec (⇑(hA.eigenvectorBasis j) : Fin d → ℝ)
          (⇑(hA.eigenvectorBasis j) : Fin d → ℝ)) =
      ∑ i ∈ S,
        vecMulVec (⇑(hA.eigenvectorBasis i) : Fin d → ℝ)
          (⇑(hA.eigenvectorBasis i) : Fin d → ℝ) := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mul_sum]
  have hterm :
      ∀ j ∈ S,
        vecMulVec (⇑(hA.eigenvectorBasis i) : Fin d → ℝ)
            (⇑(hA.eigenvectorBasis i) : Fin d → ℝ) *
          vecMulVec (⇑(hA.eigenvectorBasis j) : Fin d → ℝ)
            (⇑(hA.eigenvectorBasis j) : Fin d → ℝ) =
        if i = j then
          vecMulVec (⇑(hA.eigenvectorBasis i) : Fin d → ℝ)
            (⇑(hA.eigenvectorBasis i) : Fin d → ℝ)
        else 0 := by
    intro j _
    rw [vecMulVec_mul_vecMulVec_real, dotProduct_eigenvectorBasis hA i j]
    split_ifs with hij
    · subst hij; simp
    · simp
  rw [Finset.sum_congr rfl hterm]
  simp [hi]

private lemma posSemidef_sum_vecMulVec {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    (S : Finset (Fin d)) :
    (∑ i ∈ S,
      vecMulVec (⇑(hA.eigenvectorBasis i) : Fin d → ℝ)
        (⇑(hA.eigenvectorBasis i) : Fin d → ℝ)).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_sum_vecMulVec hA S, fun x => ?_⟩
  rw [star_trivial, sum_mulVec_eq, dotProduct_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [dotProduct_vecMulVec_self_mulVec]
  exact sq_nonneg _

private lemma one_sub_sum_vecMulVec {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    (S : Finset (Fin d)) :
    1 - ∑ i ∈ S,
      vecMulVec (⇑(hA.eigenvectorBasis i) : Fin d → ℝ)
        (⇑(hA.eigenvectorBasis i) : Fin d → ℝ) =
      ∑ i ∈ Sᶜ,
        vecMulVec (⇑(hA.eigenvectorBasis i) : Fin d → ℝ)
          (⇑(hA.eigenvectorBasis i) : Fin d → ℝ) := by
  have hadd :
      (∑ i ∈ S,
        vecMulVec (⇑(hA.eigenvectorBasis i) : Fin d → ℝ)
          (⇑(hA.eigenvectorBasis i) : Fin d → ℝ)) +
      (∑ i ∈ Sᶜ,
        vecMulVec (⇑(hA.eigenvectorBasis i) : Fin d → ℝ)
          (⇑(hA.eigenvectorBasis i) : Fin d → ℝ)) = 1 := by
    rw [Finset.sum_add_sum_compl, sum_vecMulVec_eigenvectorBasis hA]
  exact sub_eq_of_eq_add' hadd.symm

private lemma commute_sum_vecMulVec {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    (S : Finset (Fin d)) :
    A * (∑ i ∈ S,
      vecMulVec (⇑(hA.eigenvectorBasis i) : Fin d → ℝ)
        (⇑(hA.eigenvectorBasis i) : Fin d → ℝ)) =
      (∑ i ∈ S,
        vecMulVec (⇑(hA.eigenvectorBasis i) : Fin d → ℝ)
          (⇑(hA.eigenvectorBasis i) : Fin d → ℝ)) * A := by
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hAT : Aᵀ = A := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hA.eq
  rw [mul_vecMulVec_self, vecMulVec_self_mul, hAT, hA.mulVec_eigenvectorBasis i]
  ext a b
  simp [vecMulVec_apply, mul_assoc, mul_left_comm]

private noncomputable def eigenIndexEquiv (d : ℕ) : Fin d ≃ Fin d :=
  (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))).symm.trans
    (finCongr (Fintype.card_fin d))

private lemma eigenvalues_eq_eigenvalues₀_equiv {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) (i : Fin d) :
    hA.eigenvalues i = hA.eigenvalues₀ ((eigenIndexEquiv d i).cast (Fintype.card_fin d).symm) := by
  simp [IsHermitian.eigenvalues, eigenIndexEquiv]

private lemma isHermitian_transpose_mul_mul {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ)
    {P : Matrix (Fin d) (Fin d) ℝ} (hP : P.IsHermitian) :
    (Uᵀ * P * U).IsHermitian := by
  have hPT : Pᵀ = P := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hP.eq
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_mul,
    transpose_transpose, hPT, ← Matrix.mul_assoc]

private lemma dotProduct_mulVec_transpose_mul_mul {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ)
    (P : Matrix (Fin d) (Fin d) ℝ) (v : Fin r → ℝ) :
    (U *ᵥ v) ⬝ᵥ (P *ᵥ (U *ᵥ v)) = v ⬝ᵥ ((Uᵀ * P * U) *ᵥ v) := by
  calc
    (U *ᵥ v) ⬝ᵥ (P *ᵥ (U *ᵥ v)) = (P *ᵥ (U *ᵥ v)) ⬝ᵥ (U *ᵥ v) := dotProduct_comm _ _
    _ = ((P *ᵥ (U *ᵥ v)) ᵥ* U) ⬝ᵥ v := dotProduct_mulVec _ _ _
    _ = (Uᵀ *ᵥ (P *ᵥ (U *ᵥ v))) ⬝ᵥ v := by rw [← mulVec_transpose]
    _ = v ⬝ᵥ ((Uᵀ * P * U) *ᵥ v) := by
          rw [dotProduct_comm, mulVec_mulVec, mulVec_mulVec]

end PrivateHelpers

/-! ### Ordered eigenvalues and spectral gap -/

namespace IsHermitian

variable {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}

/-- The `k`-th eigenvalue of a real symmetric matrix `A` in nonincreasing order
`λ_0 ≥ λ_1 ≥ ⋯ ≥ λ_{d-1}`. -/
noncomputable def sortedEigenvalue (hA : A.IsHermitian) (k : Fin d) : ℝ :=
  hA.eigenvalues₀ (k.cast (Fintype.card_fin d).symm)

/-- Defining equation for `Matrix.IsHermitian.sortedEigenvalue`. -/
theorem sortedEigenvalue_def (hA : A.IsHermitian) (k : Fin d) :
    hA.sortedEigenvalue k = hA.eigenvalues₀ (k.cast (Fintype.card_fin d).symm) := by
  rfl

/-- The sorted eigenvalues of a real symmetric matrix are nonincreasing. -/
theorem sortedEigenvalue_antitone (hA : A.IsHermitian) : Antitone hA.sortedEigenvalue := by
  intro i j hij
  exact hA.eigenvalues₀_antitone hij

private lemma eigenvalues_eq_sortedEigenvalue (hA : A.IsHermitian) (i : Fin d) :
    hA.eigenvalues i = hA.sortedEigenvalue (eigenIndexEquiv d i) :=
  eigenvalues_eq_eigenvalues₀_equiv hA i

private lemma sortedEigenvalue_eq_eigenvalues (hA : A.IsHermitian) (k : Fin d) :
    hA.sortedEigenvalue k = hA.eigenvalues ((eigenIndexEquiv d).symm k) := by
  rw [eigenvalues_eq_sortedEigenvalue, Equiv.apply_symm_apply]

private lemma sortedEigenvalue_last_le_eigenvalues (hA : A.IsHermitian) (hd : 0 < d) (i : Fin d) :
    hA.sortedEigenvalue ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩ ≤ hA.eigenvalues i := by
  rw [eigenvalues_eq_sortedEigenvalue]
  exact hA.sortedEigenvalue_antitone (Nat.le_sub_one_of_lt (eigenIndexEquiv d i).isLt)

private lemma eigenvalues_le_sortedEigenvalue_zero (hA : A.IsHermitian) (hd : 0 < d) (i : Fin d) :
    hA.eigenvalues i ≤ hA.sortedEigenvalue ⟨0, hd⟩ := by
  rw [eigenvalues_eq_sortedEigenvalue]
  exact hA.sortedEigenvalue_antitone (Nat.zero_le _)

private lemma rayleigh_ge_sortedEigenvalue_last (hA : A.IsHermitian) (hd : 0 < d)
    (x : Fin d → ℝ) :
    hA.sortedEigenvalue ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x) := by
  rw [dotProduct_self_eq_sum_eigenvectorBasis hA, dotProduct_mulVec_eq_sum_eigenvalues hA,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  exact mul_le_mul_of_nonneg_right (hA.sortedEigenvalue_last_le_eigenvalues hd i) (sq_nonneg _)

private lemma rayleigh_le_sortedEigenvalue_zero (hA : A.IsHermitian) (hd : 0 < d)
    (x : Fin d → ℝ) :
    x ⬝ᵥ (A *ᵥ x) ≤ hA.sortedEigenvalue ⟨0, hd⟩ * (x ⬝ᵥ x) := by
  rw [dotProduct_self_eq_sum_eigenvectorBasis hA, dotProduct_mulVec_eq_sum_eigenvalues hA,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  exact mul_le_mul_of_nonneg_right (hA.eigenvalues_le_sortedEigenvalue_zero hd i) (sq_nonneg _)

/-- `hA.HasSpectralGap r` asserts that `0 < r < d` and there is a strict gap between the
`r`-th and `(r + 1)`-st largest eigenvalues (`λ_r < λ_{r-1}` in zero-based indexing). -/
def HasSpectralGap (hA : A.IsHermitian) (r : ℕ) : Prop :=
  ∃ (hr0 : 0 < r) (hrd : r < d),
    hA.sortedEigenvalue ⟨r, hrd⟩ <
      hA.sortedEigenvalue ⟨r - 1, Nat.lt_trans (Nat.sub_lt hr0 Nat.zero_lt_one) hrd⟩

/-- Characterization of `Matrix.IsHermitian.HasSpectralGap`. -/
theorem hasSpectralGap_iff (hA : A.IsHermitian) (r : ℕ) :
    hA.HasSpectralGap r ↔
      ∃ (hr0 : 0 < r) (hrd : r < d),
        hA.sortedEigenvalue ⟨r, hrd⟩ <
          hA.sortedEigenvalue ⟨r - 1, Nat.lt_trans (Nat.sub_lt hr0 Nat.zero_lt_one) hrd⟩ := by
  rfl

/-! ### Leading orthogonal spectral projector -/

/-- The leading rank-`r` orthogonal spectral projector of a real symmetric matrix `A`, defined as
`0` for `r = 0`, `1` for `d ≤ r`, and the sum of rank-one eigenprojectors for all eigenvalues
`≥ λ_{r-1}` when `0 < r < d`. Under `hA.HasSpectralGap r`, this projector has exact trace `r`
and is independent of the choice of eigenbasis. -/
noncomputable def leadingSpectralProj (hA : A.IsHermitian) (r : ℕ) : Matrix (Fin d) (Fin d) ℝ := by
  classical
  exact if h0 : r = 0 then 0
    else if hd : d ≤ r then 1
    else
      ∑ i ∈ Finset.univ.filter
        (fun i =>
          hA.sortedEigenvalue
            ⟨r - 1, Nat.lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero h0) Nat.zero_lt_one)
              (not_le.mp hd)⟩ ≤ hA.eigenvalues i),
        vecMulVec (⇑(hA.eigenvectorBasis i) : Fin d → ℝ)
          (⇑(hA.eigenvectorBasis i) : Fin d → ℝ)

/-- Defining equation for `Matrix.IsHermitian.leadingSpectralProj`. -/
theorem leadingSpectralProj_def (hA : A.IsHermitian) (r : ℕ) :
    hA.leadingSpectralProj r = by
      classical
      exact if h0 : r = 0 then 0
        else if hd : d ≤ r then 1
        else
          ∑ i ∈ Finset.univ.filter
            (fun i =>
              hA.sortedEigenvalue
                ⟨r - 1, Nat.lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero h0) Nat.zero_lt_one)
                  (not_le.mp hd)⟩ ≤ hA.eigenvalues i),
            vecMulVec (⇑(hA.eigenvectorBasis i) : Fin d → ℝ)
              (⇑(hA.eigenvectorBasis i) : Fin d → ℝ) := by
  rfl

/-- The rank-zero leading spectral projector is `0`. -/
@[simp]
theorem leadingSpectralProj_zero (hA : A.IsHermitian) : hA.leadingSpectralProj 0 = 0 := by
  classical
  rw [leadingSpectralProj_def]
  simp

/-- When `d ≤ r`, the leading spectral projector is the identity matrix. -/
theorem leadingSpectralProj_of_le (hA : A.IsHermitian) {r : ℕ} (hd : d ≤ r) :
    hA.leadingSpectralProj r = 1 := by
  classical
  rw [leadingSpectralProj_def]
  split_ifs with h0
  · subst h0
    have hd0 : d = 0 := Nat.eq_zero_of_le_zero hd
    subst hd0
    exact Subsingleton.elim _ _
  · rfl

/-- Explicit spectral-sum formula for `leadingSpectralProj` when `0 < r < d`. -/
theorem leadingSpectralProj_eq_sum (hA : A.IsHermitian) {r : ℕ} (hr0 : 0 < r) (hrd : r < d) :
    hA.leadingSpectralProj r = by
      classical
      exact ∑ i ∈ Finset.univ.filter
        (fun i =>
          hA.sortedEigenvalue ⟨r - 1, Nat.lt_trans (Nat.sub_lt hr0 Nat.zero_lt_one) hrd⟩ ≤
            hA.eigenvalues i),
        vecMulVec (⇑(hA.eigenvectorBasis i) : Fin d → ℝ)
          (⇑(hA.eigenvectorBasis i) : Fin d → ℝ) := by
  classical
  rw [leadingSpectralProj_def]
  have h0 : r ≠ 0 := hr0.ne'
  have hnd : ¬ d ≤ r := not_le.mpr hrd
  simp only [h0, ↓reduceDIte, hnd]

/-- The leading spectral projector is Hermitian (symmetric). -/
theorem leadingSpectralProj_isHermitian (hA : A.IsHermitian) (r : ℕ) :
    (hA.leadingSpectralProj r).IsHermitian := by
  by_cases h0 : r = 0
  · subst h0; rw [leadingSpectralProj_zero]; exact isHermitian_zero
  · by_cases hd : d ≤ r
    · rw [leadingSpectralProj_of_le hA hd]; exact isHermitian_one
    · rw [leadingSpectralProj_eq_sum hA (Nat.pos_of_ne_zero h0) (not_le.mp hd)]
      exact isHermitian_sum_vecMulVec hA _

/-- The leading spectral projector is idempotent (`P * P = P`). -/
theorem leadingSpectralProj_mul_self (hA : A.IsHermitian) (r : ℕ) :
    hA.leadingSpectralProj r * hA.leadingSpectralProj r = hA.leadingSpectralProj r := by
  by_cases h0 : r = 0
  · subst h0; simp
  · by_cases hd : d ≤ r
    · rw [leadingSpectralProj_of_le hA hd, Matrix.mul_one]
    · rw [leadingSpectralProj_eq_sum hA (Nat.pos_of_ne_zero h0) (not_le.mp hd)]
      exact sum_vecMulVec_mul_self hA _

/-- The leading spectral projector is positive semidefinite. -/
theorem leadingSpectralProj_posSemidef (hA : A.IsHermitian) (r : ℕ) :
    (hA.leadingSpectralProj r).PosSemidef := by
  by_cases h0 : r = 0
  · subst h0; rw [leadingSpectralProj_zero]; exact PosSemidef.zero
  · by_cases hd : d ≤ r
    · rw [leadingSpectralProj_of_le hA hd]; exact PosSemidef.one
    · rw [leadingSpectralProj_eq_sum hA (Nat.pos_of_ne_zero h0) (not_le.mp hd)]
      exact posSemidef_sum_vecMulVec hA _

/-- The complementary orthogonal projector `1 - P` is positive semidefinite. -/
theorem one_sub_leadingSpectralProj_posSemidef (hA : A.IsHermitian) (r : ℕ) :
    (1 - hA.leadingSpectralProj r).PosSemidef := by
  by_cases h0 : r = 0
  · subst h0; rw [leadingSpectralProj_zero, sub_zero]; exact PosSemidef.one
  · by_cases hd : d ≤ r
    · rw [leadingSpectralProj_of_le hA hd, sub_self]; exact PosSemidef.zero
    · rw [leadingSpectralProj_eq_sum hA (Nat.pos_of_ne_zero h0) (not_le.mp hd),
        one_sub_sum_vecMulVec hA]
      exact posSemidef_sum_vecMulVec hA _

/-- The leading spectral projector commutes with `A`. -/
theorem leadingSpectralProj_commute (hA : A.IsHermitian) (r : ℕ) :
    A * hA.leadingSpectralProj r = hA.leadingSpectralProj r * A := by
  by_cases h0 : r = 0
  · subst h0; simp
  · by_cases hd : d ≤ r
    · rw [leadingSpectralProj_of_le hA hd, Matrix.mul_one, Matrix.one_mul]
    · rw [leadingSpectralProj_eq_sum hA (Nat.pos_of_ne_zero h0) (not_le.mp hd)]
      exact commute_sum_vecMulVec hA _

private lemma dotProduct_eigenvectorBasis_eq_zero_of_ne (hA : A.IsHermitian) {v : Fin d → ℝ}
    {μ : ℝ} (hv : A *ᵥ v = μ • v) {i : Fin d} (hne : hA.eigenvalues i ≠ μ) :
    (⇑(hA.eigenvectorBasis i) : Fin d → ℝ) ⬝ᵥ v = 0 := by
  have hAT : Aᵀ = A := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hA.eq
  have h1 :
      (⇑(hA.eigenvectorBasis i) : Fin d → ℝ) ⬝ᵥ (A *ᵥ v) =
        μ * ((⇑(hA.eigenvectorBasis i) : Fin d → ℝ) ⬝ᵥ v) := by
    rw [hv, dotProduct_smul, smul_eq_mul]
  have h2 :
      (⇑(hA.eigenvectorBasis i) : Fin d → ℝ) ⬝ᵥ (A *ᵥ v) =
        hA.eigenvalues i * ((⇑(hA.eigenvectorBasis i) : Fin d → ℝ) ⬝ᵥ v) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hAT, hA.mulVec_eigenvectorBasis i,
      smul_dotProduct, smul_eq_mul]
  have hdiff :
      (hA.eigenvalues i - μ) * ((⇑(hA.eigenvectorBasis i) : Fin d → ℝ) ⬝ᵥ v) = 0 := by
    linarith
  exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne)

/-- Any eigenvector of `A` with eigenvalue `≥ λ_{r-1}` is fixed by `leadingSpectralProj r`. -/
theorem leadingSpectralProj_mulVec_of_eigenvector_ge (hA : A.IsHermitian) {r : ℕ}
    (hr0 : 0 < r) (hrd : r < d) {v : Fin d → ℝ} {μ : ℝ} (hv : A *ᵥ v = μ • v)
    (hμ : hA.sortedEigenvalue ⟨r - 1, Nat.lt_trans (Nat.sub_lt hr0 Nat.zero_lt_one) hrd⟩ ≤ μ) :
    hA.leadingSpectralProj r *ᵥ v = v := by
  classical
  rw [leadingSpectralProj_eq_sum hA hr0 hrd, sum_mulVec_eq]
  have hsum :
      ∑ i ∈ Finset.univ.filter
        (fun i =>
          hA.sortedEigenvalue ⟨r - 1, Nat.lt_trans (Nat.sub_lt hr0 Nat.zero_lt_one) hrd⟩ ≤
            hA.eigenvalues i),
        vecMulVec (⇑(hA.eigenvectorBasis i) : Fin d → ℝ)
          (⇑(hA.eigenvectorBasis i) : Fin d → ℝ) *ᵥ v =
      ∑ i : Fin d,
        ((⇑(hA.eigenvectorBasis i) : Fin d → ℝ) ⬝ᵥ v) •
          (⇑(hA.eigenvectorBasis i) : Fin d → ℝ) := by
    have hcongr :
        ∑ i ∈ Finset.univ.filter
          (fun i =>
            hA.sortedEigenvalue ⟨r - 1, Nat.lt_trans (Nat.sub_lt hr0 Nat.zero_lt_one) hrd⟩ ≤
              hA.eigenvalues i),
          vecMulVec (⇑(hA.eigenvectorBasis i) : Fin d → ℝ)
            (⇑(hA.eigenvectorBasis i) : Fin d → ℝ) *ᵥ v =
        ∑ i ∈ Finset.univ.filter
          (fun i =>
            hA.sortedEigenvalue ⟨r - 1, Nat.lt_trans (Nat.sub_lt hr0 Nat.zero_lt_one) hrd⟩ ≤
              hA.eigenvalues i),
          ((⇑(hA.eigenvectorBasis i) : Fin d → ℝ) ⬝ᵥ v) •
            (⇑(hA.eigenvectorBasis i) : Fin d → ℝ) :=
      Finset.sum_congr rfl fun i _ => vecMulVec_self_mulVec _ v
    rw [hcongr]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi
    rw [hA.dotProduct_eigenvectorBasis_eq_zero_of_ne hv (ne_of_lt (lt_of_lt_of_le hi hμ)),
      zero_smul]
  rw [hsum]
  exact (eq_sum_eigenvectorBasis hA v).symm

/-- Any eigenvector of `A` with eigenvalue `< λ_{r-1}` lies in the kernel of
`leadingSpectralProj r`. -/
theorem leadingSpectralProj_mulVec_of_eigenvector_lt (hA : A.IsHermitian) {r : ℕ}
    (hr0 : 0 < r) (hrd : r < d) {v : Fin d → ℝ} {μ : ℝ} (hv : A *ᵥ v = μ • v)
    (hμ : μ < hA.sortedEigenvalue ⟨r - 1, Nat.lt_trans (Nat.sub_lt hr0 Nat.zero_lt_one) hrd⟩) :
    hA.leadingSpectralProj r *ᵥ v = 0 := by
  classical
  rw [leadingSpectralProj_eq_sum hA hr0 hrd, sum_mulVec_eq]
  refine Finset.sum_eq_zero fun i hi => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  rw [vecMulVec_self_mulVec,
    hA.dotProduct_eigenvectorBasis_eq_zero_of_ne hv (ne_of_gt (lt_of_lt_of_le hμ hi)), zero_smul]

/-- Uniqueness of the leading spectral projector: any matrix acting as the identity on all
eigenvectors of `A` with eigenvalue `≥ λ_{r-1}` and annihilating all eigenvectors of `A` with
eigenvalue `< λ_{r-1}` coincides with `hA.leadingSpectralProj r`. -/
theorem leadingSpectralProj_unique (hA : A.IsHermitian) {r : ℕ} (hr0 : 0 < r) (hrd : r < d)
    {Q : Matrix (Fin d) (Fin d) ℝ}
    (hge : ∀ (v : Fin d → ℝ) (μ : ℝ), A *ᵥ v = μ • v →
      hA.sortedEigenvalue ⟨r - 1, Nat.lt_trans (Nat.sub_lt hr0 Nat.zero_lt_one) hrd⟩ ≤ μ →
      Q *ᵥ v = v)
    (hlt : ∀ (v : Fin d → ℝ) (μ : ℝ), A *ᵥ v = μ • v →
      μ < hA.sortedEigenvalue ⟨r - 1, Nat.lt_trans (Nat.sub_lt hr0 Nat.zero_lt_one) hrd⟩ →
      Q *ᵥ v = 0) :
    Q = hA.leadingSpectralProj r := by
  have hbasis : ∀ i : Fin d,
      Q *ᵥ (⇑(hA.eigenvectorBasis i) : Fin d → ℝ) =
        hA.leadingSpectralProj r *ᵥ (⇑(hA.eigenvectorBasis i) : Fin d → ℝ) := by
    intro i
    by_cases hle :
        hA.sortedEigenvalue ⟨r - 1, Nat.lt_trans (Nat.sub_lt hr0 Nat.zero_lt_one) hrd⟩ ≤
          hA.eigenvalues i
    · rw [hge _ _ (hA.mulVec_eigenvectorBasis i) hle,
        hA.leadingSpectralProj_mulVec_of_eigenvector_ge hr0 hrd (hA.mulVec_eigenvectorBasis i) hle]
    · have hlt' := lt_of_not_ge hle
      rw [hlt _ _ (hA.mulVec_eigenvectorBasis i) hlt',
        hA.leadingSpectralProj_mulVec_of_eigenvector_lt hr0 hrd (hA.mulVec_eigenvectorBasis i)
          hlt']
  have hmul : ∀ x : Fin d → ℝ, Q *ᵥ x = hA.leadingSpectralProj r *ᵥ x := by
    intro x
    rw [eq_sum_eigenvectorBasis hA x]
    simp only [mulVec_sum, mulVec_smul, hbasis]
  ext a b
  have h := congr_fun (hmul (Pi.single b 1)) a
  simpa [mulVec_single_one] using h

/-- Equality of matrices implies equality of their leading spectral projectors. -/
theorem leadingSpectralProj_eq_of_eq {B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hAB : A = B) (r : ℕ) :
    hA.leadingSpectralProj r = hB.leadingSpectralProj r := by
  subst hAB
  rfl

/-- Under a strict spectral gap at `r`, the leading spectral projector has trace `r`. -/
theorem trace_leadingSpectralProj (hA : A.IsHermitian) {r : ℕ} (hgap : hA.HasSpectralGap r) :
    (hA.leadingSpectralProj r).trace = r := by
  classical
  rcases hgap with ⟨hr0, hrd, hlt⟩
  rw [leadingSpectralProj_eq_sum hA hr0 hrd, Matrix.trace_sum]
  have htr :
      ∀ i ∈ Finset.univ.filter
        (fun i =>
          hA.sortedEigenvalue ⟨r - 1, Nat.lt_trans (Nat.sub_lt hr0 Nat.zero_lt_one) hrd⟩ ≤
            hA.eigenvalues i),
        (vecMulVec (⇑(hA.eigenvectorBasis i) : Fin d → ℝ)
          (⇑(hA.eigenvectorBasis i) : Fin d → ℝ)).trace = 1 := by
    intro i _
    rw [trace_vecMulVec_self, dotProduct_eigenvectorBasis_self hA i]
  rw [Finset.sum_congr rfl htr, Finset.sum_const, nsmul_eq_mul, mul_one]
  suffices hcard :
      (Finset.univ.filter
        (fun i =>
          hA.sortedEigenvalue ⟨r - 1, Nat.lt_trans (Nat.sub_lt hr0 Nat.zero_lt_one) hrd⟩ ≤
            hA.eigenvalues i)).card = r by
    exact_mod_cast hcard
  have hiff : ∀ i : Fin d,
      hA.sortedEigenvalue ⟨r - 1, Nat.lt_trans (Nat.sub_lt hr0 Nat.zero_lt_one) hrd⟩ ≤
        hA.eigenvalues i ↔ (eigenIndexEquiv d i : ℕ) < r := by
    intro i
    rw [hA.eigenvalues_eq_sortedEigenvalue i]
    constructor
    · intro hle
      by_contra hge
      have hle' : hA.sortedEigenvalue (eigenIndexEquiv d i) ≤ hA.sortedEigenvalue ⟨r, hrd⟩ :=
        hA.sortedEigenvalue_antitone (not_lt.mp hge)
      linarith
    · intro hlt_r
      exact hA.sortedEigenvalue_antitone (Nat.le_sub_one_of_lt hlt_r)
  have hfilt :
      Finset.univ.filter
        (fun i =>
          hA.sortedEigenvalue ⟨r - 1, Nat.lt_trans (Nat.sub_lt hr0 Nat.zero_lt_one) hrd⟩ ≤
            hA.eigenvalues i) =
      Finset.univ.filter (fun i : Fin d => (eigenIndexEquiv d i : ℕ) < r) := by
    ext i
    simp [hiff]
  rw [hfilt]
  have hbij :
      (Finset.univ.filter (fun i : Fin d => (eigenIndexEquiv d i : ℕ) < r)).card =
      (Finset.univ.filter (fun k : Fin d => (k : ℕ) < r)).card := by
    refine Finset.card_bij (fun i _ => eigenIndexEquiv d i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi
    · intro i₁ _ i₂ _ h
      exact (eigenIndexEquiv d).injective h
    · intro k hk
      refine ⟨(eigenIndexEquiv d).symm k, ?_, Equiv.apply_symm_apply _ _⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply] at hk ⊢
      exact hk
  rw [hbij]
  have hbij2 :
      (Finset.univ.filter (fun k : Fin d => (k : ℕ) < r)).card =
        (Finset.univ : Finset (Fin r)).card := by
    refine Finset.card_bij (fun k hk => ⟨k.val, (Finset.mem_filter.mp hk).2⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro k₁ _ k₂ _ h
      exact Fin.ext (congr_arg (Fin.val : Fin r → ℕ) h)
    · intro j _
      refine ⟨⟨j.val, lt_trans j.isLt hrd⟩, ?_, Fin.ext rfl⟩
      simp [j.isLt]
  rw [hbij2, Finset.card_univ, Fintype.card_fin]

/-! ### Positive scale invariance -/

/-- Positive scalar multiplication scales every sorted eigenvalue linearly. -/
theorem sortedEigenvalue_smul_pos (hA : A.IsHermitian) {c : ℝ} (hc : 0 < c) (k : Fin d) :
    (hA.smul (IsSelfAdjoint.all c)).sortedEigenvalue k = c * hA.sortedEigenvalue k := by
  let hcA : (c • A).IsHermitian := hA.smul (IsSelfAdjoint.all c)
  have hdiag :
      c • A =
        Unitary.conjStarAlgAut ℝ _ hA.eigenvectorUnitary
          (diagonal (fun i => c * hA.eigenvalues i)) := by
    conv_lhs => rw [hA.spectral_theorem]
    rw [← map_smul]
    congr 1
    ext i j
    simp [diagonal_apply, smul_eq_mul]
  have hchar :
      (c • A).charpoly = ∏ i : Fin d, (Polynomial.X - Polynomial.C (c * hA.eigenvalues i)) := by
    rw [hdiag, Unitary.conjStarAlgAut_apply, charpoly_mul_comm, ← mul_assoc]
    simp [charpoly_diagonal]
  have hroots :
      (c • A).charpoly.roots = Multiset.map (fun i => c * hA.eigenvalues i) Finset.univ.val := by
    rw [hchar, Polynomial.roots_prod]
    · simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
    · rw [Finset.prod_ne_zero_iff]
      intro i _
      exact Polynomial.X_sub_C_ne_zero _
  have hroots₀ :
      (c • A).charpoly.roots =
        Multiset.map (fun j => c * hA.eigenvalues₀ j) Finset.univ.val := by
    rw [hroots]
    have hcomp :
        (fun i : Fin d => c * hA.eigenvalues i) =
          (fun j : Fin (Fintype.card (Fin d)) => c * hA.eigenvalues₀ j) ∘
            (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))).symm := by
      ext i
      simp [IsHermitian.eigenvalues]
    rw [hcomp, ← Multiset.map_map]
    simp
  have hanti : Antitone (fun j => c * hA.eigenvalues₀ j) := fun i j hij =>
    mul_le_mul_of_nonneg_left (hA.eigenvalues₀_antitone hij) hc.le
  have hsort1 :
      ((c • A).charpoly.roots.map RCLike.re).sort (· ≥ ·) = List.ofFn hcA.eigenvalues₀ :=
    hcA.sort_roots_charpoly_eq_eigenvalues₀
  have hsort2 :
      ((c • A).charpoly.roots.map RCLike.re).sort (· ≥ ·) =
        List.ofFn (fun j => c * hA.eigenvalues₀ j) := by
    rw [hroots₀, Fin.univ_val_map, Multiset.map_coe, List.map_ofFn]
    simp only [Function.comp_def, RCLike.re_to_real, Multiset.coe_sort]
    apply List.mergeSort_of_pairwise
    simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
    exact hanti.sortedGE_ofFn
  have heq : hcA.eigenvalues₀ = fun j => c * hA.eigenvalues₀ j :=
    List.ofFn_inj.mp (hsort1.symm.trans hsort2)
  rw [sortedEigenvalue_def, sortedEigenvalue_def]
  exact congr_fun heq (k.cast (Fintype.card_fin d).symm)

/-- Positive scalar multiplication preserves the existence of a spectral gap at `r`. -/
theorem hasSpectralGap_smul_pos (hA : A.IsHermitian) {c : ℝ} (hc : 0 < c) (r : ℕ) :
    (hA.smul (IsSelfAdjoint.all c)).HasSpectralGap r ↔ hA.HasSpectralGap r := by
  simp only [hasSpectralGap_iff, hA.sortedEigenvalue_smul_pos hc, mul_lt_mul_iff_right₀ hc]

/-- Positive scalar multiplication leaves the leading spectral projector unchanged. -/
theorem leadingSpectralProj_smul_pos (hA : A.IsHermitian) {c : ℝ} (hc : 0 < c) (r : ℕ) :
    (hA.smul (IsSelfAdjoint.all c)).leadingSpectralProj r = hA.leadingSpectralProj r := by
  let hcA : (c • A).IsHermitian := hA.smul (IsSelfAdjoint.all c)
  by_cases h0 : r = 0
  · subst h0; simp
  · by_cases hd : d ≤ r
    · rw [leadingSpectralProj_of_le hcA hd, leadingSpectralProj_of_le hA hd]
    · have hr0 : 0 < r := Nat.pos_of_ne_zero h0
      have hrd : r < d := not_le.mp hd
      refine (hcA.leadingSpectralProj_unique hr0 hrd ?_ ?_).symm
      · intro v μ hv hμ
        have hvA : A *ᵥ v = (c⁻¹ * μ) • v := by
          have hsmul : c • (A *ᵥ v) = μ • v := by simpa [smul_mulVec] using hv
          have := congr_arg (fun w => c⁻¹ • w) hsmul
          simpa [smul_smul, hc.ne'] using this
        have hμA :
            hA.sortedEigenvalue ⟨r - 1, Nat.lt_trans (Nat.sub_lt hr0 Nat.zero_lt_one) hrd⟩ ≤
              c⁻¹ * μ := by
          rw [hA.sortedEigenvalue_smul_pos hc] at hμ
          exact (le_inv_mul_iff₀ hc).mpr hμ
        exact hA.leadingSpectralProj_mulVec_of_eigenvector_ge hr0 hrd hvA hμA
      · intro v μ hv hμ
        have hvA : A *ᵥ v = (c⁻¹ * μ) • v := by
          have hsmul : c • (A *ᵥ v) = μ • v := by simpa [smul_mulVec] using hv
          have := congr_arg (fun w => c⁻¹ • w) hsmul
          simpa [smul_smul, hc.ne'] using this
        have hμA :
            c⁻¹ * μ <
              hA.sortedEigenvalue ⟨r - 1, Nat.lt_trans (Nat.sub_lt hr0 Nat.zero_lt_one) hrd⟩ := by
          rw [hA.sortedEigenvalue_smul_pos hc] at hμ
          exact (inv_mul_lt_iff₀ hc).mpr hμ
        exact hA.leadingSpectralProj_mulVec_of_eigenvector_lt hr0 hrd hvA hμA

/-! ### Spectral Markov / Loewner bound -/

/-- **Spectral Markov (Loewner) inequality**: for positive semidefinite `A` and `0 < r < d`,
`λ_{r-1} P_r ⪯ A` in the Loewner order, i.e., `A - λ_{r-1} • P_r` is positive semidefinite. -/
theorem smul_leadingSpectralProj_le (hA : A.IsHermitian) (hA_psd : A.PosSemidef)
    {r : ℕ} (hr0 : 0 < r) (hrd : r < d) :
    (A - hA.sortedEigenvalue ⟨r - 1, Nat.lt_trans (Nat.sub_lt hr0 Nat.zero_lt_one) hrd⟩ •
      hA.leadingSpectralProj r).PosSemidef := by
  classical
  let lam := hA.sortedEigenvalue ⟨r - 1, Nat.lt_trans (Nat.sub_lt hr0 Nat.zero_lt_one) hrd⟩
  let S := Finset.univ.filter (fun i : Fin d => lam ≤ hA.eigenvalues i)
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨hA.sub ((hA.leadingSpectralProj_isHermitian r).smul (IsSelfAdjoint.all lam)), fun x => ?_⟩
  rw [star_trivial, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    dotProduct_mulVec_eq_sum_eigenvalues hA, leadingSpectralProj_eq_sum hA hr0 hrd,
    sum_mulVec_eq, dotProduct_sum]
  have hP :
      ∑ i ∈ S,
        x ⬝ᵥ (vecMulVec (⇑(hA.eigenvectorBasis i) : Fin d → ℝ)
          (⇑(hA.eigenvectorBasis i) : Fin d → ℝ) *ᵥ x) =
      ∑ i : Fin d,
        (if i ∈ S then (1 : ℝ) else 0) * ((⇑(hA.eigenvectorBasis i) : Fin d → ℝ) ⬝ᵥ x) ^ 2 := by
    trans ∑ i ∈ S, ((⇑(hA.eigenvectorBasis i) : Fin d → ℝ) ⬝ᵥ x) ^ 2
    · exact Finset.sum_congr rfl fun i _ => dotProduct_vecMulVec_self_mulVec _ x
    · rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : lam ≤ hA.eigenvalues i <;> simp [S, hi]
  change 0 ≤
    (∑ i : Fin d, hA.eigenvalues i * ((⇑(hA.eigenvectorBasis i) : Fin d → ℝ) ⬝ᵥ x) ^ 2) -
      lam * ∑ i ∈ S,
        x ⬝ᵥ (vecMulVec (⇑(hA.eigenvectorBasis i) : Fin d → ℝ)
          (⇑(hA.eigenvectorBasis i) : Fin d → ℝ) *ᵥ x)
  rw [hP, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun i _ => ?_
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte, one_mul]
    have hle : lam ≤ hA.eigenvalues i := (Finset.mem_filter.mp hi).2
    have hdiff : 0 ≤ (hA.eigenvalues i - lam) *
        ((⇑(hA.eigenvectorBasis i) : Fin d → ℝ) ⬝ᵥ x) ^ 2 :=
      mul_nonneg (sub_nonneg.mpr hle) (sq_nonneg _)
    linarith
  · simp only [hi, ↓reduceIte, zero_mul, mul_zero, sub_zero]
    exact mul_nonneg (hA_psd.eigenvalues_nonneg i) (sq_nonneg _)

/-- Scaled spectral Markov inequality: when `0 < λ_{r-1}`, `P_r ⪯ λ_{r-1}⁻¹ • A`. -/
theorem leadingSpectralProj_le_inv_smul (hA : A.IsHermitian) (hA_psd : A.PosSemidef)
    {r : ℕ} (hr0 : 0 < r) (hrd : r < d)
    (hpos : 0 < hA.sortedEigenvalue ⟨r - 1, Nat.lt_trans (Nat.sub_lt hr0 Nat.zero_lt_one) hrd⟩) :
    ((hA.sortedEigenvalue ⟨r - 1, Nat.lt_trans (Nat.sub_lt hr0 Nat.zero_lt_one) hrd⟩)⁻¹ • A -
      hA.leadingSpectralProj r).PosSemidef := by
  let lam := hA.sortedEigenvalue ⟨r - 1, Nat.lt_trans (Nat.sub_lt hr0 Nat.zero_lt_one) hrd⟩
  have hbase := hA.smul_leadingSpectralProj_le hA_psd hr0 hrd
  have hscaled := hbase.smul (inv_nonneg.mpr hpos.le)
  have heq :
      lam⁻¹ • (A - lam • hA.leadingSpectralProj r) = lam⁻¹ • A - hA.leadingSpectralProj r := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
  rwa [heq] at hscaled

end IsHermitian

/-! ### Subspace principal-angle alignment scores -/

section SubspaceAlignment

/-- Minimum squared-cosine subspace alignment score `inf_{‖v‖ = 1} (U v)ᵀ P (U v)`. -/
noncomputable def minSubspaceAlignment {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ)
    (P : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  sInf { t : ℝ | ∃ v : Fin r → ℝ, v ⬝ᵥ v = 1 ∧ t = (U *ᵥ v) ⬝ᵥ (P *ᵥ (U *ᵥ v)) }

/-- Defining equation for `Matrix.minSubspaceAlignment`. -/
theorem minSubspaceAlignment_def {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ)
    (P : Matrix (Fin d) (Fin d) ℝ) :
    minSubspaceAlignment U P =
      sInf { t : ℝ | ∃ v : Fin r → ℝ, v ⬝ᵥ v = 1 ∧ t = (U *ᵥ v) ⬝ᵥ (P *ᵥ (U *ᵥ v)) } := by
  rfl

/-- Mean squared-cosine subspace alignment score `r⁻¹ tr(Uᵀ P U)`. -/
noncomputable def meanSubspaceAlignment {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ)
    (P : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (r : ℝ)⁻¹ * (Uᵀ * P * U).trace

/-- Defining equation for `Matrix.meanSubspaceAlignment`. -/
theorem meanSubspaceAlignment_def {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ)
    (P : Matrix (Fin d) (Fin d) ℝ) :
    meanSubspaceAlignment U P = (r : ℝ)⁻¹ * (Uᵀ * P * U).trace := by
  rfl

/-- The minimum subspace alignment equals the smallest eigenvalue of `Uᵀ P U`. -/
theorem minSubspaceAlignment_eq_min_eigenvalue {d r : ℕ} (hr0 : 0 < r)
    (U : Matrix (Fin d) (Fin r) ℝ) {P : Matrix (Fin d) (Fin d) ℝ}
    (hUPU : (Uᵀ * P * U).IsHermitian) :
    minSubspaceAlignment U P =
      hUPU.sortedEigenvalue ⟨r - 1, Nat.sub_lt hr0 Nat.zero_lt_one⟩ := by
  rw [minSubspaceAlignment_def]
  refine IsLeast.csInf_eq ⟨?_, ?_⟩
  · let i₀ : Fin r := (eigenIndexEquiv r).symm ⟨r - 1, Nat.sub_lt hr0 Nat.zero_lt_one⟩
    refine ⟨⇑(hUPU.eigenvectorBasis i₀), dotProduct_eigenvectorBasis_self hUPU i₀, ?_⟩
    rw [dotProduct_mulVec_transpose_mul_mul, hUPU.mulVec_eigenvectorBasis i₀,
      dotProduct_smul, smul_eq_mul, dotProduct_eigenvectorBasis_self hUPU i₀,
      mul_one, hUPU.sortedEigenvalue_eq_eigenvalues]
  · rintro t ⟨v, hv, rfl⟩
    rw [dotProduct_mulVec_transpose_mul_mul]
    have hle := hUPU.rayleigh_ge_sortedEigenvalue_last hr0 v
    rw [hv, mul_one] at hle
    exact hle

/-- For positive semidefinite `P` and `0 < r`, the minimum subspace alignment is nonnegative. -/
theorem minSubspaceAlignment_nonneg {d r : ℕ} (hr0 : 0 < r)
    (U : Matrix (Fin d) (Fin r) ℝ) {P : Matrix (Fin d) (Fin d) ℝ} (hP : P.PosSemidef) :
    0 ≤ minSubspaceAlignment U P := by
  rw [minSubspaceAlignment_def]
  refine le_csInf ?_ ?_
  · refine ⟨(U *ᵥ Pi.single ⟨0, hr0⟩ 1) ⬝ᵥ (P *ᵥ (U *ᵥ Pi.single ⟨0, hr0⟩ 1)),
      Pi.single ⟨0, hr0⟩ 1, ?_, rfl⟩
    simp [dotProduct_single]
  · rintro t ⟨v, _, rfl⟩
    have h := hP.dotProduct_mulVec_nonneg (U *ᵥ v)
    simpa [star_trivial] using h

/-- For Hermitian `P` and `0 < r`, the minimum subspace alignment is at most the mean subspace
alignment. -/
theorem minSubspaceAlignment_le_meanSubspaceAlignment {d r : ℕ} (hr0 : 0 < r)
    (U : Matrix (Fin d) (Fin r) ℝ) {P : Matrix (Fin d) (Fin d) ℝ} (hP : P.IsHermitian) :
    minSubspaceAlignment U P ≤ meanSubspaceAlignment U P := by
  have hUPU : (Uᵀ * P * U).IsHermitian := isHermitian_transpose_mul_mul U hP
  rw [minSubspaceAlignment_eq_min_eigenvalue hr0 U hUPU, meanSubspaceAlignment_def,
    hUPU.trace_eq_sum_eigenvalues]
  have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr0
  let lam := hUPU.sortedEigenvalue ⟨r - 1, Nat.sub_lt hr0 Nat.zero_lt_one⟩
  have hsum : (r : ℝ) * lam ≤ ∑ i : Fin r, hUPU.eigenvalues i := by
    calc
      (r : ℝ) * lam = ∑ _i : Fin r, lam := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i : Fin r, hUPU.eigenvalues i :=
            Finset.sum_le_sum fun i _ => hUPU.sortedEigenvalue_last_le_eigenvalues hr0 i
  calc
    lam = (r : ℝ)⁻¹ * ((r : ℝ) * lam) := by
          rw [← mul_assoc, inv_mul_cancel₀ hrpos.ne', one_mul]
    _ ≤ (r : ℝ)⁻¹ * ∑ i : Fin r, hUPU.eigenvalues i :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hrpos.le)

/-- For an orthonormal frame `U` (`Uᵀ * U = 1`) and contraction `P` (`1 - P ⪰ 0`), the mean
subspace alignment is at most `1`. -/
theorem meanSubspaceAlignment_le_one {d r : ℕ} {U : Matrix (Fin d) (Fin r) ℝ}
    (hU : Uᵀ * U = 1) {P : Matrix (Fin d) (Fin d) ℝ} (h1P : (1 - P).PosSemidef) :
    meanSubspaceAlignment U P ≤ 1 := by
  rw [meanSubspaceAlignment_def]
  by_cases hr0 : r = 0
  · subst hr0; simp
  · have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr0)
    have hpsd : (Uᵀ * (1 - P) * U).PosSemidef := by
      simpa [conjTranspose_eq_transpose_of_trivial] using h1P.conjTranspose_mul_mul_same U
    have hsub : Uᵀ * (1 - P) * U = 1 - Uᵀ * P * U := by
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hU]
    have htr_nonneg : 0 ≤ (1 - Uᵀ * P * U).trace := by
      rw [← hsub, hpsd.isHermitian.trace_eq_sum_eigenvalues]
      exact Finset.sum_nonneg fun i _ => hpsd.eigenvalues_nonneg i
    have htr_le : (Uᵀ * P * U).trace ≤ (r : ℝ) := by
      rw [Matrix.trace_sub, trace_one, Fintype.card_fin] at htr_nonneg
      linarith
    calc
      (r : ℝ)⁻¹ * (Uᵀ * P * U).trace ≤ (r : ℝ)⁻¹ * (r : ℝ) :=
        mul_le_mul_of_nonneg_left htr_le (inv_nonneg.mpr hrpos.le)
      _ = 1 := inv_mul_cancel₀ hrpos.ne'

end SubspaceAlignment

/-! ### Top-eigenspace alignment -/

section TopEigenspaceAlignment

/-- Worst-case top-eigenspace alignment `A_top(A, P)`, defined as the infimum of `eᵀ P e` over
unit eigenvectors `e` of `A` maximizing the Rayleigh quotient `v ↦ vᵀ A v`. -/
noncomputable def topEigenspaceAlignment {d : ℕ} (A P : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  sInf { t : ℝ | ∃ e : Fin d → ℝ, e ⬝ᵥ e = 1 ∧
    (∀ v : Fin d → ℝ, v ⬝ᵥ v = 1 → v ⬝ᵥ (A *ᵥ v) ≤ e ⬝ᵥ (A *ᵥ e)) ∧
    A *ᵥ e = (e ⬝ᵥ (A *ᵥ e)) • e ∧ t = e ⬝ᵥ (P *ᵥ e) }

/-- Defining equation for `Matrix.topEigenspaceAlignment`. -/
theorem topEigenspaceAlignment_def {d : ℕ} (A P : Matrix (Fin d) (Fin d) ℝ) :
    topEigenspaceAlignment A P =
      sInf { t : ℝ | ∃ e : Fin d → ℝ, e ⬝ᵥ e = 1 ∧
        (∀ v : Fin d → ℝ, v ⬝ᵥ v = 1 → v ⬝ᵥ (A *ᵥ v) ≤ e ⬝ᵥ (A *ᵥ e)) ∧
        A *ᵥ e = (e ⬝ᵥ (A *ᵥ e)) • e ∧ t = e ⬝ᵥ (P *ᵥ e) } := by
  rfl

/-- For a real symmetric matrix `A` with `0 < d`, `topEigenspaceAlignment A P` is the infimum of
`eᵀ P e` over all unit eigenvectors of `A` with top eigenvalue `λ_0`. -/
theorem topEigenspaceAlignment_eq_sInf_eigenvector {d : ℕ} (hd : 0 < d)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian) (P : Matrix (Fin d) (Fin d) ℝ) :
    topEigenspaceAlignment A P =
      sInf { t : ℝ | ∃ e : Fin d → ℝ, e ⬝ᵥ e = 1 ∧
        A *ᵥ e = hA.sortedEigenvalue ⟨0, hd⟩ • e ∧ t = e ⬝ᵥ (P *ᵥ e) } := by
  rw [topEigenspaceAlignment_def]
  congr 1
  ext t
  constructor
  · rintro ⟨e, he, hmax, heig, rfl⟩
    refine ⟨e, he, ?_, rfl⟩
    have hle : e ⬝ᵥ (A *ᵥ e) ≤ hA.sortedEigenvalue ⟨0, hd⟩ := by
      have h := hA.rayleigh_le_sortedEigenvalue_zero hd e
      rwa [he, mul_one] at h
    have hge : hA.sortedEigenvalue ⟨0, hd⟩ ≤ e ⬝ᵥ (A *ᵥ e) := by
      let i₀ : Fin d := (eigenIndexEquiv d).symm ⟨0, hd⟩
      have hunit :
          (⇑(hA.eigenvectorBasis i₀) : Fin d → ℝ) ⬝ᵥ
            (⇑(hA.eigenvectorBasis i₀) : Fin d → ℝ) = 1 :=
        dotProduct_eigenvectorBasis_self hA i₀
      have hval :
          (⇑(hA.eigenvectorBasis i₀) : Fin d → ℝ) ⬝ᵥ
            (A *ᵥ (⇑(hA.eigenvectorBasis i₀) : Fin d → ℝ)) = hA.sortedEigenvalue ⟨0, hd⟩ := by
        rw [hA.mulVec_eigenvectorBasis i₀, dotProduct_smul, smul_eq_mul, hunit, mul_one,
          hA.sortedEigenvalue_eq_eigenvalues]
      simpa [hval] using hmax _ hunit
    have heq : e ⬝ᵥ (A *ᵥ e) = hA.sortedEigenvalue ⟨0, hd⟩ := le_antisymm hle hge
    rwa [heq] at heig
  · rintro ⟨e, he, heig, rfl⟩
    have hval : e ⬝ᵥ (A *ᵥ e) = hA.sortedEigenvalue ⟨0, hd⟩ := by
      rw [heig, dotProduct_smul, smul_eq_mul, he, mul_one]
    refine ⟨e, he, ?_, ?_, rfl⟩
    · intro v hv
      rw [hval]
      have h := hA.rayleigh_le_sortedEigenvalue_zero hd v
      rwa [hv, mul_one] at h
    · rwa [hval]

/-- For symmetric `A`, `0 < d`, and positive semidefinite `P`, `topEigenspaceAlignment A P ≥ 0`. -/
theorem topEigenspaceAlignment_nonneg {d : ℕ} (hd : 0 < d)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian) {P : Matrix (Fin d) (Fin d) ℝ}
    (hP : P.PosSemidef) :
    0 ≤ topEigenspaceAlignment A P := by
  rw [topEigenspaceAlignment_eq_sInf_eigenvector hd hA P]
  refine le_csInf ?_ ?_
  · let i₀ : Fin d := (eigenIndexEquiv d).symm ⟨0, hd⟩
    refine ⟨_, ⇑(hA.eigenvectorBasis i₀), dotProduct_eigenvectorBasis_self hA i₀, ?_, rfl⟩
    rw [hA.mulVec_eigenvectorBasis i₀, hA.sortedEigenvalue_eq_eigenvalues]
  · rintro t ⟨e, _, _, rfl⟩
    have h := hP.dotProduct_mulVec_nonneg e
    simpa [star_trivial] using h

/-- For symmetric `A`, `0 < d`, and contraction `P` (`1 - P ⪰ 0`),
`topEigenspaceAlignment A P ≤ 1`. -/
theorem topEigenspaceAlignment_le_one {d : ℕ} (hd : 0 < d)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian) {P : Matrix (Fin d) (Fin d) ℝ}
    (h1P : (1 - P).PosSemidef) :
    topEigenspaceAlignment A P ≤ 1 := by
  rw [topEigenspaceAlignment_eq_sInf_eigenvector hd hA P]
  have hP_herm : P.IsHermitian := by
    have h := isHermitian_one.sub h1P.isHermitian
    simpa using h
  have hbdd :
      BddBelow { t : ℝ | ∃ e : Fin d → ℝ, e ⬝ᵥ e = 1 ∧
        A *ᵥ e = hA.sortedEigenvalue ⟨0, hd⟩ • e ∧ t = e ⬝ᵥ (P *ᵥ e) } := by
    refine ⟨hP_herm.sortedEigenvalue ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩, ?_⟩
    rintro t ⟨e, he, _, rfl⟩
    have h := hP_herm.rayleigh_ge_sortedEigenvalue_last hd e
    rwa [he, mul_one] at h
  let i₀ : Fin d := (eigenIndexEquiv d).symm ⟨0, hd⟩
  let e₀ : Fin d → ℝ := ⇑(hA.eigenvectorBasis i₀)
  have he₀ : e₀ ⬝ᵥ e₀ = 1 := dotProduct_eigenvectorBasis_self hA i₀
  have hmem :
      e₀ ⬝ᵥ (P *ᵥ e₀) ∈ { t : ℝ | ∃ e : Fin d → ℝ, e ⬝ᵥ e = 1 ∧
        A *ᵥ e = hA.sortedEigenvalue ⟨0, hd⟩ • e ∧ t = e ⬝ᵥ (P *ᵥ e) } := by
    refine ⟨e₀, he₀, ?_, rfl⟩
    rw [hA.mulVec_eigenvectorBasis i₀, hA.sortedEigenvalue_eq_eigenvalues]
  have hle1 : e₀ ⬝ᵥ (P *ᵥ e₀) ≤ 1 := by
    have h0 : 0 ≤ e₀ ⬝ᵥ ((1 - P) *ᵥ e₀) := by
      simpa [star_trivial] using h1P.dotProduct_mulVec_nonneg e₀
    rw [sub_mulVec, one_mulVec, dotProduct_sub, he₀] at h0
    linarith
  exact (csInf_le hbdd hmem).trans hle1

/-- Positive scalar multiplication of `A` leaves `topEigenspaceAlignment A P` unchanged. -/
theorem topEigenspaceAlignment_smul_pos {d : ℕ} (A P : Matrix (Fin d) (Fin d) ℝ)
    {c : ℝ} (hc : 0 < c) :
    topEigenspaceAlignment (c • A) P = topEigenspaceAlignment A P := by
  rw [topEigenspaceAlignment_def, topEigenspaceAlignment_def]
  congr 1
  ext t
  constructor <;> rintro ⟨e, he, hmax, heig, rfl⟩
  · refine ⟨e, he, ?_, ?_, rfl⟩
    · intro v hv
      have h := hmax v hv
      simp only [smul_mulVec, dotProduct_smul, smul_eq_mul] at h
      exact (mul_le_mul_iff_right₀ hc).mp h
    · simp only [smul_mulVec, dotProduct_smul, smul_eq_mul, mul_smul] at heig
      exact (smul_right_inj hc.ne').mp heig
  · refine ⟨e, he, ?_, ?_, rfl⟩
    · intro v hv
      simp only [smul_mulVec, dotProduct_smul, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hmax v hv) hc.le
    · rw [smul_mulVec, dotProduct_smul, smul_eq_mul, mul_smul, ← heig]

/-- Under a strict top spectral gap (`hA.HasSpectralGap 1`), the top-eigenspace alignment against
a rank-one frame `U * Uᵀ` equals the rank-one minimum subspace alignment against
`hA.leadingSpectralProj 1`. -/
theorem topEigenspaceAlignment_eq_minSubspaceAlignment_rank_one {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian) (hgap : hA.HasSpectralGap 1)
    (U : Matrix (Fin d) (Fin 1) ℝ) :
    topEigenspaceAlignment A (U * Uᵀ) = minSubspaceAlignment U (hA.leadingSpectralProj 1) := by
  classical
  rcases hgap with ⟨hr0, hd1, hlt⟩
  have hd : 0 < d := Nat.lt_trans Nat.zero_lt_one hd1
  let i₀ : Fin d := (eigenIndexEquiv d).symm ⟨0, hd⟩
  let u₀ : Fin d → ℝ := ⇑(hA.eigenvectorBasis i₀)
  have hu₀_norm : u₀ ⬝ᵥ u₀ = 1 := dotProduct_eigenvectorBasis_self hA i₀
  have hu₀_eig : A *ᵥ u₀ = hA.sortedEigenvalue ⟨0, hd⟩ • u₀ := by
    rw [hA.mulVec_eigenvectorBasis i₀, hA.sortedEigenvalue_eq_eigenvalues]
  have hlt_ne : ∀ i : Fin d, i ≠ i₀ → hA.eigenvalues i < hA.sortedEigenvalue ⟨0, hd⟩ := by
    intro i hi
    have hval : 1 ≤ (eigenIndexEquiv d i : ℕ) := by
      by_contra h0
      have hv0 : (eigenIndexEquiv d i : ℕ) = 0 := by omega
      have hzero : eigenIndexEquiv d i = ⟨0, hd⟩ := Fin.ext hv0
      have : i = i₀ := by
        simpa [i₀] using congr_arg (eigenIndexEquiv d).symm hzero
      exact hi this
    have hle : hA.eigenvalues i ≤ hA.sortedEigenvalue ⟨1, hd1⟩ := by
      rw [hA.eigenvalues_eq_sortedEigenvalue i]
      exact hA.sortedEigenvalue_antitone hval
    exact lt_of_le_of_lt hle hlt
  have hproj1 : hA.leadingSpectralProj 1 = vecMulVec u₀ u₀ := by
    rw [hA.leadingSpectralProj_eq_sum hr0 hd1]
    have hfilt :
        Finset.univ.filter (fun i : Fin d => hA.sortedEigenvalue ⟨0, hd⟩ ≤ hA.eigenvalues i) =
          {i₀} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hle
        by_contra hne
        exact not_lt.mpr hle (hlt_ne i hne)
      · rintro rfl
        rw [hA.sortedEigenvalue_eq_eigenvalues]
    simpa [u₀] using congr_arg
      (fun s : Finset (Fin d) => ∑ i ∈ s,
        vecMulVec (⇑(hA.eigenvectorBasis i) : Fin d → ℝ)
          (⇑(hA.eigenvectorBasis i) : Fin d → ℝ)) hfilt
  let w : Fin d → ℝ := fun k => U k 0
  have hquad_U : ∀ e : Fin d → ℝ, e ⬝ᵥ ((U * Uᵀ) *ᵥ e) = (w ⬝ᵥ e) ^ 2 := by
    intro e
    have h1 : (U * Uᵀ) *ᵥ e = U *ᵥ (Uᵀ *ᵥ e) := (mulVec_mulVec _ _ _).symm
    rw [h1, dotProduct_mulVec, ← mulVec_transpose]
    simp only [dotProduct, Fin.sum_univ_one, mulVec, transpose_apply, sq, w]
  have htop : topEigenspaceAlignment A (U * Uᵀ) = (w ⬝ᵥ u₀) ^ 2 := by
    rw [topEigenspaceAlignment_eq_sInf_eigenvector hd hA (U * Uᵀ)]
    have hset :
        { t : ℝ | ∃ e : Fin d → ℝ, e ⬝ᵥ e = 1 ∧
          A *ᵥ e = hA.sortedEigenvalue ⟨0, hd⟩ • e ∧ t = e ⬝ᵥ ((U * Uᵀ) *ᵥ e) } =
        {(w ⬝ᵥ u₀) ^ 2} := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨e, he, heig, rfl⟩
        have he_eq : e = (u₀ ⬝ᵥ e) • u₀ := by
          have hexp := eq_sum_eigenvectorBasis hA e
          have hsingle :
              ∑ i : Fin d,
                ((⇑(hA.eigenvectorBasis i) : Fin d → ℝ) ⬝ᵥ e) •
                  (⇑(hA.eigenvectorBasis i) : Fin d → ℝ) =
              (u₀ ⬝ᵥ e) • u₀ := by
            rw [Finset.sum_eq_single i₀]
            · intro i _ hi
              rw [hA.dotProduct_eigenvectorBasis_eq_zero_of_ne heig (ne_of_lt (hlt_ne i hi)),
                zero_smul]
            · intro hi; exact absurd (Finset.mem_univ i₀) hi
          exact hexp.trans hsingle
        have hc_sq : (u₀ ⬝ᵥ e) ^ 2 = 1 := by
          have := congr_arg (fun x => x ⬝ᵥ x) he_eq
          simp only [he, dotProduct_smul, smul_dotProduct, smul_eq_mul, hu₀_norm, mul_one,
            ← sq] at this
          exact this.symm
        rw [hquad_U, he_eq, dotProduct_smul, smul_eq_mul, mul_pow, hc_sq, one_mul]
      · rintro rfl
        exact ⟨u₀, hu₀_norm, hu₀_eig, (hquad_U u₀).symm⟩
    rw [hset, csInf_singleton]
  have hmin : minSubspaceAlignment U (hA.leadingSpectralProj 1) = (w ⬝ᵥ u₀) ^ 2 := by
    rw [minSubspaceAlignment_def, hproj1]
    have hset :
        { t : ℝ | ∃ v : Fin 1 → ℝ, v ⬝ᵥ v = 1 ∧
          t = (U *ᵥ v) ⬝ᵥ (vecMulVec u₀ u₀ *ᵥ (U *ᵥ v)) } =
        {(w ⬝ᵥ u₀) ^ 2} := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨v, hv, rfl⟩
        rw [dotProduct_vecMulVec_self_mulVec]
        have hUv : U *ᵥ v = (v 0) • w := by
          ext k
          simp [mulVec, dotProduct, w, mul_comm]
        have hv_sq : (v 0) ^ 2 = 1 := by
          simpa [dotProduct, sq] using hv
        rw [hUv, dotProduct_smul, smul_eq_mul, mul_pow, hv_sq, one_mul, dotProduct_comm]
      · rintro rfl
        refine ⟨fun _ => 1, by simp [dotProduct], ?_⟩
        rw [dotProduct_vecMulVec_self_mulVec]
        have hU1 : U *ᵥ (fun _ => (1 : ℝ)) = w := by
          ext k
          simp [mulVec, dotProduct, w]
        rw [hU1, dotProduct_comm]
    rw [hset, csInf_singleton]
  rw [htop, hmin]

end TopEigenspaceAlignment

end Matrix

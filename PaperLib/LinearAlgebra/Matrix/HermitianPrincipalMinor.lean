module

public import PaperLib.LinearAlgebra.Matrix.HermitianLoewy
public import Mathlib.Analysis.Matrix.Spectrum

import PaperLib.LinearAlgebra.Charpoly.PrincipalMinor
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Principal Minor–Absolute Value Theorem for Complex Hermitian Idempotents

This module proves Villacis's Principal Minor–Absolute Value Theorem for complex Hermitian
idempotent matrices `P : Matrix ι ι ℂ` (`P.IsHermitian`, `IsIdempotentElem P`) and its canonical
bridge to subspaces `W : Submodule ℂ (EuclideanSpace ℂ ι)` via `Submodule.starProjectionMatrix`:

1. **Off-diagonal block rank invariance**: if two complex Hermitian idempotents `P₁, P₂` share all
   principal minors, then every principal block `P₁[S, S]` and `P₂[S, S]` has the same
   characteristic polynomial and eigenvalues; since
   `P[S, Sᶜ] * P[S, Sᶜ]ᴴ = P[S, S] * (1 - P[S, S])`, the off-diagonal bipartition blocks
   `P₁.offDiagBlock S` and `P₂.offDiagBlock S` have identical rank for every `S : Finset ι`.
2. **Rank-0 and rank-1 cut decomposition and range gluing**:
   - A rank-0 cut (`1 ≤ S.card < |ι|`) splits `P₁, P₂` into matching block-diagonal Hermitian
     idempotents on `S` and `Sᶜ`.
   - A rank-1 cut (`2 ≤ S.card ≤ |ι| - 2`) forces `Aₘ := Pₘ[S, S]` to have a unique eigenvalue
     `α ∈ (0, 1)` (the same `α` for `m = 1, 2`), factorizes `Xₘ := Pₘ[S, Sᶜ]` as `c · uₘ vₘᴴ` with
     `c = √(α (1 - α)) > 0`, `‖uₘ‖₂ = ‖vₘ‖₂ = 1`, `Aₘ uₘ = α uₘ`, `Bₘ vₘ = (1 - α) vₘ`, and yields
     strictly smaller Hermitian idempotents `P_{m,L}` on `S ⊕ Unit` and `P_{m,R}` on `Unit ⊕ Sᶜ`
     sharing all principal minors and gluing their ranges along `(1 - α) s = c t`.
   - When no cut of rank `≤ 1` exists, `P₁` is `3`-connected and the complex Hermitian Loewy
     theorem (`Matrix.IsHermitian.exists_unitary_diagonal_conj_or_map_star_of_principalMinor_eq`)
     produces a unitary phase diagonal relating `P₂` to `P₁` or `P₁.map (starRingEnd ℂ)`.

## Main declarations

* `Matrix.IsHermitian.rank_offDiag_eq_of_principalMinor_eq`
* `Matrix.IsHermitian.image_norm_range_mulVecLin_eq_of_principalMinor_eq`
* `Submodule.image_norm_eq_of_principalMinor_starProjectionMatrix_eq`
-/

public section

open scoped Matrix ComplexConjugate

namespace Matrix

/-! ### Off-diagonal block algebra and rank invariance for Hermitian idempotents -/

section OffDiagRank

private lemma eq_zero_of_rank_eq_zero {m n : Type*} [Fintype n]
    {A : Matrix m n ℂ} (h : A.rank = 0) : A = 0 := by
  classical
  have hbot : LinearMap.range A.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp h
  ext i j
  have hj : A *ᵥ Pi.single j 1 ∈ LinearMap.range A.mulVecLin := ⟨Pi.single j 1, rfl⟩
  rw [hbot, Submodule.mem_bot] at hj
  simpa [Matrix.mulVec_single] using congr_fun hj i

private lemma isHermitian_submatrix_val {ι : Type*} {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (S : Finset ι) : (H.submatrix (Subtype.val : S → ι) Subtype.val).IsHermitian := by
  ext i j
  have hij := congr_fun (congr_fun hH.eq i.1) j.1
  simpa only [Matrix.conjTranspose_apply, Matrix.submatrix_apply] using hij

private lemma charpoly_eq_of_forall_principalMinor_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hPM : ∀ S : Finset ι, A.principalMinor S = B.principalMinor S) :
    A.charpoly = B.charpoly := by
  ext k
  by_cases hk : k ≤ Fintype.card ι
  · have hsub : Fintype.card ι - (Fintype.card ι - k) = k := by omega
    rw [← hsub,
      Matrix.coeff_charpoly_sub_eq_neg_one_pow_mul_principalMinorSum A (by omega),
      Matrix.coeff_charpoly_sub_eq_neg_one_pow_mul_principalMinorSum B (by omega)]
    congr 1
    simp only [Matrix.principalMinorSum_def]
    exact Finset.sum_congr rfl fun S _ ↦ hPM S
  · have hdegA : A.charpoly.natDegree < k := by rw [Matrix.charpoly_natDegree_eq_dim]; omega
    have hdegB : B.charpoly.natDegree < k := by rw [Matrix.charpoly_natDegree_eq_dim]; omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdegA,
      Polynomial.coeff_eq_zero_of_natDegree_lt hdegB]

private lemma principalMinor_submatrix_val_eq {ι : Type*} [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hPM : ∀ T : Finset ι, A.principalMinor T = B.principalMinor T)
    (S : Finset ι) (T : Finset S) :
    (A.submatrix (Subtype.val : S → ι) Subtype.val).principalMinor T =
      (B.submatrix (Subtype.val : S → ι) Subtype.val).principalMinor T := by
  let U : Finset ι := T.image Subtype.val
  let e : T ≃ U :=
    { toFun := fun x ↦ ⟨x.1.1, Finset.mem_image_of_mem _ x.2⟩
      invFun := fun y ↦
        have hy : ∃ a ∈ T, a.1 = y.1 := Finset.mem_image.mp y.2
        ⟨hy.choose, hy.choose_spec.1⟩
      left_inv := fun x ↦ by
        apply Subtype.ext; apply Subtype.ext
        have hy : ∃ a ∈ T, a.1 = x.1.1 := Finset.mem_image.mp (Finset.mem_image_of_mem _ x.2)
        exact hy.choose_spec.2
      right_inv := fun y ↦ by
        apply Subtype.ext
        have hy : ∃ a ∈ T, a.1 = y.1 := Finset.mem_image.mp y.2
        exact hy.choose_spec.2 }
  have hrew : ∀ M : Matrix ι ι ℂ,
      (M.submatrix (Subtype.val : S → ι) Subtype.val).principalMinor T = M.principalMinor U := by
    intro M
    rw [Matrix.principalMinor_def, Matrix.principalMinor_def, ← Matrix.det_submatrix_equiv_self e]
    rfl
  rw [hrew A, hrew B, hPM U]

private lemma sum_split_finset {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (f : ι → ℂ) :
    (∑ k : ι, f k) = (∑ k : S, f k.1) + ∑ k : (Sᶜ : Finset ι), f k.1 := by
  rw [Finset.sum_coe_sort S f, Finset.sum_coe_sort (Sᶜ : Finset ι) f]
  exact (Finset.sum_add_sum_compl S f).symm

private lemma offDiagBlock_mul_conjTranspose {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hH : P.IsHermitian) (hId : IsIdempotentElem P) (S : Finset ι) :
    P.offDiagBlock S * (P.offDiagBlock S)ᴴ =
      P.submatrix (Subtype.val : S → ι) Subtype.val *
        (1 - P.submatrix (Subtype.val : S → ι) Subtype.val) := by
  let A : Matrix S S ℂ := P.submatrix Subtype.val Subtype.val
  change P.offDiagBlock S * (P.offDiagBlock S)ᴴ = A * (1 - A)
  have hP2 : P * P = P := hId
  ext i j
  have hsum : ∑ k : ι, P i.1 k * P k j.1 = P i.1 j.1 := by
    simpa [Matrix.mul_apply] using congr_fun (congr_fun hP2 i.1) j.1
  have hsplit := sum_split_finset S (fun k ↦ P i.1 k * P k j.1)
  have hL : (P.offDiagBlock S * (P.offDiagBlock S)ᴴ) i j =
      ∑ k : (Sᶜ : Finset ι), P i.1 k.1 * P k.1 j.1 := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.offDiagBlock_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk := congr_fun (congr_fun hH.eq k.1) j.1
    simp only [Matrix.conjTranspose_apply] at hk
    rw [hk]
  have hR : (A * (1 - A)) i j = P i.1 j.1 - ∑ k : S, P i.1 k.1 * P k.1 j.1 := by
    rw [mul_sub, mul_one, Matrix.sub_apply, Matrix.mul_apply]
    rfl
  rw [hL, hR]
  linear_combination hsum - hsplit

private lemma conjTranspose_mul_offDiagBlock {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hH : P.IsHermitian) (hId : IsIdempotentElem P) (S : Finset ι) :
    (P.offDiagBlock S)ᴴ * P.offDiagBlock S =
      P.submatrix (Subtype.val : (Sᶜ : Finset ι) → ι) Subtype.val *
        (1 - P.submatrix (Subtype.val : (Sᶜ : Finset ι) → ι) Subtype.val) := by
  let B : Matrix (Sᶜ : Finset ι) (Sᶜ : Finset ι) ℂ := P.submatrix Subtype.val Subtype.val
  change (P.offDiagBlock S)ᴴ * P.offDiagBlock S = B * (1 - B)
  have hP2 : P * P = P := hId
  ext i j
  have hsum : ∑ k : ι, P i.1 k * P k j.1 = P i.1 j.1 := by
    simpa [Matrix.mul_apply] using congr_fun (congr_fun hP2 i.1) j.1
  have hsplit := sum_split_finset S (fun k ↦ P i.1 k * P k j.1)
  have hL : ((P.offDiagBlock S)ᴴ * P.offDiagBlock S) i j =
      ∑ k : S, P i.1 k.1 * P k.1 j.1 := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.offDiagBlock_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk := congr_fun (congr_fun hH.eq i.1) k.1
    simp only [Matrix.conjTranspose_apply] at hk
    rw [hk]
  have hR : (B * (1 - B)) i j = P i.1 j.1 - ∑ k : (Sᶜ : Finset ι), P i.1 k.1 * P k.1 j.1 := by
    rw [mul_sub, mul_one, Matrix.sub_apply, Matrix.mul_apply]
    rfl
  rw [hL, hR]
  linear_combination hsum - hsplit

private lemma submatrix_mul_offDiagBlock_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hId : IsIdempotentElem P) (S : Finset ι) :
    P.submatrix (Subtype.val : S → ι) Subtype.val * P.offDiagBlock S +
      P.offDiagBlock S * P.submatrix (Subtype.val : (Sᶜ : Finset ι) → ι) Subtype.val =
      P.offDiagBlock S := by
  have hP2 : P * P = P := hId
  ext i j
  have hsum : ∑ k : ι, P i.1 k * P k j.1 = P i.1 j.1 := by
    simpa [Matrix.mul_apply] using congr_fun (congr_fun hP2 i.1) j.1
  have hsplit := sum_split_finset S (fun k ↦ P i.1 k * P k j.1)
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.offDiagBlock_apply]
  rw [← hsplit, hsum]

private lemma rank_mul_one_sub_eq_card {κ : Type*} [Fintype κ] [DecidableEq κ]
    {A : Matrix κ κ ℂ} (hA : A.IsHermitian) :
    (A * (1 - A)).rank =
      Fintype.card {i : κ // hA.eigenvalues i ≠ 0 ∧ hA.eigenvalues i ≠ 1} := by
  let U : Matrix.unitaryGroup κ ℂ := hA.eigenvectorUnitary
  let d : κ → ℂ := fun i ↦ ((hA.eigenvalues i * (1 - hA.eigenvalues i) : ℝ) : ℂ)
  have hspec : A = (U : Matrix κ κ ℂ) *
      diagonal (fun i ↦ (hA.eigenvalues i : ℂ)) * (U : Matrix κ κ ℂ)ᴴ := by
    have h := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    exact h
  have hU_mul : (U : Matrix κ κ ℂ)ᴴ * (U : Matrix κ κ ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp U.2
  have hU_mul' : (U : Matrix κ κ ℂ) * (U : Matrix κ κ ℂ)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp U.2
  have hdiag : A * (1 - A) = (U : Matrix κ κ ℂ) * diagonal d * (U : Matrix κ κ ℂ)ᴴ := by
    have h1 : 1 - A = (U : Matrix κ κ ℂ) *
        diagonal (fun i ↦ ((1 - hA.eigenvalues i : ℝ) : ℂ)) * (U : Matrix κ κ ℂ)ᴴ := by
      calc
        1 - A = (U : Matrix κ κ ℂ) * 1 * (U : Matrix κ κ ℂ)ᴴ -
            (U : Matrix κ κ ℂ) * diagonal (fun i ↦ (hA.eigenvalues i : ℂ)) *
              (U : Matrix κ κ ℂ)ᴴ := by rw [mul_one, hU_mul', ← hspec]
        _ = (U : Matrix κ κ ℂ) *
            (1 - diagonal (fun i ↦ (hA.eigenvalues i : ℂ))) * (U : Matrix κ κ ℂ)ᴴ := by
            rw [mul_sub, sub_mul]
        _ = _ := by
            congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
    calc
      A * (1 - A) = ((U : Matrix κ κ ℂ) * diagonal (fun i ↦ (hA.eigenvalues i : ℂ)) *
          (U : Matrix κ κ ℂ)ᴴ) *
          ((U : Matrix κ κ ℂ) * diagonal (fun i ↦ ((1 - hA.eigenvalues i : ℝ) : ℂ)) *
            (U : Matrix κ κ ℂ)ᴴ) := by rw [← hspec, h1]
      _ = (U : Matrix κ κ ℂ) * diagonal (fun i ↦ (hA.eigenvalues i : ℂ)) *
          ((U : Matrix κ κ ℂ)ᴴ * (U : Matrix κ κ ℂ)) *
          diagonal (fun i ↦ ((1 - hA.eigenvalues i : ℝ) : ℂ)) * (U : Matrix κ κ ℂ)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = (U : Matrix κ κ ℂ) *
          (diagonal (fun i ↦ (hA.eigenvalues i : ℂ)) *
            diagonal (fun i ↦ ((1 - hA.eigenvalues i : ℝ) : ℂ))) * (U : Matrix κ κ ℂ)ᴴ := by
          rw [hU_mul, mul_one]; simp only [Matrix.mul_assoc]
      _ = (U : Matrix κ κ ℂ) * diagonal d * (U : Matrix κ κ ℂ)ᴴ := by
          congr 2; rw [Matrix.diagonal_mul_diagonal]
          congr 1; ext i; simp [d]
  have hU_det : IsUnit (U : Matrix κ κ ℂ).det :=
    isUnit_iff_exists_inv.mpr ⟨((U : Matrix κ κ ℂ)ᴴ).det, by
      rw [← Matrix.det_mul, hU_mul', Matrix.det_one]⟩
  have hUh_det : IsUnit ((U : Matrix κ κ ℂ)ᴴ).det :=
    isUnit_iff_exists_inv.mpr ⟨(U : Matrix κ κ ℂ).det, by
      rw [← Matrix.det_mul, hU_mul, Matrix.det_one]⟩
  have hrank_eq : (A * (1 - A)).rank = (diagonal d).rank := by
    rw [hdiag, Matrix.rank_mul_eq_left_of_isUnit_det _ _ hUh_det,
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ hU_det]
  rw [hrank_eq, Matrix.rank_diagonal]
  refine Fintype.card_congr (Equiv.subtypeEquivRight fun i ↦ ?_)
  simp only [d, ne_eq, Complex.ofReal_eq_zero, mul_eq_zero, sub_eq_zero]
  tauto

/-- **Off-diagonal block rank invariance for Hermitian idempotents**: if two complex Hermitian
idempotents share all principal minors, then their off-diagonal bipartition blocks have equal
rank across every subset `S : Finset ι`. -/
theorem IsHermitian.rank_offDiag_eq_of_principalMinor_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P₁ P₂ : Matrix ι ι ℂ} (hH₁ : P₁.IsHermitian) (hH₂ : P₂.IsHermitian)
    (hId₁ : IsIdempotentElem P₁) (hId₂ : IsIdempotentElem P₂)
    (hPM : ∀ S : Finset ι, P₁.principalMinor S = P₂.principalMinor S)
    (S : Finset ι) :
    (P₁.offDiagBlock S).rank = (P₂.offDiagBlock S).rank := by
  open scoped ComplexOrder in
  let A₁ : Matrix S S ℂ := P₁.submatrix Subtype.val Subtype.val
  let A₂ : Matrix S S ℂ := P₂.submatrix Subtype.val Subtype.val
  have hA₁ : A₁.IsHermitian := isHermitian_submatrix_val hH₁ S
  have hA₂ : A₂.IsHermitian := isHermitian_submatrix_val hH₂ S
  have hchar : A₁.charpoly = A₂.charpoly :=
    charpoly_eq_of_forall_principalMinor_eq (principalMinor_submatrix_val_eq hPM S)
  have heig : hA₁.eigenvalues = hA₂.eigenvalues :=
    (hA₁.eigenvalues_eq_eigenvalues_iff hA₂).mpr hchar
  rw [← Matrix.rank_self_mul_conjTranspose (P₁.offDiagBlock S),
    ← Matrix.rank_self_mul_conjTranspose (P₂.offDiagBlock S),
    offDiagBlock_mul_conjTranspose hH₁ hId₁ S,
    offDiagBlock_mul_conjTranspose hH₂ hId₂ S,
    rank_mul_one_sub_eq_card hA₁, rank_mul_one_sub_eq_card hA₂, heig]

end OffDiagRank

/-! ### Entrywise-modulus image invariance and range characterization -/

section RangeNormAPI

private lemma mem_range_mulVecLin_iff_of_isIdempotentElem {ι : Type*} [Fintype ι]
    {P : Matrix ι ι ℂ} (hId : IsIdempotentElem P) (v : ι → ℂ) :
    v ∈ LinearMap.range P.mulVecLin ↔ P *ᵥ v = v := by
  constructor
  · rintro ⟨w, rfl⟩
    change P *ᵥ (P *ᵥ w) = P *ᵥ w
    rw [Matrix.mulVec_mulVec, hId.eq]
  · intro hv; exact ⟨v, hv⟩

private lemma conjTranspose_diagonal_eq {ι : Type*} [DecidableEq ι] (d : ι → ℂ) :
    (diagonal d)ᴴ = diagonal (star d) := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne _ (Ne.symm hij),
      Matrix.diagonal_apply_ne _ hij]

private lemma image_norm_range_eq_of_diagonal_unitary_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P₁ P₂ : Matrix ι ι ℂ} {d : ι → ℂ} (hd : ∀ i, ‖d i‖ = 1)
    (hconj : P₂ = diagonal d * P₁ * (diagonal d)ᴴ) :
    (fun v : ι → ℂ ↦ fun i ↦ ‖v i‖) '' (LinearMap.range P₁.mulVecLin : Set (ι → ℂ)) =
      (fun v : ι → ℂ ↦ fun i ↦ ‖v i‖) '' (LinearMap.range P₂.mulVecLin : Set (ι → ℂ)) := by
  have hd_mul : ∀ i, star (d i) * d i = 1 := fun i ↦ by
    rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hd i]; norm_num
  have hD_mul : (diagonal d)ᴴ * diagonal d = 1 := by
    rw [conjTranspose_diagonal_eq, Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j
    · subst hij; simpa [Matrix.diagonal_apply_eq] using hd_mul i
    · simp [hij]
  ext f
  constructor
  · rintro ⟨v, ⟨w, rfl⟩, rfl⟩
    refine ⟨diagonal d *ᵥ (P₁ *ᵥ w), ⟨diagonal d *ᵥ w, ?_⟩, ?_⟩
    · change P₂ *ᵥ (diagonal d *ᵥ w) = diagonal d *ᵥ (P₁ *ᵥ w)
      rw [hconj, Matrix.mulVec_mulVec, Matrix.mul_assoc (diagonal d * P₁), hD_mul, mul_one,
        Matrix.mulVec_mulVec]
    · ext i
      change ‖(diagonal d *ᵥ (P₁ *ᵥ w)) i‖ = ‖(P₁ *ᵥ w) i‖
      rw [Matrix.mulVec_diagonal, norm_mul, hd i, one_mul]
  · rintro ⟨v, ⟨w, rfl⟩, rfl⟩
    refine ⟨(diagonal d)ᴴ *ᵥ (P₂ *ᵥ w), ⟨(diagonal d)ᴴ *ᵥ w, ?_⟩, ?_⟩
    · change P₁ *ᵥ ((diagonal d)ᴴ *ᵥ w) = (diagonal d)ᴴ *ᵥ (P₂ *ᵥ w)
      rw [hconj, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        ← Matrix.mul_assoc (diagonal d)ᴴ, ← Matrix.mul_assoc (diagonal d)ᴴ, hD_mul, one_mul]
    · ext i
      change ‖((diagonal d)ᴴ *ᵥ (P₂ *ᵥ w)) i‖ = ‖(P₂ *ᵥ w) i‖
      rw [conjTranspose_diagonal_eq, Matrix.mulVec_diagonal]
      simp only [Pi.star_apply, norm_mul, norm_star, hd i, one_mul]

private lemma image_norm_range_eq_of_map_conj {ι : Type*} [Fintype ι] (P : Matrix ι ι ℂ) :
    (fun v : ι → ℂ ↦ fun i ↦ ‖v i‖) '' (LinearMap.range P.mulVecLin : Set (ι → ℂ)) =
      (fun v : ι → ℂ ↦ fun i ↦ ‖v i‖) ''
        (LinearMap.range (P.map (starRingEnd ℂ)).mulVecLin : Set (ι → ℂ)) := by
  have hstar_mulVec : ∀ w : ι → ℂ,
      (P.map (starRingEnd ℂ)) *ᵥ (fun i ↦ star (w i)) = fun i ↦ star ((P *ᵥ w) i) := by
    intro w; ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, RCLike.star_def, map_sum, map_mul]
  ext f
  constructor
  · rintro ⟨v, ⟨w, rfl⟩, rfl⟩
    refine ⟨fun i ↦ star ((P *ᵥ w) i), ⟨fun i ↦ star (w i), hstar_mulVec w⟩, ?_⟩
    ext i; exact norm_star _
  · rintro ⟨v, ⟨w, rfl⟩, rfl⟩
    refine ⟨fun i ↦ star (((P.map (starRingEnd ℂ)) *ᵥ w) i), ⟨fun i ↦ star (w i), ?_⟩, ?_⟩
    · change P *ᵥ (fun i ↦ star (w i)) = fun i ↦ star (((P.map (starRingEnd ℂ)) *ᵥ w) i)
      ext i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, RCLike.star_def, map_sum, map_mul,
        starRingEnd_self_apply]
    · ext i; exact norm_star _

end RangeNormAPI

/-! ### Rank-1 cut decomposition and gluing for Hermitian idempotents -/

section RankOneSplit

private lemma dotProduct_star_conjTranspose_mulVec {κ ι : Type*} [Fintype κ] [Fintype ι]
    (X : Matrix κ ι ℂ) (w : κ → ℂ) :
    dotProduct (star (Xᴴ *ᵥ w)) (Xᴴ *ᵥ w) = dotProduct (star w) ((X * Xᴴ) *ᵥ w) := by
  have h1 : dotProduct (star (Xᴴ *ᵥ w)) (Xᴴ *ᵥ w) =
      ∑ j : ι, ∑ a : κ, ∑ b : κ, star (w a) * X a j * star (X b j) * w b := by
    simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
      star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  have h2 : dotProduct (star w) ((X * Xᴴ) *ᵥ w) =
      ∑ a : κ, ∑ b : κ, ∑ j : ι, star (w a) * X a j * star (X b j) * w b := by
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h1, h2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm

private lemma dotProduct_star_mulVec_of_eq_zero {κ ι : Type*} [Fintype κ] [Fintype ι]
    {X : Matrix κ ι ℂ} {w : κ → ℂ} (h : dotProduct (star w) ((X * Xᴴ) *ᵥ w) = 0) :
    Xᴴ *ᵥ w = 0 := by
  have hnorm : ∑ j : ι, ‖(Xᴴ *ᵥ w) j‖ ^ 2 = 0 := by
    have hre : (dotProduct (star (Xᴴ *ᵥ w)) (Xᴴ *ᵥ w)).re = 0 := by
      rw [dotProduct_star_conjTranspose_mulVec, h, Complex.zero_re]
    rw [← hre]
    simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  ext j
  have hj0 : ‖(Xᴴ *ᵥ w) j‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ sq_nonneg _)).mp hnorm j (Finset.mem_univ j)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hj0)

private lemma rank_one_cut_factor {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hH : P.IsHermitian) (hId : IsIdempotentElem P) (S : Finset ι)
    (hrank : (P.offDiagBlock S).rank = 1) :
    let A : Matrix S S ℂ := P.submatrix Subtype.val Subtype.val
    let hA : A.IsHermitian := isHermitian_submatrix_val hH S
    ∃ (k : S),
      0 < hA.eigenvalues k ∧ hA.eigenvalues k < 1 ∧
      (∀ j : S, j ≠ k → hA.eigenvalues j = 0 ∨ hA.eigenvalues j = 1) ∧
      ∃ (u : S → ℂ) (v : (Sᶜ : Finset ι) → ℂ),
        let α := hA.eigenvalues k
        let c := Real.sqrt (α * (1 - α))
        dotProduct (star u) u = 1 ∧
        dotProduct (star v) v = 1 ∧
        A *ᵥ u = (α : ℂ) • u ∧
        P.submatrix (Subtype.val : (Sᶜ : Finset ι) → ι) Subtype.val *ᵥ v =
          ((1 - α : ℝ) : ℂ) • v ∧
        P.offDiagBlock S = (c : ℂ) • vecMulVec u (star v) := by
  open scoped ComplexOrder in
  intro A hA
  let B : Matrix (Sᶜ : Finset ι) (Sᶜ : Finset ι) ℂ := P.submatrix Subtype.val Subtype.val
  let X := P.offDiagBlock S
  have hXXh : X * Xᴴ = A * (1 - A) := offDiagBlock_mul_conjTranspose hH hId S
  have hcard1 : Fintype.card {i : S // hA.eigenvalues i ≠ 0 ∧ hA.eigenvalues i ≠ 1} = 1 := by
    rw [← rank_mul_one_sub_eq_card hA, ← hXXh, Matrix.rank_self_mul_conjTranspose, hrank]
  obtain ⟨⟨k, hk0, hk1⟩, hk_uniq⟩ := Fintype.card_eq_one_iff.mp hcard1
  have hother : ∀ j : S, j ≠ k → hA.eigenvalues j = 0 ∨ hA.eigenvalues j = 1 := by
    intro j hj; by_contra h; push Not at h
    exact hj (congrArg Subtype.val (hk_uniq ⟨j, h.1, h.2⟩))
  let e : OrthonormalBasis S ℂ (EuclideanSpace ℂ S) := hA.eigenvectorBasis
  have he_orth : ∀ i j : S, dotProduct (star ⇑(e i)) ⇑(e j) = if i = j then 1 else 0 := by
    intro i j
    have horth := (orthonormal_iff_ite.mp e.orthonormal) i j
    rw [EuclideanSpace.inner_eq_star_dotProduct] at horth
    simpa [dotProduct, Pi.star_apply, mul_comm] using horth
  have he_eig : ∀ i : S, A *ᵥ ⇑(e i) = (hA.eigenvalues i : ℂ) • ⇑(e i) := fun i ↦ by
    simpa [e, RCLike.real_smul_eq_coe_smul] using hA.mulVec_eigenvectorBasis i
  have hA1A_eig : ∀ i : S, (A * (1 - A)) *ᵥ ⇑(e i) =
      ((hA.eigenvalues i * (1 - hA.eigenvalues i) : ℝ) : ℂ) • ⇑(e i) := by
    intro i
    rw [mul_sub, mul_one, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, he_eig i,
      Matrix.mulVec_smul, he_eig i, smul_smul]
    ext r; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul,
      Complex.ofReal_sub, Complex.ofReal_one]; ring
  have hprod_pos : 0 < hA.eigenvalues k * (1 - hA.eigenvalues k) := by
    have hnn : 0 ≤ hA.eigenvalues k * (1 - hA.eigenvalues k) := by
      have hdot : dotProduct (star ⇑(e k)) ((X * Xᴴ) *ᵥ ⇑(e k)) =
          ((hA.eigenvalues k * (1 - hA.eigenvalues k) : ℝ) : ℂ) := by
        rw [hXXh, hA1A_eig k, dotProduct_smul, he_orth k k]
        simp
      have hre : (dotProduct (star ⇑(e k)) ((X * Xᴴ) *ᵥ ⇑(e k))).re =
          ∑ j : (Sᶜ : Finset ι), ‖(Xᴴ *ᵥ ⇑(e k)) j‖ ^ 2 := by
        rw [← dotProduct_star_conjTranspose_mulVec]
        simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.re_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      rw [hdot, Complex.ofReal_re] at hre
      rw [hre]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    exact lt_of_le_of_ne hnn (mul_ne_zero hk0 (sub_ne_zero.mpr (Ne.symm hk1))).symm
  have hα_pos : 0 < hA.eigenvalues k := by nlinarith
  have hα_lt1 : hA.eigenvalues k < 1 := by nlinarith
  let α : ℝ := hA.eigenvalues k
  let c : ℝ := Real.sqrt (α * (1 - α))
  have hc_pos : 0 < c := Real.sqrt_pos.mpr hprod_pos
  have hc_sq : c ^ 2 = α * (1 - α) := Real.sq_sqrt (le_of_lt hprod_pos)
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hc_pos)
  let u : S → ℂ := ⇑(e k)
  let v : (Sᶜ : Finset ι) → ℂ := ((c : ℂ)⁻¹) • (Xᴴ *ᵥ u)
  have hu_norm : dotProduct (star u) u = 1 := by simpa [u] using he_orth k k
  have hu_eig : A *ᵥ u = (α : ℂ) • u := he_eig k
  have hv_norm : dotProduct (star v) v = 1 := by
    have hdot_Xh : dotProduct (star (Xᴴ *ᵥ u)) (Xᴴ *ᵥ u) = ((c ^ 2 : ℝ) : ℂ) := by
      rw [dotProduct_star_conjTranspose_mulVec, hXXh, hA1A_eig k, dotProduct_smul, hu_norm,
        smul_eq_mul, mul_one, hc_sq]
    have hstar_v : star v = ((c : ℂ)⁻¹) • star (Xᴴ *ᵥ u) := by ext j; simp [v]
    rw [hstar_v, smul_dotProduct, dotProduct_smul, hdot_Xh, smul_eq_mul, smul_eq_mul]
    push_cast; field_simp [hc_ne]
  have hv_eig : B *ᵥ v = ((1 - α : ℝ) : ℂ) • v := by
    have hAB := submatrix_mul_offDiagBlock_add hId S
    have hABh : Xᴴ * A + B * Xᴴ = Xᴴ := by
      have := congrArg Matrix.conjTranspose hAB
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        (isHermitian_submatrix_val hH S).eq, (isHermitian_submatrix_val hH Sᶜ).eq] at this
      exact this
    have h1 : (Xᴴ * A + B * Xᴴ) *ᵥ u = Xᴴ *ᵥ u := congrArg (· *ᵥ u) hABh
    rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hu_eig,
      Matrix.mulVec_smul] at h1
    have h2 : B *ᵥ (Xᴴ *ᵥ u) = ((1 - α : ℝ) : ℂ) • (Xᴴ *ᵥ u) := by
      ext j
      have hj := congr_fun h1 j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sub,
        Complex.ofReal_one] at hj ⊢
      linear_combination hj
    change B *ᵥ (((c : ℂ)⁻¹) • (Xᴴ *ᵥ u)) = ((1 - α : ℝ) : ℂ) • (((c : ℂ)⁻¹) • (Xᴴ *ᵥ u))
    rw [Matrix.mulVec_smul, h2, smul_comm]
  have hXh_other : ∀ j : S, j ≠ k → Xᴴ *ᵥ ⇑(e j) = 0 := by
    intro j hj
    apply dotProduct_star_mulVec_of_eq_zero
    rw [hXXh, hA1A_eig j]
    rcases hother j hj with h0 | h1
    · simp [h0]
    · simp [h1]
  have hX_eq : X = (c : ℂ) • vecMulVec u (star v) := by
    suffices hXh : Xᴴ = ((c : ℂ) • vecMulVec u (star v))ᴴ by
      rw [← Matrix.conjTranspose_conjTranspose X, hXh, Matrix.conjTranspose_conjTranspose]
    have hmul_e : ∀ j : S,
        Xᴴ *ᵥ ⇑(e j) = ((c : ℂ) • vecMulVec u (star v))ᴴ *ᵥ ⇑(e j) := by
      intro j
      have hR : ((c : ℂ) • vecMulVec u (star v))ᴴ *ᵥ ⇑(e j) =
          ((c : ℂ) * dotProduct (star u) ⇑(e j)) • v := by
        ext r
        simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Matrix.smul_apply,
          Matrix.vecMulVec_apply, Pi.star_apply, Pi.smul_apply, smul_eq_mul,
          star_mul', Complex.star_def, Complex.conj_ofReal, starRingEnd_self_apply]
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ ↦ by ring
      rw [hR, he_orth k j]
      by_cases hjk : k = j
      · subst hjk
        simp only [↓reduceIte, mul_one]
        change Xᴴ *ᵥ u = (c : ℂ) • (((c : ℂ)⁻¹) • (Xᴴ *ᵥ u))
        rw [smul_smul, mul_inv_cancel₀ hc_ne, one_smul]
      · simp only [hjk, ↓reduceIte, mul_zero, zero_smul]
        exact hXh_other j (Ne.symm hjk)
    have hmul_all : ∀ w : S → ℂ,
        Xᴴ *ᵥ w = ((c : ℂ) • vecMulVec u (star v))ᴴ *ᵥ w := by
      intro w
      let wE : EuclideanSpace ℂ S := (WithLp.equiv 2 (S → ℂ)).symm w
      have hrepr := e.sum_repr' wE
      have hw : w = ∑ j : S, (inner ℂ (e j) wE) • ⇑(e j) := by
        ext r
        have hr := congr_fun (congrArg (WithLp.equiv 2 (S → ℂ)) hrepr) r
        simpa [wE] using hr.symm
      rw [hw]; simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, hmul_e]
    ext r s
    have h1 := congr_fun (hmul_all (Pi.single s 1)) r
    simpa [Matrix.mulVec_single_one, Matrix.vecMulVec_apply, mul_comm] using h1
  exact ⟨k, hα_pos, hα_lt1, hother, u, v, hu_norm, hv_norm, hu_eig, hv_eig, hX_eq⟩

private noncomputable def leftSplitMatrix {ι : Type*} {S : Finset ι}
    (A : Matrix S S ℂ) (u : S → ℂ) (α c : ℝ) : Matrix (S ⊕ Unit) (S ⊕ Unit) ℂ :=
  fromBlocks A (Matrix.of fun i (_ : Unit) ↦ (c : ℂ) * u i)
    (Matrix.of fun (_ : Unit) j ↦ (c : ℂ) * star (u j))
    (diagonal fun _ : Unit ↦ ((1 - α : ℝ) : ℂ))

private noncomputable def rightSplitMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Finset ι}
    (B : Matrix (Sᶜ : Finset ι) (Sᶜ : Finset ι) ℂ) (v : (Sᶜ : Finset ι) → ℂ) (α c : ℝ) :
    Matrix (Unit ⊕ (Sᶜ : Finset ι)) (Unit ⊕ (Sᶜ : Finset ι)) ℂ :=
  fromBlocks (diagonal fun _ : Unit ↦ (α : ℂ))
    (Matrix.of fun (_ : Unit) j ↦ (c : ℂ) * star (v j))
    (Matrix.of fun i (_ : Unit) ↦ (c : ℂ) * v i) B

private lemma star_vecMul_of_isHermitian_eig {κ : Type*} [Fintype κ]
    {A : Matrix κ κ ℂ} (hA : A.IsHermitian) {u : κ → ℂ} {α : ℝ}
    (hu_eig : A *ᵥ u = (α : ℂ) • u) : (star u) ᵥ* A = (α : ℂ) • star u := by
  ext j
  have h1 := congr_fun (congrArg star hu_eig) j
  simp only [Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul',
    Complex.star_def, Complex.conj_ofReal] at h1
  change (star u ᵥ* A) j = (α : ℂ) * (starRingEnd ℂ) (u j)
  rw [← h1]
  simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Pi.star_apply, map_sum, map_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hij : A i j = (starRingEnd ℂ) (A j i) := by
    have h := congr_fun (congr_fun hA.eq i) j
    simpa [Matrix.conjTranspose_apply, Complex.star_def] using h.symm
  rw [hij, mul_comm, Complex.star_def]

private lemma isHermitian_leftSplitMatrix {ι : Type*} {S : Finset ι}
    {A : Matrix S S ℂ} (hA : A.IsHermitian) (u : S → ℂ) (α c : ℝ) :
    (leftSplitMatrix A u α c).IsHermitian := by
  ext x y; rcases x with i | ⟨⟩ <;> rcases y with j | ⟨⟩
  · have hij := congr_fun (congr_fun hA.eq i) j
    simpa [leftSplitMatrix, Matrix.conjTranspose_apply] using hij
  · simp [leftSplitMatrix, Matrix.conjTranspose_apply]
  · simp [leftSplitMatrix, Matrix.conjTranspose_apply]
  · simp [leftSplitMatrix, Matrix.conjTranspose_apply]

private lemma isHermitian_rightSplitMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Finset ι}
    {B : Matrix (Sᶜ : Finset ι) (Sᶜ : Finset ι) ℂ} (hB : B.IsHermitian)
    (v : (Sᶜ : Finset ι) → ℂ) (α c : ℝ) :
    (rightSplitMatrix B v α c).IsHermitian := by
  ext x y; rcases x with ⟨⟩ | i <;> rcases y with ⟨⟩ | j
  · simp [rightSplitMatrix, Matrix.conjTranspose_apply]
  · simp [rightSplitMatrix, Matrix.conjTranspose_apply]
  · simp [rightSplitMatrix, Matrix.conjTranspose_apply]
  · have hij := congr_fun (congr_fun hB.eq i) j
    simpa [rightSplitMatrix, Matrix.conjTranspose_apply] using hij

private lemma isIdempotentElem_leftSplitMatrix {ι : Type*} [DecidableEq ι] {S : Finset ι}
    {A : Matrix S S ℂ} (hA : A.IsHermitian) {u : S → ℂ} {α c : ℝ}
    (hc : c ^ 2 = α * (1 - α))
    (hu_norm : dotProduct (star u) u = 1)
    (hu_eig : A *ᵥ u = (α : ℂ) • u)
    (hA2 : A * (1 - A) = ((c ^ 2 : ℝ) : ℂ) • vecMulVec u (star u)) :
    IsIdempotentElem (leftSplitMatrix A u α c) := by
  change leftSplitMatrix A u α c * leftSplitMatrix A u α c = leftSplitMatrix A u α c
  have hA_sq : A * A + ((c ^ 2 : ℝ) : ℂ) • vecMulVec u (star u) = A := by
    rw [← hA2, mul_sub, mul_one]; abel
  have hstar_eig := star_vecMul_of_isHermitian_eig hA hu_eig
  rw [leftSplitMatrix, Matrix.fromBlocks_multiply]
  congr 1
  · ext i j
    have h1 := congr_fun (congr_fun hA_sq i) j
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, smul_eq_mul, Fintype.sum_unique, Complex.ofReal_pow] at h1 ⊢
    linear_combination h1
  · ext i ⟨⟩
    have h1 := congr_fun hu_eig i
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.diagonal_apply,
      Fintype.sum_unique, ↓reduceIte, Matrix.mulVec, dotProduct, Pi.smul_apply,
      smul_eq_mul] at h1 ⊢
    have h2 : ∑ j : S, A i j * ((c : ℂ) * u j) = (c : ℂ) * ∑ j : S, A i j * u j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h2, h1]; push_cast; ring
  · ext ⟨⟩ j
    have h1 := congr_fun hstar_eig j
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.diagonal_apply,
      Fintype.sum_unique, ↓reduceIte, Matrix.vecMul, dotProduct, Pi.star_apply, Pi.smul_apply,
      smul_eq_mul] at h1 ⊢
    have h2 : ∑ i : S, (c : ℂ) * star (u i) * A i j = (c : ℂ) * ∑ i : S, star (u i) * A i j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [h2, h1]; push_cast; ring
  · ext ⟨⟩ ⟨⟩
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.diagonal_apply,
      Fintype.sum_unique, ↓reduceIte]
    have hsum : ∑ i : S, (c : ℂ) * star (u i) * ((c : ℂ) * u i) =
        ((c ^ 2 : ℝ) : ℂ) * dotProduct (star u) u := by
      simp only [dotProduct, Pi.star_apply, Finset.mul_sum, Complex.ofReal_pow]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum, hu_norm, mul_one, hc]; push_cast; ring

private lemma isIdempotentElem_rightSplitMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Finset ι} {B : Matrix (Sᶜ : Finset ι) (Sᶜ : Finset ι) ℂ} (hB : B.IsHermitian)
    {v : (Sᶜ : Finset ι) → ℂ} {α c : ℝ}
    (hc : c ^ 2 = α * (1 - α))
    (hv_norm : dotProduct (star v) v = 1)
    (hv_eig : B *ᵥ v = ((1 - α : ℝ) : ℂ) • v)
    (hB2 : B * (1 - B) = ((c ^ 2 : ℝ) : ℂ) • vecMulVec v (star v)) :
    IsIdempotentElem (rightSplitMatrix B v α c) := by
  change rightSplitMatrix B v α c * rightSplitMatrix B v α c = rightSplitMatrix B v α c
  have hB_sq : B * B + ((c ^ 2 : ℝ) : ℂ) • vecMulVec v (star v) = B := by
    rw [← hB2, mul_sub, mul_one]; abel
  have hstar_eig := star_vecMul_of_isHermitian_eig hB hv_eig
  rw [rightSplitMatrix, Matrix.fromBlocks_multiply]
  congr 1
  · ext ⟨⟩ ⟨⟩
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.diagonal_apply,
      Fintype.sum_unique, ↓reduceIte]
    have hsum : ∑ i : (Sᶜ : Finset ι), (c : ℂ) * star (v i) * ((c : ℂ) * v i) =
        ((c ^ 2 : ℝ) : ℂ) * dotProduct (star v) v := by
      simp only [dotProduct, Pi.star_apply, Finset.mul_sum, Complex.ofReal_pow]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum, hv_norm, mul_one, hc]; push_cast; ring
  · ext ⟨⟩ j
    have h1 := congr_fun hstar_eig j
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.diagonal_apply,
      Fintype.sum_unique, ↓reduceIte, Matrix.vecMul, dotProduct, Pi.star_apply, Pi.smul_apply,
      smul_eq_mul] at h1 ⊢
    have h2 : ∑ i : (Sᶜ : Finset ι), (c : ℂ) * star (v i) * B i j =
        (c : ℂ) * ∑ i : (Sᶜ : Finset ι), star (v i) * B i j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [h2, h1]; push_cast; ring
  · ext i ⟨⟩
    have h1 := congr_fun hv_eig i
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.diagonal_apply,
      Fintype.sum_unique, ↓reduceIte, Matrix.mulVec, dotProduct, Pi.smul_apply,
      smul_eq_mul] at h1 ⊢
    have h2 : ∑ j : (Sᶜ : Finset ι), B i j * ((c : ℂ) * v j) =
        (c : ℂ) * ∑ j : (Sᶜ : Finset ι), B i j * v j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h2, h1]; push_cast; ring
  · ext i j
    have h1 := congr_fun (congr_fun hB_sq i) j
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, smul_eq_mul, Fintype.sum_unique, Complex.ofReal_pow] at h1 ⊢
    linear_combination h1

private noncomputable def valImageEquiv {ι : Type*} [DecidableEq ι] {S : Finset ι}
    (T : Finset S) :
    T ≃ (T.image Subtype.val : Finset ι) :=
  { toFun := fun x ↦ ⟨x.1.1, Finset.mem_image_of_mem _ x.2⟩
    invFun := fun y ↦
      have hy : ∃ a ∈ T, a.1 = y.1 := Finset.mem_image.mp y.2
      ⟨hy.choose, hy.choose_spec.1⟩
    left_inv := fun x ↦ by
      apply Subtype.ext; apply Subtype.ext
      have hy : ∃ a ∈ T, a.1 = x.1.1 := Finset.mem_image.mp (Finset.mem_image_of_mem _ x.2)
      exact hy.choose_spec.2
    right_inv := fun y ↦ by
      apply Subtype.ext
      have hy : ∃ a ∈ T, a.1 = y.1 := Finset.mem_image.mp y.2
      exact hy.choose_spec.2 }

private lemma principalMinor_leftSplitMatrix_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Finset ι} {P₁ P₂ : Matrix ι ι ℂ} (hH₁ : P₁.IsHermitian) (hH₂ : P₂.IsHermitian)
    (hPM : ∀ T : Finset ι, P₁.principalMinor T = P₂.principalMinor T)
    {u₁ u₂ : S → ℂ} {v₁ v₂ : (Sᶜ : Finset ι) → ℂ} {α c : ℝ}
    (hv₁_norm : dotProduct (star v₁) v₁ = 1) (hv₂_norm : dotProduct (star v₂) v₂ = 1)
    (hX₁ : P₁.offDiagBlock S = (c : ℂ) • vecMulVec u₁ (star v₁))
    (hX₂ : P₂.offDiagBlock S = (c : ℂ) • vecMulVec u₂ (star v₂))
    (W : Finset (S ⊕ Unit)) :
    (leftSplitMatrix (P₁.submatrix (Subtype.val : S → ι) Subtype.val)
        u₁ α c).principalMinor W =
      (leftSplitMatrix (P₂.submatrix (Subtype.val : S → ι) Subtype.val)
        u₂ α c).principalMinor W := by
  let T : Finset S := Finset.univ.filter fun i : S ↦ Sum.inl i ∈ W
  by_cases hR : Sum.inr () ∈ W
  · let e : W ≃ T ⊕ Unit :=
      { toFun := fun x ↦ match hx : x.1 with
          | Sum.inl i => Sum.inl ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx ▸ x.2⟩⟩
          | Sum.inr () => Sum.inr ()
        invFun := fun y ↦ match y with
          | Sum.inl i => ⟨Sum.inl i.1, (Finset.mem_filter.mp i.2).2⟩
          | Sum.inr () => ⟨Sum.inr (), hR⟩
        left_inv := fun x ↦ by rcases x with ⟨i | ⟨⟩, hx⟩ <;> rfl
        right_inv := fun y ↦ by rcases y with ⟨i, hi⟩ | ⟨⟩ <;> rfl }
    have hsplit_det : ∀ (P : Matrix ι ι ℂ) (u : S → ℂ),
        (leftSplitMatrix (P.submatrix (Subtype.val : S → ι) Subtype.val) u α c).principalMinor W =
          ((1 - α : ℝ) : ℂ) * (P.submatrix (Subtype.val : S → ι) Subtype.val).principalMinor T +
            (fromBlocks ((P.submatrix (Subtype.val : S → ι) Subtype.val).submatrix
                (Subtype.val : T → S) Subtype.val)
              (Matrix.of fun i (_ : Unit) ↦ (c : ℂ) * u i.1)
              (Matrix.of fun (_ : Unit) j ↦ (c : ℂ) * star (u j.1))
              (0 : Matrix Unit Unit ℂ)).det := by
      intro P u
      rw [Matrix.principalMinor_def, ← Matrix.det_submatrix_equiv_self e.symm]
      have hmat : ((leftSplitMatrix (P.submatrix (Subtype.val : S → ι) Subtype.val) u α c).submatrix
            Subtype.val Subtype.val).submatrix e.symm e.symm =
          fromBlocks ((P.submatrix (Subtype.val : S → ι) Subtype.val).submatrix
              (Subtype.val : T → S) Subtype.val)
            (Matrix.of fun i (_ : Unit) ↦ (c : ℂ) * u i.1)
            (Matrix.of fun (_ : Unit) j ↦ (c : ℂ) * star (u j.1))
            (diagonal fun _ : Unit ↦ ((1 - α : ℝ) : ℂ)) := by
        ext x y; rcases x with i | ⟨⟩ <;> rcases y with j | ⟨⟩ <;> rfl
      rw [hmat, Matrix.det_fromBlocks_unit_right, Matrix.principalMinor_def]
    have hborder_eq : ∀ (P : Matrix ι ι ℂ) (hH : P.IsHermitian) (u : S → ℂ)
        (v : (Sᶜ : Finset ι) → ℂ),
        dotProduct (star v) v = 1 →
        P.offDiagBlock S = (c : ℂ) • vecMulVec u (star v) →
        (fromBlocks ((P.submatrix (Subtype.val : S → ι) Subtype.val).submatrix
            (Subtype.val : T → S) Subtype.val)
          (Matrix.of fun i (_ : Unit) ↦ (c : ℂ) * u i.1)
          (Matrix.of fun (_ : Unit) j ↦ (c : ℂ) * star (u j.1))
          (0 : Matrix Unit Unit ℂ)).det =
        ∑ j : (Sᶜ : Finset ι),
          (P.principalMinor (insert j.1 (T.image Subtype.val)) -
            P j.1 j.1 * P.principalMinor (T.image Subtype.val)) := by
      intro P hH u v hv hX
      let Δ := (fromBlocks ((P.submatrix (Subtype.val : S → ι) Subtype.val).submatrix
          (Subtype.val : T → S) Subtype.val)
        (Matrix.of fun i (_ : Unit) ↦ (c : ℂ) * u i.1)
        (Matrix.of fun (_ : Unit) j ↦ (c : ℂ) * star (u j.1))
        (0 : Matrix Unit Unit ℂ)).det
      have hj_term : ∀ j : (Sᶜ : Finset ι),
          P.principalMinor (insert j.1 (T.image Subtype.val)) -
            P j.1 j.1 * P.principalMinor (T.image Subtype.val) = (star (v j) * v j) * Δ := by
        intro j
        have hj_notMem : j.1 ∉ T.image Subtype.val := by
          intro hmem; rcases Finset.mem_image.mp hmem with ⟨i, _, hij⟩
          exact (Finset.mem_compl.mp j.2) (hij ▸ i.2)
        let U : Finset ι := T.image Subtype.val
        let ej : (insert j.1 U : Finset ι) ≃ T ⊕ Unit :=
          { toFun := fun x ↦
              if hx : x.1 = j.1 then Sum.inr ()
              else
                have hU : x.1 ∈ U := (Finset.mem_insert.mp x.2).resolve_left hx
                Sum.inl ((valImageEquiv T).symm ⟨x.1, hU⟩)
            invFun := fun y ↦ match y with
              | Sum.inl i => ⟨i.1.1, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ i.2)⟩
              | Sum.inr () => ⟨j.1, Finset.mem_insert_self _ _⟩
            left_inv := fun x ↦ by
              apply Subtype.ext
              by_cases hx : x.1 = j.1
              · simp [hx]
              · simp only [hx, ↓reduceDIte]
                exact congrArg Subtype.val
                  ((valImageEquiv T).right_inv ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left hx⟩)
            right_inv := fun y ↦ by
              rcases y with i | ⟨⟩
              · have hne : i.1.1 ≠ j.1 := fun h ↦ hj_notMem (h ▸ Finset.mem_image_of_mem _ i.2)
                simp only [hne, ↓reduceDIte]
                exact congrArg Sum.inl ((valImageEquiv T).left_inv i)
              · simp }
        have hP_ins : P.principalMinor (insert j.1 U) =
            (fromBlocks ((P.submatrix (Subtype.val : S → ι) Subtype.val).submatrix
                (Subtype.val : T → S) Subtype.val)
              (Matrix.of fun i (_ : Unit) ↦ star (v j) * ((c : ℂ) * u i.1))
              (Matrix.of fun (_ : Unit) i ↦ v j * ((c : ℂ) * star (u i.1)))
              (diagonal fun _ : Unit ↦ P j.1 j.1)).det := by
          rw [Matrix.principalMinor_def, ← Matrix.det_submatrix_equiv_self ej.symm]
          congr 1; ext x y; rcases x with i | ⟨⟩ <;> rcases y with k | ⟨⟩
          · rfl
          · have h1 := congr_fun (congr_fun hX i.1) j
            simp only [Matrix.offDiagBlock_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
              Pi.star_apply, smul_eq_mul] at h1
            change P i.1.1 j.1 = star (v j) * ((c : ℂ) * u i.1)
            rw [h1]; ring
          · have h1 := congr_fun (congr_fun hX k.1) j
            simp only [Matrix.offDiagBlock_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
              Pi.star_apply, smul_eq_mul] at h1
            have hh := congr_fun (congr_fun hH.eq j.1) k.1.1
            simp only [Matrix.conjTranspose_apply] at hh
            change P j.1 k.1.1 = v j * ((c : ℂ) * star (u k.1))
            rw [← hh, h1, star_mul', star_mul', star_star, Complex.star_def, Complex.conj_ofReal]
            ring
          · rfl
        have hP_U : P.principalMinor U =
            ((P.submatrix (Subtype.val : S → ι) Subtype.val).submatrix
              (Subtype.val : T → S) Subtype.val).det := by
          rw [Matrix.principalMinor_def, ← Matrix.det_submatrix_equiv_self (valImageEquiv T)]
          rfl
        rw [hP_ins, hP_U, Matrix.det_fromBlocks_unit_right, Matrix.det_fromBlocks_unit_zero_scale]
        ring
      calc
        Δ = (dotProduct (star v) v) * Δ := by rw [hv, one_mul]
        _ = (∑ j : (Sᶜ : Finset ι), star (v j) * v j) * Δ := rfl
        _ = ∑ j : (Sᶜ : Finset ι), (star (v j) * v j) * Δ := Finset.sum_mul _ _ _
        _ = ∑ j : (Sᶜ : Finset ι),
              (P.principalMinor (insert j.1 (T.image Subtype.val)) -
                P j.1 j.1 * P.principalMinor (T.image Subtype.val)) :=
            Finset.sum_congr rfl fun j _ ↦ (hj_term j).symm
    rw [hsplit_det P₁ u₁, hsplit_det P₂ u₂, principalMinor_submatrix_val_eq hPM S T,
      hborder_eq P₁ hH₁ u₁ v₁ hv₁_norm hX₁, hborder_eq P₂ hH₂ u₂ v₂ hv₂_norm hX₂]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hdiag : P₁ j.1 j.1 = P₂ j.1 j.1 := by
      simpa [Matrix.principalMinor_singleton] using hPM {j.1}
    rw [hPM _, hPM _, hdiag]
  · let e : W ≃ T :=
      { toFun := fun x ↦ match hx : x.1 with
          | Sum.inl i => ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx ▸ x.2⟩⟩
          | Sum.inr () => absurd (hx ▸ x.2) hR
        invFun := fun i ↦ ⟨Sum.inl i.1, (Finset.mem_filter.mp i.2).2⟩
        left_inv := fun x ↦ by
          rcases x with ⟨i | ⟨⟩, hx⟩
          · rfl
          · exact absurd hx hR
        right_inv := fun i ↦ rfl }
    have hrew : ∀ (P : Matrix ι ι ℂ) (u : S → ℂ),
        (leftSplitMatrix (P.submatrix (Subtype.val : S → ι) Subtype.val) u α c).principalMinor W =
          (P.submatrix (Subtype.val : S → ι) Subtype.val).principalMinor T := by
      intro P u
      rw [Matrix.principalMinor_def, Matrix.principalMinor_def,
        ← Matrix.det_submatrix_equiv_self e.symm]
      rfl
    rw [hrew P₁ u₁, hrew P₂ u₂, principalMinor_submatrix_val_eq hPM S T]

private lemma principalMinor_rightSplitMatrix_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Finset ι} {P₁ P₂ : Matrix ι ι ℂ} (hH₁ : P₁.IsHermitian) (hH₂ : P₂.IsHermitian)
    (hPM : ∀ T : Finset ι, P₁.principalMinor T = P₂.principalMinor T)
    {u₁ u₂ : S → ℂ} {v₁ v₂ : (Sᶜ : Finset ι) → ℂ} {α c : ℝ}
    (hu₁_norm : dotProduct (star u₁) u₁ = 1) (hu₂_norm : dotProduct (star u₂) u₂ = 1)
    (hX₁ : P₁.offDiagBlock S = (c : ℂ) • vecMulVec u₁ (star v₁))
    (hX₂ : P₂.offDiagBlock S = (c : ℂ) • vecMulVec u₂ (star v₂))
    (W : Finset (Unit ⊕ (Sᶜ : Finset ι))) :
    (rightSplitMatrix (P₁.submatrix (Subtype.val : (Sᶜ : Finset ι) → ι) Subtype.val)
        v₁ α c).principalMinor W =
      (rightSplitMatrix (P₂.submatrix (Subtype.val : (Sᶜ : Finset ι) → ι) Subtype.val)
        v₂ α c).principalMinor W := by
  let eC : ((Sᶜ : Finset ι)ᶜ : Finset ι) ≃ S :=
    { toFun := fun x ↦ ⟨x.1, by simpa using x.2⟩
      invFun := fun x ↦ ⟨x.1, by simp⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let eW : Unit ⊕ (Sᶜ : Finset ι) ≃ (Sᶜ : Finset ι) ⊕ Unit := Equiv.sumComm _ _
  have hL : ∀ (P : Matrix ι ι ℂ) (v : (Sᶜ : Finset ι) → ℂ),
      (rightSplitMatrix (P.submatrix (Subtype.val : (Sᶜ : Finset ι) → ι) Subtype.val)
          v α c).principalMinor W =
        (leftSplitMatrix (P.submatrix (Subtype.val : (Sᶜ : Finset ι) → ι) Subtype.val)
          v (1 - α) c).principalMinor (W.map eW.toEmbedding) := by
    intro P v
    let eSub : W ≃ W.map eW.toEmbedding :=
      { toFun := fun x ↦ ⟨eW x.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
        invFun := fun y ↦
          have hy : eW.symm y.1 ∈ W := by
            rcases Finset.mem_map.mp y.2 with ⟨x, hx, hxy⟩; simpa [← hxy] using hx
          ⟨eW.symm y.1, hy⟩
        left_inv := fun x ↦ Subtype.ext (eW.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (eW.apply_symm_apply y.1) }
    rw [Matrix.principalMinor_def, Matrix.principalMinor_def,
      ← Matrix.det_submatrix_equiv_self eSub.symm]
    congr 1; ext x y
    rcases x with ⟨x | ⟨⟩, hx⟩ <;> rcases y with ⟨y | ⟨⟩, hy⟩ <;>
      simp [eSub, eW, rightSplitMatrix, leftSplitMatrix]
  have hXc : ∀ (P : Matrix ι ι ℂ) (hH : P.IsHermitian) (u : S → ℂ)
      (v : (Sᶜ : Finset ι) → ℂ),
      P.offDiagBlock S = (c : ℂ) • vecMulVec u (star v) →
      P.offDiagBlock Sᶜ = (c : ℂ) • vecMulVec v (star (u ∘ eC)) := by
    intro P hH u v hX
    ext i j
    have h1 := congr_fun (congr_fun hX (eC j)) i
    have hh := congr_fun (congr_fun hH.eq i.1) (eC j).1
    simp only [Matrix.offDiagBlock_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      Pi.star_apply, smul_eq_mul, Matrix.conjTranspose_apply] at h1 hh ⊢
    change P i.1 (eC j).1 = (c : ℂ) * (v i * star (u (eC j)))
    rw [← hh, h1, star_mul', star_mul', star_star, Complex.star_def, Complex.conj_ofReal]
    ring
  have hu_norm' : ∀ u : S → ℂ, dotProduct (star u) u = 1 →
      dotProduct (star (u ∘ eC)) (u ∘ eC) = 1 := fun u hu ↦ by
    rw [← hu]; exact Fintype.sum_equiv eC _ _ fun _ ↦ rfl
  rw [hL P₁ v₁, hL P₂ v₂]
  exact principalMinor_leftSplitMatrix_eq hH₁ hH₂ hPM
    (hu_norm' u₁ hu₁_norm) (hu_norm' u₂ hu₂_norm)
    (hXc P₁ hH₁ u₁ v₁ hX₁) (hXc P₂ hH₂ u₂ v₂ hX₂) (W.map eW.toEmbedding)

private lemma rankOne_range_glue {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Finset ι}
    {P : Matrix ι ι ℂ} (hH : P.IsHermitian)
    {u : S → ℂ} {v : (Sᶜ : Finset ι) → ℂ} {α c : ℝ}
    (hα1 : α < 1) (hc_pos : 0 < c) (hc_sq : c ^ 2 = α * (1 - α))
    (hu_norm : dotProduct (star u) u = 1)
    (hu_eig : P.submatrix (Subtype.val : S → ι) Subtype.val *ᵥ u = (α : ℂ) • u)
    (hX : P.offDiagBlock S = (c : ℂ) • vecMulVec u (star v)) :
    let A : Matrix S S ℂ := P.submatrix Subtype.val Subtype.val
    let B : Matrix (Sᶜ : Finset ι) (Sᶜ : Finset ι) ℂ := P.submatrix Subtype.val Subtype.val
    let PL := leftSplitMatrix A u α c
    let PR := rightSplitMatrix B v α c
    ∀ (x : S → ℂ) (y : (Sᶜ : Finset ι) → ℂ),
      (P *ᵥ (fun i ↦ if hi : i ∈ S then x ⟨i, hi⟩ else y ⟨i, Finset.mem_compl.mpr hi⟩) =
        (fun i ↦ if hi : i ∈ S then x ⟨i, hi⟩ else y ⟨i, Finset.mem_compl.mpr hi⟩)) ↔
      ∃ (s t : ℂ),
        ((1 - α : ℝ) : ℂ) * s = (c : ℂ) * t ∧
        PL *ᵥ Sum.elim x (fun _ ↦ t) = Sum.elim x (fun _ ↦ t) ∧
        PR *ᵥ Sum.elim (fun _ ↦ s) y = Sum.elim (fun _ ↦ s) y := by
  intro A B PL PR x y
  let w : ι → ℂ := fun i ↦ if hi : i ∈ S then x ⟨i, hi⟩ else y ⟨i, Finset.mem_compl.mpr hi⟩
  have h1mα_ne : ((1 - α : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (ne_of_gt hα1))
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hc_pos)
  have hstar_eig := star_vecMul_of_isHermitian_eig (isHermitian_submatrix_val hH S) hu_eig
  have hPw_S : ∀ i : S, (P *ᵥ w) i.1 =
      (A *ᵥ x) i + ((c : ℂ) * dotProduct (star v) y) * u i := by
    intro i; simp only [Matrix.mulVec, dotProduct]; rw [sum_split_finset S]
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ by simp [w, A, k.2]
    · rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk : k.1 ∉ S := Finset.mem_compl.mp k.2
      have h1 := congr_fun (congr_fun hX i) k
      simp only [Matrix.offDiagBlock_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
        Pi.star_apply, smul_eq_mul] at h1
      simp only [w, hk, ↓reduceDIte, Pi.star_apply]; rw [h1]; ring
  have hPw_Sc : ∀ j : (Sᶜ : Finset ι), (P *ᵥ w) j.1 =
      ((c : ℂ) * dotProduct (star u) x) * v j + (B *ᵥ y) j := by
    intro j; simp only [Matrix.mulVec, dotProduct]; rw [sum_split_finset S]
    congr 1
    · rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have h1 := congr_fun (congr_fun hX k) j
      have hh := congr_fun (congr_fun hH.eq j.1) k.1
      simp only [Matrix.offDiagBlock_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
        Pi.star_apply, smul_eq_mul, Matrix.conjTranspose_apply] at h1 hh
      simp only [w, k.2, ↓reduceDIte, Pi.star_apply]
      rw [← hh, h1, star_mul', star_mul', star_star, Complex.star_def, Complex.conj_ofReal]; ring
    · refine Finset.sum_congr rfl fun k _ ↦ by simp [w, B, Finset.mem_compl.mp k.2]
  have hPL_eval : ∀ (t : ℂ),
      PL *ᵥ Sum.elim x (fun _ ↦ t) = Sum.elim x (fun _ ↦ t) ↔
      (∀ i : S, (A *ᵥ x) i + ((c : ℂ) * t) * u i = x i) ∧
        (c : ℂ) * dotProduct (star u) x + ((1 - α : ℝ) : ℂ) * t = t := fun t ↦ by
    have hinl : ∀ i : S,
        (PL *ᵥ Sum.elim x (fun _ ↦ t)) (Sum.inl i) = (A *ᵥ x) i + ((c : ℂ) * t) * u i := by
      intro i
      simp only [PL, leftSplitMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Fintype.sum_unique, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
      ring
    have hinr : (PL *ᵥ Sum.elim x (fun _ ↦ t)) (Sum.inr ()) =
        (c : ℂ) * dotProduct (star u) x + ((1 - α : ℝ) : ℂ) * t := by
      simp only [PL, leftSplitMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Fintype.sum_unique, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.of_apply, Matrix.diagonal_apply, ↓reduceIte, Sum.elim_inl, Sum.elim_inr,
        Pi.star_apply, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ by ring
    exact ⟨fun h ↦ ⟨fun i ↦ by rw [← hinl i]; exact congr_fun h (Sum.inl i),
        by rw [← hinr]; exact congr_fun h (Sum.inr ())⟩,
      fun ⟨h1, h2⟩ ↦ funext fun z ↦ match z with
        | Sum.inl i => by simpa only [Sum.elim_inl, hinl i] using h1 i
        | Sum.inr () => by simpa only [Sum.elim_inr, hinr] using h2⟩
  have hPR_eval : ∀ (s : ℂ),
      PR *ᵥ Sum.elim (fun _ ↦ s) y = Sum.elim (fun _ ↦ s) y ↔
      ((α : ℂ) * s + (c : ℂ) * dotProduct (star v) y = s) ∧
        (∀ j : (Sᶜ : Finset ι), ((c : ℂ) * s) * v j + (B *ᵥ y) j = y j) := fun s ↦ by
    have hinl : (PR *ᵥ Sum.elim (fun _ ↦ s) y) (Sum.inl ()) =
        (α : ℂ) * s + (c : ℂ) * dotProduct (star v) y := by
      simp only [PR, rightSplitMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Fintype.sum_unique, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.of_apply, Matrix.diagonal_apply, ↓reduceIte, Sum.elim_inl, Sum.elim_inr,
        Pi.star_apply, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hinr : ∀ j : (Sᶜ : Finset ι),
        (PR *ᵥ Sum.elim (fun _ ↦ s) y) (Sum.inr j) = ((c : ℂ) * s) * v j + (B *ᵥ y) j := by
      intro j
      simp only [PR, rightSplitMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Fintype.sum_unique, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
      ring
    exact ⟨fun h ↦ ⟨by rw [← hinl]; exact congr_fun h (Sum.inl ()),
        fun j ↦ by rw [← hinr j]; exact congr_fun h (Sum.inr j)⟩,
      fun ⟨h1, h2⟩ ↦ funext fun z ↦ match z with
        | Sum.inl () => by simpa only [Sum.elim_inl, hinl] using h1
        | Sum.inr j => by simpa only [Sum.elim_inr, hinr j] using h2 j⟩
  have hAx_dot : ∀ t : ℂ, (∀ i : S, (A *ᵥ x) i + ((c : ℂ) * t) * u i = x i) →
      ((1 - α : ℝ) : ℂ) * dotProduct (star u) x = (c : ℂ) * t := by
    intro t h1
    have hvec : A *ᵥ x + ((c : ℂ) * t) • u = x := by
      ext i; simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h1 i
    have hdot := congrArg (dotProduct (star u)) hvec
    rw [dotProduct_add, dotProduct_smul, hu_norm, smul_eq_mul, mul_one,
      Matrix.dotProduct_mulVec, hstar_eig, smul_dotProduct, smul_eq_mul] at hdot
    push_cast; linear_combination -hdot
  constructor
  · intro hPw
    have h1 : ∀ i : S, (A *ᵥ x) i + ((c : ℂ) * dotProduct (star v) y) * u i = x i := by
      intro i; have hi := congr_fun hPw i.1; rw [hPw_S i] at hi; simpa [w, i.2] using hi
    have hrel := hAx_dot _ h1
    refine ⟨dotProduct (star u) x, dotProduct (star v) y, hrel, ?_, ?_⟩
    · rw [hPL_eval]; refine ⟨h1, ?_⟩
      have hc2 : (c : ℂ) * (c : ℂ) = (α : ℂ) * ((1 - α : ℝ) : ℂ) := by
        simpa [sq, Complex.ofReal_mul] using congrArg (fun r : ℝ ↦ (r : ℂ)) hc_sq
      apply mul_left_cancel₀ h1mα_ne
      have hcalc : ((1 - α : ℝ) : ℂ) *
          ((c : ℂ) * dotProduct (star u) x + ((1 - α : ℝ) : ℂ) * dotProduct (star v) y) =
          (c : ℂ) * (((1 - α : ℝ) : ℂ) * dotProduct (star u) x) +
            ((1 - α : ℝ) : ℂ) * ((1 - α : ℝ) : ℂ) * dotProduct (star v) y := by ring
      rw [hcalc, hrel]
      have hcalc2 : (c : ℂ) * ((c : ℂ) * dotProduct (star v) y) +
          ((1 - α : ℝ) : ℂ) * ((1 - α : ℝ) : ℂ) * dotProduct (star v) y =
          ((c : ℂ) * (c : ℂ) + ((1 - α : ℝ) : ℂ) * ((1 - α : ℝ) : ℂ)) *
            dotProduct (star v) y := by ring
      rw [hcalc2, hc2]; push_cast; ring
    · rw [hPR_eval]; refine ⟨by push_cast at hrel; linear_combination -hrel, fun j ↦ ?_⟩
      have hj := congr_fun hPw j.1; rw [hPw_Sc j] at hj
      simpa [w, Finset.mem_compl.mp j.2] using hj
  · rintro ⟨s, t, hrel, hPL, hPR⟩
    rw [hPL_eval] at hPL; rw [hPR_eval] at hPR
    have hs_eq : dotProduct (star u) x = s :=
      mul_left_cancel₀ h1mα_ne ((hAx_dot t hPL.1).trans hrel.symm)
    have ht_eq : dotProduct (star v) y = t := by
      apply mul_left_cancel₀ hc_ne
      exact (show (c : ℂ) * dotProduct (star v) y = ((1 - α : ℝ) : ℂ) * s by
        push_cast; linear_combination hPR.1).trans hrel
    ext k
    by_cases hk : k ∈ S
    · have h1 := hPw_S ⟨k, hk⟩; rw [ht_eq] at h1; simpa [w, hk, h1] using hPL.1 ⟨k, hk⟩
    · have h1 := hPw_Sc ⟨k, Finset.mem_compl.mpr hk⟩; rw [hs_eq] at h1
      simpa [w, hk, h1] using hPR.2 ⟨k, Finset.mem_compl.mpr hk⟩

private lemma exists_unit_phase_mul_eq {z w : ℂ} (hnorm : ‖z‖ = ‖w‖) :
    ∃ ω : ℂ, ‖ω‖ = 1 ∧ ω * z = w := by
  by_cases hz : z = 0
  · subst hz
    exact ⟨1, norm_one, by simp [norm_eq_zero.mp (by simpa using hnorm.symm)]⟩
  · refine ⟨w / z, ?_, div_mul_cancel₀ w hz⟩
    rw [norm_div, hnorm, div_self (norm_ne_zero_iff.mpr (fun hw ↦
      hz (norm_eq_zero.mp (hnorm.trans (by simp [hw])))))]

end RankOneSplit

/-! ### Villacis's Principal Minor–Absolute Value Theorem -/

section VillacisTheorem

private theorem rankZero_cut_image_norm_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P₁ P₂ : Matrix ι ι ℂ} (hH₁ : P₁.IsHermitian) (hH₂ : P₂.IsHermitian)
    (hId₁ : IsIdempotentElem P₁) (hId₂ : IsIdempotentElem P₂)
    (S : Finset ι) (hrank0₁ : (P₁.offDiagBlock S).rank = 0)
    (hrank0₂ : (P₂.offDiagBlock S).rank = 0)
    (hIH_A : (fun v : S → ℂ ↦ fun i ↦ ‖v i‖) ''
        (LinearMap.range
          (P₁.submatrix (Subtype.val : S → ι) (Subtype.val : S → ι)).mulVecLin :
          Set (S → ℂ)) =
      (fun v : S → ℂ ↦ fun i ↦ ‖v i‖) ''
        (LinearMap.range
          (P₂.submatrix (Subtype.val : S → ι) (Subtype.val : S → ι)).mulVecLin :
          Set (S → ℂ)))
    (hIH_B : (fun v : (Sᶜ : Finset ι) → ℂ ↦ fun j ↦ ‖v j‖) ''
        (LinearMap.range
          (P₁.submatrix (Subtype.val : (Sᶜ : Finset ι) → ι)
            (Subtype.val : (Sᶜ : Finset ι) → ι)).mulVecLin :
          Set ((Sᶜ : Finset ι) → ℂ)) =
      (fun v : (Sᶜ : Finset ι) → ℂ ↦ fun j ↦ ‖v j‖) ''
        (LinearMap.range
          (P₂.submatrix (Subtype.val : (Sᶜ : Finset ι) → ι)
            (Subtype.val : (Sᶜ : Finset ι) → ι)).mulVecLin :
          Set ((Sᶜ : Finset ι) → ℂ))) :
    (fun v : ι → ℂ ↦ fun i ↦ ‖v i‖) '' (LinearMap.range P₁.mulVecLin : Set (ι → ℂ)) =
      (fun v : ι → ℂ ↦ fun i ↦ ‖v i‖) '' (LinearMap.range P₂.mulVecLin : Set (ι → ℂ)) := by
  have hX₁0 : P₁.offDiagBlock S = 0 := eq_zero_of_rank_eq_zero hrank0₁
  have hX₂0 : P₂.offDiagBlock S = 0 := eq_zero_of_rank_eq_zero hrank0₂
  have hsplit_mem : ∀ (P : Matrix ι ι ℂ), P.IsHermitian → IsIdempotentElem P →
      P.offDiagBlock S = 0 → ∀ (f : ι → ℝ),
      f ∈ (fun v : ι → ℂ ↦ fun i ↦ ‖v i‖) '' (LinearMap.range P.mulVecLin : Set (ι → ℂ)) ↔
      (fun i : S ↦ f i.1) ∈ (fun v : S → ℂ ↦ fun i ↦ ‖v i‖) ''
        (LinearMap.range
          (P.submatrix (Subtype.val : S → ι) (Subtype.val : S → ι)).mulVecLin :
          Set (S → ℂ)) ∧
      (fun j : (Sᶜ : Finset ι) ↦ f j.1) ∈
        (fun v : (Sᶜ : Finset ι) → ℂ ↦ fun j ↦ ‖v j‖) ''
          (LinearMap.range
            (P.submatrix (Subtype.val : (Sᶜ : Finset ι) → ι)
              (Subtype.val : (Sᶜ : Finset ι) → ι)).mulVecLin :
            Set ((Sᶜ : Finset ι) → ℂ)) := by
    intro P hH hId hX f
    have h0 : ∀ i : S, ∀ j : (Sᶜ : Finset ι), P i.1 j.1 = 0 ∧ P j.1 i.1 = 0 := by
      intro i j
      have h1 : P i.1 j.1 = 0 := by
        simpa [Matrix.offDiagBlock_apply] using congr_fun (congr_fun hX i) j
      have hh := congr_fun (congr_fun hH.eq j.1) i.1
      simp only [Matrix.conjTranspose_apply] at hh
      exact ⟨h1, by rw [← hh, h1, star_zero]⟩
    have hblock : ∀ v : ι → ℂ, P *ᵥ v = v ↔
        (P.submatrix (Subtype.val : S → ι) Subtype.val *ᵥ (fun i : S ↦ v i.1) =
          fun i : S ↦ v i.1) ∧
        (P.submatrix (Subtype.val : (Sᶜ : Finset ι) → ι) Subtype.val *ᵥ
          (fun j : (Sᶜ : Finset ι) ↦ v j.1) = fun j : (Sᶜ : Finset ι) ↦ v j.1) := by
      intro v
      have hS_eq : ∀ i : S, (P *ᵥ v) i.1 =
          (P.submatrix (Subtype.val : S → ι) Subtype.val *ᵥ (fun k : S ↦ v k.1)) i := by
        intro i; simp only [Matrix.mulVec, dotProduct]; rw [sum_split_finset S]
        have hz : ∑ j : (Sᶜ : Finset ι), P i.1 j.1 * v j.1 = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by rw [(h0 i j).1, zero_mul]
        rw [hz, add_zero]; rfl
      have hSc_eq : ∀ j : (Sᶜ : Finset ι), (P *ᵥ v) j.1 =
          (P.submatrix (Subtype.val : (Sᶜ : Finset ι) → ι) Subtype.val *ᵥ
            (fun k : (Sᶜ : Finset ι) ↦ v k.1)) j := by
        intro j; simp only [Matrix.mulVec, dotProduct]; rw [sum_split_finset S]
        have hz : ∑ i : S, P j.1 i.1 * v i.1 = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by rw [(h0 i j).2, zero_mul]
        rw [hz, zero_add]; rfl
      exact ⟨fun hv ↦ ⟨funext fun i ↦ by rw [← hS_eq i]; exact congr_fun hv i.1,
          funext fun j ↦ by rw [← hSc_eq j]; exact congr_fun hv j.1⟩,
        fun ⟨h1, h2⟩ ↦ funext fun k ↦ if hk : k ∈ S then
          by rw [hS_eq ⟨k, hk⟩]; exact congr_fun h1 ⟨k, hk⟩
        else by rw [hSc_eq ⟨k, Finset.mem_compl.mpr hk⟩]
                exact congr_fun h2 ⟨k, Finset.mem_compl.mpr hk⟩⟩
    have hAid : IsIdempotentElem (P.submatrix (Subtype.val : S → ι) (Subtype.val : S → ι)) := by
      have h := offDiagBlock_mul_conjTranspose hH hId S
      rw [hX, Matrix.zero_mul, mul_sub, mul_one] at h; exact (sub_eq_zero.mp h.symm).symm
    have hBid : IsIdempotentElem
        (P.submatrix (Subtype.val : (Sᶜ : Finset ι) → ι)
          (Subtype.val : (Sᶜ : Finset ι) → ι)) := by
      have h := conjTranspose_mul_offDiagBlock hH hId S
      rw [hX, Matrix.conjTranspose_zero, Matrix.zero_mul, mul_sub, mul_one] at h
      exact (sub_eq_zero.mp h.symm).symm
    constructor
    · rintro ⟨v, hv, rfl⟩
      rw [SetLike.mem_coe, mem_range_mulVecLin_iff_of_isIdempotentElem hId, hblock] at hv
      exact ⟨⟨fun i : S ↦ v i.1, (mem_range_mulVecLin_iff_of_isIdempotentElem hAid _).mpr hv.1,
          rfl⟩,
        ⟨fun j : (Sᶜ : Finset ι) ↦ v j.1,
          (mem_range_mulVecLin_iff_of_isIdempotentElem hBid _).mpr hv.2, rfl⟩⟩
    · rintro ⟨⟨x, hx, hfx⟩, ⟨y, hy, hfy⟩⟩
      rw [SetLike.mem_coe, mem_range_mulVecLin_iff_of_isIdempotentElem hAid] at hx
      rw [SetLike.mem_coe, mem_range_mulVecLin_iff_of_isIdempotentElem hBid] at hy
      let v : ι → ℂ := fun k ↦ if hk : k ∈ S then x ⟨k, hk⟩ else y ⟨k, Finset.mem_compl.mpr hk⟩
      have hvS : (fun i : S ↦ v i.1) = x := funext fun i ↦ by simp [v, i.2]
      have hvSc : (fun j : (Sᶜ : Finset ι) ↦ v j.1) = y := funext fun j ↦ by
        simp [v, Finset.mem_compl.mp j.2]
      refine ⟨v, (mem_range_mulVecLin_iff_of_isIdempotentElem hId v).mpr
        ((hblock v).mpr ⟨hvS ▸ hx, hvSc ▸ hy⟩), funext fun k ↦ ?_⟩
      by_cases hk : k ∈ S
      · simpa [v, hk] using congr_fun hfx ⟨k, hk⟩
      · simpa [v, hk] using congr_fun hfy ⟨k, Finset.mem_compl.mpr hk⟩
  ext f
  rw [hsplit_mem P₁ hH₁ hId₁ hX₁0 f, hsplit_mem P₂ hH₂ hId₂ hX₂0 f, hIH_A, hIH_B]

private theorem image_norm_range_eq_of_principalMinor_eq_strong :
    ∀ n : ℕ, ∀ {ι : Type*} [Fintype ι] [DecidableEq ι],
      Fintype.card ι = n →
      ∀ {P₁ P₂ : Matrix ι ι ℂ},
        P₁.IsHermitian → P₂.IsHermitian →
        IsIdempotentElem P₁ → IsIdempotentElem P₂ →
        (∀ S : Finset ι, P₁.principalMinor S = P₂.principalMinor S) →
        (fun v : ι → ℂ ↦ fun i ↦ ‖v i‖) '' (LinearMap.range P₁.mulVecLin : Set (ι → ℂ)) =
          (fun v : ι → ℂ ↦ fun i ↦ ‖v i‖) '' (LinearMap.range P₂.mulVecLin : Set (ι → ℂ)) := by
  open scoped ComplexOrder in
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro ι _ _ hcard P₁ P₂ hH₁ hH₂ hId₁ hId₂ hPM
    by_cases hle3 : n ≤ 3
    · obtain ⟨d, hd, hconj | hconj⟩ :=
        hH₁.exists_unitary_diagonal_conj_or_map_star_of_card_le_three hH₂ (hcard.symm ▸ hle3) hPM
      · exact image_norm_range_eq_of_diagonal_unitary_conj hd hconj
      · rw [image_norm_range_eq_of_map_conj P₁]
        exact image_norm_range_eq_of_diagonal_unitary_conj hd hconj
    · by_cases hCut0 : ∃ S : Finset ι, 1 ≤ S.card ∧ S.card < n ∧ (P₁.offDiagBlock S).rank = 0
      · obtain ⟨S, _, hSn, hrank0⟩ := hCut0
        have hrank0₂ : (P₂.offDiagBlock S).rank = 0 := by
          rw [← hH₁.rank_offDiag_eq_of_principalMinor_eq hH₂ hId₁ hId₂ hPM S, hrank0]
        have hSubId : ∀ (P : Matrix ι ι ℂ), P.IsHermitian → IsIdempotentElem P →
            (P.offDiagBlock S).rank = 0 →
            IsIdempotentElem (P.submatrix (Subtype.val : S → ι) (Subtype.val : S → ι)) ∧
            IsIdempotentElem (P.submatrix (Subtype.val : (Sᶜ : Finset ι) → ι)
              (Subtype.val : (Sᶜ : Finset ι) → ι)) := by
          intro P hH hId hr
          have hX := eq_zero_of_rank_eq_zero hr
          exact ⟨by have h := offDiagBlock_mul_conjTranspose hH hId S
                    rw [hX, Matrix.zero_mul, mul_sub, mul_one] at h
                    exact (sub_eq_zero.mp h.symm).symm,
                 by have h := conjTranspose_mul_offDiagBlock hH hId S
                    rw [hX, Matrix.conjTranspose_zero, Matrix.zero_mul, mul_sub, mul_one] at h
                    exact (sub_eq_zero.mp h.symm).symm⟩
        have hSc_card : Fintype.card (Sᶜ : Finset ι) = n - S.card := by
          rw [Fintype.card_coe, Finset.card_compl, hcard]
        exact rankZero_cut_image_norm_eq hH₁ hH₂ hId₁ hId₂ S hrank0 hrank0₂
          (ih S.card hSn (Fintype.card_coe S)
            (isHermitian_submatrix_val hH₁ S) (isHermitian_submatrix_val hH₂ S)
            (hSubId P₁ hH₁ hId₁ hrank0).1 (hSubId P₂ hH₂ hId₂ hrank0₂).1
            (principalMinor_submatrix_val_eq hPM S))
          (ih (n - S.card) (by omega) hSc_card
            (isHermitian_submatrix_val hH₁ Sᶜ) (isHermitian_submatrix_val hH₂ Sᶜ)
            (hSubId P₁ hH₁ hId₁ hrank0).2 (hSubId P₂ hH₂ hId₂ hrank0₂).2
            (principalMinor_submatrix_val_eq hPM Sᶜ))
      · by_cases hCut1 : ∃ S : Finset ι, 2 ≤ S.card ∧ S.card ≤ n - 2 ∧ (P₁.offDiagBlock S).rank = 1
        · obtain ⟨S, hS2, hSn2, hrank1⟩ := hCut1
          have hrank1₂ : (P₂.offDiagBlock S).rank = 1 := by
            rw [← hH₁.rank_offDiag_eq_of_principalMinor_eq hH₂ hId₁ hId₂ hPM S, hrank1]
          let A₁ : Matrix S S ℂ := P₁.submatrix Subtype.val Subtype.val
          let A₂ : Matrix S S ℂ := P₂.submatrix Subtype.val Subtype.val
          let B₁ : Matrix (Sᶜ : Finset ι) (Sᶜ : Finset ι) ℂ := P₁.submatrix Subtype.val Subtype.val
          let B₂ : Matrix (Sᶜ : Finset ι) (Sᶜ : Finset ι) ℂ := P₂.submatrix Subtype.val Subtype.val
          have hA₁ := isHermitian_submatrix_val hH₁ S
          have hA₂ := isHermitian_submatrix_val hH₂ S
          have hB₁ := isHermitian_submatrix_val hH₁ Sᶜ
          have hB₂ := isHermitian_submatrix_val hH₂ Sᶜ
          have heig_eq : hA₁.eigenvalues = hA₂.eigenvalues :=
            (hA₁.eigenvalues_eq_eigenvalues_iff hA₂).mpr
              (charpoly_eq_of_forall_principalMinor_eq (principalMinor_submatrix_val_eq hPM S))
          obtain ⟨k₁, hα1_pos, hα1_lt1, hother₁, u₁, v₁, hu₁_norm, hv₁_norm, hu₁_eig, hv₁_eig,
            hX₁⟩ := rank_one_cut_factor hH₁ hId₁ S hrank1
          obtain ⟨k₂, _, _, hother₂, u₂, v₂, hu₂_norm, hv₂_norm, hu₂_eig, hv₂_eig, hX₂⟩ :=
            rank_one_cut_factor hH₂ hId₂ S hrank1₂
          have hk_eq : k₂ = k₁ := by
            by_contra hne
            have h1 := hother₁ k₂ hne
            rw [heig_eq] at h1
            have hcard1 :
                Fintype.card {i : S // hA₂.eigenvalues i ≠ 0 ∧ hA₂.eigenvalues i ≠ 1} = 1 := by
              rw [← rank_mul_one_sub_eq_card hA₂, ← offDiagBlock_mul_conjTranspose hH₂ hId₂ S,
                Matrix.rank_self_mul_conjTranspose, hrank1₂]
            obtain ⟨⟨k', hk'0, hk'1⟩, _⟩ := Fintype.card_eq_one_iff.mp hcard1
            have hkk' : k₂ = k' := by
              by_contra hneq
              rcases hother₂ k' (Ne.symm hneq) with h0 | h1' <;> [exact hk'0 h0; exact hk'1 h1']
            rcases h1 with h0 | h1' <;> [exact hk'0 (hkk' ▸ h0); exact hk'1 (hkk' ▸ h1')]
          let α : ℝ := hA₁.eigenvalues k₁
          have hα_eq : hA₂.eigenvalues k₂ = α := by rw [hk_eq, ← heig_eq]
          rw [hα_eq] at hu₂_eig hv₂_eig hX₂
          let c : ℝ := Real.sqrt (α * (1 - α))
          have hprod_pos : 0 < α * (1 - α) := mul_pos hα1_pos (sub_pos.mpr hα1_lt1)
          have hc_pos : 0 < c := Real.sqrt_pos.mpr hprod_pos
          have hc_sq : c ^ 2 = α * (1 - α) := Real.sq_sqrt (le_of_lt hprod_pos)
          have hSq_left : ∀ (P : Matrix ι ι ℂ) (hH : P.IsHermitian) (hId : IsIdempotentElem P)
              (u : S → ℂ) (v : (Sᶜ : Finset ι) → ℂ),
              dotProduct (star v) v = 1 → P.offDiagBlock S = (c : ℂ) • vecMulVec u (star v) →
              P.submatrix (Subtype.val : S → ι) Subtype.val *
                (1 - P.submatrix (Subtype.val : S → ι) Subtype.val) =
                ((c ^ 2 : ℝ) : ℂ) • vecMulVec u (star u) := by
            intro P hH hId u v hv hX
            rw [← offDiagBlock_mul_conjTranspose hH hId S, hX]
            ext i j
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
              Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul, star_mul',
              Complex.star_def, Complex.conj_ofReal, starRingEnd_self_apply, sq, Complex.ofReal_mul]
            have hsum : ∑ k : (Sᶜ : Finset ι), (c : ℂ) * (u i * (starRingEnd ℂ) (v k)) *
                  ((c : ℂ) * ((starRingEnd ℂ) (u j) * v k)) =
                (c : ℂ) * (c : ℂ) * (u i * (starRingEnd ℂ) (u j)) * dotProduct (star v) v := by
              simp only [dotProduct, Pi.star_apply, Complex.star_def, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ ↦ by ring
            rw [hsum, hv, mul_one]
          have hSq_right : ∀ (P : Matrix ι ι ℂ) (hH : P.IsHermitian) (hId : IsIdempotentElem P)
              (u : S → ℂ) (v : (Sᶜ : Finset ι) → ℂ),
              dotProduct (star u) u = 1 → P.offDiagBlock S = (c : ℂ) • vecMulVec u (star v) →
              P.submatrix (Subtype.val : (Sᶜ : Finset ι) → ι) Subtype.val *
                (1 - P.submatrix (Subtype.val : (Sᶜ : Finset ι) → ι) Subtype.val) =
                ((c ^ 2 : ℝ) : ℂ) • vecMulVec v (star v) := by
            intro P hH hId u v hu hX
            rw [← conjTranspose_mul_offDiagBlock hH hId S, hX]
            ext i j
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
              Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul, star_mul',
              Complex.star_def, Complex.conj_ofReal, starRingEnd_self_apply, sq, Complex.ofReal_mul]
            have hsum : ∑ k : S, (c : ℂ) * ((starRingEnd ℂ) (u k) * v i) *
                  ((c : ℂ) * (u k * (starRingEnd ℂ) (v j))) =
                (c : ℂ) * (c : ℂ) * (v i * (starRingEnd ℂ) (v j)) * dotProduct (star u) u := by
              simp only [dotProduct, Pi.star_apply, Complex.star_def, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ ↦ by ring
            rw [hsum, hu, mul_one]
          have hPL₁_id := isIdempotentElem_leftSplitMatrix hA₁ hc_sq hu₁_norm hu₁_eig
            (hSq_left P₁ hH₁ hId₁ u₁ v₁ hv₁_norm hX₁)
          have hPL₂_id := isIdempotentElem_leftSplitMatrix hA₂ hc_sq hu₂_norm hu₂_eig
            (hSq_left P₂ hH₂ hId₂ u₂ v₂ hv₂_norm hX₂)
          have hPR₁_id := isIdempotentElem_rightSplitMatrix hB₁ hc_sq hv₁_norm hv₁_eig
            (hSq_right P₁ hH₁ hId₁ u₁ v₁ hu₁_norm hX₁)
          have hPR₂_id := isIdempotentElem_rightSplitMatrix hB₂ hc_sq hv₂_norm hv₂_eig
            (hSq_right P₂ hH₂ hId₂ u₂ v₂ hu₂_norm hX₂)
          have hcardL : Fintype.card (S ⊕ Unit) = S.card + 1 := by
            rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_unit]
          have hcardR : Fintype.card (Unit ⊕ (Sᶜ : Finset ι)) = (n - S.card) + 1 := by
            rw [Fintype.card_sum, Fintype.card_unit, Fintype.card_coe, Finset.card_compl, hcard]
            omega
          have hIH_L := ih (S.card + 1) (by omega) hcardL
            (isHermitian_leftSplitMatrix hA₁ u₁ α c) (isHermitian_leftSplitMatrix hA₂ u₂ α c)
            hPL₁_id hPL₂_id
            (principalMinor_leftSplitMatrix_eq hH₁ hH₂ hPM hv₁_norm hv₂_norm hX₁ hX₂)
          have hIH_R := ih ((n - S.card) + 1) (by omega) hcardR
            (isHermitian_rightSplitMatrix hB₁ v₁ α c) (isHermitian_rightSplitMatrix hB₂ v₂ α c)
            hPR₁_id hPR₂_id
            (principalMinor_rightSplitMatrix_eq hH₁ hH₂ hPM hu₁_norm hu₂_norm hX₁ hX₂)
          have hglue_mem : ∀ (P : Matrix ι ι ℂ) (hH : P.IsHermitian) (hId : IsIdempotentElem P)
              (u : S → ℂ) (v : (Sᶜ : Finset ι) → ℂ),
              dotProduct (star u) u = 1 →
              P.submatrix (Subtype.val : S → ι) Subtype.val *ᵥ u = (α : ℂ) • u →
              P.offDiagBlock S = (c : ℂ) • vecMulVec u (star v) →
              IsIdempotentElem (leftSplitMatrix
                (P.submatrix (Subtype.val : S → ι) Subtype.val) u α c) →
              IsIdempotentElem (rightSplitMatrix
                (P.submatrix (Subtype.val : (Sᶜ : Finset ι) → ι) Subtype.val) v α c) →
              ∀ (f : ι → ℝ),
              f ∈ (fun w : ι → ℂ ↦ fun i ↦ ‖w i‖) '' (LinearMap.range P.mulVecLin : Set (ι → ℂ)) ↔
              ∃ (r_s r_t : ℝ), (1 - α) * r_s = c * r_t ∧
                Sum.elim (fun i : S ↦ f i.1) (fun _ ↦ r_t) ∈
                  (fun w : S ⊕ Unit → ℂ ↦ fun z ↦ ‖w z‖) '' (LinearMap.range (leftSplitMatrix
                    (P.submatrix (Subtype.val : S → ι) Subtype.val) u α c).mulVecLin :
                    Set (S ⊕ Unit → ℂ)) ∧
                Sum.elim (fun _ ↦ r_s) (fun j : (Sᶜ : Finset ι) ↦ f j.1) ∈
                  (fun w : Unit ⊕ (Sᶜ : Finset ι) → ℂ ↦ fun z ↦ ‖w z‖) ''
                    (LinearMap.range (rightSplitMatrix
                      (P.submatrix (Subtype.val : (Sᶜ : Finset ι) → ι) Subtype.val)
                        v α c).mulVecLin : Set (Unit ⊕ (Sᶜ : Finset ι) → ℂ)) := by
            intro P hH hId u v hu_n hu_e hX hPL_id hPR_id f
            constructor
            · rintro ⟨w, hw, rfl⟩
              rw [SetLike.mem_coe, mem_range_mulVecLin_iff_of_isIdempotentElem hId] at hw
              let x : S → ℂ := fun i ↦ w i.1
              let y : (Sᶜ : Finset ι) → ℂ := fun j ↦ w j.1
              have hw_eq : (fun i ↦ if hi : i ∈ S then x ⟨i, hi⟩ else
                  y ⟨i, Finset.mem_compl.mpr hi⟩) = w :=
                funext fun i ↦ by by_cases hi : i ∈ S <;> simp [x, y, hi]
              rw [← hw_eq] at hw
              obtain ⟨s, t, hrel, hPL, hPR⟩ :=
                (rankOne_range_glue hH hα1_lt1 hc_pos hc_sq hu_n hu_e hX x y).mp hw
              refine ⟨‖s‖, ‖t‖, ?_,
                ⟨Sum.elim x (fun _ ↦ t),
                  (mem_range_mulVecLin_iff_of_isIdempotentElem hPL_id _).mpr hPL,
                  funext fun z ↦ match z with | Sum.inl _ => rfl | Sum.inr () => rfl⟩,
                ⟨Sum.elim (fun _ ↦ s) y,
                  (mem_range_mulVecLin_iff_of_isIdempotentElem hPR_id _).mpr hPR,
                  funext fun z ↦ match z with | Sum.inl () => rfl | Sum.inr _ => rfl⟩⟩
              have hnorm := congrArg norm hrel
              rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
                Real.norm_of_nonneg (sub_nonneg.mpr (le_of_lt hα1_lt1)),
                Real.norm_of_nonneg (le_of_lt hc_pos)] at hnorm
              exact hnorm
            · rintro ⟨r_s, r_t, hrel_r, ⟨wL, hwL, hfL⟩, ⟨wR, hwR, hfR⟩⟩
              rw [SetLike.mem_coe, mem_range_mulVecLin_iff_of_isIdempotentElem hPL_id] at hwL
              rw [SetLike.mem_coe, mem_range_mulVecLin_iff_of_isIdempotentElem hPR_id] at hwR
              let x : S → ℂ := fun i ↦ wL (Sum.inl i)
              let t : ℂ := wL (Sum.inr ())
              let s₀ : ℂ := wR (Sum.inl ())
              let y₀ : (Sᶜ : Finset ι) → ℂ := fun j ↦ wR (Sum.inr j)
              have hwL_eq : wL = Sum.elim x (fun _ ↦ t) :=
                funext fun z ↦ match z with | Sum.inl _ => rfl | Sum.inr () => rfl
              have hwR_eq : wR = Sum.elim (fun _ ↦ s₀) y₀ :=
                funext fun z ↦ match z with | Sum.inl () => rfl | Sum.inr _ => rfl
              rw [hwL_eq] at hwL; rw [hwR_eq] at hwR
              have hnorm_s : ‖s₀‖ = r_s := congr_fun hfR (Sum.inl ())
              have hnorm_t : ‖t‖ = r_t := congr_fun hfL (Sum.inr ())
              have hnorm_eq : ‖((1 - α : ℝ) : ℂ) * s₀‖ = ‖(c : ℂ) * t‖ := by
                rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
                  Real.norm_of_nonneg (sub_nonneg.mpr (le_of_lt hα1_lt1)),
                  Real.norm_of_nonneg (le_of_lt hc_pos), hnorm_s, hnorm_t, hrel_r]
              obtain ⟨ω, hω_norm, hω_eq⟩ := exists_unit_phase_mul_eq hnorm_eq
              let s : ℂ := ω * s₀
              let y : (Sᶜ : Finset ι) → ℂ := fun j ↦ ω * y₀ j
              have hrel : ((1 - α : ℝ) : ℂ) * s = (c : ℂ) * t := by
                calc ((1 - α : ℝ) : ℂ) * s = ω * (((1 - α : ℝ) : ℂ) * s₀) := by ring
                  _ = (c : ℂ) * t := hω_eq
              have hPR_scaled : rightSplitMatrix
                  (P.submatrix (Subtype.val : (Sᶜ : Finset ι) → ι) Subtype.val) v α c *ᵥ
                  Sum.elim (fun _ ↦ s) y = Sum.elim (fun _ ↦ s) y := by
                have hsmul : Sum.elim (fun _ ↦ s) y = ω • Sum.elim (fun _ ↦ s₀) y₀ :=
                  funext fun z ↦ match z with | Sum.inl () => rfl | Sum.inr _ => rfl
                rw [hsmul, Matrix.mulVec_smul, hwR]
              have hPw := (rankOne_range_glue hH hα1_lt1 hc_pos hc_sq hu_n hu_e hX x y).mpr
                ⟨s, t, hrel, hwL, hPR_scaled⟩
              refine ⟨fun i ↦ if hi : i ∈ S then x ⟨i, hi⟩ else y ⟨i, Finset.mem_compl.mpr hi⟩,
                (mem_range_mulVecLin_iff_of_isIdempotentElem hId _).mpr hPw, funext fun i ↦ ?_⟩
              by_cases hi : i ∈ S
              · simp only [hi, ↓reduceDIte]; exact congr_fun hfL (Sum.inl ⟨i, hi⟩)
              · simp only [hi, ↓reduceDIte, y, norm_mul, hω_norm, one_mul]
                exact congr_fun hfR (Sum.inr ⟨i, Finset.mem_compl.mpr hi⟩)
          ext f
          rw [hglue_mem P₁ hH₁ hId₁ u₁ v₁ hu₁_norm hu₁_eig hX₁ hPL₁_id hPR₁_id f,
            hglue_mem P₂ hH₂ hId₂ u₂ v₂ hu₂_norm hu₂_eig hX₂ hPL₂_id hPR₂_id f,
            hIH_L, hIH_R]
        · have hConn : ∀ S : Finset ι, 2 ≤ S.card → S.card ≤ Fintype.card ι - 2 →
              2 ≤ (P₁.offDiagBlock S).rank := by
            intro S hS2 hSn2
            by_contra hlt; push Not at hlt
            have hle1 : (P₁.offDiagBlock S).rank ≤ 1 := by omega
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
            · exact hCut0 ⟨S, by omega, by omega, h0⟩
            · exact hCut1 ⟨S, hS2, hcard ▸ hSn2, h1⟩
          obtain ⟨d, hd, hconj | hconj⟩ :=
            hH₁.exists_unitary_diagonal_conj_or_map_star_of_principalMinor_eq hH₂ hPM hConn
          · exact image_norm_range_eq_of_diagonal_unitary_conj hd hconj
          · rw [image_norm_range_eq_of_map_conj P₁]
            exact image_norm_range_eq_of_diagonal_unitary_conj hd hconj

/-- **Principal Minor–Absolute Value Theorem for complex Hermitian idempotents** (Villacis):
if two complex Hermitian idempotent matrices `P₁, P₂ : Matrix ι ι ℂ` have identical principal
minors of all orders, then their ranges have the exact same image under the coordinatewise
modulus map `v ↦ (‖v i‖)ᵢ`. -/
theorem IsHermitian.image_norm_range_mulVecLin_eq_of_principalMinor_eq
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P₁ P₂ : Matrix ι ι ℂ} (hH₁ : P₁.IsHermitian) (hH₂ : P₂.IsHermitian)
    (hId₁ : IsIdempotentElem P₁) (hId₂ : IsIdempotentElem P₂)
    (hPM : ∀ S : Finset ι, P₁.principalMinor S = P₂.principalMinor S) :
    (fun v : ι → ℂ ↦ fun i ↦ ‖v i‖) '' (LinearMap.range P₁.mulVecLin : Set (ι → ℂ)) =
      (fun v : ι → ℂ ↦ fun i ↦ ‖v i‖) '' (LinearMap.range P₂.mulVecLin : Set (ι → ℂ)) :=
  image_norm_range_eq_of_principalMinor_eq_strong (Fintype.card ι) rfl hH₁ hH₂ hId₁ hId₂ hPM

end VillacisTheorem

end Matrix

namespace Submodule

open scoped Matrix

/-- **Principal Minor–Absolute Value Theorem for subspaces of `EuclideanSpace ℂ ι`**:
if two subspaces `W₁, W₂ ≤ EuclideanSpace ℂ ι` have orthogonal projection matrices sharing all
principal minors, then `W₁` and `W₂` have the exact same set of coordinatewise modulus vectors
`(‖v i‖)ᵢ`. -/
theorem image_norm_eq_of_principalMinor_starProjectionMatrix_eq
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W₁ W₂ : Submodule ℂ (EuclideanSpace ℂ ι))
    (hPM : ∀ S : Finset ι,
      W₁.starProjectionMatrix.principalMinor S = W₂.starProjectionMatrix.principalMinor S) :
    (fun v : EuclideanSpace ℂ ι ↦ fun i ↦ ‖v i‖) '' (W₁ : Set (EuclideanSpace ℂ ι)) =
      (fun v : EuclideanSpace ℂ ι ↦ fun i ↦ ‖v i‖) '' (W₂ : Set (EuclideanSpace ℂ ι)) := by
  have hmat :=
    (W₁.isHermitian_starProjectionMatrix).image_norm_range_mulVecLin_eq_of_principalMinor_eq
      W₂.isHermitian_starProjectionMatrix
      W₁.isIdempotentElem_starProjectionMatrix
      W₂.isIdempotentElem_starProjectionMatrix hPM
  have hbridge : ∀ W : Submodule ℂ (EuclideanSpace ℂ ι),
      (fun v : EuclideanSpace ℂ ι ↦ fun i ↦ ‖v i‖) '' (W : Set (EuclideanSpace ℂ ι)) =
        (fun v : ι → ℂ ↦ fun i ↦ ‖v i‖) ''
          (LinearMap.range W.starProjectionMatrix.mulVecLin : Set (ι → ℂ)) := by
    intro W; ext f
    exact ⟨fun ⟨v, hv, hf⟩ ↦
        ⟨v.ofLp, (W.mem_range_mulVecLin_starProjectionMatrix_iff v.ofLp).mpr hv, hf⟩,
      fun ⟨v, hv, hf⟩ ↦ ⟨(WithLp.equiv 2 (ι → ℂ)).symm v,
        (W.mem_range_mulVecLin_starProjectionMatrix_iff v).mp hv, hf⟩⟩
  rw [hbridge W₁, hbridge W₂, hmat]

end Submodule

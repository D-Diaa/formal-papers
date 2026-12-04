module

public import PaperLib.Analysis.TotalPositivity.PosDefCriterion
public import PaperLib.LinearAlgebra.Matrix.PrincipalMinorPower

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.Analysis.Matrix.PosSemidef.Determinant

/-!
# Principal-Minor Positivity Criteria for Real and Complex Hermitian Matrices

For matrices over an `RCLike` field `𝕜` (`ℝ` or `ℂ`), this module establishes Sylvester's leading
principal-minor criterion for positive definiteness and the finite principal-minors criterion for
positive semidefiniteness on arbitrary index types, extending the real finite-dimensional
criteria in `PaperLib.Analysis.TotalPositivity.PosDefCriterion` to complex Hermitian matrices.

## Main declarations

* `Matrix.IsHermitian.ofReal_re_principalMinor`, `Matrix.IsHermitian.im_principalMinor_eq_zero`:
  every principal minor of a Hermitian matrix over `𝕜` is real.
* `Matrix.PosDef.leadingPrincipalMinor_pos_of_rclike`,
  `Matrix.IsHermitian.posDef_iff_leadingPrincipalMinor_pos_of_rclike`,
  `Matrix.IsHermitian.posDef_iff_leadingPrincipalMinor_re_pos`: Sylvester's leading-minor
  criterion for positive-definite Hermitian matrices over `𝕜`.
* `Matrix.PosSemidef.principalMinor_nonneg`, `Matrix.PosSemidef.leadingPrincipalMinor_nonneg`,
  `Matrix.IsHermitian.posSemidef_iff_forall_principalMinor_nonneg`,
  `Matrix.IsHermitian.posSemidef_iff_forall_principalMinor_re_nonneg`: the principal-minor
  criterion for positive-semidefinite Hermitian matrices over `𝕜`.
* `Matrix.exists_complex_posSemidef_nonreal_finTwo`,
  `Matrix.exists_hermitian_leadingMinors_nonneg_not_posSemidef_finTwo`,
  `Matrix.exists_complex_hermitian_diag_pos_not_posSemidef_finTwo`: `Fin 2` witnesses for
  complex Hermitian matrices and sharpness of using all principal minors rather than only leading
  ones.
-/

public section

open scoped Matrix ComplexOrder Topology

namespace Matrix

section HermitianMinors

variable {𝕜 ι : Type*} [RCLike 𝕜] [DecidableEq ι]

/-- Every principal minor of a Hermitian matrix over `𝕜` equals the coercion of its real part. -/
theorem IsHermitian.ofReal_re_principalMinor {A : Matrix ι ι 𝕜} (hA : A.IsHermitian)
    (s : Finset ι) : ((RCLike.re (A.principalMinor s) : ℝ) : 𝕜) = A.principalMinor s := by
  rw [principalMinor_def]
  exact (hA.submatrix Subtype.val).ofReal_re_det

/-- Every principal minor of a Hermitian matrix over `𝕜` has zero imaginary part. -/
private theorem IsHermitian.im_principalMinor_eq_zero {A : Matrix ι ι 𝕜} (hA : A.IsHermitian)
    (s : Finset ι) : RCLike.im (A.principalMinor s) = 0 := by
  rw [← hA.ofReal_re_principalMinor s, RCLike.ofReal_im]

/-- Every principal minor of a positive-semidefinite matrix over `𝕜` is nonnegative in the
`ComplexOrder` partial order. -/
private theorem PosSemidef.principalMinor_nonneg {A : Matrix ι ι 𝕜} (hA : A.PosSemidef)
    (s : Finset ι) : 0 ≤ A.principalMinor s := by
  rw [principalMinor_def]
  exact (hA.submatrix Subtype.val).det_nonneg

/-- Every leading principal minor of a positive-semidefinite matrix over `𝕜` is nonnegative. -/
theorem PosSemidef.leadingPrincipalMinor_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.PosSemidef) {p : ℕ} (hp : p ≤ n) : 0 ≤ A.leadingPrincipalMinor hp := by
  rw [leadingPrincipalMinor_def]
  exact (hA.submatrix (Fin.castLE hp)).det_nonneg

end HermitianMinors

section SylvesterRCLike

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Every leading principal minor of a positive-definite matrix over `𝕜` is strictly positive in
the `ComplexOrder` partial order. -/
theorem PosDef.leadingPrincipalMinor_pos_of_rclike {n : ℕ} {A : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.PosDef) {p : ℕ} (hp : p ≤ n) : 0 < A.leadingPrincipalMinor hp := by
  rw [leadingPrincipalMinor_def]
  exact (hA.leadingPrincipalSubmatrix hp).det_pos

/-- **Sylvester's criterion over `𝕜` (`ℝ` or `ℂ`)**: a Hermitian `n × n` matrix is positive
definite if and only if all of its leading principal minors are strictly positive in
`ComplexOrder`. -/
theorem IsHermitian.posDef_iff_leadingPrincipalMinor_pos_of_rclike {n : ℕ}
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian) :
    A.PosDef ↔ ∀ (p : ℕ) (hp : p ≤ n), 0 < A.leadingPrincipalMinor hp := by
  refine ⟨fun h _ hp ↦ h.leadingPrincipalMinor_pos_of_rclike hp, fun hmin ↦ ?_⟩
  induction n with
  | zero =>
    refine posDef_iff_dotProduct_mulVec.mpr
      ⟨hA, fun x hx ↦ (hx (Subsingleton.elim x 0)).elim⟩
  | succ k ih =>
    let A₁₁ := A.leadingPrincipalSubmatrix (Nat.le_succ k)
    have hA₁₁_herm : A₁₁.IsHermitian := hA.submatrix (Fin.castLE (Nat.le_succ k))
    have hA₁₁ : A₁₁.PosDef := ih hA₁₁_herm fun p hp ↦ by
      have heq : A₁₁.leadingPrincipalMinor hp =
          A.leadingPrincipalMinor (hp.trans (Nat.le_succ k)) := by
        simp only [leadingPrincipalMinor_def, leadingPrincipalSubmatrix_def, A₁₁,
          submatrix_submatrix]
        congr 2
      exact heq ▸ hmin p (hp.trans (Nat.le_succ k))
    let e : Fin k ⊕ Fin 1 ≃ Fin (k + 1) := finSumFinEquiv
    let B := A.submatrix (e ∘ Sum.inl) (e ∘ Sum.inr)
    let D := A.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)
    have hM_eq : A.submatrix e e = Matrix.fromBlocks A₁₁ B Bᴴ D := by
      ext (i | i) (j | j)
      · rfl
      · rfl
      · simpa [B] using (congrFun (congrFun hA (e (Sum.inr i))) (e (Sum.inl j))).symm
      · rfl
    let : Invertible A₁₁ := hA₁₁.isUnit.invertible
    have hdetA_pos : 0 < A.det := by
      simpa [leadingPrincipalMinor_self] using hmin (k + 1) le_rfl
    have hdetM : (A.submatrix e e).det = A₁₁.det * (D - Bᴴ * A₁₁⁻¹ * B).det := by
      rw [hM_eq, det_fromBlocks₁₁, invOf_eq_nonsing_inv]
    rw [det_submatrix_equiv_self] at hdetM
    set S := D - Bᴴ * A₁₁⁻¹ * B
    have hS_herm : S.IsHermitian := by
      have hD_herm : D.IsHermitian := hA.submatrix (e ∘ Sum.inr)
      have hA₁₁_inv_herm : A₁₁⁻¹.IsHermitian := hA₁₁_herm.inv
      simpa [S, conjTranspose_sub, conjTranspose_mul, Matrix.mul_assoc, hA₁₁_inv_herm.eq] using
        hD_herm.sub (isHermitian_conjTranspose_mul_mul B hA₁₁_inv_herm)
    have hd_re_pos : 0 < RCLike.re S.det := by
      have hre_mul : RCLike.re A.det = RCLike.re A₁₁.det * RCLike.re S.det := by
        conv_lhs =>
          rw [hdetM, ← hA₁₁_herm.ofReal_re_det, ← hS_herm.ofReal_re_det,
            ← RCLike.ofReal_mul, RCLike.ofReal_re]
      have hA_re : 0 < RCLike.re A.det := by simpa using (RCLike.lt_iff_re_im.mp hdetA_pos).1
      have hA₁₁_re : 0 < RCLike.re A₁₁.det := by simpa using (RCLike.lt_iff_re_im.mp hA₁₁.det_pos).1
      rw [hre_mul] at hA_re
      exact pos_of_mul_pos_right hA_re hA₁₁_re.le
    have hd_pos : 0 < S.det := by
      have him : RCLike.im S.det = 0 := by rw [← hS_herm.ofReal_re_det, RCLike.ofReal_im]
      rw [RCLike.lt_iff_re_im]
      exact ⟨by simpa using hd_re_pos, by simpa using him.symm⟩
    have hS_psd : S.PosSemidef := posSemidef_iff_dotProduct_mulVec.mpr ⟨hS_herm, fun x ↦ by
      have hquad : star x ⬝ᵥ S *ᵥ x = S.det * (star (x 0) * x 0) := by
        rw [det_fin_one]
        simp only [dotProduct, mulVec, Fin.sum_univ_one, Pi.star_apply]
        ring
      have hnorm : star (x 0) * x 0 = ((‖x 0‖ ^ 2 : ℝ) : 𝕜) := by
        rw [RCLike.star_def, RCLike.conj_mul]
        norm_cast
      rw [hquad, hnorm, ← hS_herm.ofReal_re_det, ← RCLike.ofReal_mul]
      exact RCLike.ofReal_nonneg.mpr (mul_nonneg hd_re_pos.le (sq_nonneg _))⟩
    have hM_psd : (A.submatrix e e).PosSemidef := by
      rw [hM_eq, PosDef.fromBlocks₁₁ B D hA₁₁]
      exact hS_psd
    have hA_psd : A.PosSemidef := by
      simpa [submatrix_submatrix] using hM_psd.submatrix (e.symm : Fin (k + 1) → Fin k ⊕ Fin 1)
    exact hA_psd.posDef_iff_det_ne_zero.mpr hdetA_pos.ne'

/-- **Sylvester's criterion over `𝕜` (real-part form)**: a Hermitian `n × n` matrix is positive
definite if and only if the real parts of all its leading principal minors are strictly positive. -/
theorem IsHermitian.posDef_iff_leadingPrincipalMinor_re_pos {n : ℕ}
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian) :
    A.PosDef ↔ ∀ (p : ℕ) (hp : p ≤ n), 0 < RCLike.re (A.leadingPrincipalMinor hp) := by
  rw [hA.posDef_iff_leadingPrincipalMinor_pos_of_rclike]
  refine ⟨fun h p hp ↦ by simpa using (RCLike.lt_iff_re_im.mp (h p hp)).1, fun h p hp ↦ ?_⟩
  have hsub_herm : (A.leadingPrincipalSubmatrix hp).IsHermitian :=
    hA.submatrix (Fin.castLE hp)
  rw [RCLike.lt_iff_re_im]
  refine ⟨by simpa using h p hp, ?_⟩
  rw [leadingPrincipalMinor_def, ← hsub_herm.ofReal_re_det, RCLike.ofReal_im, RCLike.zero_im]

end SylvesterRCLike

section PrincipalMinorPSDRCLike

variable {𝕜 ι : Type*} [RCLike 𝕜]

private theorem isHermitian_posSemidef_iff_principalMinor_fin {n : ℕ}
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian) :
    A.PosSemidef ↔ ∀ s : Finset (Fin n), 0 ≤ A.principalMinor s := by
  refine ⟨fun h s ↦ h.principalMinor_nonneg s, fun hmin ↦ ?_⟩
  have hpert (ε : ℝ) (hε : 0 < ε) : (A + (ε : 𝕜) • (1 : Matrix (Fin n) (Fin n) 𝕜)).PosDef := by
    have hε_pos : (0 : 𝕜) < (ε : 𝕜) := by
      rw [RCLike.lt_iff_re_im]
      simp [hε]
    have h1_herm : ((ε : 𝕜) • (1 : Matrix (Fin n) (Fin n) 𝕜)).IsHermitian :=
      (PosDef.one.smul hε_pos).isHermitian
    rw [(hA.add h1_herm).posDef_iff_leadingPrincipalMinor_pos_of_rclike]
    intro p hp
    let e : Fin p ↪ Fin n := ⟨Fin.castLE hp, Fin.castLE_injective hp⟩
    have hsub : (A + (ε : 𝕜) • (1 : Matrix (Fin n) (Fin n) 𝕜)).leadingPrincipalSubmatrix hp =
        A.leadingPrincipalSubmatrix hp + diagonal (fun _ : Fin p ↦ (ε : 𝕜)) := by
      ext i j
      simp only [leadingPrincipalSubmatrix_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply, Matrix.diagonal_apply, smul_eq_mul, (Fin.castLE_injective hp).eq_iff]
      split_ifs <;> ring
    rw [leadingPrincipalMinor_def, hsub, det_add_diagonal_eq_sum_principalMinor]
    have h0 : (0 : 𝕜) < (∏ _ ∈ (∅ : Finset (Fin p))ᶜ, (ε : 𝕜)) *
        (A.leadingPrincipalSubmatrix hp).principalMinor ∅ := by
      rw [principalMinor_empty, mul_one, Finset.compl_empty]
      have hprod : 0 < ∏ _ ∈ (Finset.univ : Finset (Fin p)), ε :=
        Finset.prod_pos fun _ _ ↦ hε
      rw [RCLike.lt_iff_re_im]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← RCLike.ofReal_pow,
        RCLike.zero_re, RCLike.ofReal_re, RCLike.zero_im, RCLike.ofReal_im, and_true]
      simpa using hprod
    refine lt_of_lt_of_le h0
      (Finset.single_le_sum (f := fun s : Finset (Fin p) ↦
        (∏ _ ∈ sᶜ, (ε : 𝕜)) * (A.leadingPrincipalSubmatrix hp).principalMinor s)
        (fun s _ ↦ ?_) (Finset.mem_univ ∅))
    have hmin_s : (0 : 𝕜) ≤ (A.leadingPrincipalSubmatrix hp).principalMinor s := by
      rw [leadingPrincipalSubmatrix_def]
      change 0 ≤ (A.submatrix e e).principalMinor s
      rw [principalMinor_submatrix A e s]
      exact hmin (s.map e)
    have hsub_herm : ((A.leadingPrincipalSubmatrix hp).submatrix (Subtype.val : s → Fin p)
        Subtype.val).IsHermitian := by
      rw [leadingPrincipalSubmatrix_def, submatrix_submatrix]
      exact hA.submatrix _
    have hre_nonneg : 0 ≤ RCLike.re (A.submatrix (Fin.castLE hp ∘ (Subtype.val : s → Fin p))
        (Fin.castLE hp ∘ (Subtype.val : s → Fin p))).det := by
      rw [principalMinor_def, leadingPrincipalSubmatrix_def, submatrix_submatrix] at hmin_s
      exact (RCLike.nonneg_iff.mp hmin_s).1
    rw [principalMinor_def, ← hsub_herm.ofReal_re_det, Finset.prod_const, ← RCLike.ofReal_pow,
      ← RCLike.ofReal_mul]
    exact RCLike.ofReal_nonneg.mpr (mul_nonneg (pow_nonneg hε.le _) hre_nonneg)
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨hA, fun x ↦ ?_⟩
  let f (ε : ℝ) := star x ⬝ᵥ (A + (ε : 𝕜) • (1 : Matrix (Fin n) (Fin n) 𝕜)) *ᵥ x
  have hre_nonneg : ∀ ε > 0, 0 ≤ RCLike.re (f ε) := fun ε hε ↦
    (RCLike.nonneg_iff.mp ((hpert ε hε).posSemidef.dotProduct_mulVec_nonneg x)).1
  have him_zero : RCLike.im (f 0) = 0 := by
    have h0 : f 0 = star x ⬝ᵥ A *ᵥ x := by simp [f]
    rw [h0]
    exact RCLike.conj_eq_iff_im.mp (by simpa using hA.star_dotProduct_mulVec_comm x x)
  have hcont : Continuous fun ε : ℝ ↦ RCLike.re (f ε) := by
    refine RCLike.continuous_re.comp ?_
    simp only [f, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    exact continuous_const.add ((RCLike.continuous_ofReal.comp continuous_id).mul continuous_const)
  have htend : Filter.Tendsto (fun ε : ℝ ↦ RCLike.re (f ε)) (𝓝[>] (0 : ℝ))
      (𝓝 (RCLike.re (f 0))) :=
    (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hre0 : 0 ≤ RCLike.re (f 0) :=
    ge_of_tendsto htend (Filter.eventually_of_mem self_mem_nhdsWithin hre_nonneg)
  rw [RCLike.nonneg_iff]
  refine ⟨by simpa [f] using hre0, ?_⟩
  simpa [f] using him_zero

/-- **Principal-minor criterion over `𝕜`**: a Hermitian matrix over `𝕜` (`ℝ` or `ℂ`) indexed by
any type `ι` is positive semidefinite if and only if all of its finite principal minors are
nonnegative in `ComplexOrder`. -/
theorem IsHermitian.posSemidef_iff_forall_principalMinor_nonneg [DecidableEq ι]
    {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) :
    A.PosSemidef ↔ ∀ s : Finset ι, 0 ≤ A.principalMinor s := by
  refine ⟨fun h s ↦ h.principalMinor_nonneg s, fun hmin ↦ ⟨hA, fun x ↦ ?_⟩⟩
  let s : Finset ι := x.support
  let e : Fin s.card ≃ s := s.equivFin.symm
  let B : Matrix (Fin s.card) (Fin s.card) 𝕜 := A.submatrix (Subtype.val ∘ e) (Subtype.val ∘ e)
  have hB_herm : B.IsHermitian := hA.submatrix _
  have hB_min : ∀ t : Finset (Fin s.card), 0 ≤ B.principalMinor t := by
    intro t
    let emb : Fin s.card ↪ ι := ⟨Subtype.val ∘ e, Subtype.val_injective.comp e.injective⟩
    change 0 ≤ (A.submatrix emb emb).principalMinor t
    rw [principalMinor_submatrix]
    exact hmin (t.map emb)
  have hB_psd : B.PosSemidef := (isHermitian_posSemidef_iff_principalMinor_fin hB_herm).mpr hB_min
  let v : Fin s.card → 𝕜 := fun i ↦ x (e i).1
  have hv := hB_psd.dotProduct_mulVec_nonneg v
  have hsum : star v ⬝ᵥ B *ᵥ v = x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * A i j * xj := by
    simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum, ← mul_assoc, B, v,
      Matrix.submatrix_apply, Function.comp_apply]
    have hinner (a : s) :
        (∑ j : Fin s.card, star (x a.1) * A a.1 (e j).1 * x (e j).1) =
          x.sum fun j xj ↦ star (x a.1) * A a.1 j * xj := by
      rw [Equiv.sum_comp e (fun b : s ↦ star (x a.1) * A a.1 b.1 * x b.1)]
      exact Finset.sum_coe_sort s (fun j ↦ star (x a.1) * A a.1 j * x j)
    rw [Equiv.sum_comp e (fun a : s ↦ ∑ j : Fin s.card, star (x a.1) * A a.1 (e j).1 * x (e j).1)]
    simp_rw [hinner]
    exact Finset.sum_coe_sort s (fun i ↦ x.sum fun j xj ↦ star (x i) * A i j * xj)
  exact hsum ▸ hv

/-- **Principal-minor criterion over `𝕜` (real-part form)**: a Hermitian matrix over `𝕜` indexed by
any type `ι` is positive semidefinite if and only if the real parts of all its finite principal
minors are nonnegative. -/
theorem IsHermitian.posSemidef_iff_forall_principalMinor_re_nonneg [DecidableEq ι]
    {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) :
    A.PosSemidef ↔ ∀ s : Finset ι, 0 ≤ RCLike.re (A.principalMinor s) := by
  rw [hA.posSemidef_iff_forall_principalMinor_nonneg]
  refine ⟨fun h s ↦ (RCLike.nonneg_iff.mp (h s)).1, fun h s ↦ ?_⟩
  rw [RCLike.nonneg_iff]
  exact ⟨h s, hA.im_principalMinor_eq_zero s⟩

end PrincipalMinorPSDRCLike

section Witnesses

/-- A non-real complex `2 × 2` Hermitian matrix whose principal minors are all nonnegative (`1, 1,
0`), witnessing genuine complex positive semidefiniteness. -/
theorem exists_complex_posSemidef_nonreal_finTwo :
    ∃ M : Matrix (Fin 2) (Fin 2) ℂ, M.PosSemidef ∧ M 0 1 ≠ 0 ∧ (M 0 1).im ≠ 0 := by
  let M : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 1
      | 0, 1 => Complex.I
      | 1, 0 => -Complex.I
      | 1, 1 => 1
  have hM_herm : M.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M]
  have hM_psd : M.PosSemidef := by
    rw [hM_herm.posSemidef_iff_forall_principalMinor_re_nonneg]
    intro s
    have hcases : s = ∅ ∨ s = {0} ∨ s = {1} ∨ s = Finset.univ := by
      by_cases h0 : (0 : Fin 2) ∈ s <;> by_cases h1 : (1 : Fin 2) ∈ s
      · right; right; right
        ext x
        fin_cases x <;> simp [h0, h1]
      · right; left
        ext x
        fin_cases x <;> simp [h0, h1]
      · right; right; left
        ext x
        fin_cases x <;> simp [h0, h1]
      · left
        ext x
        fin_cases x <;> simp [h0, h1]
    rcases hcases with rfl | rfl | rfl | rfl
    · simp
    · simp only [principalMinor_def]
      have hd : (M.submatrix (Subtype.val : ({0} : Finset (Fin 2)) → Fin 2) Subtype.val).det =
          M 0 0 := by
        let e : Fin 1 ≃ ({0} : Finset (Fin 2)) :=
          ⟨fun _ ↦ ⟨0, by simp⟩, fun _ ↦ 0, fun i ↦ (Fin.fin_one_eq_zero i).symm,
            fun ⟨x, hx⟩ ↦ Subtype.ext (Finset.mem_singleton.mp hx).symm⟩
        rw [← det_submatrix_equiv_self e]
        simp [e]
      rw [hd]
      simp [M]
    · simp only [principalMinor_def]
      have hd : (M.submatrix (Subtype.val : ({1} : Finset (Fin 2)) → Fin 2) Subtype.val).det =
          M 1 1 := by
        let e : Fin 1 ≃ ({1} : Finset (Fin 2)) :=
          ⟨fun _ ↦ ⟨1, by simp⟩, fun _ ↦ 0, fun i ↦ (Fin.fin_one_eq_zero i).symm,
            fun ⟨x, hx⟩ ↦ Subtype.ext (Finset.mem_singleton.mp hx).symm⟩
        rw [← det_submatrix_equiv_self e]
        simp [e]
      rw [hd]
      simp [M]
    · simp only [principalMinor_def]
      let e : Fin 2 ≃ (Finset.univ : Finset (Fin 2)) :=
        ⟨fun i ↦ ⟨i, Finset.mem_univ i⟩, Subtype.val, fun _ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
      have hsub : (M.submatrix Subtype.val Subtype.val).submatrix e e = M := by
        ext i j; rfl
      rw [← det_submatrix_equiv_self e, hsub, det_fin_two]
      simp [M, Complex.I_mul_I]
  exact ⟨M, hM_psd, by simp [M], by simp [M]⟩

/-- Sharpness witness showing that nonnegativity of all *leading* principal minors does not suffice
for positive semidefiniteness: `diag(0, -1)` has leading principal minors `1, 0, 0`, yet fails to
be positive semidefinite because its `{1}` principal minor is `-1`. -/
theorem exists_hermitian_leadingMinors_nonneg_not_posSemidef_finTwo :
    ∃ M : Matrix (Fin 2) (Fin 2) ℂ, M.IsHermitian ∧
      (∀ (p : ℕ) (hp : p ≤ 2), 0 ≤ M.leadingPrincipalMinor hp) ∧ ¬ M.PosSemidef := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := diagonal fun i ↦ if i = 0 then 0 else -1
  have hM_herm : M.IsHermitian :=
    isHermitian_diagonal_of_self_adjoint _ (by ext i; fin_cases i <;> simp)
  have hlead : ∀ (p : ℕ) (hp : p ≤ 2), 0 ≤ M.leadingPrincipalMinor hp := by
    intro p hp
    interval_cases p
    · simp
    · simp [M, leadingPrincipalMinor_def]
    · simp [M, leadingPrincipalMinor_self, det_diagonal]
  have hnot : ¬ M.PosSemidef := fun h ↦ by
    have h1 := h.diag_nonneg (i := 1)
    simp [M] at h1
    norm_num at h1
  exact ⟨M, hM_herm, hlead, hnot⟩

/-- Sharpness witness for complex Hermitian matrices showing that positive diagonal entries alone
do not ensure positive semidefiniteness when the `2 × 2` determinant is negative. -/
theorem exists_complex_hermitian_diag_pos_not_posSemidef_finTwo :
    ∃ M : Matrix (Fin 2) (Fin 2) ℂ, M.IsHermitian ∧
      (∀ i, 0 < M i i) ∧ ¬ M.PosSemidef := by
  let M : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 1
      | 0, 1 => 2 * Complex.I
      | 1, 0 => -(2 * Complex.I)
      | 1, 1 => 1
  have hM_herm : M.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M]
  have hdiag : ∀ i, 0 < M i i := fun i ↦ by fin_cases i <;> simp [M]
  have hnot : ¬ M.PosSemidef := fun h ↦ by
    have hdet := (RCLike.nonneg_iff.mp h.det_nonneg).1
    have hval : M.det = -3 := by
      rw [det_fin_two]
      simp [M]
      ring_nf
      simp [Complex.I_sq]
      norm_num
    rw [hval] at hdet
    norm_num at hdet
  exact ⟨M, hM_herm, hdiag, hnot⟩

end Witnesses

end Matrix

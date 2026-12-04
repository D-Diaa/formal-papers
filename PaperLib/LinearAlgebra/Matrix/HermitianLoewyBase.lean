module

public import PaperLib.LinearAlgebra.Matrix.OrthogonalProjectionMinor
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Complex Hermitian Loewy Rigidity: Small-Dimension Base Cases

This module develops phase-conjugation invariance, bordered-determinant and rank-1 update formulas,
off-diagonal bipartition blocks, and the base cases (`n ≤ 3` and `n = 4`) of the complex Hermitian
Loewy theorem (Loewy 1986). It supplies the foundation for the general `n`-dimensional theorem in
`PaperLib.LinearAlgebra.Matrix.HermitianLoewy` and the Hermitian idempotent Principal
Minor–Absolute Value Theorem in `PaperLib.LinearAlgebra.Matrix.HermitianPrincipalMinor`.

## Main declarations

* `Matrix.offDiagBlock`, `Matrix.offDiagBlock_apply`
* `Matrix.principalMinor_diagonal_unitary_conj`, `Matrix.IsHermitian.principalMinor_map_conj`
* `Matrix.det_fromBlocks_unit_left`, `Matrix.det_fromBlocks_unit_right`,
  `Matrix.det_fromBlocks_unit_zero_scale`, `Matrix.det_add_smul_vecMulVec_fromBlocks`
* `Matrix.IsHermitian.exists_unitary_diagonal_conj_or_map_star_of_card_le_three`
* `Matrix.IsHermitian.exists_unitary_diagonal_conj_or_map_star_fin_four`
-/

@[expose] public section

open scoped Matrix ComplexConjugate

namespace Matrix

/-! ### Phase conjugation, complex conjugation, and bordered determinant lemmas -/

section InvarianceAndBorder

variable {ι : Type*}

private noncomputable def unitPhase (z : ℂ) : ℂ :=
  if z = 0 then 1 else z / (‖z‖ : ℂ)

private lemma norm_unitPhase (z : ℂ) : ‖unitPhase z‖ = 1 := by
  by_cases hz : z = 0
  · simp [unitPhase, hz]
  · simp only [unitPhase, hz, ↓reduceIte, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg z)]
    exact div_self (norm_ne_zero_iff.mpr hz)

private lemma star_unitPhase_mul (z : ℂ) : star (unitPhase z) * z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · simp [unitPhase, hz]
  · have hn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    have hmul : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_pow]
    simp only [unitPhase, hz, ↓reduceIte, star_div₀, RCLike.star_def, Complex.conj_ofReal]
    rw [div_mul_eq_mul_div, ← RCLike.star_def, hmul, Complex.ofReal_pow, sq,
      mul_div_cancel_right₀ _ hn]

private lemma mul_star_unitPhase (z : ℂ) : z * star (unitPhase z) = (‖z‖ : ℂ) := by
  rw [mul_comm, star_unitPhase_mul]

private lemma norm_eq_one_mul_star {u : ℂ} (hu : ‖u‖ = 1) : u * star u = 1 := by
  rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; norm_num

private lemma norm_eq_one_star_mul {u : ℂ} (hu : ‖u‖ = 1) : star u * u = 1 := by
  rw [mul_comm, norm_eq_one_mul_star hu]

private lemma norm_eq_of_mul_star_eq {z w : ℂ} (h : z * star z = w * star w) : ‖z‖ = ‖w‖ := by
  have hz : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hw : w * star w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [hz, hw] at h
  have hsq : ‖z‖ ^ 2 = ‖w‖ ^ 2 := by exact_mod_cast h
  nlinarith [norm_nonneg z, norm_nonneg w]

private lemma im_sq_eq_of_norm_eq_of_re_eq {z w : ℂ} (hn : ‖z‖ = ‖w‖) (hr : z.re = w.re) :
    z.im ^ 2 = w.im ^ 2 := by
  have h1 : Complex.normSq z = Complex.normSq w := by
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hn]
  rw [Complex.normSq_apply, Complex.normSq_apply, hr] at h1
  nlinarith

private lemma diagonal_conj_apply [Fintype ι] [DecidableEq ι] (d : ι → ℂ) (A : Matrix ι ι ℂ)
    (i j : ι) :
    (diagonal d * A * (diagonal d)ᴴ) i j = d i * A i j * star (d j) := by
  rw [Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul]; rfl

private lemma isHermitian_diagonal_conj [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (d : ι → ℂ) :
    (diagonal d * H * (diagonal d)ᴴ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hH.eq, Matrix.mul_assoc]

/-- Diagonal unitary conjugation preserves all principal minors. -/
theorem principalMinor_diagonal_unitary_conj [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
    {d : ι → ℂ} (hd : ∀ i, ‖d i‖ = 1) (S : Finset ι) :
    (diagonal d * A * (diagonal d)ᴴ).principalMinor S = A.principalMinor S := by
  refine Matrix.principalMinor_eq_of_diagonal_intertwining S (d := d)
    (fun i ↦ (isUnit_iff_ne_zero.mpr (by
      intro h0
      have := hd i.1
      rw [h0, norm_zero] at this
      norm_num at this)).isRegular)
    (fun i j ↦ ?_)
  rw [diagonal_conj_apply, mul_assoc, mul_assoc, norm_eq_one_star_mul (hd j.1), mul_one]

private lemma isHermitian_map_conj {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    (H.map (starRingEnd ℂ)).IsHermitian := by
  ext i j
  have hij := congr_fun (congr_fun hH.eq i) j
  simp only [Matrix.conjTranspose_apply, Matrix.map_apply, RCLike.star_def] at hij ⊢
  exact congrArg (starRingEnd ℂ) hij

/-- Principal minors of a Hermitian complex matrix are real, hence unchanged by entrywise
complex conjugation. -/
theorem IsHermitian.principalMinor_map_conj [DecidableEq ι] {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (S : Finset ι) :
    (H.map (starRingEnd ℂ)).principalMinor S = H.principalMinor S := by
  rw [Matrix.principalMinor_map, Matrix.principalMinor_def]
  have hconj : H.submatrix (Subtype.val : S → ι) Subtype.val =
      (H.submatrix (Subtype.val : S → ι) Subtype.val)ᴴ := by
    ext i j
    have hij := congr_fun (congr_fun hH.eq i.1) j.1
    simpa [Matrix.conjTranspose_apply] using hij.symm
  conv_rhs => rw [hconj]
  rw [Matrix.det_conjTranspose, RCLike.star_def]

private lemma IsHermitian.im_diag_eq_zero {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (i : ι) :
    (H i i).im = 0 := by
  have h := congr_fun (congr_fun hH.eq i) i
  simp only [Matrix.conjTranspose_apply, RCLike.star_def] at h
  have him := congrArg Complex.im h
  simp only [Complex.conj_im] at him
  linarith

private lemma IsHermitian.diag_eq_re {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (i : ι) :
    H i i = ((H i i).re : ℂ) := by
  apply Complex.ext
  · simp
  · simp [hH.im_diag_eq_zero i]

private lemma hermitian_eq_of_lt {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hdiag : ∀ i, A i i = B i i) (hlt : ∀ i j, i < j → B i j = A i j) : B = A := by
  ext i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact hlt i j hij
  · exact (hdiag i).symm
  · have hAji : A i j = star (A j i) := by
      simpa [Matrix.conjTranspose_apply] using (congr_fun (congr_fun hA.eq i) j).symm
    have hBji : B i j = star (B j i) := by
      simpa [Matrix.conjTranspose_apply] using (congr_fun (congr_fun hB.eq i) j).symm
    rw [hBji, hAji, hlt j i hji]

private lemma hermitian_eq_map_conj_of_lt {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hdiag : ∀ i, A i i = B i i)
    (hlt : ∀ i j, i < j → B i j = (starRingEnd ℂ) (A i j)) :
    B = A.map (starRingEnd ℂ) := by
  ext i j
  rw [Matrix.map_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact hlt i j hij
  · rw [← hdiag i, hA.diag_eq_re i, Complex.conj_ofReal]
  · have hAji : A i j = star (A j i) := by
      simpa [Matrix.conjTranspose_apply] using (congr_fun (congr_fun hA.eq i) j).symm
    have hBji : B i j = star (B j i) := by
      simpa [Matrix.conjTranspose_apply] using (congr_fun (congr_fun hB.eq i) j).symm
    rw [hBji, hAji, hlt j i hji, RCLike.star_def]

private lemma hermitian_fin3_eq {A B : Matrix (Fin 3) (Fin 3) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hdiag : ∀ i, A i i = B i i)
    (h01 : B 0 1 = A 0 1) (h02 : B 0 2 = A 0 2) (h12 : B 1 2 = A 1 2) : B = A :=
  hermitian_eq_of_lt hA hB hdiag fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide) | exact h01 | exact h02 | exact h12

private lemma hermitian_fin3_eq_map_conj {A B : Matrix (Fin 3) (Fin 3) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hdiag : ∀ i, A i i = B i i)
    (h01 : B 0 1 = (starRingEnd ℂ) (A 0 1)) (h02 : B 0 2 = (starRingEnd ℂ) (A 0 2))
    (h12 : B 1 2 = (starRingEnd ℂ) (A 1 2)) : B = A.map (starRingEnd ℂ) :=
  hermitian_eq_map_conj_of_lt hA hB hdiag fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide) | exact h01 | exact h02 | exact h12

private lemma hermitian_fin4_eq {A B : Matrix (Fin 4) (Fin 4) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hdiag : ∀ i, A i i = B i i)
    (h01 : B 0 1 = A 0 1) (h02 : B 0 2 = A 0 2) (h03 : B 0 3 = A 0 3)
    (h12 : B 1 2 = A 1 2) (h13 : B 1 3 = A 1 3) (h23 : B 2 3 = A 2 3) : B = A :=
  hermitian_eq_of_lt hA hB hdiag fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first
      | exact absurd hij (by decide)
      | exact h01 | exact h02 | exact h03 | exact h12 | exact h13 | exact h23

private lemma hermitian_fin4_eq_map_conj {A B : Matrix (Fin 4) (Fin 4) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hdiag : ∀ i, A i i = B i i)
    (h01 : B 0 1 = (starRingEnd ℂ) (A 0 1)) (h02 : B 0 2 = (starRingEnd ℂ) (A 0 2))
    (h03 : B 0 3 = (starRingEnd ℂ) (A 0 3)) (h12 : B 1 2 = (starRingEnd ℂ) (A 1 2))
    (h13 : B 1 3 = (starRingEnd ℂ) (A 1 3)) (h23 : B 2 3 = (starRingEnd ℂ) (A 2 3)) :
    B = A.map (starRingEnd ℂ) :=
  hermitian_eq_map_conj_of_lt hA hB hdiag fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first
      | exact absurd hij (by decide)
      | exact h01 | exact h02 | exact h03 | exact h12 | exact h13 | exact h23

/-- Two complex Hermitian matrices with equal `1 × 1` and `2 × 2` principal minors have equal entry
moduli everywhere. -/
theorem IsHermitian.norm_entry_eq_of_principalMinor_eq [DecidableEq ι] {A B : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hPM : ∀ S : Finset ι, A.principalMinor S = B.principalMinor S)
    {i j : ι} (hij : i ≠ j) : ‖A i j‖ = ‖B i j‖ := by
  have hdiag : ∀ k, A k k = B k k := fun k ↦ by
    simpa [Matrix.principalMinor_singleton] using hPM {k}
  let e : Fin 2 ≃ ({i, j} : Finset ι) :=
    { toFun := fun k ↦ if k = 0 then ⟨i, by simp⟩ else ⟨j, by simp⟩
      invFun := fun x ↦ if x.1 = i then 0 else 1
      left_inv := fun k ↦ by fin_cases k <;> simp [hij.symm]
      right_inv := fun x ↦ by
        rcases Finset.mem_insert.mp x.2 with hx | hx
        · ext; simp [hx]
        · have hxj := Finset.mem_singleton.mp hx
          ext; simp [hxj, hij.symm] }
  have hdetA : A.principalMinor {i, j} = A i i * A j j - A i j * star (A i j) := by
    rw [Matrix.principalMinor_def, ← Matrix.det_submatrix_equiv_self e, Matrix.det_fin_two]
    have hji : A j i = star (A i j) := by
      simpa [Matrix.conjTranspose_apply] using (congr_fun (congr_fun hA.eq j) i).symm
    simp [e, hji]
  have hdetB : B.principalMinor {i, j} = B i i * B j j - B i j * star (B i j) := by
    rw [Matrix.principalMinor_def, ← Matrix.det_submatrix_equiv_self e, Matrix.det_fin_two]
    have hji : B j i = star (B i j) := by
      simpa [Matrix.conjTranspose_apply] using (congr_fun (congr_fun hB.eq j) i).symm
    simp [e, hji]
  have h2 := hPM {i, j}
  rw [hdetA, hdetB, hdiag i, hdiag j] at h2
  exact norm_eq_of_mul_star_eq (by linear_combination -h2)

/-- Normalize row `0` of a matrix over `ℂ` to nonnegative reals via unitary diagonal conjugation. -/
theorem exists_unitary_diagonal_normalize_row_zero {n : ℕ} [NeZero n]
    (H : Matrix (Fin n) (Fin n) ℂ) :
    ∃ d : Fin n → ℂ, (∀ i, ‖d i‖ = 1) ∧ d 0 = 1 ∧
      ∀ j : Fin n, j ≠ 0 → (diagonal d * H * (diagonal d)ᴴ) 0 j = (‖H 0 j‖ : ℂ) := by
  let d : Fin n → ℂ := fun i ↦ if i = 0 then 1 else unitPhase (H 0 i)
  refine ⟨d, fun i ↦ ?_, by simp [d], fun j hj ↦ ?_⟩
  · by_cases hi : i = 0
    · simp [d, hi]
    · simp [d, hi, norm_unitPhase]
  · rw [diagonal_conj_apply]
    simp only [d, ↓reduceIte, hj, one_mul, mul_star_unitPhase]

private lemma diagonal_conj_comp {n : ℕ} {H₁ H₂ H₃ : Matrix (Fin n) (Fin n) ℂ}
    {d₁ d₂ : Fin n → ℂ} (hd₁ : ∀ i, ‖d₁ i‖ = 1) (hd₂ : ∀ i, ‖d₂ i‖ = 1)
    (h1 : H₂ = diagonal d₁ * H₁ * (diagonal d₁)ᴴ)
    (h2 : H₃ = diagonal d₂ * H₂ * (diagonal d₂)ᴴ) :
    ∃ d : Fin n → ℂ, (∀ i, ‖d i‖ = 1) ∧ H₃ = diagonal d * H₁ * (diagonal d)ᴴ := by
  refine ⟨fun i ↦ d₂ i * d₁ i, fun i ↦ by simp [hd₁ i, hd₂ i], ?_⟩
  ext i j
  rw [h2, diagonal_conj_apply, h1, diagonal_conj_apply, diagonal_conj_apply]
  simp only [star_mul]
  ring

private lemma diagonal_conj_symm {n : ℕ} {H₁ H₂ : Matrix (Fin n) (Fin n) ℂ}
    {d : Fin n → ℂ} (hd : ∀ i, ‖d i‖ = 1) (h : H₂ = diagonal d * H₁ * (diagonal d)ᴴ) :
    H₁ = diagonal (fun i ↦ star (d i)) * H₂ * (diagonal (fun i ↦ star (d i)))ᴴ := by
  ext i j
  rw [diagonal_conj_apply, h, diagonal_conj_apply]
  simp only [star_star]
  calc
    H₁ i j = (star (d i) * d i) * H₁ i j * (star (d j) * d j) := by
      rw [norm_eq_one_star_mul (hd i), norm_eq_one_star_mul (hd j), one_mul, mul_one]
    _ = star (d i) * (d i * H₁ i j * star (d j)) * d j := by ring

private lemma diagonal_conj_map_conj {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℂ) :
    (diagonal d * H * (diagonal d)ᴴ).map (starRingEnd ℂ) =
      diagonal (fun i ↦ star (d i)) * (H.map (starRingEnd ℂ)) *
        (diagonal (fun i ↦ star (d i)))ᴴ := by
  ext i j
  simp only [Matrix.map_apply, diagonal_conj_apply, ← RCLike.star_def, star_mul, star_star]
  ring

/-- Lifting unitary diagonal conjugacy (up to complex conjugation) across preliminary unitary
diagonal normalizations `u₁, u₂`. -/
theorem lift_unitary_diagonal_conj_or_map_star {n : ℕ} {K₁ K₂ : Matrix (Fin n) (Fin n) ℂ}
    {u₁ u₂ : Fin n → ℂ} (hu₁ : ∀ i, ‖u₁ i‖ = 1) (hu₂ : ∀ i, ‖u₂ i‖ = 1)
    (h : ∃ d : Fin n → ℂ, (∀ i, ‖d i‖ = 1) ∧
      (diagonal u₂ * K₂ * (diagonal u₂)ᴴ =
        diagonal d * (diagonal u₁ * K₁ * (diagonal u₁)ᴴ) * (diagonal d)ᴴ ∨
      diagonal u₂ * K₂ * (diagonal u₂)ᴴ =
        diagonal d * ((diagonal u₁ * K₁ * (diagonal u₁)ᴴ).map (starRingEnd ℂ)) * (diagonal d)ᴴ)) :
    ∃ d : Fin n → ℂ, (∀ i, ‖d i‖ = 1) ∧
      (K₂ = diagonal d * K₁ * (diagonal d)ᴴ ∨
        K₂ = diagonal d * (K₁.map (starRingEnd ℂ)) * (diagonal d)ᴴ) := by
  rcases h with ⟨d, hd, hEq | hEq⟩
  · obtain ⟨w, hw, hBw⟩ := diagonal_conj_comp hu₁ hd rfl hEq
    have hK2 := diagonal_conj_symm hu₂ (H₁ := K₂) (H₂ := diagonal u₂ * K₂ * (diagonal u₂)ᴴ) rfl
    obtain ⟨v, hv, hK2v⟩ := diagonal_conj_comp hw (fun i ↦ by simp [hu₂ i]) hBw hK2
    exact ⟨v, hv, Or.inl hK2v⟩
  · have hAstar := diagonal_conj_map_conj K₁ u₁
    obtain ⟨w, hw, hBw⟩ := diagonal_conj_comp (fun i ↦ by simp [hu₁ i]) hd hAstar hEq
    have hK2 := diagonal_conj_symm hu₂ (H₁ := K₂) (H₂ := diagonal u₂ * K₂ * (diagonal u₂)ᴴ) rfl
    obtain ⟨v, hv, hK2v⟩ := diagonal_conj_comp hw (fun i ↦ by simp [hu₂ i]) hBw hK2
    exact ⟨v, hv, Or.inr hK2v⟩

/-- Left-bordered determinant decomposition over any commutative ring `R`. -/
theorem det_fromBlocks_unit_left {R : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (a : R) (u v : ι → R) (H : Matrix ι ι R) :
    (fromBlocks (diagonal fun _ : Unit ↦ a) (Matrix.of fun _ : Unit ↦ v)
        (Matrix.of fun i (_ : Unit) ↦ u i) H).det =
      a * H.det +
        (fromBlocks (0 : Matrix Unit Unit R) (Matrix.of fun _ : Unit ↦ v)
          (Matrix.of fun i (_ : Unit) ↦ u i) H).det := by
  let rv : Matrix Unit ι R := Matrix.of fun _ ↦ v
  let cu : Matrix ι Unit R := Matrix.of fun i _ ↦ u i
  let M : Matrix (Unit ⊕ ι) (Unit ⊕ ι) R := fromBlocks (diagonal fun _ : Unit ↦ a) rv cu H
  let M₁ : Matrix (Unit ⊕ ι) (Unit ⊕ ι) R := fromBlocks (diagonal fun _ : Unit ↦ a) rv 0 H
  let M₂ : Matrix (Unit ⊕ ι) (Unit ⊕ ι) R := fromBlocks (0 : Matrix Unit Unit R) rv cu H
  have hcol : M = M₁.updateCol (Sum.inl ()) (M.col (Sum.inl ())) := by
    ext x y; rcases x with ⟨⟩ | i <;> rcases y with ⟨⟩ | j <;> simp [M, M₁]
  have hupd : M.col (Sum.inl ()) = M₁.col (Sum.inl ()) + M₂.col (Sum.inl ()) := by
    ext x; rcases x with ⟨⟩ | i <;> simp [M, M₁, M₂]
  have hM : M = M₁.updateCol (Sum.inl ()) (M₁.col (Sum.inl ()) + M₂.col (Sum.inl ())) := by
    rw [← hupd, ← hcol]
  have hM₁ : M₁.updateCol (Sum.inl ()) (M₁.col (Sum.inl ())) = M₁ := by
    ext x y; rcases x with ⟨⟩ | i <;> rcases y with ⟨⟩ | j <;> simp [M₁]
  have hM₂ : M₁.updateCol (Sum.inl ()) (M₂.col (Sum.inl ())) = M₂ := by
    ext x y; rcases x with ⟨⟩ | i <;> rcases y with ⟨⟩ | j <;> simp [M₁, M₂]
  change M.det = a * H.det + M₂.det
  rw [hM, Matrix.det_updateCol_add, hM₁, hM₂, Matrix.det_fromBlocks_zero₂₁, Matrix.det_unique]
  rfl

/-- Right-bordered determinant decomposition over any commutative ring `R`. -/
theorem det_fromBlocks_unit_right {R : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι R) (u v : ι → R) (a : R) :
    (fromBlocks H (Matrix.of fun i (_ : Unit) ↦ u i) (Matrix.of fun _ : Unit ↦ v)
        (diagonal fun _ : Unit ↦ a)).det =
      a * H.det +
        (fromBlocks H (Matrix.of fun i (_ : Unit) ↦ u i) (Matrix.of fun _ : Unit ↦ v)
          (0 : Matrix Unit Unit R)).det := by
  have h1 :
      (fromBlocks H (Matrix.of fun i (_ : Unit) ↦ u i) (Matrix.of fun _ : Unit ↦ v)
          (diagonal fun _ : Unit ↦ a)).det =
        (fromBlocks (diagonal fun _ : Unit ↦ a) (Matrix.of fun _ : Unit ↦ v)
          (Matrix.of fun i (_ : Unit) ↦ u i) H).det := by
    rw [← Matrix.det_submatrix_equiv_self (Equiv.sumComm Unit ι)]
    congr 1; ext x y; rcases x with ⟨⟩ | i <;> rcases y with ⟨⟩ | j <;> rfl
  have h2 :
      (fromBlocks H (Matrix.of fun i (_ : Unit) ↦ u i) (Matrix.of fun _ : Unit ↦ v)
          (0 : Matrix Unit Unit R)).det =
        (fromBlocks (0 : Matrix Unit Unit R) (Matrix.of fun _ : Unit ↦ v)
          (Matrix.of fun i (_ : Unit) ↦ u i) H).det := by
    rw [← Matrix.det_submatrix_equiv_self (Equiv.sumComm Unit ι)]
    congr 1; ext x y; rcases x with ⟨⟩ | i <;> rcases y with ⟨⟩ | j <;> rfl
  rw [h1, h2, det_fromBlocks_unit_left]

/-- Scaling the border column by `α` and border row by `β` scales the zero-corner bordered
determinant by `α * β`. -/
theorem det_fromBlocks_unit_zero_scale {R : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι R) (u v : ι → R) (α β : R) :
    (fromBlocks H (Matrix.of fun i (_ : Unit) ↦ α * u i) (Matrix.of fun (_ : Unit) j ↦ β * v j)
        (0 : Matrix Unit Unit R)).det =
      (α * β) *
        (fromBlocks H (Matrix.of fun i (_ : Unit) ↦ u i) (Matrix.of fun _ : Unit ↦ v)
          (0 : Matrix Unit Unit R)).det := by
  let M0 := fromBlocks H (Matrix.of fun i (_ : Unit) ↦ u i) (Matrix.of fun _ : Unit ↦ v)
    (0 : Matrix Unit Unit R)
  let M1 := fromBlocks H (Matrix.of fun i (_ : Unit) ↦ α * u i) (Matrix.of fun _ : Unit ↦ v)
    (0 : Matrix Unit Unit R)
  let M2 := fromBlocks H (Matrix.of fun i (_ : Unit) ↦ α * u i)
    (Matrix.of fun (_ : Unit) j ↦ β * v j) (0 : Matrix Unit Unit R)
  have hcol : M1 = M0.updateCol (Sum.inr ()) (α • M0.col (Sum.inr ())) := by
    ext x y; rcases x with i | ⟨⟩ <;> rcases y with j | ⟨⟩ <;> simp [M0, M1]
  have hrow : M2 = M1.updateRow (Sum.inr ()) (β • M1.row (Sum.inr ())) := by
    ext x y; rcases x with i | ⟨⟩ <;> rcases y with j | ⟨⟩ <;> simp [M1, M2]
  have hM0 : M0.updateCol (Sum.inr ()) (M0.col (Sum.inr ())) = M0 := by
    ext x y; rcases y with j | ⟨⟩ <;> simp [M0]
  have hM1 : M1.updateRow (Sum.inr ()) (M1.row (Sum.inr ())) = M1 := by
    ext x y; rcases x with i | ⟨⟩ <;> simp [M1]
  change M2.det = (α * β) * M0.det
  rw [hrow, Matrix.det_updateRow_smul, hM1, hcol, Matrix.det_updateCol_smul, hM0]
  ring

/-- **Rank-1 update determinant formula** over any commutative ring `R`. -/
theorem det_add_smul_vecMulVec_fromBlocks {R : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι R) (u v : ι → R) (t : R) :
    (H + t • vecMulVec u v).det =
      H.det -
        t * (fromBlocks (0 : Matrix Unit Unit R) (Matrix.of fun _ : Unit ↦ v)
          (Matrix.of fun i (_ : Unit) ↦ u i) H).det := by
  let rv : Matrix Unit ι R := Matrix.of fun _ ↦ v
  let ctu : Matrix ι Unit R := Matrix.of fun i _ ↦ t * u i
  let L : Matrix (Unit ⊕ ι) (Unit ⊕ ι) R :=
    fromBlocks (1 : Matrix Unit Unit R) 0 (Matrix.of fun i (_ : Unit) ↦ -t * u i)
      (1 : Matrix ι ι R)
  let A : Matrix (Unit ⊕ ι) (Unit ⊕ ι) R :=
    fromBlocks (1 : Matrix Unit Unit R) rv ctu (H + t • vecMulVec u v)
  have hLA : L * A = fromBlocks (1 : Matrix Unit Unit R) rv 0 H := by
    rw [Matrix.fromBlocks_multiply]
    congr 1
    · simp
    · simp
    · ext i ⟨⟩; simp [ctu]
    · ext i j; simp [Matrix.mul_apply, rv, Matrix.vecMulVec_apply]; ring
  have hdetL : L.det = 1 := by simp [L]
  have hdetA : A.det = H.det := by
    have h := congrArg Matrix.det hLA
    rw [Matrix.det_mul, hdetL, one_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul] at h
    exact h
  have hA_exp := det_fromBlocks_unit_left (1 : R) (fun i ↦ t * u i) v (H + t • vecMulVec u v)
  have hA_eq :
      fromBlocks (diagonal fun _ : Unit ↦ (1 : R)) rv ctu (H + t • vecMulVec u v) = A := by
    ext x y; rcases x with ⟨⟩ | i <;> rcases y with ⟨⟩ | j <;> simp [A]
  rw [hA_eq, hdetA, one_mul] at hA_exp
  let B0 : Matrix (Unit ⊕ ι) (Unit ⊕ ι) R :=
    fromBlocks (0 : Matrix Unit Unit R) rv ctu (H + t • vecMulVec u v)
  have hLB0 : L * B0 = fromBlocks (0 : Matrix Unit Unit R) rv ctu H := by
    rw [Matrix.fromBlocks_multiply]
    congr 1
    · simp
    · simp
    · ext i ⟨⟩; simp [ctu]
    · ext i j; simp [Matrix.mul_apply, rv, Matrix.vecMulVec_apply]; ring
  have hdetB0 : B0.det =
      t * (fromBlocks (0 : Matrix Unit Unit R) rv (Matrix.of fun i (_ : Unit) ↦ u i) H).det := by
    have h := congrArg Matrix.det hLB0; rw [Matrix.det_mul, hdetL, one_mul] at h; rw [h]
    let M0 := fromBlocks (0 : Matrix Unit Unit R) rv (Matrix.of fun i (_ : Unit) ↦ u i) H
    have hcol : fromBlocks (0 : Matrix Unit Unit R) rv ctu H =
        M0.updateCol (Sum.inl ()) (t • M0.col (Sum.inl ())) := by
      ext x y; rcases x with ⟨⟩ | i <;> rcases y with ⟨⟩ | j <;> simp [M0, ctu]
    have hM0 : M0.updateCol (Sum.inl ()) (M0.col (Sum.inl ())) = M0 := by
      ext x y; rcases y with ⟨⟩ | j <;> simp [M0]
    rw [hcol, Matrix.det_updateCol_smul, hM0]
  have hfinal : H.det = (H + t • vecMulVec u v).det +
      t * (fromBlocks (0 : Matrix Unit Unit R) rv (Matrix.of fun i (_ : Unit) ↦ u i) H).det := by
    change H.det = (H + t • vecMulVec u v).det + B0.det at hA_exp
    rwa [hdetB0] at hA_exp
  exact eq_sub_of_add_eq hfinal.symm

end InvarianceAndBorder

/-! ### Off-diagonal block helpers and small-dimension base cases (`n ≤ 4`) -/

section LoewySmall

/-- Off-diagonal block `H[S, Sᶜ]` associated to a bipartition `S ⊆ Finset.univ`. -/
def offDiagBlock {ι R : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι R)
    (S : Finset ι) : Matrix S (Sᶜ : Finset ι) R :=
  H.submatrix Subtype.val Subtype.val

@[simp]
lemma offDiagBlock_apply {ι R : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι R)
    (S : Finset ι) (i : S) (j : (Sᶜ : Finset ι)) :
    H.offDiagBlock S i j = H i.1 j.1 := rfl

private lemma exists_unitary_diagonal_conj_or_map_star_fin_zero
    (H₁ H₂ : Matrix (Fin 0) (Fin 0) ℂ) :
    ∃ d : Fin 0 → ℂ, (∀ i, ‖d i‖ = 1) ∧
      (H₂ = diagonal d * H₁ * (diagonal d)ᴴ ∨
        H₂ = diagonal d * (H₁.map (starRingEnd ℂ)) * (diagonal d)ᴴ) :=
  ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, Or.inl (by ext i; exact Fin.elim0 i)⟩

private lemma exists_unitary_diagonal_conj_or_map_star_fin_one
    {H₁ H₂ : Matrix (Fin 1) (Fin 1) ℂ}
    (hPM : ∀ S : Finset (Fin 1), H₁.principalMinor S = H₂.principalMinor S) :
    ∃ d : Fin 1 → ℂ, (∀ i, ‖d i‖ = 1) ∧
      (H₂ = diagonal d * H₁ * (diagonal d)ᴴ ∨
        H₂ = diagonal d * (H₁.map (starRingEnd ℂ)) * (diagonal d)ᴴ) := by
  refine ⟨fun _ ↦ 1, fun _ ↦ by simp, Or.inl ?_⟩
  ext i j; fin_cases i; fin_cases j
  have h0 : H₁ 0 0 = H₂ 0 0 := by simpa [Matrix.principalMinor_singleton] using hPM {0}
  simpa using h0.symm

private lemma exists_unitary_diagonal_conj_fin_two
    {H₁ H₂ : Matrix (Fin 2) (Fin 2) ℂ} (hH₁ : H₁.IsHermitian) (hH₂ : H₂.IsHermitian)
    (hPM : ∀ S : Finset (Fin 2), H₁.principalMinor S = H₂.principalMinor S) :
    ∃ d : Fin 2 → ℂ, (∀ i, ‖d i‖ = 1) ∧ H₂ = diagonal d * H₁ * (diagonal d)ᴴ := by
  have hd0 : H₁ 0 0 = H₂ 0 0 := by simpa [Matrix.principalMinor_singleton] using hPM {0}
  have hd1 : H₁ 1 1 = H₂ 1 1 := by simpa [Matrix.principalMinor_singleton] using hPM {1}
  have hnorm : ‖H₁ 0 1‖ = ‖H₂ 0 1‖ := hH₁.norm_entry_eq_of_principalMinor_eq hH₂ hPM (by decide)
  let d : Fin 2 → ℂ := ![1, unitPhase (H₁ 0 1) * star (unitPhase (H₂ 0 1))]
  have hd : ∀ i, ‖d i‖ = 1 := fun i ↦ by fin_cases i <;> simp [d, norm_unitPhase]
  refine ⟨d, hd, ?_⟩
  have h01 : H₂ 0 1 = (diagonal d * H₁ * (diagonal d)ᴴ) 0 1 := by
    rw [diagonal_conj_apply]
    simp only [d, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, star_mul, star_star]
    calc
      H₂ 0 1 = unitPhase (H₂ 0 1) * (star (unitPhase (H₂ 0 1)) * H₂ 0 1) := by
        rw [← mul_assoc, norm_eq_one_mul_star (norm_unitPhase _), one_mul]
      _ = unitPhase (H₂ 0 1) * (‖H₂ 0 1‖ : ℂ) := by rw [star_unitPhase_mul]
      _ = unitPhase (H₂ 0 1) * (‖H₁ 0 1‖ : ℂ) := by rw [hnorm]
      _ = unitPhase (H₂ 0 1) * (H₁ 0 1 * star (unitPhase (H₁ 0 1))) := by rw [mul_star_unitPhase]
      _ = H₁ 0 1 * (unitPhase (H₂ 0 1) * star (unitPhase (H₁ 0 1))) := by ring
  refine hermitian_eq_of_lt (isHermitian_diagonal_conj hH₁ d) hH₂ (fun i ↦ ?_) (fun i j hij ↦ ?_)
  · rw [diagonal_conj_apply, mul_comm (d i), mul_assoc, norm_eq_one_mul_star (hd i), mul_one]
    fin_cases i
    · exact hd0
    · exact hd1
  · fin_cases i <;> fin_cases j <;> simp_all

private lemma exists_unitary_diagonal_conj_or_map_star_fin_three
    {H₁ H₂ : Matrix (Fin 3) (Fin 3) ℂ} (hH₁ : H₁.IsHermitian) (hH₂ : H₂.IsHermitian)
    (hPM : ∀ S : Finset (Fin 3), H₁.principalMinor S = H₂.principalMinor S) :
    ∃ d : Fin 3 → ℂ, (∀ i, ‖d i‖ = 1) ∧
      (H₂ = diagonal d * H₁ * (diagonal d)ᴴ ∨
        H₂ = diagonal d * (H₁.map (starRingEnd ℂ)) * (diagonal d)ᴴ) := by
  obtain ⟨u₁, hu₁, _, hnorm₁⟩ := exists_unitary_diagonal_normalize_row_zero H₁
  obtain ⟨u₂, hu₂, _, hnorm₂⟩ := exists_unitary_diagonal_normalize_row_zero H₂
  apply lift_unitary_diagonal_conj_or_map_star hu₁ hu₂
  set A := diagonal u₁ * H₁ * (diagonal u₁)ᴴ
  set B := diagonal u₂ * H₂ * (diagonal u₂)ᴴ
  have hA : A.IsHermitian := isHermitian_diagonal_conj hH₁ u₁
  have hB : B.IsHermitian := isHermitian_diagonal_conj hH₂ u₂
  have hPM_AB : ∀ S : Finset (Fin 3), A.principalMinor S = B.principalMinor S := fun S ↦ by
    rw [principalMinor_diagonal_unitary_conj _ hu₁, principalMinor_diagonal_unitary_conj _ hu₂,
      hPM S]
  have hdiag : ∀ i : Fin 3, A i i = B i i := fun i ↦ by
    simpa [Matrix.principalMinor_singleton] using hPM_AB {i}
  have hA01 : A 0 1 = (‖H₁ 0 1‖ : ℂ) := hnorm₁ 1 (by decide)
  have hA02 : A 0 2 = (‖H₁ 0 2‖ : ℂ) := hnorm₁ 2 (by decide)
  have hB01 : B 0 1 = (‖H₂ 0 1‖ : ℂ) := hnorm₂ 1 (by decide)
  have hB02 : B 0 2 = (‖H₂ 0 2‖ : ℂ) := hnorm₂ 2 (by decide)
  have hAB01 : A 0 1 = B 0 1 := by
    have h := hA.norm_entry_eq_of_principalMinor_eq hB hPM_AB (i := 0) (j := 1) (by decide)
    rw [hA01, hB01, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (norm_nonneg _)] at h
    rw [hA01, hB01, h]
  have hAB02 : A 0 2 = B 0 2 := by
    have h := hA.norm_entry_eq_of_principalMinor_eq hB hPM_AB (i := 0) (j := 2) (by decide)
    rw [hA02, hB02, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (norm_nonneg _)] at h
    rw [hA02, hB02, h]
  have hA_herm : ∀ i j : Fin 3, A j i = star (A i j) := fun i j ↦ by
    simpa [Matrix.conjTranspose_apply] using (congr_fun (congr_fun hA.eq j) i).symm
  have hB_herm : ∀ i j : Fin 3, B j i = star (B i j) := fun i j ↦ by
    simpa [Matrix.conjTranspose_apply] using (congr_fun (congr_fun hB.eq j) i).symm
  have h12_norm : ‖A 1 2‖ = ‖B 1 2‖ :=
    hA.norm_entry_eq_of_principalMinor_eq hB hPM_AB (by decide)
  by_cases h01_zero : A 0 1 = 0
  · let w : ℂ := unitPhase (B 1 2) * star (unitPhase (A 1 2))
    have hw : ‖w‖ = 1 := by simp [w, norm_unitPhase]
    let d : Fin 3 → ℂ := ![1, w, 1]
    have hd : ∀ i, ‖d i‖ = 1 := fun i ↦ by fin_cases i <;> simp [d, hw]
    have h12 : B 1 2 = w * A 1 2 := by
      calc
        B 1 2 = unitPhase (B 1 2) * (star (unitPhase (B 1 2)) * B 1 2) := by
          rw [← mul_assoc, norm_eq_one_mul_star (norm_unitPhase _), one_mul]
        _ = unitPhase (B 1 2) * (‖B 1 2‖ : ℂ) := by rw [star_unitPhase_mul]
        _ = unitPhase (B 1 2) * (‖A 1 2‖ : ℂ) := by rw [h12_norm]
        _ = unitPhase (B 1 2) * (star (unitPhase (A 1 2)) * A 1 2) := by rw [star_unitPhase_mul]
        _ = w * A 1 2 := by ring
    refine ⟨d, hd, Or.inl (hermitian_fin3_eq (isHermitian_diagonal_conj hA d) hB
      (fun i ↦ ?_) ?_ ?_ ?_)⟩
    · rw [diagonal_conj_apply, mul_comm (d i), mul_assoc, norm_eq_one_mul_star (hd i), mul_one]
      exact hdiag i
    · rw [diagonal_conj_apply]; simp [d, ← hAB01, h01_zero]
    · rw [diagonal_conj_apply]; simp [d, hAB02]
    · rw [diagonal_conj_apply]; simp [d, h12]
  · by_cases h02_zero : A 0 2 = 0
    · let w : ℂ := unitPhase (A 1 2) * star (unitPhase (B 1 2))
      have hw : ‖w‖ = 1 := by simp [w, norm_unitPhase]
      let d : Fin 3 → ℂ := ![1, 1, w]
      have hd : ∀ i, ‖d i‖ = 1 := fun i ↦ by fin_cases i <;> simp [d, hw]
      have h12 : B 1 2 = A 1 2 * star w := by
        simp only [w, star_mul, star_star]
        calc
          B 1 2 = unitPhase (B 1 2) * (star (unitPhase (B 1 2)) * B 1 2) := by
            rw [← mul_assoc, norm_eq_one_mul_star (norm_unitPhase _), one_mul]
          _ = unitPhase (B 1 2) * (‖B 1 2‖ : ℂ) := by rw [star_unitPhase_mul]
          _ = unitPhase (B 1 2) * (‖A 1 2‖ : ℂ) := by rw [h12_norm]
          _ = unitPhase (B 1 2) * (A 1 2 * star (unitPhase (A 1 2))) := by rw [mul_star_unitPhase]
          _ = A 1 2 * (unitPhase (B 1 2) * star (unitPhase (A 1 2))) := by ring
      refine ⟨d, hd, Or.inl (hermitian_fin3_eq (isHermitian_diagonal_conj hA d) hB
        (fun i ↦ ?_) ?_ ?_ ?_)⟩
      · rw [diagonal_conj_apply, mul_comm (d i), mul_assoc, norm_eq_one_mul_star (hd i), mul_one]
        exact hdiag i
      · rw [diagonal_conj_apply]; simp [d, hAB01]
      · rw [diagonal_conj_apply]; simp [d, ← hAB02, h02_zero]
      · rw [diagonal_conj_apply]; simp [d, h12]
    · have hdet : A.det = B.det := by simpa [Matrix.principalMinor_univ] using hPM_AB Finset.univ
      rw [Matrix.det_fin_three, Matrix.det_fin_three] at hdet
      have hA10 : A 1 0 = A 0 1 := by
        rw [hA_herm 0 1, hA01, RCLike.star_def, Complex.conj_ofReal]
      have hA20 : A 2 0 = A 0 2 := by
        rw [hA_herm 0 2, hA02, RCLike.star_def, Complex.conj_ofReal]
      have hB10 : B 1 0 = B 0 1 := by
        rw [hB_herm 0 1, hB01, RCLike.star_def, Complex.conj_ofReal]
      have hB20 : B 2 0 = B 0 2 := by
        rw [hB_herm 0 2, hB02, RCLike.star_def, Complex.conj_ofReal]
      have h12_prod : A 1 2 * star (A 1 2) = B 1 2 * star (B 1 2) := by
        simp only [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, h12_norm]
      rw [hA10, hA20, hB10, hB20, hA_herm 1 2, hB_herm 1 2,
        ← hAB01, ← hAB02, ← hdiag 0, ← hdiag 1, ← hdiag 2] at hdet
      have hdiff : A 0 1 * A 0 2 * ((A 1 2 + star (A 1 2)) - (B 1 2 + star (B 1 2))) = 0 := by
        linear_combination hdet + A 0 0 * h12_prod
      have hsum_eq : A 1 2 + star (A 1 2) = B 1 2 + star (B 1 2) :=
        sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (mul_ne_zero h01_zero h02_zero))
      have hre : (A 1 2).re = (B 1 2).re := by
        have h := congrArg Complex.re hsum_eq
        simp only [Complex.add_re, RCLike.star_def, Complex.conj_re] at h
        linarith
      have him_sq : (A 1 2).im ^ 2 = (B 1 2).im ^ 2 := im_sq_eq_of_norm_eq_of_re_eq h12_norm hre
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp him_sq with him | him
      · have h12 : B 1 2 = A 1 2 := Complex.ext hre.symm him.symm
        have hBA : B = A := hermitian_fin3_eq hA hB hdiag hAB01.symm hAB02.symm h12
        exact ⟨fun _ ↦ 1, fun _ ↦ by simp, Or.inl (by ext i j; simp [hBA])⟩
      · have h12 : B 1 2 = (starRingEnd ℂ) (A 1 2) := Complex.ext hre.symm (by simp [him])
        have hA01_conj : (starRingEnd ℂ) (A 0 1) = A 0 1 := by rw [hA01, Complex.conj_ofReal]
        have hA02_conj : (starRingEnd ℂ) (A 0 2) = A 0 2 := by rw [hA02, Complex.conj_ofReal]
        have hBA : B = A.map (starRingEnd ℂ) :=
          hermitian_fin3_eq_map_conj hA hB hdiag
            (by rw [← hAB01, hA01_conj]) (by rw [← hAB02, hA02_conj]) h12
        exact ⟨fun _ ↦ 1, fun _ ↦ by simp, Or.inr (by ext i j; simp [hBA])⟩

/-- **Small-dimension Hermitian Loewy Theorem (`Fintype.card ι ≤ 3`).** If `H₁, H₂ : Matrix ι ι ℂ`
are Hermitian matrices of size at most `3` with identical principal minors of all orders, then `H₂`
is diagonally unitarily conjugate either to `H₁` or to `H₁.map (starRingEnd ℂ)`. -/
theorem IsHermitian.exists_unitary_diagonal_conj_or_map_star_of_card_le_three
    {ι : Type*} [Fintype ι] [DecidableEq ι] {H₁ H₂ : Matrix ι ι ℂ}
    (hH₁ : H₁.IsHermitian) (hH₂ : H₂.IsHermitian)
    (hcard : Fintype.card ι ≤ 3)
    (hPM : ∀ S : Finset ι, H₁.principalMinor S = H₂.principalMinor S) :
    ∃ d : ι → ℂ, (∀ i, ‖d i‖ = 1) ∧
      (H₂ = diagonal d * H₁ * (diagonal d)ᴴ ∨
        H₂ = diagonal d * (H₁.map (starRingEnd ℂ)) * (diagonal d)ᴴ) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let A₁ := H₁.submatrix e e
  let A₂ := H₂.submatrix e e
  have hA₁ : A₁.IsHermitian := by
    ext i j
    simpa [A₁, Matrix.conjTranspose_apply] using congr_fun (congr_fun hH₁.eq (e i)) (e j)
  have hA₂ : A₂.IsHermitian := by
    ext i j
    simpa [A₂, Matrix.conjTranspose_apply] using congr_fun (congr_fun hH₂.eq (e i)) (e j)
  have hPM' : ∀ S : Finset (Fin (Fintype.card ι)), A₁.principalMinor S = A₂.principalMinor S := by
    intro S
    change (H₁.submatrix e.toEmbedding e.toEmbedding).principalMinor S =
      (H₂.submatrix e.toEmbedding e.toEmbedding).principalMinor S
    rw [Matrix.principalMinor_submatrix H₁ e.toEmbedding S,
      Matrix.principalMinor_submatrix H₂ e.toEmbedding S, hPM]
  suffices ∃ d : Fin (Fintype.card ι) → ℂ, (∀ i, ‖d i‖ = 1) ∧
      (A₂ = diagonal d * A₁ * (diagonal d)ᴴ ∨
        A₂ = diagonal d * (A₁.map (starRingEnd ℂ)) * (diagonal d)ᴴ) by
    rcases this with ⟨d, hd, hEq | hEq⟩
    · refine ⟨d ∘ e.symm, fun i ↦ hd (e.symm i), Or.inl ?_⟩
      ext i j
      have hij := congr_fun (congr_fun hEq (e.symm i)) (e.symm j)
      simpa [A₁, A₂, diagonal_conj_apply] using hij
    · refine ⟨d ∘ e.symm, fun i ↦ hd (e.symm i), Or.inr ?_⟩
      ext i j
      have hij := congr_fun (congr_fun hEq (e.symm i)) (e.symm j)
      simpa [A₁, A₂, diagonal_conj_apply, Matrix.map_apply] using hij
  have hfin : ∀ (m : ℕ), m ≤ 3 →
      ∀ (M₁ M₂ : Matrix (Fin m) (Fin m) ℂ),
        M₁.IsHermitian → M₂.IsHermitian →
        (∀ S : Finset (Fin m), M₁.principalMinor S = M₂.principalMinor S) →
        ∃ d : Fin m → ℂ, (∀ i, ‖d i‖ = 1) ∧
          (M₂ = diagonal d * M₁ * (diagonal d)ᴴ ∨
            M₂ = diagonal d * (M₁.map (starRingEnd ℂ)) * (diagonal d)ᴴ) := by
    intro m hm M₁ M₂ hM₁ hM₂ hM
    match m with
    | 0 => exact exists_unitary_diagonal_conj_or_map_star_fin_zero M₁ M₂
    | 1 => exact exists_unitary_diagonal_conj_or_map_star_fin_one hM
    | 2 =>
      obtain ⟨d, hd, heq⟩ := exists_unitary_diagonal_conj_fin_two hM₁ hM₂ hM
      exact ⟨d, hd, Or.inl heq⟩
    | 3 => exact exists_unitary_diagonal_conj_or_map_star_fin_three hM₁ hM₂ hM
  exact hfin (Fintype.card ι) hcard A₁ A₂ hA₁ hA₂ hPM'

/-- In a `3`-connected `n × n` matrix (`n ≥ 4`), every row has at least `2` nonzero off-diagonal
entries. -/
theorem two_le_card_offDiag_ne_zero {n : ℕ} (hn : 4 ≤ n) {H : Matrix (Fin n) (Fin n) ℂ}
    (hConn : ∀ S : Finset (Fin n), 2 ≤ S.card → S.card ≤ n - 2 → 2 ≤ (offDiagBlock H S).rank)
    (i : Fin n) :
    2 ≤ (Finset.univ.filter fun j : Fin n ↦ j ≠ i ∧ H i j ≠ 0).card := by
  by_contra hlt
  push Not at hlt
  let N := Finset.univ.filter fun j : Fin n ↦ j ≠ i ∧ H i j ≠ 0
  have hNcard : N.card ≤ 1 := Nat.lt_succ_iff.mp hlt
  have hex : ∃ j : Fin n, j ≠ i ∧ ∀ k : Fin n, k ≠ i → k ≠ j → H i k = 0 := by
    by_cases hne : N.Nonempty
    · obtain ⟨j, hj⟩ := hne
      have hj' := Finset.mem_filter.mp hj
      refine ⟨j, hj'.2.1, fun k hki hkj ↦ ?_⟩
      by_contra hnz
      have hk : k ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hki, hnz⟩
      have h2 : 2 ≤ N.card := by
        have hsub : ({j, k} : Finset (Fin n)) ⊆ N := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact hj
          · rw [Finset.mem_singleton.mp hx]; exact hk
        have hc := Finset.card_le_card hsub
        rwa [Finset.card_pair hkj.symm] at hc
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
      obtain ⟨j, hj⟩ := exists_ne i
      refine ⟨j, hj, fun k hki _ ↦ ?_⟩
      by_contra hnz
      have hk : k ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hki, hnz⟩
      rw [hne] at hk
      exact Finset.notMem_empty k hk
  obtain ⟨j, hji, hzero⟩ := hex
  let S : Finset (Fin n) := {i, j}
  have hScard : S.card = 2 := Finset.card_pair hji.symm
  have hrank := hConn S (by omega) (by omega)
  have hle1 : (offDiagBlock H S).rank ≤ 1 := by
    rw [Matrix.rank_le_iff_forall_det_submatrix_eq_zero]
    intro r c
    have hi_mem : (⟨i, by simp [S]⟩ : S) = r 0 ∨ (⟨i, by simp [S]⟩ : S) = r 1 := by
      have h0 : (r 0).1 = i ∨ (r 0).1 = j :=
        (Finset.mem_insert.mp (r 0).2).imp id Finset.mem_singleton.mp
      have h1 : (r 1).1 = i ∨ (r 1).1 = j :=
        (Finset.mem_insert.mp (r 1).2).imp id Finset.mem_singleton.mp
      rcases h0 with h0 | h0
      · exact Or.inl (Subtype.ext h0.symm)
      · rcases h1 with h1 | h1
        · exact Or.inr (Subtype.ext h1.symm)
        · exact False.elim (by
            have := r.injective (Subtype.ext (h0.trans h1.symm))
            norm_num at this)
    rcases hi_mem with h0 | h1
    · refine Matrix.det_eq_zero_of_row_eq_zero (0 : Fin 2) fun col ↦ ?_
      have hc : (c col).1 ∉ S := Finset.mem_compl.mp (c col).2
      have hci : (c col).1 ≠ i := fun h ↦ hc (by simp [S, h])
      have hcj : (c col).1 ≠ j := fun h ↦ hc (by simp [S, h])
      change H (r 0).1 (c col).1 = 0
      rw [← h0]
      exact hzero _ hci hcj
    · refine Matrix.det_eq_zero_of_row_eq_zero (1 : Fin 2) fun col ↦ ?_
      have hc : (c col).1 ∉ S := Finset.mem_compl.mp (c col).2
      have hci : (c col).1 ≠ i := fun h ↦ hc (by simp [S, h])
      have hcj : (c col).1 ≠ j := fun h ↦ hc (by simp [S, h])
      change H (r 1).1 (c col).1 = 0
      rw [← h1]
      exact hzero _ hci hcj
  omega

/-- Simultaneous permutation preserves the `3`-connectivity off-diagonal rank condition. -/
theorem hConn_submatrix_equiv {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ} (σ : Equiv.Perm (Fin n))
    (hConn : ∀ S : Finset (Fin n), 2 ≤ S.card → S.card ≤ n - 2 → 2 ≤ (offDiagBlock H S).rank) :
    ∀ S : Finset (Fin n), 2 ≤ S.card → S.card ≤ n - 2 →
      2 ≤ (offDiagBlock (H.submatrix σ σ) S).rank := by
  intro S hS1 hS2
  let T : Finset (Fin n) := S.map σ.toEmbedding
  have hTcard : T.card = S.card := Finset.card_map _
  have hrankT := hConn T (by omega) (by omega)
  let e1 : S ≃ T := S.equivMap σ.toEmbedding
  let e2 : (Sᶜ : Finset (Fin n)) ≃ (Tᶜ : Finset (Fin n)) :=
    { toFun := fun x ↦ ⟨σ x.1, by
        rw [Finset.mem_compl]
        intro hmem
        rcases Finset.mem_map.mp hmem with ⟨y, hy, hyx⟩
        have := σ.injective hyx
        subst this
        exact Finset.mem_compl.mp x.2 hy⟩
      invFun := fun y ↦ ⟨σ.symm y.1, by
        rw [Finset.mem_compl]
        intro hmem
        have hTmem : y.1 ∈ T := Finset.mem_map.mpr ⟨σ.symm y.1, hmem, by simp⟩
        exact Finset.mem_compl.mp y.2 hTmem⟩
      left_inv := fun x ↦ Subtype.ext (by simp)
      right_inv := fun y ↦ Subtype.ext (by simp) }
  have hsub : offDiagBlock (H.submatrix σ σ) S = (offDiagBlock H T).submatrix e1 e2 := by
    ext x y; rfl
  rw [hsub, Matrix.rank_submatrix]
  exact hrankT

/-- Unitary diagonal conjugation preserves the `3`-connectivity off-diagonal rank condition. -/
theorem hConn_diagonal_conj {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ} {u : Fin n → ℂ}
    (hu : ∀ i, ‖u i‖ = 1)
    (hConn : ∀ S : Finset (Fin n), 2 ≤ S.card → S.card ≤ n - 2 → 2 ≤ (offDiagBlock H S).rank) :
    ∀ S : Finset (Fin n), 2 ≤ S.card → S.card ≤ n - 2 →
      2 ≤ (offDiagBlock (diagonal u * H * (diagonal u)ᴴ) S).rank := by
  intro S h1 h2
  have hsub : offDiagBlock (diagonal u * H * (diagonal u)ᴴ) S =
      diagonal (fun x : S ↦ u x.1) * offDiagBlock H S *
        (diagonal (fun y : (Sᶜ : Finset (Fin n)) ↦ u y.1))ᴴ := by
    ext x y
    simp [offDiagBlock, Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hunitL : IsUnit (diagonal fun x : S ↦ u x.1).det := by
    rw [Matrix.det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro x _ h0; have := hu x.1; rw [h0, norm_zero] at this; norm_num at this
  have hunitR : IsUnit ((diagonal fun y : (Sᶜ : Finset (Fin n)) ↦ u y.1)ᴴ).det := by
    rw [Matrix.diagonal_conjTranspose, Matrix.det_diagonal, isUnit_iff_ne_zero,
      Finset.prod_ne_zero_iff]
    intro y _ h0; have := hu y.1
    have h0' : u y.1 = 0 := by simpa [RCLike.star_def] using congrArg (starRingEnd ℂ) h0
    rw [h0', norm_zero] at this; norm_num at this
  rw [hsub, Matrix.rank_mul_eq_left_of_isUnit_det _ _ hunitR,
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ hunitL]
  exact hConn S h1 h2

private lemma det_fin_four {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) :
    M.det =
      M 0 0 * (M 1 1 * M 2 2 * M 3 3 - M 1 1 * M 2 3 * M 3 2 -
        M 1 2 * M 2 1 * M 3 3 + M 1 2 * M 2 3 * M 3 1 +
        M 1 3 * M 2 1 * M 3 2 - M 1 3 * M 2 2 * M 3 1) -
      M 0 1 * (M 1 0 * M 2 2 * M 3 3 - M 1 0 * M 2 3 * M 3 2 -
        M 1 2 * M 2 0 * M 3 3 + M 1 2 * M 2 3 * M 3 0 +
        M 1 3 * M 2 0 * M 3 2 - M 1 3 * M 2 2 * M 3 0) +
      M 0 2 * (M 1 0 * M 2 1 * M 3 3 - M 1 0 * M 2 3 * M 3 1 -
        M 1 1 * M 2 0 * M 3 3 + M 1 1 * M 2 3 * M 3 0 +
        M 1 3 * M 2 0 * M 3 1 - M 1 3 * M 2 1 * M 3 0) -
      M 0 3 * (M 1 0 * M 2 1 * M 3 2 - M 1 0 * M 2 2 * M 3 1 -
        M 1 1 * M 2 0 * M 3 2 + M 1 1 * M 2 2 * M 3 0 +
        M 1 2 * M 2 0 * M 3 1 - M 1 2 * M 2 1 * M 3 0) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_mul, Fin.val_two,
    neg_sq, Matrix.submatrix_apply, Matrix.det_fin_three, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Fin.succAbove]
  have h3 : (-1 : R) ^ (3 : Fin 4).val = -1 := by change (-1 : R) ^ 3 = -1; ring
  rw [h3]
  simp only [Fin.lt_def, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_castSucc]
  norm_num
  ring

private lemma loewy_fin_four_flip_contradiction {M₁ M₂ : Matrix (Fin 4) (Fin 4) ℂ}
    (hM₁ : M₁.IsHermitian) (hM₂ : M₂.IsHermitian)
    (hPM : ∀ S : Finset (Fin 4), M₁.principalMinor S = M₂.principalMinor S)
    (hConn : ∀ S : Finset (Fin 4), 2 ≤ S.card → S.card ≤ 2 → 2 ≤ (offDiagBlock M₁ S).rank)
    (hrow : ∀ j : Fin 4, j ≠ 0 → ∃ s : ℝ, 0 < s ∧ M₁ 0 j = (s : ℂ) ∧ M₂ 0 j = (s : ℂ))
    {p q r : Fin 4} (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (hpq : p ≠ q) (hqr : q ≠ r) (hpr : p ≠ r)
    (hEq_pq : M₂ p q = M₁ p q) (hEq_qr : M₂ q r = M₁ q r)
    (hFlip_pr : M₂ p r = (starRingEnd ℂ) (M₁ p r))
    (him_pr : (M₁ p r).im ≠ 0) (him_pq : (M₁ p q).im ≠ 0) : False := by
  let f : Fin 4 → Fin 4 := ![0, p, q, r]
  have hf_inj : Function.Injective f := by
    intro a b hab
    fin_cases a <;> fin_cases b <;>
      simp_all [f, hp.symm, hq.symm, hr.symm, hpq.symm, hqr.symm, hpr.symm]
  let τ : Equiv.Perm (Fin 4) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  set X := M₁.submatrix τ τ
  set Y := M₂.submatrix τ τ
  have hX : X.IsHermitian := by
    ext i j; simpa [X, Matrix.conjTranspose_apply] using congr_fun (congr_fun hM₁.eq (τ i)) (τ j)
  have hY : Y.IsHermitian := by
    ext i j; simpa [Y, Matrix.conjTranspose_apply] using congr_fun (congr_fun hM₂.eq (τ i)) (τ j)
  have hPM_XY : ∀ S : Finset (Fin 4), X.principalMinor S = Y.principalMinor S := fun S ↦ by
    change (M₁.submatrix τ.toEmbedding τ.toEmbedding).principalMinor S =
      (M₂.submatrix τ.toEmbedding τ.toEmbedding).principalMinor S
    rw [Matrix.principalMinor_submatrix M₁ τ.toEmbedding S,
      Matrix.principalMinor_submatrix M₂ τ.toEmbedding S, hPM]
  have hConn_X : ∀ S : Finset (Fin 4), 2 ≤ S.card → S.card ≤ 2 → 2 ≤ (offDiagBlock X S).rank :=
    hConn_submatrix_equiv τ hConn
  obtain ⟨r1, _, hr1X, hr1Y⟩ := hrow p hp
  obtain ⟨r2, hr2_pos, hr2X, hr2Y⟩ := hrow q hq
  obtain ⟨r3, _, hr3X, hr3Y⟩ := hrow r hr
  have hX_herm : ∀ i j, X j i = star (X i j) := fun i j ↦ by
    simpa [Matrix.conjTranspose_apply] using (congr_fun (congr_fun hX.eq j) i).symm
  have hY_herm : ∀ i j, Y j i = star (Y i j) := fun i j ↦ by
    simpa [Matrix.conjTranspose_apply] using (congr_fun (congr_fun hY.eq j) i).symm
  have hXY_diag : ∀ k, X k k = Y k k := fun k ↦ by
    simpa [Matrix.principalMinor_singleton] using hPM_XY {k}
  have hX01 : X 0 1 = (r1 : ℂ) := hr1X
  have hY01 : Y 0 1 = (r1 : ℂ) := hr1Y
  have hX02 : X 0 2 = (r2 : ℂ) := hr2X
  have hY02 : Y 0 2 = (r2 : ℂ) := hr2Y
  have hX03 : X 0 3 = (r3 : ℂ) := hr3X
  have hY03 : Y 0 3 = (r3 : ℂ) := hr3Y
  have hXY12 : Y 1 2 = X 1 2 := hEq_pq
  have hXY23 : Y 2 3 = X 2 3 := hEq_qr
  have hXY13 : Y 1 3 = (starRingEnd ℂ) (X 1 3) := hFlip_pr
  have hX13_im : (X 1 3).im ≠ 0 := him_pr
  have hX12_im : (X 1 2).im ≠ 0 := him_pq
  set x12 : ℝ := (X 1 2).re
  set y12 : ℝ := (X 1 2).im
  set x13 : ℝ := (X 1 3).re
  set y13 : ℝ := (X 1 3).im
  set x23 : ℝ := (X 2 3).re
  set y23 : ℝ := (X 2 3).im
  have hX12_eq : X 1 2 = (x12 : ℂ) + (y12 : ℂ) * Complex.I := (Complex.re_add_im (X 1 2)).symm
  have hX13_eq : X 1 3 = (x13 : ℂ) + (y13 : ℂ) * Complex.I := (Complex.re_add_im (X 1 3)).symm
  have hX23_eq : X 2 3 = (x23 : ℂ) + (y23 : ℂ) * Complex.I := (Complex.re_add_im (X 2 3)).symm
  have hY13_eq : Y 1 3 = (x13 : ℂ) - (y13 : ℂ) * Complex.I := by
    rw [hXY13, hX13_eq, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
    ring
  have hX21 : X 2 1 = (x12 : ℂ) - (y12 : ℂ) * Complex.I := by
    rw [hX_herm 1 2, RCLike.star_def, hX12_eq, map_add, map_mul, Complex.conj_ofReal,
      Complex.conj_ofReal, Complex.conj_I]; ring
  have hX31 : X 3 1 = (x13 : ℂ) - (y13 : ℂ) * Complex.I := by
    rw [hX_herm 1 3, RCLike.star_def, hX13_eq, map_add, map_mul, Complex.conj_ofReal,
      Complex.conj_ofReal, Complex.conj_I]; ring
  have hX32 : X 3 2 = (x23 : ℂ) - (y23 : ℂ) * Complex.I := by
    rw [hX_herm 2 3, RCLike.star_def, hX23_eq, map_add, map_mul, Complex.conj_ofReal,
      Complex.conj_ofReal, Complex.conj_I]; ring
  have hY21 : Y 2 1 = (x12 : ℂ) - (y12 : ℂ) * Complex.I := by
    rw [hY_herm 1 2, hXY12, ← hX_herm 1 2, hX21]
  have hY31 : Y 3 1 = (x13 : ℂ) + (y13 : ℂ) * Complex.I := by
    rw [hY_herm 1 3, hXY13, RCLike.star_def, Complex.conj_conj, hX13_eq]
  have hY32 : Y 3 2 = (x23 : ℂ) - (y23 : ℂ) * Complex.I := by
    rw [hY_herm 2 3, hXY23, ← hX_herm 2 3, hX32]
  have hX10 : X 1 0 = (r1 : ℂ) := by rw [hX_herm 0 1, hX01, RCLike.star_def, Complex.conj_ofReal]
  have hX20 : X 2 0 = (r2 : ℂ) := by rw [hX_herm 0 2, hX02, RCLike.star_def, Complex.conj_ofReal]
  have hX30 : X 3 0 = (r3 : ℂ) := by rw [hX_herm 0 3, hX03, RCLike.star_def, Complex.conj_ofReal]
  have hY10 : Y 1 0 = (r1 : ℂ) := by rw [hY_herm 0 1, hY01, RCLike.star_def, Complex.conj_ofReal]
  have hY20 : Y 2 0 = (r2 : ℂ) := by rw [hY_herm 0 2, hY02, RCLike.star_def, Complex.conj_ofReal]
  have hY30 : Y 3 0 = (r3 : ℂ) := by rw [hY_herm 0 3, hY03, RCLike.star_def, Complex.conj_ofReal]
  let emb123 : Fin 3 ↪ Fin 4 := ⟨Fin.succ, Fin.succ_injective 3⟩
  have hsucc2 : Fin.succ (2 : Fin 3) = (3 : Fin 4) := rfl
  have hdet123_eq : (X.submatrix emb123 emb123).det = (Y.submatrix emb123 emb123).det := by
    have h := hPM_XY (Finset.univ.map emb123)
    rw [← Matrix.principalMinor_submatrix X emb123 Finset.univ,
      ← Matrix.principalMinor_submatrix Y emb123 Finset.univ,
      Matrix.principalMinor_univ, Matrix.principalMinor_univ] at h
    exact h
  have hdet123 := hdet123_eq
  rw [Matrix.det_fin_three, Matrix.det_fin_three] at hdet123
  simp only [Matrix.submatrix_apply, emb123, Function.Embedding.coeFn_mk, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, hsucc2, ← hXY_diag 1, ← hXY_diag 2, ← hXY_diag 3,
    hXY12, hXY23, hX12_eq, hX13_eq, hX23_eq, hY13_eq, hX21, hX31, hX32, hY21, hY31, hY32] at hdet123
  have hdiff123 :
      -4 * ((y13 : ℂ) * ((x12 : ℂ) * (y23 : ℂ) + (x23 : ℂ) * (y12 : ℂ))) * Complex.I ^ 2 = 0 := by
    linear_combination hdet123
  rw [Complex.I_sq] at hdiff123
  have heq1 : x12 * y23 + x23 * y12 = 0 := by
    have hre : (4 * (y13 * (x12 * y23 + x23 * y12)) : ℝ) = 0 := by
      have h' : ((4 * (y13 * (x12 * y23 + x23 * y12)) : ℝ) : ℂ) = 0 := by
        push_cast; linear_combination hdiff123
      exact Complex.ofReal_eq_zero.mp h'
    have hprod : y13 * (x12 * y23 + x23 * y12) = 0 := by linarith
    exact (mul_eq_zero.mp hprod).resolve_left hX13_im
  have hdet4 : X.det - X 0 0 * (X.submatrix emb123 emb123).det =
      Y.det - Y 0 0 * (Y.submatrix emb123 emb123).det := by
    have h4 : X.det = Y.det := by simpa [Matrix.principalMinor_univ] using hPM_XY Finset.univ
    rw [h4, hXY_diag 0, hdet123_eq]
  rw [det_fin_four, det_fin_four, Matrix.det_fin_three, Matrix.det_fin_three] at hdet4
  simp only [Matrix.submatrix_apply, emb123, Function.Embedding.coeFn_mk, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, hsucc2, ← hXY_diag 0, ← hXY_diag 1, ← hXY_diag 2, ← hXY_diag 3,
    hX01, hY01, hX02, hY02, hX03, hY03, hX10, hY10, hX20, hY20, hX30, hY30,
    hXY12, hXY23, hX12_eq, hX13_eq, hX23_eq, hY13_eq, hX21, hX31, hX32, hY21, hY31, hY32] at hdet4
  have hdiff4 :
      4 * ((r2 : ℂ) * (y13 : ℂ) * ((r1 : ℂ) * (y23 : ℂ) + (r3 : ℂ) * (y12 : ℂ))) *
        Complex.I ^ 2 = 0 := by
    linear_combination hdet4
  rw [Complex.I_sq] at hdiff4
  have heq2 : r1 * y23 + r3 * y12 = 0 := by
    have hre : (-4 * (r2 * y13 * (r1 * y23 + r3 * y12)) : ℝ) = 0 := by
      have h' : ((-4 * (r2 * y13 * (r1 * y23 + r3 * y12)) : ℝ) : ℂ) = 0 := by
        push_cast; linear_combination hdiff4
      exact Complex.ofReal_eq_zero.mp h'
    have hprod : (r2 * y13) * (r1 * y23 + r3 * y12) = 0 := by linarith
    exact (mul_eq_zero.mp hprod).resolve_left (mul_ne_zero (ne_of_gt hr2_pos) hX13_im)
  have heq3 : r1 * x23 - r3 * x12 = 0 := by
    have hprod : y12 * (r1 * x23 - r3 * x12) = 0 := by
      linear_combination r1 * heq1 - x12 * heq2
    exact (mul_eq_zero.mp hprod).resolve_left hX12_im
  let S02 : Finset (Fin 4) := {0, 2}
  have hrank := hConn_X S02 (by decide) (by decide)
  let eL : Fin 2 ≃ S02 :=
    { toFun := fun k ↦ if k = 0 then ⟨0, by decide⟩ else ⟨2, by decide⟩
      invFun := fun x ↦ if x.1 = 0 then 0 else 1
      left_inv := fun k ↦ by fin_cases k <;> decide
      right_inv := fun x ↦ by
        rcases x with ⟨v, hv⟩
        fin_cases v
        · rfl
        · exfalso; exact absurd hv (by decide)
        · rfl
        · exfalso; exact absurd hv (by decide) }
  let eR : Fin 2 ≃ (S02ᶜ : Finset (Fin 4)) :=
    { toFun := fun k ↦ if k = 0 then ⟨1, by decide⟩ else ⟨3, by decide⟩
      invFun := fun x ↦ if x.1 = 1 then 0 else 1
      left_inv := fun k ↦ by fin_cases k <;> decide
      right_inv := fun x ↦ by
        rcases x with ⟨v, hv⟩
        fin_cases v
        · exfalso; exact absurd hv (by decide)
        · rfl
        · exfalso; exact absurd hv (by decide)
        · rfl }
  have hM2 : ((offDiagBlock X S02).submatrix eL eR).det = 0 := by
    rw [Matrix.det_fin_two]
    change X 0 1 * X 2 3 - X 0 3 * X 2 1 = 0
    rw [hX01, hX03, hX21, hX23_eq]
    apply Complex.ext
    · simp [heq3]
    · simp [heq2]
  have hle1 : (offDiagBlock X S02).rank ≤ 1 := by
    rw [← Matrix.rank_submatrix (offDiagBlock X S02) eL eR,
      Matrix.rank_le_iff_forall_det_submatrix_eq_zero]
    intro r' c'
    let pr : Equiv.Perm (Fin 2) :=
      Equiv.ofBijective r' (Finite.injective_iff_bijective.mp r'.injective)
    let pc : Equiv.Perm (Fin 2) :=
      Equiv.ofBijective c' (Finite.injective_iff_bijective.mp c'.injective)
    have hsplit : (((offDiagBlock X S02).submatrix eL eR).submatrix pr pc) =
        (((offDiagBlock X S02).submatrix eL eR).submatrix pr id).submatrix id pc := rfl
    change (((offDiagBlock X S02).submatrix eL eR).submatrix pr pc).det = 0
    rw [hsplit, Matrix.det_permute', Matrix.det_permute, hM2]
    simp
  omega

private lemma loewy_fin_four_deg3_normalized {A B : Matrix (Fin 4) (Fin 4) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hPM : ∀ S : Finset (Fin 4), A.principalMinor S = B.principalMinor S)
    (hConn : ∀ S : Finset (Fin 4), 2 ≤ S.card → S.card ≤ 2 → 2 ≤ (offDiagBlock A S).rank)
    (hrow : ∀ j : Fin 4, j ≠ 0 → ∃ s : ℝ, 0 < s ∧ A 0 j = (s : ℂ) ∧ B 0 j = (s : ℂ)) :
    B = A ∨ B = A.map (starRingEnd ℂ) := by
  have hdiag : ∀ i : Fin 4, A i i = B i i := fun i ↦ by
    simpa [Matrix.principalMinor_singleton] using hPM {i}
  have hA_herm : ∀ i j : Fin 4, A j i = star (A i j) := fun i j ↦ by
    simpa [Matrix.conjTranspose_apply] using (congr_fun (congr_fun hA.eq j) i).symm
  have hB_herm : ∀ i j : Fin 4, B j i = star (B i j) := fun i j ↦ by
    simpa [Matrix.conjTranspose_apply] using (congr_fun (congr_fun hB.eq j) i).symm
  have h3minor : ∀ i j : Fin 4, i ≠ 0 → j ≠ 0 → i ≠ j →
      B i j = A i j ∨ B i j = (starRingEnd ℂ) (A i j) := by
    intro i j hi hj hij
    obtain ⟨ri, hri_pos, hA0i, hB0i⟩ := hrow i hi
    obtain ⟨rj, hrj_pos, hA0j, hB0j⟩ := hrow j hj
    let emb : Fin 3 ↪ Fin 4 :=
      ⟨![0, i, j], by
        intro a b hab
        fin_cases a <;> fin_cases b
        · rfl
        · exact False.elim (hi hab.symm)
        · exact False.elim (hj hab.symm)
        · exact False.elim (hi hab)
        · rfl
        · exact False.elim (hij hab)
        · exact False.elim (hj hab)
        · exact False.elim (hij hab.symm)
        · rfl⟩
    have hdet3 : (A.submatrix emb emb).det = (B.submatrix emb emb).det := by
      have h := hPM (Finset.univ.map emb)
      rw [← Matrix.principalMinor_submatrix A emb Finset.univ,
        ← Matrix.principalMinor_submatrix B emb Finset.univ,
        Matrix.principalMinor_univ, Matrix.principalMinor_univ] at h
      exact h
    rw [Matrix.det_fin_three, Matrix.det_fin_three] at hdet3
    have hAi0 : A i 0 = (ri : ℂ) := by rw [hA_herm 0 i, hA0i, RCLike.star_def, Complex.conj_ofReal]
    have hBi0 : B i 0 = (ri : ℂ) := by rw [hB_herm 0 i, hB0i, RCLike.star_def, Complex.conj_ofReal]
    have hAj0 : A j 0 = (rj : ℂ) := by rw [hA_herm 0 j, hA0j, RCLike.star_def, Complex.conj_ofReal]
    have hBj0 : B j 0 = (rj : ℂ) := by rw [hB_herm 0 j, hB0j, RCLike.star_def, Complex.conj_ofReal]
    have hnorm_ij := hA.norm_entry_eq_of_principalMinor_eq hB hPM hij
    have hprod_ij : A i j * star (A i j) = B i j * star (B i j) := by
      simp only [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm_ij]
    have hdet3' :
        A 0 0 * A i i * A j j - A 0 0 * A i j * star (A i j) -
          (ri : ℂ) * (ri : ℂ) * A j j + (ri : ℂ) * A i j * (rj : ℂ) +
          (rj : ℂ) * (ri : ℂ) * star (A i j) - (rj : ℂ) * A i i * (rj : ℂ) =
        A 0 0 * A i i * A j j - A 0 0 * B i j * star (B i j) -
          (ri : ℂ) * (ri : ℂ) * A j j + (ri : ℂ) * B i j * (rj : ℂ) +
          (rj : ℂ) * (ri : ℂ) * star (B i j) - (rj : ℂ) * A i i * (rj : ℂ) := by
      have he0 : emb 0 = 0 := rfl
      have he1 : emb 1 = i := rfl
      have he2 : emb 2 = j := rfl
      simp only [Matrix.submatrix_apply, he0, he1, he2, hA0i, hB0i, hA0j, hB0j,
        hAi0, hBi0, hAj0, hBj0, hA_herm i j, hB_herm i j, ← hdiag 0, ← hdiag i, ← hdiag j]
        at hdet3
      exact hdet3
    have hdiff : ((ri : ℂ) * (rj : ℂ)) *
        ((A i j + star (A i j)) - (B i j + star (B i j))) = 0 := by
      linear_combination hdet3' + A 0 0 * hprod_ij
    have hnz : (ri : ℂ) * (rj : ℂ) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hri_pos))
        (Complex.ofReal_ne_zero.mpr (ne_of_gt hrj_pos))
    have hsum_eq : A i j + star (A i j) = B i j + star (B i j) :=
      sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hnz)
    have hre : (B i j).re = (A i j).re := by
      have h := congrArg Complex.re hsum_eq
      simp only [Complex.add_re, RCLike.star_def, Complex.conj_re] at h
      linarith
    have him_sq : (B i j).im ^ 2 = (A i j).im ^ 2 :=
      im_sq_eq_of_norm_eq_of_re_eq hnorm_ij.symm hre
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp him_sq).imp
      (fun h ↦ Complex.ext hre h) (fun h ↦ Complex.ext hre (by simp [h]))
  have h12_or := h3minor 1 2 (by decide) (by decide) (by decide)
  have h13_or := h3minor 1 3 (by decide) (by decide) (by decide)
  have h23_or := h3minor 2 3 (by decide) (by decide) (by decide)
  have h0_eq : ∀ j : Fin 4, j ≠ 0 → B 0 j = A 0 j := fun j hj ↦ by
    obtain ⟨s, _, h1, h2⟩ := hrow j hj; rw [h1, h2]
  have h0_conj : ∀ j : Fin 4, j ≠ 0 → B 0 j = (starRingEnd ℂ) (A 0 j) := fun j hj ↦ by
    obtain ⟨s, _, h1, h2⟩ := hrow j hj; rw [h1, h2, Complex.conj_ofReal]
  have eq_of_all_same : B 1 2 = A 1 2 → B 1 3 = A 1 3 → B 2 3 = A 2 3 → B = A := fun e12 e13 e23 ↦
    hermitian_fin4_eq hA hB hdiag (h0_eq 1 (by decide)) (h0_eq 2 (by decide)) (h0_eq 3 (by decide))
      e12 e13 e23
  have eq_of_all_conj : B 1 2 = (starRingEnd ℂ) (A 1 2) →
      B 1 3 = (starRingEnd ℂ) (A 1 3) → B 2 3 = (starRingEnd ℂ) (A 2 3) →
      B = A.map (starRingEnd ℂ) := fun e12 e13 e23 ↦
    hermitian_fin4_eq_map_conj hA hB hdiag (h0_conj 1 (by decide)) (h0_conj 2 (by decide))
      (h0_conj 3 (by decide)) e12 e13 e23
  have no_two_one : ∀ (M₂ : Matrix (Fin 4) (Fin 4) ℂ),
      M₂.IsHermitian →
      (∀ S : Finset (Fin 4), A.principalMinor S = M₂.principalMinor S) →
      (∀ j : Fin 4, j ≠ 0 → ∃ s : ℝ, 0 < s ∧ A 0 j = (s : ℂ) ∧ M₂ 0 j = (s : ℂ)) →
      ∀ (p q r : Fin 4), p ≠ 0 → q ≠ 0 → r ≠ 0 → p ≠ q → q ≠ r → p ≠ r →
        M₂ p q = A p q → M₂ q r = A q r → M₂ p r = (starRingEnd ℂ) (A p r) →
        (A p r).im ≠ 0 → (A p q).im = 0 ∧ (A q r).im = 0 := by
    intro M₂ hM₂ hPM₂ hrow₂ p q r hp hq hr hpq hqr hpr epq eqr epr him_pr
    have hM₂_herm : ∀ i j, M₂ j i = star (M₂ i j) := fun i j ↦ by
      simpa [Matrix.conjTranspose_apply] using (congr_fun (congr_fun hM₂.eq j) i).symm
    constructor
    · by_contra hne
      exact loewy_fin_four_flip_contradiction hA hM₂ hPM₂ hConn hrow₂
        hp hq hr hpq hqr hpr epq eqr epr him_pr hne
    · by_contra hne
      have hrq_im : (A r q).im ≠ 0 := by
        rw [hA_herm q r, RCLike.star_def, Complex.conj_im]; exact neg_ne_zero.mpr hne
      have hrp_im : (A r p).im ≠ 0 := by
        rw [hA_herm p r, RCLike.star_def, Complex.conj_im]; exact neg_ne_zero.mpr him_pr
      exact loewy_fin_four_flip_contradiction hA hM₂ hPM₂ hConn hrow₂
        hr hq hp hqr.symm hpq.symm hpr.symm
        (by rw [hM₂_herm q r, hA_herm q r, eqr])
        (by rw [hM₂_herm p q, hA_herm p q, epq])
        (by rw [hM₂_herm p r, hA_herm p r, epr, RCLike.star_def])
        hrp_im hrq_im
  have hBconj_row : ∀ j : Fin 4, j ≠ 0 →
      ∃ s : ℝ, 0 < s ∧ A 0 j = (s : ℂ) ∧ (B.map (starRingEnd ℂ)) 0 j = (s : ℂ) := by
    intro j hj; obtain ⟨s, hs, h1, h2⟩ := hrow j hj
    exact ⟨s, hs, h1, by simp [Matrix.map_apply, h2]⟩
  have hBconj_PM : ∀ S : Finset (Fin 4),
      A.principalMinor S = (B.map (starRingEnd ℂ)).principalMinor S :=
    fun S ↦ (hPM S).trans (hB.principalMinor_map_conj S).symm
  have real_eq_conj : ∀ z : ℂ, z.im = 0 → z = (starRingEnd ℂ) z := fun z hz ↦
    Complex.ext (by simp) (by simp [hz])
  rcases h12_or with e12 | e12 <;> rcases h13_or with e13 | e13 <;> rcases h23_or with e23 | e23
  · exact Or.inl (eq_of_all_same e12 e13 e23)
  · by_cases h23z : (A 2 3).im = 0
    · exact Or.inl (eq_of_all_same e12 e13 (e23.trans (real_eq_conj _ h23z).symm))
    · have ⟨h21z, h13z⟩ := no_two_one B hB hPM hrow 2 1 3
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by rw [hB_herm 1 2, hA_herm 1 2, e12]) e13 e23 h23z
      have h12z : (A 1 2).im = 0 := by
        rw [hA_herm 1 2, RCLike.star_def, Complex.conj_im] at h21z; linarith
      exact Or.inr (eq_of_all_conj (e12.trans (real_eq_conj _ h12z))
        (e13.trans (real_eq_conj _ h13z)) e23)
  · by_cases h13z : (A 1 3).im = 0
    · exact Or.inl (eq_of_all_same e12 (e13.trans (real_eq_conj _ h13z).symm) e23)
    · have ⟨h12z, h23z⟩ := no_two_one B hB hPM hrow 1 2 3
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        e12 e23 e13 h13z
      exact Or.inr (eq_of_all_conj (e12.trans (real_eq_conj _ h12z)) e13
        (e23.trans (real_eq_conj _ h23z)))
  · by_cases h12z : (A 1 2).im = 0
    · exact Or.inr (eq_of_all_conj (e12.trans (real_eq_conj _ h12z)) e13 e23)
    · have ⟨h13z, h32z⟩ := no_two_one (B.map (starRingEnd ℂ)) (isHermitian_map_conj hB)
        hBconj_PM hBconj_row 1 3 2
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by simp [Matrix.map_apply, e13])
        (by simp [Matrix.map_apply, hB_herm 2 3, hA_herm 2 3, e23, RCLike.star_def])
        (by simp [Matrix.map_apply, e12]) h12z
      have h23z : (A 2 3).im = 0 := by
        rw [hA_herm 2 3, RCLike.star_def, Complex.conj_im] at h32z; linarith
      exact Or.inl (eq_of_all_same e12 (e13.trans (real_eq_conj _ h13z).symm)
        (e23.trans (real_eq_conj _ h23z).symm))
  · by_cases h12z : (A 1 2).im = 0
    · exact Or.inl (eq_of_all_same (e12.trans (real_eq_conj _ h12z).symm) e13 e23)
    · have ⟨h13z, h32z⟩ := no_two_one B hB hPM hrow 1 3 2
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        e13 (by rw [hB_herm 2 3, hA_herm 2 3, e23]) e12 h12z
      have h23z : (A 2 3).im = 0 := by
        rw [hA_herm 2 3, RCLike.star_def, Complex.conj_im] at h32z; linarith
      exact Or.inr (eq_of_all_conj e12 (e13.trans (real_eq_conj _ h13z))
        (e23.trans (real_eq_conj _ h23z)))
  · by_cases h13z : (A 1 3).im = 0
    · exact Or.inr (eq_of_all_conj e12 (e13.trans (real_eq_conj _ h13z)) e23)
    · have ⟨h12z, h23z⟩ := no_two_one (B.map (starRingEnd ℂ)) (isHermitian_map_conj hB)
        hBconj_PM hBconj_row 1 2 3
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by simp [Matrix.map_apply, e12]) (by simp [Matrix.map_apply, e23])
        (by simp [Matrix.map_apply, e13]) h13z
      exact Or.inl (eq_of_all_same (e12.trans (real_eq_conj _ h12z).symm) e13
        (e23.trans (real_eq_conj _ h23z).symm))
  · by_cases h23z : (A 2 3).im = 0
    · exact Or.inr (eq_of_all_conj e12 e13 (e23.trans (real_eq_conj _ h23z)))
    · have ⟨h21z, h13z⟩ := no_two_one (B.map (starRingEnd ℂ)) (isHermitian_map_conj hB)
        hBconj_PM hBconj_row 2 1 3
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by simp [Matrix.map_apply, hB_herm 1 2, hA_herm 1 2, e12, RCLike.star_def])
        (by simp [Matrix.map_apply, e13]) (by simp [Matrix.map_apply, e23]) h23z
      have h12z : (A 1 2).im = 0 := by
        rw [hA_herm 1 2, RCLike.star_def, Complex.conj_im] at h21z; linarith
      exact Or.inl (eq_of_all_same (e12.trans (real_eq_conj _ h12z).symm)
        (e13.trans (real_eq_conj _ h13z).symm) e23)
  · exact Or.inr (eq_of_all_conj e12 e13 e23)

/-- **Four-dimensional base case of the Hermitian Loewy Theorem.** If `H₁, H₂` are `4 × 4`
Hermitian matrices over `ℂ` with identical principal minors and `H₁` is `3`-connected (every
`2`-subset has off-diagonal block rank `2`), then `H₂` is diagonally unitarily conjugate to `H₁`
or `H₁.map (starRingEnd ℂ)`. -/
theorem IsHermitian.exists_unitary_diagonal_conj_or_map_star_fin_four
    {H₁ H₂ : Matrix (Fin 4) (Fin 4) ℂ} (hH₁ : H₁.IsHermitian) (hH₂ : H₂.IsHermitian)
    (hPM : ∀ S : Finset (Fin 4), H₁.principalMinor S = H₂.principalMinor S)
    (hConn : ∀ S : Finset (Fin 4), 2 ≤ S.card → S.card ≤ 2 → 2 ≤ (offDiagBlock H₁ S).rank) :
    ∃ d : Fin 4 → ℂ, (∀ i, ‖d i‖ = 1) ∧
      (H₂ = diagonal d * H₁ * (diagonal d)ᴴ ∨
        H₂ = diagonal d * (H₁.map (starRingEnd ℂ)) * (diagonal d)ᴴ) := by
  have perm_reduce : ∀ (σ : Equiv.Perm (Fin 4)),
      (∃ d : Fin 4 → ℂ, (∀ i, ‖d i‖ = 1) ∧
        (H₂.submatrix σ σ = diagonal d * (H₁.submatrix σ σ) * (diagonal d)ᴴ ∨
          H₂.submatrix σ σ =
            diagonal d * ((H₁.submatrix σ σ).map (starRingEnd ℂ)) * (diagonal d)ᴴ)) →
      ∃ d : Fin 4 → ℂ, (∀ i, ‖d i‖ = 1) ∧
        (H₂ = diagonal d * H₁ * (diagonal d)ᴴ ∨
          H₂ = diagonal d * (H₁.map (starRingEnd ℂ)) * (diagonal d)ᴴ) := by
    rintro σ ⟨d, hd, hEq | hEq⟩
    · refine ⟨d ∘ σ.symm, fun i ↦ hd (σ.symm i), Or.inl ?_⟩
      ext i j
      have hij := congr_fun (congr_fun hEq (σ.symm i)) (σ.symm j)
      simpa [diagonal_conj_apply] using hij
    · refine ⟨d ∘ σ.symm, fun i ↦ hd (σ.symm i), Or.inr ?_⟩
      ext i j
      have hij := congr_fun (congr_fun hEq (σ.symm i)) (σ.symm j)
      simpa [diagonal_conj_apply, Matrix.map_apply] using hij
  by_cases hdeg3 : ∃ i : Fin 4, ∀ j : Fin 4, j ≠ i → H₁ i j ≠ 0
  · obtain ⟨i₀, hi₀⟩ := hdeg3
    let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 i₀
    apply perm_reduce σ
    set K₁ := H₁.submatrix σ σ
    set K₂ := H₂.submatrix σ σ
    have hK₁ : K₁.IsHermitian := by
      ext i j
      simpa [K₁, Matrix.conjTranspose_apply] using congr_fun (congr_fun hH₁.eq (σ i)) (σ j)
    have hK₂ : K₂.IsHermitian := by
      ext i j
      simpa [K₂, Matrix.conjTranspose_apply] using congr_fun (congr_fun hH₂.eq (σ i)) (σ j)
    have hPM_K : ∀ S : Finset (Fin 4), K₁.principalMinor S = K₂.principalMinor S := fun S ↦ by
      change (H₁.submatrix σ.toEmbedding σ.toEmbedding).principalMinor S =
        (H₂.submatrix σ.toEmbedding σ.toEmbedding).principalMinor S
      rw [Matrix.principalMinor_submatrix H₁ σ.toEmbedding S,
        Matrix.principalMinor_submatrix H₂ σ.toEmbedding S, hPM]
    have hConn_K := hConn_submatrix_equiv σ hConn
    have hK₁_0 : ∀ j : Fin 4, j ≠ 0 → K₁ 0 j ≠ 0 := by
      intro j hj
      change H₁ (σ 0) (σ j) ≠ 0
      rw [Equiv.swap_apply_left]
      exact hi₀ (σ j) (by intro heq; exact hj (σ.injective (by simpa [σ] using heq)))
    obtain ⟨u₁, hu₁, _, hnorm₁⟩ := exists_unitary_diagonal_normalize_row_zero K₁
    obtain ⟨u₂, hu₂, _, hnorm₂⟩ := exists_unitary_diagonal_normalize_row_zero K₂
    apply lift_unitary_diagonal_conj_or_map_star hu₁ hu₂
    set A := diagonal u₁ * K₁ * (diagonal u₁)ᴴ
    set B := diagonal u₂ * K₂ * (diagonal u₂)ᴴ
    have hA : A.IsHermitian := isHermitian_diagonal_conj hK₁ u₁
    have hB : B.IsHermitian := isHermitian_diagonal_conj hK₂ u₂
    have hPM_AB : ∀ S : Finset (Fin 4), A.principalMinor S = B.principalMinor S := fun S ↦ by
      rw [principalMinor_diagonal_unitary_conj _ hu₁, principalMinor_diagonal_unitary_conj _ hu₂,
        hPM_K S]
    have hrow : ∀ j : Fin 4, j ≠ 0 → ∃ s : ℝ, 0 < s ∧ A 0 j = (s : ℂ) ∧ B 0 j = (s : ℂ) := by
      intro j hj
      have h1 := hnorm₁ j hj
      have h2 := hnorm₂ j hj
      have hn := hA.norm_entry_eq_of_principalMinor_eq hB hPM_AB (i := 0) (j := j) hj.symm
      rw [h1, h2, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        Real.norm_of_nonneg (norm_nonneg _)] at hn
      exact ⟨‖K₁ 0 j‖, norm_pos_iff.mpr (hK₁_0 j hj), h1, by rw [h2, ← hn]⟩
    rcases loewy_fin_four_deg3_normalized hA hB hPM_AB (hConn_diagonal_conj hu₁ hConn_K) hrow with
      hEq | hEq
    · exact ⟨fun _ ↦ 1, fun _ ↦ by simp, Or.inl (by ext i j; simp [hEq])⟩
    · exact ⟨fun _ ↦ 1, fun _ ↦ by simp, Or.inr (by ext i j; simp [hEq])⟩
  · push Not at hdeg3
    obtain ⟨c, hc0, hH0c⟩ := hdeg3 0
    have hdeg0 := two_le_card_offDiag_ne_zero (by omega) hConn 0
    have hnon0 : ∀ j : Fin 4, j ≠ 0 → j ≠ c → H₁ 0 j ≠ 0 := by
      intro j hj0 hjc
      by_contra h0
      have hsub : (Finset.univ.filter fun k : Fin 4 ↦ k ≠ 0 ∧ H₁ 0 k ≠ 0) ⊆
          (((Finset.univ : Finset (Fin 4)).erase 0).erase c).erase j := by
        intro k hk
        have hk' := Finset.mem_filter.mp hk
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_,
          Finset.mem_erase.mpr ⟨hk'.2.1, Finset.mem_univ k⟩⟩⟩
        · rintro rfl; exact hk'.2.2 h0
        · rintro rfl; exact hk'.2.2 hH0c
      have hcard := Finset.card_le_card hsub
      have hc1 : (((Finset.univ : Finset (Fin 4)).erase 0).erase c).card = 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hc0, Finset.mem_univ c⟩),
          Finset.card_erase_of_mem (Finset.mem_univ 0)]
        decide
      have hc2 : ((((Finset.univ : Finset (Fin 4)).erase 0).erase c).erase j).card = 1 := by
        rw [Finset.card_erase_of_mem
          (Finset.mem_erase.mpr ⟨hjc, Finset.mem_erase.mpr ⟨hj0, Finset.mem_univ j⟩⟩), hc1]
      omega
    have hrem : ∃ a b : Fin 4, a ≠ 0 ∧ a ≠ c ∧ b ≠ 0 ∧ b ≠ c ∧ a ≠ b := by
      fin_cases c
      · exact False.elim (hc0 rfl)
      · exact ⟨2, 3, by decide, by decide, by decide, by decide, by decide⟩
      · exact ⟨1, 3, by decide, by decide, by decide, by decide, by decide⟩
      · exact ⟨1, 2, by decide, by decide, by decide, by decide, by decide⟩
    obtain ⟨a, b, ha0, hac, hb0, hbc, hab⟩ := hrem
    let f : Fin 4 → Fin 4 := ![0, a, c, b]
    have hf_inj : Function.Injective f := by
      intro x y hxy
      fin_cases x <;> fin_cases y <;>
        simp_all [f, ha0.symm, hac.symm, hb0.symm, hbc.symm, hab.symm, hc0.symm]
    let σ : Equiv.Perm (Fin 4) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    apply perm_reduce σ
    set K₁ := H₁.submatrix σ σ
    set K₂ := H₂.submatrix σ σ
    have hK₁ : K₁.IsHermitian := by
      ext i j
      simpa [K₁, Matrix.conjTranspose_apply] using congr_fun (congr_fun hH₁.eq (σ i)) (σ j)
    have hK₂ : K₂.IsHermitian := by
      ext i j
      simpa [K₂, Matrix.conjTranspose_apply] using congr_fun (congr_fun hH₂.eq (σ i)) (σ j)
    have hPM_K : ∀ S : Finset (Fin 4), K₁.principalMinor S = K₂.principalMinor S := fun S ↦ by
      change (H₁.submatrix σ.toEmbedding σ.toEmbedding).principalMinor S =
        (H₂.submatrix σ.toEmbedding σ.toEmbedding).principalMinor S
      rw [Matrix.principalMinor_submatrix H₁ σ.toEmbedding S,
        Matrix.principalMinor_submatrix H₂ σ.toEmbedding S, hPM]
    have hConn_K : ∀ S : Finset (Fin 4), 2 ≤ S.card → S.card ≤ 2 → 2 ≤ (offDiagBlock K₁ S).rank :=
      hConn_submatrix_equiv σ hConn
    have hK₁_02 : K₁ 0 2 = 0 := hH0c
    have hK₁_01 : K₁ 0 1 ≠ 0 := hnon0 a ha0 hac
    have hK₁_03 : K₁ 0 3 ≠ 0 := hnon0 b hb0 hbc
    have hK₁_herm : ∀ i j, K₁ j i = star (K₁ i j) := fun i j ↦ by
      simpa [Matrix.conjTranspose_apply] using (congr_fun (congr_fun hK₁.eq j) i).symm
    have hK₁_20 : K₁ 2 0 = 0 := by rw [hK₁_herm 0 2, hK₁_02, star_zero]
    have hdeg2 : 2 ≤ (Finset.univ.filter fun j : Fin 4 ↦ j ≠ 2 ∧ K₁ 2 j ≠ 0).card :=
      two_le_card_offDiag_ne_zero (by omega) hConn_K 2
    have hK₁_12 : K₁ 1 2 ≠ 0 := by
      intro h0
      have h21 : K₁ 2 1 = 0 := by rw [hK₁_herm 1 2, h0, star_zero]
      have hsub : (Finset.univ.filter fun j : Fin 4 ↦ j ≠ 2 ∧ K₁ 2 j ≠ 0) ⊆ {3} := by
        intro k hk
        have hk' := Finset.mem_filter.mp hk
        fin_cases k
        · exact False.elim (hk'.2.2 hK₁_20)
        · exact False.elim (hk'.2.2 h21)
        · exact False.elim (hk'.2.1 rfl)
        · simp
      have hc : (Finset.univ.filter fun j : Fin 4 ↦ j ≠ 2 ∧ K₁ 2 j ≠ 0).card ≤ 1 := by
        simpa using Finset.card_le_card hsub
      exact absurd (le_trans hdeg2 hc) (by decide)
    have hK₁_13 : K₁ 1 3 = 0 := by
      obtain ⟨w, hwa, hw0⟩ := hdeg3 a
      have hw0' : w ≠ 0 := by
        intro h; subst h
        have h0a : H₁ 0 a = 0 := by
          have := congr_fun (congr_fun hH₁.eq 0) a
          simp only [Matrix.conjTranspose_apply] at this
          rw [← this, hw0, star_zero]
        exact hK₁_01 h0a
      have hwc : w ≠ c := by intro h; subst h; exact hK₁_12 hw0
      have hw_eq : w = b := by
        have hcard4 : ({0, a, c, b} : Finset (Fin 4)).card = Fintype.card (Fin 4) := by
          rw [Finset.card_insert_of_notMem (by simp [ha0.symm, hc0.symm, hb0.symm]),
            Finset.card_insert_of_notMem (by simp [hac, hab]),
            Finset.card_pair hbc.symm]
          rfl
        have hmem : w ∈ ({0, a, c, b} : Finset (Fin 4)) := by
          rw [Finset.eq_univ_of_card ({0, a, c, b} : Finset (Fin 4)) hcard4]
          exact Finset.mem_univ w
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl | rfl
        · exact False.elim (hw0' rfl)
        · exact False.elim (hwa rfl)
        · exact False.elim (hwc rfl)
        · rfl
      subst hw_eq
      exact hw0
    let mkTree : Matrix (Fin 4) (Fin 4) ℂ → (Fin 4 → ℂ) := fun M ↦
      ![1, unitPhase (M 0 1), unitPhase (M 0 1) * unitPhase (M 1 2), unitPhase (M 0 3)]
    have hmkTree_norm : ∀ M i, ‖mkTree M i‖ = 1 := fun M i ↦ by
      fin_cases i <;> simp [mkTree, norm_unitPhase]
    apply lift_unitary_diagonal_conj_or_map_star (hmkTree_norm K₁) (hmkTree_norm K₂)
    set A := diagonal (mkTree K₁) * K₁ * (diagonal (mkTree K₁))ᴴ
    set B := diagonal (mkTree K₂) * K₂ * (diagonal (mkTree K₂))ᴴ
    have hA : A.IsHermitian := isHermitian_diagonal_conj hK₁ _
    have hB : B.IsHermitian := isHermitian_diagonal_conj hK₂ _
    have hPM_AB : ∀ S : Finset (Fin 4), A.principalMinor S = B.principalMinor S := fun S ↦ by
      rw [principalMinor_diagonal_unitary_conj _ (hmkTree_norm K₁),
        principalMinor_diagonal_unitary_conj _ (hmkTree_norm K₂), hPM_K S]
    suffices hAB : B = A ∨ B = A.map (starRingEnd ℂ) by
      rcases hAB with hEq | hEq
      · exact ⟨fun _ ↦ 1, fun _ ↦ by simp, Or.inl (by ext i j; simp [hEq])⟩
      · exact ⟨fun _ ↦ 1, fun _ ↦ by simp, Or.inr (by ext i j; simp [hEq])⟩
    have hdiag : ∀ i, A i i = B i i := fun i ↦ by
      simpa [Matrix.principalMinor_singleton] using hPM_AB {i}
    have hA_herm : ∀ i j, A j i = star (A i j) := fun i j ↦ by
      simpa [Matrix.conjTranspose_apply] using (congr_fun (congr_fun hA.eq j) i).symm
    have hB_herm : ∀ i j, B j i = star (B i j) := fun i j ↦ by
      simpa [Matrix.conjTranspose_apply] using (congr_fun (congr_fun hB.eq j) i).symm
    have hA01 : A 0 1 = (‖K₁ 0 1‖ : ℂ) := by
      rw [show A 0 1 = _ from diagonal_conj_apply (mkTree K₁) K₁ 0 1]
      change 1 * K₁ 0 1 * star (unitPhase (K₁ 0 1)) = (‖K₁ 0 1‖ : ℂ)
      rw [one_mul, mul_star_unitPhase]
    have hB01 : B 0 1 = (‖K₂ 0 1‖ : ℂ) := by
      rw [show B 0 1 = _ from diagonal_conj_apply (mkTree K₂) K₂ 0 1]
      change 1 * K₂ 0 1 * star (unitPhase (K₂ 0 1)) = (‖K₂ 0 1‖ : ℂ)
      rw [one_mul, mul_star_unitPhase]
    have hA03 : A 0 3 = (‖K₁ 0 3‖ : ℂ) := by
      rw [show A 0 3 = _ from diagonal_conj_apply (mkTree K₁) K₁ 0 3]
      change 1 * K₁ 0 3 * star (unitPhase (K₁ 0 3)) = (‖K₁ 0 3‖ : ℂ)
      rw [one_mul, mul_star_unitPhase]
    have hB03 : B 0 3 = (‖K₂ 0 3‖ : ℂ) := by
      rw [show B 0 3 = _ from diagonal_conj_apply (mkTree K₂) K₂ 0 3]
      change 1 * K₂ 0 3 * star (unitPhase (K₂ 0 3)) = (‖K₂ 0 3‖ : ℂ)
      rw [one_mul, mul_star_unitPhase]
    have hA12 : A 1 2 = (‖K₁ 1 2‖ : ℂ) := by
      rw [show A 1 2 = _ from diagonal_conj_apply (mkTree K₁) K₁ 1 2]
      change unitPhase (K₁ 0 1) * K₁ 1 2 * star (unitPhase (K₁ 0 1) * unitPhase (K₁ 1 2)) = _
      rw [star_mul, show unitPhase (K₁ 0 1) * K₁ 1 2 *
          (star (unitPhase (K₁ 1 2)) * star (unitPhase (K₁ 0 1))) =
          (unitPhase (K₁ 0 1) * star (unitPhase (K₁ 0 1))) *
            (K₁ 1 2 * star (unitPhase (K₁ 1 2))) by ring,
        norm_eq_one_mul_star (norm_unitPhase _), one_mul, mul_star_unitPhase]
    have hB12 : B 1 2 = (‖K₂ 1 2‖ : ℂ) := by
      rw [show B 1 2 = _ from diagonal_conj_apply (mkTree K₂) K₂ 1 2]
      change unitPhase (K₂ 0 1) * K₂ 1 2 * star (unitPhase (K₂ 0 1) * unitPhase (K₂ 1 2)) = _
      rw [star_mul, show unitPhase (K₂ 0 1) * K₂ 1 2 *
          (star (unitPhase (K₂ 1 2)) * star (unitPhase (K₂ 0 1))) =
          (unitPhase (K₂ 0 1) * star (unitPhase (K₂ 0 1))) *
            (K₂ 1 2 * star (unitPhase (K₂ 1 2))) by ring,
        norm_eq_one_mul_star (norm_unitPhase _), one_mul, mul_star_unitPhase]
    have hA02 : A 0 2 = 0 := by simp [A, hK₁_02]
    have hA13 : A 1 3 = 0 := by simp [A, hK₁_13]
    have hB02 : B 0 2 = 0 := by
      have hn := hA.norm_entry_eq_of_principalMinor_eq hB hPM_AB (i := 0) (j := 2) (by decide)
      rw [hA02, norm_zero] at hn; exact norm_eq_zero.mp hn.symm
    have hB13 : B 1 3 = 0 := by
      have hn := hA.norm_entry_eq_of_principalMinor_eq hB hPM_AB (i := 1) (j := 3) (by decide)
      rw [hA13, norm_zero] at hn; exact norm_eq_zero.mp hn.symm
    have eq_of_ofReal : ∀ {i j : Fin 4}, i ≠ j →
        A i j = (‖K₁ i j‖ : ℂ) → B i j = (‖K₂ i j‖ : ℂ) → A i j = B i j := by
      intro i j hij h1 h2
      have hn := hA.norm_entry_eq_of_principalMinor_eq hB hPM_AB hij
      rw [h1, h2, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (norm_nonneg _)] at hn
      rw [h1, h2, hn]
    have hAB01 : A 0 1 = B 0 1 := eq_of_ofReal (by decide) hA01 hB01
    have hAB03 : A 0 3 = B 0 3 := eq_of_ofReal (by decide) hA03 hB03
    have hAB12 : A 1 2 = B 1 2 := eq_of_ofReal (by decide) hA12 hB12
    have h23_norm := hA.norm_entry_eq_of_principalMinor_eq hB hPM_AB (i := 2) (j := 3) (by decide)
    have h23_prod : A 2 3 * star (A 2 3) = B 2 3 * star (B 2 3) := by
      simp only [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, h23_norm]
    have hdet4 : A.det = B.det := by simpa [Matrix.principalMinor_univ] using hPM_AB Finset.univ
    rw [det_fin_four, det_fin_four] at hdet4
    have hA10 : A 1 0 = A 0 1 := by rw [hA_herm 0 1, hA01, RCLike.star_def, Complex.conj_ofReal]
    have hB10 : B 1 0 = B 0 1 := by rw [hB_herm 0 1, hB01, RCLike.star_def, Complex.conj_ofReal]
    have hA30 : A 3 0 = A 0 3 := by rw [hA_herm 0 3, hA03, RCLike.star_def, Complex.conj_ofReal]
    have hB30 : B 3 0 = B 0 3 := by rw [hB_herm 0 3, hB03, RCLike.star_def, Complex.conj_ofReal]
    have hA21 : A 2 1 = A 1 2 := by rw [hA_herm 1 2, hA12, RCLike.star_def, Complex.conj_ofReal]
    have hB21 : B 2 1 = B 1 2 := by rw [hB_herm 1 2, hB12, RCLike.star_def, Complex.conj_ofReal]
    have hA20 : A 2 0 = 0 := by rw [hA_herm 0 2, hA02, star_zero]
    have hB20 : B 2 0 = 0 := by rw [hB_herm 0 2, hB02, star_zero]
    have hA31 : A 3 1 = 0 := by rw [hA_herm 1 3, hA13, star_zero]
    have hB31 : B 3 1 = 0 := by rw [hB_herm 1 3, hB13, star_zero]
    rw [hA10, hB10, hA30, hB30, hA21, hB21, hA20, hB20, hA31, hB31, hA02, hB02, hA13, hB13,
      hA_herm 2 3, hB_herm 2 3, ← hAB01, ← hAB03, ← hAB12, ← hdiag 0, ← hdiag 1, ← hdiag 2,
      ← hdiag 3] at hdet4
    have hdiff :
        (A 0 1 * A 0 3 * A 1 2) * ((A 2 3 + star (A 2 3)) - (B 2 3 + star (B 2 3))) = 0 := by
      linear_combination -hdet4 - A 0 0 * A 1 1 * h23_prod + A 0 1 * A 0 1 * h23_prod
    have hnz : A 0 1 * A 0 3 * A 1 2 ≠ 0 := by
      rw [hA01, hA03, hA12]
      exact mul_ne_zero
        (mul_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hK₁_01))
          (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hK₁_03)))
        (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hK₁_12))
    have hsum_eq : A 2 3 + star (A 2 3) = B 2 3 + star (B 2 3) :=
      sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hnz)
    have hre : (B 2 3).re = (A 2 3).re := by
      have h := congrArg Complex.re hsum_eq
      simp only [Complex.add_re, RCLike.star_def, Complex.conj_re] at h
      linarith
    have him_sq : (B 2 3).im ^ 2 = (A 2 3).im ^ 2 :=
      im_sq_eq_of_norm_eq_of_re_eq h23_norm.symm hre
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp him_sq with him | him
    · left
      exact hermitian_fin4_eq hA hB hdiag hAB01.symm (by rw [hB02, hA02]) hAB03.symm
        hAB12.symm (by rw [hB13, hA13]) (Complex.ext hre him)
    · right
      have h01c : (starRingEnd ℂ) (A 0 1) = A 0 1 := by rw [hA01, Complex.conj_ofReal]
      have h03c : (starRingEnd ℂ) (A 0 3) = A 0 3 := by rw [hA03, Complex.conj_ofReal]
      have h12c : (starRingEnd ℂ) (A 1 2) = A 1 2 := by rw [hA12, Complex.conj_ofReal]
      exact hermitian_fin4_eq_map_conj hA hB hdiag
        (by rw [← hAB01, h01c]) (by rw [hB02, hA02, map_zero]) (by rw [← hAB03, h03c])
        (by rw [← hAB12, h12c]) (by rw [hB13, hA13, map_zero]) (Complex.ext hre (by simp [him]))

end LoewySmall

end Matrix

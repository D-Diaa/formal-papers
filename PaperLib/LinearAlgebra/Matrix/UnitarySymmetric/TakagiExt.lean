module

public import PaperLib.LinearAlgebra.Matrix.UnitarySymmetric.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Simultaneous Orthogonal Diagonalization and Unitary Takagi Factorization

Reusable matrix-analytic factorizations for commuting real symmetric matrices and complex unitary
symmetric matrices over an arbitrary finite index type `ι`:

1. **Simultaneous real orthogonal diagonalization**: two real symmetric matrices
   `A, B : Matrix ι ι ℝ` commute if and only if there exist a real orthogonal matrix
   `O ∈ Matrix.orthogonalGroup ι ℝ` and real diagonal profiles `dA, dB : ι → ℝ` such that
   `A = O * Matrix.diagonal dA * Oᵀ` and `B = O * Matrix.diagonal dB * Oᵀ`.
2. **Unitary Takagi factorization**: a complex square matrix `S : Matrix ι ι ℂ` is unitary
   symmetric (`PaperLib.Matrix.IsUnitarySymm S`) if and only if `S = Q * Qᵀ` (equivalently,
   `S = Qᵀ * Q`) for some unitary matrix `Q ∈ Matrix.unitaryGroup ι ℂ`.
3. **Small-dimension non-vacuity and sharpness witnesses**: concrete `2 × 2` matrices showing
   nontrivial non-diagonal unitary Takagi factorization, failure of `U = Q * Qᵀ` for non-symmetric
   unitary matrices, and failure of simultaneous orthogonal diagonalization for non-commuting real
   symmetric matrices.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

- `PaperLib.Matrix.IsSymm.exists_orthogonalGroup_conj_diagonal_of_commute`,
  `PaperLib.Matrix.IsSymm.commute_iff_exists_orthogonalGroup_conj_diagonal`: simultaneous real
  orthogonal diagonalization of commuting real symmetric matrices and its commutativity
  equivalence.
- `PaperLib.Matrix.IsUnitarySymm.exists_unitaryGroup_transpose_mul_self`,
  `PaperLib.Matrix.isUnitarySymm_iff_exists_unitaryGroup_transpose_mul_self`: transposed unitary
  Takagi factorization `S = Qᵀ * Q` for complex unitary symmetric matrices.

## References

- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2012,
  DOI `10.1017/cbo9781139020411`, Theorem 2.5.15 (simultaneous real orthogonal diagonalization)
  and Corollary 4.4.4(c) (unitary Takagi factorization of unitary symmetric matrices).
-/

public section

open scoped Matrix

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### 1. Simultaneous Orthogonal Diagonalization of Commuting Real Symmetric Matrices -/

section SimultaneousOrthogonalDiagonalization

private lemma exists_orthogonalGroup_conj_diagonal_single
    {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ} (hM : M.IsSymm) :
    ∃ U ∈ orthogonalGroup ι ℝ, ∃ d : ι → ℝ,
      M = U * diagonal d * Uᵀ := by
  have hHerm : M.IsHermitian := isHermitian_iff_isSymm.mpr hM
  let U : Matrix ι ι ℝ := hHerm.eigenvectorUnitary
  have hstarU : star U = Uᵀ := by ext i j; simp
  have hU_orth : U ∈ orthogonalGroup ι ℝ := by
    rw [mem_orthogonalGroup_iff, ← hstarU]
    exact mem_unitaryGroup_iff.mp hHerm.eigenvectorUnitary.2
  refine ⟨U, hU_orth, hHerm.eigenvalues, ?_⟩
  have hspec := hHerm.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  have hdiag : diagonal (RCLike.ofReal ∘ hHerm.eigenvalues : ι → ℝ) =
      diagonal hHerm.eigenvalues := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  simpa only [U, hdiag, hstarU] using hspec

private lemma entry_eq_zero_of_commute_diagonal
    {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℝ} {B : Matrix ι ι ℝ}
    (hcomm : Commute (diagonal d) B) {i j : ι} (hij : d i ≠ d j) :
    B i j = 0 := by
  have h := congrFun (congrFun hcomm.eq i) j
  rw [diagonal_mul, mul_diagonal] at h
  have hsub : (d i - d j) * B i j = 0 := by linarith
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hij)

private lemma fromBlocks_mem_orthogonalGroup
    {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {V₁ : Matrix ι₁ ι₁ ℝ} {V₂ : Matrix ι₂ ι₂ ℝ}
    (hV₁ : V₁ ∈ orthogonalGroup ι₁ ℝ) (hV₂ : V₂ ∈ orthogonalGroup ι₂ ℝ) :
    fromBlocks V₁ 0 0 V₂ ∈ orthogonalGroup (ι₁ ⊕ ι₂) ℝ := by
  rw [mem_orthogonalGroup_iff, fromBlocks_transpose, fromBlocks_multiply]
  have h₁ : V₁ * V₁ᵀ = 1 := by rwa [mem_orthogonalGroup_iff] at hV₁
  have h₂ : V₂ * V₂ᵀ = 1 := by rwa [mem_orthogonalGroup_iff] at hV₂
  simp [h₁, h₂, fromBlocks_one]

private lemma fromBlocks_diagonal_zero
    {ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂] (d₁ : ι₁ → ℝ) (d₂ : ι₂ → ℝ) :
    fromBlocks (diagonal d₁) 0 0 (diagonal d₂) =
      diagonal (Sum.elim d₁ d₂) := by
  ext x y
  rcases x with a | b <;> rcases y with a' | b' <;> simp [diagonal]

private lemma submatrix_equiv_mem_orthogonalGroup
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {W : Matrix κ κ ℝ} (hW : W ∈ orthogonalGroup κ ℝ) (e : ι ≃ κ) :
    W.submatrix e e ∈ orthogonalGroup ι ℝ := by
  rw [mem_orthogonalGroup_iff]
  have hWT : (W.submatrix e e)ᵀ = Wᵀ.submatrix e e := rfl
  have hWW : W * Wᵀ = 1 := by rwa [mem_orthogonalGroup_iff] at hW
  rw [hWT, submatrix_mul_equiv W Wᵀ e e e, hWW]
  ext i j
  simp [_root_.Matrix.one_apply, e.injective.eq_iff]

private lemma conj_diagonal_submatrix_equiv
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (W : Matrix κ κ ℝ) (d : κ → ℝ) (e : ι ≃ κ) :
    (W * diagonal d * Wᵀ).submatrix e e =
      W.submatrix e e * diagonal (d ∘ e) * (W.submatrix e e)ᵀ := by
  have hWT : (W.submatrix e e)ᵀ = Wᵀ.submatrix e e := rfl
  have hdiag : (diagonal d).submatrix e e = diagonal (d ∘ e) := by
    ext i j; simp [diagonal, e.injective.eq_iff]
  rw [hWT, ← hdiag, submatrix_mul_equiv W (diagonal d) e e e,
    submatrix_mul_equiv (W * diagonal d) Wᵀ e e e]

private lemma fromBlocks_conj_diagonal
    {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (V₁ : Matrix ι₁ ι₁ ℝ) (V₂ : Matrix ι₂ ι₂ ℝ) (d₁ : ι₁ → ℝ) (d₂ : ι₂ → ℝ) :
    fromBlocks V₁ 0 0 V₂ * diagonal (Sum.elim d₁ d₂) * (fromBlocks V₁ 0 0 V₂)ᵀ =
      fromBlocks (V₁ * diagonal d₁ * V₁ᵀ) 0 0 (V₂ * diagonal d₂ * V₂ᵀ) := by
  rw [← fromBlocks_diagonal_zero d₁ d₂, fromBlocks_transpose, fromBlocks_multiply]
  simp only [_root_.Matrix.mul_zero, _root_.Matrix.zero_mul, add_zero, zero_add]
  rw [fromBlocks_multiply]
  simp

private lemma exists_orthogonalGroup_conj_diagonal_of_card (n : ℕ) :
    ∀ {ι : Type*} [Fintype ι] [DecidableEq ι], Fintype.card ι = n →
      ∀ {A B : Matrix ι ι ℝ}, A.IsSymm → B.IsSymm → Commute A B →
        ∃ O ∈ orthogonalGroup ι ℝ, ∃ dA dB : ι → ℝ,
          A = O * diagonal dA * Oᵀ ∧ B = O * diagonal dB * Oᵀ := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro ι _ _ hn A B hA hB hAB
    by_cases hι : IsEmpty ι
    · refine ⟨1, one_mem _, fun _ ↦ 0, fun _ ↦ 0, ?_, ?_⟩ <;>
        (ext i; exact IsEmpty.elim hι i)
    · have hne : Nonempty ι := not_isEmpty_iff.mp hι
      obtain ⟨U₁, hU₁, d₁, hAU₁⟩ := exists_orthogonalGroup_conj_diagonal_single hA
      have hU₁_mul : U₁ * U₁ᵀ = 1 := by rwa [mem_orthogonalGroup_iff] at hU₁
      have hU₁_tmul : U₁ᵀ * U₁ = 1 := by rwa [mem_orthogonalGroup_iff'] at hU₁
      let B' : Matrix ι ι ℝ := U₁ᵀ * B * U₁
      have hB'_symm : B'.IsSymm := by
        change (U₁ᵀ * B * U₁)ᵀ = U₁ᵀ * B * U₁
        simp [_root_.Matrix.transpose_mul, hB.eq, _root_.Matrix.mul_assoc]
      have hB_rec : B = U₁ * B' * U₁ᵀ := by
        calc
          B = (U₁ * U₁ᵀ) * B * (U₁ * U₁ᵀ) := by simp [hU₁_mul]
          _ = U₁ * B' * U₁ᵀ := by simp [B', _root_.Matrix.mul_assoc]
      have hA_conj : U₁ᵀ * A * U₁ = diagonal d₁ := by
        rw [hAU₁]
        calc
          U₁ᵀ * (U₁ * diagonal d₁ * U₁ᵀ) * U₁
              = (U₁ᵀ * U₁) * diagonal d₁ * (U₁ᵀ * U₁) := by simp [_root_.Matrix.mul_assoc]
          _ = diagonal d₁ := by simp [hU₁_tmul]
      have hcomm' : Commute (diagonal d₁) B' := by
        rw [Commute, SemiconjBy, ← hA_conj]
        calc
          (U₁ᵀ * A * U₁) * (U₁ᵀ * B * U₁)
              = U₁ᵀ * (A * (U₁ * U₁ᵀ) * B) * U₁ := by simp [_root_.Matrix.mul_assoc]
          _ = U₁ᵀ * (B * A) * U₁ := by rw [hU₁_mul, _root_.Matrix.mul_one, hAB.eq]
          _ = U₁ᵀ * (B * (U₁ * U₁ᵀ) * A) * U₁ := by rw [hU₁_mul, _root_.Matrix.mul_one]
          _ = B' * (U₁ᵀ * A * U₁) := by simp [B', _root_.Matrix.mul_assoc]
      by_cases hconst : ∀ i j : ι, d₁ i = d₁ j
      · obtain ⟨i₀⟩ := hne
        let c : ℝ := d₁ i₀
        have hd₁_eq : diagonal d₁ = c • (1 : Matrix ι ι ℝ) := by
          ext i j; by_cases hij : i = j <;> simp [hij, c, hconst _ i₀]
        have hA_scalar : A = c • (1 : Matrix ι ι ℝ) := by
          rw [hAU₁, hd₁_eq]; simp [hU₁_mul]
        obtain ⟨U₂, hU₂, d₂, hBU₂⟩ := exists_orthogonalGroup_conj_diagonal_single hB
        have hU₂_mul : U₂ * U₂ᵀ = 1 := by rwa [mem_orthogonalGroup_iff] at hU₂
        refine ⟨U₂, hU₂, fun _ ↦ c, d₂, ?_, hBU₂⟩
        have hdc : diagonal (fun _ : ι ↦ c) = c • (1 : Matrix ι ι ℝ) := by
          ext i j; by_cases hij : i = j <;> simp [hij]
        rw [hdc, hA_scalar]; simp [hU₂_mul]
      · classical
        push Not at hconst
        obtain ⟨i₀, j₀, hij₀⟩ := hconst
        let p : ι → Prop := fun i ↦ d₁ i = d₁ i₀
        have hcard₁ : Fintype.card {i : ι // p i} < n := by
          rw [← hn]; exact Fintype.card_subtype_lt (x := j₀) (fun h ↦ hij₀ h.symm)
        have hcard₂ : Fintype.card {i : ι // ¬ p i} < n := by
          rw [← hn]; exact Fintype.card_subtype_lt (x := i₀) (not_not.mpr rfl)
        let e : {i : ι // p i} ⊕ {i : ι // ¬ p i} ≃ ι := Equiv.sumCompl p
        let d₁₁ : {i : ι // p i} → ℝ := fun a ↦ d₁ a.1
        let d₁₂ : {i : ι // ¬ p i} → ℝ := fun b ↦ d₁ b.1
        let B₁ : Matrix {i : ι // p i} {i : ι // p i} ℝ :=
          B'.submatrix Subtype.val Subtype.val
        let B₂ : Matrix {i : ι // ¬ p i} {i : ι // ¬ p i} ℝ :=
          B'.submatrix Subtype.val Subtype.val
        have hcomm₁ : Commute (diagonal d₁₁) B₁ := by
          rw [Commute, SemiconjBy]; ext a a'
          simpa [d₁₁, B₁, diagonal_mul, mul_diagonal] using congrFun (congrFun hcomm'.eq a.1) a'.1
        have hcomm₂ : Commute (diagonal d₁₂) B₂ := by
          rw [Commute, SemiconjBy]; ext b b'
          simpa [d₁₂, B₂, diagonal_mul, mul_diagonal] using congrFun (congrFun hcomm'.eq b.1) b'.1
        obtain ⟨V₁, hV₁, dA₁, dB₁, hdA₁, hdB₁⟩ :=
          ih _ hcard₁ rfl (isSymm_diagonal d₁₁) (hB'_symm.submatrix Subtype.val) hcomm₁
        obtain ⟨V₂, hV₂, dA₂, dB₂, hdA₂, hdB₂⟩ :=
          ih _ hcard₂ rfl (isSymm_diagonal d₁₂) (hB'_symm.submatrix Subtype.val) hcomm₂
        let W := fromBlocks V₁ 0 0 V₂
        have hW_orth : W ∈ orthogonalGroup _ ℝ := fromBlocks_mem_orthogonalGroup hV₁ hV₂
        have hd₁_sub : (diagonal d₁).submatrix e e =
            W * diagonal (Sum.elim dA₁ dA₂) * Wᵀ := by
          rw [fromBlocks_conj_diagonal, ← hdA₁, ← hdA₂]; ext x y
          rcases x with a | b <;> rcases y with a' | b'
          · simp [e, d₁₁, diagonal, Subtype.ext_iff]
          · simp [e, diagonal, show (a : ι) ≠ b' from fun h ↦ b'.2 (h ▸ a.2)]
          · simp [e, diagonal, show (b : ι) ≠ a' from fun h ↦ b.2 (h.symm ▸ a'.2)]
          · simp [e, d₁₂, diagonal, Subtype.ext_iff]
        have hB'_sub : B'.submatrix e e = W * diagonal (Sum.elim dB₁ dB₂) * Wᵀ := by
          rw [fromBlocks_conj_diagonal, ← hdB₁, ← hdB₂]; ext x y
          rcases x with a | b <;> rcases y with a' | b'
          · rfl
          · simpa [e] using entry_eq_zero_of_commute_diagonal hcomm'
              (a.2.symm ▸ Ne.symm b'.2 : d₁ a.1 ≠ d₁ b'.1)
          · simpa [e] using entry_eq_zero_of_commute_diagonal hcomm'
              (a'.2.symm ▸ b.2 : d₁ b.1 ≠ d₁ a'.1)
          · rfl
        let V : Matrix ι ι ℝ := W.submatrix e.symm e.symm
        let dA : ι → ℝ := Sum.elim dA₁ dA₂ ∘ e.symm
        let dB : ι → ℝ := Sum.elim dB₁ dB₂ ∘ e.symm
        have hd₁_V : diagonal d₁ = V * diagonal dA * Vᵀ := by
          have h := congrArg (fun M ↦ M.submatrix e.symm e.symm) hd₁_sub
          rw [conj_diagonal_submatrix_equiv] at h
          have hlhs : ((diagonal d₁).submatrix e e).submatrix e.symm e.symm =
              diagonal d₁ := by
            ext i j; simp only [submatrix_apply, Equiv.apply_symm_apply]
          rwa [hlhs] at h
        have hB'_V : B' = V * diagonal dB * Vᵀ := by
          have h := congrArg (fun M ↦ M.submatrix e.symm e.symm) hB'_sub
          rw [conj_diagonal_submatrix_equiv] at h
          have hlhs : (B'.submatrix e e).submatrix e.symm e.symm = B' := by ext i j; simp
          rwa [hlhs] at h
        refine ⟨U₁ * V, mul_mem hU₁ (submatrix_equiv_mem_orthogonalGroup hW_orth e.symm),
          dA, dB, ?_, ?_⟩
        · rw [hAU₁, hd₁_V]; simp [_root_.Matrix.transpose_mul, _root_.Matrix.mul_assoc]
        · rw [hB_rec, hB'_V]; simp [_root_.Matrix.transpose_mul, _root_.Matrix.mul_assoc]

/-- Commuting real symmetric matrices over any finite index type are simultaneously orthogonally
diagonalizable by a single real orthogonal matrix. -/
theorem IsSymm.exists_orthogonalGroup_conj_diagonal_of_commute
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) (hAB : Commute A B) :
    ∃ O ∈ orthogonalGroup ι ℝ, ∃ dA dB : ι → ℝ,
      A = O * diagonal dA * Oᵀ ∧ B = O * diagonal dB * Oᵀ :=
  exists_orthogonalGroup_conj_diagonal_of_card (Fintype.card ι) rfl hA hB hAB

/-- Two real symmetric matrices over a finite index type commute if and only if they admit a
simultaneous real orthogonal diagonalization. -/
theorem IsSymm.commute_iff_exists_orthogonalGroup_conj_diagonal
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) :
    Commute A B ↔
      ∃ O ∈ orthogonalGroup ι ℝ, ∃ dA dB : ι → ℝ,
        A = O * diagonal dA * Oᵀ ∧ B = O * diagonal dB * Oᵀ := by
  refine ⟨IsSymm.exists_orthogonalGroup_conj_diagonal_of_commute hA hB, ?_⟩
  rintro ⟨O, hO, dA, dB, rfl, rfl⟩
  have hO_tmul : Oᵀ * O = 1 := by rwa [mem_orthogonalGroup_iff'] at hO
  have hdiag_comm : diagonal dA * diagonal dB =
      diagonal dB * diagonal dA := by
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j <;> simp [hij, mul_comm]
  rw [Commute, SemiconjBy]
  calc
    (O * diagonal dA * Oᵀ) * (O * diagonal dB * Oᵀ)
        = O * (diagonal dA * (Oᵀ * O) * diagonal dB) * Oᵀ := by
          simp [_root_.Matrix.mul_assoc]
    _ = O * (diagonal dB * diagonal dA) * Oᵀ := by
          rw [hO_tmul, _root_.Matrix.mul_one, hdiag_comm]
    _ = O * (diagonal dB * (Oᵀ * O) * diagonal dA) * Oᵀ := by
          rw [hO_tmul, _root_.Matrix.mul_one]
    _ = (O * diagonal dB * Oᵀ) * (O * diagonal dA * Oᵀ) := by
          simp [_root_.Matrix.mul_assoc]

end SimultaneousOrthogonalDiagonalization

/-! ### 2. Unitary Takagi Factorization of Complex Unitary Symmetric Matrices -/

section UnitaryTakagi

private def realPart {ι : Type*} (S : Matrix ι ι ℂ) : Matrix ι ι ℝ :=
  fun i j ↦ (S i j).re

private def imagPart {ι : Type*} (S : Matrix ι ι ℂ) : Matrix ι ι ℝ :=
  fun i j ↦ (S i j).im

@[simp]
private lemma realPart_apply {ι : Type*} (S : Matrix ι ι ℂ) (i j : ι) :
    realPart S i j = (S i j).re :=
  rfl

@[simp]
private lemma imagPart_apply {ι : Type*} (S : Matrix ι ι ℂ) (i j : ι) :
    imagPart S i j = (S i j).im :=
  rfl

private lemma real_imag_parts_of_isUnitarySymm
    {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℂ} (hS : IsUnitarySymm S) :
    (realPart S).IsSymm ∧ (imagPart S).IsSymm ∧
      realPart S * realPart S + imagPart S * imagPart S = 1 ∧
      Commute (realPart S) (imagPart S) := by
  have hX_symm : (realPart S).IsSymm := by
    ext i j; exact congrArg Complex.re (congrFun (congrFun hS.transpose_eq i) j)
  have hY_symm : (imagPart S).IsSymm := by
    ext i j; exact congrArg Complex.im (congrFun (congrFun hS.transpose_eq i) j)
  have hmul : S * S.map star = 1 := hS.mul_map_star
  have hsq : realPart S * realPart S + imagPart S * imagPart S = 1 := by
    ext i k
    have hik := congrArg Complex.re (congrFun (congrFun hmul i) k)
    have hlhs : ((S * S.map star) i k).re =
        (realPart S * realPart S + imagPart S * imagPart S) i k := by
      simp [_root_.Matrix.mul_apply, Complex.mul_re, Finset.sum_add_distrib]
    have hrhs : ((1 : Matrix ι ι ℂ) i k).re = (1 : Matrix ι ι ℝ) i k := by
      by_cases h : i = k <;> simp [_root_.Matrix.one_apply, h]
    linarith
  have hcomm : Commute (realPart S) (imagPart S) := by
    rw [Commute, SemiconjBy]
    ext i k
    have hik := congrArg Complex.im (congrFun (congrFun hmul i) k)
    have hlhs : ((S * S.map star) i k).im =
        (imagPart S * realPart S) i k - (realPart S * imagPart S) i k := by
      simp only [_root_.Matrix.mul_apply, map_apply, RCLike.star_def, Complex.im_sum,
        Complex.mul_im, Complex.conj_re, Complex.conj_im, realPart_apply, imagPart_apply]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hrhs : ((1 : Matrix ι ι ℂ) i k).im = 0 := by
      by_cases h : i = k <;> simp [_root_.Matrix.one_apply, h]
    linarith
  exact ⟨hX_symm, hY_symm, hsq, hcomm⟩

private lemma exists_unit_sq_eq_of_re_sq_add_im_sq
    {x y : ℝ} (hxy : x * x + y * y = 1) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ w * w = (x : ℂ) + (y : ℂ) * Complex.I := by
  let z : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
  have hnormSq : Complex.normSq z = 1 := by
    rw [Complex.normSq_apply]; simpa [z] using hxy
  have hz_norm : ‖z‖ = 1 := by
    have hsq : ‖z‖ ^ 2 = 1 := by rw [Complex.sq_norm, hnormSq]
    nlinarith [norm_nonneg z]
  let w : ℂ := Complex.exp (((Complex.arg z / 2 : ℝ) : ℂ) * Complex.I)
  refine ⟨w, Complex.norm_exp_ofReal_mul_I (Complex.arg z / 2), ?_⟩
  calc
    w * w = Complex.exp (((Complex.arg z / 2 : ℝ) : ℂ) * Complex.I +
        ((Complex.arg z / 2 : ℝ) : ℂ) * Complex.I) := (Complex.exp_add _ _).symm
    _ = Complex.exp ((Complex.arg z : ℂ) * Complex.I) := by congr 1; push_cast; ring
    _ = (‖z‖ : ℂ) * Complex.exp ((Complex.arg z : ℂ) * Complex.I) := by
          rw [hz_norm, Complex.ofReal_one, one_mul]
    _ = z := Complex.norm_mul_exp_arg_mul_I z

private lemma map_ofReal_mem_unitaryGroup
    {ι : Type*} [Fintype ι] [DecidableEq ι] {O : Matrix ι ι ℝ}
    (hO : O ∈ orthogonalGroup ι ℝ) :
    O.map Complex.ofReal ∈ unitaryGroup ι ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
  have hconj : (O.map Complex.ofReal)ᴴ = (Oᵀ).map Complex.ofReal := by ext i j; simp
  have hmul : O.map Complex.ofReal * (Oᵀ).map Complex.ofReal = (O * Oᵀ).map Complex.ofReal := by
    ext i j; simp [_root_.Matrix.mul_apply]
  have hO_mul : O * Oᵀ = 1 := by rwa [mem_orthogonalGroup_iff] at hO
  rw [hconj, hmul, hO_mul]
  ext i j; by_cases hij : i = j <;> simp [_root_.Matrix.one_apply, hij]

private lemma diagonal_mem_unitaryGroup_of_norm_eq_one
    {ι : Type*} [Fintype ι] [DecidableEq ι] {w : ι → ℂ} (hw : ∀ i, ‖w i‖ = 1) :
    diagonal w ∈ unitaryGroup ι ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [diagonal_apply_eq, Pi.star_apply, RCLike.star_def, _root_.Matrix.one_apply_eq]
    rw [RCLike.mul_conj, hw i]
    norm_num
  · simp [hij]

/-- **Unitary Takagi factorization**: every complex unitary symmetric matrix over a finite index
type factors as `Q * Qᵀ` for some unitary matrix `Q ∈ Matrix.unitaryGroup ι ℂ`. -/
private theorem IsUnitarySymm.exists_unitaryGroup_mul_transpose_self
    {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℂ} (hS : IsUnitarySymm S) :
    ∃ Q ∈ unitaryGroup ι ℂ, S = Q * Qᵀ := by
  obtain ⟨hX_symm, hY_symm, hXY_sq, hXY_comm⟩ := real_imag_parts_of_isUnitarySymm hS
  obtain ⟨O, hO, dX, dY, hX_diag, hY_diag⟩ :=
    IsSymm.exists_orthogonalGroup_conj_diagonal_of_commute hX_symm hY_symm hXY_comm
  have hO_tmul : Oᵀ * O = 1 := by rwa [mem_orthogonalGroup_iff'] at hO
  have hconj_sq : ∀ {M : Matrix ι ι ℝ} {d : ι → ℝ},
      M = O * diagonal d * Oᵀ →
      Oᵀ * (M * M) * O = diagonal (fun k ↦ d k * d k) := by
    intro M d hM
    calc
      Oᵀ * (M * M) * O
          = (Oᵀ * O) * diagonal d * (Oᵀ * O) * diagonal d * (Oᵀ * O) := by
            rw [hM]; simp [_root_.Matrix.mul_assoc]
      _ = diagonal d * diagonal d := by simp [hO_tmul]
      _ = diagonal (fun k ↦ d k * d k) := diagonal_mul_diagonal d d
  have hd_unit : ∀ i : ι, dX i * dX i + dY i * dY i = 1 := by
    intro i
    have hsum : diagonal (fun k ↦ dX k * dX k) +
        diagonal (fun k ↦ dY k * dY k) = 1 := by
      rw [← hconj_sq hX_diag, ← hconj_sq hY_diag, ← _root_.Matrix.add_mul,
        ← _root_.Matrix.mul_add, hXY_sq, _root_.Matrix.mul_one, hO_tmul]
    simpa using congrFun (congrFun hsum i) i
  choose w hw_norm hw_sq using
    fun i ↦ exists_unit_sq_eq_of_re_sq_add_im_sq (hd_unit i)
  let Oℂ : Matrix ι ι ℂ := O.map Complex.ofReal
  let Q : Matrix ι ι ℂ := Oℂ * diagonal w
  have hQ_unit : Q ∈ unitaryGroup ι ℂ :=
    mul_mem (map_ofReal_mem_unitaryGroup hO) (diagonal_mem_unitaryGroup_of_norm_eq_one hw_norm)
  refine ⟨Q, hQ_unit, ?_⟩
  have hQQT : Q * Qᵀ =
      Oℂ * diagonal (fun k ↦ (dX k : ℂ) + (dY k : ℂ) * Complex.I) * Oℂᵀ := by
    have hassoc : Q * Qᵀ = Oℂ * (diagonal w * diagonal w) * Oℂᵀ := by
      simp only [Q, _root_.Matrix.transpose_mul, _root_.Matrix.diagonal_transpose,
        _root_.Matrix.mul_assoc]
    rw [hassoc, diagonal_mul_diagonal]
    simp only [hw_sq]
  have hdiag_split :
      diagonal (fun k ↦ (dX k : ℂ) + (dY k : ℂ) * Complex.I) =
        diagonal (fun k ↦ (dX k : ℂ)) +
          Complex.I • diagonal (fun k ↦ (dY k : ℂ)) := by
    ext a b; by_cases hab : a = b <;> simp [hab, mul_comm]
  rw [hQQT, hdiag_split, _root_.Matrix.mul_add, _root_.Matrix.add_mul,
    _root_.Matrix.mul_smul, _root_.Matrix.smul_mul]
  ext i j
  have hX_ij : (realPart S i j : ℂ) =
      (Oℂ * diagonal (fun k ↦ (dX k : ℂ)) * Oℂᵀ) i j := by
    have h := congrArg Complex.ofReal (congrFun (congrFun hX_diag i) j)
    simpa [Oℂ, _root_.Matrix.mul_apply, diagonal] using h
  have hY_ij : (imagPart S i j : ℂ) =
      (Oℂ * diagonal (fun k ↦ (dY k : ℂ)) * Oℂᵀ) i j := by
    have h := congrArg Complex.ofReal (congrFun (congrFun hY_diag i) j)
    simpa [Oℂ, _root_.Matrix.mul_apply, diagonal] using h
  have hS_ij : S i j = (realPart S i j : ℂ) + (imagPart S i j : ℂ) * Complex.I :=
    (Complex.re_add_im (S i j)).symm
  simp only [_root_.Matrix.add_apply, _root_.Matrix.smul_apply, smul_eq_mul]
  rw [← hX_ij, ← hY_ij, hS_ij]
  ring

/-- A complex square matrix over a finite index type is unitary symmetric if and only if it equals
`Q * Qᵀ` for some unitary matrix `Q ∈ Matrix.unitaryGroup ι ℂ`. -/
private theorem isUnitarySymm_iff_exists_unitaryGroup_mul_transpose_self'
    {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℂ) :
    IsUnitarySymm S ↔ ∃ Q ∈ unitaryGroup ι ℂ, S = Q * Qᵀ :=
  ⟨fun hS ↦ hS.exists_unitaryGroup_mul_transpose_self,
    fun ⟨_, hQ, hSQ⟩ ↦ hSQ ▸ isUnitarySymm_mul_transpose_self hQ⟩

/-- Transposed unitary Takagi factorization: every complex unitary symmetric matrix over a finite
index type factors as `Qᵀ * Q` for some unitary matrix `Q ∈ Matrix.unitaryGroup ι ℂ`. -/
theorem IsUnitarySymm.exists_unitaryGroup_transpose_mul_self
    {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℂ} (hS : IsUnitarySymm S) :
    ∃ Q ∈ unitaryGroup ι ℂ, S = Qᵀ * Q := by
  obtain ⟨Q, hQ, hSQ⟩ := hS.exists_unitaryGroup_mul_transpose_self
  refine ⟨Qᵀ, transpose_mem_unitaryGroup_iff.mpr hQ, ?_⟩
  simpa using hSQ

/-- A complex square matrix over a finite index type is unitary symmetric if and only if it equals
`Qᵀ * Q` for some unitary matrix `Q ∈ Matrix.unitaryGroup ι ℂ`. -/
theorem isUnitarySymm_iff_exists_unitaryGroup_transpose_mul_self
    {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℂ) :
    IsUnitarySymm S ↔ ∃ Q ∈ unitaryGroup ι ℂ, S = Qᵀ * Q :=
  ⟨fun hS ↦ hS.exists_unitaryGroup_transpose_mul_self,
    fun ⟨_, hQ, hSQ⟩ ↦ hSQ ▸ isUnitarySymm_transpose_mul_self hQ⟩

end UnitaryTakagi

/-! ### 3. Concrete Non-Vacuity and Hypothesis-Sharpness Witnesses on `Fin 2` -/

section Witnesses

/-- Non-vacuity witness on `Fin 2`: a nontrivial non-diagonal complex unitary symmetric matrix
exists and admits a unitary Takagi factorization `S = Q * Qᵀ` with `Q ∈ Matrix.unitaryGroup`. -/
private theorem exists_unitaryGroup_mul_transpose_self_witness_fin_two :
    ∃ S : Matrix (Fin 2) (Fin 2) ℂ,
      IsUnitarySymm S ∧ S 0 1 ≠ 0 ∧ ∃ Q ∈ unitaryGroup (Fin 2) ℂ, S = Q * Qᵀ := by
  let S : Matrix (Fin 2) (Fin 2) ℂ :=
    !![(3 / 5 : ℂ), (4 / 5 : ℂ) * Complex.I; (4 / 5 : ℂ) * Complex.I, (3 / 5 : ℂ)]
  have hS : IsUnitarySymm S := by
    refine ⟨?_, ?_⟩
    · rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
      ext i j
      fin_cases i <;> fin_cases j <;>
        apply Complex.ext <;>
        simp [S, _root_.Matrix.mul_apply, Fin.sum_univ_two, map_ofNat] <;>
        norm_num
    · ext i j
      fin_cases i <;> fin_cases j <;> rfl
  have hS01 : S 0 1 ≠ 0 := by simp [S, Complex.I_ne_zero]
  exact ⟨S, hS, hS01, hS.exists_unitaryGroup_mul_transpose_self⟩

/-- Sharpness witness on `Fin 2`: the symmetry hypothesis in the unitary Takagi factorization
cannot be dropped, as there exists a unitary `2 × 2` matrix `U` not of the form `Q * Qᵀ` for any
`Q ∈ Matrix.unitaryGroup (Fin 2) ℂ`. -/
private theorem exists_unitaryGroup_not_exists_mul_transpose_self_fin_two :
    ∃ U ∈ unitaryGroup (Fin 2) ℂ,
      ¬ ∃ Q ∈ unitaryGroup (Fin 2) ℂ, U = Q * Qᵀ := by
  let U : Matrix (Fin 2) (Fin 2) ℂ := _root_.Matrix.of ![![0, 1], ![-1, 0]]
  have hU : U ∈ unitaryGroup (Fin 2) ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [U, _root_.Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨U, hU, ?_⟩
  rintro ⟨Q, hQ, hUQ⟩
  have hsymm : Uᵀ = U := by
    rw [hUQ]
    exact (isUnitarySymm_mul_transpose_self hQ).transpose_eq
  have h01 := congrFun (congrFun hsymm 0) 1
  simp [U] at h01
  norm_num at h01

/-- Sharpness witness on `Fin 2`: the commutativity hypothesis in simultaneous real orthogonal
diagonalization cannot be dropped, as there exist real symmetric `2 × 2` matrices `A` and `B`
admitting no common real orthogonal diagonalizer. -/
private theorem exists_isSymm_not_exists_orthogonalGroup_conj_diagonal_fin_two :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ,
      A.IsSymm ∧ B.IsSymm ∧
        ¬ ∃ O ∈ orthogonalGroup (Fin 2) ℝ, ∃ dA dB : Fin 2 → ℝ,
          A = O * diagonal dA * Oᵀ ∧ B = O * diagonal dB * Oᵀ := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := _root_.Matrix.of ![![1, 0], ![0, -1]]
  let B : Matrix (Fin 2) (Fin 2) ℝ := _root_.Matrix.of ![![0, 1], ![1, 0]]
  have hA : A.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hB : B.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  refine ⟨A, B, hA, hB, fun hex ↦ ?_⟩
  have hAB : Commute A B :=
    (IsSymm.commute_iff_exists_orthogonalGroup_conj_diagonal hA hB).mpr hex
  have h01 := congrFun (congrFun hAB.eq 0) 1
  simp [A, B, _root_.Matrix.mul_apply, Fin.sum_univ_two] at h01
  norm_num at h01

end Witnesses

end PaperLib.Matrix

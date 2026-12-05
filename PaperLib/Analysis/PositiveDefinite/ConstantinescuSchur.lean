module

public import PaperLib.Analysis.Matrix.SpectralPseudoinverse
public import PaperLib.Analysis.Matrix.UnitarySVD

import PaperLib.Analysis.Matrix.CholeskyGramSchmidt
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Scalar Positive Kernels, Constantinescu Schur Parameters, and Bijection Theorem

For scalar kernels `K : ℕ → ℕ → ℂ` on `ℕ`, this module develops positive/normalized/strictly
positive kernels (`kernelWindow`, `IsPositiveKernel`, `IsNormalizedKernel`,
`IsStrictlyPositiveKernel`, `normalizedKernel`), Constantinescu's Moore–Penrose Schur parameters
`schurParam` and defects `schurDefect`, the one-step Schur/Sylvester block reduction
`posDef_and_det_kernelWindow_step`, and the kernel reconstruction bijection (`reconstructKernel`).

- `\label{cschur:def:positive-kernel}`: `kernelWindow`, `IsPositiveKernel`, `IsNormalizedKernel`,
  `IsStrictlyPositiveKernel`, `normalizedKernel` (`_def`, `_apply`, `_submatrix_zero`).
- `\label{cschur:def:schur-param}`: `schurParam`, `schurDefect` (`_def`, `_of_le`, `_succ`).
- `\label{cschur:prop:kernel-normalization}`: positivity/diagonal lemmas, finset quadratic form,
  diagonal congruences, `schurParam_normalizedKernel`.
- `\label{cschur:thm:schur-step}`: `normalizedKernel_eq_add_schurParam`, `norm_schurParam_le_one`,
  `posDef_and_det_kernelWindow_step`, `norm_schurParam_lt_one`, `schurDefect_pos`.
- `\label{cschur:thm:constantinescu-bijection}`: `reconstructNormalizedKernel`,
  `reconstructKernel`, and the normalized/general existence–uniqueness bijections.
-/

public section

open scoped ComplexOrder InnerProductSpace Matrix

namespace PositiveKernel

/-! ### Principal Kernel Windows, Positivity Predicates, and Diagonal Normalization -/

/-- Finite contiguous principal window `K_{[i, j]}` of size `(j + 1 - i) × (j + 1 - i)`. -/
def kernelWindow (K : ℕ → ℕ → ℂ) (i j : ℕ) :
    Matrix (Fin (j + 1 - i)) (Fin (j + 1 - i)) ℂ :=
  Matrix.of fun a b ↦ K (i + a.1) (i + b.1)

/-- Definitional expansion of `PositiveKernel.kernelWindow`. -/
theorem kernelWindow_def (K : ℕ → ℕ → ℂ) (i j : ℕ) :
    kernelWindow K i j = Matrix.of fun a b ↦ K (i + a.1) (i + b.1) := by rfl

/-- Entrywise evaluation of `PositiveKernel.kernelWindow`. -/
@[simp, grind =] theorem kernelWindow_apply (K : ℕ → ℕ → ℂ) (i j : ℕ) (a b : Fin (j + 1 - i)) :
    kernelWindow K i j a b = K (i + a.1) (i + b.1) := by rfl

/-- A scalar kernel `K : ℕ → ℕ → ℂ` is positive semidefinite on all leading principal windows. -/
def IsPositiveKernel (K : ℕ → ℕ → ℂ) : Prop := ∀ n : ℕ, (kernelWindow K 0 n).PosSemidef

/-- Definitional characterization of `PositiveKernel.IsPositiveKernel`. -/
theorem isPositiveKernel_def (K : ℕ → ℕ → ℂ) :
    IsPositiveKernel K ↔ ∀ n : ℕ, (kernelWindow K 0 n).PosSemidef := by rfl

/-- A scalar kernel `K : ℕ → ℕ → ℂ` is normalized if `K n n = 1` for all `n : ℕ`. -/
def IsNormalizedKernel (K : ℕ → ℕ → ℂ) : Prop := ∀ n : ℕ, K n n = 1

/-- Definitional characterization of `PositiveKernel.IsNormalizedKernel`. -/
theorem isNormalizedKernel_def (K : ℕ → ℕ → ℂ) :
    IsNormalizedKernel K ↔ ∀ n : ℕ, K n n = 1 := by rfl

/-- A scalar kernel `K : ℕ → ℕ → ℂ` is strictly positive definite on all leading windows. -/
def IsStrictlyPositiveKernel (K : ℕ → ℕ → ℂ) : Prop := ∀ n : ℕ, (kernelWindow K 0 n).PosDef

/-- Definitional characterization of `PositiveKernel.IsStrictlyPositiveKernel`. -/
theorem isStrictlyPositiveKernel_def (K : ℕ → ℕ → ℂ) :
    IsStrictlyPositiveKernel K ↔ ∀ n : ℕ, (kernelWindow K 0 n).PosDef := by rfl

/-- Diagonal normalization `K(n, m) / (√(K(n, n).re) * √(K(m, m).re))` of a scalar kernel `K`. -/
noncomputable def normalizedKernel (K : ℕ → ℕ → ℂ) (n m : ℕ) : ℂ :=
  K n m / ((Real.sqrt (K n n).re : ℂ) * (Real.sqrt (K m m).re : ℂ))

/-- Definitional expansion of `PositiveKernel.normalizedKernel`. -/
theorem normalizedKernel_def (K : ℕ → ℕ → ℂ) : normalizedKernel K =
    fun n m ↦ K n m / ((Real.sqrt (K n n).re : ℂ) * (Real.sqrt (K m m).re : ℂ)) := by rfl

/-- Entrywise evaluation of `PositiveKernel.normalizedKernel`. -/
@[simp, grind =] theorem normalizedKernel_apply (K : ℕ → ℕ → ℂ) (n m : ℕ) :
    normalizedKernel K n m =
      K n m / ((Real.sqrt (K n n).re : ℂ) * (Real.sqrt (K m m).re : ℂ)) := by rfl

/-- **Constantinescu's Schur parameters** `γ_{i, j}` of a scalar kernel `K : ℕ → ℕ → ℂ`. -/
noncomputable def schurParam (K : ℕ → ℕ → ℂ) (i j : ℕ) : ℂ :=
  if i < j then
    let B := normalizedKernel K; let M := kernelWindow B (i + 1) (j - 1)
    let x := M.hermitianPseudoInverse *ᵥ fun a ↦ B (i + 1 + a.1) i
    let y := M.hermitianPseudoInverse *ᵥ fun a ↦ B (i + 1 + a.1) j
    (B i j - star x ⬝ᵥ (M *ᵥ y)) / ((Real.sqrt (1 - (star x ⬝ᵥ (M *ᵥ x)).re) : ℂ) *
      (Real.sqrt (1 - (star y ⬝ᵥ (M *ᵥ y)).re) : ℂ))
  else 0

/-- Definitional expansion of `PositiveKernel.schurParam`. -/
theorem schurParam_def (K : ℕ → ℕ → ℂ) (i j : ℕ) : schurParam K i j =
    if i < j then
      let B := normalizedKernel K; let M := kernelWindow B (i + 1) (j - 1)
      let x := M.hermitianPseudoInverse *ᵥ fun a ↦ B (i + 1 + a.1) i
      let y := M.hermitianPseudoInverse *ᵥ fun a ↦ B (i + 1 + a.1) j
      (B i j - star x ⬝ᵥ (M *ᵥ y)) / ((Real.sqrt (1 - (star x ⬝ᵥ (M *ᵥ x)).re) : ℂ) *
        (Real.sqrt (1 - (star y ⬝ᵥ (M *ᵥ y)).re) : ℂ))
    else 0 := by rfl

/-- **Schur defect** `d_{i, j} = √(1 - ‖γ_{i, j}‖²)` associated with `schurParam K i j`. -/
noncomputable def schurDefect (K : ℕ → ℕ → ℂ) (i j : ℕ) : ℝ :=
  Real.sqrt (1 - ‖schurParam K i j‖ ^ 2)

/-- Definitional expansion of `PositiveKernel.schurDefect`. -/
theorem schurDefect_def (K : ℕ → ℕ → ℂ) (i j : ℕ) :
    schurDefect K i j = Real.sqrt (1 - ‖schurParam K i j‖ ^ 2) := by rfl

/-- Schur parameters vanish on and below the diagonal (`j ≤ i`). -/
@[simp, grind =] theorem schurParam_of_le (K : ℕ → ℕ → ℂ) {i j : ℕ} (h : j ≤ i) :
    schurParam K i j = 0 :=
  schurParam_def K i j ▸ ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr h)

/-- Schur defects equal `1` on and below the diagonal (`j ≤ i`). -/
@[simp, grind =] theorem schurDefect_of_le (K : ℕ → ℕ → ℂ) {i j : ℕ} (h : j ≤ i) :
    schurDefect K i j = 1 := by simp [schurDefect_def, schurParam_of_le K h]

/-- First-superdiagonal Schur parameter `γ_{i, i+1}` equals the normalized entry `B(i, i+1)`. -/
@[simp, grind =] theorem schurParam_succ (K : ℕ → ℕ → ℂ) (i : ℕ) :
    schurParam K i (i + 1) = normalizedKernel K i (i + 1) := by
  rw [schurParam_def, ite_eq_left (Nat.lt_succ_self i)]
  have _ : IsEmpty (Fin ((i + 1) - 1 + 1 - (i + 1))) :=
    (by omega : (i + 1) - 1 + 1 - (i + 1) = 0) ▸ Fin.isEmpty
  simp [dotProduct]

/-- Every Schur defect is nonnegative. -/
theorem schurDefect_nonneg (K : ℕ → ℕ → ℂ) (i j : ℕ) : 0 ≤ schurDefect K i j :=
  Real.sqrt_nonneg _

/-- Squared Schur defect identity `d_{i, j}² = 1 - ‖γ_{i, j}‖²` when `‖γ_{i, j}‖ ≤ 1`. -/
theorem schurDefect_sq_of_norm_le_one {K : ℕ → ℕ → ℂ} {i j : ℕ} (h : ‖schurParam K i j‖ ≤ 1) :
    schurDefect K i j ^ 2 = 1 - ‖schurParam K i j‖ ^ 2 := by
  rw [schurDefect_def, Real.sq_sqrt]; nlinarith [norm_nonneg (schurParam K i j)]

private lemma posSemidef_of_isHermitian_re {n : Type*} [Fintype n] {A : Matrix n n ℂ}
    (hH : A.IsHermitian) (hre : ∀ x : n → ℂ, 0 ≤ (star x ⬝ᵥ (A *ᵥ x)).re) : A.PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun x ↦ Complex.nonneg_iff.mpr
    ⟨hre x, (Complex.conj_eq_iff_im.mp (hH.star_dotProduct_mulVec_comm x x)).symm⟩

private lemma posDef_iff_posSemidef_and_det_ne_zero {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} : A.PosDef ↔ A.PosSemidef ∧ A.det ≠ 0 :=
  ⟨fun hA ↦ ⟨hA.posSemidef, hA.det_pos.ne'⟩, fun ⟨hA, hdet⟩ ↦
    Matrix.posDef_iff_posSemidef_and_mulVec_injective.mpr ⟨hA, Matrix.mulVec_injective_of_isUnit
      ((Matrix.isUnit_iff_isUnit_det A).mpr (IsUnit.mk0 _ hdet))⟩⟩

/-- Any principal window `kernelWindow K i j` embeds as a principal submatrix of
`kernelWindow K 0 N` whenever `j ≤ N`. -/
theorem kernelWindow_submatrix_zero (K : ℕ → ℕ → ℂ) (i j N : ℕ) (hN : j ≤ N) :
    kernelWindow K i j = (kernelWindow K 0 N).submatrix
      (fun a : Fin (j + 1 - i) ↦ ⟨i + a.1, by omega⟩) fun a ↦ ⟨i + a.1, by omega⟩ := by
  ext; simp [kernelWindow_apply]

/-- Every finite principal window of a positive kernel is positive semidefinite. -/
theorem IsPositiveKernel.posSemidef_kernelWindow {K : ℕ → ℕ → ℂ} (hK : IsPositiveKernel K)
    (i j : ℕ) : (kernelWindow K i j).PosSemidef :=
  kernelWindow_submatrix_zero K i j j le_rfl ▸ (hK j).submatrix _

/-- A positive kernel is Hermitian: `K n m = star (K m n)`. -/
theorem IsPositiveKernel.symm {K : ℕ → ℕ → ℂ} (hK : IsPositiveKernel K) (n m : ℕ) :
    K n m = star (K m n) := by
  simpa [kernelWindow_apply] using (congrArg (fun A : Matrix (Fin (n + m + 1)) (Fin (n + m + 1)) ℂ
    ↦ A ⟨n, by omega⟩ ⟨m, by omega⟩) (hK (n + m)).isHermitian.eq).symm

/-- Every diagonal entry `K n n` of a positive kernel is nonnegative in the complex order. -/
theorem IsPositiveKernel.diag_nonneg {K : ℕ → ℕ → ℂ} (hK : IsPositiveKernel K) (n : ℕ) :
    0 ≤ K n n := by simpa [kernelWindow_apply] using (hK n).2 (Finsupp.single ⟨n, by omega⟩ 1)

/-- The real part of every diagonal entry `K n n` of a positive kernel is nonnegative. -/
theorem IsPositiveKernel.diag_re_nonneg {K : ℕ → ℕ → ℂ} (hK : IsPositiveKernel K) (n : ℕ) :
    0 ≤ (K n n).re := (Complex.nonneg_iff.mp (hK.diag_nonneg n)).1

/-- The imaginary part of every diagonal entry `K n n` of a positive kernel vanishes. -/
theorem IsPositiveKernel.diag_im_eq_zero {K : ℕ → ℕ → ℂ} (hK : IsPositiveKernel K) (n : ℕ) :
    (K n n).im = 0 := (Complex.nonneg_iff.mp (hK.diag_nonneg n)).2.symm

/-- Every diagonal entry `K n n` of a positive kernel equals `((K n n).re : ℂ)`. -/
theorem IsPositiveKernel.diag_eq_re {K : ℕ → ℕ → ℂ} (hK : IsPositiveKernel K) (n : ℕ) :
    K n n = ((K n n).re : ℂ) := Complex.ext rfl (hK.diag_im_eq_zero n)

/-- Finset quadratic-form characterization of `PositiveKernel.IsPositiveKernel`. -/
theorem isPositiveKernel_iff_finset_sum_nonneg {K : ℕ → ℕ → ℂ} :
    IsPositiveKernel K ↔ (∀ n m : ℕ, K n m = star (K m n)) ∧
      ∀ (s : Finset ℕ) (c : ℕ → ℂ), 0 ≤ (∑ a ∈ s, ∑ b ∈ s, star (c a) * K a b * c b).re := by
  have hrange (n : ℕ) (c : ℕ → ℂ) : (star (fun a : Fin (n + 1) ↦ c a.1)) ⬝ᵥ
      (kernelWindow K 0 n *ᵥ fun a : Fin (n + 1) ↦ c a.1) =
      ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1), star (c a) * K a b * c b := by
    simp only [dotProduct, Matrix.mulVec, kernelWindow_apply, zero_add, Finset.mul_sum,
      Pi.star_apply, ← mul_assoc]
    rw [← Fin.sum_univ_eq_sum_range (fun a ↦ ∑ b ∈ Finset.range (n + 1),
      star (c a) * K a b * c b) (n + 1)]
    exact Finset.sum_congr rfl fun a _ ↦
      Fin.sum_univ_eq_sum_range (fun b ↦ star (c a.1) * K a.1 b * c b) (n + 1)
  refine ⟨fun hK ↦ ⟨hK.symm, fun s c ↦ ?_⟩, fun ⟨hsym, hsum⟩ n ↦ ?_⟩
  · classical
    let c' : ℕ → ℂ := fun k ↦ if k ∈ s then c k else 0
    have hsub : s ⊆ Finset.range (s.sup id + 1) :=
      fun m hm ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hm))
    have heq : (∑ a ∈ Finset.range (s.sup id + 1), ∑ b ∈ Finset.range (s.sup id + 1),
        star (c' a) * K a b * c' b) = ∑ a ∈ s, ∑ b ∈ s, star (c a) * K a b * c b := by
      rw [← Finset.sum_subset hsub fun a _ ha ↦ by simp [c', ha]]
      exact Finset.sum_congr rfl fun a ha ↦ (Finset.sum_subset hsub fun b _ hb ↦ by
        simp [c', hb]).symm.trans (Finset.sum_congr rfl fun b hb ↦ by simp [c', ha, hb])
    rw [← heq, ← hrange (s.sup id) c']
    exact (Complex.nonneg_iff.mp ((hK (s.sup id)).dotProduct_mulVec_nonneg _)).1
  · refine posSemidef_of_isHermitian_re
      (by ext a b; simp [kernelWindow_apply, (hsym a.1 b.1).symm]) fun x ↦ ?_
    let c : ℕ → ℂ := fun k ↦ if hk : k < n + 1 then x ⟨k, hk⟩ else 0
    rw [← (funext fun a ↦ dite_eq_left_of_eq_true (eq_true a.2) :
      (fun a : Fin (n + 1) ↦ c a.1) = x), hrange n c]; exact hsum _ c

/-- Every strictly positive kernel is a positive kernel. -/
theorem IsStrictlyPositiveKernel.isPositiveKernel {K : ℕ → ℕ → ℂ}
    (hK : IsStrictlyPositiveKernel K) : IsPositiveKernel K := fun n ↦ (hK n).posSemidef

/-- Every finite principal window of a strictly positive kernel is positive definite. -/
theorem IsStrictlyPositiveKernel.posDef_kernelWindow {K : ℕ → ℕ → ℂ}
    (hK : IsStrictlyPositiveKernel K) (i j : ℕ) : (kernelWindow K i j).PosDef :=
  kernelWindow_submatrix_zero K i j j le_rfl ▸
    (hK j).submatrix fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)

/-- Every diagonal entry of a strictly positive kernel is strictly positive. -/
theorem IsStrictlyPositiveKernel.diag_pos {K : ℕ → ℕ → ℂ} (hK : IsStrictlyPositiveKernel K)
    (n : ℕ) : 0 < K n n := by
  simpa [kernelWindow_apply] using (hK.posDef_kernelWindow n n).diag_pos (i := ⟨0, by omega⟩)

/-- The real part of every diagonal entry of a strictly positive kernel is strictly positive. -/
theorem IsStrictlyPositiveKernel.diag_re_pos {K : ℕ → ℕ → ℂ} (hK : IsStrictlyPositiveKernel K)
    (n : ℕ) : 0 < (K n n).re := (Complex.pos_iff.mp (hK.diag_pos n)).1

/-- Normalization fixes already-normalized kernels. -/
@[simp, grind =] theorem normalizedKernel_eq_self_of_isNormalizedKernel {K : ℕ → ℕ → ℂ}
    (hN : IsNormalizedKernel K) : normalizedKernel K = K := by
  ext n m; simp [normalizedKernel_apply, hN n, hN m]

private lemma kernelWindow_diag_congr (K : ℕ → ℕ → ℂ) (i j : ℕ) (d : Fin (j + 1 - i) → ℂ) :
    (Matrix.diagonal d)ᴴ * kernelWindow K i j * Matrix.diagonal d =
      Matrix.of fun a b ↦ star (d a) * K (i + a.1) (i + b.1) * d b := by
  ext a b; simp [Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- Congruence relation expressing `kernelWindow (normalizedKernel K) i j` in terms of
`kernelWindow K i j`. -/
theorem kernelWindow_normalizedKernel_eq {K : ℕ → ℕ → ℂ} (i j : ℕ) :
    kernelWindow (normalizedKernel K) i j =
      (Matrix.diagonal fun a : Fin (j + 1 - i) ↦
        (((Real.sqrt (K (i + a.1) (i + a.1)).re)⁻¹ : ℝ) : ℂ))ᴴ * kernelWindow K i j *
      Matrix.diagonal fun a : Fin (j + 1 - i) ↦
        (((Real.sqrt (K (i + a.1) (i + a.1)).re)⁻¹ : ℝ) : ℂ) := by
  rw [kernelWindow_diag_congr]; ext a b
  simp only [Matrix.of_apply, Complex.star_def, map_inv₀, Complex.conj_ofReal, kernelWindow_apply,
    normalizedKernel_apply, Complex.ofReal_inv, div_eq_mul_inv, mul_inv]; ring

/-- Diagonal congruence recovering `kernelWindow K i j` from
`kernelWindow (normalizedKernel K) i j` under local positivity `(K k k).re > 0` on `[i, j]`. -/
theorem kernelWindow_eq_diagonal_mul_normalizedKernel_on {K : ℕ → ℕ → ℂ} {i j : ℕ}
    (hdiag : ∀ k, i ≤ k → k ≤ j → 0 < (K k k).re) : kernelWindow K i j =
      (Matrix.diagonal fun a : Fin (j + 1 - i) ↦ (Real.sqrt (K (i + a.1) (i + a.1)).re : ℂ))ᴴ *
        kernelWindow (normalizedKernel K) i j *
        Matrix.diagonal fun a : Fin (j + 1 - i) ↦ (Real.sqrt (K (i + a.1) (i + a.1)).re : ℂ) := by
  rw [kernelWindow_diag_congr]; ext a b
  simp only [Matrix.of_apply, Complex.star_def, Complex.conj_ofReal, kernelWindow_apply,
    normalizedKernel_apply]
  have ha : (Real.sqrt (K (i + a.1) (i + a.1)).re : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hdiag (i + a.1) (by omega) (by omega))).ne'
  have hb : (Real.sqrt (K (i + b.1) (i + b.1)).re : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hdiag (i + b.1) (by omega) (by omega))).ne'
  field_simp [ha, hb]

/-- Global diagonal congruence recovering `kernelWindow K i j` from
`kernelWindow (normalizedKernel K) i j` when `(K n n).re > 0` for all `n`. -/
theorem kernelWindow_eq_diagonal_mul_normalizedKernel {K : ℕ → ℕ → ℂ}
    (hdiag : ∀ n, 0 < (K n n).re) (i j : ℕ) : kernelWindow K i j =
      (Matrix.diagonal fun a : Fin (j + 1 - i) ↦ (Real.sqrt (K (i + a.1) (i + a.1)).re : ℂ))ᴴ *
        kernelWindow (normalizedKernel K) i j *
        Matrix.diagonal fun a : Fin (j + 1 - i) ↦ (Real.sqrt (K (i + a.1) (i + a.1)).re : ℂ) :=
  kernelWindow_eq_diagonal_mul_normalizedKernel_on fun k _ _ ↦ hdiag k

/-- Normalization preserves `PositiveKernel.IsPositiveKernel`. -/
theorem IsPositiveKernel.isPositiveKernel_normalizedKernel {K : ℕ → ℕ → ℂ}
    (hK : IsPositiveKernel K) : IsPositiveKernel (normalizedKernel K) :=
  fun n ↦ kernelWindow_normalizedKernel_eq 0 n ▸ (hK n).conjTranspose_mul_mul_same _

/-- At any index `n` with `0 < (K n n).re`, the normalized diagonal entry equals `1`. -/
theorem normalizedKernel_diag_eq_one {K : ℕ → ℕ → ℂ} (hK : IsPositiveKernel K) {n : ℕ}
    (hn : 0 < (K n n).re) : normalizedKernel K n n = 1 := by
  rw [normalizedKernel_apply]; nth_rw 1 [hK.diag_eq_re n]
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt hn.le,
    div_self (Complex.ofReal_ne_zero.mpr hn.ne')]

/-- If `K` is a positive kernel with `(K n n).re > 0` everywhere, then `normalizedKernel K` is
normalized. -/
theorem IsPositiveKernel.isNormalizedKernel_normalizedKernel {K : ℕ → ℕ → ℂ}
    (hK : IsPositiveKernel K) (hdiag : ∀ n, 0 < (K n n).re) :
    IsNormalizedKernel (normalizedKernel K) := fun n ↦ normalizedKernel_diag_eq_one hK (hdiag n)

/-- Normalization preserves `PositiveKernel.IsStrictlyPositiveKernel`. -/
theorem IsStrictlyPositiveKernel.isStrictlyPositiveKernel_normalizedKernel {K : ℕ → ℕ → ℂ}
    (hK : IsStrictlyPositiveKernel K) : IsStrictlyPositiveKernel (normalizedKernel K) :=
  fun n ↦ kernelWindow_normalizedKernel_eq 0 n ▸
    Matrix.PosDef.posDef_conjTranspose_diagonal_mul_self (hK n) fun _ ↦
      inv_pos.mpr (Real.sqrt_pos.mpr (hK.diag_re_pos _))

/-- For a strictly positive kernel `K`, `normalizedKernel K` is normalized. -/
theorem IsStrictlyPositiveKernel.isNormalizedKernel_normalizedKernel {K : ℕ → ℕ → ℂ}
    (hK : IsStrictlyPositiveKernel K) : IsNormalizedKernel (normalizedKernel K) :=
  hK.isPositiveKernel.isNormalizedKernel_normalizedKernel hK.diag_re_pos

/-- Diagonal normalization leaves all Schur parameters of a positive kernel unchanged. -/
@[simp, grind =] theorem schurParam_normalizedKernel {K : ℕ → ℕ → ℂ} (hK : IsPositiveKernel K)
    (i j : ℕ) : schurParam (normalizedKernel K) i j = schurParam K i j := by
  have hB : normalizedKernel (normalizedKernel K) = normalizedKernel K := by
    ext n m; rw [normalizedKernel_apply]
    by_cases hn : (K n n).re = 0; · simp [hn]
    by_cases hm : (K m m).re = 0; · simp [hm]
    rw [normalizedKernel_diag_eq_one hK (lt_of_le_of_ne (hK.diag_re_nonneg n) (Ne.symm hn)),
      normalizedKernel_diag_eq_one hK (lt_of_le_of_ne (hK.diag_re_nonneg m) (Ne.symm hm))]; simp
  simp only [schurParam_def, hB]

/-! ### Block Schur Complement, Constantinescu's Bijection, and Kernel Reconstruction -/

private def mat2 (a c : ℝ) (b : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun r s ↦ if r.1 = 0 then (if s.1 = 0 then (a : ℂ) else b)
    else (if s.1 = 0 then star b else (c : ℂ))

private lemma det_mat2 (a c : ℝ) (b : ℂ) : (mat2 a c b).det = ((a * c - ‖b‖ ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.det_fin_two]; simp [mat2, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma quad_mat2_re (a c : ℝ) (b : ℂ) (x : Fin 2 → ℂ) : (star x ⬝ᵥ (mat2 a c b *ᵥ x)).re =
    a * ‖x 0‖ ^ 2 + 2 * (star (x 0) * b * x 1).re + c * ‖x 1‖ ^ 2 := by
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, mat2, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply]; ring

private lemma posSemidef_mat2_iff {a c : ℝ} {b : ℂ} :
    (mat2 a c b).PosSemidef ↔ 0 ≤ a ∧ 0 ≤ c ∧ ‖b‖ ^ 2 ≤ a * c := by
  refine ⟨fun hS ↦ ?_, fun ⟨ha, hc, hb⟩ ↦ posSemidef_of_isHermitian_re
    (by ext r s; fin_cases r <;> fin_cases s <;> simp [mat2]) fun x ↦ ?_⟩
  · have hd := (Complex.nonneg_iff.mp hS.det_nonneg).1; rw [det_mat2, Complex.ofReal_re] at hd
    exact ⟨by simpa [mat2] using hS.diag_nonneg (i := 0),
      by simpa [mat2] using hS.diag_nonneg (i := 1), by linarith⟩
  · rw [quad_mat2_re]; by_cases ha0 : a = 0
    · subst ha0; obtain rfl : b = 0 := norm_le_zero_iff.mp (by nlinarith [norm_nonneg b])
      simp only [zero_mul, Complex.zero_re, mul_zero, add_zero, zero_add]
      exact mul_nonneg hc (sq_nonneg _)
    · have hid : a * (a * ‖x 0‖ ^ 2 + 2 * (star (x 0) * b * x 1).re + c * ‖x 1‖ ^ 2) =
          ‖(a : ℂ) * x 0 + b * x 1‖ ^ 2 + (a * c - ‖b‖ ^ 2) * ‖x 1‖ ^ 2 := by
        simp [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      nlinarith [lt_of_le_of_ne ha (Ne.symm ha0), sq_nonneg ‖(a : ℂ) * x 0 + b * x 1‖,
        mul_nonneg (sub_nonneg.mpr hb) (sq_nonneg ‖x 1‖)]

private lemma posDef_mat2_iff {a c : ℝ} {b : ℂ} :
    (mat2 a c b).PosDef ↔ 0 < a ∧ 0 < c ∧ ‖b‖ ^ 2 < a * c := by
  rw [posDef_iff_posSemidef_and_det_ne_zero, posSemidef_mat2_iff, det_mat2, ne_eq,
    Complex.ofReal_eq_zero]
  refine ⟨fun ⟨⟨_, _, hle⟩, hne⟩ ↦ ?_,
    fun ⟨ha, hc, hlt⟩ ↦ ⟨⟨ha.le, hc.le, hlt.le⟩, by linarith⟩⟩
  have hlt : ‖b‖ ^ 2 < a * c := lt_of_le_of_ne hle (sub_ne_zero.mp hne).symm
  exact ⟨by nlinarith [sq_nonneg ‖b‖], by nlinarith [sq_nonneg ‖b‖], hlt⟩

private def pivotEquiv {i j : ℕ} (hij : i < j) :
    Fin (j - 1 + 1 - (i + 1)) ⊕ Fin 2 ≃ Fin (j + 1 - i) where
  toFun | Sum.inl a => ⟨a.1 + 1, by omega⟩
        | Sum.inr k => if k.1 = 0 then ⟨0, by omega⟩ else ⟨j - i, by omega⟩
  invFun c := if _ : c.1 = 0 then Sum.inr 0 else if _ : c.1 = j - i then Sum.inr 1
    else Sum.inl ⟨c.1 - 1, by have := hij; have := c.2; omega⟩
  left_inv x := by rcases x with a | k <;> [(dsimp; split_ifs <;> [omega; congr 1]);
    (fin_cases k <;> simp [show j - i ≠ 0 by omega])]
  right_inv c := by dsimp; split_ifs with h1 h2 <;> ext <;> [simp [h1]; simp [h2]; (dsimp; omega)]

private lemma submatrix_pivotEquiv_eq {B : ℕ → ℕ → ℂ} (hBsym : ∀ n m, B n m = star (B m n))
    {i j : ℕ} (hij : i < j) (hBi : (B i i).im = 0) (hBj : (B j j).im = 0) :
    let U : Matrix (Fin (j - 1 + 1 - (i + 1))) (Fin 2) ℂ :=
      Matrix.of fun a s ↦ if s.1 = 0 then B (i + 1 + a.1) i else B (i + 1 + a.1) j
    (kernelWindow B i j).submatrix (pivotEquiv hij) (pivotEquiv hij) = Matrix.fromBlocks
      (kernelWindow B (i + 1) (j - 1)) U Uᴴ (mat2 (B i i).re (B j j).re (B i j)) := by
  intro U; have hdi : B i i = ((B i i).re : ℂ) := Complex.ext rfl hBi
  have hdj : B j j = ((B j j).re : ℂ) := Complex.ext rfl hBj
  ext r s; rcases r with a | r <;> rcases s with b | s
  · simp [pivotEquiv, kernelWindow_apply, Nat.add_assoc, Nat.add_comm 1]
  · fin_cases s <;> simp [pivotEquiv, kernelWindow_apply, U, Nat.add_assoc, Nat.add_comm 1,
      show i + (j - i) = j by omega]
  · fin_cases r <;> simp only [pivotEquiv, Equiv.coe_fn_mk, kernelWindow_apply,
      Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.conjTranspose_apply, U,
      Matrix.of_apply, one_ne_zero, ↓reduceIte] <;> rw [hBsym] <;> congr 2 <;> omega
  · fin_cases r <;> fin_cases s <;> simp [pivotEquiv, kernelWindow_apply, mat2,
      show i + (j - i) = j by omega, ← hdi, ← hdj, hBsym j i]

private lemma schurComplement_mat2_eq {m : Type*} [Fintype m] [DecidableEq m] {M : Matrix m m ℂ}
    (hM : M.PosSemidef) (u v : m → ℂ) (a c : ℝ) (b : ℂ)
    (hrange : (1 - M * M.hermitianPseudoInverse) *
      (Matrix.of fun k (s : Fin 2) ↦ if s.1 = 0 then u k else v k) = 0) :
    let x := M.hermitianPseudoInverse *ᵥ u; let y := M.hermitianPseudoInverse *ᵥ v
    let U : Matrix m (Fin 2) ℂ := Matrix.of fun k s ↦ if s.1 = 0 then u k else v k
    M *ᵥ x = u ∧ M *ᵥ y = v ∧ mat2 a c b - Uᴴ * M.hermitianPseudoInverse * U = mat2
      (a - (star x ⬝ᵥ (M *ᵥ x)).re) (c - (star y ⬝ᵥ (M *ᵥ y)).re) (b - star x ⬝ᵥ (M *ᵥ y)) := by
  intro x y U
  have hMU : M * M.hermitianPseudoInverse * U = U :=
    (sub_eq_zero.mp (by simpa [U, Matrix.sub_mul, Matrix.one_mul] using hrange)).symm
  have hx : M *ᵥ x = u := (Matrix.mulVec_mulVec (fun k ↦ U k 0) M M.hermitianPseudoInverse).trans
    (funext fun k ↦ congrArg (fun A : Matrix _ _ ℂ ↦ A k 0) hMU)
  have hy : M *ᵥ y = v := (Matrix.mulVec_mulVec (fun k ↦ U k 1) M M.hermitianPseudoInverse).trans
    (funext fun k ↦ congrArg (fun A : Matrix _ _ ℂ ↦ A k 1) hMU)
  have hq {p q : m → ℂ} (hp : M *ᵥ (M.hermitianPseudoInverse *ᵥ p) = p) :
      (∑ k, star (p k) * (M.hermitianPseudoInverse *ᵥ q) k) =
        star (M.hermitianPseudoInverse *ᵥ p) ⬝ᵥ (M *ᵥ (M.hermitianPseudoInverse *ᵥ q)) := by
    change star p ⬝ᵥ (M.hermitianPseudoInverse *ᵥ q) = _; nth_rw 1 [← hp]
    rw [Matrix.star_mulVec, hM.isHermitian.eq, ← Matrix.dotProduct_mulVec]
  have hre (z : m → ℂ) : star z ⬝ᵥ (M *ᵥ z) = ((star z ⬝ᵥ (M *ᵥ z)).re : ℂ) :=
    Complex.ext rfl (Complex.nonneg_iff.mp (hM.dotProduct_mulVec_nonneg z)).2.symm
  refine ⟨hx, hy, ?_⟩; ext r s
  have hentry : (Uᴴ * M.hermitianPseudoInverse * U) r s =
      ∑ k, star (U k r) * (M.hermitianPseudoInverse *ᵥ fun l ↦ U l s) k := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]; simp only [← Finset.mul_sum, Matrix.mulVec, dotProduct]
  rw [Matrix.sub_apply, hentry]; fin_cases r <;> fin_cases s <;>
    simp only [U, Matrix.of_apply, one_ne_zero, ↓reduceIte, mat2, Complex.ofReal_sub]
  · rw [hq hx, ← hre x]
  · exact congrArg (b - ·) (hq hx)
  · rw [hq hy]; change star b - star y ⬝ᵥ (M *ᵥ x) = _
    rw [(hM.isHermitian.star_dotProduct_mulVec_comm x y).symm, ← star_sub]
  · rw [hq hy, ← hre y]

/-- **Constantinescu off-diagonal decomposition** of `normalizedKernel K i j` (`i < j`). -/
theorem IsPositiveKernel.normalizedKernel_eq_add_schurParam {K : ℕ → ℕ → ℂ}
    (hK : IsPositiveKernel K) {i j : ℕ} (hij : i < j) :
    let B := normalizedKernel K; let M := kernelWindow B (i + 1) (j - 1)
    let u : Fin (j - 1 + 1 - (i + 1)) → ℂ := fun a ↦ B (i + 1 + a.1) i
    let v : Fin (j - 1 + 1 - (i + 1)) → ℂ := fun a ↦ B (i + 1 + a.1) j
    let x := M.hermitianPseudoInverse *ᵥ u; let y := M.hermitianPseudoInverse *ᵥ v
    M *ᵥ x = u ∧ M *ᵥ y = v ∧ (star x ⬝ᵥ (M *ᵥ x)).re ≤ 1 ∧ (star y ⬝ᵥ (M *ᵥ y)).re ≤ 1 ∧
      ‖schurParam K i j‖ ≤ 1 ∧ B i j = star x ⬝ᵥ (M *ᵥ y) +
        (Real.sqrt (1 - (star x ⬝ᵥ (M *ᵥ x)).re) : ℂ) * schurParam K i j *
          (Real.sqrt (1 - (star y ⬝ᵥ (M *ᵥ y)).re) : ℂ) := by
  intro B M u v x y; have hB : IsPositiveKernel B := hK.isPositiveKernel_normalizedKernel
  have hBle (n : ℕ) : (B n n).re ≤ 1 := by
    by_cases hn : (K n n).re = 0; · simp [B, hn]
    have h1 := normalizedKernel_diag_eq_one hK
      (lt_of_le_of_ne (hK.diag_re_nonneg n) (Ne.symm hn))
    change (normalizedKernel K n n).re ≤ 1
    rw [h1]; norm_num
  have hsub :=
    (Matrix.posSemidef_submatrix_equiv (pivotEquiv hij)).mpr (hB.posSemidef_kernelWindow i j)
  rw [submatrix_pivotEquiv_eq hB.symm hij (hB.diag_im_eq_zero i) (hB.diag_im_eq_zero j),
    Matrix.posSemidef_fromBlocks_iff_hermitianPseudoInverse₁₁] at hsub
  rcases hsub with ⟨hM, hrange, hschur⟩
  obtain ⟨hx, hy, hSeq⟩ := schurComplement_mat2_eq hM _ _ (B i i).re (B j j).re (B i j) hrange
  rw [hSeq, posSemidef_mat2_iff] at hschur; rcases hschur with ⟨_, hc, hnorm⟩
  let r₁ := Real.sqrt (1 - (star x ⬝ᵥ (M *ᵥ x)).re)
  let r₂ := Real.sqrt (1 - (star y ⬝ᵥ (M *ᵥ y)).re)
  have hle_prod : ‖B i j - star x ⬝ᵥ (M *ᵥ y)‖ ≤ r₁ * r₂ := (abs_le_of_sq_le_sq' (by
    rw [mul_pow, Real.sq_sqrt (by linarith [hBle i]), Real.sq_sqrt (by linarith [hBle j])]
    exact hnorm.trans (mul_le_mul (by linarith [hBle i]) (by linarith [hBle j]) hc
      (by linarith [hBle i]))) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).2
  have hγ : schurParam K i j = (B i j - star x ⬝ᵥ (M *ᵥ y)) / ((r₁ : ℂ) * (r₂ : ℂ)) :=
    (schurParam_def K i j).trans (ite_eq_left_iff.mpr fun h ↦ absurd hij h)
  refine ⟨hx, hy, by linarith [hBle i], by linarith [hBle j], ?_, ?_⟩
  · rw [hγ, norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
    by_cases hr0 : r₁ * r₂ = 0; · rw [hr0, div_zero]; exact zero_le_one
    exact (div_le_one (lt_of_le_of_ne (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (Ne.symm hr0))).mpr hle_prod
  · rw [hγ]; by_cases hr0 : r₁ * r₂ = 0
    · rw [sub_eq_zero.mp (norm_le_zero_iff.mp (hle_prod.trans_eq hr0)),
        sub_self, zero_div, mul_zero, zero_mul, add_zero]
    · rcases mul_ne_zero_iff.mp hr0 with ⟨h1, h2⟩
      field_simp [Complex.ofReal_ne_zero.mpr h1, Complex.ofReal_ne_zero.mpr h2]
      dsimp only [r₁, r₂]; ring

/-- Every Schur parameter of a positive kernel satisfies `‖schurParam K i j‖ ≤ 1`. -/
theorem IsPositiveKernel.norm_schurParam_le_one {K : ℕ → ℕ → ℂ} (hK : IsPositiveKernel K)
    (i j : ℕ) : ‖schurParam K i j‖ ≤ 1 :=
  if hij : i < j then (hK.normalizedKernel_eq_add_schurParam hij).2.2.2.2.1
  else by simp [schurParam_of_le K (not_lt.mp hij)]

private def leftBorderEquiv {i j : ℕ} (hij : i < j) :
    Fin (j - 1 + 1 - (i + 1)) ⊕ Fin 1 ≃ Fin (j - 1 + 1 - i) where
  toFun | Sum.inl a => ⟨a.1 + 1, by omega⟩ | Sum.inr _ => ⟨0, by omega⟩
  invFun c := if _ : c.1 = 0 then Sum.inr 0 else Sum.inl ⟨c.1 - 1, by have := c.2; omega⟩
  left_inv x := by rcases x with a | k <;> [rfl; (fin_cases k; rfl)]
  right_inv c := by dsimp; split_ifs with h1 <;> ext <;> [simp [h1]; (dsimp; omega)]

private def rightBorderEquiv {i j : ℕ} (hij : i < j) :
    Fin (j - 1 + 1 - (i + 1)) ⊕ Fin 1 ≃ Fin (j + 1 - (i + 1)) where
  toFun | Sum.inl a => ⟨a.1, by omega⟩ | Sum.inr _ => ⟨j - i - 1, by omega⟩
  invFun c := if _ : c.1 = j - i - 1 then Sum.inr 0 else Sum.inl ⟨c.1, by have := c.2; omega⟩
  left_inv x := by
    rcases x with a | k <;> [(dsimp; split_ifs <;> [omega; congr 1]); (fin_cases k; simp)]
  right_inv c := by dsimp; split_ifs with h1 <;> [exact Fin.ext (by simp [h1]); rfl]

private lemma submatrix_leftBorderEquiv_eq {B : ℕ → ℕ → ℂ} (hBsym : ∀ n m, B n m = star (B m n))
    {i j : ℕ} (hij : i < j) (hBi : B i i = 1) :
    (kernelWindow B i (j - 1)).submatrix (leftBorderEquiv hij) (leftBorderEquiv hij) =
      Matrix.fromBlocks (kernelWindow B (i + 1) (j - 1))
        (Matrix.of fun a _ ↦ B (i + 1 + a.1) i)
        (Matrix.of fun a _ ↦ B (i + 1 + a.1) i)ᴴ 1 := by
  ext r s; rcases r with a | r <;> rcases s with b | s
  · simp [leftBorderEquiv, kernelWindow_apply, Nat.add_assoc, Nat.add_comm 1]
  · fin_cases s; simp [leftBorderEquiv, kernelWindow_apply, Nat.add_assoc, Nat.add_comm 1]
  · fin_cases r; simp [leftBorderEquiv, kernelWindow_apply, hBsym (i + 1 + b.1) i,
      show i + (b.1 + 1) = i + 1 + b.1 by omega]
  · fin_cases r; fin_cases s; simp [leftBorderEquiv, kernelWindow_apply, hBi]

private lemma submatrix_rightBorderEquiv_eq {B : ℕ → ℕ → ℂ} (hBsym : ∀ n m, B n m = star (B m n))
    {i j : ℕ} (hij : i < j) (hBj : B j j = 1) :
    (kernelWindow B (i + 1) j).submatrix (rightBorderEquiv hij) (rightBorderEquiv hij) =
      Matrix.fromBlocks (kernelWindow B (i + 1) (j - 1))
        (Matrix.of fun a _ ↦ B (i + 1 + a.1) j)
        (Matrix.of fun a _ ↦ B (i + 1 + a.1) j)ᴴ 1 := by
  have hji : i + 1 + (j - i - 1) = j := by omega
  ext r s; rcases r with a | r <;> rcases s with b | s
  · simp [rightBorderEquiv, kernelWindow_apply]
  · fin_cases s; simp [rightBorderEquiv, kernelWindow_apply, hji]
  · fin_cases r; simp [rightBorderEquiv, kernelWindow_apply, hBsym (i + 1 + b.1) j, hji]
  · fin_cases r; fin_cases s; simp [rightBorderEquiv, kernelWindow_apply, hji, hBj]

private lemma det_fromBlocks_col_one_pos {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {W : Matrix n n ℂ} {M : Matrix m m ℂ} (hW : W.PosDef)
    (hM : M.PosDef) (e : m ⊕ Fin 1 ≃ n) (w : m → ℂ)
    (heq : W.submatrix e e =
      Matrix.fromBlocks M (Matrix.of fun a _ ↦ w a) (Matrix.of fun a _ ↦ w a)ᴴ 1) :
    let x := M.hermitianPseudoInverse *ᵥ w
    W.det = M.det * ((1 - (star x ⬝ᵥ (M *ᵥ x)).re : ℝ) : ℂ) ∧
      0 < 1 - (star x ⬝ᵥ (M *ᵥ x)).re := by
  intro x; have hMdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  let _ := Matrix.invertibleOfIsUnitDet M hMdet
  have hp : M.hermitianPseudoInverse = M⁻¹ := Matrix.hermitianPseudoInverse_of_posDef hM
  have hMx : M *ᵥ x = w := by
    rw [show x = M⁻¹ *ᵥ w from congrArg (· *ᵥ w) hp, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv M hMdet, Matrix.one_mulVec]
  let U : Matrix m (Fin 1) ℂ := Matrix.of fun a _ ↦ w a
  have h1 : (Uᴴ * M⁻¹ * U) 0 0 = star x ⬝ᵥ (M *ᵥ x) := by
    rw [show (Uᴴ * M⁻¹ * U) 0 0 = star w ⬝ᵥ x by
      simp only [U, x, hp, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, Matrix.mulVec, dotProduct, Pi.star_apply],
      ← hMx, Matrix.star_mulVec, hM.isHermitian.eq, ← Matrix.dotProduct_mulVec]
  have hd : W.det = M.det * ((1 - (star x ⬝ᵥ (M *ᵥ x)).re : ℝ) : ℂ) := by
    rw [← Matrix.det_submatrix_equiv_self e W, heq, Matrix.det_fromBlocks₁₁,
      Matrix.invOf_eq_nonsing_inv, Matrix.det_fin_one (1 - Uᴴ * M⁻¹ * U)]
    congr 1; rw [Matrix.sub_apply, Matrix.one_apply_eq, h1]; exact Complex.ext (by simp)
      (by simp [(Complex.nonneg_iff.mp (hM.posSemidef.dotProduct_mulVec_nonneg x)).2.symm])
  exact ⟨hd, by
    have hre := congrArg Complex.re hd
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hre
    nlinarith [(Complex.pos_iff.mp hW.det_pos).1, (Complex.pos_iff.mp hM.det_pos).1]⟩

/-- **One-step Schur-complement and Sylvester determinant identity** for normalized principal
windows `K_{[i, j]}` (`i < j`). -/
theorem posDef_and_det_kernelWindow_step {B : ℕ → ℕ → ℂ} (hBsym : ∀ n m, B n m = star (B m n))
    {i j : ℕ} (hij : i < j) (hBdiag : ∀ k, i ≤ k → k ≤ j → B k k = 1)
    (hleft : (kernelWindow B i (j - 1)).PosDef) (hright : (kernelWindow B (i + 1) j).PosDef) :
    let M := kernelWindow B (i + 1) (j - 1)
    let x := M.hermitianPseudoInverse *ᵥ fun a ↦ B (i + 1 + a.1) i
    let y := M.hermitianPseudoInverse *ᵥ fun a ↦ B (i + 1 + a.1) j
    0 < 1 - (star x ⬝ᵥ (M *ᵥ x)).re ∧ 0 < 1 - (star y ⬝ᵥ (M *ᵥ y)).re ∧
      ((kernelWindow B i j).PosDef ↔ ‖schurParam B i j‖ < 1) ∧
      (‖schurParam B i j‖ ≤ 1 → (kernelWindow B i j).det * M.det =
        (kernelWindow B i (j - 1)).det * (kernelWindow B (i + 1) j).det *
          ((schurDefect B i j : ℝ) ^ 2 : ℂ)) := by
  intro M x y
  have hM : M.PosDef := (show M = (kernelWindow B (i + 1) j).submatrix (fun a ↦ ⟨a.1, by omega⟩)
    (fun a ↦ ⟨a.1, by omega⟩) by ext; rfl) ▸ hright.submatrix
      fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)
  have hBi := hBdiag i le_rfl hij.le; have hBj := hBdiag j hij.le le_rfl
  obtain ⟨hd₁, hp₁⟩ : (kernelWindow B i (j - 1)).det =
      M.det * ((1 - (star x ⬝ᵥ (M *ᵥ x)).re : ℝ) : ℂ) ∧ 0 < 1 - (star x ⬝ᵥ (M *ᵥ x)).re :=
    det_fromBlocks_col_one_pos hleft hM (leftBorderEquiv hij) _
      (submatrix_leftBorderEquiv_eq hBsym hij hBi)
  obtain ⟨hd₂, hp₂⟩ : (kernelWindow B (i + 1) j).det =
      M.det * ((1 - (star y ⬝ᵥ (M *ᵥ y)).re : ℝ) : ℂ) ∧ 0 < 1 - (star y ⬝ᵥ (M *ᵥ y)).re :=
    det_fromBlocks_col_one_pos hright hM (rightBorderEquiv hij) _
      (submatrix_rightBorderEquiv_eq hBsym hij hBj)
  have hBn {p q} (hp : i ≤ p ∧ p ≤ j) (hq : i ≤ q ∧ q ≤ j) : normalizedKernel B p q = B p q := by
    simp [normalizedKernel_apply, hBdiag p hp.1 hp.2, hBdiag q hq.1 hq.2]
  have hγ : schurParam B i j = (B i j - star x ⬝ᵥ (M *ᵥ y)) /
      ((Real.sqrt (1 - (star x ⬝ᵥ (M *ᵥ x)).re) : ℂ) *
        (Real.sqrt (1 - (star y ⬝ᵥ (M *ᵥ y)).re) : ℂ)) := by
    rw [schurParam_def, ite_eq_left_iff.mpr fun h ↦ absurd hij h]
    have hMn : kernelWindow (normalizedKernel B) (i + 1) (j - 1) = M := by
      ext; exact hBn ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    simp only [hMn, hBn ⟨le_rfl, hij.le⟩ ⟨hij.le, le_rfl⟩,
      (funext fun a ↦ hBn ⟨by omega, by omega⟩ ⟨le_rfl, hij.le⟩ :
        (fun a : Fin (j - 1 + 1 - (i + 1)) ↦ normalizedKernel B (i + 1 + a.1) i) = _),
      (funext fun a ↦ hBn ⟨by omega, by omega⟩ ⟨hij.le, le_rfl⟩ :
        (fun a : Fin (j - 1 + 1 - (i + 1)) ↦ normalizedKernel B (i + 1 + a.1) j) = _)]; rfl
  have hnorm_sq : ‖B i j - star x ⬝ᵥ (M *ᵥ y)‖ ^ 2 =
      (1 - (star x ⬝ᵥ (M *ᵥ x)).re) * (1 - (star y ⬝ᵥ (M *ᵥ y)).re) * ‖schurParam B i j‖ ^ 2 := by
    rw [hγ, norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr hp₁), abs_of_pos (Real.sqrt_pos.mpr hp₂),
      div_pow, mul_pow, Real.sq_sqrt hp₁.le, Real.sq_sqrt hp₂.le]; field_simp [hp₁.ne', hp₂.ne']
  let U : Matrix (Fin (j - 1 + 1 - (i + 1))) (Fin 2) ℂ :=
    Matrix.of fun a s ↦ if s.1 = 0 then B (i + 1 + a.1) i else B (i + 1 + a.1) j
  have hsubW : (kernelWindow B i j).submatrix (pivotEquiv hij) (pivotEquiv hij) =
      Matrix.fromBlocks M U Uᴴ (mat2 1 1 (B i j)) := by
    simpa [hBi, hBj, M, U] using submatrix_pivotEquiv_eq hBsym hij (by simp [hBi]) (by simp [hBj])
  have hrange := Matrix.one_sub_mul_hermitianPseudoInverse_mul_of_posDef hM U
  obtain ⟨_, _, hSeq⟩ := schurComplement_mat2_eq hM.posSemidef _ _ 1 1 (B i j) hrange
  let _ := Matrix.invertibleOfIsUnitDet M ((Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit)
  have hdetW : (kernelWindow B i j).det = M.det * (mat2 (1 - (star x ⬝ᵥ (M *ᵥ x)).re)
      (1 - (star y ⬝ᵥ (M *ᵥ y)).re) (B i j - star x ⬝ᵥ (M *ᵥ y))).det := by
    rw [← Matrix.det_submatrix_equiv_self (pivotEquiv hij), hsubW, Matrix.det_fromBlocks₁₁,
      Matrix.invOf_eq_nonsing_inv, ← Matrix.hermitianPseudoInverse_of_posDef hM, hSeq]
  refine ⟨hp₁, hp₂, ?_, fun hle ↦ ?_⟩
  · rw [posDef_iff_posSemidef_and_det_ne_zero,
      ← Matrix.posSemidef_submatrix_equiv (pivotEquiv hij), hsubW,
      Matrix.posSemidef_fromBlocks_iff_hermitianPseudoInverse₁₁, hSeq, hdetW, mul_ne_zero_iff,
      and_iff_right hM.det_pos.ne', and_assoc, and_assoc, ← posDef_iff_posSemidef_and_det_ne_zero,
      and_iff_right hM.posSemidef, and_iff_right hrange, posDef_mat2_iff, and_iff_right hp₁,
      and_iff_right hp₂, hnorm_sq]
    exact ⟨fun h ↦ by
      have h' : (1 - (star x ⬝ᵥ M *ᵥ x).re) * (1 - (star y ⬝ᵥ M *ᵥ y).re) *
          ‖schurParam B i j‖ ^ 2 <
          (1 - (star x ⬝ᵥ M *ᵥ x).re) * (1 - (star y ⬝ᵥ M *ᵥ y).re) := h
      by_contra hge
      push Not at hge
      have hsq : 1 ≤ ‖schurParam B i j‖ ^ 2 := by nlinarith
      nlinarith [mul_pos hp₁ hp₂],
      fun h ↦ by
      change (1 - (star x ⬝ᵥ M *ᵥ x).re) * (1 - (star y ⬝ᵥ M *ᵥ y).re) *
          ‖schurParam B i j‖ ^ 2 <
          (1 - (star x ⬝ᵥ M *ᵥ x).re) * (1 - (star y ⬝ᵥ M *ᵥ y).re)
      nlinarith [mul_pos hp₁ hp₂, norm_nonneg (schurParam B i j),
        show ‖schurParam B i j‖ ^ 2 < 1 by nlinarith [norm_nonneg (schurParam B i j)]]⟩
  · rw [hdetW, det_mat2, hd₁, hd₂, hnorm_sq, ← Complex.ofReal_pow,
      schurDefect_sq_of_norm_le_one hle]; push_cast; ring

/-- Strict off-diagonal contractivity `‖schurParam K i j‖ < 1` for strictly positive kernels. -/
theorem IsStrictlyPositiveKernel.norm_schurParam_lt_one {K : ℕ → ℕ → ℂ}
    (hK : IsStrictlyPositiveKernel K) {i j : ℕ} (hij : i < j) : ‖schurParam K i j‖ < 1 := by
  have hB := hK.isStrictlyPositiveKernel_normalizedKernel
  rw [← schurParam_normalizedKernel hK.isPositiveKernel]
  exact ((posDef_and_det_kernelWindow_step hB.isPositiveKernel.symm hij
    (fun k _ _ ↦ hK.isNormalizedKernel_normalizedKernel k) (hB.posDef_kernelWindow i (j - 1))
    (hB.posDef_kernelWindow (i + 1) j)).2.2.1).mp (hB.posDef_kernelWindow i j)

/-- Strict positivity `0 < schurDefect K i j` of all Schur defects for strictly positive
kernels. -/
theorem IsStrictlyPositiveKernel.schurDefect_pos {K : ℕ → ℕ → ℂ}
    (hK : IsStrictlyPositiveKernel K) (i j : ℕ) : 0 < schurDefect K i j := by
  rw [schurDefect_def]; by_cases hij : i < j
  · exact Real.sqrt_pos.mpr
      (by nlinarith [hK.norm_schurParam_lt_one hij, norm_nonneg (schurParam K i j)])
  · simp [schurParam_of_le K (not_lt.mp hij)]

/-- Reconstructs a normalized Hermitian kernel `B : ℕ → ℕ → ℂ` from Schur parameters `γ`. -/
noncomputable def reconstructNormalizedKernel (γ : ℕ → ℕ → ℂ) (p q : ℕ) : ℂ :=
  if p ≤ q then
    if p = q then 1 else
      let M : Matrix (Fin (q - 1 + 1 - (p + 1))) (Fin (q - 1 + 1 - (p + 1))) ℂ :=
        Matrix.of fun a b ↦ reconstructNormalizedKernel γ (p + 1 + a.1) (p + 1 + b.1)
      let x := M.hermitianPseudoInverse *ᵥ fun a ↦ reconstructNormalizedKernel γ (p + 1 + a.1) p
      let y := M.hermitianPseudoInverse *ᵥ fun a ↦ reconstructNormalizedKernel γ (p + 1 + a.1) q
      star x ⬝ᵥ (M *ᵥ y) + (Real.sqrt (1 - (star x ⬝ᵥ (M *ᵥ x)).re) : ℂ) * γ p q *
        (Real.sqrt (1 - (star y ⬝ᵥ (M *ᵥ y)).re) : ℂ)
  else star (reconstructNormalizedKernel γ q p)
termination_by if p ≤ q then 2 * (q - p) else 2 * (p - q) + 1
decreasing_by all_goals (simp_wf; split_ifs <;> omega)

/-- Diagonal entries of `reconstructNormalizedKernel γ` equal `1`. -/
@[simp, grind =] theorem reconstructNormalizedKernel_diag (γ : ℕ → ℕ → ℂ) (n : ℕ) :
    reconstructNormalizedKernel γ n n = 1 := by rw [reconstructNormalizedKernel]; simp

/-- Hermitian symmetry of `reconstructNormalizedKernel γ`. -/
theorem reconstructNormalizedKernel_symm (γ : ℕ → ℕ → ℂ) (p q : ℕ) :
    reconstructNormalizedKernel γ p q = star (reconstructNormalizedKernel γ q p) := by
  by_cases hpq : p = q; · subst hpq; simp
  · by_cases hle : p ≤ q
    · conv_rhs => rw [reconstructNormalizedKernel]; simp [show ¬ q ≤ p by omega]
    · rw [reconstructNormalizedKernel]; simp [hle]

/-- Upper-triangular recursive formula for `reconstructNormalizedKernel γ i j` (`i < j`). -/
theorem reconstructNormalizedKernel_of_lt (γ : ℕ → ℕ → ℂ) {i j : ℕ} (hij : i < j) :
    let B := reconstructNormalizedKernel γ; let M := kernelWindow B (i + 1) (j - 1)
    let x := M.hermitianPseudoInverse *ᵥ fun a ↦ B (i + 1 + a.1) i
    let y := M.hermitianPseudoInverse *ᵥ fun a ↦ B (i + 1 + a.1) j
    B i j = star x ⬝ᵥ (M *ᵥ y) + (Real.sqrt (1 - (star x ⬝ᵥ (M *ᵥ x)).re) : ℂ) * γ i j *
      (Real.sqrt (1 - (star y ⬝ᵥ (M *ᵥ y)).re) : ℂ) := by
  dsimp only; (conv_lhs => rw [reconstructNormalizedKernel])
  simp only [hij.le, hij.ne, ↓reduceIte]; rfl

/-- Reconstructs a positive kernel with prescribed positive diagonal `s` and Schur
parameters `γ`. -/
noncomputable def reconstructKernel (s : ℕ → ℝ) (γ : ℕ → ℕ → ℂ) (p q : ℕ) : ℂ :=
  (Real.sqrt (s p) : ℂ) * reconstructNormalizedKernel γ p q * (Real.sqrt (s q) : ℂ)

/-- Definitional expansion of `PositiveKernel.reconstructKernel`. -/
theorem reconstructKernel_def (s : ℕ → ℝ) (γ : ℕ → ℕ → ℂ) (p q : ℕ) : reconstructKernel s γ p q =
    (Real.sqrt (s p) : ℂ) * reconstructNormalizedKernel γ p q * (Real.sqrt (s q) : ℂ) := by rfl

private lemma posDef_kernelWindow_one {B : ℕ → ℕ → ℂ} {i : ℕ} (hBii : B i i = 1) :
    (kernelWindow B i i).PosDef :=
  (show kernelWindow B i i = 1 by
    ext a b; obtain rfl : a = b := Fin.ext (by omega)
    simp [kernelWindow_apply, show a.1 = 0 by omega, hBii, Matrix.one_apply_eq]) ▸
    Matrix.PosDef.one

/-- `reconstructNormalizedKernel γ` is strictly positive with exact Schur parameters `γ` whenever
`‖γ i j‖ < 1` above the diagonal and `γ i j = 0` for `j ≤ i`. -/
theorem isStrictlyPositiveKernel_reconstructNormalizedKernel {γ : ℕ → ℕ → ℂ}
    (hγ0 : ∀ i j, j ≤ i → γ i j = 0) (hγlt : ∀ i j, i < j → ‖γ i j‖ < 1) :
    IsStrictlyPositiveKernel (reconstructNormalizedKernel γ) ∧
      ∀ i j, schurParam (reconstructNormalizedKernel γ) i j = γ i j := by
  let B := reconstructNormalizedKernel γ; have hBn : IsNormalizedKernel B :=
    reconstructNormalizedKernel_diag γ
  have hstep : ∀ s i j, j - i = s → i ≤ j →
      (kernelWindow B i j).PosDef ∧ (i < j → schurParam B i j = γ i j) := by
    intro s; induction s with
    | zero => intro i j _ _; obtain rfl : i = j := by omega
              exact ⟨posDef_kernelWindow_one (hBn i), fun h ↦ absurd h (lt_irrefl i)⟩
    | succ s ih =>
      intro i j _ _; have hij : i < j := by omega
      obtain ⟨hp₁, hp₂, hiff, _⟩ := posDef_and_det_kernelWindow_step
        (reconstructNormalizedKernel_symm γ) hij (fun k _ _ ↦ hBn k)
        (ih i (j - 1) (by omega) (by omega)).1 (ih (i + 1) j (by omega) (by omega)).1
      have hγeq : schurParam B i j = γ i j := by
        rw [schurParam_def, ite_eq_left_iff.mpr fun h ↦ absurd hij h,
          normalizedKernel_eq_self_of_isNormalizedKernel hBn]
        dsimp only [B]; rw [reconstructNormalizedKernel_of_lt γ hij, add_sub_cancel_left]
        field_simp [Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp₁).ne',
          Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp₂).ne']
      exact ⟨hiff.mpr (hγeq ▸ hγlt i j hij), fun _ ↦ hγeq⟩
  exact ⟨fun n ↦ (hstep n 0 n (by omega) (by omega)).1, fun i j ↦
    if hij : i < j then (hstep (j - i) i j rfl hij.le).2 hij
    else by rw [schurParam_of_le _ (not_lt.mp hij), hγ0 i j (not_lt.mp hij)]⟩

/-- **Constantinescu's Bijection (normalized case)**. -/
theorem existsUnique_isNormalizedPositiveKernel_of_schurParam {γ : ℕ → ℕ → ℂ}
    (hγ0 : ∀ i j, j ≤ i → γ i j = 0) (hγlt : ∀ i j, i < j → ‖γ i j‖ < 1) :
    ∃! B : ℕ → ℕ → ℂ, IsPositiveKernel B ∧ IsNormalizedKernel B ∧
      ∀ i j, schurParam B i j = γ i j := by
  let B := reconstructNormalizedKernel γ
  obtain ⟨hBs, hBγ⟩ := isStrictlyPositiveKernel_reconstructNormalizedKernel hγ0 hγlt
  refine ⟨B, ⟨hBs.isPositiveKernel, reconstructNormalizedKernel_diag γ, hBγ⟩,
    fun B' ⟨hB'pos, hB'norm, hB'γ⟩ ↦ ?_⟩
  have hspan (s p q : ℕ) (hs : q - p = s) (hpq : p ≤ q) : B' p q = B p q := by
    induction s using Nat.strong_induction_on generalizing p q with
    | ind s ih =>
      by_cases heq : p = q
      · subst heq; dsimp only [B]; rw [hB'norm p, reconstructNormalizedKernel_diag]
      have hlt : p < q := lt_of_le_of_ne hpq heq
      have hB'eq := (hB'pos.normalizedKernel_eq_add_schurParam hlt).2.2.2.2.2
      rw [normalizedKernel_eq_self_of_isNormalizedKernel hB'norm] at hB'eq
      have hsym {a b} (hba : b ≤ a) (hlt' : a - b < s) : B' a b = B a b :=
        (hB'pos.symm a b).trans ((congrArg star (ih _ hlt' b a rfl hba)).trans
          (reconstructNormalizedKernel_symm γ a b).symm)
      have hMeq : kernelWindow B' (p + 1) (q - 1) = kernelWindow B (p + 1) (q - 1) := by
        ext a b; exact if hab : a.1 ≤ b.1 then ih _ (by omega) _ _ rfl (by omega)
          else hsym (by omega) (by omega)
      dsimp only [B]
      rw [hB'eq, hB'γ p q, hMeq, (funext fun a ↦ hsym (by omega) (by omega) :
          (fun a : Fin (q - 1 + 1 - (p + 1)) ↦ B' (p + 1 + a.1) p) = _),
        (funext fun a ↦ ih _ (by omega) _ _ rfl (by omega) :
          (fun a : Fin (q - 1 + 1 - (p + 1)) ↦ B' (p + 1 + a.1) q) = _),
        ← reconstructNormalizedKernel_of_lt γ hlt]
  ext p q; exact if hpq : p ≤ q then hspan (q - p) p q rfl hpq
    else by
      rw [hB'pos.symm, hspan (p - q) q p rfl (by omega)]
      exact (reconstructNormalizedKernel_symm γ p q).symm

/-- `reconstructKernel s γ` is strictly positive with prescribed diagonal `s` and Schur parameters
`γ`. -/
theorem isStrictlyPositiveKernel_reconstructKernel {s : ℕ → ℝ} (hs : ∀ n, 0 < s n)
    {γ : ℕ → ℕ → ℂ} (hγ0 : ∀ i j, j ≤ i → γ i j = 0) (hγlt : ∀ i j, i < j → ‖γ i j‖ < 1) :
    IsStrictlyPositiveKernel (reconstructKernel s γ) ∧
      (∀ n, reconstructKernel s γ n n = (s n : ℂ)) ∧
      ∀ i j, schurParam (reconstructKernel s γ) i j = γ i j := by
  let B := reconstructNormalizedKernel γ; let K := reconstructKernel s γ
  obtain ⟨hBs, hBγ⟩ := isStrictlyPositiveKernel_reconstructNormalizedKernel hγ0 hγlt
  have hKd (n : ℕ) : K n n = (s n : ℂ) := by
    simp [K, reconstructKernel_def, ← Complex.ofReal_mul, Real.mul_self_sqrt (hs n).le]
  have hKs : IsStrictlyPositiveKernel K := fun n ↦
    (show kernelWindow K 0 n = (Matrix.diagonal fun a : Fin (n + 1) ↦ (Real.sqrt (s a.1) : ℂ))ᴴ *
        kernelWindow B 0 n * Matrix.diagonal fun a : Fin (n + 1) ↦ (Real.sqrt (s a.1) : ℂ) by
      ext a b
      simp [K, B, reconstructKernel_def, kernelWindow_apply, Matrix.diagonal_conjTranspose,
        Matrix.mul_diagonal, Matrix.diagonal_mul, mul_assoc, mul_comm]) ▸
      Matrix.PosDef.posDef_conjTranspose_diagonal_mul_self (hBs n)
        fun a ↦ Real.sqrt_pos.mpr (hs a.1)
  have hnormK : normalizedKernel K = B := by
    ext p q
    simp only [normalizedKernel_apply, hKd, Complex.ofReal_re, K, B, reconstructKernel_def]
    field_simp [Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hs p)).ne',
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hs q)).ne']
  exact ⟨hKs, hKd, fun i j ↦ by
    rw [← schurParam_normalizedKernel hKs.isPositiveKernel, hnormK, hBγ]⟩

/-- **Constantinescu's Bijection**: strictly positive diagonal `s` and strictly contractive Schur
parameters `γ` uniquely parameterize positive kernels via `reconstructKernel s γ`. -/
theorem existsUnique_isPositiveKernel_of_schurParam {s : ℕ → ℝ} (hs : ∀ n, 0 < s n)
    {γ : ℕ → ℕ → ℂ} (hγ0 : ∀ i j, j ≤ i → γ i j = 0) (hγlt : ∀ i j, i < j → ‖γ i j‖ < 1) :
    ∃! K : ℕ → ℕ → ℂ, IsPositiveKernel K ∧ (∀ n, K n n = (s n : ℂ)) ∧
      ∀ i j, schurParam K i j = γ i j := by
  obtain ⟨hKs, hKd, hKγ⟩ := isStrictlyPositiveKernel_reconstructKernel hs hγ0 hγlt
  refine ⟨reconstructKernel s γ, ⟨hKs.isPositiveKernel, hKd, hKγ⟩,
    fun K' ⟨hK'p, hK'd, hK'γ⟩ ↦ ?_⟩
  obtain ⟨hBs, hBγ⟩ := isStrictlyPositiveKernel_reconstructNormalizedKernel hγ0 hγlt
  have hB'eq : normalizedKernel K' = reconstructNormalizedKernel γ :=
    (existsUnique_isNormalizedPositiveKernel_of_schurParam hγ0 hγlt).unique
      ⟨hK'p.isPositiveKernel_normalizedKernel,
        hK'p.isNormalizedKernel_normalizedKernel fun n ↦ by simpa [hK'd n] using hs n,
        fun i j ↦ by rw [schurParam_normalizedKernel hK'p, hK'γ]⟩
      ⟨hBs.isPositiveKernel, reconstructNormalizedKernel_diag γ, hBγ⟩
  ext p q; have hpq := congrFun (congrFun hB'eq p) q
  simp only [normalizedKernel_apply, hK'd, Complex.ofReal_re] at hpq
  rw [reconstructKernel_def, ← hpq]
  field_simp [Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hs p)).ne',
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hs q)).ne']

end PositiveKernel

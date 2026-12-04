module

public import PaperLib.Analysis.PositiveDefinite.ConstantinescuSchur
public import PaperLib.Analysis.Matrix.CholeskyGramSchmidt

import Mathlib.Data.Matrix.Block

/-!
# Constantinescu Determinant Formula, Cholesky Column Szegő Recurrences, and Toeplitz Symmetry

For scalar positive and strictly positive kernels `K : ℕ → ℕ → ℂ`, this module builds on the Schur
parametrization of `PaperLib.Analysis.PositiveDefinite.ConstantinescuSchur` and the Cholesky
inverse calculus of `PaperLib.Analysis.Matrix.CholeskyGramSchmidt` to establish:

1. **Constantinescu's determinant formula and Szegő ratio**:
   `PositiveKernel.IsPositiveKernel.det_kernelWindow_zero_eq_prod`, its real-part specialization
   `PositiveKernel.IsPositiveKernel.re_det_kernelWindow_zero_eq_prod`, and the one-step Szegő ratio
   `PositiveKernel.IsStrictlyPositiveKernel.re_det_kernelWindow_zero_div_pred`.
2. **Constantinescu–Johnson Cholesky column Szegő recurrences**: the forward and dual normalized
   orthogonal columns `PositiveKernel.choleskyColP` and `PositiveKernel.choleskyColSharp` on
   principal windows `[i, j]`, together with their two-term Szegő recurrences
   `PositiveKernel.choleskyColP_eq_of_lt` and `PositiveKernel.choleskyColSharp_eq_of_lt`.
3. **Toeplitz shift invariance and persymmetry**: shift invariance of Schur parameters
   (`PositiveKernel.schurParam_succ_succ_of_shift_invariant`,
   `PositiveKernel.schurParam_eq_zero_sub_of_shift_invariant`) and star-reversal persymmetry
   `PositiveKernel.choleskyColSharp_eq_star_rev_choleskyColP_of_shift_invariant`.
4. **First-order Poisson/Toeplitz witness**: explicit non-vacuity check
   `PositiveKernel.isStrictlyPositiveKernel_firstOrderPoisson`.
-/

public section

open scoped ComplexOrder Matrix

namespace PositiveKernel

/-! ### Constantinescu's Determinant Formula and Szegő Ratio -/

private lemma posDef_iff_posSemidef_and_det_ne_zero {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} : A.PosDef ↔ A.PosSemidef ∧ A.det ≠ 0 :=
  ⟨fun hA ↦ ⟨hA.posSemidef, hA.det_pos.ne'⟩, fun ⟨hA, hdet⟩ ↦
    Matrix.posDef_iff_posSemidef_and_mulVec_injective.mpr ⟨hA, Matrix.mulVec_injective_of_isUnit
      ((Matrix.isUnit_iff_isUnit_det A).mpr (IsUnit.mk0 _ hdet))⟩⟩

private lemma posDef_kernelWindow_one {B : ℕ → ℕ → ℂ} {i : ℕ} (hBii : B i i = 1) :
    (kernelWindow B i i).PosDef :=
  (show kernelWindow B i i = 1 by
    ext a b; have ha : a.1 = 0 := by omega
    obtain rfl : a = b := Fin.ext (by omega)
    simp [kernelWindow_apply, ha, hBii, Matrix.one_apply_eq]) ▸ Matrix.PosDef.one

private lemma posDef_kernelWindow_of_schur_lt_one {B : ℕ → ℕ → ℂ} {n : ℕ}
    (hBdiag : ∀ k ≤ n, B k k = 1)
    (hstep : ∀ i j, i < j → j ≤ n → ((kernelWindow B i (j - 1)).PosDef →
      (kernelWindow B (i + 1) j).PosDef → (kernelWindow B i j).PosDef)) :
    ∀ s i j, j - i = s → i ≤ j → j ≤ n → (kernelWindow B i j).PosDef := by
  intro s; induction s with
  | zero => intro i j _ _ hjn; obtain rfl : i = j := by omega
            exact posDef_kernelWindow_one (hBdiag i hjn)
  | succ s ih => intro i j _ _ hjn; have hij : i < j := by omega
                 exact hstep i j hij hjn (ih i (j - 1) (by omega) (by omega) (by omega))
                   (ih (i + 1) j (by omega) (by omega) hjn)

private lemma prod_Ioo_range_succ {R : Type*} [CommMonoid R] (f : ℕ → ℕ → R) (m : ℕ) :
    (∏ i ∈ Finset.range (m + 2), ∏ j ∈ Finset.Ioo i (m + 2), f i j) =
      (∏ i ∈ Finset.range (m + 1), ∏ j ∈ Finset.Ioo i (m + 1), f i j) *
        ∏ i ∈ Finset.range (m + 1), f i (m + 1) := by
  rw [Finset.prod_range_succ, (show Finset.Ioo (m + 1) (m + 2) = ∅ by ext; simp; omega),
    Finset.prod_empty, mul_one, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hi' : i < m + 1 := Finset.mem_range.mp hi
  rw [(show Finset.Ioo i (m + 2) = insert (m + 1) (Finset.Ioo i (m + 1)) by ext; simp; omega),
    Finset.prod_insert (by simp), mul_comm]

private lemma det_kernelWindow_self (K : ℕ → ℕ → ℂ) (m : ℕ) : (kernelWindow K m m).det = K m m := by
  let e : Fin 1 ≃ Fin (m + 1 - m) :=
    { toFun := fun _ ↦ ⟨0, by omega⟩, invFun := fun _ ↦ 0
      left_inv := fun a ↦ by fin_cases a; rfl
      right_inv := fun a ↦ Fin.ext (by have := a.2; dsimp; omega) }
  rw [← Matrix.det_submatrix_equiv_self e, Matrix.det_fin_one]; simp [e, kernelWindow_apply]

private lemma det_kernelWindow_zero_of_normalized_posDef {B : ℕ → ℕ → ℂ} (hB : IsPositiveKernel B)
    {n : ℕ} (hBdiag : ∀ k ≤ n, B k k = 1) (hBpd : (kernelWindow B 0 n).PosDef) :
    (kernelWindow B 0 n).det = ∏ i ∈ Finset.range (n + 1),
      ∏ j ∈ Finset.Ioo i (n + 1), ((schurDefect B i j : ℝ) ^ 2 : ℂ) := by
  have hwin (i j : ℕ) (_ : i ≤ j) (hjn : j ≤ n) : (kernelWindow B i j).PosDef :=
    kernelWindow_submatrix_zero B i j n (by omega) ▸ hBpd.submatrix
      fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)
  have hcol (m : ℕ) (_ : 1 ≤ m) (hmn : m ≤ n) (t : ℕ) : ∀ i, m - 1 - i = t → i < m →
      (kernelWindow B i m).det = (kernelWindow B i (m - 1)).det *
        ∏ k ∈ Finset.Ico i m, ((schurDefect B k m : ℝ) ^ 2 : ℂ) := by
    induction t with
    | zero =>
      intro i _ him; obtain rfl : m = i + 1 := by omega
      have hstep := (posDef_and_det_kernelWindow_step hB.symm (Nat.lt_succ_self i)
        (fun k _ _ ↦ hBdiag k (by omega)) (hwin i i le_rfl (by omega))
        (hwin (i + 1) (i + 1) le_rfl hmn)).2.2.2 (hB.norm_schurParam_le_one i (i + 1))
      have _ : IsEmpty (Fin ((i + 1 - 1) + 1 - (i + 1))) :=
        (by omega : (i + 1 - 1) + 1 - (i + 1) = 0) ▸ Fin.isEmpty
      rw [Matrix.det_isEmpty (A := kernelWindow B (i + 1) (i + 1 - 1)), det_kernelWindow_self,
        hBdiag (i + 1) hmn, mul_one, mul_one] at hstep; simpa [Nat.add_sub_cancel] using hstep
    | succ t ih =>
      intro i _ him; have hi1 : i + 1 < m := by omega
      have hstep := (posDef_and_det_kernelWindow_step hB.symm him
        (fun k _ _ ↦ hBdiag k (by omega)) (hwin i (m - 1) (by omega) (by omega))
        (hwin (i + 1) m hi1.le hmn)).2.2.2 (hB.norm_schurParam_le_one i m)
      rw [(show Finset.Ico i m = insert i (Finset.Ico (i + 1) m) by ext; simp; omega),
        Finset.prod_insert (by simp)]
      apply mul_right_cancel₀ (hwin (i + 1) (m - 1) (by omega) (by omega)).det_pos.ne'
      rw [hstep, ih (i + 1) (by omega) hi1]; ring
  have htel (m : ℕ) (hmn : m ≤ n) : (kernelWindow B 0 m).det = ∏ i ∈ Finset.range (m + 1),
      ∏ j ∈ Finset.Ioo i (m + 1), ((schurDefect B i j : ℝ) ^ 2 : ℂ) := by
    induction m with
    | zero => rw [det_kernelWindow_self, hBdiag 0 (Nat.zero_le _)]
              simp [show Finset.Ioo 0 1 = ∅ by ext; simp; omega]
    | succ m ih => rw [prod_Ioo_range_succ, ← ih (by omega), hcol (m + 1) (by omega) hmn m 0
        (by omega) (by omega), Nat.add_sub_cancel, ← Finset.range_eq_Ico]
  exact htel n le_rfl

/-- **Constantinescu's Determinant Formula**:
`det K_{[0, n]} = (∏ K(k, k)) * ∏_{i < j} d_{i, j}²`. -/
theorem IsPositiveKernel.det_kernelWindow_zero_eq_prod {K : ℕ → ℕ → ℂ}
    (hK : IsPositiveKernel K) (n : ℕ) :
    (kernelWindow K 0 n).det = (∏ k ∈ Finset.range (n + 1), K k k) *
      ∏ i ∈ Finset.range (n + 1), ∏ j ∈ Finset.Ioo i (n + 1),
        ((schurDefect K i j : ℝ) ^ 2 : ℂ) := by
  let B := normalizedKernel K; have hB : IsPositiveKernel B := hK.isPositiveKernel_normalizedKernel
  have hdef (i j : ℕ) : schurDefect B i j = schurDefect K i j := by
    simp [B, schurDefect_def, schurParam_normalizedKernel hK]
  by_cases hpd : (kernelWindow K 0 n).PosDef
  · have hdiag (k : ℕ) (_ : 0 ≤ k) (hk : k ≤ n) : 0 < (K k k).re :=
      (Complex.pos_iff.mp (by simpa [kernelWindow_apply] using hpd.diag_pos (i := ⟨k, by omega⟩))).1
    have hBpd : (kernelWindow B 0 n).PosDef := kernelWindow_normalizedKernel_eq 0 n ▸
      Matrix.PosDef.posDef_conjTranspose_diagonal_mul_self hpd fun a ↦
        inv_pos.mpr (Real.sqrt_pos.mpr (hdiag (0 + a.1) (Nat.zero_le _) (by omega)))
    rw [kernelWindow_eq_diagonal_mul_normalizedKernel_on hdiag, Matrix.det_mul, Matrix.det_mul,
      Matrix.diagonal_conjTranspose, Matrix.det_diagonal, Matrix.det_diagonal]
    dsimp only [Pi.star_apply]
    change (∏ a : Fin (n + 1), star (Real.sqrt (K (0 + a.1) (0 + a.1)).re : ℂ)) *
        (kernelWindow B 0 n).det *
        (∏ a : Fin (n + 1), (Real.sqrt (K (0 + a.1) (0 + a.1)).re : ℂ)) = _
    rw [mul_right_comm, ← Finset.prod_mul_distrib]
    have hterm (a : Fin (n + 1)) : star (Real.sqrt (K (0 + a.1) (0 + a.1)).re : ℂ) *
        (Real.sqrt (K (0 + a.1) (0 + a.1)).re : ℂ) = K a.1 a.1 := by
      simp only [zero_add, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (hK.diag_re_nonneg a.1)]; exact (hK.diag_eq_re a.1).symm
    simp_rw [hterm, Fin.prod_univ_eq_prod_range (fun k ↦ K k k) (n + 1),
      det_kernelWindow_zero_of_normalized_posDef hB (fun k hkn ↦ normalizedKernel_diag_eq_one hK
        (hdiag k (Nat.zero_le _) hkn)) hBpd, hdef]
  · rw [show (kernelWindow K 0 n).det = 0 by
      by_contra hne
      exact hpd (posDef_iff_posSemidef_and_det_ne_zero.mpr ⟨hK.posSemidef_kernelWindow 0 n, hne⟩)]
    symm; by_contra hne; rcases mul_ne_zero_iff.mp hne with ⟨hK_ne, hD_ne⟩
    have hdiag (k : ℕ) (_ : 0 ≤ k) (hk : k ≤ n) : 0 < (K k k).re := by
      have hne0 := Finset.prod_ne_zero_iff.mp hK_ne k (Finset.mem_range.mpr (by omega))
      rw [hK.diag_eq_re k, ne_eq, Complex.ofReal_eq_zero] at hne0
      exact lt_of_le_of_ne (hK.diag_re_nonneg k) (Ne.symm hne0)
    have hBdiag (k : ℕ) (hkn : k ≤ n) : B k k = 1 :=
      normalizedKernel_diag_eq_one hK (hdiag k (Nat.zero_le _) hkn)
    have hlt (i j : ℕ) (hij : i < j) (hjn : j ≤ n) : ‖schurParam B i j‖ < 1 := by
      have hj := Finset.prod_ne_zero_iff.mp
        (Finset.prod_ne_zero_iff.mp hD_ne i (Finset.mem_range.mpr (by omega)))
        j (Finset.mem_Ioo.mpr ⟨hij, by omega⟩)
      rw [← hdef i j, ← Complex.ofReal_pow, ne_eq, Complex.ofReal_eq_zero, sq_eq_zero_iff,
        schurDefect_def, Real.sqrt_eq_zero (by
          have := hB.norm_schurParam_le_one i j; nlinarith [norm_nonneg (schurParam B i j)])] at hj
      exact lt_of_le_of_ne (hB.norm_schurParam_le_one i j) fun heq ↦ hj (by rw [heq]; ring)
    have hspan := posDef_kernelWindow_of_schur_lt_one hBdiag fun i j hij hjn h1 h2 ↦
      ((posDef_and_det_kernelWindow_step hB.symm hij (fun k _ _ ↦ hBdiag k (by omega))
        h1 h2).2.2.1).mpr (hlt i j hij hjn)
    exact hpd (kernelWindow_eq_diagonal_mul_normalizedKernel_on hdiag ▸
      Matrix.PosDef.posDef_conjTranspose_diagonal_mul_self
        (hspan n 0 n (by omega) (by omega) le_rfl)
        fun a ↦ Real.sqrt_pos.mpr (hdiag (0 + a.1) (Nat.zero_le _) (by omega)))

/-- Real-part specialization of Constantinescu's determinant product formula. -/
theorem IsPositiveKernel.re_det_kernelWindow_zero_eq_prod {K : ℕ → ℕ → ℂ}
    (hK : IsPositiveKernel K) (n : ℕ) :
    (kernelWindow K 0 n).det.re = (∏ k ∈ Finset.range (n + 1), (K k k).re) *
      ∏ i ∈ Finset.range (n + 1), ∏ j ∈ Finset.Ioo i (n + 1), schurDefect K i j ^ 2 := by
  have h := congrArg Complex.re (hK.det_kernelWindow_zero_eq_prod n)
  have hKprod : (∏ k ∈ Finset.range (n + 1), K k k) =
      (((∏ k ∈ Finset.range (n + 1), (K k k).re) : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]; exact Finset.prod_congr rfl fun k _ ↦ hK.diag_eq_re k
  have hDprod : (∏ i ∈ Finset.range (n + 1), ∏ j ∈ Finset.Ioo i (n + 1),
        ((schurDefect K i j : ℝ) ^ 2 : ℂ)) =
      (((∏ i ∈ Finset.range (n + 1),
        ∏ j ∈ Finset.Ioo i (n + 1), schurDefect K i j ^ 2) : ℝ) : ℂ) := by
    simp only [← Complex.ofReal_pow, Complex.ofReal_prod]
  rw [h, hKprod, hDprod, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- **Szegő determinant ratio** for strictly positive kernels (`1 ≤ n`). -/
theorem IsStrictlyPositiveKernel.re_det_kernelWindow_zero_div_pred {K : ℕ → ℕ → ℂ}
    (hK : IsStrictlyPositiveKernel K) {n : ℕ} (hn : 1 ≤ n) :
    (kernelWindow K 0 n).det.re / (kernelWindow K 0 (n - 1)).det.re =
      (K n n).re * ∏ i ∈ Finset.range n, (1 - ‖schurParam K i n‖ ^ 2) := by
  rcases n with _ | m; · omega
  have hpos : 0 < (kernelWindow K 0 m).det.re :=
    (Complex.pos_iff.mp (hK.posDef_kernelWindow 0 m).det_pos).1
  rw [Nat.add_sub_cancel, hK.isPositiveKernel.re_det_kernelWindow_zero_eq_prod (m + 1),
    Finset.prod_range_succ, prod_Ioo_range_succ]
  have hnum : ((∏ k ∈ Finset.range (m + 1), (K k k).re) * (K (m + 1) (m + 1)).re) *
      ((∏ i ∈ Finset.range (m + 1), ∏ j ∈ Finset.Ioo i (m + 1), schurDefect K i j ^ 2) *
        ∏ i ∈ Finset.range (m + 1), schurDefect K i (m + 1) ^ 2) =
      (kernelWindow K 0 m).det.re *
        ((K (m + 1) (m + 1)).re * ∏ i ∈ Finset.range (m + 1), schurDefect K i (m + 1) ^ 2) := by
    rw [hK.isPositiveKernel.re_det_kernelWindow_zero_eq_prod m]; ring
  rw [hnum, mul_div_cancel_left₀ _ hpos.ne']; congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact schurDefect_sq_of_norm_le_one (hK.isPositiveKernel.norm_schurParam_le_one i (m + 1))

/-! ### Constantinescu–Johnson Cholesky Column Szegő Recurrences and Toeplitz Shift Invariance -/

/-- Last column of `(hK.posDef_kernelWindow i j).choleskyUpper⁻¹` on `[i, j]`. -/
noncomputable def choleskyColP {K : ℕ → ℕ → ℂ} (hK : IsStrictlyPositiveKernel K)
    (i j : ℕ) (k : Fin (j + 1 - i)) : ℂ :=
  (hK.posDef_kernelWindow i j).choleskyUpper⁻¹ k ⟨j - i, by have := k.2; omega⟩

/-- Definitional expansion of `PositiveKernel.choleskyColP`. -/
theorem choleskyColP_def {K : ℕ → ℕ → ℂ} (hK : IsStrictlyPositiveKernel K) (i j : ℕ) :
    choleskyColP hK i j = fun k ↦ (hK.posDef_kernelWindow i j).choleskyUpper⁻¹ k
      ⟨j - i, by have := k.2; omega⟩ := by rfl

/-- Entrywise evaluation of `PositiveKernel.choleskyColP`. -/
@[simp, grind =]
theorem choleskyColP_apply {K : ℕ → ℕ → ℂ} (hK : IsStrictlyPositiveKernel K)
    (i j : ℕ) (k : Fin (j + 1 - i)) : choleskyColP hK i j k =
      (hK.posDef_kernelWindow i j).choleskyUpper⁻¹ k ⟨j - i, by have := k.2; omega⟩ := by rfl

/-- First column of `(hK.posDef_kernelWindow i j).choleskyLowerFactor⁻¹` on `[i, j]`. -/
noncomputable def choleskyColSharp {K : ℕ → ℕ → ℂ} (hK : IsStrictlyPositiveKernel K)
    (i j : ℕ) (k : Fin (j + 1 - i)) : ℂ :=
  (hK.posDef_kernelWindow i j).choleskyLowerFactor⁻¹ k ⟨0, by have := k.2; omega⟩

/-- Definitional expansion of `PositiveKernel.choleskyColSharp`. -/
theorem choleskyColSharp_def {K : ℕ → ℕ → ℂ} (hK : IsStrictlyPositiveKernel K) (i j : ℕ) :
    choleskyColSharp hK i j = fun k ↦ (hK.posDef_kernelWindow i j).choleskyLowerFactor⁻¹ k
      ⟨0, by have := k.2; omega⟩ := by rfl

/-- Entrywise evaluation of `PositiveKernel.choleskyColSharp`. -/
@[simp, grind =]
theorem choleskyColSharp_apply {K : ℕ → ℕ → ℂ} (hK : IsStrictlyPositiveKernel K)
    (i j : ℕ) (k : Fin (j + 1 - i)) : choleskyColSharp hK i j k =
      (hK.posDef_kernelWindow i j).choleskyLowerFactor⁻¹ k ⟨0, by have := k.2; omega⟩ := by rfl

private def mat2 (a c : ℝ) (b : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun r s ↦ if r.1 = 0 then (if s.1 = 0 then (a : ℂ) else b)
    else (if s.1 = 0 then star b else (c : ℂ))

private def pivotEquiv {i j : ℕ} (hij : i < j) :
    Fin (j - 1 + 1 - (i + 1)) ⊕ Fin 2 ≃ Fin (j + 1 - i) where
  toFun | Sum.inl a => ⟨a.1 + 1, by omega⟩
        | Sum.inr k => if k.1 = 0 then ⟨0, by omega⟩ else ⟨j - i, by omega⟩
  invFun c := if _ : c.1 = 0 then Sum.inr 0 else if _ : c.1 = j - i then Sum.inr 1
    else Sum.inl ⟨c.1 - 1, by have := hij; have := c.2; omega⟩
  left_inv x := by
    rcases x with a | k <;> [(dsimp; split_ifs <;> [omega; congr 1]);
      (fin_cases k <;> simp [show j - i ≠ 0 by omega])]
  right_inv c := by dsimp; split_ifs with h1 h2 <;> ext <;> [simp [h1]; simp [h2]; (dsimp; omega)]

private lemma submatrix_pivotEquiv_eq {B : ℕ → ℕ → ℂ} (hBsym : ∀ n m, B n m = star (B m n))
    {i j : ℕ} (hij : i < j) (hBi : (B i i).im = 0) (hBj : (B j j).im = 0) :
    let U : Matrix (Fin (j - 1 + 1 - (i + 1))) (Fin 2) ℂ :=
      Matrix.of fun a s ↦ if s.1 = 0 then B (i + 1 + a.1) i else B (i + 1 + a.1) j
    (kernelWindow B i j).submatrix (pivotEquiv hij) (pivotEquiv hij) =
      Matrix.fromBlocks (kernelWindow B (i + 1) (j - 1)) U Uᴴ
        (mat2 (B i i).re (B j j).re (B i j)) := by
  intro U; have hdi : B i i = ((B i i).re : ℂ) := Complex.ext rfl hBi
  have hdj : B j j = ((B j j).re : ℂ) := Complex.ext rfl hBj
  ext r s; rcases r with a | r <;> rcases s with b | s
  · simp [pivotEquiv, kernelWindow_apply, Nat.add_assoc, Nat.add_comm 1]
  · fin_cases s <;> simp [pivotEquiv, kernelWindow_apply, U, Nat.add_assoc, Nat.add_comm 1,
      show i + (j - i) = j by omega]
  · fin_cases r <;> [
      (simp only [pivotEquiv, Equiv.coe_fn_mk, kernelWindow_apply, Matrix.submatrix_apply,
        Matrix.fromBlocks_apply₂₁, Matrix.conjTranspose_apply, U, Matrix.of_apply, ↓reduceIte];
       rw [hBsym]; congr 2; omega);
      (simp only [pivotEquiv, Equiv.coe_fn_mk, kernelWindow_apply, Matrix.submatrix_apply,
        Matrix.fromBlocks_apply₂₁, Matrix.conjTranspose_apply, U, Matrix.of_apply, one_ne_zero,
        ↓reduceIte]; rw [hBsym]; congr 2 <;> omega)]
  · fin_cases r <;> fin_cases s <;> simp [pivotEquiv, kernelWindow_apply, mat2,
      show i + (j - i) = j by omega, ← hdi, ← hdj, hBsym j i]

private def leftBorderEquiv {i j : ℕ} (hij : i < j) :
    Fin (j - 1 + 1 - (i + 1)) ⊕ Fin 1 ≃ Fin (j - 1 + 1 - i) where
  toFun | Sum.inl a => ⟨a.1 + 1, by omega⟩ | Sum.inr _ => ⟨0, by omega⟩
  invFun c := if _ : c.1 = 0 then Sum.inr 0
    else Sum.inl ⟨c.1 - 1, by have := hij; have := c.2; omega⟩
  left_inv x := by rcases x with a | k <;> [rfl; (fin_cases k; rfl)]
  right_inv c := by dsimp; split_ifs with h1 <;> ext <;> [simp [h1]; (dsimp; omega)]

private def rightBorderEquiv {i j : ℕ} (hij : i < j) :
    Fin (j - 1 + 1 - (i + 1)) ⊕ Fin 1 ≃ Fin (j + 1 - (i + 1)) where
  toFun | Sum.inl a => ⟨a.1, by omega⟩ | Sum.inr _ => ⟨j - i - 1, by omega⟩
  invFun c := if _ : c.1 = j - i - 1 then Sum.inr 0
    else Sum.inl ⟨c.1, by have := hij; have := c.2; omega⟩
  left_inv x := by
    rcases x with a | k <;> [(dsimp; split_ifs <;> [omega; congr 1]); (fin_cases k; simp)]
  right_inv c := by dsimp; split_ifs with h1 <;> [exact Fin.ext (by simp [h1]); rfl]

private lemma submatrix_leftBorderEquiv_eq {B : ℕ → ℕ → ℂ} (hBsym : ∀ n m, B n m = star (B m n))
    {i j : ℕ} (hij : i < j) (hBi : B i i = 1) :
    let U₁ : Matrix (Fin (j - 1 + 1 - (i + 1))) (Fin 1) ℂ :=
      Matrix.of fun a _ ↦ B (i + 1 + a.1) i
    (kernelWindow B i (j - 1)).submatrix (leftBorderEquiv hij) (leftBorderEquiv hij) =
      Matrix.fromBlocks (kernelWindow B (i + 1) (j - 1)) U₁ U₁ᴴ 1 := by
  intro U₁; ext r s; rcases r with a | r <;> rcases s with b | s
  · simp [leftBorderEquiv, kernelWindow_apply, Nat.add_assoc, Nat.add_comm 1]
  · fin_cases s; simp [leftBorderEquiv, U₁, kernelWindow_apply, Nat.add_assoc, Nat.add_comm 1]
  · fin_cases r; simp only [leftBorderEquiv, Equiv.coe_fn_mk, U₁, kernelWindow_apply,
      Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.conjTranspose_apply,
      Matrix.of_apply]; rw [hBsym]; congr 2; omega
  · fin_cases r; fin_cases s; simp [leftBorderEquiv, kernelWindow_apply, hBi]

private lemma submatrix_rightBorderEquiv_eq {B : ℕ → ℕ → ℂ} (hBsym : ∀ n m, B n m = star (B m n))
    {i j : ℕ} (hij : i < j) (hBj : B j j = 1) :
    let U₂ : Matrix (Fin (j - 1 + 1 - (i + 1))) (Fin 1) ℂ :=
      Matrix.of fun a _ ↦ B (i + 1 + a.1) j
    (kernelWindow B (i + 1) j).submatrix (rightBorderEquiv hij) (rightBorderEquiv hij) =
      Matrix.fromBlocks (kernelWindow B (i + 1) (j - 1)) U₂ U₂ᴴ 1 := by
  intro U₂; ext r s; rcases r with a | r <;> rcases s with b | s
  · simp [rightBorderEquiv, kernelWindow_apply]
  · fin_cases s
    simp [rightBorderEquiv, U₂, kernelWindow_apply, show i + 1 + (j - i - 1) = j by omega]
  · fin_cases r; simp only [rightBorderEquiv, Equiv.coe_fn_mk, U₂, kernelWindow_apply,
      Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.conjTranspose_apply,
      Matrix.of_apply]; rw [hBsym]; congr 2; omega
  · fin_cases r; fin_cases s
    simp [rightBorderEquiv, kernelWindow_apply, show i + 1 + (j - i - 1) = j by omega, hBj]

private lemma mulVec_choleskyUpper_inv_col_top {n : Type*} [LinearOrder n] [Fintype n]
    {W : Matrix n n ℂ} (hW : W.PosDef) {t : n} (ht : ∀ a : n, a ≤ t) :
    let R := hW.choleskyUpper; 0 < (R t t).re ∧ R⁻¹ t t = (((R t t).re⁻¹ : ℝ) : ℂ) ∧
      ∀ a : n, (W *ᵥ fun b ↦ R⁻¹ b t) a = if a = t then ((R t t).re : ℂ) else 0 := by
  intro R; obtain ⟨hre, him⟩ := Complex.pos_iff.mp (hW.choleskyUpper_diag_pos t)
  have hRtt : R t t = ((R t t).re : ℂ) := Complex.ext rfl him.symm
  have hWR : W * R⁻¹ = Rᴴ := by
    rw [← hW.conjTranspose_choleskyUpper_mul_self, Matrix.mul_assoc, Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp hW.isUnit_choleskyUpper), Matrix.mul_one]
  refine ⟨hre, ?_, fun a ↦ ?_⟩
  · dsimp [R]; rw [hW.choleskyUpper_inv_apply_diag]
    change (R t t)⁻¹ = _; rw [hRtt, Complex.ofReal_inv]
  · rw [show (W *ᵥ fun b ↦ R⁻¹ b t) a = (W * R⁻¹) a t by simp [Matrix.mulVec, dotProduct,
      Matrix.mul_apply], hWR, Matrix.conjTranspose_apply]; split_ifs with hat
    · subst hat; exact hRtt ▸ Complex.conj_ofReal _
    · dsimp [R]; rw [hW.isUpperTriangular_choleskyUpper (lt_of_le_of_ne (ht a) hat)]; simp

private lemma eq_choleskyUpper_inv_col_top {n : Type*} [LinearOrder n] [Fintype n]
    {W : Matrix n n ℂ} (hW : W.PosDef) {t : n} (ht : ∀ a : n, a ≤ t) {q : n → ℂ} {c : ℝ}
    (hc : 0 < c) (hqt : q t = ((c⁻¹ : ℝ) : ℂ))
    (hqW : ∀ a : n, (W *ᵥ q) a = if a = t then (c : ℂ) else 0) :
    q = fun b ↦ hW.choleskyUpper⁻¹ b t := by
  let p : n → ℂ := fun b ↦ hW.choleskyUpper⁻¹ b t; let r : ℝ := (hW.choleskyUpper t t).re
  obtain ⟨hr, hpt, hpW⟩ := mulVec_choleskyUpper_inv_col_top hW ht
  change 0 < r at hr; change p t = ((r⁻¹ : ℝ) : ℂ) at hpt
  change ∀ a : n, (W *ᵥ p) a = if a = t then (r : ℂ) else 0 at hpW
  have hsmul : (r : ℂ) • q = (c : ℂ) • p := Matrix.mulVec_injective_of_isUnit hW.isUnit <| by
    ext a; simp only [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, hqW, hpW]; split_ifs <;> ring
  have hre := congrArg Complex.re (congrFun hsmul t)
  simp only [Pi.smul_apply, smul_eq_mul, hqt, hpt, ← Complex.ofReal_mul, Complex.ofReal_re] at hre
  have hrc : r = c := by
    have : r ^ 2 = c ^ 2 := by
      calc r ^ 2 = r * c⁻¹ * (r * c) := by field_simp [hc.ne']
        _ = c * r⁻¹ * (r * c) := by rw [hre]
        _ = c ^ 2 := by field_simp [hr.ne']
    nlinarith
  subst hrc; exact smul_right_injective _ (Complex.ofReal_ne_zero.mpr hr.ne') hsmul

private lemma eq_choleskyLowerFactor_inv_col_bot {n : Type*} [LinearOrder n] [Fintype n]
    {W : Matrix n n ℂ} (hW : W.PosDef) {b₀ : n} (hb₀ : ∀ a : n, b₀ ≤ a) {q : n → ℂ} {c : ℝ}
    (hc : 0 < c) (hqb : q b₀ = ((c⁻¹ : ℝ) : ℂ))
    (hqW : ∀ a : n, (W *ᵥ q) a = if a = b₀ then (c : ℂ) else 0) :
    q = fun b ↦ hW.choleskyLowerFactor⁻¹ b b₀ := by
  have hq' := eq_choleskyUpper_inv_col_top (hW.submatrix OrderDual.ofDual.injective)
    (t := OrderDual.toDual b₀) (fun a ↦ hb₀ (OrderDual.ofDual a)) (q := q ∘ OrderDual.ofDual)
    hc hqb fun a ↦ by
      rw [show (W.submatrix OrderDual.ofDual OrderDual.ofDual *ᵥ (q ∘ OrderDual.ofDual)) a =
        (W *ᵥ q) (OrderDual.ofDual a) from
          Equiv.sum_comp OrderDual.ofDual fun b ↦ W (OrderDual.ofDual a) b * q b, hqW]; rfl
  ext b; rw [hW.choleskyLowerFactor_inv_eq_dual]; exact congrFun hq' (OrderDual.toDual b)

private lemma mulVec_eq_submatrix_equiv {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix n n ℂ) (e : m ≃ n) (z : n → ℂ) (a : n) :
    (A *ᵥ z) a = (A.submatrix e e *ᵥ (z ∘ e)) (e.symm a) := by
  simpa [Function.comp_def] using
    (congrFun (Matrix.submatrix_mulVec_equiv A (z ∘ e) e e) (e.symm a)).symm

private lemma fromBlocks_col_one_mulVec {m : Type*} [Fintype m] {M : Matrix m m ℂ} {w z : m → ℂ}
    (hz : M *ᵥ z = w) {r : ℝ} (hr : 0 < r) (hquad : star w ⬝ᵥ z = ((1 - r ^ 2 : ℝ) : ℂ)) :
    let U : Matrix m (Fin 1) ℂ := Matrix.of fun a _ ↦ w a
    (Matrix.fromBlocks M U Uᴴ (1 : Matrix (Fin 1) (Fin 1) ℂ)) *ᵥ
      Sum.elim (-((r⁻¹ : ℝ) : ℂ) • z) (fun _ ↦ ((r⁻¹ : ℝ) : ℂ)) =
      Sum.elim (0 : m → ℂ) (fun _ ↦ (r : ℂ)) := by
  intro U; rw [Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]; ext k
  rcases k with a | k
  · simp only [Sum.elim_inl, Matrix.mulVec_smul, hz, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one, U, Matrix.of_apply]; ring
  · fin_cases k; have hUw : (Uᴴ *ᵥ z) 0 = star w ⬝ᵥ z := by simp [Matrix.mulVec, dotProduct, U]
    simp only [Fin.zero_eta, Sum.elim_inr, Matrix.mulVec_smul, Matrix.one_mulVec, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, hUw, hquad]; push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hr.ne']; ring

private lemma fromBlocks_mat2_mulVec {m : Type*} [Fintype m] (M : Matrix m m ℂ)
    (u v z : m → ℂ) (β w₀ w₁ : ℂ) :
    let U : Matrix m (Fin 2) ℂ := Matrix.of fun a s ↦ if s.1 = 0 then u a else v a
    (Matrix.fromBlocks M U Uᴴ (mat2 1 1 β)) *ᵥ Sum.elim z ![w₀, w₁] =
      Sum.elim (M *ᵥ z + w₀ • u + w₁ • v)
        ![star u ⬝ᵥ z + w₀ + β * w₁, star v ⬝ᵥ z + star β * w₀ + w₁] := by
  intro U; rw [Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]; ext w
  rcases w with a | s
  · simp only [Sum.elim_inl, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, U, Matrix.of_apply, Fin.val_zero, Fin.val_one, one_ne_zero, ↓reduceIte,
      Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  · have hU (k : Fin 2) : (Uᴴ *ᵥ z) k = star (if k.1 = 0 then u else v) ⬝ᵥ z := by
      fin_cases k <;> simp [Matrix.mulVec, dotProduct, U]
    have hm (k : Fin 2) : (mat2 1 1 β *ᵥ ![w₀, w₁]) k =
        if k.1 = 0 then w₀ + β * w₁ else star β * w₀ + w₁ := by
      fin_cases k <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mat2, add_comm, mul_comm]
    fin_cases s <;> simp only [Sum.elim_inr, Pi.add_apply, hU, hm] <;> simp [add_assoc]

private lemma quad_dot_of_mulVec {m : Type*} [Fintype m] {M : Matrix m m ℂ}
    (hM : M.PosDef) {w z : m → ℂ} (hz : M *ᵥ z = w) {r : ℝ} (hr : 0 < r)
    (hrsq : r = Real.sqrt (1 - (star z ⬝ᵥ (M *ᵥ z)).re)) :
    star w ⬝ᵥ z = ((1 - r ^ 2 : ℝ) : ℂ) := by
  rw [← hz, Matrix.star_mulVec, hM.isHermitian.eq, ← Matrix.dotProduct_mulVec]
  have hle : (star z ⬝ᵥ (M *ᵥ z)).re ≤ 1 := by
    by_contra hlt; push Not at hlt; have := hrsq ▸ Real.sqrt_eq_zero'.mpr (by linarith); linarith
  have hsq : r ^ 2 = 1 - (star z ⬝ᵥ (M *ᵥ z)).re := by rw [hrsq, Real.sq_sqrt (by linarith)]
  exact Complex.ext (by simp [hsq])
    (Complex.nonneg_iff.mp (hM.posSemidef.dotProduct_mulVec_nonneg z)).2.symm

private lemma choleskyColP_border {B : ℕ → ℕ → ℂ} (hB : IsStrictlyPositiveKernel B)
    (hN : IsNormalizedKernel B) {i j : ℕ} (hij : i < j) :
    let M := kernelWindow B (i + 1) (j - 1)
    let y := M.hermitianPseudoInverse *ᵥ fun a ↦ B (i + 1 + a.1) j
    let r₂ := Real.sqrt (1 - (star y ⬝ᵥ (M *ᵥ y)).re)
    0 < r₂ → M *ᵥ y = (fun a ↦ B (i + 1 + a.1) j) → choleskyColP hB (i + 1) j =
      Sum.elim (-((r₂⁻¹ : ℝ) : ℂ) • y) (fun _ ↦ ((r₂⁻¹ : ℝ) : ℂ)) ∘
        (rightBorderEquiv hij).symm := by
  intro M y r₂ hr₂ hy; rw [choleskyColP_def]; symm
  refine eq_choleskyUpper_inv_col_top (hB.posDef_kernelWindow (i + 1) j)
    (t := ⟨j - (i + 1), by omega⟩) (fun a ↦ Fin.le_def.mpr (by have := a.2; dsimp; omega)) hr₂
    (by simp [rightBorderEquiv, show j - (i + 1) = j - i - 1 by omega]) fun a ↦ ?_
  rw [mulVec_eq_submatrix_equiv _ (rightBorderEquiv hij),
    submatrix_rightBorderEquiv_eq hB.isPositiveKernel.symm hij
      (((isNormalizedKernel_def B).mp hN) j),
    Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id,
    fromBlocks_col_one_mulVec hy hr₂ (quad_dot_of_mulVec (hB.posDef_kernelWindow _ _) hy hr₂ rfl)]
  simp only [rightBorderEquiv, Equiv.coe_fn_symm_mk]
  by_cases h1 : a.1 = j - i - 1 <;> simp [h1, Fin.ext_iff, show j - (i + 1) = j - i - 1 by omega]

private lemma choleskyColSharp_border {B : ℕ → ℕ → ℂ} (hB : IsStrictlyPositiveKernel B)
    (hN : IsNormalizedKernel B) {i j : ℕ} (hij : i < j) :
    let M := kernelWindow B (i + 1) (j - 1)
    let x := M.hermitianPseudoInverse *ᵥ fun a ↦ B (i + 1 + a.1) i
    let r₁ := Real.sqrt (1 - (star x ⬝ᵥ (M *ᵥ x)).re)
    0 < r₁ → M *ᵥ x = (fun a ↦ B (i + 1 + a.1) i) → choleskyColSharp hB i (j - 1) =
      Sum.elim (-((r₁⁻¹ : ℝ) : ℂ) • x) (fun _ ↦ ((r₁⁻¹ : ℝ) : ℂ)) ∘
        (leftBorderEquiv hij).symm := by
  intro M x r₁ hr₁ hx; rw [choleskyColSharp_def]; symm
  refine eq_choleskyLowerFactor_inv_col_bot (hB.posDef_kernelWindow i (j - 1))
    (b₀ := ⟨0, by omega⟩) (fun a ↦ Fin.le_def.mpr (Nat.zero_le _)) hr₁
    (by simp [leftBorderEquiv]) fun a ↦ ?_
  rw [mulVec_eq_submatrix_equiv _ (leftBorderEquiv hij),
    submatrix_leftBorderEquiv_eq hB.isPositiveKernel.symm hij
      (((isNormalizedKernel_def B).mp hN) i),
    Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id,
    fromBlocks_col_one_mulVec hx hr₁ (quad_dot_of_mulVec (hB.posDef_kernelWindow _ _) hx hr₁ rfl)]
  simp only [leftBorderEquiv, Equiv.coe_fn_symm_mk]
  by_cases h1 : a.1 = 0 <;> simp [h1, Fin.ext_iff]

private lemma szego_col_mulVec {m : Type*} [Fintype m] {M : Matrix m m ℂ} {u v z : m → ℂ}
    {β w₀ w₁ c₀ c₁ : ℂ} (hMz : M *ᵥ z + w₀ • u + w₁ • v = 0)
    (h0 : star u ⬝ᵥ z + w₀ + β * w₁ = c₀) (h1 : star v ⬝ᵥ z + star β * w₀ + w₁ = c₁) :
    let U : Matrix m (Fin 2) ℂ := Matrix.of fun a s ↦ if s.1 = 0 then u a else v a
    (Matrix.fromBlocks M U Uᴴ (mat2 1 1 β)) *ᵥ Sum.elim z ![w₀, w₁] =
      Sum.elim (0 : m → ℂ) ![c₀, c₁] := by
  intro U; rw [fromBlocks_mat2_mulVec, hMz]; congr 1; ext s; fin_cases s <;> [exact h0; exact h1]

private lemma szego_norm_id (d r : ℝ) (γ : ℂ) (hd : (d : ℂ) ≠ 0)
    (hdsq : ((d ^ 2 : ℝ) : ℂ) = 1 - γ * star γ) :
    ((1 / d : ℝ) : ℂ) * (r : ℂ) + -(γ / (d : ℂ)) * ((r : ℂ) * star γ) = ((d * r : ℝ) : ℂ) ∧
    -(star γ / (d : ℂ)) * ((r : ℂ) * γ) + ((1 / d : ℝ) : ℂ) * (r : ℂ) = ((d * r : ℝ) : ℂ) := by
  have hr : ∀ x : ℂ, x = (r : ℂ) * (1 - γ * star γ) / (d : ℂ) → x = ((d * r : ℝ) : ℂ) :=
    fun x hx ↦ by rw [hx, ← hdsq]; push_cast; field_simp [hd]
  exact ⟨hr _ (by push_cast; field_simp [hd]; ring), hr _ (by push_cast; field_simp [hd]; ring)⟩

private lemma szego_pad_mulVec {B : ℕ → ℕ → ℂ} (hB : IsStrictlyPositiveKernel B)
    (hN : IsNormalizedKernel B) {i j : ℕ} (hij : i < j) :
    let M := kernelWindow B (i + 1) (j - 1)
    let x := M.hermitianPseudoInverse *ᵥ fun a ↦ B (i + 1 + a.1) i
    let y := M.hermitianPseudoInverse *ᵥ fun a ↦ B (i + 1 + a.1) j
    let r₁ := Real.sqrt (1 - (star x ⬝ᵥ (M *ᵥ x)).re)
    let r₂ := Real.sqrt (1 - (star y ⬝ᵥ (M *ᵥ y)).re)
    let P_pad : Fin (j + 1 - i) → ℂ := fun a ↦
      if _ha : a.1 = 0 then 0 else choleskyColP hB (i + 1) j ⟨a.1 - 1, by omega⟩
    let Q_pad : Fin (j + 1 - i) → ℂ := fun a ↦
      if _ha : a.1 < j - i then choleskyColSharp hB i (j - 1) ⟨a.1, by omega⟩ else 0
    0 < r₁ ∧ 0 < r₂ ∧ P_pad (pivotEquiv hij (Sum.inr 0)) = 0 ∧
      P_pad (pivotEquiv hij (Sum.inr 1)) = ((r₂⁻¹ : ℝ) : ℂ) ∧
      Q_pad (pivotEquiv hij (Sum.inr 0)) = ((r₁⁻¹ : ℝ) : ℂ) ∧
      Q_pad (pivotEquiv hij (Sum.inr 1)) = 0 ∧
      (∀ α β : ℂ, ∀ a : Fin (j + 1 - i),
        (kernelWindow B i j *ᵥ fun b ↦ α * P_pad b + β * Q_pad b) a =
        if a.1 = 0 then α * ((r₁ : ℂ) * schurParam B i j) + β * (r₁ : ℂ)
        else if a.1 = j - i then α * (r₂ : ℂ) + β * ((r₂ : ℂ) * star (schurParam B i j))
        else 0) := by
  intro M x y r₁ r₂ P_pad Q_pad
  have hN' : ∀ m, B m m = 1 := (isNormalizedKernel_def B).mp hN
  obtain ⟨hp₁, hp₂, _, _⟩ := posDef_and_det_kernelWindow_step hB.isPositiveKernel.symm hij
    (fun m _ _ ↦ hN' m) (hB.posDef_kernelWindow i (j - 1)) (hB.posDef_kernelWindow (i + 1) j)
  obtain ⟨hx, hy, _, _, _, hBij⟩ := hB.isPositiveKernel.normalizedKernel_eq_add_schurParam hij
  rw [normalizedKernel_eq_self_of_isNormalizedKernel hN] at hx hy hBij
  change M *ᵥ x = (fun a ↦ B (i + 1 + a.1) i) at hx
  change M *ᵥ y = (fun a ↦ B (i + 1 + a.1) j) at hy
  have hr₁ : 0 < r₁ := Real.sqrt_pos.mpr hp₁; have hr₂ : 0 < r₂ := Real.sqrt_pos.mpr hp₂
  have hr₁ne : (r₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₁.ne'
  have hr₂ne : (r₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₂.ne'
  have hPeq := choleskyColP_border hB hN hij hr₂ hy
  have hQeq := choleskyColSharp_border hB hN hij hr₁ hx
  have hPpad : P_pad ∘ pivotEquiv hij =
      Sum.elim (-((r₂⁻¹ : ℝ) : ℂ) • y) ![0, ((r₂⁻¹ : ℝ) : ℂ)] := by
    ext w; rcases w with a | s
    · simp only [Function.comp_apply, pivotEquiv, Equiv.coe_fn_mk, P_pad, Nat.add_eq_zero_iff,
        one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel, hPeq, Sum.elim_inl,
        rightBorderEquiv, Equiv.coe_fn_symm_mk, show a.1 ≠ j - i - 1 by have := a.2; omega]; rfl
    · fin_cases s; · simp [P_pad, pivotEquiv]
      · simp only [Fin.mk_one, Function.comp_apply, pivotEquiv, Equiv.coe_fn_mk, Fin.val_one,
          one_ne_zero, ↓reduceIte, P_pad, show j - i ≠ 0 by omega, ↓reduceDIte, hPeq, Sum.elim_inr,
          Matrix.cons_val_one, Matrix.cons_val_zero, rightBorderEquiv, Equiv.coe_fn_symm_mk]; rfl
  have hQpad : Q_pad ∘ pivotEquiv hij =
      Sum.elim (-((r₁⁻¹ : ℝ) : ℂ) • x) ![((r₁⁻¹ : ℝ) : ℂ), 0] := by
    ext w; rcases w with a | s
    · simp only [Function.comp_apply, pivotEquiv, Equiv.coe_fn_mk, Q_pad,
        show a.1 + 1 < j - i by have := a.2; omega, ↓reduceDIte, hQeq, Sum.elim_inl,
        leftBorderEquiv, Equiv.coe_fn_symm_mk, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        Nat.add_sub_cancel]; rfl
    · fin_cases s
      · simp only [Fin.zero_eta, Function.comp_apply, pivotEquiv, Equiv.coe_fn_mk, Fin.val_zero,
          ↓reduceIte, Q_pad, show 0 < j - i by omega, ↓reduceDIte, hQeq, Sum.elim_inr,
          Matrix.cons_val_zero, leftBorderEquiv, Equiv.coe_fn_symm_mk]; rfl
      · simp [Q_pad, pivotEquiv]
  have hM := hB.posDef_kernelWindow (i + 1) (j - 1)
  have hux := quad_dot_of_mulVec hM hx hr₁ rfl; have hvy := quad_dot_of_mulVec hM hy hr₂ rfl
  have huy : (star fun a ↦ B (i + 1 + a.1) i) ⬝ᵥ y = star x ⬝ᵥ (M *ᵥ y) := by
    rw [← hx, Matrix.star_mulVec, hM.isHermitian.eq, ← Matrix.dotProduct_mulVec]
  have hvx : (star fun a ↦ B (i + 1 + a.1) j) ⬝ᵥ x = star (star x ⬝ᵥ (M *ᵥ y)) := by
    rw [← hy, Matrix.star_mulVec, hM.isHermitian.eq, ← Matrix.dotProduct_mulVec,
      hM.isHermitian.star_dotProduct_mulVec_comm]
  let U : Matrix (Fin (j - 1 + 1 - (i + 1))) (Fin 2) ℂ :=
    Matrix.of fun a s ↦ if s.1 = 0 then B (i + 1 + a.1) i else B (i + 1 + a.1) j
  have hsubW : (kernelWindow B i j).submatrix (pivotEquiv hij) (pivotEquiv hij) =
      Matrix.fromBlocks M U Uᴴ (mat2 1 1 (B i j)) := by
    simpa [hN' i, hN' j, M, U] using
      submatrix_pivotEquiv_eq hB.isPositiveKernel.symm hij (by simp [hN' i]) (by simp [hN' j])
  have hWP : (kernelWindow B i j).submatrix (pivotEquiv hij) (pivotEquiv hij) *ᵥ
      (P_pad ∘ pivotEquiv hij) =
      Sum.elim (0 : Fin (j - 1 + 1 - (i + 1)) → ℂ) ![(r₁ : ℂ) * schurParam B i j, (r₂ : ℂ)] := by
    rw [hsubW, hPpad]; refine szego_col_mulVec (by rw [Matrix.mulVec_smul, hy]; ext; simp) ?_ ?_
    · simp only [dotProduct_smul, huy, smul_eq_mul, hBij, Complex.ofReal_inv]
      field_simp [hr₂ne]; ring
    · simp only [dotProduct_smul, smul_eq_mul, Complex.ofReal_inv]; rw [hvy]
      push_cast; field_simp [hr₂ne]; ring
  have hWQ : (kernelWindow B i j).submatrix (pivotEquiv hij) (pivotEquiv hij) *ᵥ
      (Q_pad ∘ pivotEquiv hij) = Sum.elim (0 : Fin (j - 1 + 1 - (i + 1)) → ℂ)
        ![(r₁ : ℂ), (r₂ : ℂ) * star (schurParam B i j)] := by
    rw [hsubW, hQpad]; refine szego_col_mulVec (by rw [Matrix.mulVec_smul, hx]; ext; simp) ?_ ?_
    · simp only [dotProduct_smul, smul_eq_mul, Complex.ofReal_inv]; rw [hux]
      push_cast; field_simp [hr₁ne]; ring
    · simp only [dotProduct_smul, hvx, smul_eq_mul, hBij, star_add, star_mul', Complex.star_def,
        Complex.conj_ofReal, Complex.ofReal_inv]; field_simp [hr₁ne]; ring
  refine ⟨hr₁, hr₂, by simpa using congrFun hPpad (Sum.inr 0),
    by simpa using congrFun hPpad (Sum.inr 1), by simpa using congrFun hQpad (Sum.inr 0),
    by simpa using congrFun hQpad (Sum.inr 1), fun α β a ↦ ?_⟩
  have hlin : (kernelWindow B i j *ᵥ (α • P_pad + β • Q_pad)) a =
      α * (kernelWindow B i j *ᵥ P_pad) a + β * (kernelWindow B i j *ᵥ Q_pad) a := by
    simp [Matrix.mulVec_add, Matrix.mulVec_smul]
  change (kernelWindow B i j *ᵥ (α • P_pad + β • Q_pad)) a = _
  rw [hlin, mulVec_eq_submatrix_equiv _ (pivotEquiv hij) P_pad a,
    mulVec_eq_submatrix_equiv _ (pivotEquiv hij) Q_pad a, hWP, hWQ]
  by_cases h1 : a.1 = 0
  · simp [pivotEquiv, h1]
  · by_cases h2 : a.1 = j - i <;> simp [pivotEquiv, h1, h2, show j - i ≠ 0 by omega]

private lemma szego_normalized_step {B : ℕ → ℕ → ℂ} (hB : IsStrictlyPositiveKernel B)
    (hN : IsNormalizedKernel B) {i j : ℕ} (hij : i < j) (k : Fin (j + 1 - i)) :
    let P_pad : Fin (j + 1 - i) → ℂ := fun a ↦
      if _ha : a.1 = 0 then 0 else choleskyColP hB (i + 1) j ⟨a.1 - 1, by omega⟩
    let Q_pad : Fin (j + 1 - i) → ℂ := fun a ↦
      if _ha : a.1 < j - i then choleskyColSharp hB i (j - 1) ⟨a.1, by omega⟩ else 0
    choleskyColP hB i j k = ((1 / schurDefect B i j : ℝ) : ℂ) * P_pad k -
        (schurParam B i j / (schurDefect B i j : ℂ)) * Q_pad k ∧
    choleskyColSharp hB i j k = -(star (schurParam B i j) / (schurDefect B i j : ℂ)) * P_pad k +
        ((1 / schurDefect B i j : ℝ) : ℂ) * Q_pad k := by
  intro P_pad Q_pad; let M := kernelWindow B (i + 1) (j - 1)
  let x := M.hermitianPseudoInverse *ᵥ fun a ↦ B (i + 1 + a.1) i
  let y := M.hermitianPseudoInverse *ᵥ fun a ↦ B (i + 1 + a.1) j
  let r₁ := Real.sqrt (1 - (star x ⬝ᵥ (M *ᵥ x)).re)
  let r₂ := Real.sqrt (1 - (star y ⬝ᵥ (M *ᵥ y)).re)
  let γ := schurParam B i j; let d := schurDefect B i j
  obtain ⟨hr₁, hr₂, hP0, hP1, hQ0, hQ1, hcomb⟩ := szego_pad_mulVec hB hN hij
  have hr₁ne : (r₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₁.ne'
  have hr₂ne : (r₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₂.ne'
  have hdpos : 0 < d := hB.schurDefect_pos i j
  have hdne : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdpos.ne'
  have hd_sq : ((d ^ 2 : ℝ) : ℂ) = 1 - γ * star γ := by
    rw [schurDefect_sq_of_norm_le_one (hB.isPositiveKernel.norm_schurParam_le_one i j)]
    push_cast; simp [γ, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hP_res : choleskyColP hB i j =
      fun a ↦ ((1 / d : ℝ) : ℂ) * P_pad a - (γ / (d : ℂ)) * Q_pad a := by
    rw [choleskyColP_def]; symm
    refine eq_choleskyUpper_inv_col_top (hB.posDef_kernelWindow i j) (t := ⟨j - i, by omega⟩)
      (fun a ↦ Fin.le_def.mpr (by have := a.2; dsimp; omega)) (mul_pos hdpos hr₂) ?_ fun a ↦ ?_
    · have hp1 : (⟨j - i, by omega⟩ : Fin (j + 1 - i)) = pivotEquiv hij (Sum.inr 1) := by
        simp [pivotEquiv]
      change ((1 / d : ℝ) : ℂ) * P_pad _ - (γ / (d : ℂ)) * Q_pad _ = _
      rw [hp1, show P_pad (pivotEquiv hij (Sum.inr 1)) = ((r₂⁻¹ : ℝ) : ℂ) from hP1,
        show Q_pad (pivotEquiv hij (Sum.inr 1)) = 0 from hQ1]
      push_cast; field_simp [hdne, hr₂ne]; ring
    · rw [show (fun b ↦ ((1 / d : ℝ) : ℂ) * P_pad b - (γ / (d : ℂ)) * Q_pad b) =
        (fun b ↦ ((1 / d : ℝ) : ℂ) * P_pad b + -(γ / (d : ℂ)) * Q_pad b) by ext; ring, hcomb]
      by_cases h1 : a.1 = 0
      · simp [h1, Fin.ext_iff, show 0 ≠ j - i by omega]; field_simp [hdne]; ring
      · by_cases h2 : a.1 = j - i <;> [
          (simp only [Fin.ext_iff, h2, show j - i ≠ 0 by omega, ↓reduceIte];
            exact (szego_norm_id d r₂ γ hdne hd_sq).1); simp [h1, h2, Fin.ext_iff]]
  have hQ_res : choleskyColSharp hB i j =
      fun a ↦ -(star γ / (d : ℂ)) * P_pad a + ((1 / d : ℝ) : ℂ) * Q_pad a := by
    rw [choleskyColSharp_def]; symm
    refine eq_choleskyLowerFactor_inv_col_bot (hB.posDef_kernelWindow i j) (b₀ := ⟨0, by omega⟩)
      (fun a ↦ Fin.le_def.mpr (Nat.zero_le _)) (mul_pos hdpos hr₁) ?_ fun a ↦ ?_
    · have hp0 : (⟨0, by omega⟩ : Fin (j + 1 - i)) = pivotEquiv hij (Sum.inr 0) := by
        simp [pivotEquiv]
      change -(star γ / (d : ℂ)) * P_pad _ + ((1 / d : ℝ) : ℂ) * Q_pad _ = _
      rw [hp0, show P_pad (pivotEquiv hij (Sum.inr 0)) = 0 from hP0,
        show Q_pad (pivotEquiv hij (Sum.inr 0)) = ((r₁⁻¹ : ℝ) : ℂ) from hQ0]
      push_cast; field_simp [hdne, hr₁ne]; ring
    · rw [hcomb]; by_cases h1 : a.1 = 0
      · simp only [Fin.ext_iff, h1, ↓reduceIte]; exact (szego_norm_id d r₁ γ hdne hd_sq).2
      · by_cases h2 : a.1 = j - i <;>
          [(simp [h2, Fin.ext_iff, show j - i ≠ 0 by omega]; field_simp [hdne]; ring);
            simp [h1, h2, Fin.ext_iff]]
  exact ⟨congrFun hP_res k, congrFun hQ_res k⟩

private lemma inv_diagonal_ofReal_of_pos {𝕜 m : Type*} [RCLike 𝕜] [LinearOrder m] [Fintype m]
    {d : m → ℝ} (hd : ∀ a, 0 < d a) :
    (Matrix.diagonal fun a ↦ (d a : 𝕜))⁻¹ = Matrix.diagonal fun a ↦ ((d a)⁻¹ : 𝕜) :=
  Matrix.inv_eq_right_inv <| by
    rw [Matrix.diagonal_mul_diagonal]; ext a b; by_cases h : a = b
    · subst h; simp [mul_inv_cancel₀ ((RCLike.ofReal_ne_zero (K := 𝕜)).mpr (hd a).ne')]
    · simp [h]

private lemma choleskyColP_eq_inv_sqrt {K : ℕ → ℕ → ℂ} (hK : IsStrictlyPositiveKernel K)
    (i j : ℕ) (k : Fin (j + 1 - i)) : choleskyColP hK i j k =
      ((Real.sqrt (K (i + k.1) (i + k.1)).re)⁻¹ : ℂ) *
        choleskyColP hK.isStrictlyPositiveKernel_normalizedKernel i j k := by
  have hd : ∀ a : Fin (j + 1 - i), 0 < Real.sqrt (K (i + a.1) (i + a.1)).re :=
    fun a ↦ Real.sqrt_pos.mpr (hK.diag_re_pos (i + a.1))
  have hinv := Matrix.PosDef.choleskyUpper_inv_conjTranspose_diagonal_mul_self
    (hK.isStrictlyPositiveKernel_normalizedKernel.posDef_kernelWindow i j)
    (hK.posDef_kernelWindow i j) hd
    (kernelWindow_eq_diagonal_mul_normalizedKernel hK.diag_re_pos i j)
  rw [inv_diagonal_ofReal_of_pos hd] at hinv
  simpa [choleskyColP_apply, Matrix.diagonal_mul] using
    congrFun (congrFun hinv k) ⟨j - i, by have := k.2; omega⟩

private lemma choleskyColSharp_eq_inv_sqrt {K : ℕ → ℕ → ℂ} (hK : IsStrictlyPositiveKernel K)
    (i j : ℕ) (k : Fin (j + 1 - i)) : choleskyColSharp hK i j k =
      ((Real.sqrt (K (i + k.1) (i + k.1)).re)⁻¹ : ℂ) *
        choleskyColSharp hK.isStrictlyPositiveKernel_normalizedKernel i j k := by
  have hd : ∀ a : Fin (j + 1 - i), 0 < Real.sqrt (K (i + a.1) (i + a.1)).re :=
    fun a ↦ Real.sqrt_pos.mpr (hK.diag_re_pos (i + a.1))
  have hinv := Matrix.PosDef.choleskyLowerFactor_inv_conjTranspose_diagonal_mul_self
    (hK.isStrictlyPositiveKernel_normalizedKernel.posDef_kernelWindow i j)
    (hK.posDef_kernelWindow i j) hd
    (kernelWindow_eq_diagonal_mul_normalizedKernel hK.diag_re_pos i j)
  rw [inv_diagonal_ofReal_of_pos hd] at hinv
  simpa [choleskyColSharp_apply, Matrix.diagonal_mul] using
    congrFun (congrFun hinv k) ⟨0, by have := k.2; omega⟩

private lemma szego_general_step {K : ℕ → ℕ → ℂ} (hK : IsStrictlyPositiveKernel K)
    {i j : ℕ} (hij : i < j) (k : Fin (j + 1 - i)) :
    let P_pad : ℂ := if _hk : k.1 = 0 then 0 else choleskyColP hK (i + 1) j ⟨k.1 - 1, by omega⟩
    let Q_pad : ℂ :=
      if hk : k.1 < j - i then choleskyColSharp hK i (j - 1) ⟨k.1, by omega⟩ else 0
    choleskyColP hK i j k = ((1 / schurDefect K i j : ℝ) : ℂ) * P_pad -
      (schurParam K i j / (schurDefect K i j : ℂ)) * Q_pad ∧
    choleskyColSharp hK i j k = -(star (schurParam K i j) / (schurDefect K i j : ℂ)) * P_pad +
      ((1 / schurDefect K i j : ℝ) : ℂ) * Q_pad := by
  intro P_pad Q_pad; let hB := hK.isStrictlyPositiveKernel_normalizedKernel
  obtain ⟨hP, hQ⟩ := szego_normalized_step hB hK.isNormalizedKernel_normalizedKernel hij k
  have hd : schurDefect (normalizedKernel K) i j = schurDefect K i j := by
    simp [schurDefect_def, schurParam_normalizedKernel hK.isPositiveKernel]
  rw [schurParam_normalizedKernel hK.isPositiveKernel, hd] at hP hQ
  have h1 : P_pad = ((Real.sqrt (K (i + k.1) (i + k.1)).re)⁻¹ : ℂ) *
      if _hk : k.1 = 0 then 0 else choleskyColP hB (i + 1) j ⟨k.1 - 1, by omega⟩ := by
    dsimp [P_pad]; split_ifs with hk
    · simp
    · rw [choleskyColP_eq_inv_sqrt hK (i + 1) j ⟨k.1 - 1, by omega⟩]
      dsimp only; rw [show i + 1 + (k.1 - 1) = i + k.1 by omega]
  have h2 : Q_pad = ((Real.sqrt (K (i + k.1) (i + k.1)).re)⁻¹ : ℂ) *
      if hk : k.1 < j - i then choleskyColSharp hB i (j - 1) ⟨k.1, by omega⟩ else 0 := by
    dsimp [Q_pad]; split_ifs with hk
    · exact choleskyColSharp_eq_inv_sqrt hK i (j - 1) ⟨k.1, by omega⟩
    · simp
  exact ⟨by rw [choleskyColP_eq_inv_sqrt hK i j k, hP, h1, h2]; ring,
    by rw [choleskyColSharp_eq_inv_sqrt hK i j k, hQ, h1, h2]; ring⟩

/-- **Constantinescu–Johnson forward Szegő recurrence** for `choleskyColP` (`i < j`). -/
theorem choleskyColP_eq_of_lt {K : ℕ → ℕ → ℂ} (hK : IsStrictlyPositiveKernel K)
    {i j : ℕ} (hij : i < j) (k : Fin (j + 1 - i)) :
    choleskyColP hK i j k = ((1 / schurDefect K i j : ℝ) : ℂ) *
        (if _hk : k.1 = 0 then 0 else choleskyColP hK (i + 1) j ⟨k.1 - 1, by omega⟩) -
      (schurParam K i j / (schurDefect K i j : ℂ)) *
        (if hk : k.1 < j - i then choleskyColSharp hK i (j - 1) ⟨k.1, by omega⟩ else 0) :=
  (szego_general_step hK hij k).1

/-- **Constantinescu–Johnson dual Szegő recurrence** for `choleskyColSharp` (`i < j`). -/
theorem choleskyColSharp_eq_of_lt {K : ℕ → ℕ → ℂ} (hK : IsStrictlyPositiveKernel K)
    {i j : ℕ} (hij : i < j) (k : Fin (j + 1 - i)) :
    choleskyColSharp hK i j k = -(star (schurParam K i j) / (schurDefect K i j : ℂ)) *
        (if _hk : k.1 = 0 then 0 else choleskyColP hK (i + 1) j ⟨k.1 - 1, by omega⟩) +
      ((1 / schurDefect K i j : ℝ) : ℂ) *
        (if hk : k.1 < j - i then choleskyColSharp hK i (j - 1) ⟨k.1, by omega⟩ else 0) :=
  (szego_general_step hK hij k).2

private noncomputable def schurFormula (B : ℕ → ℕ → ℂ) (i j m : ℕ) : ℂ :=
  let M : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun a b ↦ B (i + 1 + a.1) (i + 1 + b.1)
  let x := M.hermitianPseudoInverse *ᵥ fun a : Fin m ↦ B (i + 1 + a.1) i
  let y := M.hermitianPseudoInverse *ᵥ fun a : Fin m ↦ B (i + 1 + a.1) j
  (B i j - star x ⬝ᵥ (M *ᵥ y)) /
    ((Real.sqrt (1 - (star x ⬝ᵥ (M *ᵥ x)).re) : ℂ) *
      (Real.sqrt (1 - (star y ⬝ᵥ (M *ᵥ y)).re) : ℂ))

private lemma schurParam_eq_formula (K : ℕ → ℕ → ℂ) (i j : ℕ) : schurParam K i j =
    if i < j then schurFormula (normalizedKernel K) i j (j - 1 + 1 - (i + 1)) else 0 := by
  rw [schurParam_def]
  split_ifs with hij
  · simp only [schurFormula, kernelWindow_def]
  · rfl

/-- **Toeplitz Schur-parameter shift invariance** (one-step diagonal shift). -/
theorem schurParam_succ_succ_of_shift_invariant {K : ℕ → ℕ → ℂ}
    (hshift : ∀ p q : ℕ, K (p + 1) (q + 1) = K p q) (i j : ℕ) :
    schurParam K (i + 1) (j + 1) = schurParam K i j := by
  have hB : ∀ p q : ℕ, normalizedKernel K (p + 1) (q + 1) = normalizedKernel K p q :=
    fun p q ↦ by simp [normalizedKernel_apply, hshift]
  have haux (m : ℕ) : schurFormula (normalizedKernel K) (i + 1) (j + 1) m =
      schurFormula (normalizedKernel K) i j m := by
    have hM : (Matrix.of fun a b : Fin m ↦
          normalizedKernel K (i + 1 + 1 + a.1) (i + 1 + 1 + b.1)) =
        Matrix.of fun a b : Fin m ↦ normalizedKernel K (i + 1 + a.1) (i + 1 + b.1) := by
      ext a b; simpa [Nat.add_right_comm _ 1] using hB (i + 1 + a.1) (i + 1 + b.1)
    have hu : (fun a : Fin m ↦ normalizedKernel K (i + 1 + 1 + a.1) (i + 1)) =
        fun a ↦ normalizedKernel K (i + 1 + a.1) i := by
      ext a; simpa [Nat.add_right_comm _ 1] using hB (i + 1 + a.1) i
    have hv : (fun a : Fin m ↦ normalizedKernel K (i + 1 + 1 + a.1) (j + 1)) =
        fun a ↦ normalizedKernel K (i + 1 + a.1) j := by
      ext a; simpa [Nat.add_right_comm _ 1] using hB (i + 1 + a.1) j
    dsimp only [schurFormula]; rw [hM, hu, hv, hB i j]
  rw [schurParam_eq_formula, schurParam_eq_formula]; by_cases hij : i < j
  · simp only [Nat.succ_lt_succ hij, hij, ↓reduceIte,
      show (j + 1) - 1 + 1 - (i + 1 + 1) = j - 1 + 1 - (i + 1) by omega, haux]
  · simp [hij]

/-- **Toeplitz Schur-parameter shift reduction**: `schurParam K i j = schurParam K 0 (j - i)`. -/
theorem schurParam_eq_zero_sub_of_shift_invariant {K : ℕ → ℕ → ℂ}
    (hshift : ∀ p q : ℕ, K (p + 1) (q + 1) = K p q) (i j : ℕ) :
    schurParam K i j = schurParam K 0 (j - i) := by
  induction i generalizing j with
  | zero => simp
  | succ i ih => cases j with
    | zero => simp [schurParam_of_le]
    | succ j => rw [schurParam_succ_succ_of_shift_invariant hshift, ih j, Nat.succ_sub_succ]

/-- **Toeplitz persymmetry of Cholesky inverse columns**. -/
theorem choleskyColSharp_eq_star_rev_choleskyColP_of_shift_invariant {K : ℕ → ℕ → ℂ}
    (hK : IsStrictlyPositiveKernel K) (hshift : ∀ p q : ℕ, K (p + 1) (q + 1) = K p q)
    (i j : ℕ) (k : Fin (j + 1 - i)) :
    choleskyColSharp hK i j k = star (choleskyColP hK i j k.rev) := by
  have hij : i ≤ j := by have := k.2; omega
  have hadd : ∀ p q r : ℕ, K (p + r) (q + r) = K p q := fun p q r ↦ by
    induction r with | zero => rfl | succ r ih => rw [← add_assoc, ← add_assoc, hshift, ih]
  let W := kernelWindow K i j
  have hWpersym (a b : Fin (j + 1 - i)) : W a.rev b.rev = star (W a b) := by
    simp only [W, kernelWindow_apply, Fin.val_rev, ← hK.isPositiveKernel.symm (i + b.1) (i + a.1)]
    have heq : (i + (j + 1 - i - (a.1 + 1))) + (i + a.1) =
        (i + b.1) + (i + (j + 1 - i - (b.1 + 1))) := by omega
    rw [← hadd (i + (j + 1 - i - (a.1 + 1))) (i + (j + 1 - i - (b.1 + 1))) (i + a.1),
      ← hadd (i + b.1) (i + a.1) (i + (j + 1 - i - (b.1 + 1))), heq, add_comm (i + a.1) _]
  let hW := hK.posDef_kernelWindow i j; let t : Fin (j + 1 - i) := ⟨j - i, by omega⟩
  let b₀ : Fin (j + 1 - i) := ⟨0, by omega⟩
  obtain ⟨hc, hpt, hpW⟩ := mulVec_choleskyUpper_inv_col_top hW (t := t)
    (fun a ↦ Fin.le_def.mpr (by have := a.2; dsimp [t]; omega))
  let q : Fin (j + 1 - i) → ℂ := fun a ↦ star (choleskyColP hK i j a.rev)
  have hb₀_rev : b₀.rev = t := Fin.ext (by simp [b₀, t, Fin.val_rev]; omega)
  have hqb : q b₀ = (((hW.choleskyUpper t t).re⁻¹ : ℝ) : ℂ) := by
    dsimp [q]; rw [hb₀_rev, choleskyColP_apply]; change star (hW.choleskyUpper⁻¹ t t) = _
    rw [hpt]; simp
  have hqW (a) : (W *ᵥ q) a = if a = b₀ then ((hW.choleskyUpper t t).re : ℂ) else 0 := by
    have hsum : (W *ᵥ q) a = star ((W *ᵥ choleskyColP hK i j) a.rev) := by
      simp only [Matrix.mulVec, dotProduct, q, star_sum, star_mul]
      conv_rhs => rw [← Equiv.sum_comp Fin.revPerm]
      exact Finset.sum_congr rfl fun b _ ↦ by simp [Fin.revPerm, hWpersym a b, mul_comm]
    rw [hsum]; change star ((W *ᵥ fun b ↦ hW.choleskyUpper⁻¹ b t) a.rev) = _; rw [hpW a.rev]
    have hiff : a.rev = t ↔ a = b₀ :=
      hb₀_rev ▸ ⟨fun h ↦ by simpa using congrArg Fin.rev h, congrArg Fin.rev⟩
    simp only [hiff]; split_ifs <;> simp
  exact (congrFun (eq_choleskyLowerFactor_inv_col_bot hW (b₀ := b₀)
    (fun a ↦ Fin.le_def.mpr (Nat.zero_le _)) hc hqb hqW) k).symm

/-- Concrete non-vacuity witness: the normalized first-order Poisson/Toeplitz kernel. -/
theorem isStrictlyPositiveKernel_firstOrderPoisson :
    let γ : ℕ → ℕ → ℂ := fun i j ↦ if j = i + 1 then (2 : ℂ)⁻¹ else 0
    let K := reconstructNormalizedKernel γ
    IsStrictlyPositiveKernel K ∧
      (kernelWindow K 0 1).det.re = 3 / 4 ∧ (kernelWindow K 0 2).det.re = 9 / 16 := by
  intro γ K; obtain ⟨hK, hγ⟩ := isStrictlyPositiveKernel_reconstructNormalizedKernel (γ := γ)
    (fun i j h ↦ by simp [γ, show j ≠ i + 1 by omega])
    (fun i j _ ↦ by dsimp [γ]; split_ifs <;> norm_num)
  change IsStrictlyPositiveKernel K at hK; have hKd : ∀ n, (K n n).re = 1 := fun n ↦ by simp [K]
  have hγn (i j : ℕ) : ‖schurParam K i j‖ = if j = i + 1 then (2 : ℝ)⁻¹ else 0 := by
    rw [hγ i j]; dsimp [γ]; split_ifs <;> norm_num
  have hd0 : (kernelWindow K 0 0).det.re = 1 := by rw [det_kernelWindow_self, hKd 0]
  have hd1 : (kernelWindow K 0 1).det.re = 3 / 4 := by
    have h1 := hK.re_det_kernelWindow_zero_div_pred (n := 1) le_rfl
    rw [Nat.sub_self, hd0, div_one, Finset.prod_range_one, hKd 1, hγn 0 1] at h1
    norm_num at h1; linarith
  have hd2 : (kernelWindow K 0 2).det.re = 9 / 16 := by
    have h2 := hK.re_det_kernelWindow_zero_div_pred (n := 2) (by omega)
    rw [show 2 - 1 = 1 by rfl, hd1, Finset.prod_range_succ, Finset.prod_range_one, hKd 2,
      hγn 0 2, hγn 1 2] at h2
    norm_num at h2; linarith
  exact ⟨hK, hd1, hd2⟩

end PositiveKernel

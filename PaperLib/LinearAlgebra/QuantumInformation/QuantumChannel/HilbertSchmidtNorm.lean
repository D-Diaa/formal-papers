module

public import PaperLib.LinearAlgebra.QuantumInformation.QuantumChannel.Defs
public import TauCeti.Analysis.Matrix.Frobenius

/-!
# Hilbert–Schmidt Norm, Induced $2 \to 2$ Norm, and Adjoint for Quantum Superoperators

Finite-dimensional Hilbert–Schmidt geometry for complex matrices and linear superoperators
$T : M_\alpha(\mathbb{C}) \to M_\beta(\mathbb{C})$ under standard Lean axioms:
1. **Matrix Hilbert–Schmidt norm**: `PaperLib.QuantumChannel.hsNorm`,
   `PaperLib.QuantumChannel.hsNorm_def`, `PaperLib.QuantumChannel.hsNorm_eq_frobenius`,
   `PaperLib.QuantumChannel.hsNorm_sq_eq_sum`, `PaperLib.QuantumChannel.hsNorm_sq_eq_re_trace`,
   `PaperLib.QuantumChannel.hsNorm_eq_sqrt_re_trace`, `PaperLib.QuantumChannel.hsNorm_nonneg`,
   `PaperLib.QuantumChannel.hsNorm_zero`, `PaperLib.QuantumChannel.hsNorm_neg`,
   `PaperLib.QuantumChannel.hsNorm_smul`, `PaperLib.QuantumChannel.hsNorm_add_le`,
   `PaperLib.QuantumChannel.hsNorm_eq_zero_iff`, `PaperLib.QuantumChannel.hsNorm_conjTranspose`,
   `PaperLib.QuantumChannel.hsNorm_single`, Cauchy–Schwarz
   `PaperLib.QuantumChannel.norm_trace_conjTranspose_mul_le`, and variational duality
   `PaperLib.QuantumChannel.hsNorm_le_of_forall_inner_le`,
   `PaperLib.QuantumChannel.hsNorm_eq_sSup_inner`.
2. **Induced Hilbert–Schmidt ($2 \to 2$) superoperator norm**: `PaperLib.QuantumChannel.hsOpNorm`,
   `PaperLib.QuantumChannel.hsOpNorm_def`, `PaperLib.QuantumChannel.bddAbove_hsOpNorm_set`,
   `PaperLib.QuantumChannel.hsOpNorm_nonneg`, `PaperLib.QuantumChannel.hsOpNorm_zero`,
   `PaperLib.QuantumChannel.hsOpNorm_neg`, `PaperLib.QuantumChannel.hsOpNorm_smul`,
   `PaperLib.QuantumChannel.hsOpNorm_add_le`,
   `PaperLib.QuantumChannel.hsNorm_apply_le_hsOpNorm_mul`,
   `PaperLib.QuantumChannel.hsOpNorm_le_iff`, `PaperLib.QuantumChannel.hsOpNorm_comp_le`,
   `PaperLib.QuantumChannel.hsOpNorm_eq_zero_iff`, `PaperLib.QuantumChannel.hsOpNorm_id`, and the
   matrix-unit energy bound `PaperLib.QuantumChannel.sum_hsNorm_sq_single_le`.
3. **Hilbert–Schmidt adjoint**: `PaperLib.QuantumChannel.hsAdjoint`,
   `PaperLib.QuantumChannel.hsAdjoint_def`, `PaperLib.QuantumChannel.hsAdjoint_apply`,
   `PaperLib.QuantumChannel.trace_conjTranspose_hsAdjoint_mul`,
   `PaperLib.QuantumChannel.trace_conjTranspose_mul_hsAdjoint`,
   `PaperLib.QuantumChannel.hsAdjoint_unique`, `PaperLib.QuantumChannel.hsAdjoint_hsAdjoint`,
   algebraic identities (`hsAdjoint_zero`, `hsAdjoint_id`, `hsAdjoint_add`, `hsAdjoint_smul`,
   `hsAdjoint_comp`), adjoint norm invariance `PaperLib.QuantumChannel.hsOpNorm_hsAdjoint`,
   Hermitian-preserving compatibility (`PaperLib.QuantumChannel.IsHermitianPreserving.hsAdjoint`,
   `PaperLib.QuantumChannel.IsHermitianPreserving.trace_hsAdjoint_mul`), and two-sided
   multiplication (`PaperLib.QuantumChannel.leftRightMul`,
   `PaperLib.QuantumChannel.hsAdjoint_leftRightMul`).
-/

public section

noncomputable section

open scoped ComplexConjugate InnerProductSpace Matrix

namespace PaperLib.QuantumChannel

/-! ### Section 1: Matrix Hilbert–Schmidt Norm -/

section HSNorm

private lemma sum_norm_sq_nonneg {α β : Type*} [Fintype α] [Fintype β]
    (X : Matrix α β ℂ) : 0 ≤ ∑ i : α, ∑ j : β, ‖X i j‖ ^ 2 :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The Hilbert–Schmidt (Frobenius) norm $\|X\|_2 = \bigl(\sum_{i,j} |X_{ij}|^2\bigr)^{1/2}$
of a finite-dimensional complex matrix. -/
@[expose] def hsNorm {α β : Type*} [Fintype α] [Fintype β] (X : Matrix α β ℂ) : ℝ :=
  Real.sqrt (∑ i : α, ∑ j : β, ‖X i j‖ ^ 2)

/-- Definitional formula for `PaperLib.QuantumChannel.hsNorm`. -/
theorem hsNorm_def {α β : Type*} [Fintype α] [Fintype β] (X : Matrix α β ℂ) :
    hsNorm X = Real.sqrt (∑ i : α, ∑ j : β, ‖X i j‖ ^ 2) := by
  rfl

/-- `PaperLib.QuantumChannel.hsNorm` agrees with Mathlib's Frobenius norm on complex matrices. -/
theorem hsNorm_eq_frobenius {α β : Type*} [Fintype α] [Fintype β] (X : Matrix α β ℂ) :
    hsNorm X = @Norm.norm (Matrix α β ℂ) Matrix.frobeniusNormedAddCommGroup.toNorm X := by
  open scoped Matrix.Norms.Frobenius in
  rw [hsNorm_def, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp only [Real.rpow_two]

/-- The squared Hilbert–Schmidt norm equals the sum of squared entry magnitudes. -/
theorem hsNorm_sq_eq_sum {α β : Type*} [Fintype α] [Fintype β] (X : Matrix α β ℂ) :
    hsNorm X ^ 2 = ∑ i : α, ∑ j : β, ‖X i j‖ ^ 2 :=
  Real.sq_sqrt (sum_norm_sq_nonneg X)

private lemma trace_conjTranspose_mul_self_eq_ofReal {α β : Type*} [Fintype α] [Fintype β]
    (X : Matrix α β ℂ) : (Xᴴ * X).trace = ((hsNorm X ^ 2 : ℝ) : ℂ) := by
  open scoped Matrix.Norms.Frobenius in
  rw [hsNorm_eq_frobenius, ← Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    inner_self_eq_norm_sq_to_K]
  simp

/-- The Hilbert–Schmidt norm is nonnegative. -/
theorem hsNorm_nonneg {α β : Type*} [Fintype α] [Fintype β] (X : Matrix α β ℂ) :
    0 ≤ hsNorm X :=
  Real.sqrt_nonneg _

/-- The squared Hilbert–Schmidt norm equals $\mathrm{Re}\,\mathrm{tr}(X^* X)$. -/
theorem hsNorm_sq_eq_re_trace {α β : Type*} [Fintype α] [Fintype β] (X : Matrix α β ℂ) :
    hsNorm X ^ 2 = (Xᴴ * X).trace.re := by
  rw [trace_conjTranspose_mul_self_eq_ofReal, Complex.ofReal_re]

/-- The Hilbert–Schmidt norm equals $\sqrt{\mathrm{Re}\,\mathrm{tr}(X^* X)}$. -/
theorem hsNorm_eq_sqrt_re_trace {α β : Type*} [Fintype α] [Fintype β] (X : Matrix α β ℂ) :
    hsNorm X = Real.sqrt ((Xᴴ * X).trace.re) := by
  rw [← hsNorm_sq_eq_re_trace, Real.sqrt_sq (hsNorm_nonneg X)]

/-- The Hilbert–Schmidt norm of the zero matrix is zero. -/
@[simp]
theorem hsNorm_zero {α β : Type*} [Fintype α] [Fintype β] :
    hsNorm (0 : Matrix α β ℂ) = 0 := by
  simp [hsNorm_def]

/-- Negation preserves the Hilbert–Schmidt norm. -/
@[simp]
theorem hsNorm_neg {α β : Type*} [Fintype α] [Fintype β] (X : Matrix α β ℂ) :
    hsNorm (-X) = hsNorm X := by
  simp [hsNorm_def]

/-- Complex homogeneity of the Hilbert–Schmidt norm. -/
@[simp]
theorem hsNorm_smul {α β : Type*} [Fintype α] [Fintype β] (c : ℂ) (X : Matrix α β ℂ) :
    hsNorm (c • X) = ‖c‖ * hsNorm X := by
  open scoped Matrix.Norms.Frobenius in
  rw [hsNorm_eq_frobenius, hsNorm_eq_frobenius, norm_smul]

/-- Triangle inequality for the Hilbert–Schmidt norm. -/
theorem hsNorm_add_le {α β : Type*} [Fintype α] [Fintype β] (X Y : Matrix α β ℂ) :
    hsNorm (X + Y) ≤ hsNorm X + hsNorm Y := by
  open scoped Matrix.Norms.Frobenius in
  simpa only [hsNorm_eq_frobenius] using norm_add_le X Y

/-- A matrix has zero Hilbert–Schmidt norm if and only if it is the zero matrix. -/
@[simp]
theorem hsNorm_eq_zero_iff {α β : Type*} [Fintype α] [Fintype β] (X : Matrix α β ℂ) :
    hsNorm X = 0 ↔ X = 0 := by
  open scoped Matrix.Norms.Frobenius in
  simpa only [hsNorm_eq_frobenius] using norm_eq_zero (a := X)

/-- Conjugate transposition preserves the Hilbert–Schmidt norm. -/
@[simp]
theorem hsNorm_conjTranspose {α β : Type*} [Fintype α] [Fintype β] (X : Matrix α β ℂ) :
    hsNorm Xᴴ = hsNorm X := by
  rw [hsNorm_def, hsNorm_def, Finset.sum_comm]
  simp [Matrix.conjTranspose_apply]

/-- The Hilbert–Schmidt norm of a single-entry matrix `Matrix.single i j c` is `‖c‖`. -/
@[simp]
theorem hsNorm_single {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (i : α) (j : β) (c : ℂ) : hsNorm (Matrix.single i j c) = ‖c‖ := by
  rw [hsNorm_def]
  have hsum : ∑ a : α, ∑ b : β, ‖Matrix.single i j c a b‖ ^ 2 = ‖c‖ ^ 2 := by
    rw [Finset.sum_eq_single i _ (fun h ↦ False.elim (h (Finset.mem_univ i)))]
    · rw [Finset.sum_eq_single j _ (fun h ↦ False.elim (h (Finset.mem_univ j)))]
      · simp
      · intro b _ hb
        rw [Matrix.single_apply_of_col_ne _ _ hb.symm]
        simp
    · intro a _ ha
      exact Finset.sum_eq_zero fun b _ ↦ by
        rw [Matrix.single_apply_of_row_ne ha.symm]
        simp
  rw [hsum, Real.sqrt_sq (norm_nonneg c)]

/-- Cauchy–Schwarz inequality for the Hilbert–Schmidt inner product:
$|\mathrm{tr}(X^* Y)| \le \|X\|_2 \|Y\|_2$. -/
theorem norm_trace_conjTranspose_mul_le {α β : Type*} [Fintype α] [Fintype β]
    (X Y : Matrix α β ℂ) : ‖(Xᴴ * Y).trace‖ ≤ hsNorm X * hsNorm Y := by
  open scoped Matrix.Norms.Frobenius in
  rw [hsNorm_eq_frobenius, hsNorm_eq_frobenius, ← Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
  exact norm_inner_le_norm X Y

/-- Dual characterization bound: if $|\mathrm{tr}(Y^* X)| \le C \|Y\|_2$ for all $Y$ with
$C \ge 0$, then $\|X\|_2 \le C$. -/
theorem hsNorm_le_of_forall_inner_le {α β : Type*} [Fintype α] [Fintype β]
    {X : Matrix α β ℂ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ Y : Matrix α β ℂ, ‖(Yᴴ * X).trace‖ ≤ C * hsNorm Y) : hsNorm X ≤ C := by
  by_cases hX : X = 0
  · simpa [hX] using hC
  · have hpos : 0 < hsNorm X :=
      lt_of_le_of_ne (hsNorm_nonneg X) (Ne.symm ((hsNorm_eq_zero_iff X).not.mpr hX))
    have hXle := h X
    rw [trace_conjTranspose_mul_self_eq_ofReal, Complex.norm_real,
      Real.norm_of_nonneg (sq_nonneg _), sq] at hXle
    exact le_of_mul_le_mul_right hXle hpos

/-- Variational formula for the Hilbert–Schmidt norm over the unit Hilbert–Schmidt ball. -/
theorem hsNorm_eq_sSup_inner {α β : Type*} [Fintype α] [Fintype β] (X : Matrix α β ℂ) :
    hsNorm X =
      sSup {r : ℝ | ∃ Y : Matrix α β ℂ, hsNorm Y ≤ 1 ∧ r = ‖(Yᴴ * X).trace‖} := by
  set S : Set ℝ := {r : ℝ | ∃ Y : Matrix α β ℂ, hsNorm Y ≤ 1 ∧ r = ‖(Yᴴ * X).trace‖}
  have hne : S.Nonempty := ⟨0, 0, by simp, by simp⟩
  have hbdd : BddAbove S := by
    refine ⟨hsNorm X, ?_⟩
    rintro _ ⟨Y, hY, rfl⟩
    calc
      ‖(Yᴴ * X).trace‖ ≤ hsNorm Y * hsNorm X := norm_trace_conjTranspose_mul_le Y X
      _ ≤ 1 * hsNorm X := mul_le_mul_of_nonneg_right hY (hsNorm_nonneg X)
      _ = hsNorm X := one_mul _
  refine le_antisymm ?_ (csSup_le hne ?_)
  · by_cases hX : X = 0
    · simp only [hX, hsNorm_zero]
      exact le_csSup hbdd ⟨0, by simp, by simp⟩
    · have hpos : 0 < hsNorm X :=
        lt_of_le_of_ne (hsNorm_nonneg X) (Ne.symm ((hsNorm_eq_zero_iff X).not.mpr hX))
      let Y : Matrix α β ℂ := ((hsNorm X : ℂ)⁻¹) • X
      have hY : hsNorm Y ≤ 1 := by
        simp [Y, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
      have hval : hsNorm X = ‖(Yᴴ * X).trace‖ := by
        have hYmul : Yᴴ * X = ((hsNorm X : ℂ)⁻¹) • (Xᴴ * X) := by
          simp [Y, Matrix.conjTranspose_smul, Matrix.smul_mul]
        rw [hYmul, Matrix.trace_smul, smul_eq_mul, trace_conjTranspose_mul_self_eq_ofReal,
          norm_mul, norm_inv, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg hpos.le, Real.norm_of_nonneg (sq_nonneg _), sq,
          ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
      exact le_csSup hbdd ⟨Y, hY, hval⟩
  · rintro _ ⟨Y, hY, rfl⟩
    calc
      ‖(Yᴴ * X).trace‖ ≤ hsNorm Y * hsNorm X := norm_trace_conjTranspose_mul_le Y X
      _ ≤ 1 * hsNorm X := mul_le_mul_of_nonneg_right hY (hsNorm_nonneg X)
      _ = hsNorm X := one_mul _

end HSNorm

/-! ### Section 2: Induced Hilbert–Schmidt (`2 → 2`) Superoperator Norm -/

section HSOpNorm

private lemma hsNorm_sum_le {ι α β : Type*} [Fintype α] [Fintype β]
    (s : Finset ι) (f : ι → Matrix α β ℂ) :
    hsNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, hsNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (hsNorm_add_le _ _).trans (add_le_add_right ih _)

private lemma norm_apply_le_hsNorm {α β : Type*} [Fintype α] [Fintype β]
    (X : Matrix α β ℂ) (i : α) (j : β) : ‖X i j‖ ≤ hsNorm X := by
  open scoped Matrix.Norms.Frobenius in
  rw [hsNorm_eq_frobenius]
  exact Matrix.norm_apply_le_frobenius_norm X i j

private lemma matrix_eq_sum_single {α : Type*} [Fintype α] [DecidableEq α]
    (X : Matrix α α ℂ) : X = ∑ i : α, ∑ j : α, X i j • Matrix.single i j (1 : ℂ) := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single a _ (fun h ↦ False.elim (h (Finset.mem_univ a)))]
  · rw [Finset.sum_eq_single b _ (fun h ↦ False.elim (h (Finset.mem_univ b)))]
    · simp
    · intro j _ hj
      rw [Matrix.single_apply_of_col_ne _ _ hj, mul_zero]
  · intro i _ hi
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [Matrix.single_apply_of_row_ne hi, mul_zero]

/-- The induced Hilbert–Schmidt ($2 \to 2$) superoperator norm
$\|T\|_{2 \to 2} = \sup_{\|X\|_2 \le 1} \|T(X)\|_2$. -/
@[expose] def hsOpNorm {α β : Type*} [Fintype α] [Fintype β]
    (T : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) : ℝ :=
  sSup {r : ℝ | ∃ X : Matrix α α ℂ, hsNorm X ≤ 1 ∧ r = hsNorm (T X)}

/-- Definitional formula for `PaperLib.QuantumChannel.hsOpNorm`. -/
theorem hsOpNorm_def {α β : Type*} [Fintype α] [Fintype β]
    (T : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) :
    hsOpNorm T = sSup {r : ℝ | ∃ X : Matrix α α ℂ, hsNorm X ≤ 1 ∧ r = hsNorm (T X)} := by
  rfl

/-- The defining set of `PaperLib.QuantumChannel.hsOpNorm` is bounded above. -/
theorem bddAbove_hsOpNorm_set {α β : Type*} [Fintype α] [Fintype β]
    (T : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) :
    BddAbove {r : ℝ | ∃ X : Matrix α α ℂ, hsNorm X ≤ 1 ∧ r = hsNorm (T X)} := by
  classical
  refine ⟨∑ i : α, ∑ j : α, hsNorm (T (Matrix.single i j (1 : ℂ))), ?_⟩
  rintro _ ⟨X, hX, rfl⟩
  have hdecomp : T X = ∑ i : α, ∑ j : α, X i j • T (Matrix.single i j (1 : ℂ)) := by
    conv_lhs => rw [matrix_eq_sum_single X]
    simp only [map_sum, map_smul]
  rw [hdecomp]
  refine (hsNorm_sum_le Finset.univ _).trans ?_
  refine Finset.sum_le_sum fun i _ ↦ (hsNorm_sum_le Finset.univ _).trans ?_
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [hsNorm_smul]
  have hij : ‖X i j‖ ≤ 1 := (norm_apply_le_hsNorm X i j).trans hX
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hij (hsNorm_nonneg _)

/-- The induced Hilbert–Schmidt superoperator norm is nonnegative. -/
theorem hsOpNorm_nonneg {α β : Type*} [Fintype α] [Fintype β]
    (T : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) : 0 ≤ hsOpNorm T :=
  le_csSup (bddAbove_hsOpNorm_set T) ⟨0, by simp, by simp⟩

/-- Operator-norm bound $\|T(X)\|_2 \le \|T\|_{2 \to 2} \|X\|_2$. -/
theorem hsNorm_apply_le_hsOpNorm_mul {α β : Type*} [Fintype α] [Fintype β]
    (T : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) (X : Matrix α α ℂ) :
    hsNorm (T X) ≤ hsOpNorm T * hsNorm X := by
  by_cases hX : X = 0
  · simp [hX]
  · have hpos : 0 < hsNorm X :=
      lt_of_le_of_ne (hsNorm_nonneg X) (Ne.symm ((hsNorm_eq_zero_iff X).not.mpr hX))
    let Y : Matrix α α ℂ := ((hsNorm X : ℂ)⁻¹) • X
    have hY : hsNorm Y ≤ 1 := by
      simp [Y, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
    have hle : hsNorm (T Y) ≤ hsOpNorm T :=
      le_csSup (bddAbove_hsOpNorm_set T) ⟨Y, hY, rfl⟩
    have hTY : hsNorm (T Y) = (hsNorm X)⁻¹ * hsNorm (T X) := by
      simp [Y, map_smul, hsNorm_smul, Real.norm_of_nonneg hpos.le]
    rw [hTY] at hle
    have hmul := mul_le_mul_of_nonneg_right hle hpos.le
    simpa [mul_comm, ← mul_assoc, mul_inv_cancel₀ hpos.ne'] using hmul

/-- Characterization of upper bounds on `PaperLib.QuantumChannel.hsOpNorm`. -/
theorem hsOpNorm_le_iff {α β : Type*} [Fintype α] [Fintype β]
    {T : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ} {C : ℝ} (hC : 0 ≤ C) :
    hsOpNorm T ≤ C ↔ ∀ X : Matrix α α ℂ, hsNorm (T X) ≤ C * hsNorm X := by
  constructor
  · intro hT X
    exact (hsNorm_apply_le_hsOpNorm_mul T X).trans
      (mul_le_mul_of_nonneg_right hT (hsNorm_nonneg X))
  · intro h
    refine csSup_le ⟨0, 0, by simp, by simp⟩ ?_
    rintro _ ⟨X, hX, rfl⟩
    exact (h X).trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hX hC)

/-- The induced Hilbert–Schmidt norm of the zero superoperator is zero. -/
@[simp]
theorem hsOpNorm_zero {α β : Type*} [Fintype α] [Fintype β] :
    hsOpNorm (0 : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) = 0 :=
  le_antisymm ((hsOpNorm_le_iff le_rfl).mpr fun _ ↦ by simp) (hsOpNorm_nonneg _)

/-- Negation preserves the induced Hilbert–Schmidt superoperator norm. -/
@[simp]
theorem hsOpNorm_neg {α β : Type*} [Fintype α] [Fintype β]
    (T : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) : hsOpNorm (-T) = hsOpNorm T := by
  simp [hsOpNorm_def]

/-- Complex homogeneity of the induced Hilbert–Schmidt superoperator norm. -/
@[simp]
theorem hsOpNorm_smul {α β : Type*} [Fintype α] [Fintype β]
    (c : ℂ) (T : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) :
    hsOpNorm (c • T) = ‖c‖ * hsOpNorm T := by
  refine le_antisymm ?_ ?_
  · refine (hsOpNorm_le_iff (mul_nonneg (norm_nonneg c) (hsOpNorm_nonneg T))).mpr fun X ↦ ?_
    rw [LinearMap.smul_apply, hsNorm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hsNorm_apply_le_hsOpNorm_mul T X) (norm_nonneg c)
  · by_cases hc : c = 0
    · simp [hc]
    · have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
      have hT : hsOpNorm T ≤ ‖c‖⁻¹ * hsOpNorm (c • T) := by
        refine (hsOpNorm_le_iff (mul_nonneg (inv_nonneg.mpr hcpos.le) (hsOpNorm_nonneg _))).mpr
          fun X ↦ ?_
        have hstep : hsNorm (T X) = ‖c‖⁻¹ * hsNorm ((c • T) X) := by
          rw [LinearMap.smul_apply, hsNorm_smul, ← mul_assoc, inv_mul_cancel₀ hcpos.ne', one_mul]
        rw [hstep, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hsNorm_apply_le_hsOpNorm_mul (c • T) X)
          (inv_nonneg.mpr hcpos.le)
      have hmul := mul_le_mul_of_nonneg_left hT hcpos.le
      simpa [← mul_assoc, mul_inv_cancel₀ hcpos.ne'] using hmul

/-- Triangle inequality for the induced Hilbert–Schmidt superoperator norm. -/
theorem hsOpNorm_add_le {α β : Type*} [Fintype α] [Fintype β]
    (S T : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) :
    hsOpNorm (S + T) ≤ hsOpNorm S + hsOpNorm T := by
  refine (hsOpNorm_le_iff (add_nonneg (hsOpNorm_nonneg S) (hsOpNorm_nonneg T))).mpr fun X ↦ ?_
  rw [LinearMap.add_apply, add_mul]
  exact (hsNorm_add_le _ _).trans
    (add_le_add (hsNorm_apply_le_hsOpNorm_mul S X) (hsNorm_apply_le_hsOpNorm_mul T X))

/-- Submultiplicativity of the induced Hilbert–Schmidt superoperator norm under composition. -/
theorem hsOpNorm_comp_le {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (S : Matrix β β ℂ →ₗ[ℂ] Matrix γ γ ℂ) (T : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) :
    hsOpNorm (S.comp T) ≤ hsOpNorm S * hsOpNorm T := by
  refine (hsOpNorm_le_iff (mul_nonneg (hsOpNorm_nonneg S) (hsOpNorm_nonneg T))).mpr fun X ↦ ?_
  rw [LinearMap.comp_apply, mul_assoc]
  exact (hsNorm_apply_le_hsOpNorm_mul S (T X)).trans
    (mul_le_mul_of_nonneg_left (hsNorm_apply_le_hsOpNorm_mul T X) (hsOpNorm_nonneg S))

/-- A superoperator has zero induced Hilbert–Schmidt norm if and only if it is zero. -/
@[simp]
theorem hsOpNorm_eq_zero_iff {α β : Type*} [Fintype α] [Fintype β]
    (T : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) : hsOpNorm T = 0 ↔ T = 0 := by
  constructor
  · intro h
    ext X i j
    have hle : hsNorm (T X) ≤ 0 := by
      simpa [h] using hsNorm_apply_le_hsOpNorm_mul T X
    have hTX : T X = 0 :=
      (hsNorm_eq_zero_iff (T X)).mp (le_antisymm hle (hsNorm_nonneg _))
    simp [hTX]
  · rintro rfl
    exact hsOpNorm_zero

/-- The identity superoperator on a nonempty matrix algebra has induced Hilbert–Schmidt norm 1. -/
theorem hsOpNorm_id {α : Type*} [Fintype α] [Nonempty α] :
    hsOpNorm (LinearMap.id : Matrix α α ℂ →ₗ[ℂ] Matrix α α ℂ) = 1 := by
  classical
  refine le_antisymm ((hsOpNorm_le_iff zero_le_one).mpr fun X ↦ by simp) ?_
  obtain ⟨a⟩ := ‹Nonempty α›
  refine le_csSup (bddAbove_hsOpNorm_set _) ⟨Matrix.single a a (1 : ℂ), ?_, ?_⟩ <;> simp

/-- Sum-of-squares bound on the images of standard matrix units:
$\sum_{i,j} \|T(E_{ij})\|_2^2 \le |\alpha|^2 \|T\|_{2 \to 2}^2$. -/
theorem sum_hsNorm_sq_single_le {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (T : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) :
    ∑ i : α, ∑ j : α, hsNorm (T (Matrix.single i j (1 : ℂ))) ^ 2 ≤
      (Fintype.card α : ℝ) ^ 2 * hsOpNorm T ^ 2 := by
  have hterm : ∀ i j : α,
      hsNorm (T (Matrix.single i j (1 : ℂ))) ^ 2 ≤ hsOpNorm T ^ 2 := fun i j ↦ by
    have h1 : hsNorm (T (Matrix.single i j (1 : ℂ))) ≤ hsOpNorm T := by
      simpa [hsNorm_single] using hsNorm_apply_le_hsOpNorm_mul T (Matrix.single i j (1 : ℂ))
    exact pow_le_pow_left₀ (hsNorm_nonneg _) h1 2
  calc
    ∑ i : α, ∑ j : α, hsNorm (T (Matrix.single i j (1 : ℂ))) ^ 2
        ≤ ∑ _i : α, ∑ _j : α, hsOpNorm T ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
    _ = (Fintype.card α : ℝ) ^ 2 * hsOpNorm T ^ 2 := by
      simp [sq, mul_assoc]

end HSOpNorm

/-! ### Section 3: Hilbert–Schmidt Adjoint -/

section HSAdjoint

private lemma trace_conjTranspose_eq_star_trace {α : Type*} [Fintype α]
    (M : Matrix α α ℂ) : Mᴴ.trace = star M.trace := by
  simp [Matrix.trace, Matrix.conjTranspose_apply]

/-- The Hilbert–Schmidt adjoint $T^\dagger : M_\beta(\mathbb{C}) \to M_\alpha(\mathbb{C})$ of a
linear superoperator $T : M_\alpha(\mathbb{C}) \to M_\beta(\mathbb{C})$, characterized by
$\mathrm{tr}((T^\dagger(Y))^* X) = \mathrm{tr}(Y^* T(X))$. -/
@[expose] def hsAdjoint {α β : Type*} [Fintype β] [DecidableEq α]
    (T : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) : Matrix β β ℂ →ₗ[ℂ] Matrix α α ℂ where
  toFun Y := Matrix.of fun i j ↦ ((T (Matrix.single i j (1 : ℂ)))ᴴ * Y).trace
  map_add' Y₁ Y₂ := by
    ext i j
    simp [Matrix.mul_add]
  map_smul' c Y := by
    ext i j
    simp [Matrix.mul_smul]

/-- Explicit matrix formula for `PaperLib.QuantumChannel.hsAdjoint`. -/
theorem hsAdjoint_def {α β : Type*} [Fintype β] [DecidableEq α]
    (T : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) (Y : Matrix β β ℂ) :
    hsAdjoint T Y = Matrix.of fun i j ↦ ((T (Matrix.single i j (1 : ℂ)))ᴴ * Y).trace := by
  rfl

/-- Entrywise evaluation of `PaperLib.QuantumChannel.hsAdjoint`. -/
@[simp, grind =]
theorem hsAdjoint_apply {α β : Type*} [Fintype β] [DecidableEq α]
    (T : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) (Y : Matrix β β ℂ) (i j : α) :
    hsAdjoint T Y i j = ((T (Matrix.single i j (1 : ℂ)))ᴴ * Y).trace := by
  rfl

/-- Defining Hilbert–Schmidt adjoint identity:
$\mathrm{tr}((T^\dagger(Y))^* X) = \mathrm{tr}(Y^* T(X))$. -/
theorem trace_conjTranspose_hsAdjoint_mul {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (T : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) (Y : Matrix β β ℂ) (X : Matrix α α ℂ) :
    ((hsAdjoint T Y)ᴴ * X).trace = (Yᴴ * T X).trace := by
  have h1 : ((hsAdjoint T Y)ᴴ * X).trace =
      ∑ i : α, ∑ j : α, star (hsAdjoint T Y i j) * X i j := by
    open scoped Matrix.Norms.Frobenius in
    rw [← Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.frobenius_inner_eq_sum_conj_mul]
    rfl
  rw [h1]
  have hterm : ∀ i j : α,
      star (hsAdjoint T Y i j) * X i j =
        X i j * (Yᴴ * T (Matrix.single i j (1 : ℂ))).trace := fun i j ↦ by
    rw [hsAdjoint_apply, ← trace_conjTranspose_eq_star_trace, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, mul_comm]
  simp_rw [hterm]
  conv_rhs => rw [matrix_eq_sum_single X]
  simp only [map_sum, map_smul, Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum,
    Matrix.trace_smul, smul_eq_mul]

/-- Conjugate form of the Hilbert–Schmidt adjoint identity:
$\mathrm{tr}(X^* T^\dagger(Y)) = \mathrm{tr}((T(X))^* Y)$. -/
theorem trace_conjTranspose_mul_hsAdjoint {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (T : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) (X : Matrix α α ℂ) (Y : Matrix β β ℂ) :
    (Xᴴ * hsAdjoint T Y).trace = ((T X)ᴴ * Y).trace := by
  have h := congrArg star (trace_conjTranspose_hsAdjoint_mul T Y X)
  simpa only [← trace_conjTranspose_eq_star_trace, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose] using h

/-- Uniqueness of the Hilbert–Schmidt adjoint. -/
theorem hsAdjoint_unique {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    {T : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ} {S : Matrix β β ℂ →ₗ[ℂ] Matrix α α ℂ}
    (hS : ∀ (X : Matrix α α ℂ) (Y : Matrix β β ℂ),
      ((S Y)ᴴ * X).trace = (Yᴴ * T X).trace) : S = hsAdjoint T := by
  ext Y i j
  have h1 : ((S Y)ᴴ * Matrix.single i j (1 : ℂ)).trace = star (S Y i j) := by
    open scoped Matrix.Norms.Frobenius in
    rw [← Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.frobenius_inner_eq_sum_conj_mul]
    rw [Finset.sum_eq_single i _ (fun h ↦ False.elim (h (Finset.mem_univ i)))]
    · rw [Finset.sum_eq_single j _ (fun h ↦ False.elim (h (Finset.mem_univ j)))]
      · simp
      · intro b _ hb
        rw [Matrix.single_apply_of_col_ne _ _ hb.symm, mul_zero]
    · intro a _ ha
      exact Finset.sum_eq_zero fun b _ ↦ by
        rw [Matrix.single_apply_of_row_ne ha.symm, mul_zero]
  have h2 := hS (Matrix.single i j (1 : ℂ)) Y
  rw [h1] at h2
  have h3 := congrArg star h2
  simpa [hsAdjoint_apply, ← trace_conjTranspose_eq_star_trace, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose] using h3

/-- The Hilbert–Schmidt adjoint is involutive: $(T^\dagger)^\dagger = T$. -/
@[simp]
theorem hsAdjoint_hsAdjoint {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (T : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) : hsAdjoint (hsAdjoint T) = T :=
  (hsAdjoint_unique fun Y X ↦ (trace_conjTranspose_mul_hsAdjoint T X Y).symm).symm

/-- The Hilbert–Schmidt adjoint of the zero superoperator is zero. -/
@[simp]
theorem hsAdjoint_zero {α β : Type*} [Fintype β] [DecidableEq α] :
    hsAdjoint (0 : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) = 0 := by
  ext Y i j
  simp

/-- The Hilbert–Schmidt adjoint of the identity superoperator is the identity. -/
@[simp]
theorem hsAdjoint_id {α : Type*} [Fintype α] [DecidableEq α] :
    hsAdjoint (LinearMap.id : Matrix α α ℂ →ₗ[ℂ] Matrix α α ℂ) = LinearMap.id :=
  (hsAdjoint_unique fun _ _ ↦ by simp only [LinearMap.id_apply]).symm

/-- Additivity of the Hilbert–Schmidt adjoint. -/
@[simp]
theorem hsAdjoint_add {α β : Type*} [Fintype β] [DecidableEq α]
    (S T : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) :
    hsAdjoint (S + T) = hsAdjoint S + hsAdjoint T := by
  ext Y i j
  simp [Matrix.add_mul]

/-- Conjugate-linearity of the Hilbert–Schmidt adjoint. -/
@[simp]
theorem hsAdjoint_smul {α β : Type*} [Fintype β] [DecidableEq α]
    (c : ℂ) (T : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) :
    hsAdjoint (c • T) = star c • hsAdjoint T := by
  ext Y i j
  simp [Matrix.conjTranspose_smul, Matrix.smul_mul]

/-- Contravariance of the Hilbert–Schmidt adjoint under composition. -/
theorem hsAdjoint_comp {α β γ : Type*} [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β]
    (S : Matrix β β ℂ →ₗ[ℂ] Matrix γ γ ℂ) (T : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) :
    hsAdjoint (S.comp T) = (hsAdjoint T).comp (hsAdjoint S) := by
  ext Z i j
  simp only [hsAdjoint_apply, LinearMap.comp_apply]
  exact (trace_conjTranspose_mul_hsAdjoint S (T (Matrix.single i j (1 : ℂ))) Z).symm

private lemma hsOpNorm_hsAdjoint_le {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (T : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) : hsOpNorm (hsAdjoint T) ≤ hsOpNorm T := by
  refine (hsOpNorm_le_iff (hsOpNorm_nonneg T)).mpr fun Y ↦ ?_
  refine hsNorm_le_of_forall_inner_le (mul_nonneg (hsOpNorm_nonneg T) (hsNorm_nonneg Y)) fun X ↦ ?_
  rw [trace_conjTranspose_mul_hsAdjoint]
  calc
    ‖((T X)ᴴ * Y).trace‖ ≤ hsNorm (T X) * hsNorm Y := norm_trace_conjTranspose_mul_le (T X) Y
    _ ≤ (hsOpNorm T * hsNorm X) * hsNorm Y :=
      mul_le_mul_of_nonneg_right (hsNorm_apply_le_hsOpNorm_mul T X) (hsNorm_nonneg Y)
    _ = hsOpNorm T * hsNorm Y * hsNorm X := by ring

/-- Invariance of the induced Hilbert–Schmidt superoperator norm under taking the adjoint:
$\|T^\dagger\|_{2 \to 2} = \|T\|_{2 \to 2}$. -/
@[simp]
theorem hsOpNorm_hsAdjoint {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (T : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) : hsOpNorm (hsAdjoint T) = hsOpNorm T := by
  classical
  refine le_antisymm (hsOpNorm_hsAdjoint_le T) ?_
  simpa [hsAdjoint_hsAdjoint] using hsOpNorm_hsAdjoint_le (hsAdjoint T)

/-- The Hilbert–Schmidt adjoint of a Hermitian-preserving superoperator is Hermitian-preserving. -/
theorem IsHermitianPreserving.hsAdjoint {α β : Type*} [Fintype β] [DecidableEq α]
    {T : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ} (hT : IsHermitianPreserving T) :
    IsHermitianPreserving (PaperLib.QuantumChannel.hsAdjoint T) := by
  rw [isHermitianPreserving_iff_map_conjTranspose]
  intro Y
  ext i j
  have hsingle : (Matrix.single i j (1 : ℂ))ᴴ = Matrix.single j i (1 : ℂ) := by
    ext a b
    simp [Matrix.conjTranspose_apply, Matrix.single, and_comm]
  rw [hsAdjoint_apply, Matrix.conjTranspose_apply, hsAdjoint_apply,
    ← trace_conjTranspose_eq_star_trace, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm,
    ← hT.map_conjTranspose, hsingle]

/-- For a Hermitian-preserving superoperator, the Hilbert–Schmidt adjoint satisfies the unstarred
trace duality $\mathrm{tr}(T^\dagger(Y) X) = \mathrm{tr}(Y T(X))$. -/
theorem IsHermitianPreserving.trace_hsAdjoint_mul {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] {T : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ} (hT : IsHermitianPreserving T)
    (Y : Matrix β β ℂ) (X : Matrix α α ℂ) :
    (PaperLib.QuantumChannel.hsAdjoint T Y * X).trace = (Y * T X).trace := by
  have h := trace_conjTranspose_hsAdjoint_mul T Yᴴ X
  rw [hT.hsAdjoint.map_conjTranspose, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_conjTranspose] at h
  exact h

/-- Two-sided matrix multiplication superoperator $X \mapsto A X B$. -/
@[expose] def leftRightMul {α β : Type*} [Fintype α]
    (A : Matrix β α ℂ) (B : Matrix α β ℂ) : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ where
  toFun X := A * X * B
  map_add' X Y := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by simp [Matrix.mul_smul, Matrix.smul_mul]

/-- Definitional formula for `PaperLib.QuantumChannel.leftRightMul`. -/
theorem leftRightMul_def {α β : Type*} [Fintype α]
    (A : Matrix β α ℂ) (B : Matrix α β ℂ) (X : Matrix α α ℂ) :
    leftRightMul A B X = A * X * B := by
  rfl

/-- Evaluation of `PaperLib.QuantumChannel.leftRightMul`. -/
@[simp, grind =]
theorem leftRightMul_apply {α β : Type*} [Fintype α]
    (A : Matrix β α ℂ) (B : Matrix α β ℂ) (X : Matrix α α ℂ) :
    leftRightMul A B X = A * X * B := by
  rfl

/-- The Hilbert–Schmidt adjoint of $X \mapsto A X B$ is $Y \mapsto A^* Y B^*$. -/
theorem hsAdjoint_leftRightMul {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (A : Matrix β α ℂ) (B : Matrix α β ℂ) :
    hsAdjoint (leftRightMul A B) = leftRightMul Aᴴ Bᴴ := by
  refine (hsAdjoint_unique fun X Y ↦ ?_).symm
  simp only [leftRightMul_apply, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc]

end HSAdjoint

/-! ### Section 4: Concrete `Fin 2` Witness -/

section Witness

/-- Concrete non-degenerate `Fin 2` witness exercising `hsNorm`, `hsOpNorm`, `hsAdjoint`, and
`leftRightMul` on a non-self-adjoint superoperator. -/
private lemma fin_two_hs_witness :
    let E : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 1 1
    let T : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ := leftRightMul E 1
    hsNorm (1 : Matrix (Fin 2) (Fin 2) ℂ) = Real.sqrt 2 ∧
      hsOpNorm T = 1 ∧
      hsOpNorm (hsAdjoint T) = 1 ∧
      hsAdjoint T ≠ T := by
  intro E T
  have h1 : hsNorm (1 : Matrix (Fin 2) (Fin 2) ℂ) = Real.sqrt 2 := by
    rw [hsNorm_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    norm_num
  have hT_le : hsOpNorm T ≤ 1 := by
    refine (hsOpNorm_le_iff zero_le_one).mpr fun X ↦ ?_
    rw [one_mul]
    have hsq : hsNorm (T X) ^ 2 ≤ hsNorm X ^ 2 := by
      rw [hsNorm_sq_eq_sum, hsNorm_sq_eq_sum]
      simp only [T, leftRightMul_apply, Matrix.mul_one]
      have hmul : ∀ j : Fin 2, (E * X) 0 j = X 1 j ∧ (E * X) 1 j = 0 := fun j ↦ by
        simp [E, Matrix.mul_apply, Fin.sum_univ_two]
      rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
        Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [(hmul 0).1, (hmul 0).2, (hmul 1).1, (hmul 1).2, norm_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      linarith [sq_nonneg ‖X 0 0‖, sq_nonneg ‖X 0 1‖]
    nlinarith [hsNorm_nonneg (T X), hsNorm_nonneg X]
  have hT_ge : 1 ≤ hsOpNorm T := by
    let X₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℂ)
    have hX : hsNorm X₀ ≤ 1 := by simp [X₀]
    have hTX : T X₀ = Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [T, E, X₀, Matrix.mul_apply, Fin.sum_univ_two]
    refine le_csSup (bddAbove_hsOpNorm_set T) ⟨X₀, hX, ?_⟩
    rw [hTX]
    simp
  have hT_norm : hsOpNorm T = 1 := le_antisymm hT_le hT_ge
  have hne : hsAdjoint T ≠ T := by
    intro hEq
    have hval := congrArg (fun S ↦ S (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 1) hEq
    have hadj : hsAdjoint T = leftRightMul Eᴴ 1 := by
      simpa [T] using hsAdjoint_leftRightMul E (1 : Matrix (Fin 2) (Fin 2) ℂ)
    rw [hadj] at hval
    simp [T, E] at hval
  exact ⟨h1, hT_norm, by rw [hsOpNorm_hsAdjoint, hT_norm], hne⟩

end Witness

end PaperLib.QuantumChannel

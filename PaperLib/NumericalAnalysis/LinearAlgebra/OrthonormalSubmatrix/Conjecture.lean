module

public import PaperLib.NumericalAnalysis.LinearAlgebra.OrthonormalSubmatrix.Basic

/-!
# The Goreinov–Tyrtyshnikov–Zamarashkin Orthonormal Submatrix Conjecture

This module defines the open Goreinov–Tyrtyshnikov–Zamarashkin (1997) conjecture on well-conditioned
`k × k` submatrices of real `n × k` orthonormal-column matrices, together with its fixed-dimension
predicate `PaperLib.Matrix.GoreinovTyrtyshnikovZamarashkinFor`, singular-value, unordered-injective,
and smallest-Gram-eigenvalue reformulations, unconditional base cases (`k = n` and `k = 1`), and
explicit `k = 1` (`n ≥ 1`) strict-inequality sharpness counterexamples showing that the `√n` bound
cannot be tightened uniformly.

## Main definitions

- `PaperLib.Matrix.GoreinovTyrtyshnikovZamarashkinFor`: fixed-dimension `(n, k)` predicate asserting
  that every `A : Matrix (Fin n) (Fin k) ℝ` with `Aᵀ * A = 1` admits an order-preserving `k`-row
  selection `r : Fin k ↪o Fin n` such that `IsUnit (A.submatrix r id)` and
  `‖(A.submatrix r id)⁻¹‖ ≤ Real.sqrt n`.
- `PaperLib.Matrix.GoreinovTyrtyshnikovZamarashkinConjecture`: universal open conjecture for all
  `1 < k < n`.

## Main results

- `PaperLib.Matrix.goreinovTyrtyshnikovZamarashkinFor_def`,
  `PaperLib.Matrix.goreinovTyrtyshnikovZamarashkinConjecture_def`,
  `PaperLib.Matrix.goreinovTyrtyshnikovZamarashkinConjecture_iff`: definitional and logical
  unfoldings.
- `PaperLib.Matrix.goreinovTyrtyshnikovZamarashkinFor_iff_singularValue`,
  `PaperLib.Matrix.goreinovTyrtyshnikovZamarashkinFor_iff_injective`,
  `PaperLib.Matrix.goreinovTyrtyshnikovZamarashkinFor_iff_minEigenvalue`: equivalent formulations
  via the smallest singular value, arbitrary injective row maps, and the smallest Gram eigenvalue.
- `PaperLib.Matrix.goreinovTyrtyshnikovZamarashkinFor_self`,
  `PaperLib.Matrix.goreinovTyrtyshnikovZamarashkinFor_one`,
  `PaperLib.Matrix.not_goreinovTyrtyshnikovZamarashkinFor_strict_one`,
  `PaperLib.Matrix.not_goreinovTyrtyshnikovZamarashkinFor_strict_two_one`: unconditional base cases
  for `k = n` and `k = 1`, and `k = 1` (`n ≥ 1`) strict-bound counterexamples.

## References

- S. A. Goreinov, E. E. Tyrtyshnikov, and N. L. Zamarashkin, "A theory of pseudoskeleton
  approximations", *Linear Algebra Appl.* 261 (1997), 1–21, eq. (2.6)
  (`doi:10.1016/s0024-3795(96)00301-1`).
- G. H. Golub and C. F. Van Loan, *Matrix Computations*, 4th ed., Johns Hopkins University Press,
  2013 (`doi:10.56021/9781421407944`).
-/

public section

noncomputable section

open scoped Matrix.Norms.L2Operator

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### 1. The Goreinov–Tyrtyshnikov–Zamarashkin Conjecture and Equivalences -/

/-- The fixed-dimension `(n, k)` Goreinov–Tyrtyshnikov–Zamarashkin property (Goreinov,
Tyrtyshnikov, and Zamarashkin, *A theory of pseudoskeleton approximations*, Linear Algebra Appl. 261
(1997), 1–21, eq. (2.6)): every real `n × k` matrix `A` with orthonormal columns (`Aᵀ * A = 1`)
admits an order-preserving selection of `k` rows `r : Fin k ↪o Fin n` such that `A.submatrix r id`
is invertible and satisfies `‖(A.submatrix r id)⁻¹‖ ≤ Real.sqrt n`. -/
@[expose]
def GoreinovTyrtyshnikovZamarashkinFor (n k : ℕ) : Prop :=
  ∀ A : Matrix (Fin n) (Fin k) ℝ, Aᵀ * A = 1 →
    ∃ r : Fin k ↪o Fin n, IsUnit (A.submatrix r id) ∧ ‖(A.submatrix r id)⁻¹‖ ≤ Real.sqrt n

/-- **The Goreinov–Tyrtyshnikov–Zamarashkin (1997) Conjecture** (open problem; Goreinov,
Tyrtyshnikov, and Zamarashkin, *A theory of pseudoskeleton approximations*, Linear Algebra Appl.
261 (1997), 1–21, eq. (2.6)): for all `1 < k < n`, every real `n × k` matrix `A` with
`Aᵀ * A = 1` contains an invertible `k × k` row-submatrix `Q = A.submatrix r id` with
`‖Q⁻¹‖ ≤ Real.sqrt n`. -/
@[expose]
def GoreinovTyrtyshnikovZamarashkinConjecture : Prop :=
  ∀ n k : ℕ, 1 < k → k < n → GoreinovTyrtyshnikovZamarashkinFor n k

/-- Definitional unfolding of `PaperLib.Matrix.GoreinovTyrtyshnikovZamarashkinFor`. -/
theorem goreinovTyrtyshnikovZamarashkinFor_def (n k : ℕ) :
    GoreinovTyrtyshnikovZamarashkinFor n k =
      ∀ A : Matrix (Fin n) (Fin k) ℝ, Aᵀ * A = 1 →
        ∃ r : Fin k ↪o Fin n, IsUnit (A.submatrix r id) ∧ ‖(A.submatrix r id)⁻¹‖ ≤ Real.sqrt n :=
  rfl

/-- Definitional unfolding of `PaperLib.Matrix.GoreinovTyrtyshnikovZamarashkinConjecture`. -/
theorem goreinovTyrtyshnikovZamarashkinConjecture_def :
    GoreinovTyrtyshnikovZamarashkinConjecture =
      ∀ n k : ℕ, 1 < k → k < n → GoreinovTyrtyshnikovZamarashkinFor n k :=
  rfl

/-- Logical unfolding of `PaperLib.Matrix.GoreinovTyrtyshnikovZamarashkinConjecture`. -/
theorem goreinovTyrtyshnikovZamarashkinConjecture_iff :
    GoreinovTyrtyshnikovZamarashkinConjecture ↔
      ∀ n k : ℕ, 1 < k → k < n → GoreinovTyrtyshnikovZamarashkinFor n k :=
  Iff.rfl

/-- Singular-value characterization of `PaperLib.Matrix.GoreinovTyrtyshnikovZamarashkinFor`: for
`0 < n` and `0 < k`, the inverse operator-norm condition `IsUnit Q ∧ ‖Q⁻¹‖ ≤ Real.sqrt n` is
equivalent to `(Real.sqrt n)⁻¹ ≤ matrixSingularValue Q (k - 1)`. -/
theorem goreinovTyrtyshnikovZamarashkinFor_iff_singularValue {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    GoreinovTyrtyshnikovZamarashkinFor n k ↔
      ∀ A : Matrix (Fin n) (Fin k) ℝ, Aᵀ * A = 1 →
        ∃ r : Fin k ↪o Fin n,
          (Real.sqrt n)⁻¹ ≤ matrixSingularValue (A.submatrix r id) (k - 1) := by
  have : NeZero k := ⟨hk.ne'⟩
  have hsqrt : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  rw [goreinovTyrtyshnikovZamarashkinFor_def]
  constructor
  · intro h A hA
    obtain ⟨r, hr⟩ := h A hA
    exact ⟨r, (isUnit_and_l2_opNorm_inv_le_iff_le_matrixSingularValue_last
      (A.submatrix r id) hsqrt).mp hr⟩
  · intro h A hA
    obtain ⟨r, hr⟩ := h A hA
    exact ⟨r, (isUnit_and_l2_opNorm_inv_le_iff_le_matrixSingularValue_last
      (A.submatrix r id) hsqrt).mpr hr⟩

private lemma exists_orderEmb_comp_perm {k n : ℕ} {f : Fin k → Fin n} (hf : Function.Injective f) :
    ∃ (I : Fin k ↪o Fin n) (σ : Equiv.Perm (Fin k)), f = I ∘ σ := by
  let s : Finset (Fin n) := Finset.univ.image f
  have hs : s.card = k := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
  let I : Fin k ↪o Fin n := s.orderEmbOfFin hs
  have hrange : Set.range f = Set.range I := by
    rw [show Set.range f = (s : Set (Fin n)) by ext x; simp [s], Finset.range_orderEmbOfFin]
  let ef : Fin k ≃ Set.range f := Equiv.ofInjective f hf
  let eI : Fin k ≃ Set.range I := Equiv.ofInjective I I.injective
  let esub : Set.range f ≃ Set.range I :=
    ⟨fun y ↦ ⟨y.1, hrange ▸ y.2⟩, fun y ↦ ⟨y.1, hrange.symm ▸ y.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  refine ⟨I, ef.trans (esub.trans eI.symm), funext fun a ↦ ?_⟩
  change f a = (Subtype.val : Set.range I → Fin n) (eI (eI.symm (esub (ef a))))
  rw [eI.apply_symm_apply]
  rfl

/-- Unordered row-selection equivalence for `PaperLib.Matrix.GoreinovTyrtyshnikovZamarashkinFor`:
requiring an order-preserving embedding `r : Fin k ↪o Fin n` is equivalent to requiring an arbitrary
injective map `r : Fin k → Fin n`. -/
theorem goreinovTyrtyshnikovZamarashkinFor_iff_injective {n k : ℕ} :
    GoreinovTyrtyshnikovZamarashkinFor n k ↔
      ∀ A : Matrix (Fin n) (Fin k) ℝ, Aᵀ * A = 1 →
        ∃ r : Fin k → Fin n, Function.Injective r ∧
          IsUnit (A.submatrix r id) ∧ ‖(A.submatrix r id)⁻¹‖ ≤ Real.sqrt n := by
  rw [goreinovTyrtyshnikovZamarashkinFor_def]
  constructor
  · intro h A hA
    obtain ⟨r, hr⟩ := h A hA
    exact ⟨r, r.injective, hr⟩
  · intro h A hA
    obtain ⟨r, hr_inj, hr⟩ := h A hA
    obtain ⟨r₀, σ, rfl⟩ := exists_orderEmb_comp_perm hr_inj
    exact ⟨r₀, (isUnit_and_l2_opNorm_inv_le_submatrix_comp_perm_iff A r₀ σ (Real.sqrt n)).mp hr⟩

/-- Minimum-Gram-eigenvalue characterization of
`PaperLib.Matrix.GoreinovTyrtyshnikovZamarashkinFor`: for `0 < n` and `[NeZero k]`,
`IsUnit Q ∧ ‖Q⁻¹‖ ≤ Real.sqrt n` is equivalent to the Gram eigenvalue bound
`(n : ℝ)⁻¹ ≤ (isHermitian_mul_conjTranspose_self Q).minEigenvalue`. -/
theorem goreinovTyrtyshnikovZamarashkinFor_iff_minEigenvalue {n k : ℕ} [NeZero k] (hn : 0 < n) :
    GoreinovTyrtyshnikovZamarashkinFor n k ↔
      ∀ A : Matrix (Fin n) (Fin k) ℝ, Aᵀ * A = 1 →
        ∃ r : Fin k ↪o Fin n,
          (n : ℝ)⁻¹ ≤ (isHermitian_mul_conjTranspose_self (A.submatrix r id)).minEigenvalue := by
  rw [goreinovTyrtyshnikovZamarashkinFor_def]
  constructor
  · intro h A hA
    obtain ⟨r, hr⟩ := h A hA
    exact ⟨r, (isUnit_and_l2_opNorm_inv_le_sqrt_iff_inv_le_minEigenvalue
      (A.submatrix r id) hn).mp hr⟩
  · intro h A hA
    obtain ⟨r, hr⟩ := h A hA
    exact ⟨r, (isUnit_and_l2_opNorm_inv_le_sqrt_iff_inv_le_minEigenvalue
      (A.submatrix r id) hn).mpr hr⟩

/-! ### 2. Unconditional Base Cases and Sharpness Counterexample -/

/-- Unconditional square base case (`k = n > 0`): every `k × k` orthogonal real matrix `A`
satisfies `GoreinovTyrtyshnikovZamarashkinFor k k` via the identity embedding. -/
theorem goreinovTyrtyshnikovZamarashkinFor_self {k : ℕ} (hk : 0 < k) :
    GoreinovTyrtyshnikovZamarashkinFor k k := by
  have : NeZero k := ⟨hk.ne'⟩
  rw [goreinovTyrtyshnikovZamarashkinFor_def]
  intro A hA
  refine ⟨RelEmbedding.refl (· ≤ ·), ?_⟩
  have hsub : A.submatrix (RelEmbedding.refl (· ≤ ·)) id = A := submatrix_id_id A
  rw [hsub, isUnit_and_l2_opNorm_inv_le_sqrt_iff_inv_le_minEigenvalue A hk]
  have hAA : A * Aᴴ = 1 := by
    rw [conjTranspose_eq_transpose_of_trivial]
    exact mul_eq_one_comm.mp hA
  rw [IsHermitian.minEigenvalue_congr hAA _ isHermitian_one, IsHermitian.minEigenvalue_one]
  exact inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hk)

private lemma isUnit_and_l2_opNorm_inv_fin_one {c : ℝ} (hc : c ≠ 0)
    (Q : Matrix (Fin 1) (Fin 1) ℝ) (hQ : Q 0 0 = c) :
    IsUnit Q ∧ ‖Q⁻¹‖ = |c|⁻¹ := by
  have hQ_diag : Q = diagonal (fun _ : Fin 1 ↦ c) := by
    ext a b
    rw [Fin.eq_zero a, Fin.eq_zero b]
    simp [hQ]
  have hQ_inv : Q * diagonal (fun _ : Fin 1 ↦ c⁻¹) = 1 := by
    rw [hQ_diag, diagonal_mul_diagonal]
    ext a b
    by_cases hab : a = b
    · subst hab
      simp [mul_inv_cancel₀ hc]
    · simp [hab]
  have hQ_inv' : diagonal (fun _ : Fin 1 ↦ c⁻¹) * Q = 1 := by
    rw [hQ_diag, diagonal_mul_diagonal]
    ext a b
    by_cases hab : a = b
    · subst hab
      simp [inv_mul_cancel₀ hc]
    · simp [hab]
  refine ⟨⟨⟨Q, diagonal (fun _ : Fin 1 ↦ c⁻¹), hQ_inv, hQ_inv'⟩, rfl⟩, ?_⟩
  rw [Matrix.inv_eq_right_inv hQ_inv, Matrix.l2_opNorm_diagonal]
  refine le_antisymm ?_ ?_
  · rw [pi_norm_le_iff_of_nonneg (inv_nonneg.mpr (abs_nonneg _))]
    intro _
    rw [Real.norm_eq_abs, abs_inv]
  · have h0 := norm_le_pi_norm (fun _ : Fin 1 ↦ c⁻¹) 0
    rw [Real.norm_eq_abs, abs_inv] at h0
    exact h0

/-- Unconditional single-column base case (`k = 1`, `n ≥ 1`): every unit-norm column vector in
`ℝⁿ` has at least one entry of squared magnitude at least `n⁻¹`, yielding a `1 × 1` submatrix
whose inverse norm is at most `Real.sqrt n`. -/
theorem goreinovTyrtyshnikovZamarashkinFor_one {n : ℕ} (hn : 1 ≤ n) :
    GoreinovTyrtyshnikovZamarashkinFor n 1 := by
  have hn_pos : 0 < n := hn
  have : NeZero n := ⟨hn_pos.ne'⟩
  rw [goreinovTyrtyshnikovZamarashkinFor_def]
  intro A hA
  have hsum : ∑ i : Fin n, A i 0 ^ 2 = 1 := by
    have h00 := congr_arg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) hA
    simpa [Matrix.mul_apply, sq] using h00
  have hex : ∃ i : Fin n, (n : ℝ)⁻¹ ≤ A i 0 ^ 2 := by
    by_contra! hlt
    have hsum_lt : ∑ i : Fin n, A i 0 ^ 2 < ∑ _ : Fin n, (n : ℝ)⁻¹ :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hlt i
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ hn_ne] at hsum_lt
    linarith
  obtain ⟨i, hi⟩ := hex
  let r : Fin 1 ↪o Fin n :=
    OrderEmbedding.ofMapLEIff (fun _ : Fin 1 ↦ i) fun a b ↦ by
      simp [Fin.eq_zero a, Fin.eq_zero b]
  have hni_pos : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hn_pos)
  have hAi_ne : A i 0 ≠ 0 := by
    intro h0
    rw [h0, sq, mul_zero] at hi
    linarith
  obtain ⟨hunit, hnorm⟩ := isUnit_and_l2_opNorm_inv_fin_one hAi_ne (A.submatrix r id) rfl
  refine ⟨r, hunit, ?_⟩
  rw [hnorm]
  have hsqrt_inv : (Real.sqrt n)⁻¹ ≤ |A i 0| := by
    rw [← Real.sqrt_inv, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hi
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)
  exact (inv_le_comm₀ hsqrt_pos (abs_pos.mpr hAi_ne)).mp hsqrt_inv

/-- **Sharpness of the `√n` bound (`k = 1`, `n ≥ 1`)**: the uniform vector
`A = Matrix.of fun (_ : Fin n) (_ : Fin 1) ↦ (Real.sqrt n)⁻¹` satisfies `Aᵀ * A = 1`, yet every
`1 × 1` submatrix `Q = A.submatrix r id` satisfies `‖Q⁻¹‖ = Real.sqrt n`, so the constant
`Real.sqrt n` in `PaperLib.Matrix.GoreinovTyrtyshnikovZamarashkinFor` cannot be tightened to
`< Real.sqrt n` uniformly. -/
theorem not_goreinovTyrtyshnikovZamarashkinFor_strict_one {n : ℕ} (hn : 1 ≤ n) :
    ¬ ∀ A : Matrix (Fin n) (Fin 1) ℝ, Aᵀ * A = 1 →
      ∃ r : Fin 1 ↪o Fin n,
        IsUnit (A.submatrix r id) ∧ ‖(A.submatrix r id)⁻¹‖ < Real.sqrt n := by
  intro h
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let A : Matrix (Fin n) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (Real.sqrt n)⁻¹
  have hA : Aᵀ * A = 1 := by
    ext i j
    rw [Fin.eq_zero i, Fin.eq_zero j]
    simp only [Matrix.mul_apply, transpose_apply, A, of_apply, one_apply_eq,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← sq, inv_pow, Real.sq_sqrt hn_pos.le, mul_inv_cancel₀ hn_pos.ne']
  obtain ⟨r, _, hlt⟩ := h A hA
  have hsqrt_inv_ne : (Real.sqrt n)⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_ne_zero'.mpr hn_pos)
  obtain ⟨_, hnorm⟩ := isUnit_and_l2_opNorm_inv_fin_one hsqrt_inv_ne (A.submatrix r id) rfl
  rw [hnorm, abs_inv, inv_inv, abs_of_nonneg (Real.sqrt_nonneg n)] at hlt
  exact lt_irrefl _ hlt

/-- **Sharpness of the `√n` bound (`(n, k) = (2, 1)`)**: specialization of
`PaperLib.Matrix.not_goreinovTyrtyshnikovZamarashkinFor_strict_one` to `n = 2`. -/
theorem not_goreinovTyrtyshnikovZamarashkinFor_strict_two_one :
    ¬ ∀ A : Matrix (Fin 2) (Fin 1) ℝ, Aᵀ * A = 1 →
      ∃ r : Fin 1 ↪o Fin 2, IsUnit (A.submatrix r id) ∧ ‖(A.submatrix r id)⁻¹‖ < Real.sqrt 2 := by
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num]
  exact not_goreinovTyrtyshnikovZamarashkinFor_strict_one (by decide)

end PaperLib.Matrix

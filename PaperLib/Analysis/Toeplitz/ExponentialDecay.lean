module

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Toeplitz.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Exponential-Decay Toeplitz Matrices, Band Truncation, and Spectral Positivity

This module develops spectral, Frobenius truncation, and Fourier-Dirichlet positivity theory for
real symmetric Toeplitz matrices and band truncations with exponential or stretched-exponential
off-diagonal decay under standard Lean axioms:

- **Band truncation (`Matrix.bandTrunc`)**: preserves Toeplitz, symmetry, Hermiticity, and
  `(2(J - 1) + 1)`-bandedness (`1 ≤ J`), with exact squared Frobenius tail identities
  `Matrix.sum_sq_sub_bandTrunc` and `Matrix.sum_sq_toeplitz_sub_bandTrunc`.
- **Stretched-exponential tail sums (`1 ≤ ν`)**: elementary mean-value and geometric-series tail
  bounds (`Matrix.sum_exp_neg_mul_rpow_le`), yielding explicit Frobenius truncation error bounds
  `Matrix.sum_sq_toeplitz_sub_bandTrunc_le_of_exp_decay` and logarithmic bandwidth thresholds.
- **L2 operator-norm bounds via symmetric row sums**:
  `Matrix.abs_dotProduct_mulVec_le_max_rowAbsSum` and `Matrix.isSymm_l2_opNorm_le_rowAbsSum`
  yield `‖T‖ ≤ 1 + 2 * c ^ (-ν) * ℓ` for symmetric Toeplitz matrices with stretched-exponential
  decay and their band truncations.
- **Fourier-Dirichlet positivity and `PosDef`**: exact `(0, 2π)` trigonometric symbol integral
  identity `Matrix.dotProduct_bandTrunc_toeplitz_eq_integral`, uniform positive lower bound
  `Matrix.expDecaySymbLower > 1 / 10` on truncated Fourier symbols
  (`Matrix.expDecaySymbLower_le_trig_sum`), and positive definiteness
  (`Matrix.posDef_bandTrunc_toeplitz_of_exp_decay`, `Matrix.posDef_toeplitz_of_exp_decay`, and
  stretched-exponential distance-kernel corollaries).
- **Non-vacuity and sharpness witnesses**: an `N = 5` exponential-decay Toeplitz matrix failing row
  diagonal dominance yet remaining positive definite across all band truncations, and an `N = 12`
  exponential-decay Toeplitz matrix with `1 + c ^ (-ν) * ℓ < ‖T‖ ≤ 1 + 2 * c ^ (-ν) * ℓ`.

## Main declarations

- `Matrix.bandTrunc`, `Matrix.bandTrunc_def`, `Matrix.bandTrunc_apply`,
  `Matrix.sum_sq_sub_bandTrunc`, `Matrix.sum_sq_toeplitz_sub_bandTrunc`.
- `Matrix.rpow_sub_rpow_ge_sub`, `Matrix.sum_exp_neg_mul_rpow_le`,
  `Matrix.sum_sq_toeplitz_sub_bandTrunc_le_of_exp_decay`,
  `Matrix.sum_sq_toeplitz_sub_bandTrunc_le_sq_of_threshold`.
- `Matrix.abs_dotProduct_mulVec_le_max_rowAbsSum`, `Matrix.isSymm_l2_opNorm_le_rowAbsSum`,
  `Matrix.l2_opNorm_toeplitz_le_of_exp_decay`,
  `Matrix.l2_opNorm_bandTrunc_toeplitz_le_of_exp_decay`.
- `Matrix.expDecaySymbLower`, `Matrix.expDecaySymbLower_pos`,
  `Matrix.expDecaySymbLower_le_trig_sum`, `Matrix.dotProduct_bandTrunc_toeplitz_eq_integral`,
  `Matrix.posDef_bandTrunc_toeplitz_of_exp_decay`,
  `Matrix.posSemidef_bandTrunc_toeplitz_of_exp_decay`, `Matrix.posDef_toeplitz_of_exp_decay`,
  `Matrix.posDef_bandTrunc_exp_kernel`, `Matrix.posDef_bandTrunc_norm_kernel`.
- `Matrix.expDecay_not_rowDiagDominant_yet_posDef_witness`,
  `Matrix.expDecay_l2_opNorm_gt_one_add_single_scale_witness`.
-/

public section

namespace Matrix

open scoped Matrix Matrix.Norms.L2Operator

/-! ### 1. Band Truncation and Exact Frobenius Tail Formulas -/

section BandTruncation

/-- Band truncation `bandTrunc J A` retains entries `(i, j)` with `|i - j| < J` and zeroes out
all entries with `J ≤ |i - j|`. -/
def bandTrunc {N : ℕ} {R : Type*} [Zero R] (J : ℕ) (A : Matrix (Fin N) (Fin N) R) :
    Matrix (Fin N) (Fin N) R :=
  Matrix.of fun i j ↦ if Int.natAbs ((i : ℤ) - j) < J then A i j else 0

/-- Definitional expansion of `Matrix.bandTrunc`. -/
theorem bandTrunc_def {N : ℕ} {R : Type*} [Zero R] (J : ℕ) (A : Matrix (Fin N) (Fin N) R) :
    bandTrunc J A =
      Matrix.of fun (i j : Fin N) ↦ if Int.natAbs ((i : ℤ) - j) < J then A i j else 0 := by
  rfl

/-- Entrywise formula for `Matrix.bandTrunc`. -/
@[simp, grind =] theorem bandTrunc_apply {N : ℕ} {R : Type*} [Zero R] (J : ℕ)
    (A : Matrix (Fin N) (Fin N) R) (i j : Fin N) :
    bandTrunc J A i j = if Int.natAbs ((i : ℤ) - j) < J then A i j else 0 := by
  rfl

/-- Band truncation with bandwidth `J = 0` produces the zero matrix. -/
@[simp] theorem bandTrunc_zero_band {N : ℕ} {R : Type*} [Zero R]
    (A : Matrix (Fin N) (Fin N) R) : bandTrunc 0 A = 0 := by
  ext i j
  simp

/-- Band truncation of the zero matrix is zero. -/
@[simp] theorem bandTrunc_zero {N : ℕ} {R : Type*} [Zero R] (J : ℕ) :
    bandTrunc J (0 : Matrix (Fin N) (Fin N) R) = 0 := by
  ext i j
  simp

/-- Band truncation with `N ≤ J` leaves an `N × N` matrix unchanged. -/
theorem bandTrunc_eq_self_of_le {N J : ℕ} {R : Type*} [Zero R] (hJN : N ≤ J)
    (A : Matrix (Fin N) (Fin N) R) : bandTrunc J A = A := by
  ext i j
  rw [bandTrunc_apply, ite_eq_left_iff.mpr]
  intro hlt
  exfalso
  omega

/-- Band truncation commutes with matrix transpose. -/
theorem bandTrunc_transpose {N : ℕ} {R : Type*} [Zero R] (J : ℕ)
    (A : Matrix (Fin N) (Fin N) R) : (bandTrunc J A)ᵀ = bandTrunc J Aᵀ := by
  ext i j
  simp only [transpose_apply, bandTrunc_apply]
  have hnat : ((j : ℤ) - i).natAbs = ((i : ℤ) - j).natAbs := by omega
  rw [hnat]

/-- Band truncation commutes with conjugate transpose. -/
theorem bandTrunc_conjTranspose {N : ℕ} {R : Type*} [AddMonoid R] [StarAddMonoid R] (J : ℕ)
    (A : Matrix (Fin N) (Fin N) R) : (bandTrunc J A)ᴴ = bandTrunc J Aᴴ := by
  ext i j
  simp only [conjTranspose_apply, bandTrunc_apply]
  have hnat : ((j : ℤ) - i).natAbs = ((i : ℤ) - j).natAbs := by omega
  rw [hnat]
  split_ifs <;> simp

/-- Band truncation preserves the Toeplitz property. -/
theorem IsToeplitz.bandTrunc {N : ℕ} {R : Type*} [Zero R] {A : Matrix (Fin N) (Fin N) R}
    (hA : A.IsToeplitz) (J : ℕ) : (A.bandTrunc J).IsToeplitz := by
  intro i j i' j' hij
  simp only [bandTrunc_apply, hij, hA i j i' j' hij]

/-- Band truncation preserves real/algebraic matrix symmetry. -/
theorem IsSymm.bandTrunc {N : ℕ} {R : Type*} [Zero R] {A : Matrix (Fin N) (Fin N) R}
    (hA : A.IsSymm) (J : ℕ) : (A.bandTrunc J).IsSymm := by
  rw [IsSymm, bandTrunc_transpose, hA.eq]

/-- Band truncation preserves Hermiticity. -/
theorem IsHermitian.bandTrunc {N : ℕ} {R : Type*} [AddMonoid R] [StarAddMonoid R]
    {A : Matrix (Fin N) (Fin N) R} (hA : A.IsHermitian) (J : ℕ) :
    (A.bandTrunc J).IsHermitian := by
  rw [IsHermitian, bandTrunc_conjTranspose, hA.eq]

/-- For `1 ≤ J`, `Matrix.bandTrunc J A` is `(2 * (J - 1) + 1)`-banded (`IsBanded (J - 1)`). -/
theorem isBanded_bandTrunc {N J : ℕ} {R : Type*} [Zero R] (hJ : 1 ≤ J)
    (A : Matrix (Fin N) (Fin N) R) : (A.bandTrunc J).IsBanded (J - 1) := by
  intro i j hij
  rw [bandTrunc_apply]
  exact ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (by omega)

/-- A Toeplitz matrix `toeplitz N (fun d ↦ a d.natAbs)` depending only on `|i - j|` is
symmetric. -/
theorem isSymm_toeplitz_natAbs (N : ℕ) {R : Type*} (a : ℕ → R) :
    (toeplitz N (fun d ↦ a d.natAbs)).IsSymm := by
  ext i j
  simp only [transpose_apply, toeplitz_apply]
  have hnat : ((j : ℤ) - i).natAbs = ((i : ℤ) - j).natAbs := by omega
  rw [hnat]

/-- Real Toeplitz matrix `toeplitz N (fun d ↦ a d.natAbs)` is Hermitian. -/
theorem isHermitian_toeplitz_natAbs (N : ℕ) (a : ℕ → ℝ) :
    (toeplitz N (fun d ↦ a d.natAbs)).IsHermitian :=
  isHermitian_iff_isSymm.mpr (isSymm_toeplitz_natAbs N a)

/-- Exact squared Frobenius residual of `A - A.bandTrunc J`. -/
theorem sum_sq_sub_bandTrunc {N : ℕ} {R : Type*} [Ring R] (J : ℕ)
    (A : Matrix (Fin N) (Fin N) R) :
    ∑ i : Fin N, ∑ j : Fin N, (A i j - (A.bandTrunc J) i j) ^ 2 =
      ∑ i : Fin N, ∑ j : Fin N, if J ≤ Int.natAbs ((i : ℤ) - j) then (A i j) ^ 2 else 0 := by
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [bandTrunc_apply]
  by_cases h : Int.natAbs ((i : ℤ) - j) < J
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h hn), sub_self, zero_pow two_ne_zero,
      ite_eq_right_iff.mpr (fun hge ↦ absurd hge (by omega))]
  · rw [ite_eq_right_iff.mpr (fun hn ↦ absurd hn h), sub_zero,
      ite_eq_left_iff.mpr (fun hn ↦ absurd (by omega : J ≤ Int.natAbs ((i : ℤ) - j)) hn)]

private lemma card_filter_natAbs_eq_zero (N : ℕ) :
    (Finset.univ.filter (fun p : Fin N × Fin N ↦ ((p.1 : ℤ) - p.2).natAbs = 0)).card = N := by
  have hsub : Finset.univ.filter (fun p : Fin N × Fin N ↦ ((p.1 : ℤ) - p.2).natAbs = 0) =
      (Finset.univ : Finset (Fin N)).image (fun i : Fin N ↦ (i, i)) := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
    constructor
    · intro h
      have hij : i = j := Fin.ext (by omega)
      subst hij
      exact ⟨i, rfl, rfl⟩
    · rintro ⟨x, rfl, rfl⟩
      simp
  rw [hsub, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.ext_iff.mp h).1),
    Finset.card_univ, Fintype.card_fin]

private lemma card_filter_natAbs_eq_of_pos (N : ℕ) {k : ℕ} (hk : 1 ≤ k) (hkN : k < N) :
    (Finset.univ.filter (fun p : Fin N × Fin N ↦ ((p.1 : ℤ) - p.2).natAbs = k)).card =
      2 * (N - k) := by
  let S₁ : Finset (Fin N × Fin N) :=
    (Finset.univ : Finset (Fin (N - k))).image
      (fun t : Fin (N - k) ↦ (⟨t.1 + k, by omega⟩, ⟨t.1, by omega⟩))
  let S₂ : Finset (Fin N × Fin N) :=
    (Finset.univ : Finset (Fin (N - k))).image
      (fun t : Fin (N - k) ↦ (⟨t.1, by omega⟩, ⟨t.1 + k, by omega⟩))
  have hsub : Finset.univ.filter (fun p : Fin N × Fin N ↦ ((p.1 : ℤ) - p.2).natAbs = k) =
      S₁ ∪ S₂ := by
    ext ⟨i, j⟩
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_image, Prod.mk.injEq]
    constructor
    · intro h
      by_cases hij : j.1 ≤ i.1
      · exact Or.inl ⟨⟨j.1, by omega⟩, Fin.ext (by dsimp; omega), Fin.ext rfl⟩
      · exact Or.inr ⟨⟨i.1, by omega⟩, Fin.ext rfl, Fin.ext (by dsimp; omega)⟩
    · rintro (⟨t, h1, h2⟩ | ⟨t, h1, h2⟩)
      · have hi : i.1 = t.1 + k := congrArg Fin.val h1.symm
        have hj : j.1 = t.1 := congrArg Fin.val h2.symm
        omega
      · have hi : i.1 = t.1 := congrArg Fin.val h1.symm
        have hj : j.1 = t.1 + k := congrArg Fin.val h2.symm
        omega
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [S₁, S₂, Finset.mem_image, Finset.mem_univ, true_and] at hp1 hp2
    rcases hp1 with ⟨t₁, rfl⟩
    rcases hp2 with ⟨t₂, ht2⟩
    have h1 := congrArg (fun q : Fin N × Fin N ↦ q.1.1) ht2
    have h2 := congrArg (fun q : Fin N × Fin N ↦ q.2.1) ht2
    dsimp at h1 h2
    omega
  have hinj1 : Function.Injective
      (fun t : Fin (N - k) ↦ ((⟨t.1 + k, by omega⟩ : Fin N), (⟨t.1, by omega⟩ : Fin N))) :=
    fun _ _ h ↦ Fin.ext (by simpa using congrArg (fun q : Fin N × Fin N ↦ q.2.1) h)
  have hinj2 : Function.Injective
      (fun t : Fin (N - k) ↦ ((⟨t.1, by omega⟩ : Fin N), (⟨t.1 + k, by omega⟩ : Fin N))) :=
    fun _ _ h ↦ Fin.ext (by simpa using congrArg (fun q : Fin N × Fin N ↦ q.1.1) h)
  rw [hsub, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj1,
    Finset.card_image_of_injective _ hinj2, Finset.card_univ, Fintype.card_fin]
  omega

/-- Exact diagonal-summation identity for any real function of `|i - j|` on `Fin N × Fin N`. -/
theorem sum_toeplitz_natAbs_eq (N : ℕ) (f : ℕ → ℝ) :
    ∑ i : Fin N, ∑ j : Fin N, f ((i : ℤ) - j).natAbs =
      (N : ℝ) * f 0 + 2 * ∑ k ∈ Finset.Ico 1 N, ((N - k : ℕ) : ℝ) * f k := by
  have hprod : (∑ i : Fin N, ∑ j : Fin N, f ((i : ℤ) - j).natAbs) =
      ∑ p : Fin N × Fin N, f ((p.1 : ℤ) - p.2).natAbs := (Fintype.sum_prod_type' _).symm
  have hpart : (∑ p : Fin N × Fin N, f ((p.1 : ℤ) - p.2).natAbs) =
      ∑ k ∈ Finset.range N,
        ∑ _p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ ((p.1 : ℤ) - p.2).natAbs = k),
          f k := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun p : Fin N × Fin N ↦ ((p.1 : ℤ) - p.2).natAbs) (t := Finset.range N)]
    · refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun p hp ↦ ?_
      rw [(Finset.mem_filter.mp hp).2]
    · intro p _
      rw [Finset.mem_range]
      omega
  rw [hprod, hpart]
  cases N with
  | zero => simp
  | succ m =>
    have h0mem : 0 ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.succ_pos m)
    rw [← Finset.add_sum_erase _ _ h0mem]
    have herase : (Finset.range (m + 1)).erase 0 = Finset.Ico 1 (m + 1) := by
      ext k
      simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [herase, Finset.sum_const, card_filter_natAbs_eq_zero (m + 1), nsmul_eq_mul]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Ico] at hk
    rw [Finset.sum_const, card_filter_natAbs_eq_of_pos (m + 1) hk.1 hk.2, nsmul_eq_mul,
      Nat.cast_mul, Nat.cast_ofNat]
    ring

/-- Exact squared Frobenius truncation tail formula for a symmetric Toeplitz matrix
`T = toeplitz N (fun d ↦ a d.natAbs)` with `1 ≤ J`. -/
theorem sum_sq_toeplitz_sub_bandTrunc {N J : ℕ} (hJ : 1 ≤ J) (a : ℕ → ℝ) :
    ∑ i : Fin N, ∑ j : Fin N,
        (toeplitz N (fun d ↦ a d.natAbs) i j -
          ((toeplitz N (fun d ↦ a d.natAbs)).bandTrunc J) i j) ^ 2 =
      ∑ k ∈ Finset.Ico J N, (2 * ((N - k : ℕ) : ℝ)) * (a k) ^ 2 := by
  rw [sum_sq_sub_bandTrunc]
  have hentry : ∀ i j : Fin N,
      (if J ≤ Int.natAbs ((i : ℤ) - j) then
          (toeplitz N (fun d ↦ a d.natAbs) i j) ^ 2 else 0) =
        (fun k ↦ if J ≤ k then (a k) ^ 2 else 0) ((i : ℤ) - j).natAbs := fun i j ↦ by
    simp only [toeplitz_apply]
  simp_rw [hentry]
  rw [sum_toeplitz_natAbs_eq N (fun k ↦ if J ≤ k then (a k) ^ 2 else 0),
    ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), mul_zero, zero_add]
  by_cases hJN : J ≤ N
  · have hsub : Finset.Ico J N ⊆ Finset.Ico 1 N := Finset.Ico_subset_Ico hJ le_rfl
    rw [Finset.mul_sum, ← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_Ico.mp hk).1 h)]
      ring
    · intro k hk hkn
      simp only [Finset.mem_Ico] at hk hkn
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), mul_zero, mul_zero]
  · have hIco : Finset.Ico J N = ∅ := Finset.Ico_eq_empty_of_le (by omega)
    rw [hIco, Finset.sum_empty, Finset.mul_sum]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    simp only [Finset.mem_Ico] at hk
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), mul_zero, mul_zero]

end BandTruncation

/-! ### 2. Stretched-Exponential Tail Sums and Frobenius Error Bounds -/

section StretchedExponentialTail

noncomputable section

/-- Superlinear increment lower bound
`(k : ℝ) - ((J - 1 : ℕ) : ℝ) ≤ (k : ℝ) ^ ν - ((J - 1 : ℕ) : ℝ) ^ ν` for `1 ≤ ν` and
`1 ≤ J ≤ k`. -/
theorem rpow_sub_rpow_ge_sub {ν : ℝ} (hν : 1 ≤ ν) {J k : ℕ} (hJ : 1 ≤ J) (hk : J ≤ k) :
    (k : ℝ) - ((J - 1 : ℕ) : ℝ) ≤ (k : ℝ) ^ ν - ((J - 1 : ℕ) : ℝ) ^ ν := by
  have hν_pos : 0 < ν := zero_lt_one.trans_le hν
  by_cases hJ1 : J = 1
  · subst hJ1
    simp only [Nat.sub_self, Nat.cast_zero, sub_zero, Real.zero_rpow hν_pos.ne']
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    calc (k : ℝ) = (k : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (k : ℝ) ^ ν := Real.rpow_le_rpow_of_exponent_le hk1 hν
  · have hm_ge : (1 : ℝ) ≤ ((J - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ J - 1)
    have hmk : ((J - 1 : ℕ) : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : J - 1 < k)
    let m : ℝ := ((J - 1 : ℕ) : ℝ)
    let x : ℝ := (k : ℝ)
    let f : ℝ → ℝ := fun t ↦ t ^ ν - t
    have hf_cont : ContinuousOn f (Set.Icc m x) := by
      refine ContinuousOn.sub ?_ continuousOn_id
      intro t ht
      exact (Real.continuousAt_rpow_const t ν (Or.inl (by linarith [ht.1]))).continuousWithinAt
    have hf_deriv : ∀ t ∈ Set.Ioo m x, HasDerivAt f (ν * t ^ (ν - 1) - 1) t := fun t ht ↦
      (Real.hasDerivAt_rpow_const (Or.inl (by linarith [ht.1]))).sub (hasDerivAt_id t)
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope f _ hmk hf_cont hf_deriv
    have hcrpow : 1 ≤ c ^ (ν - 1) :=
      Real.one_le_rpow (hm_ge.trans hc_mem.1.le) (sub_nonneg.mpr hν)
    have hderiv_nn : 0 ≤ ν * c ^ (ν - 1) - 1 := by nlinarith
    have hdiff_nn : 0 ≤ (f x - f m) / (x - m) := hc_eq ▸ hderiv_nn
    have hfxm : 0 ≤ f x - f m := (div_nonneg_iff.mp hdiff_nn).elim
      (fun h ↦ h.1) (fun h ↦ by linarith [sub_pos.mpr hmk, h.2])
    dsimp [f, m, x] at hfxm
    linarith

/-- Geometric-series upper bound on stretched-exponential tails for `0 < a`, `1 ≤ ν`, `1 ≤ J`. -/
theorem sum_exp_neg_mul_rpow_le {a ν : ℝ} (ha : 0 < a) (hν : 1 ≤ ν) {J : ℕ} (hJ : 1 ≤ J)
    (N : ℕ) :
    ∑ k ∈ Finset.Ico J N, Real.exp (-a * (k : ℝ) ^ ν) ≤
      a⁻¹ * Real.exp (-a * ((J - 1 : ℕ) : ℝ) ^ ν) := by
  by_cases hJN : N ≤ J
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
    positivity
  · have hpoint : ∀ k ∈ Finset.Ico J N,
        Real.exp (-a * (k : ℝ) ^ ν) ≤
          Real.exp (-a * ((J - 1 : ℕ) : ℝ) ^ ν) *
            Real.exp (-a * ((k - (J - 1) : ℕ) : ℝ)) := by
      intro k hk
      rw [Finset.mem_Ico] at hk
      have hr := rpow_sub_rpow_ge_sub hν hJ hk.1
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      rw [Nat.cast_sub (by omega : J - 1 ≤ k)]
      nlinarith
    have hsum1 : ∑ k ∈ Finset.Ico J N, Real.exp (-a * (k : ℝ) ^ ν) ≤
        Real.exp (-a * ((J - 1 : ℕ) : ℝ) ^ ν) *
          ∑ k ∈ Finset.Ico J N, Real.exp (-a * ((k - (J - 1) : ℕ) : ℝ)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hpoint
    have hreindex :
        ∑ k ∈ Finset.Ico J N, Real.exp (-a * ((k - (J - 1) : ℕ) : ℝ)) =
          ∑ m ∈ Finset.range (N - J), Real.exp (-a) * (Real.exp (-a)) ^ m := by
      refine Finset.sum_nbij' (fun k ↦ k - J) (fun m ↦ m + J) ?_ ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢; omega
      · intro m hm; simp only [Finset.mem_range, Finset.mem_Ico] at hm ⊢; omega
      · intro k hk; simp only [Finset.mem_Ico] at hk; omega
      · intro m _; omega
      · intro k hk
        simp only [Finset.mem_Ico] at hk
        have hkm : ((k - (J - 1) : ℕ) : ℝ) = 1 + ((k - J : ℕ) : ℝ) := by norm_cast; omega
        rw [hkm, mul_add, mul_one, Real.exp_add, ← Real.exp_nat_mul]
        congr 2; ring
    let r : ℝ := Real.exp (-a)
    have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hr_nn : 0 ≤ r := (Real.exp_pos _).le
    have hgeom : ∑ m ∈ Finset.range (N - J), r * r ^ m ≤ a⁻¹ := by
      rw [← Finset.mul_sum, geom_sum_eq hr_lt.ne]
      have hgeom_eq : (r ^ (N - J) - 1) / (r - 1) = (1 - r ^ (N - J)) / (1 - r) := by
        rw [← neg_div_neg_eq]; ring_nf
      rw [hgeom_eq]
      have h1r_pos : 0 < 1 - r := sub_pos.mpr hr_lt
      have hdiv1 : r * ((1 - r ^ (N - J)) / (1 - r)) ≤ r / (1 - r) := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right
          (mul_le_of_le_one_right hr_nn (sub_le_self 1 (pow_nonneg hr_nn _))) h1r_pos.le
      have hexp_eq : r / (1 - r) = (Real.exp a - 1)⁻¹ := by
        dsimp [r]; rw [Real.exp_neg]; have := (Real.exp_pos a).ne'; field_simp
      have hdiv2 : (Real.exp a - 1)⁻¹ ≤ a⁻¹ := inv_anti₀ ha (by linarith [Real.add_one_le_exp a])
      exact hdiv1.trans (hexp_eq ▸ hdiv2)
    calc ∑ k ∈ Finset.Ico J N, Real.exp (-a * (k : ℝ) ^ ν)
        ≤ Real.exp (-a * ((J - 1 : ℕ) : ℝ) ^ ν) *
            ∑ m ∈ Finset.range (N - J), Real.exp (-a) * (Real.exp (-a)) ^ m := by
          rwa [← hreindex]
      _ ≤ Real.exp (-a * ((J - 1 : ℕ) : ℝ) ^ ν) * a⁻¹ :=
          mul_le_mul_of_nonneg_left hgeom (Real.exp_pos _).le
      _ = a⁻¹ * Real.exp (-a * ((J - 1 : ℕ) : ℝ) ^ ν) := mul_comm _ _

/-- **Frobenius truncation error bound** for symmetric Toeplitz matrices with stretched-exponential
decay `|a k| ≤ exp(-(c k)^ν / ℓ)` (`1 ≤ ν`, `1 ≤ J`). -/
theorem sum_sq_toeplitz_sub_bandTrunc_le_of_exp_decay {N J : ℕ} (hJ : 1 ≤ J) {c ℓ ν : ℝ}
    (hc : 0 < c) (hℓ : 0 < ℓ) (hν : 1 ≤ ν) (a : ℕ → ℝ)
    (ha : ∀ k, J ≤ k → k < N → |a k| ≤ Real.exp (-(c * (k : ℝ)) ^ ν / ℓ)) :
    ∑ i : Fin N, ∑ j : Fin N,
        (toeplitz N (fun d ↦ a d.natAbs) i j -
          ((toeplitz N (fun d ↦ a d.natAbs)).bandTrunc J) i j) ^ 2 ≤
      c ^ (-ν) * (N : ℝ) * ℓ * Real.exp (-2 * (c * ((J - 1 : ℕ) : ℝ)) ^ ν / ℓ) := by
  rw [sum_sq_toeplitz_sub_bandTrunc hJ]
  let α : ℝ := 2 * c ^ ν / ℓ
  have hα : 0 < α := by positivity
  have hterm : ∀ k ∈ Finset.Ico J N,
      (2 * ((N - k : ℕ) : ℝ)) * (a k) ^ 2 ≤
        (2 * (N : ℝ)) * Real.exp (-α * (k : ℝ) ^ ν) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hNk : ((N - k : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N k
    have hak : (a k) ^ 2 ≤ Real.exp (-α * (k : ℝ) ^ ν) := by
      have h1 : (a k) ^ 2 = |a k| ^ 2 := (sq_abs _).symm
      have h2 : |a k| ^ 2 ≤ (Real.exp (-(c * (k : ℝ)) ^ ν / ℓ)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (ha k hk.1 hk.2) 2
      have h3 : (Real.exp (-(c * (k : ℝ)) ^ ν / ℓ)) ^ 2 = Real.exp (-α * (k : ℝ) ^ ν) := by
        rw [← Real.exp_nat_mul]
        congr 1; dsimp [α]; rw [Real.mul_rpow hc.le (Nat.cast_nonneg k)]; ring
      exact h1.trans_le (h2.trans_eq h3)
    exact mul_le_mul (mul_le_mul_of_nonneg_left hNk zero_le_two) hak (sq_nonneg _) (by positivity)
  calc ∑ k ∈ Finset.Ico J N, (2 * ((N - k : ℕ) : ℝ)) * (a k) ^ 2
      ≤ ∑ k ∈ Finset.Ico J N, (2 * (N : ℝ)) * Real.exp (-α * (k : ℝ) ^ ν) :=
        Finset.sum_le_sum hterm
    _ = (2 * (N : ℝ)) * ∑ k ∈ Finset.Ico J N, Real.exp (-α * (k : ℝ) ^ ν) := by
        rw [Finset.mul_sum]
    _ ≤ (2 * (N : ℝ)) * (α⁻¹ * Real.exp (-α * ((J - 1 : ℕ) : ℝ) ^ ν)) :=
        mul_le_mul_of_nonneg_left (sum_exp_neg_mul_rpow_le hα hν hJ N) (by positivity)
    _ = c ^ (-ν) * (N : ℝ) * ℓ * Real.exp (-2 * (c * ((J - 1 : ℕ) : ℝ)) ^ ν / ℓ) := by
        dsimp [α]
        rw [Real.rpow_neg hc.le ν, Real.mul_rpow hc.le (Nat.cast_nonneg (J - 1)), ← mul_assoc]
        have hcν : c ^ ν ≠ 0 := (Real.rpow_pos_of_pos hc ν).ne'
        have hℓ_ne : ℓ ≠ 0 := hℓ.ne'
        congr 1
        · field_simp
        · congr 1; ring

/-- Explicit bandwidth threshold making the squared Frobenius truncation error at most `ε ^ 2`. -/
theorem sum_sq_toeplitz_sub_bandTrunc_le_sq_of_threshold {N J : ℕ} {c ℓ ν ε : ℝ}
    (hc : 0 < c) (hℓ : 0 < ℓ) (hν : 1 ≤ ν) (hε : 0 < ε)
    (hJ : Nat.ceil (c⁻¹ * (max 0 ((ℓ / 2) *
        Real.log (c ^ (-ν) * (N : ℝ) * ℓ / ε ^ 2))) ^ (1 / ν)) + 1 ≤ J)
    (a : ℕ → ℝ) (ha : ∀ k, J ≤ k → k < N → |a k| ≤ Real.exp (-(c * (k : ℝ)) ^ ν / ℓ)) :
    ∑ i : Fin N, ∑ j : Fin N,
        (toeplitz N (fun d ↦ a d.natAbs) i j -
          ((toeplitz N (fun d ↦ a d.natAbs)).bandTrunc J) i j) ^ 2 ≤ ε ^ 2 := by
  have hJ1 : 1 ≤ J := le_trans (Nat.le_add_left 1 _) hJ
  refine (sum_sq_toeplitz_sub_bandTrunc_le_of_exp_decay hJ1 hc hℓ hν a ha).trans ?_
  cases N with
  | zero => rw [Nat.cast_zero, mul_zero, zero_mul, zero_mul]; exact sq_nonneg ε
  | succ m =>
    have hM_pos : 0 < c ^ (-ν) * ((m + 1 : ℕ) : ℝ) * ℓ := by
      have hcν : 0 < c ^ (-ν) := Real.rpow_pos_of_pos hc (-ν)
      positivity
    let M : ℝ := c ^ (-ν) * ((m + 1 : ℕ) : ℝ) * ℓ
    let L : ℝ := max 0 ((ℓ / 2) * Real.log (M / ε ^ 2))
    have hL_nn : 0 ≤ L := le_max_left _ _
    have hceil : c⁻¹ * L ^ (1 / ν) ≤ ((J - 1 : ℕ) : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_sub_of_add_le hJ)
    have hν_pos : 0 < ν := zero_lt_one.trans_le hν
    have hpow_le : L ^ (1 / ν) ≤ c * ((J - 1 : ℕ) : ℝ) := by
      calc L ^ (1 / ν) = c * (c⁻¹ * L ^ (1 / ν)) := by field_simp [hc.ne']
        _ ≤ c * ((J - 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hceil hc.le
    have hL_le : L ≤ (c * ((J - 1 : ℕ) : ℝ)) ^ ν := by
      calc L = (L ^ (1 / ν)) ^ ν := by rw [one_div, Real.rpow_inv_rpow hL_nn hν_pos.ne']
        _ ≤ (c * ((J - 1 : ℕ) : ℝ)) ^ ν :=
          Real.rpow_le_rpow (Real.rpow_nonneg hL_nn _) hpow_le hν_pos.le
    have hlog_le : (ℓ / 2) * Real.log (M / ε ^ 2) ≤ (c * ((J - 1 : ℕ) : ℝ)) ^ ν :=
      (le_max_right _ _).trans hL_le
    have hexp_arg : -2 * (c * ((J - 1 : ℕ) : ℝ)) ^ ν / ℓ ≤ Real.log (ε ^ 2 / M) := by
      rw [← inv_div M (ε ^ 2), Real.log_inv]
      have h2ℓ : -Real.log (M / ε ^ 2) = -(2 / ℓ) * ((ℓ / 2) * Real.log (M / ε ^ 2)) := by
        field_simp [hℓ.ne']
      have hdiv : -2 * (c * ((J - 1 : ℕ) : ℝ)) ^ ν / ℓ =
          -(2 / ℓ) * (c * ((J - 1 : ℕ) : ℝ)) ^ ν := by ring
      rw [h2ℓ, hdiv]
      nlinarith [div_pos two_pos hℓ]
    have hexp_le : Real.exp (-2 * (c * ((J - 1 : ℕ) : ℝ)) ^ ν / ℓ) ≤ ε ^ 2 / M :=
      (Real.exp_le_exp.mpr hexp_arg).trans_eq (Real.exp_log (div_pos (sq_pos_of_pos hε) hM_pos))
    calc c ^ (-ν) * ((m + 1 : ℕ) : ℝ) * ℓ *
          Real.exp (-2 * (c * ((J - 1 : ℕ) : ℝ)) ^ ν / ℓ)
        = M * Real.exp (-2 * (c * ((J - 1 : ℕ) : ℝ)) ^ ν / ℓ) := rfl
      _ ≤ M * (ε ^ 2 / M) := mul_le_mul_of_nonneg_left hexp_le hM_pos.le
      _ = ε ^ 2 := mul_div_cancel₀ _ hM_pos.ne'

end

end StretchedExponentialTail

/-! ### 3. Symmetric Row-Sum and Toeplitz L2 Operator-Norm Bounds -/

section OperatorNormBounds

/-- **Quadratic-form row-sum bound**: for any real symmetric matrix `A` with row absolute sums at
most `B`, `|v ⬝ᵥ A *ᵥ v| ≤ B * (v ⬝ᵥ v)`. -/
theorem abs_dotProduct_mulVec_le_max_rowAbsSum {n : Type*} [Fintype n] {A : Matrix n n ℝ}
    (hA : A.IsSymm) {B : ℝ} (hrow : ∀ i : n, ∑ j : n, |A i j| ≤ B) (v : n → ℝ) :
    |v ⬝ᵥ A *ᵥ v| ≤ B * (v ⬝ᵥ v) := by
  have hquad : v ⬝ᵥ A *ᵥ v = ∑ i : n, ∑ j : n, A i j * (v i * v j) := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have htwo : ∀ i j : n, 2 * |v i * v j| ≤ v i ^ 2 + v j ^ 2 := fun i j ↦ by
    rw [abs_mul]
    nlinarith [sq_nonneg (|v i| - |v j|), sq_abs (v i), sq_abs (v j)]
  have hsum_left : ∑ i : n, ∑ j : n, |A i j| * v i ^ 2 ≤ B * (v ⬝ᵥ v) := by
    calc ∑ i : n, ∑ j : n, |A i j| * v i ^ 2
        = ∑ i : n, (∑ j : n, |A i j|) * v i ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ (Finset.sum_mul _ _ _).symm
      _ ≤ ∑ i : n, B * v i ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hrow i) (sq_nonneg _)
      _ = B * (v ⬝ᵥ v) := by
          rw [← Finset.mul_sum]; congr 1
          exact Finset.sum_congr rfl fun i _ ↦ sq (v i)
  have hsum_right : ∑ i : n, ∑ j : n, |A i j| * v j ^ 2 ≤ B * (v ⬝ᵥ v) := by
    rw [Finset.sum_comm]
    calc ∑ j : n, ∑ i : n, |A i j| * v j ^ 2
        = ∑ j : n, (∑ i : n, |A j i|) * v j ^ 2 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.sum_mul]; congr 1
          exact Finset.sum_congr rfl fun i _ ↦ by rw [hA.apply i j]
      _ ≤ ∑ j : n, B * v j ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hrow j) (sq_nonneg _)
      _ = B * (v ⬝ᵥ v) := by
          rw [← Finset.mul_sum]; congr 1
          exact Finset.sum_congr rfl fun j _ ↦ sq (v j)
  have h2abs : 2 * |v ⬝ᵥ A *ᵥ v| ≤ 2 * (B * (v ⬝ᵥ v)) := by
    calc 2 * |v ⬝ᵥ A *ᵥ v|
        ≤ 2 * ∑ i : n, ∑ j : n, |A i j * (v i * v j)| := by
          rw [hquad]
          exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)) zero_le_two
      _ = ∑ i : n, ∑ j : n, |A i j| * (2 * |v i * v j|) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [abs_mul]; ring
      _ ≤ ∑ i : n, ∑ j : n, |A i j| * (v i ^ 2 + v j ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (htwo i j) (abs_nonneg _)
      _ = (∑ i : n, ∑ j : n, |A i j| * v i ^ 2) +
            (∑ i : n, ∑ j : n, |A i j| * v j ^ 2) := by
          simp_rw [mul_add, Finset.sum_add_distrib]
      _ ≤ B * (v ⬝ᵥ v) + B * (v ⬝ᵥ v) := add_le_add hsum_left hsum_right
      _ = 2 * (B * (v ⬝ᵥ v)) := by ring
  linarith

/-- **Symmetric row-sum operator-norm bound**: for any real symmetric matrix `A` with row
absolute sums at most `B ≥ 0`, its L2 operator norm satisfies `‖A‖ ≤ B`. -/
theorem isSymm_l2_opNorm_le_rowAbsSum {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsSymm) {B : ℝ} (hB : 0 ≤ B)
    (hrow : ∀ i : n, ∑ j : n, |A i j| ≤ B) : ‖A‖ ≤ B := by
  have hH : A.IsHermitian := isHermitian_iff_isSymm.mpr hA
  rw [Matrix.IsHermitian.l2_opNorm_eq_norm_eigenvalues hH]
  refine (pi_norm_le_iff_of_nonneg hB).mpr fun k ↦ ?_
  rw [Real.norm_eq_abs]
  let v : n → ℝ := ⇑(Matrix.IsHermitian.eigenvectorBasis hH k)
  have hv_norm : v ⬝ᵥ v = 1 := by
    have hnorm1 : ‖Matrix.IsHermitian.eigenvectorBasis hH k‖ ^ 2 = 1 := by
      rw [(Matrix.IsHermitian.eigenvectorBasis hH).orthonormal.1 k, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hnorm1
    simpa [v, Real.norm_eq_abs, sq_abs, dotProduct, sq] using hnorm1
  have heig : Matrix.IsHermitian.eigenvalues hH k = v ⬝ᵥ A *ᵥ v := by
    rw [Matrix.IsHermitian.mulVec_eigenvectorBasis hH k, dotProduct_smul, smul_eq_mul,
      hv_norm, mul_one]
  rw [heig]
  simpa only [hv_norm, mul_one] using abs_dotProduct_mulVec_le_max_rowAbsSum hA hrow v

/-- Nonempty-index version of `Matrix.isSymm_l2_opNorm_le_rowAbsSum`, requiring no explicit `0 ≤ B`
hypothesis. -/
theorem isSymm_l2_opNorm_le_rowAbsSum_of_nonempty {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {A : Matrix n n ℝ} (hA : A.IsSymm) {B : ℝ}
    (hrow : ∀ i : n, ∑ j : n, |A i j| ≤ B) : ‖A‖ ≤ B := by
  obtain ⟨i₀⟩ := ‹Nonempty n›
  exact isSymm_l2_opNorm_le_rowAbsSum hA
    ((Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans (hrow i₀)) hrow

noncomputable section

/-- Row absolute sum bound `∑ j, |T i j| ≤ 1 + 2 * c ^ (-ν) * ℓ` for symmetric Toeplitz matrices
with `a 0 = 1` and stretched-exponential decay (`1 ≤ ν`). -/
theorem rowAbsSum_toeplitz_le_of_exp_decay {N : ℕ} {c ℓ ν : ℝ} (hc : 0 < c) (hℓ : 0 < ℓ)
    (hν : 1 ≤ ν) (a : ℕ → ℝ) (ha0 : a 0 = 1)
    (ha : ∀ k ≥ 1, k < N → |a k| ≤ Real.exp (-(c * (k : ℝ)) ^ ν / ℓ)) (i : Fin N) :
    ∑ j : Fin N, |toeplitz N (fun d ↦ a d.natAbs) i j| ≤ 1 + 2 * c ^ (-ν) * ℓ := by
  have hi_lt := i.isLt
  have hsplit : ∑ j : Fin N, |toeplitz N (fun d ↦ a d.natAbs) i j| =
      |a 0| + ∑ j ∈ Finset.univ.erase i, |a ((i : ℤ) - j).natAbs| := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [toeplitz_apply, sub_self, Int.natAbs_zero]
  have hoff : ∑ j ∈ Finset.univ.erase i, |a ((i : ℤ) - j).natAbs| ≤
      2 * ∑ k ∈ Finset.Ico 1 N, |a k| := by
    let S₁ : Finset (Fin N) := Finset.univ.filter (fun j : Fin N ↦ j.1 < i.1)
    let S₂ : Finset (Fin N) := Finset.univ.filter (fun j : Fin N ↦ i.1 < j.1)
    have herase : Finset.univ.erase i = S₁ ∪ S₂ := by
      ext j
      simp only [S₁, S₂, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        Finset.mem_filter, true_and]
      exact ⟨fun hne ↦ Nat.lt_or_gt.mp (Fin.val_ne_of_ne hne),
        fun h ↦ Fin.ext_iff.not.mpr (by omega)⟩
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [S₁, S₂, Finset.mem_filter] at hj1 hj2
      omega
    have hsub1 : S₁.image (fun j : Fin N ↦ i.1 - j.1) ⊆ Finset.Ico 1 N := by
      intro k hk
      simp only [S₁, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      rcases hk with ⟨j, hj, rfl⟩
      have hj_lt := j.isLt
      simp only [Finset.mem_Ico]
      omega
    have hinj1 : Set.InjOn (fun j : Fin N ↦ i.1 - j.1) (S₁ : Set (Fin N)) := by
      intro j₁ hj₁ j₂ hj₂ hEq
      simp only [S₁, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
      dsimp only at hEq
      exact Fin.ext (by omega)
    have hS₁ : ∑ j ∈ S₁, |a ((i : ℤ) - j).natAbs| ≤ ∑ k ∈ Finset.Ico 1 N, |a k| := by
      have hcongr : ∑ j ∈ S₁, |a ((i : ℤ) - j).natAbs| = ∑ j ∈ S₁, |a (i.1 - j.1)| := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have hnat : ((i : ℤ) - j).natAbs = i.1 - j.1 := by omega
        rw [hnat]
      rw [hcongr, ← Finset.sum_image (f := fun k ↦ |a k|) hinj1]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun _ _ _ ↦ abs_nonneg _
    have hsub2 : S₂.image (fun j : Fin N ↦ j.1 - i.1) ⊆ Finset.Ico 1 N := by
      intro k hk
      simp only [S₂, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      rcases hk with ⟨j, hj, rfl⟩
      have hj_lt := j.isLt
      simp only [Finset.mem_Ico]
      omega
    have hinj2 : Set.InjOn (fun j : Fin N ↦ j.1 - i.1) (S₂ : Set (Fin N)) := by
      intro j₁ hj₁ j₂ hj₂ hEq
      simp only [S₂, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
      dsimp only at hEq
      exact Fin.ext (by omega)
    have hS₂ : ∑ j ∈ S₂, |a ((i : ℤ) - j).natAbs| ≤ ∑ k ∈ Finset.Ico 1 N, |a k| := by
      have hcongr : ∑ j ∈ S₂, |a ((i : ℤ) - j).natAbs| = ∑ j ∈ S₂, |a (j.1 - i.1)| := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have hnat : ((i : ℤ) - j).natAbs = j.1 - i.1 := by omega
        rw [hnat]
      rw [hcongr, ← Finset.sum_image (f := fun k ↦ |a k|) hinj2]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun _ _ _ ↦ abs_nonneg _
    rw [herase, Finset.sum_union hdisj]
    linarith
  let α : ℝ := c ^ ν / ℓ
  have hα : 0 < α := by positivity
  have htail : ∑ k ∈ Finset.Ico 1 N, |a k| ≤ c ^ (-ν) * ℓ := by
    calc ∑ k ∈ Finset.Ico 1 N, |a k|
        ≤ ∑ k ∈ Finset.Ico 1 N, Real.exp (-α * (k : ℝ) ^ ν) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [Finset.mem_Ico] at hk
          refine (ha k hk.1 hk.2).trans_eq ?_
          congr 1; dsimp [α]; rw [Real.mul_rpow hc.le (Nat.cast_nonneg k)]; ring
      _ ≤ α⁻¹ * Real.exp (-α * ((1 - 1 : ℕ) : ℝ) ^ ν) :=
          sum_exp_neg_mul_rpow_le hα hν le_rfl N
      _ = c ^ (-ν) * ℓ := by
          have hν_ne : ν ≠ 0 := (zero_lt_one.trans_le hν).ne'
          simp only [Nat.sub_self, Nat.cast_zero, Real.zero_rpow hν_ne, mul_zero,
            Real.exp_zero, mul_one]
          dsimp [α]; rw [Real.rpow_neg hc.le ν, inv_div, div_eq_inv_mul]
  rw [hsplit, ha0, abs_one]
  linarith

/-- **L2 operator-norm bound** `‖T‖ ≤ 1 + 2 * c ^ (-ν) * ℓ` for symmetric Toeplitz matrices with
`a 0 = 1` and stretched-exponential decay (`1 ≤ ν`). -/
theorem l2_opNorm_toeplitz_le_of_exp_decay {N : ℕ} {c ℓ ν : ℝ} (hc : 0 < c) (hℓ : 0 < ℓ)
    (hν : 1 ≤ ν) (a : ℕ → ℝ) (ha0 : a 0 = 1)
    (ha : ∀ k ≥ 1, k < N → |a k| ≤ Real.exp (-(c * (k : ℝ)) ^ ν / ℓ)) :
    ‖toeplitz N (fun d ↦ a d.natAbs)‖ ≤ 1 + 2 * c ^ (-ν) * ℓ := by
  have hB : 0 ≤ 1 + 2 * c ^ (-ν) * ℓ := by
    have hcν : 0 < c ^ (-ν) := Real.rpow_pos_of_pos hc (-ν)
    positivity
  exact isSymm_l2_opNorm_le_rowAbsSum (isSymm_toeplitz_natAbs N a) hB
    (rowAbsSum_toeplitz_le_of_exp_decay hc hℓ hν a ha0 ha)

/-- **Band-truncated L2 operator-norm bound** `‖T.bandTrunc J‖ ≤ 1 + 2 * c ^ (-ν) * ℓ` for all
bandwidths `J : ℕ`. -/
theorem l2_opNorm_bandTrunc_toeplitz_le_of_exp_decay {N : ℕ} (J : ℕ) {c ℓ ν : ℝ}
    (hc : 0 < c) (hℓ : 0 < ℓ) (hν : 1 ≤ ν) (a : ℕ → ℝ) (ha0 : a 0 = 1)
    (ha : ∀ k ≥ 1, k < N → |a k| ≤ Real.exp (-(c * (k : ℝ)) ^ ν / ℓ)) :
    ‖(toeplitz N (fun d ↦ a d.natAbs)).bandTrunc J‖ ≤ 1 + 2 * c ^ (-ν) * ℓ := by
  have hB : 0 ≤ 1 + 2 * c ^ (-ν) * ℓ := by
    have hcν : 0 < c ^ (-ν) := Real.rpow_pos_of_pos hc (-ν)
    positivity
  refine isSymm_l2_opNorm_le_rowAbsSum ((isSymm_toeplitz_natAbs N a).bandTrunc J) hB fun i ↦ ?_
  refine (Finset.sum_le_sum fun j _ ↦ ?_).trans
    (rowAbsSum_toeplitz_le_of_exp_decay hc hℓ hν a ha0 ha i)
  rw [bandTrunc_apply]
  split_ifs
  · exact le_rfl
  · rw [abs_zero]; exact abs_nonneg _

end

end OperatorNormBounds

/-! ### 4. Fourier-Dirichlet Positivity and Positive Definiteness -/

section FourierPositivity

noncomputable section

/-- Explicit uniform spectral lower bound for truncated exponential-decay Toeplitz symbols:
`1 - 2 e^{-1} - 2 e^{-3} / (1 - e^{-1})`. -/
def expDecaySymbLower : ℝ :=
  1 - 2 * Real.exp (-1) - 2 * Real.exp (-3) / (1 - Real.exp (-1))

/-- Definitional expansion of `Matrix.expDecaySymbLower`. -/
theorem expDecaySymbLower_def :
    expDecaySymbLower = 1 - 2 * Real.exp (-1) - 2 * Real.exp (-3) / (1 - Real.exp (-1)) := by
  rfl

/-- Strict positivity `1 / 10 < Matrix.expDecaySymbLower`. -/
theorem expDecaySymbLower_pos : (1 / 10 : ℝ) < expDecaySymbLower := by
  have he : (27182818283 / 10000000000 : ℝ) < Real.exp 1 := by
    simpa only [show (27182818283 / 10000000000 : ℝ) = 2.7182818283 by norm_num] using
      Real.exp_one_gt_d9
  have hinv_lt : Real.exp (-1) < 10000000000 / 27182818283 := by
    rw [Real.exp_neg]
    exact (inv_lt_iff_one_lt_mul₀ (Real.exp_pos 1)).mpr (by linarith)
  have hinv_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have h1m_pos : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have h1m_num_pos : (0 : ℝ) < 1 - 10000000000 / 27182818283 := by norm_num
  have hexp3 : Real.exp (-3) = (Real.exp (-1)) ^ 3 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h3_lt : Real.exp (-3) < (10000000000 / 27182818283 : ℝ) ^ 3 := by
    rw [hexp3]
    exact pow_lt_pow_left₀ hinv_lt hinv_pos.le (by decide)
  have h1m_gt : 1 - (10000000000 / 27182818283 : ℝ) < 1 - Real.exp (-1) := by linarith
  have hdiv_lt : 2 * Real.exp (-3) / (1 - Real.exp (-1)) <
      2 * (10000000000 / 27182818283 : ℝ) ^ 3 / (1 - 10000000000 / 27182818283) := by
    calc 2 * Real.exp (-3) / (1 - Real.exp (-1))
        < 2 * (10000000000 / 27182818283 : ℝ) ^ 3 / (1 - Real.exp (-1)) :=
          div_lt_div_of_pos_right (by linarith) h1m_pos
      _ ≤ 2 * (10000000000 / 27182818283 : ℝ) ^ 3 / (1 - 10000000000 / 27182818283) :=
          div_le_div_of_nonneg_left (by positivity) h1m_num_pos h1m_gt.le
  rw [expDecaySymbLower_def]
  linarith

/-- Elementary uniform lower bound `Matrix.expDecaySymbLower` for every truncated cosine series
with exponential decay bounds on `k = 1, 2` (nonnegative) and `k ≥ 3`. -/
theorem expDecaySymbLower_le_trig_sum {J : ℕ} (hJ : 1 ≤ J) (b : ℕ → ℝ) (hb1_nn : 0 ≤ b 1)
    (hb1_le : b 1 ≤ Real.exp (-1)) (hb2_nn : 0 ≤ b 2) (hb2_le : b 2 ≤ Real.exp (-2))
    (hb3 : ∀ k ≥ 3, k < J → |b k| ≤ Real.exp (-(k : ℝ))) (θ : ℝ) :
    expDecaySymbLower ≤ 1 + 2 * ∑ k ∈ Finset.Ico 1 J, b k * Real.cos ((k : ℝ) * θ) := by
  have he_gt : 2 < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h2e1_lt : 2 * Real.exp (-1) < 1 := by
    rw [Real.exp_neg]
    exact (mul_inv_lt_iff₀ (Real.exp_pos 1)).mpr (by linarith)
  have h1m_pos : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have htail_pos : 0 < 2 * Real.exp (-3) / (1 - Real.exp (-1)) := by positivity
  have hlow_head : 1 - 2 * Real.exp (-1) ≤
      1 + 2 * b 1 * Real.cos θ + 2 * b 2 * Real.cos (2 * θ) := by
    let x : ℝ := Real.cos θ
    have hx_le : x ≤ 1 := Real.cos_le_one θ
    have hx_ge : -1 ≤ x := Real.neg_one_le_cos θ
    rw [Real.cos_two_mul θ]
    change 1 - 2 * Real.exp (-1) ≤ 1 + 2 * b 1 * x + 2 * b 2 * (2 * x ^ 2 - 1)
    by_cases hcase : 4 * b 2 ≤ b 1
    · have hfac : (1 + 2 * b 1 * x + 2 * b 2 * (2 * x ^ 2 - 1)) - (1 + 2 * b 2 - 2 * b 1) =
          (x + 1) * (4 * b 2 * (x - 1) + 2 * b 1) := by ring
      have h1 : 0 ≤ x + 1 := by linarith
      have h2 : 0 ≤ 4 * b 2 * (x - 1) + 2 * b 1 := by nlinarith
      nlinarith [mul_nonneg h1 h2]
    · have hb2_pos : 0 < b 2 := by linarith
      have he2 : Real.exp (-2) = Real.exp (-1) * Real.exp (-1) := by
        rw [← Real.exp_add]; norm_num
      have h2b2_le : 2 * b 2 ≤ Real.exp (-1) := by
        calc 2 * b 2 ≤ 2 * Real.exp (-2) := by linarith
          _ = (2 * Real.exp (-1)) * Real.exp (-1) := by rw [he2]; ring
          _ ≤ 1 * Real.exp (-1) := mul_le_mul_of_nonneg_right h2e1_lt.le (Real.exp_pos _).le
          _ = Real.exp (-1) := one_mul _
      have hb1_sq : b 1 ^ 2 ≤ 4 * b 2 * Real.exp (-1) := by nlinarith
      have hid : 4 * b 2 * ((1 + 2 * b 1 * x + 2 * b 2 * (2 * x ^ 2 - 1)) -
            (1 - 2 * Real.exp (-1))) =
          (4 * b 2 * x + b 1) ^ 2 + (4 * b 2 * Real.exp (-1) - b 1 ^ 2) +
            4 * b 2 * (Real.exp (-1) - 2 * b 2) := by ring
      have hrhs_nn : 0 ≤ 4 * b 2 * ((1 + 2 * b 1 * x + 2 * b 2 * (2 * x ^ 2 - 1)) -
          (1 - 2 * Real.exp (-1))) := by
        rw [hid]
        nlinarith [sq_nonneg (4 * b 2 * x + b 1)]
      nlinarith
  by_cases hJ1 : J = 1
  · subst hJ1
    rw [Finset.Ico_self, Finset.sum_empty, mul_zero, add_zero, expDecaySymbLower_def]
    linarith [Real.exp_pos (-1)]
  · by_cases hJ2 : J = 2
    · subst hJ2
      have hIco : Finset.Ico 1 2 = {1} := by decide
      rw [hIco, Finset.sum_singleton, Nat.cast_one, one_mul, expDecaySymbLower_def]
      have hcos1 : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
      nlinarith
    · have hJ3 : 3 ≤ J := by omega
      have hsplit : ∑ k ∈ Finset.Ico 1 J, b k * Real.cos ((k : ℝ) * θ) =
          b 1 * Real.cos θ + b 2 * Real.cos (2 * θ) +
            ∑ k ∈ Finset.Ico 3 J, b k * Real.cos ((k : ℝ) * θ) := by
        have h12 : Finset.Ico 1 J = insert 1 (insert 2 (Finset.Ico 3 J)) := by
          ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [h12, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
        norm_num; ring
      have htail_abs : |∑ k ∈ Finset.Ico 3 J, b k * Real.cos ((k : ℝ) * θ)| ≤
          Real.exp (-3) / (1 - Real.exp (-1)) := by
        have hstep1 : |∑ k ∈ Finset.Ico 3 J, b k * Real.cos ((k : ℝ) * θ)| ≤
            ∑ k ∈ Finset.Ico 3 J, Real.exp (-(k : ℝ)) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
          rw [Finset.mem_Ico] at hk; rw [abs_mul]
          exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans
            (hb3 k hk.1 hk.2)
        have hreindex : ∑ k ∈ Finset.Ico 3 J, Real.exp (-(k : ℝ)) =
            ∑ m ∈ Finset.range (J - 3), Real.exp (-3) * (Real.exp (-1)) ^ m := by
          refine Finset.sum_nbij' (fun k ↦ k - 3) (fun m ↦ m + 3) ?_ ?_ ?_ ?_ ?_
          · intro k hk; simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢; omega
          · intro m hm; simp only [Finset.mem_range, Finset.mem_Ico] at hm ⊢; omega
          · intro k hk; simp only [Finset.mem_Ico] at hk; omega
          · intro m _; omega
          · intro k hk
            simp only [Finset.mem_Ico] at hk
            have hk3 : (k : ℝ) = 3 + ((k - 3 : ℕ) : ℝ) := by norm_cast; omega
            rw [hk3, neg_add, Real.exp_add, ← Real.exp_nat_mul]; congr 2; ring
        have hgeom : ∑ m ∈ Finset.range (J - 3), Real.exp (-3) * (Real.exp (-1)) ^ m ≤
            Real.exp (-3) / (1 - Real.exp (-1)) := by
          rw [← Finset.mul_sum,
            geom_sum_eq (Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)).ne]
          have hgeom_eq : (Real.exp (-1) ^ (J - 3) - 1) / (Real.exp (-1) - 1) =
              (1 - Real.exp (-1) ^ (J - 3)) / (1 - Real.exp (-1)) := by
            rw [← neg_div_neg_eq]; ring_nf
          rw [hgeom_eq, ← mul_div_assoc]
          exact div_le_div_of_nonneg_right
            (mul_le_of_le_one_right (Real.exp_pos _).le
              (sub_le_self 1 (pow_nonneg (Real.exp_pos _).le _))) h1m_pos.le
        exact hstep1.trans (hreindex ▸ hgeom)
      have htail_ge : -(Real.exp (-3) / (1 - Real.exp (-1))) ≤
          ∑ k ∈ Finset.Ico 3 J, b k * Real.cos ((k : ℝ) * θ) := (abs_le.mp htail_abs).1
      have h2tail : -(2 * Real.exp (-3) / (1 - Real.exp (-1))) ≤
          2 * ∑ k ∈ Finset.Ico 3 J, b k * Real.cos ((k : ℝ) * θ) := by
        rw [mul_div_assoc]
        linarith
      have hcomb : 1 + 2 * (b 1 * Real.cos θ + b 2 * Real.cos (2 * θ) +
            ∑ k ∈ Finset.Ico 3 J, b k * Real.cos ((k : ℝ) * θ)) =
          (1 + 2 * b 1 * Real.cos θ + 2 * b 2 * Real.cos (2 * θ)) +
            2 * ∑ k ∈ Finset.Ico 3 J, b k * Real.cos ((k : ℝ) * θ) := by ring
      rw [hsplit, hcomb, expDecaySymbLower_def]
      linarith

private lemma integral_cos_int_mul_two_pi (m : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos ((m : ℝ) * θ) =
      if m = 0 then 2 * Real.pi else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp only [Int.cast_zero, zero_mul, Real.cos_zero, ↓reduceIte,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm)]
    have hm_ne : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun t ↦ Real.sin ((m : ℝ) * t) / (m : ℝ)) (Real.cos ((m : ℝ) * θ)) θ := by
      intro θ _
      have hd := ((Real.hasDerivAt_sin ((m : ℝ) * θ)).comp θ
        ((hasDerivAt_id θ).const_mul (m : ℝ))).div_const (m : ℝ)
      simpa only [Function.comp_def, id_eq, mul_one, mul_div_cancel_right₀ _ hm_ne] using hd
    have hint : IntervalIntegrable (fun θ ↦ Real.cos ((m : ℝ) * θ)) MeasureTheory.volume
        0 (2 * Real.pi) :=
      (by fun_prop : Continuous fun θ : ℝ ↦ Real.cos ((m : ℝ) * θ)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hsin2pi : Real.sin ((m : ℝ) * (2 * Real.pi)) = 0 := by
      have h := Real.sin_int_mul_two_pi_sub 0 m
      simp only [sub_zero, Real.sin_zero, neg_zero] at h
      exact h
    simp [hsin2pi]

/-- **Fourier-Dirichlet integral representation** on `(0, 2π)` for symmetric band-truncated
Toeplitz matrices (`1 ≤ J`, `b 0 = 1`). -/
theorem dotProduct_bandTrunc_toeplitz_eq_integral (N : ℕ) {J : ℕ} (hJ : 1 ≤ J) (b : ℕ → ℝ)
    (hb0 : b 0 = 1) (v : Fin N → ℝ) :
    v ⬝ᵥ ((toeplitz N (fun d ↦ b d.natAbs)).bandTrunc J) *ᵥ v =
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (1 + 2 * ∑ k ∈ Finset.Ico 1 J, b k * Real.cos ((k : ℝ) * θ)) *
          ((∑ i : Fin N, v i * Real.cos ((i : ℝ) * θ)) ^ 2 +
            (∑ i : Fin N, v i * Real.sin ((i : ℝ) * θ)) ^ 2) := by
  let S : ℝ → ℝ := fun θ ↦
    (∑ i : Fin N, v i * Real.cos ((i : ℝ) * θ)) ^ 2 +
      (∑ i : Fin N, v i * Real.sin ((i : ℝ) * θ)) ^ 2
  have hS_eq : ∀ θ : ℝ, S θ =
      ∑ i : Fin N, ∑ j : Fin N,
        (v i * v j) * Real.cos ((((i : ℤ) - j : ℤ) : ℝ) * θ) := fun θ ↦ by
    dsimp [S]
    simp only [sq, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hsub : (((i : ℤ) - j : ℤ) : ℝ) * θ = (i : ℝ) * θ - (j : ℝ) * θ := by
      push_cast; ring
    rw [hsub, Real.cos_sub]; ring
  have hint_expand : ∀ θ : ℝ,
      (1 + 2 * ∑ k ∈ Finset.Ico 1 J, b k * Real.cos ((k : ℝ) * θ)) * S θ =
        ∑ p : Fin N × Fin N, (v p.1 * v p.2) *
          (Real.cos ((((p.1 : ℤ) - p.2 : ℤ) : ℝ) * θ) +
            ∑ k ∈ Finset.Ico 1 J, b k *
              (Real.cos (((((p.1 : ℤ) - p.2 : ℤ) - (k : ℤ) : ℤ) : ℝ) * θ) +
                Real.cos (((((p.1 : ℤ) - p.2 : ℤ) + (k : ℤ) : ℤ) : ℝ) * θ))) := by
    intro θ
    rw [hS_eq θ, Finset.mul_sum]
    conv_rhs => rw [Fintype.sum_prod_type]; dsimp only
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hprod : ∀ k : ℕ, 2 * Real.cos ((k : ℝ) * θ) *
        Real.cos ((((i : ℤ) - j : ℤ) : ℝ) * θ) =
        Real.cos (((((i : ℤ) - j : ℤ) - (k : ℤ) : ℤ) : ℝ) * θ) +
          Real.cos (((((i : ℤ) - j : ℤ) + (k : ℤ) : ℤ) : ℝ) * θ) := fun k ↦ by
      rw [Real.two_mul_cos_mul_cos]
      have h1 : Real.cos ((k : ℝ) * θ - (((i : ℤ) - j : ℤ) : ℝ) * θ) =
          Real.cos (((((i : ℤ) - j : ℤ) - (k : ℤ) : ℤ) : ℝ) * θ) := by
        rw [← Real.cos_neg]; congr 1; push_cast; ring
      have h2 : Real.cos ((k : ℝ) * θ + (((i : ℤ) - j : ℤ) : ℝ) * θ) =
          Real.cos (((((i : ℤ) - j : ℤ) + (k : ℤ) : ℤ) : ℝ) * θ) := by
        congr 1; push_cast; ring
      rw [h1, h2]
    calc (1 + 2 * ∑ k ∈ Finset.Ico 1 J, b k * Real.cos ((k : ℝ) * θ)) *
          ((v i * v j) * Real.cos ((((i : ℤ) - j : ℤ) : ℝ) * θ))
        = (v i * v j) * Real.cos ((((i : ℤ) - j : ℤ) : ℝ) * θ) +
            ∑ k ∈ Finset.Ico 1 J, (v i * v j) *
              (b k * (2 * Real.cos ((k : ℝ) * θ) *
                Real.cos ((((i : ℤ) - j : ℤ) : ℝ) * θ))) := by
          rw [add_mul, one_mul, Finset.mul_sum, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          ring
      _ = (v i * v j) * (Real.cos ((((i : ℤ) - j : ℤ) : ℝ) * θ) +
            ∑ k ∈ Finset.Ico 1 J, b k * (2 * Real.cos ((k : ℝ) * θ) *
              Real.cos ((((i : ℤ) - j : ℤ) : ℝ) * θ))) := by
          rw [mul_add, Finset.mul_sum]
      _ = _ := by
          simp_rw [hprod]
  simp_rw [show (∑ i : Fin N, v i * Real.cos ((i : ℝ) * _)) ^ 2 +
      (∑ i : Fin N, v i * Real.sin ((i : ℝ) * _)) ^ 2 = S _ from rfl, hint_expand]
  rw [intervalIntegral.integral_finsetSum]
  · have hp : ∀ p ∈ (Finset.univ : Finset (Fin N × Fin N)),
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (v p.1 * v p.2) *
            (Real.cos ((((p.1 : ℤ) - p.2 : ℤ) : ℝ) * θ) +
              ∑ k ∈ Finset.Ico 1 J, b k *
                (Real.cos (((((p.1 : ℤ) - p.2 : ℤ) - (k : ℤ) : ℤ) : ℝ) * θ) +
                  Real.cos (((((p.1 : ℤ) - p.2 : ℤ) + (k : ℤ) : ℤ) : ℝ) * θ))) =
        (2 * Real.pi) * (v p.1 * ((toeplitz N (fun d ↦ b d.natAbs)).bandTrunc J) p.1 p.2 *
          v p.2) := by
      intro p _
      let d : ℤ := (p.1 : ℤ) - p.2
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add]
      · rw [intervalIntegral.integral_finsetSum]
        · have hcos_sum : ∀ k ∈ Finset.Ico 1 J,
              ∫ θ in (0 : ℝ)..(2 * Real.pi),
                b k * (Real.cos (((d - (k : ℤ) : ℤ) : ℝ) * θ) +
                  Real.cos (((d + (k : ℤ) : ℤ) : ℝ) * θ)) =
              b k * ((if d - (k : ℤ) = 0 then 2 * Real.pi else 0) +
                (if d + (k : ℤ) = 0 then 2 * Real.pi else 0)) := fun k _ ↦ by
            rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add]
            · rw [integral_cos_int_mul_two_pi, integral_cos_int_mul_two_pi]
            · exact (by fun_prop : Continuous fun θ : ℝ ↦
                Real.cos (((d - (k : ℤ) : ℤ) : ℝ) * θ)).intervalIntegrable _ _
            · exact (by fun_prop : Continuous fun θ : ℝ ↦
                Real.cos (((d + (k : ℤ) : ℤ) : ℝ) * θ)).intervalIntegrable _ _
          rw [Finset.sum_congr rfl hcos_sum, integral_cos_int_mul_two_pi d]
          have hval : (if d = 0 then 2 * Real.pi else 0) +
                ∑ k ∈ Finset.Ico 1 J, b k *
                  ((if d - (k : ℤ) = 0 then 2 * Real.pi else 0) +
                    (if d + (k : ℤ) = 0 then 2 * Real.pi else 0)) =
              (2 * Real.pi) * ((toeplitz N (fun d ↦ b d.natAbs)).bandTrunc J p.1 p.2) := by
            rw [bandTrunc_apply, toeplitz_apply]
            change (if d = 0 then 2 * Real.pi else 0) +
                  ∑ k ∈ Finset.Ico 1 J, b k *
                    ((if d - (k : ℤ) = 0 then 2 * Real.pi else 0) +
                      (if d + (k : ℤ) = 0 then 2 * Real.pi else 0)) =
                (2 * Real.pi) * (if d.natAbs < J then b d.natAbs else 0)
            by_cases hd0 : d = 0
            · have hzero : ∀ k ∈ Finset.Ico 1 J,
                  b k * ((if d - (k : ℤ) = 0 then 2 * Real.pi else 0) +
                    (if d + (k : ℤ) = 0 then 2 * Real.pi else 0)) = 0 := fun k hk ↦ by
                rw [Finset.mem_Ico] at hk
                rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
                  add_zero, mul_zero]
              rw [Finset.sum_eq_zero hzero, add_zero, ite_eq_left_iff.mpr (fun h ↦ absurd hd0 h),
                hd0, Int.natAbs_zero, ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : 0 < J) h),
                hb0, mul_one]
            · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hd0), zero_add]
              by_cases hlt : d.natAbs < J
              · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)]
                have hmem : d.natAbs ∈ Finset.Ico 1 J :=
                  Finset.mem_Ico.mpr ⟨Int.natAbs_pos.mpr hd0, hlt⟩
                rw [Finset.sum_eq_single d.natAbs]
                · by_cases hdpos : 0 < d
                  · rw [ite_eq_left_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
                      add_zero, mul_comm]
                  · rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega),
                      zero_add, mul_comm]
                · intro k hk hne
                  rw [Finset.mem_Ico] at hk
                  rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
                    add_zero, mul_zero]
                · intro hnm; exact absurd hmem hnm
              · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlt), mul_zero]
                refine Finset.sum_eq_zero fun k hk ↦ ?_
                rw [Finset.mem_Ico] at hk
                rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
                  add_zero, mul_zero]
          rw [hval]; ring
        · intro k _
          exact (by fun_prop : Continuous fun θ : ℝ ↦ b k *
            (Real.cos (((d - (k : ℤ) : ℤ) : ℝ) * θ) +
              Real.cos (((d + (k : ℤ) : ℤ) : ℝ) * θ))).intervalIntegrable _ _
      · exact (by fun_prop : Continuous fun θ : ℝ ↦
          Real.cos (((d : ℤ) : ℝ) * θ)).intervalIntegrable _ _
      · exact (by fun_prop : Continuous fun θ : ℝ ↦ ∑ k ∈ Finset.Ico 1 J, b k *
          (Real.cos (((d - (k : ℤ) : ℤ) : ℝ) * θ) +
            Real.cos (((d + (k : ℤ) : ℤ) : ℝ) * θ))).intervalIntegrable _ _
    rw [Finset.sum_congr rfl hp, ← Finset.mul_sum,
      ← mul_assoc, inv_mul_cancel₀ (by positivity : 2 * Real.pi ≠ 0), one_mul,
      Fintype.sum_prod_type]
    dsimp only
    simp only [dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  · intro p _
    exact (by fun_prop : Continuous fun θ : ℝ ↦ (v p.1 * v p.2) *
      (Real.cos ((((p.1 : ℤ) - p.2 : ℤ) : ℝ) * θ) +
        ∑ k ∈ Finset.Ico 1 J, b k *
          (Real.cos (((((p.1 : ℤ) - p.2 : ℤ) - (k : ℤ) : ℤ) : ℝ) * θ) +
            Real.cos (((((p.1 : ℤ) - p.2 : ℤ) + (k : ℤ) : ℤ) : ℝ) * θ)))
      ).intervalIntegrable _ _

/-- **Quadratic-form spectral gap lower bound**: `expDecaySymbLower * (v ⬝ᵥ v) ≤ v ⬝ᵥ B *ᵥ v` for
truncated symmetric Toeplitz matrices under exponential decay (`1 ≤ J`). -/
theorem expDecaySymbLower_mul_dotProduct_le_bandTrunc_toeplitz {N J : ℕ} (hJ : 1 ≤ J)
    (b : ℕ → ℝ) (hb0 : b 0 = 1) (hb1_nn : 0 ≤ b 1) (hb1_le : b 1 ≤ Real.exp (-1))
    (hb2_nn : 0 ≤ b 2) (hb2_le : b 2 ≤ Real.exp (-2))
    (hb3 : ∀ k ≥ 3, k < J → |b k| ≤ Real.exp (-(k : ℝ))) (v : Fin N → ℝ) :
    expDecaySymbLower * (v ⬝ᵥ v) ≤
      v ⬝ᵥ ((toeplitz N (fun d ↦ b d.natAbs)).bandTrunc J) *ᵥ v := by
  have hid1 : (toeplitz N (fun d ↦ if d = 0 then (1 : ℝ) else 0)).bandTrunc 1 = 1 := by
    ext i j
    rw [bandTrunc_apply, toeplitz_apply]
    by_cases hij : i = j
    · subst hij; simp [Matrix.one_apply_eq]
    · have hnat : ¬ Int.natAbs ((i : ℤ) - j) < 1 := by
        have hne : i.1 ≠ j.1 := Fin.val_ne_of_ne hij; omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnat), Matrix.one_apply_ne hij]
  have hv_int : v ⬝ᵥ v = (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ((∑ i : Fin N, v i * Real.cos ((i : ℝ) * θ)) ^ 2 +
        (∑ i : Fin N, v i * Real.sin ((i : ℝ) * θ)) ^ 2) := by
    have h1 := dotProduct_bandTrunc_toeplitz_eq_integral N (J := 1) le_rfl
      (fun k ↦ if k = 0 then (1 : ℝ) else 0) rfl v
    have htoe : toeplitz N (fun d : ℤ ↦ if d.natAbs = 0 then (1 : ℝ) else 0) =
        toeplitz N (fun d : ℤ ↦ if d = 0 then (1 : ℝ) else 0) := by
      ext i j; simp [toeplitz_apply]
    rw [htoe, hid1, one_mulVec] at h1
    simp_rw [Finset.Ico_self, Finset.sum_empty, mul_zero, add_zero] at h1
    simpa only [one_mul] using h1
  rw [hv_int, dotProduct_bandTrunc_toeplitz_eq_integral N hJ b hb0 v]
  have hpi_nn : 0 ≤ (2 * Real.pi)⁻¹ := by positivity
  rw [mul_left_comm, ← intervalIntegral.integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ hpi_nn
  refine intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ 2 * Real.pi) ?_ ?_ ?_
  · exact (by fun_prop : Continuous fun θ : ℝ ↦ expDecaySymbLower *
      ((∑ i : Fin N, v i * Real.cos ((i : ℝ) * θ)) ^ 2 +
        (∑ i : Fin N, v i * Real.sin ((i : ℝ) * θ)) ^ 2)).intervalIntegrable _ _
  · exact (by fun_prop : Continuous fun θ : ℝ ↦
      (1 + 2 * ∑ k ∈ Finset.Ico 1 J, b k * Real.cos ((k : ℝ) * θ)) *
        ((∑ i : Fin N, v i * Real.cos ((i : ℝ) * θ)) ^ 2 +
          (∑ i : Fin N, v i * Real.sin ((i : ℝ) * θ)) ^ 2)).intervalIntegrable _ _
  · intro θ _
    exact mul_le_mul_of_nonneg_right
      (expDecaySymbLower_le_trig_sum hJ b hb1_nn hb1_le hb2_nn hb2_le hb3 θ)
      (add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- **Positive definiteness of band-truncated exponential-decay Toeplitz matrices** (`1 ≤ J`). -/
theorem posDef_bandTrunc_toeplitz_of_exp_decay {N J : ℕ} (hJ : 1 ≤ J) (b : ℕ → ℝ)
    (hb0 : b 0 = 1) (hb1_nn : 0 ≤ b 1) (hb1_le : b 1 ≤ Real.exp (-1)) (hb2_nn : 0 ≤ b 2)
    (hb2_le : b 2 ≤ Real.exp (-2)) (hb3 : ∀ k ≥ 3, k < J → |b k| ≤ Real.exp (-(k : ℝ))) :
    ((toeplitz N (fun d ↦ b d.natAbs)).bandTrunc J).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos
    ((isHermitian_toeplitz_natAbs N b).bandTrunc J) fun v hv ↦ ?_
  simp only [star_trivial]
  have hv_pos : 0 < v ⬝ᵥ v := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
    exact lt_of_lt_of_le (mul_self_pos.mpr hi₀)
      (Finset.single_le_sum (fun i _ ↦ mul_self_nonneg (v i)) (Finset.mem_univ i₀))
  have hlow_pos : 0 < expDecaySymbLower :=
    (by norm_num : (0 : ℝ) < 1 / 10).trans expDecaySymbLower_pos
  exact (mul_pos hlow_pos hv_pos).trans_le
    (expDecaySymbLower_mul_dotProduct_le_bandTrunc_toeplitz hJ b hb0 hb1_nn hb1_le hb2_nn hb2_le
      hb3 v)

/-- **Uniform minimum-eigenvalue lower bound** `Matrix.expDecaySymbLower ≤ λ_min(B)` for `1 ≤ N`
and `1 ≤ J`. -/
theorem expDecaySymbLower_le_minEigenvalue_bandTrunc_toeplitz {N J : ℕ} [Nonempty (Fin N)]
    (hJ : 1 ≤ J) (b : ℕ → ℝ) (hb0 : b 0 = 1) (hb1_nn : 0 ≤ b 1)
    (hb1_le : b 1 ≤ Real.exp (-1)) (hb2_nn : 0 ≤ b 2) (hb2_le : b 2 ≤ Real.exp (-2))
    (hb3 : ∀ k ≥ 3, k < J → |b k| ≤ Real.exp (-(k : ℝ))) :
    expDecaySymbLower ≤
      Matrix.IsHermitian.minEigenvalue ((isHermitian_toeplitz_natAbs N b).bandTrunc J) := by
  have hB : ((toeplitz N (fun d ↦ b d.natAbs)).bandTrunc J).IsHermitian :=
    (isHermitian_toeplitz_natAbs N b).bandTrunc J
  obtain ⟨k, hk⟩ := (Matrix.IsHermitian.isLeast_range_eigenvalues_minEigenvalue hB).1
  let v : Fin N → ℝ := ⇑(Matrix.IsHermitian.eigenvectorBasis hB k)
  have hv_norm : v ⬝ᵥ v = 1 := by
    have hnorm1 : ‖Matrix.IsHermitian.eigenvectorBasis hB k‖ ^ 2 = 1 := by
      rw [(Matrix.IsHermitian.eigenvectorBasis hB).orthonormal.1 k, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hnorm1
    simpa [v, Real.norm_eq_abs, sq_abs, dotProduct, sq] using hnorm1
  have heig : Matrix.IsHermitian.minEigenvalue hB =
      v ⬝ᵥ ((toeplitz N (fun d ↦ b d.natAbs)).bandTrunc J) *ᵥ v := by
    rw [← hk, Matrix.IsHermitian.mulVec_eigenvectorBasis hB k, dotProduct_smul, smul_eq_mul,
      hv_norm, mul_one]
  change expDecaySymbLower ≤ Matrix.IsHermitian.minEigenvalue hB
  rw [heig]
  simpa only [hv_norm, mul_one] using
    expDecaySymbLower_mul_dotProduct_le_bandTrunc_toeplitz hJ b hb0 hb1_nn hb1_le hb2_nn hb2_le
      hb3 v

/-- **Positive semidefiniteness for all bandwidths `J : ℕ` and dimensions `N : ℕ`**. -/
theorem posSemidef_bandTrunc_toeplitz_of_exp_decay (N J : ℕ) (b : ℕ → ℝ) (hb0 : b 0 = 1)
    (hb1_nn : 0 ≤ b 1) (hb1_le : b 1 ≤ Real.exp (-1)) (hb2_nn : 0 ≤ b 2)
    (hb2_le : b 2 ≤ Real.exp (-2)) (hb3 : ∀ k ≥ 3, k < J → |b k| ≤ Real.exp (-(k : ℝ))) :
    ((toeplitz N (fun d ↦ b d.natAbs)).bandTrunc J).PosSemidef := by
  cases J with
  | zero => rw [bandTrunc_zero_band]; exact PosSemidef.zero
  | succ m =>
    exact (posDef_bandTrunc_toeplitz_of_exp_decay (Nat.succ_pos m) b hb0 hb1_nn hb1_le hb2_nn
      hb2_le hb3).posSemidef

/-- **Positive definiteness of full untruncated exponential-decay Toeplitz matrices** (`J = N`). -/
theorem posDef_toeplitz_of_exp_decay (N : ℕ) (b : ℕ → ℝ) (hb0 : b 0 = 1) (hb1_nn : 0 ≤ b 1)
    (hb1_le : b 1 ≤ Real.exp (-1)) (hb2_nn : 0 ≤ b 2) (hb2_le : b 2 ≤ Real.exp (-2))
    (hb3 : ∀ k ≥ 3, k < N → |b k| ≤ Real.exp (-(k : ℝ))) :
    (toeplitz N (fun d ↦ b d.natAbs)).PosDef := by
  cases N with
  | zero =>
    refine PosDef.of_dotProduct_mulVec_pos (isHermitian_toeplitz_natAbs 0 b) fun v hv ↦ ?_
    exact absurd (Subsingleton.elim v 0) hv
  | succ m =>
    rw [← bandTrunc_eq_self_of_le le_rfl (toeplitz (m + 1) (fun d ↦ b d.natAbs))]
    exact posDef_bandTrunc_toeplitz_of_exp_decay (Nat.succ_pos m) b hb0 hb1_nn hb1_le hb2_nn
      hb2_le hb3

/-- **Uniform minimum-eigenvalue lower bound** `Matrix.expDecaySymbLower ≤ λ_min(T)` for full
untruncated exponential-decay Toeplitz matrices (`1 ≤ N`). -/
theorem expDecaySymbLower_le_minEigenvalue_toeplitz {N : ℕ} [Nonempty (Fin N)] (b : ℕ → ℝ)
    (hb0 : b 0 = 1) (hb1_nn : 0 ≤ b 1) (hb1_le : b 1 ≤ Real.exp (-1)) (hb2_nn : 0 ≤ b 2)
    (hb2_le : b 2 ≤ Real.exp (-2)) (hb3 : ∀ k ≥ 3, k < N → |b k| ≤ Real.exp (-(k : ℝ))) :
    expDecaySymbLower ≤ Matrix.IsHermitian.minEigenvalue (isHermitian_toeplitz_natAbs N b) := by
  have hN : 1 ≤ N :=
    Nat.succ_le_of_lt (by simpa only [Fintype.card_fin] using Fintype.card_pos (α := Fin N))
  have heq : (toeplitz N (fun d ↦ b d.natAbs)).bandTrunc N =
      toeplitz N (fun d ↦ b d.natAbs) := bandTrunc_eq_self_of_le le_rfl _
  have hcongr := Matrix.IsHermitian.minEigenvalue_congr heq
    ((isHermitian_toeplitz_natAbs N b).bandTrunc N) (isHermitian_toeplitz_natAbs N b)
  rw [← hcongr]
  exact expDecaySymbLower_le_minEigenvalue_bandTrunc_toeplitz hN b hb0 hb1_nn hb1_le hb2_nn
    hb2_le hb3

private lemma exp_neg_kernel_le {c ℓ ν : ℝ} (hc : 0 < c) (hν : 1 ≤ ν) (hℓ_pos : 0 < ℓ)
    (hℓ_le : ℓ ≤ c ^ ν) {k : ℕ} (hk : 1 ≤ k) {fk : ℝ} (hfk : c * (k : ℝ) ≤ fk) :
    Real.exp (-fk ^ ν / ℓ) ≤ Real.exp (-(k : ℝ)) := by
  apply Real.exp_le_exp.mpr
  have hk_rpow : (k : ℝ) ≤ (k : ℝ) ^ ν := by
    calc (k : ℝ) = (k : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (k : ℝ) ^ ν := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hk) hν
  have hfk_rpow : c ^ ν * (k : ℝ) ^ ν ≤ fk ^ ν := by
    rw [← Real.mul_rpow hc.le (Nat.cast_nonneg k)]
    exact Real.rpow_le_rpow (mul_nonneg hc.le (Nat.cast_nonneg k)) hfk (zero_le_one.trans hν)
  have hdiv : (k : ℝ) ≤ fk ^ ν / ℓ := by
    rw [le_div_iff₀ hℓ_pos]
    calc (k : ℝ) * ℓ ≤ (k : ℝ) * c ^ ν := mul_le_mul_of_nonneg_left hℓ_le (Nat.cast_nonneg k)
      _ ≤ (k : ℝ) ^ ν * c ^ ν := mul_le_mul_of_nonneg_right hk_rpow (Real.rpow_pos_of_pos hc ν).le
      _ = c ^ ν * (k : ℝ) ^ ν := mul_comm _ _
      _ ≤ fk ^ ν := hfk_rpow
  rw [neg_div]
  linarith

/-- **Stretched-exponential kernel positivity**: for `f 0 = 0`, `c k ≤ f k` (`k ≥ 1`), `1 ≤ ν`,
and `0 < ℓ ≤ c ^ ν`, band-truncated kernel matrices with entries `exp(-f(|i - j|)^ν / ℓ)` are
positive definite whenever `1 ≤ J`. -/
theorem posDef_bandTrunc_exp_kernel {N J : ℕ} (hJ : 1 ≤ J) {c ℓ ν : ℝ} (hc : 0 < c)
    (hν : 1 ≤ ν) (hℓ_pos : 0 < ℓ) (hℓ_le : ℓ ≤ c ^ ν) (f : ℕ → ℝ) (hf0 : f 0 = 0)
    (hf_ge : ∀ k ≥ 1, k < N → c * (k : ℝ) ≤ f k) :
    ((toeplitz N (fun d ↦ Real.exp (-f d.natAbs ^ ν / ℓ))).bandTrunc J).PosDef := by
  by_cases hN : N = 0
  · subst hN
    refine PosDef.of_dotProduct_mulVec_pos
      ((isHermitian_toeplitz_natAbs 0 (fun k ↦ Real.exp (-f k ^ ν / ℓ))).bandTrunc J)
      fun v hv ↦ absurd (Subsingleton.elim v 0) hv
  · let b' : ℕ → ℝ := fun k ↦ if k < N then Real.exp (-f k ^ ν / ℓ) else Real.exp (-(k : ℝ))
    have hmat : (toeplitz N (fun d ↦ Real.exp (-f d.natAbs ^ ν / ℓ))).bandTrunc J =
        (toeplitz N (fun d ↦ b' d.natAbs)).bandTrunc J := by
      ext i j
      simp only [bandTrunc_apply, toeplitz_apply]
      split_ifs
      · dsimp [b']
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : ((i : ℤ) - j).natAbs < N) h)]
      · rfl
    have hb0 : b' 0 = 1 := by
      have hν_ne : ν ≠ 0 := (zero_lt_one.trans_le hν).ne'
      dsimp [b']
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : 0 < N) h), hf0, Real.zero_rpow hν_ne,
        neg_zero, zero_div, Real.exp_zero]
    have hb_le : ∀ k ≥ 1, b' k ≤ Real.exp (-(k : ℝ)) := fun k hk ↦ by
      dsimp [b']
      split_ifs with hkN
      · exact exp_neg_kernel_le hc hν hℓ_pos hℓ_le hk (hf_ge k hk hkN)
      · exact le_rfl
    have hb_nn : ∀ k, 0 ≤ b' k := fun k ↦ by
      dsimp [b']; split_ifs <;> exact (Real.exp_pos _).le
    rw [hmat]
    refine posDef_bandTrunc_toeplitz_of_exp_decay hJ b' hb0 (hb_nn 1)
      (by simpa only [Nat.cast_one] using hb_le 1 le_rfl)
      (hb_nn 2) (by simpa only [Nat.cast_ofNat] using hb_le 2 (by decide))
      fun k hk _ ↦ ?_
    rw [abs_of_nonneg (hb_nn k)]
    exact hb_le k (by omega)

/-- **Stretched-exponential kernel positive semidefiniteness** for all bandwidths `J : ℕ` and
dimensions `N : ℕ`. -/
theorem posSemidef_bandTrunc_exp_kernel (N J : ℕ) {c ℓ ν : ℝ} (hc : 0 < c) (hν : 1 ≤ ν)
    (hℓ_pos : 0 < ℓ) (hℓ_le : ℓ ≤ c ^ ν) (f : ℕ → ℝ) (hf0 : f 0 = 0)
    (hf_ge : ∀ k ≥ 1, k < N → c * (k : ℝ) ≤ f k) :
    ((toeplitz N (fun d ↦ Real.exp (-f d.natAbs ^ ν / ℓ))).bandTrunc J).PosSemidef := by
  cases J with
  | zero => rw [bandTrunc_zero_band]; exact PosSemidef.zero
  | succ m =>
    exact (posDef_bandTrunc_exp_kernel (Nat.succ_pos m) hc hν hℓ_pos hℓ_le f hf0 hf_ge
      ).posSemidef

/-- **Full stretched-exponential kernel positivity** (`J = N`). -/
theorem posDef_exp_kernel (N : ℕ) {c ℓ ν : ℝ} (hc : 0 < c) (hν : 1 ≤ ν) (hℓ_pos : 0 < ℓ)
    (hℓ_le : ℓ ≤ c ^ ν) (f : ℕ → ℝ) (hf0 : f 0 = 0)
    (hf_ge : ∀ k ≥ 1, k < N → c * (k : ℝ) ≤ f k) :
    (toeplitz N (fun d ↦ Real.exp (-f d.natAbs ^ ν / ℓ))).PosDef := by
  cases N with
  | zero =>
    refine PosDef.of_dotProduct_mulVec_pos
      (isHermitian_toeplitz_natAbs 0 (fun k ↦ Real.exp (-f k ^ ν / ℓ)))
      fun v hv ↦ absurd (Subsingleton.elim v 0) hv
  | succ m =>
    rw [← bandTrunc_eq_self_of_le le_rfl
      (toeplitz (m + 1) (fun d ↦ Real.exp (-f d.natAbs ^ ν / ℓ)))]
    exact posDef_bandTrunc_exp_kernel (Nat.succ_pos m) hc hν hℓ_pos hℓ_le f hf0 hf_ge

/-- **Normed-space distance kernel positivity**: if `‖e i - e j‖ = f |i - j|` with `f 0 = 0`,
`c k ≤ f k` (`k ≥ 1`), `1 ≤ ν`, and `0 < ℓ ≤ c ^ ν`, then the band-truncated kernel matrix
`(Γ.bandTrunc J)` for `Γ i j = exp (-‖e i - e j‖ ^ ν / ℓ)` is positive definite for `1 ≤ J`. -/
theorem posDef_bandTrunc_norm_kernel {E : Type*} [SeminormedAddCommGroup E] {N J : ℕ}
    (hJ : 1 ≤ J) {c ℓ ν : ℝ} (hc : 0 < c) (hν : 1 ≤ ν) (hℓ_pos : 0 < ℓ) (hℓ_le : ℓ ≤ c ^ ν)
    (e : Fin N → E) (f : ℕ → ℝ) (hf0 : f 0 = 0)
    (hdist : ∀ i j : Fin N, ‖e i - e j‖ = f ((i : ℤ) - j).natAbs)
    (hf_ge : ∀ k ≥ 1, k < N → c * (k : ℝ) ≤ f k) :
    ((Matrix.of fun i j : Fin N ↦ Real.exp (-‖e i - e j‖ ^ ν / ℓ)).bandTrunc J).PosDef := by
  have hmat : Matrix.of (fun i j : Fin N ↦ Real.exp (-‖e i - e j‖ ^ ν / ℓ)) =
      toeplitz N (fun d ↦ Real.exp (-f d.natAbs ^ ν / ℓ)) := by
    ext i j; simp only [of_apply, toeplitz_apply, hdist i j]
  rw [hmat]
  exact posDef_bandTrunc_exp_kernel hJ hc hν hℓ_pos hℓ_le f hf0 hf_ge

/-- **Normed-space distance kernel positive semidefiniteness** for all bandwidths `J : ℕ`. -/
theorem posSemidef_bandTrunc_norm_kernel {E : Type*} [SeminormedAddCommGroup E] (N J : ℕ)
    {c ℓ ν : ℝ} (hc : 0 < c) (hν : 1 ≤ ν) (hℓ_pos : 0 < ℓ) (hℓ_le : ℓ ≤ c ^ ν)
    (e : Fin N → E) (f : ℕ → ℝ) (hf0 : f 0 = 0)
    (hdist : ∀ i j : Fin N, ‖e i - e j‖ = f ((i : ℤ) - j).natAbs)
    (hf_ge : ∀ k ≥ 1, k < N → c * (k : ℝ) ≤ f k) :
    ((Matrix.of fun i j : Fin N ↦ Real.exp (-‖e i - e j‖ ^ ν / ℓ)).bandTrunc J).PosSemidef := by
  have hmat : Matrix.of (fun i j : Fin N ↦ Real.exp (-‖e i - e j‖ ^ ν / ℓ)) =
      toeplitz N (fun d ↦ Real.exp (-f d.natAbs ^ ν / ℓ)) := by
    ext i j; simp only [of_apply, toeplitz_apply, hdist i j]
  rw [hmat]
  exact posSemidef_bandTrunc_exp_kernel N J hc hν hℓ_pos hℓ_le f hf0 hf_ge

end

end FourierPositivity

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

noncomputable section

/-- **Non-diagonal-dominant positive-definite witness (`N = 5`)**: for `a k = Real.exp (-k)`, the
`5 × 5` Toeplitz matrix `T = toeplitz 5 (fun d ↦ a d.natAbs)` fails row diagonal dominance at the
middle row `2` (`T 2 2 = 1 < ∑_{j ≠ 2} |T 2 j|`), yet `T` and all its band truncations
`T.bandTrunc J` (`1 ≤ J`) are strictly positive definite (and `PosSemidef` for all `J`). -/
theorem expDecay_not_rowDiagDominant_yet_posDef_witness :
    let a : ℕ → ℝ := fun k ↦ Real.exp (-(k : ℝ))
    let T : Matrix (Fin 5) (Fin 5) ℝ := toeplitz 5 (fun d ↦ a d.natAbs)
    let i₂ : Fin 5 := ⟨2, by decide⟩
    T i₂ i₂ < ∑ j ∈ Finset.univ.erase i₂, |T i₂ j| ∧
      T.PosDef ∧
      expDecaySymbLower ≤
        Matrix.IsHermitian.minEigenvalue (isHermitian_toeplitz_natAbs 5 a) ∧
      (∀ J : ℕ, 1 ≤ J → (T.bandTrunc J).PosDef) ∧
      (∀ J : ℕ, (T.bandTrunc J).PosSemidef) := by
  dsimp only
  let a : ℕ → ℝ := fun k ↦ Real.exp (-(k : ℝ))
  let T : Matrix (Fin 5) (Fin 5) ℝ := toeplitz 5 (fun d ↦ a d.natAbs)
  let i₂ : Fin 5 := ⟨2, by decide⟩
  have hT_diag : T i₂ i₂ = 1 := by simp [T, a, toeplitz_apply]
  have hrow_eq : ∑ j ∈ Finset.univ.erase i₂, |T i₂ j| =
      2 * (Real.exp (-1) + Real.exp (-2)) := by
    have hsplit : ∑ j : Fin 5, |T i₂ j| =
        |T i₂ i₂| + ∑ j ∈ Finset.univ.erase i₂, |T i₂ j| :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ i₂)).symm
    have hfull : ∑ j : Fin 5, |T i₂ j| = 1 + 2 * (Real.exp (-1) + Real.exp (-2)) := by
      rw [Fin.sum_univ_five]
      have h0 : ((i₂ : ℤ) - ((0 : Fin 5) : ℕ)).natAbs = 2 := by decide
      have h1 : ((i₂ : ℤ) - ((1 : Fin 5) : ℕ)).natAbs = 1 := by decide
      have h2 : ((i₂ : ℤ) - ((2 : Fin 5) : ℕ)).natAbs = 0 := by decide
      have h3 : ((i₂ : ℤ) - ((3 : Fin 5) : ℕ)).natAbs = 1 := by decide
      have h4 : ((i₂ : ℤ) - ((4 : Fin 5) : ℕ)).natAbs = 2 := by decide
      simp only [T, a, toeplitz_apply, h0, h1, h2, h3, h4, Nat.cast_zero, neg_zero,
        Real.exp_zero, abs_one, Nat.cast_one, Nat.cast_ofNat, abs_of_pos (Real.exp_pos _)]
      ring
    rw [hT_diag, abs_one] at hsplit
    linarith
  have he_lt : Real.exp 1 < 68 / 25 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h25_lt : 25 / 68 < Real.exp (-1) := by
    rw [Real.exp_neg]
    exact (lt_inv_comm₀ (by norm_num) (Real.exp_pos 1)).mpr (by norm_num; exact he_lt)
  have he2 : Real.exp (-2) = (Real.exp (-1)) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  have hsq_lt : (25 / 68 : ℝ) ^ 2 < Real.exp (-2) := by
    rw [he2]; exact pow_lt_pow_left₀ h25_lt (by norm_num) (by decide)
  have hnot_dom : T i₂ i₂ < ∑ j ∈ Finset.univ.erase i₂, |T i₂ j| := by
    rw [hT_diag, hrow_eq]; nlinarith
  have ha0 : a 0 = 1 := by simp [a]
  have ha1_nn : 0 ≤ a 1 := (Real.exp_pos _).le
  have ha1_le : a 1 ≤ Real.exp (-1) := by simp [a]
  have ha2_nn : 0 ≤ a 2 := (Real.exp_pos _).le
  have ha2_le : a 2 ≤ Real.exp (-2) := by simp [a]
  have ha3 : ∀ k ≥ 3, |a k| ≤ Real.exp (-(k : ℝ)) := fun k _ ↦ by
    simp [a, abs_of_pos (Real.exp_pos _)]
  refine ⟨hnot_dom,
    posDef_toeplitz_of_exp_decay 5 a ha0 ha1_nn ha1_le ha2_nn ha2_le (fun k hk _ ↦ ha3 k hk),
    expDecaySymbLower_le_minEigenvalue_toeplitz a ha0 ha1_nn ha1_le ha2_nn
      ha2_le (fun k hk _ ↦ ha3 k hk),
    fun J hJ ↦ posDef_bandTrunc_toeplitz_of_exp_decay hJ a ha0 ha1_nn ha1_le ha2_nn ha2_le
      (fun k hk _ ↦ ha3 k hk),
    fun J ↦ posSemidef_bandTrunc_toeplitz_of_exp_decay 5 J a ha0 ha1_nn ha1_le ha2_nn ha2_le
      (fun k hk _ ↦ ha3 k hk)⟩

/-- **Row-sum constant sharpness witness (`N = 12`)**: for `c = ν = ℓ = 1` and `a k = exp (-k)`,
the `12 × 12` Toeplitz matrix `T = toeplitz 12 (fun d ↦ a d.natAbs)` satisfies
`1 + c ^ (-ν) * ℓ < ‖T‖ ≤ 1 + 2 * c ^ (-ν) * ℓ` (`2 < ‖T‖ ≤ 3`), demonstrating that the factor
`2` in `Matrix.l2_opNorm_toeplitz_le_of_exp_decay` cannot be dropped to `1`. -/
theorem expDecay_l2_opNorm_gt_one_add_single_scale_witness :
    let a : ℕ → ℝ := fun k ↦ Real.exp (-(k : ℝ))
    let T : Matrix (Fin 12) (Fin 12) ℝ := toeplitz 12 (fun d ↦ a d.natAbs)
    1 + (1 : ℝ) ^ (-1 : ℝ) * 1 < ‖T‖ ∧ ‖T‖ ≤ 1 + 2 * (1 : ℝ) ^ (-1 : ℝ) * 1 := by
  dsimp only
  let a : ℕ → ℝ := fun k ↦ Real.exp (-(k : ℝ))
  let T : Matrix (Fin 12) (Fin 12) ℝ := toeplitz 12 (fun d ↦ a d.natAbs)
  have hle : ‖T‖ ≤ 1 + 2 * (1 : ℝ) ^ (-1 : ℝ) * 1 :=
    l2_opNorm_toeplitz_le_of_exp_decay zero_lt_one zero_lt_one le_rfl a (by simp [a])
      fun k _ _ ↦ by
        simp only [a, one_mul, Real.rpow_one, div_one, abs_of_pos (Real.exp_pos _), le_rfl]
  let v : Fin 12 → ℝ := fun _ ↦ 1
  have hv_dot : v ⬝ᵥ v = 12 := by simp [v, dotProduct]
  have hquad : v ⬝ᵥ T *ᵥ v = 12 + 2 * ∑ k ∈ Finset.Ico 1 12, ((12 - k : ℕ) : ℝ) * a k := by
    have h1 : v ⬝ᵥ T *ᵥ v = ∑ i : Fin 12, ∑ j : Fin 12, a ((i : ℤ) - j).natAbs := by
      simp only [dotProduct, mulVec, v, one_mul, mul_one, T, toeplitz_apply]
    rw [h1, sum_toeplitz_natAbs_eq 12 a]
    simp [a]
  have he_lt : Real.exp 1 < 68 / 25 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h25_lt : 25 / 68 < Real.exp (-1) := by
    rw [Real.exp_neg]
    exact (lt_inv_comm₀ (by norm_num) (Real.exp_pos 1)).mpr (by norm_num; exact he_lt)
  have hpow_le : ∀ k : ℕ, (25 / 68 : ℝ) ^ k ≤ a k := fun k ↦ by
    have hpow : (25 / 68 : ℝ) ^ k ≤ (Real.exp (-1)) ^ k :=
      pow_le_pow_left₀ (by norm_num) h25_lt.le k
    simpa only [a, ← Real.exp_nat_mul, mul_neg, mul_one, neg_mul] using hpow
  have hsub_sum : ∑ k ∈ Finset.Ico 1 7, ((12 - k : ℕ) : ℝ) * (25 / 68 : ℝ) ^ k ≤
      ∑ k ∈ Finset.Ico 1 12, ((12 - k : ℕ) : ℝ) * a k := by
    have h1 : ∑ k ∈ Finset.Ico 1 7, ((12 - k : ℕ) : ℝ) * (25 / 68 : ℝ) ^ k ≤
        ∑ k ∈ Finset.Ico 1 7, ((12 - k : ℕ) : ℝ) * a k :=
      Finset.sum_le_sum fun k _ ↦
        mul_le_mul_of_nonneg_left (hpow_le k) (Nat.cast_nonneg _)
    have h2 : ∑ k ∈ Finset.Ico 1 7, ((12 - k : ℕ) : ℝ) * a k ≤
        ∑ k ∈ Finset.Ico 1 12, ((12 - k : ℕ) : ℝ) * a k :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (by decide))
        fun k _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le
    exact h1.trans h2
  have hnum : (12 : ℝ) < 2 * ∑ k ∈ Finset.Ico 1 7, ((12 - k : ℕ) : ℝ) * (25 / 68 : ℝ) ^ k := by
    have hIco : Finset.Ico 1 7 = {1, 2, 3, 4, 5, 6} := by decide
    rw [hIco]; norm_num
  have hquad_gt : 2 * (v ⬝ᵥ v) < v ⬝ᵥ T *ᵥ v := by
    rw [hv_dot, hquad]; linarith
  have hH : T.IsHermitian := isHermitian_toeplitz_natAbs 12 a
  have hmax_ge : v ⬝ᵥ T *ᵥ v ≤ Matrix.IsHermitian.maxEigenvalue hH * (v ⬝ᵥ v) :=
    Matrix.IsHermitian.dotProduct_le_maxEigenvalue_mul hH v
  have hmax_gt : 2 < Matrix.IsHermitian.maxEigenvalue hH := by
    rw [hv_dot] at hquad_gt hmax_ge; linarith
  have hnorm_ge : Matrix.IsHermitian.maxEigenvalue hH ≤ ‖T‖ := by
    rw [Matrix.IsHermitian.l2_opNorm_eq_max_abs_minEigenvalue_maxEigenvalue hH]
    exact (le_abs_self _).trans (le_max_right _ _)
  have hgt : 1 + (1 : ℝ) ^ (-1 : ℝ) * 1 < ‖T‖ := by
    simp only [Real.one_rpow, mul_one]; linarith
  exact ⟨hgt, hle⟩

end

end Witnesses

end Matrix

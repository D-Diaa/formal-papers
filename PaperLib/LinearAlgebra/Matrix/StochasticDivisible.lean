module

public import PaperLib.LinearAlgebra.Matrix.MMatrix
public import PaperLib.LinearAlgebra.Matrix.StochasticBlocks
public import Mathlib.Analysis.SpecialFunctions.Exponential

import PaperLib.LinearAlgebra.Matrix.JointSpectralRadius
import Mathlib.RingTheory.PowerSeries.Binomial
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative
import TauCeti.RingTheory.PowerSeries.Trunc

/-!
# Divisibility of Stochastic Matrices: Block-Cycle Orders, Metzler Generators, and Higham–Lin Roots

Reusable theory for infinite divisibility and arbitrary fine divisibility of row-stochastic
matrices over `ℝ`: block-cycle order characterizations (`Matrix.sigmaBlockDiagEquiv_pow`,
`Matrix.pow_eq_one_iff_lcm_dvd_of_isPermSimilar_sigmaBlockDiagEquiv_directedCycle`), Kingman Metzler
zero-row-sum exponential semigroups
(`Matrix.isMetzler_and_mulVec_zero_iff_forall_exp_mem_rowStochastic`,
`Matrix.hasGenerator_of_isMetzler_zero_rowSum`), commuting-root lifting
(`Matrix.exists_pow_eq_mul_of_commute`, `Matrix.blockCycle_mul_exp_generator_properties`),
Higham–Lin Theorem 3.6 roots of nonsingular M-matrices (`Matrix.rootBinomNegCoeff`,
`Matrix.rootBinomTailProd`, `Matrix.mMatrixRootOf`, `Matrix.mMatrixRoot`,
`Matrix.stochastic_inv_mMatrix_infinitely_divisible`), and concrete `2 × 2` / `3 × 3` witnesses.

## Main declarations

* `Matrix.sigmaBlockDiagEquiv_one`, `Matrix.sigmaBlockDiagEquiv_mul`,
  `Matrix.sigmaBlockDiagEquiv_pow`, `Matrix.sigmaBlockDiagEquiv_injective`,
  `Matrix.sigmaBlockDiagEquiv_inj`, `Matrix.sigmaBlockDiagEquiv_eq_one_iff`,
  `Matrix.IsPermSimilar.eq_one_iff`, `Matrix.IsPermSimilar.pow_eq_one_iff`,
  `Matrix.one_le_lcm_of_forall_one_le`, `Matrix.one_le_univ_lcm`,
  `Matrix.sigmaBlockDiagEquiv_directedCycle_mem_rowStochastic`,
  `Matrix.sigmaBlockDiagEquiv_directedCycle_pow_eq_one_iff`,
  `Matrix.pow_eq_one_iff_lcm_dvd_of_isPermSimilar_sigmaBlockDiagEquiv_directedCycle`.
* `Matrix.exp_mulVec_one_of_mulVec_zero`, `Matrix.exp_smul_mem_rowStochastic_of_isMetzler`,
  `Matrix.isMetzler_and_mulVec_zero_iff_forall_exp_mem_rowStochastic`, `Matrix.det_exp_smul`,
  `Matrix.det_exp_smul_pos`, `Matrix.exp_inv_natCast_smul_pow`,
  `Matrix.tendsto_exp_inv_natCast_smul`, `Matrix.hasGenerator_of_isMetzler_zero_rowSum`,
  `Matrix.exists_pow_eq_mul_of_commute`, `Matrix.exists_pow_eq_mul_exp_of_commute`,
  `Matrix.blockCycle_mul_exp_generator_properties`, `Matrix.blockCycle_mul_commuting_roots`.
* `Matrix.rootBinomNegCoeff`, `Matrix.rootBinomNegCoeff_def`,
  `Matrix.rootBinomTailProd`, `Matrix.rootBinomTailProd_def`, `Matrix.rootBinomTailProd_nonneg`,
  `Matrix.rootBinomTailProd_le_one`, `Matrix.rootBinomNegCoeff_nonneg`,
  `Matrix.rootBinomNegCoeff_le_inv`, `Matrix.sum_Ico_rootBinomNegCoeff_eq`,
  `Matrix.sum_Ico_rootBinomNegCoeff_le_one`, `Matrix.mMatrixRootSeries`, `Matrix.mMatrixRootOf`,
  `Matrix.mMatrixShift`, `Matrix.mMatrixRoot`, `Matrix.summable_mMatrixRootSeries`,
  `Matrix.isEntrywiseNonneg_mMatrixRootSeries`, `Matrix.exists_norm_pow_le_mMatrixRootSeries`,
  `Matrix.perronRoot_mMatrixRootSeries_lt_one`, `Matrix.one_sub_mMatrixRootSeries_pow_eq`,
  `Matrix.isNonsingularMMatrix_mMatrixRootOf`, `Matrix.mMatrixRootOf_pow_eq`,
  `Matrix.isEntrywiseNonneg_inv_mMatrixRootOf`, `Matrix.inv_mMatrixRootOf_pow_eq`,
  `Matrix.commute_mMatrixRootOf`, `Matrix.tendsto_mMatrixRootOf`,
  `Matrix.tendsto_inv_mMatrixRootOf`, `Matrix.isNonsingularMMatrix_canonical_splitting`,
  `Matrix.isEntrywiseNonneg_inv_of_isNonsingularMMatrix`,
  `Matrix.inv_mem_rowStochastic_iff_mulVec_one_of_isNonsingularMMatrix`,
  `Matrix.isNonsingularMMatrix_mMatrixRoot`, `Matrix.mMatrixRoot_pow_eq`,
  `Matrix.isEntrywiseNonneg_inv_mMatrixRoot`, `Matrix.inv_mMatrixRoot_pow_eq`,
  `Matrix.commute_mMatrixRoot`, `Matrix.tendsto_mMatrixRoot`, `Matrix.tendsto_inv_mMatrixRoot`,
  `Matrix.inv_mMatrixRoot_mem_rowStochastic`, `Matrix.stochastic_inv_mMatrix_infinitely_divisible`.
* `Matrix.finTwoGenerator`, `Matrix.finTwoGenerator_witness`, `Matrix.finThreeBlockCycleSizes`,
  `Matrix.finThreeBlockCycleEquiv`, `Matrix.finThreeBlockCycle`,
  `Matrix.finThreeStochasticMMatrix`, `Matrix.finThreeBlockCycle_mMatrix_witness`.
-/

@[expose] public section

open Filter Polynomial
open scoped Matrix Topology NNReal

namespace Matrix

/-! ### 1. Orders and powers of block-cycle stochastic matrices -/

section BlockCycleOrders

/-- The sigma block-diagonal matrix of identity blocks is the identity matrix. -/
@[simp]
theorem sigmaBlockDiagEquiv_one {t n : ℕ} {sizes : Fin t → ℕ} {R : Type*} [Zero R] [One R]
    (e : (Σ k, Fin (sizes k)) ≃ Fin n) :
    sigmaBlockDiagEquiv (fun _ : Fin t ↦ (1 : Matrix (Fin (sizes _)) (Fin (sizes _)) R)) e = 1 := by
  rw [sigmaBlockDiagEquiv_def]
  change (blockDiagonal' (1 : ∀ k : Fin t, Matrix (Fin (sizes k)) (Fin (sizes k)) R)).reindex
    e e = 1
  rw [blockDiagonal'_one, reindex_apply, submatrix_one_equiv]

/-- Multiplication distributes across `Matrix.sigmaBlockDiagEquiv` along a fixed equivalence. -/
@[simp]
theorem sigmaBlockDiagEquiv_mul {t n : ℕ} {sizes : Fin t → ℕ} {R : Type*}
    [NonUnitalNonAssocSemiring R]
    (blocks₁ blocks₂ : ∀ k : Fin t, Matrix (Fin (sizes k)) (Fin (sizes k)) R)
    (e : (Σ k, Fin (sizes k)) ≃ Fin n) :
    sigmaBlockDiagEquiv blocks₁ e * sigmaBlockDiagEquiv blocks₂ e =
      sigmaBlockDiagEquiv (fun k ↦ blocks₁ k * blocks₂ k) e := by
  rw [sigmaBlockDiagEquiv_def, sigmaBlockDiagEquiv_def, sigmaBlockDiagEquiv_def,
    reindex_apply, reindex_apply, reindex_apply, submatrix_mul_equiv _ _ _ e.symm,
    blockDiagonal'_mul]

/-- Natural-number powers distribute across `Matrix.sigmaBlockDiagEquiv`. -/
@[simp]
theorem sigmaBlockDiagEquiv_pow {t n : ℕ} {sizes : Fin t → ℕ} {R : Type*} [Semiring R]
    (blocks : ∀ k : Fin t, Matrix (Fin (sizes k)) (Fin (sizes k)) R)
    (e : (Σ k, Fin (sizes k)) ≃ Fin n) (c : ℕ) :
    (sigmaBlockDiagEquiv blocks e) ^ c = sigmaBlockDiagEquiv (fun k ↦ blocks k ^ c) e := by
  induction c with
  | zero => simp
  | succ c ih => rw [pow_succ, ih, sigmaBlockDiagEquiv_mul]; rfl

/-- `Matrix.sigmaBlockDiagEquiv · e` is injective on block families. -/
theorem sigmaBlockDiagEquiv_injective {t n : ℕ} {sizes : Fin t → ℕ} {R : Type*} [Zero R]
    (e : (Σ k, Fin (sizes k)) ≃ Fin n) :
    Function.Injective (fun blocks : ∀ k : Fin t, Matrix (Fin (sizes k)) (Fin (sizes k)) R ↦
      sigmaBlockDiagEquiv blocks e) := by
  intro b₁ b₂ h; funext k; ext i j
  have hij := congrArg (fun M : Matrix (Fin n) (Fin n) R ↦ M (e ⟨k, i⟩) (e ⟨k, j⟩)) h
  simpa only [sigmaBlockDiagEquiv_apply_eq] using hij

/-- Equality of `Matrix.sigmaBlockDiagEquiv` matrices along the same equivalence reduces to
equality of block families. -/
@[simp]
theorem sigmaBlockDiagEquiv_inj {t n : ℕ} {sizes : Fin t → ℕ} {R : Type*} [Zero R]
    {blocks₁ blocks₂ : ∀ k : Fin t, Matrix (Fin (sizes k)) (Fin (sizes k)) R}
    (e : (Σ k, Fin (sizes k)) ≃ Fin n) :
    sigmaBlockDiagEquiv blocks₁ e = sigmaBlockDiagEquiv blocks₂ e ↔ blocks₁ = blocks₂ :=
  (sigmaBlockDiagEquiv_injective e).eq_iff

/-- A sigma block-diagonal matrix equals `1` if and only if every diagonal block equals `1`. -/
theorem sigmaBlockDiagEquiv_eq_one_iff {t n : ℕ} {sizes : Fin t → ℕ} {R : Type*} [Zero R] [One R]
    (blocks : ∀ k : Fin t, Matrix (Fin (sizes k)) (Fin (sizes k)) R)
    (e : (Σ k, Fin (sizes k)) ≃ Fin n) :
    sigmaBlockDiagEquiv blocks e = 1 ↔ ∀ k : Fin t, blocks k = 1 := by
  conv_lhs => rw [← sigmaBlockDiagEquiv_one (R := R) e]
  rw [sigmaBlockDiagEquiv_inj, funext_iff]

/-- Permutation similarity preserves and reflects equality with the identity matrix. -/
theorem IsPermSimilar.eq_one_iff {ι R : Type*} [DecidableEq ι] [Zero R] [One R]
    {A B : Matrix ι ι R} (h : IsPermSimilar A B) : A = 1 ↔ B = 1 := by
  obtain ⟨σ, rfl⟩ := h
  refine ⟨fun h1 ↦ by subst h1; simp [reindex_apply], fun hB ↦ ?_⟩
  ext i j
  have h1 := congrArg (fun M : Matrix ι ι R ↦ M (σ i) (σ j)) hB
  simpa [reindex_apply, Matrix.one_apply] using h1

/-- Permutation similarity preserves and reflects `A ^ c = 1`. -/
theorem IsPermSimilar.pow_eq_one_iff {ι R : Type*} [Fintype ι] [DecidableEq ι] [Semiring R]
    {A B : Matrix ι ι R} (h : IsPermSimilar A B) (c : ℕ) : A ^ c = 1 ↔ B ^ c = 1 :=
  (h.pow c).eq_one_iff

/-- The least common multiple of positive natural numbers over any `Finset` is at least `1`. -/
theorem one_le_lcm_of_forall_one_le {ι : Type*} (s : Finset ι) {f : ι → ℕ}
    (hf : ∀ k ∈ s, 1 ≤ f k) : 1 ≤ s.lcm f := by
  rw [Nat.one_le_iff_ne_zero]
  intro h0
  have hdvd : s.lcm f ∣ ∏ k ∈ s, f k := Finset.lcm_dvd fun k hk ↦ Finset.dvd_prod_of_mem f hk
  rw [h0, zero_dvd_iff] at hdvd
  exact Finset.prod_ne_zero_iff.mpr (fun k hk ↦ Nat.ne_of_gt (hf k hk)) hdvd

/-- For `sizes : Fin t → ℕ` with `∀ k, 1 ≤ sizes k`, `1 ≤ Finset.univ.lcm sizes`. -/
theorem one_le_univ_lcm {t : ℕ} {sizes : Fin t → ℕ} (hsizes : ∀ k, 1 ≤ sizes k) :
    1 ≤ Finset.univ.lcm sizes :=
  one_le_lcm_of_forall_one_le Finset.univ fun k _ ↦ hsizes k

/-- A block-diagonal direct sum of directed cycle matrices is row-stochastic over any ordered
semiring. -/
theorem sigmaBlockDiagEquiv_directedCycle_mem_rowStochastic (R : Type*) [Semiring R]
    [PartialOrder R] [IsOrderedRing R] {t n : ℕ} (sizes : Fin t → ℕ)
    (e : (Σ k, Fin (sizes k)) ≃ Fin n) :
    sigmaBlockDiagEquiv (fun k ↦ directedCycle R (sizes k)) e ∈ rowStochastic R (Fin n) :=
  (mem_rowStochastic_sigmaBlockDiagEquiv _ e).mpr fun k ↦
    directedCycle_mem_rowStochastic R (sizes k)

/-- A block-diagonal direct sum of directed cycles of positive sizes satisfies `L ^ c = 1` if and
only if `Finset.univ.lcm sizes ∣ c` (including `t = 0`). -/
theorem sigmaBlockDiagEquiv_directedCycle_pow_eq_one_iff (R : Type*) [Ring R] [Nontrivial R]
    {t n : ℕ} {sizes : Fin t → ℕ} (hsizes : ∀ k, 1 ≤ sizes k)
    (e : (Σ k, Fin (sizes k)) ≃ Fin n) (c : ℕ) :
    (sigmaBlockDiagEquiv (fun k ↦ directedCycle R (sizes k)) e) ^ c = 1 ↔
      Finset.univ.lcm sizes ∣ c := by
  rw [sigmaBlockDiagEquiv_pow, sigmaBlockDiagEquiv_eq_one_iff]
  simp_rw [directedCycle_pow_eq_one_iff R (hsizes _)]
  exact (Finset.lcm_dvd_iff (s := Finset.univ) (f := sizes) (a := c)).trans
    ⟨fun h k ↦ h k (Finset.mem_univ k), fun h k _ ↦ h k⟩ |>.symm

/-- **Block-cycle order theorem**: any matrix `L` permutation-similar to a block-diagonal direct
sum of directed cycles of positive sizes satisfies `L ^ c = 1 ↔ Finset.univ.lcm sizes ∣ c`. -/
theorem pow_eq_one_iff_lcm_dvd_of_isPermSimilar_sigmaBlockDiagEquiv_directedCycle {R : Type*}
    [Ring R] [Nontrivial R] {t n : ℕ} {sizes : Fin t → ℕ} (hsizes : ∀ k, 1 ≤ sizes k)
    (e : (Σ k, Fin (sizes k)) ≃ Fin n) {L : Matrix (Fin n) (Fin n) R}
    (hL : IsPermSimilar L (sigmaBlockDiagEquiv (fun k ↦ directedCycle R (sizes k)) e)) (c : ℕ) :
    L ^ c = 1 ↔ Finset.univ.lcm sizes ∣ c :=
  (hL.pow_eq_one_iff c).trans (sigmaBlockDiagEquiv_directedCycle_pow_eq_one_iff R hsizes e c)

end BlockCycleOrders

/-! ### 2. Metzler zero-row-sum exponential semigroups and commuting products -/

section MetzlerSemigroups

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- If `Q *ᵥ 1 = 0`, then `NormedSpace.exp Q *ᵥ 1 = 1`. -/
theorem exp_mulVec_one_of_mulVec_zero {Q : Matrix ι ι ℝ} (hrow : Q *ᵥ 1 = 0) :
    NormedSpace.exp Q *ᵥ 1 = 1 := by
  have hpow : ∀ k : ℕ, 1 ≤ k → (Q ^ k) *ᵥ 1 = 0 := fun k hk ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [pow_add, pow_one, ← mulVec_mulVec, hrow, mulVec_zero]
  ext i
  simp only [mulVec, dotProduct, Pi.one_apply, mul_one]
  have hsum : HasSum (fun k : ℕ ↦ ∑ j : ι, (k.factorial⁻¹ : ℚ) • (Q ^ k) i j)
      (∑ j : ι, NormedSpace.exp Q i j) :=
    hasSum_sum fun j _ ↦ Matrix.exp_series_hasSum_exp_apply Q i j
  have hterm : ∀ k : ℕ, (∑ j : ι, (k.factorial⁻¹ : ℚ) • (Q ^ k) i j) =
      if k = 0 then (1 : ℝ) else 0 := fun k ↦ by
    rw [← Finset.smul_sum]
    cases k with
    | zero => simp [Matrix.one_apply]
    | succ m =>
      have h0 : ∑ j : ι, (Q ^ (m + 1)) i j = 0 := by
        simpa [mulVec, dotProduct] using congrFun (hpow (m + 1) (Nat.succ_pos m)) i
      simp [h0]
  simp_rw [hterm] at hsum
  exact hsum.unique (hasSum_ite_eq 0 1)

/-- For a Metzler zero-row-sum real matrix `Q`, `NormedSpace.exp (t • Q)` is row-stochastic for
every `t ≥ 0`. -/
theorem exp_smul_mem_rowStochastic_of_isMetzler {Q : Matrix ι ι ℝ} (hQ : Q.IsMetzler)
    (hrow : Q *ᵥ 1 = 0) {t : ℝ} (ht : 0 ≤ t) :
    NormedSpace.exp (t • Q) ∈ rowStochastic ℝ ι :=
  ⟨(isMetzler_iff_forall_exp_nonneg Q).mp hQ t ht,
    exp_mulVec_one_of_mulVec_zero (by rw [smul_mulVec, hrow, smul_zero])⟩

/-- **Kingman continuous-time generator characterization**: a real square matrix `Q` is Metzler with
zero row sums if and only if `NormedSpace.exp (t • Q)` is row-stochastic for all `t ≥ 0`. -/
theorem isMetzler_and_mulVec_zero_iff_forall_exp_mem_rowStochastic (Q : Matrix ι ι ℝ) :
    Q.IsMetzler ∧ Q *ᵥ 1 = 0 ↔
      ∀ t : ℝ, 0 ≤ t → NormedSpace.exp (t • Q) ∈ rowStochastic ℝ ι := by
  refine ⟨fun ⟨hQ, hrow⟩ t ht ↦ exp_smul_mem_rowStochastic_of_isMetzler hQ hrow ht, fun h ↦ ?_⟩
  refine ⟨(isMetzler_iff_forall_exp_nonneg Q).mpr fun t ht ↦ (h t ht).1, ?_⟩
  ext i
  simp only [mulVec, dotProduct, Pi.zero_apply, Pi.one_apply, mul_one]
  have hderiv :
      HasDerivAt (fun u : ℝ ↦ ∑ j : ι, NormedSpace.exp (u • Q) i j) (∑ j : ι, Q i j) 0 := by
    convert (HasDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦
      hasDerivAt_exp_smul_apply_zero Q i j) using 1
    ext u; simp
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ • (∑ j : ι, NormedSpace.exp (t • Q) i j -
      ∑ j : ι, NormedSpace.exp ((0 : ℝ) • Q) i j)) (𝓝[>] 0) (𝓝 (∑ j : ι, Q i j)) := by
    simpa only [zero_add] using hderiv.tendsto_slope_zero_right
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ • (∑ j : ι, NormedSpace.exp (t • Q) i j -
      ∑ j : ι, NormedSpace.exp ((0 : ℝ) • Q) i j) = 0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [sum_row_of_mem_rowStochastic (h t (ht : 0 < t).le) i,
      sum_row_of_mem_rowStochastic (h 0 le_rfl) i, sub_self, smul_zero]
  exact tendsto_nhds_unique hslope (tendsto_const_nhds.congr' (hev.mono fun _ hx ↦ hx.symm))

/-- Determinant formula `(NormedSpace.exp (t • Q)).det = Real.exp (t * Q.trace)`. -/
theorem det_exp_smul (Q : Matrix ι ι ℝ) (t : ℝ) :
    (NormedSpace.exp (t • Q)).det = Real.exp (t * Q.trace) := by
  rw [Matrix.det_exp, Matrix.trace_smul, smul_eq_mul, Real.exp_eq_exp_ℝ]

/-- Every matrix exponential `NormedSpace.exp (t • Q)` has strictly positive determinant. -/
theorem det_exp_smul_pos (Q : Matrix ι ι ℝ) (t : ℝ) :
    0 < (NormedSpace.exp (t • Q)).det := by
  rw [det_exp_smul]; exact Real.exp_pos _

/-- For `1 ≤ c`, `(NormedSpace.exp ((c : ℝ)⁻¹ • Q)) ^ c = NormedSpace.exp Q`. -/
theorem exp_inv_natCast_smul_pow (Q : Matrix ι ι ℝ) {c : ℕ} (hc : 1 ≤ c) :
    (NormedSpace.exp ((c : ℝ)⁻¹ • Q)) ^ c = NormedSpace.exp Q := by
  have hc0 : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Matrix.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hc0, one_smul]

/-- Small-step exponentials `NormedSpace.exp ((c : ℝ)⁻¹ • Q)` converge to `1` as `c → ∞`. -/
theorem tendsto_exp_inv_natCast_smul (Q : Matrix ι ι ℝ) :
    Tendsto (fun c : ℕ ↦ NormedSpace.exp ((c : ℝ)⁻¹ • Q)) atTop (𝓝 1) := by
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  have hcont : ContinuousAt (fun u : ℝ ↦ NormedSpace.exp (u • Q) i j) 0 :=
    (hasDerivAt_exp_smul_const_apply Q 0 i j).continuousAt
  have hlim := hcont.tendsto.comp (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  simpa only [Function.comp_def, zero_smul, NormedSpace.exp_zero] using hlim

/-- **Kingman semigroup divisibility**: for any Metzler zero-row-sum generator `Q`,
`A₀ = NormedSpace.exp Q` is a nonsingular row-stochastic matrix with positive determinant
admitting stochastic `c`-th roots for all `1 ≤ c`, converging to `1`. -/
theorem hasGenerator_of_isMetzler_zero_rowSum {Q : Matrix ι ι ℝ} (hQ : Q.IsMetzler)
    (hrow : Q *ᵥ 1 = 0) :
    let A₀ := NormedSpace.exp Q
    A₀ ∈ rowStochastic ℝ ι ∧ IsUnit A₀ ∧ 0 < A₀.det ∧
      ∃ R : ℕ → Matrix ι ι ℝ,
        (∀ c : ℕ, 1 ≤ c → R c ∈ rowStochastic ℝ ι ∧ (R c) ^ c = A₀) ∧
        Tendsto R atTop (𝓝 1) := by
  intro A₀
  have hA₀ : A₀ ∈ rowStochastic ℝ ι := by
    simpa only [A₀, one_smul] using exp_smul_mem_rowStochastic_of_isMetzler hQ hrow zero_le_one
  have hdet : 0 < A₀.det := by
    simpa only [A₀, one_smul] using det_exp_smul_pos Q 1
  refine ⟨hA₀, Matrix.isUnit_exp Q, hdet, fun c ↦ NormedSpace.exp ((c : ℝ)⁻¹ • Q), fun c hc ↦
    ⟨exp_smul_mem_rowStochastic_of_isMetzler hQ hrow (inv_nonneg.mpr (Nat.cast_nonneg c)),
      exp_inv_natCast_smul_pow Q hc⟩, tendsto_exp_inv_natCast_smul Q⟩

private lemma exists_pos_dvd_mul_add_one_of_coprime {x l₀ : ℕ} (hx : 1 ≤ x)
    (hcop : Nat.Coprime x l₀) : ∃ k : ℕ, 1 ≤ k ∧ x ∣ k * l₀ + 1 := by
  have hxpos : (0 : ℤ) < (x : ℤ) := Int.natCast_pos.mpr hx
  let b : ℤ := Int.gcdB x l₀
  let kInt : ℤ := (-b) % (x : ℤ) + (x : ℤ)
  have hmod_nn : 0 ≤ (-b) % (x : ℤ) := Int.emod_nonneg (-b) hxpos.ne'
  have hk_nonneg : 0 ≤ kInt := (Int.natCast_nonneg x).trans (le_add_of_nonneg_left hmod_nn)
  let k : ℕ := kInt.toNat
  have hk_cast : (k : ℤ) = kInt := Int.toNat_of_nonneg hk_nonneg
  have hbez : (1 : ℤ) = (x : ℤ) * Int.gcdA x l₀ + (l₀ : ℤ) * b := by
    simpa [hcop.gcd_eq_one] using Int.gcd_eq_gcd_ab x l₀
  have hdvdZ : (x : ℤ) ∣ ((k * l₀ + 1 : ℕ) : ℤ) := by
    refine ⟨Int.gcdA x l₀ + (l₀ : ℤ) - ((-b) / (x : ℤ)) * (l₀ : ℤ), ?_⟩
    have hdiv : (-b) % (x : ℤ) = -b - (x : ℤ) * ((-b) / (x : ℤ)) := Int.emod_def (-b) (x : ℤ)
    push_cast; rw [hk_cast]; dsimp only [kInt]
    linear_combination (l₀ : ℤ) * hdiv + hbez
  have hk1 : 1 ≤ k := by
    have : (1 : ℤ) ≤ (k : ℤ) := by rw [hk_cast]; dsimp only [kInt]; linarith
    exact Int.ofNat_le.mp this
  exact ⟨k, hk1, Int.ofNat_dvd.mp hdvdZ⟩

/-- **General commuting-root lifting**: if `L` is row-stochastic of
finite order `l₀ ≥ 1`, and `R c` is a sequence of row-stochastic `c`-th roots of `A₀` commuting with
`L` and converging to `1`, then `L * R (k * l₀ + 1)` are stochastic `(k * l₀ + 1)`-th roots of
`L * A₀` converging to `L`, and every `x ≥ 1` coprime to `l₀` gives a stochastic `x`-th root of
`L * A₀`. -/
theorem exists_pow_eq_mul_of_commute {L A₀ : Matrix ι ι ℝ} {R : ℕ → Matrix ι ι ℝ} {l₀ : ℕ}
    (hL : L ∈ rowStochastic ℝ ι) (hl₀ : 1 ≤ l₀) (hLpow : L ^ l₀ = 1)
    (hR : ∀ c : ℕ, 1 ≤ c → R c ∈ rowStochastic ℝ ι ∧ (R c) ^ c = A₀ ∧ Commute (R c) L)
    (hR_lim : Tendsto R atTop (𝓝 1)) :
    L * A₀ ∈ rowStochastic ℝ ι ∧
      (∀ k : ℕ, L * R (k * l₀ + 1) ∈ rowStochastic ℝ ι ∧
        (L * R (k * l₀ + 1)) ^ (k * l₀ + 1) = L * A₀) ∧
      Tendsto (fun k : ℕ ↦ L * R (k * l₀ + 1)) atTop (𝓝 L) ∧
      ∀ x : ℕ, 1 ≤ x → Nat.Coprime x l₀ → ∃ B ∈ rowStochastic ℝ ι, B ^ x = L * A₀ := by
  have hA₀ : A₀ ∈ rowStochastic ℝ ι := by
    obtain ⟨h1, hpow1, _⟩ := hR 1 le_rfl; rwa [← hpow1, pow_one]
  have hroots : ∀ k : ℕ, L * R (k * l₀ + 1) ∈ rowStochastic ℝ ι ∧
      (L * R (k * l₀ + 1)) ^ (k * l₀ + 1) = L * A₀ := fun k ↦ by
    obtain ⟨hRk, hpowk, hcomm⟩ := hR (k * l₀ + 1) (Nat.le_add_left 1 _)
    refine ⟨mul_mem hL hRk, ?_⟩
    rw [hcomm.symm.mul_pow, hpowk, pow_add, pow_one, mul_comm k l₀, pow_mul, hLpow, one_pow,
      one_mul]
  have hsubseq : Tendsto (fun k : ℕ ↦ k * l₀ + 1) atTop atTop :=
    Filter.tendsto_atTop.mpr fun N ↦ Filter.eventually_atTop.mpr ⟨N, fun k hk ↦ by nlinarith⟩
  have hlim : Tendsto (fun k : ℕ ↦ L * R (k * l₀ + 1)) atTop (𝓝 L) := by
    have hcont : Continuous (fun X : Matrix ι ι ℝ ↦ L * X) :=
      continuous_const.matrix_mul continuous_id
    simpa [Function.comp_def, Matrix.mul_one] using (hcont.tendsto 1).comp (hR_lim.comp hsubseq)
  refine ⟨mul_mem hL hA₀, hroots, hlim, fun x hx hcop ↦ ?_⟩
  obtain ⟨k, _, m, hm⟩ := exists_pos_dvd_mul_add_one_of_coprime hx hcop
  obtain ⟨hBk, hpowBk⟩ := hroots k
  refine ⟨(L * R (k * l₀ + 1)) ^ m, pow_mem hBk m, ?_⟩
  rw [← pow_mul, mul_comm m x, ← hm, hpowBk]

/-- **Commuting Metzler-exponential lifting**: if `L` is row-stochastic of finite order `l₀ ≥ 1`
and `Q` is a Metzler zero-row-sum matrix commuting with `L`, then `A = L * NormedSpace.exp Q` is a
nonsingular row-stochastic matrix with `0 < (A ^ l₀).det`, stochastic `(k * l₀ + 1)`-th roots
converging to `L`, and a stochastic `x`-th root for every `x ≥ 1` coprime to `l₀`. -/
theorem exists_pow_eq_mul_exp_of_commute {L Q : Matrix ι ι ℝ} {l₀ : ℕ}
    (hL : L ∈ rowStochastic ℝ ι) (hl₀ : 1 ≤ l₀) (hLpow : L ^ l₀ = 1)
    (hQ : Q.IsMetzler) (hrow : Q *ᵥ 1 = 0) (hcomm : Commute Q L) :
    let A := L * NormedSpace.exp Q
    A ∈ rowStochastic ℝ ι ∧ IsUnit A ∧ 0 < (A ^ l₀).det ∧
      (∀ k : ℕ, L * NormedSpace.exp (((k * l₀ + 1 : ℕ) : ℝ)⁻¹ • Q) ∈ rowStochastic ℝ ι ∧
        (L * NormedSpace.exp (((k * l₀ + 1 : ℕ) : ℝ)⁻¹ • Q)) ^ (k * l₀ + 1) = A) ∧
      Tendsto (fun k : ℕ ↦ L * NormedSpace.exp (((k * l₀ + 1 : ℕ) : ℝ)⁻¹ • Q)) atTop (𝓝 L) ∧
      ∀ x : ℕ, 1 ≤ x → Nat.Coprime x l₀ → ∃ B ∈ rowStochastic ℝ ι, B ^ x = A := by
  intro A
  let R : ℕ → Matrix ι ι ℝ := fun c ↦ NormedSpace.exp ((c : ℝ)⁻¹ • Q)
  have hR : ∀ c : ℕ, 1 ≤ c →
      R c ∈ rowStochastic ℝ ι ∧ (R c) ^ c = NormedSpace.exp Q ∧ Commute (R c) L := fun c hc ↦
    ⟨exp_smul_mem_rowStochastic_of_isMetzler hQ hrow (inv_nonneg.mpr (Nat.cast_nonneg c)),
      exp_inv_natCast_smul_pow Q hc, (hcomm.smul_left (c : ℝ)⁻¹).exp_left⟩
  obtain ⟨hA_sto, hroots, hlim, hcop_roots⟩ :=
    exists_pow_eq_mul_of_commute hL hl₀ hLpow hR (tendsto_exp_inv_natCast_smul Q)
  have hL_unit : IsUnit L :=
    ⟨⟨L, L ^ (l₀ - 1), by rw [← pow_succ', Nat.sub_add_cancel hl₀, hLpow],
      by rw [← pow_succ, Nat.sub_add_cancel hl₀, hLpow]⟩, rfl⟩
  have hdet_pow : 0 < (A ^ l₀).det := by
    rw [show A ^ l₀ = L ^ l₀ * (NormedSpace.exp Q) ^ l₀ from hcomm.symm.exp_right.mul_pow l₀,
      hLpow, one_mul, ← Matrix.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ]
    exact det_exp_smul_pos Q (l₀ : ℝ)
  exact ⟨hA_sto, hL_unit.mul (Matrix.isUnit_exp Q), hdet_pow, hroots, hlim, hcop_roots⟩

/-- **Block-cycle times commuting Metzler exponential**: if `L` is
permutation-similar to a direct sum of directed cycles of positive sizes with `l₀ = lcm sizes`,
and `Q` is a Metzler zero-row-sum matrix commuting with `L`, then `A = L * NormedSpace.exp Q` is a
nonsingular row-stochastic matrix admitting stochastic `(k * l₀ + 1)`-th roots converging to `L` and
a stochastic `x`-th root for every `x ≥ 1` coprime to `l₀`. -/
theorem blockCycle_mul_exp_generator_properties {t n : ℕ} {sizes : Fin t → ℕ}
    (hsizes : ∀ k, 1 ≤ sizes k) (e : (Σ k, Fin (sizes k)) ≃ Fin n)
    {L Q : Matrix (Fin n) (Fin n) ℝ}
    (hL : IsPermSimilar L (sigmaBlockDiagEquiv (fun k ↦ directedCycle ℝ (sizes k)) e))
    (hQ : Q.IsMetzler) (hrow : Q *ᵥ 1 = 0) (hcomm : Commute Q L) :
    let l₀ := Finset.univ.lcm sizes
    let A := L * NormedSpace.exp Q
    A ∈ rowStochastic ℝ (Fin n) ∧ IsUnit A ∧ 0 < (A ^ l₀).det ∧
      (∀ k : ℕ, L * NormedSpace.exp (((k * l₀ + 1 : ℕ) : ℝ)⁻¹ • Q) ∈ rowStochastic ℝ (Fin n) ∧
        (L * NormedSpace.exp (((k * l₀ + 1 : ℕ) : ℝ)⁻¹ • Q)) ^ (k * l₀ + 1) = A) ∧
      Tendsto (fun k : ℕ ↦ L * NormedSpace.exp (((k * l₀ + 1 : ℕ) : ℝ)⁻¹ • Q)) atTop (𝓝 L) ∧
      ∀ x : ℕ, 1 ≤ x → Nat.Coprime x l₀ → ∃ B ∈ rowStochastic ℝ (Fin n), B ^ x = A :=
  exists_pow_eq_mul_exp_of_commute
    (hL.mem_rowStochastic_iff.mpr (sigmaBlockDiagEquiv_directedCycle_mem_rowStochastic ℝ sizes e))
    (one_le_univ_lcm hsizes)
    ((pow_eq_one_iff_lcm_dvd_of_isPermSimilar_sigmaBlockDiagEquiv_directedCycle
      hsizes e hL (Finset.univ.lcm sizes)).mpr dvd_rfl)
    hQ hrow hcomm

/-- **Block-cycle times commuting root family**: if `L` is permutation-similar to a direct sum of
directed cycles of positive sizes with `l₀ = lcm sizes`, and `R c` is a sequence of row-stochastic
`c`-th roots of `A₀` commuting with `L` and converging to `1`, then `L * R (k * l₀ + 1)` are
stochastic `(k * l₀ + 1)`-th roots of `L * A₀` converging to `L`, and every `x ≥ 1` coprime to `l₀`
yields a stochastic `x`-th root of `L * A₀`. -/
theorem blockCycle_mul_commuting_roots {t n : ℕ} {sizes : Fin t → ℕ}
    (hsizes : ∀ k, 1 ≤ sizes k) (e : (Σ k, Fin (sizes k)) ≃ Fin n)
    {L A₀ : Matrix (Fin n) (Fin n) ℝ} {R : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hL : IsPermSimilar L (sigmaBlockDiagEquiv (fun k ↦ directedCycle ℝ (sizes k)) e))
    (hR : ∀ c : ℕ, 1 ≤ c → R c ∈ rowStochastic ℝ (Fin n) ∧ (R c) ^ c = A₀ ∧ Commute (R c) L)
    (hR_lim : Tendsto R atTop (𝓝 1)) :
    let l₀ := Finset.univ.lcm sizes
    L * A₀ ∈ rowStochastic ℝ (Fin n) ∧
      (∀ k : ℕ, L * R (k * l₀ + 1) ∈ rowStochastic ℝ (Fin n) ∧
        (L * R (k * l₀ + 1)) ^ (k * l₀ + 1) = L * A₀) ∧
      Tendsto (fun k : ℕ ↦ L * R (k * l₀ + 1)) atTop (𝓝 L) ∧
      ∀ x : ℕ, 1 ≤ x → Nat.Coprime x l₀ → ∃ B ∈ rowStochastic ℝ (Fin n), B ^ x = L * A₀ :=
  exists_pow_eq_mul_of_commute
    (hL.mem_rowStochastic_iff.mpr (sigmaBlockDiagEquiv_directedCycle_mem_rowStochastic ℝ sizes e))
    (one_le_univ_lcm hsizes)
    ((pow_eq_one_iff_lcm_dvd_of_isPermSimilar_sigmaBlockDiagEquiv_directedCycle
      hsizes e hL (Finset.univ.lcm sizes)).mpr dvd_rfl)
    hR hR_lim

end MetzlerSemigroups

/-! ### 3. Higham–Lin Theorem 3.6 (Inverses of nonsingular M-matrices) -/

section HighamLin

section BinomialSeriesCoeffs

/-- Negative generalized binomial coefficients for `(1 - t) ^ (1 / p)` (`k ≥ 1`), vanishing at
`k = 0`. -/
noncomputable def rootBinomNegCoeff (p k : ℕ) : ℝ :=
  if k = 0 then 0
  else (p : ℝ)⁻¹ * (∏ j ∈ Finset.Ico 1 k, ((j : ℝ) - (p : ℝ)⁻¹)) / (k.factorial : ℝ)

/-- Definitional expansion of `Matrix.rootBinomNegCoeff`. -/
theorem rootBinomNegCoeff_def (p k : ℕ) :
    rootBinomNegCoeff p k =
      if k = 0 then 0
      else (p : ℝ)⁻¹ * (∏ j ∈ Finset.Ico 1 k, ((j : ℝ) - (p : ℝ)⁻¹)) / (k.factorial : ℝ) := rfl

@[simp, grind =]
theorem rootBinomNegCoeff_zero (p : ℕ) : rootBinomNegCoeff p 0 = 0 := by
  simp [rootBinomNegCoeff_def]

@[simp, grind =]
theorem rootBinomNegCoeff_one (p : ℕ) : rootBinomNegCoeff p 1 = (p : ℝ)⁻¹ := by
  simp [rootBinomNegCoeff_def]

/-- Telescoping partial-sum remainder product `∏ j ∈ Finset.Ico 1 (N + 1), (1 - (p : ℝ)⁻¹ / j)`
for the binomial series of `(1 - t) ^ (1 / p)`. -/
noncomputable def rootBinomTailProd (p N : ℕ) : ℝ :=
  ∏ j ∈ Finset.Ico 1 (N + 1), (1 - (p : ℝ)⁻¹ / (j : ℝ))

/-- Definitional expansion of `Matrix.rootBinomTailProd`. -/
theorem rootBinomTailProd_def (p N : ℕ) :
    rootBinomTailProd p N =
      ∏ j ∈ Finset.Ico 1 (N + 1), (1 - (p : ℝ)⁻¹ / (j : ℝ)) := rfl

@[simp, grind =]
theorem rootBinomTailProd_zero (p : ℕ) : rootBinomTailProd p 0 = 1 := by
  simp [rootBinomTailProd_def]

private lemma prod_Ico_natCast (N : ℕ) :
    ∏ j ∈ Finset.Ico 1 (N + 1), (j : ℝ) = (N.factorial : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.prod_Ico_succ_top (by omega : 1 ≤ N + 1), ih, Nat.factorial_succ]
    push_cast; ring

private lemma rootBinomTailProd_eq_div_factorial (p N : ℕ) :
    rootBinomTailProd p N =
      (∏ j ∈ Finset.Ico 1 (N + 1), ((j : ℝ) - (p : ℝ)⁻¹)) / (N.factorial : ℝ) := by
  rw [rootBinomTailProd_def]
  have hterm : ∀ j ∈ Finset.Ico 1 (N + 1),
      (1 : ℝ) - (p : ℝ)⁻¹ / (j : ℝ) = ((j : ℝ) - (p : ℝ)⁻¹) / (j : ℝ) := fun j hj ↦
    one_sub_div (Nat.cast_ne_zero.mpr (by have := (Finset.mem_Ico.mp hj).1; omega))
  rw [Finset.prod_congr rfl hterm, Finset.prod_div_distrib, prod_Ico_natCast]

private lemma rootBinomNegCoeff_succ_eq_sub (p N : ℕ) :
    rootBinomNegCoeff p (N + 1) = rootBinomTailProd p N - rootBinomTailProd p (N + 1) := by
  have hsucc : rootBinomTailProd p (N + 1) =
      rootBinomTailProd p N * (1 - (p : ℝ)⁻¹ / ((N + 1 : ℕ) : ℝ)) := by
    rw [rootBinomTailProd_def, rootBinomTailProd_def,
      Finset.prod_Ico_succ_top (by omega : 1 ≤ N + 1)]
  have hdiff : rootBinomTailProd p N - rootBinomTailProd p (N + 1) =
      rootBinomTailProd p N * (p : ℝ)⁻¹ / ((N + 1 : ℕ) : ℝ) := by rw [hsucc]; ring
  rw [hdiff, rootBinomTailProd_eq_div_factorial, rootBinomNegCoeff_def,
    ite_eq_right (Nat.succ_ne_zero N)]
  have hfac : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hN1 : ((N + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
  rw [Nat.factorial_succ]; push_cast; field_simp [hfac, hN1]

private lemma inv_natCast_le_one (p : ℕ) : (p : ℝ)⁻¹ ≤ 1 := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · norm_num
  · exact inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hp)

/-- For every `p N : ℕ`, `0 ≤ rootBinomTailProd p N`. -/
theorem rootBinomTailProd_nonneg (p N : ℕ) : 0 ≤ rootBinomTailProd p N := by
  rw [rootBinomTailProd_def]
  refine Finset.prod_nonneg fun j hj ↦ ?_
  have hj1 : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr (Finset.mem_Ico.mp hj).1
  linarith [(div_le_one (by linarith)).mpr ((inv_natCast_le_one p).trans hj1)]

/-- For every `p N : ℕ`, `rootBinomTailProd p N ≤ 1`. -/
theorem rootBinomTailProd_le_one (p N : ℕ) : rootBinomTailProd p N ≤ 1 := by
  rw [rootBinomTailProd_def]
  refine Finset.prod_le_one₀ (fun j hj ↦ ?_) (fun j _ ↦ ?_)
  · have hj1 : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr (Finset.mem_Ico.mp hj).1
    linarith [(div_le_one (by linarith)).mpr ((inv_natCast_le_one p).trans hj1)]
  · linarith [div_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) p)) (Nat.cast_nonneg (α := ℝ) j)]

/-- For every `p k : ℕ`, `0 ≤ rootBinomNegCoeff p k`. -/
theorem rootBinomNegCoeff_nonneg (p k : ℕ) : 0 ≤ rootBinomNegCoeff p k := by
  cases k with
  | zero => simp
  | succ m =>
    rw [rootBinomNegCoeff_succ_eq_sub, rootBinomTailProd_def, rootBinomTailProd_def,
      Finset.prod_Ico_succ_top (by omega : 1 ≤ m + 1), ← rootBinomTailProd_def]
    have hle : 1 - (p : ℝ)⁻¹ / ((m + 1 : ℕ) : ℝ) ≤ 1 := by
      linarith [div_nonneg (inv_nonneg.mpr (Nat.cast_nonneg p)) (Nat.cast_nonneg (α := ℝ) (m + 1))]
    linarith [mul_le_of_le_one_right (rootBinomTailProd_nonneg p m) hle]

/-- For every `p k : ℕ`, `rootBinomNegCoeff p k ≤ (p : ℝ)⁻¹`. -/
theorem rootBinomNegCoeff_le_inv (p k : ℕ) : rootBinomNegCoeff p k ≤ (p : ℝ)⁻¹ := by
  cases k with
  | zero => rw [rootBinomNegCoeff_zero]; exact inv_nonneg.mpr (Nat.cast_nonneg p)
  | succ m =>
    have hfac : rootBinomNegCoeff p (m + 1) =
        rootBinomTailProd p m * (p : ℝ)⁻¹ / ((m + 1 : ℕ) : ℝ) := by
      have hsucc : rootBinomTailProd p (m + 1) =
          rootBinomTailProd p m * (1 - (p : ℝ)⁻¹ / ((m + 1 : ℕ) : ℝ)) := by
        rw [rootBinomTailProd_def, rootBinomTailProd_def,
          Finset.prod_Ico_succ_top (by omega : 1 ≤ m + 1)]
      rw [rootBinomNegCoeff_succ_eq_sub, hsucc]; ring
    rw [hfac]
    have hnum : rootBinomTailProd p m * (p : ℝ)⁻¹ ≤ (p : ℝ)⁻¹ :=
      mul_le_of_le_one_left (inv_nonneg.mpr (Nat.cast_nonneg p)) (rootBinomTailProd_le_one p m)
    exact (div_le_self (mul_nonneg (rootBinomTailProd_nonneg p m)
      (inv_nonneg.mpr (Nat.cast_nonneg p))) (Nat.one_le_cast.mpr (Nat.succ_pos m))).trans hnum

/-- Telescoping partial-sum identity:
`∑ k ∈ Finset.Ico 1 (N + 1), rootBinomNegCoeff p k = 1 - rootBinomTailProd p N`. -/
theorem sum_Ico_rootBinomNegCoeff_eq (p N : ℕ) :
    ∑ k ∈ Finset.Ico 1 (N + 1), rootBinomNegCoeff p k = 1 - rootBinomTailProd p N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ N + 1), ih, rootBinomNegCoeff_succ_eq_sub]; ring

/-- Partial sums of `rootBinomNegCoeff p` are bounded above by `1`. -/
theorem sum_Ico_rootBinomNegCoeff_le_one (p N : ℕ) :
    ∑ k ∈ Finset.Ico 1 (N + 1), rootBinomNegCoeff p k ≤ 1 := by
  rw [sum_Ico_rootBinomNegCoeff_eq]; linarith [rootBinomTailProd_nonneg p N]

end BinomialSeriesCoeffs

section MMatrixRootDefs

variable {ι : Type*} [Fintype ι]

/-- Canonical shift scalar `1 + ∑ i : ι, max (M i i) 0` for a nonsingular M-matrix `M`. -/
noncomputable def mMatrixShift (M : Matrix ι ι ℝ) : ℝ :=
  1 + ∑ i : ι, max (M i i) 0

/-- Definitional expansion of `Matrix.mMatrixShift`. -/
theorem mMatrixShift_def (M : Matrix ι ι ℝ) :
    mMatrixShift M = 1 + ∑ i : ι, max (M i i) 0 := rfl

variable [DecidableEq ι]

/-- The infinite power series `D_p = ∑' k : ℕ, rootBinomNegCoeff p (k + 1) • (α⁻¹ • N) ^ (k + 1)`
used in the Higham–Lin `p`-th root construction for `M = α • 1 - N`. -/
noncomputable def mMatrixRootSeries (α : ℝ) (N : Matrix ι ι ℝ) (p : ℕ) : Matrix ι ι ℝ :=
  ∑' k : ℕ, rootBinomNegCoeff p (k + 1) • (α⁻¹ • N) ^ (k + 1)

/-- Definitional expansion of `Matrix.mMatrixRootSeries`. -/
theorem mMatrixRootSeries_def (α : ℝ) (N : Matrix ι ι ℝ) (p : ℕ) :
    mMatrixRootSeries α N p =
      ∑' k : ℕ, rootBinomNegCoeff p (k + 1) • (α⁻¹ • N) ^ (k + 1) := rfl

/-- Explicit Higham–Lin `p`-th root `α ^ (1/p) • (1 - D_p)` attached to a splitting `M = α • 1 - N`.
-/
noncomputable def mMatrixRootOf (α : ℝ) (N : Matrix ι ι ℝ) (p : ℕ) : Matrix ι ι ℝ :=
  α ^ ((p : ℝ)⁻¹) • (1 - mMatrixRootSeries α N p)

/-- Definitional expansion of `Matrix.mMatrixRootOf`. -/
theorem mMatrixRootOf_def (α : ℝ) (N : Matrix ι ι ℝ) (p : ℕ) :
    mMatrixRootOf α N p = α ^ ((p : ℝ)⁻¹) • (1 - mMatrixRootSeries α N p) := rfl

/-- Canonical Higham–Lin `p`-th root of a nonsingular M-matrix `M`, defined via the canonical
splitting `(mMatrixShift M, mMatrixShift M • 1 - M)` without choosing an auxiliary splitting. -/
noncomputable def mMatrixRoot (M : Matrix ι ι ℝ) (p : ℕ) : Matrix ι ι ℝ :=
  mMatrixRootOf (mMatrixShift M) (mMatrixShift M • 1 - M) p

/-- Definitional expansion of `Matrix.mMatrixRoot`. -/
theorem mMatrixRoot_def (M : Matrix ι ι ℝ) (p : ℕ) :
    mMatrixRoot M p = mMatrixRootOf (mMatrixShift M) (mMatrixShift M • 1 - M) p := rfl

end MMatrixRootDefs

section BinomialTruncAndL1

private lemma neg_one_pow_mul_ringChoose_eq (p k : ℕ) :
    (-1 : ℝ) ^ k * Ring.choose ((p : ℝ)⁻¹) k =
      if k = 0 then 1 else -rootBinomNegCoeff p k := by
  cases k with
  | zero => simp
  | succ m =>
    rw [ite_eq_right (Nat.succ_ne_zero m), Ring.choose_eq_smul, smul_eq_mul,
      ← Polynomial.eval₂_smulOneHom_eq_smeval,
      show (RingHom.smulOneHom : ℤ →+* ℝ) = Int.castRingHom ℝ from Subsingleton.elim _ _,
      ← Polynomial.eval_map, _root_.descPochhammer_map (Int.castRingHom ℝ),
      _root_.descPochhammer_eval_eq_prod_range, rootBinomNegCoeff_def,
      ite_eq_right (Nat.succ_ne_zero m)]
    have hsplit : ∏ j ∈ Finset.range (m + 1), ((p : ℝ)⁻¹ - (j : ℝ)) =
        (p : ℝ)⁻¹ * ∏ j ∈ Finset.Ico 1 (m + 1), ((p : ℝ)⁻¹ - (j : ℝ)) := by
      have hsub : Finset.range (m + 1) = insert 0 (Finset.Ico 1 (m + 1)) := by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hsub, Finset.prod_insert (by simp)]; simp
    have hneg : ∏ j ∈ Finset.Ico 1 (m + 1), ((p : ℝ)⁻¹ - (j : ℝ)) =
        (-1 : ℝ) ^ m * ∏ j ∈ Finset.Ico 1 (m + 1), ((j : ℝ) - (p : ℝ)⁻¹) := by
      have ht : ∀ j ∈ Finset.Ico 1 (m + 1),
          (p : ℝ)⁻¹ - (j : ℝ) = (-1 : ℝ) * ((j : ℝ) - (p : ℝ)⁻¹) := fun _ _ ↦ by ring
      rw [Finset.prod_congr rfl ht, Finset.prod_mul_distrib, Finset.prod_const,
        Nat.card_Ico, show m + 1 - 1 = m by omega]
    have hpow : (-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ m = -1 := by
      rw [pow_succ', mul_assoc, ← mul_pow]; norm_num
    rw [hsplit, hneg, show (-1 : ℝ) ^ (m + 1) * (((m + 1).factorial : ℝ)⁻¹ *
      ((p : ℝ)⁻¹ * ((-1 : ℝ) ^ m * ∏ j ∈ Finset.Ico 1 (m + 1), ((j : ℝ) - (p : ℝ)⁻¹)))) =
      ((-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ m) * ((p : ℝ)⁻¹ *
        ∏ j ∈ Finset.Ico 1 (m + 1), ((j : ℝ) - (p : ℝ)⁻¹)) / ((m + 1).factorial : ℝ) by ring,
      hpow]
    ring

private noncomputable def rootBinomTruncPoly (p N : ℕ) : ℝ[X] :=
  1 - ∑ k ∈ Finset.Ico 1 (N + 1), Polynomial.C (rootBinomNegCoeff p k) * Polynomial.X ^ k

private lemma coeff_rootBinomTruncPoly (p N k : ℕ) :
    (rootBinomTruncPoly p N).coeff k =
      if k ≤ N then (if k = 0 then 1 else -rootBinomNegCoeff p k) else 0 := by
  rw [rootBinomTruncPoly, Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · by_cases hkN : k ≤ N
    · simp [hk0, hkN, Nat.lt_succ_of_le hkN]
    · simp [hk0, hkN]

private lemma powerSeries_binomialSeries_pow_nat (a : ℝ) (m : ℕ) :
    (PowerSeries.binomialSeries ℝ a) ^ m = PowerSeries.binomialSeries ℝ ((m : ℝ) * a) := by
  induction m with
  | zero => simp [PowerSeries.binomialSeries_zero]
  | succ m ih => rw [pow_succ, ih, ← PowerSeries.binomialSeries_add]; congr 1; push_cast; ring

private lemma coeff_rootBinomTruncPoly_pow_sub (p N : ℕ) (hp : 1 ≤ p) (_ : 1 ≤ N) (k : ℕ)
    (hk : k < N + 1) : ((rootBinomTruncPoly p N) ^ p - (1 - Polynomial.X)).coeff k = 0 := by
  let φ : PowerSeries ℝ := PowerSeries.rescale (-1 : ℝ) (PowerSeries.binomialSeries ℝ ((p : ℝ)⁻¹))
  have htrunc : PowerSeries.trunc (N + 1) (rootBinomTruncPoly p N : PowerSeries ℝ) =
      PowerSeries.trunc (N + 1) φ := by
    rw [PowerSeries.trunc_eq_trunc_iff]
    intro d hd
    have hdN : d ≤ N := Nat.lt_succ_iff.mp hd
    rw [Polynomial.coeff_coe, coeff_rootBinomTruncPoly, ite_eq_left hdN,
      PowerSeries.coeff_rescale, PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one,
      neg_one_pow_mul_ringChoose_eq]
  have hp_pow : φ ^ p = 1 - PowerSeries.X := by
    have hpow : (PowerSeries.binomialSeries ℝ ((p : ℝ)⁻¹)) ^ p = 1 + PowerSeries.X := by
      rw [powerSeries_binomialSeries_pow_nat, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega))]
      simpa using PowerSeries.binomialSeries_nat (A := ℝ) (R := ℝ) 1
    calc φ ^ p = PowerSeries.rescale (-1 : ℝ) ((PowerSeries.binomialSeries ℝ ((p : ℝ)⁻¹)) ^ p) :=
          (map_pow _ _ p).symm
      _ = 1 - PowerSeries.X := by
          rw [hpow, map_add, map_one, PowerSeries.rescale_neg_one_X, sub_eq_add_neg]
  have hpow_trunc := PowerSeries.trunc_pow_eq_of_trunc_eq htrunc p
  rw [← Polynomial.coe_pow, hp_pow] at hpow_trunc
  have hcoeff := PowerSeries.coeff_eq_of_trunc_eq hpow_trunc hk
  rw [Polynomial.coeff_coe] at hcoeff
  rw [Polynomial.coeff_sub, hcoeff, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X]
  change ((if k = 0 then (1 : ℝ) else 0) - if k = 1 then 1 else 0) -
    (1 - (Polynomial.X : ℝ[X])).coeff k = 0
  rw [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X]
  by_cases h1 : k = 1 <;> simp [h1, eq_comm]

private noncomputable def polyL1Norm (f : ℝ[X]) : ℝ :=
  ∑ k ∈ Finset.range (f.natDegree + 1), |f.coeff k|

private lemma polyL1Norm_eq_sum_range (f : ℝ[X]) (M : ℕ) (hM : f.natDegree < M) :
    polyL1Norm f = ∑ k ∈ Finset.range M, |f.coeff k| := by
  rw [polyL1Norm]
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hnot ↦ ?_
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (not_lt.mp (Finset.mem_range.not.mp hnot)), abs_zero]

private lemma polyL1Norm_nonneg (f : ℝ[X]) : 0 ≤ polyL1Norm f :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

private lemma polyL1Norm_sub_le (f g : ℝ[X]) :
    polyL1Norm (f - g) ≤ polyL1Norm f + polyL1Norm g := by
  let M : ℕ := max (f - g).natDegree (max f.natDegree g.natDegree) + 1
  rw [polyL1Norm_eq_sum_range (f - g) M (by omega), polyL1Norm_eq_sum_range f M (by omega),
    polyL1Norm_eq_sum_range g M (by omega), ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ ↦ by rw [Polynomial.coeff_sub]; exact abs_sub _ _

private lemma polyL1Norm_mul_le (f g : ℝ[X]) :
    polyL1Norm (f * g) ≤ polyL1Norm f * polyL1Norm g := by
  let M : ℕ := max (f * g).natDegree (max f.natDegree g.natDegree) + 1
  rw [polyL1Norm_eq_sum_range (f * g) M (by omega), polyL1Norm_eq_sum_range f M (by omega),
    polyL1Norm_eq_sum_range g M (by omega)]
  have hterm : ∀ k ∈ Finset.range M,
      |(f * g).coeff k| ≤ ∑ ij ∈ Finset.antidiagonal k, |f.coeff ij.1| * |g.coeff ij.2| := by
    intro k _
    rw [Polynomial.coeff_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ij _ ↦ (abs_mul _ _).le)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [← Finset.sum_product']
  have hdisj : Set.PairwiseDisjoint (Finset.range M : Set ℕ) Finset.antidiagonal := by
    intro a _ b _ hab s hs1 hs2 x hx
    exfalso
    exact hab
      ((Finset.mem_antidiagonal.mp (hs1 hx)).symm.trans (Finset.mem_antidiagonal.mp (hs2 hx)))
  have hsub : (Finset.range M).biUnion Finset.antidiagonal ⊆
      Finset.range M ×ˢ Finset.range M := by
    intro ij hij
    rcases Finset.mem_biUnion.mp hij with ⟨k, hk, hmem⟩
    rw [Finset.mem_range] at hk; rw [Finset.mem_antidiagonal] at hmem
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
  rw [← Finset.sum_biUnion hdisj]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity

private lemma polyL1Norm_pow_le (f : ℝ[X]) (m : ℕ) :
    polyL1Norm (f ^ m) ≤ (polyL1Norm f) ^ m := by
  induction m with
  | zero => simp [polyL1Norm]
  | succ m ih =>
    rw [pow_succ, pow_succ]
    exact (polyL1Norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (polyL1Norm_nonneg f))

private lemma polyL1Norm_rootBinomTruncPoly_le (p N : ℕ) :
    polyL1Norm (rootBinomTruncPoly p N) ≤ 2 := by
  let M : ℕ := max (rootBinomTruncPoly p N).natDegree N + 1
  rw [polyL1Norm_eq_sum_range (rootBinomTruncPoly p N) M (by omega)]
  have hsub : Finset.Ico 1 (N + 1) ⊆ (Finset.range M).erase 0 := fun k hk ↦
    Finset.mem_erase.mpr ⟨by have := (Finset.mem_Ico.mp hk).1; omega,
      Finset.mem_range.mpr (by have := (Finset.mem_Ico.mp hk).2; omega)⟩
  have hzero : ∀ k ∈ (Finset.range M).erase 0, k ∉ Finset.Ico 1 (N + 1) →
      |(rootBinomTruncPoly p N).coeff k| = 0 := fun k hk hkIco ↦ by
    have hk0 : 1 ≤ k := Nat.pos_of_ne_zero (Finset.ne_of_mem_erase hk)
    rw [Finset.mem_Ico, not_and, not_lt] at hkIco
    simp [coeff_rootBinomTruncPoly, show ¬ k ≤ N by have := hkIco hk0; omega]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.succ_pos _)),
    coeff_rootBinomTruncPoly, ← Finset.sum_subset hsub hzero]
  have hsum_eq : ∑ k ∈ Finset.Ico 1 (N + 1), |(rootBinomTruncPoly p N).coeff k| =
      ∑ k ∈ Finset.Ico 1 (N + 1), rootBinomNegCoeff p k := Finset.sum_congr rfl fun k hk ↦ by
    have hk1 := (Finset.mem_Ico.mp hk).1
    have hkN := (Finset.mem_Ico.mp hk).2
    simp [coeff_rootBinomTruncPoly, show k ≤ N by omega, show k ≠ 0 by omega,
      abs_of_nonneg (rootBinomNegCoeff_nonneg p k)]
  simp only [Nat.zero_le, ↓reduceIte, abs_one, hsum_eq]
  linarith [sum_Ico_rootBinomNegCoeff_le_one p N]

private lemma abs_aeval_apply_le_of_coeff_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℝ} {M₀ θ : ℝ} (hM₀ : 0 ≤ M₀) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hpow : ∀ (k : ℕ) (i j : ι), |(C ^ k) i j| ≤ M₀ * θ ^ k)
    {f : ℝ[X]} {m : ℕ} (hf : ∀ k < m, f.coeff k = 0) (i j : ι) :
    |(Polynomial.aeval C f) i j| ≤ polyL1Norm f * M₀ * θ ^ m := by
  let N : ℕ := max m (f.natDegree + 1)
  have hN_deg : f.natDegree < N := by omega
  rw [Polynomial.aeval_eq_sum_range' hN_deg]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ k ∈ Finset.range N, |f.coeff k * (C ^ k) i j| ≤ |f.coeff k| * (M₀ * θ ^ m) :=
    fun k _ ↦ by
      rw [abs_mul]
      by_cases hk : k < m
      · simp [hf k hk]
      · exact mul_le_mul_of_nonneg_left ((hpow k i j).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hθ0 hθ1 (not_lt.mp hk)) hM₀))
          (abs_nonneg _)
  calc ∑ k ∈ Finset.range N, |f.coeff k * (C ^ k) i j|
      ≤ ∑ k ∈ Finset.range N, |f.coeff k| * (M₀ * θ ^ m) := Finset.sum_le_sum hterm
    _ = polyL1Norm f * M₀ * θ ^ m := by
        rw [← Finset.sum_mul, ← polyL1Norm_eq_sum_range f N hN_deg, mul_assoc]

end BinomialTruncAndL1

section HighamLinTheorem

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma exists_geom_bound_of_perronRoot_lt {α : ℝ} {N : Matrix ι ι ℝ}
    (hρ : perronRoot N < α) :
    0 < α ∧ ∃ M₀ > 0, ∃ θ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (k : ℕ) (i j : ι), |((α⁻¹ • N) ^ k) i j| ≤ M₀ * θ ^ k := by
  have hα : 0 < α := lt_of_le_of_lt (perronRoot_nonneg N) hρ
  have hCρ : perronRoot (α⁻¹ • N) < 1 := by
    rw [perronRoot_smul, abs_of_pos (inv_pos.mpr hα), ← div_eq_inv_mul, div_lt_one hα]
    exact hρ
  exact ⟨hα, exists_norm_pow_le_of_perronRoot_lt hCρ⟩

/-- Summability of the Higham–Lin binomial series `D_p` when `perronRoot N < α`. -/
theorem summable_mMatrixRootSeries {α : ℝ} {N : Matrix ι ι ℝ} (hρ : perronRoot N < α) (p : ℕ) :
    Summable (fun k : ℕ ↦ rootBinomNegCoeff p (k + 1) • (α⁻¹ • N) ^ (k + 1)) := by
  obtain ⟨_, M₀, _, θ, ⟨hθ0, hθ1⟩, hbound⟩ := exists_geom_bound_of_perronRoot_lt hρ
  refine Pi.summable.mpr fun i ↦ Pi.summable.mpr fun j ↦
    Summable.of_norm_bounded (g := fun k ↦ ((p : ℝ)⁻¹ * M₀ * θ) * θ ^ k)
      ((summable_geometric_of_lt_one hθ0.le hθ1).mul_left _) fun k ↦ ?_
  rw [Matrix.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (rootBinomNegCoeff_nonneg p (k + 1))]
  calc rootBinomNegCoeff p (k + 1) * |((α⁻¹ • N) ^ (k + 1)) i j|
      ≤ (p : ℝ)⁻¹ * (M₀ * θ ^ (k + 1)) :=
        mul_le_mul (rootBinomNegCoeff_le_inv p (k + 1)) (hbound (k + 1) i j)
          (abs_nonneg _) (inv_nonneg.mpr (Nat.cast_nonneg p))
    _ = ((p : ℝ)⁻¹ * M₀ * θ) * θ ^ k := by rw [pow_succ]; ring

/-- The Higham–Lin series `mMatrixRootSeries α N p` is entrywise nonnegative when `N ≥ 0` and
`perronRoot N < α`. -/
theorem isEntrywiseNonneg_mMatrixRootSeries {α : ℝ} {N : Matrix ι ι ℝ}
    (hN : N.IsEntrywiseNonneg) (hρ : perronRoot N < α) (p : ℕ) :
    (mMatrixRootSeries α N p).IsEntrywiseNonneg := by
  have hα : 0 < α := lt_of_le_of_lt (perronRoot_nonneg N) hρ
  rw [mMatrixRootSeries_def]
  exact isEntrywiseNonneg_tsum (summable_mMatrixRootSeries hρ p) fun k ↦
    ((hN.smul (inv_pos.mpr hα).le).pow (k + 1)).smul (rootBinomNegCoeff_nonneg p (k + 1))

private lemma tendsto_partialSum_mMatrixRootSeries {α : ℝ} {N : Matrix ι ι ℝ}
    (hρ : perronRoot N < α) (p : ℕ) :
    Tendsto (fun K : ℕ ↦ ∑ k ∈ Finset.Ico 1 (K + 1), rootBinomNegCoeff p k • (α⁻¹ • N) ^ k)
      atTop (𝓝 (mMatrixRootSeries α N p)) := by
  rw [mMatrixRootSeries_def]
  have heq : ∀ K : ℕ,
      ∑ k ∈ Finset.range K, rootBinomNegCoeff p (k + 1) • (α⁻¹ • N) ^ (k + 1) =
        ∑ k ∈ Finset.Ico 1 (K + 1), rootBinomNegCoeff p k • (α⁻¹ • N) ^ k := fun K ↦ by
    rw [Finset.sum_Ico_eq_sum_range, add_tsub_cancel_right]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [add_comm 1 k]
  simp_rw [← heq]
  exact (summable_mMatrixRootSeries hρ p).hasSum.tendsto_sum_nat

/-- Uniform geometric power bound for `mMatrixRootSeries α N p` (`‖D_p ^ m‖ ≤ M₀ * θ ^ m`
entrywise, with `0 < θ < 1`). -/
theorem exists_norm_pow_le_mMatrixRootSeries {α : ℝ} {N : Matrix ι ι ℝ} (hρ : perronRoot N < α)
    (p : ℕ) :
    ∃ M₀ > 0, ∃ θ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (m : ℕ) (i j : ι), |((mMatrixRootSeries α N p) ^ m) i j| ≤ M₀ * θ ^ m := by
  obtain ⟨_, M₀, hM₀, θ, ⟨hθ0, hθ1⟩, hbound⟩ := exists_geom_bound_of_perronRoot_lt hρ
  refine ⟨max M₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), θ, ⟨hθ0, hθ1⟩, fun m i j ↦ ?_⟩
  cases m with
  | zero =>
    rw [pow_zero, pow_zero, mul_one]
    exact le_max_of_le_right (by by_cases hij : i = j <;> simp [Matrix.one_apply, hij])
  | succ m' =>
    let m := m' + 1
    let S : ℕ → Matrix ι ι ℝ := fun K ↦
      ∑ k ∈ Finset.Ico 1 (K + 1), rootBinomNegCoeff p k • (α⁻¹ • N) ^ k
    have hS_lim : Tendsto (fun K ↦ (S K ^ m) i j) atTop
        (𝓝 (((mMatrixRootSeries α N p) ^ m) i j)) := by
      have hcont : Continuous (fun X : Matrix ι ι ℝ ↦ (X ^ m) i j) :=
        (continuous_apply_apply i j).comp (continuous_pow m)
      exact hcont.continuousAt.tendsto.comp (tendsto_partialSum_mMatrixRootSeries hρ p)
    refine le_of_tendsto (continuous_abs.continuousAt.tendsto.comp hS_lim)
      (Eventually.of_forall fun K ↦ ?_)
    dsimp only [Function.comp_def]
    let q : ℝ[X] := ∑ k ∈ Finset.Ico 1 (K + 1),
      Polynomial.C (rootBinomNegCoeff p k) * Polynomial.X ^ k
    have hq_eval : Polynomial.aeval (α⁻¹ • N) q = S K := by
      simp only [q, S, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
      exact Finset.sum_congr rfl fun k _ ↦ (Algebra.smul_def _ _).symm
    have hqm_eval : Polynomial.aeval (α⁻¹ • N) (q ^ m) = S K ^ m := by rw [map_pow, hq_eval]
    have hqm_coeff : ∀ k < m, (q ^ m).coeff k = 0 := fun k hk ↦
      Polynomial.X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd (Polynomial.X_dvd_iff.mpr (by
        simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
        exact Finset.sum_eq_zero fun r hr ↦ by
          simp [show (0 : ℕ) ≠ r by have := (Finset.mem_Ico.mp hr).1; omega])) m) k hk
    have hq_l1 : polyL1Norm q ≤ 1 := by
      let B : ℕ := max q.natDegree K + 1
      rw [polyL1Norm_eq_sum_range q B (by omega)]
      have hsub : Finset.Ico 1 (K + 1) ⊆ Finset.range B := fun k hk ↦
        Finset.mem_range.mpr (by have := (Finset.mem_Ico.mp hk).2; omega)
      rw [← Finset.sum_subset hsub fun k _ hk_not ↦ by
        simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
        rw [Finset.sum_eq_zero fun x hx ↦ by simp [show k ≠ x from fun h ↦ hk_not (h ▸ hx)],
          abs_zero]]
      calc ∑ k ∈ Finset.Ico 1 (K + 1), |q.coeff k|
          = ∑ k ∈ Finset.Ico 1 (K + 1), rootBinomNegCoeff p k := Finset.sum_congr rfl fun k hk ↦ by
            simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
            rw [Finset.sum_eq_single k (fun x _ hx ↦ by simp [Ne.symm hx]) (absurd hk ·)]
            simp [abs_of_nonneg (rootBinomNegCoeff_nonneg p k)]
        _ ≤ 1 := sum_Ico_rootBinomNegCoeff_le_one p K
    have hqm_l1 : polyL1Norm (q ^ m) ≤ 1 :=
      (polyL1Norm_pow_le q m).trans (pow_le_one₀ (polyL1Norm_nonneg q) hq_l1)
    rw [← hqm_eval]
    calc |(Polynomial.aeval (α⁻¹ • N) (q ^ m)) i j|
        ≤ polyL1Norm (q ^ m) * M₀ * θ ^ m :=
          abs_aeval_apply_le_of_coeff_eq_zero hM₀.le hθ0.le hθ1.le hbound hqm_coeff i j
      _ ≤ 1 * M₀ * θ ^ m := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hqm_l1 hM₀.le) (pow_nonneg hθ0.le _)
      _ ≤ max M₀ 1 * θ ^ m := by
          rw [one_mul]; exact mul_le_mul_of_nonneg_right (le_max_left M₀ 1) (pow_nonneg hθ0.le _)

/-- The Higham–Lin series `mMatrixRootSeries α N p` has Perron root strictly less than `1`. -/
theorem perronRoot_mMatrixRootSeries_lt_one {α : ℝ} {N : Matrix ι ι ℝ} (hρ : perronRoot N < α)
    (p : ℕ) : perronRoot (mMatrixRootSeries α N p) < 1 := by
  obtain ⟨M₀, _, θ, ⟨hθ0, hθ1⟩, hbound⟩ := exists_norm_pow_le_mMatrixRootSeries hρ p
  let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  rw [perronRoot_eq_gelfandRadius]
  have hnorm : ∀ m : ℕ, ‖((mMatrixRootSeries α N p).map Complex.ofReal) ^ m‖ ≤
      ((Fintype.card ι : ℝ) * M₀) * θ ^ m := fun m ↦ by
    have hmap : ((mMatrixRootSeries α N p).map Complex.ofReal) ^ m =
        ((mMatrixRootSeries α N p) ^ m).map Complex.ofReal := by
      induction m with
      | zero => ext i j; by_cases h : i = j <;> simp [h]
      | succ m ih => rw [pow_succ, pow_succ, ih]; ext i j; simp [Matrix.mul_apply]
    rw [hmap, Matrix.linfty_opNorm_def]
    have hcard : (0 : ℝ) ≤ (Fintype.card ι : ℝ) * M₀ * θ ^ m := by positivity
    rcases isEmpty_or_nonempty ι with _ | ⟨⟨_⟩⟩
    · simp
    · have hsup : Finset.univ.sup (fun i : ι ↦
          ∑ j : ι, ‖(((mMatrixRootSeries α N p) ^ m).map Complex.ofReal) i j‖₊) ≤
          ⟨(Fintype.card ι : ℝ) * M₀ * θ ^ m, hcard⟩ := Finset.sup_le fun i _ ↦ by
        refine NNReal.coe_le_coe.mp ?_
        rw [NNReal.coe_sum]
        calc ∑ j : ι, ‖(((mMatrixRootSeries α N p) ^ m).map Complex.ofReal) i j‖
            = ∑ j : ι, |((mMatrixRootSeries α N p) ^ m) i j| := Finset.sum_congr rfl fun j _ ↦ by
              rw [Matrix.map_apply, Complex.norm_real, Real.norm_eq_abs]
          _ ≤ ∑ _j : ι, M₀ * θ ^ m := Finset.sum_le_sum fun j _ ↦ hbound m i j
          _ = (Fintype.card ι : ℝ) * M₀ * θ ^ m := by
              simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
      exact_mod_cast hsup
  exact (gelfandRadius_le_of_bound hθ0.le hnorm).trans_lt hθ1

/-- **Power identity for `1 - D_p`**: `(1 - mMatrixRootSeries α N p) ^ p = 1 - α⁻¹ • N` whenever
`perronRoot N < α` and `1 ≤ p`. -/
theorem one_sub_mMatrixRootSeries_pow_eq {α : ℝ} {N : Matrix ι ι ℝ} (hρ : perronRoot N < α)
    {p : ℕ} (hp : 1 ≤ p) :
    (1 - mMatrixRootSeries α N p) ^ p = 1 - α⁻¹ • N := by
  obtain ⟨_, M₀, hM₀, θ, ⟨hθ0, hθ1⟩, hbound⟩ := exists_geom_bound_of_perronRoot_lt hρ
  let P : ℕ → Matrix ι ι ℝ := fun K ↦ Polynomial.aeval (α⁻¹ • N) (rootBinomTruncPoly p K)
  have hP_eq : ∀ K : ℕ, P K =
      1 - ∑ k ∈ Finset.Ico 1 (K + 1), rootBinomNegCoeff p k • (α⁻¹ • N) ^ k := fun K ↦ by
    simp only [P, rootBinomTruncPoly, map_sub, map_one, map_sum, map_mul, Polynomial.aeval_C,
      map_pow, Polynomial.aeval_X]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ (Algebra.smul_def _ _).symm
  have hP_lim : Tendsto (fun K : ℕ ↦ (P K) ^ p) atTop
      (𝓝 ((1 - mMatrixRootSeries α N p) ^ p)) := by
    have hlim1 : Tendsto (fun K : ℕ ↦ P K) atTop (𝓝 (1 - mMatrixRootSeries α N p)) := by
      simp_rw [hP_eq]; exact tendsto_const_nhds.sub (tendsto_partialSum_mMatrixRootSeries hρ p)
    exact ((continuous_pow p).tendsto _).comp hlim1
  have hP_pow_lim : Tendsto (fun K : ℕ ↦ (P K) ^ p) atTop (𝓝 (1 - α⁻¹ • N)) := by
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hzero : Tendsto (fun K : ℕ ↦ ((2 : ℝ) ^ p + 2) * M₀ * θ ^ (K + 1)) atTop (𝓝 0) := by
      simpa [mul_zero] using ((tendsto_pow_atTop_nhds_zero_of_lt_one hθ0.le hθ1).comp
        (tendsto_add_atTop_nat 1)).const_mul (((2 : ℝ) ^ p + 2) * M₀)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hzero
    filter_upwards [eventually_ge_atTop 1] with K hK
    have hdiff : P K ^ p - (1 - α⁻¹ • N) =
        Polynomial.aeval (α⁻¹ • N) ((rootBinomTruncPoly p K) ^ p - (1 - Polynomial.X)) := by
      simp [P]
    have hdiff_ij : (P K ^ p) i j - (1 - α⁻¹ • N) i j =
        (Polynomial.aeval (α⁻¹ • N) ((rootBinomTruncPoly p K) ^ p - (1 - Polynomial.X))) i j := by
      simpa only [Matrix.sub_apply] using congrArg (fun M : Matrix ι ι ℝ ↦ M i j) hdiff
    have hl1 : polyL1Norm ((rootBinomTruncPoly p K) ^ p - (1 - Polynomial.X)) ≤
        (2 : ℝ) ^ p + 2 := by
      have h1 : polyL1Norm ((rootBinomTruncPoly p K) ^ p) ≤ (2 : ℝ) ^ p :=
        (polyL1Norm_pow_le _ p).trans
          (pow_le_pow_left₀ (polyL1Norm_nonneg _) (polyL1Norm_rootBinomTruncPoly_le p K) p)
      have h2 : polyL1Norm (1 - (Polynomial.X : ℝ[X])) ≤ 2 := by
        have hdeg : (1 - (Polynomial.X : ℝ[X])).natDegree < 2 :=
          Nat.lt_succ_of_le ((Polynomial.natDegree_sub_le _ _).trans (by simp))
        rw [polyL1Norm_eq_sum_range _ 2 hdeg, Finset.sum_range_succ, Finset.sum_range_one]
        simp [Polynomial.coeff_one]; norm_num
      exact (polyL1Norm_sub_le _ _).trans (add_le_add h1 h2)
    rw [Real.norm_eq_abs, hdiff_ij]
    exact (abs_aeval_apply_le_of_coeff_eq_zero hM₀.le hθ0.le hθ1.le hbound
      (coeff_rootBinomTruncPoly_pow_sub p K hp hK) i j).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl1 hM₀.le) (pow_nonneg hθ0.le _))
  exact tendsto_nhds_unique hP_lim hP_pow_lim

/-- For any splitting `M = α • 1 - N` with `N ≥ 0` and `perronRoot N < α`, `mMatrixRootOf α N p`
is a nonsingular M-matrix. -/
theorem isNonsingularMMatrix_mMatrixRootOf {α : ℝ} {N : Matrix ι ι ℝ}
    (hN : N.IsEntrywiseNonneg) (hρ : perronRoot N < α) (p : ℕ) :
    (mMatrixRootOf α N p).IsNonsingularMMatrix := by
  have hαp : 0 < α ^ ((p : ℝ)⁻¹) :=
    Real.rpow_pos_of_pos (lt_of_le_of_lt (perronRoot_nonneg N) hρ) _
  refine ⟨α ^ ((p : ℝ)⁻¹), α ^ ((p : ℝ)⁻¹) • mMatrixRootSeries α N p, hαp.le,
    (isEntrywiseNonneg_mMatrixRootSeries hN hρ p).smul hαp.le, ?_,
    by rw [mMatrixRootOf_def, smul_sub]⟩
  rw [perronRoot_smul, abs_of_pos hαp]
  simpa [mul_one] using mul_lt_mul_of_pos_left (perronRoot_mMatrixRootSeries_lt_one hρ p) hαp

/-- Power identity `(mMatrixRootOf α N p) ^ p = α • 1 - N` for `1 ≤ p` and `perronRoot N < α`. -/
theorem mMatrixRootOf_pow_eq {α : ℝ} {N : Matrix ι ι ℝ} (hρ : perronRoot N < α)
    {p : ℕ} (hp : 1 ≤ p) :
    (mMatrixRootOf α N p) ^ p = α • 1 - N := by
  have hα : 0 < α := lt_of_le_of_lt (perronRoot_nonneg N) hρ
  rw [mMatrixRootOf_def, _root_.smul_pow, Real.rpow_inv_natCast_pow hα.le (by omega),
    one_sub_mMatrixRootSeries_pow_eq hρ hp, smul_sub, smul_smul, mul_inv_cancel₀ hα.ne', one_smul]

/-- The inverse `(mMatrixRootOf α N p)⁻¹` is entrywise nonnegative when `N ≥ 0` and
`perronRoot N < α`. -/
theorem isEntrywiseNonneg_inv_mMatrixRootOf {α : ℝ} {N : Matrix ι ι ℝ}
    (hN : N.IsEntrywiseNonneg) (hρ : perronRoot N < α) (p : ℕ) :
    (mMatrixRootOf α N p)⁻¹.IsEntrywiseNonneg := by
  have hαp : 0 < α ^ ((p : ℝ)⁻¹) := Real.rpow_pos_of_pos (lt_of_le_of_lt (perronRoot_nonneg N) hρ) _
  have hρ' : perronRoot (α ^ ((p : ℝ)⁻¹) • mMatrixRootSeries α N p) < α ^ ((p : ℝ)⁻¹) := by
    rw [perronRoot_smul, abs_of_pos hαp]
    simpa [mul_one] using mul_lt_mul_of_pos_left (perronRoot_mMatrixRootSeries_lt_one hρ p) hαp
  rw [show mMatrixRootOf α N p = α ^ ((p : ℝ)⁻¹) • 1 - α ^ ((p : ℝ)⁻¹) • mMatrixRootSeries α N p
    by rw [mMatrixRootOf_def, smul_sub]]
  exact inv_smul_one_sub_nonneg_of_perronRoot_lt
    ((isEntrywiseNonneg_mMatrixRootSeries hN hρ p).smul hαp.le) hρ'

/-- Inverse power identity `((mMatrixRootOf α N p)⁻¹) ^ p = (α • 1 - N)⁻¹` for `1 ≤ p` and
`N ≥ 0`, `perronRoot N < α`. -/
theorem inv_mMatrixRootOf_pow_eq {α : ℝ} {N : Matrix ι ι ℝ}
    (hN : N.IsEntrywiseNonneg) (hρ : perronRoot N < α) {p : ℕ} (hp : 1 ≤ p) :
    ((mMatrixRootOf α N p)⁻¹) ^ p = (α • 1 - N)⁻¹ := by
  have hdet : IsUnit (mMatrixRootOf α N p).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isNonsingularMMatrix_mMatrixRootOf hN hρ p).isUnit
  have hmul : (α • 1 - N) * ((mMatrixRootOf α N p)⁻¹) ^ p = 1 := by
    rw [← mMatrixRootOf_pow_eq hρ hp]
    have hcomm : Commute (mMatrixRootOf α N p) (mMatrixRootOf α N p)⁻¹ := by
      rw [Commute, SemiconjBy, Matrix.mul_nonsing_inv _ hdet, Matrix.nonsing_inv_mul _ hdet]
    rw [← hcomm.mul_pow, Matrix.mul_nonsing_inv _ hdet, one_pow]
  exact (Matrix.inv_eq_right_inv hmul).symm

/-- Every matrix commuting with `M = α • 1 - N` commutes with `mMatrixRootOf α N p` and its
inverse. -/
theorem commute_mMatrixRootOf {α : ℝ} {N B : Matrix ι ι ℝ}
    (hN : N.IsEntrywiseNonneg) (hρ : perronRoot N < α) (p : ℕ)
    (hcomm : Commute B (α • 1 - N)) :
    Commute B (mMatrixRootOf α N p) ∧ Commute B (mMatrixRootOf α N p)⁻¹ := by
  have hcomm_N : Commute B N := by
    rw [show N = α • (1 : Matrix ι ι ℝ) - (α • (1 : Matrix ι ι ℝ) - N) by abel]
    exact ((Commute.one_right B).smul_right α).sub_right hcomm
  have hcomm_D : Commute B (mMatrixRootSeries α N p) := by
    rw [mMatrixRootSeries_def]
    exact Commute.tsum_right B fun k ↦ ((hcomm_N.smul_right α⁻¹).pow_right (k + 1)).smul_right _
  have hcomm_R : Commute B (mMatrixRootOf α N p) := by
    rw [mMatrixRootOf_def]; exact ((Commute.one_right B).sub_right hcomm_D).smul_right _
  have hdet : IsUnit (mMatrixRootOf α N p).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isNonsingularMMatrix_mMatrixRootOf hN hρ p).isUnit
  refine ⟨hcomm_R, ?_⟩
  rw [Commute, SemiconjBy]
  calc B * (mMatrixRootOf α N p)⁻¹
      = (mMatrixRootOf α N p)⁻¹ * (mMatrixRootOf α N p * B) * (mMatrixRootOf α N p)⁻¹ := by
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
    _ = (mMatrixRootOf α N p)⁻¹ * (B * mMatrixRootOf α N p) * (mMatrixRootOf α N p)⁻¹ := by
        rw [hcomm_R.eq]
    _ = (mMatrixRootOf α N p)⁻¹ * B := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc B _ _, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]

/-- As `p → ∞`, `mMatrixRootOf α N p → 1`. -/
theorem tendsto_mMatrixRootOf {α : ℝ} {N : Matrix ι ι ℝ} (hρ : perronRoot N < α) :
    Tendsto (fun p : ℕ ↦ mMatrixRootOf α N p) atTop (𝓝 1) := by
  obtain ⟨hα, M₀, hM₀, θ, ⟨hθ0, hθ1⟩, hbound⟩ := exists_geom_bound_of_perronRoot_lt hρ
  have hD_lim : Tendsto (fun p : ℕ ↦ mMatrixRootSeries α N p) atTop (𝓝 0) := by
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    have hsum_geom : Summable (fun k : ℕ ↦ M₀ * θ ^ (k + 1)) := by
      simpa [pow_succ', mul_assoc] using
        (summable_geometric_of_lt_one hθ0.le hθ1).mul_left (M₀ * θ)
    have hbound_ij : ∀ p : ℕ,
        ‖(mMatrixRootSeries α N p) i j‖ ≤ (p : ℝ)⁻¹ * ∑' k : ℕ, M₀ * θ ^ (k + 1) := fun p ↦ by
      have hs := summable_mMatrixRootSeries hρ p
      have hhas : (mMatrixRootSeries α N p) i j =
          ∑' k : ℕ, rootBinomNegCoeff p (k + 1) * ((α⁻¹ • N) ^ (k + 1)) i j := by
        have hsum_ij := Pi.hasSum.mp (Pi.hasSum.mp hs.hasSum i) j
        simpa [mMatrixRootSeries_def, Matrix.smul_apply, smul_eq_mul] using hsum_ij.tsum_eq.symm
      have hsum_ij : Summable (fun k : ℕ ↦
          |rootBinomNegCoeff p (k + 1) * ((α⁻¹ • N) ^ (k + 1)) i j|) :=
        (Pi.summable.mp (Pi.summable.mp hs i) j).abs
      rw [Real.norm_eq_abs, hhas]
      calc |∑' k : ℕ, rootBinomNegCoeff p (k + 1) * ((α⁻¹ • N) ^ (k + 1)) i j|
          ≤ ∑' k : ℕ, |rootBinomNegCoeff p (k + 1) * ((α⁻¹ • N) ^ (k + 1)) i j| := by
            simpa only [Real.norm_eq_abs] using
              norm_tsum_le_tsum_norm (f := fun k : ℕ ↦
                rootBinomNegCoeff p (k + 1) * ((α⁻¹ • N) ^ (k + 1)) i j)
                (by simpa only [Real.norm_eq_abs] using hsum_ij)
        _ ≤ ∑' k : ℕ, (p : ℝ)⁻¹ * (M₀ * θ ^ (k + 1)) :=
            hsum_ij.tsum_le_tsum (fun k ↦ by
              rw [abs_mul, abs_of_nonneg (rootBinomNegCoeff_nonneg p (k + 1))]
              exact mul_le_mul (rootBinomNegCoeff_le_inv p (k + 1)) (hbound (k + 1) i j)
                (abs_nonneg _) (inv_nonneg.mpr (Nat.cast_nonneg p))) (hsum_geom.mul_left _)
        _ = (p : ℝ)⁻¹ * ∑' k : ℕ, M₀ * θ ^ (k + 1) := tsum_mul_left
    exact squeeze_zero_norm hbound_ij (by
      simpa [zero_mul] using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const
        (∑' k : ℕ, M₀ * θ ^ (k + 1)))
  have hα_lim : Tendsto (fun p : ℕ ↦ α ^ ((p : ℝ)⁻¹)) atTop (𝓝 1) := by
    have hcont : ContinuousAt (fun x : ℝ ↦ α ^ x) 0 := Real.continuousAt_const_rpow hα.ne'
    simpa [Function.comp_def, Real.rpow_zero] using
      hcont.tendsto.comp (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  simp_rw [mMatrixRootOf_def]
  simpa [sub_zero, one_smul] using hα_lim.smul (tendsto_const_nhds.sub hD_lim)

/-- As `p → ∞`, `(mMatrixRootOf α N p)⁻¹ → 1`. -/
theorem tendsto_inv_mMatrixRootOf {α : ℝ} {N : Matrix ι ι ℝ} (hρ : perronRoot N < α) :
    Tendsto (fun p : ℕ ↦ (mMatrixRootOf α N p)⁻¹) atTop (𝓝 1) := by
  have hcont : ContinuousAt (Inv.inv : Matrix ι ι ℝ → Matrix ι ι ℝ) 1 :=
    continuousAt_matrix_inv (1 : Matrix ι ι ℝ) (by
      rw [Matrix.det_one, Ring.inverse_eq_inv']; exact continuousAt_inv₀ one_ne_zero)
  simpa [Function.comp_def, inv_one] using hcont.tendsto.comp (tendsto_mMatrixRootOf hρ)

/-- Canonical splitting validity for any nonsingular M-matrix `M`: `0 < mMatrixShift M`,
`mMatrixShift M • 1 - M` is entrywise nonnegative, and `perronRoot (mMatrixShift M • 1 - M) <
mMatrixShift M`. -/
theorem isNonsingularMMatrix_canonical_splitting {M : Matrix ι ι ℝ}
    (hM : M.IsNonsingularMMatrix) :
    0 < mMatrixShift M ∧ (mMatrixShift M • 1 - M).IsEntrywiseNonneg ∧
      perronRoot (mMatrixShift M • 1 - M) < mMatrixShift M := by
  have hsum : 0 ≤ ∑ i : ι, max (M i i) 0 := Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  have hα_pos : 0 < mMatrixShift M := by rw [mMatrixShift_def]; linarith
  have hα_gt : ∀ i : ι, M i i < mMatrixShift M := fun i ↦ by
    rw [mMatrixShift_def]
    linarith [(le_max_left (M i i) 0).trans
      (Finset.single_le_sum (fun j _ ↦ le_max_right (M j j) 0) (Finset.mem_univ i))]
  have hN : (mMatrixShift M • (1 : Matrix ι ι ℝ) - M).IsEntrywiseNonneg := by
    rw [isEntrywiseNonneg_iff]
    intro i j
    change 0 ≤ mMatrixShift M * (1 : Matrix ι ι ℝ) i j - M i j
    by_cases hij : i = j
    · subst hij; rw [Matrix.one_apply_eq, mul_one]; exact (sub_pos.mpr (hα_gt i)).le
    · rw [Matrix.one_apply_ne hij, mul_zero, zero_sub, neg_nonneg]
      exact hM.isZMatrix.offDiag_nonpos hij
  have hρ : perronRoot (mMatrixShift M • 1 - M) < mMatrixShift M := by
    rcases isEmpty_or_nonempty ι with _ | _
    · rw [perronRoot_eq_zero_of_isEmpty]; exact hα_pos
    · let N : Matrix ι ι ℝ := mMatrixShift M • 1 - M
      obtain ⟨r, hr0, hspec, v, _, hvne, hNv⟩ :=
        exists_mulVec_eq_smul_of_nonneg (fun i j ↦ hN.apply i j)
      obtain ⟨i, hi⟩ := hM.isPMatrix.exists_mul_mulVec_pos hvne
      have hMN : M = mMatrixShift M • (1 : Matrix ι ι ℝ) - N := (sub_sub_cancel _ _).symm
      have hMv : M *ᵥ v = (mMatrixShift M - r) • v := by
        nth_rw 1 [hMN]
        rw [sub_mulVec, smul_mulVec, one_mulVec, hNv, sub_smul]
      rw [hMv, Pi.smul_apply, smul_eq_mul] at hi
      have hsub_pos : 0 < mMatrixShift M - r :=
        pos_of_mul_pos_left (show 0 < (mMatrixShift M - r) * (v i * v i) by linarith)
          (mul_self_nonneg (v i))
      rw [show perronRoot N = r by rw [perronRoot_def, hspec, ENNReal.toReal_ofReal hr0]]
      linarith
  exact ⟨hα_pos, hN, hρ⟩

/-- Every nonsingular M-matrix has an entrywise nonnegative inverse. -/
theorem isEntrywiseNonneg_inv_of_isNonsingularMMatrix {M : Matrix ι ι ℝ}
    (hM : M.IsNonsingularMMatrix) : M⁻¹.IsEntrywiseNonneg := by
  obtain ⟨α, N, _, hN, hρ, rfl⟩ := hM
  exact inv_smul_one_sub_nonneg_of_perronRoot_lt (fun i j ↦ hN.apply i j) hρ

/-- For a nonsingular M-matrix `M`, `M⁻¹ ∈ rowStochastic ℝ ι` if and only if `M *ᵥ 1 = 1`. -/
theorem inv_mem_rowStochastic_iff_mulVec_one_of_isNonsingularMMatrix {M : Matrix ι ι ℝ}
    (hM : M.IsNonsingularMMatrix) : M⁻¹ ∈ rowStochastic ℝ ι ↔ M *ᵥ 1 = 1 := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det _).mp hM.isUnit
  refine ⟨fun hsto ↦ ?_, fun h1 ↦ ⟨isEntrywiseNonneg_inv_of_isNonsingularMMatrix hM, ?_⟩⟩
  · calc M *ᵥ 1 = M *ᵥ (M⁻¹ *ᵥ 1) := by rw [hsto.2]
      _ = (M * M⁻¹) *ᵥ 1 := Matrix.mulVec_mulVec _ _ _
      _ = 1 := by rw [Matrix.mul_nonsing_inv _ hdet, one_mulVec]
  · calc M⁻¹ *ᵥ 1 = M⁻¹ *ᵥ (M *ᵥ 1) := by rw [h1]
      _ = (M⁻¹ * M) *ᵥ 1 := Matrix.mulVec_mulVec _ _ _
      _ = 1 := by rw [Matrix.nonsing_inv_mul _ hdet, one_mulVec]

/-- For a nonsingular M-matrix `M`, `mMatrixRoot M p` is a nonsingular M-matrix. -/
theorem isNonsingularMMatrix_mMatrixRoot {M : Matrix ι ι ℝ} (hM : M.IsNonsingularMMatrix)
    (p : ℕ) : (mMatrixRoot M p).IsNonsingularMMatrix :=
  have ⟨_, hN, hρ⟩ := isNonsingularMMatrix_canonical_splitting hM
  isNonsingularMMatrix_mMatrixRootOf hN hρ p

/-- For a nonsingular M-matrix `M` and `1 ≤ p`, `(mMatrixRoot M p) ^ p = M`. -/
theorem mMatrixRoot_pow_eq {M : Matrix ι ι ℝ} (hM : M.IsNonsingularMMatrix)
    {p : ℕ} (hp : 1 ≤ p) : (mMatrixRoot M p) ^ p = M := by
  obtain ⟨_, _, hρ⟩ := isNonsingularMMatrix_canonical_splitting hM
  rw [mMatrixRoot_def, mMatrixRootOf_pow_eq hρ hp]; abel

/-- For a nonsingular M-matrix `M`, `(mMatrixRoot M p)⁻¹` is entrywise nonnegative. -/
theorem isEntrywiseNonneg_inv_mMatrixRoot {M : Matrix ι ι ℝ} (hM : M.IsNonsingularMMatrix)
    (p : ℕ) : (mMatrixRoot M p)⁻¹.IsEntrywiseNonneg :=
  have ⟨_, hN, hρ⟩ := isNonsingularMMatrix_canonical_splitting hM
  isEntrywiseNonneg_inv_mMatrixRootOf hN hρ p

/-- For a nonsingular M-matrix `M` and `1 ≤ p`, `((mMatrixRoot M p)⁻¹) ^ p = M⁻¹`. -/
theorem inv_mMatrixRoot_pow_eq {M : Matrix ι ι ℝ} (hM : M.IsNonsingularMMatrix)
    {p : ℕ} (hp : 1 ≤ p) : ((mMatrixRoot M p)⁻¹) ^ p = M⁻¹ := by
  obtain ⟨_, hN, hρ⟩ := isNonsingularMMatrix_canonical_splitting hM
  rw [mMatrixRoot_def, inv_mMatrixRootOf_pow_eq hN hρ hp]; congr 1; abel

/-- Every matrix commuting with a nonsingular M-matrix `M` commutes with `mMatrixRoot M p` and
`(mMatrixRoot M p)⁻¹`. -/
theorem commute_mMatrixRoot {M B : Matrix ι ι ℝ} (hM : M.IsNonsingularMMatrix) (p : ℕ)
    (hcomm : Commute B M) : Commute B (mMatrixRoot M p) ∧ Commute B (mMatrixRoot M p)⁻¹ := by
  obtain ⟨_, hN, hρ⟩ := isNonsingularMMatrix_canonical_splitting hM
  rw [mMatrixRoot_def]
  exact commute_mMatrixRootOf hN hρ p (by simpa [sub_sub_cancel] using hcomm)

/-- As `p → ∞`, `mMatrixRoot M p → 1` for every nonsingular M-matrix `M`. -/
theorem tendsto_mMatrixRoot {M : Matrix ι ι ℝ} (hM : M.IsNonsingularMMatrix) :
    Tendsto (fun p : ℕ ↦ mMatrixRoot M p) atTop (𝓝 1) :=
  tendsto_mMatrixRootOf (isNonsingularMMatrix_canonical_splitting hM).2.2

/-- As `p → ∞`, `(mMatrixRoot M p)⁻¹ → 1` for every nonsingular M-matrix `M`. -/
theorem tendsto_inv_mMatrixRoot {M : Matrix ι ι ℝ} (hM : M.IsNonsingularMMatrix) :
    Tendsto (fun p : ℕ ↦ (mMatrixRoot M p)⁻¹) atTop (𝓝 1) :=
  tendsto_inv_mMatrixRootOf (isNonsingularMMatrix_canonical_splitting hM).2.2

/-- **Higham–Lin stochastic M-matrix root**: if `M` is a nonsingular M-matrix with `M *ᵥ 1 = 1`
(equivalently `M⁻¹ ∈ rowStochastic ℝ ι`), then `(mMatrixRoot M p)⁻¹ ∈ rowStochastic ℝ ι` for
every `1 ≤ p`. -/
theorem inv_mMatrixRoot_mem_rowStochastic {M : Matrix ι ι ℝ} (hM : M.IsNonsingularMMatrix)
    (hrow : M *ᵥ 1 = 1) {p : ℕ} (hp : 1 ≤ p) :
    (mMatrixRoot M p)⁻¹ ∈ rowStochastic ℝ ι := by
  refine ⟨fun i j ↦ isEntrywiseNonneg_inv_mMatrixRoot hM p i j, ?_⟩
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨i₀⟩⟩
  · ext i; exact isEmptyElim i
  · obtain ⟨_, _, hρ⟩ := isNonsingularMMatrix_canonical_splitting hM
    let α := mMatrixShift M
    let N := α • (1 : Matrix ι ι ℝ) - M
    let C := α⁻¹ • N
    have hC_one : C *ᵥ 1 = ((α - 1) / α) • 1 := by
      have hN_one : N *ᵥ 1 = (α - 1) • 1 := by
        simp [N, sub_mulVec, smul_mulVec, one_mulVec, hrow, sub_smul]
      rw [smul_mulVec, hN_one, smul_smul, div_eq_inv_mul]
    have hC_pow_one : ∀ k : ℕ, (C ^ k) *ᵥ 1 = (((α - 1) / α) ^ k) • 1 := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, ← mulVec_mulVec, hC_one, mulVec_smul, ih, smul_smul, ← pow_succ']
    let s : ℝ := ∑' k : ℕ, rootBinomNegCoeff p (k + 1) * ((α - 1) / α) ^ (k + 1)
    have hD_one : mMatrixRootSeries α N p *ᵥ 1 = s • 1 := by
      ext i
      have hhas : HasSum (fun k : ℕ ↦ ∑ j : ι, rootBinomNegCoeff p (k + 1) * (C ^ (k + 1)) i j)
          (∑ j : ι, (mMatrixRootSeries α N p) i j) := by
        refine hasSum_sum fun j _ ↦ ?_
        simpa [mMatrixRootSeries_def, Matrix.smul_apply, smul_eq_mul] using
          Pi.hasSum.mp (Pi.hasSum.mp (summable_mMatrixRootSeries hρ p).hasSum i) j
      have hterm : ∀ k : ℕ, ∑ j : ι, rootBinomNegCoeff p (k + 1) * (C ^ (k + 1)) i j =
          rootBinomNegCoeff p (k + 1) * ((α - 1) / α) ^ (k + 1) := fun k ↦ by
        rw [← Finset.mul_sum]
        have hrow_k : ∑ j : ι, (C ^ (k + 1)) i j = ((α - 1) / α) ^ (k + 1) := by
          simpa [mulVec, dotProduct] using congrFun (hC_pow_one (k + 1)) i
        rw [hrow_k]
      simp_rw [hterm] at hhas
      simpa [mulVec, dotProduct, s] using hhas.tsum_eq.symm
    let μ : ℝ := α ^ ((p : ℝ)⁻¹) * (1 - s)
    have hR_one : mMatrixRoot M p *ᵥ 1 = μ • 1 := by
      rw [mMatrixRoot_def, mMatrixRootOf_def, smul_mulVec, sub_mulVec, one_mulVec, hD_one]
      ext i; simp [μ, α]
    have hRp_one : ∀ m : ℕ, (mMatrixRoot M p ^ m) *ᵥ 1 = μ ^ m • 1 := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ, ← mulVec_mulVec, hR_one, mulVec_smul, ih, smul_smul, ← pow_succ']
    have hμ_pow : μ ^ p = 1 := by
      have hp1 := hRp_one p
      rw [mMatrixRoot_pow_eq hM hp, hrow] at hp1
      simpa using (congrFun hp1 i₀).symm
    have hdetR : IsUnit (mMatrixRoot M p).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (isNonsingularMMatrix_mMatrixRoot hM p).isUnit
    have hinvR : 1 = μ • ((mMatrixRoot M p)⁻¹ *ᵥ 1) := by
      calc (1 : ι → ℝ) = ((mMatrixRoot M p)⁻¹ * mMatrixRoot M p) *ᵥ 1 := by
            rw [Matrix.nonsing_inv_mul _ hdetR, one_mulVec]
        _ = (mMatrixRoot M p)⁻¹ *ᵥ (mMatrixRoot M p *ᵥ 1) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = μ • ((mMatrixRoot M p)⁻¹ *ᵥ 1) := by rw [hR_one, mulVec_smul]
    have hμ_pos : 0 < μ := by
      by_contra hle; push Not at hle
      have h0 : 0 ≤ ((mMatrixRoot M p)⁻¹ *ᵥ 1) i₀ :=
        (isEntrywiseNonneg_inv_mMatrixRoot hM p).mulVec_nonneg (fun _ ↦ zero_le_one) i₀
      have h1 := congrFun hinvR i₀
      simp only [Pi.one_apply, Pi.smul_apply, smul_eq_mul] at h1
      nlinarith
    have hμ_eq : μ = 1 := (pow_eq_one_iff_of_nonneg hμ_pos.le (by omega)).mp hμ_pow
    rw [hμ_eq, one_smul] at hinvR
    exact hinvR.symm

/-- **Higham–Lin Theorem 3.6 (Stochastic M-matrix inverses)**: if `M` is a nonsingular M-matrix
such that `M⁻¹ ∈ rowStochastic ℝ ι` (equivalently `M *ᵥ 1 = 1`), then `M⁻¹` is infinitely divisible
with stochastic `p`-th roots `(mMatrixRoot M p)⁻¹` converging to `1` and commuting with every
matrix that commutes with `M`. -/
theorem stochastic_inv_mMatrix_infinitely_divisible {M : Matrix ι ι ℝ}
    (hM : M.IsNonsingularMMatrix) (hinv : M⁻¹ ∈ rowStochastic ℝ ι) :
    M *ᵥ 1 = 1 ∧
      (∀ p : ℕ, 1 ≤ p →
        (mMatrixRoot M p)⁻¹ ∈ rowStochastic ℝ ι ∧ ((mMatrixRoot M p)⁻¹) ^ p = M⁻¹) ∧
      (∀ B : Matrix ι ι ℝ, Commute B M → ∀ p : ℕ, Commute B (mMatrixRoot M p)⁻¹) ∧
      Tendsto (fun p : ℕ ↦ (mMatrixRoot M p)⁻¹) atTop (𝓝 1) := by
  have hrow : M *ᵥ 1 = 1 :=
    (inv_mem_rowStochastic_iff_mulVec_one_of_isNonsingularMMatrix hM).mp hinv
  exact ⟨hrow,
    fun p hp ↦ ⟨inv_mMatrixRoot_mem_rowStochastic hM hrow hp, inv_mMatrixRoot_pow_eq hM hp⟩,
    fun B hcomm p ↦ (commute_mMatrixRoot hM p hcomm).2,
    tendsto_inv_mMatrixRoot hM⟩

end HighamLinTheorem

end HighamLin

/-! ### 4. Concrete witnesses -/

section Witnesses

/-- Concrete `Fin 2` Metzler zero-row-sum generator `![![-1, 1], ![1, -1]]`. -/
noncomputable def finTwoGenerator : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(-1 : ℝ), 1], ![1, -1]]

/-- Definitional expansion of `Matrix.finTwoGenerator`. -/
theorem finTwoGenerator_def :
    finTwoGenerator = Matrix.of ![![(-1 : ℝ), 1], ![1, -1]] := rfl

/-- Witness for `Matrix.finTwoGenerator`: it is Metzler with negative diagonal entries (hence not
entrywise nonnegative), has zero row sums, generates a stochastic semigroup `exp (t • Q)` with
determinant `Real.exp (-2 * t) > 0`, and `exp Q` admits stochastic `c`-th roots converging to `1`.
-/
theorem finTwoGenerator_witness :
    finTwoGenerator.IsMetzler ∧ ¬ finTwoGenerator.IsEntrywiseNonneg ∧
      finTwoGenerator *ᵥ 1 = 0 ∧
      (∀ t : ℝ, 0 ≤ t →
        NormedSpace.exp (t • finTwoGenerator) ∈ rowStochastic ℝ (Fin 2) ∧
          (NormedSpace.exp (t • finTwoGenerator)).det = Real.exp (-2 * t) ∧
          0 < (NormedSpace.exp (t • finTwoGenerator)).det) ∧
      (∀ c : ℕ, 1 ≤ c →
        NormedSpace.exp ((c : ℝ)⁻¹ • finTwoGenerator) ∈ rowStochastic ℝ (Fin 2) ∧
          (NormedSpace.exp ((c : ℝ)⁻¹ • finTwoGenerator)) ^ c =
            NormedSpace.exp finTwoGenerator) ∧
      Tendsto (fun c : ℕ ↦ NormedSpace.exp ((c : ℝ)⁻¹ • finTwoGenerator)) atTop (𝓝 1) := by
  have hQ : finTwoGenerator.IsMetzler := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [finTwoGenerator_def] at hij ⊢
  have hnot : ¬ finTwoGenerator.IsEntrywiseNonneg := fun h ↦ by
    have h00 : (0 : ℝ) ≤ -1 := by simpa [finTwoGenerator_def] using h 0 0
    linarith
  have hrow : finTwoGenerator *ᵥ 1 = 0 := by
    ext i; fin_cases i <;> norm_num [finTwoGenerator_def, mulVec, dotProduct, Fin.sum_univ_two]
  have htr : finTwoGenerator.trace = -2 := by
    simp only [trace, diag_apply, Fin.sum_univ_two, finTwoGenerator_def]; norm_num
  refine ⟨hQ, hnot, hrow, fun t ht ↦ ?_, fun c hc ↦ ?_,
    tendsto_exp_inv_natCast_smul finTwoGenerator⟩
  · refine ⟨exp_smul_mem_rowStochastic_of_isMetzler hQ hrow ht, ?_, det_exp_smul_pos _ _⟩
    rw [det_exp_smul, htr, mul_comm, mul_comm (-2 : ℝ) t]
  · exact ⟨exp_smul_mem_rowStochastic_of_isMetzler hQ hrow (inv_nonneg.mpr (Nat.cast_nonneg c)),
      exp_inv_natCast_smul_pow finTwoGenerator hc⟩

/-- Block sizes `![1, 2]` for the concrete `3 × 3` order-`2` block-cycle witness `1 ⊕ C_2`. -/
abbrev finThreeBlockCycleSizes : Fin 2 → ℕ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2

/-- Coordinate equivalence `(Σ k : Fin 2, Fin (finThreeBlockCycleSizes k)) ≃ Fin 3`. -/
def finThreeBlockCycleEquiv : (Σ k : Fin 2, Fin (finThreeBlockCycleSizes k)) ≃ Fin 3 where
  toFun := fun
    | ⟨⟨0, _⟩, _⟩ => 0
    | ⟨⟨1, _⟩, ⟨0, _⟩⟩ => 1
    | ⟨⟨1, _⟩, ⟨1, _⟩⟩ => 2
  invFun := fun
    | ⟨0, _⟩ => ⟨0, 0⟩
    | ⟨1, _⟩ => ⟨1, 0⟩
    | ⟨2, _⟩ => ⟨1, 1⟩
  left_inv := by
    rintro ⟨k, a⟩
    fin_cases k
    · fin_cases a; rfl
    · fin_cases a <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

/-- Concrete `Fin 3` block-cycle matrix `1 ⊕ C_2` of order `2`. -/
noncomputable def finThreeBlockCycle : Matrix (Fin 3) (Fin 3) ℝ :=
  sigmaBlockDiagEquiv (fun k ↦ directedCycle ℝ (finThreeBlockCycleSizes k)) finThreeBlockCycleEquiv

/-- Definitional expansion of `Matrix.finThreeBlockCycle`. -/
theorem finThreeBlockCycle_def :
    finThreeBlockCycle =
      sigmaBlockDiagEquiv (fun k ↦ directedCycle ℝ (finThreeBlockCycleSizes k))
        finThreeBlockCycleEquiv := rfl

/-- Concrete `3 × 3` nonsingular M-matrix `![![3, -1, -1], ![-2, 6, -3], ![-2, -3, 6]]` with row
sums equal to `1` and commuting with `Matrix.finThreeBlockCycle`. -/
noncomputable def finThreeStochasticMMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![(3 : ℝ), -1, -1], ![-2, 6, -3], ![-2, -3, 6]]

/-- Definitional expansion of `Matrix.finThreeStochasticMMatrix`. -/
theorem finThreeStochasticMMatrix_def :
    finThreeStochasticMMatrix = Matrix.of ![![(3 : ℝ), -1, -1], ![-2, 6, -3], ![-2, -3, 6]] := rfl

/-- **Concrete `Fin 3` lifting and sharpness witness**: `finThreeBlockCycle = 1 ⊕ C_2` has order
`2`, commutes with the nonsingular M-matrix `finThreeStochasticMMatrix` (whose inverse is
stochastic and infinitely divisible by Higham–Lin), and `A = finThreeBlockCycle *
finThreeStochasticMMatrix⁻¹` admits stochastic `(2 * k + 1)`-th roots converging to
`finThreeBlockCycle` and stochastic `x`-th roots for every odd `x ≥ 1`, while `A.det < 0` forbids
any even-order real or stochastic root. -/
theorem finThreeBlockCycle_mMatrix_witness :
    let L := finThreeBlockCycle
    let M := finThreeStochasticMMatrix
    let A := L * M⁻¹
    L ∈ rowStochastic ℝ (Fin 3) ∧
      Finset.univ.lcm finThreeBlockCycleSizes = 2 ∧
      (∀ c : ℕ, L ^ c = 1 ↔ 2 ∣ c) ∧
      M.IsNonsingularMMatrix ∧
      M *ᵥ 1 = 1 ∧
      M⁻¹ ∈ rowStochastic ℝ (Fin 3) ∧
      Commute M L ∧
      A ∈ rowStochastic ℝ (Fin 3) ∧
      (∀ k : ℕ, L * (mMatrixRoot M (2 * k + 1))⁻¹ ∈ rowStochastic ℝ (Fin 3) ∧
        (L * (mMatrixRoot M (2 * k + 1))⁻¹) ^ (2 * k + 1) = A) ∧
      Tendsto (fun k : ℕ ↦ L * (mMatrixRoot M (2 * k + 1))⁻¹) atTop (𝓝 L) ∧
      (∀ x : ℕ, 1 ≤ x → Nat.Coprime x 2 → ∃ B ∈ rowStochastic ℝ (Fin 3), B ^ x = A) ∧
      A.det < 0 ∧
      ∀ x : ℕ, Even x → ¬ ∃ B : Matrix (Fin 3) (Fin 3) ℝ, B ^ x = A := by
  intro L M A
  have hsizes : ∀ k : Fin 2, 1 ≤ finThreeBlockCycleSizes k := fun k ↦ by fin_cases k <;> decide
  have hlcm : Finset.univ.lcm finThreeBlockCycleSizes = 2 := by
    rw [Fin.univ_succ, Finset.cons_eq_insert, Finset.lcm_insert]; decide
  have hL_sim : IsPermSimilar L
      (sigmaBlockDiagEquiv (fun k ↦ directedCycle ℝ (finThreeBlockCycleSizes k))
        finThreeBlockCycleEquiv) := IsPermSimilar.refl _
  have hL_sto : L ∈ rowStochastic ℝ (Fin 3) :=
    sigmaBlockDiagEquiv_directedCycle_mem_rowStochastic ℝ finThreeBlockCycleSizes
      finThreeBlockCycleEquiv
  have hL_ord : ∀ c : ℕ, L ^ c = 1 ↔ 2 ∣ c := fun c ↦ by
    simpa only [hlcm] using
      pow_eq_one_iff_lcm_dvd_of_isPermSimilar_sigmaBlockDiagEquiv_directedCycle
        hsizes finThreeBlockCycleEquiv hL_sim c
  let N : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![(3 : ℝ), 1, 1], ![2, 0, 3], ![2, 3, 0]]
  have hN_nn : N.IsEntrywiseNonneg := fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [N]
  have hN_ρ : perronRoot N < 6 := by
    simpa using perronRoot_lt_of_pow_rowSum_lt hN_nn.apply Nat.one_pos fun i ↦ by
      rw [pow_one]; fin_cases i <;> norm_num [N, Fin.sum_univ_three]
  have hM_ns : M.IsNonsingularMMatrix := ⟨6, N, by norm_num, hN_nn, hN_ρ, by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [M, finThreeStochasticMMatrix_def, N]⟩
  have hM_one : M *ᵥ 1 = 1 := by
    ext i; fin_cases i <;> norm_num [M, finThreeStochasticMMatrix_def, mulVec, dotProduct,
      Fin.sum_univ_three]
  have hMinv_sto : M⁻¹ ∈ rowStochastic ℝ (Fin 3) :=
    (inv_mem_rowStochastic_iff_mulVec_one_of_isNonsingularMMatrix hM_ns).mpr hM_one
  have hL_mat : L = Matrix.of ![![(1 : ℝ), 0, 0], ![0, 0, 1], ![0, 1, 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [L, finThreeBlockCycle_def, sigmaBlockDiagEquiv_apply, finThreeBlockCycleEquiv,
        directedCycle_apply, Nat.ModEq]
  have hcomm : Commute M L := by
    rw [Commute, SemiconjBy]; ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [M, finThreeStochasticMMatrix_def, hL_mat, Matrix.mul_apply, Fin.sum_univ_three]
  have hR : ∀ c : ℕ, 1 ≤ c →
      (mMatrixRoot M c)⁻¹ ∈ rowStochastic ℝ (Fin 3) ∧
        ((mMatrixRoot M c)⁻¹) ^ c = M⁻¹ ∧ Commute (mMatrixRoot M c)⁻¹ L := fun c hc ↦
    ⟨inv_mMatrixRoot_mem_rowStochastic hM_ns hM_one hc, inv_mMatrixRoot_pow_eq hM_ns hc,
      (commute_mMatrixRoot hM_ns c hcomm.symm).2.symm⟩
  obtain ⟨hA_sto, hroots, hlim, hcop_roots⟩ :=
    blockCycle_mul_commuting_roots hsizes finThreeBlockCycleEquiv hL_sim hR
      (tendsto_inv_mMatrixRoot hM_ns)
  rw [hlcm] at hroots hlim hcop_roots
  have hdetL : L.det = -1 := by rw [hL_mat, Matrix.det_fin_three]; norm_num
  have hdetMinv : 0 < M⁻¹.det := by
    have hmul : M.det * M⁻¹.det = 1 := by
      rw [← Matrix.det_mul,
        Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det _).mp hM_ns.isUnit), Matrix.det_one]
    nlinarith [hM_ns.det_pos]
  have hdetA : A.det < 0 := by rw [Matrix.det_mul, hdetL, neg_one_mul]; linarith
  have hno_even : ∀ x : ℕ, Even x → ¬ ∃ B : Matrix (Fin 3) (Fin 3) ℝ, B ^ x = A := by
    rintro x ⟨m, rfl⟩ ⟨B, hB⟩
    have hdetB : A.det = (B.det ^ m) ^ 2 := by
      rw [← hB, Matrix.det_pow, show m + m = 2 * m by omega, mul_comm, pow_mul]
    linarith [sq_nonneg (B.det ^ m)]
  exact ⟨hL_sto, hlcm, hL_ord, hM_ns, hM_one, hMinv_sto, hcomm, hA_sto,
    fun k ↦ by simpa only [mul_comm k 2] using hroots k,
    by simpa only [mul_comm _ 2] using hlim, hcop_roots, hdetA, hno_even⟩

end Witnesses

end Matrix

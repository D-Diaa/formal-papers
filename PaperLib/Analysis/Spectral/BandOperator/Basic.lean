module

public import PaperLib.LinearAlgebra.ColFiniteMatrix.Ring
public import Mathlib.Analysis.InnerProductSpace.l2Space

import TauCeti.Analysis.Normed.Lp.Reindex

/-!
# Nonsymmetric $(r, q)$-Band Matrices, Moments, Generalized Hankel Matrices, and Weyl Resolvent

Foundational theory for nonsymmetric $(r, q)$-band matrices on $\mathbb{N} \times \mathbb{N}$
embedded in the ring `Matrix.ColFinite ℕ R`, exact boundary diagonals of their powers, matrix
moment sequences and generalized Hankel determinants, bounded band operators on
$\ell^2(\mathbb{N}; \mathbb{C})$, and Neumann series expansions of the Weyl solution and Weyl
matrix for $|z| > \|T\|$.

## Main declarations

- `IsBanded`, `IsBandMatrix`, `toColFinite`, `mul_apply_eq_sum_Icc`, `mul_apply_eq_sum_Icc_right`,
  `isBanded_mul`, `isBanded_pow`, `pow_apply_superdiag`, `pow_apply_subdiag`,
  `pow_apply_subdiag_ne_zero`: $(r, q)$-banded and normalized $(r, q)$-band matrices, embedding into
  `Matrix.ColFinite ℕ R`, banded multiplication/powers, and exact superdiagonal/subdiagonal power
  formulas.
- `moment`, `momentMat`, `hankelEntry`, `hankelMatrix`, `hankelSubmatrix`, `hankelDet`,
  `hankelDetExt`, `IsNormalizedMoments`, `isNormalizedMoments_moment`, `hankelDet_eq_one_of_lt`:
  moment sequences, generalized Hankel matrices and determinants, moment normalization, and unit
  lower-triangularity of leading Hankel blocks.
- `IsBoundedBanded`, `toCLM`, `toCLM_apply`, `toCLM_apply_single`, `norm_toCLM_le`,
  `one_le_norm_toCLM`, `toCLM_pow_apply_single`, `inner_toCLM_pow_single`, `resolventCLM`,
  `weylSolution`, `weylMatrix`, `isUnit_smul_one_sub_of_norm_lt`, `hasSum_resolventCLM_neumann`,
  `hasSum_weylSolution_neumann`, `weylMatrix_eq_tsum_neumann`: bounded band operators on
  $\ell^2(\mathbb{N}; \mathbb{C})$ and Neumann series representations of the resolvent and Weyl
  matrix.
- `witnessTwoOne`, `isBandMatrix_witnessTwoOne`, `isBoundedBanded_witnessTwoOne`,
  `witnessTwoThree`, `isBandMatrix_witnessTwoThree`,
  `not_strong_normalized_moments_witnessTwoThree`, `not_isBandMatrix_zero`, `not_isBandMatrix_one`:
  positive, sharpness, and negative witnesses.
-/

public section

noncomputable section

open scoped ENNReal InnerProductSpace

namespace BandOperator

/-! ### Banded and $(r, q)$-Band Matrices on `Matrix ℕ ℕ R` -/

section Banded

variable {R : Type*}

/-- A square $(\mathbb{N} \times \mathbb{N})$-matrix `M` is `(r, q)`-banded if `M i k = 0`
whenever `k > i + r` (above the `r`-th superdiagonal) or `i > k + q` (below the `q`-th
subdiagonal). -/
def IsBanded [Zero R] (r q : ℕ) (M : Matrix ℕ ℕ R) : Prop :=
  (∀ i k, i + r < k → M i k = 0) ∧ (∀ i k, k + q < i → M i k = 0)

theorem isBanded_def [Zero R] (r q : ℕ) (M : Matrix ℕ ℕ R) :
    IsBanded r q M = ((∀ i k, i + r < k → M i k = 0) ∧ (∀ i k, k + q < i → M i k = 0)) := by rfl

@[simp, grind =]
theorem isBanded_iff [Zero R] {r q : ℕ} {M : Matrix ℕ ℕ R} :
    IsBanded r q M ↔ (∀ i k, i + r < k → M i k = 0) ∧ (∀ i k, k + q < i → M i k = 0) := Iff.rfl

theorem IsBanded.apply_eq_zero_of_upper [Zero R] {r q : ℕ} {M : Matrix ℕ ℕ R}
    (hM : IsBanded r q M) {i k : ℕ} (hik : i + r < k) : M i k = 0 := hM.1 i k hik

theorem IsBanded.apply_eq_zero_of_lower [Zero R] {r q : ℕ} {M : Matrix ℕ ℕ R}
    (hM : IsBanded r q M) {i k : ℕ} (hik : k + q < i) : M i k = 0 := hM.2 i k hik

/-- Any nonzero entry `M i k ≠ 0` of an `(r, q)`-banded matrix satisfies `k ≤ i + r` and
`i ≤ k + q`. -/
theorem IsBanded.le_of_ne_zero [Zero R] {r q : ℕ} {M : Matrix ℕ ℕ R}
    (hM : IsBanded r q M) {i k : ℕ} (hik : M i k ≠ 0) : k ≤ i + r ∧ i ≤ k + q :=
  ⟨not_lt.mp fun h ↦ hik (hM.apply_eq_zero_of_upper h),
   not_lt.mp fun h ↦ hik (hM.apply_eq_zero_of_lower h)⟩

/-- Every `(r, q)`-banded matrix is column-finite. -/
theorem IsBanded.isColFinite [Zero R] {r q : ℕ} {M : Matrix ℕ ℕ R}
    (hM : IsBanded r q M) : M.IsColFinite := fun k ↦
  (Finset.Icc (k - r) (k + q)).finite_toSet.subset fun _ hi ↦ by
    obtain ⟨h1, h2⟩ := hM.le_of_ne_zero hi
    rw [Finset.mem_coe, Finset.mem_Icc]; omega

/-- Every `(r, q)`-banded matrix is row-finite. -/
theorem IsBanded.isRowFinite [Zero R] {r q : ℕ} {M : Matrix ℕ ℕ R}
    (hM : IsBanded r q M) : M.IsRowFinite := fun i ↦
  (Finset.Icc (i - q) (i + r)).finite_toSet.subset fun _ hk ↦ by
    obtain ⟨h1, h2⟩ := hM.le_of_ne_zero hk
    rw [Finset.mem_coe, Finset.mem_Icc]; omega

/-- Every `(r, q)`-banded matrix is row-and-column-finite. -/
theorem IsBanded.isRowColFinite [Zero R] {r q : ℕ} {M : Matrix ℕ ℕ R}
    (hM : IsBanded r q M) : M.IsRowColFinite := ⟨hM.isColFinite, hM.isRowFinite⟩

/-- Bandedness is monotone in the upper and lower band widths `r` and `q`. -/
theorem IsBanded.of_le [Zero R] {r₁ q₁ r₂ q₂ : ℕ} {M : Matrix ℕ ℕ R}
    (hM : IsBanded r₁ q₁ M) (hr : r₁ ≤ r₂) (hq : q₁ ≤ q₂) : IsBanded r₂ q₂ M :=
  ⟨fun i k hik ↦ hM.1 i k (by omega), fun i k hik ↦ hM.2 i k (by omega)⟩

/-- The zero matrix is `(r, q)`-banded for all `r, q : ℕ`. -/
theorem isBanded_zero [Zero R] (r q : ℕ) : IsBanded r q (0 : Matrix ℕ ℕ R) :=
  ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- The identity matrix is `(r, q)`-banded for all `r, q : ℕ`. -/
theorem isBanded_one [Zero R] [One R] (r q : ℕ) : IsBanded r q (1 : Matrix ℕ ℕ R) :=
  ⟨fun _ _ hik ↦ Matrix.one_apply_ne (by omega), fun _ _ hik ↦ Matrix.one_apply_ne (by omega)⟩

/-- Sum of two `(r, q)`-banded matrices is `(r, q)`-banded. -/
theorem IsBanded.add [AddZeroClass R] {r q : ℕ} {A B : Matrix ℕ ℕ R}
    (hA : IsBanded r q A) (hB : IsBanded r q B) : IsBanded r q (A + B) :=
  ⟨fun i k hik ↦ by simp [hA.1 i k hik, hB.1 i k hik],
   fun i k hik ↦ by simp [hA.2 i k hik, hB.2 i k hik]⟩

/-- Negation of an `(r, q)`-banded matrix is `(r, q)`-banded. -/
theorem IsBanded.neg [NegZeroClass R] {r q : ℕ} {A : Matrix ℕ ℕ R}
    (hA : IsBanded r q A) : IsBanded r q (-A) :=
  ⟨fun i k hik ↦ by simp [hA.1 i k hik], fun i k hik ↦ by simp [hA.2 i k hik]⟩

/-- Difference of two `(r, q)`-banded matrices is `(r, q)`-banded. -/
theorem IsBanded.sub [SubNegZeroMonoid R] {r q : ℕ} {A B : Matrix ℕ ℕ R}
    (hA : IsBanded r q A) (hB : IsBanded r q B) : IsBanded r q (A - B) :=
  ⟨fun i k hik ↦ by simp [hA.1 i k hik, hB.1 i k hik],
   fun i k hik ↦ by simp [hA.2 i k hik, hB.2 i k hik]⟩

/-- Scalar multiple of an `(r, q)`-banded matrix is `(r, q)`-banded. -/
theorem IsBanded.smul {S : Type*} [Zero R] [SMulZeroClass S R] (c : S) {r q : ℕ}
    {A : Matrix ℕ ℕ R} (hA : IsBanded r q A) : IsBanded r q (c • A) :=
  ⟨fun i k hik ↦ by simp [hA.1 i k hik], fun i k hik ↦ by simp [hA.2 i k hik]⟩

end Banded

section BandMatrix

variable {R : Type*} [Zero R] [One R]

/-- A normalized `(r, q)`-band matrix `M : Matrix ℕ ℕ R` satisfies `1 ≤ r`, `1 ≤ q`,
`IsBanded r q M`, unit `r`-th superdiagonal `M i (i + r) = 1`, and nowhere-vanishing `q`-th
subdiagonal `M (i + q) i ≠ 0`. -/
def IsBandMatrix (r q : ℕ) (M : Matrix ℕ ℕ R) : Prop :=
  1 ≤ r ∧ 1 ≤ q ∧ IsBanded r q M ∧ (∀ i, M i (i + r) = 1) ∧ (∀ i, M (i + q) i ≠ 0)

theorem isBandMatrix_def (r q : ℕ) (M : Matrix ℕ ℕ R) :
    IsBandMatrix r q M =
      (1 ≤ r ∧ 1 ≤ q ∧ IsBanded r q M ∧ (∀ i, M i (i + r) = 1) ∧ (∀ i, M (i + q) i ≠ 0)) := by
  rfl

@[simp, grind =]
theorem isBandMatrix_iff {r q : ℕ} {M : Matrix ℕ ℕ R} :
    IsBandMatrix r q M ↔
      1 ≤ r ∧ 1 ≤ q ∧ IsBanded r q M ∧ (∀ i, M i (i + r) = 1) ∧ (∀ i, M (i + q) i ≠ 0) :=
  Iff.rfl

theorem IsBandMatrix.r_pos {r q : ℕ} {M : Matrix ℕ ℕ R} (hM : IsBandMatrix r q M) : 0 < r := hM.1

theorem IsBandMatrix.q_pos {r q : ℕ} {M : Matrix ℕ ℕ R} (hM : IsBandMatrix r q M) : 0 < q := hM.2.1

theorem IsBandMatrix.isBanded {r q : ℕ} {M : Matrix ℕ ℕ R} (hM : IsBandMatrix r q M) :
    IsBanded r q M := hM.2.2.1

theorem IsBandMatrix.apply_eq_zero_of_upper {r q : ℕ} {M : Matrix ℕ ℕ R}
    (hM : IsBandMatrix r q M) {i k : ℕ} (hik : i + r < k) : M i k = 0 :=
  hM.isBanded.apply_eq_zero_of_upper hik

theorem IsBandMatrix.apply_eq_zero_of_lower {r q : ℕ} {M : Matrix ℕ ℕ R}
    (hM : IsBandMatrix r q M) {i k : ℕ} (hik : k + q < i) : M i k = 0 :=
  hM.isBanded.apply_eq_zero_of_lower hik

theorem IsBandMatrix.apply_superdiag {r q : ℕ} {M : Matrix ℕ ℕ R}
    (hM : IsBandMatrix r q M) (i : ℕ) : M i (i + r) = 1 := hM.2.2.2.1 i

theorem IsBandMatrix.apply_subdiag_ne_zero {r q : ℕ} {M : Matrix ℕ ℕ R}
    (hM : IsBandMatrix r q M) (i : ℕ) : M (i + q) i ≠ 0 := hM.2.2.2.2 i

theorem IsBandMatrix.isColFinite {r q : ℕ} {M : Matrix ℕ ℕ R} (hM : IsBandMatrix r q M) :
    M.IsColFinite := hM.isBanded.isColFinite

theorem IsBandMatrix.isRowFinite {r q : ℕ} {M : Matrix ℕ ℕ R} (hM : IsBandMatrix r q M) :
    M.IsRowFinite := hM.isBanded.isRowFinite

theorem IsBandMatrix.isRowColFinite {r q : ℕ} {M : Matrix ℕ ℕ R} (hM : IsBandMatrix r q M) :
    M.IsRowColFinite := hM.isBanded.isRowColFinite

end BandMatrix

section ColFinitePowers

variable {R : Type*}

/-- Embed an `(r, q)`-banded matrix `M : Matrix ℕ ℕ R` into `Matrix.ColFinite ℕ R`. -/
def toColFinite [Ring R] {r q : ℕ} (M : Matrix ℕ ℕ R) (hM : IsBanded r q M) :
    Matrix.ColFinite ℕ R :=
  Matrix.ColFinite.ofMatrix M hM.isColFinite

theorem toColFinite_def [Ring R] {r q : ℕ} (M : Matrix ℕ ℕ R) (hM : IsBanded r q M) :
    toColFinite M hM = Matrix.ColFinite.ofMatrix M hM.isColFinite := by rfl

@[simp, grind =]
theorem toColFinite_apply [Ring R] {r q : ℕ} (M : Matrix ℕ ℕ R) (hM : IsBanded r q M)
    (i j : ℕ) : toColFinite M hM i j = M i j := by rfl

@[simp, grind =]
theorem toMatrix_toColFinite [Ring R] {r q : ℕ} (M : Matrix ℕ ℕ R) (hM : IsBanded r q M) :
    (toColFinite M hM).toMatrix = M := by rfl

/-- The identity matrix in `Matrix.ColFinite ℕ R` is `(r, q)`-banded for all `r, q : ℕ`. -/
theorem isBanded_colFinite_one [Ring R] (r q : ℕ) :
    IsBanded r q (1 : Matrix.ColFinite ℕ R).toMatrix :=
  ⟨fun _ _ hik ↦ by
      rw [Matrix.ColFinite.toMatrix_apply]
      exact Matrix.ColFinite.one_apply_ne (by omega),
   fun _ _ hik ↦ by
      rw [Matrix.ColFinite.toMatrix_apply]
      exact Matrix.ColFinite.one_apply_ne (by omega)⟩

/-- Row-bounded finite-sum formula for multiplying a left-banded column-finite matrix `A` by
any column-finite matrix `B`. -/
theorem mul_apply_eq_sum_Icc [Ring R] {r₁ q₁ : ℕ} (A B : Matrix.ColFinite ℕ R)
    (hA : IsBanded r₁ q₁ A.toMatrix) (i j : ℕ) :
    (A * B) i j = ∑ s ∈ Finset.Icc (i - q₁) (i + r₁), A i s * B s j := by
  rw [Matrix.ColFinite.mul_apply, finsum_eq_sum_of_support_subset]
  intro s hs
  have hAs : A.toMatrix i s ≠ 0 := fun h0 ↦ by
    rw [Matrix.ColFinite.toMatrix_apply] at h0
    exact hs (by simp [h0])
  obtain ⟨h1, h2⟩ := hA.le_of_ne_zero hAs
  rw [Finset.mem_coe, Finset.mem_Icc]; omega

/-- Column-bounded finite-sum formula for multiplying any column-finite matrix `A` by a
right-banded column-finite matrix `B`. -/
theorem mul_apply_eq_sum_Icc_right [Ring R] {r₂ q₂ : ℕ} (A B : Matrix.ColFinite ℕ R)
    (hB : IsBanded r₂ q₂ B.toMatrix) (i j : ℕ) :
    (A * B) i j = ∑ s ∈ Finset.Icc (j - r₂) (j + q₂), A i s * B s j := by
  refine Matrix.ColFinite.mul_apply_eq_sum_finset A B i j fun s hs ↦ ?_
  have hBs : B.toMatrix s j ≠ 0 := by rwa [Matrix.ColFinite.toMatrix_apply]
  obtain ⟨h1, h2⟩ := hB.le_of_ne_zero hBs
  rw [Finset.mem_Icc]; omega

/-- Product of an `(r₁, q₁)`-banded matrix and an `(r₂, q₂)`-banded matrix in `Matrix.ColFinite`
is `(r₁ + r₂, q₁ + q₂)`-banded. -/
theorem isBanded_mul [Ring R] {r₁ q₁ r₂ q₂ : ℕ} {A B : Matrix.ColFinite ℕ R}
    (hA : IsBanded r₁ q₁ A.toMatrix) (hB : IsBanded r₂ q₂ B.toMatrix) :
    IsBanded (r₁ + r₂) (q₁ + q₂) (A * B).toMatrix := by
  refine ⟨fun i k hik ↦ ?_, fun i k hik ↦ ?_⟩
  · rw [Matrix.ColFinite.toMatrix_apply, mul_apply_eq_sum_Icc A B hA i k]
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    rw [Finset.mem_Icc] at hs
    have hBs : B s k = 0 := hB.apply_eq_zero_of_upper (by omega)
    simp [hBs]
  · rw [Matrix.ColFinite.toMatrix_apply, mul_apply_eq_sum_Icc_right A B hB i k]
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    rw [Finset.mem_Icc] at hs
    have hAs : A i s = 0 := hA.apply_eq_zero_of_lower (by omega)
    simp [hAs]

/-- The `k`-th power of an `(r, q)`-banded matrix in `Matrix.ColFinite` is
`(k * r, k * q)`-banded. -/
theorem isBanded_pow [Ring R] {r q : ℕ} {A : Matrix.ColFinite ℕ R}
    (hA : IsBanded r q A.toMatrix) (k : ℕ) : IsBanded (k * r) (k * q) (A ^ k).toMatrix := by
  induction k with
  | zero => simpa using isBanded_colFinite_one (R := R) 0 0
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul, Nat.succ_mul]
    exact isBanded_mul ih hA

/-- Exact `k * r`-th superdiagonal of `(toColFinite M hM.isBanded) ^ k`: every entry
`(i, i + k * r)` equals `1`. -/
theorem pow_apply_superdiag [Ring R] {r q : ℕ} {M : Matrix ℕ ℕ R} (hM : IsBandMatrix r q M)
    (i k : ℕ) : (toColFinite M hM.isBanded ^ k) i (i + k * r) = 1 := by
  let M_cf := toColFinite M hM.isBanded
  have hM_cf : IsBanded r q M_cf.toMatrix := by simpa [M_cf] using hM.isBanded
  change (M_cf ^ k) i (i + k * r) = 1
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_apply_eq_sum_Icc (M_cf ^ k) M_cf (isBanded_pow hM_cf k)]
    rw [Finset.sum_eq_single (i + k * r)]
    · rw [ih, one_mul, show i + (k + 1) * r = i + k * r + r by ring]
      simpa [M_cf] using hM.apply_superdiag (i + k * r)
    · intro s hs hne
      rw [Finset.mem_Icc] at hs
      have hlt : s + r < i + (k + 1) * r := by
        have : s < i + k * r := lt_of_le_of_ne hs.2 hne
        nlinarith
      have h0 : M_cf s (i + (k + 1) * r) = 0 := by
        simpa [M_cf] using hM.apply_eq_zero_of_upper hlt
      rw [h0, mul_zero]
    · intro hnot; exact False.elim (hnot (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))

/-- Exact `k * q`-th subdiagonal of `(toColFinite M hM.isBanded) ^ k` over a commutative ring:
`(M_cf ^ k) (j + k * q) j = ∏ t ∈ Finset.range k, M (j + (t + 1) * q) (j + t * q)`. -/
theorem pow_apply_subdiag [CommRing R] {r q : ℕ} {M : Matrix ℕ ℕ R} (hM : IsBandMatrix r q M)
    (j k : ℕ) :
    (toColFinite M hM.isBanded ^ k) (j + k * q) j =
      ∏ t ∈ Finset.range k, M (j + (t + 1) * q) (j + t * q) := by
  let M_cf := toColFinite M hM.isBanded
  have hM_cf : IsBanded r q M_cf.toMatrix := by simpa [M_cf] using hM.isBanded
  change (M_cf ^ k) (j + k * q) j = _
  induction k generalizing j with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_apply_eq_sum_Icc_right (M_cf ^ k) M_cf hM_cf]
    rw [Finset.sum_eq_single (j + q)]
    · rw [show j + (k + 1) * q = (j + q) + k * q by ring, ih (j + q), toColFinite_apply,
        Finset.prod_range_succ']
      congr 1
      · refine Finset.prod_congr rfl fun t _ ↦ ?_
        rw [show j + q + (t + 1) * q = j + (t + 1 + 1) * q by ring,
          show j + q + t * q = j + (t + 1) * q by ring]
      · simp
    · intro s hs hne
      rw [Finset.mem_Icc] at hs
      have hlt : s + k * q < j + (k + 1) * q := by
        have : s < j + q := lt_of_le_of_ne hs.2 hne
        nlinarith
      have hpow := (isBanded_pow hM_cf k).apply_eq_zero_of_lower hlt
      rw [Matrix.ColFinite.toMatrix_apply] at hpow
      rw [hpow, zero_mul]
    · intro hnot; exact False.elim (hnot (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))

/-- Over an integral domain, the `k * q`-th subdiagonal of `(toColFinite M hM.isBanded) ^ k` is
everywhere nonzero. -/
theorem pow_apply_subdiag_ne_zero [CommRing R] [IsDomain R] {r q : ℕ} {M : Matrix ℕ ℕ R}
    (hM : IsBandMatrix r q M) (j k : ℕ) :
    (toColFinite M hM.isBanded ^ k) (j + k * q) j ≠ 0 := by
  rw [pow_apply_subdiag hM j k, Finset.prod_ne_zero_iff]
  intro t _
  rw [show j + (t + 1) * q = (j + t * q) + q by ring]
  exact hM.apply_subdiag_ne_zero (j + t * q)

end ColFinitePowers

/-! ### Moment Sequences and Generalized Hankel Matrices -/

section MomentsAndHankel

variable {R : Type*}

/-- The `k`-th matrix moment entry `(M ^ k) m n` of a column-finite matrix `M`. -/
def moment [Ring R] (M : Matrix.ColFinite ℕ R) (k m n : ℕ) : R :=
  (M ^ k) m n

theorem moment_def [Ring R] (M : Matrix.ColFinite ℕ R) (k : ℕ) :
    moment M k = fun m n ↦ (M ^ k) m n := by rfl

@[simp, grind =]
theorem moment_apply [Ring R] (M : Matrix.ColFinite ℕ R) (k m n : ℕ) :
    moment M k m n = (M ^ k) m n := by rfl

/-- The `(r × q)` moment matrix `S_k = ((M ^ k)_{m, n})_{m < r, n < q}`. -/
def momentMat [Ring R] (M : Matrix.ColFinite ℕ R) (r q k : ℕ) : Matrix (Fin r) (Fin q) R :=
  Matrix.of fun m n ↦ moment M k m.1 n.1

theorem momentMat_def [Ring R] (M : Matrix.ColFinite ℕ R) (r q k : ℕ) :
    momentMat M r q k = Matrix.of fun m n ↦ moment M k m.1 n.1 := by rfl

@[simp, grind =]
theorem momentMat_apply [Ring R] (M : Matrix.ColFinite ℕ R) (r q k : ℕ)
    (m : Fin r) (n : Fin q) : momentMat M r q k m n = moment M k m.1 n.1 := by rfl

/-- Entry `(i, j)` of the generalized `(r, q)`-Hankel array associated with a moment family
`S : ℕ → ℕ → ℕ → R`, given by `S (i / r + j / q) (i % r) (j % q)`. -/
def hankelEntry (r q : ℕ) (S : ℕ → ℕ → ℕ → R) (i j : ℕ) : R :=
  S (i / r + j / q) (i % r) (j % q)

theorem hankelEntry_def (r q : ℕ) (S : ℕ → ℕ → ℕ → R) (i j : ℕ) :
    hankelEntry r q S i j = S (i / r + j / q) (i % r) (j % q) := by rfl

/-- The infinite generalized `(r, q)`-Hankel matrix `H` associated with `S`. -/
def hankelMatrix (r q : ℕ) (S : ℕ → ℕ → ℕ → R) : Matrix ℕ ℕ R :=
  Matrix.of (hankelEntry r q S)

theorem hankelMatrix_def (r q : ℕ) (S : ℕ → ℕ → ℕ → R) :
    hankelMatrix r q S = Matrix.of (hankelEntry r q S) := by rfl

@[simp, grind =]
theorem hankelMatrix_apply (r q : ℕ) (S : ℕ → ℕ → ℕ → R) (i j : ℕ) :
    hankelMatrix r q S i j = hankelEntry r q S i j := by rfl

/-- The `(k + 1) × (k + 1)` leading principal generalized Hankel submatrix `H_k`. -/
def hankelSubmatrix (r q : ℕ) (S : ℕ → ℕ → ℕ → R) (k : ℕ) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) R :=
  Matrix.of fun i j ↦ hankelEntry r q S i.1 j.1

theorem hankelSubmatrix_def (r q : ℕ) (S : ℕ → ℕ → ℕ → R) (k : ℕ) :
    hankelSubmatrix r q S k = Matrix.of fun i j ↦ hankelEntry r q S i.1 j.1 := by rfl

@[simp, grind =]
theorem hankelSubmatrix_apply (r q : ℕ) (S : ℕ → ℕ → ℕ → R) (k : ℕ) (i j : Fin (k + 1)) :
    hankelSubmatrix r q S k i j = hankelEntry r q S i.1 j.1 := by rfl

/-- The `k`-th generalized Hankel determinant `Δ_k = det(H_k)`. -/
def hankelDet [CommRing R] (r q : ℕ) (S : ℕ → ℕ → ℕ → R) (k : ℕ) : R :=
  (hankelSubmatrix r q S k).det

theorem hankelDet_def [CommRing R] (r q : ℕ) (S : ℕ → ℕ → ℕ → R) (k : ℕ) :
    hankelDet r q S k = (hankelSubmatrix r q S k).det := by rfl

/-- The shifted generalized Hankel determinant sequence `Δ_{k - 1}` with `hankelDetExt r q S 0 = 1`
and `hankelDetExt r q S (k + 1) = hankelDet r q S k`. -/
def hankelDetExt [CommRing R] (r q : ℕ) (S : ℕ → ℕ → ℕ → R) : ℕ → R
  | 0 => 1
  | k + 1 => hankelDet r q S k

@[simp, grind =]
theorem hankelDetExt_zero [CommRing R] (r q : ℕ) (S : ℕ → ℕ → ℕ → R) :
    hankelDetExt r q S 0 = 1 := by rfl

@[simp, grind =]
theorem hankelDetExt_succ [CommRing R] (r q : ℕ) (S : ℕ → ℕ → ℕ → R) (k : ℕ) :
    hankelDetExt r q S (k + 1) = hankelDet r q S k := by rfl

/-- Band-normalization condition for an `(r, q)` moment family `S : ℕ → ℕ → ℕ → R`:
for `m < r` and `n < q`, (1) whenever `l = 0` or `m + l * r ≤ n`, one has
`S l m n = if m + l * r = n then 1 else 0`, and (2) whenever `n + l * q < m`, one has `S l m n = 0`.
(For `r = 1`, condition (2) is vacuous and (1) reduces to `l ≤ n → S l 0 n = δ_{l, n}`.) -/
def IsNormalizedMoments [Zero R] [One R] (r q : ℕ) (S : ℕ → ℕ → ℕ → R) : Prop :=
  (∀ l m n, m < r → n < q → (l = 0 ∨ m + l * r ≤ n) →
    S l m n = if m + l * r = n then 1 else 0) ∧
  (∀ l m n, m < r → n < q → n + l * q < m → S l m n = 0)

theorem isNormalizedMoments_def [Zero R] [One R] (r q : ℕ) (S : ℕ → ℕ → ℕ → R) :
    IsNormalizedMoments r q S =
      ((∀ l m n, m < r → n < q → (l = 0 ∨ m + l * r ≤ n) →
        S l m n = if m + l * r = n then 1 else 0) ∧
       (∀ l m n, m < r → n < q → n + l * q < m → S l m n = 0)) := by rfl

@[simp, grind =]
theorem isNormalizedMoments_iff [Zero R] [One R] {r q : ℕ} {S : ℕ → ℕ → ℕ → R} :
    IsNormalizedMoments r q S ↔
      (∀ l m n, m < r → n < q → (l = 0 ∨ m + l * r ≤ n) →
        S l m n = if m + l * r = n then 1 else 0) ∧
      (∀ l m n, m < r → n < q → n + l * q < m → S l m n = 0) := Iff.rfl

/-- When `r = 1`, `IsNormalizedMoments 1 q S` simplifies to `l ≤ n → S l 0 n = δ_{l, n}`. -/
theorem isNormalizedMoments_r_one_iff [Zero R] [One R] {q : ℕ} {S : ℕ → ℕ → ℕ → R} :
    IsNormalizedMoments 1 q S ↔ ∀ l n, n < q → l ≤ n → S l 0 n = if l = n then 1 else 0 := by
  constructor
  · intro h l n hnq hln
    simpa using h.1 l 0 n zero_lt_one hnq (Or.inr (by simpa using hln))
  · intro h
    refine ⟨fun l m n hm hnq hcond ↦ ?_, fun l m n hm _ hlt ↦ ?_⟩
    · obtain rfl : m = 0 := Nat.lt_one_iff.mp hm
      rcases hcond with rfl | hle
      · simpa using h 0 n hnq (Nat.zero_le n)
      · simpa using h l n hnq (by simpa using hle)
    · obtain rfl : m = 0 := Nat.lt_one_iff.mp hm
      omega

/-- Every normalized `(r, q)`-band matrix `M` has normalized moments `moment (toColFinite M ...)`.
-/
theorem isNormalizedMoments_moment [Ring R] {r q : ℕ} {M : Matrix ℕ ℕ R}
    (hM : IsBandMatrix r q M) : IsNormalizedMoments r q (moment (toColFinite M hM.isBanded)) := by
  have hM_cf : IsBanded r q (toColFinite M hM.isBanded).toMatrix := by simpa using hM.isBanded
  refine ⟨fun l m n _ _ hcond ↦ ?_, fun l m n _ _ hlt ↦ ?_⟩
  · rw [moment_apply]
    rcases hcond with rfl | hle
    · simp only [pow_zero, zero_mul, add_zero]
      by_cases hmn : m = n
      · subst hmn; simp
      · simp [hmn, Matrix.ColFinite.one_apply_ne hmn]
    · by_cases hmn : m + l * r = n
      · rw [← hmn]; simp [pow_apply_superdiag hM m l]
      · simp only [hmn, ↓reduceIte]
        have hlt : m + l * r < n := lt_of_le_of_ne hle hmn
        have h0 := (isBanded_pow hM_cf l).apply_eq_zero_of_upper hlt
        rwa [Matrix.ColFinite.toMatrix_apply] at h0
  · rw [moment_apply]
    have h0 := (isBanded_pow hM_cf l).apply_eq_zero_of_lower hlt
    rwa [Matrix.ColFinite.toMatrix_apply] at h0

private lemma det_eq_one_of_lower_unitriangular [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (hupper : ∀ i j : Fin n, i < j → A i j = 0)
    (hdiag : ∀ i : Fin n, A i i = 1) : A.det = 1 := by
  rw [Matrix.det_apply', Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
  · simp [hdiag]
  · intro σ _ hσ
    have hex : ∃ j : Fin n, σ j < j := by
      by_contra hle
      push Not at hle
      have hsum : ∑ j : Fin n, (j : ℕ) = ∑ j : Fin n, (σ j : ℕ) :=
        (Equiv.sum_comp σ (fun j : Fin n ↦ (j : ℕ))).symm
      have hle' : ∀ j : Fin n, j ∈ (Finset.univ : Finset (Fin n)) → (j : ℕ) ≤ (σ j : ℕ) :=
        fun j _ ↦ hle j
      have heq : ∀ j : Fin n, σ j = j := fun j ↦ Fin.ext <|
        ((Finset.sum_eq_sum_iff_of_le hle').mp hsum j (Finset.mem_univ j)).symm
      exact hσ (Equiv.ext heq)
    obtain ⟨j, hj⟩ := hex
    have hprod : ∏ i : Fin n, A (σ i) i = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (hupper (σ j) j hj)
    simp [hprod]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ 1))

/-- For `k < q`, any normalized `(r, q)` moment family (`0 < r`) has unit lower-triangular
leading Hankel submatrix `hankelSubmatrix r q S k`, hence `hankelDet r q S k = 1`. -/
theorem hankelDet_eq_one_of_lt [CommRing R] {r q : ℕ} (hr : 0 < r) {S : ℕ → ℕ → ℕ → R}
    (hS : IsNormalizedMoments r q S) {k : ℕ} (hkq : k < q) : hankelDet r q S k = 1 := by
  rw [hankelDet_def]
  refine det_eq_one_of_lower_unitriangular (hankelSubmatrix r q S k) (fun i j hij ↦ ?_)
    (fun i ↦ ?_)
  · rw [hankelSubmatrix_apply, hankelEntry_def]
    have hjq : j.1 < q := lt_of_le_of_lt (Nat.le_of_lt_succ j.isLt) hkq
    have hdivj : j.1 / q = 0 := Nat.div_eq_of_lt hjq
    have hmodj : j.1 % q = j.1 := Nat.mod_eq_of_lt hjq
    have hlt : i.1 % r + (i.1 / r + j.1 / q) * r < j.1 % q := by
      rw [hdivj, add_zero, hmodj, add_comm, Nat.mul_comm, Nat.div_add_mod]
      exact hij
    have hval := hS.1 (i.1 / r + j.1 / q) (i.1 % r) (j.1 % q) (Nat.mod_lt _ hr)
      (by rw [hmodj]; exact hjq) (Or.inr hlt.le)
    simpa [hlt.ne] using hval
  · rw [hankelSubmatrix_apply, hankelEntry_def]
    have hiq : i.1 < q := lt_of_le_of_lt (Nat.le_of_lt_succ i.isLt) hkq
    have hdivi : i.1 / q = 0 := Nat.div_eq_of_lt hiq
    have hmodi : i.1 % q = i.1 := Nat.mod_eq_of_lt hiq
    have heq : i.1 % r + (i.1 / r + i.1 / q) * r = i.1 % q := by
      rw [hdivi, add_zero, hmodi, add_comm, Nat.mul_comm, Nat.div_add_mod]
    have hval := hS.1 (i.1 / r + i.1 / q) (i.1 % r) (i.1 % q) (Nat.mod_lt _ hr)
      (by rw [hmodi]; exact hiq) (Or.inr heq.le)
    simpa [heq] using hval

end MomentsAndHankel

/-! ### Bounded Band Operators on $\ell^2(\mathbb{N}; \mathbb{C})$ and Weyl Matrix -/

section BoundedBandOperator

/-- A complex `ℕ × ℕ` matrix `M` is bounded `(r, q)`-banded if it is `(r, q)`-banded and
uniformly entrywise bounded in norm. -/
def IsBoundedBanded (r q : ℕ) (M : Matrix ℕ ℕ ℂ) : Prop :=
  IsBanded r q M ∧ ∃ C : ℝ, ∀ i j, ‖M i j‖ ≤ C

theorem isBoundedBanded_def (r q : ℕ) (M : Matrix ℕ ℕ ℂ) :
    IsBoundedBanded r q M = (IsBanded r q M ∧ ∃ C : ℝ, ∀ i j, ‖M i j‖ ≤ C) := by rfl

@[simp, grind =]
theorem isBoundedBanded_iff {r q : ℕ} {M : Matrix ℕ ℕ ℂ} :
    IsBoundedBanded r q M ↔ IsBanded r q M ∧ ∃ C : ℝ, ∀ i j, ‖M i j‖ ≤ C := Iff.rfl

theorem IsBoundedBanded.isBanded {r q : ℕ} {M : Matrix ℕ ℕ ℂ} (hM : IsBoundedBanded r q M) :
    IsBanded r q M := hM.1

private lemma injOn_sub_of_le (q k : ℕ) :
    {i : ℕ | q ≤ i + k}.InjOn fun i ↦ i + k - q :=
  fun _ hi _ hj h ↦ add_right_cancel (tsub_inj_left hi hj h)

private def bandShiftVec (q k : ℕ) (ψ : lp (fun _ : ℕ ↦ ℂ) 2) : lp (fun _ : ℕ ↦ ℂ) 2 :=
  ⟨{i : ℕ | q ≤ i + k}.indicator (ψ ∘ fun i ↦ i + k - q),
    (lp.memℓp ψ).indicator_comp (injOn_sub_of_le q k)⟩

private lemma norm_bandDiagShift_coord_le (M : Matrix ℕ ℕ ℂ) (q : ℕ) (C : ℝ)
    (hC : ∀ i j, ‖M i j‖ ≤ C) (k : ℕ) (ψ : lp (fun _ : ℕ ↦ ℂ) 2) (i : ℕ) :
    ‖if q ≤ i + k then M i (i + k - q) * ψ (i + k - q) else 0‖ ≤
      ‖((C : ℂ) • bandShiftVec q k ψ) i‖ := by
  have hC0 : 0 ≤ C := (norm_nonneg (M 0 0)).trans (hC 0 0)
  by_cases hi : q ≤ i + k
  · have hnormC : ‖(C : ℂ)‖ = C := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hC0]
    have hS : ((C : ℂ) • bandShiftVec q k ψ) i = (C : ℂ) * ψ (i + k - q) := by
      change (C : ℂ) * Set.indicator {i : ℕ | q ≤ i + k} (ψ ∘ fun i ↦ i + k - q) i = _
      rw [Set.indicator_of_mem (show i ∈ {i : ℕ | q ≤ i + k} from hi), Function.comp_apply]
    simp only [hi, ↓reduceIte]
    rw [hS, norm_mul, norm_mul, hnormC]
    exact mul_le_mul_of_nonneg_right (hC i (i + k - q)) (norm_nonneg (ψ (i + k - q)))
  · simp only [hi, ↓reduceIte, norm_zero]
    exact norm_nonneg _

private lemma memℓp_bandDiagShift (M : Matrix ℕ ℕ ℂ) (q : ℕ) (C : ℝ) (hC : ∀ i j, ‖M i j‖ ≤ C)
    (k : ℕ) (ψ : lp (fun _ : ℕ ↦ ℂ) 2) :
    Memℓp (fun i ↦ if q ≤ i + k then M i (i + k - q) * ψ (i + k - q) else 0) 2 :=
  (lp.memℓp ((C : ℂ) • bandShiftVec q k ψ)).mono' (norm_bandDiagShift_coord_le M q C hC k ψ)

private lemma norm_bandDiagShift_apply_le (M : Matrix ℕ ℕ ℂ) (q : ℕ) (C : ℝ)
    (hC : ∀ i j, ‖M i j‖ ≤ C) (k : ℕ) (ψ : lp (fun _ : ℕ ↦ ℂ) 2) :
    ‖(⟨fun i ↦ if q ≤ i + k then M i (i + k - q) * ψ (i + k - q) else 0,
      memℓp_bandDiagShift M q C hC k ψ⟩ : lp (fun _ : ℕ ↦ ℂ) 2)‖ ≤ C * ‖ψ‖ := by
  have hC0 : 0 ≤ C := (norm_nonneg (M 0 0)).trans (hC 0 0)
  have hSψ : ‖bandShiftVec q k ψ‖ ≤ ‖ψ‖ :=
    lp.norm_le_of_forall_eq_indicator_comp (injOn_sub_of_le q k) fun _ ↦ rfl
  have hmono : ‖(⟨fun i ↦ if q ≤ i + k then M i (i + k - q) * ψ (i + k - q) else 0,
      memℓp_bandDiagShift M q C hC k ψ⟩ : lp (fun _ : ℕ ↦ ℂ) 2)‖ ≤
      ‖(C : ℂ) • bandShiftVec q k ψ‖ :=
    lp.norm_mono (by norm_num) (norm_bandDiagShift_coord_le M q C hC k ψ)
  calc _ ≤ ‖(C : ℂ) • bandShiftVec q k ψ‖ := hmono
    _ = C * ‖bandShiftVec q k ψ‖ := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hC0]
    _ ≤ C * ‖ψ‖ := mul_le_mul_of_nonneg_left hSψ hC0

private def bandDiagShift (M : Matrix ℕ ℕ ℂ) (q : ℕ) (C : ℝ) (hC : ∀ i j, ‖M i j‖ ≤ C)
    (k : ℕ) : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun ψ ↦
        ⟨fun i ↦ if q ≤ i + k then M i (i + k - q) * ψ (i + k - q) else 0,
          memℓp_bandDiagShift M q C hC k ψ⟩
      map_add' := fun ϕ ψ ↦ by ext i; simp only [lp.coeFn_add, Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun c ψ ↦ by
        ext i; simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> ring }
    C (norm_bandDiagShift_apply_le M q C hC k)

private lemma bandDiagShift_apply (M : Matrix ℕ ℕ ℂ) (q : ℕ) (C : ℝ) (hC : ∀ i j, ‖M i j‖ ≤ C)
    (k : ℕ) (ψ : lp (fun _ : ℕ ↦ ℂ) 2) (i : ℕ) :
    bandDiagShift M q C hC k ψ i = if q ≤ i + k then M i (i + k - q) * ψ (i + k - q) else 0 :=
  rfl

private lemma norm_bandDiagShift_le (M : Matrix ℕ ℕ ℂ) (q : ℕ) (C : ℝ) (hC : ∀ i j, ‖M i j‖ ≤ C)
    (k : ℕ) : ‖bandDiagShift M q C hC k‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg (M 0 0)).trans (hC 0 0))
    (norm_bandDiagShift_apply_le M q C hC k)

private def toCLMOfBound (r q : ℕ) (M : Matrix ℕ ℕ ℂ) (C : ℝ) (hC : ∀ i j, ‖M i j‖ ≤ C) :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  ∑ k ∈ Finset.range (r + q + 1), bandDiagShift M q C hC k

private lemma toCLMOfBound_apply (r q : ℕ) (M : Matrix ℕ ℕ ℂ) (C : ℝ) (hC : ∀ i j, ‖M i j‖ ≤ C)
    (ψ : lp (fun _ : ℕ ↦ ℂ) 2) (i : ℕ) :
    toCLMOfBound r q M C hC ψ i = ∑ j ∈ Finset.Icc (i - q) (i + r), M i j * ψ j := by
  rw [toCLMOfBound, sum_apply, lp.coeFn_sum, Finset.sum_apply]
  simp_rw [bandDiagShift_apply, ← Finset.sum_filter]
  refine Finset.sum_bij (fun k _ ↦ i + k - q) (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ h ↦ ?_)
    (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
  · simp only [Finset.mem_filter, Finset.mem_range] at hk
    rw [Finset.mem_Icc]; omega
  · simp only [Finset.mem_filter] at hk₁ hk₂
    omega
  · rw [Finset.mem_Icc] at hj
    refine ⟨j + q - i, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; omega
    · omega

/-- The bounded linear operator on $\ell^2(\mathbb{N}; \mathbb{C})$ induced by a bounded
`(r, q)`-banded matrix `M`. -/
def toCLM {r q : ℕ} {M : Matrix ℕ ℕ ℂ} (hM : IsBoundedBanded r q M) :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  toCLMOfBound r q M (Classical.choose hM.2) (Classical.choose_spec hM.2)

@[simp, grind =]
theorem toCLM_apply {r q : ℕ} {M : Matrix ℕ ℕ ℂ} (hM : IsBoundedBanded r q M)
    (ψ : lp (fun _ : ℕ ↦ ℂ) 2) (i : ℕ) :
    toCLM hM ψ i = ∑ j ∈ Finset.Icc (i - q) (i + r), M i j * ψ j :=
  toCLMOfBound_apply r q M _ _ ψ i

theorem toCLM_def {r q : ℕ} {M : Matrix ℕ ℕ ℂ} (hM : IsBoundedBanded r q M)
    (ψ : lp (fun _ : ℕ ↦ ℂ) 2) (i : ℕ) :
    toCLM hM ψ i = ∑ j ∈ Finset.Icc (i - q) (i + r), M i j * ψ j :=
  toCLM_apply hM ψ i

/-- Action of `toCLM hM` on a standard basis vector `lp.single 2 j 1` at coordinate `i`. -/
theorem toCLM_apply_single {r q : ℕ} {M : Matrix ℕ ℕ ℂ} (hM : IsBoundedBanded r q M)
    (i j : ℕ) : toCLM hM (lp.single 2 j 1) i = M i j := by
  rw [toCLM_apply]
  by_cases hj : j ∈ Finset.Icc (i - q) (i + r)
  · rw [Finset.sum_eq_single j]
    · simp
    · intro s _ hs
      rw [lp.single_apply_ne (E := fun _ : ℕ ↦ ℂ) 2 j 1 hs, mul_zero]
    · intro hnot; exact False.elim (hnot hj)
  · rw [Finset.sum_eq_zero]
    · rw [Finset.mem_Icc] at hj
      symm
      rcases lt_or_ge j (i - q) with hlt | hge
      · exact hM.isBanded.apply_eq_zero_of_lower (by omega)
      · exact hM.isBanded.apply_eq_zero_of_upper (by omega)
    · intro s hs
      have hsj : s ≠ j := fun h ↦ hj (h ▸ hs)
      rw [lp.single_apply_ne (E := fun _ : ℕ ↦ ℂ) 2 j 1 hsj, mul_zero]

/-- Operator norm bound `‖toCLM hM‖ ≤ (r + q + 1) * C` from an entrywise bound `‖M i j‖ ≤ C`. -/
theorem norm_toCLM_le {r q : ℕ} {M : Matrix ℕ ℕ ℂ} (hM : IsBoundedBanded r q M)
    {C : ℝ} (hC : ∀ i j, ‖M i j‖ ≤ C) : ‖toCLM hM‖ ≤ (r + q + 1) * C := by
  have heq : toCLM hM = toCLMOfBound r q M C hC := by
    ext ψ i; rw [toCLM_apply, toCLMOfBound_apply]
  rw [heq, toCLMOfBound]
  calc ‖∑ k ∈ Finset.range (r + q + 1), bandDiagShift M q C hC k‖
      ≤ ∑ k ∈ Finset.range (r + q + 1), ‖bandDiagShift M q C hC k‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.range (r + q + 1), C :=
        Finset.sum_le_sum fun k _ ↦ norm_bandDiagShift_le M q C hC k
    _ = (r + q + 1) * C := by simp [Nat.cast_add]

/-- Lower operator-norm bound `1 ≤ ‖toCLM hM‖` when `M` is also a normalized `(r, q)`-band
matrix. -/
theorem one_le_norm_toCLM {r q : ℕ} {M : Matrix ℕ ℕ ℂ} (hM : IsBandMatrix r q M)
    (hB : IsBoundedBanded r q M) : 1 ≤ ‖toCLM hB‖ := by
  have hcoord : ‖toCLM hB (lp.single 2 r 1) 0‖ = 1 := by
    rw [toCLM_apply_single, ← zero_add r, hM.apply_superdiag 0, norm_one]
  have hsingle : ‖lp.single (E := fun _ : ℕ ↦ ℂ) 2 r (1 : ℂ)‖ = 1 := by
    simp [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
  calc (1 : ℝ) = ‖toCLM hB (lp.single 2 r 1) 0‖ := hcoord.symm
    _ ≤ ‖toCLM hB (lp.single 2 r 1)‖ := lp.norm_apply_le_norm (by norm_num) _ 0
    _ ≤ ‖toCLM hB‖ * ‖lp.single (E := fun _ : ℕ ↦ ℂ) 2 r (1 : ℂ)‖ := (toCLM hB).le_opNorm _
    _ = ‖toCLM hB‖ := by rw [hsingle, mul_one]

private lemma toCLM_single_eq_sum {r q : ℕ} {M : Matrix ℕ ℕ ℂ} (hM : IsBoundedBanded r q M)
    (j : ℕ) :
    toCLM hM (lp.single 2 j 1) =
      ∑ s ∈ Finset.Icc (j - r) (j + q), M s j • lp.single 2 s (1 : ℂ) := by
  ext i
  rw [toCLM_apply_single, lp.coeFn_sum, Finset.sum_apply]
  simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hi : i ∈ Finset.Icc (j - r) (j + q)
  · rw [Finset.sum_eq_single i]
    · simp
    · intro s _ hs
      rw [lp.single_apply_ne (E := fun _ : ℕ ↦ ℂ) 2 s 1 hs.symm, mul_zero]
    · intro hnot; exact False.elim (hnot hi)
  · rw [Finset.sum_eq_zero]
    · rw [Finset.mem_Icc] at hi
      rcases lt_or_ge i (j - r) with hlt | hge
      · exact hM.isBanded.apply_eq_zero_of_upper (by omega)
      · exact hM.isBanded.apply_eq_zero_of_lower (by omega)
    · intro s hs
      have hsi : i ≠ s := fun h ↦ hi (h ▸ hs)
      rw [lp.single_apply_ne (E := fun _ : ℕ ↦ ℂ) 2 s 1 hsi, mul_zero]

/-- Powers of `toCLM hM` act on standard basis vectors via matrix powers in
`Matrix.ColFinite ℕ ℂ`. -/
theorem toCLM_pow_apply_single {r q : ℕ} {M : Matrix ℕ ℕ ℂ} (hM : IsBoundedBanded r q M)
    (k i j : ℕ) :
    ((toCLM hM ^ k) (lp.single 2 j 1)) i = ((toColFinite M hM.isBanded) ^ k) i j := by
  let T := toCLM hM
  let M_cf := toColFinite M hM.isBanded
  have hM_cf : IsBanded r q M_cf.toMatrix := by simpa [M_cf] using hM.isBanded
  change ((T ^ k) (lp.single 2 j 1)) i = (M_cf ^ k) i j
  induction k generalizing j with
  | zero =>
    rw [pow_zero]
    change (lp.single (E := fun _ : ℕ ↦ ℂ) 2 j (1 : ℂ)) i = (1 : Matrix.ColFinite ℕ ℂ) i j
    by_cases hij : i = j
    · subst hij; simp
    · rw [lp.single_apply_ne (E := fun _ : ℕ ↦ ℂ) 2 j 1 hij,
        Matrix.ColFinite.one_apply_ne hij]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    change ((T ^ k) (T (lp.single 2 j 1))) i = ((M_cf ^ k) * M_cf) i j
    rw [toCLM_single_eq_sum hM j, map_sum]
    simp only [map_smul, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    rw [mul_apply_eq_sum_Icc_right (M_cf ^ k) M_cf hM_cf i j]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [ih s, mul_comm, toColFinite_apply]

/-- Hilbert inner product of standard basis vectors against powers of `toCLM hM` recovers
the `(i, j)`-entry of `(toColFinite M hM.isBanded) ^ k`. -/
theorem inner_toCLM_pow_single {r q : ℕ} {M : Matrix ℕ ℕ ℂ} (hM : IsBoundedBanded r q M)
    (k i j : ℕ) :
    ⟪lp.single 2 i (1 : ℂ), (toCLM hM ^ k) (lp.single 2 j 1)⟫_ℂ =
      ((toColFinite M hM.isBanded) ^ k) i j := by
  rw [lp.inner_single_left]
  simpa using toCLM_pow_apply_single hM k i j

/-- The resolvent `(z • 1 - T)⁻¹` of a bounded operator `T` on $\ell^2(\mathbb{N}; \mathbb{C})$,
realized via `Ring.inverse`. -/
def resolventCLM (T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) (z : ℂ) :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  Ring.inverse (z • (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) - T)

theorem resolventCLM_def (T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) (z : ℂ) :
    resolventCLM T z =
      Ring.inverse (z • (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) - T) := by rfl

/-- The `n`-th Weyl solution vector `Φ_i^n(z) = ((z I - T)⁻¹ e_n)_i` for a bounded operator
`T` on $\ell^2(\mathbb{N}; \mathbb{C})$. -/
def weylSolution (T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) (z : ℂ)
    (n i : ℕ) : ℂ :=
  (resolventCLM T z (lp.single 2 n 1)) i

theorem weylSolution_def (T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) (z : ℂ)
    (n i : ℕ) : weylSolution T z n i = (resolventCLM T z (lp.single 2 n 1)) i := by rfl

/-- The `(r × q)` Weyl matrix `𝔐_{m, n}(z, T) = Φ_m^n(z) = ((z I - T)⁻¹ e_n)_m`. -/
def weylMatrix (T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) (r q : ℕ) (z : ℂ) :
    Matrix (Fin r) (Fin q) ℂ :=
  Matrix.of fun m n ↦ weylSolution T z n.1 m.1

theorem weylMatrix_def (T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) (r q : ℕ)
    (z : ℂ) : weylMatrix T r q z = Matrix.of fun m n ↦ weylSolution T z n.1 m.1 := by rfl

@[simp, grind =]
theorem weylMatrix_apply (T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) (r q : ℕ)
    (z : ℂ) (m : Fin r) (n : Fin q) :
    weylMatrix T r q z m n = weylSolution T z n.1 m.1 := by rfl

private lemma norm_inv_smul_lt_one {T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2}
    {z : ℂ} (hz : ‖T‖ < ‖z‖) : ‖z⁻¹ • T‖ < 1 := by
  have hz_pos : 0 < ‖z‖ := (norm_nonneg T).trans_lt hz
  rw [norm_smul, norm_inv, inv_mul_lt_iff₀ hz_pos, mul_one]
  exact hz

private lemma z_ne_zero_of_norm_lt {T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2}
    {z : ℂ} (hz : ‖T‖ < ‖z‖) : z ≠ 0 :=
  norm_pos_iff.mp ((norm_nonneg T).trans_lt hz)

private def smulOneUnit {z : ℂ} (hz0 : z ≠ 0) :
    (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)ˣ where
  val := z • (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
  inv := z⁻¹ • (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
  val_inv := by rw [smul_mul_smul_comm, mul_one, mul_inv_cancel₀ hz0, one_smul]
  inv_val := by rw [smul_mul_smul_comm, mul_one, inv_mul_cancel₀ hz0, one_smul]

private lemma smul_one_sub_eq (T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
    {z : ℂ} (hz0 : z ≠ 0) :
    z • (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) - T =
      (smulOneUnit hz0 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) *
        (1 - z⁻¹ • T) := by
  rw [mul_sub, mul_one]
  simp only [smulOneUnit, smul_mul_assoc, one_mul, smul_smul, mul_inv_cancel₀ hz0, one_smul]

/-- Whenever `‖T‖ < ‖z‖`, the operator `z • 1 - T` is invertible in the Banach algebra of bounded
operators on $\ell^2(\mathbb{N}; \mathbb{C})$. -/
theorem isUnit_smul_one_sub_of_norm_lt
    {T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2} {z : ℂ} (hz : ‖T‖ < ‖z‖) :
    IsUnit (z • (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) - T) := by
  have hz0 : z ≠ 0 := z_ne_zero_of_norm_lt hz
  rw [smul_one_sub_eq T hz0]
  exact (smulOneUnit hz0).isUnit.mul (isUnit_one_sub_of_norm_lt_one (norm_inv_smul_lt_one hz))

/-- Operator-norm Neumann series `(z I - T)⁻¹ = ∑_{k=0}^∞ z^{-(k+1)} T^k` for `‖T‖ < ‖z‖`. -/
theorem hasSum_resolventCLM_neumann
    {T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2} {z : ℂ} (hz : ‖T‖ < ‖z‖) :
    HasSum (fun k : ℕ ↦ (z ^ (k + 1))⁻¹ • T ^ k) (resolventCLM T z) := by
  have hz0 : z ≠ 0 := z_ne_zero_of_norm_lt hz
  have hlt : ‖z⁻¹ • T‖ < 1 := norm_inv_smul_lt_one hz
  have hsum := (hasSum_geom_series_inverse (z⁻¹ • T) hlt).const_smul z⁻¹
  have hterm : (fun k : ℕ ↦ z⁻¹ • (z⁻¹ • T) ^ k) = fun k : ℕ ↦ (z ^ (k + 1))⁻¹ • T ^ k := by
    ext k; rw [smul_pow, smul_smul, ← inv_pow, ← pow_succ']
  let A := lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2
  let u1 := Units.oneSub (z⁻¹ • T) hlt
  let u := smulOneUnit hz0 * u1
  have hinv : z⁻¹ • Ring.inverse (1 - z⁻¹ • T) = resolventCLM T z := by
    rw [resolventCLM_def, smul_one_sub_eq T hz0]
    change z⁻¹ • Ring.inverse (u1 : A) = Ring.inverse (u : A)
    rw [Ring.inverse_unit u]
    simp only [u, mul_inv_rev, Units.val_mul]
    rw [← Ring.inverse_unit u1]
    change z⁻¹ • Ring.inverse (u1 : A) = Ring.inverse (u1 : A) * (z⁻¹ • 1)
    rw [mul_smul_comm, mul_one]
  rwa [hterm, hinv] at hsum

/-- Coordinatewise Neumann series for the Weyl solution `weylSolution (toCLM hM) z n i` when
`‖toCLM hM‖ < ‖z‖`. -/
theorem hasSum_weylSolution_neumann {r q : ℕ} {M : Matrix ℕ ℕ ℂ} (hM : IsBoundedBanded r q M)
    {z : ℂ} (hz : ‖toCLM hM‖ < ‖z‖) (n i : ℕ) :
    HasSum (fun k : ℕ ↦ ((toColFinite M hM.isBanded) ^ k) i n / z ^ (k + 1))
      (weylSolution (toCLM hM) z n i) := by
  let L : (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) →L[ℂ] ℂ :=
    (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 i).comp
      (ContinuousLinearMap.apply ℂ (lp (fun _ : ℕ ↦ ℂ) 2) (lp.single 2 n 1))
  have hL := L.hasSum (hasSum_resolventCLM_neumann hz)
  have heval : ∀ ψ : lp (fun _ : ℕ ↦ ℂ) 2, lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 i ψ = ψ i :=
    fun _ ↦ rfl
  have hterm : (fun k : ℕ ↦ L ((z ^ (k + 1))⁻¹ • (toCLM hM) ^ k)) =
      fun k : ℕ ↦ ((toColFinite M hM.isBanded) ^ k) i n / z ^ (k + 1) := by
    funext k
    simp only [L, ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.apply_apply, heval, smul_apply, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul, toCLM_pow_apply_single, div_eq_mul_inv, mul_comm]
  have hval : L (resolventCLM (toCLM hM) z) = weylSolution (toCLM hM) z n i := by
    simp [L, heval, weylSolution_def]
  rwa [hterm, hval] at hL

/-- Neumann power series representation of the Weyl matrix entries
`weylMatrix (toCLM hM) r q z m n = ∑' k, moment (toColFinite M hM.isBanded) k m.1 n.1 / z ^ (k + 1)`
for `‖toCLM hM‖ < ‖z‖`. -/
theorem weylMatrix_eq_tsum_neumann {r q : ℕ} {M : Matrix ℕ ℕ ℂ} (hM : IsBoundedBanded r q M)
    {z : ℂ} (hz : ‖toCLM hM‖ < ‖z‖) (m : Fin r) (n : Fin q) :
    weylMatrix (toCLM hM) r q z m n =
      ∑' k : ℕ, moment (toColFinite M hM.isBanded) k m.1 n.1 / z ^ (k + 1) := by
  rw [weylMatrix_apply, ← (hasSum_weylSolution_neumann hM hz n.1 m.1).tsum_eq]
  simp only [moment_apply]

end BoundedBandOperator

/-! ### Non-Vacuity, Sharpness, and Negative Witnesses -/

section Witnesses

/-- Concrete `(2, 1)`-band matrix over `ℂ` with unit `2`-nd superdiagonal and unit `1`-st
subdiagonal. -/
def witnessTwoOne : Matrix ℕ ℕ ℂ :=
  Matrix.of fun i j ↦ if j = i + 2 then 1 else if i = j + 1 then 1 else 0

/-- `witnessTwoOne` satisfies `IsBandMatrix 2 1`. -/
theorem isBandMatrix_witnessTwoOne : IsBandMatrix 2 1 witnessTwoOne := by
  refine ⟨by norm_num, by norm_num, ⟨fun i k hik ↦ ?_, fun i k hik ↦ ?_⟩,
    fun i ↦ by simp [witnessTwoOne], fun i ↦ ?_⟩
  · simp only [witnessTwoOne, Matrix.of_apply]; split_ifs <;> first | omega | rfl
  · simp only [witnessTwoOne, Matrix.of_apply]; split_ifs <;> first | omega | rfl
  · simp only [witnessTwoOne, Matrix.of_apply]
    split_ifs <;> first | omega | exact one_ne_zero

/-- `witnessTwoOne` satisfies `IsBoundedBanded 2 1` with entrywise bound `1`. -/
theorem isBoundedBanded_witnessTwoOne : IsBoundedBanded 2 1 witnessTwoOne :=
  ⟨isBandMatrix_witnessTwoOne.isBanded, 1, fun i j ↦ by
    simp only [witnessTwoOne, Matrix.of_apply]; split_ifs <;> simp⟩

/-- Operator norm bound `‖toCLM isBoundedBanded_witnessTwoOne‖ ≤ 4` for the `(2, 1)`-band
witness. -/
theorem norm_toCLM_witnessTwoOne_le : ‖toCLM isBoundedBanded_witnessTwoOne‖ ≤ 4 := by
  have h := norm_toCLM_le isBoundedBanded_witnessTwoOne (C := 1) fun i j ↦ by
    simp only [witnessTwoOne, Matrix.of_apply]; split_ifs <;> simp
  norm_num at h; exact h

/-- Concrete `(2, 3)`-band matrix over `ℂ` having nonzero `(1, 2)` entry, showing why
`IsNormalizedMoments` uses the sharp condition `l = 0 ∨ m + l * r ≤ n` rather than `l * r ≤ n`. -/
def witnessTwoThree : Matrix ℕ ℕ ℂ :=
  Matrix.of fun i j ↦
    if j = i + 2 then 1 else if i = j + 3 then 1 else if i = 1 ∧ j = 2 then 1 else 0

/-- `witnessTwoThree` satisfies `IsBandMatrix 2 3`. -/
theorem isBandMatrix_witnessTwoThree : IsBandMatrix 2 3 witnessTwoThree := by
  refine ⟨by norm_num, by norm_num, ⟨fun i k hik ↦ ?_, fun i k hik ↦ ?_⟩,
    fun i ↦ by simp [witnessTwoThree], fun i ↦ ?_⟩
  · simp only [witnessTwoThree, Matrix.of_apply]; split_ifs <;> first | omega | rfl
  · simp only [witnessTwoThree, Matrix.of_apply]; split_ifs <;> first | omega | rfl
  · simp only [witnessTwoThree, Matrix.of_apply]
    split_ifs <;> first | omega | exact one_ne_zero

/-- Sharpness witness: `witnessTwoThree` is a genuine `(2, 3)`-band matrix whose `(l, m, n) =
(1, 1, 2)` moment fails the naive `l * r ≤ n` normalization condition (`1 * 2 ≤ 2`, `1 + 2 ≠ 2`,
yet `moment _ 1 1 2 = 1 ≠ 0`). -/
theorem not_strong_normalized_moments_witnessTwoThree :
    ¬ (∀ l m n, m < 2 → n < 3 → l * 2 ≤ n →
        moment (toColFinite witnessTwoThree isBandMatrix_witnessTwoThree.isBanded) l m n =
          if m + l * 2 = n then (1 : ℂ) else 0) := by
  intro h
  have h112 := h 1 1 2 (by norm_num) (by norm_num) (by norm_num)
  simp [moment_apply, toColFinite_apply, witnessTwoThree] at h112

/-- Negative witness: the zero matrix never satisfies `IsBandMatrix r q`. -/
theorem not_isBandMatrix_zero {R : Type*} [Semiring R] [Nontrivial R] (r q : ℕ) :
    ¬ IsBandMatrix r q (0 : Matrix ℕ ℕ R) := fun h ↦ by
  have h0 := h.apply_superdiag 0
  simp only [Matrix.zero_apply] at h0
  exact zero_ne_one h0

/-- Negative witness: the identity matrix never satisfies `IsBandMatrix r q`. -/
theorem not_isBandMatrix_one {R : Type*} [Semiring R] [Nontrivial R] (r q : ℕ) :
    ¬ IsBandMatrix r q (1 : Matrix ℕ ℕ R) := fun h ↦ by
  have hr : 0 < r := h.r_pos
  have h0 := h.apply_superdiag 0
  rw [Matrix.one_apply_ne (by omega : (0 : ℕ) ≠ 0 + r)] at h0
  exact zero_ne_one h0

end Witnesses

end BandOperator

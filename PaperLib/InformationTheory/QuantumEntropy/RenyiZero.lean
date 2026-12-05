module

public import PaperLib.InformationTheory.QuantumEntropy.Bipartite
public import PaperLib.InformationTheory.QuantumEntropy.Multipartite
public import Mathlib.LinearAlgebra.Matrix.Rank

import PaperLib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Order.Prod.Lex.Basic
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Quantum Rényi 0-Entropy, Subset Marginals, Subadditivity, and Quantum Loomis–Whitney

For finite-dimensional matrix algebras over commutative semirings and `[RCLike 𝕜]` (`ℝ` or `ℂ`),
this module develops the quantum Rényi 0-entropy (Hartley / max-entropy) in nats and bits,
arbitrary subset marginals (`Matrix.subMarginal`) of multipartite quantum states with nesting
transitivity, support-projection rank subadditivity, bipartite pure-state marginal rank symmetry,
and the tripartite quantum Loomis–Whitney inequality.

## Main declarations

- Quantum 0-entropy: `Matrix.zeroEntropy`, `Matrix.zeroEntropyTwo`,
  `Matrix.IsDensityMatrix.rank_pos`, `Matrix.IsDensityMatrix.zeroEntropy_nonneg`,
  `Matrix.IsDensityMatrix.zeroEntropyTwo_nonneg`, `Matrix.zeroEntropy_le_log_card`,
  `Matrix.zeroEntropyTwo_le_log_card`, `Matrix.zeroEntropy_kronecker`,
  `Matrix.zeroEntropyTwo_kronecker`, `Matrix.zeroEntropy_submatrix_equiv`,
  `Matrix.zeroEntropyTwo_submatrix_equiv`.
- Multipartite subset marginals: `Matrix.piSplitSubset`, `Matrix.subMarginal`,
  `Matrix.trace_subMarginal`, `Matrix.IsHermitian.subMarginal`, `Matrix.PosSemidef.subMarginal`,
  `Matrix.IsDensityMatrix.subMarginal`, `Matrix.subMarginal_univ`, `Matrix.subMarginal_empty_apply`,
  `Matrix.subMarginal_singleton`, `Matrix.subMarginal_piKronecker_of_trace_one`,
  `Matrix.subMarginal_subMarginal`, `Matrix.rank_subMarginal_subMarginal`.
- Bipartite rank subadditivity and pure-state symmetry: `Matrix.PosSemidef.rank_eq_card_supportIdx`,
  `Matrix.PosSemidef.rank_partialTraceRight_mul_rank_partialTraceLeft`,
  `Matrix.IsDensityMatrix.zeroEntropy_le_add_partialTrace`,
  `Matrix.IsDensityMatrix.zeroEntropyTwo_le_add_partialTrace`,
  `Matrix.partialTraceRight_rank_eq_partialTraceLeft_rank_pureVecDensity`.
- Tripartite Quantum Loomis–Whitney and union subadditivity: `Matrix.partialTraceTriAB`,
  `Matrix.partialTraceTriAC`, `Matrix.PosSemidef.sq_rank_le_prod_pair_marginals`,
  `Matrix.PosSemidef.rank_subMarginal_union_le`, `Matrix.rank_subMarginal_union_le`,
  `Matrix.IsDensityMatrix.zeroEntropyTwo_subMarginal_union_le`,
  `Matrix.PosSemidef.sq_rank_le_prod_subMarginal_fin3`,
  `Matrix.IsDensityMatrix.two_mul_zeroEntropyTwo_le_sum_subMarginal_fin3`,
  `Matrix.exists_tripartite_loomisWhitney_equality_witness`.
-/

public section

noncomputable section

open scoped ComplexOrder Kronecker Matrix

namespace Matrix

/-! ### Section 1: Quantum Rényi 0-Entropy -/

section ZeroEntropyBasic
variable {R m : Type*} [CommSemiring R] [Fintype m]

/-- The *quantum Rényi 0-entropy* (Hartley / max-entropy) `S₀(ρ) = log(rank ρ)` (in nats). -/
def zeroEntropy (ρ : Matrix m m R) : ℝ := Real.log (ρ.rank : ℝ)

/-- Definitional expansion of `Matrix.zeroEntropy`. -/
theorem zeroEntropy_def (ρ : Matrix m m R) : ρ.zeroEntropy = Real.log (ρ.rank : ℝ) := by rfl

/-- The base-2 *quantum Rényi 0-entropy* `S₀,₂(ρ) = log(rank ρ) / log 2` (in bits). -/
def zeroEntropyTwo (ρ : Matrix m m R) : ℝ := Real.log (ρ.rank : ℝ) / Real.log 2

/-- Definitional expansion of `Matrix.zeroEntropyTwo`. -/
theorem zeroEntropyTwo_def (ρ : Matrix m m R) :
    ρ.zeroEntropyTwo = Real.log (ρ.rank : ℝ) / Real.log 2 := by rfl

/-- Base-2 quantum Rényi 0-entropy equals natural-logarithm 0-entropy divided by `log 2`. -/
theorem zeroEntropyTwo_eq_div_log_two (ρ : Matrix m m R) :
    ρ.zeroEntropyTwo = ρ.zeroEntropy / Real.log 2 := by rfl

/-- The zero matrix has quantum Rényi 0-entropy `0`. -/
@[simp] theorem zeroEntropy_zero [Nontrivial R] : (0 : Matrix m m R).zeroEntropy = 0 := by
  have h0 : (0 : Matrix m m R).rank = 0 := by
    rw [Matrix.rank, mulVecLin_zero, LinearMap.range_zero, finrank_bot]
  rw [zeroEntropy_def, h0, Nat.cast_zero, Real.log_zero]

/-- The zero matrix has base-2 quantum Rényi 0-entropy `0`. -/
@[simp] theorem zeroEntropyTwo_zero [Nontrivial R] : (0 : Matrix m m R).zeroEntropyTwo = 0 := by
  rw [zeroEntropyTwo_eq_div_log_two, zeroEntropy_zero, zero_div]

/-- Any matrix of positive rank has nonnegative quantum Rényi 0-entropy. -/
theorem zeroEntropy_nonneg_of_rank_pos {ρ : Matrix m m R} (h : 1 ≤ ρ.rank) :
    0 ≤ ρ.zeroEntropy := by
  rw [zeroEntropy_def]; exact Real.log_nonneg (by exact_mod_cast h)

/-- Any matrix of positive rank has nonnegative base-2 quantum Rényi 0-entropy. -/
theorem zeroEntropyTwo_nonneg_of_rank_pos {ρ : Matrix m m R} (h : 1 ≤ ρ.rank) :
    0 ≤ ρ.zeroEntropyTwo :=
  div_nonneg (zeroEntropy_nonneg_of_rank_pos h) (Real.log_pos one_lt_two).le

/-- Every density matrix over an `RCLike` field has rank at least `1`. -/
theorem IsDensityMatrix.rank_pos {𝕜 : Type*} [RCLike 𝕜] {ρ : Matrix m m 𝕜}
    (hρ : ρ.IsDensityMatrix) : 1 ≤ ρ.rank := by
  by_contra h
  have h0 : ρ.rank = 0 := by omega
  have hne : ρ ≠ 0 := fun hzero ↦
    (zero_ne_one (α := 𝕜)) (by simpa [hzero] using hρ.trace)
  have hrange : LinearMap.range ρ.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp h0
  apply hne; ext i j; classical
  have hj : ρ.mulVecLin (Pi.single j 1) = 0 := by
    have hmem : ρ.mulVecLin (Pi.single j 1) ∈ (⊥ : Submodule 𝕜 (m → 𝕜)) :=
      hrange ▸ LinearMap.mem_range_self ρ.mulVecLin (Pi.single j 1)
    simpa using hmem
  simpa [mulVecLin_apply, mulVec_single] using congr_fun hj i

/-- Every density matrix has nonnegative quantum Rényi 0-entropy. -/
theorem IsDensityMatrix.zeroEntropy_nonneg {𝕜 : Type*} [RCLike 𝕜] {ρ : Matrix m m 𝕜}
    (hρ : ρ.IsDensityMatrix) : 0 ≤ ρ.zeroEntropy :=
  zeroEntropy_nonneg_of_rank_pos hρ.rank_pos

/-- Every density matrix has nonnegative base-2 quantum Rényi 0-entropy. -/
theorem IsDensityMatrix.zeroEntropyTwo_nonneg {𝕜 : Type*} [RCLike 𝕜] {ρ : Matrix m m 𝕜}
    (hρ : ρ.IsDensityMatrix) : 0 ≤ ρ.zeroEntropyTwo :=
  zeroEntropyTwo_nonneg_of_rank_pos hρ.rank_pos

/-- Quantum Rényi 0-entropy is bounded above by `log (card m)`. -/
theorem zeroEntropy_le_log_card [StrongRankCondition R] (ρ : Matrix m m R) :
    ρ.zeroEntropy ≤ Real.log (Fintype.card m) := by
  rw [zeroEntropy_def]
  rcases Nat.eq_zero_or_pos ρ.rank with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero]; exact Real.log_natCast_nonneg _
  · exact Real.log_le_log (Nat.cast_pos.mpr hpos) (Nat.cast_le.mpr (Matrix.rank_le_card_width ρ))

/-- Base-2 quantum Rényi 0-entropy is bounded above by `log (card m) / log 2`. -/
theorem zeroEntropyTwo_le_log_card [StrongRankCondition R] (ρ : Matrix m m R) :
    ρ.zeroEntropyTwo ≤ Real.log (Fintype.card m) / Real.log 2 :=
  div_le_div_of_nonneg_right (zeroEntropy_le_log_card ρ) (Real.log_pos one_lt_two).le

/-- Quantum Rényi 0-entropy is additive under Kronecker products of nonzero-rank matrices. -/
theorem zeroEntropy_kronecker {K n : Type*} [Field K] [Fintype n] {A : Matrix m m K}
    {B : Matrix n n K} (hA : 1 ≤ A.rank) (hB : 1 ≤ B.rank) :
    (A ⊗ₖ B).zeroEntropy = A.zeroEntropy + B.zeroEntropy := by
  rw [zeroEntropy_def, zeroEntropy_def, zeroEntropy_def, Matrix.rank_kronecker, Nat.cast_mul,
    Real.log_mul (by positivity) (by positivity)]

/-- Base-2 quantum Rényi 0-entropy is additive under Kronecker products of nonzero-rank matrices. -/
theorem zeroEntropyTwo_kronecker {K n : Type*} [Field K] [Fintype n] {A : Matrix m m K}
    {B : Matrix n n K} (hA : 1 ≤ A.rank) (hB : 1 ≤ B.rank) :
    (A ⊗ₖ B).zeroEntropyTwo = A.zeroEntropyTwo + B.zeroEntropyTwo := by
  rw [zeroEntropyTwo_eq_div_log_two, zeroEntropyTwo_eq_div_log_two, zeroEntropyTwo_eq_div_log_two,
    zeroEntropy_kronecker hA hB, add_div]

/-- Reindexing rows and columns along an equivalence preserves quantum Rényi 0-entropy. -/
@[simp, grind =] theorem zeroEntropy_submatrix_equiv {n : Type*} [Fintype n] (e : n ≃ m)
    (ρ : Matrix m m R) : (ρ.submatrix e e).zeroEntropy = ρ.zeroEntropy := by
  rw [zeroEntropy_def, zeroEntropy_def, Matrix.rank_submatrix]

/-- Reindexing rows and columns along an equivalence preserves base-2 quantum Rényi 0-entropy. -/
@[simp, grind =] theorem zeroEntropyTwo_submatrix_equiv {n : Type*} [Fintype n] (e : n ≃ m)
    (ρ : Matrix m m R) : (ρ.submatrix e e).zeroEntropyTwo = ρ.zeroEntropyTwo := by
  rw [zeroEntropyTwo_def, zeroEntropyTwo_def, Matrix.rank_submatrix]
end ZeroEntropyBasic

/-! ### Section 2: Multipartite Subset Marginals -/

section SubMarginal
variable {ι : Type*} {α : ι → Type*}

/-- Canonical bijection splitting `∀ j, α j` into sites outside `S` on the left and `S` on the
right. -/
def piSplitSubset [DecidableEq ι] (S : Finset ι) (α : ι → Type*) :
    (∀ j, α j) ≃ (∀ j : {j : ι // j ∉ S}, α j) × (∀ j : S, α j.1) :=
  (Equiv.piEquivPiSubtypeProd (· ∈ S) α).trans (Equiv.prodComm _ _)

/-- Definitional expansion of `Matrix.piSplitSubset`. -/
theorem piSplitSubset_def [DecidableEq ι] (S : Finset ι) (α : ι → Type*) :
    piSplitSubset S α = (Equiv.piEquivPiSubtypeProd (· ∈ S) α).trans (Equiv.prodComm _ _) := by
  rfl

/-- First projection of `Matrix.piSplitSubset` restricts to sites outside `S`. -/
@[simp, grind =] theorem piSplitSubset_apply_fst [DecidableEq ι] (S : Finset ι) (σ : ∀ j, α j) :
    (piSplitSubset S α σ).1 = fun j : {j : ι // j ∉ S} ↦ σ j.1 := by rfl

/-- Second projection of `Matrix.piSplitSubset` restricts to sites in `S`. -/
@[simp, grind =] theorem piSplitSubset_apply_snd [DecidableEq ι] (S : Finset ι) (σ : ∀ j, α j) :
    (piSplitSubset S α σ).2 = fun j : S ↦ σ j.1 := by rfl

/-- Evaluating `(piSplitSubset S α).symm (τ, a)` at `j ∈ S` recovers `a ⟨j, hj⟩`. -/
@[simp, grind =] theorem piSplitSubset_symm_apply_mem [DecidableEq ι] {S : Finset ι} {j : ι}
    (hj : j ∈ S) (τ : ∀ k : {k : ι // k ∉ S}, α k) (a : ∀ k : S, α k.1) :
    (piSplitSubset S α).symm (τ, a) j = a ⟨j, hj⟩ := by
  simp [piSplitSubset_def, Equiv.piEquivPiSubtypeProd, hj]

/-- Evaluating `(piSplitSubset S α).symm (τ, a)` at `j ∉ S` recovers `τ ⟨j, hj⟩`. -/
@[simp, grind =] theorem piSplitSubset_symm_apply_not_mem [DecidableEq ι] {S : Finset ι} {j : ι}
    (hj : j ∉ S) (τ : ∀ k : {k : ι // k ∉ S}, α k) (a : ∀ k : S, α k.1) :
    (piSplitSubset S α).symm (τ, a) j = τ ⟨j, hj⟩ := by
  simp [piSplitSubset_def, Equiv.piEquivPiSubtypeProd, hj]

variable [Fintype ι] [DecidableEq ι] [∀ j, Fintype (α j)]

/-- The *subset marginal* (partial trace over sites outside `S`) of a multipartite matrix `Γ`. -/
def subMarginal {R : Type*} [AddCommMonoid R] (S : Finset ι)
    (Γ : Matrix (∀ j, α j) (∀ j, α j) R) : Matrix (∀ j : S, α j.1) (∀ j : S, α j.1) R :=
  partialTraceLeft (Γ.submatrix (piSplitSubset S α).symm (piSplitSubset S α).symm)

/-- Definitional expansion of `Matrix.subMarginal`. -/
theorem subMarginal_def {R : Type*} [AddCommMonoid R] (S : Finset ι)
    (Γ : Matrix (∀ j, α j) (∀ j, α j) R) :
    subMarginal S Γ =
      partialTraceLeft (Γ.submatrix (piSplitSubset S α).symm (piSplitSubset S α).symm) := by rfl

/-- Entrywise expansion of `Matrix.subMarginal`. -/
@[simp, grind =] theorem subMarginal_apply {R : Type*} [AddCommMonoid R] (S : Finset ι)
    (Γ : Matrix (∀ j, α j) (∀ j, α j) R) (a b : ∀ j : S, α j.1) :
    subMarginal S Γ a b =
      ∑ τ : ∀ j : {j : ι // j ∉ S}, α j,
        Γ ((piSplitSubset S α).symm (τ, a)) ((piSplitSubset S α).symm (τ, b)) := by
  simp [subMarginal_def, partialTraceLeft_apply]

/-- The subset marginal of the zero matrix is zero. -/
@[simp] theorem subMarginal_zero {R : Type*} [AddCommMonoid R] (S : Finset ι) :
    subMarginal S (0 : Matrix (∀ j, α j) (∀ j, α j) R) = 0 := by ext a b; simp

/-- Subset marginalization is additive. -/
@[simp] theorem subMarginal_add {R : Type*} [AddCommMonoid R] (S : Finset ι)
    (Γ₁ Γ₂ : Matrix (∀ j, α j) (∀ j, α j) R) :
    subMarginal S (Γ₁ + Γ₂) = subMarginal S Γ₁ + subMarginal S Γ₂ := by
  ext a b; simp [Finset.sum_add_distrib]

/-- Subset marginalization preserves subtraction. -/
@[simp] theorem subMarginal_sub {R : Type*} [AddCommGroup R] (S : Finset ι)
    (Γ₁ Γ₂ : Matrix (∀ j, α j) (∀ j, α j) R) :
    subMarginal S (Γ₁ - Γ₂) = subMarginal S Γ₁ - subMarginal S Γ₂ := by
  ext a b; simp [Finset.sum_sub_distrib]

/-- Subset marginalization commutes with scalar multiplication. -/
@[simp] theorem subMarginal_smul {S' R : Type*} [AddCommMonoid R] [DistribSMul S' R] (S : Finset ι)
    (c : S') (Γ : Matrix (∀ j, α j) (∀ j, α j) R) :
    subMarginal S (c • Γ) = c • subMarginal S Γ := by ext a b; simp [Finset.smul_sum]

/-- Subset marginalization commutes with conjugate transposition. -/
@[simp] theorem subMarginal_conjTranspose {R : Type*} [AddCommMonoid R] [StarAddMonoid R]
    (S : Finset ι) (Γ : Matrix (∀ j, α j) (∀ j, α j) R) :
    subMarginal S Γᴴ = (subMarginal S Γ)ᴴ := by ext a b; simp [star_sum]

/-- Taking a subset marginal preserves the matrix trace. -/
@[simp] theorem trace_subMarginal {R : Type*} [AddCommMonoid R] (S : Finset ι)
    (Γ : Matrix (∀ j, α j) (∀ j, α j) R) : (subMarginal S Γ).trace = Γ.trace := by
  rw [subMarginal_def, trace_partialTraceLeft]
  simp only [trace, diag_apply, submatrix_apply]
  exact Equiv.sum_comp (piSplitSubset S α).symm fun σ ↦ Γ σ σ

/-- The subset marginal of a Hermitian matrix is Hermitian. -/
theorem IsHermitian.subMarginal {R : Type*} [AddCommMonoid R] [StarAddMonoid R] {S : Finset ι}
    {Γ : Matrix (∀ j, α j) (∀ j, α j) R} (hΓ : Γ.IsHermitian) :
    (Matrix.subMarginal S Γ).IsHermitian := by
  rw [IsHermitian, ← subMarginal_conjTranspose, hΓ.eq]

/-- The subset marginal of a positive semidefinite matrix is positive semidefinite. -/
theorem PosSemidef.subMarginal {R : Type*} [Ring R] [PartialOrder R] [StarRing R] [AddLeftMono R]
    {S : Finset ι} {Γ : Matrix (∀ j, α j) (∀ j, α j) R} (hΓ : Γ.PosSemidef) :
    (Matrix.subMarginal S Γ).PosSemidef := by
  rw [subMarginal_def]; exact (hΓ.submatrix (piSplitSubset S α).symm).partialTraceLeft

/-- The subset marginal of a density matrix is a density matrix. -/
theorem IsDensityMatrix.subMarginal {𝕜 : Type*} [RCLike 𝕜] {S : Finset ι}
    {Γ : Matrix (∀ j, α j) (∀ j, α j) 𝕜} (hΓ : Γ.IsDensityMatrix) :
    (Matrix.subMarginal S Γ).IsDensityMatrix :=
  isDensityMatrix_iff.mpr ⟨hΓ.posSemidef.subMarginal, (trace_subMarginal S Γ).trans hΓ.trace⟩

/-- The marginal on `Finset.univ` equals `Γ` reindexed along
`(∀ j : Finset.univ, α j.1) ≃ ∀ j, α j`. -/
theorem subMarginal_univ {R : Type*} [AddCommMonoid R] (Γ : Matrix (∀ j, α j) (∀ j, α j) R) :
    subMarginal (Finset.univ : Finset ι) Γ =
      Γ.submatrix (fun a j ↦ a ⟨j, Finset.mem_univ j⟩) (fun a j ↦ a ⟨j, Finset.mem_univ j⟩) := by
  let _ : Unique (∀ j : {j : ι // j ∉ (Finset.univ : Finset ι)}, α j) :=
    ⟨⟨fun j ↦ (j.2 (Finset.mem_univ j.1)).elim⟩,
     fun f ↦ funext fun j ↦ (j.2 (Finset.mem_univ j.1)).elim⟩
  ext a b; rw [subMarginal_apply, Fintype.sum_unique, submatrix_apply]
  congr 1 <;> ext j <;> exact piSplitSubset_symm_apply_mem (Finset.mem_univ j) _ _

/-- The marginal on `Finset.univ` has the same rank as `Γ`. -/
@[simp] theorem rank_subMarginal_univ {R : Type*} [CommSemiring R]
    (Γ : Matrix (∀ j, α j) (∀ j, α j) R) :
    (subMarginal (Finset.univ : Finset ι) Γ).rank = Γ.rank := by
  let e : (∀ j : (Finset.univ : Finset ι), α j.1) ≃ (∀ j, α j) :=
    ⟨fun a j ↦ a ⟨j, Finset.mem_univ j⟩, fun σ j ↦ σ j.1, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [subMarginal_univ]; exact Matrix.rank_submatrix Γ e e

/-- Every entry of the empty-subset marginal equals `Γ.trace`. -/
theorem subMarginal_empty_apply {R : Type*} [AddCommMonoid R]
    (Γ : Matrix (∀ j, α j) (∀ j, α j) R) (a b : ∀ j : (∅ : Finset ι), α j.1) :
    subMarginal (∅ : Finset ι) Γ a b = Γ.trace := by
  have hab : a = b := funext fun j ↦ (Finset.notMem_empty j.1 j.2).elim
  subst hab; rw [subMarginal_apply]
  let e : (∀ j : {j : ι // j ∉ (∅ : Finset ι)}, α j) ≃ (∀ j, α j) :=
    ⟨fun τ ↦ (piSplitSubset (∅ : Finset ι) α).symm (τ, a), fun σ j ↦ σ j.1,
     fun τ ↦ funext fun j ↦ piSplitSubset_symm_apply_not_mem j.2 τ a,
     fun σ ↦ funext fun j ↦
       piSplitSubset_symm_apply_not_mem (Finset.notMem_empty j) (fun k ↦ σ k.1) a⟩
  change ∑ τ, Γ (e τ) (e τ) = Γ.trace
  simpa [trace, diag_apply] using Equiv.sum_comp e fun σ ↦ Γ σ σ

/-- The singleton-subset marginal coincides with `marginal i Γ` up to singleton reindexing. -/
theorem subMarginal_singleton {R : Type*} [AddCommMonoid R] (i : ι)
    (Γ : Matrix (∀ j, α j) (∀ j, α j) R) :
    subMarginal ({i} : Finset ι) Γ =
      (marginal i Γ).submatrix
        (fun a : ∀ j : ({i} : Finset ι), α j.1 ↦ a ⟨i, Finset.mem_singleton_self i⟩)
        (fun a : ∀ j : ({i} : Finset ι), α j.1 ↦ a ⟨i, Finset.mem_singleton_self i⟩) := by
  ext a b; rw [subMarginal_apply, submatrix_apply, marginal_apply]
  let e : (∀ j : {j : ι // j ∉ ({i} : Finset ι)}, α j) ≃ (∀ j : {j : ι // j ≠ i}, α j) :=
    ⟨fun τ j ↦ τ ⟨j.1, by simpa using j.2⟩, fun τ j ↦ τ ⟨j.1, by simpa using j.2⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩
  refine Fintype.sum_equiv e _ _ fun τ ↦ ?_
  have harg (c : ∀ j : ({i} : Finset ι), α j.1) :
      (piSplitSubset ({i} : Finset ι) α).symm (τ, c) =
        (piSplitRight i α).symm (e τ, c ⟨i, Finset.mem_singleton_self i⟩) := by
    ext j; by_cases hij : j = i
    · subst hij
      rw [piSplitSubset_symm_apply_mem (Finset.mem_singleton_self j), piSplitRight_symm_apply_self]
    · rw [piSplitSubset_symm_apply_not_mem (by simpa using hij), piSplitRight_symm_apply_ne hij]
      rfl
  rw [harg a, harg b]

/-- The singleton-subset marginal has the same rank as `marginal i Γ`. -/
@[simp] theorem rank_subMarginal_singleton {R : Type*} [CommSemiring R] (i : ι)
    (Γ : Matrix (∀ j, α j) (∀ j, α j) R) :
    (subMarginal ({i} : Finset ι) Γ).rank = (marginal i Γ).rank := by
  let e : (∀ j : ({i} : Finset ι), α j.1) ≃ α i :=
    ⟨fun a ↦ a ⟨i, Finset.mem_singleton_self i⟩,
     fun x j ↦ cast (congrArg α (Finset.mem_singleton.mp j.2).symm) x,
     fun a ↦ funext fun ⟨j, hj⟩ ↦ by
       have hji : j = i := Finset.mem_singleton.mp hj; subst hji; rfl,
     fun _ ↦ rfl⟩
  rw [subMarginal_singleton]; exact Matrix.rank_submatrix (marginal i Γ) e e

/-- The subset marginal of a multi-factor Kronecker product scales the restricted product by the
product of traces on the complement. -/
theorem subMarginal_piKronecker {R : Type*} [CommSemiring R] (S : Finset ι)
    (M : ∀ j, Matrix (α j) (α j) R) :
    subMarginal S (piKronecker M) =
      (∏ j : {j : ι // j ∉ S}, (M j.1).trace) • piKronecker (fun j : S ↦ M j.1) := by
  ext a b; rw [subMarginal_apply, Matrix.smul_apply, piKronecker_apply, smul_eq_mul]
  have hterm (τ : ∀ j : {j : ι // j ∉ S}, α j) :
      piKronecker M ((piSplitSubset S α).symm (τ, a)) ((piSplitSubset S α).symm (τ, b)) =
        (∏ j : {j : ι // j ∉ S}, M j.1 (τ j) (τ j)) * ∏ j : S, M j.1 (a j) (b j) := by
    rw [piKronecker_apply,
      ← Fintype.prod_subtype_mul_prod_subtype (fun j : ι ↦ j ∈ S)
        (fun j ↦ M j ((piSplitSubset S α).symm (τ, a) j) ((piSplitSubset S α).symm (τ, b) j)),
      mul_comm]
    congr 1
    · refine Fintype.prod_congr _ _ fun j ↦ ?_
      rw [piSplitSubset_symm_apply_not_mem j.2, piSplitSubset_symm_apply_not_mem j.2]
    · have huniv :
          (@Finset.univ {j : ι // j ∈ S} (Subtype.fintype (fun j : ι ↦ j ∈ S))) =
            (@Finset.univ ↥S (Finset.Subtype.fintype S)) :=
        congrArg (@Finset.univ ↥S) (Subsingleton.elim _ _)
      change (∏ j ∈ (@Finset.univ {j : ι // j ∈ S} (Subtype.fintype (fun j : ι ↦ j ∈ S))), _) =
        ∏ j ∈ (@Finset.univ ↥S (Finset.Subtype.fintype S)), _
      rw [huniv]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [piSplitSubset_symm_apply_mem j.2, piSplitSubset_symm_apply_mem j.2]
  simp_rw [hterm, ← Finset.sum_mul]; congr 1
  simp only [trace, diag_apply]
  exact (Fintype.prod_sum fun (j : {j : ι // j ∉ S}) (x : α j.1) ↦ M j.1 x x).symm

/-- If every factor outside `S` has trace `1`, `subMarginal S (piKronecker M)` restricts `M` to `S`.
-/
theorem subMarginal_piKronecker_of_trace_one {R : Type*} [CommSemiring R] {S : Finset ι}
    (M : ∀ j, Matrix (α j) (α j) R) (htr : ∀ j, j ∉ S → (M j).trace = 1) :
    subMarginal S (piKronecker M) = piKronecker (fun j : S ↦ M j.1) := by
  rw [subMarginal_piKronecker, Finset.prod_eq_one fun j _ ↦ htr j.1 j.2, one_smul]

/-- **Transitivity (nesting) of subset marginals**: if `T ⊆ S`, marginalizing `subMarginal S Γ`
to `T.subtype (· ∈ S)` yields `subMarginal T Γ` up to coordinate restriction. -/
theorem subMarginal_subMarginal {R : Type*} [AddCommMonoid R] {S T : Finset ι} (hTS : T ⊆ S)
    (Γ : Matrix (∀ j, α j) (∀ j, α j) R) :
    subMarginal (T.subtype (· ∈ S)) (subMarginal S Γ) =
      (subMarginal T Γ).submatrix
        (fun (a : ∀ j : T.subtype (· ∈ S), α j.1.1) (j : T) ↦
          a ⟨⟨j.1, hTS j.2⟩, Finset.mem_subtype.mpr j.2⟩)
        (fun (a : ∀ j : T.subtype (· ∈ S), α j.1.1) (j : T) ↦
          a ⟨⟨j.1, hTS j.2⟩, Finset.mem_subtype.mpr j.2⟩) := by
  ext a b; rw [subMarginal_apply, submatrix_apply, subMarginal_apply]
  simp_rw [subMarginal_apply]; rw [← Fintype.sum_prod_type']
  let e :
      ((∀ j : {j : S // j ∉ T.subtype (· ∈ S)}, α j.1.1) × (∀ j : {j : ι // j ∉ S}, α j)) ≃
        (∀ j : {j : ι // j ∉ T}, α j) :=
    { toFun := fun p j ↦
        if hS : j.1 ∈ S then p.1 ⟨⟨j.1, hS⟩, by simpa [Finset.mem_subtype] using j.2⟩
        else p.2 ⟨j.1, hS⟩
      invFun := fun τ ↦
        (fun j ↦ τ ⟨j.1.1, by simpa [Finset.mem_subtype] using j.2⟩,
         fun j ↦ τ ⟨j.1, fun hT ↦ j.2 (hTS hT)⟩)
      left_inv := fun ⟨_, _⟩ ↦
        Prod.ext (funext fun j ↦ by simp [j.1.2]) (funext fun j ↦ by simp [j.2])
      right_inv := fun _ ↦ funext fun j ↦ by by_cases hS : j.1 ∈ S <;> simp [hS] }
  refine Fintype.sum_equiv e _ _ fun p ↦ ?_
  have harg (c : ∀ j : T.subtype (· ∈ S), α j.1.1) :
      (piSplitSubset S α).symm (p.2, (piSplitSubset (T.subtype (· ∈ S)) _).symm (p.1, c)) =
        (piSplitSubset T α).symm
          (e p, fun j : T ↦ c ⟨⟨j.1, hTS j.2⟩, Finset.mem_subtype.mpr j.2⟩) := by
    ext j; by_cases hS : j ∈ S
    · rw [piSplitSubset_symm_apply_mem hS]
      by_cases hT : j ∈ T
      · rw [piSplitSubset_symm_apply_mem (Finset.mem_subtype.mpr hT),
          piSplitSubset_symm_apply_mem hT]
      · rw [piSplitSubset_symm_apply_not_mem (by simpa [Finset.mem_subtype] using hT),
          piSplitSubset_symm_apply_not_mem hT]; simp [e, hS]
    · have hT : j ∉ T := fun h ↦ hS (hTS h)
      rw [piSplitSubset_symm_apply_not_mem hS, piSplitSubset_symm_apply_not_mem hT]; simp [e, hS]
  rw [harg a, harg b]

/-- Nested subset marginals preserve rank. -/
@[simp] theorem rank_subMarginal_subMarginal {R : Type*} [CommSemiring R] {S T : Finset ι}
    (hTS : T ⊆ S) (Γ : Matrix (∀ j, α j) (∀ j, α j) R) :
    (subMarginal (T.subtype (· ∈ S)) (subMarginal S Γ)).rank = (subMarginal T Γ).rank := by
  let e : (∀ j : T.subtype (· ∈ S), α j.1.1) ≃ (∀ j : T, α j.1) :=
    ⟨fun a j ↦ a ⟨⟨j.1, hTS j.2⟩, Finset.mem_subtype.mpr j.2⟩,
     fun b j ↦ b ⟨j.1.1, Finset.mem_subtype.mp j.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [subMarginal_subMarginal hTS Γ]; exact Matrix.rank_submatrix (subMarginal T Γ) e e
end SubMarginal

/-! ### Section 3: Support Projection, Rank Subadditivity, and Pure-State Rank Symmetry -/

section SupportAndBipartite
variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]

private lemma mul_eq_zero_of_posSemidef_conj_eq_zero {p : Type*} [Fintype p]
    {A Q : Matrix p p 𝕜} (hA : A.PosSemidef) (hQ : Q.IsHermitian) (hQAQ : Q * A * Q = 0) :
    A * Q = 0 := by
  classical
  have hker (v : p → 𝕜) : A *ᵥ (Q *ᵥ v) = 0 := by
    have hstarQ : star (Q *ᵥ v) = star v ᵥ* Q := by
      ext i; simp only [Pi.star_apply, mulVec, vecMul, dotProduct, star_sum, star_mul']
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_comm, ← conjTranspose_apply, hQ.eq]
    have hquad : star (Q *ᵥ v) ⬝ᵥ A *ᵥ (Q *ᵥ v) = 0 := by
      calc
        star (Q *ᵥ v) ⬝ᵥ A *ᵥ (Q *ᵥ v) = (star v ᵥ* Q) ⬝ᵥ (A *ᵥ (Q *ᵥ v)) := by rw [hstarQ]
        _ = star v ⬝ᵥ Q *ᵥ (A *ᵥ (Q *ᵥ v)) := (dotProduct_mulVec _ _ _).symm
        _ = star v ⬝ᵥ (Q * A * Q) *ᵥ v := by rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
        _ = 0 := by rw [hQAQ, zero_mulVec, dotProduct_zero]
    rw [← supportIsometry_conj_supportState hA] at hquad ⊢
    let W := supportIsometry hA
    let D : Matrix (SupportIdx hA) (SupportIdx hA) 𝕜 :=
      diagonal fun k ↦ (hA.isHermitian.eigenvalues k.1 : 𝕜)
    let y : p → 𝕜 := Q *ᵥ v
    let u : SupportIdx hA → 𝕜 := Wᴴ *ᵥ y
    have hstarW : star u = star y ᵥ* W := by
      ext k; simp [u, mulVec, vecMul, dotProduct, star_sum, mul_comm]
    have hsum :
        (∑ k : SupportIdx hA, (hA.isHermitian.eigenvalues k.1 : 𝕜) * (star (u k) * u k)) = 0 := by
      rw [supportState_eq_diagonal] at hquad
      have h2 : star u ⬝ᵥ D *ᵥ u = 0 := by
        calc
          star u ⬝ᵥ D *ᵥ u = (star y ᵥ* W) ⬝ᵥ (D *ᵥ (Wᴴ *ᵥ y)) := by rw [hstarW]
          _ = star y ⬝ᵥ W *ᵥ (D *ᵥ (Wᴴ *ᵥ y)) := (dotProduct_mulVec _ _ _).symm
          _ = star y ⬝ᵥ (W * D * Wᴴ) *ᵥ y := by rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
          _ = 0 := hquad
      rw [← h2]; simp only [D, dotProduct, mulVec_diagonal, Pi.star_apply]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hre : (∑ k : SupportIdx hA, hA.isHermitian.eigenvalues k.1 * ‖u k‖ ^ 2) = 0 := by
      have := congrArg RCLike.re hsum; simp only [map_sum, map_zero] at this
      refine Eq.trans (Finset.sum_congr rfl fun k _ ↦ ?_) this
      rw [RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, ← RCLike.ofReal_mul,
        RCLike.ofReal_re]
    have hu0 : u = 0 := by
      ext k
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        mul_nonneg (le_of_lt j.2) (sq_nonneg ‖u j‖)).mp hre k (Finset.mem_univ k)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm).resolve_left (ne_of_gt k.2)))
    calc
      (W * supportState hA * Wᴴ) *ᵥ y = W *ᵥ (supportState hA *ᵥ u) := by
        simp [u, Matrix.mul_assoc, mulVec_mulVec]
      _ = 0 := by simp [hu0]
  ext i j
  have h := congr_fun (hker (Pi.single j 1)) i
  rwa [mulVec_mulVec, mulVec_single_one] at h

/-- The rank of a positive semidefinite matrix equals the cardinality of `SupportIdx hγ`. -/
theorem PosSemidef.rank_eq_card_supportIdx [DecidableEq m] {γ : Matrix m m 𝕜}
    (hγ : γ.PosSemidef) : γ.rank = Fintype.card (SupportIdx hγ) := by
  have hinj : Function.Injective (supportState hγ).mulVec := fun u v huv ↦ by
    ext k; have hk := congr_fun huv k
    rw [supportState_eq_diagonal, mulVec_diagonal, mulVec_diagonal] at hk
    exact mul_left_cancel₀ (RCLike.ofReal_ne_zero.mpr (ne_of_gt k.2)) hk
  have hcard : (supportState hγ).rank = Fintype.card (SupportIdx hγ) :=
    (Matrix.rank_eq_card_iff_mulVec_injective (supportState hγ)).mpr hinj
  apply le_antisymm
  · conv_lhs => rw [← supportIsometry_conj_supportState hγ]
    exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans hcard.le)
  · rw [← hcard, supportState_def]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

private lemma supportProj_rank_le [DecidableEq m] {γ : Matrix m m 𝕜} (hγ : γ.PosSemidef) :
    (supportIsometry hγ * (supportIsometry hγ)ᴴ).rank ≤ γ.rank := by
  rw [hγ.rank_eq_card_supportIdx]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width (supportIsometry hγ))

private lemma supportProj_eq_of_eq [DecidableEq n] {γ₁ γ₂ : Matrix n n 𝕜} (h₁ : γ₁.PosSemidef)
    (h₂ : γ₂.PosSemidef) (heq : γ₁ = γ₂) :
    supportIsometry h₁ * (supportIsometry h₁)ᴴ = supportIsometry h₂ * (supportIsometry h₂)ᴴ := by
  subst heq; rfl

private lemma supportProj_kronecker_one_mul [DecidableEq m] [DecidableEq n]
    {A : Matrix (m × n) (m × n) 𝕜} (hA : A.PosSemidef) :
    ((supportIsometry hA.partialTraceRight * (supportIsometry hA.partialTraceRight)ᴴ) ⊗ₖ
        (1 : Matrix n n 𝕜)) * A = A := by
  set hR := hA.partialTraceRight
  set P₁ : Matrix m m 𝕜 := supportIsometry hR * (supportIsometry hR)ᴴ
  set R₁ : Matrix m m 𝕜 := (1 : Matrix m m 𝕜) - P₁
  set Q₁ : Matrix (m × n) (m × n) 𝕜 := R₁ ⊗ₖ (1 : Matrix n n 𝕜)
  have hP₁H : P₁.IsHermitian := by simp [P₁, IsHermitian, conjTranspose_mul]
  have hP₁idem : P₁ * P₁ = P₁ := by
    simp only [P₁, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (supportIsometry hR)ᴴ, conjTranspose_mul_supportIsometry, Matrix.one_mul]
  have hR₁H : R₁.IsHermitian := by rw [IsHermitian, conjTranspose_sub, conjTranspose_one, hP₁H.eq]
  have hR₁idem : R₁ * R₁ = R₁ := by simp [R₁, sub_mul, mul_sub, hP₁idem]
  have hQ₁H : Q₁.IsHermitian := by
    rw [IsHermitian]; ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    simp only [Q₁, conjTranspose_apply, kroneckerMap_apply, star_mul', Matrix.one_apply]
    have hRij : star (R₁ i₂ i₁) = R₁ i₁ i₂ := by
      rw [← conjTranspose_apply, hR₁H.eq]
    rw [hRij]; split_ifs <;> simp_all
  have hQ₁idem : Q₁ * Q₁ = Q₁ := by rw [← mul_kronecker_mul, hR₁idem, Matrix.one_mul]
  have hQAQ_psd : (Q₁ * A * Q₁).PosSemidef := by
    simpa [hQ₁H.eq] using hA.conjTranspose_mul_mul_same Q₁
  have hQAQ_tr : (Q₁ * A * Q₁).trace = 0 := by
    rw [trace_mul_cycle, hQ₁idem, ← trace_partialTraceRight,
      partialTraceRight_kronecker_one_mul, one_sub_supportIsometry_mul_conjTranspose_mul hR,
      trace_zero]
  have hAQ : A * Q₁ = 0 :=
    mul_eq_zero_of_posSemidef_conj_eq_zero hA hQ₁H
      (hQAQ_psd.re_trace_eq_zero_iff.mp (by simp [hQAQ_tr]))
  have hQA : Q₁ * A = 0 := by
    have := congrArg conjTranspose hAQ
    rwa [conjTranspose_mul, hQ₁H.eq, hA.isHermitian.eq, conjTranspose_zero] at this
  have hQ₁_eq : Q₁ = (1 : Matrix (m × n) (m × n) 𝕜) - P₁ ⊗ₖ (1 : Matrix n n 𝕜) := by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    simp [Q₁, R₁, kroneckerMap_apply, Matrix.one_apply]; split_ifs <;> simp_all
  rw [hQ₁_eq, sub_mul, Matrix.one_mul, sub_eq_zero] at hQA; exact hQA.symm

private lemma one_kronecker_supportProj_mul [DecidableEq m] [DecidableEq n]
    {A : Matrix (m × n) (m × n) 𝕜} (hA : A.PosSemidef) :
    ((1 : Matrix m m 𝕜) ⊗ₖ
        (supportIsometry hA.partialTraceLeft *
          (supportIsometry hA.partialTraceLeft)ᴴ)) * A = A := by
  let B : Matrix (n × m) (n × m) 𝕜 := A.submatrix (Equiv.prodComm n m) (Equiv.prodComm n m)
  have hB : B.PosSemidef := hA.submatrix (Equiv.prodComm n m)
  have hB_tr : B.partialTraceRight = A.partialTraceLeft := by
    ext i j; simp [B, partialTraceRight_apply, partialTraceLeft_apply]
  have hloc := supportProj_kronecker_one_mul hB
  rw [supportProj_eq_of_eq hB.partialTraceRight hA.partialTraceLeft hB_tr] at hloc
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  have h := congr_fun₂ hloc (j₁, i₁) (j₂, i₂)
  simp only [Matrix.mul_apply, kroneckerMap_apply, Matrix.one_apply, B, submatrix_apply,
    Equiv.prodComm_apply, Prod.swap_prod_mk, Fintype.sum_prod_type] at h ⊢
  rw [Finset.sum_comm] at h; simpa [mul_comm, mul_left_comm, mul_assoc] using h

/-- **Rank subadditivity for bipartite positive semidefinite matrices**:
`A.rank ≤ A.partialTraceRight.rank * A.partialTraceLeft.rank`. -/
theorem PosSemidef.rank_partialTraceRight_mul_rank_partialTraceLeft
    {A : Matrix (m × n) (m × n) 𝕜} (hA : A.PosSemidef) :
    A.rank ≤ A.partialTraceRight.rank * A.partialTraceLeft.rank := by
  classical
  let P₁ := supportIsometry hA.partialTraceRight * (supportIsometry hA.partialTraceRight)ᴴ
  let P₂ := supportIsometry hA.partialTraceLeft * (supportIsometry hA.partialTraceLeft)ᴴ
  have hloc : (P₁ ⊗ₖ P₂) * A = A := by
    have hsplit : P₁ ⊗ₖ P₂ = (P₁ ⊗ₖ (1 : Matrix n n 𝕜)) * ((1 : Matrix m m 𝕜) ⊗ₖ P₂) := by
      rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    rw [hsplit, Matrix.mul_assoc, one_kronecker_supportProj_mul hA,
      supportProj_kronecker_one_mul hA]
  calc
    A.rank = ((P₁ ⊗ₖ P₂) * A).rank := by rw [hloc]
    _ ≤ (P₁ ⊗ₖ P₂).rank := Matrix.rank_mul_le_left _ _
    _ = P₁.rank * P₂.rank := Matrix.rank_kronecker P₁ P₂
    _ ≤ A.partialTraceRight.rank * A.partialTraceLeft.rank :=
      Nat.mul_le_mul (supportProj_rank_le hA.partialTraceRight)
        (supportProj_rank_le hA.partialTraceLeft)

/-- **Subadditivity of quantum Rényi 0-entropy** (in nats) for positive-rank PSD bipartite
matrices. -/
theorem PosSemidef.zeroEntropy_le_add_partialTrace {A : Matrix (m × n) (m × n) 𝕜}
    (hA : A.PosSemidef) (hr : 1 ≤ A.rank) :
    A.zeroEntropy ≤ A.partialTraceRight.zeroEntropy + A.partialTraceLeft.zeroEntropy := by
  have hmul := hA.rank_partialTraceRight_mul_rank_partialTraceLeft
  have hprod_pos : 0 < A.partialTraceRight.rank * A.partialTraceLeft.rank :=
    lt_of_lt_of_le (Nat.pos_of_ne_zero (by omega)) hmul
  have hR_pos : 0 < A.partialTraceRight.rank := Nat.pos_of_mul_pos_right hprod_pos
  have hL_pos : 0 < A.partialTraceLeft.rank := Nat.pos_of_mul_pos_left hprod_pos
  rw [zeroEntropy_def, zeroEntropy_def, zeroEntropy_def,
    ← Real.log_mul (by positivity) (by positivity), ← Nat.cast_mul]
  exact Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hmul)

/-- **Subadditivity of quantum Rényi 0-entropy** (in nats) for bipartite density matrices. -/
theorem IsDensityMatrix.zeroEntropy_le_add_partialTrace {ρ : Matrix (m × n) (m × n) 𝕜}
    (hρ : ρ.IsDensityMatrix) :
    ρ.zeroEntropy ≤ ρ.partialTraceRight.zeroEntropy + ρ.partialTraceLeft.zeroEntropy :=
  hρ.posSemidef.zeroEntropy_le_add_partialTrace hρ.rank_pos

/-- **Subadditivity of base-2 quantum Rényi 0-entropy** (in bits) for bipartite density matrices. -/
theorem IsDensityMatrix.zeroEntropyTwo_le_add_partialTrace {ρ : Matrix (m × n) (m × n) 𝕜}
    (hρ : ρ.IsDensityMatrix) :
    ρ.zeroEntropyTwo ≤ ρ.partialTraceRight.zeroEntropyTwo + ρ.partialTraceLeft.zeroEntropyTwo := by
  rw [zeroEntropyTwo_eq_div_log_two, zeroEntropyTwo_eq_div_log_two, zeroEntropyTwo_eq_div_log_two,
    ← add_div]
  exact div_le_div_of_nonneg_right hρ.zeroEntropy_le_add_partialTrace (Real.log_pos one_lt_two).le

/-- **Pure bipartite state marginal rank equality**: both reduced matrices of `pureVecDensity ψ`
have equal rank. -/
theorem partialTraceRight_rank_eq_partialTraceLeft_rank_pureVecDensity (ψ : m × n → 𝕜) :
    (pureVecDensity ψ).partialTraceRight.rank = (pureVecDensity ψ).partialTraceLeft.rank := by
  rw [partialTraceRight_pureVecDensity, partialTraceLeft_pureVecDensity, Matrix.rank_transpose,
    Matrix.rank_conjTranspose_mul_self]
  let M := unflattenBipartite ψ
  calc
    (M * Mᴴ).rank = (Mᴴᴴ * Mᴴ).rank := by rw [conjTranspose_conjTranspose]
    _ = Mᴴ.rank := Matrix.rank_conjTranspose_mul_self Mᴴ
    _ = M.rank := Matrix.rank_conjTranspose_of_field M

/-- Both reduced matrices of a bipartite pure state have equal quantum Rényi 0-entropy (nats). -/
theorem zeroEntropy_partialTraceRight_pureVecDensity (ψ : m × n → 𝕜) :
    (pureVecDensity ψ).partialTraceRight.zeroEntropy =
      (pureVecDensity ψ).partialTraceLeft.zeroEntropy := by
  rw [zeroEntropy_def, zeroEntropy_def,
    partialTraceRight_rank_eq_partialTraceLeft_rank_pureVecDensity]

/-- Both reduced matrices of a bipartite pure state have equal base-2 quantum Rényi 0-entropy. -/
theorem zeroEntropyTwo_partialTraceRight_pureVecDensity (ψ : m × n → 𝕜) :
    (pureVecDensity ψ).partialTraceRight.zeroEntropyTwo =
      (pureVecDensity ψ).partialTraceLeft.zeroEntropyTwo := by
  rw [zeroEntropyTwo_def, zeroEntropyTwo_def,
    partialTraceRight_rank_eq_partialTraceLeft_rank_pureVecDensity]
end SupportAndBipartite

/-! ### Section 4: Pivot-Set Dimension Lemmas and Tripartite Quantum Loomis–Whitney -/

section PivotAndLoomisWhitney

private def pivotFinset {K α : Type*} [Field K] [Fintype α] [LinearOrder α]
    (W : Submodule K (α → K)) : Finset α := by
  classical exact Finset.univ.filter fun x ↦ ∃ v ∈ W, v x ≠ 0 ∧ ∀ y < x, v y = 0

private lemma linearIndependent_of_leading_entries {K α ι : Type*} [Field K] [LinearOrder α]
    [Finite ι] {s : ι → α} (hs : Function.Injective s) {u : ι → (α → K)}
    (hne : ∀ i, u i (s i) ≠ 0) (hzero : ∀ i y, y < s i → u i y = 0) :
    LinearIndependent K u := by
  classical
  have _ : Fintype ι := Fintype.ofFinite ι
  rw [Fintype.linearIndependent_iff]; intro c hc; by_contra hne_c; push Not at hne_c
  let supp : Finset ι := Finset.univ.filter fun i ↦ c i ≠ 0
  have hsupp_ne : supp.Nonempty := by
    obtain ⟨i, hi⟩ := hne_c; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let img := supp.image s
  obtain ⟨i0, hi0_supp, hi0_eq⟩ := Finset.mem_image.mp (Finset.min'_mem img (hsupp_ne.image s))
  have hci0 : c i0 ≠ 0 := (Finset.mem_filter.mp hi0_supp).2
  have heval := congr_fun hc (s i0)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at heval
  have hsingle : (∑ i : ι, c i * u i (s i0)) = c i0 * u i0 (s i0) := by
    refine Finset.sum_eq_single i0 (fun i _ hne_i ↦ ?_) (fun h ↦ (h (Finset.mem_univ i0)).elim)
    by_cases hci : c i = 0
    · simp [hci]
    · have hlt : s i0 < s i :=
        lt_of_le_of_ne (hi0_eq.symm ▸ Finset.min'_le img (s i)
          (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hci⟩, rfl⟩))
          (fun h ↦ hne_i (hs h).symm)
      rw [hzero i (s i0) hlt, mul_zero]
  rw [hsingle] at heval; exact (mul_ne_zero hci0 (hne i0)) heval

private lemma card_pivotFinset_eq_finrank {K α : Type*} [Field K] [Fintype α] [LinearOrder α]
    (W : Submodule K (α → K)) : (pivotFinset W).card = Module.finrank K W := by
  classical
  have hmem (x : pivotFinset W) : ∃ v ∈ W, v x.1 ≠ 0 ∧ ∀ y < x.1, v y = 0 :=
    (Finset.mem_filter.mp x.2).2
  choose v hvW hvne hvzero using hmem
  let b : pivotFinset W → W := fun x ↦ ⟨v x, hvW x⟩
  have hli_amb := linearIndependent_of_leading_entries Subtype.val_injective hvne hvzero
  have hli : LinearIndependent K b := by
    rw [Fintype.linearIndependent_iff] at hli_amb ⊢
    intro c hc; exact hli_amb c (by simpa [b] using congrArg Subtype.val hc)
  apply le_antisymm
  · simpa only [Fintype.card_coe] using hli.fintype_card_le_finrank
  · let S : Submodule K W := Submodule.span K (Set.range b)
    have htop : S = ⊤ := by
      by_contra hne_top
      let bad : Finset α := Finset.univ.filter fun x ↦
        ∃ w : W, w ∉ S ∧ w.1 x ≠ 0 ∧ ∀ y < x, w.1 y = 0
      have hbad_of (w : W) (hwS : w ∉ S) : ∃ x ∈ bad, w.1 x ≠ 0 := by
        have hw0 : w.1 ≠ 0 := fun h0 ↦
          hwS (by have : w = 0 := Subtype.ext h0; rw [this]; exact S.zero_mem)
        obtain ⟨x0, hx0⟩ := Function.ne_iff.mp hw0
        let nz : Finset α := Finset.univ.filter fun y ↦ w.1 y ≠ 0
        have hnz : nz.Nonempty := ⟨x0, Finset.mem_filter.mpr ⟨Finset.mem_univ x0, hx0⟩⟩
        let x := nz.min' hnz
        have hx_nz : w.1 x ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem nz hnz)).2
        refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, w, hwS, hx_nz, fun y hy ↦ ?_⟩, hx_nz⟩
        by_contra hynz
        exact not_le_of_gt hy
          (Finset.min'_le nz y (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hynz⟩))
      have hbad_ne : bad.Nonempty := by
        have hex : ∃ w : W, w ∉ S := by
          by_contra hall; push Not at hall; exact hne_top (eq_top_iff.mpr fun w _ ↦ hall w)
        obtain ⟨w, hwS⟩ := hex; obtain ⟨x, hx, _⟩ := hbad_of w hwS; exact ⟨x, hx⟩
      let xm := bad.max' hbad_ne
      obtain ⟨w, hwS, hwxm, hwmin⟩ := (Finset.mem_filter.mp (Finset.max'_mem bad hbad_ne)).2
      let xsub : pivotFinset W :=
        ⟨xm, Finset.mem_filter.mpr ⟨Finset.mem_univ xm, w.1, w.2, hwxm, hwmin⟩⟩
      let c : K := w.1 xm / v xsub xm
      let w' : W := w - c • b xsub
      have hw'S : w' ∉ S := fun hmem' ↦
        hwS ((sub_add_cancel w (c • b xsub)).symm ▸
          S.add_mem hmem' (S.smul_mem c (Submodule.subset_span ⟨xsub, rfl⟩)))
      have hw'_le (y : α) (hy : y ≤ xm) : w'.1 y = 0 := by
        rcases lt_or_eq_of_le hy with hlt | rfl
        · simp [w', b, hwmin y hlt, hvzero xsub y hlt]
        · simp only [w', b, AddSubgroupClass.coe_sub, SetLike.val_smul, Pi.sub_apply,
            Pi.smul_apply, smul_eq_mul, c]
          rw [div_mul_cancel₀ _ (hvne xsub), sub_self]
      obtain ⟨x', hx'_bad, hx'_nz⟩ := hbad_of w' hw'S
      exact hx'_nz (hw'_le x' (Finset.le_max' bad x' hx'_bad))
    calc
      Module.finrank K W = Module.finrank K (⊤ : Submodule K W) := (finrank_top K W).symm
      _ = Module.finrank K S := by rw [htop]
      _ ≤ Fintype.card (pivotFinset W) := (finrank_span_le_card (Set.range b)).trans
          (by simpa [Set.toFinset_range] using Finset.card_image_le (f := b) (s := Finset.univ))
      _ = (pivotFinset W).card := Fintype.card_coe _

private lemma card_image_pivotFinset_le {K α β : Type*} [Field K] [Fintype α] [LinearOrder α]
    [Finite β] [LinearOrder β] [DecidableEq β] (W : Submodule K (α → K)) (V : Submodule K (β → K))
    (f : α → β) (hproj : ∀ x ∈ pivotFinset W, ∃ u ∈ V, u (f x) ≠ 0 ∧ ∀ y < f x, u y = 0) :
    ((pivotFinset W).image f).card ≤ Module.finrank K V := by
  let img := (pivotFinset W).image f
  have hmem (b : img) : ∃ u ∈ V, u b.1 ≠ 0 ∧ ∀ y < b.1, u y = 0 := by
    obtain ⟨x, hx, hfx⟩ := Finset.mem_image.mp b.2; rw [← hfx]; exact hproj x hx
  choose u huV hune huzero using hmem
  let bV : img → V := fun b ↦ ⟨u b, huV b⟩
  have hli_amb := linearIndependent_of_leading_entries Subtype.val_injective hune huzero
  have hli : LinearIndependent K bV := by
    rw [Fintype.linearIndependent_iff] at hli_amb ⊢
    intro c hc; exact hli_amb c (by simpa [bV] using congrArg Subtype.val hc)
  simpa only [img, Fintype.card_coe] using hli.fintype_card_le_finrank

private lemma slice_mem_range_supportProj {𝕜 u v : Type*} [RCLike 𝕜] [Fintype u] [DecidableEq u]
    [Fintype v] {A : Matrix (u × v) (u × v) 𝕜} (hA : A.PosSemidef)
    {w : u × v → 𝕜} (hw : w ∈ LinearMap.range A.mulVecLin) (y : v) :
    (fun x : u ↦ w (x, y)) ∈
      LinearMap.range
        (supportIsometry hA.partialTraceRight *
          (supportIsometry hA.partialTraceRight)ᴴ).mulVecLin := by
  classical
  set P₁ := supportIsometry hA.partialTraceRight * (supportIsometry hA.partialTraceRight)ᴴ
  obtain ⟨z, rfl⟩ := hw
  refine ⟨fun x ↦ (A.mulVecLin z) (x, y), ?_⟩
  ext x; simp only [mulVecLin_apply]
  have hloc := congr_fun (congr_arg (fun M : Matrix (u × v) (u × v) 𝕜 ↦ M *ᵥ z)
    (supportProj_kronecker_one_mul hA)) (x, y)
  rw [← mulVec_mulVec] at hloc; rw [← hloc]
  simp only [mulVec, dotProduct, kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x' _ ↦ ?_
  rw [Finset.sum_eq_single y]
  · simp [P₁]
  · intro y' _ hne; simp [Ne.symm hne]
  · intro hy; exact (hy (Finset.mem_univ y)).elim

private lemma card_image_pivotFinset_le_partialTraceRight_rank {𝕜 α u v : Type*} [RCLike 𝕜]
    [Fintype α] [LinearOrder α] [Fintype u] [LinearOrder u] [DecidableEq u] [Fintype v]
    {Γ : Matrix α α 𝕜} (hΓ : Γ.PosSemidef) (e : (u × v) ≃ α)
    (hmono : ∀ (a a' : u) (b : v), a' < a → e (a', b) < e (a, b)) :
    ((pivotFinset (LinearMap.range Γ.mulVecLin)).image fun x ↦ (e.symm x).1).card ≤
      (Γ.submatrix e e).partialTraceRight.rank := by
  classical
  let A : Matrix (u × v) (u × v) 𝕜 := Γ.submatrix e e
  have hA : A.PosSemidef := hΓ.submatrix e
  let P₁ := supportIsometry hA.partialTraceRight * (supportIsometry hA.partialTraceRight)ᴴ
  refine (card_image_pivotFinset_le (LinearMap.range Γ.mulVecLin) (LinearMap.range P₁.mulVecLin)
    (fun x ↦ (e.symm x).1) ?_).trans (supportProj_rank_le hA.partialTraceRight)
  intro x hx
  have hx' : ∃ v ∈ LinearMap.range Γ.mulVecLin, v x ≠ 0 ∧ ∀ y < x, v y = 0 := by
    simpa [pivotFinset] using hx
  obtain ⟨_, ⟨z, rfl⟩, hvne, hvzero⟩ := hx'
  have hvA : (fun y : u × v ↦ (Γ.mulVecLin z) (e y)) ∈ LinearMap.range A.mulVecLin := by
    refine ⟨fun y ↦ z (e y), ?_⟩; ext y
    simp only [mulVecLin_apply, mulVec, dotProduct, A, submatrix_apply]
    exact Equiv.sum_comp e fun k ↦ Γ (e y) k * z k
  refine ⟨fun a ↦ (Γ.mulVecLin z) (e (a, (e.symm x).2)),
    slice_mem_range_supportProj hA hvA (e.symm x).2, by simpa using hvne, fun a' ha' ↦
    hvzero _ (by simpa using hmono (e.symm x).1 a' (e.symm x).2 ha')⟩

private lemma finset_card_sq_le_prod_projections {m n p : Type*} [DecidableEq m] [DecidableEq n]
    [DecidableEq p] (P : Finset (m × n × p)) :
    P.card ^ 2 ≤
      (P.image fun x ↦ (x.1, x.2.1)).card *
      (P.image fun x ↦ (x.1, x.2.2)).card *
      (P.image fun x ↦ (x.2.1, x.2.2)).card := by
  let P12 := P.image fun x ↦ (x.1, x.2.1)
  let P13 := P.image fun x ↦ (x.1, x.2.2)
  let P23 := P.image fun x ↦ (x.2.1, x.2.2)
  let Aset := P.image Prod.fst
  let Fa (a : m) := P.filter fun x ↦ x.1 = a
  let F12 (a : m) := P12.filter fun x ↦ x.1 = a
  let F13 (a : m) := P13.filter fun x ↦ x.1 = a
  have hP_sum : P.card = ∑ a ∈ Aset, (Fa a).card := by
    simpa [Aset, Fa] using (Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := P) (t := Aset)
      fun x hx ↦ Finset.mem_image_of_mem Prod.fst hx)
  have h12_sum : P12.card = ∑ a ∈ Aset, (F12 a).card := by
    simpa [F12] using Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := P12) (t := Aset)
      fun x hx ↦ by
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx; exact Finset.mem_image_of_mem _ hy
  have h13_sum : P13.card = ∑ a ∈ Aset, (F13 a).card := by
    simpa [F13] using Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := P13) (t := Aset)
      fun x hx ↦ by
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx; exact Finset.mem_image_of_mem _ hy
  have hFa_le_23 (a : m) : (Fa a).card ≤ P23.card :=
    Finset.card_le_card_of_injOn (fun x ↦ (x.2.1, x.2.2))
      (fun x hx ↦ Finset.mem_image_of_mem _ (Finset.mem_filter.mp hx).1)
      fun ⟨_, _, _⟩ hx ⟨_, _, _⟩ hy hxy ↦ by
        have hxa := (Finset.mem_filter.mp hx).2; have hya := (Finset.mem_filter.mp hy).2
        simp only [Prod.mk.injEq] at hxy; simp_all
  have hFa_le_prod (a : m) : (Fa a).card ≤ (F12 a).card * (F13 a).card := by
    rw [← Finset.card_product]
    refine Finset.card_le_card_of_injOn (fun x ↦ ((x.1, x.2.1), (x.1, x.2.2))) (fun x hx ↦ ?_)
      fun ⟨_, _, _⟩ _ ⟨_, _, _⟩ _ hxy ↦ by simp only [Prod.mk.injEq] at hxy; simp_all
    obtain ⟨hxP, hxa⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hxP, hxa⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hxP, hxa⟩⟩
  have hreal : (P.card : ℝ) ^ 2 ≤ (P12.card : ℝ) * (P13.card : ℝ) * (P23.card : ℝ) := by
    have hterm (a : m) :
        ((Fa a).card : ℝ) ≤
          Real.sqrt (P23.card : ℝ) *
            (Real.sqrt ((F12 a).card : ℝ) * Real.sqrt ((F13 a).card : ℝ)) := by
      have hsq : ((Fa a).card : ℝ) ^ 2 ≤
          (P23.card : ℝ) * (((F12 a).card : ℝ) * ((F13 a).card : ℝ)) := by
        rw [sq]; exact mul_le_mul (Nat.cast_le.mpr (hFa_le_23 a)) (by exact_mod_cast hFa_le_prod a)
          (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      calc
        ((Fa a).card : ℝ) = Real.sqrt (((Fa a).card : ℝ) ^ 2) :=
          (Real.sqrt_sq (Nat.cast_nonneg _)).symm
        _ ≤ Real.sqrt ((P23.card : ℝ) * (((F12 a).card : ℝ) * ((F13 a).card : ℝ))) :=
          Real.sqrt_le_sqrt hsq
        _ = Real.sqrt (P23.card : ℝ) *
            (Real.sqrt ((F12 a).card : ℝ) * Real.sqrt ((F13 a).card : ℝ)) := by
          rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_mul (Nat.cast_nonneg _)]
    have hsum_le :
        (P.card : ℝ) ≤
          Real.sqrt (P23.card : ℝ) *
            ∑ a ∈ Aset, Real.sqrt ((F12 a).card : ℝ) * Real.sqrt ((F13 a).card : ℝ) := by
      rw [hP_sum, Nat.cast_sum, Finset.mul_sum]; exact Finset.sum_le_sum fun a _ ↦ hterm a
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Aset
      (fun a ↦ Real.sqrt ((F12 a).card : ℝ)) (fun a ↦ Real.sqrt ((F13 a).card : ℝ))
    have h12_sq : (∑ a ∈ Aset, Real.sqrt ((F12 a).card : ℝ) ^ 2) = (P12.card : ℝ) := by
      rw [h12_sum, Nat.cast_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Real.sq_sqrt (Nat.cast_nonneg _)
    have h13_sq : (∑ a ∈ Aset, Real.sqrt ((F13 a).card : ℝ) ^ 2) = (P13.card : ℝ) := by
      rw [h13_sum, Nat.cast_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Real.sq_sqrt (Nat.cast_nonneg _)
    rw [h12_sq, h13_sq] at hcs
    calc
      (P.card : ℝ) ^ 2
        ≤ Real.sqrt (P23.card : ℝ) ^ 2 *
            (∑ a ∈ Aset, Real.sqrt ((F12 a).card : ℝ) * Real.sqrt ((F13 a).card : ℝ)) ^ 2 := by
          simpa [mul_pow] using pow_le_pow_left₀ (Nat.cast_nonneg _) hsum_le 2
      _ ≤ (P23.card : ℝ) * ((P12.card : ℝ) * (P13.card : ℝ)) := by
          rw [Real.sq_sqrt (Nat.cast_nonneg _)]
          exact mul_le_mul_of_nonneg_left hcs (Nat.cast_nonneg _)
      _ = (P12.card : ℝ) * (P13.card : ℝ) * (P23.card : ℝ) := by ring
  exact_mod_cast hreal

variable {R m n p : Type*}

/-- The `(A, B)`-marginal of `Γ : Matrix (m × n × p) (m × n × p) R` (tracing out `p`). -/
def partialTraceTriAB [AddCommMonoid R] [Fintype p] (Γ : Matrix (m × n × p) (m × n × p) R) :
    Matrix (m × n) (m × n) R := of fun x y ↦ ∑ c : p, Γ (x.1, x.2, c) (y.1, y.2, c)

/-- Definitional expansion of `Matrix.partialTraceTriAB`. -/
theorem partialTraceTriAB_def [AddCommMonoid R] [Fintype p]
    (Γ : Matrix (m × n × p) (m × n × p) R) :
    Γ.partialTraceTriAB = of fun x y ↦ ∑ c : p, Γ (x.1, x.2, c) (y.1, y.2, c) := by rfl

/-- Entrywise formula for `Matrix.partialTraceTriAB`. -/
@[simp, grind =] theorem partialTraceTriAB_apply [AddCommMonoid R] [Fintype p]
    (Γ : Matrix (m × n × p) (m × n × p) R) (x y : m × n) :
    Γ.partialTraceTriAB x y = ∑ c : p, Γ (x.1, x.2, c) (y.1, y.2, c) := by rfl

/-- The `(A, C)`-marginal of `Γ : Matrix (m × n × p) (m × n × p) R` (tracing out `n`). -/
def partialTraceTriAC [AddCommMonoid R] [Fintype n] (Γ : Matrix (m × n × p) (m × n × p) R) :
    Matrix (m × p) (m × p) R := of fun x y ↦ ∑ b : n, Γ (x.1, b, x.2) (y.1, b, y.2)

/-- Definitional expansion of `Matrix.partialTraceTriAC`. -/
theorem partialTraceTriAC_def [AddCommMonoid R] [Fintype n]
    (Γ : Matrix (m × n × p) (m × n × p) R) :
    Γ.partialTraceTriAC = of fun x y ↦ ∑ b : n, Γ (x.1, b, x.2) (y.1, b, y.2) := by rfl

/-- Entrywise formula for `Matrix.partialTraceTriAC`. -/
@[simp, grind =] theorem partialTraceTriAC_apply [AddCommMonoid R] [Fintype n]
    (Γ : Matrix (m × n × p) (m × n × p) R) (x y : m × p) :
    Γ.partialTraceTriAC x y = ∑ b : n, Γ (x.1, b, x.2) (y.1, b, y.2) := by rfl

private lemma exists_pivotSet_tripartite {𝕜 : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]
    {Γ : Matrix (m × n × p) (m × n × p) 𝕜} (hΓ : Γ.PosSemidef) :
    ∃ P : Finset (m × n × p),
      P.card = Γ.rank ∧
      (P.image fun x ↦ (x.1, x.2.1)).card ≤ Γ.partialTraceTriAB.rank ∧
      (P.image fun x ↦ (x.1, x.2.2)).card ≤ Γ.partialTraceTriAC.rank ∧
      (P.image fun x ↦ (x.2.1, x.2.2)).card ≤ Γ.partialTraceLeft.rank := by
  let _ : LinearOrder m := LinearOrder.lift' (Fintype.equivFin m) (Fintype.equivFin m).injective
  let _ : LinearOrder n := LinearOrder.lift' (Fintype.equivFin n) (Fintype.equivFin n).injective
  let _ : LinearOrder p := LinearOrder.lift' (Fintype.equivFin p) (Fintype.equivFin p).injective
  let eLex : m × n × p ≃ m ×ₗ (n ×ₗ p) :=
    ⟨fun x ↦ toLex (x.1, toLex (x.2.1, x.2.2)),
     fun x ↦ ((ofLex x).1, (ofLex (ofLex x).2).1, (ofLex (ofLex x).2).2),
     fun _ ↦ rfl, fun _ ↦ rfl⟩
  let ΓL : Matrix (m ×ₗ (n ×ₗ p)) (m ×ₗ (n ×ₗ p)) 𝕜 := Γ.submatrix eLex.symm eLex.symm
  have hΓL : ΓL.PosSemidef := hΓ.submatrix eLex.symm
  let PL : Finset (m ×ₗ (n ×ₗ p)) := pivotFinset (LinearMap.range ΓL.mulVecLin)
  let P : Finset (m × n × p) := PL.image eLex.symm
  have hP_card : P.card = Γ.rank := by
    rw [Finset.card_image_of_injective PL eLex.symm.injective, card_pivotFinset_eq_finrank]
    simpa [ΓL, Matrix.rank] using Matrix.rank_submatrix Γ eLex.symm eLex.symm
  let eAB : ((m ×ₗ n) × p) ≃ (m ×ₗ (n ×ₗ p)) :=
    ⟨fun x ↦ toLex ((ofLex x.1).1, toLex ((ofLex x.1).2, x.2)),
     fun x ↦ (toLex ((ofLex x).1, (ofLex (ofLex x).2).1), (ofLex (ofLex x).2).2),
     fun _ ↦ rfl, fun _ ↦ rfl⟩
  let eAC : ((m ×ₗ p) × n) ≃ (m ×ₗ (n ×ₗ p)) :=
    ⟨fun x ↦ toLex ((ofLex x.1).1, toLex (x.2, (ofLex x.1).2)),
     fun x ↦ (toLex ((ofLex x).1, (ofLex (ofLex x).2).2), (ofLex (ofLex x).2).1),
     fun _ ↦ rfl, fun _ ↦ rfl⟩
  let eBC : ((n ×ₗ p) × m) ≃ (m ×ₗ (n ×ₗ p)) :=
    ⟨fun x ↦ toLex (x.2, x.1), fun x ↦ ((ofLex x).2, (ofLex x).1), fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hAB : (P.image fun x ↦ (x.1, x.2.1)).card ≤ Γ.partialTraceTriAB.rank := by
    have hle := card_image_pivotFinset_le_partialTraceRight_rank hΓL eAB (fun _ _ _ ha ↦ by
      rw [Prod.Lex.lt_iff] at ha ⊢
      rcases ha with h1 | ⟨h1, h2⟩
      · exact Or.inl h1
      · exact Or.inr ⟨h1, Prod.Lex.lt_iff.mpr (Or.inl h2)⟩)
    have htr : (ΓL.submatrix eAB eAB).partialTraceRight =
        Γ.partialTraceTriAB.submatrix ofLex ofLex := by
      ext a b; simp only [ΓL, partialTraceRight_apply, partialTraceTriAB_apply, submatrix_apply]
      rfl
    have himg : (P.image fun x ↦ (x.1, x.2.1)).card = (PL.image fun x ↦ (eAB.symm x).1).card := by
      rw [Finset.image_image]
      have hc : (PL.image fun x ↦ (eAB.symm x).1) =
          (PL.image ((fun x : m × n × p ↦ (x.1, x.2.1)) ∘ eLex.symm)).image toLex := by
        rw [Finset.image_image]; rfl
      rw [hc, Finset.card_image_of_injective _ toLex.injective]
    rw [himg]; exact hle.trans (by rw [htr, Matrix.rank_submatrix Γ.partialTraceTriAB ofLex ofLex])
  have hAC : (P.image fun x ↦ (x.1, x.2.2)).card ≤ Γ.partialTraceTriAC.rank := by
    have hle := card_image_pivotFinset_le_partialTraceRight_rank hΓL eAC (fun _ _ _ ha ↦ by
      rw [Prod.Lex.lt_iff] at ha ⊢
      rcases ha with h1 | ⟨h1, h2⟩
      · exact Or.inl h1
      · exact Or.inr ⟨h1, Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl, h2⟩)⟩)
    have htr : (ΓL.submatrix eAC eAC).partialTraceRight =
        Γ.partialTraceTriAC.submatrix ofLex ofLex := by
      ext a b; simp only [ΓL, partialTraceRight_apply, partialTraceTriAC_apply, submatrix_apply]
      rfl
    have himg : (P.image fun x ↦ (x.1, x.2.2)).card = (PL.image fun x ↦ (eAC.symm x).1).card := by
      rw [Finset.image_image]
      have hc : (PL.image fun x ↦ (eAC.symm x).1) =
          (PL.image ((fun x : m × n × p ↦ (x.1, x.2.2)) ∘ eLex.symm)).image toLex := by
        rw [Finset.image_image]; rfl
      rw [hc, Finset.card_image_of_injective _ toLex.injective]
    rw [himg]; exact hle.trans (by rw [htr, Matrix.rank_submatrix Γ.partialTraceTriAC ofLex ofLex])
  have hBC : (P.image fun x ↦ (x.2.1, x.2.2)).card ≤ Γ.partialTraceLeft.rank := by
    have hle := card_image_pivotFinset_le_partialTraceRight_rank hΓL eBC fun _ _ _ ha ↦
      Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl, ha⟩)
    have htr : (ΓL.submatrix eBC eBC).partialTraceRight =
        Γ.partialTraceLeft.submatrix ofLex ofLex := by
      ext a b; simp only [ΓL, partialTraceRight_apply, partialTraceLeft_apply, submatrix_apply]
      rfl
    have himg : (P.image fun x ↦ (x.2.1, x.2.2)).card = (PL.image fun x ↦ (eBC.symm x).1).card := by
      rw [Finset.image_image]
      have hc : (PL.image fun x ↦ (eBC.symm x).1) =
          (PL.image ((fun x : m × n × p ↦ (x.2.1, x.2.2)) ∘ eLex.symm)).image toLex := by
        rw [Finset.image_image]; rfl
      rw [hc, Finset.card_image_of_injective _ toLex.injective]
    rw [himg]; exact hle.trans (by rw [htr, Matrix.rank_submatrix Γ.partialTraceLeft ofLex ofLex])
  exact ⟨P, hP_card, hAB, hAC, hBC⟩

/-- Overlapping rank subadditivity for tripartite PSD matrices:
`Γ.rank ≤ Γ.partialTraceTriAB.rank * Γ.partialTraceLeft.rank`. -/
theorem PosSemidef.rank_le_rank_partialTraceTriAB_mul_rank_partialTraceLeft {𝕜 : Type*}
    [RCLike 𝕜] [Fintype m] [Fintype n] [Fintype p] {Γ : Matrix (m × n × p) (m × n × p) 𝕜}
    (hΓ : Γ.PosSemidef) : Γ.rank ≤ Γ.partialTraceTriAB.rank * Γ.partialTraceLeft.rank := by
  classical
  obtain ⟨P, hcard, hAB, _, hBC⟩ := exists_pivotSet_tripartite hΓ
  have hinj : P.card ≤
      (P.image fun x ↦ (x.1, x.2.1)).card * (P.image fun x ↦ (x.2.1, x.2.2)).card := by
    rw [← Finset.card_product]
    refine Finset.card_le_card_of_injOn (fun x ↦ ((x.1, x.2.1), (x.2.1, x.2.2)))
      (fun x hx ↦
        Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hx, Finset.mem_image_of_mem _ hx⟩)
      fun ⟨_, _, _⟩ _ ⟨_, _, _⟩ _ hxy ↦ by simp only [Prod.mk.injEq] at hxy; simp_all
  rw [← hcard]; exact hinj.trans (Nat.mul_le_mul hAB hBC)

/-- **Tripartite Quantum Loomis–Whitney inequality** (rank form on `m × n × p`). -/
theorem PosSemidef.sq_rank_le_prod_pair_marginals {𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [Fintype p] {Γ : Matrix (m × n × p) (m × n × p) 𝕜} (hΓ : Γ.PosSemidef) :
    Γ.rank ^ 2 ≤
      Γ.partialTraceTriAB.rank * Γ.partialTraceTriAC.rank * Γ.partialTraceLeft.rank := by
  classical
  obtain ⟨P, hcard, hAB, hAC, hBC⟩ := exists_pivotSet_tripartite hΓ
  rw [← hcard]
  exact (finset_card_sq_le_prod_projections P).trans (Nat.mul_le_mul (Nat.mul_le_mul hAB hAC) hBC)

/-- **Tripartite Quantum Loomis–Whitney inequality** (Rényi 0-entropy in nats). -/
theorem PosSemidef.two_mul_zeroEntropy_le_sum_pair_marginals {𝕜 : Type*} [RCLike 𝕜] [Fintype m]
    [Fintype n] [Fintype p] {Γ : Matrix (m × n × p) (m × n × p) 𝕜} (hΓ : Γ.PosSemidef)
    (hr : 1 ≤ Γ.rank) :
    2 * Γ.zeroEntropy ≤
      Γ.partialTraceTriAB.zeroEntropy + Γ.partialTraceTriAC.zeroEntropy +
        Γ.partialTraceLeft.zeroEntropy := by
  have hsq := hΓ.sq_rank_le_prod_pair_marginals
  have hr_pos : 0 < Γ.rank := Nat.pos_of_ne_zero (by omega)
  have hprod_pos :
      0 < Γ.partialTraceTriAB.rank * Γ.partialTraceTriAC.rank * Γ.partialTraceLeft.rank :=
    lt_of_lt_of_le (pow_pos hr_pos 2) hsq
  have hBC_pos := Nat.pos_of_mul_pos_left hprod_pos
  have hABAC_pos := Nat.pos_of_mul_pos_right hprod_pos
  have hAB_pos := Nat.pos_of_mul_pos_right hABAC_pos
  have hAC_pos := Nat.pos_of_mul_pos_left hABAC_pos
  have hlog :
      Real.log ((Γ.rank ^ 2 : ℕ) : ℝ) ≤
        Real.log ((Γ.partialTraceTriAB.rank * Γ.partialTraceTriAC.rank *
          Γ.partialTraceLeft.rank : ℕ) : ℝ) :=
    Real.log_le_log (Nat.cast_pos.mpr (pow_pos hr_pos 2)) (Nat.cast_le.mpr hsq)
  simp only [Nat.cast_pow, Nat.cast_mul, Real.log_pow, Nat.cast_ofNat] at hlog
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)] at hlog
  simpa [zeroEntropy_def] using hlog

/-- **Tripartite Quantum Loomis–Whitney inequality** (base-2 Rényi 0-entropy in bits). -/
theorem IsDensityMatrix.two_mul_zeroEntropyTwo_le_sum_pair_marginals {𝕜 : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [Fintype p] {Γ : Matrix (m × n × p) (m × n × p) 𝕜}
    (hΓ : Γ.IsDensityMatrix) :
    2 * Γ.zeroEntropyTwo ≤
      Γ.partialTraceTriAB.zeroEntropyTwo + Γ.partialTraceTriAC.zeroEntropyTwo +
        Γ.partialTraceLeft.zeroEntropyTwo := by
  have hdiv := div_le_div_of_nonneg_right
    (hΓ.posSemidef.two_mul_zeroEntropy_le_sum_pair_marginals hΓ.rank_pos)
    (Real.log_pos one_lt_two).le
  simpa [zeroEntropyTwo_eq_div_log_two, mul_div_assoc, add_div] using hdiv
end PivotAndLoomisWhitney

/-! ### Section 5: Multipartite Subset-Marginal Subadditivity and `Fin 3` Loomis–Whitney -/

section MultipartiteApplications
variable {𝕜 ι : Type*} {α : ι → Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
  [∀ j, Fintype (α j)]

/-- **Subadditivity of subset-marginal ranks** for arbitrary (possibly overlapping) subsets
`S, T : Finset ι`. -/
theorem PosSemidef.rank_subMarginal_union_le {Γ : Matrix (∀ j, α j) (∀ j, α j) 𝕜}
    (hΓ : Γ.PosSemidef) (S T : Finset ι) :
    (Matrix.subMarginal (S ∪ T) Γ).rank ≤
      (Matrix.subMarginal S Γ).rank * (Matrix.subMarginal T Γ).rank := by
  let A := ∀ j : ↥(S \ T), α j.1
  let B := ∀ j : ↥(S ∩ T), α j.1
  let C := ∀ j : ↥(T \ S), α j.1
  let e : (A × B × C) ≃ (∀ j : ↥(S ∪ T), α j.1) :=
    { toFun := fun x j ↦
        if hS : j.1 ∈ S then
          if hT : j.1 ∈ T then x.2.1 ⟨j.1, Finset.mem_inter.mpr ⟨hS, hT⟩⟩
          else x.1 ⟨j.1, Finset.mem_sdiff.mpr ⟨hS, hT⟩⟩
        else x.2.2 ⟨j.1, Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp j.2).resolve_left hS, hS⟩⟩
      invFun := fun y ↦
        (fun j ↦ y ⟨j.1, Finset.mem_union_left T (Finset.mem_sdiff.mp j.2).1⟩,
         fun j ↦ y ⟨j.1, Finset.mem_union_left T (Finset.mem_inter.mp j.2).1⟩,
         fun j ↦ y ⟨j.1, Finset.mem_union_right S (Finset.mem_sdiff.mp j.2).1⟩)
      left_inv := fun ⟨_, _, _⟩ ↦ by
        ext j
        · have hj := Finset.mem_sdiff.mp j.2; simp [hj.1, hj.2]
        · have hj := Finset.mem_inter.mp j.2; simp [hj.1, hj.2]
        · simp [(Finset.mem_sdiff.mp j.2).2]
      right_inv := fun _ ↦ funext fun j ↦ by
        by_cases hS : j.1 ∈ S
        · by_cases hT : j.1 ∈ T <;> simp [hS, hT]
        · simp [hS] }
  let eS : (A × B) ≃ (∀ j : S, α j.1) :=
    { toFun := fun x j ↦
        if hT : j.1 ∈ T then x.2 ⟨j.1, Finset.mem_inter.mpr ⟨j.2, hT⟩⟩
        else x.1 ⟨j.1, Finset.mem_sdiff.mpr ⟨j.2, hT⟩⟩
      invFun := fun y ↦
        (fun j ↦ y ⟨j.1, (Finset.mem_sdiff.mp j.2).1⟩, fun j ↦ y ⟨j.1, (Finset.mem_inter.mp j.2).1⟩)
      left_inv := fun ⟨_, _⟩ ↦ Prod.ext (funext fun j ↦ by simp [(Finset.mem_sdiff.mp j.2).2])
        (funext fun j ↦ by simp [(Finset.mem_inter.mp j.2).2])
      right_inv := fun _ ↦ funext fun j ↦ by by_cases hT : j.1 ∈ T <;> simp [hT] }
  let eT : (B × C) ≃ (∀ j : T, α j.1) :=
    { toFun := fun x j ↦
        if hS : j.1 ∈ S then x.1 ⟨j.1, Finset.mem_inter.mpr ⟨hS, j.2⟩⟩
        else x.2 ⟨j.1, Finset.mem_sdiff.mpr ⟨j.2, hS⟩⟩
      invFun := fun y ↦
        (fun j ↦ y ⟨j.1, (Finset.mem_inter.mp j.2).2⟩, fun j ↦ y ⟨j.1, (Finset.mem_sdiff.mp j.2).1⟩)
      left_inv := fun ⟨_, _⟩ ↦ Prod.ext (funext fun j ↦ by simp [(Finset.mem_inter.mp j.2).1])
        (funext fun j ↦ by simp [(Finset.mem_sdiff.mp j.2).2])
      right_inv := fun _ ↦ funext fun j ↦ by by_cases hS : j.1 ∈ S <;> simp [hS] }
  let M : Matrix (A × B × C) (A × B × C) 𝕜 := (Matrix.subMarginal (S ∪ T) Γ).submatrix e e
  have hM_psd : M.PosSemidef := (PosSemidef.subMarginal hΓ).submatrix e
  have hAB_eq : M.partialTraceTriAB = (Matrix.subMarginal S Γ).submatrix eS eS := by
    ext x y; rw [partialTraceTriAB_apply, submatrix_apply, subMarginal_apply]
    simp_rw [M, submatrix_apply, subMarginal_apply]; rw [← Fintype.sum_prod_type']
    let eOut : (C × (∀ j : {j : ι // j ∉ S ∪ T}, α j)) ≃ (∀ j : {j : ι // j ∉ S}, α j) :=
      { toFun := fun p j ↦
          if hT : j.1 ∈ T then p.1 ⟨j.1, Finset.mem_sdiff.mpr ⟨hT, j.2⟩⟩
          else p.2 ⟨j.1, by simp [j.2, hT]⟩
        invFun := fun τ ↦
          (fun j ↦ τ ⟨j.1, (Finset.mem_sdiff.mp j.2).2⟩,
           fun j ↦ τ ⟨j.1, fun hS ↦ j.2 (Finset.mem_union_left T hS)⟩)
        left_inv := fun ⟨_, _⟩ ↦ Prod.ext (funext fun j ↦ by simp [(Finset.mem_sdiff.mp j.2).1])
          (funext fun j ↦ by
            have hj : j.1 ∉ T := fun hT ↦ j.2 (Finset.mem_union_right S hT); simp [hj])
        right_inv := fun _ ↦ funext fun j ↦ by by_cases hT : j.1 ∈ T <;> simp [hT] }
    refine Fintype.sum_equiv eOut _ _ fun p ↦ ?_
    have harg (z : A × B) :
        (piSplitSubset (S ∪ T) α).symm (p.2, e (z.1, z.2, p.1)) =
          (piSplitSubset S α).symm (eOut p, eS z) := by
      ext j; by_cases hS : j ∈ S
      · rw [piSplitSubset_symm_apply_mem (Finset.mem_union_left T hS),
          piSplitSubset_symm_apply_mem hS]; by_cases hT : j ∈ T <;> simp [e, eS, hS, hT]
      · by_cases hT : j ∈ T
        · rw [piSplitSubset_symm_apply_mem (Finset.mem_union_right S hT),
            piSplitSubset_symm_apply_not_mem hS]; simp [e, eOut, hS, hT]
        · rw [piSplitSubset_symm_apply_not_mem (by simp [hS, hT]),
            piSplitSubset_symm_apply_not_mem hS]; simp [eOut, hT]
    rw [harg x, harg y]
  have hBC_eq : M.partialTraceLeft = (Matrix.subMarginal T Γ).submatrix eT eT := by
    ext x y; rw [partialTraceLeft_apply, submatrix_apply, subMarginal_apply]
    simp_rw [M, submatrix_apply, subMarginal_apply]; rw [← Fintype.sum_prod_type']
    let eOut : (A × (∀ j : {j : ι // j ∉ S ∪ T}, α j)) ≃ (∀ j : {j : ι // j ∉ T}, α j) :=
      { toFun := fun p j ↦
          if hS : j.1 ∈ S then p.1 ⟨j.1, Finset.mem_sdiff.mpr ⟨hS, j.2⟩⟩
          else p.2 ⟨j.1, by simp [hS, j.2]⟩
        invFun := fun τ ↦
          (fun j ↦ τ ⟨j.1, (Finset.mem_sdiff.mp j.2).2⟩,
           fun j ↦ τ ⟨j.1, fun hT ↦ j.2 (Finset.mem_union_right S hT)⟩)
        left_inv := fun ⟨_, _⟩ ↦ Prod.ext (funext fun j ↦ by simp [(Finset.mem_sdiff.mp j.2).1])
          (funext fun j ↦ by
            have hj : j.1 ∉ S := fun hS ↦ j.2 (Finset.mem_union_left T hS); simp [hj])
        right_inv := fun _ ↦ funext fun j ↦ by by_cases hS : j.1 ∈ S <;> simp [hS] }
    refine Fintype.sum_equiv eOut _ _ fun p ↦ ?_
    have harg (z : B × C) :
        (piSplitSubset (S ∪ T) α).symm (p.2, e (p.1, z.1, z.2)) =
          (piSplitSubset T α).symm (eOut p, eT z) := by
      ext j; by_cases hT : j ∈ T
      · rw [piSplitSubset_symm_apply_mem (Finset.mem_union_right S hT),
          piSplitSubset_symm_apply_mem hT]; by_cases hS : j ∈ S <;> simp [e, eT, hS, hT]
      · by_cases hS : j ∈ S
        · rw [piSplitSubset_symm_apply_mem (Finset.mem_union_left T hS),
            piSplitSubset_symm_apply_not_mem hT]; simp [e, eOut, hS, hT]
        · rw [piSplitSubset_symm_apply_not_mem (by simp [hS, hT]),
            piSplitSubset_symm_apply_not_mem hT]; simp [eOut, hS]
    rw [harg x, harg y]
  have h1 := hM_psd.rank_le_rank_partialTraceTriAB_mul_rank_partialTraceLeft
  rwa [Matrix.rank_submatrix, hAB_eq, hBC_eq, Matrix.rank_submatrix, Matrix.rank_submatrix] at h1

/-- Subadditivity of subset-marginal ranks for positive semidefinite multipartite matrices. -/
theorem rank_subMarginal_union_le {Γ : Matrix (∀ j, α j) (∀ j, α j) 𝕜} (hΓ : Γ.PosSemidef)
    (S T : Finset ι) :
    (subMarginal (S ∪ T) Γ).rank ≤ (subMarginal S Γ).rank * (subMarginal T Γ).rank :=
  PosSemidef.rank_subMarginal_union_le hΓ S T

/-- **Subadditivity of subset-marginal quantum Rényi 0-entropy** (in nats). -/
theorem IsDensityMatrix.zeroEntropy_subMarginal_union_le {Γ : Matrix (∀ j, α j) (∀ j, α j) 𝕜}
    (hΓ : Γ.IsDensityMatrix) (S T : Finset ι) :
    (Matrix.subMarginal (S ∪ T) Γ).zeroEntropy ≤
      (Matrix.subMarginal S Γ).zeroEntropy + (Matrix.subMarginal T Γ).zeroEntropy := by
  have hmul := PosSemidef.rank_subMarginal_union_le hΓ.posSemidef S T
  have hST_pos : 0 < (Matrix.subMarginal (S ∪ T) Γ).rank := (hΓ.subMarginal (S := S ∪ T)).rank_pos
  have hS_pos : 0 < (Matrix.subMarginal S Γ).rank := (hΓ.subMarginal (S := S)).rank_pos
  have hT_pos : 0 < (Matrix.subMarginal T Γ).rank := (hΓ.subMarginal (S := T)).rank_pos
  rw [zeroEntropy_def, zeroEntropy_def, zeroEntropy_def,
    ← Real.log_mul (by positivity) (by positivity), ← Nat.cast_mul]
  exact Real.log_le_log (Nat.cast_pos.mpr hST_pos) (Nat.cast_le.mpr hmul)

/-- **Subadditivity of subset-marginal base-2 quantum Rényi 0-entropy** (in bits). -/
theorem IsDensityMatrix.zeroEntropyTwo_subMarginal_union_le {Γ : Matrix (∀ j, α j) (∀ j, α j) 𝕜}
    (hΓ : Γ.IsDensityMatrix) (S T : Finset ι) :
    (Matrix.subMarginal (S ∪ T) Γ).zeroEntropyTwo ≤
      (Matrix.subMarginal S Γ).zeroEntropyTwo + (Matrix.subMarginal T Γ).zeroEntropyTwo := by
  rw [zeroEntropyTwo_eq_div_log_two, zeroEntropyTwo_eq_div_log_two, zeroEntropyTwo_eq_div_log_two,
    ← add_div]
  exact div_le_div_of_nonneg_right (hΓ.zeroEntropy_subMarginal_union_le S T)
    (Real.log_pos one_lt_two).le

/-- **Tripartite Quantum Loomis–Whitney inequality** (`Fin 3` `subMarginal` rank form). -/
theorem PosSemidef.sq_rank_le_prod_subMarginal_fin3 {β : Fin 3 → Type*} [∀ j, Fintype (β j)]
    {Γ : Matrix (∀ j : Fin 3, β j) (∀ j : Fin 3, β j) 𝕜} (hΓ : Γ.PosSemidef) :
    Γ.rank ^ 2 ≤
      (Matrix.subMarginal ({0, 1} : Finset (Fin 3)) Γ).rank *
      (Matrix.subMarginal ({0, 2} : Finset (Fin 3)) Γ).rank *
      (Matrix.subMarginal ({1, 2} : Finset (Fin 3)) Γ).rank := by
  let e3 : (β 0 × β 1 × β 2) ≃ (∀ j : Fin 3, β j) :=
    ⟨fun x j ↦ match j with | 0 => x.1 | 1 => x.2.1 | 2 => x.2.2,
     fun y ↦ (y 0, y 1, y 2), fun ⟨_, _, _⟩ ↦ rfl, fun _ ↦ funext fun j ↦ by fin_cases j <;> rfl⟩
  let e01 : (β 0 × β 1) ≃ (∀ j : ({0, 1} : Finset (Fin 3)), β j.1) :=
    ⟨fun x j ↦ match j with | ⟨0, _⟩ => x.1 | ⟨1, _⟩ => x.2 | ⟨2, h⟩ => (by simp at h),
     fun y ↦ (y ⟨0, by decide⟩, y ⟨1, by decide⟩), fun ⟨_, _⟩ ↦ rfl,
     fun _ ↦ funext fun ⟨j, hj⟩ ↦ by fin_cases j <;> first | rfl | (simp at hj)⟩
  let e02 : (β 0 × β 2) ≃ (∀ j : ({0, 2} : Finset (Fin 3)), β j.1) :=
    ⟨fun x j ↦ match j with | ⟨0, _⟩ => x.1 | ⟨1, h⟩ => (by simp at h) | ⟨2, _⟩ => x.2,
     fun y ↦ (y ⟨0, by decide⟩, y ⟨2, by decide⟩), fun ⟨_, _⟩ ↦ rfl,
     fun _ ↦ funext fun ⟨j, hj⟩ ↦ by fin_cases j <;> first | rfl | (simp at hj)⟩
  let e12 : (β 1 × β 2) ≃ (∀ j : ({1, 2} : Finset (Fin 3)), β j.1) :=
    ⟨fun x j ↦ match j with | ⟨0, h⟩ => (by simp at h) | ⟨1, _⟩ => x.1 | ⟨2, _⟩ => x.2,
     fun y ↦ (y ⟨1, by decide⟩, y ⟨2, by decide⟩), fun ⟨_, _⟩ ↦ rfl,
     fun _ ↦ funext fun ⟨j, hj⟩ ↦ by fin_cases j <;> first | rfl | (simp at hj)⟩
  let M : Matrix (β 0 × β 1 × β 2) (β 0 × β 1 × β 2) 𝕜 := Γ.submatrix e3 e3
  have hM : M.PosSemidef := hΓ.submatrix e3
  have h01 : M.partialTraceTriAB =
      (Matrix.subMarginal ({0, 1} : Finset (Fin 3)) Γ).submatrix e01 e01 := by
    let e2 : β 2 ≃ (∀ j : {j : Fin 3 // j ∉ ({0, 1} : Finset (Fin 3))}, β j.1) :=
      ⟨fun c j ↦ match j with | ⟨0, h⟩ => (by simp at h) | ⟨1, h⟩ => (by simp at h) | ⟨2, _⟩ => c,
       fun τ ↦ τ ⟨2, by decide⟩, fun _ ↦ rfl,
       fun _ ↦ funext fun ⟨j, hj⟩ ↦ by fin_cases j <;> first | rfl | (simp at hj)⟩
    ext x y; rw [partialTraceTriAB_apply, submatrix_apply, subMarginal_apply]
    refine Fintype.sum_equiv e2 _ _ fun c ↦ ?_
    simp only [M, submatrix_apply]
    congr 1 <;> ext j <;> fin_cases j <;>
      simp [e3, e01, e2, piSplitSubset_def, Equiv.piEquivPiSubtypeProd]
  have h02 : M.partialTraceTriAC =
      (Matrix.subMarginal ({0, 2} : Finset (Fin 3)) Γ).submatrix e02 e02 := by
    let e1 : β 1 ≃ (∀ j : {j : Fin 3 // j ∉ ({0, 2} : Finset (Fin 3))}, β j.1) :=
      ⟨fun b j ↦ match j with | ⟨0, h⟩ => (by simp at h) | ⟨1, _⟩ => b | ⟨2, h⟩ => (by simp at h),
       fun τ ↦ τ ⟨1, by decide⟩, fun _ ↦ rfl,
       fun _ ↦ funext fun ⟨j, hj⟩ ↦ by fin_cases j <;> first | rfl | (simp at hj)⟩
    ext x y; rw [partialTraceTriAC_apply, submatrix_apply, subMarginal_apply]
    refine Fintype.sum_equiv e1 _ _ fun b ↦ ?_
    simp only [M, submatrix_apply]
    congr 1 <;> ext j <;> fin_cases j <;>
      simp [e3, e02, e1, piSplitSubset_def, Equiv.piEquivPiSubtypeProd]
  have h12 : M.partialTraceLeft =
      (Matrix.subMarginal ({1, 2} : Finset (Fin 3)) Γ).submatrix e12 e12 := by
    let e0 : β 0 ≃ (∀ j : {j : Fin 3 // j ∉ ({1, 2} : Finset (Fin 3))}, β j.1) :=
      ⟨fun a j ↦ match j with | ⟨0, _⟩ => a | ⟨1, h⟩ => (by simp at h) | ⟨2, h⟩ => (by simp at h),
       fun τ ↦ τ ⟨0, by decide⟩, fun _ ↦ rfl,
       fun _ ↦ funext fun ⟨j, hj⟩ ↦ by fin_cases j <;> first | rfl | (simp at hj)⟩
    ext x y; rw [partialTraceLeft_apply, submatrix_apply, subMarginal_apply]
    refine Fintype.sum_equiv e0 _ _ fun a ↦ ?_
    simp only [M, submatrix_apply]
    congr 1 <;> ext j <;> fin_cases j <;>
      simp [e3, e12, e0, piSplitSubset_def, Equiv.piEquivPiSubtypeProd]
  have hmain := hM.sq_rank_le_prod_pair_marginals
  rwa [h01, h02, h12, Matrix.rank_submatrix, Matrix.rank_submatrix, Matrix.rank_submatrix,
    Matrix.rank_submatrix] at hmain

/-- **Tripartite Quantum Loomis–Whitney inequality** (`Fin 3` `subMarginal` 0-entropy in nats). -/
theorem IsDensityMatrix.two_mul_zeroEntropy_le_sum_subMarginal_fin3 {β : Fin 3 → Type*}
    [∀ j, Fintype (β j)] {Γ : Matrix (∀ j : Fin 3, β j) (∀ j : Fin 3, β j) 𝕜}
    (hΓ : Γ.IsDensityMatrix) :
    2 * Γ.zeroEntropy ≤
      (Matrix.subMarginal ({0, 1} : Finset (Fin 3)) Γ).zeroEntropy +
      (Matrix.subMarginal ({0, 2} : Finset (Fin 3)) Γ).zeroEntropy +
      (Matrix.subMarginal ({1, 2} : Finset (Fin 3)) Γ).zeroEntropy := by
  have hsq := PosSemidef.sq_rank_le_prod_subMarginal_fin3 hΓ.posSemidef
  have hr_pos : 0 < Γ.rank := hΓ.rank_pos
  have h01_pos : 0 < (Matrix.subMarginal ({0, 1} : Finset (Fin 3)) Γ).rank :=
    (hΓ.subMarginal (S := ({0, 1} : Finset (Fin 3)))).rank_pos
  have h02_pos : 0 < (Matrix.subMarginal ({0, 2} : Finset (Fin 3)) Γ).rank :=
    (hΓ.subMarginal (S := ({0, 2} : Finset (Fin 3)))).rank_pos
  have h12_pos : 0 < (Matrix.subMarginal ({1, 2} : Finset (Fin 3)) Γ).rank :=
    (hΓ.subMarginal (S := ({1, 2} : Finset (Fin 3)))).rank_pos
  have hlog :
      Real.log ((Γ.rank ^ 2 : ℕ) : ℝ) ≤
        Real.log (((Matrix.subMarginal ({0, 1} : Finset (Fin 3)) Γ).rank *
          (Matrix.subMarginal ({0, 2} : Finset (Fin 3)) Γ).rank *
          (Matrix.subMarginal ({1, 2} : Finset (Fin 3)) Γ).rank : ℕ) : ℝ) :=
    Real.log_le_log (Nat.cast_pos.mpr (pow_pos hr_pos 2)) (Nat.cast_le.mpr hsq)
  simp only [Nat.cast_pow, Nat.cast_mul, Real.log_pow, Nat.cast_ofNat] at hlog
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)] at hlog
  simpa [zeroEntropy_def] using hlog

/-- **Tripartite Quantum Loomis–Whitney inequality** (`Fin 3` `subMarginal` base-2 0-entropy). -/
theorem IsDensityMatrix.two_mul_zeroEntropyTwo_le_sum_subMarginal_fin3 {β : Fin 3 → Type*}
    [∀ j, Fintype (β j)] {Γ : Matrix (∀ j : Fin 3, β j) (∀ j : Fin 3, β j) 𝕜}
    (hΓ : Γ.IsDensityMatrix) :
    2 * Γ.zeroEntropyTwo ≤
      (Matrix.subMarginal ({0, 1} : Finset (Fin 3)) Γ).zeroEntropyTwo +
      (Matrix.subMarginal ({0, 2} : Finset (Fin 3)) Γ).zeroEntropyTwo +
      (Matrix.subMarginal ({1, 2} : Finset (Fin 3)) Γ).zeroEntropyTwo := by
  have hdiv := div_le_div_of_nonneg_right hΓ.two_mul_zeroEntropy_le_sum_subMarginal_fin3
    (Real.log_pos one_lt_two).le
  simpa [zeroEntropyTwo_eq_div_log_two, mul_div_assoc, add_div] using hdiv
end MultipartiteApplications

/-! ### Section 6: Sharpness Witness -/

section SharpnessWitness

/-- Three-qubit maximally mixed density matrix witnessing sharpness (`8 ^ 2 = 4 * 4 * 4` and
`2 * 3 = 2 + 2 + 2`) of the tripartite Quantum Loomis–Whitney inequality. -/
theorem exists_tripartite_loomisWhitney_equality_witness :
    ∃ Γ : Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℂ,
      Γ.IsDensityMatrix ∧ Γ.rank = 8 ∧
      Γ.partialTraceTriAB.rank = 4 ∧ Γ.partialTraceTriAC.rank = 4 ∧
      Γ.partialTraceLeft.rank = 4 ∧
      Γ.rank ^ 2 =
        Γ.partialTraceTriAB.rank * Γ.partialTraceTriAC.rank * Γ.partialTraceLeft.rank ∧
      2 * Γ.zeroEntropyTwo =
        Γ.partialTraceTriAB.zeroEntropyTwo + Γ.partialTraceTriAC.zeroEntropyTwo +
          Γ.partialTraceLeft.zeroEntropyTwo := by
  let Γ : Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℂ :=
    ((Fintype.card (Fin 2 × Fin 2 × Fin 2) : ℝ)⁻¹ : ℝ) •
      (1 : Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℂ)
  have hΓ : Γ.IsDensityMatrix := isDensityMatrix_inv_card_smul_one
  have hcard8 : Fintype.card (Fin 2 × Fin 2 × Fin 2) = 8 := by decide
  have hrank_smul : ∀ {α : Type} [Fintype α] [DecidableEq α] {c : ℝ}, c ≠ 0 →
      (c • (1 : Matrix α α ℂ)).rank = Fintype.card α := by
    intro α _ _ c hc
    refine (Matrix.rank_eq_card_iff_mulVec_injective _).mpr fun u v huv ↦ funext fun i ↦ ?_
    have hi := congr_fun huv i
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, Complex.real_smul] at hi
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hc) hi
  have hΓ_rank : Γ.rank = 8 := by
    simpa [Γ, hcard8] using hrank_smul (α := Fin 2 × Fin 2 × Fin 2) (c := (8 : ℝ)⁻¹) (by norm_num)
  have hAB : Γ.partialTraceTriAB =
      ((4 : ℝ)⁻¹ : ℝ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
    ext ⟨_, _⟩ ⟨_, _⟩
    simp only [Γ, hcard8, partialTraceTriAB_apply, Matrix.smul_apply, Matrix.one_apply,
      Prod.mk.injEq, and_true, Complex.real_smul, Fin.sum_univ_two]
    split_ifs <;> norm_num
  have hAC : Γ.partialTraceTriAC =
      ((4 : ℝ)⁻¹ : ℝ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
    ext ⟨_, _⟩ ⟨_, _⟩
    simp only [Γ, hcard8, partialTraceTriAC_apply, Matrix.smul_apply, Matrix.one_apply,
      Prod.mk.injEq, true_and, Complex.real_smul, Fin.sum_univ_two]
    split_ifs <;> norm_num
  have hBC : Γ.partialTraceLeft =
      ((4 : ℝ)⁻¹ : ℝ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
    ext ⟨_, _⟩ ⟨_, _⟩
    simp only [Γ, hcard8, partialTraceLeft_apply, Matrix.smul_apply, Matrix.one_apply,
      Prod.mk.injEq, true_and, Complex.real_smul, Fin.sum_univ_two]
    split_ifs <;> norm_num
  have hAB_rank : Γ.partialTraceTriAB.rank = 4 := by
    rw [hAB]; exact hrank_smul (c := (4 : ℝ)⁻¹) (by norm_num)
  have hAC_rank : Γ.partialTraceTriAC.rank = 4 := by
    rw [hAC]; exact hrank_smul (c := (4 : ℝ)⁻¹) (by norm_num)
  have hBC_rank : Γ.partialTraceLeft.rank = 4 := by
    rw [hBC]; exact hrank_smul (c := (4 : ℝ)⁻¹) (by norm_num)
  refine ⟨Γ, hΓ, hΓ_rank, hAB_rank, hAC_rank, hBC_rank, ?_, ?_⟩
  · rw [hΓ_rank, hAB_rank, hAC_rank, hBC_rank]; norm_num
  · rw [zeroEntropyTwo_def, zeroEntropyTwo_def, zeroEntropyTwo_def, zeroEntropyTwo_def,
      hΓ_rank, hAB_rank, hAC_rank, hBC_rank]
    have h8 : (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
    have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    simp only [Nat.cast_ofNat]; rw [h8, h4, Real.log_pow, Real.log_pow]
    field_simp [hlog2]; ring
end SharpnessWitness

end Matrix

end

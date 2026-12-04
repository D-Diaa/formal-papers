module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.LinearAlgebra.Matrix.Stochastic

import PaperLib.LinearAlgebra.Matrix.Substochastic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Primitive

/-!
# Block Signed-Splitting Matrices, Combinatorial Primitivity, and Spectral Gap Decay

Reusable spectral, combinatorial, and ergodic theory for block signed-splitting matrices and
row-stochastic matrices on finite index sets, building on
`PaperLib.LinearAlgebra.Matrix.Substochastic` and `TauCeti`'s Perron–Frobenius theory:

1. **Block signed-splitting matrices**: `Matrix.blockSplit P Q := Matrix.fromBlocks P Q P Q` on
   `ι ⊕ ι` (modeling positive/negative signed decompositions `M = P - Q` with nonnegative
   `P, Q` whose sum `P + Q` is row-stochastic), entrywise `simp`/`grind` API, exact power formula
   `(blockSplit P Q) ^ (j + 1) = blockSplit ((P + Q) ^ j * P) ((P + Q) ^ j * Q)`, characteristic
   polynomial factorization `(blockSplit P Q).charpoly = (P + Q).charpoly * X ^ Fintype.card ι`,
   nonzero eigenvalue multiplicity preservation `rootMultiplicity_charpoly_blockSplit`,
   generalized eigenspace equivalence `ker_pow_blockSplit_equiv`, and row-stochasticity transfer
   `blockSplit_mem_rowStochastic`.
2. **Combinatorial primitivity criterion**: `Matrix.isPrimitive_of_min_deg_gt_half`
   (for nonnegative `n × n` matrices whose row and column support sizes exceed `n / 2`, giving
   strictly positive square `(B ^ 2) i j > 0`).
3. **Spectral gap and exponential power decay for row-stochastic matrices**:
   `Matrix.spectral_gap_of_isPrimitive_rowStochastic` (establishing simplicity of `1` as a root of
   `(B.map Complex.ofReal).charpoly` and strict unit-disk confinement `‖μ‖ < 1` for all other
   complex roots `μ ≠ 1`), `Matrix.subdominantSpectralRadius`,
   `Matrix.exists_stationaryVec_of_mem_rowStochastic`,
   `Matrix.exists_stationary_projection_and_pow_bound` (constructing the stationary distribution
   `π` and rank-one projection `P = vecMulVec 1 π` with `P * Q = Q * P = P * P = P`, subdominant
   spectral radius `ρ < 1`, exact power identity `(Q - P) ^ k = Q ^ k - P` for `k ≥ 1`, and
   exponential row-wise `ℓ¹` decay `∑ j, |(Q ^ k - P) i j| ≤ C * r ^ k` for every `r > ρ`), and
   combined corollaries for primitive and block-split stochastic matrices.
4. **Concrete witnesses and sharpness**: explicit low-dimensional witnesses for block
   signed-splitting spectra and generalized eigenspaces, `> n / 2` degree primitivity without
   entrywise positivity, subdominant spectral-gap decay rates, and sharpness counterexamples showing
   necessity of simple unit eigenvalue and strict disk confinement.

## Main declarations

* `Matrix.blockSplit`, `Matrix.blockSplit_def`, `Matrix.blockSplit_apply_inl_inl`,
  `Matrix.blockSplit_apply_inl_inr`, `Matrix.blockSplit_apply_inr_inl`,
  `Matrix.blockSplit_apply_inr_inr`, `Matrix.blockSplit_mul`, `Matrix.blockSplit_pow_succ`,
  `Matrix.charpoly_blockSplit`, `Matrix.rootMultiplicity_charpoly_blockSplit`,
  `Matrix.kerPowBlockSplitEquiv`, `Matrix.ker_pow_blockSplit_equiv`,
  `Matrix.blockSplit_mem_rowStochastic`.
* `Matrix.isPrimitive_of_min_deg_gt_half`.
* `Matrix.spectral_gap_of_isPrimitive_rowStochastic`, `Matrix.subdominantSpectralRadius`,
  `Matrix.subdominantSpectralRadius_def`, `Matrix.subdominantSpectralRadius_nonneg`,
  `Matrix.norm_le_subdominantSpectralRadius`,
  `Matrix.subdominantSpectralRadius_eq_zero_of_card_le_one`,
  `Matrix.exists_mem_erase_norm_eq_subdominantSpectralRadius`,
  `Matrix.subdominantSpectralRadius_lt_one`,
  `Matrix.exists_stationaryVec_of_mem_rowStochastic`,
  `Matrix.existsUnique_stationaryVec_of_mem_rowStochastic_of_rootMultiplicity_eq_one`,
  `Matrix.exists_stationary_projection_and_pow_bound`,
  `Matrix.exists_stationary_projection_and_pow_bound_of_isPrimitive`,
  `Matrix.blockSplit_spectral_gap_and_pow_bound`.
* `Matrix.finTwoSplitP`, `Matrix.finTwoSplitP_def`, `Matrix.finTwoSplitP_apply`,
  `Matrix.finTwoSplitQ`, `Matrix.finTwoSplitQ_def`, `Matrix.finTwoSplitQ_apply`,
  `Matrix.finTwoStochasticWitness`, `Matrix.finTwoStochasticWitness_def`,
  `Matrix.finTwoStochasticWitness_apply`, `Matrix.finTwoSplit_properties`,
  `Matrix.finThreeMinDegGtHalf`, `Matrix.finThreeMinDegGtHalf_def`,
  `Matrix.finThreeMinDegGtHalf_apply`, `Matrix.finThreeMinDegGtHalf_isPrimitive`,
  `Matrix.finTwoStochasticGap_properties`,
  `Matrix.not_exists_rankOne_pow_limit_fin_two_one`, `Matrix.not_disk_fin_two_swap`.
-/

@[expose] public section

open Filter Polynomial
open scoped Matrix Topology NNReal

namespace Matrix

/-! ### 1. Block signed-splitting matrices -/

section BlockSplit

/-- Block signed-splitting matrix `[[P, Q], [P, Q]]` on `ι ⊕ ι` associated with two square
matrices `P, Q : Matrix ι ι R`. -/
def blockSplit {ι R : Type*} (P Q : Matrix ι ι R) : Matrix (ι ⊕ ι) (ι ⊕ ι) R :=
  Matrix.fromBlocks P Q P Q

/-- Definitional unfolding of `Matrix.blockSplit`. -/
theorem blockSplit_def {ι R : Type*} (P Q : Matrix ι ι R) :
    blockSplit P Q = Matrix.fromBlocks P Q P Q := rfl

@[simp, grind =]
theorem blockSplit_apply_inl_inl {ι R : Type*} (P Q : Matrix ι ι R) (i j : ι) :
    blockSplit P Q (Sum.inl i) (Sum.inl j) = P i j := rfl

@[simp, grind =]
theorem blockSplit_apply_inl_inr {ι R : Type*} (P Q : Matrix ι ι R) (i j : ι) :
    blockSplit P Q (Sum.inl i) (Sum.inr j) = Q i j := rfl

@[simp, grind =]
theorem blockSplit_apply_inr_inl {ι R : Type*} (P Q : Matrix ι ι R) (i j : ι) :
    blockSplit P Q (Sum.inr i) (Sum.inl j) = P i j := rfl

@[simp, grind =]
theorem blockSplit_apply_inr_inr {ι R : Type*} (P Q : Matrix ι ι R) (i j : ι) :
    blockSplit P Q (Sum.inr i) (Sum.inr j) = Q i j := rfl

/-- Product of two block signed-splitting matrices collapses along row-block sums. -/
theorem blockSplit_mul {ι R : Type*} [Fintype ι] [NonUnitalNonAssocSemiring R]
    (P₁ Q₁ P₂ Q₂ : Matrix ι ι R) :
    blockSplit P₁ Q₁ * blockSplit P₂ Q₂ = blockSplit ((P₁ + Q₁) * P₂) ((P₁ + Q₁) * Q₂) := by
  simp only [blockSplit, fromBlocks_multiply, add_mul]

/-- Positive natural powers of `blockSplit P Q` satisfy
`(blockSplit P Q) ^ (j + 1) = blockSplit ((P + Q) ^ j * P) ((P + Q) ^ j * Q)`. -/
theorem blockSplit_pow_succ {ι R : Type*} [Fintype ι] [DecidableEq ι] [Semiring R]
    (P Q : Matrix ι ι R) (j : ℕ) :
    (blockSplit P Q) ^ (j + 1) = blockSplit ((P + Q) ^ j * P) ((P + Q) ^ j * Q) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, ih, blockSplit_mul, ← mul_add, ← pow_succ]

/-- Characteristic polynomial factorization for block signed-splitting matrices:
`(blockSplit P Q).charpoly = (P + Q).charpoly * X ^ Fintype.card ι`. -/
theorem charpoly_blockSplit {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (P Q : Matrix ι ι R) :
    (blockSplit P Q).charpoly = (P + Q).charpoly * X ^ Fintype.card ι := by
  let S : (Matrix (ι ⊕ ι) (ι ⊕ ι) R)ˣ :=
    ⟨fromBlocks 1 0 1 1, fromBlocks 1 0 (-1) 1,
      by simp [fromBlocks_multiply], by simp [fromBlocks_multiply]⟩
  have hSinv : S.val⁻¹ = fromBlocks 1 0 (-1) 1 := Matrix.inv_eq_right_inv S.val_inv
  have hconj : S.val⁻¹ * blockSplit P Q * S.val = fromBlocks (P + Q) Q 0 0 := by
    rw [hSinv]
    simp [S, blockSplit, fromBlocks_multiply, add_comm]
  rw [← charpoly_units_conj' S (blockSplit P Q), hconj, charpoly_fromBlocks_zero₂₁, charpoly_zero]

/-- For every nonzero scalar `μ` in a field `K`, the algebraic multiplicity of `μ` in
`blockSplit P Q` equals its algebraic multiplicity in `P + Q`. -/
theorem rootMultiplicity_charpoly_blockSplit {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    (P Q : Matrix ι ι K) (μ : K) (hμ : μ ≠ 0) :
    (blockSplit P Q).charpoly.rootMultiplicity μ = (P + Q).charpoly.rootMultiplicity μ := by
  rw [charpoly_blockSplit, rootMultiplicity_mul
    (mul_ne_zero (Matrix.charpoly_monic (P + Q)).ne_zero (pow_ne_zero _ X_ne_zero))]
  have hroot : ¬ (X ^ Fintype.card ι : K[X]).IsRoot μ := by
    simp [IsRoot.def, hμ]
  rw [rootMultiplicity_eq_zero hroot, add_zero]

private theorem mulVec_blockSplit_sub_smul_elim {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing K] (P Q : Matrix ι ι K) (μ : K) (k : ℕ) (u : ι → K) :
    ((blockSplit P Q - μ • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) K)) ^ k) *ᵥ Sum.elim u u =
      Sum.elim (((P + Q - μ • (1 : Matrix ι ι K)) ^ k) *ᵥ u)
        (((P + Q - μ • (1 : Matrix ι ι K)) ^ k) *ᵥ u) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← mulVec_mulVec, ih, pow_succ', ← mulVec_mulVec]
    set z : ι → K := ((P + Q - μ • (1 : Matrix ι ι K)) ^ k) *ᵥ u
    ext x
    rcases x with i | i <;>
      simp [blockSplit, sub_mulVec, smul_mulVec, fromBlocks_mulVec, add_mulVec]

private theorem mulVec_blockSplit_sub_smul_diff {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing K] (P Q : Matrix ι ι K) (μ : K) (k : ℕ) (w : ι ⊕ ι → K) (i : ι) :
    (((blockSplit P Q - μ • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) K)) ^ k) *ᵥ w) (Sum.inl i) -
      (((blockSplit P Q - μ • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) K)) ^ k) *ᵥ w) (Sum.inr i) =
      (-μ) ^ k * (w (Sum.inl i) - w (Sum.inr i)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← mulVec_mulVec]
    set w' : ι ⊕ ι → K := ((blockSplit P Q - μ • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) K)) ^ k) *ᵥ w
    have hstep :
        ((blockSplit P Q - μ • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) K)) *ᵥ w') (Sum.inl i) -
          ((blockSplit P Q - μ • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) K)) *ᵥ w') (Sum.inr i) =
          (-μ) * (w' (Sum.inl i) - w' (Sum.inr i)) := by
      have hsplit : w' = Sum.elim (w' ∘ Sum.inl) (w' ∘ Sum.inr) := by
        ext x; rcases x with a | a <;> rfl
      conv_lhs => rw [hsplit]
      simp [blockSplit, sub_mulVec, smul_mulVec, fromBlocks_mulVec]
      ring
    rw [hstep, ih, pow_succ']
    ring

/-- Canonical `K`-linear equivalence
`ker ((blockSplit P Q - μ • 1) ^ k) ≃ₗ[K] ker ((P + Q - μ • 1) ^ k)` for any nonzero `μ : K`
and `k : ℕ`, given by `w ↦ w ∘ Sum.inl` with inverse diagonal duplication `u ↦ Sum.elim u u`. -/
def kerPowBlockSplitEquiv {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    (P Q : Matrix ι ι K) (μ : K) (hμ : μ ≠ 0) (k : ℕ) :
    LinearMap.ker (Matrix.mulVecLin ((blockSplit P Q - μ • 1) ^ k)) ≃ₗ[K]
      LinearMap.ker (Matrix.mulVecLin ((P + Q - μ • 1) ^ k)) where
  toFun w := ⟨w.1 ∘ Sum.inl, by
    have hw : ((blockSplit P Q - μ • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) K)) ^ k) *ᵥ w.1 = 0 := w.2
    have heq : w.1 = Sum.elim (w.1 ∘ Sum.inl) (w.1 ∘ Sum.inl) := by
      ext x
      rcases x with i | i
      · rfl
      · have hdiff := mulVec_blockSplit_sub_smul_diff P Q μ k w.1 i
        simp [hw] at hdiff
        exact (sub_eq_zero.mp (hdiff.resolve_left fun h ↦ hμ h.1)).symm
    have hmul := mulVec_blockSplit_sub_smul_elim P Q μ k (w.1 ∘ Sum.inl)
    rw [← heq, hw] at hmul
    change ((P + Q - μ • (1 : Matrix ι ι K)) ^ k) *ᵥ (w.1 ∘ Sum.inl) = 0
    exact funext fun i ↦ (congrFun hmul (Sum.inl i)).symm⟩
  invFun u := ⟨Sum.elim u.1 u.1, by
    have hu : ((P + Q - μ • (1 : Matrix ι ι K)) ^ k) *ᵥ u.1 = 0 := u.2
    change ((blockSplit P Q - μ • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) K)) ^ k) *ᵥ Sum.elim u.1 u.1 = 0
    rw [mulVec_blockSplit_sub_smul_elim, hu]
    ext x; rcases x with i | i <;> rfl⟩
  left_inv w := by
    ext x
    rcases x with i | i
    · rfl
    · have hw : ((blockSplit P Q - μ • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) K)) ^ k) *ᵥ w.1 = 0 := w.2
      have hdiff := mulVec_blockSplit_sub_smul_diff P Q μ k w.1 i
      simp [hw] at hdiff
      exact sub_eq_zero.mp (hdiff.resolve_left fun h ↦ hμ h.1)
  right_inv u := by ext i; rfl
  map_add' w₁ w₂ := rfl
  map_smul' c w := rfl

/-- For every nonzero scalar `μ` in a field `K` and every `k ≥ 1`, the generalized eigenspaces
`ker ((blockSplit P Q - μ • 1) ^ k)` and `ker ((P + Q - μ • 1) ^ k)` are linearly isomorphic. -/
theorem ker_pow_blockSplit_equiv {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    (P Q : Matrix ι ι K) (μ : K) (hμ : μ ≠ 0) (k : ℕ) (_hk : 1 ≤ k) :
    Nonempty
      (LinearMap.ker (Matrix.mulVecLin ((blockSplit P Q - μ • 1) ^ k)) ≃ₗ[K]
        LinearMap.ker (Matrix.mulVecLin ((P + Q - μ • 1) ^ k))) :=
  ⟨kerPowBlockSplitEquiv P Q μ hμ k⟩

/-- If `P` and `Q` are entrywise nonnegative and `P + Q` is row-stochastic, then `blockSplit P Q`
is row-stochastic on `ι ⊕ ι`. -/
theorem blockSplit_mem_rowStochastic {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P Q : Matrix ι ι ℝ} (hP : ∀ i j, 0 ≤ P i j) (hQ : ∀ i j, 0 ≤ Q i j)
    (hPQ : P + Q ∈ rowStochastic ℝ ι) :
    blockSplit P Q ∈ rowStochastic ℝ (ι ⊕ ι) := by
  rw [mem_rowStochastic_iff_sum]
  refine ⟨fun a b ↦ ?_, fun a ↦ ?_⟩
  · rcases a with i | i <;> rcases b with j | j
    · exact hP i j
    · exact hQ i j
    · exact hP i j
    · exact hQ i j
  · rcases a with i | i <;>
      simp only [Fintype.sum_sum_type, blockSplit_apply_inl_inl, blockSplit_apply_inl_inr,
        blockSplit_apply_inr_inl, blockSplit_apply_inr_inr, ← Finset.sum_add_distrib] <;>
      exact sum_row_of_mem_rowStochastic hPQ i

end BlockSplit

/-! ### 2. Combinatorial primitivity criterion for nonnegative real matrices -/

section PrimitivityCriteria

/-- **Half-degree primitivity criterion**: a nonnegative `n × n` real matrix (`n ≥ 1`) whose row
and column support cardinalities all strictly exceed `n / 2` satisfies `(B ^ 2) i j > 0` for all
`i, j` and is therefore primitive. -/
theorem isPrimitive_of_min_deg_gt_half {n : ℕ} (_hn : 1 ≤ n)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB_nonneg : ∀ i j, 0 ≤ B i j)
    (hout : ∀ i : Fin n, n / 2 < (Finset.univ.filter fun j ↦ B i j ≠ 0).card)
    (hin : ∀ j : Fin n, n / 2 < (Finset.univ.filter fun i ↦ B i j ≠ 0).card) :
    B.IsPrimitive := by
  refine ⟨hB_nonneg, 2, by decide, fun i j ↦ ?_⟩
  set S₁ : Finset (Fin n) := Finset.univ.filter fun l ↦ B i l ≠ 0
  set S₂ : Finset (Fin n) := Finset.univ.filter fun l ↦ B l j ≠ 0
  have hcard1 : n / 2 < S₁.card := hout i
  have hcard2 : n / 2 < S₂.card := hin j
  have hunion : (S₁ ∪ S₂).card ≤ n := by
    simpa using Finset.card_le_univ (S₁ ∪ S₂)
  have hinter_pos : 0 < (S₁ ∩ S₂).card := by
    have h := Finset.card_union_add_card_inter S₁ S₂
    omega
  obtain ⟨l₀, hl₀⟩ := Finset.card_pos.mp hinter_pos
  rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_filter] at hl₀
  have hpos1 : 0 < B i l₀ := lt_of_le_of_ne (hB_nonneg i l₀) (Ne.symm hl₀.1.2)
  have hpos2 : 0 < B l₀ j := lt_of_le_of_ne (hB_nonneg l₀ j) (Ne.symm hl₀.2.2)
  rw [sq, Matrix.mul_apply]
  exact Finset.sum_pos' (fun l _ ↦ mul_nonneg (hB_nonneg i l) (hB_nonneg l j))
    ⟨l₀, Finset.mem_univ l₀, mul_pos hpos1 hpos2⟩

end PrimitivityCriteria

/-! ### 3. Spectral gap and exponential power decay for row-stochastic matrices -/

section SpectralGapAndDecay

private theorem rootMultiplicity_map_ofReal (p : ℝ[X]) (a : ℝ) :
    (p.map Complex.ofRealHom).rootMultiplicity (a : ℂ) = p.rootMultiplicity a := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  have hpC : p.map Complex.ofRealHom ≠ 0 := Polynomial.map_ne_zero hp
  refine le_antisymm ?_ ?_
  · refine (Polynomial.le_rootMultiplicity_iff hp).mpr ?_
    have hdvd : ((X - C a) ^ (p.map Complex.ofRealHom).rootMultiplicity (a : ℂ)).map
        Complex.ofRealHom ∣ p.map Complex.ofRealHom := by
      simpa using Polynomial.pow_rootMultiplicity_dvd (p.map Complex.ofRealHom) (a : ℂ)
    exact (Polynomial.map_dvd_map Complex.ofRealHom Complex.ofRealHom.injective
      ((monic_X_sub_C a).pow _)).mp hdvd
  · refine (Polynomial.le_rootMultiplicity_iff hpC).mpr ?_
    have hdvd : ((X - C a) ^ p.rootMultiplicity a).map Complex.ofRealHom ∣
        p.map Complex.ofRealHom :=
      Polynomial.map_dvd Complex.ofRealHom (Polynomial.pow_rootMultiplicity_dvd p a)
    simpa using hdvd

/-- **Spectral gap for primitive row-stochastic matrices**: for any primitive row-stochastic
matrix `B` on a nonempty finite index type `ι`, `1` is a simple root of
`(B.map Complex.ofReal).charpoly` and every other complex root `μ ≠ 1` lies strictly inside the
open unit disk `‖μ‖ < 1`. -/
theorem spectral_gap_of_isPrimitive_rowStochastic
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {B : Matrix ι ι ℝ} (hsto : B ∈ rowStochastic ℝ ι) (hprim : B.IsPrimitive) :
    (B.map Complex.ofReal).charpoly.rootMultiplicity 1 = 1 ∧
      ∀ μ : ℂ, (B.map Complex.ofReal).charpoly.IsRoot μ → μ ≠ 1 → ‖μ‖ < 1 := by
  have hirr : B.IsIrreducible := hprim.isIrreducible
  have h1 : B *ᵥ (fun _ ↦ (1 : ℝ)) = (1 : ℝ) • (fun _ ↦ (1 : ℝ)) := by
    rw [one_smul]
    exact one_vecMul_of_mem_rowStochastic hsto
  refine ⟨?_, fun μ hroot hne ↦ ?_⟩
  · have hrm : B.charpoly.rootMultiplicity (1 : ℝ) = 1 :=
      hirr.rootMultiplicity_charpoly_eq_one (fun _ ↦ zero_lt_one) h1
    have hmap : (B.map Complex.ofReal).charpoly = B.charpoly.map Complex.ofRealHom :=
      Matrix.charpoly_map B Complex.ofRealHom
    rw [hmap, ← Complex.ofReal_one, rootMultiplicity_map_ofReal, hrm]
  · rw [← Matrix.mem_spectrum_iff_isRoot_charpoly] at hroot
    exact hprim.norm_lt_of_mem_spectrum (fun _ ↦ zero_lt_one) h1 hroot (by simpa using hne)

/-- Subdominant spectral radius of a real square matrix `Q`, defined as the supremum of `‖μ‖`
over all complex roots `μ` of `(Q.map Complex.ofReal).charpoly` after erasing one copy of `1`
(defaulting to `0` when the erased root multiset is empty). -/
noncomputable def subdominantSpectralRadius {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) : ℝ :=
  ((((Q.map Complex.ofReal).charpoly.aroots ℂ).erase 1).map nnNorm).sup

theorem subdominantSpectralRadius_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) :
    subdominantSpectralRadius Q =
      ((((Q.map Complex.ofReal).charpoly.aroots ℂ).erase 1).map nnNorm).sup := rfl

theorem subdominantSpectralRadius_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) : 0 ≤ subdominantSpectralRadius Q :=
  NNReal.coe_nonneg _

theorem norm_le_subdominantSpectralRadius {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) {μ : ℂ}
    (hμ : μ ∈ ((Q.map Complex.ofReal).charpoly.aroots ℂ).erase 1) :
    ‖μ‖ ≤ subdominantSpectralRadius Q := by
  rw [subdominantSpectralRadius_def, ← coe_nnNorm, NNReal.coe_le_coe]
  exact Multiset.le_sup (Multiset.mem_map_of_mem nnNorm hμ)

private theorem multiset_sup_eq_toFinset_sup {α : Type*} [DecidableEq α] [LinearOrder α]
    [OrderBot α] (t : Multiset α) : t.sup = t.toFinset.sup id :=
  le_antisymm
    (Multiset.sup_le.mpr fun _ hx ↦ Finset.le_sup (f := id) (Multiset.mem_toFinset.mpr hx))
    (Finset.sup_le fun _ hx ↦ Multiset.le_sup (Multiset.mem_toFinset.mp hx))

theorem subdominantSpectralRadius_eq_zero_of_card_le_one
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {Q : Matrix ι ι ℝ} (hsto : Q ∈ rowStochastic ℝ ι) (hcard : Fintype.card ι ≤ 1) :
    subdominantSpectralRadius Q = 0 := by
  have h1_eig : (Q.map Complex.ofReal) *ᵥ (fun _ ↦ (1 : ℂ)) =
      (1 : ℂ) • (fun _ ↦ (1 : ℂ)) := by
    ext i
    simp only [mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul, mul_one]
    exact_mod_cast sum_row_of_mem_rowStochastic hsto i
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have h1_ne : (fun _ : ι ↦ (1 : ℂ)) ≠ 0 := fun h ↦ one_ne_zero (congrFun h i₀)
  have hroot1 : (Q.map Complex.ofReal).charpoly.IsRoot (1 : ℂ) := by
    rw [← Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
    exact ⟨_, h1_ne, h1_eig⟩
  have h1_mem : (1 : ℂ) ∈ (Q.map Complex.ofReal).charpoly.aroots ℂ :=
    mem_aroots.mpr ⟨(Matrix.charpoly_monic _).ne_zero, hroot1⟩
  have hcard_roots : ((Q.map Complex.ofReal).charpoly.aroots ℂ).card = Fintype.card ι := by
    rw [IsAlgClosed.card_aroots_eq_natDegree (A := ℂ) (B := ℂ),
      Matrix.charpoly_natDegree_eq_dim]
  have herase_card : (((Q.map Complex.ofReal).charpoly.aroots ℂ).erase 1).card = 0 := by
    have hcard1 : Fintype.card ι = 1 := le_antisymm hcard Fintype.card_pos
    rw [Multiset.card_erase_of_mem h1_mem, hcard_roots, hcard1]
    rfl
  have herase_zero : ((Q.map Complex.ofReal).charpoly.aroots ℂ).erase 1 = 0 :=
    Multiset.card_eq_zero.mp herase_card
  simp [subdominantSpectralRadius, herase_zero]

theorem exists_mem_erase_norm_eq_subdominantSpectralRadius
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (hcard : 2 ≤ Fintype.card ι) :
    ∃ μ ∈ ((Q.map Complex.ofReal).charpoly.aroots ℂ).erase 1,
      ‖μ‖ = subdominantSpectralRadius Q := by
  set s : Multiset ℂ := ((Q.map Complex.ofReal).charpoly.aroots ℂ).erase 1
  have hcard_roots : ((Q.map Complex.ofReal).charpoly.aroots ℂ).card = Fintype.card ι := by
    rw [IsAlgClosed.card_aroots_eq_natDegree (A := ℂ) (B := ℂ),
      Matrix.charpoly_natDegree_eq_dim]
  have hs_ne : s ≠ 0 := by
    intro hs0
    by_cases h1 : (1 : ℂ) ∈ (Q.map Complex.ofReal).charpoly.aroots ℂ
    · have hc := Multiset.card_erase_of_mem h1
      change s.card = ((Q.map Complex.ofReal).charpoly.aroots ℂ).card - 1 at hc
      rw [hs0, Multiset.card_zero, hcard_roots] at hc
      omega
    · have heq : s = (Q.map Complex.ofReal).charpoly.aroots ℂ := Multiset.erase_of_notMem h1
      rw [heq] at hs0
      rw [hs0, Multiset.card_zero] at hcard_roots
      omega
  have hfin_ne : (s.map nnNorm).toFinset.Nonempty := by
    rw [Multiset.toFinset_nonempty]
    exact mt Multiset.map_eq_zero.mp hs_ne
  obtain ⟨r, hr_mem, hr_eq⟩ := Finset.exists_mem_eq_sup' hfin_ne id
  rw [Multiset.mem_toFinset, Multiset.mem_map] at hr_mem
  obtain ⟨μ, hμ_mem, rfl⟩ := hr_mem
  refine ⟨μ, hμ_mem, ?_⟩
  rw [subdominantSpectralRadius_def, ← coe_nnNorm]
  congr 1
  rw [multiset_sup_eq_toFinset_sup, ← Finset.sup'_eq_sup hfin_ne id, hr_eq]
  rfl

theorem subdominantSpectralRadius_lt_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ}
    (hmult : (Q.map Complex.ofReal).charpoly.rootMultiplicity 1 = 1)
    (hdisk : ∀ μ : ℂ, (Q.map Complex.ofReal).charpoly.IsRoot μ → μ ≠ 1 → ‖μ‖ < 1) :
    subdominantSpectralRadius Q < 1 := by
  rw [subdominantSpectralRadius_def, ← NNReal.coe_one, NNReal.coe_lt_coe,
    multiset_sup_eq_toFinset_sup, Finset.sup_lt_iff (zero_lt_one : (0 : ℝ≥0) < 1)]
  intro r hr
  rw [Multiset.mem_toFinset, Multiset.mem_map] at hr
  obtain ⟨μ, hμ_erase, rfl⟩ := hr
  have hne1 : μ ≠ 1 := by
    rintro rfl
    have hcount : Multiset.count (1 : ℂ) ((Q.map Complex.ofReal).charpoly.aroots ℂ) ≤ 1 := by
      rw [aroots_def, Algebra.algebraMap_self, Polynomial.map_id, count_roots]
      exact hmult.le
    have hnot : (1 : ℂ) ∉ ((Q.map Complex.ofReal).charpoly.aroots ℂ).erase 1 := by
      rw [← Multiset.count_pos, Multiset.count_erase_self]
      omega
    exact hnot hμ_erase
  have hroot : (Q.map Complex.ofReal).charpoly.IsRoot μ :=
    (mem_aroots.mp (Multiset.mem_of_mem_erase hμ_erase)).2
  exact hdisk μ hroot hne1

/-- Every row-stochastic matrix on a nonempty finite index type admits at least one stationary
probability distribution `π` (`∀ i, 0 ≤ π i`, `∑ i, π i = 1`, `π ᵥ* Q = π`). -/
theorem exists_stationaryVec_of_mem_rowStochastic
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {Q : Matrix ι ι ℝ} (hsto : Q ∈ rowStochastic ℝ ι) :
    ∃ π : ι → ℝ, (∀ i, 0 ≤ π i) ∧ (∑ i, π i = 1) ∧ π ᵥ* Q = π := by
  let A : ℕ → Matrix ι ι ℝ := fun N ↦ ((N + 1 : ℝ)⁻¹) • ∑ k ∈ Finset.range (N + 1), Q ^ k
  have hpow_sto : ∀ k : ℕ, Q ^ k ∈ rowStochastic ℝ ι := fun k ↦ pow_mem hsto k
  have hA_nonneg : ∀ N i j, 0 ≤ A N i j := fun N i j ↦ by
    simp only [A, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun k _ ↦ nonneg_of_mem_rowStochastic (hpow_sto k))
  have hA_le_one : ∀ N i j, A N i j ≤ 1 := fun N i j ↦ by
    simp only [A, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    have hsum_le : ∑ k ∈ Finset.range (N + 1), (Q ^ k) i j ≤ (N + 1 : ℝ) := by
      calc ∑ k ∈ Finset.range (N + 1), (Q ^ k) i j
          ≤ ∑ _k ∈ Finset.range (N + 1), (1 : ℝ) :=
            Finset.sum_le_sum fun k _ ↦ le_one_of_mem_rowStochastic (hpow_sto k)
        _ = (N + 1 : ℝ) := by simp
    calc (N + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (N + 1), (Q ^ k) i j
        ≤ (N + 1 : ℝ)⁻¹ * (N + 1 : ℝ) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)
  have hA_rowSum : ∀ N i, ∑ j, A N i j = 1 := fun N i ↦ by
    simp only [A, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [sum_row_of_mem_rowStochastic (hpow_sto _), Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one]
    rw [Nat.cast_add, Nat.cast_one]
    exact inv_mul_cancel₀ (by positivity)
  let f : ℕ → (ι × ι → ℝ) := fun N p ↦ A N p.1 p.2
  let K : Set (ι × ι → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1
  have hK_compact : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hf_mem : ∀ N, f N ∈ K := fun N p _ ↦ ⟨hA_nonneg N p.1 p.2, hA_le_one N p.1 p.2⟩
  obtain ⟨g, _, φ, _, hlim⟩ := hK_compact.tendsto_subseq hf_mem
  let P : Matrix ι ι ℝ := fun i j ↦ g (i, j)
  have hP_lim : ∀ i j, Tendsto (fun m ↦ A (φ m) i j) atTop (𝓝 (P i j)) := fun i j ↦
    (tendsto_pi_nhds.mp hlim) (i, j)
  have hP_nonneg : ∀ i j, 0 ≤ P i j := fun i j ↦
    ge_of_tendsto (hP_lim i j) (Eventually.of_forall fun m ↦ hA_nonneg (φ m) i j)
  have hP_rowSum : ∀ i, ∑ j, P i j = 1 := fun i ↦ by
    have hconst : Tendsto (fun m : ℕ ↦ ∑ j : ι, A (φ m) i j) atTop (𝓝 1) := by
      simp [hA_rowSum]
    exact tendsto_nhds_unique (tendsto_finsetSum Finset.univ fun j _ ↦ hP_lim i j) hconst
  have hdiff_mat : ∀ N : ℕ, A N * Q - A N = (N + 1 : ℝ)⁻¹ • (Q ^ (N + 1) - Q ^ 0) := fun N ↦ by
    have h1 : A N * Q = (N + 1 : ℝ)⁻¹ • ∑ k ∈ Finset.range (N + 1), Q ^ (k + 1) := by
      simp only [A, smul_mul_assoc, Finset.sum_mul, ← pow_succ]
    have h2 : A N = (N + 1 : ℝ)⁻¹ • ∑ k ∈ Finset.range (N + 1), Q ^ k := rfl
    rw [h1, h2, ← smul_sub, ← Finset.sum_sub_distrib,
      Finset.sum_range_sub (fun k : ℕ ↦ Q ^ k) (N + 1)]
  have hdiff_eq : ∀ N i j, (A N * Q - A N) i j =
      (N + 1 : ℝ)⁻¹ * ((Q ^ (N + 1)) i j - (Q ^ 0) i j) := fun N i j ↦ by
    simpa using congrFun (congrFun (hdiff_mat N) i) j
  have hdiff_lim : ∀ i j, Tendsto (fun N : ℕ ↦ (A N * Q - A N) i j) atTop (𝓝 0) := fun i j ↦ by
    simp_rw [hdiff_eq]
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (g := fun N : ℕ ↦ 2 * (N + 1 : ℝ)⁻¹)
      (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) ?_
    · rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.norm_eq_abs]
      have hle2 : |(Q ^ (N + 1)) i j - (Q ^ 0) i j| ≤ 2 := by
        have h1 : |(Q ^ (N + 1)) i j| ≤ 1 := abs_le.mpr
          ⟨by linarith [nonneg_of_mem_rowStochastic (hpow_sto (N + 1)) (i := i) (j := j)],
            le_one_of_mem_rowStochastic (hpow_sto (N + 1))⟩
        have h0 : |(Q ^ 0) i j| ≤ 1 := abs_le.mpr
          ⟨by linarith [nonneg_of_mem_rowStochastic (hpow_sto 0) (i := i) (j := j)],
            le_one_of_mem_rowStochastic (hpow_sto 0)⟩
        linarith [abs_sub ((Q ^ (N + 1)) i j) ((Q ^ 0) i j)]
      calc (N + 1 : ℝ)⁻¹ * |(Q ^ (N + 1)) i j - (Q ^ 0) i j|
          ≤ (N + 1 : ℝ)⁻¹ * 2 := mul_le_mul_of_nonneg_left hle2 (by positivity)
        _ = 2 * (N + 1 : ℝ)⁻¹ := mul_comm _ _
    · simpa using (tendsto_inv_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).const_mul (2 : ℝ)
  have hPQ : P * Q = P := by
    ext i j
    have h1 : Tendsto (fun m ↦ (A (φ m) * Q - A (φ m)) i j) atTop (𝓝 ((P * Q - P) i j)) := by
      simp only [Matrix.sub_apply, Matrix.mul_apply]
      exact (tendsto_finsetSum Finset.univ fun l _ ↦
        (hP_lim i l).mul_const (Q l j)).sub (hP_lim i j)
    have h2 : Tendsto (fun m ↦ (A (φ m) * Q - A (φ m)) i j) atTop (𝓝 0) :=
      (hdiff_lim i j).comp ‹StrictMono φ›.tendsto_atTop
    exact sub_eq_zero.mp (tendsto_nhds_unique h1 h2)
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine ⟨fun j ↦ P i₀ j, fun j ↦ hP_nonneg i₀ j, hP_rowSum i₀, ?_⟩
  ext j
  simpa [vecMul, dotProduct, Matrix.mul_apply] using congrFun (congrFun hPQ i₀) j

private theorem charpoly_eq_of_stationaryVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} (hsto : Q ∈ rowStochastic ℝ ι)
    {π : ι → ℝ} (hπ_sum : ∑ i, π i = 1) (hπQ : π ᵥ* Q = π) :
    ∃ (W : Submodule ℂ (ι → ℂ)) (f : Module.End ℂ W),
      (∀ x : ι → ℂ, x ∈ W ↔ (fun i ↦ (π i : ℂ)) ⬝ᵥ x = 0) ∧
      (∀ w : W, (f w).1 = Q.map Complex.ofReal *ᵥ w.1) ∧
      (Q.map Complex.ofReal).charpoly = (X - 1) * f.charpoly ∧
      ((Q - vecMulVec (fun _ ↦ (1 : ℝ)) π).map Complex.ofReal).charpoly = X * f.charpoly := by
  let Q_C : Matrix ι ι ℂ := Q.map Complex.ofReal
  let P_C : Matrix ι ι ℂ := (vecMulVec (fun _ ↦ (1 : ℝ)) π).map Complex.ofReal
  let π_C : ι → ℂ := fun i ↦ (π i : ℂ)
  let one_C : ι → ℂ := fun _ ↦ 1
  have hπ1 : π_C ⬝ᵥ one_C = 1 := by
    simp only [dotProduct, π_C, one_C, mul_one]
    exact_mod_cast hπ_sum
  have hQ1 : Q_C *ᵥ one_C = one_C := by
    ext i
    simp only [mulVec, dotProduct, Q_C, one_C, Matrix.map_apply, mul_one]
    exact_mod_cast sum_row_of_mem_rowStochastic hsto i
  have hπQ_C : π_C ᵥ* Q_C = π_C := by
    ext j
    simp only [vecMul, dotProduct, Q_C, π_C, Matrix.map_apply]
    exact_mod_cast congrFun hπQ j
  have hPx : ∀ x : ι → ℂ, P_C *ᵥ x = (π_C ⬝ᵥ x) • one_C := fun x ↦ by
    ext i
    simp only [mulVec, dotProduct, P_C, Matrix.map_apply, vecMulVec_apply, one_mul,
      Pi.smul_apply, smul_eq_mul, one_C, mul_one, π_C, mul_comm]
  let φ_sum : (ι → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun x ↦ π_C ⬝ᵥ x
      map_add' := fun x y ↦ dotProduct_add π_C x y
      map_smul' := fun c x ↦ dotProduct_smul c π_C x }
  let W : Submodule ℂ (ι → ℂ) := LinearMap.ker φ_sum
  let e : (ℂ × W) ≃ₗ[ℂ] (ι → ℂ) :=
    { toFun := fun p ↦ p.1 • one_C + p.2.1
      invFun := fun x ↦ (φ_sum x, ⟨x - φ_sum x • one_C, by
        rw [LinearMap.mem_ker, map_sub, map_smul]
        change φ_sum x - φ_sum x * (π_C ⬝ᵥ one_C) = 0
        rw [hπ1, mul_one, sub_self]⟩)
      map_add' := fun p₁ p₂ ↦ by simp [add_smul]; abel
      map_smul' := fun c p ↦ by simp [smul_add, smul_smul]
      left_inv := fun ⟨c, ⟨w, hw⟩⟩ ↦ by
        rw [LinearMap.mem_ker] at hw
        have hφ : φ_sum (c • one_C + w) = c := by
          rw [map_add, map_smul, hw, add_zero]
          change c * (π_C ⬝ᵥ one_C) = c
          rw [hπ1, mul_one]
        ext
        · exact hφ
        · simp [hφ]
      right_inv := fun x ↦ by simp }
  let Q_W : W →ₗ[ℂ] W :=
    { toFun := fun w ↦ ⟨Q_C *ᵥ w.1, by
        rw [LinearMap.mem_ker]
        change π_C ⬝ᵥ (Q_C *ᵥ w.1) = 0
        rw [dotProduct_mulVec, hπQ_C]
        exact LinearMap.mem_ker.mp w.2⟩
      map_add' := fun w₁ w₂ ↦ Subtype.ext (mulVec_add Q_C w₁.1 w₂.1)
      map_smul' := fun c w ↦ Subtype.ext (mulVec_smul Q_C c w.1) }
  have he_apply : ∀ (c : ℂ) (w : W), e.symm.symm (c, w) = c • one_C + w.1 := fun _ _ ↦ rfl
  have he_symm_fst : ∀ x : ι → ℂ, (e.symm x).1 = φ_sum x := fun _ ↦ rfl
  have he_symm_snd : ∀ x : ι → ℂ, (e.symm x).2.1 = x - φ_sum x • one_C := fun _ ↦ rfl
  have hφ_one : φ_sum one_C = 1 := hπ1
  have hφ_W : ∀ w : W, φ_sum w.1 = 0 := fun w ↦ LinearMap.mem_ker.mp w.2
  have hφ_QW : ∀ w : W, φ_sum (Q_C *ᵥ w.1) = 0 := fun w ↦ by
    change π_C ⬝ᵥ (Q_C *ᵥ w.1) = 0
    rw [dotProduct_mulVec, hπQ_C]
    exact hφ_W w
  have hconj_Q : e.symm.conj Q_C.mulVecLin = LinearMap.prodMap LinearMap.id Q_W := by
    refine LinearMap.ext fun ⟨c, w⟩ ↦ Prod.ext ?_ (Subtype.ext ?_)
    · rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.coe_coe, Matrix.mulVecLin_apply, he_apply, he_symm_fst, mulVec_add,
        mulVec_smul, hQ1, map_add, map_smul, hφ_one, hφ_QW, smul_eq_mul, mul_one, add_zero]
      rfl
    · rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.coe_coe, Matrix.mulVecLin_apply, he_apply, he_symm_snd, mulVec_add,
        mulVec_smul, hQ1, map_add, map_smul, hφ_one, hφ_QW, smul_eq_mul, mul_one, add_zero]
      change c • one_C + Q_C *ᵥ w.1 - c • one_C = Q_C *ᵥ w.1
      abel
  have hQP_vec : ∀ (c : ℂ) (w : W), (Q_C - P_C) *ᵥ (c • one_C + w.1) = Q_C *ᵥ w.1 := by
    intro c w
    have hw0 : π_C ⬝ᵥ w.1 = 0 := hφ_W w
    rw [sub_mulVec, mulVec_add, mulVec_smul, mulVec_add, mulVec_smul, hQ1, hPx, hPx, hπ1, hw0,
      one_smul, zero_smul, add_zero]
    abel
  have hconj_QP : e.symm.conj (Q_C - P_C).mulVecLin =
      LinearMap.prodMap (0 : ℂ →ₗ[ℂ] ℂ) Q_W := by
    refine LinearMap.ext fun ⟨c, w⟩ ↦ Prod.ext ?_ (Subtype.ext ?_)
    · rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.coe_coe, Matrix.mulVecLin_apply, he_apply, hQP_vec, he_symm_fst, hφ_QW]
      rfl
    · rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.coe_coe, Matrix.mulVecLin_apply, he_apply, hQP_vec, he_symm_snd, hφ_QW,
        zero_smul, sub_zero]
      rfl
  refine ⟨W, Q_W, fun _ ↦ Iff.rfl, fun _ ↦ rfl, ?_, ?_⟩
  · rw [← Matrix.charpoly_mulVecLin Q_C, ← e.symm.charpoly_conj Q_C.mulVecLin, hconj_Q,
      LinearMap.charpoly_prodMap]
    have hid : (LinearMap.id : ℂ →ₗ[ℂ] ℂ).charpoly = X - 1 := by
      change (1 : ℂ →ₗ[ℂ] ℂ).charpoly = X - 1
      rw [LinearMap.charpoly_one]
      simp
    rw [hid]
  · have hmap_sub : (Q - vecMulVec (fun _ ↦ (1 : ℝ)) π).map Complex.ofReal = Q_C - P_C := by
      ext i j; simp [Q_C, P_C]
    rw [hmap_sub, ← Matrix.charpoly_mulVecLin (Q_C - P_C),
      ← e.symm.charpoly_conj (Q_C - P_C).mulVecLin, hconj_QP, LinearMap.charpoly_prodMap]
    have hzero : (0 : ℂ →ₗ[ℂ] ℂ).charpoly = X := by
      rw [LinearMap.charpoly_zero]
      simp
    rw [hzero]

private theorem not_isRoot_one_of_charpoly_eq {p q : ℂ[X]} (hq : q ≠ 0)
    (hpq : p = (X - 1) * q) (hmult : p.rootMultiplicity 1 = 1) : ¬ q.IsRoot 1 := by
  intro hroot1
  have hrm1 : 1 ≤ q.rootMultiplicity 1 := (Polynomial.rootMultiplicity_pos hq).mpr hroot1
  have hX1 : (X - 1 : ℂ[X]) = X - C 1 := by simp
  have hrm_prod :
      p.rootMultiplicity 1 = (X - 1 : ℂ[X]).rootMultiplicity 1 + q.rootMultiplicity 1 := by
    rw [hpq, hX1, rootMultiplicity_mul (mul_ne_zero (X_sub_C_ne_zero 1) hq)]
  rw [hX1, rootMultiplicity_X_sub_C] at hrm_prod
  simp at hrm_prod
  omega

/-- **Spectral gap, stationary projection, and exponential decay**: if `Q` is a row-stochastic
matrix on a nonempty finite index type `ι` such that `1` is a simple root of
`(Q.map Complex.ofReal).charpoly` and every other complex root `μ ≠ 1` satisfies `‖μ‖ < 1`, then
there exists a stationary probability distribution `π` such that `P = vecMulVec (fun _ ↦ 1) π`
satisfies `P * Q = P`, `Q * P = P`, `P * P = P`, `(Q - P) ^ k = Q ^ k - P` for all `k ≥ 1`,
`0 ≤ ρ < 1` where `ρ = subdominantSpectralRadius Q`, and for every `r > ρ` there exists `C > 0`
such that `∑ j, |(Q ^ k - P) i j| ≤ C * r ^ k` for all `k : ℕ` and `i : ι`. -/
theorem exists_stationary_projection_and_pow_bound
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {Q : Matrix ι ι ℝ} (hsto : Q ∈ rowStochastic ℝ ι)
    (hmult : (Q.map Complex.ofReal).charpoly.rootMultiplicity 1 = 1)
    (hdisk : ∀ μ : ℂ, (Q.map Complex.ofReal).charpoly.IsRoot μ → μ ≠ 1 → ‖μ‖ < 1) :
    ∃ π : ι → ℝ,
      (∀ i, 0 ≤ π i) ∧ (∑ i, π i = 1) ∧ π ᵥ* Q = π ∧
      let P : Matrix ι ι ℝ := vecMulVec (fun _ ↦ 1) π
      let ρ : ℝ := subdominantSpectralRadius Q
      P * Q = P ∧ Q * P = P ∧ P * P = P ∧
      0 ≤ ρ ∧ ρ < 1 ∧
      (∀ μ ∈ ((Q.map Complex.ofReal).charpoly.aroots ℂ).erase 1, ‖μ‖ ≤ ρ) ∧
      (∀ k : ℕ, 1 ≤ k → (Q - P) ^ k = Q ^ k - P) ∧
      (∀ r : ℝ, ρ < r → ∃ C : ℝ, 0 < C ∧
        ∀ (k : ℕ) (i : ι), ∑ j : ι, |(Q ^ k - P) i j| ≤ C * r ^ k) := by
  obtain ⟨π, hπ_nonneg, hπ_sum, hπQ⟩ := exists_stationaryVec_of_mem_rowStochastic hsto
  refine ⟨π, hπ_nonneg, hπ_sum, hπQ, ?_⟩
  dsimp only
  set P : Matrix ι ι ℝ := vecMulVec (fun _ ↦ 1) π
  set ρ : ℝ := subdominantSpectralRadius Q
  have hPQ : P * Q = P := by
    ext i j
    simpa [P, Matrix.mul_apply, vecMulVec_apply, vecMul, dotProduct] using congrFun hπQ j
  have hQP : Q * P = P := by
    ext i j
    simp [P, Matrix.mul_apply, vecMulVec_apply, ← Finset.sum_mul,
      sum_row_of_mem_rowStochastic hsto i]
  have hPP : P * P = P := by
    ext i j
    simp [P, Matrix.mul_apply, vecMulVec_apply, ← Finset.sum_mul, hπ_sum]
  have hQpowP : ∀ m : ℕ, Q ^ m * P = P := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, mul_assoc, hQP, ih]
  have hsub_pow : ∀ k : ℕ, 1 ≤ k → (Q - P) ^ k = Q ^ k - P := fun k hk ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    clear hk
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ih]
      calc (Q ^ (m + 1) - P) * (Q - P)
          = Q ^ (m + 1) * Q - Q ^ (m + 1) * P - P * Q + P * P := by noncomm_ring
        _ = Q ^ (m + 1 + 1) - P := by rw [← pow_succ, hQpowP (m + 1), hPQ, hPP]; abel
  have hρ_nonneg : 0 ≤ ρ := subdominantSpectralRadius_nonneg Q
  have hρ_lt_one : ρ < 1 := subdominantSpectralRadius_lt_one hmult hdisk
  have hρ_mem : ∀ μ ∈ ((Q.map Complex.ofReal).charpoly.aroots ℂ).erase 1, ‖μ‖ ≤ ρ :=
    fun μ hμ ↦ norm_le_subdominantSpectralRadius Q hμ
  refine ⟨hPQ, hQP, hPP, hρ_nonneg, hρ_lt_one, hρ_mem, hsub_pow, fun r hr ↦ ?_⟩
  obtain ⟨W, Q_W, _, _, hQ_char, hQP_char⟩ := charpoly_eq_of_stationaryVec hsto hπ_sum hπQ
  have hQW_not_one : ¬ Q_W.charpoly.IsRoot (1 : ℂ) :=
    not_isRoot_one_of_charpoly_eq (LinearMap.charpoly_monic Q_W).ne_zero hQ_char hmult
  have hspec_le : ∀ μ ∈ spectrum ℂ ((Q - P).map Complex.ofReal), ‖μ‖ ≤ ρ := by
    intro μ hμ
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hQP_char, IsRoot.def, eval_mul, eval_X,
      mul_eq_zero] at hμ
    rcases hμ with rfl | hrootW
    · simpa using hρ_nonneg
    · have hne1 : μ ≠ 1 := fun h ↦ hQW_not_one (h ▸ hrootW)
      have hrootQ : (Q.map Complex.ofReal).charpoly.IsRoot μ := by
        rw [hQ_char, IsRoot.def, eval_mul, hrootW, mul_zero]
      have hmemQ : μ ∈ (Q.map Complex.ofReal).charpoly.aroots ℂ :=
        mem_aroots.mpr ⟨(Matrix.charpoly_monic _).ne_zero, hrootQ⟩
      exact hρ_mem μ ((Multiset.mem_erase_of_ne hne1).mpr hmemQ)
  let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix ι ι ℂ) := Matrix.linftyOpNormedAlgebra
  have hspecRad : spectralRadius ℂ ((Q - P).map Complex.ofReal) ≤ ENNReal.ofReal ρ := by
    rw [spectralRadius_eq_of_unital]
    refine iSup₂_le fun μ hμ ↦ ?_
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (hspec_le μ hμ)
  have hgelfand_lt : gelfandRadius ((Q - P).map Complex.ofReal) < r := by
    have hle : gelfandRadius ((Q - P).map Complex.ofReal) ≤ ρ := by
      rw [← ENNReal.ofReal_le_ofReal_iff hρ_nonneg, ← spectrum.spectralRadius_eq_gelfandRadius]
      exact hspecRad
    exact lt_of_le_of_lt hle hr
  obtain ⟨C₀, hC₀, hbound⟩ :=
    norm_pow_le_mul_pow_of_gelfandRadius_lt ((Q - P).map Complex.ofReal) hgelfand_lt
  have hmap_pow : ∀ k : ℕ, ((Q - P).map Complex.ofReal) ^ k = ((Q - P) ^ k).map Complex.ofReal :=
    fun k ↦ (Matrix.map_pow (Q - P) Complex.ofRealHom k).symm
  have hrow_pow : ∀ (k : ℕ) (i : ι), ∑ j : ι, |((Q - P) ^ k) i j| ≤ C₀ * r ^ k := by
    intro k i
    have hsum_eq : ∑ j : ι, |((Q - P) ^ k) i j| =
        ((∑ j : ι, ‖((Q - P).map Complex.ofReal ^ k) i j‖₊ : ℝ≥0) : ℝ) := by
      rw [NNReal.coe_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hmap_pow k, coe_nnNorm, Matrix.map_apply, Complex.norm_real, Real.norm_eq_abs]
    have hsup : ((∑ j : ι, ‖((Q - P).map Complex.ofReal ^ k) i j‖₊ : ℝ≥0) : ℝ) ≤
        ‖((Q - P).map Complex.ofReal) ^ k‖ := by
      rw [Matrix.linfty_opNorm_def, NNReal.coe_le_coe]
      exact Finset.le_sup (f := fun x : ι ↦ ∑ j : ι, ‖((Q - P).map Complex.ofReal ^ k) x j‖₊)
        (Finset.mem_univ i)
    exact (hsum_eq ▸ hsup).trans (hbound k)
  let C₁ : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i : ι ↦ ∑ j : ι, |(1 - P) i j|
  refine ⟨max C₀ C₁, lt_of_lt_of_le hC₀ (le_max_left _ _), fun k i ↦ ?_⟩
  cases k with
  | zero =>
    have h0 : ∑ j : ι, |(Q ^ 0 - P) i j| ≤ C₁ := by
      rw [pow_zero]
      exact Finset.le_sup' (fun x : ι ↦ ∑ j : ι, |(1 - P) x j|) (Finset.mem_univ i)
    simpa using h0.trans (le_max_right C₀ C₁)
  | succ m =>
    have hr_nonneg : 0 ≤ r := le_trans hρ_nonneg hr.le
    rw [← hsub_pow (m + 1) (Nat.succ_pos m)]
    exact (hrow_pow (m + 1) i).trans
      (mul_le_mul_of_nonneg_right (le_max_left C₀ C₁) (pow_nonneg hr_nonneg _))

/-- Uniqueness of the stationary probability vector when `1` is a simple root of
`(Q.map Complex.ofReal).charpoly`. -/
theorem existsUnique_stationaryVec_of_mem_rowStochastic_of_rootMultiplicity_eq_one
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {Q : Matrix ι ι ℝ} (hsto : Q ∈ rowStochastic ℝ ι)
    (hmult : (Q.map Complex.ofReal).charpoly.rootMultiplicity 1 = 1) :
    ∃! π : ι → ℝ, (∀ i, 0 ≤ π i) ∧ (∑ i, π i = 1) ∧ π ᵥ* Q = π := by
  obtain ⟨π, hπ_nonneg, hπ_sum, hπQ⟩ := exists_stationaryVec_of_mem_rowStochastic hsto
  refine ⟨π, ⟨hπ_nonneg, hπ_sum, hπQ⟩, fun π' ⟨_, hπ'_sum, hπ'Q⟩ ↦ ?_⟩
  obtain ⟨W, Q_W, hmemW_iff, hQW_apply, hQ_char, _⟩ :=
    charpoly_eq_of_stationaryVec hsto hπ_sum hπQ
  have hQW_not_one : ¬ Q_W.charpoly.IsRoot (1 : ℂ) :=
    not_isRoot_one_of_charpoly_eq (LinearMap.charpoly_monic Q_W).ne_zero hQ_char hmult
  have hinj : Function.Injective (Q_W - (LinearMap.id : W →ₗ[ℂ] W)) := by
    rw [← LinearMap.ker_eq_bot]
    by_contra hne
    have heig : Q_W.HasEigenvalue (1 : ℂ) := by
      rw [Module.End.hasEigenvalue_iff, Module.End.eigenspace_def, one_smul]
      exact hne
    exact hQW_not_one ((Module.End.hasEigenvalue_iff_isRoot_charpoly Q_W 1).mp heig)
  have hsurj : Function.Surjective (Q_W - (LinearMap.id : W →ₗ[ℂ] W)) :=
    (LinearMap.injective_iff_surjective (f := Q_W - (LinearMap.id : W →ₗ[ℂ] W))).mp hinj
  let Q_C : Matrix ι ι ℂ := Q.map Complex.ofReal
  let π_C : ι → ℂ := fun i ↦ (π i : ℂ)
  let π'_C : ι → ℂ := fun i ↦ (π' i : ℂ)
  let one_C : ι → ℂ := fun _ ↦ 1
  have hdiff_real : (π' - π) ᵥ* Q = π' - π := by
    rw [sub_vecMul, hπ'Q, hπQ]
  have hdiff_left : (π'_C - π_C) ᵥ* Q_C = π'_C - π_C := by
    ext j
    simp only [vecMul, dotProduct, Pi.sub_apply, Q_C, π_C, π'_C, Matrix.map_apply]
    exact_mod_cast congrFun hdiff_real j
  have hdiff_sum : (π'_C - π_C) ⬝ᵥ one_C = 0 := by
    simp only [dotProduct, Pi.sub_apply, one_C, mul_one, π_C, π'_C]
    exact_mod_cast (by simp [Finset.sum_sub_distrib, hπ'_sum, hπ_sum] :
      ∑ i, (π' i - π i) = 0)
  ext j
  have hmemW : Pi.single j (1 : ℂ) - (π_C ⬝ᵥ Pi.single j (1 : ℂ)) • one_C ∈ W := by
    rw [hmemW_iff]
    have hπ1 : π_C ⬝ᵥ one_C = 1 := by
      simp only [dotProduct, π_C, one_C, mul_one]; exact_mod_cast hπ_sum
    rw [dotProduct_sub, dotProduct_smul, hπ1, smul_eq_mul, mul_one, sub_self]
  obtain ⟨y, hy⟩ := hsurj ⟨_, hmemW⟩
  have hy_vec : Q_C *ᵥ y.1 - y.1 =
      Pi.single j (1 : ℂ) - (π_C ⬝ᵥ Pi.single j (1 : ℂ)) • one_C := by
    have hcongr := congrArg Subtype.val hy
    simpa [hQW_apply] using hcongr
  have hpair : (π'_C - π_C) ⬝ᵥ Pi.single j (1 : ℂ) = 0 := by
    calc (π'_C - π_C) ⬝ᵥ Pi.single j (1 : ℂ)
        = (π'_C - π_C) ⬝ᵥ (Pi.single j (1 : ℂ) - (π_C ⬝ᵥ Pi.single j (1 : ℂ)) • one_C) := by
          rw [dotProduct_sub, dotProduct_smul, hdiff_sum, smul_zero, sub_zero]
      _ = (π'_C - π_C) ⬝ᵥ (Q_C *ᵥ y.1 - y.1) := by rw [← hy_vec]
      _ = ((π'_C - π_C) ᵥ* Q_C) ⬝ᵥ y.1 - (π'_C - π_C) ⬝ᵥ y.1 := by
          rw [dotProduct_sub, dotProduct_mulVec]
      _ = 0 := by rw [hdiff_left, sub_self]
  simp only [dotProduct, Pi.sub_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sub_eq_zero, π'_C, π_C,
    Complex.ofReal_inj] at hpair
  exact hpair

/-- Combined spectral gap, stationary projection, and exponential decay theorem for any primitive
row-stochastic matrix `Q` on a nonempty finite index type `ι`. -/
theorem exists_stationary_projection_and_pow_bound_of_isPrimitive
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {Q : Matrix ι ι ℝ} (hsto : Q ∈ rowStochastic ℝ ι) (hprim : Q.IsPrimitive) :
    ∃ π : ι → ℝ,
      (∀ i, 0 ≤ π i) ∧ (∑ i, π i = 1) ∧ π ᵥ* Q = π ∧
      let P : Matrix ι ι ℝ := vecMulVec (fun _ ↦ 1) π
      let ρ : ℝ := subdominantSpectralRadius Q
      P * Q = P ∧ Q * P = P ∧ P * P = P ∧
      0 ≤ ρ ∧ ρ < 1 ∧
      (∀ μ ∈ ((Q.map Complex.ofReal).charpoly.aroots ℂ).erase 1, ‖μ‖ ≤ ρ) ∧
      (∀ k : ℕ, 1 ≤ k → (Q - P) ^ k = Q ^ k - P) ∧
      (∀ r : ℝ, ρ < r → ∃ C : ℝ, 0 < C ∧
        ∀ (k : ℕ) (i : ι), ∑ j : ι, |(Q ^ k - P) i j| ≤ C * r ^ k) :=
  let ⟨hmult, hdisk⟩ := spectral_gap_of_isPrimitive_rowStochastic hsto hprim
  exists_stationary_projection_and_pow_bound hsto hmult hdisk

/-- Combined spectral gap and exponential convergence theorem for a block signed-splitting matrix
`blockSplit P Q` when `P, Q ≥ 0` and `P + Q` is primitive and row-stochastic. -/
theorem blockSplit_spectral_gap_and_pow_bound
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {P Q : Matrix ι ι ℝ} (hP : ∀ i j, 0 ≤ P i j) (hQ : ∀ i j, 0 ≤ Q i j)
    (hsto : P + Q ∈ rowStochastic ℝ ι) (hprim : (P + Q).IsPrimitive) :
    subdominantSpectralRadius (blockSplit P Q) = subdominantSpectralRadius (P + Q) ∧
      ∃ π : ι ⊕ ι → ℝ,
        (∀ a, 0 ≤ π a) ∧ (∑ a, π a = 1) ∧ π ᵥ* blockSplit P Q = π ∧
        let Proj : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := vecMulVec (fun _ ↦ 1) π
        let ρ : ℝ := subdominantSpectralRadius (P + Q)
        Proj * blockSplit P Q = Proj ∧ blockSplit P Q * Proj = Proj ∧ Proj * Proj = Proj ∧
        0 ≤ ρ ∧ ρ < 1 ∧
        (∀ k : ℕ, 1 ≤ k → (blockSplit P Q - Proj) ^ k = blockSplit P Q ^ k - Proj) ∧
        (∀ r : ℝ, ρ < r → ∃ C : ℝ, 0 < C ∧
          ∀ (k : ℕ) (a : ι ⊕ ι), ∑ b : ι ⊕ ι, |(blockSplit P Q ^ k - Proj) a b| ≤ C * r ^ k) := by
  obtain ⟨hmult_add, hdisk_add⟩ := spectral_gap_of_isPrimitive_rowStochastic hsto hprim
  have hmap_split : (blockSplit P Q).map Complex.ofReal =
      blockSplit (P.map Complex.ofReal) (Q.map Complex.ofReal) := by
    ext a b; rcases a with i | i <;> rcases b with j | j <;> rfl
  have hmap_add : (P + Q).map Complex.ofReal = P.map Complex.ofReal + Q.map Complex.ofReal := by
    ext i j; simp
  have hmult_split : ((blockSplit P Q).map Complex.ofReal).charpoly.rootMultiplicity 1 = 1 := by
    rw [hmap_split, rootMultiplicity_charpoly_blockSplit _ _ 1 one_ne_zero, ← hmap_add]
    exact hmult_add
  have hdisk_split : ∀ μ : ℂ, ((blockSplit P Q).map Complex.ofReal).charpoly.IsRoot μ →
      μ ≠ 1 → ‖μ‖ < 1 := by
    intro μ hroot hne1
    rw [hmap_split, charpoly_blockSplit, IsRoot.def, eval_mul, eval_pow, eval_X, mul_eq_zero]
      at hroot
    rcases hroot with hroot_add | hpow
    · rw [← hmap_add] at hroot_add
      exact hdisk_add μ hroot_add hne1
    · rw [pow_eq_zero_iff Fintype.card_ne_zero] at hpow
      simp [hpow]
  have hρ_eq : subdominantSpectralRadius (blockSplit P Q) = subdominantSpectralRadius (P + Q) := by
    rw [subdominantSpectralRadius_def, subdominantSpectralRadius_def, hmap_split,
      charpoly_blockSplit, ← hmap_add]
    have hne_mul : ((P + Q).map Complex.ofReal).charpoly * X ^ Fintype.card ι ≠ 0 :=
      mul_ne_zero (Matrix.charpoly_monic _).ne_zero (pow_ne_zero _ X_ne_zero)
    have h1_root : ((P + Q).map Complex.ofReal).charpoly.IsRoot (1 : ℂ) := by
      rw [← Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
      obtain ⟨i₀⟩ := ‹Nonempty ι›
      refine ⟨fun _ ↦ 1, fun h ↦ one_ne_zero (congrFun h i₀), ?_⟩
      ext i
      simp only [mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul, mul_one]
      exact_mod_cast sum_row_of_mem_rowStochastic hsto i
    rw [aroots_mul hne_mul, aroots_pow, aroots_X, Multiset.erase_add_left_pos _
      (mem_aroots.mpr ⟨(Matrix.charpoly_monic _).ne_zero, h1_root⟩),
      Multiset.map_add, Multiset.sup_add]
    have hzero : (Multiset.map nnNorm (Fintype.card ι • ({0} : Multiset ℂ))).sup = 0 :=
      le_antisymm (Multiset.sup_le.mpr fun _ hx ↦ by
        rw [Multiset.nsmul_singleton, Multiset.mem_map] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        rw [(Multiset.mem_replicate.mp hy).2, nnNorm_zero]) bot_le
    rw [hzero, ← bot_eq_zero, sup_bot_eq]
  obtain ⟨π, hπ_nonneg, hπ_sum, hπQ, hPQ, hQP, hPP, hρ_nonneg, hρ_lt_one, _, hsub_pow, hbound⟩ :=
    exists_stationary_projection_and_pow_bound (blockSplit_mem_rowStochastic hP hQ hsto)
      hmult_split hdisk_split
  rw [hρ_eq] at hρ_nonneg hρ_lt_one hbound
  exact ⟨hρ_eq, π, hπ_nonneg, hπ_sum, hπQ, hPQ, hQP, hPP, hρ_nonneg, hρ_lt_one, hsub_pow, hbound⟩

end SpectralGapAndDecay

/-! ### 4. Concrete witnesses and sharpness counterexamples -/

section Witnesses

/-- First nonnegative block `P` of a `2 × 2` block signed-splitting witness. -/
noncomputable def finTwoSplitP : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(1 / 4 : ℝ), 1 / 2], ![1 / 8, 1 / 4]]

theorem finTwoSplitP_def :
    finTwoSplitP = Matrix.of ![![(1 / 4 : ℝ), 1 / 2], ![1 / 8, 1 / 4]] := rfl

@[simp]
theorem finTwoSplitP_apply (i j : Fin 2) :
    finTwoSplitP i j = ![![(1 / 4 : ℝ), 1 / 2], ![1 / 8, 1 / 4]] i j := rfl

/-- Second nonnegative block `Q` of a `2 × 2` block signed-splitting witness with `P + Q`
row-stochastic (`[[1/2, 1/2], [1/4, 3/4]]`). -/
noncomputable def finTwoSplitQ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(1 / 4 : ℝ), 0], ![1 / 8, 1 / 2]]

theorem finTwoSplitQ_def :
    finTwoSplitQ = Matrix.of ![![(1 / 4 : ℝ), 0], ![1 / 8, 1 / 2]] := rfl

@[simp]
theorem finTwoSplitQ_apply (i j : Fin 2) :
    finTwoSplitQ i j = ![![(1 / 4 : ℝ), 0], ![1 / 8, 1 / 2]] i j := rfl

/-- Asymmetric primitive row-stochastic `2 × 2` matrix `[[1/2, 1/2], [1/4, 3/4]]` with
eigenvalues `1` and `1 / 4` and stationary distribution `![1/3, 2/3]`. -/
noncomputable def finTwoStochasticWitness : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(1 / 2 : ℝ), 1 / 2], ![1 / 4, 3 / 4]]

theorem finTwoStochasticWitness_def :
    finTwoStochasticWitness = Matrix.of ![![(1 / 2 : ℝ), 1 / 2], ![1 / 4, 3 / 4]] := rfl

@[simp]
theorem finTwoStochasticWitness_apply (i j : Fin 2) :
    finTwoStochasticWitness i j = ![![(1 / 2 : ℝ), 1 / 2], ![1 / 4, 3 / 4]] i j := rfl

private theorem finTwoStochasticWitness_sto_and_prim :
    finTwoStochasticWitness ∈ rowStochastic ℝ (Fin 2) ∧
      finTwoStochasticWitness.IsPrimitive := by
  have hnn : ∀ i j : Fin 2, 0 ≤ finTwoStochasticWitness i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp
    norm_num
  have hsto : finTwoStochasticWitness ∈ rowStochastic ℝ (Fin 2) :=
    mem_rowStochastic_iff_sum.mpr ⟨hnn, fun i ↦ by
      fin_cases i <;> simp [Fin.sum_univ_two] <;> norm_num⟩
  have hpos : ∀ i j : Fin 2, 0 < finTwoStochasticWitness i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp
  have hirr : finTwoStochasticWitness.IsIrreducible :=
    (isIrreducible_iff_forall_hasAccess hnn).mpr fun i j ↦
      ⟨1, le_rfl, by simpa using hpos i j⟩
  exact ⟨hsto, isPrimitive_of_isIrreducible_of_pos_diag hirr ⟨0, hpos 0 0⟩⟩

private theorem charpoly_finTwoStochasticWitness :
    finTwoStochasticWitness.charpoly = (X - C (1 : ℝ)) * (X - C (1 / 4 : ℝ)) := by
  rw [Matrix.charpoly_fin_two]
  have htr : finTwoStochasticWitness.trace = 5 / 4 := by
    simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, finTwoStochasticWitness_apply]
    norm_num
  have hdet : finTwoStochasticWitness.det = 1 / 4 := by
    simp only [Matrix.det_fin_two, finTwoStochasticWitness_apply]
    norm_num
  rw [htr, hdet]
  have h54 : C (5 / 4 : ℝ) = C (1 : ℝ) + C (1 / 4 : ℝ) := by
    rw [← map_add]; norm_num
  have h14 : C (1 / 4 : ℝ) = C (1 : ℝ) * C (1 / 4 : ℝ) := by
    rw [← map_mul]; norm_num
  rw [h54]
  conv_lhs => rhs; rw [h14]
  ring

private theorem subdominantSpectralRadius_finTwoStochasticWitness :
    subdominantSpectralRadius finTwoStochasticWitness = 1 / 4 := by
  have hmap : (finTwoStochasticWitness.map Complex.ofReal).charpoly =
      finTwoStochasticWitness.charpoly.map Complex.ofRealHom :=
    Matrix.charpoly_map finTwoStochasticWitness Complex.ofRealHom
  have hchar_C : (finTwoStochasticWitness.map Complex.ofReal).charpoly =
      (X - C (1 : ℂ)) * (X - C (1 / 4 : ℂ)) := by
    rw [hmap, charpoly_finTwoStochasticWitness]
    simp
  have haroots : (finTwoStochasticWitness.map Complex.ofReal).charpoly.aroots ℂ =
      {(1 : ℂ), (1 / 4 : ℂ)} := by
    rw [hchar_C, aroots_mul (mul_ne_zero (X_sub_C_ne_zero 1) (X_sub_C_ne_zero _)),
      aroots_X_sub_C, aroots_X_sub_C]
    rfl
  rw [subdominantSpectralRadius_def, haroots]
  have herase : ({(1 : ℂ), (1 / 4 : ℂ)} : Multiset ℂ).erase 1 = {(1 / 4 : ℂ)} :=
    Multiset.erase_cons_head (1 : ℂ) {(1 / 4 : ℂ)}
  rw [herase]
  simp

/-- Complete witness for `blockSplit finTwoSplitP finTwoSplitQ`: row-stochasticity on
`Fin 2 ⊕ Fin 2`, exact characteristic polynomial factorization `(P + Q).charpoly * X ^ 2`,
eigenvalue multiplicity agreement at `1` and `1 / 4`, generalized eigenspace equivalence at
`μ = 1`, and subdominant spectral radius `1 / 4`. -/
theorem finTwoSplit_properties :
    blockSplit finTwoSplitP finTwoSplitQ ∈ rowStochastic ℝ (Fin 2 ⊕ Fin 2) ∧
      (blockSplit finTwoSplitP finTwoSplitQ).charpoly =
        (finTwoSplitP + finTwoSplitQ).charpoly * X ^ 2 ∧
      (blockSplit finTwoSplitP finTwoSplitQ).charpoly.rootMultiplicity 1 = 1 ∧
      (blockSplit finTwoSplitP finTwoSplitQ).charpoly.rootMultiplicity (1 / 4 : ℝ) = 1 ∧
      Nonempty
        (LinearMap.ker (Matrix.mulVecLin ((blockSplit finTwoSplitP finTwoSplitQ - 1) ^ 2)) ≃ₗ[ℝ]
          LinearMap.ker (Matrix.mulVecLin ((finTwoSplitP + finTwoSplitQ - 1) ^ 2))) ∧
      subdominantSpectralRadius (blockSplit finTwoSplitP finTwoSplitQ) = 1 / 4 := by
  have hP : ∀ i j : Fin 2, 0 ≤ finTwoSplitP i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp
  have hQ : ∀ i j : Fin 2, 0 ≤ finTwoSplitQ i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp
  have hadd : finTwoSplitP + finTwoSplitQ = finTwoStochasticWitness := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hsto_add : finTwoSplitP + finTwoSplitQ ∈ rowStochastic ℝ (Fin 2) := by
    rw [hadd]; exact finTwoStochasticWitness_sto_and_prim.1
  have hprim_add : (finTwoSplitP + finTwoSplitQ).IsPrimitive := by
    rw [hadd]; exact finTwoStochasticWitness_sto_and_prim.2
  have hchar_add : (finTwoSplitP + finTwoSplitQ).charpoly =
      (X - C (1 : ℝ)) * (X - C (1 / 4 : ℝ)) := by
    rw [hadd, charpoly_finTwoStochasticWitness]
  have hrm1_add : (finTwoSplitP + finTwoSplitQ).charpoly.rootMultiplicity 1 = 1 := by
    rw [hchar_add, rootMultiplicity_mul (mul_ne_zero (X_sub_C_ne_zero 1) (X_sub_C_ne_zero _))]
    simp only [rootMultiplicity_X_sub_C]
    norm_num
  have hrm4_add : (finTwoSplitP + finTwoSplitQ).charpoly.rootMultiplicity (1 / 4 : ℝ) = 1 := by
    rw [hchar_add, rootMultiplicity_mul (mul_ne_zero (X_sub_C_ne_zero 1) (X_sub_C_ne_zero _))]
    simp only [rootMultiplicity_X_sub_C]
    norm_num
  have hker := ker_pow_blockSplit_equiv finTwoSplitP finTwoSplitQ (1 : ℝ) one_ne_zero 2 (by decide)
  rw [one_smul, one_smul] at hker
  have hsub_eq :=
    (blockSplit_spectral_gap_and_pow_bound hP hQ hsto_add hprim_add).1
  exact ⟨blockSplit_mem_rowStochastic hP hQ hsto_add,
    by simpa using charpoly_blockSplit finTwoSplitP finTwoSplitQ,
    by rw [rootMultiplicity_charpoly_blockSplit _ _ 1 one_ne_zero, hrm1_add],
    by rw [rootMultiplicity_charpoly_blockSplit _ _ (1 / 4 : ℝ) (by norm_num), hrm4_add],
    hker, hsub_eq.trans (by rw [hadd, subdominantSpectralRadius_finTwoStochasticWitness])⟩

/-- Nonnegative `3 × 3` matrix with zero diagonal (`3 / 2 = 1 < 2` nonzero entries per row and
column), witnessing `isPrimitive_of_min_deg_gt_half`. -/
noncomputable def finThreeMinDegGtHalf : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![(0 : ℝ), 1 / 2, 1 / 2], ![1 / 2, 0, 1 / 2], ![1 / 2, 1 / 2, 0]]

theorem finThreeMinDegGtHalf_def :
    finThreeMinDegGtHalf =
      Matrix.of ![![(0 : ℝ), 1 / 2, 1 / 2], ![1 / 2, 0, 1 / 2], ![1 / 2, 1 / 2, 0]] := rfl

@[simp]
theorem finThreeMinDegGtHalf_apply (i j : Fin 3) :
    finThreeMinDegGtHalf i j =
      ![![(0 : ℝ), 1 / 2, 1 / 2], ![1 / 2, 0, 1 / 2], ![1 / 2, 1 / 2, 0]] i j := rfl

private theorem two_le_filter_card {α : Type*} [Fintype α]
    (p : α → Prop) [DecidablePred p] {a b : α} (hab : a ≠ b) (ha : p a) (hb : p b) :
    2 ≤ (Finset.univ.filter p).card := by
  classical
  have hsub : ({a, b} : Finset α) ⊆ Finset.univ.filter p := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩
  simpa [Finset.card_pair hab] using Finset.card_le_card hsub

/-- `finThreeMinDegGtHalf` has zero diagonal entries, yet is row-stochastic and primitive via
`isPrimitive_of_min_deg_gt_half`. -/
theorem finThreeMinDegGtHalf_isPrimitive :
    (∀ i : Fin 3, finThreeMinDegGtHalf i i = 0) ∧
      finThreeMinDegGtHalf ∈ rowStochastic ℝ (Fin 3) ∧
      finThreeMinDegGtHalf.IsPrimitive := by
  have hnn : ∀ i j : Fin 3, 0 ≤ finThreeMinDegGtHalf i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [finThreeMinDegGtHalf]
  have hsto : finThreeMinDegGtHalf ∈ rowStochastic ℝ (Fin 3) :=
    mem_rowStochastic_iff_sum.mpr ⟨hnn, fun i ↦ by
      fin_cases i <;> norm_num [finThreeMinDegGtHalf, Fin.sum_univ_three]⟩
  have hout : ∀ i : Fin 3,
      3 / 2 < (Finset.univ.filter fun j ↦ finThreeMinDegGtHalf i j ≠ 0).card := by
    intro i
    have h2 : 2 ≤ (Finset.univ.filter fun j ↦ finThreeMinDegGtHalf i j ≠ 0).card := by
      fin_cases i
      · exact two_le_filter_card _ (a := (1 : Fin 3)) (b := 2) (by decide)
          (by norm_num [finThreeMinDegGtHalf]) (by norm_num [finThreeMinDegGtHalf])
      · exact two_le_filter_card _ (a := (0 : Fin 3)) (b := 2) (by decide)
          (by norm_num [finThreeMinDegGtHalf]) (by norm_num [finThreeMinDegGtHalf])
      · exact two_le_filter_card _ (a := (0 : Fin 3)) (b := 1) (by decide)
          (by norm_num [finThreeMinDegGtHalf]) (by norm_num [finThreeMinDegGtHalf])
    omega
  have hin : ∀ j : Fin 3,
      3 / 2 < (Finset.univ.filter fun i ↦ finThreeMinDegGtHalf i j ≠ 0).card := by
    intro j
    have hsymm : ∀ i : Fin 3, finThreeMinDegGtHalf i j = finThreeMinDegGtHalf j i := fun i ↦ by
      fin_cases i <;> fin_cases j <;> rfl
    simpa only [hsymm] using hout j
  exact ⟨fun i ↦ by fin_cases i <;> norm_num [finThreeMinDegGtHalf], hsto,
    isPrimitive_of_min_deg_gt_half (by decide) hnn hout hin⟩

/-- Concrete spectral gap and midpoint decay witness on `Fin 2`: for `finTwoStochasticWitness`, the
stationary distribution is `![1/3, 2/3]`, `subdominantSpectralRadius = 1 / 4`, and for `r = 5 / 8`
(with `1 / 4 < 5 / 8`) there is `C > 0` with `∑ j, |(Q ^ k - P) i j| ≤ C * (5 / 8) ^ k`. -/
theorem finTwoStochasticGap_properties :
    subdominantSpectralRadius finTwoStochasticWitness = 1 / 4 ∧
      ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ) (i : Fin 2),
        ∑ j : Fin 2,
          |((finTwoStochasticWitness ^ k -
            vecMulVec (fun _ : Fin 2 ↦ (1 : ℝ)) ![(1 / 3 : ℝ), 2 / 3]) :
            Matrix (Fin 2) (Fin 2) ℝ) i j| ≤
          C * (5 / 8 : ℝ) ^ k := by
  have hsto := finTwoStochasticWitness_sto_and_prim.1
  have hprim := finTwoStochasticWitness_sto_and_prim.2
  obtain ⟨hmult, hdisk⟩ := spectral_gap_of_isPrimitive_rowStochastic hsto hprim
  obtain ⟨π, hπ_pos, hπ_sum, hπQ, _, _, _, _, _, _, _, hbound⟩ :=
    exists_stationary_projection_and_pow_bound hsto hmult hdisk
  have huniq : π = ![(1 / 3 : ℝ), 2 / 3] := by
    have hπ'_pos : ∀ i : Fin 2, 0 ≤ (![(1 / 3 : ℝ), 2 / 3] : Fin 2 → ℝ) i := fun i ↦ by
      fin_cases i <;> norm_num
    have hπ'_sum : ∑ i : Fin 2, (![(1 / 3 : ℝ), 2 / 3] : Fin 2 → ℝ) i = 1 := by
      norm_num [Fin.sum_univ_two]
    have hπ'Q : ![(1 / 3 : ℝ), 2 / 3] ᵥ* finTwoStochasticWitness = ![(1 / 3 : ℝ), 2 / 3] := by
      ext j; fin_cases j <;>
        simp only [vecMul, dotProduct, Fin.sum_univ_two, finTwoStochasticWitness_apply] <;>
        norm_num
    obtain ⟨π₀, _, hunique⟩ :=
      existsUnique_stationaryVec_of_mem_rowStochastic_of_rootMultiplicity_eq_one hsto hmult
    exact (hunique π ⟨hπ_pos, hπ_sum, hπQ⟩).trans
      (hunique ![(1 / 3 : ℝ), 2 / 3] ⟨hπ'_pos, hπ'_sum, hπ'Q⟩).symm
  refine ⟨subdominantSpectralRadius_finTwoStochasticWitness, ?_⟩
  rw [subdominantSpectralRadius_finTwoStochasticWitness] at hbound
  obtain ⟨C, hC, hCbound⟩ := hbound (5 / 8 : ℝ) (by norm_num)
  refine ⟨C, hC, fun k i ↦ ?_⟩
  simpa [huniq] using hCbound k i

/-- Sharpness witness for `hmult`: the `2 × 2` identity matrix is row-stochastic, yet
`((1 : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofReal).charpoly.rootMultiplicity 1 = 2 ≠ 1`,
and for every `π : Fin 2 → ℝ`, `C : ℝ`, and `r ∈ [0, 1)`, some row of `1 ^ k - vecMulVec 1 π`
eventually exceeds `C * r ^ k`. -/
theorem not_exists_rankOne_pow_limit_fin_two_one :
    (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ rowStochastic ℝ (Fin 2) ∧
      ((1 : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofReal).charpoly.rootMultiplicity 1 = 2 ∧
      ∀ (π : Fin 2 → ℝ) (C r : ℝ), 0 ≤ r → r < 1 → ∃ (k : ℕ) (i : Fin 2),
        C * r ^ k < ∑ j : Fin 2,
          |((1 : Matrix (Fin 2) (Fin 2) ℝ) ^ k - vecMulVec (fun _ : Fin 2 ↦ (1 : ℝ)) π) i j| := by
  refine ⟨(rowStochastic ℝ (Fin 2)).one_mem, ?_, ?_⟩
  · have hmap : ((1 : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofReal) =
        (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    have hX1 : (X - 1 : ℂ[X]) = X - C 1 := by simp
    rw [hmap, Matrix.charpoly_one, Fintype.card_fin, hX1, rootMultiplicity_X_sub_C_pow]
  · intro π C r hr0 hr1
    have hlim : Tendsto (fun k : ℕ ↦ C * r ^ k) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul C
    obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
    have hge : (1 / 2 : ℝ) ≤ |1 - π 0| ∨ (1 / 2 : ℝ) ≤ |π 0| := by
      by_cases h : (1 / 2 : ℝ) ≤ |π 0|
      · exact Or.inr h
      · left
        have hlt : |π 0| < 1 / 2 := lt_of_not_ge h
        have h1 : π 0 < 1 / 2 := (abs_lt.mp hlt).2
        rw [abs_of_pos (by linarith)]
        linarith
    rcases hge with h0 | h1
    · refine ⟨k, 0, lt_of_lt_of_le hk ?_⟩
      rw [Fin.sum_univ_two]
      have h00 : |((1 : Matrix (Fin 2) (Fin 2) ℝ) ^ k -
          vecMulVec (fun _ : Fin 2 ↦ (1 : ℝ)) π) 0 0| = |1 - π 0| := by
        simp [vecMulVec_apply]
      linarith [h00, abs_nonneg (((1 : Matrix (Fin 2) (Fin 2) ℝ) ^ k -
        vecMulVec (fun _ : Fin 2 ↦ (1 : ℝ)) π) 0 1)]
    · refine ⟨k, 1, lt_of_lt_of_le hk ?_⟩
      rw [Fin.sum_univ_two]
      have h10 : |((1 : Matrix (Fin 2) (Fin 2) ℝ) ^ k -
          vecMulVec (fun _ : Fin 2 ↦ (1 : ℝ)) π) 1 0| = |π 0| := by
        simp [Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), vecMulVec_apply]
      linarith [h10, abs_nonneg (((1 : Matrix (Fin 2) (Fin 2) ℝ) ^ k -
        vecMulVec (fun _ : Fin 2 ↦ (1 : ℝ)) π) 1 1)]

/-- Sharpness witness for `hdisk`: the `2 × 2` coordinate-swap permutation matrix is
row-stochastic with simple eigenvalue `1`, yet admits the unit-modulus eigenvalue `-1 ≠ 1` and
alternating powers. -/
theorem not_disk_fin_two_swap :
    let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 1], ![1, 0]]
    S ∈ rowStochastic ℝ (Fin 2) ∧
      (S.map Complex.ofReal).charpoly.rootMultiplicity 1 = 1 ∧
      (S.map Complex.ofReal).charpoly.IsRoot (-1 : ℂ) ∧
      (-1 : ℂ) ≠ 1 ∧ ‖(-1 : ℂ)‖ = 1 := by
  intro S
  have hsto : S ∈ rowStochastic ℝ (Fin 2) :=
    mem_rowStochastic_iff_sum.mpr
      ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [S],
       fun i ↦ by fin_cases i <;> norm_num [S, Fin.sum_univ_two]⟩
  have hchar : (S.map Complex.ofReal).charpoly = (X - C (1 : ℂ)) * (X + 1) := by
    rw [Matrix.charpoly_fin_two]
    have htr : (S.map Complex.ofReal).trace = 0 := by
      simp [S, Matrix.trace, Fin.sum_univ_two]
    have hdet : (S.map Complex.ofReal).det = -1 := by
      simp [S, Matrix.det_fin_two]
    rw [htr, hdet]
    simp
    ring
  have hrm : (S.map Complex.ofReal).charpoly.rootMultiplicity 1 = 1 := by
    have hne : (X - C (1 : ℂ)) * (X + 1) ≠ 0 :=
      mul_ne_zero (X_sub_C_ne_zero 1) (by simpa using X_sub_C_ne_zero (-1 : ℂ))
    rw [hchar, rootMultiplicity_mul hne, rootMultiplicity_X_sub_C,
      rootMultiplicity_eq_zero (by simp [IsRoot.def])]
    simp
  have hroot : (S.map Complex.ofReal).charpoly.IsRoot (-1 : ℂ) := by
    rw [hchar, IsRoot.def]
    simp
  exact ⟨hsto, hrm, hroot, by norm_num, by simp⟩

end Witnesses

end Matrix

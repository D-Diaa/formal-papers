module

public import PaperLib.Probability.MarkovChain.FundamentalMatrix
public import PaperLib.Probability.MarkovGame.Basic
public import Mathlib.Data.Matrix.Block

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# $\mathbb{Z}/2\mathbb{Z}$-Symmetric Block Markov Chains and Antisymmetric Value Reductions

This module develops finite-state Markov chain and discounted/average-reward reduction theory for
$\mathbb{Z}/2\mathbb{Z}$-symmetric $2 \times 2$ block transition matrices on $S_0 \oplus S_0$,
where swapping the two copies of $S_0$ acts as an involution commuting with the transition kernel:

1. **Symmetric block matrices and parity decomposition**: `Matrix.blockSymMatrix P₀₀ P₀₁` is the
   $2 \times 2$ block matrix `Matrix.fromBlocks P₀₀ P₀₁ P₀₁ P₀₀` on $S_0 \oplus S_0$, paired with
   antisymmetric vectors `Matrix.antiVec v = Sum.elim v (-v)` and symmetric vectors
   `Matrix.symVec v = Sum.elim v v`, together with the block stochasticity characterization
   `Matrix.isStochasticMatrix_blockSymMatrix_iff`.
2. **Mode decoupling and power contraction**: `Matrix.blockSymMatrix` acts diagonally on the parity
   modes, sending `antiVec v` to `antiVec ((P₀₀ - P₀₁) *ᵥ v)` and `symVec v` to
   `symVec ((P₀₀ + P₀₁) *ᵥ v)`. For nonnegative blocks `P₀₀, P₀₁ ≥ 0`, every power satisfies the
   entrywise domination `|((P₀₀ - P₀₁) ^ t) i j| ≤ ((P₀₀ + P₀₁) ^ t) i j`, yielding row-$\ell^1$
   and supremum-norm contraction bounds when `blockSymMatrix P₀₀ P₀₁` is row-stochastic.
3. **Invertibility of `1 - P₀₀ + P₀₁`, unichain symmetrization, and Bellman reductions**: we
   establish Neumann-series invertibility and `HasSum` convergence for `1 - M` whenever some
   positive power `M ^ k` has row-$\ell^1$ norms strictly below `1`, specialize to `P₀₀ - P₀₁`,
   and prove that when `P = blockSymMatrix P₀₀ P₀₁` is unichain (`P.IsUnichain`), its unique
   stationary distribution is $\mathbb{Z}/2\mathbb{Z}$-invariant (`hP.stationary (Sum.swap x) =
   hP.stationary x`), annihilates every antisymmetric vector (`hP.stationary ⬝ᵥ antiVec v = 0`,
   `hP.stationaryMatrix *ᵥ antiVec v = 0`), and forces `IsUnit (1 - P₀₀ + P₀₁)`. Under
   invertibility of `1 - P₀₀ + P₀₁`, inclusive and exclusive antisymmetric Bellman equations reduce
   exactly to `(1 - P₀₀ + P₀₁)⁻¹ *ᵥ r₀` and `(1 - P₀₀ + P₀₁)⁻¹ *ᵥ ((P₀₀ - P₀₁) *ᵥ r₀)`.
4. **Infinite-horizon partial-sum, Cesàro, and discounted convergence**: under `P.IsUnichain`, we
   identify `hP.deviationMatrix *ᵥ antiVec r₀ = antiVec ((1 - P₀₀ + P₀₁)⁻¹ *ᵥ r₀)` and derive
   ordinary partial-sum convergence under closed-class aperiodicity, unconditional Cesàro
   convergence, and discounted Neumann resolvent identities for `0 ≤ γ < 1`.
5. **Non-vacuity and sharpness witnesses on `Fin 1`**: `not_isUnit_one_sub_add_finOne_diag` shows
   stochasticity alone does not ensure `IsUnit (1 - P₀₀ + P₀₁)`, `isUnit_one_sub_add_finOne_swap`
   shows strict power contraction is not necessary for invertibility, and
   `isUnichain_finOne_aperiodic_witness` constructs an explicit aperiodic unichain block matrix
   exhibiting closed-class aperiodicity and partial-sum convergence.

## Main declarations

* `Matrix.blockSymMatrix`, `Matrix.antiVec`, `Matrix.symVec`,
  `Matrix.isStochasticMatrix_blockSymMatrix_iff`.
* `Matrix.blockSymMatrix_mulVec_antiVec`, `Matrix.blockSymMatrix_mulVec_symVec`,
  `Matrix.one_sub_blockSymMatrix_mulVec_antiVec`, `Matrix.blockSymMatrix_mul`,
  `Matrix.blockSymMatrix_pow_mulVec_antiVec`.
* `Matrix.abs_sub_pow_entry_le_add_pow`, `Matrix.sum_abs_sub_pow_le_one`,
  `Matrix.norm_sub_pow_mulVec_le`.
* `Matrix.isUnit_one_sub_of_pow_sum_lt_one`, `Matrix.isUnit_one_sub_add_of_pow_sum_lt_one`,
  `Matrix.hasSum_sub_pow_mulVec_of_pow_sum_lt_one`,
  `Matrix.IsUnichain.stationary_swap_eq`, `Matrix.IsUnichain.stationary_dotProduct_antiVec`,
  `Matrix.IsUnichain.stationaryMatrix_mulVec_antiVec`,
  `Matrix.IsUnichain.isUnit_one_sub_add_of_blockSymMatrix`.
* `Matrix.one_sub_blockSymMatrix_mulVec_eq_antiVec_iff`,
  `Matrix.blockSymMatrix_mulVec_add_antiVec_iff`, `Matrix.inv_mulVec_sub_mulVec_eq`,
  `Matrix.inv_mulVec_sub_mulVec_apply_of_eq_zero`,
  `Matrix.IsUnichain.deviationMatrix_mulVec_antiVec`,
  `Matrix.IsUnichain.tendsto_sum_blockSymMatrix_pow_mulVec_antiVec_of_isAperiodic_on_closedClass`,
  `Matrix.IsUnichain.tendsto_cesaro_sum_blockSymMatrix_pow_mulVec_antiVec`,
  `Matrix.one_sub_smul_blockSymMatrix_inv_mulVec_antiVec`.
* `Matrix.not_isUnit_one_sub_add_finOne_diag`, `Matrix.isUnit_one_sub_add_finOne_swap`,
  `Matrix.isUnichain_finOne_aperiodic_witness`.
-/

@[expose] public section

open Filter ProbabilityTheory
open scoped BigOperators Matrix Topology

namespace Matrix

/-! ### 1. Block-symmetric matrices, parity vectors, and stochasticity -/

section Definitions

variable {S₀ : Type*}

/-- The $\mathbb{Z}/2\mathbb{Z}$-symmetric $2 \times 2$ block matrix
$\begin{pmatrix} P_{00} & P_{01} \\ P_{01} & P_{00} \end{pmatrix}$ on $S_0 \oplus S_0$. -/
def blockSymMatrix (P₀₀ P₀₁ : Matrix S₀ S₀ ℝ) : Matrix (S₀ ⊕ S₀) (S₀ ⊕ S₀) ℝ :=
  Matrix.fromBlocks P₀₀ P₀₁ P₀₁ P₀₀

/-- Definitional equality for `Matrix.blockSymMatrix`. -/
lemma blockSymMatrix_def (P₀₀ P₀₁ : Matrix S₀ S₀ ℝ) :
    blockSymMatrix P₀₀ P₀₁ = Matrix.fromBlocks P₀₀ P₀₁ P₀₁ P₀₀ :=
  rfl

/-- General entrywise evaluation for `Matrix.blockSymMatrix`. -/
lemma blockSymMatrix_apply (P₀₀ P₀₁ : Matrix S₀ S₀ ℝ) (x y : S₀ ⊕ S₀) :
    blockSymMatrix P₀₀ P₀₁ x y = Matrix.fromBlocks P₀₀ P₀₁ P₀₁ P₀₀ x y :=
  rfl

/-- Top-left block evaluation for `Matrix.blockSymMatrix`. -/
@[simp, grind =]
lemma blockSymMatrix_apply_inl_inl (P₀₀ P₀₁ : Matrix S₀ S₀ ℝ) (i j : S₀) :
    blockSymMatrix P₀₀ P₀₁ (Sum.inl i) (Sum.inl j) = P₀₀ i j :=
  rfl

/-- Top-right block evaluation for `Matrix.blockSymMatrix`. -/
@[simp, grind =]
lemma blockSymMatrix_apply_inl_inr (P₀₀ P₀₁ : Matrix S₀ S₀ ℝ) (i j : S₀) :
    blockSymMatrix P₀₀ P₀₁ (Sum.inl i) (Sum.inr j) = P₀₁ i j :=
  rfl

/-- Bottom-left block evaluation for `Matrix.blockSymMatrix`. -/
@[simp, grind =]
lemma blockSymMatrix_apply_inr_inl (P₀₀ P₀₁ : Matrix S₀ S₀ ℝ) (i j : S₀) :
    blockSymMatrix P₀₀ P₀₁ (Sum.inr i) (Sum.inl j) = P₀₁ i j :=
  rfl

/-- Bottom-right block evaluation for `Matrix.blockSymMatrix`. -/
@[simp, grind =]
lemma blockSymMatrix_apply_inr_inr (P₀₀ P₀₁ : Matrix S₀ S₀ ℝ) (i j : S₀) :
    blockSymMatrix P₀₀ P₀₁ (Sum.inr i) (Sum.inr j) = P₀₀ i j :=
  rfl

/-- Jointly swapping row and column blocks leaves `Matrix.blockSymMatrix` invariant. -/
@[simp, grind =]
lemma blockSymMatrix_apply_swap_swap (P₀₀ P₀₁ : Matrix S₀ S₀ ℝ) (x y : S₀ ⊕ S₀) :
    blockSymMatrix P₀₀ P₀₁ (Sum.swap x) (Sum.swap y) = blockSymMatrix P₀₀ P₀₁ x y := by
  cases x <;> cases y <;> rfl

/-- Swapping the row block equals swapping the column block in `Matrix.blockSymMatrix`. -/
lemma blockSymMatrix_apply_swap_left (P₀₀ P₀₁ : Matrix S₀ S₀ ℝ) (x y : S₀ ⊕ S₀) :
    blockSymMatrix P₀₀ P₀₁ (Sum.swap x) y = blockSymMatrix P₀₀ P₀₁ x (Sum.swap y) := by
  cases x <;> cases y <;> rfl

/-- The $\mathbb{Z}/2\mathbb{Z}$-antisymmetric lift `Sum.elim v (-v)` on $S_0 \oplus S_0$. -/
def antiVec (v : S₀ → ℝ) : S₀ ⊕ S₀ → ℝ :=
  Sum.elim v (-v)

/-- Definitional equality for `Matrix.antiVec`. -/
lemma antiVec_def (v : S₀ → ℝ) : antiVec v = Sum.elim v (-v) :=
  rfl

/-- Pointwise evaluation for `Matrix.antiVec`. -/
lemma antiVec_apply (v : S₀ → ℝ) (x : S₀ ⊕ S₀) : antiVec v x = Sum.elim v (-v) x :=
  rfl

/-- Left-copy evaluation of `Matrix.antiVec`. -/
@[simp, grind =]
lemma antiVec_apply_inl (v : S₀ → ℝ) (i : S₀) : antiVec v (Sum.inl i) = v i :=
  rfl

/-- Right-copy evaluation of `Matrix.antiVec`. -/
@[simp, grind =]
lemma antiVec_apply_inr (v : S₀ → ℝ) (i : S₀) : antiVec v (Sum.inr i) = -v i :=
  rfl

/-- Swapping the two blocks negates `Matrix.antiVec`. -/
@[simp, grind =]
lemma antiVec_swap (v : S₀ → ℝ) (x : S₀ ⊕ S₀) : antiVec v (Sum.swap x) = -antiVec v x := by
  cases x <;> simp

/-- Function-level swap invariance for `Matrix.antiVec`. -/
lemma antiVec_comp_swap (v : S₀ → ℝ) : antiVec v ∘ Sum.swap = -antiVec v := by
  ext x
  simp

/-- Zero vector under `Matrix.antiVec`. -/
@[simp]
lemma antiVec_zero : antiVec (0 : S₀ → ℝ) = 0 := by
  ext x
  cases x <;> simp

/-- Negation under `Matrix.antiVec`. -/
@[simp]
lemma antiVec_neg (v : S₀ → ℝ) : antiVec (-v) = -antiVec v := by
  ext x
  cases x <;> simp

/-- Addition under `Matrix.antiVec`. -/
@[simp]
lemma antiVec_add (u v : S₀ → ℝ) : antiVec (u + v) = antiVec u + antiVec v := by
  ext x
  cases x <;> simp [add_comm]

/-- Subtraction under `Matrix.antiVec`. -/
@[simp]
lemma antiVec_sub (u v : S₀ → ℝ) : antiVec (u - v) = antiVec u - antiVec v := by
  ext x
  cases x <;> simp [sub_eq_add_neg, add_comm]

/-- Scalar multiplication under `Matrix.antiVec`. -/
@[simp]
lemma antiVec_smul (c : ℝ) (v : S₀ → ℝ) : antiVec (c • v) = c • antiVec v := by
  ext x
  cases x <;> simp

/-- Injectivity of `Matrix.antiVec`. -/
lemma antiVec_injective : Function.Injective (antiVec (S₀ := S₀)) := fun u v h ↦ by
  ext i
  exact congr_fun h (Sum.inl i)

/-- Equality characterization for `Matrix.antiVec`. -/
@[simp]
lemma antiVec_inj (u v : S₀ → ℝ) : antiVec u = antiVec v ↔ u = v :=
  antiVec_injective.eq_iff

/-- Zero characterization for `Matrix.antiVec`. -/
@[simp]
lemma antiVec_eq_zero_iff (v : S₀ → ℝ) : antiVec v = 0 ↔ v = 0 := by
  rw [← antiVec_zero, antiVec_inj]

/-- Supremum-norm preservation for `Matrix.antiVec`. -/
@[simp]
lemma norm_antiVec [Fintype S₀] (v : S₀ → ℝ) : ‖antiVec v‖ = ‖v‖ := by
  refine le_antisymm ?_ ?_
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun x ↦ ?_
    cases x with
    | inl i => simpa only [antiVec_apply_inl] using norm_le_pi_norm v i
    | inr i => simpa only [antiVec_apply_inr, norm_neg] using norm_le_pi_norm v i
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg (antiVec v))).mpr fun i ↦ ?_
    simpa only [antiVec_apply_inl] using norm_le_pi_norm (antiVec v) (Sum.inl i)

/-- The $\mathbb{Z}/2\mathbb{Z}$-symmetric lift `Sum.elim v v` on $S_0 \oplus S_0$. -/
def symVec (v : S₀ → ℝ) : S₀ ⊕ S₀ → ℝ :=
  Sum.elim v v

/-- Definitional equality for `Matrix.symVec`. -/
lemma symVec_def (v : S₀ → ℝ) : symVec v = Sum.elim v v :=
  rfl

/-- Pointwise evaluation for `Matrix.symVec`. -/
lemma symVec_apply (v : S₀ → ℝ) (x : S₀ ⊕ S₀) : symVec v x = Sum.elim v v x :=
  rfl

/-- Left-copy evaluation of `Matrix.symVec`. -/
@[simp, grind =]
lemma symVec_apply_inl (v : S₀ → ℝ) (i : S₀) : symVec v (Sum.inl i) = v i :=
  rfl

/-- Right-copy evaluation of `Matrix.symVec`. -/
@[simp, grind =]
lemma symVec_apply_inr (v : S₀ → ℝ) (i : S₀) : symVec v (Sum.inr i) = v i :=
  rfl

/-- Swapping the two blocks preserves `Matrix.symVec`. -/
@[simp, grind =]
lemma symVec_swap (v : S₀ → ℝ) (x : S₀ ⊕ S₀) : symVec v (Sum.swap x) = symVec v x := by
  cases x <;> rfl

/-- Function-level swap invariance for `Matrix.symVec`. -/
lemma symVec_comp_swap (v : S₀ → ℝ) : symVec v ∘ Sum.swap = symVec v := by
  ext x
  simp

/-- Zero vector under `Matrix.symVec`. -/
@[simp]
lemma symVec_zero : symVec (0 : S₀ → ℝ) = 0 := by
  ext x
  cases x <;> rfl

/-- Negation under `Matrix.symVec`. -/
@[simp]
lemma symVec_neg (v : S₀ → ℝ) : symVec (-v) = -symVec v := by
  ext x
  cases x <;> rfl

/-- Addition under `Matrix.symVec`. -/
@[simp]
lemma symVec_add (u v : S₀ → ℝ) : symVec (u + v) = symVec u + symVec v := by
  ext x
  cases x <;> rfl

/-- Subtraction under `Matrix.symVec`. -/
@[simp]
lemma symVec_sub (u v : S₀ → ℝ) : symVec (u - v) = symVec u - symVec v := by
  ext x
  cases x <;> rfl

/-- Scalar multiplication under `Matrix.symVec`. -/
@[simp]
lemma symVec_smul (c : ℝ) (v : S₀ → ℝ) : symVec (c • v) = c • symVec v := by
  ext x
  cases x <;> rfl

/-- Injectivity of `Matrix.symVec`. -/
lemma symVec_injective : Function.Injective (symVec (S₀ := S₀)) := fun u v h ↦ by
  ext i
  exact congr_fun h (Sum.inl i)

/-- Equality characterization for `Matrix.symVec`. -/
@[simp]
lemma symVec_inj (u v : S₀ → ℝ) : symVec u = symVec v ↔ u = v :=
  symVec_injective.eq_iff

/-- Zero characterization for `Matrix.symVec`. -/
@[simp]
lemma symVec_eq_zero_iff (v : S₀ → ℝ) : symVec v = 0 ↔ v = 0 := by
  rw [← symVec_zero, symVec_inj]

/-- Supremum-norm preservation for `Matrix.symVec`. -/
@[simp]
lemma norm_symVec [Fintype S₀] (v : S₀ → ℝ) : ‖symVec v‖ = ‖v‖ := by
  refine le_antisymm ?_ ?_
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun x ↦ ?_
    cases x with
    | inl i => simpa only [symVec_apply_inl] using norm_le_pi_norm v i
    | inr i => simpa only [symVec_apply_inr] using norm_le_pi_norm v i
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg (symVec v))).mpr fun i ↦ ?_
    simpa only [symVec_apply_inl] using norm_le_pi_norm (symVec v) (Sum.inl i)

/-- Orthogonality between `symVec u` and `antiVec v`. -/
@[simp]
lemma dotProduct_symVec_antiVec [Fintype S₀] (u v : S₀ → ℝ) : symVec u ⬝ᵥ antiVec v = 0 := by
  simp only [dotProduct, Fintype.sum_sum_type, symVec_apply_inl, symVec_apply_inr,
    antiVec_apply_inl, antiVec_apply_inr, mul_neg, Finset.sum_neg_distrib, add_neg_cancel]

/-- Characterization of row-stochasticity for `Matrix.blockSymMatrix`. -/
theorem isStochasticMatrix_blockSymMatrix_iff [Fintype S₀] (P₀₀ P₀₁ : Matrix S₀ S₀ ℝ) :
    IsStochasticMatrix (blockSymMatrix P₀₀ P₀₁) ↔
      (∀ i j, 0 ≤ P₀₀ i j) ∧ (∀ i j, 0 ≤ P₀₁ i j) ∧ ∀ i, ∑ j, (P₀₀ i j + P₀₁ i j) = 1 := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun ⟨hnn, hrow⟩ ↦ ⟨fun i j ↦ hnn (Sum.inl i) (Sum.inl j),
    fun i j ↦ hnn (Sum.inl i) (Sum.inr j), fun i ↦ ?_⟩,
    fun ⟨h00, h01, hrow⟩ ↦ ⟨fun x y ↦ ?_, fun x ↦ ?_⟩⟩
  · simpa only [Fintype.sum_sum_type, blockSymMatrix_apply_inl_inl, blockSymMatrix_apply_inl_inr,
      Finset.sum_add_distrib] using hrow (Sum.inl i)
  · cases x <;> cases y <;> simp [h00, h01]
  · cases x with
    | inl i =>
      simpa only [Fintype.sum_sum_type, blockSymMatrix_apply_inl_inl,
        blockSymMatrix_apply_inl_inr, Finset.sum_add_distrib] using hrow i
    | inr i =>
      simpa only [Fintype.sum_sum_type, blockSymMatrix_apply_inr_inl,
        blockSymMatrix_apply_inr_inr, Finset.sum_add_distrib, add_comm] using hrow i

/-- Nonnegativity of the diagonal block of a row-stochastic `Matrix.blockSymMatrix`. -/
lemma blockSymMatrix_nonneg_left [Fintype S₀] {P₀₀ P₀₁ : Matrix S₀ S₀ ℝ}
    (hP : IsStochasticMatrix (blockSymMatrix P₀₀ P₀₁)) (i j : S₀) : 0 ≤ P₀₀ i j :=
  ((isStochasticMatrix_blockSymMatrix_iff P₀₀ P₀₁).mp hP).1 i j

/-- Nonnegativity of the off-diagonal block of a row-stochastic `Matrix.blockSymMatrix`. -/
lemma blockSymMatrix_nonneg_right [Fintype S₀] {P₀₀ P₀₁ : Matrix S₀ S₀ ℝ}
    (hP : IsStochasticMatrix (blockSymMatrix P₀₀ P₀₁)) (i j : S₀) : 0 ≤ P₀₁ i j :=
  ((isStochasticMatrix_blockSymMatrix_iff P₀₀ P₀₁).mp hP).2.1 i j

/-- The quotient matrix `P₀₀ + P₀₁` of a row-stochastic `Matrix.blockSymMatrix` is
row-stochastic. -/
theorem isStochasticMatrix_add_of_blockSymMatrix [Fintype S₀] {P₀₀ P₀₁ : Matrix S₀ S₀ ℝ}
    (hP : IsStochasticMatrix (blockSymMatrix P₀₀ P₀₁)) :
    IsStochasticMatrix (P₀₀ + P₀₁) := by
  obtain ⟨h00, h01, hrow⟩ := (isStochasticMatrix_blockSymMatrix_iff P₀₀ P₀₁).mp hP
  exact (isStochasticMatrix_iff _).mpr ⟨fun i j ↦ add_nonneg (h00 i j) (h01 i j), hrow⟩

end Definitions

/-! ### 2. Mode decoupling and block-symmetric matrix algebra -/

section ModeDecoupling

variable {S₀ : Type*}

@[simp]
lemma blockSymMatrix_zero : blockSymMatrix (0 : Matrix S₀ S₀ ℝ) 0 = 0 :=
  Matrix.fromBlocks_zero

@[simp]
lemma blockSymMatrix_one [DecidableEq S₀] : blockSymMatrix (1 : Matrix S₀ S₀ ℝ) 0 = 1 :=
  Matrix.fromBlocks_one

lemma blockSymMatrix_add (P₀₀ P₀₁ Q₀₀ Q₀₁ : Matrix S₀ S₀ ℝ) :
    blockSymMatrix P₀₀ P₀₁ + blockSymMatrix Q₀₀ Q₀₁ =
      blockSymMatrix (P₀₀ + Q₀₀) (P₀₁ + Q₀₁) :=
  Matrix.fromBlocks_add P₀₀ P₀₁ P₀₁ P₀₀ Q₀₀ Q₀₁ Q₀₁ Q₀₀

lemma blockSymMatrix_neg (P₀₀ P₀₁ : Matrix S₀ S₀ ℝ) :
    -blockSymMatrix P₀₀ P₀₁ = blockSymMatrix (-P₀₀) (-P₀₁) :=
  Matrix.fromBlocks_neg P₀₀ P₀₁ P₀₁ P₀₀

lemma blockSymMatrix_sub (P₀₀ P₀₁ Q₀₀ Q₀₁ : Matrix S₀ S₀ ℝ) :
    blockSymMatrix P₀₀ P₀₁ - blockSymMatrix Q₀₀ Q₀₁ =
      blockSymMatrix (P₀₀ - Q₀₀) (P₀₁ - Q₀₁) := by
  rw [sub_eq_add_neg, blockSymMatrix_neg, blockSymMatrix_add]; rfl

lemma blockSymMatrix_smul (c : ℝ) (P₀₀ P₀₁ : Matrix S₀ S₀ ℝ) :
    c • blockSymMatrix P₀₀ P₀₁ = blockSymMatrix (c • P₀₀) (c • P₀₁) :=
  Matrix.fromBlocks_smul c P₀₀ P₀₁ P₀₁ P₀₀

lemma one_sub_blockSymMatrix [DecidableEq S₀] (P₀₀ P₀₁ : Matrix S₀ S₀ ℝ) :
    1 - blockSymMatrix P₀₀ P₀₁ = blockSymMatrix (1 - P₀₀) (-P₀₁) := by
  rw [← blockSymMatrix_one, blockSymMatrix_sub, zero_sub]

/-- Product of two `Matrix.blockSymMatrix` matrices is again a `Matrix.blockSymMatrix`. -/
theorem blockSymMatrix_mul [Fintype S₀] (P₀₀ P₀₁ Q₀₀ Q₀₁ : Matrix S₀ S₀ ℝ) :
    blockSymMatrix P₀₀ P₀₁ * blockSymMatrix Q₀₀ Q₀₁ =
      blockSymMatrix (P₀₀ * Q₀₀ + P₀₁ * Q₀₁) (P₀₀ * Q₀₁ + P₀₁ * Q₀₀) := by
  simp only [blockSymMatrix_def, Matrix.fromBlocks_multiply]
  congr 1 <;> exact add_comm _ _

/-- Closed-form power identity for `Matrix.blockSymMatrix` in terms of `(P₀₀ + P₀₁) ^ t` and
`(P₀₀ - P₀₁) ^ t`. -/
theorem blockSymMatrix_pow [Fintype S₀] [DecidableEq S₀] (P₀₀ P₀₁ : Matrix S₀ S₀ ℝ) (t : ℕ) :
    blockSymMatrix P₀₀ P₀₁ ^ t =
      blockSymMatrix
        ((1 / 2 : ℝ) • ((P₀₀ + P₀₁) ^ t + (P₀₀ - P₀₁) ^ t))
        ((1 / 2 : ℝ) • ((P₀₀ + P₀₁) ^ t - (P₀₀ - P₀₁) ^ t)) := by
  induction t with
  | zero =>
    ext (i | i) (j | j) <;> simp [Matrix.one_apply] <;> split_ifs <;> norm_num
  | succ t ih =>
    rw [pow_succ, ih, blockSymMatrix_mul]
    set A := (P₀₀ + P₀₁) ^ t
    set B := (P₀₀ - P₀₁) ^ t
    have h₁ : (1 / 2 : ℝ) • (A + B) * P₀₀ + (1 / 2 : ℝ) • (A - B) * P₀₁ =
        (1 / 2 : ℝ) • (A * (P₀₀ + P₀₁) + B * (P₀₀ - P₀₁)) := by
      ext i j
      simp only [Matrix.smul_mul, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub,
        Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
      ring
    have h₂ : (1 / 2 : ℝ) • (A + B) * P₀₁ + (1 / 2 : ℝ) • (A - B) * P₀₀ =
        (1 / 2 : ℝ) • (A * (P₀₀ + P₀₁) - B * (P₀₀ - P₀₁)) := by
      ext i j
      simp only [Matrix.smul_mul, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub,
        Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
      ring
    rw [h₁, h₂, ← pow_succ (P₀₀ + P₀₁) t, ← pow_succ (P₀₀ - P₀₁) t]

/-- **Antisymmetric mode decoupling:** `(blockSymMatrix P₀₀ P₀₁) *ᵥ antiVec v =
antiVec ((P₀₀ - P₀₁) *ᵥ v)`. -/
@[simp]
theorem blockSymMatrix_mulVec_antiVec [Fintype S₀] (P₀₀ P₀₁ : Matrix S₀ S₀ ℝ) (v : S₀ → ℝ) :
    blockSymMatrix P₀₀ P₀₁ *ᵥ antiVec v = antiVec ((P₀₀ - P₀₁) *ᵥ v) := by
  rw [blockSymMatrix_def, Matrix.fromBlocks_mulVec]
  ext (i | i) <;> (simp [Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib]; abel)

/-- **Symmetric mode decoupling:** `(blockSymMatrix P₀₀ P₀₁) *ᵥ symVec v =
symVec ((P₀₀ + P₀₁) *ᵥ v)`. -/
@[simp]
theorem blockSymMatrix_mulVec_symVec [Fintype S₀] (P₀₀ P₀₁ : Matrix S₀ S₀ ℝ) (v : S₀ → ℝ) :
    blockSymMatrix P₀₀ P₀₁ *ᵥ symVec v = symVec ((P₀₀ + P₀₁) *ᵥ v) := by
  rw [blockSymMatrix_def, Matrix.fromBlocks_mulVec]
  ext (i | i) <;> simp [Function.comp_def, Matrix.add_mulVec, add_comm]

/-- Action of `1 - blockSymMatrix P₀₀ P₀₁` on an antisymmetric vector reduces to `1 - P₀₀ + P₀₁`.
-/
@[simp]
theorem one_sub_blockSymMatrix_mulVec_antiVec [Fintype S₀] [DecidableEq S₀]
    (P₀₀ P₀₁ : Matrix S₀ S₀ ℝ) (v : S₀ → ℝ) :
    (1 - blockSymMatrix P₀₀ P₀₁) *ᵥ antiVec v = antiVec ((1 - P₀₀ + P₀₁) *ᵥ v) := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, blockSymMatrix_mulVec_antiVec, ← antiVec_sub]
  congr 1
  rw [Matrix.add_mulVec, Matrix.sub_mulVec (1 : Matrix S₀ S₀ ℝ) P₀₀, Matrix.one_mulVec,
    Matrix.sub_mulVec]
  abel

/-- Action of `1 - blockSymMatrix P₀₀ P₀₁` on a symmetric vector reduces to `1 - P₀₀ - P₀₁`. -/
@[simp]
theorem one_sub_blockSymMatrix_mulVec_symVec [Fintype S₀] [DecidableEq S₀]
    (P₀₀ P₀₁ : Matrix S₀ S₀ ℝ) (v : S₀ → ℝ) :
    (1 - blockSymMatrix P₀₀ P₀₁) *ᵥ symVec v = symVec ((1 - P₀₀ - P₀₁) *ᵥ v) := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, blockSymMatrix_mulVec_symVec, ← symVec_sub]
  congr 1
  rw [Matrix.sub_mulVec (1 - P₀₀) P₀₁, Matrix.sub_mulVec (1 : Matrix S₀ S₀ ℝ) P₀₀,
    Matrix.one_mulVec, Matrix.add_mulVec]
  abel

/-- Iterated power decoupling on antisymmetric vectors:
`(blockSymMatrix P₀₀ P₀₁ ^ t) *ᵥ antiVec v = antiVec ((P₀₀ - P₀₁) ^ t *ᵥ v)`. -/
@[simp]
theorem blockSymMatrix_pow_mulVec_antiVec [Fintype S₀] [DecidableEq S₀]
    (P₀₀ P₀₁ : Matrix S₀ S₀ ℝ) (t : ℕ) (v : S₀ → ℝ) :
    (blockSymMatrix P₀₀ P₀₁ ^ t) *ᵥ antiVec v = antiVec ((P₀₀ - P₀₁) ^ t *ᵥ v) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, blockSymMatrix_mulVec_antiVec,
      pow_succ', ← Matrix.mulVec_mulVec]

/-- Iterated power decoupling on symmetric vectors:
`(blockSymMatrix P₀₀ P₀₁ ^ t) *ᵥ symVec v = symVec ((P₀₀ + P₀₁) ^ t *ᵥ v)`. -/
@[simp]
theorem blockSymMatrix_pow_mulVec_symVec [Fintype S₀] [DecidableEq S₀]
    (P₀₀ P₀₁ : Matrix S₀ S₀ ℝ) (t : ℕ) (v : S₀ → ℝ) :
    (blockSymMatrix P₀₀ P₀₁ ^ t) *ᵥ symVec v = symVec ((P₀₀ + P₀₁) ^ t *ᵥ v) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, blockSymMatrix_mulVec_symVec,
      pow_succ', ← Matrix.mulVec_mulVec]

end ModeDecoupling

/-! ### 3. Entrywise and supremum-norm contraction bounds -/

section ContractionBounds

variable {S₀ : Type*}

/-- **Entrywise power domination:** when `P₀₀` and `P₀₁` have nonnegative entries,
`|((P₀₀ - P₀₁) ^ t) i j| ≤ ((P₀₀ + P₀₁) ^ t) i j` for every `t : ℕ` and `i, j : S₀`. -/
theorem abs_sub_pow_entry_le_add_pow [Fintype S₀] [DecidableEq S₀] {P₀₀ P₀₁ : Matrix S₀ S₀ ℝ}
    (h₀₀ : ∀ i j, 0 ≤ P₀₀ i j) (h₀₁ : ∀ i j, 0 ≤ P₀₁ i j) (t : ℕ) (i j : S₀) :
    |((P₀₀ - P₀₁) ^ t) i j| ≤ ((P₀₀ + P₀₁) ^ t) i j := by
  induction t generalizing i j with
  | zero =>
    rw [pow_zero, pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ t ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [Matrix.sub_apply, Matrix.add_apply, abs_mul]
    have hstep : |P₀₀ k j - P₀₁ k j| ≤ P₀₀ k j + P₀₁ k j := by
      calc |P₀₀ k j - P₀₁ k j| ≤ |P₀₀ k j| + |P₀₁ k j| := abs_sub _ _
        _ = P₀₀ k j + P₀₁ k j := by
            rw [abs_of_nonneg (h₀₀ k j), abs_of_nonneg (h₀₁ k j)]
    exact mul_le_mul (ih i k) hstep (abs_nonneg _)
      (Matrix.pow_apply_nonneg (fun a b ↦ add_nonneg (h₀₀ a b) (h₀₁ a b)) t i k)

/-- **Row-$\ell^1$ power contraction:** when `blockSymMatrix P₀₀ P₀₁` is row-stochastic,
`∑ j, |((P₀₀ - P₀₁) ^ t) i j| ≤ 1` for every `t : ℕ` and `i : S₀`. -/
theorem sum_abs_sub_pow_le_one [Fintype S₀] [DecidableEq S₀] {P₀₀ P₀₁ : Matrix S₀ S₀ ℝ}
    (hP : IsStochasticMatrix (blockSymMatrix P₀₀ P₀₁)) (t : ℕ) (i : S₀) :
    ∑ j : S₀, |((P₀₀ - P₀₁) ^ t) i j| ≤ 1 := by
  have h00 := blockSymMatrix_nonneg_left hP
  have h01 := blockSymMatrix_nonneg_right hP
  have hadd := IsStochasticMatrix.pow (isStochasticMatrix_add_of_blockSymMatrix hP) t
  exact (Finset.sum_le_sum fun j _ ↦ abs_sub_pow_entry_le_add_pow h00 h01 t i j).trans_eq
    (hadd.row_sum i)

private lemma norm_mulVec_le_of_sum_abs_le [Fintype S₀] {A : Matrix S₀ S₀ ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hA : ∀ i, ∑ j, |A i j| ≤ C) (v : S₀ → ℝ) :
    ‖A *ᵥ v‖ ≤ C * ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hC (norm_nonneg v))).mpr fun i ↦ ?_
  rw [Real.norm_eq_abs, Matrix.mulVec, dotProduct]
  calc |∑ j, A i j * v j|
      ≤ ∑ j, |A i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j, |A i j| * |v j| := Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
    _ ≤ ∑ j, |A i j| * ‖v‖ := Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (Real.norm_eq_abs (v j) ▸ norm_le_pi_norm v j) (abs_nonneg _)
    _ = (∑ j, |A i j|) * ‖v‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ C * ‖v‖ := mul_le_mul_of_nonneg_right (hA i) (norm_nonneg v)

/-- **Supremum-norm power contraction:** when `blockSymMatrix P₀₀ P₀₁` is row-stochastic,
`‖(P₀₀ - P₀₁) ^ t *ᵥ v‖ ≤ ‖v‖` for every `t : ℕ` and `v : S₀ → ℝ`. -/
theorem norm_sub_pow_mulVec_le [Fintype S₀] [DecidableEq S₀] {P₀₀ P₀₁ : Matrix S₀ S₀ ℝ}
    (hP : IsStochasticMatrix (blockSymMatrix P₀₀ P₀₁)) (t : ℕ) (v : S₀ → ℝ) :
    ‖(P₀₀ - P₀₁) ^ t *ᵥ v‖ ≤ ‖v‖ := by
  simpa only [one_mul] using
    norm_mulVec_le_of_sum_abs_le zero_le_one (sum_abs_sub_pow_le_one hP t) v

end ContractionBounds

/-! ### 4. Invertibility of `1 - P₀₀ + P₀₁`, unichain symmetrization, and value reductions -/

section ContractionInvertibility

variable {S₀ : Type*} [Fintype S₀] [DecidableEq S₀]

omit [DecidableEq S₀] in
private lemma rowAbsSum_mul_le {A B : Matrix S₀ S₀ ℝ} {a b : ℝ} (hb : 0 ≤ b)
    (hA : ∀ i, ∑ j, |A i j| ≤ a) (hB : ∀ i, ∑ j, |B i j| ≤ b) (i : S₀) :
    ∑ j, |(A * B) i j| ≤ a * b := by
  calc ∑ j, |(A * B) i j|
      = ∑ j, |∑ l, A i l * B l j| := Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.mul_apply]
    _ ≤ ∑ j, ∑ l, |A i l * B l j| := Finset.sum_le_sum fun j _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ = ∑ l, |A i l| * ∑ j, |B l j| := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
    _ ≤ ∑ l, |A i l| * b := Finset.sum_le_sum fun l _ ↦
        mul_le_mul_of_nonneg_left (hB l) (abs_nonneg _)
    _ = (∑ l, |A i l|) * b := (Finset.sum_mul _ _ _).symm
    _ ≤ a * b := mul_le_mul_of_nonneg_right (hA i) hb

private lemma exists_geom_rowAbsSum_bound [Nonempty S₀] {M : Matrix S₀ S₀ ℝ}
    (hM : ∃ k ≥ 1, ∀ i, ∑ j, |(M ^ k) i j| < 1) :
    ∃ k ≥ 1, ∃ K ≥ (1 : ℝ), ∃ ρ ∈ Set.Ico (0 : ℝ) 1,
      ∀ (t : ℕ) (i : S₀), ∑ j, |(M ^ t) i j| ≤ K * ρ ^ (t / k) := by
  obtain ⟨k, hk, hlt⟩ := hM
  let ρ : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ∑ j, |(M ^ k) i j|)
  have hρ₀ : 0 ≤ ρ := by
    obtain ⟨i₀⟩ := ‹Nonempty S₀›
    exact (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans
      (Finset.le_sup' (fun i ↦ ∑ j, |(M ^ k) i j|) (Finset.mem_univ i₀))
  have hρ₁ : ρ < 1 := (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ ↦ hlt i
  have hk_pow (q : ℕ) (i : S₀) : ∑ j, |(M ^ (k * q)) i j| ≤ ρ ^ q := by
    induction q generalizing i with
    | zero =>
      simp [Matrix.one_apply, apply_ite abs]
    | succ q ih =>
      rw [mul_add, mul_one, add_comm (k * q) k, pow_add, pow_succ']
      exact rowAbsSum_mul_le (pow_nonneg hρ₀ q) (fun i' ↦ by
        exact Finset.le_sup' (fun u ↦ ∑ j, |(M ^ k) u j|) (Finset.mem_univ i')) ih i
  let rBound (r : ℕ) : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ∑ j, |(M ^ r) i j|)
  let K : ℝ := (Finset.range k).sup' ⟨0, Finset.mem_range.mpr hk⟩ rBound
  have hK₁ : 1 ≤ K := by
    obtain ⟨i₀⟩ := ‹Nonempty S₀›
    have hr0 : (1 : ℝ) ≤ rBound 0 := by
      have h0 : ∑ j, |(M ^ 0) i₀ j| = 1 := by simp [Matrix.one_apply, apply_ite abs]
      exact h0 ▸ Finset.le_sup' (fun i ↦ ∑ j, |(M ^ 0) i j|) (Finset.mem_univ i₀)
    exact hr0.trans (Finset.le_sup' rBound (Finset.mem_range.mpr hk))
  refine ⟨k, hk, K, hK₁, ρ, ⟨hρ₀, hρ₁⟩, fun t i ↦ ?_⟩
  have hmod : t % k < k := Nat.mod_lt t hk
  have hsplit : M ^ t = M ^ (t % k) * M ^ (k * (t / k)) := by
    rw [← pow_add, Nat.mod_add_div]
  rw [hsplit]
  refine rowAbsSum_mul_le (pow_nonneg hρ₀ (t / k)) (fun i' ↦ ?_) (hk_pow (t / k)) i
  exact (Finset.le_sup' (fun u ↦ ∑ j, |(M ^ (t % k)) u j|) (Finset.mem_univ i')).trans
    (Finset.le_sup' rBound (Finset.mem_range.mpr hmod))

private lemma summable_pow_div_of_lt_one {k : ℕ} (hk : 1 ≤ k) {ρ : ℝ} (hρ₀ : 0 ≤ ρ)
    (hρ₁ : ρ < 1) : Summable (fun t : ℕ ↦ ρ ^ (t / k)) := by
  have hblock (n : ℕ) :
      ∑ t ∈ Finset.range (k * n), ρ ^ (t / k) = (k : ℝ) * ∑ q ∈ Finset.range n, ρ ^ q := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [mul_add, mul_one, Finset.sum_range_add, ih, Finset.sum_range_succ, mul_add]
      congr 1
      have hterm (r : ℕ) (hr : r ∈ Finset.range k) : ρ ^ ((k * n + r) / k) = ρ ^ n := by
        rw [Finset.mem_range] at hr
        rw [Nat.mul_add_div hk, Nat.div_eq_of_lt hr, add_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  refine summable_of_sum_range_le (c := (k : ℝ) * (1 - ρ)⁻¹)
    (fun _ ↦ pow_nonneg hρ₀ _) fun n ↦ ?_
  have hle : n ≤ k * n := Nat.le_mul_of_pos_left n hk
  calc ∑ t ∈ Finset.range n, ρ ^ (t / k)
      ≤ ∑ t ∈ Finset.range (k * n), ρ ^ (t / k) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hle)
          fun _ _ _ ↦ pow_nonneg hρ₀ _
    _ = (k : ℝ) * ∑ q ∈ Finset.range n, ρ ^ q := hblock n
    _ ≤ (k : ℝ) * (1 - ρ)⁻¹ := mul_le_mul_of_nonneg_left
        (sum_le_hasSum (Finset.range n) (fun _ _ ↦ pow_nonneg hρ₀ _)
          (hasSum_geometric_of_lt_one hρ₀ hρ₁))
        (Nat.cast_nonneg k)

private lemma summable_pow_matrix_of_pow_sum_lt_one {M : Matrix S₀ S₀ ℝ}
    (hM : ∃ k ≥ 1, ∀ i, ∑ j, |(M ^ k) i j| < 1) : Summable (fun t : ℕ ↦ M ^ t) := by
  cases isEmpty_or_nonempty S₀ with
  | inl _ =>
    exact Pi.summable.mpr fun i ↦ isEmptyElim i
  | inr _ =>
    obtain ⟨k, hk, K, hK, ρ, ⟨hρ₀, hρ₁⟩, hbound⟩ := exists_geom_rowAbsSum_bound hM
    refine Pi.summable.mpr fun i ↦ Pi.summable.mpr fun j ↦
      Summable.of_norm_bounded ((summable_pow_div_of_lt_one hk hρ₀ hρ₁).mul_left K) fun t ↦ ?_
    rw [Real.norm_eq_abs]
    exact (Finset.single_le_sum (fun l _ ↦ abs_nonneg _) (Finset.mem_univ j)).trans (hbound t i)

private lemma one_sub_mul_tsum_pow {M : Matrix S₀ S₀ ℝ}
    (hM : ∃ k ≥ 1, ∀ i, ∑ j, |(M ^ k) i j| < 1) :
    (1 - M) * (∑' t : ℕ, M ^ t) = 1 ∧ (∑' t : ℕ, M ^ t) * (1 - M) = 1 := by
  have hsum := summable_pow_matrix_of_pow_sum_lt_one hM
  have hpart (N : ℕ) :
      (1 - M) * (∑ t ∈ Finset.range N, M ^ t) = 1 - M ^ N ∧
        (∑ t ∈ Finset.range N, M ^ t) * (1 - M) = 1 - M ^ N := by
    induction N with
    | zero => simp
    | succ N ih =>
      constructor
      · rw [Finset.sum_range_succ, Matrix.mul_add, ih.1, Matrix.sub_mul,
          Matrix.one_mul, ← pow_succ']
        abel
      · rw [Finset.sum_range_succ, Matrix.add_mul, ih.2, Matrix.mul_sub,
          Matrix.mul_one, ← pow_succ]
        abel
  have hpow0 : Tendsto (fun N : ℕ ↦ M ^ N) atTop (𝓝 0) := hsum.tendsto_atTop_zero
  have hrhs : Tendsto (fun N : ℕ ↦ (1 : Matrix S₀ S₀ ℝ) - M ^ N) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hpow0
  have hl : Tendsto (fun N : ℕ ↦ (1 - M) * ∑ t ∈ Finset.range N, M ^ t) atTop
      (𝓝 ((1 - M) * ∑' t : ℕ, M ^ t)) :=
    ((continuous_const.matrix_mul continuous_id).tendsto _).comp hsum.hasSum.tendsto_sum_nat
  have hr : Tendsto (fun N : ℕ ↦ (∑ t ∈ Finset.range N, M ^ t) * (1 - M)) atTop
      (𝓝 ((∑' t : ℕ, M ^ t) * (1 - M))) :=
    ((continuous_id.matrix_mul continuous_const).tendsto _).comp hsum.hasSum.tendsto_sum_nat
  exact ⟨tendsto_nhds_unique hl (by simpa only [(hpart _).1] using hrhs),
    tendsto_nhds_unique hr (by simpa only [(hpart _).2] using hrhs)⟩

/-- **Power-contraction invertibility:** if some positive power `M ^ k` (`k ≥ 1`) has every row
$\ell^1$-norm strictly below `1`, then `1 - M` is invertible. -/
theorem isUnit_one_sub_of_pow_sum_lt_one {M : Matrix S₀ S₀ ℝ}
    (hM : ∃ k ≥ 1, ∀ i, ∑ j, |(M ^ k) i j| < 1) : IsUnit (1 - M) :=
  let ⟨hl, hr⟩ := one_sub_mul_tsum_pow hM
  ⟨⟨1 - M, ∑' t : ℕ, M ^ t, hl, hr⟩, rfl⟩

/-- **Matrix Neumann series:** under `∃ k ≥ 1, ∀ i, ∑ j, |(M ^ k) i j| < 1`, the power series
`∑' t, M ^ t` converges to `(1 - M)⁻¹`. -/
theorem hasSum_pow_one_sub_inv_of_pow_sum_lt_one {M : Matrix S₀ S₀ ℝ}
    (hM : ∃ k ≥ 1, ∀ i, ∑ j, |(M ^ k) i j| < 1) :
    HasSum (fun t : ℕ ↦ M ^ t) (1 - M)⁻¹ := by
  rw [Matrix.inv_eq_right_inv (one_sub_mul_tsum_pow hM).1]
  exact (summable_pow_matrix_of_pow_sum_lt_one hM).hasSum

/-- **Vector Neumann series:** under `∃ k ≥ 1, ∀ i, ∑ j, |(M ^ k) i j| < 1`, the trajectory series
`∑' t, (M ^ t *ᵥ r₀) i` converges to `((1 - M)⁻¹ *ᵥ r₀) i`. -/
theorem hasSum_pow_mulVec_one_sub_inv_of_pow_sum_lt_one {M : Matrix S₀ S₀ ℝ}
    (hM : ∃ k ≥ 1, ∀ i, ∑ j, |(M ^ k) i j| < 1) (r₀ : S₀ → ℝ) (i : S₀) :
    HasSum (fun t : ℕ ↦ (M ^ t *ᵥ r₀) i) (((1 - M)⁻¹ *ᵥ r₀) i) := by
  have hmat := hasSum_pow_one_sub_inv_of_pow_sum_lt_one hM
  have hentry (j : S₀) : HasSum (fun t : ℕ ↦ (M ^ t) i j * r₀ j) ((1 - M)⁻¹ i j * r₀ j) :=
    ((Pi.hasSum.mp (Pi.hasSum.mp hmat i)) j).mul_right (r₀ j)
  simpa only [Matrix.mulVec, dotProduct] using hasSum_sum fun j _ ↦ hentry j

/-- **Specialization to `M = P₀₀ - P₀₁`:** if some positive power `(P₀₀ - P₀₁) ^ k` (`k ≥ 1`)
has row-$\ell^1$ norms strictly below `1`, then `1 - P₀₀ + P₀₁` is invertible. -/
theorem isUnit_one_sub_add_of_pow_sum_lt_one {P₀₀ P₀₁ : Matrix S₀ S₀ ℝ}
    (hM : ∃ k ≥ 1, ∀ i, ∑ j, |((P₀₀ - P₀₁) ^ k) i j| < 1) :
    IsUnit (1 - P₀₀ + P₀₁) := by
  have h1 : 1 - (P₀₀ - P₀₁) = 1 - P₀₀ + P₀₁ := by abel
  rw [← h1]
  exact isUnit_one_sub_of_pow_sum_lt_one hM

/-- **Inclusive Neumann-series convergence for `P₀₀ - P₀₁`:** under `∃ k ≥ 1, ∀ i, ∑ j,
|((P₀₀ - P₀₁) ^ k) i j| < 1`, `(P₀₀ - P₀₁) ^ t *ᵥ r₀` is summable at every coordinate `i` with
sum `((1 - P₀₀ + P₀₁)⁻¹ *ᵥ r₀) i`. -/
theorem hasSum_sub_pow_mulVec_of_pow_sum_lt_one {P₀₀ P₀₁ : Matrix S₀ S₀ ℝ}
    (hM : ∃ k ≥ 1, ∀ i, ∑ j, |((P₀₀ - P₀₁) ^ k) i j| < 1) (r₀ : S₀ → ℝ) (i : S₀) :
    HasSum (fun t : ℕ ↦ ((P₀₀ - P₀₁) ^ t *ᵥ r₀) i) (((1 - P₀₀ + P₀₁)⁻¹ *ᵥ r₀) i) := by
  have h1 : 1 - (P₀₀ - P₀₁) = 1 - P₀₀ + P₀₁ := by abel
  rw [← h1]
  exact hasSum_pow_mulVec_one_sub_inv_of_pow_sum_lt_one hM r₀ i

/-- Summability of `t ↦ ((P₀₀ - P₀₁) ^ t *ᵥ r₀) i` under strict power contraction. -/
theorem summable_sub_pow_mulVec_of_pow_sum_lt_one {P₀₀ P₀₁ : Matrix S₀ S₀ ℝ}
    (hM : ∃ k ≥ 1, ∀ i, ∑ j, |((P₀₀ - P₀₁) ^ k) i j| < 1) (r₀ : S₀ → ℝ) (i : S₀) :
    Summable (fun t : ℕ ↦ ((P₀₀ - P₀₁) ^ t *ᵥ r₀) i) :=
  (hasSum_sub_pow_mulVec_of_pow_sum_lt_one hM r₀ i).summable

/-- `tsum` evaluation of `((1 - P₀₀ + P₀₁)⁻¹ *ᵥ r₀) i` under strict power contraction. -/
theorem tsum_sub_pow_mulVec_eq_of_pow_sum_lt_one {P₀₀ P₀₁ : Matrix S₀ S₀ ℝ}
    (hM : ∃ k ≥ 1, ∀ i, ∑ j, |((P₀₀ - P₀₁) ^ k) i j| < 1) (r₀ : S₀ → ℝ) (i : S₀) :
    ((1 - P₀₀ + P₀₁)⁻¹ *ᵥ r₀) i = ∑' t : ℕ, ((P₀₀ - P₀₁) ^ t *ᵥ r₀) i :=
  (hasSum_sub_pow_mulVec_of_pow_sum_lt_one hM r₀ i).tsum_eq.symm

/-- **Exclusive Neumann-series convergence for `P₀₀ - P₀₁`:** under `∃ k ≥ 1, ∀ i, ∑ j,
|((P₀₀ - P₀₁) ^ k) i j| < 1`, `(P₀₀ - P₀₁) ^ (t + 1) *ᵥ r₀` sums to
`((1 - P₀₀ + P₀₁)⁻¹ *ᵥ ((P₀₀ - P₀₁) *ᵥ r₀)) i`. -/
theorem hasSum_sub_pow_succ_mulVec_of_pow_sum_lt_one {P₀₀ P₀₁ : Matrix S₀ S₀ ℝ}
    (hM : ∃ k ≥ 1, ∀ i, ∑ j, |((P₀₀ - P₀₁) ^ k) i j| < 1) (r₀ : S₀ → ℝ) (i : S₀) :
    HasSum (fun t : ℕ ↦ ((P₀₀ - P₀₁) ^ (t + 1) *ᵥ r₀) i)
      (((1 - P₀₀ + P₀₁)⁻¹ *ᵥ ((P₀₀ - P₀₁) *ᵥ r₀)) i) := by
  simpa only [pow_succ, ← Matrix.mulVec_mulVec] using
    hasSum_sub_pow_mulVec_of_pow_sum_lt_one hM ((P₀₀ - P₀₁) *ᵥ r₀) i

end ContractionInvertibility

section UnichainSymmetrization

variable {S₀ : Type*} [Fintype S₀] [DecidableEq S₀]

/-- **$\mathbb{Z}/2\mathbb{Z}$-invariance of the stationary distribution:** if
`P := blockSymMatrix P₀₀ P₀₁` is unichain, then `hP.stationary (Sum.swap x) = hP.stationary x`
for every `x : S₀ ⊕ S₀`. -/
theorem IsUnichain.stationary_swap_eq {P₀₀ P₀₁ : Matrix S₀ S₀ ℝ}
    (hP : (blockSymMatrix P₀₀ P₀₁).IsUnichain) (x : S₀ ⊕ S₀) :
    hP.stationary (Sum.swap x) = hP.stationary x := by
  let π' : S₀ ⊕ S₀ → ℝ := hP.stationary ∘ Sum.swap
  have hπ'_prob : IsProbDist π' :=
    hP.isProbDist_stationary.comp_equiv (Equiv.sumComm S₀ S₀)
  have hπ'_stat : IsStationaryMeasure (blockSymMatrix P₀₀ P₀₁) π' := by
    rw [isStationaryMeasure_iff]
    ext y
    simp only [Matrix.vecMul, dotProduct, π', Function.comp_apply]
    have hswap : ∑ z : S₀ ⊕ S₀, hP.stationary (Sum.swap z) * blockSymMatrix P₀₀ P₀₁ z y =
        ∑ z : S₀ ⊕ S₀, hP.stationary z * blockSymMatrix P₀₀ P₀₁ (Sum.swap z) y := by
      simpa only [Equiv.sumComm_apply, Sum.swap_swap] using
        (Equiv.sum_comp (Equiv.sumComm S₀ S₀) (fun z ↦
          hP.stationary (Sum.swap z) * blockSymMatrix P₀₀ P₀₁ z y)).symm
    rw [hswap]
    simp_rw [blockSymMatrix_apply_swap_left]
    exact congrFun hP.isStationaryMeasure_stationary (Sum.swap y)
  exact congrFun (hP.eq_stationary hπ'_prob hπ'_stat) x

/-- Stationary probability equality on paired copies `Sum.inl i` and `Sum.inr i`. -/
theorem IsUnichain.stationary_inl_eq_inr {P₀₀ P₀₁ : Matrix S₀ S₀ ℝ}
    (hP : (blockSymMatrix P₀₀ P₀₁).IsUnichain) (i : S₀) :
    hP.stationary (Sum.inl i) = hP.stationary (Sum.inr i) := by
  simpa only [Sum.swap_inr] using hP.stationary_swap_eq (Sum.inr i)

/-- **Stationary annihilation of antisymmetric vectors:** `hP.stationary ⬝ᵥ antiVec v = 0`. -/
@[simp]
theorem IsUnichain.stationary_dotProduct_antiVec {P₀₀ P₀₁ : Matrix S₀ S₀ ℝ}
    (hP : (blockSymMatrix P₀₀ P₀₁).IsUnichain) (v : S₀ → ℝ) :
    hP.stationary ⬝ᵥ antiVec v = 0 := by
  simp only [dotProduct, Fintype.sum_sum_type, antiVec_apply_inl, antiVec_apply_inr,
    mul_neg, Finset.sum_neg_distrib]
  have h : ∑ i : S₀, hP.stationary (Sum.inr i) * v i =
      ∑ i : S₀, hP.stationary (Sum.inl i) * v i :=
    Finset.sum_congr rfl fun i _ ↦ by rw [hP.stationary_inl_eq_inr i]
  rw [h, add_neg_cancel]

/-- **Stationary matrix annihilation of antisymmetric vectors:**
`hP.stationaryMatrix *ᵥ antiVec v = 0`. -/
@[simp]
theorem IsUnichain.stationaryMatrix_mulVec_antiVec {P₀₀ P₀₁ : Matrix S₀ S₀ ℝ}
    (hP : (blockSymMatrix P₀₀ P₀₁).IsUnichain) (v : S₀ → ℝ) :
    hP.stationaryMatrix *ᵥ antiVec v = 0 := by
  ext x
  simpa only [Matrix.mulVec, dotProduct, IsUnichain.stationaryMatrix_apply, Pi.zero_apply] using
    hP.stationary_dotProduct_antiVec v

/-- **Unichain invertibility of `1 - P₀₀ + P₀₁`:** if `blockSymMatrix P₀₀ P₀₁` is unichain,
then `1 - P₀₀ + P₀₁` is invertible. -/
theorem IsUnichain.isUnit_one_sub_add_of_blockSymMatrix {P₀₀ P₀₁ : Matrix S₀ S₀ ℝ}
    (hP : (blockSymMatrix P₀₀ P₀₁).IsUnichain) :
    IsUnit (1 - P₀₀ + P₀₁) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro v₁ v₂ hEq
  rw [← sub_eq_zero]
  set v := v₁ - v₂
  let P := blockSymMatrix P₀₀ P₀₁
  have hv_sub : (1 - P₀₀ + P₀₁) *ᵥ v = 0 := by
    rw [Matrix.mulVec_sub, hEq, sub_self]
  have h1Pv : (1 - P) *ᵥ antiVec v = 0 := by
    rw [one_sub_blockSymMatrix_mulVec_antiVec, hv_sub, antiVec_zero]
  have hPv : P *ᵥ antiVec v = antiVec v := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at h1Pv
    exact h1Pv.symm
  have hpow_v (t : ℕ) : (P ^ t) *ᵥ antiVec v = antiVec v := by
    induction t with
    | zero => simp
    | succ t ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, hPv]
  have hces_v (N : ℕ) (hN : 1 ≤ N) :
      ((1 / (N : ℝ)) • ∑ t ∈ Finset.range N, P ^ t) *ᵥ antiVec v = antiVec v := by
    rw [Matrix.smul_mulVec, Matrix.sum_mulVec]
    simp_rw [hpow_v, Finset.sum_const, Finset.card_range]
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [← Nat.cast_smul_eq_nsmul ℝ N (antiVec v), smul_smul, one_div,
      inv_mul_cancel₀ hN0, one_smul]
  have hlim_mulVec :
      Tendsto (fun N : ℕ ↦ ((1 / (N : ℝ)) • ∑ t ∈ Finset.range N, P ^ t) *ᵥ antiVec v)
        atTop (𝓝 (hP.stationaryMatrix *ᵥ antiVec v)) := by
    rw [tendsto_pi_nhds]
    intro i
    simp only [Matrix.mulVec, dotProduct]
    exact tendsto_finsetSum Finset.univ fun j _ ↦
      ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hP.tendsto_cesaro_pow_matrix i) j).mul
        (tendsto_const_nhds (x := antiVec v j)))
  have hv_stat : hP.stationaryMatrix *ᵥ antiVec v = antiVec v :=
    tendsto_nhds_unique hlim_mulVec
      (tendsto_atTop_of_eventually_const (i₀ := 1) fun N hN ↦ hces_v N hN)
  rw [hP.stationaryMatrix_mulVec_antiVec v] at hv_stat
  exact (antiVec_eq_zero_iff v).mp hv_stat.symm

end UnichainSymmetrization

section ValueReductions

variable {S₀ : Type*} [Fintype S₀] [DecidableEq S₀]

private lemma mulVec_eq_iff_eq_inv_mulVec {A : Matrix S₀ S₀ ℝ} (hA : IsUnit A) (v r : S₀ → ℝ) :
    A *ᵥ v = r ↔ v = A⁻¹ *ᵥ r := by
  have hdet := (Matrix.isUnit_iff_isUnit_det A).mp hA
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hdet, Matrix.one_mulVec]
  · rw [h, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet, Matrix.one_mulVec]

/-- **Inclusive Bellman reduction:** when `1 - P₀₀ + P₀₁` is invertible,
`(1 - blockSymMatrix P₀₀ P₀₁) *ᵥ antiVec v = antiVec r₀ ↔ v = (1 - P₀₀ + P₀₁)⁻¹ *ᵥ r₀`. -/
theorem one_sub_blockSymMatrix_mulVec_eq_antiVec_iff {P₀₀ P₀₁ : Matrix S₀ S₀ ℝ}
    (hu : IsUnit (1 - P₀₀ + P₀₁)) (v r₀ : S₀ → ℝ) :
    (1 - blockSymMatrix P₀₀ P₀₁) *ᵥ antiVec v = antiVec r₀ ↔ v = (1 - P₀₀ + P₀₁)⁻¹ *ᵥ r₀ := by
  rw [one_sub_blockSymMatrix_mulVec_antiVec, antiVec_inj, mulVec_eq_iff_eq_inv_mulVec hu]

/-- **Exclusive Bellman reduction:** when `1 - P₀₀ + P₀₁` is invertible,
`antiVec v = (blockSymMatrix P₀₀ P₀₁) *ᵥ (antiVec r₀ + antiVec v) ↔
v = (1 - P₀₀ + P₀₁)⁻¹ *ᵥ ((P₀₀ - P₀₁) *ᵥ r₀)`. -/
theorem blockSymMatrix_mulVec_add_antiVec_iff {P₀₀ P₀₁ : Matrix S₀ S₀ ℝ}
    (hu : IsUnit (1 - P₀₀ + P₀₁)) (v r₀ : S₀ → ℝ) :
    antiVec v = blockSymMatrix P₀₀ P₀₁ *ᵥ (antiVec r₀ + antiVec v) ↔
      v = (1 - P₀₀ + P₀₁)⁻¹ *ᵥ ((P₀₀ - P₀₁) *ᵥ r₀) := by
  have hrewrite :
      (antiVec v = blockSymMatrix P₀₀ P₀₁ *ᵥ (antiVec r₀ + antiVec v)) ↔
        (1 - blockSymMatrix P₀₀ P₀₁) *ᵥ antiVec v = antiVec ((P₀₀ - P₀₁) *ᵥ r₀) := by
    have h1 : blockSymMatrix P₀₀ P₀₁ *ᵥ (antiVec r₀ + antiVec v) =
        antiVec ((P₀₀ - P₀₁) *ᵥ r₀) + blockSymMatrix P₀₀ P₀₁ *ᵥ antiVec v := by
      rw [Matrix.mulVec_add, blockSymMatrix_mulVec_antiVec]
    have h2 : (1 - blockSymMatrix P₀₀ P₀₁) *ᵥ antiVec v =
        antiVec v - blockSymMatrix P₀₀ P₀₁ *ᵥ antiVec v := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    rw [h1, h2]
    exact ⟨sub_eq_of_eq_add, eq_add_of_sub_eq⟩
  rw [hrewrite, one_sub_blockSymMatrix_mulVec_eq_antiVec_iff hu]

/-- **Inclusive-vs-exclusive offset identity:** when `1 - P₀₀ + P₀₁` is invertible,
`(1 - P₀₀ + P₀₁)⁻¹ *ᵥ ((P₀₀ - P₀₁) *ᵥ r₀) = (1 - P₀₀ + P₀₁)⁻¹ *ᵥ r₀ - r₀`. -/
theorem inv_mulVec_sub_mulVec_eq {P₀₀ P₀₁ : Matrix S₀ S₀ ℝ}
    (hu : IsUnit (1 - P₀₀ + P₀₁)) (r₀ : S₀ → ℝ) :
    (1 - P₀₀ + P₀₁)⁻¹ *ᵥ ((P₀₀ - P₀₁) *ᵥ r₀) = (1 - P₀₀ + P₀₁)⁻¹ *ᵥ r₀ - r₀ := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hu
  have hsub : P₀₀ - P₀₁ = 1 - (1 - P₀₀ + P₀₁) := by abel
  rw [hsub, Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one,
    Matrix.nonsing_inv_mul _ hdet, Matrix.sub_mulVec, Matrix.one_mulVec]

/-- Inclusive and exclusive reduced values coincide at every state `i` where `r₀ i = 0`. -/
theorem inv_mulVec_sub_mulVec_apply_of_eq_zero {P₀₀ P₀₁ : Matrix S₀ S₀ ℝ}
    (hu : IsUnit (1 - P₀₀ + P₀₁)) {r₀ : S₀ → ℝ} {i : S₀} (hr : r₀ i = 0) :
    ((1 - P₀₀ + P₀₁)⁻¹ *ᵥ ((P₀₀ - P₀₁) *ᵥ r₀)) i = ((1 - P₀₀ + P₀₁)⁻¹ *ᵥ r₀) i := by
  rw [inv_mulVec_sub_mulVec_eq hu, Pi.sub_apply, hr, sub_zero]

/-- **Deviation-matrix reduction on antisymmetric vectors:** when `P := blockSymMatrix P₀₀ P₀₁`
is unichain, `hP.deviationMatrix *ᵥ antiVec r₀ = antiVec ((1 - P₀₀ + P₀₁)⁻¹ *ᵥ r₀)`. -/
theorem IsUnichain.deviationMatrix_mulVec_antiVec {P₀₀ P₀₁ : Matrix S₀ S₀ ℝ}
    (hP : (blockSymMatrix P₀₀ P₀₁).IsUnichain) (r₀ : S₀ → ℝ) :
    hP.deviationMatrix *ᵥ antiVec r₀ = antiVec ((1 - P₀₀ + P₀₁)⁻¹ *ᵥ r₀) := by
  let P := blockSymMatrix P₀₀ P₀₁
  have hu := hP.isUnit_one_sub_add_of_blockSymMatrix
  let h : S₀ ⊕ S₀ → ℝ := antiVec ((1 - P₀₀ + P₀₁)⁻¹ *ᵥ r₀)
  have hh_poisson : (1 - P) *ᵥ h = antiVec r₀ - (hP.stationary ⬝ᵥ antiVec r₀) • 1 := by
    have h1 : (1 - P) *ᵥ h = antiVec r₀ := by
      rw [one_sub_blockSymMatrix_mulVec_eq_antiVec_iff hu]
    rw [h1, hP.stationary_dotProduct_antiVec, zero_smul, sub_zero]
  have heq := hP.eq_deviationMatrix_mulVec_add_smul_one_of_one_sub_mulVec hh_poisson
  rw [hP.stationary_dotProduct_antiVec, zero_smul, add_zero] at heq
  exact heq.symm

/-- **Infinite-horizon inclusive series convergence under closed-class aperiodicity:** if
`P := blockSymMatrix P₀₀ P₀₁` is unichain and aperiodic on its unique closed communicating class,
then `∑ t < N, (P ^ t) *ᵥ antiVec r₀ → antiVec ((1 - P₀₀ + P₀₁)⁻¹ *ᵥ r₀)`. -/
theorem IsUnichain.tendsto_sum_blockSymMatrix_pow_mulVec_antiVec_of_isAperiodic_on_closedClass
    {P₀₀ P₀₁ : Matrix S₀ S₀ ℝ} (hP : (blockSymMatrix P₀₀ P₀₁).IsUnichain)
    (hAp : ∀ x ∈ hP.uniqueClosedClass,
      ∃ N : ℕ, ∀ k : ℕ, N ≤ k → 0 < (blockSymMatrix P₀₀ P₀₁ ^ k) x x)
    (r₀ : S₀ → ℝ) :
    Tendsto (fun N : ℕ ↦ ∑ t ∈ Finset.range N, (blockSymMatrix P₀₀ P₀₁ ^ t) *ᵥ antiVec r₀)
      atTop (𝓝 (antiVec ((1 - P₀₀ + P₀₁)⁻¹ *ᵥ r₀))) := by
  let P := blockSymMatrix P₀₀ P₀₁
  have hmat := hP.tendsto_sum_pow_sub_stationaryMatrix_of_isAperiodic_on_closedClass hAp
  have hvec :
      Tendsto (fun N : ℕ ↦ (∑ t ∈ Finset.range N, (P ^ t - hP.stationaryMatrix)) *ᵥ antiVec r₀)
        atTop (𝓝 (hP.deviationMatrix *ᵥ antiVec r₀)) := by
    rw [tendsto_pi_nhds]
    intro i
    simp only [Matrix.mulVec, dotProduct]
    exact tendsto_finsetSum Finset.univ fun j _ ↦
      ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hmat i) j).mul
        (tendsto_const_nhds (x := antiVec r₀ j)))
  rw [hP.deviationMatrix_mulVec_antiVec] at hvec
  refine hvec.congr fun N ↦ ?_
  rw [Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Matrix.sub_mulVec, hP.stationaryMatrix_mulVec_antiVec, sub_zero]

/-- **Infinite-horizon exclusive series convergence under closed-class aperiodicity:** if
`P := blockSymMatrix P₀₀ P₀₁` is unichain and aperiodic on its unique closed communicating class,
then `∑ t < N, (P ^ (t + 1)) *ᵥ antiVec r₀ → antiVec ((1 - P₀₀ + P₀₁)⁻¹ *ᵥ ((P₀₀ - P₀₁) *ᵥ r₀))`.
-/
theorem IsUnichain.tendsto_sum_blockSymMatrix_pow_succ_mulVec_antiVec_of_isAperiodic_on_closedClass
    {P₀₀ P₀₁ : Matrix S₀ S₀ ℝ} (hP : (blockSymMatrix P₀₀ P₀₁).IsUnichain)
    (hAp : ∀ x ∈ hP.uniqueClosedClass,
      ∃ N : ℕ, ∀ k : ℕ, N ≤ k → 0 < (blockSymMatrix P₀₀ P₀₁ ^ k) x x)
    (r₀ : S₀ → ℝ) :
    Tendsto
        (fun N : ℕ ↦ ∑ t ∈ Finset.range N, (blockSymMatrix P₀₀ P₀₁ ^ (t + 1)) *ᵥ antiVec r₀)
        atTop (𝓝 (antiVec ((1 - P₀₀ + P₀₁)⁻¹ *ᵥ ((P₀₀ - P₀₁) *ᵥ r₀)))) := by
  simpa only [pow_succ, ← Matrix.mulVec_mulVec, blockSymMatrix_mulVec_antiVec] using
    hP.tendsto_sum_blockSymMatrix_pow_mulVec_antiVec_of_isAperiodic_on_closedClass hAp
      ((P₀₀ - P₀₁) *ᵥ r₀)

/-- **Reduced partial-sum convergence on `S₀` under closed-class aperiodicity:**
`∑ t < N, (P₀₀ - P₀₁) ^ t *ᵥ r₀ → (1 - P₀₀ + P₀₁)⁻¹ *ᵥ r₀`. -/
theorem IsUnichain.tendsto_sum_sub_pow_mulVec_of_isAperiodic_on_closedClass
    {P₀₀ P₀₁ : Matrix S₀ S₀ ℝ} (hP : (blockSymMatrix P₀₀ P₀₁).IsUnichain)
    (hAp : ∀ x ∈ hP.uniqueClosedClass,
      ∃ N : ℕ, ∀ k : ℕ, N ≤ k → 0 < (blockSymMatrix P₀₀ P₀₁ ^ k) x x)
    (r₀ : S₀ → ℝ) :
    Tendsto (fun N : ℕ ↦ ∑ t ∈ Finset.range N, (P₀₀ - P₀₁) ^ t *ᵥ r₀)
      atTop (𝓝 ((1 - P₀₀ + P₀₁)⁻¹ *ᵥ r₀)) := by
  have h := hP.tendsto_sum_blockSymMatrix_pow_mulVec_antiVec_of_isAperiodic_on_closedClass hAp r₀
  rw [tendsto_pi_nhds] at h ⊢
  intro i
  simpa only [Finset.sum_apply, blockSymMatrix_pow_mulVec_antiVec, antiVec_apply_inl] using
    h (Sum.inl i)

/-- **Unconditional Cesàro convergence for unichain block-symmetric chains (inclusive):**
for any unichain `P := blockSymMatrix P₀₀ P₀₁` (possibly periodic),
`(1 / N) • ∑ n < N, ∑ t < n, (P ^ t) *ᵥ antiVec r₀ → antiVec ((1 - P₀₀ + P₀₁)⁻¹ *ᵥ r₀)`. -/
theorem IsUnichain.tendsto_cesaro_sum_blockSymMatrix_pow_mulVec_antiVec
    {P₀₀ P₀₁ : Matrix S₀ S₀ ℝ} (hP : (blockSymMatrix P₀₀ P₀₁).IsUnichain) (r₀ : S₀ → ℝ) :
    Tendsto (fun N : ℕ ↦
      (1 / (N : ℝ)) • ∑ n ∈ Finset.range N,
        ∑ t ∈ Finset.range n, (blockSymMatrix P₀₀ P₀₁ ^ t) *ᵥ antiVec r₀)
      atTop (𝓝 (antiVec ((1 - P₀₀ + P₀₁)⁻¹ *ᵥ r₀))) := by
  let P := blockSymMatrix P₀₀ P₀₁
  have hmat := hP.tendsto_cesaro_sum_pow_sub_stationaryMatrix
  have hvec :
      Tendsto (fun N : ℕ ↦
        ((1 / (N : ℝ)) • ∑ n ∈ Finset.range N,
          ∑ t ∈ Finset.range n, (P ^ t - hP.stationaryMatrix)) *ᵥ antiVec r₀)
        atTop (𝓝 (hP.deviationMatrix *ᵥ antiVec r₀)) := by
    rw [tendsto_pi_nhds]
    intro i
    simp only [Matrix.mulVec, dotProduct]
    exact tendsto_finsetSum Finset.univ fun j _ ↦
      ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hmat i) j).mul
        (tendsto_const_nhds (x := antiVec r₀ j)))
  rw [hP.deviationMatrix_mulVec_antiVec] at hvec
  refine hvec.congr fun N ↦ ?_
  rw [Matrix.smul_mulVec, Matrix.sum_mulVec]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Matrix.sub_mulVec, hP.stationaryMatrix_mulVec_antiVec, sub_zero]

/-- **Unconditional Cesàro convergence for unichain block-symmetric chains (exclusive):**
`(1 / N) • ∑ n < N, ∑ t < n, (P ^ (t + 1)) *ᵥ antiVec r₀ →
antiVec ((1 - P₀₀ + P₀₁)⁻¹ *ᵥ ((P₀₀ - P₀₁) *ᵥ r₀))`. -/
theorem IsUnichain.tendsto_cesaro_sum_blockSymMatrix_pow_succ_mulVec_antiVec
    {P₀₀ P₀₁ : Matrix S₀ S₀ ℝ} (hP : (blockSymMatrix P₀₀ P₀₁).IsUnichain) (r₀ : S₀ → ℝ) :
    Tendsto (fun N : ℕ ↦
      (1 / (N : ℝ)) • ∑ n ∈ Finset.range N,
        ∑ t ∈ Finset.range n, (blockSymMatrix P₀₀ P₀₁ ^ (t + 1)) *ᵥ antiVec r₀)
      atTop (𝓝 (antiVec ((1 - P₀₀ + P₀₁)⁻¹ *ᵥ ((P₀₀ - P₀₁) *ᵥ r₀)))) := by
  simpa only [pow_succ, ← Matrix.mulVec_mulVec, blockSymMatrix_mulVec_antiVec] using
    hP.tendsto_cesaro_sum_blockSymMatrix_pow_mulVec_antiVec ((P₀₀ - P₀₁) *ᵥ r₀)

/-- **Discounted reduced invertibility:** if `blockSymMatrix P₀₀ P₀₁` is row-stochastic and
`0 ≤ γ < 1`, then `1 - γ • (P₀₀ - P₀₁)` is invertible. -/
theorem isUnit_one_sub_smul_sub_of_blockSymMatrix {P₀₀ P₀₁ : Matrix S₀ S₀ ℝ}
    (hP : IsStochasticMatrix (blockSymMatrix P₀₀ P₀₁)) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    IsUnit (1 - γ • (P₀₀ - P₀₁)) := by
  refine isUnit_one_sub_of_pow_sum_lt_one ⟨1, le_rfl, fun i ↦ ?_⟩
  simp only [pow_one, Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hγ₀,
    ← Finset.mul_sum]
  have hle := sum_abs_sub_pow_le_one hP 1 i
  rw [pow_one] at hle
  exact (mul_le_of_le_one_right hγ₀ hle).trans_lt hγ₁

/-- **Discounted antisymmetric block resolvent identity:** if `blockSymMatrix P₀₀ P₀₁` is
row-stochastic and `0 ≤ γ < 1`, then
`(1 - γ • blockSymMatrix P₀₀ P₀₁)⁻¹ *ᵥ antiVec r₀ = antiVec ((1 - γ • (P₀₀ - P₀₁))⁻¹ *ᵥ r₀)`. -/
theorem one_sub_smul_blockSymMatrix_inv_mulVec_antiVec {P₀₀ P₀₁ : Matrix S₀ S₀ ℝ}
    (hP : IsStochasticMatrix (blockSymMatrix P₀₀ P₀₁)) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (r₀ : S₀ → ℝ) :
    (1 - γ • blockSymMatrix P₀₀ P₀₁)⁻¹ *ᵥ antiVec r₀ =
      antiVec ((1 - γ • (P₀₀ - P₀₁))⁻¹ *ᵥ r₀) := by
  have hP_unit := isUnit_one_sub_smul_of_isStochasticMatrix hP hγ₀ hγ₁
  have hP_det := (Matrix.isUnit_iff_isUnit_det _).mp hP_unit
  have hsub_unit := isUnit_one_sub_smul_sub_of_blockSymMatrix hP hγ₀ hγ₁
  have hsub_det := (Matrix.isUnit_iff_isUnit_det _).mp hsub_unit
  let v : S₀ → ℝ := (1 - γ • (P₀₀ - P₀₁))⁻¹ *ᵥ r₀
  have hmul : (1 - γ • blockSymMatrix P₀₀ P₀₁) *ᵥ antiVec v = antiVec r₀ := by
    have h1 : (1 - γ • (P₀₀ - P₀₁)) *ᵥ v = r₀ := by
      dsimp only [v]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hsub_det, Matrix.one_mulVec]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, blockSymMatrix_mulVec_antiVec,
      ← antiVec_smul, ← antiVec_sub]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] at h1
    rw [h1]
  calc (1 - γ • blockSymMatrix P₀₀ P₀₁)⁻¹ *ᵥ antiVec r₀
      = (1 - γ • blockSymMatrix P₀₀ P₀₁)⁻¹ *ᵥ
          ((1 - γ • blockSymMatrix P₀₀ P₀₁) *ᵥ antiVec v) := by rw [hmul]
    _ = antiVec v := by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hP_det, Matrix.one_mulVec]

/-- **Discounted symmetric block resolvent identity:** if `blockSymMatrix P₀₀ P₀₁` is
row-stochastic and `0 ≤ γ < 1`, then
`(1 - γ • blockSymMatrix P₀₀ P₀₁)⁻¹ *ᵥ symVec r₀ = symVec ((1 - γ • (P₀₀ + P₀₁))⁻¹ *ᵥ r₀)`. -/
theorem one_sub_smul_blockSymMatrix_inv_mulVec_symVec {P₀₀ P₀₁ : Matrix S₀ S₀ ℝ}
    (hP : IsStochasticMatrix (blockSymMatrix P₀₀ P₀₁)) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (r₀ : S₀ → ℝ) :
    (1 - γ • blockSymMatrix P₀₀ P₀₁)⁻¹ *ᵥ symVec r₀ =
      symVec ((1 - γ • (P₀₀ + P₀₁))⁻¹ *ᵥ r₀) := by
  have hP_unit := isUnit_one_sub_smul_of_isStochasticMatrix hP hγ₀ hγ₁
  have hP_det := (Matrix.isUnit_iff_isUnit_det _).mp hP_unit
  have hadd_unit :=
    isUnit_one_sub_smul_of_isStochasticMatrix (isStochasticMatrix_add_of_blockSymMatrix hP) hγ₀ hγ₁
  have hadd_det := (Matrix.isUnit_iff_isUnit_det _).mp hadd_unit
  let v : S₀ → ℝ := (1 - γ • (P₀₀ + P₀₁))⁻¹ *ᵥ r₀
  have hmul : (1 - γ • blockSymMatrix P₀₀ P₀₁) *ᵥ symVec v = symVec r₀ := by
    have h1 : (1 - γ • (P₀₀ + P₀₁)) *ᵥ v = r₀ := by
      dsimp only [v]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hadd_det, Matrix.one_mulVec]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, blockSymMatrix_mulVec_symVec,
      ← symVec_smul, ← symVec_sub]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] at h1
    rw [h1]
  calc (1 - γ • blockSymMatrix P₀₀ P₀₁)⁻¹ *ᵥ symVec r₀
      = (1 - γ • blockSymMatrix P₀₀ P₀₁)⁻¹ *ᵥ
          ((1 - γ • blockSymMatrix P₀₀ P₀₁) *ᵥ symVec v) := by rw [hmul]
    _ = symVec v := by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hP_det, Matrix.one_mulVec]

end ValueReductions

/-! ### 5. Non-vacuity and sharpness witnesses on `Fin 1` -/

section Witnesses

/-- **Sharpness of unichain / contraction hypotheses:** on `Fin 1`, `P₀₀ = 1` and `P₀₁ = 0` give
a row-stochastic `blockSymMatrix` for which `1 - P₀₀ + P₀₁ = 0` is not invertible. -/
theorem not_isUnit_one_sub_add_finOne_diag :
    IsStochasticMatrix (blockSymMatrix (1 : Matrix (Fin 1) (Fin 1) ℝ) 0) ∧
      ¬ IsUnit ((1 : Matrix (Fin 1) (Fin 1) ℝ) - 1 + 0) := by
  refine ⟨(isStochasticMatrix_blockSymMatrix_iff _ _).mpr ⟨fun i j ↦ ?_, fun _ _ ↦ le_rfl,
    fun i ↦ ?_⟩, ?_⟩
  · fin_cases i; fin_cases j; norm_num [Matrix.one_apply]
  · fin_cases i; norm_num [Matrix.one_apply]
  · rw [sub_self, zero_add]
    rintro ⟨u, hu⟩
    have h := u.mul_inv
    rw [hu, zero_mul] at h
    exact zero_ne_one (α := ℝ) (by simpa using congrFun (congrFun h 0) 0)

/-- **Sharpness of strict contraction:** on `Fin 1`, `P₀₀ = 0` and `P₀₁ = 1` yield a row-stochastic
(periodic unichain) `blockSymMatrix` where `1 - P₀₀ + P₀₁ = 2 • 1` is invertible with inverse
`(1 / 2) • 1`, even though `∑ j, |((P₀₀ - P₀₁) ^ k) i j| = 1` for every `k : ℕ`. -/
theorem isUnit_one_sub_add_finOne_swap :
    IsStochasticMatrix (blockSymMatrix (0 : Matrix (Fin 1) (Fin 1) ℝ) 1) ∧
      IsUnit ((1 : Matrix (Fin 1) (Fin 1) ℝ) - 0 + 1) ∧
      ((1 : Matrix (Fin 1) (Fin 1) ℝ) - 0 + 1)⁻¹ = (1 / 2 : ℝ) • 1 ∧
      ∀ (k : ℕ) (i : Fin 1),
        ∑ j : Fin 1, |(((0 : Matrix (Fin 1) (Fin 1) ℝ) - 1) ^ k) i j| = 1 := by
  have hstoch : IsStochasticMatrix (blockSymMatrix (0 : Matrix (Fin 1) (Fin 1) ℝ) 1) := by
    refine (isStochasticMatrix_blockSymMatrix_iff _ _).mpr ⟨fun _ _ ↦ le_rfl, fun i j ↦ ?_,
      fun i ↦ ?_⟩
    · fin_cases i; fin_cases j; norm_num [Matrix.one_apply]
    · fin_cases i; norm_num [Matrix.one_apply]
  have h2 : (1 : Matrix (Fin 1) (Fin 1) ℝ) - 0 + 1 = (2 : ℝ) • 1 := by
    ext i j
    fin_cases i; fin_cases j; norm_num [Matrix.one_apply]
  have hmul : ((1 : Matrix (Fin 1) (Fin 1) ℝ) - 0 + 1) * ((1 / 2 : ℝ) • 1) = 1 := by
    rw [h2, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    norm_num
  have hunit : IsUnit ((1 : Matrix (Fin 1) (Fin 1) ℝ) - 0 + 1) :=
    ⟨⟨(1 : Matrix (Fin 1) (Fin 1) ℝ) - 0 + 1, (1 / 2 : ℝ) • 1, hmul, mul_eq_one_comm.mp hmul⟩,
      rfl⟩
  have hinv : ((1 : Matrix (Fin 1) (Fin 1) ℝ) - 0 + 1)⁻¹ = (1 / 2 : ℝ) • 1 :=
    Matrix.inv_eq_right_inv hmul
  have hpow (k : ℕ) : ((0 : Matrix (Fin 1) (Fin 1) ℝ) - 1) ^ k = (-1 : ℝ) ^ k • 1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih, zero_sub, Matrix.smul_mul, Matrix.mul_neg, Matrix.mul_one, smul_neg,
        ← neg_smul, pow_succ, mul_neg_one]
  refine ⟨hstoch, hunit, hinv, fun k i ↦ ?_⟩
  fin_cases i
  rw [hpow k]
  simp

/-- **Concrete aperiodic unichain witness on `Fin 1`:** taking `P₀₀ = (1 / 2) • 1` and
`P₀₁ = (1 / 2) • 1` yields a unichain `blockSymMatrix` that is aperiodic on its closed class and
satisfies `∑ t < N, (P ^ t) *ᵥ antiVec r₀ → antiVec r₀`. -/
theorem isUnichain_finOne_aperiodic_witness :
    let P₀₀ : Matrix (Fin 1) (Fin 1) ℝ := (1 / 2 : ℝ) • 1
    let P₀₁ : Matrix (Fin 1) (Fin 1) ℝ := (1 / 2 : ℝ) • 1
    let P := blockSymMatrix P₀₀ P₀₁
    ∃ hP : P.IsUnichain,
      (∀ x ∈ hP.uniqueClosedClass, ∃ N : ℕ, ∀ k : ℕ, N ≤ k → 0 < (P ^ k) x x) ∧
      ∀ r₀ : Fin 1 → ℝ,
        Tendsto (fun N : ℕ ↦ ∑ t ∈ Finset.range N, (P ^ t) *ᵥ antiVec r₀) atTop
          (𝓝 (antiVec r₀)) := by
  let P₀₀ : Matrix (Fin 1) (Fin 1) ℝ := (1 / 2 : ℝ) • 1
  let P₀₁ : Matrix (Fin 1) (Fin 1) ℝ := (1 / 2 : ℝ) • 1
  let P := blockSymMatrix P₀₀ P₀₁
  have hstoch : IsStochasticMatrix P := by
    refine (isStochasticMatrix_blockSymMatrix_iff _ _).mpr ⟨fun i j ↦ ?_, fun i j ↦ ?_,
      fun i ↦ ?_⟩
    · fin_cases i; fin_cases j; norm_num [P₀₀]
    · fin_cases i; fin_cases j; norm_num [P₀₁]
    · fin_cases i; norm_num [P₀₀, P₀₁]
  have hP_entry (x y : Fin 1 ⊕ Fin 1) : P x y = 1 / 2 := by
    rcases x with (i | i) <;> rcases y with (j | j) <;>
      fin_cases i <;> fin_cases j <;> norm_num [P, P₀₀, P₀₁]
  have hP_sq : P * P = P := by
    ext x y
    rw [Matrix.mul_apply]
    simp_rw [hP_entry]
    norm_num [Fintype.sum_sum_type]
  have hP_pow (k : ℕ) (hk : 1 ≤ k) : P ^ k = P := by
    induction k with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => simp
      | succ k => rw [pow_succ, ih (by omega), hP_sq]
  have hP : P.IsUnichain := by
    rw [isUnichain_iff_exists_forall_pow_pos hstoch]
    refine ⟨Sum.inl 0, fun x ↦ ⟨1, ?_⟩⟩
    rw [pow_one, hP_entry]
    norm_num
  have hAp : ∀ x ∈ hP.uniqueClosedClass, ∃ N : ℕ, ∀ k : ℕ, N ≤ k → 0 < (P ^ k) x x :=
    fun x _ ↦ ⟨1, fun k hk ↦ by rw [hP_pow k hk, hP_entry]; norm_num⟩
  have hinv : (1 - P₀₀ + P₀₁)⁻¹ = 1 := by
    have h1 : (1 - P₀₀ + P₀₁ : Matrix (Fin 1) (Fin 1) ℝ) = 1 := by
      simp [P₀₀, P₀₁]
    rw [h1]
    exact Matrix.inv_eq_right_inv (Matrix.one_mul 1)
  refine ⟨hP, hAp, fun r₀ ↦ ?_⟩
  simpa only [hinv, Matrix.one_mulVec] using
    hP.tendsto_sum_blockSymMatrix_pow_mulVec_antiVec_of_isAperiodic_on_closedClass hAp r₀

end Witnesses

end Matrix

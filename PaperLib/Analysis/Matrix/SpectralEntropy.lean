module

public import PaperLib.Analysis.Matrix.SpectralConcentration
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Nuclear Spectral Weights, Nuclear Spectral Entropy, and Matrix Exponential Flow

For a finite matrix $A \in M_{m \times n}(\mathbb{K})$ over `[RCLike 𝕜]` ($\mathbb{K} \in
\{\mathbb{R}, \mathbb{C}\}$), this module develops the linear (nuclear) singular-value
spectral distribution and related analytic estimates:

1. **Nuclear spectral weights (`Matrix.nuclearSpectralWeights`)**: normalized linear
   singular-value weights $p_i^{\mathrm{nuc}}(A) = \sigma_i(A) / \sum_j \sigma_j(A)$ (`0` when
   $A = 0$), simplex and antitonicity properties, scaling/adjoint/unitary invariances, rank-one
   and `Matrix.vecMulVec` characterizations, and PSD `eigenvalues₀` specialization.
2. **Nuclear spectral entropy (`Matrix.nuclearSpectralEntropy`)**: $H_{\mathrm{nuc}}(A) =
   \sum_i \mathrm{negMulLog}(p_i^{\mathrm{nuc}}(A))$, vanishing iff `A.rank ≤ 1`, bounds
   $H_{\mathrm{nuc}}(A) \le \log(\mathrm{rank}(A)) \le \log \min(|m|, |n|)$ with flat-spectrum
   equality characterizations, invariances, and Schur-concavity (`TauCeti.MajorizedBy`).
3. **Entropy–norm bounds**: lower bound $-\log p_0^{\mathrm{nuc}}(A) \le H_{\mathrm{nuc}}(A)$,
   Frobenius–operator–entropy upper bound $\|A\|_{\mathrm{F}}^2 \le \|A\|_{\mathrm{op}}^2
   \exp(H_{\mathrm{nuc}}(A))$, and Jensen lower bound $\exp(-H_{\mathrm{nuc}}(A)) \le
   \sum_i p_i^{\mathrm{nuc}}(A)^2$.
4. **Top-$\alpha$ prefix singular concentration (`Matrix.prefixSingularConcentration`)**: fraction
   of nuclear norm captured by the top $\lceil \alpha \min(|m|, |n|) \rceil$ singular values,
   with monotonicity, invariances, and linear lower bound $\min(1, \alpha)$ for $A \neq 0$.
5. **Symmetric matrix exponential ODE & Parseval identity**: orthogonal diagonalization of
   $\exp(-(t K))$, existence and uniqueness of solutions to $f'(t) = -K(f(t) - y)$ on
   `EuclideanSpace ℝ ι`, and the eigenbasis Parseval formula for
   $\|v - \exp(-(t K)) v\|_2^2$.
6. **Concrete `Fin 2` and `Fin 3` witnesses**: rank-1 outer product, scaled identity, unequal
   diagonal, $3 \times 3$ strict Jensen gap, non-diagonal symmetric PSD, strict Schur-concavity,
   and non-diagonal symmetric $2 \times 2$ exponential Parseval check.

## Main declarations

- `Matrix.nuclearSpectralWeights`, `Matrix.nuclearSpectralWeights_def`,
  `Matrix.nuclearSpectralWeights_apply`, `Matrix.nuclearSpectralWeights_nonneg`,
  `Matrix.nuclearSpectralWeights_le_one`, `Matrix.nuclearSpectralWeights_antitone`,
  `Matrix.nuclearSpectralWeights_zero`, `Matrix.sum_nuclearSpectralWeights_eq_one`,
  `Matrix.nuclearSpectralWeights_eq_zero_iff`, `Matrix.nuclearSpectralWeights_pos_iff`,
  `Matrix.nuclearSpectralWeights_smul`, `Matrix.nuclearSpectralWeights_real_smul`,
  `Matrix.nuclearSpectralWeights_conjTranspose_apply`,
  `Matrix.nuclearSpectralWeights_conjTranspose`, `Matrix.nuclearSpectralWeights_unitary_mul`,
  `Matrix.nuclearSpectralWeights_mul_unitary`, `Matrix.nuclearSpectralWeights_eq_single_zero_iff`,
  `Matrix.nuclearSpectralWeights_vecMulVec`,
  `Matrix.PosSemidef.nuclearSpectralWeights_apply_eq_eigenvalues₀`.
- `Matrix.nuclearSpectralEntropy`, `Matrix.nuclearSpectralEntropy_def`,
  `Matrix.nuclearSpectralEntropy_zero`, `Matrix.nuclearSpectralEntropy_nonneg`,
  `Matrix.nuclearSpectralEntropy_eq_zero_iff`,
  `Matrix.nuclearSpectralEntropy_eq_zero_iff_zero_or_rank_one`,
  `Matrix.nuclearSpectralEntropy_le_log_rank`, `Matrix.nuclearSpectralEntropy_le_log_min_card`,
  `Matrix.nuclearSpectralEntropy_eq_log_rank_iff`,
  `Matrix.nuclearSpectralEntropy_eq_log_min_card_iff`,
  `Matrix.nuclearSpectralEntropy_smul`, `Matrix.nuclearSpectralEntropy_real_smul`,
  `Matrix.nuclearSpectralEntropy_conjTranspose`, `Matrix.nuclearSpectralEntropy_unitary_mul`,
  `Matrix.nuclearSpectralEntropy_mul_unitary`,
  `Matrix.nuclearSpectralEntropy_ge_of_majorizedBy_finCongr`,
  `Matrix.nuclearSpectralEntropy_ge_of_majorizedBy`.
- `Matrix.neg_log_nuclearSpectralWeights_zero_le_nuclearSpectralEntropy`,
  `Matrix.sum_sq_singularValuesFin_le_l2_opNorm_sq_mul_exp_nuclearSpectralEntropy`,
  `Matrix.frobenius_norm_sq_le_l2_opNorm_sq_mul_exp_nuclearSpectralEntropy`,
  `Matrix.exp_neg_nuclearSpectralEntropy_le_sum_sq_nuclearSpectralWeights`.
- `Matrix.prefixSingularConcentration`, `Matrix.prefixSingularConcentration_def`,
  `Matrix.prefixSingularConcentration_eq_sum_nuclearSpectralWeights`,
  `Matrix.prefixSingularConcentration_zero_matrix`,
  `Matrix.prefixSingularConcentration_nonneg`, `Matrix.prefixSingularConcentration_le_one`,
  `Matrix.prefixSingularConcentration_eq_one_of_one_le`,
  `Matrix.prefixSingularConcentration_mono_right`,
  `Matrix.prefixSingularConcentration_smul`, `Matrix.prefixSingularConcentration_real_smul`,
  `Matrix.prefixSingularConcentration_conjTranspose`,
  `Matrix.prefixSingularConcentration_unitary_mul`,
  `Matrix.prefixSingularConcentration_mul_unitary`,
  `Matrix.prefixSingularConcentration_ge_of_ne_zero`.
- `Matrix.IsSymm.exp_neg_smul_eq_orthogonal_conj`,
  `Matrix.IsSymm.hasDerivAt_add_exp_neg_smul_mulVec`,
  `Matrix.IsSymm.eq_add_exp_neg_smul_mulVec_of_hasDerivAt`,
  `Matrix.IsSymm.norm_sq_sub_exp_neg_smul_mulVec`.
-/

@[expose] public section

noncomputable section

open Finset
open scoped BigOperators ComplexOrder InnerProductSpace

namespace Matrix

/-! ### 1. Nuclear Spectral Weights -/

section NuclearSpectralWeights

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]

/-- Normalized linear (nuclear) singular-value weights
`pᵢⁿᵘᶜ(A) = σᵢ(A) / ∑_j σ_j(A)` (`0` if `A = 0`). -/
def nuclearSpectralWeights (A : Matrix m n 𝕜) :
    Fin (min (Fintype.card m) (Fintype.card n)) → ℝ :=
  fun i ↦ A.singularValuesFin i / ∑ j, A.singularValuesFin j

/-- Definitional formula for `Matrix.nuclearSpectralWeights`. -/
theorem nuclearSpectralWeights_def (A : Matrix m n 𝕜) :
    A.nuclearSpectralWeights = fun i ↦ A.singularValuesFin i / ∑ j, A.singularValuesFin j :=
  rfl

/-- Pointwise evaluation of `Matrix.nuclearSpectralWeights`. -/
@[simp, grind =]
theorem nuclearSpectralWeights_apply (A : Matrix m n 𝕜)
    (i : Fin (min (Fintype.card m) (Fintype.card n))) :
    A.nuclearSpectralWeights i = A.singularValuesFin i / ∑ j, A.singularValuesFin j :=
  rfl

/-- Every nuclear spectral weight is nonnegative. -/
theorem nuclearSpectralWeights_nonneg (A : Matrix m n 𝕜)
    (i : Fin (min (Fintype.card m) (Fintype.card n))) : 0 ≤ A.nuclearSpectralWeights i :=
  div_nonneg (A.singularValuesFin_nonneg i)
    (Finset.sum_nonneg fun j _ ↦ A.singularValuesFin_nonneg j)

/-- Every nuclear spectral weight is at most `1`. -/
theorem nuclearSpectralWeights_le_one (A : Matrix m n 𝕜)
    (i : Fin (min (Fintype.card m) (Fintype.card n))) : A.nuclearSpectralWeights i ≤ 1 := by
  have hsum_nn : 0 ≤ ∑ j, A.singularValuesFin j :=
    Finset.sum_nonneg fun j _ ↦ A.singularValuesFin_nonneg j
  rcases hsum_nn.eq_or_lt with h0 | hpos
  · rw [nuclearSpectralWeights_apply, ← h0, div_zero]; exact zero_le_one
  · rw [nuclearSpectralWeights_apply, div_le_one hpos]
    exact Finset.single_le_sum (fun j _ ↦ A.singularValuesFin_nonneg j) (Finset.mem_univ i)

/-- The nuclear spectral weights are listed in nonincreasing (antitone) order. -/
theorem nuclearSpectralWeights_antitone (A : Matrix m n 𝕜) :
    Antitone A.nuclearSpectralWeights := fun _ _ hij ↦
  div_le_div_of_nonneg_right (A.singularValuesFin_antitone hij)
    (Finset.sum_nonneg fun j _ ↦ A.singularValuesFin_nonneg j)

/-- All nuclear spectral weights of the zero matrix vanish. -/
@[simp, grind =]
theorem nuclearSpectralWeights_zero : (0 : Matrix m n 𝕜).nuclearSpectralWeights = 0 := by
  ext i; simp

private lemma sum_singularValuesFin_pos_of_ne_zero {A : Matrix m n 𝕜} (hA : A ≠ 0) :
    0 < ∑ i, A.singularValuesFin i := by
  have hne : A.singularValuesFin ≠ 0 := mt (singularValuesFin_eq_zero_iff A).mp hA
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  exact lt_of_lt_of_le ((A.singularValuesFin_nonneg i).lt_of_ne' hi)
    (Finset.single_le_sum (fun j _ ↦ A.singularValuesFin_nonneg j) (Finset.mem_univ i))

private lemma min_card_pos_of_ne_zero {A : Matrix m n 𝕜} (hA : A ≠ 0) :
    0 < min (Fintype.card m) (Fintype.card n) := by
  by_contra hle; have h0 : Fintype.card m = 0 ∨ Fintype.card n = 0 := by omega
  apply hA; ext a b; rcases h0 with hm | hn
  · exact (Fintype.card_eq_zero_iff.mp hm).elim a
  · exact (Fintype.card_eq_zero_iff.mp hn).elim b

omit [Fintype m] in
private lemma rank_eq_zero_iff_eq_zero (A : Matrix m n 𝕜) : A.rank = 0 ↔ A = 0 := by
  classical
  refine ⟨fun hr ↦ ?_, fun h ↦ h ▸ Matrix.rank_zero⟩
  by_contra hA
  obtain ⟨a, b, hab⟩ : ∃ a b, A a b ≠ 0 := by
    by_contra h0; push Not at h0; exact hA (Matrix.ext h0)
  have hcol : A.col b ≠ 0 := fun hc ↦ hab (congrFun hc a)
  have hmem : A.col b ∈ LinearMap.range A.mulVecLin := ⟨Pi.single b 1, by ext i; simp⟩
  have hbot : LinearMap.range A.mulVecLin = ⊥ :=
    Submodule.finrank_eq_zero.mp (by simpa [Matrix.rank] using hr)
  rw [hbot] at hmem; exact hcol hmem

omit [Fintype m] in
private lemma rank_pos_of_ne_zero {A : Matrix m n 𝕜} (hA : A ≠ 0) : 0 < A.rank :=
  Nat.pos_of_ne_zero (mt (rank_eq_zero_iff_eq_zero A).mp hA)

/-- For any nonzero matrix `A`, the nuclear spectral weights sum to `1`. -/
theorem sum_nuclearSpectralWeights_eq_one {A : Matrix m n 𝕜} (hA : A ≠ 0) :
    ∑ i, A.nuclearSpectralWeights i = 1 := by
  have hpos := sum_singularValuesFin_pos_of_ne_zero hA
  simp_rw [nuclearSpectralWeights_apply, ← Finset.sum_div]; exact div_self hpos.ne'

/-- `A.nuclearSpectralWeights` vanishes identically iff `A = 0`. -/
@[simp]
theorem nuclearSpectralWeights_eq_zero_iff (A : Matrix m n 𝕜) :
    A.nuclearSpectralWeights = 0 ↔ A = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ nuclearSpectralWeights_zero⟩
  by_contra hA; have hsum := sum_nuclearSpectralWeights_eq_one hA; rw [h] at hsum; simp at hsum

/-- `0 < A.nuclearSpectralWeights i` if and only if `(i : ℕ) < A.rank`. -/
theorem nuclearSpectralWeights_pos_iff (A : Matrix m n 𝕜)
    (i : Fin (min (Fintype.card m) (Fintype.card n))) :
    0 < A.nuclearSpectralWeights i ↔ (i : ℕ) < A.rank := by
  by_cases hA : A = 0
  · subst hA; simp
  · have hpos := sum_singularValuesFin_pos_of_ne_zero hA
    rw [nuclearSpectralWeights_apply, div_pos_iff_of_pos_right hpos,
      singularValuesFin_pos_iff_lt_rank]

/-- Nonzero scalar multiplication leaves `Matrix.nuclearSpectralWeights` invariant. -/
theorem nuclearSpectralWeights_smul {c : 𝕜} (hc : c ≠ 0) (A : Matrix m n 𝕜) :
    (c • A).nuclearSpectralWeights = A.nuclearSpectralWeights := by
  have hc_ne : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
  ext i; simp only [nuclearSpectralWeights_apply, singularValuesFin_smul, ← Finset.mul_sum]
  exact mul_div_mul_left _ _ hc_ne

/-- Nonzero real scalar multiplication leaves `Matrix.nuclearSpectralWeights` invariant. -/
theorem nuclearSpectralWeights_real_smul {c : ℝ} (hc : c ≠ 0) (A : Matrix m n 𝕜) :
    (c • A).nuclearSpectralWeights = A.nuclearSpectralWeights := by
  rw [RCLike.real_smul_eq_coe_smul (K := 𝕜) c A]
  exact nuclearSpectralWeights_smul (RCLike.ofReal_ne_zero.mpr hc) A

/-- Entrywise conjugate-transpose invariance of `Matrix.nuclearSpectralWeights`. -/
theorem nuclearSpectralWeights_conjTranspose_apply (A : Matrix m n 𝕜)
    (i : Fin (min (Fintype.card n) (Fintype.card m))) :
    Aᴴ.nuclearSpectralWeights i = A.nuclearSpectralWeights (finCongr (min_comm _ _) i) := by
  simp only [nuclearSpectralWeights_apply, singularValuesFin_conjTranspose_apply]
  congr 1
  exact Fintype.sum_equiv (finCongr (min_comm _ _)) _ _ fun _ ↦ rfl

/-- Functional conjugate-transpose invariance of `Matrix.nuclearSpectralWeights`. -/
theorem nuclearSpectralWeights_conjTranspose (A : Matrix m n 𝕜) :
    Aᴴ.nuclearSpectralWeights = A.nuclearSpectralWeights ∘ finCongr (min_comm _ _) := by
  ext i; exact nuclearSpectralWeights_conjTranspose_apply A i

/-- Left multiplication by a unitary matrix preserves `Matrix.nuclearSpectralWeights`. -/
theorem nuclearSpectralWeights_unitary_mul [DecidableEq m]
    (U : unitaryGroup m 𝕜) (A : Matrix m n 𝕜) :
    ((U : Matrix m m 𝕜) * A).nuclearSpectralWeights = A.nuclearSpectralWeights := by
  ext i; simp only [nuclearSpectralWeights_apply, singularValuesFin_unitary_mul]

/-- Right multiplication by a unitary matrix preserves `Matrix.nuclearSpectralWeights`. -/
theorem nuclearSpectralWeights_mul_unitary [DecidableEq n]
    (A : Matrix m n 𝕜) (V : unitaryGroup n 𝕜) :
    (A * (V : Matrix n n 𝕜)).nuclearSpectralWeights = A.nuclearSpectralWeights := by
  ext i; simp only [nuclearSpectralWeights_apply, singularValuesFin_mul_unitary]

/-- A matrix has nuclear spectral weight `Pi.single 0 1` iff its rank is `1`. -/
theorem nuclearSpectralWeights_eq_single_zero_iff {A : Matrix m n 𝕜}
    (hmn : 0 < min (Fintype.card m) (Fintype.card n)) :
    A.nuclearSpectralWeights = Pi.single ⟨0, hmn⟩ 1 ↔ A.rank = 1 := by
  classical
  constructor
  · intro h
    have hne : A ≠ 0 := fun h0 ↦ by have h1 := congrFun h ⟨0, hmn⟩; simp [h0] at h1
    have hpos := sum_singularValuesFin_pos_of_ne_zero hne
    rw [A.rank_eq_card_pos_singularValuesFin]
    refine Finset.card_eq_one.mpr ⟨⟨0, hmn⟩, ?_⟩
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hi; by_contra hne0
      have hiw := congrFun h i
      rw [Pi.single_eq_of_ne hne0, nuclearSpectralWeights_apply, div_eq_zero_iff] at hiw
      exact hiw.elim (fun h0 ↦ hi.ne' h0) hpos.ne'
    · rintro rfl
      have h1 := congrFun h ⟨0, hmn⟩
      rw [Pi.single_eq_same, nuclearSpectralWeights_apply, div_eq_one_iff_eq hpos.ne'] at h1
      exact (A.singularValuesFin_nonneg _).lt_of_ne' fun h0 ↦ by
        rw [h0] at h1; exact hpos.ne' h1.symm
  · intro hr
    have hne : A ≠ 0 := fun h0 ↦ by simp [h0] at hr
    have hall : ∀ i : Fin (min (Fintype.card m) (Fintype.card n)), i ≠ ⟨0, hmn⟩ →
        A.nuclearSpectralWeights i = 0 := fun i hi ↦ by
      have hle : A.rank ≤ (i : ℕ) := by
        rw [hr]; exact Nat.one_le_iff_ne_zero.mpr fun h0 ↦ hi (Fin.ext h0)
      rw [nuclearSpectralWeights_apply, (A.singularValuesFin_eq_zero_iff_rank_le i).mpr hle,
        zero_div]
    have hsum := sum_nuclearSpectralWeights_eq_one hne
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨0, hmn⟩),
      Finset.sum_eq_zero (fun i hi ↦ hall i (Finset.mem_erase.mp hi).1), add_zero] at hsum
    ext i; rcases eq_or_ne i ⟨0, hmn⟩ with rfl | hi
    · simpa using hsum
    · rw [Pi.single_eq_of_ne hi, hall i hi]

/-- Any rank-one outer product `Matrix.vecMulVec u v` (`u ≠ 0`, `v ≠ 0`) has nuclear spectral
weight `1` at index `0` and `0` elsewhere. -/
theorem nuclearSpectralWeights_vecMulVec {u : m → 𝕜} {v : n → 𝕜} (hu : u ≠ 0) (hv : v ≠ 0)
    (hmn : 0 < min (Fintype.card m) (Fintype.card n)) :
    (vecMulVec u v).nuclearSpectralWeights = Pi.single ⟨0, hmn⟩ 1 :=
  (nuclearSpectralWeights_eq_single_zero_iff hmn).mpr (rank_vecMulVec_eq_one hu hv)

/-- Pointwise evaluation of `(vecMulVec u v).nuclearSpectralWeights` for `u ≠ 0` and `v ≠ 0`. -/
theorem nuclearSpectralWeights_vecMulVec_apply {u : m → 𝕜} {v : n → 𝕜} (hu : u ≠ 0) (hv : v ≠ 0)
    (i : Fin (min (Fintype.card m) (Fintype.card n))) :
    (vecMulVec u v).nuclearSpectralWeights i = if (i : ℕ) = 0 then 1 else 0 := by
  have hmn : 0 < min (Fintype.card m) (Fintype.card n) := Fin.pos i
  rw [nuclearSpectralWeights_vecMulVec hu hv hmn]
  by_cases hi : i = ⟨0, hmn⟩
  · subst hi; simp
  · have hi0 : (i : ℕ) ≠ 0 := fun h0 ↦ hi (Fin.ext h0); simp [Pi.single_eq_of_ne hi, hi0]

/-- For PSD `H`,
`H.nuclearSpectralWeights i = hH.isHermitian.eigenvalues₀ ... / RCLike.re H.trace`. -/
theorem PosSemidef.nuclearSpectralWeights_apply_eq_eigenvalues₀ [DecidableEq n]
    {H : Matrix n n 𝕜} (hH : H.PosSemidef)
    (i : Fin (min (Fintype.card n) (Fintype.card n))) :
    H.nuclearSpectralWeights i =
      hH.isHermitian.eigenvalues₀ (finCongr (min_self (Fintype.card n)) i) /
        RCLike.re H.trace := by
  rw [nuclearSpectralWeights_apply, hH.singularValuesFin_apply_eq_eigenvalues₀ i,
    hH.sum_singularValuesFin_eq_re_trace]

end NuclearSpectralWeights

/-! ### 2. Nuclear Spectral Entropy and Schur-Concavity -/

section NuclearSpectralEntropy

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]

/-- Nuclear spectral entropy $H_{\mathrm{nuc}}(A) = \sum_i -p_i^{\mathrm{nuc}}(A)
\log p_i^{\mathrm{nuc}}(A)$ of the normalized linear singular-value weights of `A`. -/
def nuclearSpectralEntropy (A : Matrix m n 𝕜) : ℝ :=
  ∑ i, Real.negMulLog (A.nuclearSpectralWeights i)

/-- Definitional expansion of `Matrix.nuclearSpectralEntropy`. -/
theorem nuclearSpectralEntropy_def (A : Matrix m n 𝕜) :
    A.nuclearSpectralEntropy = ∑ i, Real.negMulLog (A.nuclearSpectralWeights i) :=
  rfl

/-- The nuclear spectral entropy of the zero matrix vanishes. -/
@[simp, grind =]
theorem nuclearSpectralEntropy_zero : (0 : Matrix m n 𝕜).nuclearSpectralEntropy = 0 := by
  simp [nuclearSpectralEntropy_def]

/-- Nuclear spectral entropy is nonnegative for every matrix `A`. -/
theorem nuclearSpectralEntropy_nonneg (A : Matrix m n 𝕜) : 0 ≤ A.nuclearSpectralEntropy :=
  Finset.sum_nonneg fun i _ ↦
    Real.negMulLog_nonneg (A.nuclearSpectralWeights_nonneg i) (A.nuclearSpectralWeights_le_one i)

private noncomputable def nucRankSupport (A : Matrix m n 𝕜) :
    Finset (Fin (min (Fintype.card m) (Fintype.card n))) :=
  Finset.univ.filter fun i ↦ (i : ℕ) < A.rank

private lemma card_nucRankSupport (A : Matrix m n 𝕜) : (nucRankSupport A).card = A.rank := by
  rw [A.rank_eq_card_pos_singularValuesFin]; congr 1; ext i
  simp [nucRankSupport, singularValuesFin_pos_iff_lt_rank]

private lemma nuclearSpectralWeights_eq_zero_of_notMem_nucRankSupport {A : Matrix m n 𝕜}
    {i : Fin (min (Fintype.card m) (Fintype.card n))} (hi : i ∉ nucRankSupport A) :
    A.nuclearSpectralWeights i = 0 := by
  have hnot : A.rank ≤ (i : ℕ) := by simpa [nucRankSupport] using hi
  rw [nuclearSpectralWeights_apply, (A.singularValuesFin_eq_zero_iff_rank_le i).mpr hnot, zero_div]

private lemma sum_nucRankSupport_nuclearSpectralWeights {A : Matrix m n 𝕜} (hA : A ≠ 0) :
    ∑ i ∈ nucRankSupport A, A.nuclearSpectralWeights i = 1 := by
  rw [← sum_nuclearSpectralWeights_eq_one hA]
  exact Finset.sum_subset (Finset.filter_subset _ _) fun _ _ hi ↦
    nuclearSpectralWeights_eq_zero_of_notMem_nucRankSupport (A := A) hi

private lemma sum_nucRankSupport_negMulLog (A : Matrix m n 𝕜) :
    ∑ i ∈ nucRankSupport A, Real.negMulLog (A.nuclearSpectralWeights i) =
      A.nuclearSpectralEntropy := by
  rw [nuclearSpectralEntropy_def]
  exact Finset.sum_subset (Finset.filter_subset _ _) fun _ _ hi ↦ by
    rw [nuclearSpectralWeights_eq_zero_of_notMem_nucRankSupport (A := A) hi, Real.negMulLog_zero]

private lemma sum_nucRankSupport_singularValuesFin (A : Matrix m n 𝕜) :
    ∑ i ∈ nucRankSupport A, A.singularValuesFin i = ∑ i, A.singularValuesFin i := by
  refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
  have hnot : A.rank ≤ (j : ℕ) := by simpa [nucRankSupport] using hj
  exact (A.singularValuesFin_eq_zero_iff_rank_le j).mpr hnot

private lemma sum_singularValuesFin_of_const {A : Matrix m n 𝕜} {c : ℝ}
    (hconst : ∀ i, A.singularValuesFin i ≠ 0 → A.singularValuesFin i = c) :
    ∑ j, A.singularValuesFin j = (A.rank : ℝ) * c := by
  calc ∑ j, A.singularValuesFin j
      = ∑ j ∈ nucRankSupport A, A.singularValuesFin j :=
        (sum_nucRankSupport_singularValuesFin A).symm
    _ = ∑ _j ∈ nucRankSupport A, c := Finset.sum_congr rfl fun j hj ↦ by
        rw [hconst j ((A.singularValuesFin_pos_iff_lt_rank j).mpr (Finset.mem_filter.mp hj).2).ne']
    _ = (A.rank : ℝ) * c := by rw [Finset.sum_const, card_nucRankSupport, nsmul_eq_mul]

private lemma uniform_negMulLog_jensen {ι : Type*} (S : Finset ι) (hS : 0 < S.card)
    {p : ι → ℝ} (hp : ∀ i ∈ S, 0 ≤ p i) (hsum : ∑ i ∈ S, p i = 1) :
    ∑ i ∈ S, Real.negMulLog (p i) ≤ Real.log (S.card : ℝ) := by
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS
  have hj := Real.concaveOn_negMulLog.le_map_sum (t := S) (w := fun _ ↦ (S.card : ℝ)⁻¹)
    (p := p) (fun _ _ ↦ inv_nonneg.mpr hS_pos.le) (by simp [hS_pos.ne']) hp
  have havg : ∑ i ∈ S, (S.card : ℝ)⁻¹ • p i = (S.card : ℝ)⁻¹ := by
    simp_rw [smul_eq_mul, ← Finset.mul_sum, hsum, mul_one]
  have hLHS : ∑ i ∈ S, (S.card : ℝ)⁻¹ • Real.negMulLog (p i) =
      (S.card : ℝ)⁻¹ * ∑ i ∈ S, Real.negMulLog (p i) := by simp_rw [smul_eq_mul, ← Finset.mul_sum]
  rw [havg, hLHS, Real.negMulLog, Real.log_inv] at hj
  exact (mul_le_mul_iff_right₀ (inv_pos.mpr hS_pos)).mp (by linarith)

private lemma uniform_negMulLog_jensen_eq_iff {ι : Type*} (S : Finset ι) (hS : 0 < S.card)
    {p : ι → ℝ} (hp : ∀ i ∈ S, 0 ≤ p i) (hsum : ∑ i ∈ S, p i = 1) :
    ∑ i ∈ S, Real.negMulLog (p i) = Real.log (S.card : ℝ) ↔ ∀ i ∈ S, p i = (S.card : ℝ)⁻¹ := by
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS
  have hj := Real.strictConcaveOn_negMulLog.map_sum_eq_iff (t := S)
    (w := fun _ ↦ (S.card : ℝ)⁻¹) (p := p) (fun _ _ ↦ inv_pos.mpr hS_pos) (by simp [hS_pos.ne']) hp
  have havg : ∑ i ∈ S, (S.card : ℝ)⁻¹ • p i = (S.card : ℝ)⁻¹ := by
    simp_rw [smul_eq_mul, ← Finset.mul_sum, hsum, mul_one]
  have hLHS : ∑ i ∈ S, (S.card : ℝ)⁻¹ • Real.negMulLog (p i) =
      (S.card : ℝ)⁻¹ * ∑ i ∈ S, Real.negMulLog (p i) := by simp_rw [smul_eq_mul, ← Finset.mul_sum]
  rw [havg, hLHS, Real.negMulLog, Real.log_inv,
    show -(S.card : ℝ)⁻¹ * -Real.log (S.card : ℝ) = (S.card : ℝ)⁻¹ * Real.log (S.card : ℝ) by ring,
    eq_comm] at hj
  rwa [← mul_right_inj' (inv_ne_zero hS_pos.ne')]

private lemma negMulLog_pos_of_mem_Ioo {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    0 < Real.negMulLog x := by
  rw [Real.negMulLog, neg_mul, ← mul_neg]; exact mul_pos hx0 (neg_pos.mpr (Real.log_neg hx0 hx1))

/-- Nuclear spectral entropy vanishes if and only if `A.rank ≤ 1`. -/
theorem nuclearSpectralEntropy_eq_zero_iff (A : Matrix m n 𝕜) :
    A.nuclearSpectralEntropy = 0 ↔ A.rank ≤ 1 := by
  classical
  constructor
  · intro h; by_contra hgt
    have h1lt : 1 < A.rank := Nat.lt_of_not_ge hgt
    have hne : A ≠ 0 := fun h0 ↦ by simp [h0] at h1lt
    have hlt2 : 2 ≤ min (Fintype.card m) (Fintype.card n) :=
      h1lt.trans_le (le_min A.rank_le_card_height A.rank_le_card_width)
    let i0 : Fin (min (Fintype.card m) (Fintype.card n)) := ⟨0, by omega⟩
    let i1 : Fin (min (Fintype.card m) (Fintype.card n)) := ⟨1, by omega⟩
    have hi0_pos : 0 < A.nuclearSpectralWeights i0 :=
      (nuclearSpectralWeights_pos_iff A i0).mpr (by simp [i0]; omega)
    have hi1_pos : 0 < A.nuclearSpectralWeights i1 := (nuclearSpectralWeights_pos_iff A i1).mpr h1lt
    have hne_idx : i0 ≠ i1 := fun heq ↦ by have hv := congrArg Fin.val heq; simp [i0, i1] at hv
    have hsum_le : A.nuclearSpectralWeights i0 + A.nuclearSpectralWeights i1 ≤ 1 := by
      rw [← sum_nuclearSpectralWeights_eq_one hne, ← Finset.sum_pair hne_idx]
      exact Finset.sum_le_univ_sum_of_nonneg fun j ↦ A.nuclearSpectralWeights_nonneg j
    have hle_sum : Real.negMulLog (A.nuclearSpectralWeights i0) ≤ A.nuclearSpectralEntropy :=
      Finset.single_le_sum
        (fun j _ ↦ Real.negMulLog_nonneg
          (A.nuclearSpectralWeights_nonneg j) (A.nuclearSpectralWeights_le_one j))
        (Finset.mem_univ i0)
    linarith [negMulLog_pos_of_mem_Ioo hi0_pos (by linarith)]
  · intro hle; rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with hr0 | hr1
    · rw [(rank_eq_zero_iff_eq_zero A).mp hr0, nuclearSpectralEntropy_zero]
    · have hne : A ≠ 0 := fun h0 ↦ by simp [h0] at hr1
      have hmn := min_card_pos_of_ne_zero hne
      rw [nuclearSpectralEntropy_def, (nuclearSpectralWeights_eq_single_zero_iff hmn).mpr hr1]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hi : i = ⟨0, hmn⟩ <;> [subst hi; skip] <;> simp [Pi.single_eq_of_ne, *]

/-- Nuclear spectral entropy vanishes if and only if `A = 0` or `A.rank = 1`. -/
theorem nuclearSpectralEntropy_eq_zero_iff_zero_or_rank_one (A : Matrix m n 𝕜) :
    A.nuclearSpectralEntropy = 0 ↔ A = 0 ∨ A.rank = 1 := by
  rw [nuclearSpectralEntropy_eq_zero_iff, Nat.le_one_iff_eq_zero_or_eq_one,
    rank_eq_zero_iff_eq_zero]

/-- Nuclear spectral entropy is bounded above by `Real.log (A.rank : ℝ)` for nonzero `A`. -/
theorem nuclearSpectralEntropy_le_log_rank {A : Matrix m n 𝕜} (hA : A ≠ 0) :
    A.nuclearSpectralEntropy ≤ Real.log (A.rank : ℝ) := by
  rw [← sum_nucRankSupport_negMulLog A, ← card_nucRankSupport A]
  exact uniform_negMulLog_jensen (nucRankSupport A)
    (card_nucRankSupport A ▸ rank_pos_of_ne_zero hA)
    (fun i _ ↦ A.nuclearSpectralWeights_nonneg i) (sum_nucRankSupport_nuclearSpectralWeights hA)

/-- Nuclear spectral entropy is bounded above by
`Real.log ((min (Fintype.card m) (Fintype.card n) : ℕ) : ℝ)`. -/
theorem nuclearSpectralEntropy_le_log_min_card (A : Matrix m n 𝕜) :
    A.nuclearSpectralEntropy ≤ Real.log ((min (Fintype.card m) (Fintype.card n) : ℕ) : ℝ) := by
  by_cases hA : A = 0
  · subst hA; rw [nuclearSpectralEntropy_zero]
    rcases Nat.eq_zero_or_pos (min (Fintype.card m) (Fintype.card n)) with h0 | hpos
    · simp [h0]
    · exact Real.log_nonneg (Nat.one_le_cast.mpr hpos)
  · exact (nuclearSpectralEntropy_le_log_rank hA).trans (Real.log_le_log
      (Nat.cast_pos.mpr (rank_pos_of_ne_zero hA))
      (Nat.cast_le.mpr (le_min A.rank_le_card_height A.rank_le_card_width)))

/-- For nonzero `A`, `A.nuclearSpectralEntropy = Real.log (A.rank : ℝ)` if and only if all
nonzero singular values of `A` are equal. -/
theorem nuclearSpectralEntropy_eq_log_rank_iff {A : Matrix m n 𝕜} (hA : A ≠ 0) :
    A.nuclearSpectralEntropy = Real.log (A.rank : ℝ) ↔
      ∃ c : ℝ, 0 < c ∧ ∀ i, A.singularValuesFin i ≠ 0 → A.singularValuesFin i = c := by
  have heq_iff : A.nuclearSpectralEntropy = Real.log (A.rank : ℝ) ↔
      ∀ i ∈ nucRankSupport A, A.nuclearSpectralWeights i = ((nucRankSupport A).card : ℝ)⁻¹ := by
    rw [← sum_nucRankSupport_negMulLog A, ← card_nucRankSupport A]
    exact uniform_negMulLog_jensen_eq_iff (nucRankSupport A)
      (card_nucRankSupport A ▸ rank_pos_of_ne_zero hA)
      (fun i _ ↦ A.nuclearSpectralWeights_nonneg i) (sum_nucRankSupport_nuclearSpectralWeights hA)
  rw [heq_iff]
  constructor
  · intro hall; have hmn := min_card_pos_of_ne_zero hA
    have hi0S : (⟨0, hmn⟩ : Fin _) ∈ nucRankSupport A := by
      simp [nucRankSupport, rank_pos_of_ne_zero hA]
    refine ⟨A.singularValuesFin ⟨0, hmn⟩,
      (A.singularValuesFin_pos_iff_lt_rank _).mpr (by simpa [nucRankSupport] using hi0S),
      fun i hi ↦ ?_⟩
    have hiS : i ∈ nucRankSupport A := by
      simp only [nucRankSupport, Finset.mem_filter, Finset.mem_univ, true_and,
        ← singularValuesFin_pos_iff_lt_rank]
      exact (A.singularValuesFin_nonneg i).lt_of_ne' hi
    have hwi := (hall i hiS).trans (hall ⟨0, hmn⟩ hi0S).symm
    rw [nuclearSpectralWeights_apply, nuclearSpectralWeights_apply] at hwi
    exact (div_left_inj₀ (sum_singularValuesFin_pos_of_ne_zero hA).ne').mp hwi
  · rintro ⟨c, hc, hconst⟩
    have hsum := sum_singularValuesFin_of_const hconst
    intro i hi
    have hipos := ((A.singularValuesFin_pos_iff_lt_rank i).mpr (Finset.mem_filter.mp hi).2).ne'
    rw [nuclearSpectralWeights_apply, hconst i hipos, hsum, card_nucRankSupport]
    have hne : c ≠ 0 := hc.ne'; field_simp

/-- For nonzero `A`,
`A.nuclearSpectralEntropy = Real.log ((min (Fintype.card m) (Fintype.card n) : ℕ) : ℝ)` if and
only if all `min (Fintype.card m) (Fintype.card n)` singular values are equal and nonzero. -/
theorem nuclearSpectralEntropy_eq_log_min_card_iff {A : Matrix m n 𝕜} (hA : A ≠ 0) :
    A.nuclearSpectralEntropy = Real.log ((min (Fintype.card m) (Fintype.card n) : ℕ) : ℝ) ↔
      ∃ c : ℝ, 0 < c ∧ ∀ i, A.singularValuesFin i = c := by
  have hmn := min_card_pos_of_ne_zero hA; have hr_pos := rank_pos_of_ne_zero hA
  constructor
  · intro heq
    have hle_rank := nuclearSpectralEntropy_le_log_rank hA; rw [heq] at hle_rank
    have hmin_le : min (Fintype.card m) (Fintype.card n) ≤ A.rank := by
      exact_mod_cast (Real.log_le_log_iff (Nat.cast_pos.mpr hmn)
        (Nat.cast_pos.mpr hr_pos)).mp hle_rank
    have hrank_eq : A.rank = min (Fintype.card m) (Fintype.card n) :=
      le_antisymm (le_min A.rank_le_card_height A.rank_le_card_width) hmin_le
    have heq' : A.nuclearSpectralEntropy = Real.log (A.rank : ℝ) := by rw [hrank_eq, heq]
    obtain ⟨c, hc, hconst⟩ := (nuclearSpectralEntropy_eq_log_rank_iff hA).mp heq'
    exact ⟨c, hc, fun i ↦ hconst i ((A.singularValuesFin_pos_iff_lt_rank i).mpr
      (by rw [hrank_eq]; exact i.isLt)).ne'⟩
  · rintro ⟨c, hc, hconst⟩
    have hrank_eq : A.rank = min (Fintype.card m) (Fintype.card n) := by
      rw [A.rank_eq_card_pos_singularValuesFin]; simp [hconst, hc]
    have heq' := (nuclearSpectralEntropy_eq_log_rank_iff hA).mpr ⟨c, hc, fun i _ ↦ hconst i⟩
    rwa [hrank_eq] at heq'

/-- Nonzero scalar multiplication leaves `Matrix.nuclearSpectralEntropy` invariant. -/
theorem nuclearSpectralEntropy_smul {c : 𝕜} (hc : c ≠ 0) (A : Matrix m n 𝕜) :
    (c • A).nuclearSpectralEntropy = A.nuclearSpectralEntropy := by
  simp only [nuclearSpectralEntropy_def, nuclearSpectralWeights_smul hc]

/-- Nonzero real scalar multiplication leaves `Matrix.nuclearSpectralEntropy` invariant. -/
theorem nuclearSpectralEntropy_real_smul {c : ℝ} (hc : c ≠ 0) (A : Matrix m n 𝕜) :
    (c • A).nuclearSpectralEntropy = A.nuclearSpectralEntropy := by
  simp only [nuclearSpectralEntropy_def, nuclearSpectralWeights_real_smul hc]

/-- Conjugate-transpose invariance of `Matrix.nuclearSpectralEntropy`. -/
@[simp]
theorem nuclearSpectralEntropy_conjTranspose (A : Matrix m n 𝕜) :
    Aᴴ.nuclearSpectralEntropy = A.nuclearSpectralEntropy := by
  simp only [nuclearSpectralEntropy_def, nuclearSpectralWeights_conjTranspose]
  exact Fintype.sum_equiv (finCongr (min_comm _ _)) _ _ fun _ ↦ rfl

/-- Left multiplication by a unitary matrix preserves `Matrix.nuclearSpectralEntropy`. -/
@[simp]
theorem nuclearSpectralEntropy_unitary_mul [DecidableEq m]
    (U : unitaryGroup m 𝕜) (A : Matrix m n 𝕜) :
    ((U : Matrix m m 𝕜) * A).nuclearSpectralEntropy = A.nuclearSpectralEntropy := by
  simp only [nuclearSpectralEntropy_def, nuclearSpectralWeights_unitary_mul]

/-- Right multiplication by a unitary matrix preserves `Matrix.nuclearSpectralEntropy`. -/
@[simp]
theorem nuclearSpectralEntropy_mul_unitary [DecidableEq n]
    (A : Matrix m n 𝕜) (V : unitaryGroup n 𝕜) :
    (A * (V : Matrix n n 𝕜)).nuclearSpectralEntropy = A.nuclearSpectralEntropy := by
  simp only [nuclearSpectralEntropy_def, nuclearSpectralWeights_mul_unitary]

/-- **Schur-concavity of nuclear spectral entropy** across matrix shapes with matching
`min (card m) (card n)`: if `A.nuclearSpectralWeights` is majorized by
`B.nuclearSpectralWeights ∘ finCongr hdim`, then
`B.nuclearSpectralEntropy ≤ A.nuclearSpectralEntropy`. -/
theorem nuclearSpectralEntropy_ge_of_majorizedBy_finCongr {𝕜' m' n' : Type*} [RCLike 𝕜']
    [Fintype m'] [Fintype n'] {A : Matrix m n 𝕜} {B : Matrix m' n' 𝕜'}
    (hdim : min (Fintype.card m) (Fintype.card n) = min (Fintype.card m') (Fintype.card n'))
    (hmaj : TauCeti.MajorizedBy A.nuclearSpectralWeights
      (B.nuclearSpectralWeights ∘ finCongr hdim)) :
    B.nuclearSpectralEntropy ≤ A.nuclearSpectralEntropy := by
  have hkar := hmaj.sum_comp_ge_of_concaveOn Real.concaveOn_negMulLog
    fun i ↦ B.nuclearSpectralWeights_nonneg (finCongr hdim i)
  have hB : ∑ i : Fin (min (Fintype.card m) (Fintype.card n)),
      Real.negMulLog ((B.nuclearSpectralWeights ∘ finCongr hdim) i) =
      B.nuclearSpectralEntropy :=
    Fintype.sum_equiv (finCongr hdim) _ _ fun _ ↦ rfl
  rwa [hB] at hkar

/-- **Schur-concavity of nuclear spectral entropy**: if `A.nuclearSpectralWeights` is majorized
by `B.nuclearSpectralWeights`, then `B.nuclearSpectralEntropy ≤ A.nuclearSpectralEntropy`. -/
theorem nuclearSpectralEntropy_ge_of_majorizedBy {A B : Matrix m n 𝕜}
    (hmaj : TauCeti.MajorizedBy A.nuclearSpectralWeights B.nuclearSpectralWeights) :
    B.nuclearSpectralEntropy ≤ A.nuclearSpectralEntropy :=
  nuclearSpectralEntropy_ge_of_majorizedBy_finCongr rfl hmaj

end NuclearSpectralEntropy

/-! ### 3. Entropy–Norm Bounds -/

section EntropyNormBounds

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]

private lemma nuclearSpectralWeights_mul_neg_log_zero_le {A : Matrix m n 𝕜}
    (hmn : 0 < min (Fintype.card m) (Fintype.card n))
    (i : Fin (min (Fintype.card m) (Fintype.card n))) :
    A.nuclearSpectralWeights i * (-Real.log (A.nuclearSpectralWeights ⟨0, hmn⟩)) ≤
      Real.negMulLog (A.nuclearSpectralWeights i) := by
  rcases (A.nuclearSpectralWeights_nonneg i).eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul, Real.negMulLog_zero]
  · rw [Real.negMulLog, neg_mul, ← mul_neg]
    refine mul_le_mul_of_nonneg_left (neg_le_neg ?_) hpos.le
    exact Real.log_le_log hpos <|
      A.nuclearSpectralWeights_antitone (Fin.mk_le_mk.mpr (Nat.zero_le _))

/-- For nonzero `A` with `0 < min (Fintype.card m) (Fintype.card n)`,
`-Real.log (A.nuclearSpectralWeights ⟨0, hmn⟩) ≤ A.nuclearSpectralEntropy`. -/
theorem neg_log_nuclearSpectralWeights_zero_le_nuclearSpectralEntropy {A : Matrix m n 𝕜}
    (hA : A ≠ 0) (hmn : 0 < min (Fintype.card m) (Fintype.card n)) :
    -Real.log (A.nuclearSpectralWeights ⟨0, hmn⟩) ≤ A.nuclearSpectralEntropy := by
  calc -Real.log (A.nuclearSpectralWeights ⟨0, hmn⟩)
      = (∑ i, A.nuclearSpectralWeights i) * (-Real.log (A.nuclearSpectralWeights ⟨0, hmn⟩)) := by
          rw [sum_nuclearSpectralWeights_eq_one hA, one_mul]
    _ = ∑ i, A.nuclearSpectralWeights i * (-Real.log (A.nuclearSpectralWeights ⟨0, hmn⟩)) :=
        Finset.sum_mul ..
    _ ≤ ∑ i, Real.negMulLog (A.nuclearSpectralWeights i) :=
        Finset.sum_le_sum fun i _ ↦ nuclearSpectralWeights_mul_neg_log_zero_le hmn i
    _ = A.nuclearSpectralEntropy := rfl

open scoped Matrix.Norms.L2Operator in
/-- Nuclear norm bound by operator norm and exponential nuclear spectral entropy:
`∑ i, A.singularValuesFin i ≤ ‖A‖ * Real.exp A.nuclearSpectralEntropy`. -/
theorem sum_singularValuesFin_le_l2_opNorm_mul_exp_nuclearSpectralEntropy [DecidableEq n]
    (A : Matrix m n 𝕜) :
    ∑ i, A.singularValuesFin i ≤ ‖A‖ * Real.exp A.nuclearSpectralEntropy := by
  by_cases hA : A = 0
  · subst hA; simp
  · have hmn := min_card_pos_of_ne_zero hA
    have hp0 : 0 < A.nuclearSpectralWeights ⟨0, hmn⟩ :=
      (nuclearSpectralWeights_pos_iff A ⟨0, hmn⟩).mpr (rank_pos_of_ne_zero hA)
    have hexp : (A.nuclearSpectralWeights ⟨0, hmn⟩)⁻¹ ≤ Real.exp A.nuclearSpectralEntropy := by
      have hlog := Real.exp_le_exp.mpr
        (neg_log_nuclearSpectralWeights_zero_le_nuclearSpectralEntropy hA hmn)
      rwa [Real.exp_neg, Real.exp_log hp0] at hlog
    have hnorm : A.singularValuesFin ⟨0, hmn⟩ = ‖A‖ := singularValuesFin_zero_eq_l2_opNorm hmn A
    have hS : ∑ i, A.singularValuesFin i =
        A.singularValuesFin ⟨0, hmn⟩ * (A.nuclearSpectralWeights ⟨0, hmn⟩)⁻¹ := by
      rw [nuclearSpectralWeights_apply, inv_div, mul_div_cancel₀ _
        ((A.singularValuesFin_pos_iff_lt_rank _).mpr (rank_pos_of_ne_zero hA)).ne']
    rw [hS, hnorm]
    exact mul_le_mul_of_nonneg_left hexp (norm_nonneg A)

open scoped Matrix.Norms.L2Operator in
/-- Frobenius–operator–entropy bound:
`∑ i, A.singularValuesFin i ^ 2 ≤ ‖A‖ ^ 2 * Real.exp A.nuclearSpectralEntropy`. -/
theorem sum_sq_singularValuesFin_le_l2_opNorm_sq_mul_exp_nuclearSpectralEntropy [DecidableEq n]
    (A : Matrix m n 𝕜) :
    ∑ i, A.singularValuesFin i ^ 2 ≤ ‖A‖ ^ 2 * Real.exp A.nuclearSpectralEntropy := by
  by_cases hA : A = 0
  · subst hA; simp
  · have hmn := min_card_pos_of_ne_zero hA
    have hnorm : A.singularValuesFin ⟨0, hmn⟩ = ‖A‖ := singularValuesFin_zero_eq_l2_opNorm hmn A
    calc ∑ i, A.singularValuesFin i ^ 2
        ≤ ∑ i, ‖A‖ * A.singularValuesFin i := Finset.sum_le_sum fun i _ ↦ by
            rw [sq, ← hnorm]
            exact mul_le_mul_of_nonneg_right
              (A.singularValuesFin_antitone (Fin.mk_le_mk.mpr (Nat.zero_le _)))
              (A.singularValuesFin_nonneg i)
      _ = ‖A‖ * ∑ i, A.singularValuesFin i := (Finset.mul_sum ..).symm
      _ ≤ ‖A‖ * (‖A‖ * Real.exp A.nuclearSpectralEntropy) :=
          mul_le_mul_of_nonneg_left
            (sum_singularValuesFin_le_l2_opNorm_mul_exp_nuclearSpectralEntropy A) (norm_nonneg A)
      _ = ‖A‖ ^ 2 * Real.exp A.nuclearSpectralEntropy := by ring

/-- Squared Frobenius norm bound in terms of squared Euclidean operator norm and exponential
nuclear spectral entropy: `‖A‖_F ^ 2 ≤ ‖A‖_op ^ 2 * Real.exp A.nuclearSpectralEntropy`. -/
theorem frobenius_norm_sq_le_l2_opNorm_sq_mul_exp_nuclearSpectralEntropy [DecidableEq n]
    (A : Matrix m n 𝕜) :
    (open scoped Matrix.Norms.Frobenius in ‖A‖ ^ 2) ≤
      (open scoped Matrix.Norms.L2Operator in ‖A‖ ^ 2) * Real.exp A.nuclearSpectralEntropy := by
  rw [← sum_sq_singularValuesFin_eq_frobenius_norm_sq]
  exact sum_sq_singularValuesFin_le_l2_opNorm_sq_mul_exp_nuclearSpectralEntropy A

/-- Jensen lower bound on the collision sum of nuclear spectral weights: for nonzero `A`,
`Real.exp (-A.nuclearSpectralEntropy) ≤ ∑ i, A.nuclearSpectralWeights i ^ 2`. -/
theorem exp_neg_nuclearSpectralEntropy_le_sum_sq_nuclearSpectralWeights {A : Matrix m n 𝕜}
    (hA : A ≠ 0) :
    Real.exp (-A.nuclearSpectralEntropy) ≤ ∑ i, A.nuclearSpectralWeights i ^ 2 := by
  classical
  let S := nucRankSupport A
  have hmem : ∀ i ∈ S, A.nuclearSpectralWeights i ∈ Set.Ioi (0 : ℝ) := fun i hi ↦
    (nuclearSpectralWeights_pos_iff A i).mpr (Finset.mem_filter.mp hi).2
  have hsumS : ∑ i ∈ S, A.nuclearSpectralWeights i = 1 :=
    sum_nucRankSupport_nuclearSpectralWeights hA
  have hj := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (t := S)
    (w := A.nuclearSpectralWeights) (p := A.nuclearSpectralWeights)
    (fun i _ ↦ A.nuclearSpectralWeights_nonneg i) hsumS hmem
  have hLHS : ∑ i ∈ S, A.nuclearSpectralWeights i • Real.log (A.nuclearSpectralWeights i) =
      -A.nuclearSpectralEntropy := by
    rw [← sum_nucRankSupport_negMulLog A, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_eq_mul, Real.negMulLog, neg_mul, neg_neg]
  have hRHS : ∑ i ∈ S, A.nuclearSpectralWeights i • A.nuclearSpectralWeights i =
      ∑ i, A.nuclearSpectralWeights i ^ 2 := by
    simp_rw [smul_eq_mul, ← sq]
    exact Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ by
      rw [nuclearSpectralWeights_eq_zero_of_notMem_nucRankSupport (A := A) hi, zero_pow two_ne_zero]
  rw [hLHS, hRHS] at hj
  have hmn := min_card_pos_of_ne_zero hA
  have hp0 : 0 < A.nuclearSpectralWeights ⟨0, hmn⟩ :=
    (nuclearSpectralWeights_pos_iff A ⟨0, hmn⟩).mpr (rank_pos_of_ne_zero hA)
  have hsq_pos : 0 < ∑ i, A.nuclearSpectralWeights i ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_pos hp0)
      (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (⟨0, hmn⟩ : Fin _)))
  exact (Real.exp_le_exp.mpr hj).trans_eq (Real.exp_log hsq_pos)

end EntropyNormBounds

/-! ### 4. Top-α Prefix Singular-Value Concentration -/

section PrefixSingularConcentration

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]

/-- Fraction of the nuclear norm captured by the top `⌈α * min(|m|, |n|)⌉` singular values of
`A : Matrix m n 𝕜` (`0` when `A = 0`). -/
def prefixSingularConcentration (A : Matrix m n 𝕜) (α : ℝ) : ℝ :=
  (∑ i : Fin (min (Fintype.card m) (Fintype.card n)) with
    i.val < Nat.ceil (α * (min (Fintype.card m) (Fintype.card n) : ℝ)),
    A.singularValuesFin i) / ∑ j, A.singularValuesFin j

/-- Definitional formula for `Matrix.prefixSingularConcentration`. -/
theorem prefixSingularConcentration_def (A : Matrix m n 𝕜) (α : ℝ) :
    A.prefixSingularConcentration α =
      (∑ i : Fin (min (Fintype.card m) (Fintype.card n)) with
        i.val < Nat.ceil (α * (min (Fintype.card m) (Fintype.card n) : ℝ)),
        A.singularValuesFin i) / ∑ j, A.singularValuesFin j :=
  rfl

/-- Expression of `prefixSingularConcentration` as a prefix sum of `nuclearSpectralWeights`. -/
theorem prefixSingularConcentration_eq_sum_nuclearSpectralWeights (A : Matrix m n 𝕜) (α : ℝ) :
    A.prefixSingularConcentration α =
      ∑ i : Fin (min (Fintype.card m) (Fintype.card n)) with
        i.val < Nat.ceil (α * (min (Fintype.card m) (Fintype.card n) : ℝ)),
        A.nuclearSpectralWeights i := by
  classical
  simp_rw [prefixSingularConcentration_def, Finset.sum_div, nuclearSpectralWeights_apply]

/-- Prefix singular concentration of the zero matrix is `0`. -/
@[simp, grind =]
theorem prefixSingularConcentration_zero_matrix (α : ℝ) :
    (0 : Matrix m n 𝕜).prefixSingularConcentration α = 0 := by
  simp [prefixSingularConcentration_eq_sum_nuclearSpectralWeights]

/-- Prefix singular concentration is always nonnegative. -/
theorem prefixSingularConcentration_nonneg (A : Matrix m n 𝕜) (α : ℝ) :
    0 ≤ A.prefixSingularConcentration α := by
  rw [prefixSingularConcentration_eq_sum_nuclearSpectralWeights]
  exact Finset.sum_nonneg fun i _ ↦ A.nuclearSpectralWeights_nonneg i

/-- Prefix singular concentration is always at most `1`. -/
theorem prefixSingularConcentration_le_one (A : Matrix m n 𝕜) (α : ℝ) :
    A.prefixSingularConcentration α ≤ 1 := by
  by_cases hA : A = 0
  · subst hA; simp
  · rw [prefixSingularConcentration_eq_sum_nuclearSpectralWeights,
      ← sum_nuclearSpectralWeights_eq_one hA]
    exact Finset.sum_le_univ_sum_of_nonneg fun i ↦ A.nuclearSpectralWeights_nonneg i

/-- For nonzero `A` and `1 ≤ α`, `A.prefixSingularConcentration α = 1`. -/
theorem prefixSingularConcentration_eq_one_of_one_le {A : Matrix m n 𝕜} (hA : A ≠ 0) {α : ℝ}
    (hα : 1 ≤ α) : A.prefixSingularConcentration α = 1 := by
  classical
  rw [prefixSingularConcentration_eq_sum_nuclearSpectralWeights]
  have hfilt :
      (Finset.univ.filter fun i : Fin (min (Fintype.card m) (Fintype.card n)) ↦
        i.val < Nat.ceil (α * (min (Fintype.card m) (Fintype.card n) : ℝ))) =
      Finset.univ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have hle : (min (Fintype.card m) (Fintype.card n) : ℝ) ≤
        α * (min (Fintype.card m) (Fintype.card n) : ℝ) :=
      le_mul_of_one_le_left (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hα
    have hceil : min (Fintype.card m) (Fintype.card n) ≤
        Nat.ceil (α * (min (Fintype.card m) (Fintype.card n) : ℝ)) := by
      rw [← Nat.cast_min] at hle
      exact_mod_cast hle.trans (Nat.le_ceil _)
    exact lt_of_lt_of_le i.isLt hceil
  rw [hfilt, sum_nuclearSpectralWeights_eq_one hA]

/-- Prefix singular concentration is monotone in the fraction parameter `α`. -/
theorem prefixSingularConcentration_mono_right (A : Matrix m n 𝕜) {α β : ℝ} (hαβ : α ≤ β) :
    A.prefixSingularConcentration α ≤ A.prefixSingularConcentration β := by
  classical
  simp only [prefixSingularConcentration_eq_sum_nuclearSpectralWeights]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ ?_)
    (fun i _ _ ↦ A.nuclearSpectralWeights_nonneg i)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact lt_of_lt_of_le hi <| Nat.ceil_mono <|
    mul_le_mul_of_nonneg_right hαβ (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _))

/-- Nonzero scalar multiplication leaves `Matrix.prefixSingularConcentration` invariant. -/
theorem prefixSingularConcentration_smul {c : 𝕜} (hc : c ≠ 0) (A : Matrix m n 𝕜) (α : ℝ) :
    (c • A).prefixSingularConcentration α = A.prefixSingularConcentration α := by
  simp only [prefixSingularConcentration_eq_sum_nuclearSpectralWeights,
    nuclearSpectralWeights_smul hc]

/-- Nonzero real scalar multiplication leaves `Matrix.prefixSingularConcentration` invariant. -/
theorem prefixSingularConcentration_real_smul {c : ℝ} (hc : c ≠ 0) (A : Matrix m n 𝕜) (α : ℝ) :
    (c • A).prefixSingularConcentration α = A.prefixSingularConcentration α := by
  simp only [prefixSingularConcentration_eq_sum_nuclearSpectralWeights,
    nuclearSpectralWeights_real_smul hc]

/-- Conjugate-transpose invariance of `Matrix.prefixSingularConcentration`. -/
@[simp]
theorem prefixSingularConcentration_conjTranspose (A : Matrix m n 𝕜) (α : ℝ) :
    Aᴴ.prefixSingularConcentration α = A.prefixSingularConcentration α := by
  classical
  simp only [prefixSingularConcentration_eq_sum_nuclearSpectralWeights]
  refine Finset.sum_bij (fun i _ ↦ finCongr (min_comm _ _) i)
    (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ (finCongr (min_comm _ _)).injective h)
    (fun j hj ↦ ⟨(finCongr (min_comm _ _)).symm j, ?_, by simp⟩)
    (fun i _ ↦ nuclearSpectralWeights_conjTranspose_apply A i)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, finCongr_apply] at hi ⊢
    rwa [min_comm (Fintype.card m : ℝ) (Fintype.card n : ℝ)]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    rwa [min_comm (Fintype.card n : ℝ) (Fintype.card m : ℝ)]

/-- Left multiplication by a unitary matrix preserves `Matrix.prefixSingularConcentration`. -/
@[simp]
theorem prefixSingularConcentration_unitary_mul [DecidableEq m]
    (U : unitaryGroup m 𝕜) (A : Matrix m n 𝕜) (α : ℝ) :
    ((U : Matrix m m 𝕜) * A).prefixSingularConcentration α = A.prefixSingularConcentration α := by
  simp only [prefixSingularConcentration_eq_sum_nuclearSpectralWeights,
    nuclearSpectralWeights_unitary_mul]

/-- Right multiplication by a unitary matrix preserves `Matrix.prefixSingularConcentration`. -/
@[simp]
theorem prefixSingularConcentration_mul_unitary [DecidableEq n]
    (A : Matrix m n 𝕜) (V : unitaryGroup n 𝕜) (α : ℝ) :
    (A * (V : Matrix n n 𝕜)).prefixSingularConcentration α = A.prefixSingularConcentration α := by
  simp only [prefixSingularConcentration_eq_sum_nuclearSpectralWeights,
    nuclearSpectralWeights_mul_unitary]

/-- For nonzero `A` and `0 < α`, the top-`α` prefix singular concentration is at least
`min 1 α`. -/
theorem prefixSingularConcentration_ge_of_ne_zero {A : Matrix m n 𝕜} (hA : A ≠ 0) {α : ℝ}
    (hα : 0 < α) : min 1 α ≤ A.prefixSingularConcentration α := by
  classical
  rcases le_total 1 α with h1α | hα1
  · rw [min_eq_left h1α, prefixSingularConcentration_eq_one_of_one_le hA h1α]
  · rw [min_eq_right hα1, prefixSingularConcentration_eq_sum_nuclearSpectralWeights]
    set d : ℕ := min (Fintype.card m) (Fintype.card n)
    have hd_pos : 0 < d := min_card_pos_of_ne_zero hA
    have hd_real : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
    have hd_eq : (d : ℝ) = min (Fintype.card m : ℝ) (Fintype.card n : ℝ) := by
      simp only [d, Nat.cast_min]
    set k : ℕ := Nat.ceil (α * (min (Fintype.card m) (Fintype.card n) : ℝ))
    have hk_pos : 0 < k := Nat.ceil_pos.mpr (mul_pos hα (hd_eq ▸ hd_real))
    have hk_le : k ≤ d := by
      rw [show k = Nat.ceil (α * (min (Fintype.card m) (Fintype.card n) : ℝ)) from rfl,
        Nat.ceil_le, ← hd_eq]
      exact mul_le_of_le_one_left hd_real.le hα1
    set P : Finset (Fin d) := Finset.univ.filter fun i : Fin d ↦ i.val < k
    have hP_card : P.card = k := by
      have hbij : P = Finset.univ.map (Fin.castLEEmb hk_le) := by
        ext i; simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Fin.castLEEmb_apply]
        exact ⟨fun hi ↦ ⟨⟨i, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
      rw [hbij, Finset.card_map, Finset.card_fin]
    have hPc_card : Pᶜ.card = d - k := by
      rw [Finset.card_compl, Fintype.card_fin, hP_card]
    let i₀ : Fin d := ⟨k - 1, by omega⟩
    have hP_ge : (k : ℝ) * A.nuclearSpectralWeights i₀ ≤ ∑ i ∈ P, A.nuclearSpectralWeights i := by
      calc (k : ℝ) * A.nuclearSpectralWeights i₀
          = ∑ _i ∈ P, A.nuclearSpectralWeights i₀ := by
              rw [Finset.sum_const, hP_card, nsmul_eq_mul]
        _ ≤ ∑ i ∈ P, A.nuclearSpectralWeights i := Finset.sum_le_sum fun i hi ↦ by
            have hik : (i : ℕ) < k := (Finset.mem_filter.mp hi).2
            exact A.nuclearSpectralWeights_antitone (Fin.le_def.mpr (by simp [i₀]; omega))
    have hPc_le : ∑ j ∈ Pᶜ, A.nuclearSpectralWeights j ≤
        ((d - k : ℕ) : ℝ) * A.nuclearSpectralWeights i₀ := by
      calc ∑ j ∈ Pᶜ, A.nuclearSpectralWeights j
          ≤ ∑ _j ∈ Pᶜ, A.nuclearSpectralWeights i₀ := Finset.sum_le_sum fun j hj ↦ by
              have hjk : k ≤ (j : ℕ) := by
                simpa [P] using Finset.mem_compl.mp hj
              exact A.nuclearSpectralWeights_antitone (Fin.le_def.mpr (by simp [i₀]; omega))
        _ = ((d - k : ℕ) : ℝ) * A.nuclearSpectralWeights i₀ := by
              rw [Finset.sum_const, hPc_card, nsmul_eq_mul]
    have hsplit : ∑ i ∈ P, A.nuclearSpectralWeights i +
        ∑ j ∈ Pᶜ, A.nuclearSpectralWeights j = 1 := by
      rw [Finset.sum_add_sum_compl, sum_nuclearSpectralWeights_eq_one hA]
    have hcross : (k : ℝ) * ∑ j ∈ Pᶜ, A.nuclearSpectralWeights j ≤
        ((d - k : ℕ) : ℝ) * ∑ i ∈ P, A.nuclearSpectralWeights i := by
      calc (k : ℝ) * ∑ j ∈ Pᶜ, A.nuclearSpectralWeights j
          ≤ (k : ℝ) * (((d - k : ℕ) : ℝ) * A.nuclearSpectralWeights i₀) :=
              mul_le_mul_of_nonneg_left hPc_le (Nat.cast_nonneg k)
        _ = ((d - k : ℕ) : ℝ) * ((k : ℝ) * A.nuclearSpectralWeights i₀) := by ring
        _ ≤ ((d - k : ℕ) : ℝ) * ∑ i ∈ P, A.nuclearSpectralWeights i :=
              mul_le_mul_of_nonneg_left hP_ge (Nat.cast_nonneg (d - k))
    have hkd : (k : ℝ) ≤ (d : ℝ) * ∑ i ∈ P, A.nuclearSpectralWeights i := by
      have hd_cast : ((d - k : ℕ) : ℝ) + (k : ℝ) = (d : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel hk_le
      have hmul := congrArg ((k : ℝ) * ·) hsplit
      rw [mul_add, mul_one] at hmul
      nlinarith
    have hceil : α * (d : ℝ) ≤ (k : ℝ) := by
      rw [hd_eq]; exact Nat.le_ceil _
    exact (mul_le_mul_iff_left₀ hd_real).mp (hceil.trans (hkd.trans_eq (mul_comm _ _)))

end PrefixSingularConcentration

/-! ### 5. Symmetric Matrix Exponential ODE & Eigenbasis Parseval Identity -/

section SymmetricExponentialODE

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma unitary_mul_transpose_self {Q : Matrix ι ι ℝ} (hQ : Q ∈ unitaryGroup ι ℝ) :
    Q * Qᵀ = 1 := by
  simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
    mem_unitaryGroup_iff.mp hQ

private lemma unitary_transpose_mul_self {Q : Matrix ι ι ℝ} (hQ : Q ∈ unitaryGroup ι ℝ) :
    Qᵀ * Q = 1 := by
  simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
    mem_unitaryGroup_iff'.mp hQ

private lemma spectral_eq_orthogonal_conj {K : Matrix ι ι ℝ} (hK : K.IsSymm) :
    K = ((isHermitian_iff_isSymm.mpr hK).eigenvectorUnitary : Matrix ι ι ℝ) *
      diagonal (isHermitian_iff_isSymm.mpr hK).eigenvalues *
      ((isHermitian_iff_isSymm.mpr hK).eigenvectorUnitary : Matrix ι ι ℝ)ᵀ := by
  simpa only [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp] using
    (isHermitian_iff_isSymm.mpr hK).spectral_theorem

/-- Spectral diagonalization of `NormedSpace.exp (-(t • K))` for real symmetric `K`. -/
theorem IsSymm.exp_neg_smul_eq_orthogonal_conj {K : Matrix ι ι ℝ} (hK : K.IsSymm) (t : ℝ) :
    NormedSpace.exp (-(t • K)) =
      ((isHermitian_iff_isSymm.mpr hK).eigenvectorUnitary : Matrix ι ι ℝ) *
        diagonal (fun i ↦ Real.exp (-t * (isHermitian_iff_isSymm.mpr hK).eigenvalues i)) *
        ((isHermitian_iff_isSymm.mpr hK).eigenvectorUnitary : Matrix ι ι ℝ)ᵀ := by
  set hH := isHermitian_iff_isSymm.mpr hK
  set U : Matrix ι ι ℝ := ↑hH.eigenvectorUnitary
  have hU := hH.eigenvectorUnitary.2
  have hU_unit : IsUnit U :=
    ⟨⟨U, Uᵀ, unitary_mul_transpose_self hU, unitary_transpose_mul_self hU⟩, rfl⟩
  have hU_inv : U⁻¹ = Uᵀ := inv_eq_right_inv (unitary_mul_transpose_self hU)
  have htK : -(t • K) = U * diagonal (fun i ↦ -t * hH.eigenvalues i) * U⁻¹ := by
    conv_lhs => rw [spectral_eq_orthogonal_conj hK, ← neg_smul]
    rw [hU_inv, ← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul]; rfl
  rw [htK, Matrix.exp_conj U _ hU_unit, Matrix.exp_diagonal, hU_inv]
  congr 3; ext i; simp only [Pi.coe_exp, Real.exp_eq_exp_ℝ]

private lemma IsSymm.toLp_exp_neg_smul_mulVec_eq_sum {K : Matrix ι ι ℝ} (hK : K.IsSymm)
    (t : ℝ) (v : EuclideanSpace ℝ ι) :
    let hH := isHermitian_iff_isSymm.mpr hK
    WithLp.toLp 2 (NormedSpace.exp (-(t • K)) *ᵥ v.ofLp) =
      ∑ k : ι, (Real.exp (-t * hH.eigenvalues k) * ⟪hH.eigenvectorBasis k, v⟫_ℝ) •
        hH.eigenvectorBasis k := by
  intro hH
  set U : Matrix ι ι ℝ := ↑hH.eigenvectorUnitary
  set d : ι → ℝ := hH.eigenvalues
  set b := hH.eigenvectorBasis
  have hUT_v (k : ι) : (Uᵀ *ᵥ v.ofLp) k = ⟪b k, v⟫_ℝ := by
    rw [mulVec, dotProduct, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [U, b]
    rw [transpose_apply, hH.eigenvectorUnitary_apply, RCLike.inner_apply, conj_trivial, mul_comm]
  have hdiag_v : diagonal (fun k ↦ Real.exp (-t * d k)) *ᵥ (Uᵀ *ᵥ v.ofLp) =
      ∑ k : ι, (Real.exp (-t * d k) * ⟪b k, v⟫_ℝ) • Pi.single k 1 := by
    ext k
    simp only [mulVec_diagonal, hUT_v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hK.exp_neg_smul_eq_orthogonal_conj t, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
    hdiag_v, mulVec_sum]
  simp only [mulVec_smul, hH.eigenvectorUnitary_mulVec]
  change (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm
    (∑ k : ι, (Real.exp (-t * d k) * ⟪b k, v⟫_ℝ) • ⇑(b k)) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul]; rfl

private lemma toEuclideanLin_eigenvectorBasis_real {K : Matrix ι ι ℝ} (hK : K.IsSymm) (k : ι) :
    let hH := isHermitian_iff_isSymm.mpr hK
    K.toEuclideanLin (hH.eigenvectorBasis k) = hH.eigenvalues k • hH.eigenvectorBasis k := by
  intro hH
  apply PiLp.ext fun j ↦ ?_
  have hmv := congrFun (hH.mulVec_eigenvectorBasis k) j
  simpa [toLpLin_apply, Pi.smul_apply, smul_eq_mul] using hmv

/-- Existence of a solution to the linear gradient/diffusion ODE `f'(t) = -K (f(t) - y)` via
`NormedSpace.exp (-(t • K))`. -/
theorem IsSymm.hasDerivAt_add_exp_neg_smul_mulVec {K : Matrix ι ι ℝ} (hK : K.IsSymm)
    (y f₀ : EuclideanSpace ℝ ι) (t : ℝ) :
    let f : ℝ → EuclideanSpace ℝ ι :=
      fun s ↦ y + WithLp.toLp 2 (NormedSpace.exp (-(s • K)) *ᵥ (f₀ - y).ofLp)
    HasDerivAt f (-(K.toEuclideanLin (f t - y))) t := by
  intro f
  set hH := isHermitian_iff_isSymm.mpr hK
  set d : ι → ℝ := hH.eigenvalues
  set b := hH.eigenvectorBasis
  have hf_eq : f = fun s ↦
      y + ∑ k : ι, (Real.exp (-s * d k) * ⟪b k, f₀ - y⟫_ℝ) • b k := by
    funext s; exact congrArg (y + ·) (hK.toLp_exp_neg_smul_mulVec_eq_sum s (f₀ - y))
  have hterm (k : ι) :
      HasDerivAt (fun s : ℝ ↦ (Real.exp (-s * d k) * ⟪b k, f₀ - y⟫_ℝ) • b k)
        ((-d k * Real.exp (-t * d k) * ⟪b k, f₀ - y⟫_ℝ) • b k) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ -s * d k) (-d k) t := by
      simpa using ((hasDerivAt_id t).neg.mul_const (d k))
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s * d k) * ⟪b k, f₀ - y⟫_ℝ)
        (Real.exp (-t * d k) * (-d k) * ⟪b k, f₀ - y⟫_ℝ) t :=
      (h1.exp.mul_const ⟪b k, f₀ - y⟫_ℝ)
    simpa only [mul_assoc, mul_left_comm] using h2.smul_const (b k)
  have hsum :
      HasDerivAt (fun s : ℝ ↦ y + ∑ k : ι, (Real.exp (-s * d k) * ⟪b k, f₀ - y⟫_ℝ) • b k)
        (∑ k : ι, (-d k * Real.exp (-t * d k) * ⟪b k, f₀ - y⟫_ℝ) • b k) t :=
    (HasDerivAt.fun_sum fun k _ ↦ hterm k).const_add y
  have hsum' :
      HasDerivAt f (∑ k : ι, (-d k * Real.exp (-t * d k) * ⟪b k, f₀ - y⟫_ℝ) • b k) t :=
    hf_eq ▸ hsum
  refine hsum'.congr_deriv ?_
  have hft : f t - y = ∑ k : ι, (Real.exp (-t * d k) * ⟪b k, f₀ - y⟫_ℝ) • b k := by
    dsimp only [f]; rw [add_sub_cancel_left]
    exact hK.toLp_exp_neg_smul_mulVec_eq_sum t (f₀ - y)
  rw [hft, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, toEuclideanLin_eigenvectorBasis_real hK k, smul_smul, ← neg_smul]
  congr 1; ring

/-- Uniqueness of solutions to `f'(t) = -K (f(t) - y)` on `EuclideanSpace ℝ ι`. -/
theorem IsSymm.eq_add_exp_neg_smul_mulVec_of_hasDerivAt {K : Matrix ι ι ℝ} (hK : K.IsSymm)
    {y : EuclideanSpace ℝ ι} {f : ℝ → EuclideanSpace ℝ ι}
    (hf : ∀ t, HasDerivAt f (-(K.toEuclideanLin (f t - y))) t) (t : ℝ) :
    f t = y + WithLp.toLp 2 (NormedSpace.exp (-(t • K)) *ᵥ (f 0 - y).ofLp) := by
  set hH := isHermitian_iff_isSymm.mpr hK
  set d : ι → ℝ := hH.eigenvalues
  set b := hH.eigenvectorBasis
  have hcoord (k : ι) (s : ℝ) :
      ⟪b k, f s - y⟫_ℝ = Real.exp (-s * d k) * ⟪b k, f 0 - y⟫_ℝ := by
    have hinner : ∀ r,
        HasDerivAt (fun u : ℝ ↦ ⟪b k, f u - y⟫_ℝ) (-d k * ⟪b k, f r - y⟫_ℝ) r := fun r ↦ by
      have hd := (hasDerivAt_const r (b k)).inner ℝ ((hf r).sub_const y)
      refine hd.congr_deriv ?_
      rw [inner_zero_left, add_zero, inner_neg_right,
        ← isSymmetric_toEuclideanLin_iff.mpr hH (b k) (f r - y),
        toEuclideanLin_eigenvectorBasis_real hK k, inner_smul_left, conj_trivial]
      ring
    have hexp : ∀ r,
        HasDerivAt (fun u : ℝ ↦ Real.exp (u * d k) * ⟪b k, f u - y⟫_ℝ) 0 r := fun r ↦ by
      have hd1 : HasDerivAt (fun u : ℝ ↦ Real.exp (u * d k)) (Real.exp (r * d k) * d k) r := by
        simpa using ((hasDerivAt_id r).mul_const (d k)).exp
      exact (hd1.mul (hinner r)).congr_deriv (by ring)
    have hconst := is_const_of_deriv_eq_zero (fun r ↦ (hexp r).differentiableAt)
      (fun r ↦ (hexp r).deriv) s 0
    simp only [zero_mul, Real.exp_zero, one_mul] at hconst
    calc ⟪b k, f s - y⟫_ℝ
        = Real.exp (-s * d k) * (Real.exp (s * d k) * ⟪b k, f s - y⟫_ℝ) := by
            rw [← mul_assoc, ← Real.exp_add, show -s * d k + s * d k = 0 by ring, Real.exp_zero,
              one_mul]
      _ = Real.exp (-s * d k) * ⟪b k, f 0 - y⟫_ℝ := by rw [hconst]
  have hsub : f t - y = WithLp.toLp 2 (NormedSpace.exp (-(t • K)) *ᵥ (f 0 - y).ofLp) := by
    rw [hK.toLp_exp_neg_smul_mulVec_eq_sum t (f 0 - y), ← b.sum_repr' (f t - y)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hcoord k t]
  exact eq_add_of_sub_eq' hsub

/-- Eigenbasis Parseval identity for `‖v - exp (-(t • K)) v‖ ^ 2`. -/
theorem IsSymm.norm_sq_sub_exp_neg_smul_mulVec {K : Matrix ι ι ℝ} (hK : K.IsSymm) (t : ℝ)
    (v : EuclideanSpace ℝ ι) :
    ‖v - WithLp.toLp 2 (NormedSpace.exp (-(t • K)) *ᵥ v.ofLp)‖ ^ 2 =
      ∑ k : ι, (1 - Real.exp (-t * (isHermitian_iff_isSymm.mpr hK).eigenvalues k)) ^ 2 *
        ⟪(isHermitian_iff_isSymm.mpr hK).eigenvectorBasis k, v⟫_ℝ ^ 2 := by
  set hH := isHermitian_iff_isSymm.mpr hK
  set d : ι → ℝ := hH.eigenvalues
  set b := hH.eigenvectorBasis
  have hdiff : v - WithLp.toLp 2 (NormedSpace.exp (-(t • K)) *ᵥ v.ofLp) =
      ∑ k : ι, ((1 - Real.exp (-t * d k)) * ⟪b k, v⟫_ℝ) • b k := by
    nth_rw 1 [← b.sum_repr' v]
    rw [hK.toLp_exp_neg_smul_mulVec_eq_sum t v, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← sub_smul]; congr 1; ring
  rw [hdiff, ← real_inner_self_eq_norm_sq, b.orthonormal.inner_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [conj_trivial]; ring

end SymmetricExponentialODE

/-! ### 6. Concrete `Fin 2` and `Fin 3` Witnesses -/

section Witnesses

open scoped Matrix.Norms.L2Operator

private lemma fin_two_min_eq : min (Fintype.card (Fin 2)) (Fintype.card (Fin 2)) = 2 := by simp

private lemma fin_three_min_eq : min (Fintype.card (Fin 3)) (Fintype.card (Fin 3)) = 3 := by simp

private lemma singularValuesFin_diagonal_fin2 {d₀ d₁ : ℝ} (h0 : 0 ≤ d₀) (h1 : 0 ≤ d₁)
    (hle : d₁ ≤ d₀) :
    (diagonal ![d₀, d₁]).singularValuesFin ⟨0, by decide⟩ = d₀ ∧
      (diagonal ![d₀, d₁]).singularValuesFin ⟨1, by decide⟩ = d₁ := by
  have h := singularValuesFin_diagonal_of_antitone (𝕜 := ℝ) ![d₀, d₁]
    (fun i ↦ by fin_cases i <;> assumption)
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all)
  change (diagonal ![d₀, d₁]).singularValuesFin = _ at h
  exact ⟨by simpa using congrFun h ⟨0, by decide⟩, by simpa using congrFun h ⟨1, by decide⟩⟩

private lemma singularValuesFin_diagonal_fin3 {d₀ d₁ d₂ : ℝ} (h0 : 0 ≤ d₀) (h1 : 0 ≤ d₁)
    (h2 : 0 ≤ d₂) (hle01 : d₁ ≤ d₀) (hle12 : d₂ ≤ d₁) :
    (diagonal ![d₀, d₁, d₂]).singularValuesFin ⟨0, by decide⟩ = d₀ ∧
      (diagonal ![d₀, d₁, d₂]).singularValuesFin ⟨1, by decide⟩ = d₁ ∧
      (diagonal ![d₀, d₁, d₂]).singularValuesFin ⟨2, by decide⟩ = d₂ := by
  have h := singularValuesFin_diagonal_of_antitone (𝕜 := ℝ) ![d₀, d₁, d₂]
    (fun i ↦ by fin_cases i <;> assumption)
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | (simp_all; done) | (simp_all; linarith))
  change (diagonal ![d₀, d₁, d₂]).singularValuesFin = _ at h
  exact ⟨by simpa using congrFun h ⟨0, by decide⟩, by simpa using congrFun h ⟨1, by decide⟩,
    by simpa using congrFun h ⟨2, by decide⟩⟩

private lemma sum_fin2_min_eq (f : Fin (min (Fintype.card (Fin 2)) (Fintype.card (Fin 2))) → ℝ) :
    ∑ i, f i = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ := by
  rw [← Equiv.sum_comp (finCongr fin_two_min_eq.symm), Fin.sum_univ_two]; rfl

private lemma sum_fin3_min_eq (f : Fin (min (Fintype.card (Fin 3)) (Fintype.card (Fin 3))) → ℝ) :
    ∑ i, f i = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ := by
  rw [← Equiv.sum_comp (finCongr fin_three_min_eq.symm), Fin.sum_univ_three]; rfl

private lemma nuclearSpectralWeights_fin2_of_sv {A : Matrix (Fin 2) (Fin 2) ℝ} {s₀ s₁ : ℝ}
    (hs0 : A.singularValuesFin ⟨0, by decide⟩ = s₀)
    (hs1 : A.singularValuesFin ⟨1, by decide⟩ = s₁) :
    A.nuclearSpectralWeights ⟨0, by decide⟩ = s₀ / (s₀ + s₁) ∧
      A.nuclearSpectralWeights ⟨1, by decide⟩ = s₁ / (s₀ + s₁) := by
  have hsum : ∑ j, A.singularValuesFin j = s₀ + s₁ := by
    rw [sum_fin2_min_eq, hs0, hs1]
  exact ⟨by rw [nuclearSpectralWeights_apply, hs0, hsum],
    by rw [nuclearSpectralWeights_apply, hs1, hsum]⟩

private lemma nuclearSpectralEntropy_fin2_of_weights {A : Matrix (Fin 2) (Fin 2) ℝ} {p₀ p₁ : ℝ}
    (hp0 : A.nuclearSpectralWeights ⟨0, by decide⟩ = p₀)
    (hp1 : A.nuclearSpectralWeights ⟨1, by decide⟩ = p₁) :
    A.nuclearSpectralEntropy = Real.negMulLog p₀ + Real.negMulLog p₁ := by
  rw [nuclearSpectralEntropy_def, sum_fin2_min_eq, hp0, hp1]

private lemma rank_two_of_pos_fin2 {A : Matrix (Fin 2) (Fin 2) ℝ} {s₀ s₁ : ℝ}
    (hs0 : A.singularValuesFin ⟨0, by decide⟩ = s₀)
    (hs1 : A.singularValuesFin ⟨1, by decide⟩ = s₁) (h0 : 0 < s₀) (h1 : 0 < s₁) :
    A.rank = 2 := by
  rw [A.rank_eq_card_pos_singularValuesFin]
  have hfilt :
      (Finset.univ.filter fun i : Fin (min (Fintype.card (Fin 2)) (Fintype.card (Fin 2))) ↦
          0 < A.singularValuesFin i) = Finset.univ := by
    ext ⟨k, hk⟩
    have hk2 : k < 2 := by rw [← fin_two_min_eq]; exact hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · simpa [hs0] using h0
    · simpa [hs1] using h1
  rw [hfilt, Finset.card_fin, fin_two_min_eq]

private lemma prefixSingularConcentration_half_fin2 (A : Matrix (Fin 2) (Fin 2) ℝ) :
    A.prefixSingularConcentration (1 / 2) = A.nuclearSpectralWeights ⟨0, by decide⟩ := by
  rw [prefixSingularConcentration_eq_sum_nuclearSpectralWeights]
  have hceil :
      Nat.ceil ((1 / 2 : ℝ) * (min (Fintype.card (Fin 2)) (Fintype.card (Fin 2)) : ℝ)) = 1 := by
    simp only [Fintype.card_fin, Nat.cast_ofNat, min_self]; norm_num
  have hfilt :
      (Finset.univ.filter fun i : Fin (min (Fintype.card (Fin 2)) (Fintype.card (Fin 2))) ↦
        i.val < Nat.ceil
          ((1 / 2 : ℝ) * (min (Fintype.card (Fin 2)) (Fintype.card (Fin 2)) : ℝ))) =
      {⟨0, by decide⟩} := by
    rw [hceil]; ext ⟨k, hk⟩
    have hk2 : k < 2 := by rw [← fin_two_min_eq]; exact hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
    omega
  rw [hfilt, Finset.sum_singleton]

private lemma nuclearSpectralEntropy_strict_between_fin2 {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A ≠ 0)
    (hr : A.rank = 2) {s₀ s₁ : ℝ}
    (hs0 : A.singularValuesFin ⟨0, by decide⟩ = s₀)
    (hs1 : A.singularValuesFin ⟨1, by decide⟩ = s₁) (h0 : s₀ ≠ 0) (h1 : s₁ ≠ 0) (hne : s₀ ≠ s₁) :
    0 < A.nuclearSpectralEntropy ∧ A.nuclearSpectralEntropy < Real.log 2 := by
  refine ⟨A.nuclearSpectralEntropy_nonneg.lt_of_ne' fun heq ↦ by
    have := (nuclearSpectralEntropy_eq_zero_iff A).mp heq; omega, ?_⟩
  have hle := nuclearSpectralEntropy_le_log_rank hA; rw [hr] at hle
  refine hle.lt_of_ne fun heq ↦ ?_
  obtain ⟨c, -, hc⟩ := (nuclearSpectralEntropy_eq_log_rank_iff hA).mp (by rwa [hr])
  have e0 := hc ⟨0, by decide⟩ (by rwa [hs0])
  have e1 := hc ⟨1, by decide⟩ (by rwa [hs1])
  rw [hs0] at e0; rw [hs1] at e1; exact hne (e0.trans e1.symm)

/-- Rank-1 non-diagonal outer-product witness on `Fin 2`: `A₁ = vecMulVec ![1, 1] ![1, -1]`. -/
theorem nuclearSpectralEntropy_vecMulVec_witness_fin_two :
    let u : Fin 2 → ℝ := ![1, 1]
    let v : Fin 2 → ℝ := ![1, -1]
    let A₁ : Matrix (Fin 2) (Fin 2) ℝ := vecMulVec u v
    A₁ ≠ 0 ∧ A₁.rank = 1 ∧ A₁.nuclearSpectralWeights = Pi.single ⟨0, by decide⟩ 1 ∧
      A₁.nuclearSpectralEntropy = 0 ∧ A₁.prefixSingularConcentration (1 / 2) = 1 := by
  intro u v A₁
  have hu : u ≠ 0 := fun h ↦ by have := congrFun h 0; norm_num [u] at this
  have hv : v ≠ 0 := fun h ↦ by have := congrFun h 0; norm_num [v] at this
  have hne : A₁ ≠ 0 := fun h ↦ by
    have := congrFun (congrFun h 0) 0; norm_num [A₁, u, v, vecMulVec_apply] at this
  have hr : A₁.rank = 1 := rank_vecMulVec_eq_one hu hv
  have hw := nuclearSpectralWeights_vecMulVec hu hv (by decide)
  refine ⟨hne, hr, hw, (nuclearSpectralEntropy_eq_zero_iff A₁).mpr (by omega), ?_⟩
  rw [prefixSingularConcentration_half_fin2, hw, Pi.single_eq_same]

/-- Uniform scaled identity witness on `Fin 2`: `A₂ = (2 : ℝ) • 1`. -/
theorem nuclearSpectralEntropy_scaled_one_witness_fin_two :
    let A₂ : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    A₂.singularValuesFin ⟨0, by decide⟩ = 2 ∧ A₂.singularValuesFin ⟨1, by decide⟩ = 2 ∧
      A₂.nuclearSpectralWeights ⟨0, by decide⟩ = 1 / 2 ∧
      A₂.nuclearSpectralWeights ⟨1, by decide⟩ = 1 / 2 ∧
      A₂.nuclearSpectralEntropy = Real.log 2 ∧
      A₂.prefixSingularConcentration (1 / 2) = 1 / 2 ∧
      Real.exp (-A₂.nuclearSpectralEntropy) = ∑ i, A₂.nuclearSpectralWeights i ^ 2 ∧
      (open scoped Matrix.Norms.Frobenius in ‖A₂‖ ^ 2) =
        ‖A₂‖ ^ 2 * Real.exp A₂.nuclearSpectralEntropy := by
  intro A₂
  have hA₂_diag : A₂ = Matrix.diagonal ![2, (2 : ℝ)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A₂]
  have ⟨hs0, hs1⟩ : A₂.singularValuesFin ⟨0, by decide⟩ = 2 ∧
      A₂.singularValuesFin ⟨1, by decide⟩ = 2 := by
    rw [hA₂_diag]; exact singularValuesFin_diagonal_fin2 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hw0, hw1⟩ := nuclearSpectralWeights_fin2_of_sv hs0 hs1
  have h0 : A₂.nuclearSpectralWeights ⟨0, by decide⟩ = 1 / 2 := by rw [hw0]; norm_num
  have h1 : A₂.nuclearSpectralWeights ⟨1, by decide⟩ = 1 / 2 := by rw [hw1]; norm_num
  have hH : A₂.nuclearSpectralEntropy = Real.log 2 := by
    rw [nuclearSpectralEntropy_fin2_of_weights h0 h1]; simp [Real.negMulLog, Real.log_inv]; ring
  have hC : A₂.prefixSingularConcentration (1 / 2) = 1 / 2 := by
    rw [prefixSingularConcentration_half_fin2, h0]
  have hsum_sq : ∑ i, A₂.nuclearSpectralWeights i ^ 2 = 1 / 2 := by
    rw [sum_fin2_min_eq, h0, h1]; norm_num
  have hjensen : Real.exp (-A₂.nuclearSpectralEntropy) = ∑ i, A₂.nuclearSpectralWeights i ^ 2 := by
    rw [hH, hsum_sq, Real.exp_neg, Real.exp_log (by norm_num), one_div]
  have hfro : (open scoped Matrix.Norms.Frobenius in ‖A₂‖ ^ 2) =
      ‖A₂‖ ^ 2 * Real.exp A₂.nuclearSpectralEntropy := by
    rw [← sum_sq_singularValuesFin_eq_frobenius_norm_sq,
      ← singularValuesFin_zero_eq_l2_opNorm (by decide) A₂, sum_fin2_min_eq, hs0, hs1, hH,
      Real.exp_log (by norm_num)]
    norm_num
  exact ⟨hs0, hs1, h0, h1, hH, hC, hjensen, hfro⟩

/-- Unequal-spectrum diagonal witness on `Fin 2`: `A₃ = Matrix.diagonal ![4, (1 : ℝ)]`. -/
theorem nuclearSpectralEntropy_unequal_diagonal_witness_fin_two :
    let A₃ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, (1 : ℝ)]
    A₃.singularValuesFin ⟨0, by decide⟩ = 4 ∧ A₃.singularValuesFin ⟨1, by decide⟩ = 1 ∧
      A₃.nuclearSpectralWeights ⟨0, by decide⟩ = 4 / 5 ∧
      A₃.nuclearSpectralWeights ⟨1, by decide⟩ = 1 / 5 ∧
      A₃.prefixSingularConcentration (1 / 2) = 4 / 5 ∧
      (0 < A₃.nuclearSpectralEntropy ∧ A₃.nuclearSpectralEntropy < Real.log 2) ∧
      -Real.log (A₃.nuclearSpectralWeights ⟨0, by decide⟩) < A₃.nuclearSpectralEntropy ∧
      (open scoped Matrix.Norms.Frobenius in ‖A₃‖ ^ 2) <
        ‖A₃‖ ^ 2 * Real.exp A₃.nuclearSpectralEntropy := by
  intro A₃
  have hA₃_ne : A₃ ≠ 0 := fun h ↦ by have := congrFun (congrFun h 0) 0; norm_num [A₃] at this
  obtain ⟨hs0, hs1⟩ := singularValuesFin_diagonal_fin2 (d₀ := 4) (d₁ := 1)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hw0, hw1⟩ := nuclearSpectralWeights_fin2_of_sv hs0 hs1
  have h0 : A₃.nuclearSpectralWeights ⟨0, by decide⟩ = 4 / 5 := by rw [hw0]; norm_num
  have h1 : A₃.nuclearSpectralWeights ⟨1, by decide⟩ = 1 / 5 := by rw [hw1]; norm_num
  have hC : A₃.prefixSingularConcentration (1 / 2) = 4 / 5 := by
    rw [prefixSingularConcentration_half_fin2, h0]
  have hr : A₃.rank = 2 := rank_two_of_pos_fin2 hs0 hs1 (by norm_num) (by norm_num)
  have hH_bounds := nuclearSpectralEntropy_strict_between_fin2 hA₃_ne hr hs0 hs1
    (by norm_num) (by norm_num) (by norm_num)
  have hlog_lt : -Real.log (A₃.nuclearSpectralWeights ⟨0, by decide⟩) <
      A₃.nuclearSpectralEntropy := by
    have hp1 : (0 : ℝ) < 1 / 5 := by norm_num
    have hlog_strict : Real.log (1 / 5 : ℝ) < Real.log (4 / 5 : ℝ) :=
      Real.log_lt_log hp1 (by norm_num)
    rw [nuclearSpectralEntropy_fin2_of_weights h0 h1, h0, Real.negMulLog, Real.negMulLog]
    nlinarith
  have hfro_lt : (open scoped Matrix.Norms.Frobenius in ‖A₃‖ ^ 2) <
      ‖A₃‖ ^ 2 * Real.exp A₃.nuclearSpectralEntropy := by
    have hfro_val : (open scoped Matrix.Norms.Frobenius in ‖A₃‖ ^ 2) = 17 := by
      rw [← sum_sq_singularValuesFin_eq_frobenius_norm_sq, sum_fin2_min_eq, hs0, hs1]; norm_num
    have hnorm : ‖A₃‖ = 4 := by rw [← singularValuesFin_zero_eq_l2_opNorm (by decide) A₃, hs0]
    have hexp_gt : (5 / 4 : ℝ) < Real.exp A₃.nuclearSpectralEntropy := by
      have h54 : (5 / 4 : ℝ) = Real.exp (-Real.log (4 / 5 : ℝ)) := by
        rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
      rw [h54, Real.exp_lt_exp]; simpa only [h0] using hlog_lt
    rw [hfro_val, hnorm]; nlinarith
  exact ⟨hs0, hs1, h0, h1, hC, hH_bounds, hlog_lt, hfro_lt⟩

/-- `Fin 3` strict Jensen-gap witness: `A = Matrix.diagonal ![2, 1, (1 : ℝ)]` has nuclear
weights `(1/2, 1/4, 1/4)`, nuclear spectral entropy `(3 / 2) * log 2`, and
`exp (-H_nuc(A)) = 2 ^ (-(3 : ℝ) / 2) < 3 / 8 = ∑ p_k^2`. -/
theorem nuclearSpectralEntropy_jensen_gap_witness_fin_three :
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![2, 1, (1 : ℝ)]
    A.nuclearSpectralWeights ⟨0, by decide⟩ = 1 / 2 ∧
      A.nuclearSpectralWeights ⟨1, by decide⟩ = 1 / 4 ∧
      A.nuclearSpectralWeights ⟨2, by decide⟩ = 1 / 4 ∧
      A.nuclearSpectralEntropy = (3 / 2 : ℝ) * Real.log 2 ∧
      Real.exp (-A.nuclearSpectralEntropy) = (2 : ℝ) ^ (-(3 : ℝ) / 2) ∧
      ∑ i, A.nuclearSpectralWeights i ^ 2 = 3 / 8 ∧
      Real.exp (-A.nuclearSpectralEntropy) < ∑ i, A.nuclearSpectralWeights i ^ 2 := by
  intro A
  obtain ⟨hs0, hs1, hs2⟩ := singularValuesFin_diagonal_fin3 (d₀ := 2) (d₁ := 1) (d₂ := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hsum : ∑ j, A.singularValuesFin j = 4 := by
    rw [sum_fin3_min_eq, hs0, hs1, hs2]; norm_num
  have hw0 : A.nuclearSpectralWeights ⟨0, by decide⟩ = 1 / 2 := by
    rw [nuclearSpectralWeights_apply, hs0, hsum]; norm_num
  have hw1 : A.nuclearSpectralWeights ⟨1, by decide⟩ = 1 / 4 := by
    rw [nuclearSpectralWeights_apply, hs1, hsum]
  have hw2 : A.nuclearSpectralWeights ⟨2, by decide⟩ = 1 / 4 := by
    rw [nuclearSpectralWeights_apply, hs2, hsum]
  have hH : A.nuclearSpectralEntropy = (3 / 2 : ℝ) * Real.log 2 := by
    rw [nuclearSpectralEntropy_def, sum_fin3_min_eq, hw0, hw1, hw2]
    have hlog4 : Real.log (1 / 4 : ℝ) = -2 * Real.log 2 := by
      rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℤ) by norm_num, Real.log_zpow]; norm_num
    rw [Real.negMulLog, Real.negMulLog, one_div, Real.log_inv, hlog4]; ring
  have hexp_rpow : Real.exp (-A.nuclearSpectralEntropy) = (2 : ℝ) ^ (-(3 : ℝ) / 2) := by
    rw [hH, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1; ring
  have hsum_sq : ∑ i, A.nuclearSpectralWeights i ^ 2 = 3 / 8 := by
    rw [sum_fin3_min_eq, hw0, hw1, hw2]; norm_num
  have hsqrt_lt : Real.sqrt 2 / 4 < 3 / 8 := by
    have hsq : Real.sqrt 2 < 3 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    linarith
  have hexp_sqrt : Real.exp (-A.nuclearSpectralEntropy) = Real.sqrt 2 / 4 := by
    rw [hH, show -((3 / 2 : ℝ) * Real.log 2) =
        Real.log 2 * (1 / 2 : ℝ) + ((-2 : ℤ) : ℝ) * Real.log 2 by norm_num; ring,
      Real.exp_add, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2) (1 / 2),
      ← Real.log_zpow, Real.exp_log (by positivity), ← Real.sqrt_eq_rpow]
    norm_num; ring
  exact ⟨hw0, hw1, hw2, hH, hexp_rpow, hsum_sq, by rw [hexp_sqrt, hsum_sq]; exact hsqrt_lt⟩

/-- Non-diagonal symmetric PSD witness on `Fin 2`:
`H = Matrix.of fun i j ↦ if i = j then (5 : ℝ) else 3`. -/
theorem nuclearSpectralEntropy_non_diag_psd_witness_fin_two :
    let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 5 else 3
    H.PosSemidef ∧ H.rank = 2 ∧ ‖H‖ = 8 ∧
      H.nuclearSpectralWeights ⟨0, by decide⟩ = 4 / 5 ∧
      H.nuclearSpectralWeights ⟨1, by decide⟩ = 1 / 5 ∧
      H.prefixSingularConcentration (1 / 2) = 4 / 5 ∧
      (0 < H.nuclearSpectralEntropy ∧ H.nuclearSpectralEntropy < Real.log 2) := by
  intro H
  let r2 := Real.sqrt 2
  have hr2_sq : r2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr2_ne : r2 ≠ 0 := by positivity
  let U : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then -r2⁻¹ else r2⁻¹
  have hU_mem : U ∈ unitaryGroup (Fin 2) ℝ := by
    rw [mem_unitaryGroup_iff']; ext i j
    fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply] <;> field_simp <;> linarith [hr2_sq]
  have hH_eq : H = U * Matrix.diagonal ![8, (2 : ℝ)] * U := by
    ext i j; rw [Matrix.mul_apply]; simp only [Matrix.mul_diagonal]
    fin_cases i <;> fin_cases j <;> simp [H, U, Fin.sum_univ_two] <;>
      field_simp <;> linarith [hr2_sq]
  let Uu : unitaryGroup (Fin 2) ℝ := ⟨U, hU_mem⟩
  have hH_psd : H.PosSemidef := by
    have hD : (Matrix.diagonal ![8, (2 : ℝ)]).PosSemidef :=
      posSemidef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
    have hUt : Uᵀ = U := by ext i j; fin_cases i <;> fin_cases j <;> simp [U]
    rw [hH_eq]
    simpa only [conjTranspose_eq_transpose_of_trivial, hUt] using hD.mul_mul_conjTranspose_same U
  have ⟨hs0, hs1⟩ : H.singularValuesFin ⟨0, by decide⟩ = 8 ∧
      H.singularValuesFin ⟨1, by decide⟩ = 2 := by
    rw [hH_eq, singularValuesFin_mul_unitary _ Uu, singularValuesFin_unitary_mul Uu _]
    exact singularValuesFin_diagonal_fin2 (by norm_num) (by norm_num) (by norm_num)
  have hnorm : ‖H‖ = 8 := by rw [← singularValuesFin_zero_eq_l2_opNorm (by decide) H, hs0]
  have hr : H.rank = 2 := rank_two_of_pos_fin2 hs0 hs1 (by norm_num) (by norm_num)
  obtain ⟨hw0, hw1⟩ := nuclearSpectralWeights_fin2_of_sv hs0 hs1
  have h0 : H.nuclearSpectralWeights ⟨0, by decide⟩ = 4 / 5 := by rw [hw0]; norm_num
  have h1 : H.nuclearSpectralWeights ⟨1, by decide⟩ = 1 / 5 := by rw [hw1]; norm_num
  have hC : H.prefixSingularConcentration (1 / 2) = 4 / 5 := by
    rw [prefixSingularConcentration_half_fin2, h0]
  have hH_bounds := nuclearSpectralEntropy_strict_between_fin2 (fun h0 ↦ by simp [h0] at hnorm)
    hr hs0 hs1 (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hH_psd, hr, hnorm, h0, h1, hC, hH_bounds⟩

/-- Strict Schur-concavity witness on `Fin 2`: `diag(2, 1)` vs `diag(3, 1)`. -/
theorem nuclearSpectralEntropy_strict_schur_concavity_witness_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, (1 : ℝ)]
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3, (1 : ℝ)]
    TauCeti.MajorizedBy A.nuclearSpectralWeights B.nuclearSpectralWeights ∧
      B.nuclearSpectralEntropy < A.nuclearSpectralEntropy ∧
      A.prefixSingularConcentration (1 / 2) < B.prefixSingularConcentration (1 / 2) := by
  intro A B
  obtain ⟨hsA0, hsA1⟩ := singularValuesFin_diagonal_fin2 (d₀ := 2) (d₁ := 1)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hsB0, hsB1⟩ := singularValuesFin_diagonal_fin2 (d₀ := 3) (d₁ := 1)
    (by norm_num) (by norm_num) (by norm_num)
  have hwA0 : A.nuclearSpectralWeights ⟨0, by decide⟩ = 2 / 3 := by
    rw [(nuclearSpectralWeights_fin2_of_sv hsA0 hsA1).1]; norm_num
  have hwA1 : A.nuclearSpectralWeights ⟨1, by decide⟩ = 1 / 3 := by
    rw [(nuclearSpectralWeights_fin2_of_sv hsA0 hsA1).2]; norm_num
  have hwB0 : B.nuclearSpectralWeights ⟨0, by decide⟩ = 3 / 4 := by
    rw [(nuclearSpectralWeights_fin2_of_sv hsB0 hsB1).1]; norm_num
  have hwB1 : B.nuclearSpectralWeights ⟨1, by decide⟩ = 1 / 4 := by
    rw [(nuclearSpectralWeights_fin2_of_sv hsB0 hsB1).2]; norm_num
  have hmaj : TauCeti.MajorizedBy A.nuclearSpectralWeights B.nuclearSpectralWeights := by
    have hfin2 : TauCeti.MajorizedBy (A.nuclearSpectralWeights ∘ finCongr fin_two_min_eq.symm)
        (B.nuclearSpectralWeights ∘ finCongr fin_two_min_eq.symm) := by
      have h1 : A.nuclearSpectralWeights ∘ finCongr fin_two_min_eq.symm = ![2 / 3, 1 / 3] := by
        ext i; fin_cases i <;> [exact hwA0; exact hwA1]
      have h2 : B.nuclearSpectralWeights ∘ finCongr fin_two_min_eq.symm = ![3 / 4, 1 / 4] := by
        ext i; fin_cases i <;> [exact hwB0; exact hwB1]
      rw [h1, h2, TauCeti.majorizedBy_fin2_iff]; norm_num
    cases fin_two_min_eq; exact hfin2
  have hC : A.prefixSingularConcentration (1 / 2) < B.prefixSingularConcentration (1 / 2) := by
    rw [prefixSingularConcentration_half_fin2, prefixSingularConcentration_half_fin2, hwA0, hwB0]
    norm_num
  have hstrict : B.nuclearSpectralEntropy < A.nuclearSpectralEntropy := by
    rw [nuclearSpectralEntropy_fin2_of_weights hwA0 hwA1,
      nuclearSpectralEntropy_fin2_of_weights hwB0 hwB1]
    have hsc := Real.strictConcaveOn_negMulLog.2
      (show (3 / 4 : ℝ) ∈ Set.Ici 0 by norm_num) (show (1 / 4 : ℝ) ∈ Set.Ici 0 by norm_num)
      (by norm_num)
    have h1 := hsc (a := (5 / 6 : ℝ)) (b := (1 / 6 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    have h2 := hsc (a := (1 / 6 : ℝ)) (b := (5 / 6 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    have hx1 : (5 / 6 : ℝ) • (3 / 4 : ℝ) + (1 / 6 : ℝ) • (1 / 4 : ℝ) = 2 / 3 := by norm_num
    have hx2 : (1 / 6 : ℝ) • (3 / 4 : ℝ) + (5 / 6 : ℝ) • (1 / 4 : ℝ) = 1 / 3 := by norm_num
    rw [hx1] at h1; rw [hx2] at h2; simp only [smul_eq_mul] at h1 h2; linarith
  exact ⟨hmaj, hstrict, hC⟩

/-- Non-diagonal symmetric `2 × 2` exponential Parseval check on `K = [[2, 1], [1, 2]]`
(eigenvalues `3` and `1`) and `v = e₀ = (1, 0)`. -/
theorem isSymm_exp_neg_smul_parseval_witness_fin_two :
    let K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 else 1
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, (0 : ℝ)]
    ∃ hK : K.IsSymm, K 0 1 ≠ 0 ∧ ∀ t : ℝ,
      ‖v - WithLp.toLp 2 (NormedSpace.exp (-(t • K)) *ᵥ v.ofLp)‖ ^ 2 =
        (1 / 2 : ℝ) * (1 - Real.exp (-3 * t)) ^ 2 + (1 / 2 : ℝ) * (1 - Real.exp (-t)) ^ 2 ∧
      ∑ k : Fin 2,
        (1 - Real.exp (-t * (isHermitian_iff_isSymm.mpr hK).eigenvalues k)) ^ 2 *
          ⟪(isHermitian_iff_isSymm.mpr hK).eigenvectorBasis k, v⟫_ℝ ^ 2 =
        (1 / 2 : ℝ) * (1 - Real.exp (-3 * t)) ^ 2 + (1 / 2 : ℝ) * (1 - Real.exp (-t)) ^ 2 := by
  intro K v
  have hK : K.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  refine ⟨hK, by simp [K], fun t ↦ ?_⟩
  let r2 := Real.sqrt 2
  have hr2_sq : r2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr2_ne : r2 ≠ 0 := by positivity
  let U : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then -r2⁻¹ else r2⁻¹
  have hU_mem : U ∈ unitaryGroup (Fin 2) ℝ := by
    rw [mem_unitaryGroup_iff']; ext i j
    fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply] <;> field_simp <;> linarith [hr2_sq]
  have hU_unit : IsUnit U :=
    ⟨⟨U, Uᵀ, unitary_mul_transpose_self hU_mem, unitary_transpose_mul_self hU_mem⟩, rfl⟩
  have hU_inv : U⁻¹ = Uᵀ := inv_eq_right_inv (unitary_mul_transpose_self hU_mem)
  have hK_eq : K = U * Matrix.diagonal ![3, (1 : ℝ)] * Uᵀ := by
    ext i j; rw [Matrix.mul_apply]; simp only [Matrix.mul_diagonal]
    fin_cases i <;> fin_cases j <;> simp [K, U, Fin.sum_univ_two] <;>
      field_simp <;> linarith [hr2_sq]
  have hd : (-t) • ![3, (1 : ℝ)] = ![-3 * t, -t] := by
    ext i; fin_cases i <;> simp; ring
  have htK : -(t • K) = U * Matrix.diagonal ![-3 * t, -t] * U⁻¹ := by
    conv_lhs => rw [hK_eq, ← neg_smul]
    rw [hU_inv, ← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul, hd]
  have hexp : NormedSpace.exp (-(t • K)) =
      U * Matrix.diagonal ![Real.exp (-3 * t), Real.exp (-t)] * Uᵀ := by
    rw [htK, Matrix.exp_conj U _ hU_unit, Matrix.exp_diagonal, hU_inv]
    congr 3; ext i; fin_cases i <;> simp [Real.exp_eq_exp_ℝ]
  have hmulVec0 : (NormedSpace.exp (-(t • K)) *ᵥ v.ofLp) 0 =
      (Real.exp (-3 * t) + Real.exp (-t)) / 2 := by
    rw [hexp, mulVec, dotProduct, Fin.sum_univ_two]
    simp [U, v, Matrix.mul_apply, Fin.sum_univ_two]
    field_simp; rw [hr2_sq]
  have hmulVec1 : (NormedSpace.exp (-(t • K)) *ᵥ v.ofLp) 1 =
      (Real.exp (-3 * t) - Real.exp (-t)) / 2 := by
    rw [hexp, mulVec, dotProduct, Fin.sum_univ_two]
    simp [U, v, Matrix.mul_apply, Fin.sum_univ_two]
    field_simp; rw [hr2_sq]; ring
  have hnorm : ‖v - WithLp.toLp 2 (NormedSpace.exp (-(t • K)) *ᵥ v.ofLp)‖ ^ 2 =
      (1 / 2 : ℝ) * (1 - Real.exp (-3 * t)) ^ 2 + (1 / 2 : ℝ) * (1 - Real.exp (-t)) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial, v,
      Matrix.cons_val_zero, Matrix.cons_val_one, hmulVec0, hmulVec1]
    ring
  exact ⟨hnorm, (hK.norm_sq_sub_exp_neg_smul_mulVec t v).symm.trans hnorm⟩

end Witnesses

end Matrix

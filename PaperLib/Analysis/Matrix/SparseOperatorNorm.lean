module

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.Analysis.Matrix.SubmatrixNorms
public import PaperLib.LinearAlgebra.Matrix.InducedLpNorm
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Probability.RandomMatrix.SymmetricOpNorm
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Sparse Vector Subset Norms and Restricted Operator Norms

This module develops top-$k$ subset $\ell_p$ vector norms and sparse $k$-restricted Euclidean
operator norms on finite-dimensional real vector spaces and real square matrices:

1. **Subset and top-$k$ $\ell_p$ vector norms**: `Matrix.subvecLpNorm p S v` (the $\ell_p$ norm of
   the coordinate restriction of `v` to `S`) and `Matrix.topKVecNorm k p v` (the supremum over
   index subsets `S` of cardinality at most `k`), including nonnegativity, zero laws, monotonicity
   in `S` and `k`, and equivalence with the supremum over `Finset.powersetCard k` when
   `k ≤ Fintype.card ι`.
2. **Sparse $k$-restricted operator norm**: `Matrix.sparseOpNorm M k` (the supremum of the
   Euclidean spectral norms `Matrix.spectralNorm` over principal submatrices `M_{S × S}` with
   `|S| ≤ k`), including seminorm properties, monotonicity in `k`, domination by
   `Matrix.spectralNorm` and `Matrix.Norms.L2Operator`, `Finset.powersetCard k` equivalence,
   entrywise diagonal and off-diagonal bounds, quadratic-form Rayleigh characterization for real
   symmetric matrices via the spectral theorem, and the restricted short-vector image bound
   `topKVecNorm s 2 (M *ᵥ v) ≤ sparseOpNorm M (r + s) * ‖WithLp.toLp 2 v‖` for `r`-sparse `v`.
3. **Sharpness witness**: an explicit `3 × 3` matrix `Matrix.sparseOpNorm_finThree_witness`
   satisfying `0 < sparseOpNorm M 2 = 2 < 3 = ‖M‖`.

## Main declarations

* `Matrix.subvecLpNorm` (`_def`, `_apply`, `_nonneg`, `_empty`, `_zero`, `_neg`, `_smul`,
  `_add_le`, `_mono`, `_two_sq`, `_two_eq_sqrt`, `_univ`, `_le_norm`).
* `Matrix.topKVecNorm` (`_def`, `_nonneg`, `_zero_k`, `_zero_vec`, `_neg`, `_smul`, `_add_le`,
  `_mono_k`, `_le_of_card_le`, `_le_iff`, `Matrix.subvecLpNorm_le_topKVecNorm`, `_le_norm`,
  `_eq_norm_of_card_le`, `_eq_sup'_powersetCard`).
* `Matrix.sparseOpNorm` (`_def`, `_nonneg`, `_zero`, `_zero_k`, `_neg`, `_smul`, `_add_le`,
  `_transpose`, `_mono_k`, `Matrix.spectralNorm_submatrix_le_sparseOpNorm`, `_le_of_card_le`,
  `_le_iff`, `_le_spectralNorm`, `_le_l2OpNorm`, `_eq_spectralNorm_of_card_le`,
  `_eq_sup'_powersetCard`, `Matrix.abs_diag_le_sparseOpNorm`,
  `Matrix.abs_entry_le_sparseOpNorm`).
* `Matrix.abs_dotProduct_mulVec_le_sparseOpNorm`,
  `Matrix.abs_dotProduct_mulVec_le_sparseOpNorm_add`,
  `Matrix.sparseOpNorm_eq_sSup_quadForm_of_isSymm`, `Matrix.topKVecNorm_mulVec_le_sparseOpNorm`.
* `Matrix.sparseOpNorm_finThree_witness`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal Matrix Matrix.Norms.L2Operator NNReal

namespace Matrix

/-! ### 1. Top-`k` Subset `ℓ_p` Vector Norms -/

section SubvecLpNorm

variable {ι : Type*}

/-- The `ℓ_p` norm of the coordinate restriction of `v : ι → ℝ` to a finite subset `S : Finset ι`.
-/
def subvecLpNorm (p : ℝ≥0∞) (S : Finset ι) (v : ι → ℝ) : ℝ :=
  ‖WithLp.toLp p (fun i : S ↦ v i.1)‖

/-- Definitional expansion of `Matrix.subvecLpNorm` as a function of the vector. -/
theorem subvecLpNorm_def (p : ℝ≥0∞) (S : Finset ι) :
    subvecLpNorm p S = fun v ↦ ‖WithLp.toLp p (fun i : S ↦ v i.1)‖ := by
  funext v; rw [subvecLpNorm]

/-- Evaluation formula for `Matrix.subvecLpNorm`. -/
@[simp]
theorem subvecLpNorm_apply (p : ℝ≥0∞) (S : Finset ι) (v : ι → ℝ) :
    subvecLpNorm p S v = ‖WithLp.toLp p (fun i : S ↦ v i.1)‖ := by
  rw [subvecLpNorm_def]

/-- Nonnegativity of `Matrix.subvecLpNorm` for every `p : ℝ≥0∞`. -/
theorem subvecLpNorm_nonneg (p : ℝ≥0∞) (S : Finset ι) (v : ι → ℝ) :
    0 ≤ subvecLpNorm p S v := by
  rw [subvecLpNorm_apply]
  rcases eq_or_ne p 0 with rfl | hp0
  · rw [PiLp.norm_eq_card]; exact Nat.cast_nonneg _
  · rcases eq_or_ne p ⊤ with rfl | hpt
    · rw [PiLp.norm_eq_ciSup]; exact Real.iSup_nonneg fun _ ↦ norm_nonneg _
    · have hpos : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
      rw [PiLp.norm_eq_sum hpos]
      exact Real.rpow_nonneg
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _

/-- The subset `ℓ_p` norm over the empty subset vanishes. -/
theorem subvecLpNorm_empty (p : ℝ≥0∞) (v : ι → ℝ) :
    subvecLpNorm p (∅ : Finset ι) v = 0 := by
  rw [subvecLpNorm_apply]
  rcases eq_or_ne p 0 with rfl | hp0
  · rw [PiLp.norm_eq_card]; simp
  · rcases eq_or_ne p ⊤ with rfl | hpt
    · rw [PiLp.norm_eq_ciSup]; simp
    · have hpos : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
      rw [PiLp.norm_eq_sum hpos]; simp [Real.zero_rpow (inv_ne_zero hpos.ne')]

/-- The subset `ℓ_p` norm of the zero vector vanishes. -/
theorem subvecLpNorm_zero (p : ℝ≥0∞) (S : Finset ι) :
    subvecLpNorm p S (0 : ι → ℝ) = 0 := by
  rw [subvecLpNorm_apply]
  rcases eq_or_ne p 0 with rfl | hp0
  · rw [PiLp.norm_eq_card]; simp
  · rcases eq_or_ne p ⊤ with rfl | hpt
    · rw [PiLp.norm_eq_ciSup]; simp
    · have hpos : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
      rw [PiLp.norm_eq_sum hpos]
      simp [Real.zero_rpow hpos.ne', Real.zero_rpow (inv_ne_zero hpos.ne')]

/-- Negation invariance of `Matrix.subvecLpNorm`. -/
theorem subvecLpNorm_neg (p : ℝ≥0∞) (S : Finset ι) (v : ι → ℝ) :
    subvecLpNorm p S (-v) = subvecLpNorm p S v := by
  rw [subvecLpNorm_apply, subvecLpNorm_apply]
  rcases eq_or_ne p 0 with rfl | hp0
  · rw [PiLp.norm_eq_card, PiLp.norm_eq_card]; simp
  · rcases eq_or_ne p ⊤ with rfl | hpt
    · rw [PiLp.norm_eq_ciSup, PiLp.norm_eq_ciSup]; simp
    · have hpos : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
      rw [PiLp.norm_eq_sum hpos, PiLp.norm_eq_sum hpos]; simp

/-- Absolute homogeneity of `Matrix.subvecLpNorm` for `p ≠ 0`. -/
theorem subvecLpNorm_smul {p : ℝ≥0∞} (hp : p ≠ 0) (S : Finset ι) (c : ℝ) (v : ι → ℝ) :
    subvecLpNorm p S (c • v) = |c| * subvecLpNorm p S v := by
  rw [subvecLpNorm_apply, subvecLpNorm_apply]
  rcases eq_or_ne p ⊤ with rfl | hpt
  · rw [PiLp.norm_eq_ciSup, PiLp.norm_eq_ciSup]
    rcases isEmpty_or_nonempty S with _ | _
    · simp
    · simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul]
      exact (Real.mul_iSup_of_nonneg (abs_nonneg c) _).symm
  · have hpos : 0 < p.toReal := ENNReal.toReal_pos hp hpt
    rw [PiLp.norm_eq_sum hpos, PiLp.norm_eq_sum hpos]
    simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
      Real.mul_rpow (abs_nonneg c) (abs_nonneg _), ← Finset.mul_sum]
    rw [Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) _)
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel hpos.ne', Real.rpow_one]

/-- Triangle inequality for `Matrix.subvecLpNorm` when `1 ≤ p`. -/
theorem subvecLpNorm_add_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (S : Finset ι) (u v : ι → ℝ) :
    subvecLpNorm p S (u + v) ≤ subvecLpNorm p S u + subvecLpNorm p S v := by
  rw [subvecLpNorm_apply, subvecLpNorm_apply, subvecLpNorm_apply]
  exact norm_add_le (WithLp.toLp p (fun i : S ↦ u i.1)) (WithLp.toLp p (fun i : S ↦ v i.1))

/-- Subset monotonicity of `Matrix.subvecLpNorm` for every `p : ℝ≥0∞`. -/
theorem subvecLpNorm_mono (p : ℝ≥0∞) {S T : Finset ι} (hST : S ⊆ T) (v : ι → ℝ) :
    subvecLpNorm p S v ≤ subvecLpNorm p T v := by
  rw [subvecLpNorm_apply, subvecLpNorm_apply]
  rcases eq_or_ne p 0 with rfl | hp0
  · classical
    rw [PiLp.norm_eq_card, PiLp.norm_eq_card, Nat.cast_le]
    exact Finset.card_le_card_of_injOn (fun x ↦ ⟨x.1, hST x.2⟩) (fun x hx ↦ by simpa using hx)
      (fun _ _ _ _ hab ↦ Subtype.ext (by simpa using congrArg Subtype.val hab))
  · rcases eq_or_ne p ⊤ with rfl | hpt
    · rcases S.eq_empty_or_nonempty with rfl | hSne
      · have h0 : ‖WithLp.toLp ⊤ (fun i : (∅ : Finset ι) ↦ v i.1)‖ = 0 := by
          rw [PiLp.norm_eq_ciSup]; simp
        rw [h0]; simpa only [subvecLpNorm_apply] using subvecLpNorm_nonneg ⊤ T v
      · have hSne' : Nonempty S := hSne.coe_sort
        rw [PiLp.norm_eq_ciSup, PiLp.norm_eq_ciSup]
        exact ciSup_le fun i ↦
          @le_ciSup _ T _ (fun j : T ↦ ‖(WithLp.toLp ⊤ (fun k : T ↦ v k.1)).ofLp j‖)
            (Finite.bddAbove_range _) ⟨i.1, hST i.2⟩
    · have hpos : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
      rw [PiLp.norm_eq_sum hpos, PiLp.norm_eq_sum hpos]
      refine Real.rpow_le_rpow
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) ?_
        (one_div_nonneg.mpr hpos.le)
      rw [Finset.sum_coe_sort S (fun i ↦ ‖v i‖ ^ p.toReal),
        Finset.sum_coe_sort T (fun i ↦ ‖v i‖ ^ p.toReal)]
      exact Finset.sum_le_sum_of_subset_of_nonneg hST
        fun _ _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _

/-- Squared Euclidean subset norm equals the sum of squared coordinates on `S`. -/
theorem subvecLpNorm_two_sq (S : Finset ι) (v : ι → ℝ) :
    subvecLpNorm 2 S v ^ 2 = ∑ i ∈ S, v i ^ 2 := by
  rw [subvecLpNorm_apply, PiLp.norm_sq_eq_of_L2]
  simp only [Real.norm_eq_abs, sq_abs]
  exact Finset.sum_coe_sort S (fun i ↦ v i ^ 2)

/-- Euclidean subset norm equals `Real.sqrt (∑ i ∈ S, v i ^ 2)`. -/
theorem subvecLpNorm_two_eq_sqrt (S : Finset ι) (v : ι → ℝ) :
    subvecLpNorm 2 S v = Real.sqrt (∑ i ∈ S, v i ^ 2) := by
  rw [← subvecLpNorm_two_sq S v, Real.sqrt_sq (subvecLpNorm_nonneg 2 S v)]

/-- Subset `ℓ_p` norm on `Finset.univ` equals the ambient `PiLp` norm. -/
theorem subvecLpNorm_univ [Fintype ι] (p : ℝ≥0∞) (v : ι → ℝ) :
    subvecLpNorm p Finset.univ v = ‖WithLp.toLp p v‖ := by
  rw [subvecLpNorm_apply]
  let e : (Finset.univ : Finset ι) ≃ ι := Equiv.subtypeUnivEquiv Finset.mem_univ
  rcases eq_or_ne p 0 with rfl | hp0
  · classical
    rw [PiLp.norm_eq_card, PiLp.norm_eq_card]
    congr 1
    exact Finset.card_bij (fun x _ ↦ x.1) (fun x hx ↦ by simpa using hx)
      (fun _ _ _ _ hab ↦ Subtype.ext hab)
      (fun b hb ↦ ⟨⟨b, Finset.mem_univ b⟩, by simpa using hb, rfl⟩)
  · rcases eq_or_ne p ⊤ with rfl | hpt
    · rw [PiLp.norm_eq_ciSup, PiLp.norm_eq_ciSup]; exact e.iSup_congr fun _ ↦ rfl
    · have hpos : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
      rw [PiLp.norm_eq_sum hpos, PiLp.norm_eq_sum hpos]
      congr 1
      exact e.sum_comp fun i ↦ ‖v i‖ ^ p.toReal

/-- Any subset `ℓ_p` norm is bounded above by the full `PiLp` norm. -/
theorem subvecLpNorm_le_norm [Fintype ι] (p : ℝ≥0∞) (S : Finset ι) (v : ι → ℝ) :
    subvecLpNorm p S v ≤ ‖WithLp.toLp p v‖ :=
  (subvecLpNorm_mono p (Finset.subset_univ S) v).trans_eq (subvecLpNorm_univ p v)

end SubvecLpNorm

section TopKVecNorm

variable {ι : Type*} [Fintype ι]

/-- The top-`k` subset `ℓ_p` vector norm of `v : ι → ℝ`, defined as the supremum of
`Matrix.subvecLpNorm p S v` over all subsets `S : Finset ι` with `S.card ≤ k`. -/
def topKVecNorm (k : ℕ) (p : ℝ≥0∞) (v : ι → ℝ) : ℝ :=
  ((Finset.univ : Finset (Finset ι)).filter (fun S ↦ S.card ≤ k)).sup'
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩ (fun S ↦ subvecLpNorm p S v)

/-- Definitional expansion of `Matrix.topKVecNorm`. -/
theorem topKVecNorm_def (k : ℕ) (p : ℝ≥0∞) (v : ι → ℝ) :
    topKVecNorm k p v =
      ((Finset.univ : Finset (Finset ι)).filter (fun S ↦ S.card ≤ k)).sup'
        ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩ (fun S ↦ subvecLpNorm p S v) := by
  rw [topKVecNorm]

/-- `Matrix.subvecLpNorm p S v ≤ Matrix.topKVecNorm k p v` whenever `S.card ≤ k`. -/
theorem subvecLpNorm_le_topKVecNorm {k : ℕ} {p : ℝ≥0∞} {S : Finset ι} (hS : S.card ≤ k)
    (v : ι → ℝ) :
    subvecLpNorm p S v ≤ topKVecNorm k p v := by
  rw [topKVecNorm_def]
  exact Finset.le_sup' (fun T ↦ subvecLpNorm p T v)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩)

/-- Upper bound criterion for `Matrix.topKVecNorm`. -/
theorem topKVecNorm_le_of_card_le {k : ℕ} {p : ℝ≥0∞} {v : ι → ℝ} {c : ℝ}
    (hc : ∀ S : Finset ι, S.card ≤ k → subvecLpNorm p S v ≤ c) :
    topKVecNorm k p v ≤ c := by
  rw [topKVecNorm_def]
  exact Finset.sup'_le _ _ fun S hS ↦ hc S (Finset.mem_filter.mp hS).2

/-- Equivalence characterizing upper bounds on `Matrix.topKVecNorm`. -/
theorem topKVecNorm_le_iff (k : ℕ) (p : ℝ≥0∞) (v : ι → ℝ) (c : ℝ) :
    topKVecNorm k p v ≤ c ↔ ∀ S : Finset ι, S.card ≤ k → subvecLpNorm p S v ≤ c :=
  ⟨fun h _ hS ↦ (subvecLpNorm_le_topKVecNorm hS v).trans h, topKVecNorm_le_of_card_le⟩

/-- Nonnegativity of `Matrix.topKVecNorm`. -/
theorem topKVecNorm_nonneg (k : ℕ) (p : ℝ≥0∞) (v : ι → ℝ) :
    0 ≤ topKVecNorm k p v :=
  (subvecLpNorm_nonneg p ∅ v).trans (subvecLpNorm_le_topKVecNorm (Nat.zero_le k) v)

/-- The top-`0` vector norm vanishes. -/
@[simp]
theorem topKVecNorm_zero_k (p : ℝ≥0∞) (v : ι → ℝ) :
    topKVecNorm 0 p v = 0 := by
  refine le_antisymm (topKVecNorm_le_of_card_le fun S hS ↦ ?_) (topKVecNorm_nonneg 0 p v)
  rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hS), subvecLpNorm_empty]

/-- The top-`k` vector norm of the zero vector vanishes. -/
@[simp]
theorem topKVecNorm_zero_vec (k : ℕ) (p : ℝ≥0∞) :
    topKVecNorm k p (0 : ι → ℝ) = 0 :=
  le_antisymm (topKVecNorm_le_of_card_le fun S _ ↦ by rw [subvecLpNorm_zero])
    (topKVecNorm_nonneg k p 0)

/-- Negation invariance of `Matrix.topKVecNorm`. -/
@[simp]
theorem topKVecNorm_neg (k : ℕ) (p : ℝ≥0∞) (v : ι → ℝ) :
    topKVecNorm k p (-v) = topKVecNorm k p v := by
  simp only [topKVecNorm_def, subvecLpNorm_neg]

/-- Absolute homogeneity of `Matrix.topKVecNorm` for `p ≠ 0`. -/
theorem topKVecNorm_smul (k : ℕ) {p : ℝ≥0∞} (hp : p ≠ 0) (c : ℝ) (v : ι → ℝ) :
    topKVecNorm k p (c • v) = |c| * topKVecNorm k p v := by
  rw [topKVecNorm_def, topKVecNorm_def]
  exact (Finset.sup'_congr _ rfl fun S _ ↦ subvecLpNorm_smul hp S c v).trans
    (Finset.apply_sup'_eq_sup'_comp _ (fun x ↦ |c| * x)
      (fun x y ↦ mul_max_of_nonneg x y (abs_nonneg c))).symm

/-- Triangle inequality for `Matrix.topKVecNorm` when `1 ≤ p`. -/
theorem topKVecNorm_add_le (k : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (u v : ι → ℝ) :
    topKVecNorm k p (u + v) ≤ topKVecNorm k p u + topKVecNorm k p v :=
  topKVecNorm_le_of_card_le fun _ hS ↦ (subvecLpNorm_add_le p _ u v).trans
    (add_le_add (subvecLpNorm_le_topKVecNorm hS u) (subvecLpNorm_le_topKVecNorm hS v))

/-- Monotonicity of `Matrix.topKVecNorm` in the sparsity parameter `k`. -/
theorem topKVecNorm_mono_k {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (p : ℝ≥0∞) (v : ι → ℝ) :
    topKVecNorm k₁ p v ≤ topKVecNorm k₂ p v :=
  topKVecNorm_le_of_card_le fun _ hS ↦ subvecLpNorm_le_topKVecNorm (hS.trans hk) v

/-- The top-`k` vector norm never exceeds the full `PiLp` norm. -/
theorem topKVecNorm_le_norm (k : ℕ) (p : ℝ≥0∞) (v : ι → ℝ) :
    topKVecNorm k p v ≤ ‖WithLp.toLp p v‖ :=
  topKVecNorm_le_of_card_le fun S _ ↦ subvecLpNorm_le_norm p S v

/-- When `Fintype.card ι ≤ k`, `Matrix.topKVecNorm k p v` equals the full `PiLp` norm. -/
theorem topKVecNorm_eq_norm_of_card_le {k : ℕ} (hk : Fintype.card ι ≤ k) (p : ℝ≥0∞)
    (v : ι → ℝ) :
    topKVecNorm k p v = ‖WithLp.toLp p v‖ :=
  le_antisymm (topKVecNorm_le_norm k p v)
    ((subvecLpNorm_univ p v).symm.trans_le (subvecLpNorm_le_topKVecNorm (by simpa using hk) v))

/-- When `k ≤ Fintype.card ι`, `Matrix.topKVecNorm k p v` equals the supremum of
`Matrix.subvecLpNorm p S v` over all `k`-element subsets `S ∈ Finset.univ.powersetCard k`. -/
theorem topKVecNorm_eq_sup'_powersetCard {k : ℕ} (hk : k ≤ Fintype.card ι)
    (p : ℝ≥0∞) (v : ι → ℝ) :
    topKVecNorm k p v =
      ((Finset.univ : Finset ι).powersetCard k).sup'
        (Finset.powersetCard_nonempty.mpr (by simpa using hk)) (fun S ↦ subvecLpNorm p S v) := by
  refine le_antisymm ?_
    (Finset.sup'_le _ _ fun T hT ↦
      subvecLpNorm_le_topKVecNorm (Finset.mem_powersetCard.mp hT).2.le v)
  refine topKVecNorm_le_of_card_le fun S hS ↦ ?_
  obtain ⟨T, hST, hTcard⟩ := Finset.exists_superset_card_eq hS hk
  exact (subvecLpNorm_mono p hST v).trans
    (Finset.le_sup' (fun U ↦ subvecLpNorm p U v)
      (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hTcard⟩))

end TopKVecNorm

/-! ### 2. Sparse `k`-Restricted Operator Norm -/

section SparseOpNorm

private lemma spectralNorm_submatrix_le {m n m' n' : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    [Fintype m'] [Fintype n'] [DecidableEq n'] (A : Matrix m n ℝ) {f : m' → m} {g : n' → n}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    spectralNorm (A.submatrix f g) ≤ spectralNorm A := by
  rw [← singularValue_zero_eq_spectralNorm, ← singularValue_zero_eq_spectralNorm,
    singularValue_def, singularValue_def]
  exact singularValues_toEuclideanLin_submatrix_le A hf hg 0

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
private lemma spectralNorm_submatrix_mono (M : Matrix ι ι ℝ) {S T : Finset ι} (hST : S ⊆ T) :
    spectralNorm (M.submatrix (fun i : S ↦ i.1) (fun j : S ↦ j.1)) ≤
      spectralNorm (M.submatrix (fun i : T ↦ i.1) (fun j : T ↦ j.1)) := by
  let f : S → T := fun i ↦ ⟨i.1, hST i.2⟩
  have hf : Function.Injective f := fun _ _ h ↦
    Subtype.ext (by simpa [f] using congrArg Subtype.val h)
  have hsub : M.submatrix (fun i : S ↦ i.1) (fun j : S ↦ j.1) =
      (M.submatrix (fun i : T ↦ i.1) (fun j : T ↦ j.1)).submatrix f f := rfl
  rw [hsub]
  exact spectralNorm_submatrix_le _ hf hf

/-- The sparse `k`-restricted Euclidean operator norm of `M : Matrix ι ι ℝ`, defined as the
supremum of `Matrix.spectralNorm` over all principal submatrices on subsets `S` with `S.card ≤ k`.
-/
def sparseOpNorm (M : Matrix ι ι ℝ) (k : ℕ) : ℝ :=
  ((Finset.univ : Finset (Finset ι)).filter (fun S ↦ S.card ≤ k)).sup'
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
    (fun S ↦ spectralNorm (M.submatrix (fun i : S ↦ i.1) (fun j : S ↦ j.1)))

/-- Definitional expansion of `Matrix.sparseOpNorm`. -/
theorem sparseOpNorm_def (M : Matrix ι ι ℝ) (k : ℕ) :
    sparseOpNorm M k =
      ((Finset.univ : Finset (Finset ι)).filter (fun S ↦ S.card ≤ k)).sup'
        ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
        (fun S ↦ spectralNorm (M.submatrix (fun i : S ↦ i.1) (fun j : S ↦ j.1))) := by
  rw [sparseOpNorm]

/-- Principal submatrices of size at most `k` have spectral norm bounded by `Matrix.sparseOpNorm`.
-/
theorem spectralNorm_submatrix_le_sparseOpNorm (M : Matrix ι ι ℝ) {k : ℕ} {S : Finset ι}
    (hS : S.card ≤ k) :
    spectralNorm (M.submatrix (fun i : S ↦ i.1) (fun j : S ↦ j.1)) ≤ sparseOpNorm M k := by
  rw [sparseOpNorm_def]
  exact Finset.le_sup'
    (fun T : Finset ι ↦ spectralNorm (M.submatrix (fun i : T ↦ i.1) (fun j : T ↦ j.1)))
    (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩)

/-- Upper bound criterion for `Matrix.sparseOpNorm`. -/
theorem sparseOpNorm_le_of_card_le (M : Matrix ι ι ℝ) {k : ℕ} {c : ℝ}
    (hc : ∀ S : Finset ι, S.card ≤ k →
      spectralNorm (M.submatrix (fun i : S ↦ i.1) (fun j : S ↦ j.1)) ≤ c) :
    sparseOpNorm M k ≤ c := by
  rw [sparseOpNorm_def]
  exact Finset.sup'_le _ _ fun S hS ↦ hc S (Finset.mem_filter.mp hS).2

/-- Equivalence characterizing upper bounds on `Matrix.sparseOpNorm`. -/
theorem sparseOpNorm_le_iff (M : Matrix ι ι ℝ) (k : ℕ) (c : ℝ) :
    sparseOpNorm M k ≤ c ↔ ∀ S : Finset ι, S.card ≤ k →
      spectralNorm (M.submatrix (fun i : S ↦ i.1) (fun j : S ↦ j.1)) ≤ c :=
  ⟨fun h _ hS ↦ (spectralNorm_submatrix_le_sparseOpNorm M hS).trans h,
    sparseOpNorm_le_of_card_le M⟩

/-- Nonnegativity of `Matrix.sparseOpNorm`. -/
theorem sparseOpNorm_nonneg (M : Matrix ι ι ℝ) (k : ℕ) :
    0 ≤ sparseOpNorm M k :=
  (spectralNorm_nonneg _).trans
    (spectralNorm_submatrix_le_sparseOpNorm M (S := ∅) (Nat.zero_le k))

/-- The sparse operator norm of the zero matrix vanishes. -/
@[simp]
theorem sparseOpNorm_zero (k : ℕ) :
    sparseOpNorm (0 : Matrix ι ι ℝ) k = 0 :=
  le_antisymm (sparseOpNorm_le_of_card_le _ fun S _ ↦ by
    change spectralNorm (0 : Matrix S S ℝ) ≤ 0; rw [spectralNorm_zero]) (sparseOpNorm_nonneg 0 k)

/-- The `0`-sparse operator norm vanishes for every matrix. -/
@[simp]
theorem sparseOpNorm_zero_k (M : Matrix ι ι ℝ) :
    sparseOpNorm M 0 = 0 := by
  refine le_antisymm (sparseOpNorm_le_of_card_le M fun S hS ↦ ?_) (sparseOpNorm_nonneg M 0)
  have hS0 : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hS)
  subst hS0
  have h0 : M.submatrix (fun i : (∅ : Finset ι) ↦ i.1) (fun j : (∅ : Finset ι) ↦ j.1) = 0 :=
    Matrix.ext fun ⟨_, hi⟩ _ ↦ False.elim (Finset.notMem_empty _ hi)
  rw [h0, spectralNorm_zero]

/-- Negation invariance of `Matrix.sparseOpNorm`. -/
@[simp]
theorem sparseOpNorm_neg (M : Matrix ι ι ℝ) (k : ℕ) :
    sparseOpNorm (-M) k = sparseOpNorm M k := by
  simp only [sparseOpNorm_def]
  exact Finset.sup'_congr _ rfl fun S _ ↦
    spectralNorm_neg (M.submatrix (fun i : S ↦ i.1) (fun j : S ↦ j.1))

/-- Absolute homogeneity of `Matrix.sparseOpNorm`. -/
@[simp]
theorem sparseOpNorm_smul (c : ℝ) (M : Matrix ι ι ℝ) (k : ℕ) :
    sparseOpNorm (c • M) k = |c| * sparseOpNorm M k := by
  rw [sparseOpNorm_def, sparseOpNorm_def]
  refine (Finset.sup'_congr _ rfl fun S _ ↦ ?_).trans
    (Finset.apply_sup'_eq_sup'_comp _ (fun x ↦ |c| * x)
      (fun x y ↦ mul_max_of_nonneg x y (abs_nonneg c))).symm
  rw [← Real.norm_eq_abs]; exact spectralNorm_smul c _

/-- Triangle inequality for `Matrix.sparseOpNorm`. -/
theorem sparseOpNorm_add_le (M N : Matrix ι ι ℝ) (k : ℕ) :
    sparseOpNorm (M + N) k ≤ sparseOpNorm M k + sparseOpNorm N k :=
  sparseOpNorm_le_of_card_le _ fun _ hS ↦ (spectralNorm_add_le _ _).trans
    (add_le_add (spectralNorm_submatrix_le_sparseOpNorm M hS)
      (spectralNorm_submatrix_le_sparseOpNorm N hS))

/-- Transposition invariance of `Matrix.sparseOpNorm`. -/
@[simp]
theorem sparseOpNorm_transpose (M : Matrix ι ι ℝ) (k : ℕ) :
    sparseOpNorm Mᵀ k = sparseOpNorm M k := by
  simp only [sparseOpNorm_def]
  exact Finset.sup'_congr _ rfl fun S _ ↦
    spectralNorm_transpose (M.submatrix (fun i : S ↦ i.1) (fun j : S ↦ j.1))

/-- Monotonicity of `Matrix.sparseOpNorm` in the sparsity parameter `k`. -/
theorem sparseOpNorm_mono_k (M : Matrix ι ι ℝ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    sparseOpNorm M k₁ ≤ sparseOpNorm M k₂ :=
  sparseOpNorm_le_of_card_le M fun _ hS ↦ spectralNorm_submatrix_le_sparseOpNorm M (hS.trans hk)

/-- `Matrix.sparseOpNorm M k` never exceeds `Matrix.spectralNorm M`. -/
theorem sparseOpNorm_le_spectralNorm (M : Matrix ι ι ℝ) (k : ℕ) :
    sparseOpNorm M k ≤ spectralNorm M :=
  sparseOpNorm_le_of_card_le M fun _ _ ↦
    spectralNorm_submatrix_le M Subtype.coe_injective Subtype.coe_injective

/-- `Matrix.sparseOpNorm M k` never exceeds the Euclidean operator norm `‖M‖` under
`Matrix.Norms.L2Operator`. -/
theorem sparseOpNorm_le_l2OpNorm (M : Matrix ι ι ℝ) (k : ℕ) :
    sparseOpNorm M k ≤ ‖M‖ :=
  (sparseOpNorm_le_spectralNorm M k).trans_eq (spectralNorm_eq_l2OpNorm M)

/-- When `Fintype.card ι ≤ k`, `Matrix.sparseOpNorm M k` equals `Matrix.spectralNorm M`. -/
theorem sparseOpNorm_eq_spectralNorm_of_card_le (M : Matrix ι ι ℝ) {k : ℕ}
    (hk : Fintype.card ι ≤ k) :
    sparseOpNorm M k = spectralNorm M := by
  refine le_antisymm (sparseOpNorm_le_spectralNorm M k) ?_
  let e : (Finset.univ : Finset ι) ≃ ι := Equiv.subtypeUnivEquiv Finset.mem_univ
  have hnorm : spectralNorm (M.submatrix e e) = spectralNorm M := by
    rw [spectralNorm_eq_l2OpNorm, spectralNorm_eq_l2OpNorm]; exact l2_opNorm_submatrix_equiv M e e
  rw [← hnorm]
  exact spectralNorm_submatrix_le_sparseOpNorm M (by simpa using hk)

/-- When `k ≤ Fintype.card ι`, `Matrix.sparseOpNorm M k` equals the supremum of principal
submatrix spectral norms over `Finset.univ.powersetCard k`. -/
theorem sparseOpNorm_eq_sup'_powersetCard (M : Matrix ι ι ℝ) {k : ℕ} (hk : k ≤ Fintype.card ι) :
    sparseOpNorm M k =
      ((Finset.univ : Finset ι).powersetCard k).sup'
        (Finset.powersetCard_nonempty.mpr (by simpa using hk))
        (fun S ↦ spectralNorm (M.submatrix (fun i : S ↦ i.1) (fun j : S ↦ j.1))) := by
  refine le_antisymm ?_
    (Finset.sup'_le _ _ fun T hT ↦
      spectralNorm_submatrix_le_sparseOpNorm M (Finset.mem_powersetCard.mp hT).2.le)
  refine sparseOpNorm_le_of_card_le M fun S hS ↦ ?_
  obtain ⟨T, hST, hTcard⟩ := Finset.exists_superset_card_eq hS hk
  exact (spectralNorm_submatrix_mono M hST).trans
    (Finset.le_sup' (fun U : Finset ι ↦
      spectralNorm (M.submatrix (fun i : U ↦ i.1) (fun j : U ↦ j.1)))
      (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hTcard⟩))

/-- Entrywise diagonal bound: for `1 ≤ k`, every diagonal entry satisfies
`|M i i| ≤ sparseOpNorm M k`. -/
theorem abs_diag_le_sparseOpNorm {k : ℕ} (hk : 1 ≤ k) (M : Matrix ι ι ℝ) (i : ι) :
    |M i i| ≤ sparseOpNorm M k := by
  let S : Finset ι := {i}
  let M_S := M.submatrix (fun a : S ↦ a.1) (fun b : S ↦ b.1)
  have hi : i ∈ S := Finset.mem_singleton_self i
  calc |M i i| = ‖M_S ⟨i, hi⟩ ⟨i, hi⟩‖ := by simp [M_S, Real.norm_eq_abs]
    _ ≤ ‖M_S‖ := Matrix.norm_apply_le_l2_opNorm M_S ⟨i, hi⟩ ⟨i, hi⟩
    _ = spectralNorm M_S := (spectralNorm_eq_l2OpNorm M_S).symm
    _ ≤ sparseOpNorm M k := spectralNorm_submatrix_le_sparseOpNorm M (by simpa [S] using hk)

/-- Entrywise bound: for `2 ≤ k`, every entry satisfies `|M i j| ≤ sparseOpNorm M k`. -/
theorem abs_entry_le_sparseOpNorm {k : ℕ} (hk : 2 ≤ k) (M : Matrix ι ι ℝ) (i j : ι) :
    |M i j| ≤ sparseOpNorm M k := by
  let S : Finset ι := {i, j}
  let M_S := M.submatrix (fun a : S ↦ a.1) (fun b : S ↦ b.1)
  have hi : i ∈ S := by simp [S]
  have hj : j ∈ S := by simp [S]
  calc |M i j| = ‖M_S ⟨i, hi⟩ ⟨j, hj⟩‖ := by simp [M_S, Real.norm_eq_abs]
    _ ≤ ‖M_S‖ := Matrix.norm_apply_le_l2_opNorm M_S ⟨i, hi⟩ ⟨j, hj⟩
    _ = spectralNorm M_S := (spectralNorm_eq_l2OpNorm M_S).symm
    _ ≤ sparseOpNorm M k :=
      spectralNorm_submatrix_le_sparseOpNorm M ((Finset.card_le_two).trans hk)

end SparseOpNorm

/-! ### 3. Sparse Quadratic Forms, Rayleigh Characterization, and Restricted Short-Vector Image -/

section SparseQuadraticAndShortVector

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private lemma dotProduct_mulVec_eq_submatrix (M : Matrix ι ι ℝ) (S T : Finset ι)
    (u v : ι → ℝ) (hu : ∀ i ∉ S, u i = 0) (hv : ∀ j ∉ T, v j = 0) :
    u ⬝ᵥ (M *ᵥ v) =
      (fun i : S ↦ u i.1) ⬝ᵥ ((M.submatrix (fun i : S ↦ i.1) (fun j : T ↦ j.1)) *ᵥ
        (fun j : T ↦ v j.1)) := by
  simp only [dotProduct, mulVec, submatrix_apply]
  rw [← (Finset.sum_subset (Finset.subset_univ S) fun i _ h ↦ by simp [hu i h]),
    ← Finset.sum_coe_sort S]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg (u i.1 * ·) ?_
  rw [← (Finset.sum_subset (Finset.subset_univ T) fun j _ h ↦ by simp [hv j h]),
    ← Finset.sum_coe_sort T]

omit [DecidableEq ι] in
private lemma sum_sq_eq_submatrix {S : Finset ι} (v : ι → ℝ) (hv : ∀ i ∉ S, v i = 0) :
    (∑ i : ι, v i ^ 2) = ∑ i : S, v i.1 ^ 2 := by
  rw [Finset.sum_coe_sort S (fun i ↦ v i ^ 2)]
  exact (Finset.sum_subset (Finset.subset_univ S) fun i _ h ↦ by simp [hv i h]).symm

/-- **Bilinear sparse operator-norm bound**: if `u` has support size at most `s` and `v` has
support size at most `r`, then
`|u ⬝ᵥ (M *ᵥ v)| ≤ sparseOpNorm M (r + s) * ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖`. -/
theorem abs_dotProduct_mulVec_le_sparseOpNorm_add (M : Matrix ι ι ℝ) {r s : ℕ}
    {u v : ι → ℝ} (hu : (Finset.univ.filter (fun i ↦ u i ≠ 0)).card ≤ s)
    (hv : (Finset.univ.filter (fun j ↦ v j ≠ 0)).card ≤ r) :
    |u ⬝ᵥ (M *ᵥ v)| ≤
      sparseOpNorm M (r + s) * ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖ := by
  let Su := Finset.univ.filter (fun i ↦ u i ≠ 0)
  let Sv := Finset.univ.filter (fun j ↦ v j ≠ 0)
  let S := Sv ∪ Su
  have hS_card : S.card ≤ r + s := (Finset.card_union_le Sv Su).trans (Nat.add_le_add hv hu)
  have hu0 : ∀ i ∉ S, u i = 0 := fun i hiS ↦ by_contra fun h ↦
    hiS (Finset.mem_union_right Sv (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))
  have hv0 : ∀ j ∉ S, v j = 0 := fun j hjS ↦ by_contra fun h ↦
    hjS (Finset.mem_union_left Su (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩))
  rw [dotProduct_mulVec_eq_submatrix M S S u v hu0 hv0]
  have hbound := Matrix.abs_dotProduct_mulVec_le_l2_opNorm
    (M.submatrix (fun i : S ↦ i.1) (fun j : S ↦ j.1)) (fun i : S ↦ u i.1) (fun j : S ↦ v j.1)
  have hnorm_u : Real.sqrt (∑ i : S, u i.1 ^ 2) = ‖WithLp.toLp 2 u‖ := by
    rw [← sum_sq_eq_submatrix u hu0, PiLp.norm_eq_of_L2]
    exact congrArg Real.sqrt (Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs])
  have hnorm_v : Real.sqrt (∑ j : S, v j.1 ^ 2) = ‖WithLp.toLp 2 v‖ := by
    rw [← sum_sq_eq_submatrix v hv0, PiLp.norm_eq_of_L2]
    exact congrArg Real.sqrt (Finset.sum_congr rfl fun j _ ↦ by simp [Real.norm_eq_abs, sq_abs])
  rw [hnorm_u, hnorm_v, ← spectralNorm_eq_l2OpNorm] at hbound
  exact hbound.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (spectralNorm_submatrix_le_sparseOpNorm M hS_card)
      (norm_nonneg _)) (norm_nonneg _))

/-- **Quadratic-form sparse operator-norm bound**: for any `M : Matrix ι ι ℝ` and any `k`-sparse
vector `v`, `|v ⬝ᵥ (M *ᵥ v)| ≤ sparseOpNorm M k * (∑ i, v i ^ 2)`. -/
theorem abs_dotProduct_mulVec_le_sparseOpNorm (M : Matrix ι ι ℝ) {k : ℕ} {v : ι → ℝ}
    (hv : (Finset.univ.filter (fun i ↦ v i ≠ 0)).card ≤ k) :
    |v ⬝ᵥ (M *ᵥ v)| ≤ sparseOpNorm M k * (∑ i, v i ^ 2) := by
  let S := Finset.univ.filter (fun i ↦ v i ≠ 0)
  have hv0 : ∀ i ∉ S, v i = 0 := fun i hiS ↦ by_contra fun h ↦
    hiS (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
  rw [dotProduct_mulVec_eq_submatrix M S S v v hv0 hv0]
  have hbound := Matrix.abs_dotProduct_mulVec_le_l2_opNorm
    (M.submatrix (fun i : S ↦ i.1) (fun j : S ↦ j.1)) (fun i : S ↦ v i.1) (fun j : S ↦ v j.1)
  have hsq : Real.sqrt (∑ i : S, v i.1 ^ 2) * Real.sqrt (∑ i : S, v i.1 ^ 2) =
      ∑ i : ι, v i ^ 2 := by
    rw [← sum_sq_eq_submatrix v hv0,
      Real.mul_self_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  rw [mul_assoc, hsq, ← spectralNorm_eq_l2OpNorm] at hbound
  exact hbound.trans (mul_le_mul_of_nonneg_right (spectralNorm_submatrix_le_sparseOpNorm M hv)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- **Rayleigh quotient / sparse quadratic-form characterization**: for a real symmetric matrix
`M : Matrix ι ι ℝ` (`M.IsSymm`), `Matrix.sparseOpNorm M k` equals the supremum of
`|v ⬝ᵥ (M *ᵥ v)|` over all `k`-sparse vectors `v` with `∑ i, v i ^ 2 ≤ 1`. -/
theorem sparseOpNorm_eq_sSup_quadForm_of_isSymm {M : Matrix ι ι ℝ} (hM : M.IsSymm) (k : ℕ) :
    sparseOpNorm M k =
      sSup { |v ⬝ᵥ (M *ᵥ v)| | (v : ι → ℝ)
        (_ : (Finset.univ.filter (fun i ↦ v i ≠ 0)).card ≤ k) (_ : ∑ i, v i ^ 2 ≤ 1) } := by
  let Q : Set ℝ :=
    { |v ⬝ᵥ (M *ᵥ v)| | (v : ι → ℝ)
      (_ : (Finset.univ.filter (fun i ↦ v i ≠ 0)).card ≤ k) (_ : ∑ i, v i ^ 2 ≤ 1) }
  have h0_mem : (0 : ℝ) ∈ Q := ⟨0, by simp, by simp, by simp⟩
  have hQ_ub : sparseOpNorm M k ∈ upperBounds Q := by
    rintro _ ⟨v, hv_supp, hv_norm, rfl⟩
    exact (abs_dotProduct_mulVec_le_sparseOpNorm M hv_supp).trans
      (le_trans (mul_le_mul_of_nonneg_left hv_norm (sparseOpNorm_nonneg M k)) (mul_one _).le)
  have hQ_bdd : BddAbove Q := ⟨sparseOpNorm M k, hQ_ub⟩
  have hsSup_nonneg : 0 ≤ sSup Q := le_csSup hQ_bdd h0_mem
  refine le_antisymm ?_ (csSup_le ⟨0, h0_mem⟩ hQ_ub)
  refine sparseOpNorm_le_of_card_le M fun S hS ↦ ?_
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · have h0 : M.submatrix (fun i : (∅ : Finset ι) ↦ i.1) (fun j : (∅ : Finset ι) ↦ j.1) = 0 :=
      Matrix.ext fun ⟨_, hi⟩ _ ↦ False.elim (Finset.notMem_empty _ hi)
    rw [h0, spectralNorm_zero]; exact hsSup_nonneg
  · have hSne' : Nonempty S := hSne.coe_sort
    let M_S := M.submatrix (fun i : S ↦ i.1) (fun j : S ↦ j.1)
    have hMS : M_S.IsHermitian := by
      rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
      ext i j; exact congrArg (fun A : Matrix ι ι ℝ ↦ A i.1 j.1) hM.eq
    rw [spectralNorm_eq_l2OpNorm, hMS.l2_opNorm_eq_norm_eigenvalues]
    refine (pi_norm_le_iff_of_nonneg hsSup_nonneg).mpr fun j ↦ ?_
    let u : EuclideanSpace ℝ S := hMS.eigenvectorBasis j
    let v : ι → ℝ := fun i ↦ if hi : i ∈ S then u.ofLp ⟨i, hi⟩ else 0
    have hv_zero : ∀ i ∉ S, v i = 0 := fun i hiS ↦ by simp [v, hiS]
    have hv_supp : (Finset.univ.filter (fun i ↦ v i ≠ 0)).card ≤ k := by
      have hsub : Finset.univ.filter (fun i ↦ v i ≠ 0) ⊆ S := fun i hi ↦
        by_contra fun hiS ↦ (Finset.mem_filter.mp hi).2 (hv_zero i hiS)
      exact (Finset.card_le_card hsub).trans hS
    have hv_norm : ∑ i : ι, v i ^ 2 ≤ 1 := by
      rw [sum_sq_eq_submatrix v hv_zero]
      have hsum : (∑ i : S, v i.1 ^ 2) = ∑ i : S, ‖u.ofLp i‖ ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ by simp [v, i.2, Real.norm_eq_abs, sq_abs]
      rw [hsum, ← EuclideanSpace.norm_sq_eq, hMS.eigenvectorBasis.norm_eq_one j, one_pow]
    have hv_quad : v ⬝ᵥ (M *ᵥ v) = hMS.eigenvalues j := by
      rw [dotProduct_mulVec_eq_submatrix M S S v v hv_zero hv_zero]
      have hu_eq : (fun i : S ↦ v i.1) = u.ofLp := funext fun i ↦ by simp [v, i.2]
      rw [hu_eq]; simpa [M_S, u] using (hMS.eigenvalues_eq j).symm
    simpa only [Real.norm_eq_abs] using
      le_csSup hQ_bdd ⟨v, hv_supp, hv_norm, congrArg abs hv_quad⟩

/-- **Restricted short-vector image bound**: for any matrix `M : Matrix ι ι ℝ` and any
`r`-sparse vector `v`, the top-`s` Euclidean norm of `M *ᵥ v` satisfies
`topKVecNorm s 2 (M *ᵥ v) ≤ sparseOpNorm M (r + s) * ‖WithLp.toLp 2 v‖`. -/
theorem topKVecNorm_mulVec_le_sparseOpNorm (M : Matrix ι ι ℝ) {r : ℕ} (s : ℕ) {v : ι → ℝ}
    (hv : (Finset.univ.filter (fun i ↦ v i ≠ 0)).card ≤ r) :
    topKVecNorm s 2 (M *ᵥ v) ≤ sparseOpNorm M (r + s) * ‖WithLp.toLp 2 v‖ := by
  refine topKVecNorm_le_of_card_le fun T hT ↦ ?_
  let R := Finset.univ.filter (fun i ↦ v i ≠ 0)
  let S := R ∪ T
  have hS_card : S.card ≤ r + s := (Finset.card_union_le R T).trans (Nat.add_le_add hv hT)
  have hv_zero : ∀ j ∉ R, v j = 0 := fun j hjR ↦ by_contra fun h ↦
    hjR (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
  let A : Matrix T R ℝ := M.submatrix (fun i : T ↦ i.1) (fun j : R ↦ j.1)
  let u : EuclideanSpace ℝ R := WithLp.toLp 2 (fun j : R ↦ v j.1)
  have hu_norm : ‖u‖ = ‖WithLp.toLp 2 v‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, PiLp.norm_sq_eq_of_L2]
    simp only [u, Real.norm_eq_abs, sq_abs]
    exact (sum_sq_eq_submatrix v hv_zero).symm
  have hAu : subvecLpNorm 2 T (M *ᵥ v) = ‖A.toEuclideanLin u‖ := by
    rw [subvecLpNorm_apply]
    refine congrArg norm (WithLp.ofLp_injective 2 ?_)
    ext i
    simp only [WithLp.ofLp_toLp, toEuclideanLin, toLpLin_apply, mulVec, dotProduct, A, u,
      submatrix_apply]
    rw [← (Finset.sum_subset (Finset.subset_univ R) fun j _ h ↦ by simp [hv_zero j h]),
      ← Finset.sum_coe_sort R]
  let incT : T → S := fun i ↦ ⟨i.1, Finset.mem_union_right R i.2⟩
  let incR : R → S := fun j ↦ ⟨j.1, Finset.mem_union_left T j.2⟩
  have hincT : Function.Injective incT := fun _ _ h ↦
    Subtype.ext (by simpa [incT] using congrArg Subtype.val h)
  have hincR : Function.Injective incR := fun _ _ h ↦
    Subtype.ext (by simpa [incR] using congrArg Subtype.val h)
  have hA_spec : spectralNorm A ≤ sparseOpNorm M (r + s) := by
    change spectralNorm ((M.submatrix (fun i : S ↦ i.1)
      (fun j : S ↦ j.1)).submatrix incT incR) ≤ _
    exact (spectralNorm_submatrix_le _ hincT hincR).trans
      (spectralNorm_submatrix_le_sparseOpNorm M hS_card)
  calc subvecLpNorm 2 T (M *ᵥ v) = ‖A.toEuclideanLin u‖ := hAu
    _ ≤ spectralNorm A * ‖u‖ := norm_toEuclideanLin_le_spectralNorm A u
    _ = spectralNorm A * ‖WithLp.toLp 2 v‖ := by rw [hu_norm]
    _ ≤ sparseOpNorm M (r + s) * ‖WithLp.toLp 2 v‖ :=
      mul_le_mul_of_nonneg_right hA_spec (norm_nonneg _)

end SparseQuadraticAndShortVector

/-! ### 4. Concrete Sharpness Witness -/

section Witness

private lemma l2_opNorm_allOnes (α : Type*) [Fintype α] [DecidableEq α] :
    ‖(Matrix.of fun _ _ : α ↦ (1 : ℝ))‖ = (Fintype.card α : ℝ) := by
  let J : Matrix α α ℝ := Matrix.of fun _ _ ↦ 1
  change ‖J‖ = (Fintype.card α : ℝ)
  rcases isEmpty_or_nonempty α with _ | _
  · rw [show J = 0 from Matrix.ext fun i _ ↦ isEmptyElim i, norm_zero, Fintype.card_eq_zero,
      Nat.cast_zero]
  · refine le_antisymm
      (l2_opNorm_le_of_rowL1_of_colL1 J (Nat.cast_nonneg _)
        (fun i ↦ by simp [J, rowL1Norm_def]) (fun j ↦ by simp [J, colL1Norm_def])) ?_
    let x : EuclideanSpace ℝ α := WithLp.toLp 2 fun _ ↦ 1
    have hx : ‖x‖ ^ 2 = (Fintype.card α : ℝ) := by rw [EuclideanSpace.norm_sq_eq]; simp [x]
    have hJx : ‖J.toEuclideanLin x‖ ^ 2 = (Fintype.card α : ℝ) ^ 3 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hcoord : ∀ i : α, ‖(J.toEuclideanLin x).ofLp i‖ ^ 2 = (Fintype.card α : ℝ) ^ 2 :=
        fun i ↦ by simp [J, x, toEuclideanLin, toLpLin_apply, mulVec, dotProduct]
      simp only [hcoord, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    have hsq : (Fintype.card α : ℝ) ^ 2 * (Fintype.card α : ℝ) ≤
        ‖J‖ ^ 2 * (Fintype.card α : ℝ) := by
      calc (Fintype.card α : ℝ) ^ 2 * (Fintype.card α : ℝ) = ‖J.toEuclideanLin x‖ ^ 2 := by
            rw [hJx]; ring
        _ ≤ (‖J‖ * ‖x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (J.l2_opNorm_mulVec x) 2
        _ = ‖J‖ ^ 2 * (Fintype.card α : ℝ) := by rw [mul_pow, hx]
    have hsq' : (Fintype.card α : ℝ) ^ 2 ≤ ‖J‖ ^ 2 :=
      le_of_mul_le_mul_right hsq (Nat.cast_pos.mpr Fintype.card_pos)
    nlinarith [norm_nonneg J, (Nat.cast_nonneg (Fintype.card α) : (0 : ℝ) ≤ Fintype.card α)]

/-- Concrete `Fin 3` sharpness witness showing `0 < sparseOpNorm M 2 = 2 < 3 = ‖M‖` for the
`3 × 3` all-ones matrix `M`. -/
theorem sparseOpNorm_finThree_witness :
    let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun _ _ ↦ 1
    0 < sparseOpNorm M 2 ∧ sparseOpNorm M 2 = 2 ∧ ‖M‖ = 3 ∧ sparseOpNorm M 2 < ‖M‖ := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun _ _ ↦ 1
  have hM : ‖M‖ = 3 := by simpa [M] using l2_opNorm_allOnes (Fin 3)
  have hle : sparseOpNorm M 2 ≤ 2 := by
    refine sparseOpNorm_le_of_card_le M fun S hS ↦ ?_
    rw [spectralNorm_eq_l2OpNorm]
    have hsub : M.submatrix (fun i : S ↦ i.1) (fun j : S ↦ j.1) =
        Matrix.of fun _ _ : S ↦ (1 : ℝ) := rfl
    rw [hsub, l2_opNorm_allOnes S, Fintype.card_coe]; exact_mod_cast hS
  have hge : 2 ≤ sparseOpNorm M 2 := by
    let S₀ : Finset (Fin 3) := {0, 1}
    have hS₀ : S₀.card ≤ 2 := by decide
    have hsub0 : M.submatrix (fun i : S₀ ↦ i.1) (fun j : S₀ ↦ j.1) =
        Matrix.of fun _ _ : S₀ ↦ (1 : ℝ) := rfl
    have hspec0 : spectralNorm (M.submatrix (fun i : S₀ ↦ i.1) (fun j : S₀ ↦ j.1)) = 2 := by
      rw [spectralNorm_eq_l2OpNorm, hsub0, l2_opNorm_allOnes S₀, Fintype.card_coe]
      rw [show S₀.card = 2 by decide]; norm_num
    exact hspec0 ▸ spectralNorm_submatrix_le_sparseOpNorm M hS₀
  have hsp : sparseOpNorm M 2 = 2 := le_antisymm hle hge
  exact ⟨by linarith, hsp, hM, by linarith⟩

end Witness

end Matrix

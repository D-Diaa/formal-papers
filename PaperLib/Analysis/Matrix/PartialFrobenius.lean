module

public import PaperLib.Analysis.Matrix.MatrixSign.EckartYoung
public import Mathlib.Analysis.Matrix.Normed

import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Gauge
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Partial Frobenius (Ky Fan `(r, 2)`) Matrix Norm

This module develops the partial Frobenius (Ky Fan `(r, 2)`) matrix norm
`Matrix.partialFrobeniusNorm r A = √(∑_{j < r} σ_j(A)^2)` for finite matrices over
`𝕜 ∈ {ℝ, ℂ}` (`[RCLike 𝕜]`).

## Main declarations

* `Matrix.partialFrobeniusNorm`: the `l²` norm of the top `r` singular values of `A`.
* `Matrix.partialFrobeniusNorm_eq_frobenius_norm_truncatedSVD`: identification with the Frobenius
  norm of `A.truncatedSVD r`.
* `Matrix.partialFrobeniusNorm_nonneg`, `Matrix.partialFrobeniusNorm_zero_left`,
  `Matrix.partialFrobeniusNorm_zero_right`, `Matrix.partialFrobeniusNorm_smul`,
  `Matrix.partialFrobeniusNorm_neg`, `Matrix.partialFrobeniusNorm_conjTranspose`,
  `Matrix.partialFrobeniusNorm_add_le`, `Matrix.partialFrobeniusNorm_eq_zero_iff`:
  seminorm axioms via symmetric gauges and
  `TauCeti.UnitarilyInvariantSeminorm.ofIsSymmetricGauge`, adjoint invariance, and definiteness.
* `Matrix.partialFrobeniusNorm_mono`, `Matrix.partialFrobeniusNorm_le_frobenius_norm`,
  `Matrix.partialFrobeniusNorm_eq_frobenius_norm_of_rank_le`,
  `Matrix.frobenius_norm_le_sqrt_two_mul_partialFrobeniusNorm`,
  `Matrix.partialFrobeniusNorm_le_sqrt_mul_l2_opNorm`: monotonicity, equality for low-rank
  matrices, Frobenius / spectral comparisons, and `‖A‖_F ≤ √2 ‖A‖_{F,r}` when `A.rank ≤ 2 * r`.
* `Matrix.singularValues_sub_truncatedSVD_le`, `Matrix.partialFrobeniusNorm_sub_truncatedSVD_le`:
  singular-value domination `σ_j(Z - Z_r) ≤ σ_j(Z - B)` and partial-Frobenius Eckart–Young
  optimality `‖Z - Z.truncatedSVD r‖_{F,r} ≤ ‖Z - B‖_{F,r}` whenever `B.rank ≤ r`.
* `Matrix.exists_partialFrobeniusNorm_lt_frobenius_norm_fin_two`,
  `Matrix.partialFrobeniusNorm_sub_truncatedSVD_sharp_fin_two`: non-vacuity and sharpness
  witnesses on `Matrix (Fin 2) (Fin 2) ℝ`.
-/

public section

namespace Matrix

/-! ### 1. Symmetric Gauge Helpers -/

section SymmetricGauge

private noncomputable def subsetL2Seminorm {p : ℕ} (S : Finset (Fin p)) :
    Seminorm ℝ (Fin p → ℝ) where
  toFun x := Real.sqrt (∑ i ∈ S, x i ^ 2)
  map_zero' := by simp
  add_le' x y := by
    let u : EuclideanSpace ℝ S := WithLp.toLp 2 fun i : S ↦ x i.1
    let v : EuclideanSpace ℝ S := WithLp.toLp 2 fun i : S ↦ y i.1
    have hnorm (z : Fin p → ℝ) :
        Real.sqrt (∑ i ∈ S, z i ^ 2) =
          ‖(WithLp.toLp 2 fun i : S ↦ z i.1 : EuclideanSpace ℝ S)‖ := by
      rw [EuclideanSpace.norm_eq]
      congr 1
      simp only [Real.norm_eq_abs, sq_abs]
      exact (Finset.sum_coe_sort S fun i ↦ z i ^ 2).symm
    have hadd :
        (WithLp.toLp 2 fun i : S ↦ (x + y) i.1 : EuclideanSpace ℝ S) = u + v := by
      ext i; rfl
    rw [hnorm x, hnorm y, hnorm (x + y), hadd]
    exact norm_add_le u v
  neg' x := by simp
  smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum,
      Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, Real.norm_eq_abs]

private lemma subsetL2Seminorm_apply {p : ℕ} (S : Finset (Fin p)) (x : Fin p → ℝ) :
    subsetL2Seminorm S x = Real.sqrt (∑ i ∈ S, x i ^ 2) := rfl

private noncomputable def partialL2Gauge (p r : ℕ) : Seminorm ℝ (Fin p → ℝ) where
  toFun x :=
    (Finset.univ.filter fun S : Finset (Fin p) ↦ S.card ≤ r).sup'
      ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
      fun S ↦ subsetL2Seminorm S x
  map_zero' := by
    refine le_antisymm (Finset.sup'_le _ _ fun S _ ↦ by simp [subsetL2Seminorm_apply]) ?_
    refine (Finset.le_sup' (fun S ↦ subsetL2Seminorm S 0)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ ∅, by simp⟩)).trans_eq' ?_
    simp [subsetL2Seminorm_apply]
  add_le' x y := Finset.sup'_le _ _ fun S hS ↦
    (map_add_le_add (subsetL2Seminorm S) x y).trans
      (add_le_add
        (Finset.le_sup' (fun T ↦ subsetL2Seminorm T x) hS)
        (Finset.le_sup' (fun T ↦ subsetL2Seminorm T y) hS))
  neg' x := by simp [map_neg_eq_map]
  smul' c x := by
    simp only [map_smul_eq_mul]
    refine le_antisymm (Finset.sup'_le _ _ fun S hS ↦ mul_le_mul_of_nonneg_left
      (Finset.le_sup' (fun T ↦ subsetL2Seminorm T x) hS) (norm_nonneg c)) ?_
    by_cases hc : c = 0
    · subst hc
      simp only [norm_zero, zero_mul]
      have h0 : (∅ : Finset (Fin p)) ∈
          Finset.univ.filter fun S : Finset (Fin p) ↦ S.card ≤ r :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
      exact Finset.le_sup' (fun _ ↦ (0 : ℝ)) h0
    · have hpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
      rw [← le_div_iff₀' hpos]
      refine Finset.sup'_le _ _ fun S hS ↦ (le_div_iff₀' hpos).mpr ?_
      exact Finset.le_sup' (fun T ↦ ‖c‖ * subsetL2Seminorm T x) hS

private lemma partialL2Gauge_apply {p r : ℕ} (x : Fin p → ℝ) :
    partialL2Gauge p r x =
      (Finset.univ.filter fun S : Finset (Fin p) ↦ S.card ≤ r).sup'
        ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
        fun S ↦ subsetL2Seminorm S x := rfl

private lemma partialL2Gauge_isSymmetricGauge (p r : ℕ) :
    (partialL2Gauge p r).IsSymmetricGauge where
  map_comp_perm π x := by
    rw [partialL2Gauge_apply, partialL2Gauge_apply]
    refine le_antisymm (Finset.sup'_le _ _ fun S hS ↦ ?_) (Finset.sup'_le _ _ fun S hS ↦ ?_)
    · have hS' : S.map π.toEmbedding ∈
          Finset.univ.filter fun T : Finset (Fin p) ↦ T.card ≤ r :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hS).2⟩
      refine le_trans ?_ (Finset.le_sup' (fun T ↦ subsetL2Seminorm T x) hS')
      simp [subsetL2Seminorm_apply]
    · have hS' : S.map π.symm.toEmbedding ∈
          Finset.univ.filter fun T : Finset (Fin p) ↦ T.card ≤ r :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hS).2⟩
      refine le_trans ?_ (Finset.le_sup' (fun T ↦ subsetL2Seminorm T (x ∘ π)) hS')
      simp only [subsetL2Seminorm_apply, Finset.sum_map, Equiv.coe_toEmbedding]
      refine le_of_eq (congrArg Real.sqrt (Finset.sum_congr rfl fun i _ ↦ ?_))
      simp
  map_update_neg x i := by
    rw [partialL2Gauge_apply, partialL2Gauge_apply]
    refine congrArg (Finset.sup' _ _) (funext fun S ↦ ?_)
    refine congrArg Real.sqrt (Finset.sum_congr rfl fun j _ ↦ ?_)
    by_cases hji : j = i
    · subst hji; simp
    · simp [Function.update_of_ne hji]

private lemma sum_subset_sq_le_filter_lt {p r : ℕ} {x : Fin p → ℝ} (hx : Antitone x)
    (hx0 : ∀ i, 0 ≤ x i) {S : Finset (Fin p)} (hS : S.card ≤ r) :
    ∑ i ∈ S, x i ^ 2 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin p ↦ (i : ℕ) < r), x i ^ 2 := by
  let R : Finset (Fin p) := Finset.univ.filter fun i : Fin p ↦ (i : ℕ) < r
  by_cases hSR : (S \ R).Nonempty
  · obtain ⟨a₀, ha₀⟩ := hSR
    have ha₀' := Finset.mem_sdiff.mp ha₀
    have hrp : r < p := by
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at ha₀'
      exact lt_of_le_of_lt ha₀'.2 a₀.isLt
    have hRcard : R.card = r := by
      dsimp only [R]
      rw [Fin.card_filter_val_lt (n := p) (m := r), min_eq_right hrp.le]
    have hDiff : (S \ R).card ≤ (R \ S).card := by
      have h1 : S.card = (S ∩ R).card + (S \ R).card :=
        (Finset.card_inter_add_card_sdiff S R).symm
      have h2 : R.card = (S ∩ R).card + (R \ S).card := by
        rw [Finset.inter_comm]
        exact (Finset.card_inter_add_card_sdiff R S).symm
      omega
    let pivot : Fin p := ⟨r, hrp⟩
    have ha_le (a : Fin p) (ha : a ∈ S \ R) : x a ^ 2 ≤ x pivot ^ 2 := by
      have ha' := Finset.mem_sdiff.mp ha
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at ha'
      exact pow_le_pow_left₀ (hx0 a) (hx (Fin.le_iff_val_le_val.mpr ha'.2)) 2
    have hb_ge (b : Fin p) (hb : b ∈ R \ S) : x pivot ^ 2 ≤ x b ^ 2 := by
      have hb' := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hb).1).2
      exact pow_le_pow_left₀ (hx0 pivot) (hx (Fin.le_iff_val_le_val.mpr hb'.le)) 2
    have hsdiff : ∑ a ∈ S \ R, x a ^ 2 ≤ ∑ b ∈ R \ S, x b ^ 2 := by
      calc ∑ a ∈ S \ R, x a ^ 2
          ≤ (S \ R).card • x pivot ^ 2 := Finset.sum_le_card_nsmul _ _ _ ha_le
        _ ≤ (R \ S).card • x pivot ^ 2 := nsmul_le_nsmul_left (sq_nonneg _) hDiff
        _ ≤ ∑ b ∈ R \ S, x b ^ 2 := Finset.card_nsmul_le_sum _ _ _ hb_ge
    have hSsplit : ∑ i ∈ S, x i ^ 2 = ∑ i ∈ S \ R, x i ^ 2 + ∑ i ∈ S ∩ R, x i ^ 2 := by
      rw [← Finset.sum_sdiff (Finset.inter_subset_left (s₁ := S) (s₂ := R)),
        Finset.sdiff_inter_self_left]
    have hRsplit : ∑ i ∈ R, x i ^ 2 = ∑ i ∈ R \ S, x i ^ 2 + ∑ i ∈ S ∩ R, x i ^ 2 := by
      rw [Finset.inter_comm S R,
        ← Finset.sum_sdiff (Finset.inter_subset_left (s₁ := R) (s₂ := S)),
        Finset.sdiff_inter_self_left]
    rw [hSsplit, hRsplit]
    gcongr
  · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hSR
    exact Finset.sum_le_sum_of_subset_of_nonneg hSR fun _ _ _ ↦ sq_nonneg _

private lemma partialL2Gauge_eq_of_antitone {p r : ℕ} {x : Fin p → ℝ} (hx : Antitone x)
    (hx0 : ∀ i, 0 ≤ x i) :
    partialL2Gauge p r x =
      Real.sqrt (∑ i ∈ Finset.univ.filter (fun i : Fin p ↦ (i : ℕ) < r), x i ^ 2) := by
  let R : Finset (Fin p) := Finset.univ.filter fun i : Fin p ↦ (i : ℕ) < r
  have hRcard : R.card ≤ r := by
    dsimp only [R]
    rw [Fin.card_filter_val_lt (n := p) (m := r)]
    exact min_le_right _ _
  have hRmem : R ∈ Finset.univ.filter fun S : Finset (Fin p) ↦ S.card ≤ r :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hRcard⟩
  rw [partialL2Gauge_apply]
  refine le_antisymm (Finset.sup'_le _ _ fun S hS ↦ ?_)
    (Finset.le_sup' (fun S ↦ subsetL2Seminorm S x) hRmem)
  exact Real.sqrt_le_sqrt (sum_subset_sq_le_filter_lt hx hx0 (Finset.mem_filter.mp hS).2)

end SymmetricGauge

/-! ### 2. Partial Frobenius Norm and Seminorm Properties -/

section PartialFrobenius

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]

/-- The **partial Frobenius norm** (Ky Fan `(r, 2)` norm) of order `r` of a finite matrix
`A : Matrix m n 𝕜`: `‖A‖_{F,r} = √(∑_{j < r} σ_j(A)^2)`. -/
noncomputable def partialFrobeniusNorm [DecidableEq n] (r : ℕ) (A : Matrix m n 𝕜) : ℝ :=
  Real.sqrt
    (∑ j ∈ Finset.univ.filter
        (fun j : Fin (min (Fintype.card n) (Fintype.card m)) ↦ (j : ℕ) < r),
      (A.toEuclideanLin.singularValues j) ^ 2)

/-- Definitional expansion of `Matrix.partialFrobeniusNorm`. -/
theorem partialFrobeniusNorm_def [DecidableEq n] (r : ℕ) (A : Matrix m n 𝕜) :
    partialFrobeniusNorm r A =
      Real.sqrt
        (∑ j ∈ Finset.univ.filter
            (fun j : Fin (min (Fintype.card n) (Fintype.card m)) ↦ (j : ℕ) < r),
          (A.toEuclideanLin.singularValues j) ^ 2) := by rfl

open scoped Matrix.Norms.Frobenius in
/-- The partial Frobenius norm `‖A‖_{F,r}` equals the Frobenius norm `‖A.truncatedSVD r‖_F` of the
rank-`r` truncated SVD of `A`. -/
theorem partialFrobeniusNorm_eq_frobenius_norm_truncatedSVD [DecidableEq n]
    (r : ℕ) (A : Matrix m n 𝕜) :
    partialFrobeniusNorm r A = ‖A.truncatedSVD r‖ := by
  rw [partialFrobeniusNorm_def, ← PaperLib.Matrix.frobenius_norm_truncatedSVD_sq A r,
    Real.sqrt_sq (norm_nonneg _)]

/-- `Matrix.partialFrobeniusNorm` is always nonnegative. -/
theorem partialFrobeniusNorm_nonneg [DecidableEq n] (r : ℕ) (A : Matrix m n 𝕜) :
    0 ≤ partialFrobeniusNorm r A := Real.sqrt_nonneg _

/-- The order-`0` partial Frobenius norm of any matrix vanishes. -/
@[simp] theorem partialFrobeniusNorm_zero_left [DecidableEq n] (A : Matrix m n 𝕜) :
    partialFrobeniusNorm 0 A = 0 := by
  simp [partialFrobeniusNorm_def]

/-- The partial Frobenius norm of the zero matrix vanishes. -/
@[simp] theorem partialFrobeniusNorm_zero_right [DecidableEq n] (r : ℕ) :
    partialFrobeniusNorm r (0 : Matrix m n 𝕜) = 0 := by
  simp [partialFrobeniusNorm_def]

/-- Scalar homogeneity of `Matrix.partialFrobeniusNorm`. -/
@[simp] theorem partialFrobeniusNorm_smul [DecidableEq n] (r : ℕ) (c : 𝕜) (A : Matrix m n 𝕜) :
    partialFrobeniusNorm r (c • A) = ‖c‖ * partialFrobeniusNorm r A := by
  simp only [partialFrobeniusNorm_def, map_smul, LinearMap.singularValues_smul, Finsupp.smul_apply,
    smul_eq_mul, mul_pow, ← Finset.mul_sum, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (norm_nonneg _)]

/-- Negation invariance of `Matrix.partialFrobeniusNorm`. -/
@[simp] theorem partialFrobeniusNorm_neg [DecidableEq n] (r : ℕ) (A : Matrix m n 𝕜) :
    partialFrobeniusNorm r (-A) = partialFrobeniusNorm r A := by
  rw [← neg_one_smul 𝕜 A, partialFrobeniusNorm_smul, norm_neg, norm_one, one_mul]

/-- Conjugate-transpose invariance of `Matrix.partialFrobeniusNorm`. -/
@[simp] theorem partialFrobeniusNorm_conjTranspose [DecidableEq m] [DecidableEq n]
    (r : ℕ) (A : Matrix m n 𝕜) :
    partialFrobeniusNorm r Aᴴ = partialFrobeniusNorm r A := by
  rw [partialFrobeniusNorm_def, partialFrobeniusNorm_def]
  congr 1
  simp only [Finset.sum_filter]
  refine Fintype.sum_equiv (finCongr (min_comm (Fintype.card m) (Fintype.card n))) _ _
    fun i ↦ ?_
  by_cases hi : (i : ℕ) < r
  · simp [hi, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.singularValues_adjoint]
  · simp [hi]

private lemma partialFrobeniusNorm_eq_ofIsSymmetricGauge [DecidableEq n]
    (r : ℕ) (A : Matrix m n 𝕜) :
    partialFrobeniusNorm r A =
      TauCeti.UnitarilyInvariantSeminorm.ofIsSymmetricGauge
        (partialL2Gauge (min (Fintype.card n) (Fintype.card m)) r)
        (partialL2Gauge_isSymmetricGauge _ _) A.toEuclideanLin := by
  rw [TauCeti.UnitarilyInvariantSeminorm.ofIsSymmetricGauge_apply, partialL2Gauge_eq_of_antitone
    (fun i j hij ↦ A.toEuclideanLin.singularValues_antitone hij)
    (fun i ↦ A.toEuclideanLin.singularValues_nonneg i), partialFrobeniusNorm_def]

/-- **Triangle inequality** for the partial Frobenius norm `Matrix.partialFrobeniusNorm`. -/
theorem partialFrobeniusNorm_add_le [DecidableEq n] (r : ℕ) (A B : Matrix m n 𝕜) :
    partialFrobeniusNorm r (A + B) ≤ partialFrobeniusNorm r A + partialFrobeniusNorm r B := by
  rw [partialFrobeniusNorm_eq_ofIsSymmetricGauge, partialFrobeniusNorm_eq_ofIsSymmetricGauge,
    partialFrobeniusNorm_eq_ofIsSymmetricGauge, map_add]
  exact map_add_le_add _ _ _

/-- For `1 ≤ r`, `Matrix.partialFrobeniusNorm r A = 0` if and only if `A = 0`. -/
theorem partialFrobeniusNorm_eq_zero_iff [DecidableEq n] {r : ℕ} (hr : 1 ≤ r)
    {A : Matrix m n 𝕜} : partialFrobeniusNorm r A = 0 ↔ A = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
  rw [partialFrobeniusNorm_def, Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at h
  by_contra hAne
  have hpos_rank : 0 < A.rank := Nat.pos_of_ne_zero fun hr0 ↦ hAne <| by
    have hbot : LinearMap.range A.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hr0
    have hmv : A.mulVecLin = 0 := LinearMap.range_eq_bot.mp hbot
    ext i j
    have hcol := congrFun (LinearMap.congr_fun hmv (Pi.single j 1)) i
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single] using hcol
  have hm_pos : 0 < Fintype.card m := lt_of_lt_of_le hpos_rank A.rank_le_card_height
  have hn_pos : 0 < Fintype.card n := lt_of_lt_of_le hpos_rank A.rank_le_card_width
  let idx0 : Fin (min (Fintype.card n) (Fintype.card m)) := ⟨0, lt_min hn_pos hm_pos⟩
  have hmem : idx0 ∈ Finset.univ.filter
      (fun j : Fin (min (Fintype.card n) (Fintype.card m)) ↦ (j : ℕ) < r) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩
  have h0 := h idx0 hmem
  have hsv0 : 0 < A.toEuclideanLin.singularValues 0 := by
    rw [LinearMap.singularValues_pos_iff_lt_finrank_range,
      ← Matrix.rank_eq_finrank_range_toEuclideanLin]
    exact hpos_rank
  exact hsv0.ne' (sq_eq_zero_iff.mp h0)

end PartialFrobenius

/-! ### 3. Norm Comparisons and Partial-Frobenius Eckart–Young Optimality -/

section BoundsAndEckartYoung

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]

/-- Monotonicity of `Matrix.partialFrobeniusNorm` in the order `r`. -/
theorem partialFrobeniusNorm_mono [DecidableEq n] {r₁ r₂ : ℕ} (h : r₁ ≤ r₂)
    (A : Matrix m n 𝕜) :
    partialFrobeniusNorm r₁ A ≤ partialFrobeniusNorm r₂ A := by
  rw [partialFrobeniusNorm_def, partialFrobeniusNorm_def]
  exact Real.sqrt_le_sqrt <| Finset.sum_le_sum_of_subset_of_nonneg
    (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      lt_of_lt_of_le (Finset.mem_filter.mp hi).2 h⟩)
    (fun _ _ _ ↦ sq_nonneg _)

open scoped Matrix.Norms.Frobenius in
/-- The partial Frobenius norm never exceeds the full Frobenius norm: `‖A‖_{F,r} ≤ ‖A‖_F`. -/
theorem partialFrobeniusNorm_le_frobenius_norm [DecidableEq n] (r : ℕ) (A : Matrix m n 𝕜) :
    partialFrobeniusNorm r A ≤ ‖A‖ := by
  rw [partialFrobeniusNorm_eq_frobenius_norm_truncatedSVD]
  have hsum : ‖A.truncatedSVD r‖ ^ 2 + ‖A - A.truncatedSVD r‖ ^ 2 = ‖A‖ ^ 2 := by
    have h0 := A.frobenius_norm_sub_truncatedSVD_sq 0
    simp only [Matrix.truncatedSVD_zero, sub_zero, Nat.zero_le, Finset.filter_true] at h0
    rw [PaperLib.Matrix.frobenius_norm_truncatedSVD_sq A r,
      A.frobenius_norm_sub_truncatedSVD_sq r, h0]
    simp_rw [← not_lt]
    exact Finset.sum_filter_add_sum_filter_not _ _ _
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (by nlinarith [sq_nonneg ‖A - A.truncatedSVD r‖])

open scoped Matrix.Norms.Frobenius in
/-- For matrices of rank at most `r`, `‖A‖_{F,r} = ‖A‖_F`. -/
theorem partialFrobeniusNorm_eq_frobenius_norm_of_rank_le [DecidableEq n] {r : ℕ}
    {A : Matrix m n 𝕜} (hA : A.rank ≤ r) :
    partialFrobeniusNorm r A = ‖A‖ := by
  rw [partialFrobeniusNorm_eq_frobenius_norm_truncatedSVD,
    PaperLib.Matrix.truncatedSVD_eq_self_of_rank_le hA]

open scoped Matrix.Norms.Frobenius in
/-- **Rank-`2r` Frobenius equivalence**: if `A.rank ≤ 2 * r`, then
`‖A‖_F ≤ √2 * ‖A‖_{F,r}`. -/
theorem frobenius_norm_le_sqrt_two_mul_partialFrobeniusNorm [DecidableEq n] {r : ℕ}
    {A : Matrix m n 𝕜} (hA : A.rank ≤ 2 * r) :
    ‖A‖ ≤ Real.sqrt 2 * partialFrobeniusNorm r A := by
  refine (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (partialFrobeniusNorm_nonneg r A))).mp ?_
  rw [mul_pow, Real.sq_sqrt zero_le_two, partialFrobeniusNorm_eq_frobenius_norm_truncatedSVD]
  have hsplit : ‖A‖ ^ 2 = ‖A.truncatedSVD r‖ ^ 2 + ‖A - A.truncatedSVD r‖ ^ 2 := by
    have h0 := A.frobenius_norm_sub_truncatedSVD_sq 0
    simp only [Matrix.truncatedSVD_zero, sub_zero, Nat.zero_le, Finset.filter_true] at h0
    rw [PaperLib.Matrix.frobenius_norm_truncatedSVD_sq A r,
      A.frobenius_norm_sub_truncatedSVD_sq r, h0]
    simp_rw [← not_lt]
    exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  rw [hsplit]
  conv_rhs => rw [two_mul]
  refine (add_le_add_iff_left (‖A.truncatedSVD r‖ ^ 2)).mpr ?_
  rw [A.frobenius_norm_sub_truncatedSVD_sq r, PaperLib.Matrix.frobenius_norm_truncatedSVD_sq A r]
  let p := min (Fintype.card n) (Fintype.card m)
  let S₂ : Finset (Fin p) := Finset.univ.filter fun j ↦ r ≤ (j : ℕ) ∧ (j : ℕ) < 2 * r
  have hS₂_eq : ∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ r ≤ (j : ℕ)),
      A.toEuclideanLin.singularValues j ^ 2 = ∑ j ∈ S₂, A.toEuclideanLin.singularValues j ^ 2 := by
    refine (Finset.sum_subset (fun j hj ↦ ?_) fun j hj hj2 ↦ ?_).symm
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.1⟩
    · have hj_ge : 2 * r ≤ (j : ℕ) := by
        have h1 := (Finset.mem_filter.mp hj).2
        simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt] at hj2
        exact hj2 h1
      have h0 : A.toEuclideanLin.singularValues j = 0 := by
        rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range,
          ← Matrix.rank_eq_finrank_range_toEuclideanLin]
        exact hA.trans hj_ge
      simp [h0]
  rw [hS₂_eq]
  refine Finset.sum_le_sum_of_injOn (fun j ↦ ⟨j.1 - r, by omega⟩)
    (fun j₁ hj₁ j₂ hj₂ h ↦ by
      have h1 := (Finset.mem_filter.mp hj₁).2
      have h2 := (Finset.mem_filter.mp hj₂).2
      ext; simp only [Fin.ext_iff] at h; omega)
    (Finset.image_subset_iff.mpr fun j hj ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have hj' := (Finset.mem_filter.mp hj).2
        change j.1 - r < r
        omega⟩)
    (fun j hj ↦ ?_)
    (fun j _ _ ↦ sq_nonneg _)
  have hj' := (Finset.mem_filter.mp hj).2
  refine pow_le_pow_left₀ (A.toEuclideanLin.singularValues_nonneg _) ?_ 2
  exact A.toEuclideanLin.singularValues_antitone (by change j.1 - r ≤ j.1; omega)

open scoped Matrix.Norms.L2Operator in
/-- Partial Frobenius norm bounded by `√r` times the Euclidean spectral norm:
`‖A‖_{F,r} ≤ √r * ‖A‖_2`. -/
theorem partialFrobeniusNorm_le_sqrt_mul_l2_opNorm [DecidableEq n] (r : ℕ)
    (A : Matrix m n 𝕜) :
    partialFrobeniusNorm r A ≤ Real.sqrt r * ‖A‖ := by
  rw [partialFrobeniusNorm_def]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg r)]
  calc ∑ j ∈ Finset.univ.filter
          (fun j : Fin (min (Fintype.card n) (Fintype.card m)) ↦ (j : ℕ) < r),
        (A.toEuclideanLin.singularValues j) ^ 2
      ≤ ∑ _j ∈ Finset.univ.filter
          (fun j : Fin (min (Fintype.card n) (Fintype.card m)) ↦ (j : ℕ) < r),
          ‖A‖ ^ 2 := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hle : A.toEuclideanLin.singularValues j ≤ ‖A‖ := by
          rw [Matrix.l2_opNorm_def, LinearEquiv.trans_apply,
            LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero]
          exact A.toEuclideanLin.singularValues_antitone (Nat.zero_le _)
        exact pow_le_pow_left₀ (A.toEuclideanLin.singularValues_nonneg _) hle 2
    _ = ((Finset.univ.filter
          (fun j : Fin (min (Fintype.card n) (Fintype.card m)) ↦ (j : ℕ) < r)).card : ℝ) *
          ‖A‖ ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (r : ℝ) * ‖A‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        exact_mod_cast
          (Fin.card_filter_val_lt (n := min (Fintype.card n) (Fintype.card m)) (m := r)).le.trans
            (min_le_right _ _)

/-- **Singular-value domination for truncated-SVD residual**: for any `Z` and any `B` with
`B.rank ≤ r`, every singular value of `Z - Z.truncatedSVD r` is bounded above by the corresponding
singular value of `Z - B`: `σ_j(Z - Z_r) ≤ σ_j(Z - B)`. -/
theorem singularValues_sub_truncatedSVD_le [DecidableEq n] (Z B : Matrix m n 𝕜) {r : ℕ}
    (hB : B.rank ≤ r) (j : ℕ) :
    (Z - Z.truncatedSVD r).toEuclideanLin.singularValues j ≤
      (Z - B).toEuclideanLin.singularValues j := by
  let v := Z.toEuclideanLin.rightSingularBasis
  let d := Module.finrank 𝕜 (EuclideanSpace 𝕜 n)
  let Rj := Z.truncatedSVD (r + j) - Z.truncatedSVD r
  let S : Finset (Fin d) := Finset.univ.filter fun i : Fin d ↦ r ≤ (i : ℕ) ∧ (i : ℕ) < r + j
  have hRj_range : LinearMap.range Rj.toEuclideanLin ≤
      Submodule.span 𝕜 ((fun i : Fin d ↦ Rj.toEuclideanLin (v i)) '' (S : Set (Fin d))) := by
    rintro _ ⟨x, rfl⟩
    rw [← v.sum_repr' x, map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ ?_
    by_cases hi : i ∈ S
    · exact Submodule.subset_span ⟨i, hi, rfl⟩
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt] at hi
      have h0 : Rj.toEuclideanLin (v i) = 0 := by
        dsimp only [Rj]
        rw [map_sub, LinearMap.sub_apply,
          PaperLib.Matrix.toEuclideanLin_truncatedSVD_rightSingularBasis,
          PaperLib.Matrix.toEuclideanLin_truncatedSVD_rightSingularBasis]
        by_cases h1 : (i : ℕ) < r
        · have h2 : (i : ℕ) < r + j := lt_of_lt_of_le h1 (Nat.le_add_right r j)
          simp [h1, h2]
        · have h2 : ¬ (i : ℕ) < r + j := not_lt.mpr (hi (not_lt.mp h1))
          simp [h1, h2]
      rw [h0]
      exact Submodule.zero_mem _
  have hScard : S.card ≤ j := by
    calc S.card ≤ (Finset.range j).card := by
          refine Finset.card_le_card_of_injOn (fun i ↦ (i : ℕ) - r)
            (fun i hi ↦ Finset.mem_range.mpr ?_)
            (fun i₁ hi₁ i₂ hi₂ h ↦ ?_)
          · have hi' := (Finset.mem_filter.mp hi).2
            dsimp only
            omega
          · have h1 := (Finset.mem_filter.mp hi₁).2
            have h2 := (Finset.mem_filter.mp hi₂).2
            dsimp only at h
            ext; omega
      _ = j := Finset.card_range j
  have hRj_rank : Rj.rank ≤ j := by
    rw [Matrix.rank_eq_finrank_range_toEuclideanLin]
    refine (Submodule.finrank_mono hRj_range).trans ((finrank_span_le_card _).trans ?_)
    simp only [Set.toFinset_image, Finset.toFinset_coe]
    exact Finset.card_image_le.trans hScard
  have hStep1 : (Z - Z.truncatedSVD r).toEuclideanLin.singularValues j ≤
      Z.toEuclideanLin.singularValues (r + j) := by
    open scoped Matrix.Norms.L2Operator in
    calc (Z - Z.truncatedSVD r).toEuclideanLin.singularValues j
        ≤ ‖(Z - Z.truncatedSVD r) - Rj‖ :=
          PaperLib.Matrix.singularValues_le_l2_opNorm_sub_of_rank_le
            (Z - Z.truncatedSVD r) hRj_rank
      _ = ‖Z - Z.truncatedSVD (r + j)‖ := by
          congr 1; simp only [Rj]; abel
      _ = Z.toEuclideanLin.singularValues (r + j) := Matrix.l2_opNorm_sub_truncatedSVD Z (r + j)
  have hStep2 : Z.toEuclideanLin.singularValues (r + j) ≤
      (Z - B).toEuclideanLin.singularValues j := by
    have hrank : (B + (Z - B).truncatedSVD j).rank ≤ r + j :=
      (Matrix.rank_add_le B ((Z - B).truncatedSVD j)).trans
        (Nat.add_le_add hB ((Z - B).rank_truncatedSVD_le j))
    open scoped Matrix.Norms.L2Operator in
    calc Z.toEuclideanLin.singularValues (r + j)
        ≤ ‖Z - (B + (Z - B).truncatedSVD j)‖ :=
          PaperLib.Matrix.singularValues_le_l2_opNorm_sub_of_rank_le Z hrank
      _ = ‖(Z - B) - (Z - B).truncatedSVD j‖ := by congr 1; abel
      _ = (Z - B).toEuclideanLin.singularValues j :=
          Matrix.l2_opNorm_sub_truncatedSVD (Z - B) j
  exact hStep1.trans hStep2

/-- **Partial-Frobenius Eckart–Young optimality**: for any `Z` and any `B` with `B.rank ≤ r`,
`‖Z - Z.truncatedSVD r‖_{F,r} ≤ ‖Z - B‖_{F,r}`. -/
theorem partialFrobeniusNorm_sub_truncatedSVD_le [DecidableEq n] (Z B : Matrix m n 𝕜) {r : ℕ}
    (hB : B.rank ≤ r) :
    partialFrobeniusNorm r (Z - Z.truncatedSVD r) ≤ partialFrobeniusNorm r (Z - B) := by
  rw [partialFrobeniusNorm_def, partialFrobeniusNorm_def]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ ↦ ?_)
  exact pow_le_pow_left₀ (LinearMap.singularValues_nonneg _ _)
    (singularValues_sub_truncatedSVD_le Z B hB j) 2

end BoundsAndEckartYoung

/-! ### 4. Non-Vacuity and Sharpness Witnesses (`Fin 2`) -/

section Witnesses

private lemma partialFrobeniusNorm_one_fin_two_eq (A : Matrix (Fin 2) (Fin 2) ℝ) :
    partialFrobeniusNorm 1 A = A.toEuclideanLin.singularValues 0 := by
  rw [partialFrobeniusNorm_def]
  have hsum :
      ∑ j ∈ Finset.univ.filter
          (fun j : Fin (min (Fintype.card (Fin 2)) (Fintype.card (Fin 2))) ↦ (j : ℕ) < 1),
        (A.toEuclideanLin.singularValues j) ^ 2 =
        (A.toEuclideanLin.singularValues 0) ^ 2 := by
    rw [Finset.sum_filter]
    have hcard : min (Fintype.card (Fin 2)) (Fintype.card (Fin 2)) = 2 := by simp
    rw [Fintype.sum_equiv (finCongr hcard) _
      (fun j : Fin 2 ↦ if (j : ℕ) < 1 then (A.toEuclideanLin.singularValues j) ^ 2 else 0)
      (fun j ↦ by simp)]
    rw [Fin.sum_univ_two]
    simp
  rw [hsum, Real.sqrt_sq (LinearMap.singularValues_nonneg _ _)]

open scoped Matrix.Norms.Frobenius in
/-- Non-vacuity witness: on `1 : Matrix (Fin 2) (Fin 2) ℝ`, `‖1‖_{F,1} = 1 < √2 = ‖1‖_F` and
the rank-2 bound `‖1‖_F ≤ √2 * ‖1‖_{F,1}` is attained with equality. -/
theorem exists_partialFrobeniusNorm_lt_frobenius_norm_fin_two :
    partialFrobeniusNorm 1 (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 ∧
      ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = Real.sqrt 2 ∧
      partialFrobeniusNorm 1 (1 : Matrix (Fin 2) (Fin 2) ℝ) <
        ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ := by
  have h1 : partialFrobeniusNorm 1 (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
    rw [partialFrobeniusNorm_one_fin_two_eq, PaperLib.Matrix.singularValues_one_fin_two.1]
  have hfrob : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = Real.sqrt 2 := by
    have hsq : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ^ 2 = 2 := by
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
      simp [Fin.sum_univ_two]
      norm_num
    exact ((Real.sqrt_eq_iff_eq_sq (by positivity) (norm_nonneg _)).mpr hsq.symm).symm
  have hlt : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  exact ⟨h1, hfrob, by rw [h1, hfrob]; exact hlt⟩

/-- Partial-Frobenius Eckart–Young witness on `Fin 2`: for `Z = diagonal ![3, 2]`,
`‖Z - Z.truncatedSVD 1‖_{F,1} = 2 < 3 = ‖Z - diagonal ![0, 2]‖_{F,1}`. -/
theorem partialFrobeniusNorm_sub_truncatedSVD_sharp_fin_two :
    let Z : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3, 2]
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, 2]
    B.rank ≤ 1 ∧
      partialFrobeniusNorm 1 (Z - Z.truncatedSVD 1) ≤ partialFrobeniusNorm 1 (Z - B) ∧
      partialFrobeniusNorm 1 (Z - Z.truncatedSVD 1) < partialFrobeniusNorm 1 (Z - B) := by
  intro Z B
  have hB : B.rank ≤ 1 := by
    have hrange : LinearMap.range B.mulVecLin ≤ Submodule.span ℝ {Pi.single 1 (1 : ℝ)} := by
      rintro _ ⟨x, rfl⟩
      refine Submodule.mem_span_singleton.mpr ⟨2 * x 1, ?_⟩
      ext i; fin_cases i <;> simp [B, Matrix.mulVec_diagonal]
    calc B.rank = Module.finrank ℝ (LinearMap.range B.mulVecLin) := rfl
      _ ≤ Module.finrank ℝ (Submodule.span ℝ ({Pi.single 1 (1 : ℝ)} : Set (Fin 2 → ℝ))) :=
          Submodule.finrank_mono hrange
      _ ≤ 1 := finrank_span_le_card _ |>.trans (by simp)
  have hle := partialFrobeniusNorm_sub_truncatedSVD_le Z B hB
  have hsvZ : (Z - Z.truncatedSVD 1).toEuclideanLin.singularValues 0 = 2 := by
    open scoped Matrix.Norms.L2Operator in
    have h1 : ‖Z - Z.truncatedSVD 1‖ = Z.toEuclideanLin.singularValues 1 :=
      Matrix.l2_opNorm_sub_truncatedSVD Z 1
    open scoped Matrix.Norms.L2Operator in
    rw [Matrix.l2_opNorm_def, LinearEquiv.trans_apply,
      LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero] at h1
    rw [h1]
    let e := EuclideanSpace.basisFun (Fin 2) ℝ
    have hanti : Antitone fun k : Fin 2 ↦ ‖(![3, 2] : Fin 2 → ℝ) k‖ := fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> simp_all; norm_num
    have hdiag := Matrix.singularValues_toLin_diagonal e (![3, 2] : Fin 2 → ℝ)
      (Equiv.refl _) hanti 1
    simpa [e, ← Matrix.toEuclideanLin_eq_toLin_orthonormal,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)] using hdiag
  have hLHS : partialFrobeniusNorm 1 (Z - Z.truncatedSVD 1) = 2 := by
    rw [partialFrobeniusNorm_one_fin_two_eq, hsvZ]
  have hdiff : Z - B = Matrix.diagonal ![3, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Z, B]
  have hRHS : partialFrobeniusNorm 1 (Z - B) = 3 := by
    rw [partialFrobeniusNorm_one_fin_two_eq, hdiff]
    let e := EuclideanSpace.basisFun (Fin 2) ℝ
    have hanti : Antitone fun k : Fin 2 ↦ ‖(![3, 0] : Fin 2 → ℝ) k‖ := fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> simp_all
    have hdiag := Matrix.singularValues_toLin_diagonal e (![3, 0] : Fin 2 → ℝ)
      (Equiv.refl _) hanti 0
    simpa [e, ← Matrix.toEuclideanLin_eq_toLin_orthonormal,
      abs_of_pos (by norm_num : (0 : ℝ) < 3)] using hdiag
  exact ⟨hB, hle, by rw [hLHS, hRHS]; norm_num⟩

end Witnesses

end Matrix

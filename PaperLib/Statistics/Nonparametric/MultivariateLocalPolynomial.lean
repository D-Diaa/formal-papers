module

public import PaperLib.Analysis.Matrix.SpectralPartition.Basic
public import PaperLib.Analysis.Matrix.SpectralPseudoinverse
public import PaperLib.Statistics.Nonparametric.LocalPolynomial.DesignMatrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multivariate Local Polynomial Features and Weighted Pseudoinverse Regression

This module extends the multi-index polynomial basis from
`PaperLib.Statistics.Nonparametric.LocalPolynomial.DesignMatrix` with stars-and-bars
cardinality, topological and Borel measurability properties, localization cutoffs and kernels,
and weighted Moore–Penrose pseudoinverse local polynomial regression in Euclidean coordinates
`Fin q → ℝ`:

1. **Multi-index cardinality and polynomial feature regularity**: stars-and-bars cardinality
   `Statistics.card_multiIndexSet` (`Nat.choose (q + p) p`), degree-`0` uniqueness, the zero
   multi-index coordinate `Statistics.zeroMultiIndex` and its indicator basis vector
   `Statistics.zeroMultiIndexBasis`, intercept evaluation `Statistics.polyBasisVec_zeroMultiIndex`,
   and continuity and Borel measurability of `Statistics.polyBasisVec`.
2. **Localization cutoffs and kernels**: the $2$-Lipschitz plateau cutoff
   `Statistics.piecewiseLinearCutoff` and the $\ell_1$-tent kernel `Statistics.l1TentKernel`
   defined directly via the `PiLp` $\ell_1$ norm `‖WithLp.toLp 1 v‖`, together with their
   boundedness, support, continuity, and measurability.
3. **Weighted local least-squares regression**: the weighted feature Gram matrix
   `Statistics.weightedFeatureGram`, the weighted response moment vector
   `Statistics.weightedFeatureMoment`, the Moore–Penrose pseudoinverse coefficient vector
   `Statistics.localPolyCoeff`, and the fitted intercept `Statistics.localPolyIntercept`,
   including symmetry, positive semidefiniteness, invariance under nonzero weight rescaling,
   reduction to standard matrix inversion on nonsingular Gram matrices, and reduction of
   degree-`0` regression to the Nadaraya–Watson weighted average.

All results are proved under standard Lean axioms.
-/

open scoped BigOperators Matrix

namespace Statistics

public section

/-! ### Multi-index cardinality and polynomial feature regularity -/

private theorem sum_range_add_choose (q p : ℕ) :
    ∑ m ∈ Finset.range (p + 1), Nat.choose (q + m) m = Nat.choose (q + 1 + p) p := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : q + 1 + (p + 1) = (q + 1 + p) + 1 := by omega
    have h2 : q + (p + 1) = q + 1 + p := by omega
    rw [h1, h2, Nat.choose_succ_succ]

/-- Stars-and-bars cardinality formula: the number of `q`-dimensional multi-indices of total
order at most `p` equals `Nat.choose (q + p) p`. -/
theorem card_multiIndexSet (q p : ℕ) :
    (multiIndexSet q p).card = Nat.choose (q + p) p := by
  induction q generalizing p with
  | zero =>
    have hsub : multiIndexSet 0 p = {Fin.elim0} := by
      ext ν
      simp only [mem_multiIndexSet_iff, multiIndexDeg_def, Finset.mem_singleton]
      constructor
      · intro _
        funext i
        exact Fin.elim0 i
      · intro _
        simp
    rw [hsub, Finset.card_singleton, zero_add, Nat.choose_self]
  | succ q ih =>
    let S : Finset (Σ k : ℕ, Fin q → ℕ) :=
      (Finset.range (p + 1)).sigma fun k ↦ multiIndexSet q (p - k)
    have hcard : (multiIndexSet (q + 1) p).card = S.card := by
      symm
      refine Finset.card_bij (fun x _ ↦ Fin.cons x.1 x.2) ?_ ?_ ?_
      · intro ⟨k, μ⟩ hx
        simp only [S, Finset.mem_sigma, Finset.mem_range, mem_multiIndexSet_iff] at hx
        rw [mem_multiIndexSet_iff, multiIndexDeg_def, Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        have hμ : ∑ i : Fin q, μ i ≤ p - k := by
          simpa only [multiIndexDeg_def] using hx.2
        omega
      · intro ⟨k₁, μ₁⟩ _ ⟨k₂, μ₂⟩ _ h
        have hk : k₁ = k₂ := by
          have := congr_fun h 0
          simpa using this
        subst hk
        have hμ : μ₁ = μ₂ := by
          funext i
          have := congr_fun h i.succ
          simpa using this
        subst hμ
        rfl
      · intro ν hν
        rw [mem_multiIndexSet_iff, multiIndexDeg_def, Fin.sum_univ_succ] at hν
        refine ⟨⟨ν 0, fun i ↦ ν i.succ⟩, ?_, ?_⟩
        · simp only [S, Finset.mem_sigma, Finset.mem_range, mem_multiIndexSet_iff,
            multiIndexDeg_def]
          omega
        · funext i
          refine Fin.cases ?_ ?_ i
          · simp
          · intro j
            simp
    rw [hcard, Finset.card_sigma]
    have hsum :
        ∑ k ∈ Finset.range (p + 1), (multiIndexSet q (p - k)).card =
          ∑ k ∈ Finset.range (p + 1), Nat.choose (q + (p - k)) (p - k) := by
      refine Finset.sum_congr rfl fun k _ ↦ ih (p - k)
    rw [hsum]
    have hreflect :
        ∑ k ∈ Finset.range (p + 1), Nat.choose (q + (p - k)) (p - k) =
          ∑ m ∈ Finset.range (p + 1), Nat.choose (q + m) m := by
      refine Finset.sum_bij (fun k _ ↦ p - k) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_range] at hk ⊢
        omega
      · intro k₁ hk₁ k₂ hk₂ h
        rw [Finset.mem_range] at hk₁ hk₂
        omega
      · intro m hm
        rw [Finset.mem_range] at hm
        refine ⟨p - m, Finset.mem_range.mpr (by omega), by omega⟩
      · intro k _
        rfl
    rw [hreflect, sum_range_add_choose]

/-- For degree `0`, `multiIndexSet q 0` has cardinality `1`. -/
theorem card_multiIndexSet_zero (q : ℕ) :
    (multiIndexSet q 0).card = 1 := by
  rw [card_multiIndexSet, add_zero, Nat.choose_zero_right]

/-- The zero multi-index as an element of `multiIndexSet q p`. -/
def zeroMultiIndex (q p : ℕ) : multiIndexSet q p :=
  ⟨0, zero_mem_multiIndexSet q p⟩

/-- Unfolding identity for `zeroMultiIndex`. -/
theorem zeroMultiIndex_def (q p : ℕ) :
    zeroMultiIndex q p = ⟨0, zero_mem_multiIndexSet q p⟩ := by
  rfl

/-- The underlying multi-index of `zeroMultiIndex q p` is `0`. -/
@[simp]
theorem zeroMultiIndex_val (q p : ℕ) :
    (zeroMultiIndex q p).1 = 0 := by
  rfl

/-- At degree `0`, every element of `multiIndexSet q 0` equals `zeroMultiIndex q 0`. -/
theorem eq_zeroMultiIndex_of_deg_zero {q : ℕ} (ν : multiIndexSet q 0) :
    ν = zeroMultiIndex q 0 := by
  apply Subtype.ext
  have hle : multiIndexDeg ν.1 ≤ 0 := mem_multiIndexSet_iff.mp ν.2
  rw [multiIndexDeg_def, Nat.le_zero, Finset.sum_eq_zero_iff] at hle
  funext j
  exact hle j (Finset.mem_univ j)

/-- Standard basis vector selecting the zero multi-index coordinate. -/
def zeroMultiIndexBasis (q p : ℕ) : multiIndexSet q p → ℝ :=
  fun ν ↦ if ν = zeroMultiIndex q p then 1 else 0

/-- Unfolding identity for `zeroMultiIndexBasis`. -/
theorem zeroMultiIndexBasis_def (q p : ℕ) :
    zeroMultiIndexBasis q p = fun ν ↦ if ν = zeroMultiIndex q p then 1 else 0 := by
  rfl

/-- Evaluation of `zeroMultiIndexBasis`. -/
@[simp]
theorem zeroMultiIndexBasis_apply (q p : ℕ) (ν : multiIndexSet q p) :
    zeroMultiIndexBasis q p ν = if ν = zeroMultiIndex q p then 1 else 0 := by
  rfl

/-- Taking the dot product with `zeroMultiIndexBasis q p` extracts the zero multi-index
coordinate. -/
theorem dotProduct_zeroMultiIndexBasis (q p : ℕ) (w : multiIndexSet q p → ℝ) :
    dotProduct (zeroMultiIndexBasis q p) w = w (zeroMultiIndex q p) := by
  classical
  simp [dotProduct]

/-- The zero multi-index polynomial basis coordinate is identically `1`. -/
theorem polyBasisVec_zeroMultiIndex (q p : ℕ) (u : Fin q → ℝ) :
    polyBasisVec q p u (zeroMultiIndex q p) = 1 := by
  rw [polyBasisVec_def, zeroMultiIndex_val, monomialTerm_def, multiIndexFact_def]
  simp

/-- The polynomial basis feature map `u ↦ polyBasisVec q p u` is continuous. -/
theorem continuous_polyBasisVec (q p : ℕ) :
    Continuous (polyBasisVec q p) := by
  rw [continuous_pi_iff]
  intro ν
  have hfun : (fun u : Fin q → ℝ ↦ polyBasisVec q p u ν) =
      fun u ↦ (∏ j : Fin q, (u j) ^ (ν.1 j)) / (multiIndexFact ν.1 : ℝ) := by
    funext u
    rw [polyBasisVec_def, monomialTerm_def]
  rw [hfun]
  fun_prop

/-- The polynomial basis feature map `u ↦ polyBasisVec q p u` is Borel measurable. -/
theorem measurable_polyBasisVec (q p : ℕ) :
    Measurable (polyBasisVec q p) :=
  (continuous_polyBasisVec q p).measurable

/-! ### Localization cutoff and `ℓ₁`-tent kernel -/

/-- Piecewise linear localization cutoff `t ↦ max 0 (min 1 (2 - 2t))`, equal to `1` on
`(-∞, 1/2]`, linearly interpolating on `[1/2, 1]`, and vanishing on `[1, ∞)`. -/
def piecewiseLinearCutoff (t : ℝ) : ℝ :=
  max 0 (min 1 (2 - 2 * t))

/-- Unfolding identity for `piecewiseLinearCutoff`. -/
theorem piecewiseLinearCutoff_def :
    piecewiseLinearCutoff = fun t ↦ max 0 (min 1 (2 - 2 * t)) := by
  rfl

/-- Evaluation of `piecewiseLinearCutoff`. -/
@[simp]
theorem piecewiseLinearCutoff_apply (t : ℝ) :
    piecewiseLinearCutoff t = max 0 (min 1 (2 - 2 * t)) := by
  rfl

/-- On `(-∞, 1/2]`, `piecewiseLinearCutoff` equals `1`. -/
theorem piecewiseLinearCutoff_of_le_half {t : ℝ} (ht : t ≤ 1 / 2) :
    piecewiseLinearCutoff t = 1 := by
  rw [piecewiseLinearCutoff_apply]
  have h1 : 1 ≤ 2 - 2 * t := by linarith
  rw [min_eq_left h1, max_eq_right (by norm_num)]

/-- On `[1/2, 1]`, `piecewiseLinearCutoff t = 2 - 2 * t`. -/
theorem piecewiseLinearCutoff_of_mem_Icc {t : ℝ} (ht₁ : 1 / 2 ≤ t) (ht₂ : t ≤ 1) :
    piecewiseLinearCutoff t = 2 - 2 * t := by
  rw [piecewiseLinearCutoff_apply]
  have h1 : 2 - 2 * t ≤ 1 := by linarith
  have h2 : 0 ≤ 2 - 2 * t := by linarith
  rw [min_eq_right h1, max_eq_right h2]

/-- On `[1, ∞)`, `piecewiseLinearCutoff` vanishes. -/
theorem piecewiseLinearCutoff_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    piecewiseLinearCutoff t = 0 := by
  rw [piecewiseLinearCutoff_apply]
  have h1 : 2 - 2 * t ≤ 0 := by linarith
  have h2 : min 1 (2 - 2 * t) ≤ 0 := le_trans (min_le_right _ _) h1
  rw [max_eq_left h2]

/-- `piecewiseLinearCutoff` is nonnegative. -/
theorem piecewiseLinearCutoff_nonneg (t : ℝ) :
    0 ≤ piecewiseLinearCutoff t := by
  rw [piecewiseLinearCutoff_apply]
  exact le_max_left _ _

/-- `piecewiseLinearCutoff` is bounded above by `1`. -/
theorem piecewiseLinearCutoff_le_one (t : ℝ) :
    piecewiseLinearCutoff t ≤ 1 := by
  rw [piecewiseLinearCutoff_apply]
  exact max_le (by norm_num) (min_le_left _ _)

/-- `piecewiseLinearCutoff` is `2`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_piecewiseLinearCutoff :
    LipschitzWith 2 piecewiseLinearCutoff := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [NNReal.coe_ofNat, Real.dist_eq, piecewiseLinearCutoff_apply]
  have h1 : |max 0 (min 1 (2 - 2 * x)) - max 0 (min 1 (2 - 2 * y))| ≤
      |min 1 (2 - 2 * x) - min 1 (2 - 2 * y)| := by
    rw [max_comm 0, max_comm 0]
    exact abs_max_sub_max_le_abs _ _ _
  have h2 : |min 1 (2 - 2 * x) - min 1 (2 - 2 * y)| ≤
      |(2 - 2 * x) - (2 - 2 * y)| := by
    have hmin (a : ℝ) : min (1 : ℝ) a = -max (-1) (-a) := by
      rcases le_total (1 : ℝ) a with h | h
      · rw [min_eq_left h, max_eq_left (by linarith), neg_neg]
      · rw [min_eq_right h, max_eq_right (by linarith), neg_neg]
    rw [hmin, hmin, neg_sub_neg, max_comm (-1), max_comm (-1)]
    have hmax := abs_max_sub_max_le_abs (-(2 - 2 * y)) (-(2 - 2 * x)) (-1)
    rwa [neg_sub_neg] at hmax
  have h3 : |(2 - 2 * x) - (2 - 2 * y)| = 2 * |x - y| := by
    have : (2 - 2 * x) - (2 - 2 * y) = -2 * (x - y) := by ring
    rw [this, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  linarith

/-- `piecewiseLinearCutoff` is continuous. -/
theorem continuous_piecewiseLinearCutoff :
    Continuous piecewiseLinearCutoff :=
  lipschitzWith_piecewiseLinearCutoff.continuous

/-- `piecewiseLinearCutoff` is Borel measurable. -/
theorem measurable_piecewiseLinearCutoff :
    Measurable piecewiseLinearCutoff :=
  continuous_piecewiseLinearCutoff.measurable

/-- Multivariate `ℓ₁`-tent kernel `v ↦ max 0 (1 - ‖WithLp.toLp 1 v‖)` supported in the unit
`ℓ₁` ball. -/
noncomputable def l1TentKernel {q : ℕ} (v : Fin q → ℝ) : ℝ :=
  max 0 (1 - ‖WithLp.toLp 1 v‖)

/-- Unfolding identity for `l1TentKernel`. -/
theorem l1TentKernel_def {q : ℕ} :
    (l1TentKernel (q := q)) = fun v ↦ max 0 (1 - ‖WithLp.toLp 1 v‖) := by
  rfl

/-- Evaluation of `l1TentKernel`. -/
@[simp]
theorem l1TentKernel_apply {q : ℕ} (v : Fin q → ℝ) :
    l1TentKernel v = max 0 (1 - ‖WithLp.toLp 1 v‖) := by
  rfl

/-- `l1TentKernel` is nonnegative. -/
theorem l1TentKernel_nonneg {q : ℕ} (v : Fin q → ℝ) :
    0 ≤ l1TentKernel v := by
  rw [l1TentKernel_apply]
  exact le_max_left _ _

/-- `l1TentKernel` is bounded above by `1`. -/
theorem l1TentKernel_le_one {q : ℕ} (v : Fin q → ℝ) :
    l1TentKernel v ≤ 1 := by
  rw [l1TentKernel_apply]
  have h : 1 - ‖WithLp.toLp 1 v‖ ≤ 1 := sub_le_self 1 (norm_nonneg _)
  exact max_le (by norm_num) h

/-- At the origin, `l1TentKernel` equals `1`. -/
theorem l1TentKernel_zero {q : ℕ} :
    l1TentKernel (0 : Fin q → ℝ) = 1 := by
  simp [l1TentKernel_apply]

/-- Outside the open unit `ℓ₁` ball, `l1TentKernel` vanishes. -/
theorem l1TentKernel_eq_zero_of_one_le {q : ℕ} {v : Fin q → ℝ}
    (hv : 1 ≤ ‖WithLp.toLp 1 v‖) :
    l1TentKernel v = 0 := by
  rw [l1TentKernel_apply]
  exact max_eq_left (by linarith)

/-- `l1TentKernel` is continuous on `Fin q → ℝ`. -/
theorem continuous_l1TentKernel (q : ℕ) :
    Continuous (l1TentKernel (q := q)) := by
  rw [l1TentKernel_def]
  have hnorm : Continuous (fun v : Fin q → ℝ ↦ ‖WithLp.toLp 1 v‖) :=
    (PiLp.continuous_toLp 1 (fun _ : Fin q ↦ ℝ)).norm
  exact continuous_const.max (continuous_const.sub hnorm)

/-- `l1TentKernel` is Borel measurable on `Fin q → ℝ`. -/
theorem measurable_l1TentKernel (q : ℕ) :
    Measurable (l1TentKernel (q := q)) :=
  (continuous_l1TentKernel q).measurable

/-! ### Weighted local least-squares Gram matrix and pseudoinverse regression -/

/-- Empirical weighted feature Gram matrix `(1 / |ι|) ∑ i, w i • (φ i ⊗ φ i)`. -/
noncomputable def weightedFeatureGram {ι κ : Type*} [Fintype ι] (w : ι → ℝ) (φ : ι → κ → ℝ) :
    Matrix κ κ ℝ :=
  (1 / (Fintype.card ι : ℝ)) • ∑ i : ι, w i • Matrix.vecMulVec (φ i) (φ i)

/-- Unfolding identity for `weightedFeatureGram`. -/
theorem weightedFeatureGram_def {ι κ : Type*} [Fintype ι] (w : ι → ℝ) (φ : ι → κ → ℝ) :
    weightedFeatureGram w φ =
      (1 / (Fintype.card ι : ℝ)) • ∑ i : ι, w i • Matrix.vecMulVec (φ i) (φ i) := by
  rfl

/-- Entrywise evaluation of `weightedFeatureGram`. -/
@[simp]
theorem weightedFeatureGram_apply {ι κ : Type*} [Fintype ι] (w : ι → ℝ) (φ : ι → κ → ℝ)
    (a b : κ) :
    weightedFeatureGram w φ a b =
      (1 / (Fintype.card ι : ℝ)) * ∑ i : ι, w i * (φ i a * φ i b) := by
  simp [weightedFeatureGram_def, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- The weighted feature Gram matrix is symmetric (Hermitian over `ℝ`). -/
theorem isHermitian_weightedFeatureGram {ι κ : Type*} [Fintype ι] (w : ι → ℝ)
    (φ : ι → κ → ℝ) :
    (weightedFeatureGram w φ).IsHermitian := by
  ext a b
  simp only [Matrix.conjTranspose_apply, star_trivial, weightedFeatureGram_apply, mul_comm (φ _ b)]

/-- When all weights are nonnegative, the weighted feature Gram matrix is positive
semidefinite. -/
theorem posSemidef_weightedFeatureGram {ι κ : Type*} [Fintype ι] [Finite κ]
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (φ : ι → κ → ℝ) :
    (weightedFeatureGram w φ).PosSemidef := by
  rw [weightedFeatureGram_def]
  refine Matrix.PosSemidef.smul ?_ (by positivity)
  refine Finset.sum_induction _ (fun M : Matrix κ κ ℝ ↦ M.PosSemidef)
    (fun _ _ hA hB ↦ hA.add hB) Matrix.PosSemidef.zero fun i _ ↦ ?_
  refine Matrix.PosSemidef.smul ?_ (hw i)
  simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star (φ i)

/-- Scaling all weights by `c` scales `weightedFeatureGram` by `c`. -/
theorem weightedFeatureGram_smul_weights {ι κ : Type*} [Fintype ι] (c : ℝ) (w : ι → ℝ)
    (φ : ι → κ → ℝ) :
    weightedFeatureGram (fun i ↦ c * w i) φ = c • weightedFeatureGram w φ := by
  ext a b
  simp only [weightedFeatureGram_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc,
    ← Finset.mul_sum]
  ring

/-- Empirical weighted feature-response moment vector `(1 / |ι|) ∑ i, (w i * y i) • φ i`. -/
noncomputable def weightedFeatureMoment {ι κ : Type*} [Fintype ι] (w : ι → ℝ) (φ : ι → κ → ℝ)
    (y : ι → ℝ) : κ → ℝ :=
  (1 / (Fintype.card ι : ℝ)) • ∑ i : ι, (w i * y i) • φ i

/-- Unfolding identity for `weightedFeatureMoment`. -/
theorem weightedFeatureMoment_def {ι κ : Type*} [Fintype ι] (w : ι → ℝ) (φ : ι → κ → ℝ)
    (y : ι → ℝ) :
    weightedFeatureMoment w φ y =
      (1 / (Fintype.card ι : ℝ)) • ∑ i : ι, (w i * y i) • φ i := by
  rfl

/-- Coordinatewise evaluation of `weightedFeatureMoment`. -/
@[simp]
theorem weightedFeatureMoment_apply {ι κ : Type*} [Fintype ι] (w : ι → ℝ) (φ : ι → κ → ℝ)
    (y : ι → ℝ) (a : κ) :
    weightedFeatureMoment w φ y a =
      (1 / (Fintype.card ι : ℝ)) * ∑ i : ι, w i * y i * φ i a := by
  simp [weightedFeatureMoment_def, Finset.sum_apply]

/-- Scaling all weights by `c` scales `weightedFeatureMoment` by `c`. -/
theorem weightedFeatureMoment_smul_weights {ι κ : Type*} [Fintype ι] (c : ℝ) (w : ι → ℝ)
    (φ : ι → κ → ℝ) (y : ι → ℝ) :
    weightedFeatureMoment (fun i ↦ c * w i) φ y = c • weightedFeatureMoment w φ y := by
  funext a
  simp only [weightedFeatureMoment_apply, Pi.smul_apply, smul_eq_mul, mul_assoc,
    ← Finset.mul_sum]
  ring

/-- Minimum-norm weighted least-squares coefficient vector obtained via the Moore–Penrose
pseudoinverse of `weightedFeatureGram w φ`. -/
noncomputable def localPolyCoeff {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (w : ι → ℝ) (φ : ι → κ → ℝ) (y : ι → ℝ) : κ → ℝ :=
  (weightedFeatureGram w φ).hermitianPseudoInverse.mulVec (weightedFeatureMoment w φ y)

/-- Unfolding identity for `localPolyCoeff`. -/
theorem localPolyCoeff_def {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (w : ι → ℝ) (φ : ι → κ → ℝ) (y : ι → ℝ) :
    localPolyCoeff w φ y =
      (weightedFeatureGram w φ).hermitianPseudoInverse.mulVec
        (weightedFeatureMoment w φ y) := by
  rfl

/-- Coordinatewise evaluation of `localPolyCoeff`. -/
@[simp]
theorem localPolyCoeff_apply {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (w : ι → ℝ) (φ : ι → κ → ℝ) (y : ι → ℝ) (a : κ) :
    localPolyCoeff w φ y a =
      (weightedFeatureGram w φ).hermitianPseudoInverse.mulVec
        (weightedFeatureMoment w φ y) a := by
  rfl

/-- Rescaling all weights by any nonzero scalar `c` leaves `localPolyCoeff` invariant. -/
theorem localPolyCoeff_smul_weights {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {c : ℝ} (hc : c ≠ 0) (w : ι → ℝ) (φ : ι → κ → ℝ) (y : ι → ℝ) :
    localPolyCoeff (fun i ↦ c * w i) φ y = localPolyCoeff w φ y := by
  rw [localPolyCoeff_def, localPolyCoeff_def, weightedFeatureGram_smul_weights,
    weightedFeatureMoment_smul_weights, Matrix.hermitianPseudoInverse_smul,
    Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- When `weightedFeatureGram w φ` is invertible, `localPolyCoeff` coincides with the
ordinary inverse normal-equation solution. -/
theorem localPolyCoeff_eq_of_isUnit {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {w : ι → ℝ} {φ : ι → κ → ℝ} (hu : IsUnit (weightedFeatureGram w φ)) (y : ι → ℝ) :
    localPolyCoeff w φ y =
      (weightedFeatureGram w φ)⁻¹.mulVec (weightedFeatureMoment w φ y) := by
  rw [localPolyCoeff_def,
    Matrix.hermitianPseudoInverse_of_isUnit (isHermitian_weightedFeatureGram w φ) hu]

/-- Local polynomial regression intercept (zero multi-index coefficient) for degree `p` in
`q` dimensions. -/
noncomputable def localPolyIntercept {ι : Type*} [Fintype ι] (q p : ℕ) (w : ι → ℝ)
    (v : ι → Fin q → ℝ) (y : ι → ℝ) : ℝ :=
  localPolyCoeff w (fun i ↦ polyBasisVec q p (v i)) y (zeroMultiIndex q p)

/-- Unfolding identity for `localPolyIntercept`. -/
theorem localPolyIntercept_def {ι : Type*} [Fintype ι] (q p : ℕ) :
    localPolyIntercept (ι := ι) q p =
      fun w v y ↦ localPolyCoeff w (fun i ↦ polyBasisVec q p (v i)) y (zeroMultiIndex q p) := by
  rfl

/-- Evaluation of `localPolyIntercept`. -/
@[simp]
theorem localPolyIntercept_apply {ι : Type*} [Fintype ι] (q p : ℕ) (w : ι → ℝ)
    (v : ι → Fin q → ℝ) (y : ι → ℝ) :
    localPolyIntercept q p w v y =
      localPolyCoeff w (fun i ↦ polyBasisVec q p (v i)) y (zeroMultiIndex q p) := by
  rfl

/-- Rescaling all weights by any nonzero scalar `c` leaves `localPolyIntercept` invariant. -/
theorem localPolyIntercept_smul_weights {ι : Type*} [Fintype ι] (q p : ℕ)
    {c : ℝ} (hc : c ≠ 0) (w : ι → ℝ) (v : ι → Fin q → ℝ) (y : ι → ℝ) :
    localPolyIntercept q p (fun i ↦ c * w i) v y = localPolyIntercept q p w v y := by
  rw [localPolyIntercept_apply, localPolyIntercept_apply, localPolyCoeff_smul_weights hc]

/-- Degree-`0` local polynomial regression reduces to the Nadaraya–Watson weighted average
`(∑ i, w i * y i) / (∑ i, w i)` whenever `∑ i, w i ≠ 0` and `ι` is nonempty. -/
theorem localPolyIntercept_deg_zero {ι : Type*} [Fintype ι] [Nonempty ι] (q : ℕ)
    {w : ι → ℝ} (hw : ∑ i : ι, w i ≠ 0) (v : ι → Fin q → ℝ) (y : ι → ℝ) :
    localPolyIntercept q 0 w v y = (∑ i : ι, w i * y i) / (∑ i : ι, w i) := by
  let κ := multiIndexSet q 0
  let α : ℝ := (1 / (Fintype.card ι : ℝ)) * ∑ i : ι, w i
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hgram :
      weightedFeatureGram w (fun i ↦ polyBasisVec q 0 (v i)) = α • (1 : Matrix κ κ ℝ) := by
    ext a b
    have ha : a = zeroMultiIndex q 0 := eq_zeroMultiIndex_of_deg_zero a
    have hb : b = zeroMultiIndex q 0 := eq_zeroMultiIndex_of_deg_zero b
    subst ha hb
    simp [α, polyBasisVec_zeroMultiIndex]
  have hone : (1 : Matrix κ κ ℝ).hermitianPseudoInverse = 1 := by
    rw [Matrix.hermitianPseudoInverse_of_isUnit Matrix.isHermitian_one isUnit_one,
      Matrix.inv_eq_right_inv (Matrix.one_mul (1 : Matrix κ κ ℝ))]
  rw [localPolyIntercept_apply, localPolyCoeff_def, hgram,
    Matrix.hermitianPseudoInverse_smul, hone, Matrix.smul_mulVec,
    Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, weightedFeatureMoment_apply]
  have hfeat : ∀ i : ι, polyBasisVec q 0 (v i) (zeroMultiIndex q 0) = 1 :=
    fun i ↦ polyBasisVec_zeroMultiIndex q 0 (v i)
  simp only [hfeat, mul_one, α]
  field_simp

end

end Statistics

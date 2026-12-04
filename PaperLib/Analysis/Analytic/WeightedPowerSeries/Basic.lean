module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Weighted Banach Algebras of Formal Power Series, Inductive Limits, DVRs, and Nuclear Embeddings

This module develops weighted $\ell^1$ Banach algebras of formal power series over $\mathbb{C}$,
monotone inductive and projective subalgebras inside `PowerSeries ℂ`, local-ring and discrete
valuation ring criteria via quasinilpotency of the indeterminate `X` and shift-division, and
the nuclear Cauchy–Schwarz embedding from weighted $\ell^2$ spaces into weighted $\ell^1$ spaces.

## Main declarations

* **Submultiplicative weight sequences**: `PaperLib.PowerSeries.IsSubmultiplicativeWeight`,
  `PaperLib.PowerSeries.weightRatio`, `PaperLib.PowerSeries.w_eq_prod_weightRatio`, and the
  ratio-to-root limit `PaperLib.PowerSeries.tendsto_rpow_inv_zero_of_tendsto_weightRatio_zero`.
* **Weighted $\ell^1$ Banach algebra**: `PaperLib.PowerSeries.HasWeightedL1`,
  `PaperLib.PowerSeries.weightedL1Norm`, `PaperLib.PowerSeries.weightedPowerSeriesSubalgebra`,
  `PaperLib.PowerSeries.WeightedPowerSeries`, its `NormedCommRing`, `NormOneClass`,
  `NormedAlgebra ℂ`, and `CompleteSpace` instances, Neumann-series invertibility
  `PaperLib.PowerSeries.WeightedPowerSeries.isUnit_of_norm_sub_one_lt_one`, continuous monotone
  inclusions `PaperLib.PowerSeries.WeightedPowerSeries.weightedPowerSeriesIncl`, and fixed-level
  locality
  `PaperLib.PowerSeries.WeightedPowerSeries.isUnit_of_constantCoeff_ne_zero_of_tendsto_root_zero` /
  `PaperLib.PowerSeries.WeightedPowerSeries.isLocalRing_weightedPowerSeries_of_tendsto_root_zero`.
* **Inductive and projective limit subalgebras & DVR structure**:
  `PaperLib.PowerSeries.inductiveWeightedSubalgebra`,
  `PaperLib.PowerSeries.projectiveWeightedSubalgebra`,
  `PaperLib.PowerSeries.inductiveWeightedSubalgebra_le_projectiveWeightedSubalgebra`,
  `PaperLib.PowerSeries.isLocalRing_inductiveWeightedSubalgebra`,
  `PaperLib.PowerSeries.exists_eq_X_mul_inductiveWeightedSubalgebra`,
  `PaperLib.PowerSeries.irreducible_X_inductiveWeightedSubalgebra`,
  `PaperLib.PowerSeries.exists_eq_X_pow_mul_unit_inductiveWeightedSubalgebra`, and
  `PaperLib.PowerSeries.isDiscreteValuationRing_inductiveWeightedSubalgebra`.
* **Weighted $\ell^2$ spaces and nuclear $\ell^2 \to \ell^1$ embedding**:
  `PaperLib.PowerSeries.HasWeightedL2`, `PaperLib.PowerSeries.weightedL2NormSq`,
  `PaperLib.PowerSeries.hasWeightedL1_of_hasWeightedL2`, and
  `PaperLib.PowerSeries.weightedL1Norm_le_sqrt_mul_sqrt_weightedL2NormSq`.
* **Concrete witnesses**: the factorial weight family `PaperLib.PowerSeries.factorialWeight`
  yielding a genuine DVR instance
  `PaperLib.PowerSeries.isDiscreteValuationRing_inductiveFactorialSubalgebra` and a nuclear
  $\ell^2 \to \ell^1$ witness, together with the constant-weight Wiener algebra counterexample
  `PaperLib.PowerSeries.not_isUnit_one_sub_X_constOne` and
  `PaperLib.PowerSeries.not_isLocalRing_weightedPowerSeries_constOne`.

## References

* S. Grabiner, *Weighted Shifts and Banach Algebras of Power Series*, Amer. J. Math. **97** (1975),
  no. 1, 16–42.
* K. D. Bierstedt and W. H. Summers, *Biduals of weighted Banach spaces of analytic functions*,
  J. Austral. Math. Soc. Ser. A **54** (1993), 70–79.
* E. Kaniuth, *A Course in Commutative Banach Algebras*, Springer, 2009.
-/

public section

noncomputable section

open Filter Topology

namespace PaperLib.PowerSeries

/-! ### Submultiplicative positive weight sequences -/

section SubmultiplicativeWeight

/-- A positive weight sequence `w : ℕ → ℝ` is submultiplicative if `w 0 = 1`, `w j > 0` for all
`j`, and `w (i + j) ≤ w i * w j` for all `i, j : ℕ`. -/
@[expose]
def IsSubmultiplicativeWeight (w : ℕ → ℝ) : Prop :=
  w 0 = 1 ∧ (∀ j, 0 < w j) ∧ (∀ i j, w (i + j) ≤ w i * w j)

theorem isSubmultiplicativeWeight_def (w : ℕ → ℝ) :
    IsSubmultiplicativeWeight w ↔
      w 0 = 1 ∧ (∀ j, 0 < w j) ∧ (∀ i j, w (i + j) ≤ w i * w j) :=
  Iff.rfl

theorem isSubmultiplicativeWeight_iff {w : ℕ → ℝ} :
    IsSubmultiplicativeWeight w ↔
      w 0 = 1 ∧ (∀ j, 0 < w j) ∧ (∀ i j, w (i + j) ≤ w i * w j) :=
  Iff.rfl

namespace IsSubmultiplicativeWeight

variable {w : ℕ → ℝ}

/-- The zeroth weight of a submultiplicative weight sequence equals `1`. -/
theorem w_zero (hw : IsSubmultiplicativeWeight w) : w 0 = 1 := hw.1

/-- Every entry of a submultiplicative weight sequence is strictly positive. -/
theorem w_pos (hw : IsSubmultiplicativeWeight w) (j : ℕ) : 0 < w j := hw.2.1 j

/-- Every entry of a submultiplicative weight sequence is nonnegative. -/
theorem w_nonneg (hw : IsSubmultiplicativeWeight w) (j : ℕ) : 0 ≤ w j := (hw.w_pos j).le

/-- Submultiplicativity `w (i + j) ≤ w i * w j`. -/
theorem w_add_le (hw : IsSubmultiplicativeWeight w) (i j : ℕ) : w (i + j) ≤ w i * w j :=
  hw.2.2 i j

/-- Geometric upper bound `w n ≤ w 1 ^ n` for any submultiplicative weight sequence. -/
theorem w_le_pow (hw : IsSubmultiplicativeWeight w) (n : ℕ) : w n ≤ w 1 ^ n := by
  induction n with
  | zero => simp [hw.w_zero]
  | succ n ih =>
    calc w (n + 1) ≤ w n * w 1 := hw.w_add_le n 1
      _ ≤ w 1 ^ n * w 1 := mul_le_mul_of_nonneg_right ih (hw.w_nonneg 1)
      _ = w 1 ^ (n + 1) := (pow_succ (w 1) n).symm

end IsSubmultiplicativeWeight

/-- Consecutive weight ratio `w (j + 1) / w j`. -/
@[expose]
def weightRatio (w : ℕ → ℝ) (j : ℕ) : ℝ :=
  w (j + 1) / w j

theorem weightRatio_def (w : ℕ → ℝ) (j : ℕ) : weightRatio w j = w (j + 1) / w j := rfl

/-- Consecutive weight ratios are strictly positive for submultiplicative weights. -/
theorem weightRatio_pos {w : ℕ → ℝ} (hw : IsSubmultiplicativeWeight w) (j : ℕ) :
    0 < weightRatio w j :=
  div_pos (hw.w_pos (j + 1)) (hw.w_pos j)

/-- Telescoping step `w (j + 1) = weightRatio w j * w j`. -/
theorem w_succ_eq_weightRatio_mul {w : ℕ → ℝ} (hw : IsSubmultiplicativeWeight w) (j : ℕ) :
    w (j + 1) = weightRatio w j * w j := by
  rw [weightRatio, div_mul_cancel₀ _ (hw.w_pos j).ne']

/-- Product representation `w m = ∏ j ∈ Finset.range m, weightRatio w j`. -/
theorem w_eq_prod_weightRatio {w : ℕ → ℝ} (hw : IsSubmultiplicativeWeight w) (m : ℕ) :
    w m = ∏ j ∈ Finset.range m, weightRatio w j := by
  induction m with
  | zero => simp [hw.w_zero]
  | succ m ih =>
    rw [Finset.prod_range_succ, ← ih, mul_comm, ← w_succ_eq_weightRatio_mul hw m]

/-- Ratio-to-root limit: if `w` is a submultiplicative weight sequence whose consecutive ratios
`w (j + 1) / w j` tend to `0`, then `(w m) ^ (1 / m)` tends to `0`. -/
theorem tendsto_rpow_inv_zero_of_tendsto_weightRatio_zero {w : ℕ → ℝ}
    (hw : IsSubmultiplicativeWeight w)
    (hlim : Tendsto (weightRatio w) atTop (𝓝 0)) :
    Tendsto (fun m : ℕ ↦ (w m) ^ (1 / (m : ℝ))) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ : ℝ := ε / 2
  have hδ : 0 < δ := half_pos hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) δ hδ
  have hw_le : ∀ k : ℕ, w (N + k) ≤ w N * δ ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hrat : weightRatio w (N + k) < δ := by
        have hdist := hN (N + k) (Nat.le_add_right N k)
        rwa [Real.dist_eq, sub_zero, abs_of_pos (weightRatio_pos hw (N + k))] at hdist
      calc w (N + (k + 1)) = weightRatio w (N + k) * w (N + k) := by
            rw [← Nat.add_assoc, w_succ_eq_weightRatio_mul hw]
        _ ≤ δ * (w N * δ ^ k) := mul_le_mul hrat.le ih (hw.w_nonneg (N + k)) hδ.le
        _ = w N * δ ^ (k + 1) := by rw [pow_succ]; ring
  set C : ℝ := w N / δ ^ N
  have hC : 0 < C := div_pos (hw.w_pos N) (pow_pos hδ N)
  have hC_tend : Tendsto (fun m : ℕ ↦ C ^ (1 / (m : ℝ))) atTop (𝓝 1) := by
    have h1 : Tendsto (fun m : ℕ ↦ C ^ ((1 : ℝ) / (m : ℝ))) atTop (𝓝 (C ^ (0 : ℝ))) :=
      (Real.continuousAt_const_rpow hC.ne').tendsto.comp (tendsto_const_div_atTop_nhds_zero_nat 1)
    rwa [Real.rpow_zero] at h1
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hC_tend) 1 one_pos
  refine ⟨max (max N M) 1, fun m hm ↦ ?_⟩
  have hmN : N ≤ m := le_trans (le_trans (le_max_left N M) (le_max_left _ 1)) hm
  have hmM : M ≤ m := le_trans (le_trans (le_max_right N M) (le_max_left _ 1)) hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ 1) hm))
  have hwm_bound : w m ≤ C * δ ^ m := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmN
    calc w (N + k) ≤ w N * δ ^ k := hw_le k
      _ = C * δ ^ (N + k) := by
        dsimp [C]; rw [pow_add]; field_simp [(pow_pos hδ N).ne']
  have hCm : C ^ (1 / (m : ℝ)) < 2 := by
    have hdist := hM m hmM
    rw [Real.dist_eq] at hdist
    linarith [(abs_lt.mp hdist).2]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg (hw.w_nonneg m) _)]
  calc (w m) ^ (1 / (m : ℝ)) ≤ (C * δ ^ m) ^ (1 / (m : ℝ)) :=
        Real.rpow_le_rpow (hw.w_nonneg m) hwm_bound (by positivity)
    _ = C ^ (1 / (m : ℝ)) * (δ ^ m) ^ (1 / (m : ℝ)) :=
        Real.mul_rpow hC.le (pow_nonneg hδ.le m)
    _ = C ^ (1 / (m : ℝ)) * δ := by
        rw [← Real.rpow_natCast δ m, ← Real.rpow_mul hδ.le,
          mul_one_div_cancel hm_pos.ne', Real.rpow_one]
    _ < 2 * δ := mul_lt_mul_of_pos_right hCm hδ
    _ = ε := by dsimp [δ]; ring

end SubmultiplicativeWeight

/-! ### Weighted $\ell^1$ power series norm and Banach algebra -/

section WeightedL1

/-- A complex formal power series `f` belongs to the weighted $\ell^1$ space for `w` if
`∑_j ‖coeff j f‖ * w j` is summable. -/
@[expose]
def HasWeightedL1 (w : ℕ → ℝ) (f : _root_.PowerSeries ℂ) : Prop :=
  Summable fun j ↦ ‖_root_.PowerSeries.coeff j f‖ * w j

theorem hasWeightedL1_def (w : ℕ → ℝ) (f : _root_.PowerSeries ℂ) :
    HasWeightedL1 w f ↔ Summable fun j ↦ ‖_root_.PowerSeries.coeff j f‖ * w j :=
  Iff.rfl

/-- The weighted $\ell^1$ norm `∑' j, ‖coeff j f‖ * w j` of a complex formal power series. -/
@[expose]
def weightedL1Norm (w : ℕ → ℝ) (f : _root_.PowerSeries ℂ) : ℝ :=
  ∑' j, ‖_root_.PowerSeries.coeff j f‖ * w j

theorem weightedL1Norm_def (w : ℕ → ℝ) (f : _root_.PowerSeries ℂ) :
    weightedL1Norm w f = ∑' j, ‖_root_.PowerSeries.coeff j f‖ * w j :=
  rfl

/-- Nonnegativity of `weightedL1Norm` for nonnegative weights. -/
theorem weightedL1Norm_nonneg {w : ℕ → ℝ} (hw : ∀ j, 0 ≤ w j) (f : _root_.PowerSeries ℂ) :
    0 ≤ weightedL1Norm w f :=
  tsum_nonneg fun j ↦ mul_nonneg (norm_nonneg _) (hw j)

/-- Each weighted coefficient is bounded by the weighted $\ell^1$ norm. -/
theorem norm_coeff_mul_weight_le {w : ℕ → ℝ} (hw : ∀ j, 0 ≤ w j) {f : _root_.PowerSeries ℂ}
    (hf : HasWeightedL1 w f) (j : ℕ) :
    ‖_root_.PowerSeries.coeff j f‖ * w j ≤ weightedL1Norm w f :=
  hf.le_tsum j (fun k _ ↦ mul_nonneg (norm_nonneg _) (hw k))

@[simp]
theorem hasWeightedL1_zero (w : ℕ → ℝ) : HasWeightedL1 w 0 := by
  simp [HasWeightedL1]

@[simp]
theorem weightedL1Norm_zero (w : ℕ → ℝ) : weightedL1Norm w 0 = 0 := by
  simp [weightedL1Norm]

/-- Definiteness of `weightedL1Norm` for strictly positive weights on summable series. -/
theorem weightedL1Norm_eq_zero_iff {w : ℕ → ℝ} (hw : ∀ j, 0 < w j) {f : _root_.PowerSeries ℂ}
    (hf : HasWeightedL1 w f) : weightedL1Norm w f = 0 ↔ f = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ weightedL1Norm_zero w⟩
  ext j
  have hle := norm_coeff_mul_weight_le (fun k ↦ (hw k).le) hf j
  have h0 : ‖_root_.PowerSeries.coeff j f‖ * w j = 0 :=
    le_antisymm (h ▸ hle) (mul_nonneg (norm_nonneg _) (hw j).le)
  simpa using norm_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right (hw j).ne')

@[simp]
theorem hasWeightedL1_monomial (w : ℕ → ℝ) (n : ℕ) (c : ℂ) :
    HasWeightedL1 w (_root_.PowerSeries.monomial n c) := by
  refine summable_of_ne_finset_zero (s := {n}) fun j hj ↦ ?_
  have hne : j ≠ n := by simpa using hj
  simp [_root_.PowerSeries.coeff_monomial, hne]

@[simp]
theorem weightedL1Norm_monomial (w : ℕ → ℝ) (n : ℕ) (c : ℂ) :
    weightedL1Norm w (_root_.PowerSeries.monomial n c) = ‖c‖ * w n := by
  rw [weightedL1Norm, tsum_eq_single n]
  · simp
  · intro j hne
    simp [_root_.PowerSeries.coeff_monomial, hne]

@[simp]
theorem hasWeightedL1_C (w : ℕ → ℝ) (c : ℂ) : HasWeightedL1 w (_root_.PowerSeries.C c) := by
  refine summable_of_ne_finset_zero (s := {0}) fun j hj ↦ ?_
  have hne : j ≠ 0 := by simpa using hj
  simp [_root_.PowerSeries.coeff_C, hne]

@[simp]
theorem weightedL1Norm_C (w : ℕ → ℝ) (c : ℂ) :
    weightedL1Norm w (_root_.PowerSeries.C c) = ‖c‖ * w 0 := by
  rw [weightedL1Norm, tsum_eq_single 0]
  · simp
  · intro j hne
    simp [_root_.PowerSeries.coeff_C, hne]

@[simp]
theorem hasWeightedL1_one (w : ℕ → ℝ) : HasWeightedL1 w 1 := by
  simpa using hasWeightedL1_C w 1

theorem weightedL1Norm_one {w : ℕ → ℝ} (hw0 : w 0 = 1) : weightedL1Norm w 1 = 1 := by
  have h1 : (1 : _root_.PowerSeries ℂ) = _root_.PowerSeries.C 1 := by simp
  rw [h1, weightedL1Norm_C, hw0, norm_one, mul_one]

@[simp]
theorem hasWeightedL1_X (w : ℕ → ℝ) : HasWeightedL1 w _root_.PowerSeries.X := by
  simp [_root_.PowerSeries.X_eq]

@[simp]
theorem weightedL1Norm_X (w : ℕ → ℝ) : weightedL1Norm w _root_.PowerSeries.X = w 1 := by
  simp [_root_.PowerSeries.X_eq]

@[simp]
theorem hasWeightedL1_X_pow (w : ℕ → ℝ) (n : ℕ) : HasWeightedL1 w (_root_.PowerSeries.X ^ n) := by
  simp [_root_.PowerSeries.X_pow_eq]

@[simp]
theorem weightedL1Norm_X_pow (w : ℕ → ℝ) (n : ℕ) :
    weightedL1Norm w (_root_.PowerSeries.X ^ n) = w n := by
  simp [_root_.PowerSeries.X_pow_eq]

/-- Closure of `HasWeightedL1` under negation. -/
theorem HasWeightedL1.neg {w : ℕ → ℝ} {f : _root_.PowerSeries ℂ} (hf : HasWeightedL1 w f) :
    HasWeightedL1 w (-f) := by
  simpa [HasWeightedL1] using hf

@[simp]
theorem weightedL1Norm_neg (w : ℕ → ℝ) (f : _root_.PowerSeries ℂ) :
    weightedL1Norm w (-f) = weightedL1Norm w f := by
  simp [weightedL1Norm]

/-- Closure of `HasWeightedL1` under scalar multiplication. -/
theorem HasWeightedL1.smul {w : ℕ → ℝ} {f : _root_.PowerSeries ℂ} (c : ℂ) (hf : HasWeightedL1 w f) :
    HasWeightedL1 w (c • f) := by
  have h : (fun j ↦ ‖_root_.PowerSeries.coeff j (c • f)‖ * w j) =
      fun j ↦ ‖c‖ * (‖_root_.PowerSeries.coeff j f‖ * w j) := by
    ext j
    rw [_root_.PowerSeries.coeff_smul, smul_eq_mul, norm_mul, mul_assoc]
  rw [HasWeightedL1, h]
  exact hf.mul_left ‖c‖

@[simp]
theorem weightedL1Norm_smul (w : ℕ → ℝ) (c : ℂ) (f : _root_.PowerSeries ℂ) :
    weightedL1Norm w (c • f) = ‖c‖ * weightedL1Norm w f := by
  rw [weightedL1Norm, weightedL1Norm, ← tsum_mul_left]
  congr 1
  ext j
  rw [_root_.PowerSeries.coeff_smul, smul_eq_mul, norm_mul, mul_assoc]

/-- Closure of `HasWeightedL1` under addition for nonnegative weights. -/
theorem HasWeightedL1.add {w : ℕ → ℝ} (hw : ∀ j, 0 ≤ w j) {f g : _root_.PowerSeries ℂ}
    (hf : HasWeightedL1 w f) (hg : HasWeightedL1 w g) :
    HasWeightedL1 w (f + g) := by
  refine Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (norm_nonneg _) (hw j)) (fun j ↦ ?_)
    (Summable.add hf hg)
  rw [map_add, ← add_mul]
  exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (hw j)

/-- Triangle inequality for `weightedL1Norm`. -/
theorem weightedL1Norm_add_le {w : ℕ → ℝ} (hw : ∀ j, 0 ≤ w j) {f g : _root_.PowerSeries ℂ}
    (hf : HasWeightedL1 w f) (hg : HasWeightedL1 w g) :
    weightedL1Norm w (f + g) ≤ weightedL1Norm w f + weightedL1Norm w g := by
  rw [weightedL1Norm, weightedL1Norm, weightedL1Norm, ← Summable.tsum_add hf hg]
  refine (hf.add hw hg).tsum_le_tsum (fun j ↦ ?_) (Summable.add hf hg)
  rw [map_add, ← add_mul]
  exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (hw j)

/-- Closure of `HasWeightedL1` under subtraction for nonnegative weights. -/
theorem HasWeightedL1.sub {w : ℕ → ℝ} (hw : ∀ j, 0 ≤ w j) {f g : _root_.PowerSeries ℂ}
    (hf : HasWeightedL1 w f) (hg : HasWeightedL1 w g) :
    HasWeightedL1 w (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hw hg.neg

/-- Triangle inequality for subtraction in `weightedL1Norm`. -/
theorem weightedL1Norm_sub_le {w : ℕ → ℝ} (hw : ∀ j, 0 ≤ w j) {f g : _root_.PowerSeries ℂ}
    (hf : HasWeightedL1 w f) (hg : HasWeightedL1 w g) :
    weightedL1Norm w (f - g) ≤ weightedL1Norm w f + weightedL1Norm w g := by
  rw [sub_eq_add_neg]
  simpa [weightedL1Norm_neg] using weightedL1Norm_add_le hw hf hg.neg

private theorem norm_coeff_mul_weight_le_antidiagonal {w : ℕ → ℝ}
    (hw : IsSubmultiplicativeWeight w) (f g : _root_.PowerSeries ℂ) (n : ℕ) :
    ‖_root_.PowerSeries.coeff n (f * g)‖ * w n ≤
      ∑ kl ∈ Finset.antidiagonal n,
        (‖_root_.PowerSeries.coeff kl.1 f‖ * w kl.1) *
          (‖_root_.PowerSeries.coeff kl.2 g‖ * w kl.2) := by
  rw [_root_.PowerSeries.coeff_mul]
  calc ‖∑ kl ∈ Finset.antidiagonal n,
        _root_.PowerSeries.coeff kl.1 f * _root_.PowerSeries.coeff kl.2 g‖ * w n
      ≤ (∑ kl ∈ Finset.antidiagonal n,
          ‖_root_.PowerSeries.coeff kl.1 f * _root_.PowerSeries.coeff kl.2 g‖) * w n :=
        mul_le_mul_of_nonneg_right (norm_sum_le _ _) (hw.w_nonneg n)
    _ = ∑ kl ∈ Finset.antidiagonal n,
          (‖_root_.PowerSeries.coeff kl.1 f‖ * ‖_root_.PowerSeries.coeff kl.2 g‖) * w n := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun kl _ ↦ by rw [norm_mul]
    _ ≤ ∑ kl ∈ Finset.antidiagonal n,
          (‖_root_.PowerSeries.coeff kl.1 f‖ * w kl.1) *
            (‖_root_.PowerSeries.coeff kl.2 g‖ * w kl.2) := by
        refine Finset.sum_le_sum fun kl hkl ↦ ?_
        rw [← Finset.mem_antidiagonal.mp hkl]
        calc (‖_root_.PowerSeries.coeff kl.1 f‖ * ‖_root_.PowerSeries.coeff kl.2 g‖) *
              w (kl.1 + kl.2)
            ≤ (‖_root_.PowerSeries.coeff kl.1 f‖ * ‖_root_.PowerSeries.coeff kl.2 g‖) *
                (w kl.1 * w kl.2) :=
              mul_le_mul_of_nonneg_left (hw.w_add_le kl.1 kl.2) (by positivity)
          _ = (‖_root_.PowerSeries.coeff kl.1 f‖ * w kl.1) *
                (‖_root_.PowerSeries.coeff kl.2 g‖ * w kl.2) := by
              ring

/-- Closure of `HasWeightedL1` under Cauchy product for submultiplicative weights. -/
theorem HasWeightedL1.mul {w : ℕ → ℝ} (hw : IsSubmultiplicativeWeight w)
    {f g : _root_.PowerSeries ℂ}
    (hf : HasWeightedL1 w f) (hg : HasWeightedL1 w g) :
    HasWeightedL1 w (f * g) := by
  let a : ℕ → ℝ := fun j ↦ ‖_root_.PowerSeries.coeff j f‖ * w j
  let b : ℕ → ℝ := fun j ↦ ‖_root_.PowerSeries.coeff j g‖ * w j
  have ha : Summable a := hf
  have hb : Summable b := hg
  have hprod : Summable fun kl : ℕ × ℕ ↦ a kl.1 * b kl.2 :=
    Summable.mul_of_nonneg ha hb (fun j ↦ mul_nonneg (norm_nonneg _) (hw.w_nonneg j))
      (fun j ↦ mul_nonneg (norm_nonneg _) (hw.w_nonneg j))
  have hanti : Summable fun n ↦ ∑ kl ∈ Finset.antidiagonal n, a kl.1 * b kl.2 :=
    summable_sum_mul_antidiagonal_of_summable_mul hprod
  exact Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (norm_nonneg _) (hw.w_nonneg n))
    (norm_coeff_mul_weight_le_antidiagonal hw f g) hanti

/-- Submultiplicativity of `weightedL1Norm` under Cauchy product. -/
theorem weightedL1Norm_mul_le {w : ℕ →
    ℝ} (hw : IsSubmultiplicativeWeight w) {f g : _root_.PowerSeries ℂ}
    (hf : HasWeightedL1 w f) (hg : HasWeightedL1 w g) :
    weightedL1Norm w (f * g) ≤ weightedL1Norm w f * weightedL1Norm w g := by
  let a : ℕ → ℝ := fun j ↦ ‖_root_.PowerSeries.coeff j f‖ * w j
  let b : ℕ → ℝ := fun j ↦ ‖_root_.PowerSeries.coeff j g‖ * w j
  have ha : Summable a := hf
  have hb : Summable b := hg
  have hprod : Summable fun kl : ℕ × ℕ ↦ a kl.1 * b kl.2 :=
    Summable.mul_of_nonneg ha hb (fun j ↦ mul_nonneg (norm_nonneg _) (hw.w_nonneg j))
      (fun j ↦ mul_nonneg (norm_nonneg _) (hw.w_nonneg j))
  have hanti : Summable fun n ↦ ∑ kl ∈ Finset.antidiagonal n, a kl.1 * b kl.2 :=
    summable_sum_mul_antidiagonal_of_summable_mul hprod
  change (∑' n, ‖_root_.PowerSeries.coeff n (f * g)‖ * w n) ≤ (∑' n, a n) * (∑' n, b n)
  rw [Summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal ha hb hprod]
  exact (hf.mul hw hg).tsum_le_tsum (norm_coeff_mul_weight_le_antidiagonal hw f g) hanti

/-- Monotonicity of `HasWeightedL1` under a weighted domination inequality `w₁ j ≤ C * w₂ j`. -/
theorem HasWeightedL1.mono_of_le_mul {w₁ w₂ : ℕ → ℝ} {C : ℝ}
    (hw₁ : ∀ j, 0 ≤ w₁ j) (hle : ∀ j, w₁ j ≤ C * w₂ j)
    {f : _root_.PowerSeries ℂ} (hf : HasWeightedL1 w₂ f) :
    HasWeightedL1 w₁ f := by
  refine Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (norm_nonneg _) (hw₁ j)) (fun j ↦ ?_)
    (hf.mul_left C)
  calc ‖_root_.PowerSeries.coeff j f‖ * w₁ j ≤ ‖_root_.PowerSeries.coeff j f‖ * (C * w₂ j) :=
        mul_le_mul_of_nonneg_left (hle j) (norm_nonneg _)
    _ = C * (‖_root_.PowerSeries.coeff j f‖ * w₂ j) := by ring

/-- Weighted $\ell^1$ norm comparison under `w₁ j ≤ C * w₂ j`. -/
theorem weightedL1Norm_le_mul_of_le_mul {w₁ w₂ : ℕ → ℝ} {C : ℝ}
    (hw₁ : ∀ j, 0 ≤ w₁ j) (hle : ∀ j, w₁ j ≤ C * w₂ j)
    {f : _root_.PowerSeries ℂ} (hf : HasWeightedL1 w₂ f) :
    weightedL1Norm w₁ f ≤ C * weightedL1Norm w₂ f := by
  rw [weightedL1Norm, weightedL1Norm, ← tsum_mul_left]
  refine (hf.mono_of_le_mul hw₁ hle).tsum_le_tsum (fun j ↦ ?_) (hf.mul_left C)
  calc ‖_root_.PowerSeries.coeff j f‖ * w₁ j ≤ ‖_root_.PowerSeries.coeff j f‖ * (C * w₂ j) :=
        mul_le_mul_of_nonneg_left (hle j) (norm_nonneg _)
    _ = C * (‖_root_.PowerSeries.coeff j f‖ * w₂ j) := by ring

/-- The weighted $\ell^1$ power series subalgebra of `_root_.PowerSeries ℂ` associated to a
submultiplicative positive weight sequence `w`. -/
@[expose]
def weightedPowerSeriesSubalgebra (w : ℕ → ℝ) (hw : IsSubmultiplicativeWeight w) :
    Subalgebra ℂ (_root_.PowerSeries ℂ) where
  carrier := {f | HasWeightedL1 w f}
  mul_mem' hf hg := hf.mul hw hg
  one_mem' := hasWeightedL1_one w
  add_mem' hf hg := hf.add hw.w_nonneg hg
  zero_mem' := hasWeightedL1_zero w
  algebraMap_mem' c := hasWeightedL1_C w c

@[simp]
theorem mem_weightedPowerSeriesSubalgebra_iff {w : ℕ → ℝ} {hw : IsSubmultiplicativeWeight w}
    {f : _root_.PowerSeries ℂ} :
    f ∈ weightedPowerSeriesSubalgebra w hw ↔ HasWeightedL1 w f :=
  Iff.rfl

/-- Type alias for the weighted $\ell^1$ Banach algebra of formal power series. -/
abbrev WeightedPowerSeries (w : ℕ → ℝ) (hw : IsSubmultiplicativeWeight w) :=
  weightedPowerSeriesSubalgebra w hw

namespace WeightedPowerSeries

variable {w : ℕ → ℝ} {hw : IsSubmultiplicativeWeight w}

/-- The indeterminate `X` as an element of `WeightedPowerSeries w hw`. -/
@[expose]
def XElem (w : ℕ → ℝ) (hw : IsSubmultiplicativeWeight w) :
    WeightedPowerSeries w hw :=
  ⟨_root_.PowerSeries.X, hasWeightedL1_X w⟩

@[simp]
theorem XElem_val (w : ℕ → ℝ) (hw : IsSubmultiplicativeWeight w) :
    (XElem w hw : _root_.PowerSeries ℂ) = _root_.PowerSeries.X :=
  rfl

/-- Norm on `WeightedPowerSeries w hw` given by `weightedL1Norm`. -/
instance instNorm : Norm (WeightedPowerSeries w hw) :=
  ⟨fun f ↦ weightedL1Norm w f.1⟩

theorem norm_def (f : WeightedPowerSeries w hw) : ‖f‖ = weightedL1Norm w f.1 := rfl

/-- `WeightedPowerSeries w hw` is a normed commutative ring under `weightedL1Norm`. -/
instance instNormedCommRing : NormedCommRing (WeightedPowerSeries w hw) where
  toCommRing := inferInstance
  norm := fun f ↦ weightedL1Norm w f.1
  dist := fun f g ↦ weightedL1Norm w (f.1 - g.1)
  dist_self f := by simp
  dist_comm f g := by rw [← neg_sub g.1 f.1, weightedL1Norm_neg]
  dist_triangle f g h := by
    have hsplit : f.1 - h.1 = (f.1 - g.1) + (g.1 - h.1) := by abel
    rw [hsplit]
    exact weightedL1Norm_add_le hw.w_nonneg (f.2.sub hw.w_nonneg g.2) (g.2.sub hw.w_nonneg h.2)
  eq_of_dist_eq_zero {f g} h := Subtype.ext (sub_eq_zero.mp
    ((weightedL1Norm_eq_zero_iff hw.w_pos (f.2.sub hw.w_nonneg g.2)).mp h))
  dist_eq f g := by
    change weightedL1Norm w (f.1 - g.1) = weightedL1Norm w (-f.1 + g.1)
    have hneg : -f.1 + g.1 = -(f.1 - g.1) := by abel
    rw [hneg, weightedL1Norm_neg]
  norm_mul_le f g := weightedL1Norm_mul_le hw f.2 g.2

/-- Unit norm `‖1‖ = 1` in `WeightedPowerSeries w hw`. -/
@[expose]
instance instNormOneClass : NormOneClass (WeightedPowerSeries w hw) where
  norm_one := weightedL1Norm_one hw.w_zero

/-- `WeightedPowerSeries w hw` is a normed `ℂ`-algebra. -/
instance instNormedAlgebra : NormedAlgebra ℂ (WeightedPowerSeries w hw) where
  toAlgebra := inferInstance
  norm_smul_le c f := by
    change weightedL1Norm w (c • f.1) ≤ ‖c‖ * weightedL1Norm w f.1
    rw [weightedL1Norm_smul]

@[simp]
theorem norm_XElem (w : ℕ → ℝ) (hw : IsSubmultiplicativeWeight w) :
    ‖XElem w hw‖ = w 1 :=
  weightedL1Norm_X w

@[simp]
theorem norm_XElem_pow (w : ℕ → ℝ) (hw : IsSubmultiplicativeWeight w) (n : ℕ) :
    ‖XElem w hw ^ n‖ = w n := by
  change weightedL1Norm w ((XElem w hw ^ n : WeightedPowerSeries w hw) : _root_.PowerSeries ℂ) = w n
  have hval : ((XElem w hw ^ n : WeightedPowerSeries w hw) : _root_.PowerSeries ℂ) =
    _root_.PowerSeries.X ^ n :=
    by simp
  rw [hval, weightedL1Norm_X_pow]

/-- `WeightedPowerSeries w hw` is nontrivial since `1 ≠ 0` in `_root_.PowerSeries ℂ`. -/
@[expose]
instance instNontrivial : Nontrivial (WeightedPowerSeries w hw) :=
  ⟨⟨0, 1, fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩⟩

/-- Completeness of the weighted $\ell^1$ Banach algebra `WeightedPowerSeries w hw`. -/
@[expose]
instance instCompleteSpace : CompleteSpace (WeightedPowerSeries w hw) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hcoord : ∀ j : ℕ, CauchySeq fun n ↦ _root_.PowerSeries.coeff j (u n).1 := by
    intro j
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu (ε * w j) (mul_pos hε (hw.w_pos j))
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hd := hN m hm n hn
    rw [dist_eq_norm] at hd ⊢
    have hle : ‖_root_.PowerSeries.coeff j (u m).1 - _root_.PowerSeries.coeff j (u n).1‖ * w j ≤
      ‖u m - u n‖ := by
      change ‖_root_.PowerSeries.coeff j (u m).1 - _root_.PowerSeries.coeff j (u n).1‖ * w j ≤
        weightedL1Norm w ((u m).1 - (u n).1)
      simpa [map_sub] using
        norm_coeff_mul_weight_le hw.w_nonneg ((u m).2.sub hw.w_nonneg (u n).2) j
    exact lt_of_mul_lt_mul_right (lt_of_le_of_lt hle hd) (hw.w_nonneg j)
  choose c hc using fun j ↦ cauchySeq_tendsto_of_complete (hcoord j)
  let f : _root_.PowerSeries ℂ := _root_.PowerSeries.mk c
  have htail : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
      HasWeightedL1 w ((u n).1 - f) ∧ weightedL1Norm w ((u n).1 - f) ≤ ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have hfin : ∀ s : Finset ℕ,
        ∑ j ∈ s, ‖_root_.PowerSeries.coeff j ((u n).1 - f)‖ * w j ≤ ε := by
      intro s
      have htend : Tendsto
          (fun m ↦ ∑ j ∈ s, ‖_root_.PowerSeries.coeff j ((u n).1 - (u m).1)‖ * w j)
          atTop (𝓝 (∑ j ∈ s, ‖_root_.PowerSeries.coeff j ((u n).1 - f)‖ * w j)) := by
        refine tendsto_finsetSum s fun j _ ↦ ?_
        have hsub := (continuous_norm.tendsto _).comp
          ((tendsto_const_nhds (x := _root_.PowerSeries.coeff j (u n).1)).sub (hc j))
        simpa [f, map_sub, _root_.PowerSeries.coeff_mk] using hsub.mul_const (w j)
      refine le_of_tendsto htend ?_
      filter_upwards [eventually_ge_atTop N] with m hm
      have hle_sum : ∑ j ∈ s, ‖_root_.PowerSeries.coeff j ((u n).1 - (u m).1)‖ * w j ≤
          weightedL1Norm w ((u n).1 - (u m).1) :=
        ((u n).2.sub hw.w_nonneg (u m).2).sum_le_tsum s
          (fun k _ ↦ mul_nonneg (norm_nonneg _) (hw.w_nonneg k))
      have hd : weightedL1Norm w ((u n).1 - (u m).1) < ε := by
        simpa [dist_eq_norm, norm_def] using hN n hn m hm
      exact le_trans hle_sum hd.le
    have hsum : HasWeightedL1 w ((u n).1 - f) :=
      summable_of_sum_le (fun j ↦ mul_nonneg (norm_nonneg _) (hw.w_nonneg j)) hfin
    exact ⟨hsum, hsum.tsum_le_of_sum_le hfin⟩
  obtain ⟨N₀, hN₀⟩ := htail 1 one_pos
  have hf_mem : HasWeightedL1 w f := by
    have hEq : f = (u N₀).1 - ((u N₀).1 - f) := by abel
    rw [hEq]
    exact (u N₀).2.sub hw.w_nonneg (hN₀ N₀ le_rfl).1
  refine ⟨⟨f, hf_mem⟩, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := htail (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  change weightedL1Norm w ((u n).1 - f) < ε
  linarith [(hN n hn).2]

/-- Neumann-series invertibility in `WeightedPowerSeries w hw`: every `u` with `‖1 - u‖ < 1`
is a unit. -/
theorem isUnit_of_norm_sub_one_lt_one {u : WeightedPowerSeries w hw} (h : ‖1 - u‖ < 1) :
    IsUnit u := by
  simpa [sub_sub_cancel] using (Units.oneSub (1 - u) h).isUnit

/-- Continuous injective `ℂ`-algebra inclusion `WeightedPowerSeries w₂ hw₂ →ₐ[ℂ]
WeightedPowerSeries w₁ hw₁` induced by `w₁ j ≤ C * w₂ j`. -/
@[expose]
def weightedPowerSeriesIncl {w₁ w₂ : ℕ → ℝ} {C : ℝ}
    (hw₁ : IsSubmultiplicativeWeight w₁) (hw₂ : IsSubmultiplicativeWeight w₂)
    (hle : ∀ j, w₁ j ≤ C * w₂ j) :
    WeightedPowerSeries w₂ hw₂ →ₐ[ℂ] WeightedPowerSeries w₁ hw₁ where
  toFun f := ⟨f.1, f.2.mono_of_le_mul hw₁.w_nonneg hle⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

@[simp]
theorem weightedPowerSeriesIncl_apply_val {w₁ w₂ : ℕ → ℝ} {C : ℝ}
    (hw₁ : IsSubmultiplicativeWeight w₁) (hw₂ : IsSubmultiplicativeWeight w₂)
    (hle : ∀ j, w₁ j ≤ C * w₂ j) (f : WeightedPowerSeries w₂ hw₂) :
    ((weightedPowerSeriesIncl hw₁ hw₂ hle f : WeightedPowerSeries w₁ hw₁) : _root_.PowerSeries ℂ) =
      f.1 :=
  rfl

/-- The monotone inclusion `weightedPowerSeriesIncl` is injective. -/
theorem weightedPowerSeriesIncl_injective {w₁ w₂ : ℕ → ℝ} {C : ℝ}
    (hw₁ : IsSubmultiplicativeWeight w₁) (hw₂ : IsSubmultiplicativeWeight w₂)
    (hle : ∀ j, w₁ j ≤ C * w₂ j) :
    Function.Injective (weightedPowerSeriesIncl hw₁ hw₂ hle) :=
  fun _ _ h ↦ Subtype.ext (congrArg (fun x : WeightedPowerSeries w₁ hw₁ ↦ x.1) h)

/-- Norm bound for the monotone inclusion `weightedPowerSeriesIncl`. -/
theorem norm_weightedPowerSeriesIncl_le {w₁ w₂ : ℕ → ℝ} {C : ℝ}
    (hw₁ : IsSubmultiplicativeWeight w₁) (hw₂ : IsSubmultiplicativeWeight w₂)
    (hle : ∀ j, w₁ j ≤ C * w₂ j) (f : WeightedPowerSeries w₂ hw₂) :
    ‖weightedPowerSeriesIncl hw₁ hw₂ hle f‖ ≤ C * ‖f‖ :=
  weightedL1Norm_le_mul_of_le_mul hw₁.w_nonneg hle f.2

/-- Continuity of the monotone inclusion `weightedPowerSeriesIncl`. -/
theorem continuous_weightedPowerSeriesIncl {w₁ w₂ : ℕ → ℝ} {C : ℝ}
    (hw₁ : IsSubmultiplicativeWeight w₁) (hw₂ : IsSubmultiplicativeWeight w₂)
    (hC : 0 ≤ C) (hle : ∀ j, w₁ j ≤ C * w₂ j) :
    Continuous (weightedPowerSeriesIncl hw₁ hw₂ hle) := by
  refine continuous_iff_continuousAt.mpr fun x ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  refine ⟨ε / (C + 1), div_pos hε (by linarith), fun y hy ↦ ?_⟩
  rw [dist_eq_norm, ← map_sub]
  calc ‖weightedPowerSeriesIncl hw₁ hw₂ hle (y - x)‖
      ≤ C * ‖y - x‖ := norm_weightedPowerSeriesIncl_le hw₁ hw₂ hle (y - x)
    _ ≤ (C + 1) * ‖y - x‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (C + 1) * (ε / (C + 1)) := by
        rw [← dist_eq_norm]; exact mul_lt_mul_of_pos_left hy (by linarith)
    _ = ε := mul_div_cancel₀ ε (by linarith)

/-! ### Fixed-level locality via quasinilpotency of `X` -/

private theorem coeff_val_sum_XElem_pow (g : WeightedPowerSeries w hw) (N k : ℕ) :
    _root_.PowerSeries.coeff k
      (((XElem w hw * ∑ j ∈ Finset.range N,
        _root_.PowerSeries.coeff (j + 1) g.1 • XElem w hw ^ j : WeightedPowerSeries w hw) :
          _root_.PowerSeries ℂ)) =
      if 1 ≤ k ∧ k ≤ N then _root_.PowerSeries.coeff k g.1 else 0 := by
  have hval : ((XElem w hw * ∑ j ∈ Finset.range N,
      _root_.PowerSeries.coeff (j + 1) g.1 • XElem w hw ^ j : WeightedPowerSeries w hw) :
        _root_.PowerSeries ℂ) =
      _root_.PowerSeries.X * ∑ j ∈ Finset.range N,
        _root_.PowerSeries.coeff (j +
          1) g.1 • (_root_.PowerSeries.X : _root_.PowerSeries ℂ) ^ j := by
    simp
  rw [hval]
  cases k with
  | zero => simp [_root_.PowerSeries.coeff_zero_X_mul]
  | succ k =>
    rw [_root_.PowerSeries.coeff_succ_X_mul, map_sum]
    have hterm : ∀ j ∈ Finset.range N,
        _root_.PowerSeries.coeff k
          (_root_.PowerSeries.coeff (j +
            1) g.1 • (_root_.PowerSeries.X : _root_.PowerSeries ℂ) ^ j) =
        if k = j then _root_.PowerSeries.coeff (j + 1) g.1 else 0 := by
      intro j _
      rw [_root_.PowerSeries.coeff_smul, _root_.PowerSeries.coeff_X_pow]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hterm]
    by_cases hk : k < N
    · rw [Finset.sum_eq_single k (fun j _ hj ↦ ite_eq_right hj.symm)
        (fun hk' ↦ (hk' (Finset.mem_range.mpr hk)).elim)]
      simp [Nat.succ_le_of_lt hk]
    · have hzero : ∀ j ∈ Finset.range N,
          (if k = j then _root_.PowerSeries.coeff (j + 1) g.1 else 0) = 0 := fun j hj ↦ by
        simp [show k ≠ j from fun hEq ↦ hk (hEq ▸ Finset.mem_range.mp hj)]
      rw [Finset.sum_eq_zero hzero]
      simp [show ¬ k + 1 ≤ N by omega]

/-- Every element of `WeightedPowerSeries w hw` with nonzero constant term is a unit whenever
`(w m) ^ (1 / m) → 0`. -/
theorem isUnit_of_constantCoeff_ne_zero_of_tendsto_root_zero
    (hroot : Tendsto (fun m : ℕ ↦ (w m) ^ (1 / (m : ℝ))) atTop (𝓝 0))
    {f : WeightedPowerSeries w hw} (hf0 : _root_.PowerSeries.constantCoeff f.1 ≠ 0) :
    IsUnit f := by
  set c : ℂ := _root_.PowerSeries.constantCoeff f.1
  set g : WeightedPowerSeries w hw := c⁻¹ • f - 1
  have hf_eq : f = (algebraMap ℂ (WeightedPowerSeries w hw) c) * (1 + g) := by
    apply Subtype.ext
    change f.1 = _root_.PowerSeries.C c * (1 + (c⁻¹ • f.1 - 1))
    rw [add_sub_cancel]
    ext j
    rw [_root_.PowerSeries.coeff_C_mul, _root_.PowerSeries.coeff_smul, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hf0, one_mul]
  rw [hf_eq]
  refine ((IsUnit.mk0 c hf0).map (algebraMap ℂ (WeightedPowerSeries w hw))).mul ?_
  have hg0 : _root_.PowerSeries.constantCoeff g.1 = 0 := by
    change _root_.PowerSeries.constantCoeff (c⁻¹ • f.1 - 1) = 0
    rw [map_sub, _root_.PowerSeries.constantCoeff_smul, map_one, smul_eq_mul, inv_mul_cancel₀ hf0,
      sub_self]
  have htail_tend : Tendsto
      (fun N : ℕ ↦ ∑' j, ‖_root_.PowerSeries.coeff (j + (N + 1)) g.1‖ * w (j + (N + 1)))
      atTop (𝓝 0) := by
    have h1 := (g.2.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
    have hsub := (tendsto_const_nhds (x := ∑' j, ‖_root_.PowerSeries.coeff j g.1‖ * w j)).sub h1
    rw [sub_self] at hsub
    refine hsub.congr fun N ↦ ?_
    dsimp only [Function.comp_apply]
    linarith [g.2.sum_add_tsum_nat_add (N + 1)]
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htail_tend) (1 / 2) (by norm_num)
  have htail_lt : ∑' j, ‖_root_.PowerSeries.coeff (j + (N + 1)) g.1‖ * w (j + (N + 1)) < 1 / 2 := by
    have hdist := hN N le_rfl
    have hnn : 0 ≤ ∑' j, ‖_root_.PowerSeries.coeff (j + (N + 1)) g.1‖ * w (j + (N + 1)) :=
      tsum_nonneg fun j ↦ mul_nonneg (norm_nonneg _) (hw.w_nonneg _)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hdist
  set q : WeightedPowerSeries w hw :=
    ∑ j ∈ Finset.range N, _root_.PowerSeries.coeff (j + 1) g.1 • XElem w hw ^ j
  set p : WeightedPowerSeries w hw := XElem w hw * q
  set r : WeightedPowerSeries w hw := g - p
  have hr_coeff : ∀ k : ℕ, _root_.PowerSeries.coeff k r.1 =
      if k ≤ N then 0 else _root_.PowerSeries.coeff k g.1 := by
    intro k
    change _root_.PowerSeries.coeff k (g.1 - p.1) = _
    rw [map_sub, coeff_val_sum_XElem_pow g N k]
    cases k with
    | zero => simp [_root_.PowerSeries.coeff_zero_eq_constantCoeff_apply, hg0]
    | succ k => by_cases hk : k + 1 ≤ N <;> simp [hk]
  have hr_norm : ‖r‖ < 1 := by
    have hsplit := r.2.sum_add_tsum_nat_add (N + 1)
    have hhead : ∑ j ∈ Finset.range (N + 1), ‖_root_.PowerSeries.coeff j r.1‖ * w j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        simp [hr_coeff j, Nat.le_of_lt_succ (Finset.mem_range.mp hj)]
    have htail_eq : (∑' j, ‖_root_.PowerSeries.coeff (j + (N + 1)) r.1‖ * w (j + (N + 1))) =
        ∑' j, ‖_root_.PowerSeries.coeff (j + (N + 1)) g.1‖ * w (j + (N + 1)) := by
      congr 1; ext j; simp [hr_coeff (j + (N + 1)), show ¬ j + (N + 1) ≤ N by omega]
    change ∑' j, ‖_root_.PowerSeries.coeff j r.1‖ * w j < 1
    rw [← hsplit, hhead, zero_add, htail_eq]
    linarith
  obtain ⟨u₀, hu₀⟩ := isUnit_of_norm_sub_one_lt_one (u := 1 + r)
    (by simpa [sub_add_eq_sub_sub, norm_neg] using hr_norm)
  set v : WeightedPowerSeries w hw := (↑u₀⁻¹ : WeightedPowerSeries w hw) * q
  set u : WeightedPowerSeries w hw := XElem w hw * v
  have hdecomp : 1 + g = (u₀ : WeightedPowerSeries w hw) * (1 + u) := by
    have hup : (u₀ : WeightedPowerSeries w hw) * u = p := by
      dsimp [u, v, p]
      calc (u₀ : WeightedPowerSeries w hw) * (XElem w hw * (↑u₀⁻¹ * q))
          = XElem w hw * (((u₀ : WeightedPowerSeries w hw) * ↑u₀⁻¹) * q) := by ring
        _ = XElem w hw * q := by simp
    have hgp : 1 + g = (1 + r) + p := by dsimp [r]; abel
    rw [hgp, ← hu₀, mul_add, mul_one, hup]
  rw [hdecomp]
  refine u₀.isUnit.mul ?_
  have hMpos : 0 < ‖v‖ + 1 := by positivity
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hroot) (1 / (‖v‖ + 1)) (one_div_pos.mpr hMpos)
  set m : ℕ := max M 1
  have hm_ne : m ≠ 0 := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hm_ne)
  have hwm_lt : (w m) ^ (1 / (m : ℝ)) < 1 / (‖v‖ + 1) := by
    have hdist := hM m (le_max_left M 1)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg (hw.w_nonneg m) _)] at hdist
  have hbase_lt : (w m) ^ (1 / (m : ℝ)) * ‖v‖ < 1 := by
    calc (w m) ^ (1 / (m : ℝ)) * ‖v‖
        ≤ (w m) ^ (1 / (m : ℝ)) * (‖v‖ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg (hw.w_nonneg m) _)
      _ < (1 / (‖v‖ + 1)) * (‖v‖ + 1) := mul_lt_mul_of_pos_right hwm_lt hMpos
      _ = 1 := one_div_mul_cancel hMpos.ne'
  have hpow_lt : ‖(-u) ^ m‖ < 1 := by
    have hsign : (-u) ^ m = ((-1 : ℂ) ^ m) • u ^ m := by
      rw [neg_pow, Algebra.smul_def, map_pow, map_neg, map_one]
    have h1 : ‖(-u) ^ m‖ = ‖u ^ m‖ := by
      rw [hsign, norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    rw [h1]
    calc ‖u ^ m‖ = ‖XElem w hw ^ m * v ^ m‖ := by rw [mul_pow]
      _ ≤ ‖XElem w hw ^ m‖ * ‖v ^ m‖ := norm_mul_le _ _
      _ ≤ w m * ‖v‖ ^ m := by
          rw [norm_XElem_pow]
          exact mul_le_mul_of_nonneg_left (norm_pow_le' v (Nat.pos_of_ne_zero hm_ne))
            (hw.w_nonneg m)
      _ = ((w m) ^ (1 / (m : ℝ)) * ‖v‖) ^ m := by
          rw [mul_pow, ← Real.rpow_natCast ((w m) ^ (1 / (m : ℝ))) m,
            ← Real.rpow_mul (hw.w_nonneg m), one_div_mul_cancel hm_pos.ne', Real.rpow_one]
      _ < 1 ^ m := pow_lt_pow_left₀ hbase_lt
          (mul_nonneg (Real.rpow_nonneg (hw.w_nonneg m) _) (norm_nonneg v)) hm_ne
      _ = 1 := one_pow m
  have hfactor : (1 + u) * (∑ i ∈ Finset.range m, (-u) ^ i) = 1 - (-u) ^ m := by
    have h' := geom_sum_mul_neg (-u) m
    rw [mul_comm] at h'
    simpa [sub_neg_eq_add] using h'
  have hgeom_unit : IsUnit (1 - (-u) ^ m) := (Units.oneSub ((-u) ^ m) hpow_lt).isUnit
  rw [← hfactor] at hgeom_unit
  exact isUnit_of_mul_isUnit_left hgeom_unit

/-- Every unit in `WeightedPowerSeries w hw` has nonzero constant term. -/
theorem constantCoeff_ne_zero_of_isUnit {f : WeightedPowerSeries w hw} (hf : IsUnit f) :
    _root_.PowerSeries.constantCoeff f.1 ≠ 0 := by
  obtain ⟨u, rfl⟩ := hf
  intro h0
  have hmul : _root_.PowerSeries.constantCoeff ((u : WeightedPowerSeries w hw) * ↑u⁻¹).1 = 0 := by
    change _root_.PowerSeries.constantCoeff (u.1.1 * (↑u⁻¹ : WeightedPowerSeries w hw).1) = 0
    rw [map_mul, h0, zero_mul]
  have hone : _root_.PowerSeries.constantCoeff ((u : WeightedPowerSeries w hw) * ↑u⁻¹).1 = 1 := by
    simp
  exact zero_ne_one (hmul.symm.trans hone)

/-- Characterization of units in `WeightedPowerSeries w hw` when `(w m) ^ (1 / m) → 0`. -/
theorem isUnit_iff_constantCoeff_ne_zero_of_tendsto_root_zero
    (hroot : Tendsto (fun m : ℕ ↦ (w m) ^ (1 / (m : ℝ))) atTop (𝓝 0))
    (f : WeightedPowerSeries w hw) :
    IsUnit f ↔ _root_.PowerSeries.constantCoeff f.1 ≠ 0 :=
  ⟨constantCoeff_ne_zero_of_isUnit, isUnit_of_constantCoeff_ne_zero_of_tendsto_root_zero hroot⟩

/-- Fixed-level locality: `WeightedPowerSeries w hw` is a local ring whenever
`(w m) ^ (1 / m) → 0`. -/
theorem isLocalRing_weightedPowerSeries_of_tendsto_root_zero
    (hroot : Tendsto (fun m : ℕ ↦ (w m) ^ (1 / (m : ℝ))) atTop (𝓝 0)) :
    IsLocalRing (WeightedPowerSeries w hw) := by
  refine IsLocalRing.of_nonunits_add fun {a b} ha hb ↦ ?_
  rw [mem_nonunits_iff, isUnit_iff_constantCoeff_ne_zero_of_tendsto_root_zero hroot, not_not]
    at ha hb ⊢
  change _root_.PowerSeries.constantCoeff (a.1 + b.1) = 0
  rw [map_add, ha, hb, add_zero]

/-- Under `(w m) ^ (1 / m) → 0`, the maximal ideal of `WeightedPowerSeries w hw` consists
precisely of the power series with zero constant term. -/
theorem mem_maximalIdeal_weightedPowerSeries_iff
    (hroot : Tendsto (fun m : ℕ ↦ (w m) ^ (1 / (m : ℝ))) atTop (𝓝 0))
    (f : WeightedPowerSeries w hw) :
    let _ : IsLocalRing (WeightedPowerSeries w hw) :=
      isLocalRing_weightedPowerSeries_of_tendsto_root_zero hroot
    f ∈ IsLocalRing.maximalIdeal (WeightedPowerSeries w hw) ↔
      _root_.PowerSeries.constantCoeff f.1 = 0 := by
  intro _
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    isUnit_iff_constantCoeff_ne_zero_of_tendsto_root_zero hroot, not_not]

end WeightedPowerSeries

end WeightedL1

/-! ### Inductive and projective limit subalgebras and DVR structure -/

section InductiveAndProjective

variable {w : ℝ → ℕ → ℝ} {S : ℝ}

/-- The inductive limit subalgebra `A_{\check h} = ⋃_{k ∈ (h, S)} A_k` inside `_root_.PowerSeries ℂ`
for a monotone increasing family of submultiplicative weights on `(0, S)` and `h ∈ [0, S)`. -/
@[expose]
def inductiveWeightedSubalgebra (w : ℝ → ℕ → ℝ) (S : ℝ)
    (hw : ∀ k ∈ Set.Ioo 0 S, IsSubmultiplicativeWeight (w k))
    (hmono : ∀ a b, 0 < a → a ≤ b → b < S → ∀ j, w a j ≤ w b j)
    (h : ℝ) (hh : h ∈ Set.Ico 0 S) :
    Subalgebra ℂ (_root_.PowerSeries ℂ) where
  carrier := {f | ∃ k ∈ Set.Ioo h S, HasWeightedL1 (w k) f}
  mul_mem' {f g} hf hg := by
    obtain ⟨k₁, hk₁, hf₁⟩ := hf
    obtain ⟨k₂, hk₂, hg₂⟩ := hg
    set k := min k₁ k₂
    have hk : k ∈ Set.Ioo h S := ⟨lt_min hk₁.1 hk₂.1, lt_of_le_of_lt (min_le_left _ _) hk₁.2⟩
    have hk0 : k ∈ Set.Ioo 0 S := ⟨lt_of_le_of_lt hh.1 hk.1, hk.2⟩
    have hf_k := hf₁.mono_of_le_mul (hw k hk0).w_nonneg (C := 1) (fun j ↦ by
      simpa using hmono k k₁ hk0.1 (min_le_left _ _) hk₁.2 j)
    have hg_k := hg₂.mono_of_le_mul (hw k hk0).w_nonneg (C := 1) (fun j ↦ by
      simpa using hmono k k₂ hk0.1 (min_le_right _ _) hk₂.2 j)
    exact ⟨k, hk, hf_k.mul (hw k hk0) hg_k⟩
  one_mem' := ⟨(h + S) / 2, ⟨by linarith [hh.2], by linarith [hh.2]⟩, hasWeightedL1_one _⟩
  add_mem' {f g} hf hg := by
    obtain ⟨k₁, hk₁, hf₁⟩ := hf
    obtain ⟨k₂, hk₂, hg₂⟩ := hg
    set k := min k₁ k₂
    have hk : k ∈ Set.Ioo h S := ⟨lt_min hk₁.1 hk₂.1, lt_of_le_of_lt (min_le_left _ _) hk₁.2⟩
    have hk0 : k ∈ Set.Ioo 0 S := ⟨lt_of_le_of_lt hh.1 hk.1, hk.2⟩
    have hf_k := hf₁.mono_of_le_mul (hw k hk0).w_nonneg (C := 1) (fun j ↦ by
      simpa using hmono k k₁ hk0.1 (min_le_left _ _) hk₁.2 j)
    have hg_k := hg₂.mono_of_le_mul (hw k hk0).w_nonneg (C := 1) (fun j ↦ by
      simpa using hmono k k₂ hk0.1 (min_le_right _ _) hk₂.2 j)
    exact ⟨k, hk, hf_k.add (hw k hk0).w_nonneg hg_k⟩
  zero_mem' := ⟨(h + S) / 2, ⟨by linarith [hh.2], by linarith [hh.2]⟩, hasWeightedL1_zero _⟩
  algebraMap_mem' c :=
    ⟨(h + S) / 2, ⟨by linarith [hh.2], by linarith [hh.2]⟩, hasWeightedL1_C _ c⟩

theorem mem_inductiveWeightedSubalgebra_iff
    {hw : ∀ k ∈ Set.Ioo 0 S, IsSubmultiplicativeWeight (w k)}
    {hmono : ∀ a b, 0 < a → a ≤ b → b < S → ∀ j, w a j ≤ w b j}
    {h : ℝ} {hh : h ∈ Set.Ico 0 S} {f : _root_.PowerSeries ℂ} :
    f ∈ inductiveWeightedSubalgebra w S hw hmono h hh ↔
      ∃ k ∈ Set.Ioo h S, HasWeightedL1 (w k) f :=
  Iff.rfl

/-- The projective limit Fréchet subalgebra `A_{\hat h} = ⋂_{k ∈ (0, h)} A_k` inside
`_root_.PowerSeries ℂ` for `h ∈ (0, S]`. -/
@[expose]
def projectiveWeightedSubalgebra (w : ℝ → ℕ → ℝ) (S : ℝ)
    (hw : ∀ k ∈ Set.Ioo 0 S, IsSubmultiplicativeWeight (w k))
    (h : ℝ) (hh : h ∈ Set.Ioc 0 S) :
    Subalgebra ℂ (_root_.PowerSeries ℂ) where
  carrier := {f | ∀ k ∈ Set.Ioo 0 h, HasWeightedL1 (w k) f}
  mul_mem' hf hg k hk :=
    (hf k hk).mul (hw k ⟨hk.1, lt_of_lt_of_le hk.2 hh.2⟩) (hg k hk)
  one_mem' k _ := hasWeightedL1_one (w k)
  add_mem' hf hg k hk :=
    (hf k hk).add (hw k ⟨hk.1, lt_of_lt_of_le hk.2 hh.2⟩).w_nonneg (hg k hk)
  zero_mem' k _ := hasWeightedL1_zero (w k)
  algebraMap_mem' c k _ := hasWeightedL1_C (w k) c

theorem mem_projectiveWeightedSubalgebra_iff
    {hw : ∀ k ∈ Set.Ioo 0 S, IsSubmultiplicativeWeight (w k)}
    {h : ℝ} {hh : h ∈ Set.Ioc 0 S} {f : _root_.PowerSeries ℂ} :
    f ∈ projectiveWeightedSubalgebra w S hw h hh ↔
      ∀ k ∈ Set.Ioo 0 h, HasWeightedL1 (w k) f :=
  Iff.rfl

/-- For `h ∈ (0, S)`, the inductive subalgebra `A_{\check h}` is contained in the projective
subalgebra `A_{\hat h}`. -/
theorem inductiveWeightedSubalgebra_le_projectiveWeightedSubalgebra
    (hw : ∀ k ∈ Set.Ioo 0 S, IsSubmultiplicativeWeight (w k))
    (hmono : ∀ a b, 0 < a → a ≤ b → b < S → ∀ j, w a j ≤ w b j)
    {h : ℝ} (hh : h ∈ Set.Ioo 0 S) :
    inductiveWeightedSubalgebra w S hw hmono h ⟨hh.1.le, hh.2⟩ ≤
      projectiveWeightedSubalgebra w S hw h ⟨hh.1, hh.2.le⟩ := by
  intro f hf k hk
  obtain ⟨k', hk', hf'⟩ := hf
  have hk0 : k ∈ Set.Ioo 0 S := ⟨hk.1, lt_trans hk.2 hh.2⟩
  exact hf'.mono_of_le_mul (hw k hk0).w_nonneg (C := 1) (fun j ↦ by
    simpa using hmono k k' hk.1 (le_of_lt (lt_trans hk.2 hk'.1)) hk'.2 j)

section InductiveDVR

variable {hw : ∀ k ∈ Set.Ioo 0 S, IsSubmultiplicativeWeight (w k)}
  {hmono : ∀ a b, 0 < a → a ≤ b → b < S → ∀ j, w a j ≤ w b j}
  {h : ℝ} {hh : h ∈ Set.Ico 0 S}

/-- The indeterminate `X` as an element of `inductiveWeightedSubalgebra`. -/
@[expose]
def inductiveXElem
    (hw : ∀ k ∈ Set.Ioo 0 S, IsSubmultiplicativeWeight (w k))
    (hmono : ∀ a b, 0 < a → a ≤ b → b < S → ∀ j, w a j ≤ w b j)
    (h : ℝ) (hh : h ∈ Set.Ico 0 S) :
    inductiveWeightedSubalgebra w S hw hmono h hh :=
  ⟨_root_.PowerSeries.X, ⟨(h + S) / 2, ⟨by linarith [hh.2], by linarith [hh.2]⟩, hasWeightedL1_X _⟩⟩

@[simp]
theorem inductiveXElem_val :
    ((inductiveXElem hw hmono h hh :
      inductiveWeightedSubalgebra w S hw hmono h hh) : _root_.PowerSeries ℂ) =
        _root_.PowerSeries.X :=
  rfl

/-- Every element of `inductiveWeightedSubalgebra` with nonzero constant term is a unit when
each level satisfies `(w k m) ^ (1 / m) → 0`. -/
theorem isUnit_inductiveWeightedSubalgebra_of_constantCoeff_ne_zero
    (hroot : ∀ k ∈ Set.Ioo h S, Tendsto (fun m : ℕ ↦ (w k m) ^ (1 / (m : ℝ))) atTop (𝓝 0))
    {f : inductiveWeightedSubalgebra w S hw hmono h hh}
    (hf0 : _root_.PowerSeries.constantCoeff f.1 ≠ 0) :
    IsUnit f := by
  obtain ⟨k, hk, hfk⟩ := f.2
  have hk0 : k ∈ Set.Ioo 0 S := ⟨lt_of_le_of_lt hh.1 hk.1, hk.2⟩
  let fk : WeightedPowerSeries (w k) (hw k hk0) := ⟨f.1, hfk⟩
  obtain ⟨u, hu⟩ :=
    WeightedPowerSeries.isUnit_of_constantCoeff_ne_zero_of_tendsto_root_zero (f := fk)
      (hroot k hk) hf0
  let uinv : WeightedPowerSeries (w k) (hw k hk0) := ↑u⁻¹
  let g : inductiveWeightedSubalgebra w S hw hmono h hh := ⟨uinv.1, ⟨k, hk, uinv.2⟩⟩
  refine isUnit_iff_exists_inv.mpr ⟨g, Subtype.ext ?_⟩
  have hval : (u : WeightedPowerSeries (w k) (hw k hk0)).1 * uinv.1 = 1 :=
    congrArg Subtype.val u.mul_inv
  have hfu : (u : WeightedPowerSeries (w k) (hw k hk0)).1 = f.1 := congrArg Subtype.val hu
  change f.1 * uinv.1 = 1
  exact hfu ▸ hval

/-- Characterization of units in `inductiveWeightedSubalgebra` under levelwise root decay. -/
theorem isUnit_inductiveWeightedSubalgebra_iff
    (hroot : ∀ k ∈ Set.Ioo h S, Tendsto (fun m : ℕ ↦ (w k m) ^ (1 / (m : ℝ))) atTop (𝓝 0))
    (f : inductiveWeightedSubalgebra w S hw hmono h hh) :
    IsUnit f ↔ _root_.PowerSeries.constantCoeff f.1 ≠ 0 := by
  refine ⟨?_, isUnit_inductiveWeightedSubalgebra_of_constantCoeff_ne_zero hroot⟩
  rintro ⟨u, rfl⟩ h0
  have hmul : _root_.PowerSeries.constantCoeff
      ((u : inductiveWeightedSubalgebra w S hw hmono h hh) * ↑u⁻¹).1 = 0 := by
    change _root_.PowerSeries.constantCoeff
      (u.1.1 * (↑u⁻¹ : inductiveWeightedSubalgebra w S hw hmono h hh).1) = 0
    rw [map_mul, h0, zero_mul]
  have hone : _root_.PowerSeries.constantCoeff
      ((u : inductiveWeightedSubalgebra w S hw hmono h hh) * ↑u⁻¹).1 = 1 := by simp
  exact zero_ne_one (hmul.symm.trans hone)

/-- `inductiveWeightedSubalgebra` is a local ring when each level satisfies
`(w k m) ^ (1 / m) → 0`. -/
theorem isLocalRing_inductiveWeightedSubalgebra
    (hw : ∀ k ∈ Set.Ioo 0 S, IsSubmultiplicativeWeight (w k))
    (hmono : ∀ a b, 0 < a → a ≤ b → b < S → ∀ j, w a j ≤ w b j)
    {h : ℝ} (hh : h ∈ Set.Ico 0 S)
    (hroot : ∀ k ∈ Set.Ioo h S, Tendsto (fun m : ℕ ↦ (w k m) ^ (1 / (m : ℝ))) atTop (𝓝 0)) :
    IsLocalRing (inductiveWeightedSubalgebra w S hw hmono h hh) := by
  have : Nontrivial (inductiveWeightedSubalgebra w S hw hmono h hh) :=
    ⟨⟨0, 1, fun hEq ↦ zero_ne_one (congrArg Subtype.val hEq)⟩⟩
  refine IsLocalRing.of_nonunits_add fun {a b} ha hb ↦ ?_
  rw [mem_nonunits_iff, isUnit_inductiveWeightedSubalgebra_iff hroot, not_not] at ha hb ⊢
  change _root_.PowerSeries.constantCoeff (a.1 + b.1) = 0
  rw [map_add, ha, hb, add_zero]

/-- Characterization of the maximal ideal of `inductiveWeightedSubalgebra` as power series with
zero constant term. -/
theorem mem_maximalIdeal_inductiveWeightedSubalgebra_iff
    (hroot : ∀ k ∈ Set.Ioo h S, Tendsto (fun m : ℕ ↦ (w k m) ^ (1 / (m : ℝ))) atTop (𝓝 0))
    (f : inductiveWeightedSubalgebra w S hw hmono h hh) :
    let _ : IsLocalRing (inductiveWeightedSubalgebra w S hw hmono h hh) :=
      isLocalRing_inductiveWeightedSubalgebra hw hmono hh hroot
    f ∈ IsLocalRing.maximalIdeal (inductiveWeightedSubalgebra w S hw hmono h hh) ↔
      _root_.PowerSeries.constantCoeff f.1 = 0 := by
  intro _
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    isUnit_inductiveWeightedSubalgebra_iff hroot, not_not]

/-- Shift-division by `X` in `inductiveWeightedSubalgebra`: under the shift domination condition
`w a j ≤ C * w b (j + 1)` for `h < a < b < S`, every element with zero constant term is divisible
by `X` inside the inductive subalgebra. -/
theorem exists_eq_X_mul_inductiveWeightedSubalgebra
    (hshift : ∀ a b, h < a → a < b → b < S → ∃ C > 0, ∀ j, w a j ≤ C * w b (j + 1))
    {f : inductiveWeightedSubalgebra w S hw hmono h hh}
    (hf0 : _root_.PowerSeries.constantCoeff f.1 = 0) :
    ∃ g : inductiveWeightedSubalgebra w S hw hmono h hh, f = inductiveXElem hw hmono h hh * g := by
  obtain ⟨b, hb, hfb⟩ := f.2
  set a : ℝ := (h + b) / 2
  have ha_gt : h < a := by dsimp [a]; linarith [hb.1]
  have ha_lt : a < b := by dsimp [a]; linarith [hb.1]
  have ha0 : a ∈ Set.Ioo 0 S := ⟨lt_of_le_of_lt hh.1 ha_gt, lt_trans ha_lt hb.2⟩
  obtain ⟨C, _, hCle⟩ := hshift a b ha_gt ha_lt hb.2
  let g0 : _root_.PowerSeries ℂ :=
    _root_.PowerSeries.mk fun j ↦ _root_.PowerSeries.coeff (j + 1) f.1
  have hg_mem : HasWeightedL1 (w a) g0 := by
    have hshift_sum : Summable fun j ↦ ‖_root_.PowerSeries.coeff (j + 1) f.1‖ * w b (j + 1) :=
      (summable_nat_add_iff 1).mpr hfb
    refine Summable.of_nonneg_of_le
      (fun j ↦ mul_nonneg (norm_nonneg _) ((hw a ha0).w_nonneg j)) (fun j ↦ ?_)
      (hshift_sum.mul_left C)
    calc ‖_root_.PowerSeries.coeff j g0‖ * w a j
        = ‖_root_.PowerSeries.coeff (j + 1) f.1‖ * w a j := by rw [_root_.PowerSeries.coeff_mk]
      _ ≤ ‖_root_.PowerSeries.coeff (j + 1) f.1‖ * (C * w b (j + 1)) :=
          mul_le_mul_of_nonneg_left (hCle j) (norm_nonneg _)
      _ = C * (‖_root_.PowerSeries.coeff (j + 1) f.1‖ * w b (j + 1)) := by ring
  refine ⟨⟨g0, ⟨a, ⟨ha_gt, lt_trans ha_lt hb.2⟩, hg_mem⟩⟩, Subtype.ext ?_⟩
  change f.1 = _root_.PowerSeries.X * g0
  ext n
  cases n with
  | zero => rw [_root_.PowerSeries.coeff_zero_X_mul,
    _root_.PowerSeries.coeff_zero_eq_constantCoeff_apply, hf0]
  | succ n => rw [_root_.PowerSeries.coeff_succ_X_mul, _root_.PowerSeries.coeff_mk]

/-- The indeterminate `X` is irreducible in `inductiveWeightedSubalgebra` under levelwise root
decay. -/
theorem irreducible_X_inductiveWeightedSubalgebra
    (hroot : ∀ k ∈ Set.Ioo h S, Tendsto (fun m : ℕ ↦ (w k m) ^ (1 / (m : ℝ))) atTop (𝓝 0)) :
    Irreducible (inductiveXElem hw hmono h hh) := by
  refine ⟨by rw [isUnit_inductiveWeightedSubalgebra_iff hroot]; simp, fun {a b} hab ↦ ?_⟩
  have hconst_ne : ∀ {p : _root_.PowerSeries ℂ}, IsUnit p →
    _root_.PowerSeries.constantCoeff p ≠ 0 := by
    rintro p ⟨u, rfl⟩ hp0
    have hmul :
        _root_.PowerSeries.constantCoeff
          ((u : _root_.PowerSeries ℂ) * (↑u⁻¹ : _root_.PowerSeries ℂ)) = 0 := by
      rw [map_mul, hp0, zero_mul]
    have hone :
        _root_.PowerSeries.constantCoeff
          ((u : _root_.PowerSeries ℂ) * (↑u⁻¹ : _root_.PowerSeries ℂ)) = 1 := by
      simp
    exact zero_ne_one (hmul.symm.trans hone)
  rcases _root_.PowerSeries.irreducible_X.isUnit_or_isUnit (congrArg Subtype.val hab) with ha | hb
  · exact Or.inl ((isUnit_inductiveWeightedSubalgebra_iff hroot a).mpr (hconst_ne ha))
  · exact Or.inr ((isUnit_inductiveWeightedSubalgebra_iff hroot b).mpr (hconst_ne hb))

/-- Every nonzero element of `inductiveWeightedSubalgebra` factors as `X ^ n * u` with
`n = f.1.order.toNat` and `u` a unit in the inductive subalgebra. -/
theorem exists_eq_X_pow_mul_unit_inductiveWeightedSubalgebra
    (hroot : ∀ k ∈ Set.Ioo h S, Tendsto (fun m : ℕ ↦ (w k m) ^ (1 / (m : ℝ))) atTop (𝓝 0))
    (hshift : ∀ a b, h < a → a < b → b < S → ∃ C > 0, ∀ j, w a j ≤ C * w b (j + 1))
    {f : inductiveWeightedSubalgebra w S hw hmono h hh} (hf : f ≠ 0) :
    ∃ u : (inductiveWeightedSubalgebra w S hw hmono h hh)ˣ,
      f = inductiveXElem hw hmono h hh ^ f.1.order.toNat * u := by
  have haux : ∀ n : ℕ, ∀ x : inductiveWeightedSubalgebra w S hw hmono h hh,
      x ≠ 0 → x.1.order = n →
      ∃ u : (inductiveWeightedSubalgebra w S hw hmono h hh)ˣ,
        x = inductiveXElem hw hmono h hh ^ n * u := by
    intro n
    induction n with
    | zero =>
      intro x _ hxord
      have hx0 : _root_.PowerSeries.constantCoeff x.1 ≠ 0 := fun h0 ↦ by
        have hne := _root_.PowerSeries.order_ne_zero_iff_constCoeff_eq_zero.mpr h0
        simp [hxord] at hne
      obtain ⟨u, hu⟩ := isUnit_inductiveWeightedSubalgebra_of_constantCoeff_ne_zero hroot hx0
      exact ⟨u, by simpa using hu.symm⟩
    | succ n ih =>
      intro x hx hxord
      have hx0 : _root_.PowerSeries.constantCoeff x.1 = 0 := by
        rw [← _root_.PowerSeries.order_ne_zero_iff_constCoeff_eq_zero, hxord]
        exact_mod_cast Nat.succ_ne_zero n
      obtain ⟨y, hxy⟩ := exists_eq_X_mul_inductiveWeightedSubalgebra hshift hx0
      have hy : y ≠ 0 := fun hy0 ↦ hx (by rw [hxy, hy0, mul_zero])
      have hyord : y.1.order = n := by
        have hval : x.1 = _root_.PowerSeries.X * y.1 := congrArg Subtype.val hxy
        have hord_mul : x.1.order = 1 + y.1.order := by
          rw [hval, _root_.PowerSeries.order_mul, _root_.PowerSeries.order_X]
        rw [hxord] at hord_mul
        have h1 : (1 : ℕ∞) + (n : ℕ∞) = 1 + y.1.order := by
          simpa [Nat.cast_add, Nat.cast_one, add_comm] using hord_mul
        exact (WithTop.add_left_cancel (by simp : (1 : ℕ∞) ≠ ⊤) h1).symm
      obtain ⟨u, hu⟩ := ih y hy hyord
      exact ⟨u, by rw [hxy, hu, pow_succ', mul_assoc]⟩
  exact haux f.1.order.toNat f hf
    (_root_.PowerSeries.coe_toNat_order (fun h0 ↦ hf (Subtype.ext h0))).symm

/-- Genuine Mathlib discrete valuation ring structure on `inductiveWeightedSubalgebra` for every
`h ∈ [0, S)` under levelwise root decay and shift domination. -/
theorem isDiscreteValuationRing_inductiveWeightedSubalgebra
    (hw : ∀ k ∈ Set.Ioo 0 S, IsSubmultiplicativeWeight (w k))
    (hmono : ∀ a b, 0 < a → a ≤ b → b < S → ∀ j, w a j ≤ w b j)
    {h : ℝ} (hh : h ∈ Set.Ico 0 S)
    (hroot : ∀ k ∈ Set.Ioo h S, Tendsto (fun m : ℕ ↦ (w k m) ^ (1 / (m : ℝ))) atTop (𝓝 0))
    (hshift : ∀ a b, h < a → a < b → b < S → ∃ C > 0, ∀ j, w a j ≤ C * w b (j + 1)) :
    IsDiscreteValuationRing (inductiveWeightedSubalgebra w S hw hmono h hh) := by
  refine IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization ?_
  refine ⟨inductiveXElem hw hmono h hh, irreducible_X_inductiveWeightedSubalgebra hroot, ?_⟩
  intro x hx
  obtain ⟨u, hu⟩ := exists_eq_X_pow_mul_unit_inductiveWeightedSubalgebra hroot hshift hx
  exact ⟨x.1.order.toNat, ⟨u, hu.symm⟩⟩

end InductiveDVR

end InductiveAndProjective

/-! ### Weighted $\ell^2$ space and nuclear $\ell^2 \to \ell^1$ Cauchy–Schwarz embedding -/

section WeightedL2

/-- A complex formal power series `f` belongs to the weighted $\ell^2$ space for `w` if
`∑_j ‖coeff j f‖ ^ 2 * w j` is summable. -/
@[expose]
def HasWeightedL2 (w : ℕ → ℝ) (f : _root_.PowerSeries ℂ) : Prop :=
  Summable fun j ↦ ‖_root_.PowerSeries.coeff j f‖ ^ 2 * w j

theorem hasWeightedL2_def (w : ℕ → ℝ) (f : _root_.PowerSeries ℂ) :
    HasWeightedL2 w f ↔ Summable fun j ↦ ‖_root_.PowerSeries.coeff j f‖ ^ 2 * w j :=
  Iff.rfl

/-- Squared weighted $\ell^2$ norm `∑' j, ‖coeff j f‖ ^ 2 * w j`. -/
@[expose]
def weightedL2NormSq (w : ℕ → ℝ) (f : _root_.PowerSeries ℂ) : ℝ :=
  ∑' j, ‖_root_.PowerSeries.coeff j f‖ ^ 2 * w j

theorem weightedL2NormSq_def (w : ℕ → ℝ) (f : _root_.PowerSeries ℂ) :
    weightedL2NormSq w f = ∑' j, ‖_root_.PowerSeries.coeff j f‖ ^ 2 * w j :=
  rfl

/-- Nonnegativity of `weightedL2NormSq` for nonnegative weights. -/
theorem weightedL2NormSq_nonneg {w : ℕ → ℝ} (hw : ∀ j, 0 ≤ w j) (f : _root_.PowerSeries ℂ) :
    0 ≤ weightedL2NormSq w f :=
  tsum_nonneg fun j ↦ mul_nonneg (sq_nonneg _) (hw j)

@[simp]
theorem hasWeightedL2_zero (w : ℕ → ℝ) : HasWeightedL2 w 0 := by
  simp [HasWeightedL2]

@[simp]
theorem weightedL2NormSq_zero (w : ℕ → ℝ) : weightedL2NormSq w 0 = 0 := by
  simp [weightedL2NormSq]

/-- Definiteness of `weightedL2NormSq` for strictly positive weights on summable series. -/
theorem weightedL2NormSq_eq_zero_iff {w : ℕ → ℝ} (hw : ∀ j, 0 < w j) {f : _root_.PowerSeries ℂ}
    (hf : HasWeightedL2 w f) : weightedL2NormSq w f = 0 ↔ f = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ weightedL2NormSq_zero w⟩
  ext j
  have hle := hf.le_tsum j (fun k _ ↦ mul_nonneg (sq_nonneg _) (hw k).le)
  have h0 : ‖_root_.PowerSeries.coeff j f‖ ^ 2 * w j = 0 :=
    le_antisymm (h ▸ hle) (mul_nonneg (sq_nonneg _) (hw j).le)
  simpa using norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp h0).resolve_right (hw j).ne'))

/-- Scaling law for `HasWeightedL2`. -/
theorem HasWeightedL2.smul {w : ℕ → ℝ} {f : _root_.PowerSeries ℂ} (c : ℂ) (hf : HasWeightedL2 w f) :
    HasWeightedL2 w (c • f) := by
  have h : (fun j ↦ ‖_root_.PowerSeries.coeff j (c • f)‖ ^ 2 * w j) =
      fun j ↦ ‖c‖ ^ 2 * (‖_root_.PowerSeries.coeff j f‖ ^ 2 * w j) := by
    ext j; rw [_root_.PowerSeries.coeff_smul, smul_eq_mul, norm_mul, mul_pow, mul_assoc]
  rw [HasWeightedL2, h]
  exact hf.mul_left (‖c‖ ^ 2)

@[simp]
theorem weightedL2NormSq_smul (w : ℕ → ℝ) (c : ℂ) (f : _root_.PowerSeries ℂ) :
    weightedL2NormSq w (c • f) = ‖c‖ ^ 2 * weightedL2NormSq w f := by
  rw [weightedL2NormSq, weightedL2NormSq, ← tsum_mul_left]
  congr 1; ext j
  rw [_root_.PowerSeries.coeff_smul, smul_eq_mul, norm_mul, mul_pow, mul_assoc]

private theorem weightedL1_and_cauchy_schwarz {w₁ w₂ : ℕ → ℝ}
    (hw₁ : ∀ j, 0 < w₁ j) (hw₂ : ∀ j, 0 ≤ w₂ j)
    (hsum : Summable fun j ↦ w₂ j ^ 2 / w₁ j)
    {f : _root_.PowerSeries ℂ} (hf : HasWeightedL2 w₁ f) :
    HasWeightedL1 w₂ f ∧
      weightedL1Norm w₂ f ≤
        Real.sqrt (∑' j, w₂ j ^ 2 / w₁ j) * Real.sqrt (weightedL2NormSq w₁ f) := by
  let a : ℕ → ℝ := fun j ↦ w₂ j / Real.sqrt (w₁ j)
  let b : ℕ → ℝ := fun j ↦ ‖_root_.PowerSeries.coeff j f‖ * Real.sqrt (w₁ j)
  have ha : ∀ j, 0 ≤ a j := fun j ↦ div_nonneg (hw₂ j) (Real.sqrt_nonneg _)
  have hb : ∀ j, 0 ≤ b j := fun j ↦ mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  have ha_sq : (fun j ↦ a j ^ (2 : ℝ)) = fun j ↦ w₂ j ^ 2 / w₁ j := by
    ext j; rw [Real.rpow_two]; dsimp [a]; rw [div_pow, Real.sq_sqrt (hw₁ j).le]
  have hb_sq : (fun j ↦ b j ^ (2 : ℝ)) = fun j ↦ ‖_root_.PowerSeries.coeff j f‖ ^ 2 * w₁ j := by
    ext j; rw [Real.rpow_two]; dsimp [b]; rw [mul_pow, Real.sq_sqrt (hw₁ j).le]
  have hab : (fun j ↦ a j * b j) = fun j ↦ ‖_root_.PowerSeries.coeff j f‖ * w₂ j := by
    ext j; dsimp [a, b]
    have hsq_ne : Real.sqrt (w₁ j) ≠ 0 := (Real.sqrt_pos.mpr (hw₁ j)).ne'
    field_simp [hsq_ne]
  have hcs := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg
    Real.HolderConjugate.two_two ha hb (ha_sq.symm ▸ hsum) (hb_sq.symm ▸ hf)
  refine ⟨by rw [HasWeightedL1, ← hab]; exact hcs.1, ?_⟩
  rw [weightedL1Norm, weightedL2NormSq, ← hab, ← ha_sq, ← hb_sq,
    Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  simpa [one_div] using hcs.2

/-- Nuclear $\ell^2 \to \ell^1$ embedding: if `∑_j w₂ j ^ 2 / w₁ j < ∞`, then every weighted
$\ell^2$ series for `w₁` belongs to the weighted $\ell^1$ space for `w₂`. -/
theorem hasWeightedL1_of_hasWeightedL2 {w₁ w₂ : ℕ → ℝ}
    (hw₁ : ∀ j, 0 < w₁ j) (hw₂ : ∀ j, 0 ≤ w₂ j)
    (hsum : Summable fun j ↦ w₂ j ^ 2 / w₁ j)
    {f : _root_.PowerSeries ℂ} (hf : HasWeightedL2 w₁ f) :
    HasWeightedL1 w₂ f :=
  (weightedL1_and_cauchy_schwarz hw₁ hw₂ hsum hf).1

/-- Quantitative Cauchy–Schwarz bound for the nuclear $\ell^2 \to \ell^1$ embedding:
`‖f‖_{w₂, 1} ≤ √(∑_j w₂ j ^ 2 / w₁ j) * √(‖f‖_{w₁, 2} ^ 2)`. -/
theorem weightedL1Norm_le_sqrt_mul_sqrt_weightedL2NormSq {w₁ w₂ : ℕ → ℝ}
    (hw₁ : ∀ j, 0 < w₁ j) (hw₂ : ∀ j, 0 ≤ w₂ j)
    (hsum : Summable fun j ↦ w₂ j ^ 2 / w₁ j)
    {f : _root_.PowerSeries ℂ} (hf : HasWeightedL2 w₁ f) :
    weightedL1Norm w₂ f ≤
      Real.sqrt (∑' j, w₂ j ^ 2 / w₁ j) * Real.sqrt (weightedL2NormSq w₁ f) :=
  (weightedL1_and_cauchy_schwarz hw₁ hw₂ hsum hf).2

end WeightedL2

/-! ### Concrete witnesses: factorial DVR family and Wiener algebra counterexample -/

section Witnesses

/-- The factorial weight family `w(h, j) = h ^ j / j!` of exponential-type formal power series. -/
@[expose]
def factorialWeight (h : ℝ) (j : ℕ) : ℝ :=
  h ^ j / (j.factorial : ℝ)

theorem factorialWeight_def (h : ℝ) (j : ℕ) :
    factorialWeight h j = h ^ j / (j.factorial : ℝ) :=
  rfl

/-- For every `h > 0`, `factorialWeight h` is a submultiplicative positive weight sequence. -/
theorem isSubmultiplicativeWeight_factorialWeight {h : ℝ} (hh : 0 < h) :
    IsSubmultiplicativeWeight (factorialWeight h) := by
  refine ⟨by simp [factorialWeight], fun j ↦ div_pos (pow_pos hh j) (by positivity), fun i j ↦ ?_⟩
  simp only [factorialWeight]
  rw [pow_add, div_mul_div_comm]
  refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
  exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos (i + j))
    (Nat.factorial_mul_factorial_dvd_factorial_add i j)

/-- Monotonicity of `factorialWeight` in the parameter `h`. -/
theorem factorialWeight_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (j : ℕ) :
    factorialWeight a j ≤ factorialWeight b j :=
  div_le_div_of_nonneg_right (pow_le_pow_left₀ ha.le hab j) (by positivity)

/-- Root decay `(h ^ m / m!) ^ (1 / m) → 0` for `factorialWeight h` (`h > 0`). -/
theorem tendsto_rpow_inv_factorialWeight_zero {h : ℝ} (hh : 0 < h) :
    Tendsto (fun m : ℕ ↦ (factorialWeight h m) ^ (1 / (m : ℝ))) atTop (𝓝 0) := by
  refine tendsto_rpow_inv_zero_of_tendsto_weightRatio_zero
    (isSubmultiplicativeWeight_factorialWeight hh) ?_
  have hrat : weightRatio (factorialWeight h) = fun j : ℕ ↦ h / ((j : ℝ) + 1) := by
    ext j
    rw [weightRatio, factorialWeight, factorialWeight, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one, pow_succ]
    have hjf : (j.factorial : ℝ) ≠ 0 := by positivity
    have hj1 : ((j : ℝ) + 1) ≠ 0 := by positivity
    have hpow : h ^ j ≠ 0 := (pow_pos hh j).ne'
    field_simp [hjf, hj1, hpow]
  rw [hrat]
  simpa [Function.comp_def, Nat.cast_add, Nat.cast_one] using
    (tendsto_const_div_atTop_nhds_zero_nat h).comp (tendsto_add_atTop_nat 1)

/-- Shift domination for `factorialWeight`: for `0 < a < b`, there exists `C > 0` such that
`a ^ j / j! ≤ C * (b ^ (j + 1) / (j + 1)!)` for all `j : ℕ`. -/
theorem exists_shift_bound_factorialWeight {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ C > 0, ∀ j : ℕ, factorialWeight a j ≤ C * factorialWeight b (j + 1) := by
  have hb : 0 < b := lt_trans ha hab
  set δ : ℝ := b / a - 1
  have hδ : 0 < δ := sub_pos.mpr ((one_lt_div ha).mpr hab)
  refine ⟨(1 + 1 / δ) / b, by positivity, fun j ↦ ?_⟩
  have hbern : 1 + (j : ℝ) * δ ≤ (b / a) ^ j := by
    have h1 : 1 + δ = b / a := by dsimp [δ]; ring
    simpa [h1] using one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ δ) j
  have hlin : (j : ℝ) + 1 ≤ (1 + 1 / δ) * (1 + (j : ℝ) * δ) := by
    have hmul : (1 + 1 / δ) * (1 + (j : ℝ) * δ) = (j : ℝ) + 1 + (j : ℝ) * δ + 1 / δ := by
      field_simp [hδ.ne']; ring
    rw [hmul]
    have h1 : 0 ≤ (j : ℝ) * δ := by positivity
    have h2 : 0 < 1 / δ := by positivity
    linarith
  have ha_pow : a ^ j * ((j : ℝ) + 1) ≤ (1 + 1 / δ) * b ^ j := by
    have h1 := mul_le_mul_of_nonneg_left
      (le_trans hlin (mul_le_mul_of_nonneg_left hbern (by positivity))) (pow_nonneg ha.le j)
    have hrhs : a ^ j * ((1 + 1 / δ) * (b / a) ^ j) = (1 + 1 / δ) * b ^ j := by
      rw [div_pow]; field_simp [(pow_pos ha j).ne']
    linarith
  rw [factorialWeight, factorialWeight, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one, pow_succ]
  have hjf : 0 < (j.factorial : ℝ) := by positivity
  have hj1 : 0 < ((j : ℝ) + 1) := by positivity
  rw [div_le_iff₀ hjf]
  have hsimp : ((1 + 1 / δ) / b) * (b ^ j * b / (((j : ℝ) + 1) * (j.factorial : ℝ))) *
      (j.factorial : ℝ) = (1 + 1 / δ) * b ^ j / ((j : ℝ) + 1) := by
    field_simp [hb.ne', hjf.ne', hj1.ne']
  rw [hsimp, le_div_iff₀ hj1]
  exact ha_pow

/-- Concrete positive DVR witness: the inductive subalgebra associated to `factorialWeight` on
`(0, 1)` is a genuine Mathlib `IsDiscreteValuationRing` for every `h ∈ [0, 1)`. -/
theorem isDiscreteValuationRing_inductiveFactorialSubalgebra {h : ℝ} (hh : h ∈ Set.Ico (0 : ℝ) 1) :
    IsDiscreteValuationRing
      (inductiveWeightedSubalgebra factorialWeight 1
        (fun _ hk ↦ isSubmultiplicativeWeight_factorialWeight hk.1)
        (fun _ _ ha hab _ j ↦ factorialWeight_mono ha hab j) h hh) :=
  isDiscreteValuationRing_inductiveWeightedSubalgebra
    (fun _ hk ↦ isSubmultiplicativeWeight_factorialWeight hk.1)
    (fun _ _ ha hab _ j ↦ factorialWeight_mono ha hab j)
    hh
    (fun _ hk ↦ tendsto_rpow_inv_factorialWeight_zero (lt_of_le_of_lt hh.1 hk.1))
    (fun _ _ ha hab _ ↦ exists_shift_bound_factorialWeight (lt_of_le_of_lt hh.1 ha) hab)

/-- Concrete nuclear $\ell^2 \to \ell^1$ witness on factorial weights: for any `a, b > 0`,
`∑_j (a ^ j / j!) ^ 2 / (b ^ j / j!) < ∞`, so `HasWeightedL2 (factorialWeight b) f` implies
`HasWeightedL1 (factorialWeight a) f`. -/
theorem hasWeightedL1_factorialWeight_of_hasWeightedL2 {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {f : _root_.PowerSeries ℂ} (hf : HasWeightedL2 (factorialWeight b) f) :
    HasWeightedL1 (factorialWeight a) f := by
  refine hasWeightedL1_of_hasWeightedL2
    (fun j ↦ (isSubmultiplicativeWeight_factorialWeight hb).w_pos j)
    (fun j ↦ (isSubmultiplicativeWeight_factorialWeight ha).w_nonneg j) ?_ hf
  have heq : (fun j : ℕ ↦ factorialWeight a j ^ 2 / factorialWeight b j) =
      fun j : ℕ ↦ (a ^ 2 / b) ^ j / (j.factorial : ℝ) := by
    ext j
    simp only [factorialWeight]
    have hjf : (j.factorial : ℝ) ≠ 0 := by positivity
    have hbp : b ^ j ≠ 0 := (pow_pos hb j).ne'
    rw [div_pow, ← pow_mul, mul_comm j 2, pow_mul, div_pow]
    field_simp [hjf, hbp]
  rw [heq]
  exact Real.summable_pow_div_factorial (a ^ 2 / b)

/-- The constant weight `w j = 1` is a submultiplicative positive weight sequence. -/
theorem isSubmultiplicativeWeight_constOne :
    IsSubmultiplicativeWeight (fun _ : ℕ ↦ (1 : ℝ)) :=
  ⟨rfl, fun _ ↦ one_pos, fun _ _ ↦ by norm_num⟩

/-- Sharpness counterexample (root decay): the constant weight `w j = 1` fails
`(w m) ^ (1 / m) → 0`. -/
theorem not_tendsto_rpow_inv_constOne_zero :
    ¬ Tendsto (fun m : ℕ ↦ ((1 : ℝ)) ^ (1 / (m : ℝ))) atTop (𝓝 0) := by
  intro h
  have h1 : Tendsto (fun m : ℕ ↦ ((1 : ℝ)) ^ (1 / (m : ℝ))) atTop (𝓝 1) := by simp
  exact one_ne_zero (tendsto_nhds_unique h1 h)

/-- Sharpness counterexample (invertibility): in the unweighted Wiener algebra
`WeightedPowerSeries (fun _ ↦ 1) _`, the element `1 - X` has constant term `1 ≠ 0` yet is not
a unit. -/
theorem not_isUnit_one_sub_X_constOne :
    ¬ IsUnit
      ((1 : WeightedPowerSeries (fun _ : ℕ ↦ (1 : ℝ)) isSubmultiplicativeWeight_constOne) -
        WeightedPowerSeries.XElem (fun _ : ℕ ↦ (1 : ℝ)) isSubmultiplicativeWeight_constOne) := by
  rintro ⟨u, hu⟩
  let g := (↑u⁻¹ : WeightedPowerSeries (fun _ : ℕ ↦ (1 : ℝ)) isSubmultiplicativeWeight_constOne)
  have hmul : ((1 : _root_.PowerSeries ℂ) - _root_.PowerSeries.X) * g.1 = 1 := by
    have h1 : (u : WeightedPowerSeries _ isSubmultiplicativeWeight_constOne).1 * g.1 = 1 :=
      congrArg Subtype.val u.mul_inv
    have h2 : (u : WeightedPowerSeries _ isSubmultiplicativeWeight_constOne).1 =
        (1 : _root_.PowerSeries ℂ) - _root_.PowerSeries.X := congrArg Subtype.val hu
    exact h2 ▸ h1
  have hcoeff : ∀ n : ℕ, _root_.PowerSeries.coeff n g.1 = 1 := by
    intro n
    induction n with
    | zero =>
      have h0 := congrArg (_root_.PowerSeries.coeff 0) hmul
      rwa [sub_mul, one_mul, map_sub, _root_.PowerSeries.coeff_zero_X_mul, sub_zero,
        _root_.PowerSeries.coeff_zero_one] at h0
    | succ n ih =>
      have hn := congrArg (_root_.PowerSeries.coeff (n + 1)) hmul
      rw [sub_mul, one_mul, map_sub, _root_.PowerSeries.coeff_succ_X_mul,
        _root_.PowerSeries.coeff_one,
        ite_eq_right (Nat.succ_ne_zero n), sub_eq_zero] at hn
      exact hn.trans ih
  have htend : Tendsto (fun n : ℕ ↦ ‖_root_.PowerSeries.coeff n g.1‖ * (1 : ℝ)) atTop (𝓝 0) :=
    g.2.tendsto_atTop_zero
  have hconst : (fun n : ℕ ↦ ‖_root_.PowerSeries.coeff n g.1‖ * (1 : ℝ)) = fun _ ↦ 1 := by
    ext n; simp [hcoeff n]
  rw [hconst] at htend
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds htend)

/-- Sharpness counterexample (locality): the unweighted Wiener algebra
`WeightedPowerSeries (fun _ ↦ 1) _` is not a local ring. -/
theorem not_isLocalRing_weightedPowerSeries_constOne :
    ¬ IsLocalRing
      (WeightedPowerSeries (fun _ : ℕ ↦ (1 : ℝ)) isSubmultiplicativeWeight_constOne) := by
  intro hloc
  let x := WeightedPowerSeries.XElem (fun _ : ℕ ↦ (1 : ℝ)) isSubmultiplicativeWeight_constOne
  have hsum : x + (1 - x) = 1 := by abel
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one hsum with hx | h1x
  · have hx0 := WeightedPowerSeries.constantCoeff_ne_zero_of_isUnit hx
    simp [x] at hx0
  · exact not_isUnit_one_sub_X_constOne h1x

end Witnesses

end PaperLib.PowerSeries

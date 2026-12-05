module

public import PaperLib.Probability.Martingale.Transform.Basic

import PaperLib.Probability.Martingale.Transform.Isometry
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import TauCeti.Probability.Martingale.MaximalInequality.Basic

/-!
# Weak-Type $(1, 1)$ Inequality for Martingale Square Functions

This module proves Burkholder's discrete-time weak-type $(1, 1)$ inequality for Hilbert-space
martingale square functions on finite measure spaces, without any $L^2$-integrability hypothesis:

1. Finite- and infinite-horizon square functions `MeasureTheory.martingaleSquareFun` and
   `MeasureTheory.martingaleSquareFunInf`, with monotonicity, scaling, and measurability APIs.
2. The finite-horizon bound $t \, \mu(\{S_N(M) > t\}) \le 12 \int_\Omega \|M_N\| \, d\mu$ in any
   complete real inner product space, via level-$t/2$ hitting-time truncation and Doob's maximal
   inequality.
3. Infinite-horizon $L^1$-bounded and closed-martingale corollaries, complex Hilbert and
   `EuclideanSpace ℂ (Fin d)` specializations, and fair-coin witnesses on `Bool`.

## Main declarations

* `MeasureTheory.martingaleSquareFun`, `MeasureTheory.martingaleSquareFunInf`.
* `MeasureTheory.Martingale.mul_measureReal_martingaleSquareFun_gt_le`,
  `MeasureTheory.Martingale.mul_measure_martingaleSquareFun_gt_le`,
  `MeasureTheory.Martingale.measure_martingaleSquareFun_gt_le`.
* `MeasureTheory.Martingale.mul_measure_martingaleSquareFunInf_gt_le`,
  `MeasureTheory.Martingale.measure_martingaleSquareFunInf_gt_le`,
  `MeasureTheory.Martingale.martingaleSquareFunInf_ae_lt_top`.
* `MeasureTheory.mul_measure_martingaleSquareFun_condExp_gt_le`,
  `MeasureTheory.mul_measure_martingaleSquareFunInf_condExp_gt_le`.
* `MeasureTheory.Martingale.mul_measure_martingaleSquareFun_gt_le_of_complex`,
  `MeasureTheory.Martingale.mul_measure_martingaleSquareFun_euclideanComplex_gt_le`,
  `MeasureTheory.Martingale.mul_measure_martingaleSquareFunInf_euclideanComplex_gt_le`.
* `MeasureTheory.exists_nontrivial_martingale_martingaleSquareFun_gt_pos`,
  `MeasureTheory.exists_adapted_not_martingale_martingaleSquareFun_gt_not_le`.
-/

public section

open Filter Set
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory Topology

namespace MeasureTheory

/-! ### Finite-horizon and infinite-horizon martingale square functions -/

section SquareFunction
variable {Ω E : Type*} [SeminormedAddCommGroup E]

/-- Finite-horizon square function $S_N(X)(\omega) = (\|X_0(\omega)\|^2 + [X]_N(\omega))^{1/2}$. -/
noncomputable def martingaleSquareFun (X : ℕ → Ω → E) (N : ℕ) (ω : Ω) : ℝ :=
  Real.sqrt (‖X 0 ω‖ ^ 2 + quadraticVariation X N ω)

/-- Definitional equation for `martingaleSquareFun`. -/
theorem martingaleSquareFun_def (X : ℕ → Ω → E) (N : ℕ) (ω : Ω) :
    martingaleSquareFun X N ω = Real.sqrt (‖X 0 ω‖ ^ 2 + quadraticVariation X N ω) := (rfl)

/-- At horizon `0`, `martingaleSquareFun X 0 ω = ‖X 0 ω‖`. -/
@[simp, grind =] theorem martingaleSquareFun_zero (X : ℕ → Ω → E) (ω : Ω) :
    martingaleSquareFun X 0 ω = ‖X 0 ω‖ := by
  rw [martingaleSquareFun_def, quadraticVariation_zero, add_zero, Real.sqrt_sq (norm_nonneg _)]

/-- For the identically zero process, `martingaleSquareFun` vanishes. -/
@[simp, grind =] theorem martingaleSquareFun_zero_proc (N : ℕ) (ω : Ω) :
    martingaleSquareFun (0 : ℕ → Ω → E) N ω = 0 := by
  simp [martingaleSquareFun_def, quadraticVariation_def]

/-- Pointwise nonnegativity of `martingaleSquareFun`. -/
theorem martingaleSquareFun_nonneg (X : ℕ → Ω → E) (N : ℕ) (ω : Ω) :
    0 ≤ martingaleSquareFun X N ω := Real.sqrt_nonneg _

/-- Exact square identity $S_N(X)(\omega)^2 = \|X_0(\omega)\|^2 + [X]_N(\omega)$. -/
theorem martingaleSquareFun_sq (X : ℕ → Ω → E) (N : ℕ) (ω : Ω) :
    martingaleSquareFun X N ω ^ 2 = ‖X 0 ω‖ ^ 2 + quadraticVariation X N ω := by
  rw [martingaleSquareFun_def,
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (quadraticVariation_nonneg X N ω))]

/-- Pathwise monotonicity in `N` of `martingaleSquareFun X N ω`. -/
theorem monotone_martingaleSquareFun (X : ℕ → Ω → E) (ω : Ω) :
    Monotone (fun N ↦ martingaleSquareFun X N ω) := fun _ _ hmn ↦ by
  dsimp only; rw [martingaleSquareFun_def, martingaleSquareFun_def]
  exact Real.sqrt_le_sqrt (by linarith [monotone_quadraticVariation X ω hmn])

/-- Negating a process leaves `martingaleSquareFun` unchanged. -/
@[simp] theorem martingaleSquareFun_neg (X : ℕ → Ω → E) (N : ℕ) (ω : Ω) :
    martingaleSquareFun (-X) N ω = martingaleSquareFun X N ω := by
  simp only [martingaleSquareFun_def, Pi.neg_apply, norm_neg, quadraticVariation_neg]

/-- Absolute-value homogeneity of `martingaleSquareFun` under real scalar multiplication. -/
theorem martingaleSquareFun_smul [NormedSpace ℝ E] (c : ℝ) (X : ℕ → Ω → E) (N : ℕ) (ω : Ω) :
    martingaleSquareFun (c • X) N ω = |c| * martingaleSquareFun X N ω := by
  rw [martingaleSquareFun_def, martingaleSquareFun_def, Pi.smul_apply, Pi.smul_apply, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs, quadraticVariation_smul, ← mul_add,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- When $X_0(\omega) = 0$, `martingaleSquareFun` reduces to $\sqrt{[X]_N(\omega)}$. -/
theorem martingaleSquareFun_eq_sqrt_quadraticVariation_of_zero {X : ℕ → Ω → E} {ω : Ω}
    (h0 : X 0 ω = 0) (N : ℕ) :
    martingaleSquareFun X N ω = Real.sqrt (quadraticVariation X N ω) := by
  rw [martingaleSquareFun_def, h0, norm_zero, sq, mul_zero, zero_add]

/-- Strongly adapted processes have strongly adapted finite-horizon martingale square functions. -/
theorem StronglyAdapted.martingaleSquareFun {m0 : MeasurableSpace Ω} {ℱ : Filtration ℕ m0}
    {X : ℕ → Ω → E} (hX : StronglyAdapted ℱ X) :
    StronglyAdapted ℱ (MeasureTheory.martingaleSquareFun X) := fun N ↦
  Real.continuous_sqrt.comp_stronglyMeasurable
    ((((hX 0).mono (ℱ.mono (Nat.zero_le N))).norm.pow 2).add (hX.quadraticVariation N))

/-- Measurability of `martingaleSquareFun X N` for strongly measurable coordinates. -/
theorem measurable_martingaleSquareFun {m0 : MeasurableSpace Ω} {X : ℕ → Ω → E}
    (hX : ∀ n, StronglyMeasurable (X n)) (N : ℕ) : Measurable (martingaleSquareFun X N) :=
  Real.continuous_sqrt.measurable.comp ((((hX 0).norm.pow 2).measurable).add
    ((funext (quadraticVariation_def X N)) ▸ Finset.measurable_sum (Finset.range N) fun k _ ↦
      (((hX (k + 1)).sub (hX k)).norm.pow 2).measurable))

/-- Measurability of `martingaleSquareFun X N` for a strongly adapted process. -/
theorem StronglyAdapted.measurable_martingaleSquareFun {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {X : ℕ → Ω → E} (hX : StronglyAdapted ℱ X) (N : ℕ) :
    Measurable (MeasureTheory.martingaleSquareFun X N) :=
  ((hX.martingaleSquareFun N).mono (ℱ.le N)).measurable

/-- Infinite-horizon square function $S(X)(\omega) = \sup_{N \in \mathbb{N}} S_N(X)(\omega)$. -/
noncomputable def martingaleSquareFunInf (X : ℕ → Ω → E) (ω : Ω) : ℝ≥0∞ :=
  ⨆ N : ℕ, ENNReal.ofReal (martingaleSquareFun X N ω)

/-- Definitional equation for `martingaleSquareFunInf`. -/
theorem martingaleSquareFunInf_def (X : ℕ → Ω → E) (ω : Ω) :
    martingaleSquareFunInf X ω = ⨆ N : ℕ, ENNReal.ofReal (martingaleSquareFun X N ω) := (rfl)

/-- For the identically zero process, `martingaleSquareFunInf` vanishes. -/
@[simp, grind =] theorem martingaleSquareFunInf_zero (ω : Ω) :
    martingaleSquareFunInf (0 : ℕ → Ω → E) ω = 0 := by simp [martingaleSquareFunInf_def]

/-- Every finite-horizon square function is bounded above by `martingaleSquareFunInf`. -/
theorem le_martingaleSquareFunInf (X : ℕ → Ω → E) (N : ℕ) (ω : Ω) :
    ENNReal.ofReal (martingaleSquareFun X N ω) ≤ martingaleSquareFunInf X ω :=
  le_iSup (fun n ↦ ENNReal.ofReal (martingaleSquareFun X n ω)) N

/-- Characterization of the strict superlevel set of `martingaleSquareFunInf` for $t \ge 0$. -/
theorem ofReal_lt_martingaleSquareFunInf_iff {X : ℕ → Ω → E} {ω : Ω} {t : ℝ} (ht : 0 ≤ t) :
    ENNReal.ofReal t < martingaleSquareFunInf X ω ↔ ∃ N : ℕ, t < martingaleSquareFun X N ω := by
  rw [martingaleSquareFunInf_def, lt_iSup_iff]
  exact exists_congr fun _ ↦ ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht

/-- Measurability of `martingaleSquareFunInf X` for strongly measurable coordinates. -/
theorem measurable_martingaleSquareFunInf {m0 : MeasurableSpace Ω} {X : ℕ → Ω → E}
    (hX : ∀ n, StronglyMeasurable (X n)) : Measurable (martingaleSquareFunInf X) :=
  Measurable.iSup fun N ↦ ENNReal.measurable_ofReal.comp (measurable_martingaleSquareFun hX N)

/-- Measurability of `martingaleSquareFunInf X` for any strongly adapted process `X`. -/
theorem StronglyAdapted.measurable_martingaleSquareFunInf {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {X : ℕ → Ω → E} (hX : StronglyAdapted ℱ X) :
    Measurable (MeasureTheory.martingaleSquareFunInf X) :=
  MeasureTheory.measurable_martingaleSquareFunInf fun n ↦
    StronglyMeasurable.mono (m := m0) (hX n) (ℱ.le n)

private lemma measure_martingaleSquareFunInf_gt_eq_iSup {m0 : MeasurableSpace Ω} (μ : Measure Ω)
    (X : ℕ → Ω → E) {t : ℝ} (ht : 0 ≤ t) :
    μ {ω | ENNReal.ofReal t < martingaleSquareFunInf X ω} =
      ⨆ N : ℕ, μ {ω | t < martingaleSquareFun X N ω} := by
  have hU : {ω | ENNReal.ofReal t < martingaleSquareFunInf X ω} =
      ⋃ N : ℕ, {ω | t < martingaleSquareFun X N ω} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, ofReal_lt_martingaleSquareFunInf_iff ht]
  rw [hU, Monotone.measure_iUnion fun _ _ hmn _ hω ↦
    lt_of_lt_of_le hω (monotone_martingaleSquareFun X _ hmn)]

end SquareFunction

/-! ### Elementary Hilbert-space proof of the weak-type $(1, 1)$ inequality -/

section TruncationHelpers
variable {Ω E : Type*} {m0 : MeasurableSpace Ω} [NormedAddCommGroup E] {ℱ : Filtration ℕ m0}

private lemma integrable_of_norm_le {G : Type*} [NormedAddCommGroup G] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → G} (hf : StronglyMeasurable f) (C : ℝ) (hC : ∀ ω, ‖f ω‖ ≤ C) :
    Integrable f μ :=
  ⟨hf.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := C) (ae_of_all _ hC)⟩

private lemma integrable_norm_sq_of_le {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → E}
    (hf : StronglyMeasurable f) (C : ℝ) (hC : ∀ ω, ‖f ω‖ ≤ C) :
    Integrable (fun ω ↦ ‖f ω‖ ^ 2) μ :=
  integrable_of_norm_le (hf.norm.pow 2) (C ^ 2) fun ω ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hC ω) 2

private noncomputable def normHittingTime (M : ℕ → Ω → E) (lam : ℝ) (N : ℕ) : Ω → ℕ :=
  hittingBtwn (fun k ω ↦ ‖M k ω‖) (Set.Ioi lam) 0 (N + 1)

private noncomputable def goodInc (M : ℕ → Ω → E) (lam : ℝ) (N k : ℕ) (ω : Ω) : E :=
  {ω' | k + 1 < normHittingTime M lam N ω'}.indicator (fun ω' ↦ M (k + 1) ω' - M k ω') ω

private noncomputable def jumpInc (M : ℕ → Ω → E) (lam : ℝ) (N k : ℕ) (ω : Ω) : E :=
  {ω' | normHittingTime M lam N ω' = k + 1}.indicator (fun ω' ↦ M (k + 1) ω' - M k ω') ω

private noncomputable def goodSum (M : ℕ → Ω → E) (lam : ℝ) (N n : ℕ) (ω : Ω) : E :=
  ∑ k ∈ Finset.range n, goodInc M lam N k ω

private lemma isStoppingTime_normHittingTime {M : ℕ → Ω → E} (hM : StronglyAdapted ℱ M)
    (lam : ℝ) (N : ℕ) : IsStoppingTime ℱ (fun ω ↦ (normHittingTime M lam N ω : WithTop ℕ)) :=
  (show StronglyAdapted ℱ (fun k ω ↦ ‖M k ω‖) from fun k ↦ (hM k).norm).adapted
    |>.isStoppingTime_hittingBtwn measurableSet_Ioi

private lemma measurableSet_normHittingTime_gt {M : ℕ → Ω → E} (hM : StronglyAdapted ℱ M)
    (lam : ℝ) (N k : ℕ) : MeasurableSet[ℱ k] {ω | k < normHittingTime M lam N ω} := by
  convert (isStoppingTime_normHittingTime hM lam N).measurableSet_gt k using 1; ext
  exact (Nat.cast_lt (α := WithTop ℕ)).symm

private lemma measurableSet_normHittingTime_le {M : ℕ → Ω → E} (hM : StronglyAdapted ℱ M)
    (lam : ℝ) (N k : ℕ) : MeasurableSet[ℱ k] {ω | normHittingTime M lam N ω ≤ k} := by
  convert (isStoppingTime_normHittingTime hM lam N).measurableSet_le k using 1; ext
  exact (Nat.cast_le (α := WithTop ℕ)).symm

private lemma measurableSet_normHittingTime_eq {M : ℕ → Ω → E} (hM : StronglyAdapted ℱ M)
    (lam : ℝ) (N k : ℕ) : MeasurableSet[ℱ k] {ω | normHittingTime M lam N ω = k} := by
  convert (isStoppingTime_normHittingTime hM lam N).measurableSet_eq k using 1; ext
  exact WithTop.coe_inj.symm

private lemma norm_le_of_lt_normHittingTime {M : ℕ → Ω → E} {lam : ℝ} {N k : ℕ} {ω : Ω}
    (hk : k < normHittingTime M lam N ω) : ‖M k ω‖ ≤ lam :=
  not_lt.mp (notMem_of_lt_hittingBtwn hk (Nat.zero_le k))

private lemma norm_goodInc_le {M : ℕ → Ω → E} {lam : ℝ} (hlam : 0 ≤ lam) (N k : ℕ) (ω : Ω) :
    ‖goodInc M lam N k ω‖ ≤ 2 * lam := by
  dsimp only [goodInc]; by_cases h : k + 1 < normHittingTime M lam N ω
  · rw [Set.indicator_of_mem h]
    linarith [norm_sub_le (M (k + 1) ω) (M k ω), norm_le_of_lt_normHittingTime h,
      norm_le_of_lt_normHittingTime ((Nat.lt_succ_self k).trans h)]
  · rw [Set.indicator_of_notMem h, norm_zero]; linarith

private lemma goodSum_eq_ite (M : ℕ → Ω → E) (lam : ℝ) (N n : ℕ) (ω : Ω) :
    goodSum M lam N n ω = if normHittingTime M lam N ω = 0 then 0
      else M (min n (normHittingTime M lam N ω - 1)) ω - M 0 ω := by
  induction n with
  | zero => simp [goodSum]
  | succ k ih =>
    rw [show goodSum M lam N (k + 1) ω = goodSum M lam N k ω + goodInc M lam N k ω by
      simp [goodSum, Finset.sum_range_succ], ih]
    set s := normHittingTime M lam N ω; split_ifs with hs0
    · rw [zero_add, goodInc, Set.indicator_of_notMem (by simp only [Set.mem_ofPred_eq]; omega)]
    · by_cases hk : k + 1 < normHittingTime M lam N ω
      · rw [show min k (s - 1) = k by omega, show min (k + 1) (s - 1) = k + 1 by omega,
          goodInc, Set.indicator_of_mem hk, sub_add_sub_cancel']
      · rw [show min k (s - 1) = s - 1 by omega, show min (k + 1) (s - 1) = s - 1 by omega,
          goodInc, Set.indicator_of_notMem hk, add_zero]

private lemma norm_goodSum_le {M : ℕ → Ω → E} {lam : ℝ} (hlam : 0 ≤ lam) (N n : ℕ) (ω : Ω) :
    ‖goodSum M lam N n ω‖ ≤ 2 * lam := by
  let s := normHittingTime M lam N ω; rw [goodSum_eq_ite]; split_ifs with hs0
  · rw [norm_zero]; linarith
  · linarith [norm_sub_le (M (min n (s - 1)) ω) (M 0 ω),
      norm_le_of_lt_normHittingTime (Nat.pos_of_ne_zero hs0),
      norm_le_of_lt_normHittingTime (show min n (s - 1) < s by omega)]

private lemma stronglyMeasurable_goodInc {M : ℕ → Ω → E} (hM : StronglyAdapted ℱ M)
    (lam : ℝ) (N k : ℕ) : StronglyMeasurable[ℱ (k + 1)] (goodInc M lam N k) :=
  ((hM (k + 1)).sub ((hM k).mono (ℱ.mono (Nat.le_succ k)))).indicator
    (measurableSet_normHittingTime_gt hM lam N (k + 1))

private lemma stronglyMeasurable_goodSum {M : ℕ → Ω → E} (hM : StronglyAdapted ℱ M)
    (lam : ℝ) (N n : ℕ) : StronglyMeasurable[ℱ n] (goodSum M lam N n) :=
  (show goodSum M lam N n = ∑ k ∈ Finset.range n, goodInc M lam N k by ext ω; simp [goodSum]) ▸
    Finset.stronglyMeasurable_sum _ fun k hk ↦ (stronglyMeasurable_goodInc hM lam N k).mono
      (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hk)))

private lemma integrable_norm_goodInc_sq {μ : Measure Ω} [IsFiniteMeasure μ]
    {M : ℕ → Ω → E} (hM : StronglyAdapted ℱ M) {lam : ℝ} (hlam : 0 ≤ lam) (N k : ℕ) :
    Integrable (fun ω ↦ ‖goodInc M lam N k ω‖ ^ 2) μ :=
  integrable_norm_sq_of_le ((stronglyMeasurable_goodInc hM lam N k).mono (ℱ.le (k + 1))) (2 * lam)
    (norm_goodInc_le hlam N k)

private lemma integrable_norm_goodSum {μ : Measure Ω} [IsFiniteMeasure μ]
    {M : ℕ → Ω → E} (hM : StronglyAdapted ℱ M) {lam : ℝ} (hlam : 0 ≤ lam) (N n : ℕ) :
    Integrable (fun ω ↦ ‖goodSum M lam N n ω‖) μ :=
  integrable_of_norm_le (((stronglyMeasurable_goodSum hM lam N n).mono (ℱ.le n)).norm) (2 * lam)
    fun ω ↦ (Real.norm_of_nonneg (norm_nonneg _)).trans_le (norm_goodSum_le hlam N n ω)
end TruncationHelpers

section WeakTypeRealHilbert
variable {Ω E : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {ℱ : Filtration ℕ m0}

omit [IsFiniteMeasure μ] [CompleteSpace E] in
private lemma integrable_inner_of_norm_le {u v : Ω → E} (hu : StronglyMeasurable u) (C : ℝ)
    (hC : ∀ ω, ‖u ω‖ ≤ C) (hv : Integrable v μ) :
    Integrable (fun ω ↦ inner ℝ (u ω) (v ω)) μ :=
  (hv.norm.const_mul C).mono' (hu.aestronglyMeasurable.inner hv.aestronglyMeasurable)
    (ae_of_all _ fun ω ↦ (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hC ω) (norm_nonneg _)))

private lemma mul_measureReal_normHittingTime_le {M : ℕ → Ω → E} (hM : Martingale M ℱ μ)
    {lam : ℝ} (hlam : 0 < lam) (N : ℕ) :
    lam * μ.real {ω | normHittingTime M lam N ω ≤ N} ≤ ∫ ω, ‖M N ω‖ ∂μ := by
  let ε : ℝ≥0 := ⟨lam, hlam.le⟩; have hsub := hM.submartingale_norm
  have hdoob : (ε : ℝ≥0∞) * μ {ω | normHittingTime M lam N ω ≤ N} ≤
      ENNReal.ofReal (∫ ω, ‖M N ω‖ ∂μ) := by
    rw [show {ω | normHittingTime M lam N ω ≤ N} = {ω | ∃ k ∈ Set.Iic N, (ε : ℝ) < ‖M k ω‖} by
      ext ω; simp [normHittingTime, hittingBtwn_le_iff_of_lt N (Nat.lt_succ_self N), ε]; rfl]
    exact (hsub.mul_measure_exists_mem_lt_le_setIntegral_of_countable
      (fun _ _ ↦ norm_nonneg _) ε (Set.to_countable _) (fun _ hk ↦ hk)).trans
      (ENNReal.ofReal_le_ofReal
        (setIntegral_le_integral (hsub.integrable N) (ae_of_all _ fun _ ↦ norm_nonneg _)))
  have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hdoob
  rwa [ENNReal.toReal_mul, ENNReal.coe_toReal, ← Measure.real_def,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)] at htoReal

private lemma integral_norm_goodSum_terminal_le {M : ℕ → Ω → E} (hM : Martingale M ℱ μ)
    {lam : ℝ} (hlam : 0 < lam) (N : ℕ) :
    ∫ ω, ‖goodSum M lam N N ω‖ ∂μ ≤ 3 * ∫ ω, ‖M N ω‖ ∂μ := by
  have hset_meas := ℱ.le N _ (measurableSet_normHittingTime_le hM.stronglyAdapted lam N N)
  have hint_ind : Integrable ({ω | normHittingTime M lam N ω ≤ N}.indicator (fun _ ↦ lam)) μ :=
    (integrable_const lam).indicator hset_meas
  have hsub := hM.submartingale_norm
  have h12 : Integrable (fun ω ↦ ‖M N ω‖ + ‖M 0 ω‖) μ := (hsub.integrable N).add (hsub.integrable 0)
  have hmono : ∫ ω, ‖goodSum M lam N N ω‖ ∂μ ≤ ∫ ω, ((‖M N ω‖ + ‖M 0 ω‖) +
      {ω' | normHittingTime M lam N ω' ≤ N}.indicator (fun _ ↦ lam) ω) ∂μ :=
    integral_mono (integrable_norm_goodSum (μ := μ) hM.stronglyAdapted hlam.le N N)
      (h12.add hint_ind) fun ω ↦ by
        let s := normHittingTime M lam N ω; have hs_le : s ≤ N + 1 := hittingBtwn_le ω
        dsimp only; rw [goodSum_eq_ite]; split_ifs with hs0
        · rw [norm_zero, Set.indicator_of_mem (by simp only [Set.mem_ofPred_eq]; omega)]; positivity
        · by_cases hsN : s ≤ N
          · rw [Set.indicator_of_mem hsN]
            linarith [norm_sub_le (M (min N (s - 1)) ω) (M 0 ω), norm_nonneg (M N ω),
              norm_le_of_lt_normHittingTime (show min N (s - 1) < s by omega)]
          · rw [Set.indicator_of_notMem hsN, add_zero, show min N (s - 1) = N by omega]
            exact norm_sub_le _ _
  rw [integral_add h12 hint_ind, integral_add (hsub.integrable N) (hsub.integrable 0),
    integral_indicator_const _ hset_meas, smul_eq_mul, mul_comm _ lam] at hmono
  have h0_le : ∫ ω, ‖M 0 ω‖ ∂μ ≤ ∫ ω, ‖M N ω‖ ∂μ := by
    simpa only [Measure.restrict_univ] using hsub.setIntegral_le (Nat.zero_le N) MeasurableSet.univ
  linarith [mul_measureReal_normHittingTime_le hM hlam N]

private lemma neg_integral_inner_goodInc_le {M : ℕ → Ω → E} (hM : Martingale M ℱ μ)
    {lam : ℝ} (hlam : 0 < lam) (N k : ℕ) :
    -(∫ ω, inner ℝ (goodSum M lam N k ω) (goodInc M lam N k ω) ∂μ) ≤
      2 * lam * ∫ ω, ‖jumpInc M lam N k ω‖ ∂μ := by
  set Ak : Set Ω := {ω | k < normHittingTime M lam N ω}
  set Vk : Ω → E := Ak.indicator (goodSum M lam N k)
  have hVk_meas := (stronglyMeasurable_goodSum hM.stronglyAdapted lam N k).indicator
    (measurableSet_normHittingTime_gt hM.stronglyAdapted lam N k)
  have hinc_int : Integrable (M (k + 1) - M k) μ := (hM.integrable (k + 1)).sub (hM.integrable k)
  have hVk_inc_int : Integrable (fun ω ↦ (innerSL ℝ) (Vk ω) ((M (k + 1) - M k) ω)) μ :=
    integrable_inner_of_norm_le (hVk_meas.mono (ℱ.le k)) (2 * lam)
      (fun ω ↦ (norm_indicator_le_norm_self _ _).trans (norm_goodSum_le hlam.le N k ω)) hinc_int
  have hinc_ce : μ[M (k + 1) - M k | ℱ k] =ᵐ[μ] 0 := by
    refine (condExp_sub (hM.integrable (k + 1)) (hM.integrable k) (ℱ k)).trans ?_
    filter_upwards [hM.condExp_ae_eq (Nat.le_succ k), (condExp_of_stronglyMeasurable (ℱ.le k)
      (hM.stronglyMeasurable k) (hM.integrable k)).eventuallyEq] with ω h1 h2
    simp only [Pi.sub_apply, Pi.zero_apply, h1, h2, sub_self]
  have hce_zero : μ[fun ω ↦ (innerSL ℝ) (Vk ω) ((M (k + 1) - M k) ω) | ℱ k] =ᵐ[μ] 0 := by
    filter_upwards [condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hVk_meas hVk_inc_int
      hinc_int, hinc_ce] with ω hp hz
    rw [Pi.zero_apply, hp, hz, Pi.zero_apply]; exact inner_zero_right (Vk ω)
  have hint_zero : ∫ ω, inner ℝ (Vk ω) (M (k + 1) ω - M k ω) ∂μ = 0 := by
    change ∫ ω, (innerSL ℝ) (Vk ω) ((M (k + 1) - M k) ω) ∂μ = 0
    rw [← integral_condExp (ℱ.le k), integral_congr_ae hce_zero]; simp
  have hpt_inner (ω : Ω) : inner ℝ (Vk ω) (M (k + 1) ω - M k ω) =
      inner ℝ (goodSum M lam N k ω) (goodInc M lam N k ω) +
        inner ℝ (goodSum M lam N k ω) (jumpInc M lam N k ω) := by
    have hiff : k < normHittingTime M lam N ω ↔
        k + 1 < normHittingTime M lam N ω ∨ normHittingTime M lam N ω = k + 1 := by omega
    have hdu : goodInc M lam N k ω + jumpInc M lam N k ω =
        Ak.indicator (fun ω' ↦ M (k + 1) ω' - M k ω') ω := by
      by_cases h1 : k + 1 < normHittingTime M lam N ω <;>
        by_cases h2 : normHittingTime M lam N ω = k + 1 <;>
        simp [goodInc, jumpInc, Ak, hiff, h1, h2]
    rw [← inner_add_right, hdu]; dsimp only [Vk]; by_cases hω : ω ∈ Ak <;> simp [hω]
  have hGk_meas := (stronglyMeasurable_goodSum hM.stronglyAdapted lam N k).mono (ℱ.le k)
  have hint_gd := integrable_inner_of_norm_le hGk_meas (2 * lam) (norm_goodSum_le hlam.le N k)
    (integrable_of_norm_le (μ := μ) ((stronglyMeasurable_goodInc hM.stronglyAdapted lam N k).mono
      (ℱ.le (k + 1))) (2 * lam) (norm_goodInc_le hlam.le N k))
  have hint_jump : Integrable (jumpInc M lam N k) μ := hinc_int.indicator
    (ℱ.le (k + 1) _ (measurableSet_normHittingTime_eq hM.stronglyAdapted lam N (k + 1)))
  have hint_gu := integrable_inner_of_norm_le hGk_meas (2 * lam) (norm_goodSum_le hlam.le N k)
    hint_jump
  simp_rw [hpt_inner] at hint_zero; rw [integral_add hint_gd hint_gu] at hint_zero
  have hgu_le : ∫ ω, inner ℝ (goodSum M lam N k ω) (jumpInc M lam N k ω) ∂μ ≤
      2 * lam * ∫ ω, ‖jumpInc M lam N k ω‖ ∂μ := by
    rw [← integral_const_mul]; exact integral_mono hint_gu (hint_jump.norm.const_mul (2 * lam))
      fun ω ↦ (real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (norm_goodSum_le hlam.le N k ω) (norm_nonneg _))
  linarith

private lemma sum_integral_norm_jumpInc_le {M : ℕ → Ω → E} (hM : Martingale M ℱ μ)
    {lam : ℝ} (hlam : 0 < lam) (N : ℕ) :
    (∑ k ∈ Finset.range N, ∫ ω, ‖jumpInc M lam N k ω‖ ∂μ) ≤ 2 * ∫ ω, ‖M N ω‖ ∂μ := by
  have hsub := hM.submartingale_norm
  have hEk_measF (k : ℕ) := measurableSet_normHittingTime_eq hM.stronglyAdapted lam N (k + 1)
  have hEk_meas (k : ℕ) := ℱ.le (k + 1) _ (hEk_measF k)
  let g : Ω → ℝ := fun ω ↦ ‖M N ω‖ + lam
  have hg_int : Integrable g μ := (hsub.integrable N).add (integrable_const lam)
  have hstep : ∀ k ∈ Finset.range N, ∫ ω, ‖jumpInc M lam N k ω‖ ∂μ ≤
      ∫ ω, {ω' | normHittingTime M lam N ω' = k + 1}.indicator g ω ∂μ := fun k hk ↦ by
    set Ek : Set Ω := {ω | normHittingTime M lam N ω = k + 1}
    have hk1_int : Integrable (fun ω' ↦ ‖M (k + 1) ω'‖ + lam) μ :=
      (hsub.integrable (k + 1)).add (integrable_const lam)
    have h1 : ∫ ω, ‖jumpInc M lam N k ω‖ ∂μ ≤
        ∫ ω, Ek.indicator (fun ω' ↦ ‖M (k + 1) ω'‖ + lam) ω ∂μ :=
      integral_mono (((hM.integrable (k + 1)).sub (hM.integrable k)).indicator (hEk_meas k)).norm
        (hk1_int.indicator (hEk_meas k)) fun ω ↦ by
          dsimp only [jumpInc, Ek]; by_cases hω : normHittingTime M lam N ω = k + 1
          · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω]
            linarith [norm_sub_le (M (k + 1) ω) (M k ω),
              norm_le_of_lt_normHittingTime (show k < normHittingTime M lam N ω by omega)]
          · simp [hω]
    rw [integral_indicator (hEk_meas k),
      integral_add (hsub.integrable (k + 1)).integrableOn (integrable_const lam).integrableOn] at h1
    dsimp only [g]; rw [integral_indicator (hEk_meas k),
      integral_add (hsub.integrable N).integrableOn (integrable_const lam).integrableOn]
    linarith [hsub.setIntegral_le (Nat.succ_le_of_lt (Finset.mem_range.mp hk)) (hEk_measF k)]
  have hint_term : ∀ k ∈ Finset.range N,
      Integrable ({ω' | normHittingTime M lam N ω' = k + 1}.indicator g) μ :=
    fun k _ ↦ hg_int.indicator (hEk_meas k)
  have hsum_le := (Finset.sum_le_sum hstep).trans_eq (integral_finsetSum _ hint_term).symm
  have hset_le_meas := ℱ.le N _ (measurableSet_normHittingTime_le hM.stronglyAdapted lam N N)
  have hdom : ∫ ω, (∑ k ∈ Finset.range N,
      {ω' | normHittingTime M lam N ω' = k + 1}.indicator g ω) ∂μ ≤
      ∫ ω, (‖M N ω‖ + {ω' | normHittingTime M lam N ω' ≤ N}.indicator (fun _ ↦ lam) ω) ∂μ := by
    refine integral_mono (integrable_finsetSum _ hint_term)
      ((hsub.integrable N).add ((integrable_const lam).indicator hset_le_meas)) fun ω ↦ ?_
    dsimp only; set s := normHittingTime M lam N ω
    by_cases hs : 1 ≤ s ∧ s ≤ N
    · rw [Finset.sum_eq_single (s - 1),
        Set.indicator_of_mem (by simp only [Set.mem_ofPred_eq]; omega),
        Set.indicator_of_mem (show ω ∈ {ω' | normHittingTime M lam N ω' ≤ N} from hs.2)]
      · exact fun k _ _ ↦ Set.indicator_of_notMem (by simp only [Set.mem_ofPred_eq]; omega) g
      · exact fun habs ↦ False.elim (habs (Finset.mem_range.mpr (by omega)))
    · rw [Finset.sum_eq_zero fun k hk ↦ Set.indicator_of_notMem
        (by have := Finset.mem_range.mp hk; simp only [Set.mem_ofPred_eq]; omega) g]
      exact add_nonneg (norm_nonneg _) (Set.indicator_apply_nonneg fun _ ↦ hlam.le)
  rw [integral_add (hsub.integrable N) ((integrable_const lam).indicator hset_le_meas),
    integral_indicator_const _ hset_le_meas, smul_eq_mul, mul_comm _ lam] at hdom
  linarith [mul_measureReal_normHittingTime_le hM hlam N]

private lemma integral_sum_norm_goodInc_sq_le {M : ℕ → Ω → E} (hM : Martingale M ℱ μ)
    {lam : ℝ} (hlam : 0 < lam) (N : ℕ) :
    ∫ ω, (∑ k ∈ Finset.range N, ‖goodInc M lam N k ω‖ ^ 2) ∂μ ≤
      14 * lam * ∫ ω, ‖M N ω‖ ∂μ := by
  have hint_G_sq (n : ℕ) := integrable_norm_sq_of_le (μ := μ)
    ((stronglyMeasurable_goodSum hM.stronglyAdapted lam N n).mono (ℱ.le n)) (2 * lam)
    (norm_goodSum_le hlam.le N n)
  have hint_D_sq := integrable_norm_goodInc_sq (μ := μ) hM.stronglyAdapted hlam.le N
  have htele (n : ℕ) : ∫ ω, (∑ k ∈ Finset.range n, ‖goodInc M lam N k ω‖ ^ 2) ∂μ ≤
      ∫ ω, ‖goodSum M lam N n ω‖ ^ 2 ∂μ +
        4 * lam * ∑ k ∈ Finset.range n, ∫ ω, ‖jumpInc M lam N k ω‖ ∂μ := by
    induction n with
    | zero => simp [goodSum]
    | succ k ih =>
      have hint_2gd := (integrable_inner_of_norm_le (μ := μ)
        ((stronglyMeasurable_goodSum hM.stronglyAdapted lam N k).mono (ℱ.le k)) (2 * lam)
        (norm_goodSum_le hlam.le N k) (integrable_of_norm_le (μ := μ)
          ((stronglyMeasurable_goodInc hM.stronglyAdapted lam N k).mono (ℱ.le (k + 1))) (2 * lam)
          (norm_goodInc_le hlam.le N k))).const_mul 2
      have hint_12 : Integrable (fun ω ↦ ‖goodSum M lam N k ω‖ ^ 2 +
          2 * inner ℝ (goodSum M lam N k ω) (goodInc M lam N k ω)) μ := (hint_G_sq k).add hint_2gd
      have hpyth : ∫ ω, ‖goodSum M lam N (k + 1) ω‖ ^ 2 ∂μ =
          ∫ ω, ‖goodSum M lam N k ω‖ ^ 2 ∂μ +
            2 * ∫ ω, inner ℝ (goodSum M lam N k ω) (goodInc M lam N k ω) ∂μ +
            ∫ ω, ‖goodInc M lam N k ω‖ ^ 2 ∂μ := by
        have hpt (ω : Ω) : ‖goodSum M lam N (k + 1) ω‖ ^ 2 =
            (‖goodSum M lam N k ω‖ ^ 2 + 2 * inner ℝ (goodSum M lam N k ω) (goodInc M lam N k ω)) +
              ‖goodInc M lam N k ω‖ ^ 2 := by
          rw [show goodSum M lam N (k + 1) ω = goodSum M lam N k ω + goodInc M lam N k ω by
            simp [goodSum, Finset.sum_range_succ], norm_add_sq_real]
        simp_rw [hpt]; rw [integral_add hint_12 (hint_D_sq k), integral_add (hint_G_sq k) hint_2gd,
          integral_const_mul]
      have hsum_split : ∫ ω, (∑ j ∈ Finset.range (k + 1), ‖goodInc M lam N j ω‖ ^ 2) ∂μ =
          ∫ ω, (∑ j ∈ Finset.range k, ‖goodInc M lam N j ω‖ ^ 2) ∂μ +
            ∫ ω, ‖goodInc M lam N k ω‖ ^ 2 ∂μ := by
        simp_rw [Finset.sum_range_succ]
        exact integral_add (integrable_finsetSum _ fun j _ ↦ hint_D_sq j) (hint_D_sq k)
      rw [hsum_split, Finset.sum_range_succ, mul_add]
      linarith [neg_integral_inner_goodInc_le hM hlam N k]
  have hintG := integrable_norm_goodSum (μ := μ) hM.stronglyAdapted hlam.le N N
  have h1 := integral_mono (hint_G_sq N) (hintG.const_mul (2 * lam)) fun ω ↦ by
    dsimp only; rw [sq]
    exact mul_le_mul_of_nonneg_right (norm_goodSum_le hlam.le N N ω) (norm_nonneg _)
  rw [integral_const_mul] at h1
  nlinarith [integral_norm_goodSum_terminal_le hM hlam N, sum_integral_norm_jumpInc_le hM hlam N,
    htele N]

/-- Real-measure weak-type $(1, 1)$ inequality for the finite-horizon square function in a complete
real inner product space: $t \, \mu(\{S_N(M) > t\}) \le 12 \int_\Omega \|M_N\| \, d\mu$. -/
theorem Martingale.mul_measureReal_martingaleSquareFun_gt_le {M : ℕ → Ω → E}
    (hM : Martingale M ℱ μ) (N : ℕ) {t : ℝ} (ht : 0 < t) :
    t * μ.real {ω | t < martingaleSquareFun M N ω} ≤ 12 * ∫ ω, ‖M N ω‖ ∂μ := by
  set lam : ℝ := t / 2; have hlam : 0 < lam := half_pos ht
  set A : Set Ω := {ω | normHittingTime M lam N ω ≤ N}
  set B : Set Ω := {ω | N < normHittingTime M lam N ω} ∩ {ω | t < martingaleSquareFun M N ω}
  have hB_meas : MeasurableSet B :=
    (ℱ.le N _ (measurableSet_normHittingTime_gt hM.stronglyAdapted lam N N)).inter
      (measurableSet_lt measurable_const (hM.stronglyAdapted.measurable_martingaleSquareFun N))
  have hint_D_sq := integrable_norm_goodInc_sq (μ := μ) hM.stronglyAdapted hlam.le N
  have hB_lower (ω : Ω) : B.indicator (fun _ ↦ (3 / 4 : ℝ) * t ^ 2) ω ≤
      ∑ k ∈ Finset.range N, ‖goodInc M lam N k ω‖ ^ 2 := by
    by_cases hω : ω ∈ B
    · rw [Set.indicator_of_mem hω]; obtain ⟨hgtN, hgtS⟩ := hω
      change t < martingaleSquareFun M N ω at hgtS
      have h0 : ‖M 0 ω‖ ≤ t / 2 := norm_le_of_lt_normHittingTime ((Nat.zero_le N).trans_lt hgtN)
      have hqv_eq : (∑ k ∈ Finset.range N, ‖goodInc M lam N k ω‖ ^ 2) =
          quadraticVariation M N ω := by
        rw [quadraticVariation_def]; refine Finset.sum_congr rfl fun k hk ↦ ?_
        dsimp only [goodInc]
        rw [Set.indicator_of_mem ((Nat.succ_le_of_lt (Finset.mem_range.mp hk)).trans_lt hgtN)]
      have hS_sq : t ^ 2 < ‖M 0 ω‖ ^ 2 + quadraticVariation M N ω := by
        rw [← martingaleSquareFun_sq]; exact pow_lt_pow_left₀ hgtS ht.le (by norm_num)
      rw [hqv_eq]; linarith [pow_le_pow_left₀ (norm_nonneg (M 0 ω)) h0 2]
    · rw [Set.indicator_of_notMem hω]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hmarkov : (3 / 4 : ℝ) * t ^ 2 * μ.real B ≤ 7 * t * ∫ ω, ‖M N ω‖ ∂μ := by
    have h1 := integral_mono ((integrable_const _).indicator hB_meas)
      (integrable_finsetSum _ fun k _ ↦ hint_D_sq k) hB_lower
    rw [integral_indicator_const _ hB_meas, smul_eq_mul, mul_comm (μ.real B)] at h1
    have h12 := h1.trans (integral_sum_norm_goodInc_sq_le hM hlam N)
    rwa [show 14 * lam = 7 * t by dsimp only [lam]; ring] at h12
  have hcancel : (3 / 4 : ℝ) * (t * μ.real B) ≤ 7 * ∫ ω, ‖M N ω‖ ∂μ := by nlinarith
  have hA_bound : t * μ.real A ≤ 2 * ∫ ω, ‖M N ω‖ ∂μ := by
    have h1 := mul_measureReal_normHittingTime_le hM hlam N; dsimp only [A, lam] at h1 ⊢; linarith
  have hsub_union : {ω | t < martingaleSquareFun M N ω} ⊆ A ∪ B := fun ω hω ↦
    if hle : normHittingTime M lam N ω ≤ N then Or.inl hle else Or.inr ⟨not_le.mp hle, hω⟩
  have hmul := mul_le_mul_of_nonneg_left
    ((measureReal_mono (μ := μ) hsub_union).trans (measureReal_union_le A B)) ht.le
  have hMN_nonneg : 0 ≤ ∫ ω, ‖M N ω‖ ∂μ := integral_nonneg fun ω ↦ norm_nonneg (M N ω)
  linarith

/-- Weak-type $(1, 1)$ inequality for the finite-horizon martingale square function in a complete
real inner product space (`ℝ≥0∞`-measure form). -/
theorem Martingale.mul_measure_martingaleSquareFun_gt_le {M : ℕ → Ω → E}
    (hM : Martingale M ℱ μ) (N : ℕ) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal t * μ {ω | t < martingaleSquareFun M N ω} ≤
      ENNReal.ofReal (12 * ∫ ω, ‖M N ω‖ ∂μ) := by
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ {ω | t < martingaleSquareFun M N ω}),
    ← Measure.real_def, ← ENNReal.ofReal_mul ht.le]
  exact ENNReal.ofReal_le_ofReal (hM.mul_measureReal_martingaleSquareFun_gt_le N ht)

/-- Divided measure form of the finite-horizon weak-type $(1, 1)$ square-function inequality. -/
theorem Martingale.measure_martingaleSquareFun_gt_le {M : ℕ → Ω → E}
    (hM : Martingale M ℱ μ) (N : ℕ) {t : ℝ} (ht : 0 < t) :
    μ {ω | t < martingaleSquareFun M N ω} ≤ ENNReal.ofReal (12 / t * ∫ ω, ‖M N ω‖ ∂μ) := by
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ {ω | t < martingaleSquareFun M N ω}),
    ← Measure.real_def]
  refine ENNReal.ofReal_le_ofReal ?_; rw [div_mul_eq_mul_div, le_div_iff₀ ht, mul_comm]
  exact hM.mul_measureReal_martingaleSquareFun_gt_le N ht

/-! ### Infinite-horizon, closed-martingale, and complex-space corollaries -/

/-- Infinite-horizon weak-type $(1, 1)$ inequality for $L^1$-bounded Hilbert-space martingales. -/
theorem Martingale.mul_measure_martingaleSquareFunInf_gt_le {M : ℕ → Ω → E}
    (hM : Martingale M ℱ μ) {B : ℝ} (hB : ∀ N, ∫ ω, ‖M N ω‖ ∂μ ≤ B) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal t * μ {ω | ENNReal.ofReal t < martingaleSquareFunInf M ω} ≤
      ENNReal.ofReal (12 * B) := by
  rw [measure_martingaleSquareFunInf_gt_eq_iSup μ M ht.le, ENNReal.mul_iSup]
  exact iSup_le fun N ↦ (hM.mul_measure_martingaleSquareFun_gt_le N ht).trans
    (ENNReal.ofReal_le_ofReal (by linarith [hB N]))

/-- Divided measure form of the infinite-horizon weak-type $(1, 1)$ square-function inequality. -/
theorem Martingale.measure_martingaleSquareFunInf_gt_le {M : ℕ → Ω → E}
    (hM : Martingale M ℱ μ) {B : ℝ} (hB : ∀ N, ∫ ω, ‖M N ω‖ ∂μ ≤ B) {t : ℝ} (ht : 0 < t) :
    μ {ω | ENNReal.ofReal t < martingaleSquareFunInf M ω} ≤ ENNReal.ofReal (12 / t * B) := by
  rw [measure_martingaleSquareFunInf_gt_eq_iSup μ M ht.le]
  exact iSup_le fun N ↦ (hM.measure_martingaleSquareFun_gt_le N ht).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hB N) (by positivity)))

/-- Every $L^1$-bounded Hilbert-space martingale has a.e. finite square function $S(M) < \infty$. -/
theorem Martingale.martingaleSquareFunInf_ae_lt_top {M : ℕ → Ω → E}
    (hM : Martingale M ℱ μ) {B : ℝ} (hB : ∀ N, ∫ ω, ‖M N ω‖ ∂μ ≤ B) :
    ∀ᵐ ω ∂μ, martingaleSquareFunInf M ω < ⊤ := by
  rw [ae_iff]; simp only [not_lt, top_le_iff]
  refine le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds
    (show Tendsto (fun k : ℕ ↦ ENNReal.ofReal (12 / ((k : ℝ) + 1) * B)) atTop (𝓝 0) by
      rw [← ENNReal.ofReal_zero]; refine ENNReal.tendsto_ofReal ?_
      simpa only [zero_mul] using ((tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))).mul_const B) fun k ↦ ?_)
    bot_le
  refine (measure_mono fun ω hω ↦ ?_).trans
    (hM.measure_martingaleSquareFunInf_gt_le hB (by positivity : (0 : ℝ) < (k : ℝ) + 1))
  change ENNReal.ofReal ((k : ℝ) + 1) < martingaleSquareFunInf M ω
  rw [hω]; exact ENNReal.ofReal_lt_top

private lemma integral_norm_condExp_le_of_integrable {f : Ω → E} (hf : Integrable f μ)
    (ℱ : Filtration ℕ m0) (N : ℕ) : ∫ ω, ‖μ[f | ℱ N] ω‖ ∂μ ≤ ∫ ω, ‖f ω‖ ∂μ :=
  (integral_mono_ae integrable_condExp.norm integrable_condExp (norm_condExp_le f)).trans_eq
    (by rw [← setIntegral_univ, setIntegral_condExp (ℱ.le N) hf.norm MeasurableSet.univ,
      setIntegral_univ])

/-- Finite-horizon weak-type $(1, 1)$ square-function inequality for the closed martingale
$M_n = \mathbb{E}_\mu[f \mid \mathcal{F}_n]$ generated by an integrable $E$-valued function $f$. -/
theorem mul_measure_martingaleSquareFun_condExp_gt_le {f : Ω → E} (hf : Integrable f μ)
    (ℱ : Filtration ℕ m0) (N : ℕ) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal t * μ {ω | t < martingaleSquareFun (fun n ↦ μ[f | ℱ n]) N ω} ≤
      ENNReal.ofReal (12 * ∫ ω, ‖f ω‖ ∂μ) :=
  ((martingale_condExp f ℱ μ).mul_measure_martingaleSquareFun_gt_le N ht).trans
    (ENNReal.ofReal_le_ofReal (by linarith [integral_norm_condExp_le_of_integrable hf ℱ N]))

/-- Infinite-horizon weak-type $(1, 1)$ square-function inequality for the closed martingale
$M_n = \mathbb{E}_\mu[f \mid \mathcal{F}_n]$ generated by an integrable $E$-valued function $f$. -/
theorem mul_measure_martingaleSquareFunInf_condExp_gt_le {f : Ω → E} (hf : Integrable f μ)
    (ℱ : Filtration ℕ m0) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal t * μ {ω | ENNReal.ofReal t < martingaleSquareFunInf (fun n ↦ μ[f | ℱ n]) ω} ≤
      ENNReal.ofReal (12 * ∫ ω, ‖f ω‖ ∂μ) :=
  (martingale_condExp f ℱ μ).mul_measure_martingaleSquareFunInf_gt_le
    (integral_norm_condExp_le_of_integrable hf ℱ) ht

end WeakTypeRealHilbert

section ComplexSpecializations
variable {Ω F : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  {ℱ : Filtration ℕ m0}

/-- Finite-horizon weak-type $(1, 1)$ square-function inequality for martingales valued in any
complete complex inner product space carrying a compatible real scalar action. -/
theorem Martingale.mul_measure_martingaleSquareFun_gt_le_of_complex
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
    [CompleteSpace F] {M : ℕ → Ω → F} (hM : Martingale M ℱ μ) (N : ℕ) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal t * μ {ω | t < martingaleSquareFun M N ω} ≤
      ENNReal.ofReal (12 * ∫ ω, ‖M N ω‖ ∂μ) := by
  let : InnerProductSpace ℝ F :=
    { Inner.rclikeToReal ℂ F, ‹NormedSpace ℝ F› with
      norm_sq_eq_re_inner := fun x ↦ norm_sq_eq_re_inner (𝕜 := ℂ) x
      conj_inner_symm := fun x y ↦ by
        simp only [starRingEnd_apply, star_trivial]; exact inner_re_symm (𝕜 := ℂ) y x
      add_left := fun x y z ↦ by
        change Complex.re (inner ℂ (x + y) z) = Complex.re (inner ℂ x z) + Complex.re (inner ℂ y z)
        rw [inner_add_left, Complex.add_re]
      smul_left := fun x y r ↦ by
        change Complex.re (inner ℂ (r • x) y) = r * Complex.re (inner ℂ x y)
        rw [show r • x = (r : ℂ) • x by rw [← smul_one_smul ℂ r x, Complex.real_smul, mul_one],
          inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul] }
  exact hM.mul_measure_martingaleSquareFun_gt_le N ht

/-- Finite-horizon weak-type $(1, 1)$ square-function inequality for $\mathbb{C}^d$-valued
martingales (`EuclideanSpace ℂ (Fin d)`). -/
theorem Martingale.mul_measure_martingaleSquareFun_euclideanComplex_gt_le
    {d : ℕ} {M : ℕ → Ω → EuclideanSpace ℂ (Fin d)} (hM : Martingale M ℱ μ) (N : ℕ) {t : ℝ}
    (ht : 0 < t) :
    ENNReal.ofReal t * μ {ω | t < martingaleSquareFun M N ω} ≤
      ENNReal.ofReal (12 * ∫ ω, ‖M N ω‖ ∂μ) :=
  hM.mul_measure_martingaleSquareFun_gt_le N ht

/-- Infinite-horizon weak-type $(1, 1)$ square-function inequality for $L^1$-bounded
$\mathbb{C}^d$-valued martingales (`EuclideanSpace ℂ (Fin d)`). -/
theorem Martingale.mul_measure_martingaleSquareFunInf_euclideanComplex_gt_le
    {d : ℕ} {M : ℕ → Ω → EuclideanSpace ℂ (Fin d)} (hM : Martingale M ℱ μ) {B : ℝ}
    (hB : ∀ N, ∫ ω, ‖M N ω‖ ∂μ ≤ B) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal t * μ {ω | ENNReal.ofReal t < martingaleSquareFunInf M ω} ≤
      ENNReal.ofReal (12 * B) :=
  hM.mul_measure_martingaleSquareFunInf_gt_le hB ht

end ComplexSpecializations

/-! ### Non-vacuity and sharpness witnesses on a nontrivial probability space -/

section Witnesses

/-- Non-vacuity witness on the fair-coin probability space over `Bool`: $\{S_N(M) > t\}$ has
strictly positive measure while satisfying the weak-type $(1, 1)$ square-function bound. -/
theorem exists_nontrivial_martingale_martingaleSquareFun_gt_pos :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (M : ℕ → Bool → ℝ) (N : ℕ) (t : ℝ),
      IsProbabilityMeasure μ ∧ Martingale M ℱ μ ∧ 0 < t ∧
      0 < μ {ω | t < martingaleSquareFun M N ω} ∧
      ENNReal.ofReal t * μ {ω | t < martingaleSquareFun M N ω} ≤
        ENNReal.ofReal (12 * ∫ ω, ‖M N ω‖ ∂μ) := by
  let μ := ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
  refine ⟨μ, fairCoinFiltration, fairCoinWalk, 1, 1 / 2, inferInstance, martingale_fairCoinWalk,
    by norm_num, ?_, martingale_fairCoinWalk.mul_measure_martingaleSquareFun_gt_le 1 (by norm_num)⟩
  have hval : ∀ b : Bool, martingaleSquareFun fairCoinWalk 1 b = 1 := by
    rintro (_ | _) <;> simp only [martingaleSquareFun_def, quadraticVariation_succ,
      quadraticVariation_zero, fairCoinWalk_succ, fairCoinWalk_zero] <;> norm_num
  rw [show {b : Bool | (1 / 2 : ℝ) < martingaleSquareFun fairCoinWalk 1 b} = Set.univ by
    ext b; simp [hval b]; norm_num, measure_univ]
  exact zero_lt_one

/-- Sharpness / non-tautology witness on `Bool`: without the martingale property, a strongly adapted
integrable process (`X 0 = 0`, `X 1 = 1`, `X 2 = 0`) has $\int \|X_2\| \, d\mu = 0$ while
$S_2(X) = \sqrt{2} > 1$, violating the weak-type $(1, 1)$ bound for every $C \in \mathbb{R}$. -/
theorem exists_adapted_not_martingale_martingaleSquareFun_gt_not_le :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (X : ℕ → Bool → ℝ) (N : ℕ) (t : ℝ),
      IsProbabilityMeasure μ ∧ StronglyAdapted ℱ X ∧ (∀ n, Integrable (X n) μ) ∧
      ¬ Martingale X ℱ μ ∧ 0 < t ∧
      ∀ C : ℝ, ¬ (ENNReal.ofReal t * μ {ω | t < martingaleSquareFun X N ω} ≤
        ENNReal.ofReal (C * ∫ ω, ‖X N ω‖ ∂μ)) := by
  let μ := ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
  let X : ℕ → Bool → ℝ := fun n _ ↦ if n = 1 then 1 else 0
  refine ⟨μ, fairCoinFiltration, X, 2, 1, inferInstance, fun _ ↦ stronglyMeasurable_const,
    fun _ ↦ ProbabilityTheory.integrable_bernoulliMeasure _ _ _ _, ?_, zero_lt_one, ?_⟩
  · intro hmg
    have heq := hmg.setIntegral_eq (Nat.zero_le 1) (s := Set.univ) MeasurableSet.univ
    have h1 : ∫ b, X 1 b ∂μ = 1 := by
      rw [ProbabilityTheory.integral_bernoulliMeasure]; norm_num [X]
    rw [Measure.restrict_univ, show ∫ b, X 0 b ∂μ = 0 by simp [X], h1] at heq
    exact one_ne_zero heq.symm
  · intro C hle
    have hS (b : Bool) : martingaleSquareFun X 2 b = Real.sqrt 2 := by
      simp only [X, martingaleSquareFun_def, quadraticVariation_succ, quadraticVariation_zero]
      norm_num
    have hset : {b : Bool | (1 : ℝ) < martingaleSquareFun X 2 b} = Set.univ := by
      ext b; simp [hS b, show (1 : ℝ) < Real.sqrt 2 by rw [Real.lt_sqrt zero_le_one]; norm_num]
    rw [hset, measure_univ, show ∫ b, ‖X 2 b‖ ∂μ = 0 by simp [X], mul_zero, ENNReal.ofReal_one,
      one_mul, ENNReal.ofReal_zero] at hle
    exact not_le_of_gt zero_lt_one hle

end Witnesses

end MeasureTheory

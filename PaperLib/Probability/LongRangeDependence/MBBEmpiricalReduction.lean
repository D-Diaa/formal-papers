module

public import PaperLib.Probability.LongRangeDependence.DehlingTaqqu
public import PaperLib.Probability.LongRangeDependence.LahiriBootstrap
public import PaperLib.Statistics.Resampling.MovingBlockBootstrap

import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Probability.Distributions.Gaussian.Hermite.Parseval

/-!
# Moving Block Bootstrap Empirical Processes and Three-Term Reduction Bounds

Canonical Layer 3 module in `ProbabilityTheory` on `CadlagEReal` ($D([-\infty, \infty])$)
developing the moving block bootstrap (MBB) empirical process and Dehling–Taqqu reduction
infrastructure for subordinated long-range dependent stationary Gaussian sequences:

1. **MBB empirical CDF, subordinated empirical process, and Hermite remainder**:
   `mbbCadlagEmpiricalCDF`, `mbbSubordinatedEmpiricalProcess`, and `mbbEmpiricalHermiteRemainder`,
   with endpoint values, monotonicity, edge-weight representations, and blockwise centered
   evaluation and left-limit formulas.
2. **MBB empirical CDF increment $L^2$ bounds**:
   `exists_integral_mbbCadlagEmpiricalCDF_sub_sq_le`,
   `exists_integral_dyadicCellLeftIncrement_mbbCadlagEmpiricalCDF_sq_le`,
   `exists_integral_rescaled_mbbCadlagEmpiricalCDF_sub_sq_le`, and
   `exists_integral_rescaled_dyadicCellLeftIncrement_mbbCadlagEmpiricalCDF_sq_le`.
3. **MBB conditional and integrated three-term variance decompositions**:
   `integral_mbbEmpiricalHermiteRemainder_sub_sq_le`,
   `integral_dyadicCellLeftIncrement_mbbEmpiricalHermiteRemainder_sq_le`,
   `exists_integral_mbbEmpiricalHermiteRemainder_sub_sq_le`, and
   `exists_integral_dyadicCellLeftIncrement_mbbEmpiricalHermiteRemainder_sq_le`.
-/

@[expose] public section

open Filter Finset MeasureTheory Polynomial Set Topology
open scoped Asymptotics ENNReal NNReal Real

namespace ProbabilityTheory

/-! ### 1. MBB Empirical CDF, Subordinated Empirical Process, and Hermite Remainder -/

section MBBEmpiricalProcesses

/-- The moving block bootstrap conditional empirical CDF bundled in `CadlagEReal`. -/
noncomputable def mbbCadlagEmpiricalCDF (Y : ℕ → ℝ) (n l : ℕ) : CadlagEReal :=
  (((n - l + 1 : ℕ) : ℝ) * (l : ℝ))⁻¹ •
    ∑ i ∈ Finset.range (n - l + 1),
      ∑ s ∈ Finset.range l, CadlagEReal.indicatorIic (Y (i + s))

/-- Definitional expansion of `ProbabilityTheory.mbbCadlagEmpiricalCDF`. -/
theorem mbbCadlagEmpiricalCDF_def (Y : ℕ → ℝ) (n l : ℕ) :
    mbbCadlagEmpiricalCDF Y n l = (((n - l + 1 : ℕ) : ℝ) * (l : ℝ))⁻¹ •
      ∑ i ∈ Finset.range (n - l + 1), ∑ s ∈ Finset.range l,
        CadlagEReal.indicatorIic (Y (i + s)) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.mbbCadlagEmpiricalCDF`. -/
@[simp, grind =]
theorem mbbCadlagEmpiricalCDF_apply (Y : ℕ → ℝ) (n l : ℕ) (x : EReal) :
    mbbCadlagEmpiricalCDF Y n l x = (((n - l + 1 : ℕ) : ℝ) * (l : ℝ))⁻¹ *
      ∑ i ∈ Finset.range (n - l + 1), ∑ s ∈ Finset.range l,
        if (Y (i + s) : EReal) ≤ x then (1 : ℝ) else 0 := by
  simp [mbbCadlagEmpiricalCDF, cadlagEReal_sum_apply]

@[grind =]
theorem mbbCadlagEmpiricalCDF_bot (Y : ℕ → ℝ) (n l : ℕ) :
    mbbCadlagEmpiricalCDF Y n l ⊥ = 0 := by simp [mbbCadlagEmpiricalCDF_apply]

/-- For `1 ≤ l`, `mbbCadlagEmpiricalCDF Y n l ⊤ = 1`. -/
theorem mbbCadlagEmpiricalCDF_top (Y : ℕ → ℝ) (n : ℕ) {l : ℕ} (hl : 1 ≤ l) :
    mbbCadlagEmpiricalCDF Y n l ⊤ = 1 := by
  have hlne : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNne : ((n - l + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  simp only [mbbCadlagEmpiricalCDF_apply, le_top, ↓reduceIte, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one]; field_simp [hlne, hNne]

/-- At finite real thresholds `r : ℝ`, `mbbCadlagEmpiricalCDF` agrees with `mbbEmpiricalCDF`. -/
theorem mbbCadlagEmpiricalCDF_coe (Y : ℕ → ℝ) (n l : ℕ) (r : ℝ) :
    mbbCadlagEmpiricalCDF Y n l (r : EReal) = mbbEmpiricalCDF Y n l r := by
  simp only [mbbCadlagEmpiricalCDF_apply, mbbEmpiricalCDF_def, mbbMean_def, mbbBlockSum_def,
    EReal.coe_le_coe_iff, mul_comm ((n - l + 1 : ℕ) : ℝ) (l : ℝ)]

/-- Monotonicity of `ProbabilityTheory.mbbCadlagEmpiricalCDF`. -/
theorem mbbCadlagEmpiricalCDF_mono (Y : ℕ → ℝ) (n l : ℕ) :
    Monotone (mbbCadlagEmpiricalCDF Y n l) := fun x y hxy ↦ by
  simp only [mbbCadlagEmpiricalCDF_apply]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun s _ ↦ ?_)
    (by positivity)
  by_cases h : (Y (i + s) : EReal) ≤ x
  · simp [h, h.trans hxy]
  · simp only [h, ↓reduceIte]; split_ifs <;> norm_num

/-- Edge-weight representation of `ProbabilityTheory.mbbCadlagEmpiricalCDF` for `l ≤ n`. -/
theorem mbbCadlagEmpiricalCDF_eq_edgeWeight_sum (Y : ℕ → ℝ) {n l : ℕ} (hl : l ≤ n)
    (x : EReal) :
    mbbCadlagEmpiricalCDF Y n l x = (((n - l + 1 : ℕ) : ℝ) * (l : ℝ))⁻¹ *
      ∑ j ∈ Finset.range n,
        (mbbEdgeWeight n l j : ℝ) * (if (Y j : EReal) ≤ x then (1 : ℝ) else 0) := by
  rw [mbbCadlagEmpiricalCDF_apply, sum_mbbBlockSum_eq_sum_mbbEdgeWeight hl
    (fun j ↦ if (Y j : EReal) ≤ x then (1 : ℝ) else 0)]

/-- Left limit of `ProbabilityTheory.mbbCadlagEmpiricalCDF` at any `x : EReal`. -/
theorem mbbCadlagEmpiricalCDF_leftLim (Y : ℕ → ℝ) (n l : ℕ) (x : EReal) :
    (mbbCadlagEmpiricalCDF Y n l).leftLim x = (((n - l + 1 : ℕ) : ℝ) * (l : ℝ))⁻¹ *
      ∑ i ∈ Finset.range (n - l + 1), ∑ s ∈ Finset.range l,
        if (Y (i + s) : EReal) < x then (1 : ℝ) else 0 := by
  rw [mbbCadlagEmpiricalCDF_def, CadlagEReal.leftLim_smul, cadlagEReal_leftLim_sum]
  simp_rw [cadlagEReal_leftLim_sum, cadlagEReal_indicatorIic_leftLim]

/-- The moving block bootstrap subordinated empirical process in `CadlagEReal`. -/
noncomputable def mbbSubordinatedEmpiricalProcess {Ω : Type*} (X : ℕ → Ω → ℝ)
    (G : ℝ → ℝ) (d : ℝ) (n l p : ℕ) (ω : Ω) (b : MBBDraw n l p) : CadlagEReal :=
  (Real.sqrt (p : ℝ) * d)⁻¹ • ∑ r : Fin p, ∑ s : Fin l,
    (CadlagEReal.indicatorIic (G (X (mbbBlockIndex b r s) ω)) -
      mbbCadlagEmpiricalCDF (fun j ↦ G (X j ω)) n l)

/-- Definitional expansion of `ProbabilityTheory.mbbSubordinatedEmpiricalProcess`. -/
theorem mbbSubordinatedEmpiricalProcess_def {Ω : Type*} (X : ℕ → Ω → ℝ) (G : ℝ → ℝ)
    (d : ℝ) (n l p : ℕ) (ω : Ω) (b : MBBDraw n l p) :
    mbbSubordinatedEmpiricalProcess X G d n l p ω b =
      (Real.sqrt (p : ℝ) * d)⁻¹ • ∑ r : Fin p, ∑ s : Fin l,
        (CadlagEReal.indicatorIic (G (X (mbbBlockIndex b r s) ω)) -
          mbbCadlagEmpiricalCDF (fun j ↦ G (X j ω)) n l) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.mbbSubordinatedEmpiricalProcess`. -/
@[simp, grind =]
theorem mbbSubordinatedEmpiricalProcess_apply {Ω : Type*} (X : ℕ → Ω → ℝ)
    (G : ℝ → ℝ) (d : ℝ) (n l p : ℕ) (ω : Ω) (b : MBBDraw n l p) (x : EReal) :
    mbbSubordinatedEmpiricalProcess X G d n l p ω b x = (Real.sqrt (p : ℝ) * d)⁻¹ *
      ∑ r : Fin p, ∑ s : Fin l,
        ((if (G (X (mbbBlockIndex b r s) ω) : EReal) ≤ x then (1 : ℝ) else 0) -
          mbbCadlagEmpiricalCDF (fun j ↦ G (X j ω)) n l x) := by
  simp [mbbSubordinatedEmpiricalProcess, cadlagEReal_sum_apply]

/-- The moving block bootstrap empirical Hermite remainder in `CadlagEReal`. -/
noncomputable def mbbEmpiricalHermiteRemainder {Ω : Type*} (X : ℕ → Ω → ℝ)
    (G : ℝ → ℝ) (hG : Measurable G) (m : ℕ) (d : ℝ) (n l p : ℕ) (ω : Ω) (b : MBBDraw n l p) :
    CadlagEReal :=
  mbbSubordinatedEmpiricalProcess X G d n l p ω b -
    ((Real.sqrt (p : ℝ) * d)⁻¹ *
      mbbCenteredSum (fun j ↦ aeval (X j ω) (hermite m)) n l p b /
      (m.factorial : ℝ)) • hermiteCompanion G hG m

/-- Definitional expansion of `ProbabilityTheory.mbbEmpiricalHermiteRemainder`. -/
theorem mbbEmpiricalHermiteRemainder_def {Ω : Type*} (X : ℕ → Ω → ℝ) (G : ℝ → ℝ)
    (hG : Measurable G) (m : ℕ) (d : ℝ) (n l p : ℕ) (ω : Ω) (b : MBBDraw n l p) :
    mbbEmpiricalHermiteRemainder X G hG m d n l p ω b =
      mbbSubordinatedEmpiricalProcess X G d n l p ω b -
        ((Real.sqrt (p : ℝ) * d)⁻¹ *
          mbbCenteredSum (fun j ↦ aeval (X j ω) (hermite m)) n l p b /
          (m.factorial : ℝ)) • hermiteCompanion G hG m := rfl

/-- Pointwise evaluation of `ProbabilityTheory.mbbEmpiricalHermiteRemainder`. -/
@[simp, grind =]
theorem mbbEmpiricalHermiteRemainder_apply {Ω : Type*} (X : ℕ → Ω → ℝ) (G : ℝ → ℝ)
    (hG : Measurable G) (m : ℕ) (d : ℝ) (n l p : ℕ) (ω : Ω) (b : MBBDraw n l p)
    (x : EReal) :
    mbbEmpiricalHermiteRemainder X G hG m d n l p ω b x =
      (Real.sqrt (p : ℝ) * d)⁻¹ * (∑ r : Fin p, ∑ s : Fin l,
          ((if (G (X (mbbBlockIndex b r s) ω) : EReal) ≤ x then (1 : ℝ) else 0) -
            mbbCadlagEmpiricalCDF (fun j ↦ G (X j ω)) n l x)) -
        ((Real.sqrt (p : ℝ) * d)⁻¹ *
          mbbCenteredSum (fun j ↦ aeval (X j ω) (hermite m)) n l p b /
          (m.factorial : ℝ)) * hermiteCompanionFun G m x := by
  simp [mbbEmpiricalHermiteRemainder]

private lemma mbbRemainder_sum_algebra {l p : ℕ} (a h : Fin p → ℕ → ℝ) (c f J : ℝ) :
    c * (∑ r : Fin p, ∑ s : Fin l, a r s.val) -
      (c * (∑ r : Fin p, ∑ s ∈ Finset.range l, h r s) / f) * J =
    c * ∑ r : Fin p, ∑ s ∈ Finset.range l, (a r s - h r s / f * J) := by
  simp_rw [Fin.sum_univ_eq_sum_range, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.sum_div]; ring

/-- Blockwise centered formula for `mbbEmpiricalHermiteRemainder`. -/
theorem mbbEmpiricalHermiteRemainder_apply_eq_sum {Ω : Type*} (X : ℕ → Ω → ℝ)
    (G : ℝ → ℝ) (hG : Measurable G) (m : ℕ) (d : ℝ) (n l p : ℕ) (ω : Ω) (b : MBBDraw n l p)
    (x : EReal) :
    mbbEmpiricalHermiteRemainder X G hG m d n l p ω b x =
      (Real.sqrt (p : ℝ) * d)⁻¹ * ∑ r : Fin p, ∑ s ∈ Finset.range l,
        ((if (G (X ((b r).val + s) ω) : EReal) ≤ x then (1 : ℝ) else 0) -
          mbbCadlagEmpiricalCDF (fun j ↦ G (X j ω)) n l x -
          (aeval (X ((b r).val + s) ω) (hermite m) -
            mbbMean (fun j ↦ aeval (X j ω) (hermite m)) n l) /
            (m.factorial : ℝ) * hermiteCompanionFun G m x) := by
  rw [mbbEmpiricalHermiteRemainder_apply, mbbCenteredSum_def]
  simp_rw [mbbCenteredBlockSum_eq_sum_sub, mbbBlockIndex_def]
  exact mbbRemainder_sum_algebra (l := l) (p := p)
    (fun r s ↦ (if (G (X ((b r).val + s) ω) : EReal) ≤ x then (1 : ℝ) else 0) -
      mbbCadlagEmpiricalCDF (fun j ↦ G (X j ω)) n l x)
    (fun r s ↦ aeval (X ((b r).val + s) ω) (hermite m) -
      mbbMean (fun j ↦ aeval (X j ω) (hermite m)) n l) _ _ _

/-- Blockwise centered left-limit formula for `mbbEmpiricalHermiteRemainder`. -/
theorem mbbEmpiricalHermiteRemainder_leftLim_eq_sum {Ω : Type*} (X : ℕ → Ω → ℝ)
    (G : ℝ → ℝ) (hG : Measurable G) (m : ℕ) (d : ℝ) (n l p : ℕ) (ω : Ω)
    (b : MBBDraw n l p) (x : EReal) :
    (mbbEmpiricalHermiteRemainder X G hG m d n l p ω b).leftLim x =
      (Real.sqrt (p : ℝ) * d)⁻¹ * ∑ r : Fin p, ∑ s ∈ Finset.range l,
        ((if (G (X ((b r).val + s) ω) : EReal) < x then (1 : ℝ) else 0) -
          (mbbCadlagEmpiricalCDF (fun j ↦ G (X j ω)) n l).leftLim x -
          (aeval (X ((b r).val + s) ω) (hermite m) -
            mbbMean (fun j ↦ aeval (X j ω) (hermite m)) n l) /
            (m.factorial : ℝ) * (hermiteCompanion G hG m).leftLim x) := by
  rw [mbbEmpiricalHermiteRemainder_def, CadlagEReal.leftLim_sub, CadlagEReal.leftLim_smul,
    mbbSubordinatedEmpiricalProcess_def, CadlagEReal.leftLim_smul, cadlagEReal_leftLim_sum]
  simp_rw [cadlagEReal_leftLim_sum, CadlagEReal.leftLim_sub, cadlagEReal_indicatorIic_leftLim,
    mbbCenteredSum_def, mbbCenteredBlockSum_eq_sum_sub, mbbBlockIndex_def]
  exact mbbRemainder_sum_algebra (l := l) (p := p)
    (fun r s ↦ (if (G (X ((b r).val + s) ω) : EReal) < x then (1 : ℝ) else 0) -
      (mbbCadlagEmpiricalCDF (fun j ↦ G (X j ω)) n l).leftLim x)
    (fun r s ↦ aeval (X ((b r).val + s) ω) (hermite m) -
      mbbMean (fun j ↦ aeval (X j ω) (hermite m)) n l) _ _ _

@[grind =]
theorem mbbEmpiricalHermiteRemainder_bot {Ω : Type*} (X : ℕ → Ω → ℝ) (G : ℝ → ℝ)
    (hG : Measurable G) (m : ℕ) (d : ℝ) (n l p : ℕ) (ω : Ω) (b : MBBDraw n l p) :
    mbbEmpiricalHermiteRemainder X G hG m d n l p ω b ⊥ = 0 := by
  simp [mbbEmpiricalHermiteRemainder_apply]

/-- For `1 ≤ m` and `1 ≤ l`, `mbbEmpiricalHermiteRemainder` vanishes at `⊤`. -/
theorem mbbEmpiricalHermiteRemainder_top {Ω : Type*} (X : ℕ → Ω → ℝ) (G : ℝ → ℝ)
    (hG : Measurable G) {m : ℕ} (hm : 1 ≤ m) (d : ℝ) (n : ℕ) {l : ℕ} (hl : 1 ≤ l)
    (p : ℕ) (ω : Ω) (b : MBBDraw n l p) :
    mbbEmpiricalHermiteRemainder X G hG m d n l p ω b ⊤ = 0 := by
  rw [mbbEmpiricalHermiteRemainder_apply, hermiteCompanionFun_top G hm,
    mbbCadlagEmpiricalCDF_top _ _ hl]; simp

end MBBEmpiricalProcesses

/-! ### 2. MBB Empirical CDF Increment $L^2$ Bounds -/

section MBBCDFIncrementBounds

private lemma measurableSet_sublevel_le' {G : ℝ → ℝ} (hG : Measurable G) (x : EReal) :
    MeasurableSet {z : ℝ | (G z : EReal) ≤ x} := by
  cases x with
  | bot | top => simp
  | coe r => simpa only [EReal.coe_le_coe_iff] using measurableSet_le hG measurable_const

private lemma measurableSet_sublevel_lt' {G : ℝ → ℝ} (hG : Measurable G) (x : EReal) :
    MeasurableSet {z : ℝ | (G z : EReal) < x} := by
  cases x with
  | bot | top => simp
  | coe r => simpa only [EReal.coe_lt_coe_iff] using measurableSet_lt hG measurable_const

private lemma memLp_indicator_gaussian' {S : Set ℝ} (hS : MeasurableSet S) :
    MemLp (S.indicator (1 : ℝ → ℝ)) 2 (gaussianReal 0 1) :=
  MemLp.of_bound (measurable_const.indicator hS).aestronglyMeasurable 1
    (Eventually.of_forall fun z ↦ by by_cases hz : z ∈ S <;> simp [hz])

private lemma tsum_indicator_tail_le' {S : Set ℝ} (hS : MeasurableSet S) (k : ℕ) :
    ∑' q : ℕ, hermiteCoeff (S.indicator 1) (q + k) ^ 2 / ((q + k).factorial : ℝ) ≤
      (gaussianReal 0 1).real S := by
  have hle := tsum_hermiteCoeff_tail_sq_div_factorial_le (memLp_indicator_gaussian' hS) k
  rwa [show (fun z : ℝ ↦ S.indicator (1 : ℝ → ℝ) z ^ 2) = S.indicator 1 by
    ext z; by_cases hz : z ∈ S <;> simp [hz], integral_indicator_one hS] at hle

private lemma integral_sub_mbbEdgeWeight_set_sq_le {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℝ} {P : Measure Ω} {r : ℕ → ℝ}
    (hX : IsStationaryCenteredGaussianSeq X P r) {S : Set ℝ} (hS : MeasurableSet S)
    {m : ℕ} (hm : 1 ≤ m)
    (hzero : ∀ q, 1 ≤ q → q < m → hermiteCoeff (S.indicator 1) q = 0)
    {n l : ℕ} (hl : 1 ≤ l) (hln : l ≤ n) :
    ∫ ω, ((gaussianReal 0 1).real S -
        (((n - l + 1 : ℕ) : ℝ) * (l : ℝ))⁻¹ *
          ∑ j ∈ Finset.range n,
            (mbbEdgeWeight n l j : ℝ) * S.indicator 1 (X j ω)) ^ 2 ∂P ≤
      (((n - l + 1 : ℕ) : ℝ) ^ 2)⁻¹ *
        (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, |r (Int.natAbs ((i : ℤ) - j))| ^ m) *
        (gaussianReal 0 1).real S := by
  have hI := memLp_indicator_gaussian' hS
  let f₀ : ℝ → ℝ := fun z ↦ S.indicator 1 z - (gaussianReal 0 1).real S
  have hf₀_vanish : ∀ q < m, hermiteCoeff f₀ q = 0 := fun q hq ↦ by
    rw [show f₀ = fun z ↦ S.indicator 1 z - (gaussianReal 0 1).real S from rfl,
      hermiteCoeff_sub hI (memLp_const _), hermiteCoeff_const]
    rcases eq_or_ne q 0 with rfl | hq0
    · rw [ite_eq_left rfl, hermiteCoeff_indicator_zero hS, sub_self]
    · rw [ite_eq_right hq0, sub_zero]; exact hzero q (Nat.one_le_iff_ne_zero.mpr hq0) hq
  have hf₀_tail : ∑' q : ℕ, hermiteCoeff f₀ (q + m) ^ 2 / ((q + m).factorial : ℝ) ≤
      (gaussianReal 0 1).real S := by
    have hcoeff : ∀ q, hermiteCoeff f₀ (q + m) = hermiteCoeff (S.indicator 1) (q + m) :=
      fun q ↦ by
        rw [show f₀ = fun z ↦ S.indicator 1 z - (gaussianReal 0 1).real S from rfl,
          hermiteCoeff_sub hI (memLp_const _), hermiteCoeff_const, ite_eq_right (by omega),
          sub_zero]
    simp_rw [hcoeff]; exact tsum_indicator_tail_le' hS m
  have hdenom_ne : ((n - l + 1 : ℕ) : ℝ) * (l : ℝ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)) (Nat.cast_ne_zero.mpr (by omega))
  have hpt : ∀ ω, ((gaussianReal 0 1).real S -
      (((n - l + 1 : ℕ) : ℝ) * (l : ℝ))⁻¹ *
        ∑ j ∈ Finset.range n, (mbbEdgeWeight n l j : ℝ) * S.indicator 1 (X j ω)) ^ 2 =
      ((((n - l + 1 : ℕ) : ℝ) * (l : ℝ)) ^ 2)⁻¹ *
        (∑ j ∈ Finset.range n, (mbbEdgeWeight n l j : ℝ) * f₀ (X j ω)) ^ 2 := fun ω ↦ by
    have hsum : ∑ j ∈ Finset.range n, (mbbEdgeWeight n l j : ℝ) * f₀ (X j ω) =
        (∑ j ∈ Finset.range n, (mbbEdgeWeight n l j : ℝ) * S.indicator 1 (X j ω)) -
        ((l : ℝ) * ((n - l + 1 : ℕ) : ℝ)) * (gaussianReal 0 1).real S := by
      simp_rw [f₀, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_mbbEdgeWeight hln]
    have h1 : (gaussianReal 0 1).real S - (((n - l + 1 : ℕ) : ℝ) * (l : ℝ))⁻¹ *
        ∑ j ∈ Finset.range n, (mbbEdgeWeight n l j : ℝ) * S.indicator 1 (X j ω) =
        -((((n - l + 1 : ℕ) : ℝ) * (l : ℝ))⁻¹ *
          ∑ j ∈ Finset.range n, (mbbEdgeWeight n l j : ℝ) * f₀ (X j ω)) := by
      rw [hsum, mul_sub, show (((n - l + 1 : ℕ) : ℝ) * (l : ℝ))⁻¹ *
        (((l : ℝ) * ((n - l + 1 : ℕ) : ℝ)) * (gaussianReal 0 1).real S) =
        (gaussianReal 0 1).real S by field_simp [hdenom_ne]]; ring
    rw [h1, neg_sq, mul_pow, inv_pow]
  simp_rw [hpt]; rw [integral_const_mul]
  have hb := integral_weighted_sum_sq_le_toeplitz hX (hI.sub (memLp_const _)) hf₀_vanish hf₀_tail
    (fun j ↦ (mbbEdgeWeight n l j : ℝ)) (l : ℝ)
    (fun j ↦ ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (mbbEdgeWeight_le n l j)⟩) n
  have hlne : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq (by field_simp [hlne])

private lemma eventually_toeplitz_div_sub_add_one_sq_le {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℝ} {P : Measure Ω} {r : ℕ → ℝ} {D : ℝ} {L : ℝ → ℝ}
    (hX : IsLRDStationaryGaussianSeq X P r D L) {m : ℕ} (hmD : (m : ℝ) * D < 1)
    {l : ℕ → ℕ} (hl_top : Tendsto l atTop atTop) {ε : ℝ} (hε0 : 0 < ε)
    (hl_O : (fun n : ℕ ↦ (l n : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 - ε))) :
    ∃ C > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      1 ≤ l n ∧ l n ≤ n ∧
      (((n - l n + 1 : ℕ) : ℝ) ^ 2)⁻¹ *
        (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, |r (Int.natAbs ((i : ℤ) - j))| ^ m) ≤
      C * (hermitePartialSumVar r m n / (n : ℝ) ^ 2) := by
  let c0 : ℝ := 2 / ((1 - (m : ℝ) * D) * (2 - (m : ℝ) * D))
  have hc0 : 0 < c0 := div_pos two_pos (mul_pos (sub_pos.mpr hmD) (by linarith))
  have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr m.factorial_pos
  refine ⟨16 / (m.factorial : ℝ), by positivity, ?_⟩
  filter_upwards [eventually_one_le_and_two_mul_le_of_isBigO_rpow hl_top hε0 hl_O,
    tendsto_natCast_atTop_atTop.eventually (hX.lrd.isSlowlyVarying_pow m).eventually_pos,
    (hX.lrd.tendsto_sum_toeplitz_abs_pow_div hmD).eventually
      (gt_mem_nhds (lt_mul_of_one_lt_left hc0 one_lt_two)),
    (hX.lrd.tendsto_hermitePartialSumVar_div hmD).eventually
      (lt_mem_nhds (half_lt_self (mul_pos hfac_pos hc0 |> fun h ↦ by
        rwa [show (m.factorial : ℝ) * c0 = 2 * (m.factorial : ℝ) /
          ((1 - (m : ℝ) * D) * (2 - (m : ℝ) * D)) by dsimp only [c0]; ring] at h)))]
    with n ⟨hl1, h2l⟩ hLn htop_hi hvar_lo
  refine ⟨hl1, by omega, ?_⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hdenom : 0 < (n : ℝ) ^ (2 - (m : ℝ) * D) * L n ^ m :=
    mul_pos (Real.rpow_pos_of_pos hn_pos _) hLn
  have hinv_le : (((n - l n + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ 4 / (n : ℝ) ^ 2 := by
    have hcast : (n : ℝ) ≤ 2 * ((n - l n + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : n ≤ 2 * (n - l n + 1))
    rw [inv_eq_one_div, div_le_div_iff₀ (sq_pos_of_pos (by positivity)) (sq_pos_of_pos hn_pos)]
    nlinarith
  have hnum_le := (div_le_iff₀ hdenom).mp htop_hi.le
  have hvar_ge : ((m.factorial : ℝ) * c0 / 2) * ((n : ℝ) ^ (2 - (m : ℝ) * D) * L n ^ m) ≤
      hermitePartialSumVar r m n := by
    have h1 := (le_div_iff₀ hdenom).mp hvar_lo.le
    rwa [show 2 * (m.factorial : ℝ) / ((1 - (m : ℝ) * D) * (2 - (m : ℝ) * D)) / 2 =
      (m.factorial : ℝ) * c0 / 2 by dsimp only [c0]; ring] at h1
  calc (((n - l n + 1 : ℕ) : ℝ) ^ 2)⁻¹ * _
      ≤ (4 / (n : ℝ) ^ 2) * (2 * c0 * ((n : ℝ) ^ (2 - (m : ℝ) * D) * L n ^ m)) :=
        mul_le_mul hinv_le hnum_le
          (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
          (by positivity)
    _ = (16 / (m.factorial : ℝ)) * (((m.factorial : ℝ) * c0 / 2) *
          ((n : ℝ) ^ (2 - (m : ℝ) * D) * L n ^ m) / (n : ℝ) ^ 2) := by
        field_simp [hfac_pos.ne', hn_pos.ne']; ring
    _ ≤ (16 / (m.factorial : ℝ)) * (hermitePartialSumVar r m n / (n : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hvar_ge (sq_nonneg _)) (by positivity)

/-- **MBB empirical CDF increment bound**: for an LRD stationary Gaussian sequence, a transform
`G` of indicator Hermite rank `m` with `m * D < 1`, and block lengths `l n → ∞` with
`l n = O(n^(1 - ε))` (`ε > 0`), there exists `C > 0` such that eventually, for all `x ≤ y` in
`EReal`,
`∫ ω, ((F_G(y) - F_G(x)) - (F̃_{n, l_n}(y) - F̃_{n, l_n}(x)))^2 ∂P ≤
C * (hermitePartialSumVar r m n / n^2) * (F_G(y) - F_G(x))`. -/
theorem exists_integral_mbbCadlagEmpiricalCDF_sub_sq_le {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℝ} {P : Measure Ω} {r : ℕ → ℝ} {D : ℝ} {L : ℝ → ℝ}
    (hX : IsLRDStationaryGaussianSeq X P r D L) {G : ℝ → ℝ} {m : ℕ}
    (hGr : HasIndicatorHermiteRank G m) (hmD : (m : ℝ) * D < 1)
    {l : ℕ → ℕ} (hl_top : Tendsto l atTop atTop) {ε : ℝ} (hε0 : 0 < ε)
    (hl_O : (fun n : ℕ ↦ (l n : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 - ε))) :
    ∃ C > (0 : ℝ), ∀ᶠ n in atTop, ∀ x y : EReal, x ≤ y →
      ∫ ω, ((subordinatedCDF G y - subordinatedCDF G x) -
          (mbbCadlagEmpiricalCDF (fun j ↦ G (X j ω)) n (l n) y -
            mbbCadlagEmpiricalCDF (fun j ↦ G (X j ω)) n (l n) x)) ^ 2 ∂P ≤
        C * (hermitePartialSumVar r m n / (n : ℝ) ^ 2) *
          (subordinatedCDF G y - subordinatedCDF G x) := by
  obtain ⟨C, hC, hev⟩ := eventually_toeplitz_div_sub_add_one_sq_le hX hmD hl_top hε0 hl_O
  refine ⟨C, hC, hev.mono fun n ⟨hl1, hln, hrat⟩ x y hxy ↦ ?_⟩
  set S : Set ℝ := {z : ℝ | x < (G z : EReal) ∧ (G z : EReal) ≤ y}
  have hS : MeasurableSet S := by
    rw [show S = {z : ℝ | (G z : EReal) ≤ y} \ {z : ℝ | (G z : EReal) ≤ x} by
      ext z; simp only [S, mem_ofPred_eq, Set.mem_sdiff, not_le]; exact and_comm]
    exact (measurableSet_sublevel_le' hGr.measurable y).diff
      (measurableSet_sublevel_le' hGr.measurable x)
  have hind : ∀ z : ℝ, (if (G z : EReal) ≤ y then (1 : ℝ) else 0) -
      (if (G z : EReal) ≤ x then (1 : ℝ) else 0) = S.indicator 1 z := fun z ↦ by
    by_cases hzx : (G z : EReal) ≤ x
    · simp [hzx, hzx.trans hxy,
        Set.indicator_of_notMem (show z ∉ S from fun h ↦ not_lt_of_ge hzx h.1)]
    · by_cases hzy : (G z : EReal) ≤ y
      · simp [hzx, hzy, Set.indicator_of_mem (show z ∈ S from ⟨lt_of_not_ge hzx, hzy⟩)]
      · simp [hzx, hzy, Set.indicator_of_notMem (show z ∉ S from fun h ↦ hzy h.2)]
  have hprob := subordinatedCDF_sub_eq_measureReal_Ioc hGr.measurable hxy
  have hpt : ∀ ω, (subordinatedCDF G y - subordinatedCDF G x) -
        (mbbCadlagEmpiricalCDF (fun j ↦ G (X j ω)) n (l n) y -
          mbbCadlagEmpiricalCDF (fun j ↦ G (X j ω)) n (l n) x) =
      (gaussianReal 0 1).real S -
        (((n - l n + 1 : ℕ) : ℝ) * (l n : ℝ))⁻¹ *
          ∑ j ∈ Finset.range n, (mbbEdgeWeight n (l n) j : ℝ) * S.indicator 1 (X j ω) :=
    fun ω ↦ by
      rw [hprob, mbbCadlagEmpiricalCDF_eq_edgeWeight_sum _ hln y,
        mbbCadlagEmpiricalCDF_eq_edgeWeight_sum _ hln x, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 2; exact Finset.sum_congr rfl fun j _ ↦ by rw [← mul_sub, hind (X j ω)]
  simp_rw [hpt]
  refine (integral_sub_mbbEdgeWeight_set_sq_le hX.stationary hS hGr.one_le (fun q h1 h2 ↦ by
    rw [hermiteCompanionFun_sub_eq_hermiteCoeff_Ioc hGr.measurable hxy q,
      hermiteCompanionFun_eq_zero_of_lt_rank hGr h1 h2 y,
      hermiteCompanionFun_eq_zero_of_lt_rank hGr h1 h2 x, sub_self]) hl1 hln).trans ?_
  rw [hprob]; exact mul_le_mul_of_nonneg_right hrat (sub_nonneg.mpr (subordinatedCDF_mono G hxy))

/-- **MBB empirical CDF left-limit increment bound** on dyadic cells. -/
theorem exists_integral_dyadicCellLeftIncrement_mbbCadlagEmpiricalCDF_sq_le
    {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ} {P : Measure Ω} {r : ℕ → ℝ} {D : ℝ}
    {L : ℝ → ℝ} (hX : IsLRDStationaryGaussianSeq X P r D L) {G : ℝ → ℝ} {m : ℕ}
    (hGr : HasIndicatorHermiteRank G m) (hmD : (m : ℝ) * D < 1)
    {l : ℕ → ℕ} (hl_top : Tendsto l atTop atTop) {ε : ℝ} (hε0 : 0 < ε)
    (hl_O : (fun n : ℕ ↦ (l n : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 - ε))) :
    ∃ C > (0 : ℝ), ∀ᶠ n in atTop, ∀ (Λ : CadlagEReal) (k i : ℕ),
      ∫ ω, (dyadicCellLeftIncrement Λ (subordinatedCDFCadlag G hGr.measurable) k i -
          dyadicCellLeftIncrement Λ (mbbCadlagEmpiricalCDF (fun j ↦ G (X j ω)) n (l n)) k i) ^ 2
          ∂P ≤
        C * (hermitePartialSumVar r m n / (n : ℝ) ^ 2) *
          dyadicCellLeftIncrement Λ (subordinatedCDFCadlag G hGr.measurable) k i := by
  obtain ⟨C, hC, hev⟩ := eventually_toeplitz_div_sub_add_one_sq_le hX hmD hl_top hε0 hl_O
  refine ⟨C, hC, hev.mono fun n ⟨hl1, hln, hrat⟩ Λ k i ↦ ?_⟩
  by_cases hlt : dyadicQuantileEReal Λ k i < dyadicQuantileEReal Λ k (i + 1)
  · set x := dyadicQuantileEReal Λ k i; set y := dyadicQuantileEReal Λ k (i + 1)
    have hy := ne_bot_of_gt hlt
    set S : Set ℝ := {z : ℝ | x < (G z : EReal) ∧ (G z : EReal) < y}
    have hS : MeasurableSet S := by
      rw [show S = {z : ℝ | (G z : EReal) < y} \ {z : ℝ | (G z : EReal) ≤ x} by
        ext z; simp only [S, mem_ofPred_eq, Set.mem_sdiff, not_le]; exact and_comm]
      exact (measurableSet_sublevel_lt' hGr.measurable y).diff
        (measurableSet_sublevel_le' hGr.measurable x)
    have hind : ∀ z : ℝ, (if (G z : EReal) < y then (1 : ℝ) else 0) -
        (if (G z : EReal) ≤ x then (1 : ℝ) else 0) = S.indicator 1 z := fun z ↦ by
      by_cases hzx : (G z : EReal) ≤ x
      · simp [hzx, lt_of_le_of_lt hzx hlt,
          Set.indicator_of_notMem (show z ∉ S from fun h ↦ not_lt_of_ge hzx h.1)]
      · by_cases hzy : (G z : EReal) < y
        · simp [hzx, hzy, Set.indicator_of_mem (show z ∈ S from ⟨lt_of_not_ge hzx, hzy⟩)]
        · simp [hzx, hzy, Set.indicator_of_notMem (show z ∉ S from fun h ↦ hzy h.2)]
    have hprob := subordinatedCDFCadlag_leftLim_sub_eq_measureReal_Ioo hGr.measurable hlt
    have hpt : ∀ ω, dyadicCellLeftIncrement Λ (subordinatedCDFCadlag G hGr.measurable) k i -
          dyadicCellLeftIncrement Λ (mbbCadlagEmpiricalCDF (fun j ↦ G (X j ω)) n (l n)) k i =
        (gaussianReal 0 1).real S -
          (((n - l n + 1 : ℕ) : ℝ) * (l n : ℝ))⁻¹ *
            ∑ j ∈ Finset.range n, (mbbEdgeWeight n (l n) j : ℝ) * S.indicator 1 (X j ω) :=
      fun ω ↦ by
        rw [dyadicCellLeftIncrement_of_lt _ _ hlt, dyadicCellLeftIncrement_of_lt _ _ hlt,
          subordinatedCDFCadlag_apply, hprob, mbbCadlagEmpiricalCDF_leftLim,
          sum_mbbBlockSum_eq_sum_mbbEdgeWeight hln
            (fun j ↦ if (G (X j ω) : EReal) < y then 1 else 0),
          mbbCadlagEmpiricalCDF_eq_edgeWeight_sum _ hln x, ← mul_sub, ← Finset.sum_sub_distrib]
        congr 2; exact Finset.sum_congr rfl fun j _ ↦ by rw [← mul_sub, hind (X j ω)]
    simp_rw [hpt]; rw [dyadicCellLeftIncrement_of_lt _ _ hlt, subordinatedCDFCadlag_apply]
    refine (integral_sub_mbbEdgeWeight_set_sq_le hX.stationary hS hGr.one_le (fun q h1 h2 ↦ by
      rw [hermiteCompanion_leftLim_sub_eq_hermiteCoeff_Ioo hGr.measurable hlt q,
        hermiteCompanionFun_eq_zero_of_lt_rank hGr h1 h2 x, sub_zero]
      exact (hermiteCompanion G hGr.measurable q).leftLim_eq_of_tendsto hy
        (tendsto_const_nhds.congr fun t ↦
          (hermiteCompanionFun_eq_zero_of_lt_rank hGr h1 h2 t).symm)) hl1 hln).trans ?_
    rw [hprob]; exact mul_le_mul_of_nonneg_right hrat (hprob ▸ measureReal_nonneg)
  · simp [dyadicCellLeftIncrement_of_ge _ _ (not_lt.mp hlt)]

private lemma rescaled_cdf_bound_step {C₁ C₂ η v_n v_l F_inc I : ℝ} {n l : ℕ}
    (hC₁ : 0 ≤ C₁) (hvl : 0 < v_l) (hF : 0 ≤ F_inc)
    (hI : I ≤ C₁ * (v_n / (n : ℝ) ^ 2) * F_inc)
    (hrat : ((l : ℝ) / n) ^ 2 * (v_n / v_l) ≤ C₂ * (l : ℝ) ^ (-η)) :
    ((l : ℝ) ^ 2 / v_l) * I ≤ (C₁ * C₂) * (l : ℝ) ^ (-η) * F_inc := by
  calc ((l : ℝ) ^ 2 / v_l) * I
      ≤ ((l : ℝ) ^ 2 / v_l) * (C₁ * (v_n / (n : ℝ) ^ 2) * F_inc) :=
        mul_le_mul_of_nonneg_left hI (div_nonneg (sq_nonneg _) hvl.le)
    _ = C₁ * (((l : ℝ) / n) ^ 2 * (v_n / v_l)) * F_inc := by rw [div_pow]; ring
    _ ≤ C₁ * (C₂ * (l : ℝ) ^ (-η)) * F_inc :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrat hC₁) hF
    _ = (C₁ * C₂) * (l : ℝ) ^ (-η) * F_inc := by ring

/-- **Rescaled MBB empirical CDF increment $L^2$ polynomial decay**: under `0 < ε < 1`,
`((l n)^2 / hermitePartialSumVar r m (l n)) * E[((F_G(y) - F_G(x)) - (F̃(y) - F̃(x)))^2] ≤
C * (l n)^(-η) * (F_G(y) - F_G(x))` eventually, uniformly in `x ≤ y`. -/
theorem exists_integral_rescaled_mbbCadlagEmpiricalCDF_sub_sq_le {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℝ} {P : Measure Ω} {r : ℕ → ℝ} {D : ℝ} {L : ℝ → ℝ}
    (hX : IsLRDStationaryGaussianSeq X P r D L) {G : ℝ → ℝ} {m : ℕ}
    (hGr : HasIndicatorHermiteRank G m) (hmD : (m : ℝ) * D < 1)
    {l : ℕ → ℕ} (hl_top : Tendsto l atTop atTop) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hl_O : (fun n : ℕ ↦ (l n : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 - ε))) :
    ∃ η > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ n in atTop, ∀ x y : EReal, x ≤ y →
      ((l n : ℝ) ^ 2 / hermitePartialSumVar r m (l n)) *
        ∫ ω, ((subordinatedCDF G y - subordinatedCDF G x) -
          (mbbCadlagEmpiricalCDF (fun j ↦ G (X j ω)) n (l n) y -
            mbbCadlagEmpiricalCDF (fun j ↦ G (X j ω)) n (l n) x)) ^ 2 ∂P ≤
        C * (l n : ℝ) ^ (-η) * (subordinatedCDF G y - subordinatedCDF G x) := by
  obtain ⟨C₁, hC₁, hcdf⟩ :=
    exists_integral_mbbCadlagEmpiricalCDF_sub_sq_le hX hGr hmD hl_top hε0 hl_O
  obtain ⟨η, hη, C₂, hC₂, hrat⟩ :=
    hX.exists_hermitePartialSumVar_block_ratio_le_rpow hGr.one_le hmD hl_top hε0 hε1 hl_O
  refine ⟨η, hη, C₁ * C₂, mul_pos hC₁ hC₂, ?_⟩
  filter_upwards [hcdf, hrat,
    hl_top.eventually (hX.lrd.eventually_hermitePartialSumVar_pos hmD)] with n hn hbn hvl x y hxy
  exact rescaled_cdf_bound_step hC₁.le hvl (sub_nonneg.mpr (subordinatedCDF_mono G hxy))
    (hn x y hxy) hbn

/-- **Rescaled MBB empirical CDF left-limit increment $L^2$ polynomial decay** on dyadic cells. -/
theorem exists_integral_rescaled_dyadicCellLeftIncrement_mbbCadlagEmpiricalCDF_sq_le
    {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ} {P : Measure Ω} {r : ℕ → ℝ} {D : ℝ}
    {L : ℝ → ℝ} (hX : IsLRDStationaryGaussianSeq X P r D L) {G : ℝ → ℝ} {m : ℕ}
    (hGr : HasIndicatorHermiteRank G m) (hmD : (m : ℝ) * D < 1)
    {l : ℕ → ℕ} (hl_top : Tendsto l atTop atTop) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hl_O : (fun n : ℕ ↦ (l n : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 - ε))) :
    ∃ η > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ n in atTop, ∀ (Λ : CadlagEReal) (k i : ℕ),
      ((l n : ℝ) ^ 2 / hermitePartialSumVar r m (l n)) *
        ∫ ω, (dyadicCellLeftIncrement Λ (subordinatedCDFCadlag G hGr.measurable) k i -
          dyadicCellLeftIncrement Λ (mbbCadlagEmpiricalCDF (fun j ↦ G (X j ω)) n (l n)) k i) ^ 2
          ∂P ≤
        C * (l n : ℝ) ^ (-η) *
          dyadicCellLeftIncrement Λ (subordinatedCDFCadlag G hGr.measurable) k i := by
  obtain ⟨C₁, hC₁, hcdf⟩ :=
    exists_integral_dyadicCellLeftIncrement_mbbCadlagEmpiricalCDF_sq_le hX hGr hmD hl_top hε0 hl_O
  obtain ⟨η, hη, C₂, hC₂, hrat⟩ :=
    hX.exists_hermitePartialSumVar_block_ratio_le_rpow hGr.one_le hmD hl_top hε0 hε1 hl_O
  refine ⟨η, hη, C₁ * C₂, mul_pos hC₁ hC₂, ?_⟩
  filter_upwards [hcdf, hrat,
    hl_top.eventually (hX.lrd.eventually_hermitePartialSumVar_pos hmD)] with n hn hbn hvl Λ k i
  exact rescaled_cdf_bound_step hC₁.le hvl
    (dyadicCellLeftIncrement_nonneg_of_monotone Λ (subordinatedCDFCadlag_mono G hGr.measurable) k i)
    (hn Λ k i) hbn

end MBBCDFIncrementBounds

/-! ### 3. MBB Conditional and Integrated Three-Term Variance Decompositions -/

section MBBThreeTermBounds

private lemma integral_mbbCenteredSum_sq_three_decomp {n l p : ℕ} (hp : 1 ≤ p)
    {d : ℝ} (hd : d ≠ 0) (Y : ℕ → ℝ) (F_inc J_inc : ℝ) (H : ℕ → ℝ) (m : ℕ) :
    ∫ b, ((Real.sqrt (p : ℝ) * d)⁻¹ *
        mbbCenteredSum (fun j ↦ Y j - (H j / (m.factorial : ℝ)) * J_inc) n l p b) ^ 2
        ∂(mbbUnifProb n l p : Measure (MBBDraw n l p)) ≤
      (3 / ((n - l + 1 : ℕ) : ℝ)) * ∑ i ∈ Finset.range (n - l + 1),
          (d⁻¹ * ∑ s ∈ Finset.range l,
            (Y (i + s) - F_inc - (H (i + s) / (m.factorial : ℝ)) * J_inc)) ^ 2 +
        3 * ((l : ℝ) ^ 2 / d ^ 2) * (F_inc - mbbMean Y n l) ^ 2 +
        3 * ((l : ℝ) ^ 2 / d ^ 2) * (J_inc / (m.factorial : ℝ)) ^ 2 * (mbbMean H n l) ^ 2 := by
  let Z : ℕ → ℝ := fun j ↦ Y j - (H j / (m.factorial : ℝ)) * J_inc
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hN_pos : (0 : ℝ) < ((n - l + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hscale : ((Real.sqrt (p : ℝ) * d)⁻¹) ^ 2 * (p : ℝ) = (d ^ 2)⁻¹ := by
    rw [inv_pow, mul_pow, Real.sq_sqrt hp_pos.le]; field_simp [hp_pos.ne', hd]
  simp_rw [mul_pow]; rw [integral_const_mul, integral_mbbCenteredSum_sq, ← mul_assoc, hscale]
  have hmeanZ : mbbMean Z n l = mbbMean Y n l - (J_inc / (m.factorial : ℝ)) * mbbMean H n l := by
    rw [show Z = fun j ↦ Y j - (J_inc / (m.factorial : ℝ)) * H j by ext j; dsimp only [Z]; ring,
      mbbMean_sub, mbbMean_smul]
  have hblock : ∀ i : ℕ, (d⁻¹ * mbbCenteredBlockSum Z n l i) ^ 2 ≤
      3 * (d⁻¹ * ∑ s ∈ Finset.range l,
          (Y (i + s) - F_inc - (H (i + s) / (m.factorial : ℝ)) * J_inc)) ^ 2 +
        3 * ((l : ℝ) ^ 2 / d ^ 2) * (F_inc - mbbMean Y n l) ^ 2 +
        3 * ((l : ℝ) ^ 2 / d ^ 2) * (J_inc / (m.factorial : ℝ)) ^ 2 * (mbbMean H n l) ^ 2 :=
    fun i ↦ by
      have hdec : d⁻¹ * mbbCenteredBlockSum Z n l i =
          (d⁻¹ * ∑ s ∈ Finset.range l,
            (Y (i + s) - F_inc - (H (i + s) / (m.factorial : ℝ)) * J_inc)) +
          ((l : ℝ) / d) * (F_inc - mbbMean Y n l) +
          ((l : ℝ) / d) * ((J_inc / (m.factorial : ℝ)) * mbbMean H n l) := by
        rw [mbbCenteredBlockSum_def, mbbBlockSum_def, hmeanZ]
        have hsum : ∑ s ∈ Finset.range l,
              (Y (i + s) - F_inc - (H (i + s) / (m.factorial : ℝ)) * J_inc) =
            (∑ s ∈ Finset.range l, Z (i + s)) - (l : ℝ) * F_inc := by
          simp_rw [Z, show ∀ s, Y (i + s) - F_inc - H (i + s) / (m.factorial : ℝ) * J_inc =
              (Y (i + s) - H (i + s) / (m.factorial : ℝ) * J_inc) - F_inc by intro; ring,
            Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [hsum]; field_simp [hd]; ring
      rw [hdec]
      set a := d⁻¹ * ∑ s ∈ Finset.range l,
        (Y (i + s) - F_inc - (H (i + s) / (m.factorial : ℝ)) * J_inc)
      set b := ((l : ℝ) / d) * (F_inc - mbbMean Y n l)
      set c := ((l : ℝ) / d) * ((J_inc / (m.factorial : ℝ)) * mbbMean H n l)
      have h3 : (a + b + c) ^ 2 ≤ 3 * a ^ 2 + 3 * b ^ 2 + 3 * c ^ 2 := by
        nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
      refine h3.trans_eq ?_; dsimp only [b, c]; ring
  rw [show (d ^ 2)⁻¹ * (((n - l + 1 : ℕ) : ℝ)⁻¹ *
      ∑ i ∈ Finset.range (n - l + 1), (mbbCenteredBlockSum Z n l i) ^ 2) =
      ((n - l + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (n - l + 1),
        (d⁻¹ * mbbCenteredBlockSum Z n l i) ^ 2 by
    simp_rw [mul_pow, inv_pow, ← Finset.mul_sum]; ring]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hblock i)
    (inv_nonneg.mpr hN_pos.le)).trans_eq ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul, nsmul_eq_mul,
    mul_add, mul_add, ← mul_assoc, mul_comm _ (3 : ℝ), ← div_eq_mul_inv,
    ← mul_assoc _ ((n - l + 1 : ℕ) : ℝ), inv_mul_cancel₀ hN_pos.ne', one_mul,
    ← mul_assoc _ ((n - l + 1 : ℕ) : ℝ), inv_mul_cancel₀ hN_pos.ne', one_mul]
  simp_rw [mul_pow]

private lemma integral_mbbRemainder_diff_sq_le {n l p : ℕ} (hp : 1 ≤ p) {d : ℝ} (hd : d ≠ 0)
    (Y_hi Y_lo H : ℕ → ℝ) (F_hi F_lo Ftil_hi Ftil_lo J_hi J_lo : ℝ) (m : ℕ)
    (hmean : mbbMean (fun j ↦ Y_hi j - Y_lo j) n l = Ftil_hi - Ftil_lo) :
    ∫ b, ((Real.sqrt (p : ℝ) * d)⁻¹ * ∑ r : Fin p, ∑ s ∈ Finset.range l,
          (Y_hi ((b r).val + s) - Ftil_hi -
            (H ((b r).val + s) - mbbMean H n l) / (m.factorial : ℝ) * J_hi) -
        (Real.sqrt (p : ℝ) * d)⁻¹ * ∑ r : Fin p, ∑ s ∈ Finset.range l,
          (Y_lo ((b r).val + s) - Ftil_lo -
            (H ((b r).val + s) - mbbMean H n l) / (m.factorial : ℝ) * J_lo)) ^ 2
        ∂(mbbUnifProb n l p : Measure (MBBDraw n l p)) ≤
      (3 / ((n - l + 1 : ℕ) : ℝ)) * ∑ i ∈ Finset.range (n - l + 1),
          (d⁻¹ * ∑ s ∈ Finset.range l,
              (Y_hi (i + s) - F_hi - (H (i + s) / (m.factorial : ℝ)) * J_hi) -
            d⁻¹ * ∑ s ∈ Finset.range l,
              (Y_lo (i + s) - F_lo - (H (i + s) / (m.factorial : ℝ)) * J_lo)) ^ 2 +
        3 * ((l : ℝ) ^ 2 / d ^ 2) * ((F_hi - F_lo) - (Ftil_hi - Ftil_lo)) ^ 2 +
        3 * ((l : ℝ) ^ 2 / d ^ 2) * ((J_hi - J_lo) / (m.factorial : ℝ)) ^ 2 *
          (mbbMean H n l) ^ 2 := by
  let Y : ℕ → ℝ := fun j ↦ Y_hi j - Y_lo j
  have hpt : ∀ b : MBBDraw n l p,
      (Real.sqrt (p : ℝ) * d)⁻¹ * ∑ r : Fin p, ∑ s ∈ Finset.range l,
          (Y_hi ((b r).val + s) - Ftil_hi -
            (H ((b r).val + s) - mbbMean H n l) / (m.factorial : ℝ) * J_hi) -
        (Real.sqrt (p : ℝ) * d)⁻¹ * ∑ r : Fin p, ∑ s ∈ Finset.range l,
          (Y_lo ((b r).val + s) - Ftil_lo -
            (H ((b r).val + s) - mbbMean H n l) / (m.factorial : ℝ) * J_lo) =
      (Real.sqrt (p : ℝ) * d)⁻¹ *
        mbbCenteredSum (fun j ↦ Y j - (H j / (m.factorial : ℝ)) * (J_hi - J_lo)) n l p b :=
    fun b ↦ by
      rw [← mul_sub, ← Finset.sum_sub_distrib, mbbCenteredSum_def]
      congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [mbbCenteredBlockSum_eq_sum_sub, ← Finset.sum_sub_distrib,
        show mbbMean (fun j ↦ Y j - (H j / (m.factorial : ℝ)) * (J_hi - J_lo)) n l =
            mbbMean Y n l - ((J_hi - J_lo) / (m.factorial : ℝ)) * mbbMean H n l by
          rw [show (fun j ↦ Y j - (H j / (m.factorial : ℝ)) * (J_hi - J_lo)) =
              fun j ↦ Y j - ((J_hi - J_lo) / (m.factorial : ℝ)) * H j by ext j; ring,
            mbbMean_sub, mbbMean_smul], hmean]
      exact Finset.sum_congr rfl fun s _ ↦ by dsimp only [Y]; ring
  have hsh : ∀ i : ℕ,
      d⁻¹ * ∑ s ∈ Finset.range l,
          (Y_hi (i + s) - F_hi - (H (i + s) / (m.factorial : ℝ)) * J_hi) -
        d⁻¹ * ∑ s ∈ Finset.range l,
          (Y_lo (i + s) - F_lo - (H (i + s) / (m.factorial : ℝ)) * J_lo) =
      d⁻¹ * ∑ s ∈ Finset.range l,
        (Y (i + s) - (F_hi - F_lo) - (H (i + s) / (m.factorial : ℝ)) * (J_hi - J_lo)) :=
    fun i ↦ by
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; exact Finset.sum_congr rfl fun s _ ↦ by dsimp only [Y]; ring
  simp_rw [hpt, hsh]; rw [← hmean]
  exact integral_mbbCenteredSum_sq_three_decomp hp hd Y (F_hi - F_lo) (J_hi - J_lo) H m

/-- **MBB conditional three-term variance decomposition** for arbitrary `x, y : EReal`. -/
theorem integral_mbbEmpiricalHermiteRemainder_sub_sq_le {Ω : Type*} {n l p : ℕ}
    (hp : 1 ≤ p) (X : ℕ → Ω → ℝ) {G : ℝ → ℝ} (hG : Measurable G)
    (m : ℕ) {d : ℝ} (hd : d ≠ 0) (ω : Ω) (x y : EReal) :
    ∫ b, (mbbEmpiricalHermiteRemainder X G hG m d n l p ω b y -
        mbbEmpiricalHermiteRemainder X G hG m d n l p ω b x) ^ 2
        ∂(mbbUnifProb n l p : Measure (MBBDraw n l p)) ≤
      (3 / ((n - l + 1 : ℕ) : ℝ)) * ∑ i ∈ Finset.range (n - l + 1),
          (empiricalHermiteRemainderShift X G hG m d i l ω y -
            empiricalHermiteRemainderShift X G hG m d i l ω x) ^ 2 +
        3 * ((l : ℝ) ^ 2 / d ^ 2) * ((subordinatedCDF G y - subordinatedCDF G x) -
            (mbbCadlagEmpiricalCDF (fun j ↦ G (X j ω)) n l y -
              mbbCadlagEmpiricalCDF (fun j ↦ G (X j ω)) n l x)) ^ 2 +
        3 * ((l : ℝ) ^ 2 / d ^ 2) *
          ((hermiteCompanion G hG m y - hermiteCompanion G hG m x) / (m.factorial : ℝ)) ^ 2 *
          (mbbMean (fun j ↦ aeval (X j ω) (hermite m)) n l) ^ 2 := by
  simp_rw [mbbEmpiricalHermiteRemainder_apply_eq_sum, empiricalHermiteRemainderShift_apply,
    hermiteCompanion_apply]
  exact integral_mbbRemainder_diff_sq_le hp hd
    (fun j ↦ if (G (X j ω) : EReal) ≤ y then (1 : ℝ) else 0)
    (fun j ↦ if (G (X j ω) : EReal) ≤ x then (1 : ℝ) else 0)
    (fun j ↦ aeval (X j ω) (hermite m))
    (subordinatedCDF G y) (subordinatedCDF G x)
    (mbbCadlagEmpiricalCDF (fun j ↦ G (X j ω)) n l y)
    (mbbCadlagEmpiricalCDF (fun j ↦ G (X j ω)) n l x)
    (hermiteCompanionFun G m y) (hermiteCompanionFun G m x) m (by
      simp only [mbbMean_def, mbbBlockSum_def, mbbCadlagEmpiricalCDF_apply,
        Finset.sum_sub_distrib, mul_sub, mul_comm ((n - l + 1 : ℕ) : ℝ) (l : ℝ)])

/-- **MBB conditional three-term variance decomposition** (left-limit dyadic-cell form). -/
theorem integral_dyadicCellLeftIncrement_mbbEmpiricalHermiteRemainder_sq_le {Ω : Type*}
    {n l p : ℕ} (hp : 1 ≤ p) (X : ℕ → Ω → ℝ) {G : ℝ → ℝ} (hG : Measurable G)
    (m : ℕ) {d : ℝ} (hd : d ≠ 0) (ω : Ω) (Λ : CadlagEReal) (k j : ℕ) :
    ∫ b, (dyadicCellLeftIncrement Λ
        (mbbEmpiricalHermiteRemainder X G hG m d n l p ω b) k j) ^ 2
        ∂(mbbUnifProb n l p : Measure (MBBDraw n l p)) ≤
      (3 / ((n - l + 1 : ℕ) : ℝ)) * ∑ i ∈ Finset.range (n - l + 1),
          (dyadicCellLeftIncrement Λ
            (empiricalHermiteRemainderShift X G hG m d i l ω) k j) ^ 2 +
        3 * ((l : ℝ) ^ 2 / d ^ 2) *
          (dyadicCellLeftIncrement Λ (subordinatedCDFCadlag G hG) k j -
            dyadicCellLeftIncrement Λ (mbbCadlagEmpiricalCDF (fun t ↦ G (X t ω)) n l) k j) ^ 2 +
        3 * ((l : ℝ) ^ 2 / d ^ 2) *
          (dyadicCellLeftIncrement Λ (hermiteCompanion G hG m) k j / (m.factorial : ℝ)) ^ 2 *
          (mbbMean (fun t ↦ aeval (X t ω) (hermite m)) n l) ^ 2 := by
  by_cases hlt : dyadicQuantileEReal Λ k j < dyadicQuantileEReal Λ k (j + 1)
  · set x := dyadicQuantileEReal Λ k j; set y := dyadicQuantileEReal Λ k (j + 1)
    simp_rw [dyadicCellLeftIncrement_of_lt _ _ hlt, mbbEmpiricalHermiteRemainder_leftLim_eq_sum,
      mbbEmpiricalHermiteRemainder_apply_eq_sum, empiricalHermiteRemainderShift_leftLim,
      empiricalHermiteRemainderShift_apply, subordinatedCDFCadlag_apply, hermiteCompanion_apply]
    exact integral_mbbRemainder_diff_sq_le hp hd
      (fun t ↦ if (G (X t ω) : EReal) < y then (1 : ℝ) else 0)
      (fun t ↦ if (G (X t ω) : EReal) ≤ x then (1 : ℝ) else 0)
      (fun t ↦ aeval (X t ω) (hermite m))
      ((subordinatedCDFCadlag G hG).leftLim y) (subordinatedCDF G x)
      ((mbbCadlagEmpiricalCDF (fun t ↦ G (X t ω)) n l).leftLim y)
      (mbbCadlagEmpiricalCDF (fun t ↦ G (X t ω)) n l x)
      ((hermiteCompanion G hG m).leftLim y) (hermiteCompanionFun G m x) m (by
        rw [mbbCadlagEmpiricalCDF_leftLim, mbbCadlagEmpiricalCDF_apply]
        simp only [mbbMean_def, mbbBlockSum_def, Finset.sum_sub_distrib, mul_sub,
          mul_comm ((n - l + 1 : ℕ) : ℝ) (l : ℝ), x, y])
  · simp [dyadicCellLeftIncrement_of_ge _ _ (not_lt.mp hlt)]

private lemma memLp_finset_sum_two' {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ι : Type*}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 P) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact MemLp.zero'
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (mem_insert_self a s)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma memLp_two_hermite_seq' {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℝ} {P : Measure Ω} {r : ℕ → ℝ}
    (hX : IsStationaryCenteredGaussianSeq X P r) (m j : ℕ) :
    MemLp (fun ω ↦ aeval (X j ω) (hermite m)) 2 P :=
  hX.memLp_two_comp (by simpa only [TauCeti.eval_hermiteℝ] using
    TauCeti.memLp_two_eval_gaussianReal 0 1 (TauCeti.hermiteℝ m)) j

private lemma memLp_two_ite_seq {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℝ} {P : Measure Ω} {r : ℕ → ℝ}
    (hX : IsStationaryCenteredGaussianSeq X P r) {Q : ℝ → Prop} [DecidablePred Q]
    (hQ : MeasurableSet {z : ℝ | Q z}) (j : ℕ) :
    MemLp (fun ω ↦ if Q (X j ω) then (1 : ℝ) else 0) 2 P :=
  hX.memLp_two_comp (MemLp.of_bound
    (Measurable.ite hQ measurable_const measurable_const).aestronglyMeasurable 1
    (Eventually.of_forall fun z ↦ by split_ifs <;> simp)) j

private lemma memLp_two_mbbMean_hermite {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℝ} {P : Measure Ω} {r : ℕ → ℝ}
    (hX : IsStationaryCenteredGaussianSeq X P r) (m n l : ℕ) :
    MemLp (fun ω ↦ mbbMean (fun j ↦ aeval (X j ω) (hermite m)) n l) 2 P := by
  simp_rw [mbbMean_def, mbbBlockSum_def]
  exact (memLp_finset_sum_two' (Finset.range (n - l + 1)) fun i _ ↦
    memLp_finset_sum_two' (Finset.range l) fun s _ ↦
      memLp_two_hermite_seq' hX m (i + s)).const_mul _

private lemma memLp_two_mbbCDF_pred {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℝ} {P : Measure Ω} {r : ℕ → ℝ}
    (hX : IsStationaryCenteredGaussianSeq X P r) {Q : ℝ → Prop} [DecidablePred Q]
    (hQ : MeasurableSet {z : ℝ | Q z}) (n l : ℕ) :
    MemLp (fun ω ↦ (((n - l + 1 : ℕ) : ℝ) * (l : ℝ))⁻¹ *
      ∑ i ∈ Finset.range (n - l + 1), ∑ s ∈ Finset.range l,
        if Q (X (i + s) ω) then (1 : ℝ) else 0) 2 P :=
  (memLp_finset_sum_two' (Finset.range (n - l + 1)) fun i _ ↦
    memLp_finset_sum_two' (Finset.range l) fun s _ ↦
      memLp_two_ite_seq hX hQ (i + s)).const_mul _

private lemma memLp_two_empRemShift_pred {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℝ} {P : Measure Ω} {r : ℕ → ℝ}
    (hX : IsStationaryCenteredGaussianSeq X P r) {Q : ℝ → Prop} [DecidablePred Q]
    (hQ : MeasurableSet {z : ℝ | Q z}) (m : ℕ) (d cF cJ : ℝ) (s l : ℕ) :
    MemLp (fun ω ↦ d⁻¹ * ∑ i ∈ Finset.range l,
      ((if Q (X (s + i) ω) then (1 : ℝ) else 0) - cF -
        (aeval (X (s + i) ω) (hermite m) / (m.factorial : ℝ)) * cJ)) 2 P := by
  have := hX.isProbabilityMeasure
  exact (memLp_finset_sum_two' (Finset.range l) fun i _ ↦
    ((memLp_two_ite_seq hX hQ (s + i)).sub (memLp_const _)).sub
      (((memLp_two_hermite_seq' hX m (s + i)).const_mul (cJ / (m.factorial : ℝ))).ae_eq
        (Eventually.of_forall fun ω ↦ by ring))).const_mul _

private lemma memLp_two_mbbRem_pred {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℝ} {P : Measure Ω} {r : ℕ → ℝ}
    (hX : IsStationaryCenteredGaussianSeq X P r) {Q : ℝ → Prop} [DecidablePred Q]
    (hQ : MeasurableSet {z : ℝ | Q z}) (m : ℕ) (d cJ : ℝ) (n l p : ℕ) (b : MBBDraw n l p)
    {Ftil : Ω → ℝ} (hFtil : MemLp Ftil 2 P) :
    MemLp (fun ω ↦ (Real.sqrt (p : ℝ) * d)⁻¹ * ∑ r : Fin p, ∑ s ∈ Finset.range l,
      ((if Q (X ((b r).val + s) ω) then (1 : ℝ) else 0) - Ftil ω -
        (aeval (X ((b r).val + s) ω) (hermite m) -
          mbbMean (fun j ↦ aeval (X j ω) (hermite m)) n l) / (m.factorial : ℝ) * cJ)) 2 P :=
  (memLp_finset_sum_two' (Finset.univ : Finset (Fin p)) fun r _ ↦
    memLp_finset_sum_two' (Finset.range l) fun s _ ↦
      ((memLp_two_ite_seq hX hQ ((b r).val + s)).sub hFtil).sub
        ((((memLp_two_hermite_seq' hX m ((b r).val + s)).sub
          (memLp_two_mbbMean_hermite hX m n l)).const_mul (cJ / (m.factorial : ℝ))).ae_eq
          (Eventually.of_forall fun ω ↦ by dsimp only [Pi.sub_apply]; ring))).const_mul _

private lemma three_term_expected_combine {N l : ℕ} (hl1 : 1 ≤ l)
    {C₁ C₂ C₃ γ₁ γ₂ γ₃ v_l F_inc J_div Λ_inc I_cdf I_mean lhs : ℝ} {I_shift : ℕ → ℝ}
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hC₃ : 0 < C₃) (hF_nn : 0 ≤ F_inc)
    (hJ_le : |J_div| ≤ Λ_inc)
    (hdecomp : lhs ≤ (3 / ((N + 1 : ℕ) : ℝ)) * ∑ i ∈ Finset.range (N + 1), I_shift i +
      3 * ((l : ℝ) ^ 2 / v_l) * I_cdf + 3 * ((l : ℝ) ^ 2 / v_l) * J_div ^ 2 * I_mean)
    (h1 : ∀ i ∈ Finset.range (N + 1), I_shift i ≤ C₁ * (l : ℝ) ^ (-γ₁) * F_inc)
    (h2 : ((l : ℝ) ^ 2 / v_l) * I_cdf ≤ C₂ * (l : ℝ) ^ (-γ₂) * F_inc)
    (h3 : ((l : ℝ) ^ 2 / v_l) * I_mean ≤ C₃ * (l : ℝ) ^ (-γ₃)) :
    lhs ≤ max (3 * C₁ + 3 * C₂) (3 * C₃) * (l : ℝ) ^ (-min (min γ₁ γ₂) γ₃) *
      (F_inc + Λ_inc ^ 2) := by
  let η : ℝ := min (min γ₁ γ₂) γ₃
  have hl_ge1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl1
  have hN_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hT1 : (3 / ((N + 1 : ℕ) : ℝ)) * ∑ i ∈ Finset.range (N + 1), I_shift i ≤
      (3 * C₁) * (l : ℝ) ^ (-η) * F_inc := by
    have hsum : ∑ i ∈ Finset.range (N + 1), I_shift i ≤
        ((N + 1 : ℕ) : ℝ) * (C₁ * (l : ℝ) ^ (-γ₁) * F_inc) :=
      (Finset.sum_le_sum h1).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])
    calc (3 / ((N + 1 : ℕ) : ℝ)) * _
        ≤ (3 / ((N + 1 : ℕ) : ℝ)) * (((N + 1 : ℕ) : ℝ) * (C₁ * (l : ℝ) ^ (-γ₁) * F_inc)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (3 * C₁) * (l : ℝ) ^ (-γ₁) * F_inc := by field_simp [hN_pos.ne']
      _ ≤ (3 * C₁) * (l : ℝ) ^ (-η) * F_inc := by
          gcongr; exact (min_le_left _ _).trans (min_le_left _ _)
  have hT2 : 3 * ((l : ℝ) ^ 2 / v_l) * I_cdf ≤ (3 * C₂) * (l : ℝ) ^ (-η) * F_inc := by
    rw [mul_assoc]
    calc 3 * (((l : ℝ) ^ 2 / v_l) * I_cdf)
        ≤ 3 * (C₂ * (l : ℝ) ^ (-γ₂) * F_inc) := mul_le_mul_of_nonneg_left h2 zero_le_three
      _ = (3 * C₂) * (l : ℝ) ^ (-γ₂) * F_inc := by ring
      _ ≤ (3 * C₂) * (l : ℝ) ^ (-η) * F_inc := by
          gcongr; exact (min_le_left _ _).trans (min_le_right _ _)
  have hJ_sq : J_div ^ 2 ≤ Λ_inc ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hJ_le 2
  have hT3 : 3 * ((l : ℝ) ^ 2 / v_l) * J_div ^ 2 * I_mean ≤
      (3 * C₃) * (l : ℝ) ^ (-η) * Λ_inc ^ 2 := by
    rw [show 3 * ((l : ℝ) ^ 2 / v_l) * J_div ^ 2 * I_mean =
        3 * (((l : ℝ) ^ 2 / v_l) * I_mean) * J_div ^ 2 by ring]
    calc 3 * (((l : ℝ) ^ 2 / v_l) * I_mean) * J_div ^ 2
        ≤ 3 * (C₃ * (l : ℝ) ^ (-γ₃)) * Λ_inc ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left h3 zero_le_three) hJ_sq (sq_nonneg _)
            (by positivity)
      _ = (3 * C₃) * (l : ℝ) ^ (-γ₃) * Λ_inc ^ 2 := by ring
      _ ≤ (3 * C₃) * (l : ℝ) ^ (-η) * Λ_inc ^ 2 := by
          gcongr; exact min_le_right _ _
  have hl_nn : 0 ≤ (l : ℝ) ^ (-η) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hcomb : (3 * C₁ + 3 * C₂) * (l : ℝ) ^ (-η) * F_inc +
      (3 * C₃) * (l : ℝ) ^ (-η) * Λ_inc ^ 2 ≤
      max (3 * C₁ + 3 * C₂) (3 * C₃) * (l : ℝ) ^ (-η) * (F_inc + Λ_inc ^ 2) := by
    rw [mul_add]
    exact add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hl_nn) hF_nn)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hl_nn)
        (sq_nonneg _))
  linarith

private lemma integral_le_three_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g₁ g₂ g₃ : Ω → ℝ} (hf : Integrable f P) (h₁ : Integrable g₁ P) (h₂ : Integrable g₂ P)
    (h₃ : Integrable g₃ P) (hle : ∀ ω, f ω ≤ g₁ ω + g₂ ω + g₃ ω) :
    ∫ ω, f ω ∂P ≤ (∫ ω, g₁ ω ∂P) + (∫ ω, g₂ ω ∂P) + (∫ ω, g₃ ω ∂P) :=
  (integral_mono hf ((h₁.add h₂).add h₃) hle).trans_eq
    ((integral_add (h₁.add h₂) h₃).trans (congrArg (· + _) (integral_add h₁ h₂)))

/-- **Integrated expected three-term variance bound for MBB empirical reduction**: under
`IsLRDStationaryGaussianSeq X P r D L`, `HasIndicatorHermiteRank G m`, `m * D < 1`,
`l n → ∞`, and `l n = O(n^(1 - ε))` (`0 < ε < 1`), there exist `η > 0` and `C > 0` independent of
`p, x, y` such that eventually, for all `p ≥ 1` and all `x ≤ y` in `EReal`,
`E[E^*[(S^*_{n, l_n, p}(y) - S^*_{n, l_n, p}(x))^2]] ≤ C * l_n^(-η) * (F_G(x, y) + Λ(x, y)^2)`. -/
theorem exists_integral_mbbEmpiricalHermiteRemainder_sub_sq_le {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℝ} {P : Measure Ω} {r : ℕ → ℝ} {D : ℝ} {L : ℝ → ℝ}
    (hX : IsLRDStationaryGaussianSeq X P r D L) {G : ℝ → ℝ} {m : ℕ}
    (hGr : HasIndicatorHermiteRank G m) (hmD : (m : ℝ) * D < 1)
    {l : ℕ → ℕ} (hl_top : Tendsto l atTop atTop) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hl_O : (fun n : ℕ ↦ (l n : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 - ε))) :
    ∃ η > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ n in atTop, ∀ p : ℕ, 1 ≤ p → ∀ x y : EReal, x ≤ y →
      ∫ ω, (∫ b, (mbbEmpiricalHermiteRemainder X G hGr.measurable m
            (hermitePartialSumScale r m (l n)) n (l n) p ω b y -
          mbbEmpiricalHermiteRemainder X G hGr.measurable m
            (hermitePartialSumScale r m (l n)) n (l n) p ω b x) ^ 2
          ∂(mbbUnifProb n (l n) p : Measure (MBBDraw n (l n) p))) ∂P ≤
        C * (l n : ℝ) ^ (-η) *
          ((subordinatedCDF G y - subordinatedCDF G x) +
            (dehlingTaqquControl G hGr.measurable m y -
              dehlingTaqquControl G hGr.measurable m x) ^ 2) := by
  have := hX.stationary.isProbabilityMeasure
  obtain ⟨γ₁, hγ₁, C₁, hC₁, hdt⟩ :=
    exists_integral_empiricalHermiteRemainderShift_sub_sq_le hX hGr hmD
  obtain ⟨γ₂, hγ₂, C₂, hC₂, hcdf⟩ :=
    exists_integral_rescaled_mbbCadlagEmpiricalCDF_sub_sq_le hX hGr hmD hl_top hε0 hε1 hl_O
  obtain ⟨C₃, hC₃, γ₃, hγ₃, hmean⟩ :=
    exists_integral_rescaled_mbbMean_hermite_sq_le hX hGr.one_le hmD hl_top hε0 hε1 hl_O
  refine ⟨min (min γ₁ γ₂) γ₃, lt_min (lt_min hγ₁ hγ₂) hγ₃,
    max (3 * C₁ + 3 * C₂) (3 * C₃), lt_of_lt_of_le (by positivity) (le_max_right _ _), ?_⟩
  filter_upwards [hl_top.eventually (eventually_ge_atTop 1),
    hl_top.eventually (hX.lrd.eventually_hermitePartialSumScale_pos hmD),
    hcdf, hmean] with n hl1 hd_pos hcdf_n hmean_n p hp x y hxy
  set d := hermitePartialSumScale r m (l n)
  have hd_sq : d ^ 2 = hermitePartialSumVar r m (l n) :=
    hermitePartialSumScale_sq (hX.stationary.hermitePartialSumVar_nonneg m (l n))
  have hcdf_lp : ∀ t : EReal,
      MemLp (fun ω ↦ mbbCadlagEmpiricalCDF (fun j ↦ G (X j ω)) n (l n) t) 2 P := fun t ↦ by
    simpa only [mbbCadlagEmpiricalCDF_apply] using
      memLp_two_mbbCDF_pred hX.stationary (measurableSet_sublevel_le' hGr.measurable t) n (l n)
  have hrem_lp : ∀ (b : MBBDraw n (l n) p) (t : EReal),
      MemLp (fun ω ↦ mbbEmpiricalHermiteRemainder X G hGr.measurable m d n (l n) p ω b t) 2 P :=
    fun b t ↦ by
      simpa only [mbbEmpiricalHermiteRemainder_apply_eq_sum] using
        memLp_two_mbbRem_pred hX.stationary (measurableSet_sublevel_le' hGr.measurable t) m d
          (hermiteCompanionFun G m t) n (l n) p b (hcdf_lp t)
  have hsh_lp : ∀ (i : ℕ) (t : EReal),
      MemLp (fun ω ↦ empiricalHermiteRemainderShift X G hGr.measurable m d i (l n) ω t) 2 P :=
    fun i t ↦ by
      simpa only [empiricalHermiteRemainderShift_apply] using
        memLp_two_empRemShift_pred hX.stationary (measurableSet_sublevel_le' hGr.measurable t) m d
          (subordinatedCDF G t) (hermiteCompanionFun G m t) i (l n)
  have hint_lhs : Integrable (fun ω ↦ ∫ b,
      (mbbEmpiricalHermiteRemainder X G hGr.measurable m d n (l n) p ω b y -
        mbbEmpiricalHermiteRemainder X G hGr.measurable m d n (l n) p ω b x) ^ 2
      ∂(mbbUnifProb n (l n) p : Measure (MBBDraw n (l n) p))) P := by
    simp_rw [integral_mbbUnifProb]
    exact (integrable_finsetSum Finset.univ fun b _ ↦
      ((hrem_lp b y).sub (hrem_lp b x)).integrable_sq).const_mul _
  have hint1_i : ∀ i, Integrable (fun ω ↦
      (empiricalHermiteRemainderShift X G hGr.measurable m d i (l n) ω y -
        empiricalHermiteRemainderShift X G hGr.measurable m d i (l n) ω x) ^ 2) P := fun i ↦
    ((hsh_lp i y).sub (hsh_lp i x)).integrable_sq
  have hint1 := (integrable_finsetSum (Finset.range (n - l n + 1)) fun i _ ↦ hint1_i i).const_mul
    (3 / ((n - l n + 1 : ℕ) : ℝ))
  have hint2 : Integrable (fun ω ↦ 3 * ((l n : ℝ) ^ 2 / d ^ 2) *
      ((subordinatedCDF G y - subordinatedCDF G x) -
        (mbbCadlagEmpiricalCDF (fun j ↦ G (X j ω)) n (l n) y -
          mbbCadlagEmpiricalCDF (fun j ↦ G (X j ω)) n (l n) x)) ^ 2) P :=
    ((memLp_const (subordinatedCDF G y - subordinatedCDF G x)).sub
      ((hcdf_lp y).sub (hcdf_lp x))).integrable_sq.const_mul (3 * ((l n : ℝ) ^ 2 / d ^ 2))
  have hint3 := (memLp_two_mbbMean_hermite hX.stationary m n (l n)).integrable_sq.const_mul
    (3 * ((l n : ℝ) ^ 2 / d ^ 2) *
      ((hermiteCompanion G hGr.measurable m y - hermiteCompanion G hGr.measurable m x) /
        (m.factorial : ℝ)) ^ 2)
  have hmono := integral_le_three_sum hint_lhs hint1 hint2 hint3 fun ω ↦
    integral_mbbEmpiricalHermiteRemainder_sub_sq_le hp X hGr.measurable m hd_pos.ne' ω x y
  rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hint1_i i,
    integral_const_mul, integral_const_mul, hd_sq] at hmono
  have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr m.factorial_pos
  have hJ_le : |(hermiteCompanion G hGr.measurable m y - hermiteCompanion G hGr.measurable m x) /
      (m.factorial : ℝ)| ≤
      dehlingTaqquControl G hGr.measurable m y - dehlingTaqquControl G hGr.measurable m x := by
    rw [abs_div, abs_of_pos hfac_pos]
    exact abs_hermiteCompanion_sub_div_factorial_le_dehlingTaqquControl_sub G hGr.measurable m hxy
  exact three_term_expected_combine hl1 hC₁ hC₂ hC₃ (sub_nonneg.mpr (subordinatedCDF_mono G hxy))
    hJ_le hmono (fun i _ ↦ hdt (l n) hl1 i x y hxy) (hcdf_n x y hxy) hmean_n

/-- **Integrated expected three-term variance bound for MBB empirical reduction** (left-limit
dyadic-cell form): for any control `Λ : CadlagEReal` and dyadic cell `(k, j)`,
`E[E^*[(dyadicCellLeftIncrement Λ S^*_{n, l_n, p} k j)^2]] ≤
C * l_n^(-η) * (dyadicCellLeftIncrement Λ F_G k j + (dyadicCellLeftIncrement Λ Λ_{G, m} k j)^2)`.
-/
theorem exists_integral_dyadicCellLeftIncrement_mbbEmpiricalHermiteRemainder_sq_le
    {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ} {P : Measure Ω} {r : ℕ → ℝ} {D : ℝ}
    {L : ℝ → ℝ} (hX : IsLRDStationaryGaussianSeq X P r D L) {G : ℝ → ℝ} {m : ℕ}
    (hGr : HasIndicatorHermiteRank G m) (hmD : (m : ℝ) * D < 1)
    {l : ℕ → ℕ} (hl_top : Tendsto l atTop atTop) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hl_O : (fun n : ℕ ↦ (l n : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 - ε))) :
    ∃ η > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ n in atTop, ∀ p : ℕ, 1 ≤ p →
      ∀ (Λ : CadlagEReal) (k j : ℕ),
      ∫ ω, (∫ b, (dyadicCellLeftIncrement Λ
            (mbbEmpiricalHermiteRemainder X G hGr.measurable m
              (hermitePartialSumScale r m (l n)) n (l n) p ω b) k j) ^ 2
          ∂(mbbUnifProb n (l n) p : Measure (MBBDraw n (l n) p))) ∂P ≤
        C * (l n : ℝ) ^ (-η) *
          (dyadicCellLeftIncrement Λ (subordinatedCDFCadlag G hGr.measurable) k j +
            (dyadicCellLeftIncrement Λ (dehlingTaqquControl G hGr.measurable m) k j) ^ 2) := by
  have := hX.stationary.isProbabilityMeasure
  obtain ⟨γ₁, hγ₁, C₁, hC₁, hdt⟩ :=
    exists_integral_dyadicCellLeftIncrement_empiricalHermiteRemainderShift_sq_le hX hGr hmD
  obtain ⟨γ₂, hγ₂, C₂, hC₂, hcdf⟩ :=
    exists_integral_rescaled_dyadicCellLeftIncrement_mbbCadlagEmpiricalCDF_sq_le
      hX hGr hmD hl_top hε0 hε1 hl_O
  obtain ⟨C₃, hC₃, γ₃, hγ₃, hmean⟩ :=
    exists_integral_rescaled_mbbMean_hermite_sq_le hX hGr.one_le hmD hl_top hε0 hε1 hl_O
  refine ⟨min (min γ₁ γ₂) γ₃, lt_min (lt_min hγ₁ hγ₂) hγ₃,
    max (3 * C₁ + 3 * C₂) (3 * C₃), lt_of_lt_of_le (by positivity) (le_max_right _ _), ?_⟩
  filter_upwards [hl_top.eventually (eventually_ge_atTop 1),
    hl_top.eventually (hX.lrd.eventually_hermitePartialSumScale_pos hmD),
    hcdf, hmean] with n hl1 hd_pos hcdf_n hmean_n p hp Λ k j
  by_cases hlt : dyadicQuantileEReal Λ k j < dyadicQuantileEReal Λ k (j + 1)
  · set x := dyadicQuantileEReal Λ k j; set y := dyadicQuantileEReal Λ k (j + 1)
    set d := hermitePartialSumScale r m (l n)
    have hd_sq : d ^ 2 = hermitePartialSumVar r m (l n) :=
      hermitePartialSumScale_sq (hX.stationary.hermitePartialSumVar_nonneg m (l n))
    have hcdf_x : MemLp (fun ω ↦ mbbCadlagEmpiricalCDF (fun t ↦ G (X t ω)) n (l n) x) 2 P := by
      simpa only [mbbCadlagEmpiricalCDF_apply] using
        memLp_two_mbbCDF_pred hX.stationary (measurableSet_sublevel_le' hGr.measurable x) n (l n)
    have hcdf_y : MemLp (fun ω ↦
        (mbbCadlagEmpiricalCDF (fun t ↦ G (X t ω)) n (l n)).leftLim y) 2 P := by
      simpa only [mbbCadlagEmpiricalCDF_leftLim] using
        memLp_two_mbbCDF_pred hX.stationary (measurableSet_sublevel_lt' hGr.measurable y) n (l n)
    have hrem_x : ∀ b : MBBDraw n (l n) p,
        MemLp (fun ω ↦ mbbEmpiricalHermiteRemainder X G hGr.measurable m d n (l n) p ω b x) 2 P :=
      fun b ↦ by
        simpa only [mbbEmpiricalHermiteRemainder_apply_eq_sum] using
          memLp_two_mbbRem_pred hX.stationary (measurableSet_sublevel_le' hGr.measurable x) m d
            (hermiteCompanionFun G m x) n (l n) p b hcdf_x
    have hrem_y : ∀ b : MBBDraw n (l n) p, MemLp (fun ω ↦
        (mbbEmpiricalHermiteRemainder X G hGr.measurable m d n (l n) p ω b).leftLim y) 2 P :=
      fun b ↦ by
        simpa only [mbbEmpiricalHermiteRemainder_leftLim_eq_sum] using
          memLp_two_mbbRem_pred hX.stationary (measurableSet_sublevel_lt' hGr.measurable y) m d
            ((hermiteCompanion G hGr.measurable m).leftLim y) n (l n) p b hcdf_y
    have hsh_x : ∀ i : ℕ,
        MemLp (fun ω ↦ empiricalHermiteRemainderShift X G hGr.measurable m d i (l n) ω x) 2 P :=
      fun i ↦ by
        simpa only [empiricalHermiteRemainderShift_apply] using
          memLp_two_empRemShift_pred hX.stationary (measurableSet_sublevel_le' hGr.measurable x)
            m d (subordinatedCDF G x) (hermiteCompanionFun G m x) i (l n)
    have hsh_y : ∀ i : ℕ, MemLp (fun ω ↦
        (empiricalHermiteRemainderShift X G hGr.measurable m d i (l n) ω).leftLim y) 2 P :=
      fun i ↦ by
        simpa only [empiricalHermiteRemainderShift_leftLim] using
          memLp_two_empRemShift_pred hX.stationary (measurableSet_sublevel_lt' hGr.measurable y)
            m d ((subordinatedCDFCadlag G hGr.measurable).leftLim y)
            ((hermiteCompanion G hGr.measurable m).leftLim y) i (l n)
    have hint_lhs : Integrable (fun ω ↦ ∫ b, (dyadicCellLeftIncrement Λ
        (mbbEmpiricalHermiteRemainder X G hGr.measurable m d n (l n) p ω b) k j) ^ 2
        ∂(mbbUnifProb n (l n) p : Measure (MBBDraw n (l n) p))) P := by
      simp_rw [integral_mbbUnifProb, dyadicCellLeftIncrement_of_lt _ _ hlt]
      exact (integrable_finsetSum Finset.univ fun b _ ↦
        ((hrem_y b).sub (hrem_x b)).integrable_sq).const_mul _
    have hint1_i : ∀ i, Integrable (fun ω ↦ (dyadicCellLeftIncrement Λ
        (empiricalHermiteRemainderShift X G hGr.measurable m d i (l n) ω) k j) ^ 2) P := fun i ↦ by
      simp_rw [dyadicCellLeftIncrement_of_lt _ _ hlt]
      exact ((hsh_y i).sub (hsh_x i)).integrable_sq
    have hint1 := (integrable_finsetSum (Finset.range (n - l n + 1)) fun i _ ↦ hint1_i i).const_mul
      (3 / ((n - l n + 1 : ℕ) : ℝ))
    have hint2 : Integrable (fun ω ↦ 3 * ((l n : ℝ) ^ 2 / d ^ 2) *
        (dyadicCellLeftIncrement Λ (subordinatedCDFCadlag G hGr.measurable) k j -
          dyadicCellLeftIncrement Λ
            (mbbCadlagEmpiricalCDF (fun t ↦ G (X t ω)) n (l n)) k j) ^ 2) P := by
      simp_rw [dyadicCellLeftIncrement_of_lt _ _ hlt]
      exact ((memLp_const _).sub (hcdf_y.sub hcdf_x)).integrable_sq.const_mul _
    have hint3 := (memLp_two_mbbMean_hermite hX.stationary m n (l n)).integrable_sq.const_mul
      (3 * ((l n : ℝ) ^ 2 / d ^ 2) *
        (dyadicCellLeftIncrement Λ (hermiteCompanion G hGr.measurable m) k j /
          (m.factorial : ℝ)) ^ 2)
    have hmono := integral_le_three_sum hint_lhs hint1 hint2 hint3 fun ω ↦
      integral_dyadicCellLeftIncrement_mbbEmpiricalHermiteRemainder_sq_le hp X hGr.measurable m
        hd_pos.ne' ω Λ k j
    rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hint1_i i,
      integral_const_mul, integral_const_mul, hd_sq] at hmono
    have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr m.factorial_pos
    have hJ_le : |dyadicCellLeftIncrement Λ (hermiteCompanion G hGr.measurable m) k j /
        (m.factorial : ℝ)| ≤
        dyadicCellLeftIncrement Λ (dehlingTaqquControl G hGr.measurable m) k j := by
      rw [abs_div, abs_of_pos hfac_pos]
      exact abs_dyadicCellLeftIncrement_hermiteCompanion_div_le_control Λ G hGr.measurable m k j
    exact three_term_expected_combine hl1 hC₁ hC₂ hC₃
      (dyadicCellLeftIncrement_nonneg_of_monotone Λ (subordinatedCDFCadlag_mono G hGr.measurable)
        k j)
      hJ_le hmono (fun i _ ↦ hdt (l n) hl1 i Λ k j) (hcdf_n Λ k j) hmean_n
  · simp [dyadicCellLeftIncrement_of_ge _ _ (not_lt.mp hlt)]

end MBBThreeTermBounds

end ProbabilityTheory

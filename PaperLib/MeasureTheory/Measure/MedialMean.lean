module

public import PaperLib.Analysis.SequenceSpace.BanachLimit
public import PaperLib.MeasureTheory.Measure.QuasiInvariantMap
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.NullMeasurable

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Sum
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Measurable Banach Limits (Medial Means) and Equivalent Probability Measures

This file develops two foundational measure-theoretic tools connecting $\sigma$-finite measure
spaces, the Hilbert cube $[0, 1]^{\mathbb{N}}$, and Banach limits (`SequenceSpace.IsBanachLimit`) on
$\ell^\infty(\mathbb{N}, \mathbb{R})$ (`lp (fun _ : ℕ ↦ ℝ) ∞`):

1. **Equivalent probability measures**: every nonzero $\sigma$-finite measure $\mu$ on a measurable
   space admits a mutually absolutely continuous probability measure $\nu$
   (`MeasureTheory.exists_isProbabilityMeasure_mutuallyAbsolutelyContinuous`).
2. **Unit-cube embedding, vanishing-difference invariance, and $\nu$-measurable Banach limits**:
   the canonical embedding `SequenceSpace.unitCubeToLp` of `[0, 1]^ℕ` into
   `lp (fun _ : ℕ ↦ ℝ) ∞`, interval preservation and vanishing-difference invariance for
   `SequenceSpace.IsBanachLimit` (`SequenceSpace.IsBanachLimit.eq_of_tendsto_sub_zero`), and the
   existence, for any Borel probability measure $\nu$ on `[0, 1]^ℕ`, of a Banach limit whose
   restriction to `[0, 1]^ℕ` is $\nu$-null-measurable
   (`MeasureTheory.exists_isBanachLimit_nullMeasurable_on_unitCube`), constructed under standard
   Lean axioms via a Hilbert-space convexity argument in $L^2(\nu)$ and an ultrafilter limit.

## Main declarations

- **Equivalent probability measures**:
  `MeasureTheory.exists_isProbabilityMeasure_mutuallyAbsolutelyContinuous`.
- **Unit-cube embedding and Banach-limit range / vanishing-difference lemmas**:
  `SequenceSpace.unitCubeToLp`, `SequenceSpace.unitCubeToLp_def`,
  `SequenceSpace.unitCubeToLp_apply`, `SequenceSpace.unitCubeToLp_nonneg`,
  `SequenceSpace.unitCubeToLp_le_one`, `SequenceSpace.norm_unitCubeToLp_le_one`,
  `SequenceSpace.IsBanachLimit.apply_smul_one`,
  `SequenceSpace.IsBanachLimit.mem_Icc_of_mem_Icc`,
  `SequenceSpace.IsBanachLimit.apply_unitCubeToLp_mem_Icc`,
  `SequenceSpace.IsBanachLimit.eq_of_tendsto_sub_zero`.
- **Existence of $\nu$-measurable Banach limits (medial means) on `[0, 1]^ℕ`**:
  `MeasureTheory.exists_isBanachLimit_ae_eq_measurable_on_unitCube`,
  `MeasureTheory.exists_isBanachLimit_nullMeasurable_on_unitCube`,
  `MeasureTheory.exists_isBanachLimit_aemeasurable_on_unitCube`,
  `MeasureTheory.exists_isBanachLimit_aestronglyMeasurable_on_unitCube`.
- **Witnesses and sharpness**:
  `MeasureTheory.exists_isProbabilityMeasure_mutuallyAbsolutelyContinuous_count`,
  `MeasureTheory.not_exists_isProbabilityMeasure_mutuallyAbsolutelyContinuous_zero`,
  `MeasureTheory.exists_isBanachLimit_dirac_half`,
  `MeasureTheory.exists_isBanachLimit_dirac_evenIndicator`,
  `SequenceSpace.not_tendsto_sub_zero_evenIndicatorLp`.
-/

public section

open Filter Set
open scoped ENNReal NNReal Topology

/-! ### Part 1: Equivalent probability measure for a nonzero $\sigma$-finite measure -/

namespace MeasureTheory

section EquivalentProbability

variable {α : Type*} [MeasurableSpace α]

/-- Every nonzero $\sigma$-finite measure $\mu$ on a measurable space admits a probability measure
$\nu$ mutually absolutely continuous with $\mu$. -/
theorem exists_isProbabilityMeasure_mutuallyAbsolutelyContinuous
    (μ : Measure α) [SigmaFinite μ] (hμ : μ ≠ 0) :
    ∃ ν : Measure α, IsProbabilityMeasure ν ∧ MutuallyAbsolutelyContinuous μ ν := by
  let S : ℕ → Set α := spanningSets μ
  let c : ℕ → ℝ≥0∞ := fun n ↦ (2 : ℝ≥0∞)⁻¹ ^ (n + 1) / (μ (S n) + 1)
  have hc_ne_zero : ∀ n, c n ≠ 0 := fun n ↦ by
    refine ENNReal.div_ne_zero.2 ⟨?_, ?_⟩
    · exact pow_ne_zero _ (ENNReal.inv_ne_zero.2 (by simp))
    · exact ENNReal.add_ne_top.2 ⟨(measure_spanningSets_lt_top μ n).ne, ENNReal.one_ne_top⟩
  let μ₀ : Measure α := Measure.sum fun n ↦ c n • μ.restrict (S n)
  have hμ₀_le : μ₀ univ ≤ 1 := by
    rw [Measure.sum_apply _ MeasurableSet.univ]
    calc ∑' n : ℕ, (c n • μ.restrict (S n)) univ
        = ∑' n : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (n + 1) * (μ (S n) / (μ (S n) + 1)) := by
          refine tsum_congr fun n ↦ ?_
          rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
          simp only [c, ENNReal.div_eq_inv_mul]
          ring
      _ ≤ ∑' n : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (n + 1) := by
          refine tsum_le_tsum fun n ↦ ?_
          have hdiv : μ (S n) / (μ (S n) + 1) ≤ 1 :=
            ENNReal.div_le_of_le_mul (by rw [one_mul]; exact le_self_add)
          calc (2 : ℝ≥0∞)⁻¹ ^ (n + 1) * (μ (S n) / (μ (S n) + 1))
              ≤ (2 : ℝ≥0∞)⁻¹ ^ (n + 1) * 1 := mul_le_mul_right hdiv _
            _ = (2 : ℝ≥0∞)⁻¹ ^ (n + 1) := mul_one _
      _ = (2 : ℝ≥0∞)⁻¹ * ∑' n : ℕ, (2 : ℝ≥0∞)⁻¹ ^ n := by
          rw [← ENNReal.tsum_mul_left]
          exact tsum_congr fun n ↦ by rw [pow_succ']
      _ = (2 : ℝ≥0∞)⁻¹ * 2 := by rw [ENNReal.tsum_geometric_two]
      _ = 1 := ENNReal.inv_mul_cancel (by norm_num) (by simp)
  have hμ₀_ne_top : μ₀ univ ≠ ∞ := (hμ₀_le.trans_lt ENNReal.one_lt_top).ne
  have hμ_ac_μ₀ : μ ≪ μ₀ := by
    refine Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_
    rw [Measure.sum_apply _ hs, tsum_eq_zero_iff] at hs0
    have hSn : ∀ n, μ (s ∩ S n) = 0 := fun n ↦ by
      have h0 := hs0 n
      rw [smul_apply, smul_eq_mul, Measure.restrict_apply hs, mul_eq_zero] at h0
      exact h0.resolve_left (hc_ne_zero n)
    have hUnion : s = ⋃ n, (s ∩ S n) := by
      rw [← Set.inter_iUnion, iUnion_spanningSets μ, Set.inter_univ]
    rw [hUnion]
    exact measure_iUnion_null hSn
  have hμ₀_ac_μ : μ₀ ≪ μ :=
    Measure.absolutelyContinuous_sum_left fun n ↦
      Measure.smul_absolutelyContinuous.trans Measure.restrict_le_self.absolutelyContinuous
  have hμ₀_ne_zero : μ₀ univ ≠ 0 := by
    intro h0
    apply hμ
    exact Measure.measure_univ_eq_zero.1 (hμ_ac_μ₀ h0)
  let ν : Measure α := (μ₀ univ)⁻¹ • μ₀
  refine ⟨ν, ⟨?_⟩, ?_, ?_⟩
  · change (μ₀ univ)⁻¹ * μ₀ univ = 1
    exact ENNReal.inv_mul_cancel hμ₀_ne_zero hμ₀_ne_top
  · exact hμ_ac_μ₀.smul_right (ENNReal.inv_ne_zero.2 hμ₀_ne_top)
  · exact Measure.smul_absolutelyContinuous.trans hμ₀_ac_μ

end EquivalentProbability

end MeasureTheory

/-! ### Part 2: Unit-cube embedding and Banach-limit vanishing-difference API -/

namespace SequenceSpace

/-- The canonical embedding of the Hilbert cube `[0, 1]^ℕ` into `lp (fun _ : ℕ ↦ ℝ) ∞`. -/
noncomputable def unitCubeToLp (x : ℕ → Set.Icc (0 : ℝ) 1) : lp (fun _ : ℕ ↦ ℝ) ∞ :=
  ⟨fun n ↦ (x n : ℝ), memℓp_infty ⟨1, by
    rintro _ ⟨n, rfl⟩
    dsimp only
    rw [Real.norm_of_nonneg (x n).2.1]
    exact (x n).2.2⟩⟩

/-- Definitional unfolding of `unitCubeToLp` as a sequence. -/
theorem unitCubeToLp_def (x : ℕ → Set.Icc (0 : ℝ) 1) :
    ⇑(unitCubeToLp x) = fun n : ℕ ↦ (x n : ℝ) := by rfl

/-- Coordinate evaluation of `unitCubeToLp`. -/
@[simp]
theorem unitCubeToLp_apply (x : ℕ → Set.Icc (0 : ℝ) 1) (n : ℕ) :
    unitCubeToLp x n = (x n : ℝ) := by rfl

/-- Every sequence embedded from `[0, 1]^ℕ` lies in the nonnegative cone of `ℓ^∞(ℕ, ℝ)`. -/
theorem unitCubeToLp_nonneg (x : ℕ → Set.Icc (0 : ℝ) 1) : 0 ≤ unitCubeToLp x :=
  lp.nonneg_iff.mpr fun n ↦ (x n).2.1

/-- Every sequence embedded from `[0, 1]^ℕ` is coordinatewise bounded above by `1`. -/
theorem unitCubeToLp_le_one (x : ℕ → Set.Icc (0 : ℝ) 1) : unitCubeToLp x ≤ 1 :=
  lp.le_def.mpr fun n ↦ by simpa using (x n).2.2

/-- Every sequence in the unit cube `[0, 1]^ℕ` has `ℓ^∞` norm at most `1`. -/
theorem norm_unitCubeToLp_le_one (x : ℕ → Set.Icc (0 : ℝ) 1) : ‖unitCubeToLp x‖ ≤ 1 :=
  lp.norm_le_of_forall_le zero_le_one fun n ↦ by
    rw [unitCubeToLp_apply, Real.norm_of_nonneg (x n).2.1]
    exact (x n).2.2

/-- Every Banach limit evaluates the constant sequence `c • 1` to `c`. -/
theorem IsBanachLimit.apply_smul_one {f : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)}
    (hf : IsBanachLimit f) (c : ℝ) : f (c • 1) = c := by
  rw [map_smul, smul_eq_mul, hf.map_one, mul_one]

/-- Interval preservation: if every coordinate of `x ∈ ℓ^∞(ℕ, ℝ)` lies in `[a, b]`, then `f x`
lies in `[a, b]` for every Banach limit `f`. -/
theorem IsBanachLimit.mem_Icc_of_mem_Icc {f : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)}
    (hf : IsBanachLimit f) {a b : ℝ} {x : lp (fun _ : ℕ ↦ ℝ) ∞}
    (hx : ∀ n, x n ∈ Set.Icc a b) : f x ∈ Set.Icc a b :=
  ⟨hf.le_apply_of_eventually_le (Eventually.of_forall fun n ↦ (hx n).1),
   hf.apply_le_of_eventually_le (Eventually.of_forall fun n ↦ (hx n).2)⟩

/-- On sequences in `[0, 1]^ℕ`, any Banach limit takes values in `[0, 1]`. -/
theorem IsBanachLimit.apply_unitCubeToLp_mem_Icc {f : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)}
    (hf : IsBanachLimit f) (x : ℕ → Set.Icc (0 : ℝ) 1) :
    f (unitCubeToLp x) ∈ Set.Icc (0 : ℝ) 1 :=
  hf.mem_Icc_of_mem_Icc fun n ↦ (x n).2

/-- Vanishing-difference invariance: if `x n - y n → 0` as `n → ∞`, then `f x = f y` for every
Banach limit `f` on `ℓ^∞(ℕ, ℝ)`. -/
theorem IsBanachLimit.eq_of_tendsto_sub_zero {f : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)}
    (hf : IsBanachLimit f) {x y : lp (fun _ : ℕ ↦ ℝ) ∞}
    (h : Tendsto (fun n ↦ x n - y n) atTop (𝓝 0)) : f x = f y := by
  have hsub : f (x - y) = 0 := hf.apply_eq_of_tendsto (x := x - y) h
  rw [map_sub] at hsub
  linarith

/-- Sharpness witness for `IsBanachLimit.eq_of_tendsto_sub_zero`: the divergent alternating
indicator `evenIndicatorLp` and the constant `(1 / 2) • 1` sequence have the same value `1 / 2`
under every Banach limit (`IsBanachLimit.apply_evenIndicatorLp`), yet their coordinatewise
difference does not tend to `0`. -/
theorem not_tendsto_sub_zero_evenIndicatorLp :
    ¬ Tendsto (fun n ↦ evenIndicatorLp n - ((1 / 2 : ℝ) • (1 : lp (fun _ : ℕ ↦ ℝ) ∞)) n)
        atTop (𝓝 0) := by
  intro h
  have hball : Metric.ball (0 : ℝ) (1 / 4) ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h hball)
  have h2N := hN (2 * N) (by omega)
  have hev : Even (2 * N) := ⟨N, by omega⟩
  simp only [Metric.mem_ball, Real.dist_eq, sub_zero, evenIndicatorLp_apply, hev, ↓reduceIte,
    lp.coeFn_smul, lp.infty_coeFn_one, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] at h2N
  norm_num at h2N

end SequenceSpace

/-! ### Part 3: Existence of $\nu$-measurable Banach limits (medial means) on `[0, 1]^ℕ` -/

namespace MeasureTheory

open SequenceSpace

section Existence

private abbrev UnitCube := ℕ → Set.Icc (0 : ℝ) 1

/-- The `(N + 1)`-term Cesàro average of a bounded real sequence in `ℓ^∞(ℕ, ℝ)`. -/
private noncomputable def cesaro (N : ℕ) (x : lp (fun _ : ℕ ↦ ℝ) ∞) : ℝ :=
  ((N : ℝ) + 1)⁻¹ * ∑ i ∈ Finset.range (N + 1), x i

private lemma cesaro_add (N : ℕ) (x y : lp (fun _ : ℕ ↦ ℝ) ∞) :
    cesaro N (x + y) = cesaro N x + cesaro N y := by
  simp only [cesaro, lp.coeFn_add, Pi.add_apply, Finset.sum_add_distrib, mul_add]

private lemma cesaro_smul (N : ℕ) (c : ℝ) (x : lp (fun _ : ℕ ↦ ℝ) ∞) :
    cesaro N (c • x) = c * cesaro N x := by
  simp only [cesaro, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  ring

private lemma cesaro_one (N : ℕ) : cesaro N 1 = 1 := by
  have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  simp only [cesaro, lp.infty_coeFn_one, Pi.one_apply, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]
  exact inv_mul_cancel₀ hpos.ne'

private lemma cesaro_nonneg {N : ℕ} {x : lp (fun _ : ℕ ↦ ℝ) ∞} (hx : 0 ≤ x) :
    0 ≤ cesaro N x :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ lp.nonneg_iff.mp hx i)

private lemma abs_cesaro_le (N : ℕ) (x : lp (fun _ : ℕ ↦ ℝ) ∞) : |cesaro N x| ≤ ‖x‖ := by
  have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  rw [cesaro, abs_mul, abs_of_pos (inv_pos.2 hpos)]
  calc ((N : ℝ) + 1)⁻¹ * |∑ i ∈ Finset.range (N + 1), x i|
      ≤ ((N : ℝ) + 1)⁻¹ * ∑ i ∈ Finset.range (N + 1), |x i| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ ((N : ℝ) + 1)⁻¹ * ∑ _i ∈ Finset.range (N + 1), ‖x‖ := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
        simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero x i
    _ = ((N : ℝ) + 1)⁻¹ * (((N : ℝ) + 1) * ‖x‖) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ = ‖x‖ := by rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]

private lemma abs_cesaro_shift_sub_le (N : ℕ) (x : lp (fun _ : ℕ ↦ ℝ) ∞) :
    |cesaro N (lpShiftCLM x) - cesaro N x| ≤ 2 * ‖x‖ / ((N : ℝ) + 1) := by
  have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hsum : (∑ i ∈ Finset.range (N + 1), x (i + 1)) -
      (∑ i ∈ Finset.range (N + 1), x i) = x (N + 1) - x 0 := by
    have h1 := Finset.sum_range_succ' (fun i ↦ x i) (N + 1)
    have h2 := Finset.sum_range_succ (fun i ↦ x i) (N + 1)
    linarith
  have hdiff : cesaro N (lpShiftCLM x) - cesaro N x =
      ((N : ℝ) + 1)⁻¹ * (x (N + 1) - x 0) := by
    simp only [cesaro, lpShiftCLM_apply, ← mul_sub, hsum]
  rw [hdiff, abs_mul, abs_of_pos (inv_pos.2 hpos), div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h1 : |x (N + 1)| ≤ ‖x‖ := by
    simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero x (N + 1)
  have h0 : |x 0| ≤ ‖x‖ := by
    simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero x 0
  calc |x (N + 1) - x 0| ≤ |x (N + 1)| + |x 0| := abs_sub _ _
    _ ≤ ‖x‖ + ‖x‖ := add_le_add h1 h0
    _ = 2 * ‖x‖ := (two_mul _).symm

private lemma continuous_cesaro_unitCube (N : ℕ) :
    Continuous (fun x : UnitCube ↦ cesaro N (unitCubeToLp x)) := by
  simp only [cesaro, unitCubeToLp_apply]
  fun_prop

private lemma memLp_cesaro_unitCube (ν : Measure UnitCube) [IsProbabilityMeasure ν] (N : ℕ) :
    MemLp (fun x : UnitCube ↦ cesaro N (unitCubeToLp x)) 2 ν :=
  MemLp.of_bound (continuous_cesaro_unitCube N).aestronglyMeasurable 1 <|
    ae_of_all ν fun x ↦ by
      rw [Real.norm_eq_abs]
      exact (abs_cesaro_le N (unitCubeToLp x)).trans (norm_unitCubeToLp_le_one x)

/-- `L²(ν)` class of the `(N + 1)`-term Cesàro average on `[0, 1]^ℕ`. -/
private noncomputable def cesaroL2 (ν : Measure UnitCube) [IsProbabilityMeasure ν] (N : ℕ) :
    Lp ℝ 2 ν :=
  (memLp_cesaro_unitCube ν N).toLp (fun x : UnitCube ↦ cesaro N (unitCubeToLp x))

private lemma norm_cesaroL2_le_one (ν : Measure UnitCube) [IsProbabilityMeasure ν] (N : ℕ) :
    ‖cesaroL2 ν N‖ ≤ 1 := by
  rw [cesaroL2, Lp.norm_toLp]
  have hle : eLpNorm (fun x : UnitCube ↦ cesaro N (unitCubeToLp x)) 2 ν ≤ 1 := by
    calc eLpNorm (fun x : UnitCube ↦ cesaro N (unitCubeToLp x)) 2 ν
        ≤ ν univ ^ (ENNReal.toReal 2)⁻¹ * ENNReal.ofReal 1 :=
          eLpNorm_le_of_ae_bound (continuous_cesaro_unitCube N).aestronglyMeasurable <|
            ae_of_all ν fun x ↦ by
              rw [Real.norm_eq_abs]
              exact (abs_cesaro_le N (unitCubeToLp x)).trans (norm_unitCubeToLp_le_one x)
      _ = 1 := by simp [measure_univ]
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top hle

/-- Convex combinations in a Hilbert space admit a strongly convergent tail sequence:
given `c : ℕ → E` bounded by `1` in a real Hilbert space `E`, there exist `u_inf : E` and
finite convex combinations `v k` of `{c n | n ≥ k}` converging in norm to `u_inf`. -/
private lemma exists_tail_convex_tendsto {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (c : ℕ → E) (hc : ∀ n, ‖c n‖ ≤ 1) :
    ∃ (u_inf : E) (s : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ),
      (∀ k, ∀ n ∈ s k, k ≤ n) ∧
      (∀ k, ∀ n ∈ s k, 0 ≤ w k n) ∧
      (∀ k, ∑ n ∈ s k, w k n = 1) ∧
      Tendsto (fun k ↦ ∑ n ∈ s k, w k n • c n) atTop (𝓝 u_inf) := by
  let S : ℕ → Set E := fun k ↦ Set.range fun j : ℕ ↦ c (k + j)
  let K : ℕ → Set E := fun k ↦ closure (convexHull ℝ (S k))
  have hK_mono : ∀ {k m : ℕ}, k ≤ m → K m ⊆ K k := fun {k m} hkm ↦ by
    refine closure_mono (convexHull_mono ?_)
    rintro _ ⟨j, rfl⟩
    refine ⟨m - k + j, ?_⟩
    change c (k + (m - k + j)) = c (m + j)
    congr 1
    omega
  have hK_nonempty : ∀ k, (K k).Nonempty := fun k ↦
    ⟨c k, subset_closure (subset_convexHull ℝ (S k) ⟨0, by simp⟩)⟩
  have hK_complete : ∀ k, IsComplete (K k) := fun k ↦ isClosed_closure.isComplete
  have hK_convex : ∀ k, Convex ℝ (K k) := fun k ↦ (convex_convexHull ℝ (S k)).closure
  have hex_min : ∀ k, ∃ u ∈ K k, ‖u‖ = ⨅ x : K k, ‖(x : E)‖ := fun k ↦ by
    obtain ⟨u, huK, hu_min⟩ :=
      exists_norm_eq_iInf_of_complete_convex (hK_nonempty k) (hK_complete k) (hK_convex k) 0
    refine ⟨u, huK, ?_⟩
    simpa [norm_neg] using hu_min
  choose u huK hu_min using hex_min
  have hu_le : ∀ k, ∀ x ∈ K k, ‖u k‖ ≤ ‖x‖ := fun k x hx ↦ by
    rw [hu_min k]
    have hbdd : BddBelow (Set.range fun y : K k ↦ ‖(y : E)‖) :=
      ⟨0, Set.forall_mem_range.2 fun _ ↦ norm_nonneg _⟩
    exact ciInf_le hbdd ⟨x, hx⟩
  have hu_norm_mono : Monotone fun k ↦ ‖u k‖ := fun k m hkm ↦
    hu_le k (u m) (hK_mono hkm (huK m))
  have hu_norm_bdd : BddAbove (Set.range fun k ↦ ‖u k‖) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact (hu_le k (c k) (subset_closure (subset_convexHull ℝ (S k) ⟨0, by simp⟩))).trans (hc k)
  let L : ℝ := ⨆ k, ‖u k‖
  have hL : Tendsto (fun k ↦ ‖u k‖) atTop (𝓝 L) :=
    tendsto_atTop_ciSup hu_norm_mono hu_norm_bdd
  have hsq_tendsto : Tendsto (fun k ↦ ‖u k‖ ^ 2) atTop (𝓝 (L ^ 2)) := hL.pow 2
  have hu_cauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hsq_cauchy : CauchySeq fun k ↦ ‖u k‖ ^ 2 := hsq_tendsto.cauchySeq
    rw [Metric.cauchySeq_iff] at hsq_cauchy
    obtain ⟨N, hN⟩ := hsq_cauchy (ε ^ 2 / 2) (by positivity)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    suffices hdist_sq : ‖u m - u n‖ ^ 2 < ε ^ 2 by
      rw [dist_eq_norm]
      nlinarith [norm_nonneg (u m - u n)]
    have hpar_le : ∀ {k l}, k ≤ l → ‖u l - u k‖ ^ 2 ≤ 2 * (‖u l‖ ^ 2 - ‖u k‖ ^ 2) :=
      fun {k l} hkl ↦ by
        have hmid : (1 / 2 : ℝ) • u k + (1 / 2 : ℝ) • u l ∈ K k :=
          hK_convex k (huK k) (hK_mono hkl (huK l)) (by norm_num) (by norm_num) (by norm_num)
        have hmid_norm : ‖u k‖ ≤ ‖(1 / 2 : ℝ) • (u k + u l)‖ := by
          rw [smul_add]
          exact hu_le k _ hmid
        have h2norm : 2 * ‖u k‖ ≤ ‖u k + u l‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num)] at hmid_norm
          linarith
        have h4sq : 4 * ‖u k‖ ^ 2 ≤ ‖u k + u l‖ ^ 2 := by
          nlinarith [norm_nonneg (u k), norm_nonneg (u k + u l)]
        have hpar := parallelogram_law_with_norm ℝ (u l) (u k)
        rw [add_comm (u l) (u k)] at hpar
        linarith
    rcases le_total m n with hmn | hnm
    · have h1 := hpar_le hmn
      have h2 := hN n hn m hm
      rw [Real.dist_eq, abs_lt] at h2
      rw [norm_sub_rev]
      linarith
    · have h1 := hpar_le hnm
      have h2 := hN m hm n hn
      rw [Real.dist_eq, abs_lt] at h2
      linarith
  obtain ⟨u_inf, hu_inf⟩ := cauchySeq_tendsto_of_complete hu_cauchy
  have hex_v : ∀ k, ∃ (s : Finset ℕ) (w : ℕ → ℝ),
      (∀ n ∈ s, k ≤ n) ∧ (∀ n ∈ s, 0 ≤ w n) ∧ (∑ n ∈ s, w n = 1) ∧
      ‖(∑ n ∈ s, w n • c n) - u k‖ < ((k : ℝ) + 1)⁻¹ := fun k ↦ by
    have hpos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
    obtain ⟨v, hv_hull, hv_dist⟩ :=
      Metric.mem_closure_iff.1 (huK k) (((k : ℝ) + 1)⁻¹) hpos
    rw [convexHull_eq] at hv_hull
    rcases hv_hull with ⟨ι, t, wt, z, hwt0, hwt1, hz, rfl⟩
    have hidx : ∀ i : ι, i ∈ t → ∃ j : ℕ, c (k + j) = z i := fun i hi ↦ hz i hi
    classical
    let idx : ι → ℕ := fun i ↦ if hi : i ∈ t then k + (hidx i hi).choose else k
    have hidx_ge : ∀ i ∈ t, k ≤ idx i := fun i hi ↦ by
      simp only [idx, hi, dite_true]
      exact Nat.le_add_right k _
    have hidx_eq : ∀ i ∈ t, c (idx i) = z i := fun i hi ↦ by
      simp only [idx, hi, dite_true]
      exact (hidx i hi).choose_spec
    let s : Finset ℕ := t.image idx
    let w : ℕ → ℝ := fun n ↦ ∑ i ∈ t with idx i = n, wt i
    refine ⟨s, w, ?_, ?_, ?_, ?_⟩
    · intro n hn
      rcases Finset.mem_image.1 hn with ⟨i, hi, rfl⟩
      exact hidx_ge i hi
    · intro n _
      exact Finset.sum_nonneg fun i hi ↦ hwt0 i (Finset.mem_filter.1 hi).1
    · rw [← hwt1]
      exact Finset.sum_fiberwise_of_maps_to (fun i hi ↦ Finset.mem_image_of_mem idx hi) wt
    · have hcm : t.centerMass wt z = ∑ n ∈ s, w n • c n := by
        rw [Finset.centerMass_eq_of_sum_1 _ _ hwt1]
        have hfib := Finset.sum_fiberwise_of_maps_to (s := t) (t := s) (g := idx)
          (fun i hi ↦ Finset.mem_image_of_mem idx hi) (fun i ↦ wt i • z i)
        rw [← hfib]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rcases Finset.mem_filter.1 hi with ⟨hit, hidx_i⟩
        rw [← hidx_eq i hit, hidx_i]
      rw [← hcm, ← dist_eq_norm, dist_comm]
      exact hv_dist
  choose s w hs_ge hw_nonneg hw_sum hv_close using hex_v
  refine ⟨u_inf, s, w, hs_ge, hw_nonneg, hw_sum, ?_⟩
  rw [Metric.tendsto_atTop] at hu_inf ⊢
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hu_inf (ε / 2) (by positivity)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 / ε)
  refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
  have hk1 : N₁ ≤ k := le_of_max_le_left hk
  have hk2 : N₂ ≤ k := le_of_max_le_right hk
  have h1 : dist (∑ n ∈ s k, w k n • c n) (u k) < ε / 2 := by
    rw [dist_eq_norm]
    refine (hv_close k).trans ?_
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hgt : 2 / ε < (k : ℝ) + 1 := by
      have : (N₂ : ℝ) ≤ (k : ℝ) := Nat.cast_le.2 hk2
      linarith
    rw [inv_lt_iff_one_lt_mul₀ hk_pos]
    have hmul : 2 < ((k : ℝ) + 1) * ε := (div_lt_iff₀ hε).1 hgt
    linarith
  exact (dist_triangle _ (u k) u_inf).trans_lt (by linarith [h1, hN₁ k hk1])

/-- Helper: `Lp.coeFn` distributes over finite sums of scalar multiples of `toLp`. -/
private lemma coeFn_finset_sum_smul_toLp (ν : Measure UnitCube) [IsProbabilityMeasure ν]
    (s : Finset ℕ) (w : ℕ → ℝ) :
    (↑(∑ n ∈ s, w n • cesaroL2 ν n) : UnitCube → ℝ) =ᵐ[ν]
      fun x ↦ ∑ n ∈ s, w n * cesaro n (unitCubeToLp x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℝ 2 ν] with x hx
    rw [Finset.sum_empty, Finset.sum_empty]
    exact hx
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have htoLp : (↑(cesaroL2 ν a) : UnitCube → ℝ) =ᵐ[ν]
        fun x ↦ cesaro a (unitCubeToLp x) :=
      (memLp_cesaro_unitCube ν a).coeFn_toLp
    filter_upwards [Lp.coeFn_add (w a • cesaroL2 ν a) (∑ n ∈ s, w n • cesaroL2 ν n),
      Lp.coeFn_smul (w a) (cesaroL2 ν a), htoLp, ih]
      with x hadd hsmul ha_eq hih
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_insert ha] at hadd hsmul hih ⊢
    rw [hadd, hsmul, ha_eq, hih]

/-- For every Borel probability measure $\nu$ on the Hilbert cube `[0, 1]^ℕ`, there exist a
Banach limit $m \in \ell^\infty(\mathbb{N}, \mathbb{R})^*$ (`IsBanachLimit m`) and a Borel
measurable function $g : [0, 1]^{\mathbb{N}} \to \mathbb{R}$ such that
$m(\iota(x)) = g(x)$ for $\nu$-almost every $x \in [0, 1]^{\mathbb{N}}$. -/
theorem exists_isBanachLimit_ae_eq_measurable_on_unitCube
    (ν : Measure (ℕ → Set.Icc (0 : ℝ) 1)) [IsProbabilityMeasure ν] :
    ∃ (m : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)) (g : (ℕ → Set.Icc (0 : ℝ) 1) → ℝ),
      IsBanachLimit m ∧ Measurable g ∧ (fun x ↦ m (unitCubeToLp x)) =ᵐ[ν] g := by
  obtain ⟨u_inf, s, w, hs_ge, hw_nonneg, hw_sum, hv_tendsto⟩ :=
    exists_tail_convex_tendsto (cesaroL2 ν) (norm_cesaroL2_le_one ν)
  let v : ℕ → Lp ℝ 2 ν := fun k ↦ ∑ n ∈ s k, w k n • cesaroL2 ν n
  let h : ℕ → lp (fun _ : ℕ ↦ ℝ) ∞ → ℝ := fun k x ↦ ∑ n ∈ s k, w k n * cesaro n x
  obtain ⟨φ, hφ_mono, hφ_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hv_tendsto).exists_seq_tendsto_ae
  have hcoe_all : ∀ᵐ x ∂ν, ∀ r : ℕ, (v (φ r) : UnitCube → ℝ) x = h (φ r) (unitCubeToLp x) := by
    rw [ae_all_iff]
    exact fun r ↦ coeFn_finset_sum_smul_toLp ν (s (φ r)) (w (φ r))
  have hu_asm : AEStronglyMeasurable (u_inf : UnitCube → ℝ) ν := Lp.aestronglyMeasurable u_inf
  let g : UnitCube → ℝ := hu_asm.mk (u_inf : UnitCube → ℝ)
  have hg_meas : Measurable g := hu_asm.stronglyMeasurable_mk.measurable
  have hg_ae : (u_inf : UnitCube → ℝ) =ᵐ[ν] g := hu_asm.ae_eq_mk
  let U : Ultrafilter ℕ := Filter.hyperfilter ℕ
  have hU_le : (U : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have hh_bound : ∀ k (x : lp (fun _ : ℕ ↦ ℝ) ∞), |h k x| ≤ ‖x‖ := fun k x ↦ by
    calc |∑ n ∈ s k, w k n * cesaro n x|
        ≤ ∑ n ∈ s k, |w k n * cesaro n x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ s k, w k n * ‖x‖ := Finset.sum_le_sum fun n hn ↦ by
          rw [abs_mul, abs_of_nonneg (hw_nonneg k n hn)]
          exact mul_le_mul_of_nonneg_left (abs_cesaro_le n x) (hw_nonneg k n hn)
      _ = (∑ n ∈ s k, w k n) * ‖x‖ := (Finset.sum_mul _ _ _).symm
      _ = ‖x‖ := by rw [hw_sum k, one_mul]
  let mFun : lp (fun _ : ℕ ↦ ℝ) ∞ → ℝ := fun x ↦ limUnder (U : Filter ℕ) (fun r ↦ h (φ r) x)
  have hm_tendsto : ∀ x : lp (fun _ : ℕ ↦ ℝ) ∞,
      Tendsto (fun r ↦ h (φ r) x) (U : Filter ℕ) (𝓝 (mFun x)) := fun x ↦ by
    have hmem : Set.Icc (-‖x‖) ‖x‖ ∈ Filter.map (fun r ↦ h (φ r) x) (U : Filter ℕ) := by
      rw [Filter.mem_map]
      exact Filter.univ_mem' fun r ↦ abs_le.1 (hh_bound (φ r) x)
    obtain ⟨y, _, hy⟩ := isCompact_Icc.ultrafilter_le_nhds' (U.map fun r ↦ h (φ r) x) hmem
    exact tendsto_nhds_limUnder ⟨y, hy⟩
  have hm_add : ∀ x y : lp (fun _ : ℕ ↦ ℝ) ∞, mFun (x + y) = mFun x + mFun y := fun x y ↦ by
    have hxy : (fun r ↦ h (φ r) (x + y)) = fun r ↦ h (φ r) x + h (φ r) y := by
      ext r
      simp only [h, cesaro_add, mul_add, Finset.sum_add_distrib]
    exact tendsto_nhds_unique (hm_tendsto (x + y)) (hxy ▸ (hm_tendsto x).add (hm_tendsto y))
  have hm_smul : ∀ (c : ℝ) (x : lp (fun _ : ℕ ↦ ℝ) ∞), mFun (c • x) = c * mFun x := fun c x ↦ by
    have hcx : (fun r ↦ h (φ r) (c • x)) = fun r ↦ c * h (φ r) x := by
      ext r
      simp only [h, cesaro_smul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      ring
    exact tendsto_nhds_unique (hm_tendsto (c • x)) (hcx ▸ (hm_tendsto x).const_mul c)
  have hm_bound : ∀ x : lp (fun _ : ℕ ↦ ℝ) ∞, ‖mFun x‖ ≤ 1 * ‖x‖ := fun x ↦ by
    rw [one_mul, Real.norm_eq_abs]
    exact le_of_tendsto' (hm_tendsto x).abs fun r ↦ hh_bound (φ r) x
  have hm_nonneg : ∀ ⦃x : lp (fun _ : ℕ ↦ ℝ) ∞⦄, 0 ≤ x → 0 ≤ mFun x := fun x hx ↦
    ge_of_tendsto' (hm_tendsto x) fun r ↦
      Finset.sum_nonneg fun n hn ↦ mul_nonneg (hw_nonneg (φ r) n hn) (cesaro_nonneg hx)
  have hm_one : mFun 1 = 1 := by
    have h1 : (fun r ↦ h (φ r) 1) = fun _ ↦ (1 : ℝ) := by
      ext r
      simp only [h, cesaro_one, mul_one, hw_sum]
    exact tendsto_nhds_unique (hm_tendsto 1) (h1 ▸ tendsto_const_nhds)
  have hm_shift : ∀ x : lp (fun _ : ℕ ↦ ℝ) ∞, mFun (lpShiftCLM x) = mFun x := fun x ↦ by
    have hdiff_zero : Tendsto (fun r ↦ h (φ r) (lpShiftCLM x) - h (φ r) x) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun r ↦ 2 * ‖x‖ / ((φ r : ℝ) + 1)) (fun r ↦ ?_) ?_
      · rw [Real.norm_eq_abs]
        calc |h (φ r) (lpShiftCLM x) - h (φ r) x|
            = |∑ n ∈ s (φ r), w (φ r) n * (cesaro n (lpShiftCLM x) - cesaro n x)| := by
                simp only [h, ← Finset.sum_sub_distrib, ← mul_sub]
          _ ≤ ∑ n ∈ s (φ r), |w (φ r) n * (cesaro n (lpShiftCLM x) - cesaro n x)| :=
                Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ n ∈ s (φ r), w (φ r) n * (2 * ‖x‖ / ((φ r : ℝ) + 1)) := by
                refine Finset.sum_le_sum fun n hn ↦ ?_
                rw [abs_mul, abs_of_nonneg (hw_nonneg (φ r) n hn)]
                refine mul_le_mul_of_nonneg_left ?_ (hw_nonneg (φ r) n hn)
                refine (abs_cesaro_shift_sub_le n x).trans ?_
                have hle : (φ r : ℝ) + 1 ≤ (n : ℝ) + 1 := by
                  exact_mod_cast Nat.add_le_add_right (hs_ge (φ r) n hn) 1
                exact div_le_div_of_nonneg_left (by positivity) (by positivity) hle
          _ = (∑ n ∈ s (φ r), w (φ r) n) * (2 * ‖x‖ / ((φ r : ℝ) + 1)) :=
                (Finset.sum_mul _ _ _).symm
          _ = 2 * ‖x‖ / ((φ r : ℝ) + 1) := by rw [hw_sum (φ r), one_mul]
      · have hinv : Tendsto (fun r : ℕ ↦ ((φ r : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
          have h1 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
            simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
          exact h1.comp hφ_mono.tendsto_atTop
        simpa [div_eq_mul_inv] using hinv.const_mul (2 * ‖x‖)
    have hsub : mFun (lpShiftCLM x) - mFun x = 0 :=
      tendsto_nhds_unique ((hm_tendsto (lpShiftCLM x)).sub (hm_tendsto x))
        (hdiff_zero.mono_left hU_le)
    linarith
  let mLin : lp (fun _ : ℕ ↦ ℝ) ∞ →ₗ[ℝ] ℝ :=
    { toFun := mFun
      map_add' := hm_add
      map_smul' := fun c x ↦ by simpa using hm_smul c x }
  let m : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) ∞) := mLin.mkContinuous 1 hm_bound
  have hm_banach : IsBanachLimit m :=
    { map_nonneg := hm_nonneg
      map_one := hm_one
      map_shift := hm_shift }
  refine ⟨m, g, hm_banach, hg_meas, ?_⟩
  filter_upwards [hφ_ae, hcoe_all, hg_ae] with x hx_lim hx_coe hx_g
  have hlim_h : Tendsto (fun r ↦ h (φ r) (unitCubeToLp x)) atTop (𝓝 (g x)) := by
    rw [← hx_g]
    exact hx_lim.congr fun r ↦ hx_coe r
  exact (hlim_h.mono_left hU_le).limUnder_eq

/-- For every Borel probability measure $\nu$ on `[0, 1]^ℕ`, there exists a Banach limit $m$ on
`ℓ^∞(ℕ, ℝ)` whose restriction `x ↦ m (unitCubeToLp x)` is $\nu$-null-measurable. -/
theorem exists_isBanachLimit_nullMeasurable_on_unitCube
    (ν : Measure (ℕ → Set.Icc (0 : ℝ) 1)) [IsProbabilityMeasure ν] :
    ∃ m : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) ∞),
      IsBanachLimit m ∧ NullMeasurable (fun x ↦ m (unitCubeToLp x)) ν := by
  obtain ⟨m, g, hm, hg_meas, hmg⟩ := exists_isBanachLimit_ae_eq_measurable_on_unitCube ν
  exact ⟨m, hm, hg_meas.nullMeasurable.congr hmg.symm⟩

/-- For every Borel probability measure $\nu$ on `[0, 1]^ℕ`, there exists a Banach limit $m$ on
`ℓ^∞(ℕ, ℝ)` whose restriction `x ↦ m (unitCubeToLp x)` is `AEMeasurable` with respect to $\nu$. -/
theorem exists_isBanachLimit_aemeasurable_on_unitCube
    (ν : Measure (ℕ → Set.Icc (0 : ℝ) 1)) [IsProbabilityMeasure ν] :
    ∃ m : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) ∞),
      IsBanachLimit m ∧ AEMeasurable (fun x ↦ m (unitCubeToLp x)) ν := by
  obtain ⟨m, g, hm, hg_meas, hmg⟩ := exists_isBanachLimit_ae_eq_measurable_on_unitCube ν
  exact ⟨m, hm, ⟨g, hg_meas, hmg⟩⟩

/-- For every Borel probability measure $\nu$ on `[0, 1]^ℕ`, there exists a Banach limit $m$ on
`ℓ^∞(ℕ, ℝ)` whose restriction `x ↦ m (unitCubeToLp x)` is `AEStronglyMeasurable` with respect to
$\nu$. -/
theorem exists_isBanachLimit_aestronglyMeasurable_on_unitCube
    (ν : Measure (ℕ → Set.Icc (0 : ℝ) 1)) [IsProbabilityMeasure ν] :
    ∃ m : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) ∞),
      IsBanachLimit m ∧ AEStronglyMeasurable (fun x ↦ m (unitCubeToLp x)) ν := by
  obtain ⟨m, g, hm, hg_meas, hmg⟩ := exists_isBanachLimit_ae_eq_measurable_on_unitCube ν
  exact ⟨m, hm, hg_meas.stronglyMeasurable.aestronglyMeasurable.congr hmg.symm⟩

end Existence

/-! ### Part 4: Concrete witnesses and sharpness counterexamples -/

section Witnesses

/-- Concrete witness on `ℕ`: counting measure `Measure.count` admits a mutually absolutely
continuous probability measure. -/
theorem exists_isProbabilityMeasure_mutuallyAbsolutelyContinuous_count :
    ∃ ν : Measure ℕ, IsProbabilityMeasure ν ∧ MutuallyAbsolutelyContinuous Measure.count ν := by
  refine exists_isProbabilityMeasure_mutuallyAbsolutelyContinuous Measure.count ?_
  intro h0
  have h1 : (Measure.count : Measure ℕ) {0} = 1 := by simp
  rw [h0] at h1
  simp at h1

/-- Sharpness witness for `exists_isProbabilityMeasure_mutuallyAbsolutelyContinuous`: the zero
measure on `ℕ` is $\sigma$-finite, yet admits no mutually absolutely continuous probability
measure. -/
theorem not_exists_isProbabilityMeasure_mutuallyAbsolutelyContinuous_zero :
    ¬ ∃ ν : Measure ℕ, IsProbabilityMeasure ν ∧ MutuallyAbsolutelyContinuous (0 : Measure ℕ) ν := by
  rintro ⟨ν, hprob, hmut⟩
  have h1 : ν univ = 1 := hprob.measure_univ
  have h0 : ν univ = 0 := hmut.absolutelyContinuous_right (by simp)
  rw [h0] at h1
  exact zero_ne_one h1

/-- Concrete witness on `[0, 1]^ℕ`: for the Dirac probability measure concentrated at the constant
`1 / 2` sequence, there exists a $\nu$-null-measurable Banach limit taking value `1 / 2` there. -/
theorem exists_isBanachLimit_dirac_half :
    let xHalf : ℕ → Set.Icc (0 : ℝ) 1 := fun _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩
    ∃ m : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) ∞),
      IsBanachLimit m ∧
      NullMeasurable (fun x ↦ m (unitCubeToLp x)) (Measure.dirac xHalf) ∧
      m (unitCubeToLp xHalf) = 1 / 2 := by
  intro xHalf
  obtain ⟨m, hm, hm_null⟩ :=
    exists_isBanachLimit_nullMeasurable_on_unitCube (Measure.dirac xHalf)
  refine ⟨m, hm, hm_null, ?_⟩
  have hconst : unitCubeToLp xHalf = (1 / 2 : ℝ) • (1 : lp (fun _ : ℕ ↦ ℝ) ∞) := by
    ext n
    simp [xHalf]
  rw [hconst, hm.apply_smul_one]

/-- Non-convergent witness on `[0, 1]^ℕ`: for the Dirac probability measure concentrated at the
divergent alternating sequence `(1, 0, 1, 0, …)` in `[0, 1]^ℕ`, there exists a
$\nu$-null-measurable Banach limit evaluating it to `1 / 2`. -/
theorem exists_isBanachLimit_dirac_evenIndicator :
    let xEven : ℕ → Set.Icc (0 : ℝ) 1 := fun n ↦
      if Even n then ⟨1, zero_le_one, le_rfl⟩ else ⟨0, le_rfl, zero_le_one⟩
    ∃ m : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) ∞),
      IsBanachLimit m ∧
      NullMeasurable (fun x ↦ m (unitCubeToLp x)) (Measure.dirac xEven) ∧
      m (unitCubeToLp xEven) = 1 / 2 := by
  intro xEven
  obtain ⟨m, hm, hm_null⟩ :=
    exists_isBanachLimit_nullMeasurable_on_unitCube (Measure.dirac xEven)
  refine ⟨m, hm, hm_null, ?_⟩
  have heq : unitCubeToLp xEven = evenIndicatorLp := by
    ext n
    by_cases hn : Even n <;> simp [xEven, hn]
  rw [heq, hm.apply_evenIndicatorLp]

end Witnesses

end MeasureTheory

end

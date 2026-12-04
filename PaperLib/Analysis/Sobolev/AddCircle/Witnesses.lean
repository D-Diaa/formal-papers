module

public import PaperLib.Analysis.Sobolev.AddCircle.Parity

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.ZetaValues

/-!
# Explicit Harmonic Witnesses and Sharpness Counterexamples on `AddCircle.Sobolev`

This module provides explicit harmonic witnesses, exact operator norms, sharpness
counterexamples, and derivative kernel/range obstructions on `AddCircle.Sobolev T m`
(`[Fact (0 < T)]`):

1. **Non-constant harmonic calculations and exact operator norms**:
   * Nonzero non-constant witnesses `cosModeEvenZeroMean_ne_zero` and `sinModeOdd_ne_zero`
     (`1 ≤ l`), non-constancy `cosMode_not_mem_range_constCLM` and `sinMode_not_mem_range_constCLM`,
     and derivative action `derivOddToEvenZeroMeanCLM_sinModeOdd` / `derivOddEquiv_sinModeOdd`.
   * Exact operator norms `norm_antiderivEvenZeroMeanCLM_eq` (attained at `l = 1`) and
     `norm_derivOddToEvenZeroMeanCLM_eq` (`= 1`, saturated as `l → ∞`).
   * Non-closure of `evenZeroMeanSubmodule T m` under `mulCLM` (`1 ≤ m`) via
     `mulCLM_cosMode_one_self`, `meanCLM_mulCLM_cosMode_one_self`, and
     `mulCLM_cosMode_one_self_not_mem_evenZeroMeanSubmodule`.
2. **Sharpness counterexamples at `m = 0`**:
   * Smooth zero-mean cosine packet `harmonicCosPacket` and continuous lift `harmonicCosPacketCont`
     satisfying `norm_harmonicCosPacket_lt` (`< √(π² T / 12)`), peak/sup-norm identity
     `harmonicCosPacketCont_eval_self` and `norm_harmonicCosPacketCont`, logarithmic lower bound,
     `atTop` divergence, and unboundedness of point evaluation and sup-norm on `Sobolev T 0`.
   * Explicit periodic singular profile `singularEvenProfile` (`|s| ^ (-1/3)` on `[-T/2, T/2)`) in
     `L²(AddCircle T)` (`memLp_singularEvenProfile_two`), yielding
     `singularEvenL2 : evenSubmodule T 0` with `norm_sq_singularEvenL2` (`= 6 * (T / 2) ^ (1 / 3)`),
     while `¬ MemLp w ⊤` and `¬ MemLp (w ^ 2) 2`.
3. **Kernel and range obstructions to inverting `derivCLM`**:
   * `ker_derivCLM_eq_range_constCLM`, `ker_derivEvenToOddCLM`, `not_injective_derivCLM`,
     `not_injective_derivEvenToOddCLM`, `range_derivCLM_eq_zeroMeanSubmodule`, and
     `constCLM_not_mem_range_derivCLM`.

## Main declarations

* Harmonic norms and multiplication: `AddCircle.Sobolev.cosModeEvenZeroMean_ne_zero`,
  `AddCircle.Sobolev.sinModeOdd_ne_zero`, `AddCircle.Sobolev.derivOddEquiv_sinModeOdd`,
  `AddCircle.Sobolev.norm_antiderivEvenZeroMeanCLM_eq`,
  `AddCircle.Sobolev.norm_derivOddToEvenZeroMeanCLM_eq`,
  `AddCircle.Sobolev.mulCLM_cosMode_one_self`,
  `AddCircle.Sobolev.meanCLM_mulCLM_cosMode_one_self`,
  `AddCircle.Sobolev.mulCLM_cosMode_one_self_not_mem_evenZeroMeanSubmodule`.
* Sharpness counterexamples at `m = 0`: `AddCircle.Sobolev.harmonicCosPacket`,
  `AddCircle.Sobolev.harmonicCosPacketCont`,
  `AddCircle.Sobolev.norm_harmonicCosPacket_lt`,
  `AddCircle.Sobolev.tendsto_harmonicCosPacketCont_eval_self`,
  `AddCircle.Sobolev.not_exists_abs_eval_le_mul_norm_harmonicCosPacket`,
  `AddCircle.Sobolev.singularEvenProfile`, `AddCircle.Sobolev.singularEvenL2`,
  `AddCircle.Sobolev.norm_sq_singularEvenL2`,
  `AddCircle.Sobolev.not_memLp_singularEvenProfile_top`,
  `AddCircle.Sobolev.not_memLp_sq_singularEvenProfile_two`.
* Derivative kernel and range obstructions:
  `AddCircle.Sobolev.ker_derivCLM_eq_range_constCLM`,
  `AddCircle.Sobolev.ker_derivEvenToOddCLM`,
  `AddCircle.Sobolev.range_derivCLM_eq_zeroMeanSubmodule`,
  `AddCircle.Sobolev.constCLM_not_mem_range_derivCLM`.
-/

public section
noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace Real

namespace AddCircle.Sobolev

private theorem submodule_norm_eq {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {p : Submodule ℝ E} (x : p) : ‖x‖ = ‖(x : E)‖ := rfl

/-! ### Non-Constant Harmonic Calculations and Exact Operator Norms -/

section HarmonicNorms
variable (T : ℝ) [hT : Fact (0 < T)] (m : ℕ)

/-- Positive-frequency cosine harmonics `cosMode T m l` (`1 ≤ l`) are nonzero. -/
theorem cosMode_ne_zero {l : ℕ} (hl : 1 ≤ l) : cosMode T m l ≠ 0 := by
  intro h0
  have hpos : 0 < (T / 2) * derivWeightSq T m l :=
    mul_pos (half_pos hT.out) (derivWeightSq_pos T m l)
  rw [← norm_sq_cosMode_of_pos T m hl, h0, norm_zero, sq, mul_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Positive-frequency sine harmonics `sinMode T m l` (`1 ≤ l`) are nonzero. -/
theorem sinMode_ne_zero {l : ℕ} (hl : 1 ≤ l) : sinMode T m l ≠ 0 := by
  intro h0
  have hpos : 0 < (T / 2) * derivWeightSq T m l :=
    mul_pos (half_pos hT.out) (derivWeightSq_pos T m l)
  rw [← norm_sq_sinMode_of_pos T m hl, h0, norm_zero, sq, mul_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Bundled cosine harmonics `cosModeEvenZeroMean T m hl` (`1 ≤ l`) are nonzero. -/
theorem cosModeEvenZeroMean_ne_zero {l : ℕ} (hl : 1 ≤ l) : cosModeEvenZeroMean T m hl ≠ 0 := by
  intro h
  have hc := congrArg Subtype.val h
  simp only [coe_cosModeEvenZeroMean, Submodule.coe_zero] at hc
  exact cosMode_ne_zero T m hl hc

/-- Bundled sine harmonics `sinModeOdd T m l` (`1 ≤ l`) are nonzero. -/
theorem sinModeOdd_ne_zero {l : ℕ} (hl : 1 ≤ l) : sinModeOdd T m l ≠ 0 := by
  intro h
  have hc := congrArg Subtype.val h
  simp only [coe_sinModeOdd, Submodule.coe_zero] at hc
  exact sinMode_ne_zero T m hl hc

/-- Positive-frequency cosine harmonics (`1 ≤ l`) are non-constant in `Sobolev T m`. -/
theorem cosMode_not_mem_range_constCLM {l : ℕ} (hl : 1 ≤ l) :
    cosMode T m l ∉ Set.range (constCLM T m) := by
  rintro ⟨c, hc⟩
  have h := congrArg (cosCoeff T m l) hc
  have hl0 : l ≠ 0 := by omega
  simp [hl0] at h

/-- Positive-frequency sine harmonics (`1 ≤ l`) are non-constant in `Sobolev T m`. -/
theorem sinMode_not_mem_range_constCLM {l : ℕ} (hl : 1 ≤ l) :
    sinMode T m l ∉ Set.range (constCLM T m) := by
  rintro ⟨c, hc⟩
  have h := congrArg (sinCoeff T m l) hc
  have hl0 : l ≠ 0 := by omega
  simp [hl0] at h

/-- Action of `derivOddToEvenZeroMeanCLM T m` on `sinModeOdd T (m + 1) l` (`1 ≤ l`). -/
@[simp] theorem derivOddToEvenZeroMeanCLM_sinModeOdd {l : ℕ} (hl : 1 ≤ l) :
    derivOddToEvenZeroMeanCLM T m (sinModeOdd T (m + 1) l) =
      (2 * Real.pi * l / T) • cosModeEvenZeroMean T m hl := by
  apply Subtype.ext
  rw [coe_derivOddToEvenZeroMeanCLM, coe_sinModeOdd, derivCLM_sinMode,
    Submodule.coe_smul_of_tower, coe_cosModeEvenZeroMean]

/-- Action of `derivOddEquiv T m` on `sinModeOdd T (m + 1) l` (`1 ≤ l`). -/
theorem derivOddEquiv_sinModeOdd {l : ℕ} (hl : 1 ≤ l) :
    derivOddEquiv T m (sinModeOdd T (m + 1) l) =
      (2 * Real.pi * l / T) • cosModeEvenZeroMean T m hl := by
  rw [derivOddEquiv_apply, derivOddToEvenZeroMeanCLM_sinModeOdd]

/-- The fundamental cosine mode `cosModeEvenZeroMean T m le_rfl` (`l = 1`) attains the sharp upper
bound on `antiderivEvenZeroMeanCLM T m`. -/
theorem norm_antiderivEvenZeroMeanCLM_cosMode_one :
    ‖antiderivEvenZeroMeanCLM T m (cosModeEvenZeroMean T m le_rfl)‖ =
      √(1 + T ^ 3 / (4 * Real.pi ^ 2 * (T * derivWeightSq T m 1))) *
        ‖cosModeEvenZeroMean T m le_rfl‖ := by
  have hT0 : 0 < T := hT.out
  have hpi : 0 < Real.pi := Real.pi_pos
  have hw1 : 0 < derivWeightSq T m 1 := derivWeightSq_pos T m 1
  have hrad : 0 ≤ 1 + T ^ 3 / (4 * Real.pi ^ 2 * (T * derivWeightSq T m 1)) := by positivity
  refine (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [antiderivEvenZeroMeanCLM_cosModeEvenZeroMean T m le_rfl, mul_pow, Real.sq_sqrt hrad,
    submodule_norm_eq, submodule_norm_eq, Submodule.coe_smul_of_tower,
    coe_sinModeOdd, coe_cosModeEvenZeroMean, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    norm_sq_sinMode_of_pos T (m + 1) le_rfl, norm_sq_cosMode_of_pos T m le_rfl, derivWeightSq_succ]
  push_cast
  have hTne : T ≠ 0 := hT0.ne'
  have hpine : Real.pi ≠ 0 := hpi.ne'
  have hwne : derivWeightSq T m 1 ≠ 0 := hw1.ne'
  field_simp; ring

/-- Exact operator norm of the periodic antiderivative `antiderivEvenZeroMeanCLM T m`, attained at
the fundamental harmonic `l = 1`. -/
theorem norm_antiderivEvenZeroMeanCLM_eq :
    ‖antiderivEvenZeroMeanCLM T m‖ =
      √(1 + T ^ 3 / (4 * Real.pi ^ 2 * (T * derivWeightSq T m 1))) := by
  refine le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
      (norm_antiderivEvenZeroMeanCLM_le T m)) ?_
  set φ₁ := cosModeEvenZeroMean T m le_rfl
  have hφ₁ : 0 < ‖φ₁‖ := norm_pos_iff.2 (cosModeEvenZeroMean_ne_zero T m le_rfl)
  have hle := (antiderivEvenZeroMeanCLM T m).le_opNorm φ₁
  rw [norm_antiderivEvenZeroMeanCLM_cosMode_one T m] at hle
  exact le_of_mul_le_mul_right hle hφ₁

/-- Asymptotic saturation of the squared-norm ratio of `derivOddToEvenZeroMeanCLM T m` along
`sinModeOdd T (m + 1) (k + 1)` as `k → ∞`. -/
theorem tendsto_norm_sq_derivOdd_sinModeOdd_div :
    Tendsto (fun k : ℕ ↦
        ‖derivOddToEvenZeroMeanCLM T m (sinModeOdd T (m + 1) (k + 1))‖ ^ 2 /
          ‖sinModeOdd T (m + 1) (k + 1)‖ ^ 2)
      atTop (𝓝 1) := by
  have hT0 : 0 < T := hT.out
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcongr : (fun k : ℕ ↦
      ‖derivOddToEvenZeroMeanCLM T m (sinModeOdd T (m + 1) (k + 1))‖ ^ 2 /
        ‖sinModeOdd T (m + 1) (k + 1)‖ ^ 2) =
      fun k : ℕ ↦ 1 - (1 + (2 * Real.pi * ((k + 1 : ℕ) : ℝ) / T) ^ 2 *
        derivWeightSq T m (k + 1))⁻¹ := by
    ext k
    have hl : 1 ≤ k + 1 := Nat.succ_pos k
    rw [derivOddToEvenZeroMeanCLM_sinModeOdd T m hl, submodule_norm_eq, submodule_norm_eq,
      Submodule.coe_smul_of_tower, coe_cosModeEvenZeroMean, coe_sinModeOdd, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs, norm_sq_cosMode_of_pos T m hl,
      norm_sq_sinMode_of_pos T (m + 1) hl, derivWeightSq_succ, Int.cast_natCast]
    set A : ℝ := (2 * Real.pi * ((k + 1 : ℕ) : ℝ) / T) ^ 2 * derivWeightSq T m (k + 1)
    have h1A : 1 + A ≠ 0 := by have := derivWeightSq_pos T m (k + 1); positivity
    have hTne : T ≠ 0 := hT0.ne'
    calc (2 * Real.pi * ((k + 1 : ℕ) : ℝ) / T) ^ 2 * (T / 2 * derivWeightSq T m (k + 1)) /
            (T / 2 * (1 + A))
        = (T / 2 * A) / (T / 2 * (1 + A)) := by simp only [A]; ring
      _ = 1 - (1 + A)⁻¹ := by field_simp; ring
  rw [hcongr]
  conv_rhs => rw [show (1 : ℝ) = 1 - 0 by ring]
  refine tendsto_const_nhds.sub ?_
  have hlim : Tendsto (fun k : ℕ ↦ ((2 * Real.pi / T) ^ 2)⁻¹ * (((k + 1 : ℕ) : ℝ))⁻¹)
      atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      (tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))).const_mul
        ((2 * Real.pi / T) ^ 2)⁻¹
  refine squeeze_zero (fun k ↦ by have := derivWeightSq_pos T m (k + 1); positivity)
    (fun k ↦ ?_) hlim
  have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
  have hw1 : 1 ≤ derivWeightSq T m (k + 1) := one_le_derivWeightSq T m (k + 1)
  have hle : (2 * Real.pi / T) ^ 2 * ((k + 1 : ℕ) : ℝ) ≤
      1 + (2 * Real.pi * ((k + 1 : ℕ) : ℝ) / T) ^ 2 * derivWeightSq T m (k + 1) := by
    have hsq : ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
    have hprod : ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 * derivWeightSq T m (k + 1) :=
      hsq.trans (le_mul_of_one_le_right (sq_nonneg _) hw1)
    have hmul := mul_le_mul_of_nonneg_left hprod (sq_nonneg (2 * Real.pi / T))
    calc (2 * Real.pi / T) ^ 2 * ((k + 1 : ℕ) : ℝ)
        ≤ (2 * Real.pi / T) ^ 2 * (((k + 1 : ℕ) : ℝ) ^ 2 * derivWeightSq T m (k + 1)) := hmul
      _ = (2 * Real.pi * ((k + 1 : ℕ) : ℝ) / T) ^ 2 * derivWeightSq T m (k + 1) := by ring
      _ ≤ 1 + (2 * Real.pi * ((k + 1 : ℕ) : ℝ) / T) ^ 2 * derivWeightSq T m (k + 1) := by linarith
  rw [← mul_inv]
  exact inv_anti₀ (by positivity) hle

/-- Exact operator norm `‖derivOddToEvenZeroMeanCLM T m‖ = 1`, saturated in the high-frequency
limit `l → ∞`. -/
theorem norm_derivOddToEvenZeroMeanCLM_eq : ‖derivOddToEvenZeroMeanCLM T m‖ = 1 := by
  refine le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
      rw [submodule_norm_eq, submodule_norm_eq, coe_derivOddToEvenZeroMeanCLM, one_mul]
      exact norm_derivCLM_le T u.1) ?_
  have hsq : 1 ≤ ‖derivOddToEvenZeroMeanCLM T m‖ ^ 2 := by
    refine le_of_tendsto' (tendsto_norm_sq_derivOdd_sinModeOdd_div T m) fun k ↦ ?_
    set ψ := sinModeOdd T (m + 1) (k + 1)
    have hψ : 0 < ‖ψ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 (sinModeOdd_ne_zero T (m + 1)
      (Nat.succ_pos k)))
    rw [div_le_iff₀ hψ, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((derivOddToEvenZeroMeanCLM T m).le_opNorm ψ) 2
  nlinarith [norm_nonneg (derivOddToEvenZeroMeanCLM T m)]

end HarmonicNorms

section NonClosureMul
variable (T : ℝ) [Fact (0 < T)] {m : ℕ} (hm : 1 ≤ m)

/-- Double-angle product identity `φ₁² = (1 / 2) • (1 + φ₂)` in `Sobolev T m` (`1 ≤ m`). -/
theorem mulCLM_cosMode_one_self :
    mulCLM T hm (cosMode T m 1) (cosMode T m 1) =
      (1 / 2 : ℝ) • (constCLM T m 1 + cosMode T m 2) := by
  apply toContinuousMap_injective T hm; ext x
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
  simp only [toContinuousMap_mulCLM_apply, map_smul, map_add, ContinuousMap.smul_apply,
    ContinuousMap.add_apply, smul_eq_mul, toContinuousMap_constCLM_apply,
    toContinuousMap_cosMode_apply]
  have h2 : 2 * Real.pi * (2 : ℕ) * x / T = 2 * (2 * Real.pi * (1 : ℕ) * x / T) := by
    push_cast; ring
  rw [h2, Real.cos_two_mul]; ring

/-- Spatial mean of `φ₁²` is `1 / 2` (`1 ≤ m`). -/
theorem meanCLM_mulCLM_cosMode_one_self :
    meanCLM T m (mulCLM T hm (cosMode T m 1) (cosMode T m 1)) = 1 / 2 := by
  rw [mulCLM_cosMode_one_self]; simp

/-- `evenZeroMeanSubmodule T m` (`1 ≤ m`) is not closed under multiplication: `φ₁ ∈
evenZeroMeanSubmodule T m`, whereas `φ₁² ∉ evenZeroMeanSubmodule T m`. -/
theorem mulCLM_cosMode_one_self_not_mem_evenZeroMeanSubmodule :
    mulCLM T hm (cosMode T m 1) (cosMode T m 1) ∉ evenZeroMeanSubmodule T m := by
  intro h
  have hm0 := (mem_evenZeroMeanSubmodule_iff.1 h).2
  rw [meanCLM_mulCLM_cosMode_one_self] at hm0
  norm_num at hm0

end NonClosureMul

/-! ### Sharpness Counterexamples at `m = 0` -/

section HarmonicPacket
variable (T : ℝ) [hT : Fact (0 < T)]

omit T hT in
private theorem Icc_one_succ (k : ℕ) : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
  ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

/-- Smooth zero-mean harmonic cosine packet `∑_{l=1}^N l⁻¹ cos(2π l (s - s₀) / T)` in
`Sobolev T 0`. -/
def harmonicCosPacket (N : ℕ) (s₀ : AddCircle T) : Sobolev T 0 :=
  ∑ l ∈ Finset.Icc 1 N, (l : ℝ)⁻¹ • shift T 0 (-s₀) (cosMode T 0 l)

/-- Continuous representative `C(AddCircle T, ℝ)` of `harmonicCosPacket T N s₀`, lifted via
`Sobolev T 1`. -/
def harmonicCosPacketCont (N : ℕ) (s₀ : AddCircle T) : C(AddCircle T, ℝ) :=
  ∑ l ∈ Finset.Icc 1 N,
    (l : ℝ)⁻¹ • toContinuousMap T (le_rfl : 1 ≤ 1) (shift T 1 (-s₀) (cosMode T 1 l))

/-- `toLp T 0 (harmonicCosPacket T N s₀)` agrees almost everywhere with `harmonicCosPacketCont`. -/
theorem ae_toLp_harmonicCosPacket (N : ℕ) (s₀ : AddCircle T) :
    (toLp T 0 (harmonicCosPacket T N s₀) : AddCircle T → ℝ) =ᵐ[volume]
      harmonicCosPacketCont T N s₀ := by
  let u₁ : Sobolev T 1 := ∑ l ∈ Finset.Icc 1 N, (l : ℝ)⁻¹ • shift T 1 (-s₀) (cosMode T 1 l)
  have hinc : inclusion (Nat.zero_le 1) u₁ = harmonicCosPacket T N s₀ := by
    simp [u₁, harmonicCosPacket, map_sum, map_smul]
  have hcont : toContinuousMap T (le_rfl : 1 ≤ 1) u₁ = harmonicCosPacketCont T N s₀ := by
    simp [u₁, harmonicCosPacketCont, map_sum, map_smul]
  rw [← hinc, ← hcont, toLp_inclusion]
  exact ae_toLp_eq_toContinuousMap T (le_rfl : 1 ≤ 1) u₁

/-- Exact squared `Sobolev T 0` norm of `harmonicCosPacket T N s₀`. -/
theorem norm_sq_harmonicCosPacket (N : ℕ) (s₀ : AddCircle T) :
    ‖harmonicCosPacket T N s₀‖ ^ 2 =
      (T / 2) * ∑ l ∈ Finset.Icc 1 N, ((l : ℝ) ^ 2)⁻¹ := by
  have hshift : harmonicCosPacket T N s₀ =
      shift T 0 (-s₀) (∑ l ∈ Finset.Icc 1 N, (l : ℝ)⁻¹ • cosMode T 0 l) := by
    simp [harmonicCosPacket, map_sum, map_smul]
  rw [hshift, LinearIsometryEquiv.norm_map]; clear hshift
  induction N with
  | zero => simp
  | succ k ih =>
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [Icc_one_succ, Finset.sum_insert hnot, Finset.sum_insert hnot, add_comm, norm_add_sq_real,
      ih, sum_inner]
    have horth : (∑ l ∈ Finset.Icc 1 k,
        ⟪(l : ℝ)⁻¹ • cosMode T 0 l, ((k + 1 : ℕ) : ℝ)⁻¹ • cosMode T 0 (k + 1)⟫_ℝ) = 0 := by
      refine Finset.sum_eq_zero fun l hl ↦ ?_
      have hne : l ≠ k + 1 := by have := (Finset.mem_Icc.1 hl).2; omega
      rw [real_inner_smul_left, real_inner_smul_right, inner_cosMode_cosMode]
      simp [hne]
    rw [horth, mul_zero, add_zero, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      norm_sq_cosMode_of_pos T 0 (Nat.succ_pos k), derivWeightSq_zero_order, mul_one, inv_pow]
    ring

/-- Uniform strict `Sobolev T 0` squared-norm bound `‖harmonicCosPacket T N s₀‖ ^ 2 < π² T / 12`. -/
theorem norm_sq_harmonicCosPacket_lt (N : ℕ) (s₀ : AddCircle T) :
    ‖harmonicCosPacket T N s₀‖ ^ 2 < Real.pi ^ 2 * T / 12 := by
  have hT0 : 0 < T := hT.out
  rw [norm_sq_harmonicCosPacket]
  have hmem : N + 1 ∉ Finset.Icc 1 N := by simp
  have hsub : ∑ l ∈ Finset.Icc 1 N, ((l : ℝ) ^ 2)⁻¹ <
      ∑ l ∈ insert (N + 1) (Finset.Icc 1 N), ((l : ℝ) ^ 2)⁻¹ := by
    rw [Finset.sum_insert hmem]
    have hpos : 0 < (((N + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by positivity
    linarith
  have hle : ∑ l ∈ insert (N + 1) (Finset.Icc 1 N), ((l : ℝ) ^ 2)⁻¹ ≤ Real.pi ^ 2 / 6 := by
    simpa only [one_div] using
      sum_le_hasSum (insert (N + 1) (Finset.Icc 1 N)) (fun n _ ↦ by positivity) hasSum_zeta_two
  calc (T / 2) * ∑ l ∈ Finset.Icc 1 N, ((l : ℝ) ^ 2)⁻¹
      < (T / 2) * (Real.pi ^ 2 / 6) := mul_lt_mul_of_pos_left (hsub.trans_le hle) (half_pos hT0)
    _ = Real.pi ^ 2 * T / 12 := by ring

/-- Uniform strict `Sobolev T 0` norm bound `‖harmonicCosPacket T N s₀‖ < √(π² T / 12)`. -/
theorem norm_harmonicCosPacket_lt (N : ℕ) (s₀ : AddCircle T) :
    ‖harmonicCosPacket T N s₀‖ < √(Real.pi ^ 2 * T / 12) := by
  rw [← Real.sqrt_sq (norm_nonneg _)]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) (norm_sq_harmonicCosPacket_lt T N s₀)

/-- Peak evaluation of `harmonicCosPacketCont T N s₀` at `s₀` equals the `N`-th harmonic number. -/
@[simp] theorem harmonicCosPacketCont_eval_self (N : ℕ) (s₀ : AddCircle T) :
    harmonicCosPacketCont T N s₀ s₀ = ∑ l ∈ Finset.Icc 1 N, (l : ℝ)⁻¹ := by
  simp only [harmonicCosPacketCont, ContinuousMap.coe_sum, Finset.sum_apply,
    ContinuousMap.smul_apply, smul_eq_mul, toContinuousMap_shift_apply, add_neg_cancel]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [show (0 : AddCircle T) = ((0 : ℝ) : AddCircle T) by simp, toContinuousMap_cosMode_apply]
  simp

/-- The `C⁰` supremum norm of `harmonicCosPacketCont T N s₀` equals its value at `s₀`. -/
theorem norm_harmonicCosPacketCont (N : ℕ) (s₀ : AddCircle T) :
    ‖harmonicCosPacketCont T N s₀‖ = ∑ l ∈ Finset.Icc 1 N, (l : ℝ)⁻¹ := by
  have hnn : 0 ≤ ∑ l ∈ Finset.Icc 1 N, (l : ℝ)⁻¹ :=
    Finset.sum_nonneg fun l _ ↦ inv_nonneg.2 (Nat.cast_nonneg l)
  refine le_antisymm ((ContinuousMap.norm_le _ hnn).2 fun s ↦ ?_) ?_
  · simp only [harmonicCosPacketCont, ContinuousMap.coe_sum, Finset.sum_apply,
      ContinuousMap.smul_apply, smul_eq_mul, toContinuousMap_shift_apply]
    obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective (s + -s₀)
    rw [← hx]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
    rw [toContinuousMap_cosMode_apply, abs_mul, abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg l))]
    exact mul_le_of_le_one_right (inv_nonneg.2 (Nat.cast_nonneg l)) (Real.abs_cos_le_one _)
  · calc ∑ l ∈ Finset.Icc 1 N, (l : ℝ)⁻¹
        = ‖harmonicCosPacketCont T N s₀ s₀‖ := by
          rw [Real.norm_eq_abs, harmonicCosPacketCont_eval_self, abs_of_nonneg hnn]
      _ ≤ ‖harmonicCosPacketCont T N s₀‖ := ContinuousMap.norm_coe_le_norm _ s₀

/-- Logarithmic lower bound `log (N + 1) ≤ harmonicCosPacketCont T N s₀ s₀`. -/
theorem log_le_harmonicCosPacketCont_eval_self (N : ℕ) (s₀ : AddCircle T) :
    Real.log ((N : ℝ) + 1) ≤ harmonicCosPacketCont T N s₀ s₀ := by
  rw [harmonicCosPacketCont_eval_self]
  induction N with
  | zero => simp
  | succ k ih =>
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [Icc_one_succ, Finset.sum_insert hnot]
    set a : ℝ := (k : ℝ) + 1
    have ha : 0 < a := by positivity
    have hstep : Real.log (a + 1) - Real.log a ≤ a⁻¹ := by
      rw [← Real.log_div (by positivity) ha.ne']
      exact (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by field_simp; ring)
    have hcast : ((k + 1 : ℕ) : ℝ) + 1 = a + 1 := by simp [a]
    have hinv : ((k + 1 : ℕ) : ℝ)⁻¹ = a⁻¹ := by simp [a]
    rw [hcast, hinv]; linarith

/-- Pointwise divergence `harmonicCosPacketCont T N s₀ s₀ → +∞` as `N → ∞`. -/
theorem tendsto_harmonicCosPacketCont_eval_self (s₀ : AddCircle T) :
    Tendsto (fun N : ℕ ↦ harmonicCosPacketCont T N s₀ s₀) atTop atTop :=
  tendsto_atTop_mono (fun N ↦ log_le_harmonicCosPacketCont_eval_self T N s₀)
    (Real.tendsto_log_atTop.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))

/-- Point evaluation at `s₀` on smooth zero-mean packets is unbounded with respect to the
`Sobolev T 0` norm. -/
theorem not_exists_abs_eval_le_mul_norm_harmonicCosPacket (s₀ : AddCircle T) :
    ¬ ∃ C : ℝ, ∀ N : ℕ, |harmonicCosPacketCont T N s₀ s₀| ≤ C * ‖harmonicCosPacket T N s₀‖ := by
  rintro ⟨C, hC⟩
  set B : ℝ := max C 0 * √(Real.pi ^ 2 * T / 12)
  obtain ⟨N, hN⟩ := (tendsto_harmonicCosPacketCont_eval_self T s₀).eventually_gt_atTop B |>.exists
  have hle : harmonicCosPacketCont T N s₀ s₀ ≤ B := by
    calc harmonicCosPacketCont T N s₀ s₀
        ≤ |harmonicCosPacketCont T N s₀ s₀| := le_abs_self _
      _ ≤ C * ‖harmonicCosPacket T N s₀‖ := hC N
      _ ≤ max C 0 * ‖harmonicCosPacket T N s₀‖ :=
          mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg _)
      _ ≤ B := mul_le_mul_of_nonneg_left (norm_harmonicCosPacket_lt T N s₀).le (le_max_right C 0)
  linarith

/-- The `C⁰` supremum norm on smooth zero-mean packets is unbounded with respect to the
`Sobolev T 0` norm. -/
theorem not_exists_supNorm_le_mul_norm_harmonicCosPacket (s₀ : AddCircle T) :
    ¬ ∃ C : ℝ, ∀ N : ℕ, ‖harmonicCosPacketCont T N s₀‖ ≤ C * ‖harmonicCosPacket T N s₀‖ := by
  intro ⟨C, hC⟩
  refine not_exists_abs_eval_le_mul_norm_harmonicCosPacket T s₀ ⟨C, fun N ↦ ?_⟩
  rw [← Real.norm_eq_abs]
  exact (ContinuousMap.norm_coe_le_norm _ s₀).trans (hC N)

end HarmonicPacket

section SingularProfile
variable (T : ℝ) [hT : Fact (0 < T)]

/-- Periodic singular profile `w(s) = |s| ^ (-1/3)` on the fundamental interval `[-T/2, T/2)`
(`w(0) = 0`), lifted to `AddCircle T` via `AddCircle.equivIco T (-T / 2)`. -/
def singularEvenProfile (s : AddCircle T) : ℝ :=
  |(AddCircle.equivIco T (-T / 2) s : ℝ)| ^ (-(1 : ℝ) / 3)

/-- `singularEvenProfile T` evaluates to `0` at `0 : AddCircle T`. -/
@[simp] theorem singularEvenProfile_zero : singularEvenProfile T 0 = 0 := by
  have h0 : (0 : ℝ) ∈ Ico (-T / 2) (-T / 2 + T) := ⟨by linarith [hT.out], by linarith [hT.out]⟩
  rw [singularEvenProfile, show (0 : AddCircle T) = ((0 : ℝ) : AddCircle T) by simp,
    AddCircle.equivIco_coe_of_mem h0, abs_zero, Real.zero_rpow (by norm_num)]

/-- Evaluation of `singularEvenProfile T` on `[-T / 2, T / 2)`. -/
theorem singularEvenProfile_coe_of_mem {x : ℝ} (hx : x ∈ Ico (-T / 2) (T / 2)) :
    singularEvenProfile T (x : AddCircle T) = |x| ^ (-(1 : ℝ) / 3) := by
  have hx' : x ∈ Ico (-T / 2) (-T / 2 + T) := by convert hx using 2; ring
  rw [singularEvenProfile, AddCircle.equivIco_coe_of_mem hx']

/-- Measurability of `singularEvenProfile T` on `AddCircle T`. -/
theorem measurable_singularEvenProfile : Measurable (singularEvenProfile T) :=
  (continuous_abs.measurable.comp
    (measurable_subtype_coe.comp (AddCircle.measurableEquivIco T (-T / 2)).measurable)).pow_const _

private theorem intervalIntegrable_abs_rpow_pos :
    IntervalIntegrable (fun x : ℝ ↦ |x| ^ (-(2 : ℝ) / 3)) volume 0 (T / 2) := by
  have hr := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := T / 2)
    (by norm_num : (-1 : ℝ) < -(2 : ℝ) / 3)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (half_pos hT.out).le] at hr ⊢
  exact hr.congr_fun (fun x hx ↦ by rw [abs_of_pos hx.1]) measurableSet_Ioc

private theorem intervalIntegrable_abs_rpow_neg :
    IntervalIntegrable (fun x : ℝ ↦ |x| ^ (-(2 : ℝ) / 3)) volume (-T / 2) 0 := by
  rw [IntervalIntegrable.iff_comp_neg, show -(-T / 2) = T / 2 by ring, neg_zero]
  simpa only [abs_neg] using (intervalIntegrable_abs_rpow_pos T).symm

private theorem intervalIntegrable_abs_rpow_neg_two_thirds :
    IntervalIntegrable (fun x : ℝ ↦ |x| ^ (-(2 : ℝ) / 3)) volume (-T / 2) (T / 2) :=
  (intervalIntegrable_abs_rpow_neg T).trans (intervalIntegrable_abs_rpow_pos T)

private theorem sq_singularEvenProfile_eq_on_Ioo {x : ℝ} (hx : x ∈ Ioo (-T / 2) (T / 2)) :
    (singularEvenProfile T (x : AddCircle T)) ^ 2 = |x| ^ (-(2 : ℝ) / 3) := by
  rw [singularEvenProfile_coe_of_mem T (Ioo_subset_Ico_self hx)]
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [abs_zero, Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num)]; norm_num
  · rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg x)]; norm_num

/-- `singularEvenProfile T` belongs to `L²(AddCircle T, volume)`. -/
theorem memLp_singularEvenProfile_two :
    MemLp (singularEvenProfile T) 2 (volume : Measure (AddCircle T)) := by
  rw [memLp_two_iff_integrable_sq (measurable_singularEvenProfile T).aestronglyMeasurable,
    ← (AddCircle.measurePreserving_mk T (-T / 2)).integrable_comp
      ((measurable_singularEvenProfile T).pow_const 2).aestronglyMeasurable]
  change IntegrableOn (fun x : ℝ ↦ (singularEvenProfile T (x : AddCircle T)) ^ 2)
    (Ioc (-T / 2) (-T / 2 + T)) volume
  rw [show -T / 2 + T = T / 2 by ring, ← integrableOn_congr_set_ae Ioo_ae_eq_Ioc]
  have hint : IntegrableOn (fun x : ℝ ↦ |x| ^ (-(2 : ℝ) / 3)) (Ioo (-T / 2) (T / 2)) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith [hT.out])).1
      (intervalIntegrable_abs_rpow_neg_two_thirds T))
  exact hint.congr_fun (fun x hx ↦ (sq_singularEvenProfile_eq_on_Ioo T hx).symm) measurableSet_Ioo

omit hT in
private theorem ae_ne_half_period : ∀ᵐ x : ℝ ∂volume, x ≠ T / 2 := by
  rw [ae_iff]; simp

private theorem integral_sq_singularEvenProfile :
    ∫ s : AddCircle T, (singularEvenProfile T s) ^ 2 = 6 * (T / 2) ^ ((1 : ℝ) / 3) := by
  rw [← AddCircle.intervalIntegral_preimage T (-T / 2), show -T / 2 + T = T / 2 by ring]
  have hae : ∀ᵐ x ∂volume, x ∈ uIoc (-T / 2) (T / 2) →
      (singularEvenProfile T (x : AddCircle T)) ^ 2 = |x| ^ (-(2 : ℝ) / 3) := by
    filter_upwards [ae_ne_half_period T] with x hxT hx
    rw [uIoc_of_le (by linarith [hT.out])] at hx
    exact sq_singularEvenProfile_eq_on_Ioo T ⟨hx.1, lt_of_le_of_ne hx.2 hxT⟩
  rw [intervalIntegral.integral_congr_ae hae, ← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_abs_rpow_neg T) (intervalIntegrable_abs_rpow_pos T)]
  have hsymm : (∫ x in (-T / 2)..0, |x| ^ (-(2 : ℝ) / 3)) =
      ∫ x in 0..(T / 2), |x| ^ (-(2 : ℝ) / 3) := by
    have h := intervalIntegral.integral_comp_neg (fun x : ℝ ↦ |x| ^ (-(2 : ℝ) / 3))
      (a := -T / 2) (b := 0)
    rw [neg_zero, show -(-T / 2) = T / 2 by ring] at h
    simpa only [abs_neg] using h
  have hright : (∫ x in 0..(T / 2), |x| ^ (-(2 : ℝ) / 3)) =
      3 * (T / 2) ^ ((1 : ℝ) / 3) := by
    have hc : ∀ᵐ x ∂volume, x ∈ uIoc 0 (T / 2) →
        |x| ^ (-(2 : ℝ) / 3) = x ^ (-(2 : ℝ) / 3) := by
      refine Eventually.of_forall fun x hx ↦ ?_
      rw [uIoc_of_le (half_pos hT.out).le] at hx; rw [abs_of_pos hx.1]
    rw [intervalIntegral.integral_congr_ae hc,
      integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(2 : ℝ) / 3)),
      show -(2 : ℝ) / 3 + 1 = (1 : ℝ) / 3 by norm_num, Real.zero_rpow (by norm_num)]
    ring
  rw [hsymm, hright]; ring

private def singularEvenSobolev : Sobolev T 0 :=
  (equivLpZero T).symm ((memLp_singularEvenProfile_two T).toLp (singularEvenProfile T))

private theorem singularEvenSobolev_mem_evenSubmodule :
    singularEvenSobolev T ∈ evenSubmodule T 0 := by
  rw [mem_evenSubmodule_iff_sinCoeff]
  intro l _
  rw [sinCoeff_eq_integral, inclusion_refl,
    ← AddCircle.intervalIntegral_preimage T (-T / 2), show -T / 2 + T = T / 2 by ring]
  have hae_w : (toLp T 0 (singularEvenSobolev T) : AddCircle T → ℝ) =ᵐ[volume]
      singularEvenProfile T := by
    rw [toLp_zero, singularEvenSobolev, LinearIsometryEquiv.apply_symm_apply]
    exact (memLp_singularEvenProfile_two T).coeFn_toLp
  have hae_sin : (toLp T 0 (sinMode T 0 l) : AddCircle T → ℝ) =ᵐ[volume]
      toContinuousMap T (le_rfl : 1 ≤ 1) (sinMode T 1 l) := by
    rw [← inclusion_sinMode T (Nat.zero_le 1) l, toLp_inclusion]
    exact ae_toLp_eq_toContinuousMap T (le_rfl : 1 ≤ 1) (sinMode T 1 l)
  have hae_pull := (AddCircle.measurePreserving_mk T (-T / 2)).quasiMeasurePreserving.ae_eq_comp
    (hae_w.mul hae_sin)
  rw [show -T / 2 + T = T / 2 by ring] at hae_pull
  have hae_int : ∀ᵐ x ∂volume, x ∈ uIoc (-T / 2) (T / 2) →
      toLp T 0 (singularEvenSobolev T) (x : AddCircle T) *
        toLp T 0 (sinMode T 0 l) (x : AddCircle T) =
      |x| ^ (-(1 : ℝ) / 3) * Real.sin (2 * Real.pi * l * x / T) := by
    rw [← ae_restrict_iff' measurableSet_uIoc, uIoc_of_le (by linarith [hT.out])]
    filter_upwards [hae_pull, ae_restrict_of_ae (ae_ne_half_period T),
      ae_restrict_mem measurableSet_Ioc] with x hx1 hxT hxI
    change toLp T 0 (singularEvenSobolev T) (x : AddCircle T) *
        toLp T 0 (sinMode T 0 l) (x : AddCircle T) =
      singularEvenProfile T (x : AddCircle T) *
        toContinuousMap T (le_rfl : 1 ≤ 1) (sinMode T 1 l) (x : AddCircle T) at hx1
    rw [hx1, singularEvenProfile_coe_of_mem T ⟨hxI.1.le, lt_of_le_of_ne hxI.2 hxT⟩,
      toContinuousMap_sinMode_apply]
  rw [intervalIntegral.integral_congr_ae hae_int]
  set g : ℝ → ℝ := fun x ↦ |x| ^ (-(1 : ℝ) / 3) * Real.sin (2 * Real.pi * l * x / T)
  have hodd : (∫ x in (-T / 2)..(T / 2), g (-x)) = -(∫ x in (-T / 2)..(T / 2), g x) := by
    have hfun : (fun x ↦ g (-x)) = fun x ↦ -g x := by
      ext x; dsimp only [g]
      rw [abs_neg, show 2 * Real.pi * (l : ℝ) * (-x) / T = -(2 * Real.pi * l * x / T) by ring,
        Real.sin_neg, mul_neg]
    rw [hfun, intervalIntegral.integral_neg]
  have hcomp := intervalIntegral.integral_comp_neg g (a := -T / 2) (b := T / 2)
  rw [show -(-T / 2) = T / 2 by ring, show -(T / 2) = -T / 2 by ring] at hcomp
  have hzero : ∫ x in (-T / 2)..(T / 2), g x = 0 := by linarith
  rw [hzero, mul_zero]

/-- Explicit even `H⁰` witness `w(s) = |s| ^ (-1/3)` in `evenSubmodule T 0`. -/
def singularEvenL2 : evenSubmodule T 0 :=
  ⟨singularEvenSobolev T, singularEvenSobolev_mem_evenSubmodule T⟩

/-- `toLp T 0 (singularEvenL2 T)` agrees almost everywhere with `singularEvenProfile T`. -/
theorem ae_toLp_singularEvenL2 :
    (toLp T 0 (singularEvenL2 T : Sobolev T 0) : AddCircle T → ℝ) =ᵐ[volume]
      singularEvenProfile T := by
  rw [toLp_zero]; change (equivLpZero T (singularEvenSobolev T) : AddCircle T → ℝ) =ᵐ[volume] _
  rw [singularEvenSobolev, LinearIsometryEquiv.apply_symm_apply]
  exact (memLp_singularEvenProfile_two T).coeFn_toLp

/-- Exact squared `Sobolev T 0` norm `‖singularEvenL2 T‖ ^ 2 = 6 * (T / 2) ^ (1 / 3)`. -/
theorem norm_sq_singularEvenL2 :
    ‖(singularEvenL2 T : Sobolev T 0)‖ ^ 2 = 6 * (T / 2) ^ ((1 : ℝ) / 3) := by
  change ‖singularEvenSobolev T‖ ^ 2 = _
  rw [singularEvenSobolev, LinearIsometryEquiv.norm_map, ← real_inner_self_eq_norm_sq,
    MeasureTheory.L2.inner_def]
  have hae := (memLp_singularEvenProfile_two T).coeFn_toLp
  have hint : (∫ s : AddCircle T,
      inner ℝ (((memLp_singularEvenProfile_two T).toLp (singularEvenProfile T)) s)
        (((memLp_singularEvenProfile_two T).toLp (singularEvenProfile T)) s)) =
      ∫ s : AddCircle T, (singularEvenProfile T s) ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [hae] with s hs
    simp [hs, sq]
  rw [hint, integral_sq_singularEvenProfile]

/-- `singularEvenProfile T` is essentially unbounded
(`¬ MemLp (singularEvenProfile T) ⊤ volume`). -/
theorem not_memLp_singularEvenProfile_top :
    ¬ MemLp (singularEvenProfile T) ⊤ (volume : Measure (AddCircle T)) := by
  intro htop
  have hfin : eLpNormEssSup (singularEvenProfile T) volume ≠ ⊤ := by
    have hlt : eLpNormEssSup (singularEvenProfile T) volume < ⊤ := by
      simpa [eLpNorm, htop.aestronglyMeasurable] using htop.eLpNorm_lt_top
    exact hlt.ne
  set M : ℝ := max (eLpNormEssSup (singularEvenProfile T) volume).toReal 1
  have hM0 : 0 < M := zero_lt_one.trans_le (le_max_right _ _)
  have hae : ∀ᵐ s ∂(volume : Measure (AddCircle T)), singularEvenProfile T s ≤ M := by
    filter_upwards [ae_le_eLpNormEssSup (f := singularEvenProfile T) (μ := volume)] with s hs
    have hle : ‖singularEvenProfile T s‖ ≤
        (eLpNormEssSup (singularEvenProfile T) volume).toReal := by
      rw [← ENNReal.toReal_ofReal (norm_nonneg (singularEvenProfile T s))]
      exact (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hfin).2
        (ofReal_norm (singularEvenProfile T s) ▸ hs)
    exact (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hle).trans (le_max_left _ _))
  set B : Set (AddCircle T) := {s | M < singularEvenProfile T s}
  have hB_meas : MeasurableSet B :=
    measurableSet_lt measurable_const (measurable_singularEvenProfile T)
  have hB_zero : volume B = 0 := by
    rw [show B = {s | ¬ singularEvenProfile T s ≤ M} by ext s; simp [B]]
    exact ae_iff.1 hae
  set δ : ℝ := min (T / 2) (M ^ (-(3 : ℝ)))
  have hδ_pos : 0 < δ := lt_min (half_pos hT.out) (Real.rpow_pos_of_pos hM0 _)
  have hsub : Ioo 0 δ ⊆ (QuotientAddGroup.mk ⁻¹' B) ∩ Ioc (-T / 2) (-T / 2 + T) := by
    intro x ⟨hx0, hxδ⟩
    have hxT : x < T / 2 := hxδ.trans_le (min_le_left _ _)
    have hxM : x < M ^ (-(3 : ℝ)) := hxδ.trans_le (min_le_right _ _)
    refine ⟨?_, ⟨by linarith [hT.out], by linarith⟩⟩
    change M < singularEvenProfile T (x : AddCircle T)
    rw [singularEvenProfile_coe_of_mem T ⟨by linarith [hT.out], hxT⟩, abs_of_pos hx0]
    have hlt := Real.rpow_lt_rpow_of_neg hx0 hxM (by norm_num : -(1 : ℝ) / 3 < 0)
    rwa [← Real.rpow_mul hM0.le, show (-(3 : ℝ)) * (-(1 : ℝ) / 3) = 1 by norm_num,
      Real.rpow_one] at hlt
  have hvol := AddCircle.add_projection_respects_measure T (-T / 2) hB_meas
  have hpos : 0 < volume ((QuotientAddGroup.mk ⁻¹' B) ∩ Ioc (-T / 2) (-T / 2 + T)) := by
    calc (0 : ℝ≥0∞) < ENNReal.ofReal δ := ENNReal.ofReal_pos.2 hδ_pos
      _ = volume (Ioo 0 δ) := by simp [Real.volume_Ioo]
      _ ≤ volume ((QuotientAddGroup.mk ⁻¹' B) ∩ Ioc (-T / 2) (-T / 2 + T)) := measure_mono hsub
  rw [← hvol, hB_zero] at hpos
  exact lt_irrefl 0 hpos

/-- The pointwise square `s ↦ (singularEvenProfile T s) ^ 2` does not belong to
`L²(AddCircle T, volume)` (`Sobolev T 0` is not closed under pointwise squaring). -/
theorem not_memLp_sq_singularEvenProfile_two :
    ¬ MemLp (fun s ↦ (singularEvenProfile T s) ^ 2) 2 (volume : Measure (AddCircle T)) := by
  intro hsq
  have hint : Integrable (fun s : AddCircle T ↦ ((singularEvenProfile T s) ^ 2) ^ 2) volume :=
    (memLp_two_iff_integrable_sq
      ((measurable_singularEvenProfile T).pow_const 2).aestronglyMeasurable).1 hsq
  have hpull : IntegrableOn (fun x : ℝ ↦ ((singularEvenProfile T (x : AddCircle T)) ^ 2) ^ 2)
      (Ioc (-T / 2) (-T / 2 + T)) volume :=
    ((AddCircle.measurePreserving_mk T (-T / 2)).integrable_comp
      (((measurable_singularEvenProfile T).pow_const 2).pow_const 2).aestronglyMeasurable).2 hint
  have hsub : Ioo 0 (T / 2) ⊆ Ioc (-T / 2) (-T / 2 + T) := fun x ⟨hx0, hxT⟩ ↦
    ⟨by linarith [hT.out], by linarith⟩
  have hIoo : IntegrableOn (fun x : ℝ ↦ x ^ (-(4 : ℝ) / 3)) (Ioo 0 (T / 2)) volume :=
    (hpull.mono_set hsub).congr_fun (fun x hx ↦ by
      dsimp only
      rw [singularEvenProfile_coe_of_mem T ⟨by linarith [hT.out, hx.1], hx.2⟩, abs_of_pos hx.1,
        ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hx.1.le,
        ← Real.rpow_mul hx.1.le]
      norm_num) measurableSet_Ioo
  have hlt : (-1 : ℝ) < -(4 : ℝ) / 3 :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff (half_pos hT.out)).1 hIoo
  linarith

end SingularProfile

/-! ### Kernel and Range Obstructions to Inverting `derivCLM` -/

section Obstructions
variable (T : ℝ) [hT : Fact (0 < T)] (m : ℕ)

/-- The kernel of `derivCLM T : Sobolev T (m + 1) →L[ℝ] Sobolev T m` equals the subspace of
constant functions `range (constCLM T (m + 1))`. -/
theorem ker_derivCLM_eq_range_constCLM :
    LinearMap.ker (derivCLM T (m := m)).toLinearMap =
      LinearMap.range (constCLM T (m + 1)).toLinearMap := by
  ext u
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, LinearMap.mem_range]
  refine ⟨fun hu ↦ ⟨meanCLM T (m + 1) u, ext_coeff fun n ↦ ?_⟩, ?_⟩
  · by_cases hn : n = 0
    · subst hn; simp [meanCLM_def, ofReal_re_coeff_zero]
    · simp only [coeff_constCLM, hn, ↓reduceIte]
      have h0 : (derivCLM T u).coeff n = 0 := by rw [hu, coeff_zero]
      rw [coeff_derivCLM] at h0
      have hfac : (2 * Real.pi * Complex.I * (n : ℤ) / T : ℂ) ≠ 0 :=
        div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
          (Complex.ofReal_ne_zero.2 Real.pi_pos.ne')) Complex.I_ne_zero) (Int.cast_ne_zero.2 hn))
          (Complex.ofReal_ne_zero.2 hT.out.ne')
      exact (mul_eq_zero.1 h0).resolve_left hfac |>.symm
  · rintro ⟨c, rfl⟩; exact derivCLM_constCLM T m c

/-- The kernel of `derivEvenToOddCLM T m` is spanned by the constant function `1` in
`evenSubmodule T (m + 1)`. -/
theorem ker_derivEvenToOddCLM :
    LinearMap.ker (derivEvenToOddCLM T m).toLinearMap =
      Submodule.span ℝ
        {(⟨constCLM T (m + 1) 1, constCLM_mem_evenSubmodule T (m + 1) 1⟩ :
          evenSubmodule T (m + 1))} := by
  ext u
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Submodule.mem_span_singleton]
  rw [Subtype.ext_iff, coe_derivEvenToOddCLM, Submodule.coe_zero]
  change u.1 ∈ LinearMap.ker (derivCLM T (m := m)).toLinearMap ↔ _
  rw [ker_derivCLM_eq_range_constCLM, LinearMap.mem_range]
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨c, Subtype.ext ?_⟩, fun ⟨c, hc⟩ ↦ ⟨c, ?_⟩⟩
  · dsimp only [ContinuousLinearMap.coe_coe] at hc
    rw [Submodule.coe_smul_of_tower, ← map_smul, smul_eq_mul, mul_one, hc]
  · have h := congrArg Subtype.val hc
    dsimp only [ContinuousLinearMap.coe_coe]
    simpa only [Submodule.coe_smul_of_tower, ← map_smul, smul_eq_mul, mul_one] using h

/-- `derivCLM T : Sobolev T (m + 1) →L[ℝ] Sobolev T m` is not injective. -/
theorem not_injective_derivCLM : ¬ Function.Injective (derivCLM T (m := m)) := by
  intro hinj
  have h10 : constCLM T (m + 1) 1 ≠ 0 := by
    intro h; have hm := congrArg (meanCLM T (m + 1)) h; simp at hm
  exact h10 (hinj (by rw [derivCLM_constCLM, map_zero]))

/-- `derivEvenToOddCLM T m : evenSubmodule T (m + 1) →L[ℝ] oddSubmodule T m` is not injective. -/
theorem not_injective_derivEvenToOddCLM : ¬ Function.Injective (derivEvenToOddCLM T m) := by
  intro hinj
  let e1 : evenSubmodule T (m + 1) :=
    ⟨constCLM T (m + 1) 1, constCLM_mem_evenSubmodule T (m + 1) 1⟩
  have hne : e1 ≠ 0 := fun h ↦ by
    have hm := congrArg (meanCLM T (m + 1) ∘ Subtype.val) h; simp [e1] at hm
  refine hne (hinj (Subtype.ext ?_))
  simp [e1]

private def antiderivZeroMeanCoeff (g : Sobolev T m) (n : ℤ) : ℂ :=
  if n = 0 then 0 else (T / (2 * Real.pi * Complex.I * (n : ℤ)) : ℂ) * g.coeff n

private theorem memℓp_antiderivZeroMeanCoeff (g : Sobolev T m) :
    Memℓp (fun n ↦
      TauCeti.CircleSobolev.weight ((m + 1 : ℕ) : ℝ) n • antiderivZeroMeanCoeff T m g n) 2 := by
  refine TauCeti.CircleSobolev.memℓp_of_forall_le (a := g.toCircleSobolev)
    (C := T / Real.pi) fun n ↦ ?_
  have hT0 : 0 < T := hT.out
  by_cases hn : n = 0
  · subst hn; simp only [antiderivZeroMeanCoeff, ↓reduceIte, norm_zero, mul_zero]
    positivity [TauCeti.CircleSobolev.weight_nonneg (m : ℝ) 0]
  · have hn_abs : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
    have hn_pos : 0 < |(n : ℝ)| := zero_lt_one.trans_le hn_abs
    simp only [antiderivZeroMeanCoeff, hn, ↓reduceIte]
    have hnorm : ‖(T / (2 * Real.pi * Complex.I * (n : ℤ)) : ℂ)‖ =
        T / (2 * Real.pi * |(n : ℝ)|) := by simp [abs_of_pos hT0, abs_of_pos Real.pi_pos]
    rw [norm_mul, hnorm, show ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 by push_cast; rfl,
      TauCeti.CircleSobolev.weight_add, TauCeti.CircleSobolev.weight_def 1, Real.rpow_one,
      ← coeff_def]
    have hstep : (1 + |(n : ℝ)|) * (T / (2 * Real.pi * |(n : ℝ)|)) ≤ T / Real.pi := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) Real.pi_pos]
      have htp : 0 ≤ T * Real.pi := (mul_pos hT0 Real.pi_pos).le
      exact (by ring : (1 + |(n : ℝ)|) * T * Real.pi = (1 + |(n : ℝ)|) * (T * Real.pi)).trans_le
        ((mul_le_mul_of_nonneg_right (show 1 + |(n : ℝ)| ≤ 2 * |(n : ℝ)| by linarith) htp).trans_eq
          (by ring))
    exact (by ring : _ = ((1 + |(n : ℝ)|) * (T / (2 * Real.pi * |(n : ℝ)|))) *
      (TauCeti.CircleSobolev.weight (m : ℝ) n * ‖g.coeff n‖)).trans_le
      (mul_le_mul_of_nonneg_right hstep
        (mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ n) (norm_nonneg _)))

/-- The range of `derivCLM T : Sobolev T (m + 1) →L[ℝ] Sobolev T m` equals
`zeroMeanSubmodule T m`. -/
theorem range_derivCLM_eq_zeroMeanSubmodule :
    LinearMap.range (derivCLM T (m := m)).toLinearMap = zeroMeanSubmodule T m := by
  ext g
  simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe]
  refine ⟨?_, fun hg ↦ ?_⟩
  · rintro ⟨u, rfl⟩; exact derivCLM_mem_zeroMeanSubmodule u
  · refine ⟨⟨⟨antiderivZeroMeanCoeff T m g, memℓp_antiderivZeroMeanCoeff T m g⟩, fun n ↦ by
      by_cases hn : n = 0
      · subst hn; simp [antiderivZeroMeanCoeff]
      · have hneg : -n ≠ 0 := neg_ne_zero.2 hn
        simp only [antiderivZeroMeanCoeff, hn, hneg, ↓reduceIte, star_mul', coeff_neg_index]
        congr 1; simp [RCLike.star_def, div_eq_mul_inv]⟩, ext_coeff fun n ↦ ?_⟩
    rw [coeff_derivCLM]
    change (2 * Real.pi * Complex.I * (n : ℤ) / T : ℂ) * antiderivZeroMeanCoeff T m g n = g.coeff n
    by_cases hn : n = 0
    · subst hn; simp [antiderivZeroMeanCoeff, mem_zeroMeanSubmodule_iff_coeff_zero.1 hg]
    · have hT0 : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hT.out.ne'
      have hfac : (2 * (Real.pi : ℂ) * Complex.I * (n : ℤ)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
          (Complex.ofReal_ne_zero.2 Real.pi_pos.ne')) Complex.I_ne_zero) (Int.cast_ne_zero.2 hn)
      simp only [antiderivZeroMeanCoeff, hn, ↓reduceIte]; field_simp

/-- Every nonzero constant function `constCLM T m c` (`c ≠ 0`) has no periodic antiderivative in
`Sobolev T (m + 1)`. -/
theorem constCLM_not_mem_range_derivCLM {c : ℝ} (hc : c ≠ 0) :
    constCLM T m c ∉ Set.range (derivCLM T (m := m)) := by
  rintro ⟨u, hu⟩
  have hm := congrArg (meanCLM T m) hu
  rw [meanCLM_derivCLM, meanCLM_constCLM] at hm
  exact hc hm.symm

end Obstructions

end AddCircle.Sobolev

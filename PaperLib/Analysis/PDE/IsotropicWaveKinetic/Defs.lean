module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Isotropic Four-Wave Kinetic Theory: Measures, Kernels, Supports, and Weak Solutions

Foundational definitions and structural properties for the radially symmetric (isotropic)
three-dimensional four-wave kinetic equation on `[0, ∞)`, following Escobedo–Velázquez
(*Mem. Amer. Math. Soc.*, Vol. 238, No. 1124, 2015).

## Main declarations

* **Weighted Radon measures, mass, and energy**: `weightedRadonENorm`, `MemWeightedRadon`,
  `weightedRadonENorm_mono_exp`, `memWeightedRadon_mono_exp`,
  `isFiniteMeasure_of_memWeightedRadon`, `lintegral_id_lt_top_of_memWeightedRadon`,
  `integrable_id_of_memWeightedRadon`, `wkeMass`, `wkeEnergy`, `wkeMass_nonneg`,
  `wkeEnergy_nonneg`.
* **Weighted discrete sequence spaces and Dirac frequency measures**: `MemWeightedSeqL1`,
  `discreteFreqMeasure`, `memWeightedSeqL1_mono_exp`, `memWeightedSeqL1_summable`,
  `memWeightedSeqL1_summable_mul`, `memWeightedRadon_discreteFreqMeasure_of_nonneg`,
  `memWeightedRadon_discreteFreqMeasure`, `discreteFreqMeasure_Iio_zero`,
  `discreteFreqMeasure_singleton_nat`, `discreteFreqMeasure_apply_Ioo_nat`,
  `integrable_discreteFreqMeasure`, `integral_discreteFreqMeasure`, `wkeMass_discreteFreqMeasure`,
  `wkeEnergy_discreteFreqMeasure`, `discreteFreqMeasure_triple_integral`.
* **Sorted-triple combinators, four-wave collision kernel, and $S_3$-symmetrization**: `wkeMax`,
  `wkeMin`, `wkeMid`, `wkeMin_le_wkeMid`, `wkeMid_le_wkeMax`, `wkeMin_add_wkeMid_add_wkeMax`,
  `wkeMin_mul_wkeMid_mul_wkeMax`, `wkePhi`, `wkeKernel`, `wkeKernel_le_inv_sqrt_prod`,
  `wkeKernel_le_inv_of_le`, `wkeTestDiff`, `wkeH1`, `wkeH2`, `wkeG`, `wkeCollision`,
  `wkeG_eq_avg_six_perms`, `wkeKernel_mul_wkeTestDiff_symm`.
* **Iterated resonant frequency support**: `wkeSupportStep`, `wkeSupportLevel`,
  `wkeAsymptoticSupport`, `subset_wkeSupportStep`, `wkeSupportLevel_mono`,
  `wkeAsymptoticSupport_closed_three`, `wkeAsymptoticSupport_subset_posNat`,
  `wkeAsymptoticSupport_eq_posNat_of_mem_one_two`, `wkeAsymptoticSupport_odd_subset`,
  `wkeAsymptoticSupport_even_subset`, `isClosed_posNat_cast`.
* **Weak solution predicate and stationary Dirac equilibrium**: `IsWeakIsotropicWKESolution`,
  `isWeakIsotropicWKESolution_zero`, `isWeakIsotropicWKESolution_dirac`.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Weighted Radon Measure Space `𝓜_ρ`, Mass, and Energy -/

/-- The `ℝ≥0∞`-valued dyadic weighted Radon norm on `Measure ℝ`:
`sup_{R > 1} ((1 + R)^(-ρ) / R) μ([R / 2, R]) + μ([0, 1])`. -/
def weightedRadonENorm (ρ : ℝ) (μ : Measure ℝ) : ℝ≥0∞ :=
  (⨆ R : {R : ℝ // 1 < R},
    ENNReal.ofReal ((1 + R.1) ^ (-ρ) / R.1) * μ (Icc (R.1 / 2) R.1)) + μ (Icc 0 1)

theorem weightedRadonENorm_def (ρ : ℝ) (μ : Measure ℝ) :
    weightedRadonENorm ρ μ =
      (⨆ R : {R : ℝ // 1 < R},
        ENNReal.ofReal ((1 + R.1) ^ (-ρ) / R.1) * μ (Icc (R.1 / 2) R.1)) + μ (Icc 0 1) := rfl

@[simp] theorem weightedRadonENorm_zero (ρ : ℝ) : weightedRadonENorm ρ (0 : Measure ℝ) = 0 := by
  simp [weightedRadonENorm]

/-- The compact near-origin mass `μ ([0, 1])` is bounded by `weightedRadonENorm ρ μ`. -/
theorem measure_Icc_zero_one_le_weightedRadonENorm (ρ : ℝ) (μ : Measure ℝ) :
    μ (Icc 0 1) ≤ weightedRadonENorm ρ μ := le_add_self

/-- Dyadic-shell upper bound: `μ ([R / 2, R]) ≤ (1 + R)^ρ * R * weightedRadonENorm ρ μ` (`R > 1`).
-/
theorem measure_Icc_half_le_weightedRadonENorm (ρ : ℝ) (μ : Measure ℝ) {R : ℝ} (hR : 1 < R) :
    μ (Icc (R / 2) R) ≤ ENNReal.ofReal ((1 + R) ^ ρ * R) * weightedRadonENorm ρ μ := by
  have hR0 : 0 < R := zero_lt_one.trans hR
  have h1R : 0 < 1 + R := by linarith
  have hpow : (1 + R) ^ ρ * (1 + R) ^ (-ρ) = 1 := by
    rw [← Real.rpow_add h1R, add_neg_cancel, Real.rpow_zero]
  have hrec : ((1 + R) ^ ρ * R) * ((1 + R) ^ (-ρ) / R) = 1 := by
    rw [show ((1 + R) ^ ρ * R) * ((1 + R) ^ (-ρ) / R) =
      ((1 + R) ^ ρ * (1 + R) ^ (-ρ)) * (R / R) by ring, hpow, div_self hR0.ne', mul_one]
  have hle : ENNReal.ofReal ((1 + R) ^ (-ρ) / R) * μ (Icc (R / 2) R) ≤ weightedRadonENorm ρ μ :=
    (le_iSup (fun S : {S : ℝ // 1 < S} ↦
      ENNReal.ofReal ((1 + S.1) ^ (-ρ) / S.1) * μ (Icc (S.1 / 2) S.1)) ⟨R, hR⟩).trans le_self_add
  have h1 : ENNReal.ofReal ((1 + R) ^ ρ * R) * ENNReal.ofReal ((1 + R) ^ (-ρ) / R) = 1 := by
    rw [← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg h1R.le _) hR0.le), hrec,
      ENNReal.ofReal_one]
  rw [show μ (Icc (R / 2) R) = ENNReal.ofReal ((1 + R) ^ ρ * R) *
    (ENNReal.ofReal ((1 + R) ^ (-ρ) / R) * μ (Icc (R / 2) R)) by rw [← mul_assoc, h1, one_mul]]
  exact mul_le_mul_of_nonneg_left hle zero_le

/-- Membership in the weighted Radon measure space `𝓜_ρ` on `[0, ∞)`. -/
def MemWeightedRadon (ρ : ℝ) (μ : Measure ℝ) : Prop :=
  IsLocallyFiniteMeasure μ ∧ μ (Iio 0) = 0 ∧ weightedRadonENorm ρ μ < ⊤

theorem memWeightedRadon_def (ρ : ℝ) (μ : Measure ℝ) : MemWeightedRadon ρ μ ↔
    IsLocallyFiniteMeasure μ ∧ μ (Iio 0) = 0 ∧ weightedRadonENorm ρ μ < ⊤ := Iff.rfl

theorem MemWeightedRadon.isLocallyFiniteMeasure {ρ : ℝ} {μ : Measure ℝ}
    (hμ : MemWeightedRadon ρ μ) : IsLocallyFiniteMeasure μ := hμ.1

theorem MemWeightedRadon.measure_Iio_zero {ρ : ℝ} {μ : Measure ℝ}
    (hμ : MemWeightedRadon ρ μ) : μ (Iio 0) = 0 := hμ.2.1

theorem MemWeightedRadon.weightedRadonENorm_lt_top {ρ : ℝ} {μ : Measure ℝ}
    (hμ : MemWeightedRadon ρ μ) : weightedRadonENorm ρ μ < ⊤ := hμ.2.2

@[simp] theorem memWeightedRadon_zero (ρ : ℝ) : MemWeightedRadon ρ (0 : Measure ℝ) :=
  ⟨inferInstance, by simp, by simp⟩

/-- Monotonicity of `weightedRadonENorm` in the weight exponent (`ρ₁ ≤ ρ₂` reverses order). -/
theorem weightedRadonENorm_mono_exp {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ ≤ ρ₂) (μ : Measure ℝ) :
    weightedRadonENorm ρ₂ μ ≤ weightedRadonENorm ρ₁ μ := by
  rw [weightedRadonENorm_def, weightedRadonENorm_def]
  exact add_le_add_left (iSup_mono (α := ℝ≥0∞) fun R ↦ mul_le_mul_of_nonneg_right
    (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (by linarith [R.2]) (neg_le_neg hρ)) (by linarith [R.2])))
    zero_le) _

/-- Nesting `𝓜_{ρ₁} ⊆ 𝓜_{ρ₂}` for `ρ₁ ≤ ρ₂`. -/
theorem memWeightedRadon_mono_exp {ρ₁ ρ₂ : ℝ} {μ : Measure ℝ}
    (hρ : ρ₁ ≤ ρ₂) (hμ : MemWeightedRadon ρ₁ μ) : MemWeightedRadon ρ₂ μ :=
  ⟨hμ.1, hμ.2.1, (weightedRadonENorm_mono_exp hρ μ).trans_lt hμ.2.2⟩

private lemma univ_subset_dyadic_cover :
    (univ : Set ℝ) ⊆ Iio 0 ∪ Icc 0 1 ∪ ⋃ k : ℕ, Icc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)) := by
  have hN : ∀ N : ℕ, Icc (1 : ℝ) ((2 : ℝ) ^ N) ⊆
      ⋃ k : ℕ, Icc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)) := by
    intro N; induction N with
    | zero =>
      rintro x ⟨h1, h2⟩
      exact mem_iUnion.mpr ⟨0, by simpa using h1, by simpa using h2.trans (by norm_num)⟩
    | succ N ih =>
      exact fun x hx ↦ if hxN : x ≤ (2 : ℝ) ^ N then ih ⟨hx.1, hxN⟩
        else mem_iUnion.mpr ⟨N, le_of_not_ge hxN, hx.2⟩
  intro x _
  exact if hx0 : x < 0 then Or.inl (Or.inl hx0)
    else if hx1 : x ≤ 1 then Or.inl (Or.inr ⟨not_lt.mp hx0, hx1⟩)
    else Or.inr (hN ⌈x⌉₊ ⟨le_of_not_ge hx1,
      (Nat.le_ceil x).trans (by exact_mod_cast Nat.lt_two_pow_self.le)⟩)

private lemma measure_dyadic_shell_le {ρ : ℝ} (hρ : ρ ≤ 0) (μ : Measure ℝ) (k : ℕ) :
    μ (Icc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1))) ≤
      ENNReal.ofReal (((2 : ℝ) ^ (ρ + 1)) ^ (k + 1)) * weightedRadonENorm ρ μ := by
  set R : ℝ := (2 : ℝ) ^ (k + 1)
  have hR_ge : (2 : ℝ) ≤ R := by
    simpa [R] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.succ_le_succ k.zero_le)
  have hR0 : 0 < R := by positivity
  have hmul : (1 + R) ^ ρ * R ≤ ((2 : ℝ) ^ (ρ + 1)) ^ (k + 1) := by
    calc (1 + R) ^ ρ * R ≤ R ^ ρ * R :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hR0 (by linarith) hρ) hR0.le
      _ = (((2 : ℝ) ^ ((k + 1 : ℕ) : ℝ))) ^ (ρ + 1) := by
          rw [← Real.rpow_add_one hR0.ne', Real.rpow_natCast]
      _ = ((2 : ℝ) ^ (ρ + 1)) ^ (k + 1) := by
          rw [← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num),
            Real.rpow_natCast]
  rw [← (by simp [R, pow_succ] : R / 2 = (2 : ℝ) ^ k)]
  exact (measure_Icc_half_le_weightedRadonENorm ρ μ (by linarith)).trans
    (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hmul) zero_le)

private lemma tsum_dyadic_lt_top {s : ℝ} (hs : s < 0) {W : ℝ≥0∞} (hW : W < ⊤)
    {u : ℕ → ℝ≥0∞} (hu : ∀ k, u k ≤ ENNReal.ofReal (((2 : ℝ) ^ s) ^ (k + 1)) * W) :
    (∑' k : ℕ, u k) < ⊤ := by
  set q : ℝ := (2 : ℝ) ^ s
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hs
  have hsum : Summable (fun k : ℕ ↦ q ^ (k + 1)) :=
    (summable_geometric_of_lt_one hq0 hq1).comp_injective Nat.succ_injective
  refine (tsum_le_tsum hu).trans_lt ?_
  rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ pow_nonneg hq0 _) hsum]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hW

/-- Every measure in `𝓜_ρ` with `ρ < -1` has finite total mass on `ℝ`. -/
theorem isFiniteMeasure_of_memWeightedRadon {ρ : ℝ} {μ : Measure ℝ}
    (hρ : ρ < -1) (hμ : MemWeightedRadon ρ μ) : IsFiniteMeasure μ := by
  constructor
  refine ((measure_mono univ_subset_dyadic_cover).trans <|
    (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) (measure_iUnion_le _))).trans_lt
    ?_
  rw [hμ.2.1, zero_add]
  exact ENNReal.add_lt_top.mpr
    ⟨(measure_Icc_zero_one_le_weightedRadonENorm ρ μ).trans_lt hμ.2.2,
      tsum_dyadic_lt_top (by linarith) hμ.2.2 (measure_dyadic_shell_le (by linarith) μ)⟩

/-- Every measure in `𝓜_ρ` with `ρ < -2` has finite first-moment Lebesgue integral
`∫⁻ ω, ENNReal.ofReal ω ∂μ < ⊤`. -/
theorem lintegral_id_lt_top_of_memWeightedRadon {ρ : ℝ} {μ : Measure ℝ}
    (hρ : ρ < -2) (hμ : MemWeightedRadon ρ μ) : (∫⁻ ω, ENNReal.ofReal ω ∂μ) < ⊤ := by
  let f : ℝ → ℝ≥0∞ := ENNReal.ofReal
  let shell (k : ℕ) : Set ℝ := Icc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1))
  have hcov : (∫⁻ ω, f ω ∂μ) ≤
      (∫⁻ ω in Iio 0, f ω ∂μ) + (∫⁻ ω in Icc 0 1, f ω ∂μ) + ∑' k : ℕ, ∫⁻ ω in shell k, f ω ∂μ := by
    rw [← setLIntegral_univ]
    exact (lintegral_mono_set univ_subset_dyadic_cover).trans <|
      (lintegral_union_le _ _ _).trans (add_le_add (lintegral_union_le _ _ _)
        (lintegral_iUnion_le _ _))
  have hIio : (∫⁻ ω in Iio 0, f ω ∂μ) = 0 := by simp [Measure.restrict_eq_zero.mpr hμ.2.1]
  have hIcc01 : (∫⁻ ω in Icc 0 1, f ω ∂μ) ≤ μ (Icc 0 1) := by
    simpa using setLIntegral_mono measurable_const (s := Icc (0 : ℝ) 1)
      (fun ω hω ↦ ENNReal.ofReal_le_ofReal hω.2)
  have hshell : ∀ k : ℕ, (∫⁻ ω in shell k, f ω ∂μ) ≤
      ENNReal.ofReal (((2 : ℝ) ^ (ρ + 2)) ^ (k + 1)) * weightedRadonENorm ρ μ := fun k ↦ by
    have hbound : (∫⁻ ω in shell k, f ω ∂μ) ≤ ENNReal.ofReal ((2 : ℝ) ^ (k + 1)) * μ (shell k) := by
      simpa [shell] using setLIntegral_mono measurable_const (s := shell k)
        (fun ω hω ↦ ENNReal.ofReal_le_ofReal hω.2)
    have hq_eq : (2 : ℝ) ^ (k + 1) * ((2 : ℝ) ^ (ρ + 1)) ^ (k + 1) =
        ((2 : ℝ) ^ (ρ + 2)) ^ (k + 1) := by
      rw [← mul_pow]; congr 1
      calc (2 : ℝ) * (2 : ℝ) ^ (ρ + 1) = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (ρ + 1) := by
            rw [Real.rpow_one]
        _ = (2 : ℝ) ^ (1 + (ρ + 1)) := (Real.rpow_add (by norm_num) 1 (ρ + 1)).symm
        _ = (2 : ℝ) ^ (ρ + 2) := by congr 1; ring
    refine (hbound.trans (mul_le_mul_of_nonneg_left
      (measure_dyadic_shell_le (by linarith : ρ ≤ 0) μ k) zero_le)).trans_eq ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), hq_eq]
  refine hcov.trans_lt ?_
  rw [hIio, zero_add]
  exact ENNReal.add_lt_top.mpr
    ⟨hIcc01.trans_lt ((measure_Icc_zero_one_le_weightedRadonENorm ρ μ).trans_lt hμ.2.2),
      tsum_dyadic_lt_top (by linarith) hμ.2.2 hshell⟩

/-- Every measure in `𝓜_ρ` with `ρ < -2` integrates the energy observable `ω ↦ ω`. -/
theorem integrable_id_of_memWeightedRadon {ρ : ℝ} {μ : Measure ℝ}
    (hρ : ρ < -2) (hμ : MemWeightedRadon ρ μ) : Integrable (fun ω : ℝ ↦ ω) μ := by
  refine ⟨measurable_id.aestronglyMeasurable, ?_⟩
  have h0 : ∀ᵐ ω ∂μ, 0 ≤ ω := by
    rw [ae_iff, show {ω : ℝ | ¬ 0 ≤ ω} = Iio 0 by ext; exact not_le]; exact hμ.2.1
  have hae : (fun ω : ℝ ↦ (‖ω‖ₑ : ℝ≥0∞)) =ᶠ[ae μ] fun ω : ℝ ↦ ENNReal.ofReal ω := by
    filter_upwards [h0] with ω hω; rw [← ofReal_norm, Real.norm_of_nonneg hω]
  change (∫⁻ ω, ‖ω‖ₑ ∂μ) < ⊤
  rw [lintegral_congr_ae hae]
  exact lintegral_id_lt_top_of_memWeightedRadon hρ hμ

/-- Total wave mass `M(μ) = μ.real univ` of a frequency measure `μ` on `ℝ`. -/
def wkeMass (μ : Measure ℝ) : ℝ := μ.real univ

theorem wkeMass_def (μ : Measure ℝ) : wkeMass μ = μ.real univ := rfl

@[simp] theorem wkeMass_zero : wkeMass (0 : Measure ℝ) = 0 := by simp [wkeMass]

/-- Total wave mass `wkeMass μ` is always nonnegative. -/
theorem wkeMass_nonneg (μ : Measure ℝ) : 0 ≤ wkeMass μ := measureReal_nonneg

/-- Total wave energy `E(μ) = ∫ ω, ω ∂μ` of a frequency measure `μ` on `ℝ`. -/
def wkeEnergy (μ : Measure ℝ) : ℝ := ∫ ω, ω ∂μ

theorem wkeEnergy_def (μ : Measure ℝ) : wkeEnergy μ = ∫ ω, ω ∂μ := rfl

@[simp] theorem wkeEnergy_zero : wkeEnergy (0 : Measure ℝ) = 0 := by simp [wkeEnergy]

/-- Total wave energy `wkeEnergy μ` is nonnegative whenever `μ` vanishes on `(-∞, 0)`. -/
theorem wkeEnergy_nonneg {μ : Measure ℝ} (hμ : μ (Iio 0) = 0) : 0 ≤ wkeEnergy μ := by
  rw [wkeEnergy_def]; refine integral_nonneg_of_ae ?_
  rw [Filter.EventuallyLE, ae_iff]
  rwa [show {a : ℝ | ¬ (0 : ℝ → ℝ) a ≤ a} = Iio 0 by ext a; simp]

/-! ### 2. Weighted Discrete Sequence Space `ℓ^{1, r}(ℝ_+)` and `discreteFreqMeasure` -/

/-- Membership in the nonnegative weighted discrete sequence space `ℓ^{1, r}(ℝ_+)` indexed by
positive integers `j ≥ 1` (with zero convention `m 0 = 0`): `m j ≥ 0` for `j ≥ 1`, `m 0 = 0`, and
`∑' j : ℕ, (j : ℝ)^r * m j < ∞`. -/
def MemWeightedSeqL1 (r : ℝ) (m : ℕ → ℝ) : Prop :=
  (∀ j, 1 ≤ j → 0 ≤ m j) ∧ m 0 = 0 ∧ Summable (fun j : ℕ ↦ (j : ℝ) ^ r * m j)

theorem memWeightedSeqL1_def (r : ℝ) (m : ℕ → ℝ) : MemWeightedSeqL1 r m ↔
    (∀ j, 1 ≤ j → 0 ≤ m j) ∧ m 0 = 0 ∧ Summable (fun j : ℕ ↦ (j : ℝ) ^ r * m j) := Iff.rfl

@[simp] theorem memWeightedSeqL1_zero (r : ℝ) : MemWeightedSeqL1 r (0 : ℕ → ℝ) :=
  ⟨fun _ _ ↦ le_rfl, rfl, by simp⟩

theorem MemWeightedSeqL1.nonneg {r : ℝ} {m : ℕ → ℝ} (hm : MemWeightedSeqL1 r m) (j : ℕ) :
    0 ≤ m j := (Nat.eq_zero_or_pos j).elim (fun h ↦ by simp [h, hm.2.1]) (hm.1 j)

theorem MemWeightedSeqL1.zero_apply {r : ℝ} {m : ℕ → ℝ} (hm : MemWeightedSeqL1 r m) : m 0 = 0 :=
  hm.2.1

theorem MemWeightedSeqL1.summable_rpow_mul {r : ℝ} {m : ℕ → ℝ} (hm : MemWeightedSeqL1 r m) :
    Summable (fun j : ℕ ↦ (j : ℝ) ^ r * m j) := hm.2.2

/-- Monotonicity of `MemWeightedSeqL1` in the moment weight (`r₁ ≤ r₂`). -/
theorem memWeightedSeqL1_mono_exp {r₁ r₂ : ℝ} {m : ℕ → ℝ}
    (hr : r₁ ≤ r₂) (hm : MemWeightedSeqL1 r₂ m) : MemWeightedSeqL1 r₁ m := by
  refine ⟨hm.1, hm.2.1, Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (by positivity) (hm.nonneg j))
    (fun j ↦ ?_) hm.2.2⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [hm.2.1]
  · exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hj) hr) (hm.nonneg j)

/-- Every sequence in `MemWeightedSeqL1 r` with `0 ≤ r` is summable in `ℓ¹`. -/
theorem memWeightedSeqL1_summable {r : ℝ} {m : ℕ → ℝ} (hr : 0 ≤ r) (hm : MemWeightedSeqL1 r m) :
    Summable m := by simpa using (memWeightedSeqL1_mono_exp hr hm).2.2

/-- Every sequence in `MemWeightedSeqL1 r` with `1 ≤ r` has summable first moment. -/
theorem memWeightedSeqL1_summable_mul {r : ℝ} {m : ℕ → ℝ} (hr : 1 ≤ r) (hm : MemWeightedSeqL1 r m) :
    Summable (fun j : ℕ ↦ (j : ℝ) * m j) := by simpa using (memWeightedSeqL1_mono_exp hr hm).2.2

/-- Countable Dirac frequency measure `∑_{j ∈ ℕ} m_j δ_j` on `ℝ` associated with `m : ℕ → ℝ`. -/
def discreteFreqMeasure (m : ℕ → ℝ) : Measure ℝ :=
  Measure.sum (fun j : ℕ ↦ ENNReal.ofReal (m j) • Measure.dirac (j : ℝ))

theorem discreteFreqMeasure_def (m : ℕ → ℝ) : discreteFreqMeasure m =
    Measure.sum (fun j : ℕ ↦ ENNReal.ofReal (m j) • Measure.dirac (j : ℝ)) := rfl

@[simp] theorem discreteFreqMeasure_zero : discreteFreqMeasure (0 : ℕ → ℝ) = 0 := by
  simp [discreteFreqMeasure]

theorem discreteFreqMeasure_apply {m : ℕ → ℝ} {s : Set ℝ} (hs : MeasurableSet s) :
    discreteFreqMeasure m s = ∑' j : ℕ, ENNReal.ofReal (m j) * Measure.dirac (j : ℝ) s := by
  simp [discreteFreqMeasure, Measure.sum_apply _ hs]

private lemma discreteFreqMeasure_Iic_lt_top (m : ℕ → ℝ) (B : ℝ) :
    discreteFreqMeasure m (Iic B) < ⊤ := by
  rw [discreteFreqMeasure_apply measurableSet_Iic]
  set N : ℕ := ⌊max B 0⌋₊ + 1
  rw [tsum_eq_sum (s := Finset.range N)]
  · exact ENNReal.sum_lt_top.mpr fun j _ ↦
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((measure_mono (subset_univ _)).trans_lt (by simp))
  · intro j hj
    have hjN : (N : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_range.not.mp hj |> not_lt.mp)
    have hN : max B 0 < (N : ℝ) := by exact_mod_cast Nat.lt_floor_add_one (max B 0)
    have hgt : B < (j : ℝ) := (le_max_left B 0).trans_lt (hN.trans_le hjN)
    rw [Measure.dirac_apply, Set.indicator_of_notMem (not_le.mpr hgt), mul_zero]

/-- Every discrete frequency measure `discreteFreqMeasure m` is locally finite on `ℝ`. -/
instance isLocallyFiniteMeasure_discreteFreqMeasure (m : ℕ → ℝ) :
    IsLocallyFiniteMeasure (discreteFreqMeasure m) :=
  ⟨fun x ↦ ⟨Iio (x + 1), Iio_mem_nhds (by linarith),
    (measure_mono Iio_subset_Iic_self).trans_lt (discreteFreqMeasure_Iic_lt_top m (x + 1))⟩⟩

/-- Every discrete frequency measure vanishes on `(-∞, 0)`. -/
@[simp] theorem discreteFreqMeasure_Iio_zero (m : ℕ → ℝ) : discreteFreqMeasure m (Iio 0) = 0 := by
  rw [discreteFreqMeasure_apply measurableSet_Iio, tsum_eq_zero_iff]
  exact fun j ↦ by
    rw [Measure.dirac_apply, Set.indicator_of_notMem (not_lt.mpr (Nat.cast_nonneg j)), mul_zero]

/-- Evaluation of `discreteFreqMeasure m` on a natural-number singleton `{(n : ℝ)}`. -/
@[simp] theorem discreteFreqMeasure_singleton_nat (m : ℕ → ℝ) (n : ℕ) :
    discreteFreqMeasure m {(n : ℝ)} = ENNReal.ofReal (m n) := by
  rw [discreteFreqMeasure_apply (measurableSet_singleton _), tsum_eq_single n]; · simp
  exact fun j hj ↦ by
    rw [Measure.dirac_apply, Set.indicator_of_notMem (Nat.cast_injective.ne hj), mul_zero]

/-- Evaluation of `discreteFreqMeasure m` on `(n - 1 / 2, n + 1 / 2)`. -/
theorem discreteFreqMeasure_apply_Ioo_nat (m : ℕ → ℝ) (n : ℕ) :
    discreteFreqMeasure m (Ioo ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2)) = ENNReal.ofReal (m n) := by
  rw [discreteFreqMeasure_apply measurableSet_Ioo, tsum_eq_single n]
  · rw [Measure.dirac_apply_of_mem (mem_Ioo.mpr ⟨by linarith, by linarith⟩), mul_one]
  · intro j hj
    have hnot : (j : ℝ) ∉ Ioo ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2) := by
      rintro ⟨h1, h2⟩; rcases lt_or_gt_of_ne hj with hlt | hgt
      · linarith [show (j : ℝ) + 1 ≤ (n : ℝ) by exact_mod_cast Nat.succ_le_of_lt hlt]
      · linarith [show (n : ℝ) + 1 ≤ (j : ℝ) by exact_mod_cast Nat.succ_le_of_lt hgt]
    rw [Measure.dirac_apply, Set.indicator_of_notMem hnot, mul_zero]

@[simp] theorem measureReal_discreteFreqMeasure_singleton_nat {m : ℕ → ℝ} (n : ℕ) (hmn : 0 ≤ m n) :
    (discreteFreqMeasure m).real {(n : ℝ)} = m n := by
  rw [measureReal_def, discreteFreqMeasure_singleton_nat, ENNReal.toReal_ofReal hmn]

theorem measureReal_discreteFreqMeasure_Ioo_nat {m : ℕ → ℝ} (n : ℕ) (hmn : 0 ≤ m n) :
    (discreteFreqMeasure m).real (Ioo ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2)) = m n := by
  rw [measureReal_def, discreteFreqMeasure_apply_Ioo_nat, ENNReal.toReal_ofReal hmn]

/-- Embedding `ℓ^{1, r}(ℝ_+) ↪ 𝓜_{-r - 1}` for any `0 ≤ r`. -/
theorem memWeightedRadon_discreteFreqMeasure_of_nonneg {r : ℝ} {m : ℕ → ℝ}
    (hr : 0 ≤ r) (hm : MemWeightedSeqL1 r m) :
    MemWeightedRadon (-r - 1) (discreteFreqMeasure m) := by
  refine ⟨inferInstance, discreteFreqMeasure_Iio_zero m, ?_⟩
  rw [weightedRadonENorm_def]
  refine ENNReal.add_lt_top.mpr ⟨?_,
    (measure_mono Icc_subset_Iic_self).trans_lt (discreteFreqMeasure_Iic_lt_top m 1)⟩
  set C : ℝ := (2 : ℝ) ^ (2 * r + 1) * ∑' j : ℕ, (j : ℝ) ^ r * m j
  refine (iSup_le (α := ℝ≥0∞) fun R ↦ ?_).trans_lt (ENNReal.ofReal_lt_top (r := C))
  rw [discreteFreqMeasure_apply measurableSet_Icc, ← ENNReal.tsum_mul_left]
  have hR0 : 0 < R.1 := zero_lt_one.trans R.2
  have hterm : ∀ j : ℕ, ENNReal.ofReal ((1 + R.1) ^ (-(-r - 1)) / R.1) *
      (ENNReal.ofReal (m j) * Measure.dirac (j : ℝ) (Icc (R.1 / 2) R.1)) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (2 * r + 1) * ((j : ℝ) ^ r * m j)) := fun j ↦ by
    by_cases hj : (j : ℝ) ∈ Icc (R.1 / 2) R.1
    · rw [Measure.dirac_apply, Set.indicator_of_mem hj, Pi.one_apply, mul_one,
        ← ENNReal.ofReal_mul (div_nonneg (Real.rpow_nonneg (by linarith) _) hR0.le)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [show -(-r - 1) = r + 1 by ring]
      have h1 : (1 + R.1) ^ (r + 1) / R.1 ≤ (2 : ℝ) ^ (r + 1) * R.1 ^ r := by
        calc (1 + R.1) ^ (r + 1) / R.1 ≤ (2 * R.1) ^ (r + 1) / R.1 :=
              div_le_div_of_nonneg_right
                (Real.rpow_le_rpow (by linarith) (by linarith [R.2]) (by linarith)) hR0.le
          _ = (2 : ℝ) ^ (r + 1) * R.1 ^ r := by
              rw [Real.mul_rpow (by norm_num) hR0.le, mul_div_assoc, Real.rpow_add_one hR0.ne',
                mul_div_cancel_right₀ _ hR0.ne']
      have h2 : R.1 ^ r ≤ (2 : ℝ) ^ r * (j : ℝ) ^ r := by
        rw [← Real.mul_rpow (by norm_num) (Nat.cast_nonneg j)]
        exact Real.rpow_le_rpow hR0.le (by linarith [hj.1]) hr
      have hpow2 : (2 : ℝ) ^ (r + 1) * (2 : ℝ) ^ r = (2 : ℝ) ^ (2 * r + 1) := by
        rw [← Real.rpow_add (by norm_num)]; congr 1; ring
      refine (mul_le_mul_of_nonneg_right
        (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))) (hm.nonneg j)).trans_eq ?_
      rw [← mul_assoc ((2 : ℝ) ^ (r + 1)), hpow2, mul_assoc]
    · rw [Measure.dirac_apply, Set.indicator_of_notMem hj, mul_zero, mul_zero]; exact zero_le
  refine (tsum_le_tsum hterm).trans_eq ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun j ↦ mul_nonneg (by positivity) (mul_nonneg (by positivity) (hm.nonneg j)))
    (hm.2.2.mul_left _), tsum_mul_left]

/-- Finite-energy discrete initial data embedding (`r > 1 ⟹ discreteFreqMeasure m ∈ 𝓜_{-r - 1}`).
-/
theorem memWeightedRadon_discreteFreqMeasure {r : ℝ} {m : ℕ → ℝ}
    (hr : 1 < r) (hm : MemWeightedSeqL1 r m) :
    MemWeightedRadon (-r - 1) (discreteFreqMeasure m) :=
  memWeightedRadon_discreteFreqMeasure_of_nonneg (le_of_lt (zero_lt_one.trans hr)) hm

/-- Integrability criterion for `φ : ℝ → ℝ` against `discreteFreqMeasure m`. -/
theorem integrable_discreteFreqMeasure {m : ℕ → ℝ} {φ : ℝ → ℝ}
    (hm : ∀ j, 0 ≤ m j) (hφ : Summable (fun j : ℕ ↦ m j * ‖φ (j : ℝ)‖)) :
    Integrable φ (discreteFreqMeasure m) :=
  integrable_sum_dirac (fun _ ↦ ENNReal.ofReal_ne_top)
    (by simpa [ENNReal.toReal_ofReal (hm _)] using hφ)

/-- Bochner integral against `discreteFreqMeasure m` reduces to `∑' j : ℕ, m j * φ (j : ℝ)`. -/
theorem integral_discreteFreqMeasure {m : ℕ → ℝ} {φ : ℝ → ℝ}
    (hm : ∀ j, 0 ≤ m j) (hφ : Summable (fun j : ℕ ↦ m j * ‖φ (j : ℝ)‖)) :
    (∫ ω, φ ω ∂(discreteFreqMeasure m)) = ∑' j : ℕ, m j * φ (j : ℝ) := by
  rw [discreteFreqMeasure, integral_sum_dirac_eq_tsum (fun _ ↦ ENNReal.ofReal_ne_top)]
  · exact tsum_congr fun j ↦ by simp [ENNReal.toReal_ofReal (hm j)]
  · simpa [ENNReal.toReal_ofReal (hm _)] using hφ

/-- Total wave mass of `discreteFreqMeasure m` equals `∑' j : ℕ, m j`. -/
theorem wkeMass_discreteFreqMeasure {m : ℕ → ℝ} (hm : ∀ j, 0 ≤ m j) (hs : Summable m) :
    wkeMass (discreteFreqMeasure m) = ∑' j : ℕ, m j := by
  have h1 : wkeMass (discreteFreqMeasure m) = ∫ _, (1 : ℝ) ∂(discreteFreqMeasure m) := by
    simp [wkeMass]
  rw [h1, integral_discreteFreqMeasure (φ := fun _ ↦ (1 : ℝ)) hm (by simpa using hs)]; simp

/-- Total wave energy of `discreteFreqMeasure m` equals `∑' j : ℕ, (j : ℝ) * m j`. -/
theorem wkeEnergy_discreteFreqMeasure {m : ℕ → ℝ}
    (hm : ∀ j, 0 ≤ m j) (hs : Summable (fun j : ℕ ↦ (j : ℝ) * m j)) :
    wkeEnergy (discreteFreqMeasure m) = ∑' j : ℕ, (j : ℝ) * m j := by
  have hnorm : Summable (fun j : ℕ ↦ m j * ‖(j : ℝ)‖) :=
    hs.congr fun j ↦ by rw [Real.norm_of_nonneg (Nat.cast_nonneg j), mul_comm]
  rw [wkeEnergy_def, integral_discreteFreqMeasure (φ := fun ω : ℝ ↦ ω) hm hnorm]
  exact tsum_congr fun j ↦ mul_comm (m j) (j : ℝ)

private lemma smul_dirac_prod_smul_dirac {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (c₁ c₂ : ℝ≥0∞) (hc₂ : c₂ ≠ ⊤) (x : α) (y : β) :
    (c₁ • Measure.dirac x).prod (c₂ • Measure.dirac y) = (c₁ * c₂) • Measure.dirac (x, y) := by
  have : IsFiniteMeasure (c₂ • Measure.dirac y) := ⟨by simp [hc₂.lt_top]⟩
  rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, Measure.dirac_prod_dirac]

/-- Product-measure expansion of `(discreteFreqMeasure m)⊗³` on `ℕ × ℕ × ℕ`. -/
theorem discreteFreqMeasure_triple_prod (m : ℕ → ℝ) :
    (discreteFreqMeasure m).prod ((discreteFreqMeasure m).prod (discreteFreqMeasure m)) =
      Measure.sum (fun p : ℕ × ℕ × ℕ ↦
        (ENNReal.ofReal (m p.1) * (ENNReal.ofReal (m p.2.1) * ENNReal.ofReal (m p.2.2))) •
          Measure.dirac ((p.1 : ℝ), (p.2.1 : ℝ), (p.2.2 : ℝ))) := by
  have : ∀ j : ℕ, SFinite (ENNReal.ofReal (m j) • Measure.dirac (j : ℝ)) := fun j ↦ by
    have : IsFiniteMeasure (ENNReal.ofReal (m j) • Measure.dirac (j : ℝ)) :=
      ⟨by simp [ENNReal.ofReal_lt_top]⟩
    infer_instance
  rw [discreteFreqMeasure, Measure.prod_sum, Measure.prod_sum]; congr 1 with p
  rw [smul_dirac_prod_smul_dirac _ _ ENNReal.ofReal_ne_top,
    smul_dirac_prod_smul_dirac _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]

/-- Fubini/Tonelli triple-integral reduction against `(discreteFreqMeasure m)⊗³`. -/
theorem discreteFreqMeasure_triple_integral {m : ℕ → ℝ} {F : ℝ × ℝ × ℝ → ℝ} (hm : ∀ j, 0 ≤ m j)
    (hF : Summable (fun p : ℕ × ℕ × ℕ ↦
      m p.1 * m p.2.1 * m p.2.2 * ‖F ((p.1 : ℝ), (p.2.1 : ℝ), (p.2.2 : ℝ))‖)) :
    Integrable F
        ((discreteFreqMeasure m).prod ((discreteFreqMeasure m).prod (discreteFreqMeasure m))) ∧
      (∫ q, F q
          ∂((discreteFreqMeasure m).prod ((discreteFreqMeasure m).prod (discreteFreqMeasure m)))) =
        ∑' p : ℕ × ℕ × ℕ,
          m p.1 * m p.2.1 * m p.2.2 * F ((p.1 : ℝ), (p.2.1 : ℝ), (p.2.2 : ℝ)) := by
  rw [discreteFreqMeasure_triple_prod]
  have hc : ∀ p : ℕ × ℕ × ℕ,
      ENNReal.ofReal (m p.1) * (ENNReal.ofReal (m p.2.1) * ENNReal.ofReal (m p.2.2)) ≠ ⊤ :=
    fun _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  have htoReal : ∀ p : ℕ × ℕ × ℕ,
      (ENNReal.ofReal (m p.1) * (ENNReal.ofReal (m p.2.1) * ENNReal.ofReal (m p.2.2))).toReal =
        m p.1 * m p.2.1 * m p.2.2 := fun p ↦ by
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hm p.1),
      ENNReal.toReal_ofReal (hm p.2.1), ENNReal.toReal_ofReal (hm p.2.2), mul_assoc]
  have hsum := hF.congr fun p ↦ by rw [← htoReal p]
  exact ⟨integrable_sum_dirac hc hsum,
    (integral_sum_dirac_eq_tsum hc hsum).trans (tsum_congr fun p ↦ by simp [htoReal p])⟩

/-! ### 3. Sorted-Triple Combinators and Isotropic WKE Collision Kernels -/

/-- Largest element `ω_+ = max {ω₁, ω₂, ω₃}` of a frequency triple. -/
def wkeMax (ω₁ ω₂ ω₃ : ℝ) : ℝ := max (max ω₁ ω₂) ω₃

/-- Smallest element `ω_- = min {ω₁, ω₂, ω₃}` of a frequency triple. -/
def wkeMin (ω₁ ω₂ ω₃ : ℝ) : ℝ := min (min ω₁ ω₂) ω₃

/-- Median element `ω_0 = ω₁ + ω₂ + ω₃ - ω_+ - ω_-` of a frequency triple. -/
def wkeMid (ω₁ ω₂ ω₃ : ℝ) : ℝ := ω₁ + ω₂ + ω₃ - wkeMax ω₁ ω₂ ω₃ - wkeMin ω₁ ω₂ ω₃

theorem wkeMax_def (ω₁ ω₂ ω₃ : ℝ) : wkeMax ω₁ ω₂ ω₃ = max (max ω₁ ω₂) ω₃ := rfl

theorem wkeMin_def (ω₁ ω₂ ω₃ : ℝ) : wkeMin ω₁ ω₂ ω₃ = min (min ω₁ ω₂) ω₃ := rfl

theorem wkeMid_def (ω₁ ω₂ ω₃ : ℝ) :
    wkeMid ω₁ ω₂ ω₃ = ω₁ + ω₂ + ω₃ - wkeMax ω₁ ω₂ ω₃ - wkeMin ω₁ ω₂ ω₃ := rfl

@[simp] theorem wkeMax_same (a : ℝ) : wkeMax a a a = a := by simp [wkeMax]

@[simp] theorem wkeMin_same (a : ℝ) : wkeMin a a a = a := by simp [wkeMin]

@[simp] theorem wkeMid_same (a : ℝ) : wkeMid a a a = a := by simp [wkeMid]

theorem wkeMax_swap12 (ω₁ ω₂ ω₃ : ℝ) : wkeMax ω₂ ω₁ ω₃ = wkeMax ω₁ ω₂ ω₃ := by
  simp [wkeMax, max_comm ω₂ ω₁]

theorem wkeMax_swap23 (ω₁ ω₂ ω₃ : ℝ) : wkeMax ω₁ ω₃ ω₂ = wkeMax ω₁ ω₂ ω₃ := by
  simp [wkeMax, max_assoc, max_comm ω₃ ω₂]

theorem wkeMin_swap12 (ω₁ ω₂ ω₃ : ℝ) : wkeMin ω₂ ω₁ ω₃ = wkeMin ω₁ ω₂ ω₃ := by
  simp [wkeMin, min_comm ω₂ ω₁]

theorem wkeMin_swap23 (ω₁ ω₂ ω₃ : ℝ) : wkeMin ω₁ ω₃ ω₂ = wkeMin ω₁ ω₂ ω₃ := by
  simp [wkeMin, min_assoc, min_comm ω₃ ω₂]

theorem wkeMid_swap12 (ω₁ ω₂ ω₃ : ℝ) : wkeMid ω₂ ω₁ ω₃ = wkeMid ω₁ ω₂ ω₃ := by
  rw [wkeMid, wkeMid, wkeMax_swap12, wkeMin_swap12]; ring

theorem wkeMid_swap23 (ω₁ ω₂ ω₃ : ℝ) : wkeMid ω₁ ω₃ ω₂ = wkeMid ω₁ ω₂ ω₃ := by
  rw [wkeMid, wkeMid, wkeMax_swap23, wkeMin_swap23]; ring

private lemma wke_sorted_eval {q m p : ℝ} (hqm : q ≤ m) (hmp : m ≤ p) :
    wkeMin q m p = q ∧ wkeMid q m p = m ∧ wkeMax q m p = p := by
  have hmax : wkeMax q m p = p := by rw [wkeMax, max_eq_right hqm, max_eq_right hmp]
  have hmin : wkeMin q m p = q := by rw [wkeMin, min_eq_left hqm, min_eq_left (hqm.trans hmp)]
  exact ⟨hmin, by rw [wkeMid, hmax, hmin]; ring, hmax⟩

private lemma of_symm_triple {P : ℝ → ℝ → ℝ → Prop}
    (h12 : ∀ a b c, P a b c → P b a c) (h23 : ∀ a b c, P a b c → P a c b)
    (hord : ∀ a b c, a ≤ b → b ≤ c → P a b c) (ω₁ ω₂ ω₃ : ℝ) : P ω₁ ω₂ ω₃ := by
  rcases le_total ω₁ ω₂ with h_12 | h_21
  · rcases le_total ω₂ ω₃ with h_23 | h_32
    · exact hord ω₁ ω₂ ω₃ h_12 h_23
    · exact if h_13 : ω₁ ≤ ω₃ then h23 _ _ _ (hord ω₁ ω₃ ω₂ h_13 h_32)
        else h23 _ _ _ (h12 _ _ _ (hord ω₃ ω₁ ω₂ (le_of_not_ge h_13) h_12))
  · rcases le_total ω₁ ω₃ with h_13 | h_31
    · exact h12 _ _ _ (hord ω₂ ω₁ ω₃ h_21 h_13)
    · exact if h_23 : ω₂ ≤ ω₃ then h12 _ _ _ (h23 _ _ _ (hord ω₂ ω₃ ω₁ h_23 h_31))
        else h12 _ _ _ (h23 _ _ _ (h12 _ _ _ (hord ω₃ ω₂ ω₁ (le_of_not_ge h_23) h_21)))

/-- Ordering `wkeMin ω₁ ω₂ ω₃ ≤ wkeMid ω₁ ω₂ ω₃`. -/
theorem wkeMin_le_wkeMid (ω₁ ω₂ ω₃ : ℝ) : wkeMin ω₁ ω₂ ω₃ ≤ wkeMid ω₁ ω₂ ω₃ := by
  refine of_symm_triple (P := fun a b c ↦ wkeMin a b c ≤ wkeMid a b c)
    (fun a b c h ↦ by rwa [wkeMin_swap12, wkeMid_swap12])
    (fun a b c h ↦ by rwa [wkeMin_swap23, wkeMid_swap23]) (fun a b c hab hbc ↦ ?_) ω₁ ω₂ ω₃
  obtain ⟨hmin, hmid, _⟩ := wke_sorted_eval hab hbc; rwa [hmin, hmid]

/-- Ordering `wkeMid ω₁ ω₂ ω₃ ≤ wkeMax ω₁ ω₂ ω₃`. -/
theorem wkeMid_le_wkeMax (ω₁ ω₂ ω₃ : ℝ) : wkeMid ω₁ ω₂ ω₃ ≤ wkeMax ω₁ ω₂ ω₃ := by
  refine of_symm_triple (P := fun a b c ↦ wkeMid a b c ≤ wkeMax a b c)
    (fun a b c h ↦ by rwa [wkeMid_swap12, wkeMax_swap12])
    (fun a b c h ↦ by rwa [wkeMid_swap23, wkeMax_swap23]) (fun a b c hab hbc ↦ ?_) ω₁ ω₂ ω₃
  obtain ⟨_, hmid, hmax⟩ := wke_sorted_eval hab hbc; rwa [hmid, hmax]

/-- Sum preservation `wkeMin + wkeMid + wkeMax = ω₁ + ω₂ + ω₃`. -/
@[simp] theorem wkeMin_add_wkeMid_add_wkeMax (ω₁ ω₂ ω₃ : ℝ) :
    wkeMin ω₁ ω₂ ω₃ + wkeMid ω₁ ω₂ ω₃ + wkeMax ω₁ ω₂ ω₃ = ω₁ + ω₂ + ω₃ := by rw [wkeMid]; ring

/-- Product preservation `wkeMin * wkeMid * wkeMax = ω₁ * ω₂ * ω₃`. -/
theorem wkeMin_mul_wkeMid_mul_wkeMax (ω₁ ω₂ ω₃ : ℝ) :
    wkeMin ω₁ ω₂ ω₃ * wkeMid ω₁ ω₂ ω₃ * wkeMax ω₁ ω₂ ω₃ = ω₁ * ω₂ * ω₃ := by
  refine of_symm_triple (P := fun a b c ↦ wkeMin a b c * wkeMid a b c * wkeMax a b c = a * b * c)
    (fun a b c h ↦ by rw [wkeMin_swap12, wkeMid_swap12, wkeMax_swap12, h]; ring)
    (fun a b c h ↦ by rw [wkeMin_swap23, wkeMid_swap23, wkeMax_swap23, h]; ring)
    (fun a b c hab hbc ↦ ?_) ω₁ ω₂ ω₃
  obtain ⟨hmin, hmid, hmax⟩ := wke_sorted_eval hab hbc; rw [hmin, hmid, hmax]

/-- Minimum square-root factor `Φ(ω₁, ω₂, ω₃) = √(min {ω₁, ω₂, ω₃, ω₁ + ω₂ - ω₃})`. -/
def wkePhi (ω₁ ω₂ ω₃ : ℝ) : ℝ := Real.sqrt (min (min ω₁ ω₂) (min ω₃ (ω₁ + ω₂ - ω₃)))

theorem wkePhi_def (ω₁ ω₂ ω₃ : ℝ) :
    wkePhi ω₁ ω₂ ω₃ = Real.sqrt (min (min ω₁ ω₂) (min ω₃ (ω₁ + ω₂ - ω₃))) := rfl

theorem wkePhi_nonneg (ω₁ ω₂ ω₃ : ℝ) : 0 ≤ wkePhi ω₁ ω₂ ω₃ := Real.sqrt_nonneg _

theorem wkePhi_swap12 (ω₁ ω₂ ω₃ : ℝ) : wkePhi ω₂ ω₁ ω₃ = wkePhi ω₁ ω₂ ω₃ := by
  simp [wkePhi, min_comm ω₂ ω₁, add_comm ω₂ ω₁]

theorem continuous_wkePhi : Continuous (fun p : ℝ × ℝ × ℝ ↦ wkePhi p.1 p.2.1 p.2.2) := by
  unfold wkePhi; fun_prop

/-- Isotropic four-wave collision kernel
`K(ω₁, ω₂, ω₃) = Φ(ω₁, ω₂, ω₃) / √(ω₁ ω₂ ω₃)` on `{ω₁, ω₂, ω₃ > 0, ω₁ + ω₂ - ω₃ > 0}`,
extended by `0` outside the resonant positive cone. -/
def wkeKernel (ω₁ ω₂ ω₃ : ℝ) : ℝ :=
  if 0 < ω₁ ∧ 0 < ω₂ ∧ 0 < ω₃ ∧ 0 < ω₁ + ω₂ - ω₃ then
    wkePhi ω₁ ω₂ ω₃ / Real.sqrt (ω₁ * ω₂ * ω₃)
  else 0

theorem wkeKernel_def (ω₁ ω₂ ω₃ : ℝ) : wkeKernel ω₁ ω₂ ω₃ =
    if 0 < ω₁ ∧ 0 < ω₂ ∧ 0 < ω₃ ∧ 0 < ω₁ + ω₂ - ω₃ then
      wkePhi ω₁ ω₂ ω₃ / Real.sqrt (ω₁ * ω₂ * ω₃)
    else 0 := rfl

@[simp] theorem wkeKernel_zero_left (ω₂ ω₃ : ℝ) : wkeKernel 0 ω₂ ω₃ = 0 := by simp [wkeKernel]

/-- Nonnegativity of `wkeKernel`. -/
theorem wkeKernel_nonneg (ω₁ ω₂ ω₃ : ℝ) : 0 ≤ wkeKernel ω₁ ω₂ ω₃ := by
  rw [wkeKernel]; split_ifs
  · exact div_nonneg (wkePhi_nonneg _ _ _) (Real.sqrt_nonneg _)
  · exact le_rfl

/-- Symmetry of `wkeKernel` in its first two arguments. -/
theorem wkeKernel_swap12 (ω₁ ω₂ ω₃ : ℝ) : wkeKernel ω₂ ω₁ ω₃ = wkeKernel ω₁ ω₂ ω₃ := by
  have hcond : (0 < ω₂ ∧ 0 < ω₁ ∧ 0 < ω₃ ∧ 0 < ω₂ + ω₁ - ω₃) ↔
      (0 < ω₁ ∧ 0 < ω₂ ∧ 0 < ω₃ ∧ 0 < ω₁ + ω₂ - ω₃) := by
    constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> exact ⟨h2, h1, h3, by linarith⟩
  simp only [wkeKernel, hcond, wkePhi_swap12, mul_comm ω₂ ω₁]

/-- On `(0, ∞)³`, `wkeKernel ω₁ ω₂ ω₃ = wkePhi ω₁ ω₂ ω₃ / √(ω₁ * ω₂ * ω₃)` identically. -/
theorem wkeKernel_eq_div_of_pos {ω₁ ω₂ ω₃ : ℝ} (h1 : 0 < ω₁) (h2 : 0 < ω₂) (h3 : 0 < ω₃) :
    wkeKernel ω₁ ω₂ ω₃ = wkePhi ω₁ ω₂ ω₃ / Real.sqrt (ω₁ * ω₂ * ω₃) := by
  rw [wkeKernel]; split_ifs with h
  · rfl
  · have h4 : ω₁ + ω₂ - ω₃ ≤ 0 := not_lt.mp fun hpos ↦ h ⟨h1, h2, h3, hpos⟩
    rw [wkePhi, Real.sqrt_eq_zero_of_nonpos
      ((min_le_right _ _).trans ((min_le_right _ _).trans h4)), zero_div]

/-- Borel measurability of `wkeKernel` on `ℝ × ℝ × ℝ`. -/
theorem measurable_wkeKernel : Measurable (fun p : ℝ × ℝ × ℝ ↦ wkeKernel p.1 p.2.1 p.2.2) := by
  have hopen :
      IsOpen {p : ℝ × ℝ × ℝ | 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧ 0 < p.1 + p.2.1 - p.2.2} :=
    (isOpen_lt continuous_const continuous_fst).inter <|
      (isOpen_lt continuous_const (continuous_fst.comp continuous_snd)).inter <|
        (isOpen_lt continuous_const (continuous_snd.comp continuous_snd)).inter <|
          isOpen_lt continuous_const ((continuous_fst.add (continuous_fst.comp continuous_snd)).sub
            (continuous_snd.comp continuous_snd))
  exact Measurable.ite hopen.measurableSet
    (continuous_wkePhi.measurable.div (by fun_prop)) measurable_const

/-- Pointwise upper bound `wkeKernel ω₁ ω₂ ω₃ ≤ 1 / √(ω_0 * ω_+)` for `ω₁, ω₂, ω₃ > 0`. -/
theorem wkeKernel_le_inv_sqrt_prod {ω₁ ω₂ ω₃ : ℝ} (h1 : 0 < ω₁) (h2 : 0 < ω₂) (h3 : 0 < ω₃) :
    wkeKernel ω₁ ω₂ ω₃ ≤ 1 / Real.sqrt (wkeMid ω₁ ω₂ ω₃ * wkeMax ω₁ ω₂ ω₃) := by
  rw [wkeKernel_eq_div_of_pos h1 h2 h3]
  have hmin_pos : 0 < wkeMin ω₁ ω₂ ω₃ := lt_min (lt_min h1 h2) h3
  have hphi_le : wkePhi ω₁ ω₂ ω₃ ≤ Real.sqrt (wkeMin ω₁ ω₂ ω₃) :=
    Real.sqrt_le_sqrt (min_le_min le_rfl (min_le_left _ _))
  have hsq_pos : 0 < Real.sqrt (wkeMin ω₁ ω₂ ω₃) := Real.sqrt_pos.mpr hmin_pos
  rw [← wkeMin_mul_wkeMid_mul_wkeMax ω₁ ω₂ ω₃, mul_assoc, Real.sqrt_mul hmin_pos.le]
  refine (div_le_div_of_nonneg_right hphi_le (by positivity)).trans_eq ?_
  simpa using mul_div_mul_left (1 : ℝ) (Real.sqrt (wkeMid ω₁ ω₂ ω₃ * wkeMax ω₁ ω₂ ω₃)) hsq_pos.ne'

/-- Uniform kernel bound `wkeKernel ω₁ ω₂ ω₃ ≤ 1 / c` when `0 < c ≤ ω₁, ω₂, ω₃`. -/
theorem wkeKernel_le_inv_of_le {c ω₁ ω₂ ω₃ : ℝ}
    (hc : 0 < c) (h1 : c ≤ ω₁) (h2 : c ≤ ω₂) (h3 : c ≤ ω₃) :
    wkeKernel ω₁ ω₂ ω₃ ≤ 1 / c := by
  have hc_mid : c ≤ wkeMid ω₁ ω₂ ω₃ :=
    (le_min (le_min h1 h2) h3).trans (wkeMin_le_wkeMid ω₁ ω₂ ω₃)
  have hc_max : c ≤ wkeMax ω₁ ω₂ ω₃ := hc_mid.trans (wkeMid_le_wkeMax ω₁ ω₂ ω₃)
  have hsq : c ≤ Real.sqrt (wkeMid ω₁ ω₂ ω₃ * wkeMax ω₁ ω₂ ω₃) := by
    rw [← Real.sqrt_mul_self hc.le]
    exact Real.sqrt_le_sqrt (mul_le_mul hc_mid hc_max hc.le (hc.le.trans hc_mid))
  exact (wkeKernel_le_inv_sqrt_prod (hc.trans_le h1) (hc.trans_le h2) (hc.trans_le h3)).trans
    (one_div_le_one_div_of_le hc hsq)

/-- Resonant four-wave test difference `φ(ω₁ + ω₂ - ω₃) + φ(ω₃) - φ(ω₁) - φ(ω₂)`. -/
def wkeTestDiff (φ : ℝ → ℝ) (ω₁ ω₂ ω₃ : ℝ) : ℝ := φ (ω₁ + ω₂ - ω₃) + φ ω₃ - φ ω₁ - φ ω₂

theorem wkeTestDiff_def (φ : ℝ → ℝ) (ω₁ ω₂ ω₃ : ℝ) :
    wkeTestDiff φ ω₁ ω₂ ω₃ = φ (ω₁ + ω₂ - ω₃) + φ ω₃ - φ ω₁ - φ ω₂ := rfl

@[simp] theorem wkeTestDiff_same (φ : ℝ → ℝ) (a : ℝ) : wkeTestDiff φ a a a = 0 := by
  simp [wkeTestDiff]

@[simp] theorem wkeTestDiff_zero (ω₁ ω₂ ω₃ : ℝ) : wkeTestDiff (0 : ℝ → ℝ) ω₁ ω₂ ω₃ = 0 := by
  simp [wkeTestDiff]

theorem wkeTestDiff_swap12 (φ : ℝ → ℝ) (ω₁ ω₂ ω₃ : ℝ) :
    wkeTestDiff φ ω₂ ω₁ ω₃ = wkeTestDiff φ ω₁ ω₂ ω₃ := by
  simp only [wkeTestDiff, add_comm ω₂ ω₁]; ring

/-- First sorted-triple second-difference operator
`𝓗¹_φ(ω₁, ω₂, ω₃) = φ(ω_+ + ω_0 - ω_-) + φ(ω_- + ω_+ - ω_0) - 2 φ(ω_+)`. -/
def wkeH1 (φ : ℝ → ℝ) (ω₁ ω₂ ω₃ : ℝ) : ℝ :=
  let p := wkeMax ω₁ ω₂ ω₃; let m := wkeMid ω₁ ω₂ ω₃; let q := wkeMin ω₁ ω₂ ω₃
  φ (p + m - q) + φ (q + p - m) - 2 * φ p

theorem wkeH1_def (φ : ℝ → ℝ) (ω₁ ω₂ ω₃ : ℝ) :
    wkeH1 φ ω₁ ω₂ ω₃ = φ (wkeMax ω₁ ω₂ ω₃ + wkeMid ω₁ ω₂ ω₃ - wkeMin ω₁ ω₂ ω₃) +
      φ (wkeMin ω₁ ω₂ ω₃ + wkeMax ω₁ ω₂ ω₃ - wkeMid ω₁ ω₂ ω₃) - 2 * φ (wkeMax ω₁ ω₂ ω₃) := rfl

@[simp] theorem wkeH1_zero (ω₁ ω₂ ω₃ : ℝ) : wkeH1 (0 : ℝ → ℝ) ω₁ ω₂ ω₃ = 0 := by simp [wkeH1]

/-- Second sorted-triple second-difference operator
`𝓗²_φ(ω₁, ω₂, ω₃) = φ(ω_+) + φ(ω_- + ω_0 - ω_+) - φ(ω_0) - φ(ω_-)`. -/
def wkeH2 (φ : ℝ → ℝ) (ω₁ ω₂ ω₃ : ℝ) : ℝ :=
  let p := wkeMax ω₁ ω₂ ω₃; let m := wkeMid ω₁ ω₂ ω₃; let q := wkeMin ω₁ ω₂ ω₃
  φ p + φ (q + m - p) - φ m - φ q

theorem wkeH2_def (φ : ℝ → ℝ) (ω₁ ω₂ ω₃ : ℝ) :
    wkeH2 φ ω₁ ω₂ ω₃ = φ (wkeMax ω₁ ω₂ ω₃) +
      φ (wkeMin ω₁ ω₂ ω₃ + wkeMid ω₁ ω₂ ω₃ - wkeMax ω₁ ω₂ ω₃) -
      φ (wkeMid ω₁ ω₂ ω₃) - φ (wkeMin ω₁ ω₂ ω₃) := rfl

@[simp] theorem wkeH2_zero (ω₁ ω₂ ω₃ : ℝ) : wkeH2 (0 : ℝ → ℝ) ω₁ ω₂ ω₃ = 0 := by simp [wkeH2]

/-- Symmetrized collision test factor
`𝓖_φ(ω₁, ω₂, ω₃) = (1 / 3) (√ω_- 𝓗¹_φ + √(max(ω_0 + ω_- - ω_+, 0)) 𝓗²_φ)`. -/
def wkeG (φ : ℝ → ℝ) (ω₁ ω₂ ω₃ : ℝ) : ℝ :=
  (1 / 3 : ℝ) * (Real.sqrt (wkeMin ω₁ ω₂ ω₃) * wkeH1 φ ω₁ ω₂ ω₃ +
    Real.sqrt (max (wkeMid ω₁ ω₂ ω₃ + wkeMin ω₁ ω₂ ω₃ - wkeMax ω₁ ω₂ ω₃) 0) * wkeH2 φ ω₁ ω₂ ω₃)

theorem wkeG_def (φ : ℝ → ℝ) (ω₁ ω₂ ω₃ : ℝ) :
    wkeG φ ω₁ ω₂ ω₃ = (1 / 3 : ℝ) * (Real.sqrt (wkeMin ω₁ ω₂ ω₃) * wkeH1 φ ω₁ ω₂ ω₃ +
      Real.sqrt (max (wkeMid ω₁ ω₂ ω₃ + wkeMin ω₁ ω₂ ω₃ - wkeMax ω₁ ω₂ ω₃) 0) *
        wkeH2 φ ω₁ ω₂ ω₃) := rfl

@[simp] theorem wkeG_zero (ω₁ ω₂ ω₃ : ℝ) : wkeG (0 : ℝ → ℝ) ω₁ ω₂ ω₃ = 0 := by simp [wkeG]

theorem wkeG_swap12 (φ : ℝ → ℝ) (ω₁ ω₂ ω₃ : ℝ) : wkeG φ ω₂ ω₁ ω₃ = wkeG φ ω₁ ω₂ ω₃ := by
  simp only [wkeG, wkeH1, wkeH2, wkeMax_swap12, wkeMid_swap12, wkeMin_swap12]

theorem wkeG_swap23 (φ : ℝ → ℝ) (ω₁ ω₂ ω₃ : ℝ) : wkeG φ ω₁ ω₃ ω₂ = wkeG φ ω₁ ω₂ ω₃ := by
  simp only [wkeG, wkeH1, wkeH2, wkeMax_swap23, wkeMid_swap23, wkeMin_swap23]

/-- Weak isotropic four-wave collision operator tested against `φ : ℝ → ℝ`. -/
def wkeCollision (μ : Measure ℝ) (φ : ℝ → ℝ) : ℝ :=
  ∫ p : ℝ × ℝ × ℝ, wkeKernel p.1 p.2.1 p.2.2 * wkeTestDiff φ p.1 p.2.1 p.2.2 ∂(μ.prod (μ.prod μ))

theorem wkeCollision_def (μ : Measure ℝ) (φ : ℝ → ℝ) :
    wkeCollision μ φ = ∫ p : ℝ × ℝ × ℝ,
      wkeKernel p.1 p.2.1 p.2.2 * wkeTestDiff φ p.1 p.2.1 p.2.2 ∂(μ.prod (μ.prod μ)) := rfl

@[simp] theorem wkeCollision_zero_left (φ : ℝ → ℝ) : wkeCollision (0 : Measure ℝ) φ = 0 := by
  simp [wkeCollision]

@[simp] theorem wkeCollision_zero_right (μ : Measure ℝ) : wkeCollision μ (0 : ℝ → ℝ) = 0 := by
  simp [wkeCollision]

/-- Six-permutation `S_3` symmetrization identity equating the average of `wkePhi * wkeTestDiff φ`
over all permutations of `(ω₁, ω₂, ω₃) ∈ (0, ∞)³` with `wkeG φ ω₁ ω₂ ω₃`. -/
theorem wkeG_eq_avg_six_perms (φ : ℝ → ℝ) {ω₁ ω₂ ω₃ : ℝ}
    (h1 : 0 < ω₁) (h2 : 0 < ω₂) (h3 : 0 < ω₃) :
    (1 / 6 : ℝ) * (wkePhi ω₁ ω₂ ω₃ * wkeTestDiff φ ω₁ ω₂ ω₃ +
        wkePhi ω₂ ω₁ ω₃ * wkeTestDiff φ ω₂ ω₁ ω₃ + wkePhi ω₁ ω₃ ω₂ * wkeTestDiff φ ω₁ ω₃ ω₂ +
        wkePhi ω₃ ω₁ ω₂ * wkeTestDiff φ ω₃ ω₁ ω₂ + wkePhi ω₂ ω₃ ω₁ * wkeTestDiff φ ω₂ ω₃ ω₁ +
        wkePhi ω₃ ω₂ ω₁ * wkeTestDiff φ ω₃ ω₂ ω₁) = wkeG φ ω₁ ω₂ ω₃ := by
  have hmain : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c →
      (1 / 6 : ℝ) * (wkePhi a b c * wkeTestDiff φ a b c + wkePhi b a c * wkeTestDiff φ b a c +
          wkePhi a c b * wkeTestDiff φ a c b + wkePhi c a b * wkeTestDiff φ c a b +
          wkePhi b c a * wkeTestDiff φ b c a + wkePhi c b a * wkeTestDiff φ c b a) =
        wkeG φ a b c := by
    refine of_symm_triple
      (fun a b c ih hb ha hc ↦ by rw [wkeG_swap12, ← ih ha hb hc]; ring)
      (fun a b c ih ha hc hb ↦ by rw [wkeG_swap23, ← ih ha hb hc]; ring)
      (fun q m p hqm hmp _ _ _ ↦ ?_)
    obtain ⟨hmin, hmid, hmax⟩ := wke_sorted_eval hqm hmp
    have hphi_qmp : wkePhi q m p = Real.sqrt (max (m + q - p) 0) := by
      rw [wkePhi, min_eq_left hqm, min_eq_right (by linarith : q + m - p ≤ p),
        min_eq_right (by linarith)]
      by_cases hpos : 0 ≤ m + q - p
      · rw [max_eq_left hpos, add_comm q m]
      · rw [max_eq_right (le_of_not_ge hpos), Real.sqrt_zero,
          Real.sqrt_eq_zero_of_nonpos (by linarith)]
    have hphi_qpm : wkePhi q p m = Real.sqrt q := by
      rw [wkePhi, min_eq_left (hqm.trans hmp), min_eq_left (le_min hqm (by linarith))]
    have hphi_mpq : wkePhi m p q = Real.sqrt q := by
      rw [wkePhi, min_eq_left hmp, min_eq_left (by linarith : q ≤ m + p - q), min_eq_right hqm]
    rw [wkePhi_swap12 q m p, wkePhi_swap12 q p m, wkePhi_swap12 m p q,
      hphi_qmp, hphi_qpm, hphi_mpq, wkeG_def, wkeH1_def, wkeH2_def, hmin, hmid, hmax]
    simp only [wkeTestDiff, add_comm m q, add_comm p q, add_comm m p]; ring
  exact hmain ω₁ ω₂ ω₃ h1 h2 h3

/-- Six-permutation `S_3` symmetrization identity for `wkeKernel * wkeTestDiff φ` on `(0, ∞)³`. -/
theorem wkeKernel_mul_wkeTestDiff_symm (φ : ℝ → ℝ) {ω₁ ω₂ ω₃ : ℝ}
    (h1 : 0 < ω₁) (h2 : 0 < ω₂) (h3 : 0 < ω₃) :
    (1 / 6 : ℝ) * (wkeKernel ω₁ ω₂ ω₃ * wkeTestDiff φ ω₁ ω₂ ω₃ +
        wkeKernel ω₂ ω₁ ω₃ * wkeTestDiff φ ω₂ ω₁ ω₃ +
        wkeKernel ω₁ ω₃ ω₂ * wkeTestDiff φ ω₁ ω₃ ω₂ +
        wkeKernel ω₃ ω₁ ω₂ * wkeTestDiff φ ω₃ ω₁ ω₂ +
        wkeKernel ω₂ ω₃ ω₁ * wkeTestDiff φ ω₂ ω₃ ω₁ +
        wkeKernel ω₃ ω₂ ω₁ * wkeTestDiff φ ω₃ ω₂ ω₁) =
      wkeG φ ω₁ ω₂ ω₃ / Real.sqrt (ω₁ * ω₂ * ω₃) := by
  rw [wkeKernel_eq_div_of_pos h1 h2 h3, wkeKernel_eq_div_of_pos h2 h1 h3,
    wkeKernel_eq_div_of_pos h1 h3 h2, wkeKernel_eq_div_of_pos h3 h1 h2,
    wkeKernel_eq_div_of_pos h2 h3 h1, wkeKernel_eq_div_of_pos h3 h2 h1]
  rw [show ω₂ * ω₁ * ω₃ = ω₁ * ω₂ * ω₃ by ring, show ω₁ * ω₃ * ω₂ = ω₁ * ω₂ * ω₃ by ring,
    show ω₃ * ω₁ * ω₂ = ω₁ * ω₂ * ω₃ by ring, show ω₂ * ω₃ * ω₁ = ω₁ * ω₂ * ω₃ by ring,
    show ω₃ * ω₂ * ω₁ = ω₁ * ω₂ * ω₃ by ring, ← wkeG_eq_avg_six_perms φ h1 h2 h3]
  ring

/-! ### 4. Iterated Resonant Frequency Sets `A_n` and `A*` -/

/-- Single resonant four-wave frequency step `(A + A - A) ∩ (0, ∞)`. -/
def wkeSupportStep (A : Set ℝ) : Set ℝ :=
  {x : ℝ | 0 < x ∧ ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, x = a + b - c}

theorem wkeSupportStep_def (A : Set ℝ) :
    wkeSupportStep A = {x : ℝ | 0 < x ∧ ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, x = a + b - c} := rfl

@[simp] theorem mem_wkeSupportStep_iff {A : Set ℝ} {x : ℝ} :
    x ∈ wkeSupportStep A ↔ 0 < x ∧ ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, x = a + b - c := Iff.rfl

/-- Iterated resonant frequency support levels (`0 ↦ A`, `n + 1 ↦ wkeSupportStep (level n)`),
corresponding to `A_{n+1}` in Escobedo–Velázquez / Dolce–Grande (`0`-indexed in Lean). -/
def wkeSupportLevel (A : Set ℝ) : ℕ → Set ℝ
  | 0 => A
  | n + 1 => wkeSupportStep (wkeSupportLevel A n)

@[simp] theorem wkeSupportLevel_zero (A : Set ℝ) : wkeSupportLevel A 0 = A := rfl

@[simp] theorem wkeSupportLevel_succ (A : Set ℝ) (n : ℕ) :
    wkeSupportLevel A (n + 1) = wkeSupportStep (wkeSupportLevel A n) := rfl

/-- Asymptotic resonant frequency support `A* = ⋃ n : ℕ, wkeSupportLevel A n`. -/
def wkeAsymptoticSupport (A : Set ℝ) : Set ℝ := ⋃ n, wkeSupportLevel A n

theorem wkeAsymptoticSupport_def (A : Set ℝ) :
    wkeAsymptoticSupport A = ⋃ n, wkeSupportLevel A n := rfl

@[simp] theorem mem_wkeAsymptoticSupport_iff {A : Set ℝ} {x : ℝ} :
    x ∈ wkeAsymptoticSupport A ↔ ∃ n : ℕ, x ∈ wkeSupportLevel A n := mem_iUnion

/-- Inclusion `A ⊆ wkeAsymptoticSupport A` via level `0`. -/
theorem subset_wkeAsymptoticSupport (A : Set ℝ) : A ⊆ wkeAsymptoticSupport A :=
  subset_iUnion (wkeSupportLevel A) 0

/-- If `A ⊆ (0, ∞)`, then `A ⊆ wkeSupportStep A` via `x = x + x - x`. -/
theorem subset_wkeSupportStep {A : Set ℝ} (hA : A ⊆ Ioi 0) : A ⊆ wkeSupportStep A :=
  fun x hx ↦ ⟨hA hx, x, hx, x, hx, x, hx, by ring⟩

theorem wkeSupportStep_subset_Ioi (A : Set ℝ) : wkeSupportStep A ⊆ Ioi 0 := fun _ hx ↦ hx.1

private lemma wkeSupportLevel_subset_Ioi {A : Set ℝ} (hA : A ⊆ Ioi 0) :
    ∀ n : ℕ, wkeSupportLevel A n ⊆ Ioi 0
  | 0 => hA
  | n + 1 => wkeSupportStep_subset_Ioi (wkeSupportLevel A n)

/-- If `A ⊆ (0, ∞)`, then `wkeAsymptoticSupport A ⊆ (0, ∞)`. -/
theorem wkeAsymptoticSupport_subset_Ioi {A : Set ℝ} (hA : A ⊆ Ioi 0) :
    wkeAsymptoticSupport A ⊆ Ioi 0 := iUnion_subset (wkeSupportLevel_subset_Ioi hA)

/-- Monotonicity of `wkeSupportLevel A` when `A ⊆ (0, ∞)`. -/
theorem wkeSupportLevel_mono {A : Set ℝ} (hA : A ⊆ Ioi 0) : Monotone (wkeSupportLevel A) :=
  monotone_nat_of_le_succ fun n ↦ subset_wkeSupportStep (wkeSupportLevel_subset_Ioi hA n)

/-- Resonant three-wave closure of `wkeAsymptoticSupport A` when `A ⊆ (0, ∞)`. -/
theorem wkeAsymptoticSupport_closed_three {A : Set ℝ} (hA : A ⊆ Ioi 0) {a b c : ℝ}
    (ha : a ∈ wkeAsymptoticSupport A) (hb : b ∈ wkeAsymptoticSupport A)
    (hc : c ∈ wkeAsymptoticSupport A) (hpos : 0 < a + b - c) :
    a + b - c ∈ wkeAsymptoticSupport A := by
  obtain ⟨na, hna⟩ := mem_wkeAsymptoticSupport_iff.mp ha
  obtain ⟨nb, hnb⟩ := mem_wkeAsymptoticSupport_iff.mp hb
  obtain ⟨nc, hnc⟩ := mem_wkeAsymptoticSupport_iff.mp hc
  let N := max (max na nb) nc
  have hmono := wkeSupportLevel_mono hA
  exact mem_wkeAsymptoticSupport_iff.mpr ⟨N + 1, hpos,
    a, hmono ((le_max_left na nb).trans (le_max_left _ nc)) hna,
    b, hmono ((le_max_right na nb).trans (le_max_left _ nc)) hnb,
    c, hmono (le_max_right _ nc) hnc, rfl⟩

private lemma wkeAsymptoticSupport_subset_of_step {A S : Set ℝ} (hAS : A ⊆ S)
    (hstep : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, 0 < a + b - c → a + b - c ∈ S) :
    wkeAsymptoticSupport A ⊆ S := by
  refine iUnion_subset fun n ↦ ?_
  induction n with
  | zero => exact hAS
  | succ n ih =>
    rintro x ⟨hxpos, a, ha, b, hb, c, hc, rfl⟩
    exact hstep a (ih ha) b (ih hb) c (ih hc) hxpos

/-- Positive-integer sublattice invariance: if `A ⊆ ℕ₊`, then `wkeAsymptoticSupport A ⊆ ℕ₊`. -/
theorem wkeAsymptoticSupport_subset_posNat {A : Set ℝ}
    (hA : A ⊆ (Nat.cast : ℕ → ℝ) '' Ioi (0 : ℕ)) :
    wkeAsymptoticSupport A ⊆ (Nat.cast : ℕ → ℝ) '' Ioi (0 : ℕ) := by
  refine wkeAsymptoticSupport_subset_of_step hA ?_
  rintro _ ⟨ia, _, rfl⟩ _ ⟨ib, _, rfl⟩ _ ⟨ic, _, rfl⟩ hpos
  have hlt := Nat.cast_lt.mp (by push_cast; linarith : (ic : ℝ) < ((ia + ib : ℕ) : ℝ))
  exact ⟨ia + ib - ic, Nat.sub_pos_of_lt hlt, by rw [Nat.cast_sub hlt.le, Nat.cast_add]⟩

/-- Generation of `ℕ₊` whenever `A ⊆ ℕ₊` and `1, 2 ∈ wkeAsymptoticSupport A`. -/
theorem wkeAsymptoticSupport_eq_posNat_of_mem_one_two {A : Set ℝ}
    (hA : A ⊆ (Nat.cast : ℕ → ℝ) '' Ioi (0 : ℕ))
    (h1 : (1 : ℝ) ∈ wkeAsymptoticSupport A) (h2 : (2 : ℝ) ∈ wkeAsymptoticSupport A) :
    wkeAsymptoticSupport A = (Nat.cast : ℕ → ℝ) '' Ioi (0 : ℕ) := by
  have hApos : A ⊆ Ioi 0 := fun x hx ↦ by obtain ⟨k, hk, rfl⟩ := hA hx; exact Nat.cast_pos.mpr hk
  have hall : ∀ m : ℕ, ((m + 1 : ℕ) : ℝ) ∈ wkeAsymptoticSupport A := by
    intro m; induction m with
    | zero => simpa using h1
    | succ m ih =>
      have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) + 2 - 1 := by
        have : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_nonneg _; linarith
      rw [← (by push_cast; ring : ((m + 1 : ℕ) : ℝ) + 2 - 1 = ((m + 2 : ℕ) : ℝ))]
      exact wkeAsymptoticSupport_closed_three hApos ih h2 h1 hpos
  refine Subset.antisymm (wkeAsymptoticSupport_subset_posNat hA) ?_
  rintro _ ⟨k, hk, rfl⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'; exact hall m

/-- Odd positive integer sublattice invariance under `wkeAsymptoticSupport`. -/
theorem wkeAsymptoticSupport_odd_subset {A : Set ℝ}
    (hA : A ⊆ {x : ℝ | ∃ k : ℕ, x = (2 * k + 1 : ℝ)}) :
    wkeAsymptoticSupport A ⊆ {x : ℝ | ∃ k : ℕ, x = (2 * k + 1 : ℝ)} := by
  refine wkeAsymptoticSupport_subset_of_step hA ?_
  rintro _ ⟨ka, rfl⟩ _ ⟨kb, rfl⟩ _ ⟨kc, rfl⟩ hpos
  have hle : kc ≤ ka + kb := by
    by_contra hlt; push Not at hlt
    have : (ka : ℝ) + kb + 1 ≤ kc := by exact_mod_cast Nat.succ_le_of_lt hlt
    linarith
  exact ⟨ka + kb - kc, by rw [Nat.cast_sub hle, Nat.cast_add]; ring⟩

/-- Even positive integer sublattice invariance under `wkeAsymptoticSupport`. -/
theorem wkeAsymptoticSupport_even_subset {A : Set ℝ}
    (hA : A ⊆ {x : ℝ | ∃ k : ℕ, 0 < k ∧ x = (2 * k : ℝ)}) :
    wkeAsymptoticSupport A ⊆ {x : ℝ | ∃ k : ℕ, 0 < k ∧ x = (2 * k : ℝ)} := by
  refine wkeAsymptoticSupport_subset_of_step hA ?_
  rintro _ ⟨ka, _, rfl⟩ _ ⟨kb, _, rfl⟩ _ ⟨kc, _, rfl⟩ hpos
  have hlt := Nat.cast_lt.mp (by push_cast; linarith : (kc : ℝ) < ((ka + kb : ℕ) : ℝ))
  exact ⟨ka + kb - kc, Nat.sub_pos_of_lt hlt, by rw [Nat.cast_sub hlt.le, Nat.cast_add]; ring⟩

/-- The positive integer lattice `ℕ₊ ⊆ ℝ` is closed in `ℝ`. -/
theorem isClosed_posNat_cast : IsClosed ((Nat.cast : ℕ → ℝ) '' Ioi (0 : ℕ)) := by
  rw [← isOpen_compl_iff]
  have hcompl : ((Nat.cast : ℕ → ℝ) '' Ioi (0 : ℕ))ᶜ =
      Iio (1 : ℝ) ∪ ⋃ n : ℕ, Ioo ((n + 1 : ℕ) : ℝ) ((n + 2 : ℕ) : ℝ) := by
    ext x
    simp only [mem_compl_iff, mem_image, mem_Ioi, mem_union, mem_Iio, mem_iUnion, mem_Ioo]
    refine ⟨fun hx ↦ ?_, ?_⟩
    · by_cases hx1 : x < 1
      · exact Or.inl hx1
      · have hfl_pos : 1 ≤ ⌊x⌋₊ := (Nat.one_le_floor_iff x).mpr (not_lt.mp hx1)
        refine Or.inr ⟨⌊x⌋₊ - 1, ?_, ?_⟩
        · rw [Nat.sub_add_cancel hfl_pos]
          exact lt_of_le_of_ne (Nat.floor_le (by linarith)) fun heq ↦ hx ⟨⌊x⌋₊, hfl_pos, heq⟩
        · rw [show ⌊x⌋₊ - 1 + 2 = ⌊x⌋₊ + 1 by omega]; exact_mod_cast Nat.lt_floor_add_one x
    · rintro (hx1 | ⟨n, h1, h2⟩) ⟨m, hm, rfl⟩
      · have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        linarith
      · have := Nat.cast_lt.mp h1; have := Nat.cast_lt.mp h2; omega
  rw [hcompl]; exact isOpen_Iio.union (isOpen_iUnion fun _ ↦ isOpen_Ioo)

/-! ### 5. Weak Isotropic WKE Solutions and Stationary Dirac Equilibrium -/

/-- Weak Radon-measure solution `g : ℝ → Measure ℝ` of the isotropic four-wave kinetic equation in
`𝓜_ρ` on `[0, ∞)` with initial datum `g₀`. -/
structure IsWeakIsotropicWKESolution (ρ : ℝ) (g₀ : Measure ℝ) (g : ℝ → Measure ℝ) : Prop where
  /-- Pointwise membership `g t ∈ 𝓜_ρ` for all `t ≥ 0`. -/
  mem_radon : ∀ t ≥ 0, MemWeightedRadon ρ (g t)
  /-- Uniform boundedness of `weightedRadonENorm ρ (g t)` on compact time intervals `[0, T]`. -/
  locally_bounded_norm : ∀ T > 0, ∃ C : ℝ≥0, ∀ t ∈ Icc 0 T, weightedRadonENorm ρ (g t) ≤ C
  /-- Initial condition at `t = 0`. -/
  init : g 0 = g₀
  /-- Weak continuity against continuous compactly supported test functions `φ ∈ C_c(ℝ)`. -/
  weak_cont : ∀ φ : ℝ → ℝ, Continuous φ → HasCompactSupport φ →
    ContinuousOn (fun t ↦ ∫ ω, φ ω ∂(g t)) (Ici 0)
  /-- Integrability of the trilinear four-wave collision integrand against `g(t)⊗³`. -/
  collision_integrable : ∀ φ : ℝ → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
    ∀ t ≥ 0, Integrable (fun p : ℝ × ℝ × ℝ ↦
      wkeKernel p.1 p.2.1 p.2.2 * wkeTestDiff φ p.1 p.2.1 p.2.2) ((g t).prod ((g t).prod (g t)))
  /-- Time interval-integrability of `s ↦ wkeCollision (g s) φ` on `[0, t]` for `φ ∈ C_c²(ℝ)`. -/
  collision_intervalIntegrable : ∀ φ : ℝ → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
    ∀ t ≥ 0, IntervalIntegrable (fun s ↦ wkeCollision (g s) φ) volume 0 t
  /-- Weak integral evolution identity on `[0, t]` for `φ ∈ C_c²(ℝ)`. -/
  weak_integral_eq : ∀ φ : ℝ → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
    ∀ t ≥ 0, (∫ ω, φ ω ∂(g t)) - (∫ ω, φ ω ∂g₀) = ∫ s in (0 : ℝ)..t, wkeCollision (g s) φ

/-- The zero measure trajectory is a stationary weak solution of the isotropic WKE. -/
theorem isWeakIsotropicWKESolution_zero (ρ : ℝ) :
    IsWeakIsotropicWKESolution ρ 0 (fun _ ↦ 0) where
  mem_radon _ _ := memWeightedRadon_zero ρ
  locally_bounded_norm _ _ := ⟨0, fun _ _ ↦ by simp⟩
  init := rfl
  weak_cont _ _ _ := by simp [continuousOn_const]
  collision_integrable _ _ _ _ _ := by simp
  collision_intervalIntegrable _ _ _ _ _ := by simp [intervalIntegrable_const]
  weak_integral_eq _ _ _ _ _ := by simp

private def diracNormBound (ρ a c : ℝ) (hc : 0 ≤ c) : ℝ≥0 :=
  ⟨c * (max ((2 : ℝ) ^ (-ρ)) ((1 + 2 * a) ^ (-ρ)) + 1),
    mul_nonneg hc (add_nonneg
      (le_trans (Real.rpow_nonneg (by norm_num) _) (le_max_left _ _)) zero_le_one)⟩

private lemma weightedRadonENorm_smul_dirac_le (ρ a : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    weightedRadonENorm ρ (ENNReal.ofReal c • Measure.dirac a) ≤
      (diracNormBound ρ a c hc : ℝ≥0∞) := by
  set M : ℝ := max ((2 : ℝ) ^ (-ρ)) ((1 + 2 * a) ^ (-ρ))
  have hM0 : 0 ≤ M := le_trans (Real.rpow_nonneg (by norm_num) _) (le_max_left _ _)
  have h1 : (⨆ R : {R : ℝ // 1 < R}, ENNReal.ofReal ((1 + R.1) ^ (-ρ) / R.1) *
      (ENNReal.ofReal c • Measure.dirac a) (Icc (R.1 / 2) R.1)) ≤ ENNReal.ofReal (c * M) := by
    refine iSup_le fun R ↦ ?_
    by_cases haR : a ∈ Icc (R.1 / 2) R.1
    · rw [smul_apply, smul_eq_mul, Measure.dirac_apply, Set.indicator_of_mem haR, Pi.one_apply,
        mul_one, mul_comm, ← ENNReal.ofReal_mul hc]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hc)
      refine (div_le_self (Real.rpow_nonneg (by linarith [R.2]) _) R.2.le).trans ?_
      exact if hρ : 0 ≤ -ρ then
        (Real.rpow_le_rpow (by linarith [R.2]) (by linarith [haR.1]) hρ).trans (le_max_right _ _)
      else (Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith [R.2])
        (le_of_not_ge hρ)).trans (le_max_left _ _)
    · rw [smul_apply, smul_eq_mul, Measure.dirac_apply, Set.indicator_of_notMem haR, mul_zero,
        mul_zero]; exact zero_le
  have h2 : (ENNReal.ofReal c • Measure.dirac a) (Icc 0 1) ≤ ENNReal.ofReal c := by
    rw [smul_apply, smul_eq_mul]
    exact (mul_le_mul_of_nonneg_left
      ((measure_mono (subset_univ _)).trans_eq (by simp)) zero_le).trans_eq (mul_one _)
  rw [weightedRadonENorm_def]; refine (add_le_add h1 h2).trans_eq ?_
  rw [← ENNReal.ofReal_add (mul_nonneg hc hM0) hc, show c * M + c = c * (M + 1) by ring,
    ENNReal.ofReal_eq_coe_nnreal (mul_nonneg hc (add_nonneg hM0 zero_le_one))]; rfl

/-- Every nonnegative single-frequency Dirac mass `ENNReal.ofReal c • Measure.dirac a` (`a > 0`)
belongs to `𝓜_ρ`. -/
theorem memWeightedRadon_smul_dirac (ρ : ℝ) {a : ℝ} (c : ℝ) (ha : 0 < a) :
    MemWeightedRadon ρ (ENNReal.ofReal c • Measure.dirac a) := by
  have : IsFiniteMeasure (ENNReal.ofReal c • Measure.dirac a) := ⟨by simp [ENNReal.ofReal_lt_top]⟩
  refine ⟨inferInstance, ?_, ?_⟩
  · rw [smul_apply, smul_eq_mul, Measure.dirac_apply,
      Set.indicator_of_notMem (not_lt.mpr ha.le), mul_zero]
  · by_cases hc : 0 ≤ c
    · exact (weightedRadonENorm_smul_dirac_le ρ a hc).trans_lt ENNReal.coe_lt_top
    · rw [ENNReal.ofReal_of_nonpos (le_of_not_ge hc), zero_smul, weightedRadonENorm_zero]
      exact ENNReal.zero_lt_top

private lemma collision_integrand_ae_zero_smul_dirac (c a : ℝ) (φ : ℝ → ℝ) :
    (fun p : ℝ × ℝ × ℝ ↦ wkeKernel p.1 p.2.1 p.2.2 * wkeTestDiff φ p.1 p.2.1 p.2.2) =ᶠ[ae
      ((ENNReal.ofReal c • Measure.dirac a).prod
        ((ENNReal.ofReal c • Measure.dirac a).prod (ENNReal.ofReal c • Measure.dirac a)))] 0 := by
  rw [smul_dirac_prod_smul_dirac _ _ ENNReal.ofReal_ne_top,
    smul_dirac_prod_smul_dirac _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
    Filter.EventuallyEq, ae_iff, smul_apply, smul_eq_mul, Measure.dirac_apply,
    Set.indicator_of_notMem (by simp), mul_zero]

@[simp] theorem wkeCollision_smul_dirac (c a : ℝ) (φ : ℝ → ℝ) :
    wkeCollision (ENNReal.ofReal c • Measure.dirac a) φ = 0 :=
  integral_eq_zero_of_ae (collision_integrand_ae_zero_smul_dirac c a φ)

@[simp] theorem wkeCollision_dirac (a : ℝ) (φ : ℝ → ℝ) : wkeCollision (Measure.dirac a) φ = 0 := by
  simpa using wkeCollision_smul_dirac 1 a φ

/-- Every single-frequency Dirac measure `ENNReal.ofReal c • Measure.dirac a` with `a > 0` and
`c ≥ 0` is a stationary weak solution of the isotropic four-wave kinetic equation in `𝓜_ρ`. -/
theorem isWeakIsotropicWKESolution_dirac (ρ : ℝ) {a c : ℝ} (ha : 0 < a) (hc : 0 ≤ c) :
    IsWeakIsotropicWKESolution ρ (ENNReal.ofReal c • Measure.dirac a)
      (fun _ ↦ ENNReal.ofReal c • Measure.dirac a) where
  mem_radon _ _ := memWeightedRadon_smul_dirac ρ c ha
  locally_bounded_norm _ _ :=
    ⟨diracNormBound ρ a c hc, fun _ _ ↦ weightedRadonENorm_smul_dirac_le ρ a hc⟩
  init := rfl
  weak_cont _ _ _ := continuousOn_const
  collision_integrable φ _ _ _ _ :=
    (integrable_zero _ _ _).congr (collision_integrand_ae_zero_smul_dirac c a φ).symm
  collision_intervalIntegrable φ _ _ _ _ := by
    simp only [wkeCollision_smul_dirac]; exact intervalIntegrable_const
  weak_integral_eq φ _ _ _ _ := by simp [wkeCollision_smul_dirac]

end MeasureTheory

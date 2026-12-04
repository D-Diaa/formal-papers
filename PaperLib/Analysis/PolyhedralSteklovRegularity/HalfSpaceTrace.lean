/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.Sobolev.Trace.Extension
public import TauCeti.Analysis.Sobolev.W1p.Translation

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.Trace.Continuous
import TauCeti.MeasureTheory.Function.Lp.Translation
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Half-space `H^{1/2}` trace and radial dyadic-shell estimates

Elementary physical-space proof of the Gagliardo `H^1(\mathbb{R}_+ \times E) \to H^{1/2}(E)`
forward trace estimate, together with radial dyadic-shell integral bounds on finite-dimensional
nontrivial inner product spaces `E`.

## Main declarations
* `TauCeti.sq_integral_le_measure_mul_lintegral_sq`: `ℝ≥0∞`-valued Cauchy--Schwarz on finite
  measure sets.
* Radial dyadic-shell bounds: `TauCeti.lintegral_annulus_inv_pow_le`,
  `TauCeti.lintegral_exterior_inv_pow_sqrt_le`, `TauCeti.lintegral_exterior_inv_pow_succ_le`,
  `TauCeti.lintegral_ball_inv_pow_pred_le`, `TauCeti.lintegral_Ioi_inv_pow_add_two_le`.
* Flat `H^{1/2}` energy `TauCeti.flatSlobodeckijEnergy` and the forward half-space trace bound
  `TauCeti.flatSlobodeckijEnergy_halfSpaceTrace_le`.
-/

public section

noncomputable section

open MeasureTheory Metric Module Set Filter Topology TopologicalSpace
open scoped Distributions ENNReal Gradient NNReal

namespace TauCeti

/-! ### Elementary Cauchy--Schwarz and radial dyadic-shell bounds -/

section RadialBounds

/-- Elementary `L^2` Cauchy--Schwarz inequality on any finite-measure set, formulated in
`ℝ≥0∞` so it applies without assuming square-integrability a priori. -/
theorem sq_integral_le_measure_mul_lintegral_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (hs_fin : μ s ≠ ⊤) {g : α → ℝ} (hg : IntegrableOn g s μ) :
    ENNReal.ofReal ((∫ z in s, g z ∂μ) ^ 2) ≤ μ s * ∫⁻ z in s, ENNReal.ofReal (g z ^ 2) ∂μ := by
  by_cases hs0 : μ s = 0
  · simp [Measure.restrict_eq_zero.2 hs0]
  by_cases htop : (∫⁻ z in s, ENNReal.ofReal (g z ^ 2) ∂μ) = ⊤
  · rw [htop, ENNReal.mul_top hs0]
    exact le_top
  have hm_pos : 0 < (μ s).toReal := ENNReal.toReal_pos hs0 hs_fin
  have hg2_int : IntegrableOn (fun z ↦ g z ^ 2) s μ := by
    refine ⟨hg.aestronglyMeasurable.pow 2, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact lt_top_iff_ne_top.2 htop
  set m := (μ s).toReal
  set I := ∫ z in s, g z ∂μ
  set c := I / m
  have hc_int : IntegrableOn (fun _ : α ↦ c ^ 2) s μ := integrableOn_const hs_fin
  have h2cg_int : IntegrableOn (fun z ↦ 2 * c * g z) s μ := hg.const_mul (2 * c)
  have hsub_int : IntegrableOn (fun z ↦ g z ^ 2 - 2 * c * g z) s μ := hg2_int.sub h2cg_int
  have hnonneg : 0 ≤ ∫ z in s, (g z - c) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hexpand : ∫ z in s, (g z - c) ^ 2 ∂μ =
      (∫ z in s, g z ^ 2 ∂μ) - (2 * c) * I + c ^ 2 * m := by
    have heq : (fun z ↦ (g z - c) ^ 2) = fun z ↦ (g z ^ 2 - 2 * c * g z) + c ^ 2 := by
      ext z; ring
    rw [heq, integral_add hsub_int hc_int, integral_sub hg2_int h2cg_int, integral_const_mul,
      setIntegral_const, smul_eq_mul, Measure.real, mul_comm m (c ^ 2)]
  have hsq : I ^ 2 ≤ m * ∫ z in s, g z ^ 2 ∂μ := by
    have h1 : 0 ≤ (∫ z in s, g z ^ 2 ∂μ) - (2 * c) * I + c ^ 2 * m := hexpand ▸ hnonneg
    have h2 : (2 * c) * I - c ^ 2 * m = I ^ 2 / m := by
      dsimp only [c]; field_simp [hm_pos.ne']; ring
    have h3 : I ^ 2 / m ≤ ∫ z in s, g z ^ 2 ∂μ := by linarith
    rwa [div_le_iff₀ hm_pos, mul_comm] at h3
  calc
    ENNReal.ofReal (I ^ 2)
      ≤ ENNReal.ofReal (m * ∫ z in s, g z ^ 2 ∂μ) := ENNReal.ofReal_le_ofReal hsq
    _ = ENNReal.ofReal m * ENNReal.ofReal (∫ z in s, g z ^ 2 ∂μ) :=
        ENNReal.ofReal_mul hm_pos.le
    _ = μ s * ∫⁻ z in s, ENNReal.ofReal (g z ^ 2) ∂μ := by
        rw [ENNReal.ofReal_toReal hs_fin,
          ofReal_integral_eq_lintegral_ofReal hg2_int
            (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]

private theorem sqrt_two_pow (k : ℕ) : Real.sqrt ((2 : ℝ) ^ k) = (Real.sqrt 2) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]

private theorem one_sub_inv_sqrt_two_pos : 0 < 1 - (Real.sqrt 2)⁻¹ := by
  have hsqrt2 : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  linarith [inv_lt_one_of_one_lt₀ hsqrt2]

private theorem exists_dyadic_shell_gt {r a : ℝ} (ha : 0 < a) (h : a < r) :
    ∃ k : ℕ, (2 : ℝ) ^ k * a < r ∧ r ≤ (2 : ℝ) ^ (k + 1) * a := by
  have hgt : 1 < r / a := (one_lt_div ha).2 h
  have hex : ∃ n : ℕ, r / a ≤ (2 : ℝ) ^ n := by
    obtain ⟨n, hn⟩ := exists_nat_gt (r / a)
    exact ⟨n, hn.le.trans (by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le)⟩
  let m := Nat.find hex
  have hm_le : r / a ≤ (2 : ℝ) ^ m := Nat.find_spec hex
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
    rw [hm0, pow_zero] at hm_le
    linarith
  refine ⟨m - 1, ?_, ?_⟩
  · have hlt := Nat.find_min hex (Nat.sub_lt hm_pos Nat.one_pos)
    push Not at hlt
    exact (lt_div_iff₀ ha).1 hlt
  · exact (div_le_iff₀ ha).1 (by rwa [Nat.sub_add_cancel hm_pos])

private theorem ofReal_one_sub_half :
    (1 : ℝ≥0∞) - ENNReal.ofReal ((2 : ℝ)⁻¹) = ENNReal.ofReal ((2 : ℝ)⁻¹) := by
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]
  norm_num

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

omit [Nontrivial E] in
/-- Annulus scaling bound: `∫_{t/2 < ‖h‖ < t} ‖h‖^{-d} dh ≤ 2^d vol(B_1)`. -/
theorem lintegral_annulus_inv_pow_le {t : ℝ} (ht : 0 < t) :
    ∫⁻ h : E in {h : E | t / 2 < ‖h‖ ∧ ‖h‖ < t},
        ENNReal.ofReal ((‖h‖ ^ finrank ℝ E)⁻¹) ≤
      ENNReal.ofReal (2 ^ finrank ℝ E) * volume (ball (0 : E) 1) := by
  let d := finrank ℝ E
  let A : Set E := {h : E | t / 2 < ‖h‖ ∧ ‖h‖ < t}
  have hle : ∀ h ∈ A, ENNReal.ofReal ((‖h‖ ^ d)⁻¹) ≤ ENNReal.ofReal (((t / 2) ^ d)⁻¹) :=
    fun h hh ↦ ENNReal.ofReal_le_ofReal
      (inv_anti₀ (pow_pos (half_pos ht) d) (pow_le_pow_left₀ (half_pos ht).le hh.1.le d))
  calc
    ∫⁻ h in A, ENNReal.ofReal ((‖h‖ ^ d)⁻¹)
      ≤ ∫⁻ _ in A, ENNReal.ofReal (((t / 2) ^ d)⁻¹) := setLIntegral_mono_ae'
        ((isOpen_lt continuous_const continuous_norm).inter
          (isOpen_lt continuous_norm continuous_const)).measurableSet
        (Filter.Eventually.of_forall hle)
    _ = ENNReal.ofReal (((t / 2) ^ d)⁻¹) * volume A := setLIntegral_const _ _
    _ ≤ ENNReal.ofReal (((t / 2) ^ d)⁻¹) * volume (closedBall (0 : E) t) := by
        gcongr
        intro h hh
        simpa [mem_closedBall_zero_iff] using hh.2.le
    _ = ENNReal.ofReal (((t / 2) ^ d)⁻¹) * (ENNReal.ofReal (t ^ d) * volume (ball (0 : E) 1)) := by
        rw [Measure.addHaar_closedBall volume (0 : E) ht.le]
    _ = ENNReal.ofReal (2 ^ d) * volume (ball (0 : E) 1) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 (pow_nonneg (half_pos ht).le d))]
        congr 2
        rw [div_pow, inv_div]
        field_simp [ht.ne']

private theorem lintegral_le_of_dyadic_cover {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} {S : ℕ → Set α} {f : α → ℝ≥0∞} {c q : ℝ≥0∞}
    (hcov : s ⊆ ⋃ k : ℕ, S k) (hshell : ∀ k : ℕ, ∫⁻ x in S k, f x ∂μ ≤ c * q ^ k) :
    ∫⁻ x in s, f x ∂μ ≤ c * (1 - q)⁻¹ := by
  calc
    ∫⁻ x in s, f x ∂μ ≤ ∫⁻ x in ⋃ k : ℕ, S k, f x ∂μ := lintegral_mono_set hcov
    _ ≤ ∑' k : ℕ, ∫⁻ x in S k, f x ∂μ := lintegral_iUnion_le _ _
    _ ≤ ∑' k : ℕ, c * q ^ k := tsum_le_tsum hshell
    _ = c * (1 - q)⁻¹ := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]

omit [Nontrivial E] in
/-- Exterior dyadic-shell bound with exponent `d + 1/2`:
`∫_{‖h‖ > a} (‖h‖^d √‖h‖)^{-1} dh ≤ C_d a^{-1/2} vol(B_1)`. -/
theorem lintegral_exterior_inv_pow_sqrt_le {a : ℝ} (ha : 0 < a) :
    ∫⁻ h : E in {h : E | a < ‖h‖},
        ENNReal.ofReal ((‖h‖ ^ finrank ℝ E * Real.sqrt ‖h‖)⁻¹) ≤
      ENNReal.ofReal (2 ^ finrank ℝ E * (1 - (Real.sqrt 2)⁻¹)⁻¹ * (Real.sqrt a)⁻¹) *
        volume (ball (0 : E) 1) := by
  let d := finrank ℝ E
  let S : ℕ → Set E := fun k ↦
    {h : E | (2 : ℝ) ^ k * a < ‖h‖ ∧ ‖h‖ ≤ (2 : ℝ) ^ (k + 1) * a}
  have hshell : ∀ k : ℕ,
      ∫⁻ h in S k, ENNReal.ofReal ((‖h‖ ^ d * Real.sqrt ‖h‖)⁻¹) ≤
        (ENNReal.ofReal (2 ^ d * (Real.sqrt a)⁻¹) * volume (ball (0 : E) 1)) *
          (ENNReal.ofReal ((Real.sqrt 2)⁻¹)) ^ k := by
    intro k
    have hrk : 0 < (2 : ℝ) ^ k * a := by positivity
    have hrk1 : 0 ≤ (2 : ℝ) ^ (k + 1) * a := by positivity
    have hS_meas : MeasurableSet (S k) :=
      (isOpen_lt continuous_const continuous_norm).measurableSet.inter
        (isClosed_le continuous_norm continuous_const).measurableSet
    calc
      ∫⁻ h in S k, ENNReal.ofReal ((‖h‖ ^ d * Real.sqrt ‖h‖)⁻¹)
        ≤ ∫⁻ _ in S k, ENNReal.ofReal ((((2 : ℝ) ^ k * a) ^ d *
            Real.sqrt ((2 : ℝ) ^ k * a))⁻¹) :=
          setLIntegral_mono_ae' hS_meas (Filter.Eventually.of_forall fun h hh ↦
            ENNReal.ofReal_le_ofReal (inv_anti₀ (by positivity)
              (mul_le_mul (pow_le_pow_left₀ hrk.le hh.1.le d) (Real.sqrt_le_sqrt hh.1.le)
                (Real.sqrt_nonneg _) (pow_nonneg (norm_nonneg _) d))))
      _ = ENNReal.ofReal ((((2 : ℝ) ^ k * a) ^ d * Real.sqrt ((2 : ℝ) ^ k * a))⁻¹) *
            volume (S k) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal ((((2 : ℝ) ^ k * a) ^ d * Real.sqrt ((2 : ℝ) ^ k * a))⁻¹) *
            volume (closedBall (0 : E) ((2 : ℝ) ^ (k + 1) * a)) := by
          gcongr; exact fun h hh ↦ by simpa [mem_closedBall_zero_iff] using hh.2
      _ = (ENNReal.ofReal (2 ^ d * (Real.sqrt a)⁻¹) * volume (ball (0 : E) 1)) *
            (ENNReal.ofReal ((Real.sqrt 2)⁻¹)) ^ k := by
          rw [Measure.addHaar_closedBall volume (0 : E) hrk1, ← mul_assoc,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow (by positivity),
            mul_right_comm, ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          rw [Real.sqrt_mul (by positivity), sqrt_two_pow, pow_succ (2 : ℝ) k,
            mul_assoc ((2 : ℝ) ^ k) 2 a, mul_comm 2 a, ← mul_assoc ((2 : ℝ) ^ k) a 2,
            mul_pow, inv_pow]
          have h1 : ((2 : ℝ) ^ k * a) ^ d ≠ 0 := by positivity
          have h2 : Real.sqrt 2 ^ k ≠ 0 := by positivity
          have h3 : Real.sqrt a ≠ 0 := by positivity
          field_simp [h1, h2, h3]; simp only [mul_pow]; rfl
  have h1sub : (1 : ℝ≥0∞) - ENNReal.ofReal ((Real.sqrt 2)⁻¹) =
      ENNReal.ofReal (1 - (Real.sqrt 2)⁻¹) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by positivity)]
  refine (lintegral_le_of_dyadic_cover
    (fun h hh ↦ mem_iUnion.2 (exists_dyadic_shell_gt ha hh)) hshell).trans_eq ?_
  rw [h1sub, ← ENNReal.ofReal_inv_of_pos one_sub_inv_sqrt_two_pos, mul_right_comm,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2; ring

omit [Nontrivial E] in
/-- Exterior dyadic-shell bound with exponent `d + 1`:
`∫_{‖h‖ > a} ‖h‖^{-(d + 1)} dh ≤ 2^{d + 1} a^{-1} vol(B_1)`. -/
theorem lintegral_exterior_inv_pow_succ_le {a : ℝ} (ha : 0 < a) :
    ∫⁻ h : E in {h : E | a < ‖h‖},
        ENNReal.ofReal ((‖h‖ ^ (finrank ℝ E + 1))⁻¹) ≤
      ENNReal.ofReal (2 ^ (finrank ℝ E + 1) * a⁻¹) * volume (ball (0 : E) 1) := by
  let d := finrank ℝ E
  let S : ℕ → Set E := fun k ↦
    {h : E | (2 : ℝ) ^ k * a < ‖h‖ ∧ ‖h‖ ≤ (2 : ℝ) ^ (k + 1) * a}
  have hshell : ∀ k : ℕ,
      ∫⁻ h in S k, ENNReal.ofReal ((‖h‖ ^ (d + 1))⁻¹) ≤
        (ENNReal.ofReal (2 ^ d * a⁻¹) * volume (ball (0 : E) 1)) *
          (ENNReal.ofReal ((2 : ℝ)⁻¹)) ^ k := by
    intro k
    have hrk : 0 < (2 : ℝ) ^ k * a := by positivity
    have hrk1 : 0 ≤ (2 : ℝ) ^ (k + 1) * a := by positivity
    have hS_meas : MeasurableSet (S k) :=
      (isOpen_lt continuous_const continuous_norm).measurableSet.inter
        (isClosed_le continuous_norm continuous_const).measurableSet
    calc
      ∫⁻ h in S k, ENNReal.ofReal ((‖h‖ ^ (d + 1))⁻¹)
        ≤ ∫⁻ _ in S k, ENNReal.ofReal ((((2 : ℝ) ^ k * a) ^ (d + 1))⁻¹) :=
          setLIntegral_mono_ae' hS_meas (Filter.Eventually.of_forall fun h hh ↦
            ENNReal.ofReal_le_ofReal (inv_anti₀ (by positivity)
              (pow_le_pow_left₀ hrk.le hh.1.le (d + 1))))
      _ = ENNReal.ofReal ((((2 : ℝ) ^ k * a) ^ (d + 1))⁻¹) * volume (S k) :=
          setLIntegral_const _ _
      _ ≤ ENNReal.ofReal ((((2 : ℝ) ^ k * a) ^ (d + 1))⁻¹) *
            volume (closedBall (0 : E) ((2 : ℝ) ^ (k + 1) * a)) := by
          gcongr; exact fun h hh ↦ by simpa [mem_closedBall_zero_iff] using hh.2
      _ = (ENNReal.ofReal (2 ^ d * a⁻¹) * volume (ball (0 : E) 1)) *
            (ENNReal.ofReal ((2 : ℝ)⁻¹)) ^ k := by
          rw [Measure.addHaar_closedBall volume (0 : E) hrk1, ← mul_assoc,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow (by positivity),
            mul_right_comm, ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          rw [pow_succ ((2 : ℝ) ^ k * a) d, pow_succ (2 : ℝ) k, mul_assoc ((2 : ℝ) ^ k) 2 a,
            mul_comm 2 a, ← mul_assoc ((2 : ℝ) ^ k) a 2, mul_pow, inv_pow]
          have h1 : ((2 : ℝ) ^ k * a) ^ d ≠ 0 := by positivity
          have h2 : (2 : ℝ) ^ k ≠ 0 := by positivity
          field_simp [h1, h2, ha.ne']; simp only [mul_pow]; rfl
  refine (lintegral_le_of_dyadic_cover
    (fun h hh ↦ mem_iUnion.2 (exists_dyadic_shell_gt ha hh)) hshell).trans_eq ?_
  rw [ofReal_one_sub_half, ← ENNReal.ofReal_inv_of_pos (by norm_num), inv_inv,
    mul_right_comm, ← ENNReal.ofReal_mul (by positivity)]
  congr 2; rw [pow_succ]; ring

/-- Ball singularity bound with exponent `d - 1`:
`∫_{ball 0 R} ‖h‖^{-(d - 1)} dh ≤ 2^d R vol(B_1)`. -/
theorem lintegral_ball_inv_pow_pred_le {R : ℝ} (hR : 0 < R) :
    ∫⁻ h : E in ball (0 : E) R,
        ENNReal.ofReal ((‖h‖ ^ (finrank ℝ E - 1))⁻¹) ≤
      ENNReal.ofReal (2 ^ finrank ℝ E * R) * volume (ball (0 : E) 1) := by
  let d := finrank ℝ E
  have hd : 1 ≤ d := Module.finrank_pos (R := ℝ) (M := E)
  let T : ℕ → Set E := fun k ↦
    {h : E | ((2 : ℝ)⁻¹) ^ (k + 1) * R < ‖h‖ ∧ ‖h‖ ≤ ((2 : ℝ)⁻¹) ^ k * R}
  have hcov : ball (0 : E) R \ {(0 : E)} ⊆ ⋃ k : ℕ, T k := by
    intro h ⟨hhR, hh0⟩
    have hnorm_pos : 0 < ‖h‖ := norm_pos_iff.2 hh0
    have hnorm_lt : ‖h‖ < R := by simpa [mem_ball_zero_iff] using hhR
    have hex : ∃ n : ℕ, ((2 : ℝ)⁻¹) ^ n * R < ‖h‖ := by
      obtain ⟨n, hn⟩ := exists_nat_gt (R / ‖h‖)
      refine ⟨n, ?_⟩
      have h2n : (R / ‖h‖) < (2 : ℝ) ^ n :=
        hn.trans_le (by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le)
      rw [inv_pow, inv_mul_eq_div, div_lt_iff₀ (by positivity)]
      exact (div_lt_iff₀ hnorm_pos).1 h2n |>.trans_eq (mul_comm _ _)
    let m := Nat.find hex
    have hm_lt : ((2 : ℝ)⁻¹) ^ m * R < ‖h‖ := Nat.find_spec hex
    have hm_pos : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
      rw [hm0, pow_zero, one_mul] at hm_lt; linarith
    refine mem_iUnion.2 ⟨m - 1, ?_, ?_⟩
    · rwa [Nat.sub_add_cancel hm_pos]
    · have hge := Nat.find_min hex (Nat.sub_lt hm_pos Nat.one_pos)
      push Not at hge; exact hge
  have hshell : ∀ k : ℕ,
      ∫⁻ h in T k, ENNReal.ofReal ((‖h‖ ^ (d - 1))⁻¹) ≤
        (ENNReal.ofReal (2 ^ (d - 1) * R) * volume (ball (0 : E) 1)) *
          (ENNReal.ofReal ((2 : ℝ)⁻¹)) ^ k := by
    intro k
    have hlow : 0 < ((2 : ℝ)⁻¹) ^ (k + 1) * R := by positivity
    have hhi : 0 ≤ ((2 : ℝ)⁻¹) ^ k * R := by positivity
    have hT_meas : MeasurableSet (T k) :=
      (isOpen_lt continuous_const continuous_norm).measurableSet.inter
        (isClosed_le continuous_norm continuous_const).measurableSet
    calc
      ∫⁻ h in T k, ENNReal.ofReal ((‖h‖ ^ (d - 1))⁻¹)
        ≤ ∫⁻ _ in T k, ENNReal.ofReal (((((2 : ℝ)⁻¹) ^ (k + 1) * R) ^ (d - 1))⁻¹) :=
          setLIntegral_mono_ae' hT_meas (Filter.Eventually.of_forall fun h hh ↦
            ENNReal.ofReal_le_ofReal (inv_anti₀ (by positivity)
              (pow_le_pow_left₀ hlow.le hh.1.le (d - 1))))
      _ = ENNReal.ofReal (((((2 : ℝ)⁻¹) ^ (k + 1) * R) ^ (d - 1))⁻¹) * volume (T k) :=
          setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (((((2 : ℝ)⁻¹) ^ (k + 1) * R) ^ (d - 1))⁻¹) *
            volume (closedBall (0 : E) (((2 : ℝ)⁻¹) ^ k * R)) := by
          gcongr; exact fun h hh ↦ by simpa [mem_closedBall_zero_iff] using hh.2
      _ = (ENNReal.ofReal (2 ^ (d - 1) * R) * volume (ball (0 : E) 1)) *
            (ENNReal.ofReal ((2 : ℝ)⁻¹)) ^ k := by
          rw [Measure.addHaar_closedBall volume (0 : E) hhi, ← mul_assoc,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow (by positivity),
            mul_right_comm, ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          have hd_eq : finrank ℝ E = (d - 1) + 1 := (Nat.sub_add_cancel hd).symm
          rw [hd_eq, pow_succ (((2 : ℝ)⁻¹) ^ k * R) (d - 1), pow_succ ((2 : ℝ)⁻¹) k,
            mul_assoc (((2 : ℝ)⁻¹) ^ k) (2⁻¹) R, mul_comm (2 : ℝ)⁻¹ R,
            ← mul_assoc (((2 : ℝ)⁻¹) ^ k) R (2⁻¹), mul_pow, inv_pow]
          have h1 : (((2 : ℝ)⁻¹) ^ k * R) ^ (d - 1) ≠ 0 := by positivity
          have h2 : (2 : ℝ) ^ (d - 1) ≠ 0 := by positivity
          field_simp [h1, h2]; rw [← mul_pow]; norm_num
  have hdiff : ∫⁻ h in ball (0 : E) R, ENNReal.ofReal ((‖h‖ ^ (d - 1))⁻¹) =
      ∫⁻ h in ball (0 : E) R \ {(0 : E)}, ENNReal.ofReal ((‖h‖ ^ (d - 1))⁻¹) :=
    (setLIntegral_congr
      (sdiff_ae_eq_self.2 (measure_mono_null inter_subset_right (measure_singleton (0 : E))))).symm
  rw [hdiff]
  refine (lintegral_le_of_dyadic_cover hcov hshell).trans_eq ?_
  rw [ofReal_one_sub_half, ← ENNReal.ofReal_inv_of_pos (by norm_num), inv_inv,
    mul_right_comm, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  have hd_eq : finrank ℝ E = (d - 1) + 1 := (Nat.sub_add_cancel hd).symm
  rw [hd_eq, pow_succ]; ring

private theorem lintegral_iUnion_monotone {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : ℕ → Set α} (hs : ∀ n, MeasurableSet (s n)) (hmono : Monotone s)
    {f : α → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x in ⋃ n : ℕ, s n, f x ∂μ = ⨆ n : ℕ, ∫⁻ x in s n, f x ∂μ := by
  have heq : (⋃ n : ℕ, s n).indicator f = fun x ↦ ⨆ n : ℕ, (s n).indicator f x := by
    ext x
    by_cases hx : x ∈ ⋃ n : ℕ, s n
    · rw [indicator_of_mem hx]
      obtain ⟨m, hm⟩ := mem_iUnion.1 hx
      exact le_antisymm (le_iSup_of_le m (by rw [indicator_of_mem hm]))
        (iSup_le fun n ↦ indicator_le_self _ _ x)
    · rw [indicator_of_notMem hx]
      exact (le_antisymm (iSup_le fun n ↦ by
        rw [indicator_of_notMem (fun h ↦ hx (mem_iUnion.2 ⟨n, h⟩))]; exact le_rfl) bot_le).symm
  rw [← lintegral_indicator (MeasurableSet.iUnion hs), heq,
    lintegral_iSup (fun n ↦ hf.indicator (hs n))
      (fun m n hmn x ↦ indicator_le_indicator_of_subset (hmono hmn) (fun _ ↦ bot_le) x)]
  exact iSup_congr fun n ↦ lintegral_indicator (hs n) _

/-- Elementary 1D tail bound `∫_{t > r} t^{-(d + 2)} dt ≤ ((d + 1) r^{d + 1})^{-1}`. -/
theorem lintegral_Ioi_inv_pow_add_two_le (d : ℕ) {r : ℝ} (hr : 0 < r) :
    ∫⁻ t : ℝ in Ioi r, ENNReal.ofReal ((t ^ (d + 2))⁻¹) ≤
      ENNReal.ofReal (((d + 1 : ℝ) * r ^ (d + 1))⁻¹) := by
  have hcov : Ioi r ⊆ ⋃ n : ℕ, Ioc r (r + (n : ℝ) + 1) := by
    intro t ht
    obtain ⟨n, hn⟩ := exists_nat_gt (t - r)
    exact mem_iUnion.2 ⟨n, ht, by linarith⟩
  have hmono : Monotone fun n : ℕ ↦ Ioc r (r + (n : ℝ) + 1) := fun m n hmn ↦
    Ioc_subset_Ioc_right (by gcongr)
  have hstep : ∀ n : ℕ,
      ∫⁻ t in Ioc r (r + (n : ℝ) + 1), ENNReal.ofReal ((t ^ (d + 2))⁻¹) ≤
        ENNReal.ofReal (((d + 1 : ℝ) * r ^ (d + 1))⁻¹) := by
    intro n
    set b := r + (n : ℝ) + 1
    have hrb : r ≤ b := by dsimp [b]; linarith
    have hbpos : 0 < b := hr.trans_le hrb
    have hcont : ContinuousOn (fun t : ℝ ↦ (t ^ (d + 2))⁻¹) (Icc r b) := fun t ht ↦
      ((continuous_id.pow (d + 2)).continuousAt.inv₀
        (pow_ne_zero _ (hr.trans_le ht.1).ne')).continuousWithinAt
    have hint : IntegrableOn (fun t : ℝ ↦ (t ^ (d + 2))⁻¹) (Ioc r b) volume :=
      (hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    have hF : ∀ t ∈ uIcc r b, HasDerivAt (fun s : ℝ ↦ -(((d + 1 : ℝ) * s ^ (d + 1))⁻¹))
        ((t ^ (d + 2))⁻¹) t := by
      intro t ht
      rw [uIcc_of_le hrb] at ht
      have htpos : 0 < t := hr.trans_le ht.1
      have hd1 : (d + 1 : ℝ) ≠ 0 := by positivity
      have h1 : HasDerivAt (fun s : ℝ ↦ (d + 1 : ℝ) * s ^ (d + 1))
          ((d + 1 : ℝ) * ((d + 1 : ℝ) * t ^ d)) t := by
        simpa [Nat.cast_add, Nat.cast_one] using (hasDerivAt_pow (d + 1) t).const_mul (d + 1 : ℝ)
      have h3 := (h1.inv (mul_ne_zero hd1 (pow_ne_zero _ htpos.ne'))).neg
      convert h3 using 1
      field_simp [hd1, htpos.ne']
      ring
    have hftc : ∫ t in r..b, (t ^ (d + 2))⁻¹ =
        -(((d + 1 : ℝ) * b ^ (d + 1))⁻¹) - (-(((d + 1 : ℝ) * r ^ (d + 1))⁻¹)) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hF
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hrb |>.2 hint)
    have hnn : ∀ᵐ t ∂volume.restrict (Ioc r b), 0 ≤ (t ^ (d + 2))⁻¹ :=
      (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦
        inv_nonneg.2 (pow_nonneg (hr.trans ht.1).le _)
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
      ← intervalIntegral.integral_of_le hrb, hftc]
    have hbn : 0 ≤ ((d + 1 : ℝ) * b ^ (d + 1))⁻¹ := by positivity
    exact ENNReal.ofReal_le_ofReal (by linarith)
  calc
    ∫⁻ t in Ioi r, ENNReal.ofReal ((t ^ (d + 2))⁻¹)
      ≤ ∫⁻ t in ⋃ n : ℕ, Ioc r (r + (n : ℝ) + 1), ENNReal.ofReal ((t ^ (d + 2))⁻¹) :=
        lintegral_mono_set hcov
    _ = ⨆ n : ℕ, ∫⁻ t in Ioc r (r + (n : ℝ) + 1), ENNReal.ofReal ((t ^ (d + 2))⁻¹) :=
        lintegral_iUnion_monotone (fun _ ↦ measurableSet_Ioc) hmono
          ((continuous_id.pow (d + 2)).measurable.inv.ennreal_ofReal)
    _ ≤ ENNReal.ofReal (((d + 1 : ℝ) * r ^ (d + 1))⁻¹) := iSup_le hstep

end RadialBounds

/-! ### Flat `H^{1/2}` energy and half-space forward trace bound -/

section ForwardTrace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- Flat Gagliardo--Slobodeckij `H^{1/2}(E)` squared seminorm in `[0, ∞]`. -/
def flatSlobodeckijEnergy (f : E → ℝ) : ℝ≥0∞ :=
  ∫⁻ x : E, ∫⁻ y : E,
    ENNReal.ofReal ((f x - f y) ^ 2 / ‖x - y‖ ^ ((finrank ℝ E : ℝ) + 1))

omit [Nontrivial E] in
/-- Explicit definition of `TauCeti.flatSlobodeckijEnergy`. -/
theorem flatSlobodeckijEnergy_def (f : E → ℝ) :
    flatSlobodeckijEnergy f =
      ∫⁻ x : E, ∫⁻ y : E,
        ENNReal.ofReal ((f x - f y) ^ 2 / ‖x - y‖ ^ ((finrank ℝ E : ℝ) + 1)) := by
  rfl

omit [Nontrivial E] in
/-- Almost-everywhere congruence of `TauCeti.flatSlobodeckijEnergy`. -/
theorem flatSlobodeckijEnergy_congr_ae {f₁ f₂ : E → ℝ} (h : f₁ =ᵐ[volume] f₂) :
    flatSlobodeckijEnergy f₁ = flatSlobodeckijEnergy f₂ := by
  rw [flatSlobodeckijEnergy_def, flatSlobodeckijEnergy_def]
  refine lintegral_congr_ae ?_
  filter_upwards [h] with x hx
  refine lintegral_congr_ae ?_
  filter_upwards [h] with y hy
  rw [hx, hy]

omit [Nontrivial E] in
/-- The zero function has zero flat Slobodeckij energy. -/
@[simp] theorem flatSlobodeckijEnergy_zero : flatSlobodeckijEnergy (0 : E → ℝ) = 0 := by
  simp [flatSlobodeckijEnergy_def]

omit [Nontrivial E] in
/-- Quadratic homogeneity of `TauCeti.flatSlobodeckijEnergy`. -/
theorem flatSlobodeckijEnergy_smul (c : ℝ) (f : E → ℝ) :
    flatSlobodeckijEnergy (c • f) = ENNReal.ofReal (c ^ 2) * flatSlobodeckijEnergy f := by
  rw [flatSlobodeckijEnergy_def, flatSlobodeckijEnergy_def,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun x ↦ ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun y ↦ ?_
  rw [← ENNReal.ofReal_mul (sq_nonneg c)]
  congr 1
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

omit [Nontrivial E] in
/-- Subadditivity of `TauCeti.flatSlobodeckijEnergy` up to factor `2` for measurable functions. -/
theorem flatSlobodeckijEnergy_add_le {f₁ f₂ : E → ℝ} (hf₁ : AEMeasurable f₁ volume) :
    flatSlobodeckijEnergy (f₁ + f₂) ≤
      2 * flatSlobodeckijEnergy f₁ + 2 * flatSlobodeckijEnergy f₂ := by
  have h2 : (2 : ℝ≥0∞) ≠ ⊤ := by simp
  have hmeas_outer : ∀ {g : E → ℝ}, AEMeasurable g volume →
      AEMeasurable (fun x : E ↦ 2 * ∫⁻ y : E,
        ENNReal.ofReal ((g x - g y) ^ 2 / ‖x - y‖ ^ ((finrank ℝ E : ℝ) + 1))) volume := by
    intro g hg
    refine AEMeasurable.const_mul ?_ 2
    refine AEMeasurable.lintegral_prod_right' (μ := (volume : Measure E))
      (ν := (volume : Measure E))
      (f := fun p : E × E ↦ ENNReal.ofReal ((g p.1 - g p.2) ^ 2 /
        ‖p.1 - p.2‖ ^ ((finrank ℝ E : ℝ) + 1))) ?_
    exact (((hg.comp_fst.sub hg.comp_snd).pow_const 2).div
      ((continuous_norm.comp
        (continuous_fst.sub continuous_snd)).measurable.aemeasurable.pow_const
        _)).ennreal_ofReal
  rw [flatSlobodeckijEnergy_def, flatSlobodeckijEnergy_def, flatSlobodeckijEnergy_def,
    ← lintegral_const_mul' _ _ h2, ← lintegral_const_mul' _ _ h2,
    ← lintegral_add_left' (hmeas_outer hf₁)]
  refine lintegral_mono fun x ↦ ?_
  have hmeas_inner : AEMeasurable (fun y : E ↦
      2 * ENNReal.ofReal ((f₁ x - f₁ y) ^ 2 / ‖x - y‖ ^ ((finrank ℝ E : ℝ) + 1))) volume :=
    ((((aemeasurable_const.sub hf₁).pow_const 2).div
      ((continuous_norm.comp
        (continuous_const.sub continuous_id)).measurable.aemeasurable.pow_const
        _)).ennreal_ofReal).const_mul 2
  rw [← lintegral_const_mul' _ _ h2, ← lintegral_const_mul' _ _ h2,
    ← lintegral_add_left' hmeas_inner]
  refine lintegral_mono fun y ↦ ?_
  have hden : 0 ≤ ‖x - y‖ ^ ((finrank ℝ E : ℝ) + 1) := Real.rpow_nonneg (norm_nonneg _) _
  have hsq : (f₁ x + f₂ x - (f₁ y + f₂ y)) ^ 2 ≤ 2 * (f₁ x - f₁ y) ^ 2 + 2 * (f₂ x - f₂ y) ^ 2 := by
    nlinarith [sq_nonneg ((f₁ x - f₁ y) - (f₂ x - f₂ y))]
  calc
    ENNReal.ofReal (((f₁ + f₂) x - (f₁ + f₂) y) ^ 2 / ‖x - y‖ ^ ((finrank ℝ E : ℝ) + 1))
      ≤ ENNReal.ofReal (2 * ((f₁ x - f₁ y) ^ 2 / ‖x - y‖ ^ ((finrank ℝ E : ℝ) + 1)) +
          2 * ((f₂ x - f₂ y) ^ 2 / ‖x - y‖ ^ ((finrank ℝ E : ℝ) + 1))) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : (2 * (f₁ x - f₁ y) ^ 2 + 2 * (f₂ x - f₂ y) ^ 2) /
            ‖x - y‖ ^ ((finrank ℝ E : ℝ) + 1) =
            2 * ((f₁ x - f₁ y) ^ 2 / ‖x - y‖ ^ ((finrank ℝ E : ℝ) + 1)) +
            2 * ((f₂ x - f₂ y) ^ 2 / ‖x - y‖ ^ ((finrank ℝ E : ℝ) + 1)) := by ring
        rw [← h1]
        exact div_le_div_of_nonneg_right hsq hden
    _ = 2 * ENNReal.ofReal ((f₁ x - f₁ y) ^ 2 / ‖x - y‖ ^ ((finrank ℝ E : ℝ) + 1)) +
        2 * ENNReal.ofReal ((f₂ x - f₂ y) ^ 2 / ‖x - y‖ ^ ((finrank ℝ E : ℝ) + 1)) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_ofNat]

/-- Exact integral `∫_{0}^{t} s^{-1/2} ds = 2 √t` for `t > 0`. -/
private theorem integrableOn_inv_sqrt_Ioo {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun s : ℝ ↦ (Real.sqrt s)⁻¹) (Ioo 0 t) volume ∧
      ∫ s in Ioo 0 t, (Real.sqrt s)⁻¹ = 2 * Real.sqrt t := by
  let a : ℕ → ℝ := fun n ↦ t / ((n : ℝ) + 2)
  have ha_pos : ∀ n, 0 < a n := fun n ↦ div_pos ht (by positivity)
  have ha_lt : ∀ n, a n < t := fun n ↦ div_lt_self ht (by linarith)
  have hmono : Monotone fun n : ℕ ↦ Ioo (a n) t := fun m n hmn ↦
    Ioo_subset_Ioo_left (div_le_div_of_nonneg_left ht.le (by positivity) (by gcongr))
  have hcov : Ioo 0 t = ⋃ n : ℕ, Ioo (a n) t := by
    ext s
    simp only [mem_Ioo, mem_iUnion]
    constructor
    · rintro ⟨hs0, hst⟩
      obtain ⟨n, hn⟩ := exists_nat_gt (t / s)
      refine ⟨n, ?_, hst⟩
      dsimp only [a]
      rw [div_lt_iff₀ (by positivity)]
      have h1 : t < s * (n : ℝ) := by linarith [(div_lt_iff₀ hs0).1 hn]
      linarith
    · rintro ⟨n, h1, h2⟩
      exact ⟨(ha_pos n).trans h1, h2⟩
  have hstep : ∀ n : ℕ,
      ∫⁻ s in Ioo (a n) t, ENNReal.ofReal ((Real.sqrt s)⁻¹) =
        ENNReal.ofReal (2 * Real.sqrt t - 2 * Real.sqrt (a n)) := by
    intro n
    have hcont : ContinuousOn (fun s : ℝ ↦ (Real.sqrt s)⁻¹) (Icc (a n) t) := fun s hs ↦
      ((Real.continuous_sqrt.continuousAt.inv₀
        (Real.sqrt_pos.2 ((ha_pos n).trans_le hs.1)).ne')).continuousWithinAt
    have hint : IntegrableOn (fun s : ℝ ↦ (Real.sqrt s)⁻¹) (Ioo (a n) t) volume :=
      (hcont.integrableOn_Icc).mono_set Ioo_subset_Icc_self
    have hF : ∀ s ∈ uIcc (a n) t, HasDerivAt (fun u : ℝ ↦ 2 * Real.sqrt u)
        ((Real.sqrt s)⁻¹) s := by
      intro s hs
      rw [uIcc_of_le (ha_lt n).le] at hs
      have hspos : 0 < s := (ha_pos n).trans_le hs.1
      have h1 := (Real.hasDerivAt_sqrt hspos.ne').const_mul 2
      convert h1 using 1
      have hsq : Real.sqrt s ≠ 0 := (Real.sqrt_pos.2 hspos).ne'
      field_simp [hsq]
    have hftc : ∫ s in (a n)..t, (Real.sqrt s)⁻¹ = 2 * Real.sqrt t - 2 * Real.sqrt (a n) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hF
        (intervalIntegrable_iff_integrableOn_Ioo_of_le (ha_lt n).le |>.2 hint)
    rw [← ofReal_integral_eq_lintegral_ofReal hint
        (Filter.Eventually.of_forall fun _ ↦ inv_nonneg.2 (Real.sqrt_nonneg _)),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (ha_lt n).le, hftc]
  have hlint : ∫⁻ s in Ioo 0 t, ENNReal.ofReal ((Real.sqrt s)⁻¹) =
      ENNReal.ofReal (2 * Real.sqrt t) := by
    have hm_inv : Measurable (fun s : ℝ ↦ ENNReal.ofReal ((Real.sqrt s)⁻¹)) :=
      Real.continuous_sqrt.measurable.inv.ennreal_ofReal
    rw [hcov, lintegral_iUnion_monotone (fun _ ↦ measurableSet_Ioo) hmono hm_inv]
    simp_rw [hstep]
    refine le_antisymm (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal (by
        linarith [Real.sqrt_nonneg (a n)])) ?_
    have htend : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (2 * Real.sqrt t - 2 * Real.sqrt (a n)))
        atTop (𝓝 (ENNReal.ofReal (2 * Real.sqrt t))) := by
      have ha0 : Tendsto a atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa [a, div_eq_mul_inv] using h1.const_mul t
      have h2 : Tendsto (fun n : ℕ ↦ 2 * Real.sqrt t - 2 * Real.sqrt (a n)) atTop
          (𝓝 (2 * Real.sqrt t - 2 * Real.sqrt 0)) :=
        tendsto_const_nhds.sub ((Real.continuous_sqrt.tendsto 0 |>.comp ha0).const_mul 2)
      rw [Real.sqrt_zero, mul_zero, sub_zero] at h2
      exact ENNReal.tendsto_ofReal h2
    exact le_of_tendsto' htend fun n ↦ le_iSup
      (fun k : ℕ ↦ ENNReal.ofReal (2 * Real.sqrt t - 2 * Real.sqrt (a k))) n
  have hint : IntegrableOn (fun s : ℝ ↦ (Real.sqrt s)⁻¹) (Ioo 0 t) volume := by
    refine ⟨(Real.continuous_sqrt.measurable.inv).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal
      (Filter.Eventually.of_forall fun _ ↦ inv_nonneg.2 (Real.sqrt_nonneg _)), hlint]
    exact ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  have hof : ENNReal.ofReal (∫ s in Ioo 0 t, (Real.sqrt s)⁻¹) =
      ENNReal.ofReal (2 * Real.sqrt t) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun _ ↦ inv_nonneg.2 (Real.sqrt_nonneg _)), hlint]
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ inv_nonneg.2 (Real.sqrt_nonneg _))
    (by positivity)).1 hof

/-- Weighted 1D Cauchy--Schwarz on `(0, t)`:
`(∫_0^t g(s) ds)^2 ≤ 2 √t ∫_0^t √s g(s)^2 ds` for continuous `g ≥ 0`. -/
private theorem sq_integral_Ioo_le_sqrt_mul {t : ℝ} (ht : 0 < t) {g : ℝ → ℝ}
    (hg : Continuous g) :
    (∫ s in Ioo 0 t, g s) ^ 2 ≤ (2 * Real.sqrt t) * ∫ s in Ioo 0 t, Real.sqrt s * (g s) ^ 2 := by
  obtain ⟨hinv_int, hinv_eq⟩ := integrableOn_inv_sqrt_Ioo ht
  have hg_int : IntegrableOn g (Ioo 0 t) volume :=
    (hg.continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hsg2_int : IntegrableOn (fun s ↦ Real.sqrt s * (g s) ^ 2) (Ioo 0 t) volume :=
    ((Real.continuous_sqrt.mul (hg.pow 2)).continuousOn.integrableOn_Icc).mono_set
      Ioo_subset_Icc_self
  set I := ∫ s in Ioo 0 t, g s
  set W := 2 * Real.sqrt t
  have hW : 0 < W := by positivity
  set a := I / W
  have h1_int : IntegrableOn (fun s ↦ a ^ 2 * (Real.sqrt s)⁻¹) (Ioo 0 t) volume :=
    hinv_int.const_mul (a ^ 2)
  have h2_int : IntegrableOn (fun s ↦ 2 * a * g s) (Ioo 0 t) volume := hg_int.const_mul (2 * a)
  have hsub_int : IntegrableOn (fun s ↦ a ^ 2 * (Real.sqrt s)⁻¹ - 2 * a * g s) (Ioo 0 t) volume :=
    h1_int.sub h2_int
  have hnn : 0 ≤ ∫ s in Ioo 0 t,
      ((a ^ 2 * (Real.sqrt s)⁻¹ - 2 * a * g s) + Real.sqrt s * (g s) ^ 2) := by
    refine setIntegral_nonneg measurableSet_Ioo fun s hs ↦ ?_
    have hs_pos : 0 < Real.sqrt s := Real.sqrt_pos.2 hs.1
    have hid : a ^ 2 * (Real.sqrt s)⁻¹ - 2 * a * g s + Real.sqrt s * (g s) ^ 2 =
        Real.sqrt s * (a / Real.sqrt s - g s) ^ 2 := by
      field_simp [hs_pos.ne']; ring
    rw [hid]
    exact mul_nonneg hs_pos.le (sq_nonneg _)
  rw [integral_add hsub_int hsg2_int, integral_sub h1_int h2_int,
    integral_const_mul, integral_const_mul, hinv_eq] at hnn
  have halg : a ^ 2 * W - 2 * a * I = -(I ^ 2 / W) := by
    dsimp only [a]; field_simp [hW.ne']; ring
  have hdiv : I ^ 2 / W ≤ ∫ s in Ioo 0 t, Real.sqrt s * (g s) ^ 2 := by linarith
  rwa [div_le_iff₀ hW, mul_comm] at hdiv

section TraceConst
variable (E)
/-- Explicit positive constant in the flat half-space `H^1 → H^{1/2}` trace bound. -/
def halfSpaceTraceConst : ℝ :=
  (3 + 24 * (1 - (Real.sqrt 2)⁻¹)⁻¹) * (2 : ℝ) ^ finrank ℝ E *
    volume.real (ball (0 : E) 1)
end TraceConst

omit [Nontrivial E] in
/-- Positivity of `TauCeti.halfSpaceTraceConst`. -/
theorem halfSpaceTraceConst_pos : 0 < halfSpaceTraceConst E := by
  have hsub := one_sub_inv_sqrt_two_pos
  have hvol : 0 < volume.real (ball (0 : E) 1) := by
    rw [Measure.real]
    exact ENNReal.toReal_pos (isOpen_ball.measure_pos volume ⟨0, mem_ball_self zero_lt_one⟩).ne'
      measure_ball_lt_top.ne
  rw [halfSpaceTraceConst]
  positivity

omit [Nontrivial E] in
/-- Horizontal segment `L^2` difference bound on a slice `{t} × E` for a `C^1` function. -/
private theorem lintegral_horiz_diff_sq_le
    {u : WithLp 2 (ℝ × E) → ℝ} (hu : ContDiff ℝ 1 u) (h : E) (t : ℝ) :
    ∫⁻ x : E, ENNReal.ofReal ((u (WithLp.toLp 2 (t, x + h)) - u (WithLp.toLp 2 (t, x))) ^ 2) ≤
      ENNReal.ofReal (‖h‖ ^ 2) *
        ∫⁻ z : E, ENNReal.ofReal (‖fderiv ℝ u (WithLp.toLp 2 (t, z))‖ ^ 2) := by
  let G : E → ℝ := fun y ↦ ‖fderiv ℝ u (WithLp.toLp 2 (t, y))‖
  have hG_cont : Continuous G :=
    (hu.continuous_fderiv one_ne_zero).norm.comp (by fun_prop)
  have hpt : ∀ x : E,
      ENNReal.ofReal ((u (WithLp.toLp 2 (t, x + h)) - u (WithLp.toLp 2 (t, x))) ^ 2) ≤
        ENNReal.ofReal (‖h‖ ^ 2) * ∫⁻ s : ℝ in Ioo 0 1, ENNReal.ofReal ((G (x + s • h)) ^ 2) := by
    intro x
    let γ : ℝ → WithLp 2 (ℝ × E) := fun s ↦ WithLp.toLp 2 (t, x + s • h)
    have hγ_deriv : ∀ s : ℝ, HasDerivAt γ (WithLp.toLp 2 (0, h)) s := fun s ↦ by
      have h2 : HasDerivAt (fun r : ℝ ↦ x + r • h) h s := by
        simpa using ((hasDerivAt_id s).smul_const h).const_add x
      exact ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.hasFDerivAt).comp_hasDerivAt s
        ((hasDerivAt_const s t).prodMk h2)
    have hcomp_deriv : ∀ s ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s ↦ u (γ s)) (fderiv ℝ u (γ s) (WithLp.toLp 2 (0, h))) s := fun s _ ↦
      ((hu.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt s (hγ_deriv s)
    have hcont_d : Continuous (fun s : ℝ ↦ fderiv ℝ u (γ s) (WithLp.toLp 2 (0, h))) :=
      ((hu.continuous_fderiv one_ne_zero).comp (by fun_prop : Continuous γ)).clm_apply
        continuous_const
    have hftc : ∫ s in (0 : ℝ)..1, fderiv ℝ u (γ s) (WithLp.toLp 2 (0, h)) =
        u (WithLp.toLp 2 (t, x + h)) - u (WithLp.toLp 2 (t, x)) := by
      simpa [γ] using intervalIntegral.integral_eq_sub_of_hasDerivAt hcomp_deriv
        (hcont_d.intervalIntegrable 0 1)
    have hIntG : IntegrableOn (fun s : ℝ ↦ ‖h‖ * G (x + s • h)) (Ioo 0 1) volume :=
      ((continuous_const.mul (hG_cont.comp (by fun_prop))).continuousOn.integrableOn_Icc).mono_set
        Ioo_subset_Icc_self
    have hle_abs : |u (WithLp.toLp 2 (t, x + h)) - u (WithLp.toLp 2 (t, x))| ≤
        ∫ s in Ioo (0 : ℝ) 1, ‖h‖ * G (x + s • h) := by
      rw [← hftc, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      refine abs_integral_le_integral_abs.trans (setIntegral_mono_on
        (hcont_d.abs.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self) hIntG
        measurableSet_Ioo fun s _ ↦ ?_)
      have hnorm := (fderiv ℝ u (γ s)).le_opNorm (WithLp.toLp 2 (0, h))
      rw [Real.norm_eq_abs, WithLp.norm_toLp_snd] at hnorm
      simpa only [G, γ, mul_comm] using hnorm
    have hcs := sq_integral_le_measure_mul_lintegral_sq (μ := volume) (s := Ioo (0 : ℝ) 1)
      (by rw [Real.volume_Ioo]; simp) hIntG
    rw [show volume (Ioo (0 : ℝ) 1) = 1 by simp [Real.volume_Ioo], one_mul] at hcs
    calc
      ENNReal.ofReal ((u (WithLp.toLp 2 (t, x + h)) - u (WithLp.toLp 2 (t, x))) ^ 2)
        ≤ ENNReal.ofReal ((∫ s in Ioo (0 : ℝ) 1, ‖h‖ * G (x + s • h)) ^ 2) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← sq_abs (u (WithLp.toLp 2 (t, x + h)) - u (WithLp.toLp 2 (t, x)))]
          exact pow_le_pow_left₀ (abs_nonneg _) hle_abs 2
      _ ≤ ∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal ((‖h‖ * G (x + s • h)) ^ 2) := hcs
      _ = ENNReal.ofReal (‖h‖ ^ 2) *
            ∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal ((G (x + s • h)) ^ 2) := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun s ↦ ?_
          rw [← ENNReal.ofReal_mul (sq_nonneg ‖h‖), mul_pow]
  calc
    ∫⁻ x : E, ENNReal.ofReal ((u (WithLp.toLp 2 (t, x + h)) - u (WithLp.toLp 2 (t, x))) ^ 2)
      ≤ ∫⁻ x : E, ENNReal.ofReal (‖h‖ ^ 2) *
          ∫⁻ s : ℝ in Ioo 0 1, ENNReal.ofReal ((G (x + s • h)) ^ 2) := lintegral_mono hpt
    _ = ENNReal.ofReal (‖h‖ ^ 2) *
          ∫⁻ x : E, ∫⁻ s : ℝ in Ioo 0 1, ENNReal.ofReal ((G (x + s • h)) ^ 2) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (‖h‖ ^ 2) *
          ∫⁻ s : ℝ in Ioo 0 1, ∫⁻ x : E, ENNReal.ofReal ((G (x + s • h)) ^ 2) := by
        congr 1
        refine lintegral_lintegral_swap ?_
        have hm : Measurable (fun p : E × ℝ ↦ ENNReal.ofReal ((G (p.1 + p.2 • h)) ^ 2)) :=
          ((hG_cont.comp (continuous_fst.add
            (continuous_snd.smul continuous_const))).measurable.pow_const 2).ennreal_ofReal
        exact hm.aemeasurable
    _ = ENNReal.ofReal (‖h‖ ^ 2) * ∫⁻ z : E, ENNReal.ofReal ((G z) ^ 2) := by
        congr 1
        simp_rw [lintegral_add_right_eq_self (fun z : E ↦ ENNReal.ofReal ((G z) ^ 2))]
        rw [setLIntegral_const, Real.volume_Ioo]
        simp

omit [Nontrivial E] in
/-- Vertical weighted `L^2` difference bound from `{0} × E` to `{t} × E` for a `C^1` function. -/
private theorem lintegral_vert_diff_sq_le
    {u : WithLp 2 (ℝ × E) → ℝ} (hu : ContDiff ℝ 1 u) {t R : ℝ} (ht : 0 < t) (htR : t ≤ R) :
    ∫⁻ y : E, ENNReal.ofReal ((u (WithLp.toLp 2 (t, y)) - u (WithLp.toLp 2 (0, y))) ^ 2) ≤
      ENNReal.ofReal (2 * Real.sqrt R) *
        ∫⁻ s : ℝ in Ioo 0 R, ENNReal.ofReal (Real.sqrt s) *
          ∫⁻ z : E, ENNReal.ofReal (‖fderiv ℝ u (WithLp.toLp 2 (s, z))‖ ^ 2) := by
  let G : ℝ → E → ℝ := fun s y ↦ ‖fderiv ℝ u (WithLp.toLp 2 (s, y))‖
  have hG_cont : Continuous (fun p : ℝ × E ↦ G p.1 p.2) :=
    (hu.continuous_fderiv one_ne_zero).norm.comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.continuous
  have hpt : ∀ y : E,
      ENNReal.ofReal ((u (WithLp.toLp 2 (t, y)) - u (WithLp.toLp 2 (0, y))) ^ 2) ≤
        ENNReal.ofReal (2 * Real.sqrt R) *
          ∫⁻ s : ℝ in Ioo 0 R, ENNReal.ofReal (Real.sqrt s) * ENNReal.ofReal ((G s y) ^ 2) := by
    intro y
    let γ : ℝ → WithLp 2 (ℝ × E) := fun s ↦ WithLp.toLp 2 (s, y)
    have hγ_deriv : ∀ s : ℝ, HasDerivAt γ (WithLp.toLp 2 (1, (0 : E))) s := fun s ↦
      ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.hasFDerivAt).comp_hasDerivAt s
        ((hasDerivAt_id s).prodMk (hasDerivAt_const s y))
    have hcomp_deriv : ∀ s ∈ uIcc (0 : ℝ) t,
        HasDerivAt (fun s ↦ u (γ s)) (fderiv ℝ u (γ s) (WithLp.toLp 2 (1, (0 : E)))) s :=
      fun s _ ↦ ((hu.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt s (hγ_deriv s)
    have hcont_d : Continuous (fun s : ℝ ↦ fderiv ℝ u (γ s) (WithLp.toLp 2 (1, (0 : E)))) :=
      ((hu.continuous_fderiv one_ne_zero).comp (by fun_prop : Continuous γ)).clm_apply
        continuous_const
    have hftc : ∫ s in (0 : ℝ)..t, fderiv ℝ u (γ s) (WithLp.toLp 2 (1, (0 : E))) =
        u (WithLp.toLp 2 (t, y)) - u (WithLp.toLp 2 (0, y)) := by
      simpa [γ] using intervalIntegral.integral_eq_sub_of_hasDerivAt hcomp_deriv
        (hcont_d.intervalIntegrable 0 t)
    have hGy_cont : Continuous (fun s : ℝ ↦ G s y) :=
      hG_cont.comp (continuous_id.prodMk continuous_const)
    have hle_abs : |u (WithLp.toLp 2 (t, y)) - u (WithLp.toLp 2 (0, y))| ≤
        ∫ s in Ioo (0 : ℝ) t, G s y := by
      rw [← hftc, intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo]
      refine abs_integral_le_integral_abs.trans (setIntegral_mono_on
        (hcont_d.abs.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        (hGy_cont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        measurableSet_Ioo fun s _ ↦ ?_)
      have hnorm := (fderiv ℝ u (γ s)).le_opNorm (WithLp.toLp 2 (1, (0 : E)))
      rw [Real.norm_eq_abs, WithLp.norm_toLp_fst, norm_one, mul_one] at hnorm
      exact hnorm
    have hwcs := sq_integral_Ioo_le_sqrt_mul ht hGy_cont
    have hsg2_int : IntegrableOn (fun s ↦ Real.sqrt s * (G s y) ^ 2) (Ioo 0 t) volume :=
      ((Real.continuous_sqrt.mul (hGy_cont.pow 2)).continuousOn.integrableOn_Icc).mono_set
        Ioo_subset_Icc_self
    calc
      ENNReal.ofReal ((u (WithLp.toLp 2 (t, y)) - u (WithLp.toLp 2 (0, y))) ^ 2)
        ≤ ENNReal.ofReal ((∫ s in Ioo (0 : ℝ) t, G s y) ^ 2) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← sq_abs (u (WithLp.toLp 2 (t, y)) - u (WithLp.toLp 2 (0, y)))]
          exact pow_le_pow_left₀ (abs_nonneg _) hle_abs 2
      _ ≤ ENNReal.ofReal ((2 * Real.sqrt t) * ∫ s in Ioo 0 t, Real.sqrt s * (G s y) ^ 2) :=
          ENNReal.ofReal_le_ofReal hwcs
      _ = ENNReal.ofReal (2 * Real.sqrt t) *
            ∫⁻ s in Ioo 0 t, ENNReal.ofReal (Real.sqrt s * (G s y) ^ 2) := by
          rw [ENNReal.ofReal_mul (by positivity),
            ofReal_integral_eq_lintegral_ofReal hsg2_int
              (Filter.Eventually.of_forall fun _ ↦ mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))]
      _ ≤ ENNReal.ofReal (2 * Real.sqrt R) *
            ∫⁻ s in Ioo 0 R, ENNReal.ofReal (Real.sqrt s * (G s y) ^ 2) := by
          gcongr
      _ = ENNReal.ofReal (2 * Real.sqrt R) *
            ∫⁻ s in Ioo 0 R, ENNReal.ofReal (Real.sqrt s) * ENNReal.ofReal ((G s y) ^ 2) := by
          congr 1
          exact lintegral_congr fun s ↦ ENNReal.ofReal_mul (Real.sqrt_nonneg s)
  calc
    ∫⁻ y : E, ENNReal.ofReal ((u (WithLp.toLp 2 (t, y)) - u (WithLp.toLp 2 (0, y))) ^ 2)
      ≤ ∫⁻ y : E, ENNReal.ofReal (2 * Real.sqrt R) *
          ∫⁻ s : ℝ in Ioo 0 R, ENNReal.ofReal (Real.sqrt s) * ENNReal.ofReal ((G s y) ^ 2) :=
        lintegral_mono hpt
    _ = ENNReal.ofReal (2 * Real.sqrt R) *
          ∫⁻ y : E, ∫⁻ s : ℝ in Ioo 0 R,
            ENNReal.ofReal (Real.sqrt s) * ENNReal.ofReal ((G s y) ^ 2) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (2 * Real.sqrt R) *
          ∫⁻ s : ℝ in Ioo 0 R, ∫⁻ y : E,
            ENNReal.ofReal (Real.sqrt s) * ENNReal.ofReal ((G s y) ^ 2) := by
        congr 1
        refine lintegral_lintegral_swap ?_
        exact ((Real.continuous_sqrt.comp continuous_snd).measurable.ennreal_ofReal.mul
          ((hG_cont.comp (continuous_snd.prodMk continuous_fst)).measurable.pow_const
            2).ennreal_ofReal).aemeasurable
    _ = ENNReal.ofReal (2 * Real.sqrt R) *
          ∫⁻ s : ℝ in Ioo 0 R, ENNReal.ofReal (Real.sqrt s) *
            ∫⁻ z : E, ENNReal.ofReal ((G s z) ^ 2) := by
        congr 1
        exact lintegral_congr fun s ↦ lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- Half-space `H^{1/2}` trace estimate on whole-space test functions. -/
private theorem flatSlobodeckijEnergy_testFunction_le
    (φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ)) :
    flatSlobodeckijEnergy (fun y : E ↦ φ (WithLp.toLp 2 (0, y))) ≤
      ENNReal.ofReal (halfSpaceTraceConst E) *
        ∫⁻ x : WithLp 2 (ℝ × E) in normalHalfSpace (E := E) 0,
          ENNReal.ofReal (‖fderiv ℝ (φ : WithLp 2 (ℝ × E) → ℝ) x‖ ^ 2) := by
  let d := finrank ℝ E
  let f : E → ℝ := fun y ↦ φ (WithLp.toLp 2 (0, y))
  have hφ1 : ContDiff ℝ 1 (φ : WithLp 2 (ℝ × E) → ℝ) := φ.contDiff.of_le (by simp)
  have hG_cont : Continuous (fun p : ℝ × E ↦
      ‖fderiv ℝ (φ : WithLp 2 (ℝ × E) → ℝ) (WithLp.toLp 2 p)‖) :=
    (hφ1.continuous_fderiv one_ne_zero).norm.comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.continuous
  let Egrad : ℝ → ℝ≥0∞ := fun t ↦
    ∫⁻ z : E, ENNReal.ofReal (‖fderiv ℝ (φ : WithLp 2 (ℝ × E) → ℝ) (WithLp.toLp 2 (t, z))‖ ^ 2)
  have hEgrad_meas : Measurable Egrad :=
    Measurable.lintegral_prod_right' (ν := (volume : Measure E))
      (f := fun p : ℝ × E ↦ ENNReal.ofReal (‖fderiv ℝ (φ : WithLp 2 (ℝ × E) → ℝ)
        (WithLp.toLp 2 p)‖ ^ 2)) ((hG_cont.measurable.pow_const 2).ennreal_ofReal)
  have hsub_pos := one_sub_inv_sqrt_two_pos
  -- Combine horizontal and vertical bounds for each `h ≠ 0` by averaging `t ∈ (‖h‖, 2‖h‖)`.
  have hshift : ∀ h : E, h ≠ 0 →
      ∫⁻ x : E, ENNReal.ofReal ((f (x + h) - f x) ^ 2) ≤
        ENNReal.ofReal (12 * Real.sqrt (2 * ‖h‖)) *
          (∫⁻ s : ℝ in Ioo 0 (2 * ‖h‖), ENNReal.ofReal (Real.sqrt s) * Egrad s) +
        ENNReal.ofReal (3 * ‖h‖) * ∫⁻ t : ℝ in Ioo ‖h‖ (2 * ‖h‖), Egrad t := by
    intro h hh0
    set r := ‖h‖
    have hr : 0 < r := norm_pos_iff.2 hh0
    have hfor_t : ∀ t ∈ Ioo r (2 * r),
        ∫⁻ x : E, ENNReal.ofReal ((f (x + h) - f x) ^ 2) ≤
          ENNReal.ofReal (12 * Real.sqrt (2 * r)) *
            (∫⁻ s : ℝ in Ioo 0 (2 * r), ENNReal.ofReal (Real.sqrt s) * Egrad s) +
          3 * (ENNReal.ofReal (r ^ 2) * Egrad t) := by
      intro t ht
      let A1 : E → ℝ≥0∞ := fun x ↦
        3 * ENNReal.ofReal ((φ (WithLp.toLp 2 (t, x + h)) - φ (WithLp.toLp 2 (0, x + h))) ^ 2)
      let A2 : E → ℝ≥0∞ := fun x ↦
        3 * ENNReal.ofReal ((φ (WithLp.toLp 2 (t, x + h)) - φ (WithLp.toLp 2 (t, x))) ^ 2)
      let A3 : E → ℝ≥0∞ := fun x ↦
        3 * ENNReal.ofReal ((φ (WithLp.toLp 2 (t, x)) - φ (WithLp.toLp 2 (0, x))) ^ 2)
      have hA1 : Measurable A1 := by
        have hc : Continuous (fun x : E ↦
            φ (WithLp.toLp 2 (t, x + h)) - φ (WithLp.toLp 2 (0, x + h))) :=
          (φ.continuous.comp (by fun_prop)).sub (φ.continuous.comp (by fun_prop))
        exact ((hc.measurable.pow_const 2).ennreal_ofReal).const_mul 3
      have hA2 : Measurable A2 := by
        have hc : Continuous (fun x : E ↦
            φ (WithLp.toLp 2 (t, x + h)) - φ (WithLp.toLp 2 (t, x))) :=
          (φ.continuous.comp (by fun_prop)).sub (φ.continuous.comp (by fun_prop))
        exact ((hc.measurable.pow_const 2).ennreal_ofReal).const_mul 3
      have htri : ∀ x : E, ENNReal.ofReal ((f (x + h) - f x) ^ 2) ≤ A1 x + A2 x + A3 x := by
        intro x
        have hsq : (f (x + h) - f x) ^ 2 ≤
            3 * (φ (WithLp.toLp 2 (t, x + h)) - φ (WithLp.toLp 2 (0, x + h))) ^ 2 +
            3 * (φ (WithLp.toLp 2 (t, x + h)) - φ (WithLp.toLp 2 (t, x))) ^ 2 +
            3 * (φ (WithLp.toLp 2 (t, x)) - φ (WithLp.toLp 2 (0, x))) ^ 2 := by
          dsimp only [f]
          set a := φ (WithLp.toLp 2 (0, x + h)) - φ (WithLp.toLp 2 (t, x + h))
          set b := φ (WithLp.toLp 2 (t, x + h)) - φ (WithLp.toLp 2 (t, x))
          set c := φ (WithLp.toLp 2 (t, x)) - φ (WithLp.toLp 2 (0, x))
          have hsum : φ (WithLp.toLp 2 (0, x + h)) - φ (WithLp.toLp 2 (0, x)) = a + b + c := by
            dsimp only [a, b, c]; ring
          have ha2 : (φ (WithLp.toLp 2 (t, x + h)) - φ (WithLp.toLp 2 (0, x + h))) ^ 2 = a ^ 2 := by
            dsimp only [a]; ring
          rw [hsum, ha2]
          nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
        calc
          ENNReal.ofReal ((f (x + h) - f x) ^ 2)
            ≤ ENNReal.ofReal
                (3 * (φ (WithLp.toLp 2 (t, x + h)) - φ (WithLp.toLp 2 (0, x + h))) ^ 2 +
                 3 * (φ (WithLp.toLp 2 (t, x + h)) - φ (WithLp.toLp 2 (t, x))) ^ 2 +
                 3 * (φ (WithLp.toLp 2 (t, x)) - φ (WithLp.toLp 2 (0, x))) ^ 2) :=
              ENNReal.ofReal_le_ofReal hsq
          _ = A1 x + A2 x + A3 x := by
              simp only [A1, A2, A3]
              rw [ENNReal.ofReal_add (by positivity) (by positivity),
                ENNReal.ofReal_add (by positivity) (by positivity),
                ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num),
                ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
      have hv_eq : ∫⁻ x : E, A1 x = ∫⁻ x : E, A3 x :=
        lintegral_add_right_eq_self A3 h
      have hv_bd := lintegral_vert_diff_sq_le hφ1 (hr.trans ht.1) ht.2.le
      have hh_bd := lintegral_horiz_diff_sq_le hφ1 h t
      have h3 : (3 : ℝ≥0∞) ≠ ⊤ := by simp
      have hA12 : Measurable (fun x : E ↦ A1 x + A2 x) := hA1.add hA2
      calc
        ∫⁻ x : E, ENNReal.ofReal ((f (x + h) - f x) ^ 2)
          ≤ ∫⁻ x : E, (A1 x + A2 x) + A3 x := lintegral_mono htri
        _ = (∫⁻ x : E, A1 x) + (∫⁻ x : E, A2 x) + (∫⁻ x : E, A3 x) := by
            rw [lintegral_add_left hA12, lintegral_add_left hA1]
        _ = 6 * (∫⁻ x : E, ENNReal.ofReal
              ((φ (WithLp.toLp 2 (t, x)) - φ (WithLp.toLp 2 (0, x))) ^ 2)) +
            3 * (∫⁻ x : E, ENNReal.ofReal
              ((φ (WithLp.toLp 2 (t, x + h)) - φ (WithLp.toLp 2 (t, x))) ^ 2)) := by
            rw [hv_eq, add_right_comm]
            simp only [A2, A3, lintegral_const_mul' _ _ h3]
            have h33 : (3 : ℝ≥0∞) + 3 = 6 := by norm_num
            rw [← add_mul, h33]
        _ ≤ 6 * (ENNReal.ofReal (2 * Real.sqrt (2 * r)) *
              ∫⁻ s : ℝ in Ioo 0 (2 * r), ENNReal.ofReal (Real.sqrt s) * Egrad s) +
            3 * (ENNReal.ofReal (r ^ 2) * Egrad t) := by
            gcongr
        _ = ENNReal.ofReal (12 * Real.sqrt (2 * r)) *
              (∫⁻ s : ℝ in Ioo 0 (2 * r), ENNReal.ofReal (Real.sqrt s) * Egrad s) +
            3 * (ENNReal.ofReal (r ^ 2) * Egrad t) := by
            congr 1
            rw [← mul_assoc, show (6 : ℝ≥0∞) = ENNReal.ofReal 6 by norm_num,
              ← ENNReal.ofReal_mul (by norm_num)]
            congr 2
            ring
    have hvol_r : volume (Ioo r (2 * r)) = ENNReal.ofReal r := by
      rw [Real.volume_Ioo]; congr 1; ring
    have hmul_inv : ENNReal.ofReal r⁻¹ * ENNReal.ofReal r = 1 := by
      rw [← ENNReal.ofReal_mul (inv_nonneg.2 hr.le), inv_mul_cancel₀ hr.ne', ENNReal.ofReal_one]
    calc
      ∫⁻ x : E, ENNReal.ofReal ((f (x + h) - f x) ^ 2)
        = ENNReal.ofReal r⁻¹ * (∫⁻ _ : ℝ in Ioo r (2 * r),
            ∫⁻ x : E, ENNReal.ofReal ((f (x + h) - f x) ^ 2)) := by
          rw [setLIntegral_const, hvol_r, mul_comm _ (ENNReal.ofReal r), ← mul_assoc, hmul_inv,
            one_mul]
      _ ≤ ENNReal.ofReal r⁻¹ * (∫⁻ t : ℝ in Ioo r (2 * r),
            (ENNReal.ofReal (12 * Real.sqrt (2 * r)) *
              (∫⁻ s : ℝ in Ioo 0 (2 * r), ENNReal.ofReal (Real.sqrt s) * Egrad s) +
            3 * (ENNReal.ofReal (r ^ 2) * Egrad t))) :=
          mul_le_mul_right
            (setLIntegral_mono_ae' measurableSet_Ioo (Filter.Eventually.of_forall hfor_t)) _
      _ = ENNReal.ofReal r⁻¹ * (ENNReal.ofReal (12 * Real.sqrt (2 * r)) *
            (∫⁻ s : ℝ in Ioo 0 (2 * r), ENNReal.ofReal (Real.sqrt s) * Egrad s) *
              ENNReal.ofReal r +
            3 * ENNReal.ofReal (r ^ 2) * ∫⁻ t : ℝ in Ioo r (2 * r), Egrad t) := by
          congr 1
          rw [lintegral_add_left measurable_const, setLIntegral_const, hvol_r]
          congr 1
          rw [← lintegral_const_mul' _ _ (by simp [ENNReal.mul_ne_top])]
          exact lintegral_congr fun t ↦ (mul_assoc _ _ _).symm
      _ = ENNReal.ofReal (12 * Real.sqrt (2 * r)) *
            (∫⁻ s : ℝ in Ioo 0 (2 * r), ENNReal.ofReal (Real.sqrt s) * Egrad s) +
          ENNReal.ofReal (3 * r) * ∫⁻ t : ℝ in Ioo r (2 * r), Egrad t := by
          rw [mul_add]
          congr 1
          · rw [mul_comm _ (ENNReal.ofReal r), ← mul_assoc, hmul_inv, one_mul]
          · rw [← mul_assoc, ← mul_assoc,
              show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
              ← ENNReal.ofReal_mul (inv_nonneg.2 hr.le),
              ← ENNReal.ofReal_mul (by positivity)]
            congr 2
            field_simp [hr.ne']
  -- Change variables `y = x + h` and swap integrals.
  have hflat_eq : flatSlobodeckijEnergy f =
      ∫⁻ h : E in {h : E | h ≠ 0},
        ENNReal.ofReal ((‖h‖ ^ (d + 1))⁻¹) *
          ∫⁻ x : E, ENNReal.ofReal ((f (x + h) - f x) ^ 2) := by
    rw [flatSlobodeckijEnergy_def]
    have hchange : ∀ x : E,
        ∫⁻ y : E, ENNReal.ofReal ((f x - f y) ^ 2 / ‖x - y‖ ^ ((finrank ℝ E : ℝ) + 1)) =
          ∫⁻ h : E, ENNReal.ofReal ((f (x + h) - f x) ^ 2 / ‖h‖ ^ ((d : ℝ) + 1)) := by
      intro x
      rw [← lintegral_add_left_eq_self (μ := (volume : Measure E))
        (fun h ↦ ENNReal.ofReal ((f x - f h) ^ 2 / ‖x - h‖ ^ ((finrank ℝ E : ℝ) + 1))) x]
      refine lintegral_congr fun h ↦ ?_
      congr 1
      rw [sub_add_cancel_left, norm_neg, show (f x - f (x + h)) ^ 2 = (f (x + h) - f x) ^ 2 by ring]
    simp_rw [hchange]
    rw [lintegral_lintegral_swap]
    · have hdiff : ∫⁻ h : E, ∫⁻ x : E,
            ENNReal.ofReal ((f (x + h) - f x) ^ 2 / ‖h‖ ^ ((d : ℝ) + 1)) =
          ∫⁻ h : E in {h : E | h ≠ 0}, ∫⁻ x : E,
            ENNReal.ofReal ((f (x + h) - f x) ^ 2 / ‖h‖ ^ ((d : ℝ) + 1)) := by
        rw [← setLIntegral_univ]
        refine (setLIntegral_congr ?_).symm
        have hsub : (univ : Set E) \ {(0 : E)} = {h : E | h ≠ 0} := by
          ext h; simp [mem_singleton_iff]
        rw [← hsub]
        exact sdiff_ae_eq_self.2 (measure_mono_null inter_subset_right (measure_singleton (0 : E)))
      rw [hdiff]
      refine setLIntegral_congr_fun isOpen_ne.measurableSet fun h _ ↦ ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun x ↦ ?_
      rw [← ENNReal.ofReal_mul (by positivity), div_eq_inv_mul]
      congr 2
      rw [show ((d : ℝ) + 1) = ((d + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    · exact (((((φ.continuous.comp (by fun_prop)).sub
        (φ.continuous.comp (by fun_prop))).measurable.pow_const 2).div
        ((continuous_norm.comp continuous_snd).measurable.pow_const _)).ennreal_ofReal).aemeasurable
  let J : ℝ≥0∞ := ∫⁻ t : ℝ in Ioi 0, Egrad t
  have hJ_eq : J = ∫⁻ x : WithLp 2 (ℝ × E) in normalHalfSpace (E := E) 0,
      ENNReal.ofReal (‖fderiv ℝ (φ : WithLp 2 (ℝ × E) → ℝ) x‖ ^ 2) := by
    have hpre : (WithLp.toLp 2 : ℝ × E → WithLp 2 (ℝ × E)) ⁻¹'
        (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) = Ioi (0 : ℝ) ×ˢ univ := by
      ext ⟨t, y⟩; simp [mem_normalHalfSpace]
    have hemb := (WithLp.volume_preserving_toLp ℝ E).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.toLp 2 (ℝ × E)).measurableEmbedding
      (fun x ↦ ENNReal.ofReal (‖fderiv ℝ (φ : WithLp 2 (ℝ × E) → ℝ) x‖ ^ 2))
      (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))
    rw [← hemb, hpre, Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ, lintegral_prod]
    exact ((hG_cont.measurable.pow_const 2).ennreal_ofReal).aemeasurable
  have hS1_meas : MeasurableSet {p : E × ℝ | 0 < p.2 ∧ p.2 < 2 * ‖p.1‖} :=
    (isOpen_lt continuous_const continuous_snd).measurableSet.inter
      (isOpen_lt continuous_snd
        (continuous_const.mul (continuous_norm.comp continuous_fst))).measurableSet
  have hS2_meas : MeasurableSet {p : E × ℝ | ‖p.1‖ < p.2 ∧ p.2 < 2 * ‖p.1‖} :=
    (isOpen_lt (continuous_norm.comp continuous_fst) continuous_snd).measurableSet.inter
      (isOpen_lt continuous_snd
        (continuous_const.mul (continuous_norm.comp continuous_fst))).measurableSet
  have hfin_ball : ∀ c : ℝ, ENNReal.ofReal c * volume (ball (0 : E) 1) ≠ ⊤ := fun c ↦
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne
  have hvert_tot :
      ∫⁻ h : E in {h : E | h ≠ 0},
          ENNReal.ofReal ((‖h‖ ^ (d + 1))⁻¹) *
            (ENNReal.ofReal (12 * Real.sqrt (2 * ‖h‖)) *
              ∫⁻ s : ℝ in Ioo 0 (2 * ‖h‖), ENNReal.ofReal (Real.sqrt s) * Egrad s) ≤
        ENNReal.ofReal (24 * (1 - (Real.sqrt 2)⁻¹)⁻¹ * (2 : ℝ) ^ d) *
          volume (ball (0 : E) 1) * J := by
    have hrew : ∀ h ∈ {h : E | h ≠ 0},
        ENNReal.ofReal ((‖h‖ ^ (d + 1))⁻¹) *
          (ENNReal.ofReal (12 * Real.sqrt (2 * ‖h‖)) *
            ∫⁻ s : ℝ in Ioo 0 (2 * ‖h‖), ENNReal.ofReal (Real.sqrt s) * Egrad s) =
        ∫⁻ s : ℝ in Ioi 0,
          (Ioo 0 (2 * ‖h‖)).indicator (fun s ↦
            ENNReal.ofReal (12 * Real.sqrt 2 * (‖h‖ ^ d * Real.sqrt ‖h‖)⁻¹) *
              (ENNReal.ofReal (Real.sqrt s) * Egrad s)) s := by
      intro h hh
      have hr : 0 < ‖h‖ := norm_pos_iff.2 hh
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      have hcoef : (‖h‖ ^ (d + 1))⁻¹ * (12 * Real.sqrt (2 * ‖h‖)) =
          12 * Real.sqrt 2 * (‖h‖ ^ d * Real.sqrt ‖h‖)⁻¹ := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), pow_succ]
        have h1 : ‖h‖ ^ d ≠ 0 := by positivity
        have h2 : Real.sqrt ‖h‖ ≠ 0 := (Real.sqrt_pos.2 hr).ne'
        have hsq : Real.sqrt ‖h‖ * Real.sqrt ‖h‖ = ‖h‖ := Real.mul_self_sqrt hr.le
        field_simp [h1, h2, hr.ne']
        nlinarith [hsq]
      rw [hcoef, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
        inter_eq_left.2 Ioo_subset_Ioi_self]
    rw [setLIntegral_congr_fun isOpen_ne.measurableSet hrew, lintegral_lintegral_swap]
    · calc
        ∫⁻ s : ℝ in Ioi 0, ∫⁻ h : E in {h : E | h ≠ 0},
            (Ioo 0 (2 * ‖h‖)).indicator (fun s ↦
              ENNReal.ofReal (12 * Real.sqrt 2 * (‖h‖ ^ d * Real.sqrt ‖h‖)⁻¹) *
                (ENNReal.ofReal (Real.sqrt s) * Egrad s)) s
          ≤ ∫⁻ s : ℝ in Ioi 0,
              (ENNReal.ofReal (24 * (1 - (Real.sqrt 2)⁻¹)⁻¹ * (2 : ℝ) ^ d) *
                volume (ball (0 : E) 1)) * Egrad s := by
            refine setLIntegral_mono_ae' measurableSet_Ioi
              (Filter.Eventually.of_forall fun s hs ↦ ?_)
            have hhs : 0 < s := hs
            have hind : ∀ h : E,
                (Ioo 0 (2 * ‖h‖)).indicator (fun s ↦
                  ENNReal.ofReal (12 * Real.sqrt 2 * (‖h‖ ^ d * Real.sqrt ‖h‖)⁻¹) *
                    (ENNReal.ofReal (Real.sqrt s) * Egrad s)) s =
                ({h : E | s / 2 < ‖h‖}).indicator (fun h ↦
                  ENNReal.ofReal (12 * Real.sqrt 2 * (‖h‖ ^ d * Real.sqrt ‖h‖)⁻¹) *
                    (ENNReal.ofReal (Real.sqrt s) * Egrad s)) h := by
              intro h
              by_cases hcond : s / 2 < ‖h‖
              · rw [indicator_of_mem (show s ∈ Ioo 0 (2 * ‖h‖) from ⟨hhs, by linarith⟩),
                  indicator_of_mem (show h ∈ {h : E | s / 2 < ‖h‖} from hcond)]
              · rw [indicator_of_notMem (show s ∉ Ioo 0 (2 * ‖h‖) from fun hm ↦
                    hcond (by linarith [hm.2])),
                  indicator_of_notMem (show h ∉ {h : E | s / 2 < ‖h‖} from hcond)]
            simp_rw [hind]
            rw [lintegral_indicator (isOpen_lt continuous_const continuous_norm).measurableSet,
              Measure.restrict_restrict (isOpen_lt continuous_const continuous_norm).measurableSet,
              inter_eq_left.2 (fun h hh ↦ norm_pos_iff.1 ((half_pos hhs).trans hh))]
            have hpull : ∫⁻ h : E in {h : E | s / 2 < ‖h‖},
                ENNReal.ofReal (12 * Real.sqrt 2 * (‖h‖ ^ d * Real.sqrt ‖h‖)⁻¹) *
                  (ENNReal.ofReal (Real.sqrt s) * Egrad s) =
                (ENNReal.ofReal (12 * Real.sqrt 2 * Real.sqrt s) *
                  ∫⁻ h : E in {h : E | s / 2 < ‖h‖},
                    ENNReal.ofReal ((‖h‖ ^ d * Real.sqrt ‖h‖)⁻¹)) * Egrad s := by
              have hrew2 : (fun h : E ↦
                    ENNReal.ofReal (12 * Real.sqrt 2 * (‖h‖ ^ d * Real.sqrt ‖h‖)⁻¹) *
                      (ENNReal.ofReal (Real.sqrt s) * Egrad s)) =
                  fun h : E ↦ (ENNReal.ofReal (12 * Real.sqrt 2 * Real.sqrt s) *
                    ENNReal.ofReal ((‖h‖ ^ d * Real.sqrt ‖h‖)⁻¹)) * Egrad s := by
                ext h
                rw [← mul_assoc]
                congr 1
                rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
                congr 1
                ring
              have hm2 : AEMeasurable (fun h : E ↦ ENNReal.ofReal (12 * Real.sqrt 2 * Real.sqrt s) *
                  ENNReal.ofReal ((‖h‖ ^ d * Real.sqrt ‖h‖)⁻¹))
                  (volume.restrict {h : E | s / 2 < ‖h‖}) := by
                have hc : Continuous (fun h : E ↦ ‖h‖ ^ d * Real.sqrt ‖h‖) :=
                  (continuous_norm.pow d).mul (Real.continuous_sqrt.comp continuous_norm)
                exact (hc.measurable.inv.ennreal_ofReal.const_mul _).aemeasurable
              rw [hrew2, lintegral_mul_const'' _ hm2,
                lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            rw [hpull]
            refine mul_le_mul_left ?_ (Egrad s)
            calc
              ENNReal.ofReal (12 * Real.sqrt 2 * Real.sqrt s) *
                  ∫⁻ h : E in {h : E | s / 2 < ‖h‖},
                    ENNReal.ofReal ((‖h‖ ^ d * Real.sqrt ‖h‖)⁻¹)
                ≤ ENNReal.ofReal (12 * Real.sqrt 2 * Real.sqrt s) *
                    (ENNReal.ofReal (2 ^ d * (1 - (Real.sqrt 2)⁻¹)⁻¹ * (Real.sqrt (s / 2))⁻¹) *
                      volume (ball (0 : E) 1)) :=
                  mul_le_mul_right (lintegral_exterior_inv_pow_sqrt_le (half_pos hhs)) _
              _ = ENNReal.ofReal (24 * (1 - (Real.sqrt 2)⁻¹)⁻¹ * (2 : ℝ) ^ d) *
                    volume (ball (0 : E) 1) := by
                  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
                  congr 2
                  rw [Real.sqrt_div hhs.le, inv_div]
                  have hs1 : Real.sqrt s ≠ 0 := (Real.sqrt_pos.2 hhs).ne'
                  field_simp [hs1]
                  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
                  ring
        _ = ENNReal.ofReal (24 * (1 - (Real.sqrt 2)⁻¹)⁻¹ * (2 : ℝ) ^ d) *
              volume (ball (0 : E) 1) * J :=
            lintegral_const_mul' _ _ (hfin_ball _)
    · have hfn_meas : Measurable fun p : E × ℝ ↦
          ENNReal.ofReal (12 * Real.sqrt 2 * (‖p.1‖ ^ d * Real.sqrt ‖p.1‖)⁻¹) *
            (ENNReal.ofReal (Real.sqrt p.2) * Egrad p.2) := by
        have hc1 : Continuous (fun p : E × ℝ ↦ ‖p.1‖ ^ d * Real.sqrt ‖p.1‖) :=
          ((continuous_norm.comp continuous_fst).pow d).mul
            (Real.continuous_sqrt.comp (continuous_norm.comp continuous_fst))
        exact (hc1.measurable.inv.const_mul _).ennreal_ofReal.mul
          (((Real.continuous_sqrt.comp continuous_snd).measurable.ennreal_ofReal).mul
            (hEgrad_meas.comp measurable_snd))
      have heq : (Function.uncurry fun h : E ↦ (Ioo 0 (2 * ‖h‖)).indicator (fun s : ℝ ↦
            ENNReal.ofReal (12 * Real.sqrt 2 * (‖h‖ ^ d * Real.sqrt ‖h‖)⁻¹) *
              (ENNReal.ofReal (Real.sqrt s) * Egrad s))) =
          {p : E × ℝ | 0 < p.2 ∧ p.2 < 2 * ‖p.1‖}.indicator (fun p : E × ℝ ↦
            ENNReal.ofReal (12 * Real.sqrt 2 * (‖p.1‖ ^ d * Real.sqrt ‖p.1‖)⁻¹) *
              (ENNReal.ofReal (Real.sqrt p.2) * Egrad p.2)) := by
        ext ⟨h, s⟩; by_cases hs : 0 < s ∧ s < 2 * ‖h‖ <;> simp [Function.uncurry, indicator, hs]
      rw [heq]
      exact (hfn_meas.indicator hS1_meas).aemeasurable
  have hhoriz_tot :
      ∫⁻ h : E in {h : E | h ≠ 0},
          ENNReal.ofReal ((‖h‖ ^ (d + 1))⁻¹) *
            (ENNReal.ofReal (3 * ‖h‖) * ∫⁻ t : ℝ in Ioo ‖h‖ (2 * ‖h‖), Egrad t) ≤
        ENNReal.ofReal (3 * (2 : ℝ) ^ d) * volume (ball (0 : E) 1) * J := by
    have hrew : ∀ h ∈ {h : E | h ≠ 0},
        ENNReal.ofReal ((‖h‖ ^ (d + 1))⁻¹) *
          (ENNReal.ofReal (3 * ‖h‖) * ∫⁻ t : ℝ in Ioo ‖h‖ (2 * ‖h‖), Egrad t) =
        ∫⁻ t : ℝ in Ioi 0,
          (Ioo ‖h‖ (2 * ‖h‖)).indicator (fun t ↦
            ENNReal.ofReal (3 * (‖h‖ ^ d)⁻¹) * Egrad t) t := by
      intro h hh
      have hr : 0 < ‖h‖ := norm_pos_iff.2 hh
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      have hcoef : (‖h‖ ^ (d + 1))⁻¹ * (3 * ‖h‖) = 3 * (‖h‖ ^ d)⁻¹ := by
        rw [pow_succ]
        have h1 : ‖h‖ ^ d ≠ 0 := by positivity
        field_simp [h1, hr.ne']
      rw [hcoef, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
        inter_eq_left.2 (Ioo_subset_Ioi_self.trans (Ioi_subset_Ioi hr.le))]
    rw [setLIntegral_congr_fun isOpen_ne.measurableSet hrew, lintegral_lintegral_swap]
    · calc
        ∫⁻ t : ℝ in Ioi 0, ∫⁻ h : E in {h : E | h ≠ 0},
            (Ioo ‖h‖ (2 * ‖h‖)).indicator (fun t ↦
              ENNReal.ofReal (3 * (‖h‖ ^ d)⁻¹) * Egrad t) t
          ≤ ∫⁻ t : ℝ in Ioi 0,
              (ENNReal.ofReal (3 * (2 : ℝ) ^ d) * volume (ball (0 : E) 1)) * Egrad t := by
            refine setLIntegral_mono_ae' measurableSet_Ioi
              (Filter.Eventually.of_forall fun t ht ↦ ?_)
            have hht : 0 < t := ht
            have hind : ∀ h : E,
                (Ioo ‖h‖ (2 * ‖h‖)).indicator (fun t ↦
                  ENNReal.ofReal (3 * (‖h‖ ^ d)⁻¹) * Egrad t) t =
                ({h : E | t / 2 < ‖h‖ ∧ ‖h‖ < t}).indicator (fun h ↦
                  ENNReal.ofReal (3 * (‖h‖ ^ d)⁻¹) * Egrad t) h := by
              intro h
              by_cases hcond : t / 2 < ‖h‖ ∧ ‖h‖ < t
              · rw [indicator_of_mem
                    (show t ∈ Ioo ‖h‖ (2 * ‖h‖) from ⟨hcond.2, by linarith [hcond.1]⟩),
                  indicator_of_mem (show h ∈ {h : E | t / 2 < ‖h‖ ∧ ‖h‖ < t} from hcond)]
              · rw [indicator_of_notMem (show t ∉ Ioo ‖h‖ (2 * ‖h‖) from fun hm ↦
                    hcond ⟨by linarith [hm.2], hm.1⟩),
                  indicator_of_notMem (show h ∉ {h : E | t / 2 < ‖h‖ ∧ ‖h‖ < t} from hcond)]
            simp_rw [hind]
            have hA_meas : MeasurableSet {h : E | t / 2 < ‖h‖ ∧ ‖h‖ < t} :=
              (isOpen_lt continuous_const continuous_norm).measurableSet.inter
                (isOpen_lt continuous_norm continuous_const).measurableSet
            have hsubA : {h : E | t / 2 < ‖h‖ ∧ ‖h‖ < t} ⊆ {h : E | h ≠ 0} :=
              fun h hh ↦ norm_pos_iff.1 ((half_pos hht).trans hh.1)
            rw [lintegral_indicator hA_meas, Measure.restrict_restrict hA_meas,
              inter_eq_left.2 hsubA]
            have hm3 : AEMeasurable (fun h : E ↦ ENNReal.ofReal (3 * (‖h‖ ^ d)⁻¹))
                (volume.restrict {h : E | t / 2 < ‖h‖ ∧ ‖h‖ < t}) :=
              (((continuous_norm.pow d).measurable.inv.const_mul 3).ennreal_ofReal).aemeasurable
            rw [lintegral_mul_const'' _ hm3]
            refine mul_le_mul_left ?_ (Egrad t)
            calc
              ∫⁻ h : E in {h : E | t / 2 < ‖h‖ ∧ ‖h‖ < t}, ENNReal.ofReal (3 * (‖h‖ ^ d)⁻¹)
                = ENNReal.ofReal 3 *
                    ∫⁻ h : E in {h : E | t / 2 < ‖h‖ ∧ ‖h‖ < t}, ENNReal.ofReal ((‖h‖ ^ d)⁻¹) := by
                  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
                  exact lintegral_congr fun h ↦ ENNReal.ofReal_mul (by norm_num)
              _ ≤ ENNReal.ofReal 3 * (ENNReal.ofReal (2 ^ d) * volume (ball (0 : E) 1)) :=
                  mul_le_mul_right (lintegral_annulus_inv_pow_le hht) _
              _ = ENNReal.ofReal (3 * (2 : ℝ) ^ d) * volume (ball (0 : E) 1) := by
                  rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
        _ = ENNReal.ofReal (3 * (2 : ℝ) ^ d) * volume (ball (0 : E) 1) * J :=
            lintegral_const_mul' _ _ (hfin_ball _)
    · have hfn_meas : Measurable fun p : E × ℝ ↦
          ENNReal.ofReal (3 * (‖p.1‖ ^ d)⁻¹) * Egrad p.2 :=
        ((((continuous_norm.comp continuous_fst).pow d).measurable.inv.const_mul
          3).ennreal_ofReal).mul (hEgrad_meas.comp measurable_snd)
      have heq : (Function.uncurry fun h : E ↦ (Ioo ‖h‖ (2 * ‖h‖)).indicator (fun t : ℝ ↦
            ENNReal.ofReal (3 * (‖h‖ ^ d)⁻¹) * Egrad t)) =
          {p : E × ℝ | ‖p.1‖ < p.2 ∧ p.2 < 2 * ‖p.1‖}.indicator (fun p : E × ℝ ↦
            ENNReal.ofReal (3 * (‖p.1‖ ^ d)⁻¹) * Egrad p.2) := by
        ext ⟨h, t⟩; by_cases ht : ‖h‖ < t ∧ t < 2 * ‖h‖ <;> simp [Function.uncurry, indicator, ht]
      rw [heq]
      exact (hfn_meas.indicator hS2_meas).aemeasurable
  have hmeas_vterm : Measurable fun h : E ↦
      ENNReal.ofReal ((‖h‖ ^ (d + 1))⁻¹) *
        (ENNReal.ofReal (12 * Real.sqrt (2 * ‖h‖)) *
          ∫⁻ s : ℝ in Ioo 0 (2 * ‖h‖), ENNReal.ofReal (Real.sqrt s) * Egrad s) := by
    refine (((continuous_norm.pow (d + 1)).measurable.inv.ennreal_ofReal).mul ?_)
    refine ((Real.continuous_sqrt.comp (continuous_const.mul continuous_norm)).measurable.const_mul
      12).ennreal_ofReal.mul ?_
    have heq : (fun h : E ↦ ∫⁻ s : ℝ in Ioo 0 (2 * ‖h‖), ENNReal.ofReal (Real.sqrt s) * Egrad s) =
        fun h : E ↦ ∫⁻ s : ℝ, {p : E × ℝ | 0 < p.2 ∧ p.2 < 2 * ‖p.1‖}.indicator
          (fun p : E × ℝ ↦ ENNReal.ofReal (Real.sqrt p.2) * Egrad p.2) (h, s) := by
      ext h
      rw [← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun s ↦ ?_
      by_cases hs : 0 < s ∧ s < 2 * ‖h‖ <;> simp [indicator, hs]
    rw [heq]
    exact Measurable.lintegral_prod_right' (ν := (volume : Measure ℝ))
      ((((Real.continuous_sqrt.comp continuous_snd).measurable.ennreal_ofReal).mul
        (hEgrad_meas.comp measurable_snd)).indicator hS1_meas)
  rw [hflat_eq, ← hJ_eq]
  calc
    ∫⁻ h : E in {h : E | h ≠ 0},
        ENNReal.ofReal ((‖h‖ ^ (d + 1))⁻¹) * ∫⁻ x : E, ENNReal.ofReal ((f (x + h) - f x) ^ 2)
      ≤ ∫⁻ h : E in {h : E | h ≠ 0},
          (ENNReal.ofReal ((‖h‖ ^ (d + 1))⁻¹) *
            (ENNReal.ofReal (12 * Real.sqrt (2 * ‖h‖)) *
              ∫⁻ s : ℝ in Ioo 0 (2 * ‖h‖), ENNReal.ofReal (Real.sqrt s) * Egrad s) +
          ENNReal.ofReal ((‖h‖ ^ (d + 1))⁻¹) *
            (ENNReal.ofReal (3 * ‖h‖) * ∫⁻ t : ℝ in Ioo ‖h‖ (2 * ‖h‖), Egrad t)) := by
        refine setLIntegral_mono_ae' isOpen_ne.measurableSet
          (Filter.Eventually.of_forall fun h hh ↦ ?_)
        rw [← mul_add]
        exact mul_le_mul_right (hshift h hh) _
    _ = (∫⁻ h : E in {h : E | h ≠ 0},
            ENNReal.ofReal ((‖h‖ ^ (d + 1))⁻¹) *
              (ENNReal.ofReal (12 * Real.sqrt (2 * ‖h‖)) *
                ∫⁻ s : ℝ in Ioo 0 (2 * ‖h‖), ENNReal.ofReal (Real.sqrt s) * Egrad s)) +
        (∫⁻ h : E in {h : E | h ≠ 0},
            ENNReal.ofReal ((‖h‖ ^ (d + 1))⁻¹) *
              (ENNReal.ofReal (3 * ‖h‖) * ∫⁻ t : ℝ in Ioo ‖h‖ (2 * ‖h‖), Egrad t)) :=
        lintegral_add_left hmeas_vterm _
    _ ≤ ENNReal.ofReal (24 * (1 - (Real.sqrt 2)⁻¹)⁻¹ * (2 : ℝ) ^ d) *
          volume (ball (0 : E) 1) * J +
        ENNReal.ofReal (3 * (2 : ℝ) ^ d) * volume (ball (0 : E) 1) * J :=
        add_le_add hvert_tot hhoriz_tot
    _ = ENNReal.ofReal (halfSpaceTraceConst E) * J := by
        rw [← add_mul, ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        rw [halfSpaceTraceConst, Measure.real,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal measure_ball_lt_top.ne]
        congr 2
        ring

omit [Nontrivial E] in
private theorem flatSlobodeckijEnergy_eq_lintegral_prod {g : E → ℝ} (hg : AEMeasurable g volume) :
    flatSlobodeckijEnergy g =
      ∫⁻ p : E × E, ENNReal.ofReal ((g p.1 - g p.2) ^ 2 /
        ‖p.1 - p.2‖ ^ ((finrank ℝ E : ℝ) + 1)) ∂((volume : Measure E).prod volume) := by
  have hm : AEMeasurable (fun p : E × E ↦ ENNReal.ofReal ((g p.1 - g p.2) ^ 2 /
      ‖p.1 - p.2‖ ^ ((finrank ℝ E : ℝ) + 1))) ((volume : Measure E).prod volume) :=
    (((hg.comp_fst.sub hg.comp_snd).pow_const 2).div
      ((continuous_norm.comp
        (continuous_fst.sub continuous_snd)).measurable.aemeasurable.pow_const _)).ennreal_ofReal
  rw [flatSlobodeckijEnergy_def, lintegral_prod _ hm]

/-- For any `g ∈ L²(μ)`, `∫⁻ x, ENNReal.ofReal (‖g x‖ ^ 2) ∂μ = ENNReal.ofReal (‖g‖ ^ 2)`. -/
theorem lintegral_ofReal_norm_sq_eq_ofReal_norm_sq {α F : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup F] (g : Lp F 2 μ) :
    ∫⁻ x, ENNReal.ofReal (‖g x‖ ^ 2) ∂μ = ENNReal.ofReal (‖g‖ ^ 2) := by
  have h1 : eLpNorm g 2 μ = (∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) := by
    simpa using eLpNorm_eq_lintegral_rpow_eNorm_toReal (p := 2) (f := g) (μ := μ)
      (by norm_num) ENNReal.ofNat_ne_top (Lp.aestronglyMeasurable g)
  have h2 : ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂μ = (eLpNorm g 2 μ) ^ (2 : ℝ) := by
    rw [h1, ← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
  have hL : ∫⁻ x, ENNReal.ofReal (‖g x‖ ^ 2) ∂μ = ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂μ := by
    refine lintegral_congr fun x ↦ ?_
    rw [ENNReal.rpow_two, ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  rw [hL, h2, ENNReal.rpow_two, Lp.norm_def, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top g)]

private theorem flatSlobodeckijEnergy_testFunction_le_gradient
    (φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ)) :
    flatSlobodeckijEnergy (fun y : E ↦ φ (WithLp.toLp 2 (0, y))) ≤
      ENNReal.ofReal (halfSpaceTraceConst E) *
        ENNReal.ofReal (‖W1p.gradient (W1p.restrictL (le_top : normalHalfSpace (E := E) 0 ≤ ⊤)
          (W1p.ofTestFunctionₗ (volume : Measure (WithLp 2 (ℝ × E))) ⊤ 2 φ))‖ ^ 2) := by
  refine (flatSlobodeckijEnergy_testFunction_le φ).trans (mul_le_mul_right ?_ _)
  let u := W1p.restrictL (le_top : normalHalfSpace (E := E) 0 ≤ ⊤)
    (W1p.ofTestFunctionₗ (volume : Measure (WithLp 2 (ℝ × E))) ⊤ 2 φ)
  have hgk : W1p.gradient u =ᵐ[volume.restrict (normalHalfSpace (E := E) 0)]
      ∇ (φ : WithLp 2 (ℝ × E) → ℝ) := by
    refine (W1p.gradient_restrictL_ae le_top _).trans ?_
    rw [W1p.gradient_ofTestFunctionₗ]
    have hφg := gradientTestFunctionLp_apply_ae (mu := (volume : Measure (WithLp 2 (ℝ × E)))) 2 φ
    simp only [Opens.coe_top, Measure.restrict_univ] at hφg
    exact hφg.filter_mono (ae_mono Measure.restrict_le_self)
  rw [← lintegral_ofReal_norm_sq_eq_ofReal_norm_sq (W1p.gradient u)]
  refine (lintegral_congr_ae ?_).le
  filter_upwards [hgk] with x hx
  rw [hx, norm_gradient_eq_norm_fderiv]

omit [Nontrivial E] in
private theorem exists_testFunction_seq_halfSpace
    (v : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace 0) 2) :
    ∃ φ : ℕ → 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ),
      (∀ᵐ y ∂(volume : Measure E), Tendsto (fun k ↦ φ k (WithLp.toLp 2 (0, y))) atTop
        (𝓝 (W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 v y))) ∧
      Tendsto (fun k ↦ ‖W1p.gradient (W1p.restrictL (le_top : normalHalfSpace (E := E) 0 ≤ ⊤)
        (W1p.ofTestFunctionₗ (volume : Measure (WithLp 2 (ℝ × E))) ⊤ 2 (φ k)))‖ ^ 2)
        atTop (𝓝 (‖W1p.gradient v‖ ^ 2)) := by
  let w : W1p (volume : Measure (WithLp 2 (ℝ × E))) ⊤ 2 := W1p.extendByReflectionL 0 v
  have hmem : w ∈ closure (range (W1p.ofTestFunctionₗ (volume : Measure (WithLp 2 (ℝ × E))) ⊤ 2)) :=
    W1p.denseRange_ofTestFunctionₗ_top (mu := volume) (p := 2) ENNReal.ofNat_ne_top w
  rw [Metric.mem_closure_range_iff] at hmem
  choose ψ hψ using fun n : ℕ ↦ hmem (1 / ((n : ℝ) + 1)) (by positivity)
  have htend_w : Tendsto
      (fun n ↦ W1p.ofTestFunctionₗ (volume : Measure (WithLp 2 (ℝ × E))) ⊤ 2 (ψ n))
      atTop (𝓝 w) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_comm]
    refine (hψ n).trans_le ((one_div_le_one_div_of_le (by positivity) ?_).trans hN.le)
    exact_mod_cast Nat.add_le_add_right hn 1
  have htend_tr : Tendsto
      (fun n ↦ W1p.hyperplaneTrace (p := 2) ENNReal.ofNat_ne_top 0
        (W1p.ofTestFunctionₗ (volume : Measure (WithLp 2 (ℝ × E))) ⊤ 2 (ψ n)))
      atTop (𝓝 (W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 v)) := by
    rw [W1p.halfSpaceTrace_apply]
    exact ((W1p.hyperplaneTrace (p := 2) ENNReal.ofNat_ne_top 0).continuous.tendsto w).comp htend_w
  obtain ⟨ns, hns, hae_tr⟩ := (tendstoInMeasure_of_tendsto_Lp htend_tr).exists_seq_tendsto_ae
  refine ⟨fun k ↦ ψ (ns k), ?_, ?_⟩
  · have hall : ∀ᵐ y ∂(volume : Measure E), ∀ k,
        W1p.hyperplaneTrace (p := 2) ENNReal.ofNat_ne_top 0
          (W1p.ofTestFunctionₗ (volume : Measure (WithLp 2 (ℝ × E))) ⊤ 2 (ψ (ns k))) y =
          ψ (ns k) (WithLp.toLp 2 (0, y)) :=
      ae_all_iff.2 fun k ↦
        W1p.hyperplaneTrace_ofTestFunction_apply_ae (p := 2) ENNReal.ofNat_ne_top 0 (ψ (ns k))
    filter_upwards [hae_tr, hall] with y hy hk
    simpa only [hk] using hy
  · have hr := ((W1p.restrictL (le_top : normalHalfSpace (E := E) 0 ≤ ⊤)).continuous.tendsto w).comp
      (htend_w.comp hns.tendsto_atTop)
    rw [W1p.restrictL_extendByReflectionL] at hr
    exact (W1p.tendsto_iff_value_gradient.1 hr).2.norm.pow 2

/-- **Forward half-space `H^1 → H^{1/2}` trace bound.** For every `v ∈ H^1(ℝ_+ × E)`, the flat
Slobodeckij energy of its half-space trace is bounded by `halfSpaceTraceConst E * ‖∇v‖^2`. -/
theorem flatSlobodeckijEnergy_halfSpaceTrace_le
    (v : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace 0) 2) :
    flatSlobodeckijEnergy (W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 v) ≤
      ENNReal.ofReal (halfSpaceTraceConst E) * ENNReal.ofReal (‖W1p.gradient v‖ ^ 2) := by
  obtain ⟨φ, hae_fn, htend_grad⟩ := exists_testFunction_seq_halfSpace v
  let trv : E → ℝ := W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 v
  let fn : ℕ → E → ℝ := fun k y ↦ φ k (WithLp.toLp 2 (0, y))
  have hfn_cont : ∀ k, Continuous (fn k) := fun k ↦
    (φ k).continuous.comp ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.continuous.comp
      (continuous_const.prodMk continuous_id))
  have hprod_ae : ∀ᵐ p : E × E ∂((volume : Measure E).prod (volume : Measure E)),
      ENNReal.ofReal ((trv p.1 - trv p.2) ^ 2 / ‖p.1 - p.2‖ ^ ((finrank ℝ E : ℝ) + 1)) ≤
        liminf (fun k ↦ ENNReal.ofReal ((fn k p.1 - fn k p.2) ^ 2 /
          ‖p.1 - p.2‖ ^ ((finrank ℝ E : ℝ) + 1))) atTop := by
    have h1 := Measure.quasiMeasurePreserving_fst (μ := (volume : Measure E))
      (ν := (volume : Measure E)) |>.ae hae_fn
    have h2 := Measure.quasiMeasurePreserving_snd (μ := (volume : Measure E))
      (ν := (volume : Measure E)) |>.ae hae_fn
    filter_upwards [h1, h2] with p hp1 hp2
    exact (ENNReal.tendsto_ofReal (((hp1.sub hp2).pow 2).div_const _)).liminf_eq.ge
  have hK_meas_fn : ∀ k, Measurable (fun p : E × E ↦ ENNReal.ofReal
      ((fn k p.1 - fn k p.2) ^ 2 / ‖p.1 - p.2‖ ^ ((finrank ℝ E : ℝ) + 1))) := fun k ↦ by
    have hdiff : Continuous (fun p : E × E ↦ fn k p.1 - fn k p.2) :=
      ((hfn_cont k).comp continuous_fst).sub ((hfn_cont k).comp continuous_snd)
    exact ((hdiff.measurable.pow_const 2).div
      ((continuous_norm.comp (continuous_fst.sub continuous_snd)).measurable.pow_const
        _)).ennreal_ofReal
  have hstep : ∀ k,
      ∫⁻ p : E × E, ENNReal.ofReal ((fn k p.1 - fn k p.2) ^ 2 /
          ‖p.1 - p.2‖ ^ ((finrank ℝ E : ℝ) + 1)) ∂((volume : Measure E).prod volume) ≤
        ENNReal.ofReal (halfSpaceTraceConst E) *
          ENNReal.ofReal (‖W1p.gradient (W1p.restrictL (le_top : normalHalfSpace (E := E) 0 ≤ ⊤)
            (W1p.ofTestFunctionₗ (volume : Measure (WithLp 2 (ℝ × E))) ⊤ 2 (φ k)))‖ ^ 2) := by
    intro k
    rw [← flatSlobodeckijEnergy_eq_lintegral_prod (hfn_cont k).measurable.aemeasurable]
    exact flatSlobodeckijEnergy_testFunction_le_gradient (φ k)
  calc
    flatSlobodeckijEnergy trv
      = ∫⁻ p : E × E, ENNReal.ofReal ((trv p.1 - trv p.2) ^ 2 /
          ‖p.1 - p.2‖ ^ ((finrank ℝ E : ℝ) + 1)) ∂((volume : Measure E).prod volume) :=
        flatSlobodeckijEnergy_eq_lintegral_prod (Lp.aestronglyMeasurable _).aemeasurable
    _ ≤ ∫⁻ p : E × E, liminf (fun k ↦ ENNReal.ofReal ((fn k p.1 - fn k p.2) ^ 2 /
          ‖p.1 - p.2‖ ^ ((finrank ℝ E : ℝ) + 1))) atTop ∂((volume : Measure E).prod volume) :=
        lintegral_mono_ae hprod_ae
    _ ≤ liminf (fun k ↦ ∫⁻ p : E × E, ENNReal.ofReal ((fn k p.1 - fn k p.2) ^ 2 /
          ‖p.1 - p.2‖ ^ ((finrank ℝ E : ℝ) + 1)) ∂((volume : Measure E).prod volume)) atTop :=
        lintegral_liminf_le hK_meas_fn
    _ ≤ liminf (fun k ↦ ENNReal.ofReal (halfSpaceTraceConst E) *
          ENNReal.ofReal (‖W1p.gradient (W1p.restrictL (le_top : normalHalfSpace (E := E) 0 ≤ ⊤)
            (W1p.ofTestFunctionₗ (volume : Measure (WithLp 2 (ℝ × E))) ⊤ 2 (φ k)))‖ ^ 2))
          atTop :=
        liminf_le_liminf (Filter.Eventually.of_forall hstep)
    _ = ENNReal.ofReal (halfSpaceTraceConst E) * ENNReal.ofReal (‖W1p.gradient v‖ ^ 2) :=
        (ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal htend_grad)
          (Or.inr ENNReal.ofReal_ne_top)).liminf_eq

end ForwardTrace

end TauCeti

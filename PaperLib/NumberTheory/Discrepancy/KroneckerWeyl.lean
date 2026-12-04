module

public import PaperLib.NumberTheory.Discrepancy.Sequence
public import PaperLib.Dynamics.Torus.KroneckerApprox

import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Fourier.Kronecker
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Multidimensional Kronecker--Weyl Uniform Distribution

Multidimensional Kronecker--Weyl uniform distribution theory in $[0, 1]^d$, bridging discrete
Cesàro equidistribution on the unit additive torus `UnitAddTorus (Fin d)` with box-counting
uniform distribution (`IsUniformlyDistributedCube`) of fractional-part orbits
$n \mapsto (\{n \theta_0\}, \dots, \{n \theta_{d-1}\})$:

- `1`-indexed Cesàro averages along `UnitAddTorus.torusMk (n • α)` for complex and real continuous
  observables under `UnitAddTorus.IsNonResonantModZ`, and conversely from
  `IsUniformlyDistributedCube` via multidimensional Riemann step approximations on $[0, 1)^d$.
- Multidimensional Kronecker--Weyl uniform distribution theorem: equivalence between
  `IsUniformlyDistributedCube (fun n i ↦ Int.fract ((n : ℝ) * θ i))`,
  `UnitAddTorus.IsNonResonantModZ θ`, and `LinearIndependent ℚ (Fin.cons (1 : ℝ) θ)`.
- Practical asymptotic box-frequency bounds for both half-open boxes `axisBox x y` and closed boxes
  `Set.pi Set.univ fun i ↦ Set.Icc (x i) (y i)`.
- Positive and negative examples (`Fin 1` at $\sqrt{2}$, `Fin 2` at $(\sqrt{2}, \sqrt{3})$,
  diagonal `Fin 2` at $(\sqrt{2}, \sqrt{2})$, and `0` in all positive dimensions).

## Main declarations

* `NumberTheory.Discrepancy.tendsto_cesaro_Icc_continuousMap_complex_of_isNonResonantModZ`,
  `NumberTheory.Discrepancy.tendsto_cesaro_Icc_continuousMap_of_isNonResonantModZ`:
  $1$-indexed Cesàro equidistribution of continuous torus observables under non-resonance.
* `NumberTheory.Discrepancy.tendsto_cesaro_Icc_continuousMap_of_isUniformlyDistributedCube`,
  `NumberTheory.Discrepancy.tendsto_cesaro_Icc_continuousMap_complex_of_isUniformlyDistributedCube`:
  Weyl integration on `UnitAddTorus (Fin d)` from uniform distribution in $[0, 1]^d$.
* `NumberTheory.Discrepancy.isUniformlyDistributedCube_fract_mul_of_isNonResonantModZ`,
  `NumberTheory.Discrepancy.isNonResonantModZ_of_isUniformlyDistributedCube_fract_mul`,
  `NumberTheory.Discrepancy.isUniformlyDistributedCube_fract_mul_iff`,
  `NumberTheory.Discrepancy.isUniformlyDistributedCube_fract_mul_iff_linearIndependent`,
  `NumberTheory.Discrepancy.isUniformlyDistributedCube_fract_mul`:
  multidimensional Kronecker--Weyl uniform distribution theorem and equivalences.
* `NumberTheory.Discrepancy.IsUniformlyDistributedCube.eventually_card_filter_mem_axisBox_le`,
  `NumberTheory.Discrepancy.IsUniformlyDistributedCube.eventually_le_card_filter_mem_axisBox`,
  `NumberTheory.Discrepancy.eventually_card_filter_fract_mul_mem_axisBox_le`,
  `NumberTheory.Discrepancy.eventually_le_card_filter_fract_mul_mem_axisBox`,
  `NumberTheory.Discrepancy.eventually_card_filter_fract_mul_mem_pi_Icc_le`,
  `NumberTheory.Discrepancy.eventually_le_card_filter_fract_mul_mem_pi_Icc`:
  asymptotic counting bounds for half-open and closed boxes.
* `NumberTheory.Discrepancy.isUniformlyDistributedCube_fract_mul_finOne_sqrt_two`,
  `NumberTheory.Discrepancy.isUniformlyDistributedCube_fract_mul_finTwo_sqrt_two_sqrt_three`,
  `NumberTheory.Discrepancy.not_isUniformlyDistributedCube_fract_mul_finTwo_diag_sqrt_two`,
  `NumberTheory.Discrepancy.not_isUniformlyDistributedCube_fract_mul_zero`:
  positive and negative uniform-distribution examples.
-/

public section

open MeasureTheory Set
open PaperLib.MeasureTheory
open scoped BigOperators

namespace NumberTheory.Discrepancy

/-! ### 1. Torus Cesàro Averages from Non-Resonance -/

private lemma sum_Icc_one_eq_sum_range_succ_sub {E : Type*} [AddCommGroup E] (N : ℕ) (g : ℕ → E) :
    ∑ n ∈ Finset.Icc 1 N, g n = (∑ n ∈ Finset.range (N + 1), g n) - g 0 := by
  have hunion : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
    ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hunion, Finset.sum_insert (by simp)]
  abel

private lemma tendsto_inv_natCast_complex :
    Filter.Tendsto (fun N : ℕ ↦ (N : ℂ)⁻¹) Filter.atTop (nhds 0) := by
  have hreal : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hcomp := (Complex.continuous_ofReal.continuousAt.tendsto).comp hreal
  refine hcomp.congr fun N ↦ ?_
  simp

/-- $1$-indexed Cesàro equidistribution of complex continuous observables on `UnitAddTorus d`
along `n ↦ UnitAddTorus.torusMk (n • α)` under `UnitAddTorus.IsNonResonantModZ α`. -/
theorem tendsto_cesaro_Icc_continuousMap_complex_of_isNonResonantModZ {d : Type*} [Fintype d]
    {α : d → ℝ} (hα : UnitAddTorus.IsNonResonantModZ α) (F : C(UnitAddTorus d, ℂ)) :
    Filter.Tendsto
      (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, F (UnitAddTorus.torusMk (n • α)))
      Filter.atTop (nhds (∫ y : UnitAddTorus d, F y)) := by
  have hrange := (UnitAddTorus.tendsto_cesaro_continuousMap_complex_of_isNonResonantModZ hα F).comp
    (Filter.tendsto_add_atTop_nat 1)
  have hratio : Filter.Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℂ) / (N : ℂ)) Filter.atTop (nhds 1) :=
    by
      have h0 : Filter.Tendsto (fun N : ℕ ↦ (1 : ℂ) + (N : ℂ)⁻¹) Filter.atTop (nhds 1) := by
        simpa using tendsto_const_nhds.add tendsto_inv_natCast_complex
      refine h0.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast; field_simp [hN0]
  have h0term : Filter.Tendsto (fun N : ℕ ↦ (N : ℂ)⁻¹ * F (UnitAddTorus.torusMk (0 • α)))
      Filter.atTop (nhds 0) := by
    simpa only [zero_mul] using tendsto_inv_natCast_complex.mul_const
      (F (UnitAddTorus.torusMk (0 • α)))
  have hcomb := (hratio.mul hrange).sub h0term
  rw [one_mul, sub_zero] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN10 : ((N + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [Function.comp_apply, UnitAddTorus.torusMk_nsmul]
  rw [sum_Icc_one_eq_sum_range_succ_sub N (fun n ↦ F (n • UnitAddTorus.torusMk α)), mul_sub]
  push_cast
  field_simp [hN0, hN10]

/-- $1$-indexed Cesàro equidistribution of real continuous observables on `UnitAddTorus d` along
`n ↦ UnitAddTorus.torusMk (n • α)` under `UnitAddTorus.IsNonResonantModZ α`. -/
theorem tendsto_cesaro_Icc_continuousMap_of_isNonResonantModZ {d : Type*} [Fintype d]
    {α : d → ℝ} (hα : UnitAddTorus.IsNonResonantModZ α) (f : C(UnitAddTorus d, ℝ)) :
    Filter.Tendsto
      (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, f (UnitAddTorus.torusMk (n • α)))
      Filter.atTop (nhds (∫ y : UnitAddTorus d, f y)) := by
  let F : C(UnitAddTorus d, ℂ) :=
    ⟨fun y ↦ (f y : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  have hC := (Complex.continuous_re.continuousAt.tendsto).comp
    (tendsto_cesaro_Icc_continuousMap_complex_of_isNonResonantModZ hα F)
  have hInt : (∫ y : UnitAddTorus d, F y).re = ∫ y : UnitAddTorus d, f y := by
    have hofR : (∫ y : UnitAddTorus d, F y) = ((∫ y : UnitAddTorus d, f y : ℝ) : ℂ) :=
      integral_ofReal
    rw [hofR, Complex.ofReal_re]
  rw [hInt] at hC
  refine hC.congr fun N ↦ ?_
  simp only [Function.comp_apply, F, ContinuousMap.coe_mk]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_sum, ← Complex.ofReal_mul,
    Complex.ofReal_re]

/-! ### 2. Periodic Circle Bump Functions and Multidimensional Weyl Equidistribution -/

private noncomputable def periodicRamp (c r δ y : ℝ) : ℝ :=
  max 0 (min 1 ((r + δ - Real.distInt (y - c)) / δ))

private lemma continuous_periodicRamp (c r δ : ℝ) : Continuous (periodicRamp c r δ) := by
  unfold periodicRamp; fun_prop

private lemma periodic_periodicRamp (c r δ : ℝ) : Function.Periodic (periodicRamp c r δ) 1 :=
  fun y ↦ by
    simp only [periodicRamp, show y + 1 - c = (y - c) + ((1 : ℤ) : ℝ) by push_cast; ring,
      Real.distInt_add_intCast]

private lemma periodicRamp_nonneg (c r δ y : ℝ) : 0 ≤ periodicRamp c r δ y := le_max_left _ _

private lemma periodicRamp_le_one (c r δ y : ℝ) : periodicRamp c r δ y ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private lemma periodicRamp_eq_one_of_abs_le {c r δ y : ℝ} (hδ : 0 < δ) (hy : |y - c| ≤ r) :
    periodicRamp c r δ y = 1 := by
  have hd : Real.distInt (y - c) ≤ r := (Real.distInt_le_abs _).trans hy
  have hge : 1 ≤ (r + δ - Real.distInt (y - c)) / δ := (one_le_div hδ).mpr (by linarith)
  simp [periodicRamp, min_eq_left hge]

private lemma mem_Ioo_of_periodicRamp_pos {a b η t : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (hη : 0 < η) (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hpos : 0 < periodicRamp ((a + b) / 2) ((b - a) / 2 - η) (η / 2) t) :
    t ∈ Set.Ioo a b := by
  set c := (a + b) / 2
  set r := (b - a) / 2 - η
  set δ := η / 2
  have hδ : 0 < δ := by positivity
  have hlt : Real.distInt (t - c) < (b - a) / 2 := by
    by_contra! hge
    have hle0 : (r + δ - Real.distInt (t - c)) / δ ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by dsimp [r, δ]; linarith) hδ.le
    have h0 : periodicRamp c r δ t = 0 := max_eq_left ((min_le_right _ _).trans hle0)
    linarith
  obtain ⟨k, hk⟩ := Real.exists_int_distInt_eq (t - c)
  rw [hk] at hlt
  have hk0 : k = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt_k | hgt_k
    · have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt_k
      have hlo : (b - a) / 2 ≤ t - c - (k : ℝ) := by dsimp [c]; linarith
      linarith [le_abs_self (t - c - (k : ℝ))]
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt_k
      have hhi : t - c - (k : ℝ) ≤ -(b - a) / 2 := by dsimp [c]; linarith
      linarith [neg_le_abs (t - c - (k : ℝ))]
  subst hk0
  simp only [Int.cast_zero, sub_zero, abs_lt] at hlt
  exact ⟨by dsimp [c] at hlt; linarith, by dsimp [c] at hlt; linarith⟩

private lemma sub_le_integral_periodicRamp_lo {a b η : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (hη : 0 < η) (hηba : 2 * η < b - a) :
    b - a - 2 * η ≤
      ∫ t in (0 : ℝ)..1, periodicRamp ((a + b) / 2) ((b - a) / 2 - η) (η / 2) t := by
  set c := (a + b) / 2
  set r := (b - a) / 2 - η
  set δ := η / 2
  set φ := periodicRamp c r δ
  have hφ : Continuous φ := continuous_periodicRamp c r δ
  have h1 : 0 ≤ a + η := by linarith
  have h2 : a + η ≤ b - η := by linarith
  have h3 : b - η ≤ 1 := by linarith
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hφ.intervalIntegrable 0 (b - η)) (hφ.intervalIntegrable (b - η) 1),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hφ.intervalIntegrable 0 (a + η)) (hφ.intervalIntegrable (a + η) (b - η))]
  have I1 : 0 ≤ ∫ t in (0 : ℝ)..(a + η), φ t :=
    intervalIntegral.integral_nonneg h1 fun _ _ ↦ periodicRamp_nonneg _ _ _ _
  have I3 : 0 ≤ ∫ t in (b - η)..1, φ t :=
    intervalIntegral.integral_nonneg h3 fun _ _ ↦ periodicRamp_nonneg _ _ _ _
  have I2 : ∫ t in (a + η)..(b - η), φ t = b - a - 2 * η := by
    refine (intervalIntegral.integral_congr (g := fun _ ↦ (1 : ℝ)) ?_).trans
      (by simp; ring)
    rw [Set.uIcc_of_le h2]
    intro t ht
    exact periodicRamp_eq_one_of_abs_le (by positivity)
      (abs_le.mpr ⟨by dsimp [c, r]; linarith [ht.1], by dsimp [c, r]; linarith [ht.2]⟩)
  linarith

private lemma sub_le_integral_periodicRamp_hi {a b δ : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hδ : 0 < δ) :
    b - a ≤ ∫ t in (0 : ℝ)..1, periodicRamp ((a + b) / 2) ((b - a) / 2) δ t := by
  set c := (a + b) / 2
  set r := (b - a) / 2
  set φ := periodicRamp c r δ
  have hφ : Continuous φ := continuous_periodicRamp c r δ
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hφ.intervalIntegrable 0 b) (hφ.intervalIntegrable b 1),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hφ.intervalIntegrable 0 a) (hφ.intervalIntegrable a b)]
  have I1 : 0 ≤ ∫ t in (0 : ℝ)..a, φ t :=
    intervalIntegral.integral_nonneg ha fun _ _ ↦ periodicRamp_nonneg _ _ _ _
  have I3 : 0 ≤ ∫ t in b..1, φ t :=
    intervalIntegral.integral_nonneg hb fun _ _ ↦ periodicRamp_nonneg _ _ _ _
  have I2 : ∫ t in a..b, φ t = b - a := by
    refine (intervalIntegral.integral_congr (g := fun _ ↦ (1 : ℝ)) ?_).trans (by simp)
    rw [Set.uIcc_of_le hab]
    intro t ht
    exact periodicRamp_eq_one_of_abs_le hδ
      (abs_le.mpr ⟨by dsimp [c, r]; linarith [ht.1], by dsimp [c, r]; linarith [ht.2]⟩)
  linarith

private lemma distInt_eq_abs_of_abs_le_half {u : ℝ} (hu : |u| ≤ 1 / 2) : Real.distInt u = |u| := by
  refine le_antisymm (Real.distInt_le_abs u) ?_
  obtain ⟨k, hk⟩ := Real.exists_int_distInt_eq u
  rw [hk]
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
    have htri : |(k : ℝ)| - |u| ≤ |u - (k : ℝ)| := by
      have h := abs_sub_abs_le_abs_sub (k : ℝ) u
      rw [abs_sub_comm] at h
      exact h
    linarith

private lemma integral_periodicRamp_hi_le {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ) :
    ∫ t in (0 : ℝ)..1, periodicRamp ((a + b) / 2) ((b - a) / 2) δ t ≤ (b - a) + 2 * δ := by
  set c := (a + b) / 2
  set r := (b - a) / 2
  set φ := periodicRamp c r δ
  set g := periodicRamp 0 r δ
  have hper : Function.Periodic φ 1 := periodic_periodicRamp c r δ
  have hg : Continuous g := continuous_periodicRamp 0 r δ
  have hshift : ∫ t in (0 : ℝ)..1, φ t = ∫ u in (-1 / 2 : ℝ)..(1 / 2), g u := by
    have hadd := hper.intervalIntegral_add_eq 0 (c - 1 / 2)
    rw [zero_add, show c - 1 / 2 + 1 = c + 1 / 2 by ring] at hadd
    rw [hadd, show c - 1 / 2 = -1 / 2 + c by ring, show c + 1 / 2 = 1 / 2 + c by ring,
      ← intervalIntegral.integral_comp_add_right φ c]
    congr 1; ext u; simp [φ, g, periodicRamp]
  rw [hshift]
  set M : ℝ := min (1 / 2) (r + δ)
  have hr0 : 0 ≤ r := by dsimp [r]; linarith
  have hM_pos : 0 < M := lt_min (by norm_num) (by linarith)
  have hM_le : M ≤ 1 / 2 := min_le_left _ _
  have hM_le_rd : M ≤ r + δ := min_le_right _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable (-1 / 2) M) (hg.intervalIntegrable M (1 / 2)),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable (-1 / 2) (-M)) (hg.intervalIntegrable (-M) M)]
  have hL : ∫ u in (-1 / 2 : ℝ)..(-M), g u = 0 := by
    by_cases hMeq : M = 1 / 2
    · rw [hMeq]; simp [show (-1 / 2 : ℝ) = -(1 / 2) by ring]
    · have hM_lt : M < 1 / 2 := lt_of_le_of_ne hM_le hMeq
      have hMeq_rd : M = r + δ := by
        rcases min_cases (1 / 2 : ℝ) (r + δ) with ⟨h, _⟩ | ⟨h, _⟩
        · exact False.elim (hM_lt.ne h)
        · exact h
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun u hu ↦ ?_,
        intervalIntegral.integral_zero]
      rw [Set.uIcc_of_le (by linarith)] at hu
      have hu_abs : |u| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2, hM_pos]⟩
      have hu_neg : r + δ ≤ |u| := by
        rw [← hMeq_rd]; linarith [neg_le_abs u, hu.2]
      have hle0 : (r + δ - Real.distInt (u - 0)) / δ ≤ 0 := by
        rw [sub_zero, distInt_eq_abs_of_abs_le_half hu_abs]
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
      exact max_eq_left ((min_le_right _ _).trans hle0)
  have hR : ∫ u in M..(1 / 2 : ℝ), g u = 0 := by
    by_cases hMeq : M = 1 / 2
    · rw [hMeq]; simp
    · have hM_lt : M < 1 / 2 := lt_of_le_of_ne hM_le hMeq
      have hMeq_rd : M = r + δ := by
        rcases min_cases (1 / 2 : ℝ) (r + δ) with ⟨h, _⟩ | ⟨h, _⟩
        · exact False.elim (hM_lt.ne h)
        · exact h
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun u hu ↦ ?_,
        intervalIntegral.integral_zero]
      rw [Set.uIcc_of_le hM_le] at hu
      have hu_abs : |u| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hu.1, hM_pos], by linarith [hu.2]⟩
      have hu_pos : r + δ ≤ |u| := by
        rw [← hMeq_rd]; linarith [le_abs_self u, hu.1]
      have hle0 : (r + δ - Real.distInt (u - 0)) / δ ≤ 0 := by
        rw [sub_zero, distInt_eq_abs_of_abs_le_half hu_abs]
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
      exact max_eq_left ((min_le_right _ _).trans hle0)
  have hMid : ∫ u in (-M)..M, g u ≤ 2 * M := by
    calc ∫ u in (-M)..M, g u
        ≤ ∫ u in (-M)..M, (1 : ℝ) := intervalIntegral.integral_mono_on (by linarith)
          (hg.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
          fun u _ ↦ periodicRamp_le_one _ _ _ _
      _ = 2 * M := by simp; ring
  rw [hL, hR, zero_add, add_zero]
  exact hMid.trans (by dsimp [r] at hM_le_rd; linarith)

private noncomputable def liftPeriodicCircle (f : ℝ → ℝ) (hf : Continuous f)
    (hper : Function.Periodic f 1) : C(UnitAddCircle, ℝ) :=
  ⟨hper.lift, continuous_coinduced_dom.mpr hf⟩

private lemma liftPeriodicCircle_coe (f : ℝ → ℝ) (hf : Continuous f)
    (hper : Function.Periodic f 1) (t : ℝ) :
    liftPeriodicCircle f hf hper (t : UnitAddCircle) = f t := rfl

private lemma integral_liftPeriodicCircle (f : ℝ → ℝ) (hf : Continuous f)
    (hper : Function.Periodic f 1) :
    ∫ z : UnitAddCircle, liftPeriodicCircle f hf hper z = ∫ t in (0 : ℝ)..1, f t := by
  rw [← UnitAddCircle.intervalIntegral_preimage 0]
  simp only [zero_add, liftPeriodicCircle_coe]

private lemma integral_prod_continuousMap_unitAddTorus {d : ℕ} (φ : Fin d → C(UnitAddCircle, ℝ)) :
    ∫ z : UnitAddTorus (Fin d), (∏ i : Fin d, φ i (z i)) =
      ∏ i : Fin d, ∫ t : UnitAddCircle, φ i t :=
  MeasureTheory.integral_fintype_prod_volume_eq_prod fun i t ↦ φ i t

private lemma prod_sub_prod_le_sum_sub_kw {d : ℕ} {a b : Fin d → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, a i ≤ b i) (hb : ∀ i, b i ≤ 1) :
    ∏ i : Fin d, b i - ∏ i : Fin d, a i ≤ ∑ i : Fin d, (b i - a i) := by
  have hind : ∀ s : Finset (Fin d),
      (∀ i ∈ s, 0 ≤ a i) → (∀ i ∈ s, a i ≤ b i) → (∀ i ∈ s, b i ≤ 1) →
      ∏ i ∈ s, b i - ∏ i ∈ s, a i ≤ ∑ i ∈ s, (b i - a i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intros; simp
    | @insert i s hi ih =>
      intro ha' hab' hb'
      rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
      have ha_s := fun j hj ↦ ha' j (Finset.mem_insert_of_mem hj)
      have hab_s := fun j hj ↦ hab' j (Finset.mem_insert_of_mem hj)
      have hb_s := fun j hj ↦ hb' j (Finset.mem_insert_of_mem hj)
      nlinarith [Finset.prod_le_one₀ (fun j hj ↦ (ha_s j hj).trans (hab_s j hj)) hb_s,
        Finset.prod_le_prod₀ ha_s hab_s, ha' i (Finset.mem_insert_self i s),
        hab' i (Finset.mem_insert_self i s), hb' i (Finset.mem_insert_self i s), ih ha_s hab_s hb_s]
  exact hind Finset.univ (fun i _ ↦ ha i) (fun i _ ↦ hab i) (fun i _ ↦ hb i)

private lemma torusMk_fract_nsmul {d : ℕ} (θ : Fin d → ℝ) (n : ℕ) :
    UnitAddTorus.torusMk (fun i : Fin d ↦ Int.fract ((n : ℝ) * θ i)) =
      UnitAddTorus.torusMk (n • θ) := by
  ext i
  change ((Int.fract ((n : ℝ) * θ i) : ℝ) : UnitAddCircle) = (((n • θ) i : ℝ) : UnitAddCircle)
  have hm : (((⌊(n : ℝ) * θ i⌋ : ℤ) : ℝ) : UnitAddCircle) = 0 := by
    rw [← mul_one (⌊(n : ℝ) * θ i⌋ : ℝ), ← zsmul_eq_mul, AddCircle.coe_zsmul,
      AddCircle.coe_period, smul_zero]
  rw [Pi.smul_apply, nsmul_eq_mul, Int.fract, AddCircle.coe_sub, hm, sub_zero]

/-- **Multidimensional Weyl equidistribution (non-resonant modulo `ℤ` form)**: if
$\theta \in \mathbb{R}^d$ satisfies `UnitAddTorus.IsNonResonantModZ`, then the fractional-part
sequence $n \mapsto (\{n \theta_0\}, \dots, \{n \theta_{d-1}\})$ is uniformly distributed in
$[0, 1]^d$. -/
theorem isUniformlyDistributedCube_fract_mul_of_isNonResonantModZ {d : ℕ} {θ : Fin d → ℝ}
    (hθ : UnitAddTorus.IsNonResonantModZ θ) :
    IsUniformlyDistributedCube (fun n i ↦ Int.fract ((n : ℝ) * θ i)) := by
  classical
  rw [isUniformlyDistributedCube_iff_openBox]
  let ω : ℕ → Fin d → ℝ := fun n i ↦ Int.fract ((n : ℝ) * θ i)
  intro x hx y hy hxy
  have hx0 (i : Fin d) : 0 ≤ x i := hx.1 i
  have hy1 (i : Fin d) : y i ≤ 1 := hy.2 i
  by_cases hstrict : ∀ i, x i < y i
  · let openBox : Set (Fin d → ℝ) := Set.pi Set.univ fun i ↦ Set.Ioo (x i) (y i)
    have hV : volume.real (axisBox x y) = ∏ i : Fin d, (y i - x i) := volume_real_axisBox hxy
    rw [Metric.tendsto_atTop]
    intro ε hε
    let S : Finset ℝ := insert (ε / (4 * ((d : ℝ) + 1)))
      (Finset.univ.image fun i : Fin d ↦ (y i - x i) / 4)
    let η : ℝ := S.min' (Finset.insert_nonempty _ _)
    have hη_pos : 0 < η := (Finset.lt_min'_iff S _).mpr fun r hr ↦ by
      rcases Finset.mem_insert.mp hr with rfl | hr
      · positivity
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr; linarith [hstrict i]
    have hη_width (i : Fin d) : 2 * η < y i - x i := by
      have hle := Finset.min'_le S _
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
      dsimp only [η]; linarith [hstrict i]
    have hdη : (d : ℝ) * (2 * η) < ε / 2 := by
      have hden : (0 : ℝ) < 4 * ((d : ℝ) + 1) := by positivity
      have hle := Finset.min'_le S _ (Finset.mem_insert_self _ _)
      have hmul : (d : ℝ) * (2 * η) ≤ (d : ℝ) * (2 * (ε / (4 * ((d : ℝ) + 1)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle zero_le_two) (Nat.cast_nonneg d)
      refine hmul.trans_lt ?_
      have hlt : (d : ℝ) < (d : ℝ) + 1 := lt_add_one _
      have heq : ((d : ℝ) + 1) * (2 * (ε / (4 * ((d : ℝ) + 1)))) = ε / 2 := by
        field_simp [hden.ne']; ring
      linarith [mul_lt_mul_of_pos_right hlt (by positivity : 0 < 2 * (ε / (4 * ((d : ℝ) + 1))))]
    let φ_lo (i : Fin d) : C(UnitAddCircle, ℝ) :=
      liftPeriodicCircle (periodicRamp ((x i + y i) / 2) ((y i - x i) / 2 - η) (η / 2))
        (continuous_periodicRamp _ _ _) (periodic_periodicRamp _ _ _)
    let F_lo : C(UnitAddTorus (Fin d), ℝ) :=
      ⟨fun z ↦ ∏ i : Fin d, φ_lo i (z i), by fun_prop⟩
    have hFlo_le_ind (n : ℕ) :
        F_lo (UnitAddTorus.torusMk (n • θ)) ≤ if ω n ∈ openBox then (1 : ℝ) else 0 := by
      rw [← torusMk_fract_nsmul]
      change (∏ i : Fin d, periodicRamp ((x i + y i) / 2) ((y i - x i) / 2 - η) (η / 2)
        (ω n i)) ≤ _
      by_cases hmem : ω n ∈ openBox
      · simp only [hmem, ↓reduceIte]
        exact Finset.prod_le_one₀ (fun i _ ↦ periodicRamp_nonneg _ _ _ _)
          (fun i _ ↦ periodicRamp_le_one _ _ _ _)
      · simp only [hmem, ↓reduceIte]
        simp only [openBox, Set.mem_pi, Set.mem_univ, true_implies] at hmem
        push Not at hmem
        obtain ⟨i₀, hi₀⟩ := hmem
        have hzero : periodicRamp ((x i₀ + y i₀) / 2) ((y i₀ - x i₀) / 2 - η) (η / 2)
            (ω n i₀) = 0 := by
          by_contra hne
          have hpos : 0 < periodicRamp ((x i₀ + y i₀) / 2) ((y i₀ - x i₀) / 2 - η) (η / 2)
              (ω n i₀) :=
            lt_of_le_of_ne (periodicRamp_nonneg _ _ _ _) (Ne.symm hne)
          exact hi₀ (mem_Ioo_of_periodicRamp_pos (hx0 i₀) (hy1 i₀) hη_pos
            (Int.fract_nonneg _) (Int.fract_lt_one _) hpos)
        exact (Finset.prod_eq_zero (Finset.mem_univ i₀) hzero).le
    have hInt_lo : volume.real (axisBox x y) - ε / 2 < ∫ z : UnitAddTorus (Fin d), F_lo z := by
      have hFint : ∫ z : UnitAddTorus (Fin d), F_lo z =
          ∏ i : Fin d, ∫ t in (0 : ℝ)..1,
            periodicRamp ((x i + y i) / 2) ((y i - x i) / 2 - η) (η / 2) t := by
        change ∫ z : UnitAddTorus (Fin d), (∏ i : Fin d, φ_lo i (z i)) = _
        rw [integral_prod_continuousMap_unitAddTorus]
        exact Finset.prod_congr rfl fun i _ ↦ integral_liftPeriodicCircle _ _ _
      have h1d (i : Fin d) : (y i - x i) - 2 * η ≤
          ∫ t in (0 : ℝ)..1, periodicRamp ((x i + y i) / 2) ((y i - x i) / 2 - η) (η / 2) t :=
        sub_le_integral_periodicRamp_lo (hx0 i) (hy1 i) hη_pos (hη_width i)
      have h1d_ub (i : Fin d) :
          ∫ t in (0 : ℝ)..1, periodicRamp ((x i + y i) / 2) ((y i - x i) / 2 - η) (η / 2) t ≤
            y i - x i := by
        have hle_ind : ∀ t ∈ Set.Icc (0 : ℝ) 1,
            periodicRamp ((x i + y i) / 2) ((y i - x i) / 2 - η) (η / 2) t ≤
              (Set.Ioo (x i) (y i)).indicator (fun _ ↦ (1 : ℝ)) t := by
          intro t ht
          by_cases hmem : t ∈ Set.Ioo (x i) (y i)
          · rw [Set.indicator_of_mem hmem]; exact periodicRamp_le_one _ _ _ _
          · rw [Set.indicator_of_notMem hmem]
            rcases eq_or_lt_of_le ht.2 with rfl | ht1
            · have hle0 : ((y i - x i) / 2 - η + η / 2 -
                  Real.distInt (1 - (x i + y i) / 2)) / (η / 2) ≤ 0 := by
                have hdist : (y i - x i) / 2 ≤ Real.distInt (1 - (x i + y i) / 2) := by
                  obtain ⟨k, hk⟩ := Real.exists_int_distInt_eq (1 - (x i + y i) / 2)
                  rw [hk]
                  rcases le_or_gt k 0 with hk0 | hk1
                  · have hkr : (k : ℝ) ≤ 0 := by exact_mod_cast hk0
                    have hlo : (y i - x i) / 2 ≤ 1 - (x i + y i) / 2 - (k : ℝ) := by
                      linarith [hx0 i, hy1 i]
                    exact hlo.trans (le_abs_self _)
                  · have hkr : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
                    have hhi : 1 - (x i + y i) / 2 - (k : ℝ) ≤ -(y i - x i) / 2 := by
                      linarith [hx0 i, hy1 i]
                    exact (by linarith : (y i - x i) / 2 ≤ -(1 - (x i + y i) / 2 - (k : ℝ))).trans
                      (neg_le_abs _)
                exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
              exact (max_eq_left ((min_le_right _ _).trans hle0)).le
            · by_contra! hpos
              exact hmem (mem_Ioo_of_periodicRamp_pos (hx0 i) (hy1 i) hη_pos
                ht.1 ht1 hpos)
        have hsub : Set.Ioo (x i) (y i) ⊆ Set.Ioc (0 : ℝ) 1 :=
          fun _ ht ↦ ⟨(hx0 i).trans_lt ht.1, ht.2.le.trans (hy1 i)⟩
        calc ∫ t in (0 : ℝ)..1, periodicRamp ((x i + y i) / 2) ((y i - x i) / 2 - η) (η / 2) t
            ≤ ∫ t in (0 : ℝ)..1, (Set.Ioo (x i) (y i)).indicator (fun _ ↦ (1 : ℝ)) t := by
              refine intervalIntegral.integral_mono_on zero_le_one
                ((continuous_periodicRamp _ _ _).intervalIntegrable _ _) ?_ hle_ind
              rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
              exact (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).indicator
                measurableSet_Ioo
          _ = y i - x i := by
              rw [intervalIntegral.integral_of_le zero_le_one,
                setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr hsub,
                setIntegral_const, smul_eq_mul, mul_one, measureReal_def, Real.volume_Ioo,
                ENNReal.toReal_ofReal (sub_nonneg.mpr (hxy i))]
      have hdiff := prod_sub_prod_le_sum_sub_kw
        (a := fun i ↦ ∫ t in (0 : ℝ)..1,
          periodicRamp ((x i + y i) / 2) ((y i - x i) / 2 - η) (η / 2) t)
        (b := fun i ↦ y i - x i)
        (fun i ↦ by linarith [h1d i, hη_width i])
        h1d_ub
        (fun i ↦ by linarith [hx0 i, hy1 i])
      have hsum_le : ∑ i : Fin d, ((y i - x i) - ∫ t in (0 : ℝ)..1,
            periodicRamp ((x i + y i) / 2) ((y i - x i) / 2 - η) (η / 2) t) ≤
          (d : ℝ) * (2 * η) := calc
        ∑ i : Fin d, ((y i - x i) - ∫ t in (0 : ℝ)..1,
            periodicRamp ((x i + y i) / 2) ((y i - x i) / 2 - η) (η / 2) t)
          ≤ ∑ _ : Fin d, (2 * η) := Finset.sum_le_sum fun i _ ↦ by linarith [h1d i]
        _ = (d : ℝ) * (2 * η) := by simp [nsmul_eq_mul]
      rw [hV, hFint]; linarith
    let δ : ℝ := ε / (4 * ((d : ℝ) + 1))
    have hδ_pos : 0 < δ := by positivity
    have hdδ : (d : ℝ) * (2 * δ) < ε / 2 := by
      have hden : (0 : ℝ) < 4 * ((d : ℝ) + 1) := by positivity
      have hlt : (d : ℝ) < (d : ℝ) + 1 := lt_add_one _
      have heq : ((d : ℝ) + 1) * (2 * δ) = ε / 2 := by dsimp [δ]; field_simp [hden.ne']; ring
      linarith [mul_lt_mul_of_pos_right hlt (by positivity : 0 < 2 * δ)]
    let φ_hi (i : Fin d) : C(UnitAddCircle, ℝ) :=
      liftPeriodicCircle (periodicRamp ((x i + y i) / 2) ((y i - x i) / 2) δ)
        (continuous_periodicRamp _ _ _) (periodic_periodicRamp _ _ _)
    let F_hi : C(UnitAddTorus (Fin d), ℝ) :=
      ⟨fun z ↦ ∏ i : Fin d, φ_hi i (z i), by fun_prop⟩
    have hind_le_Fhi (n : ℕ) :
        (if ω n ∈ openBox then (1 : ℝ) else 0) ≤ F_hi (UnitAddTorus.torusMk (n • θ)) := by
      rw [← torusMk_fract_nsmul]
      change _ ≤ ∏ i : Fin d, periodicRamp ((x i + y i) / 2) ((y i - x i) / 2) δ (ω n i)
      by_cases hmem : ω n ∈ openBox
      · simp only [hmem, ↓reduceIte]
        refine (Finset.prod_eq_one fun i _ ↦ ?_).ge
        have hi := hmem i (Set.mem_univ i)
        exact periodicRamp_eq_one_of_abs_le hδ_pos
          (abs_le.mpr ⟨by linarith [hi.1], by linarith [hi.2]⟩)
      · simp only [hmem, ↓reduceIte]
        exact Finset.prod_nonneg fun i _ ↦ periodicRamp_nonneg _ _ _ _
    have hInt_hi : ∫ z : UnitAddTorus (Fin d), F_hi z < volume.real (axisBox x y) + ε / 2 := by
      have hFint : ∫ z : UnitAddTorus (Fin d), F_hi z =
          ∏ i : Fin d, ∫ t in (0 : ℝ)..1,
            periodicRamp ((x i + y i) / 2) ((y i - x i) / 2) δ t := by
        change ∫ z : UnitAddTorus (Fin d), (∏ i : Fin d, φ_hi i (z i)) = _
        rw [integral_prod_continuousMap_unitAddTorus]
        exact Finset.prod_congr rfl fun i _ ↦ integral_liftPeriodicCircle _ _ _
      have h1d_lb (i : Fin d) :
          y i - x i ≤ ∫ t in (0 : ℝ)..1, periodicRamp ((x i + y i) / 2) ((y i - x i) / 2) δ t :=
        sub_le_integral_periodicRamp_hi (hx0 i) (hxy i) (hy1 i) hδ_pos
      have h1d_ub (i : Fin d) :
          ∫ t in (0 : ℝ)..1, periodicRamp ((x i + y i) / 2) ((y i - x i) / 2) δ t ≤
            (y i - x i) + 2 * δ :=
        integral_periodicRamp_hi_le (hxy i) hδ_pos
      have h1d_le1 (i : Fin d) :
          ∫ t in (0 : ℝ)..1, periodicRamp ((x i + y i) / 2) ((y i - x i) / 2) δ t ≤ 1 := by
        calc ∫ t in (0 : ℝ)..1, periodicRamp ((x i + y i) / 2) ((y i - x i) / 2) δ t
            ≤ ∫ t in (0 : ℝ)..1, (1 : ℝ) := intervalIntegral.integral_mono_on zero_le_one
              ((continuous_periodicRamp _ _ _).intervalIntegrable _ _)
              (continuous_const.intervalIntegrable _ _) fun t _ ↦ periodicRamp_le_one _ _ _ _
          _ = 1 := by simp
      have hdiff := prod_sub_prod_le_sum_sub_kw
        (a := fun i ↦ y i - x i)
        (b := fun i ↦ ∫ t in (0 : ℝ)..1, periodicRamp ((x i + y i) / 2) ((y i - x i) / 2) δ t)
        (fun i ↦ sub_nonneg.mpr (hxy i))
        h1d_lb
        h1d_le1
      have hsum_le : ∑ i : Fin d, ((∫ t in (0 : ℝ)..1,
            periodicRamp ((x i + y i) / 2) ((y i - x i) / 2) δ t) - (y i - x i)) ≤
          (d : ℝ) * (2 * δ) := calc
        ∑ i : Fin d, ((∫ t in (0 : ℝ)..1,
            periodicRamp ((x i + y i) / 2) ((y i - x i) / 2) δ t) - (y i - x i))
          ≤ ∑ _ : Fin d, (2 * δ) := Finset.sum_le_sum fun i _ ↦ by linarith [h1d_ub i]
        _ = (d : ℝ) * (2 * δ) := by simp [nsmul_eq_mul]
      rw [hV, hFint]; linarith
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp
      (tendsto_cesaro_Icc_continuousMap_of_isNonResonantModZ hθ F_lo) (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp
      (tendsto_cesaro_Icc_continuousMap_of_isNonResonantModZ hθ F_hi) (ε / 2) (half_pos hε)
    refine ⟨max (max N₁ N₂) 1, fun N hN ↦ ?_⟩
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (le_max_right (max N₁ N₂) 1).trans hN
    have h1 := hN₁ N ((le_max_left N₁ N₂).trans ((le_max_left _ 1).trans hN))
    have h2 := hN₂ N ((le_max_right N₁ N₂).trans ((le_max_left _ 1).trans hN))
    rw [Real.dist_eq] at h1 h2 ⊢
    have hfreq_eq : ((Finset.Icc 1 N).filter fun j ↦ ω j ∈ openBox).card / (N : ℝ) =
        (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, if ω n ∈ openBox then (1 : ℝ) else 0 := by
      rw [Finset.card_filter, Nat.cast_sum, inv_mul_eq_div]
      congr 1; exact Finset.sum_congr rfl fun n _ ↦ by by_cases h : ω n ∈ openBox <;> simp [h]
    have hlo_avg : (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, F_lo (UnitAddTorus.torusMk (n • θ)) ≤
        ((Finset.Icc 1 N).filter fun j ↦ ω j ∈ openBox).card / (N : ℝ) := by
      rw [hfreq_eq]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ hFlo_le_ind n)
        (inv_nonneg.mpr hNpos.le)
    have hhi_avg : ((Finset.Icc 1 N).filter fun j ↦ ω j ∈ openBox).card / (N : ℝ) ≤
        (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, F_hi (UnitAddTorus.torusMk (n • θ)) := by
      rw [hfreq_eq]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ hind_le_Fhi n)
        (inv_nonneg.mpr hNpos.le)
    exact abs_lt.mpr ⟨by linarith [(abs_lt.mp h1).1], by linarith [(abs_lt.mp h2).2]⟩
  · push Not at hstrict
    obtain ⟨i₀, hi₀⟩ := hstrict
    have hempty : (Set.pi Set.univ fun i ↦ Set.Ioo (x i) (y i)) = ∅ := by
      ext z; simp only [Set.mem_pi, Set.mem_univ, Set.mem_Ioo, true_implies,
        Set.mem_empty_iff_false, iff_false]
      intro hz; linarith [(hz i₀).1, (hz i₀).2]
    rw [volume_real_axisBox hxy, Finset.prod_eq_zero (Finset.mem_univ i₀) (by linarith [hxy i₀])]
    simp_rw [hempty]
    simp only [Set.mem_empty_iff_false, Finset.filter_false, Finset.card_empty, Nat.cast_zero,
      zero_div]
    exact tendsto_const_nhds

/-! ### 3. Weyl Integration from Cube Uniform Distribution and the Converse -/

private lemma integral_unitAddTorus_eq_setIntegral_unitCube {d : ℕ}
    (f : C(UnitAddTorus (Fin d), ℝ)) :
    ∫ y : UnitAddTorus (Fin d), f y = ∫ x in unitCube d, f (UnitAddTorus.torusMk x) := by
  have hvol_eq : (volume : Measure (UnitAddTorus (Fin d))) =
      Measure.pi fun _ ↦ AddCircle.haarAddCircle :=
    TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle
  have hpre := UnitAddTorus.integral_preimage (d := Fin d) f 0
  have hIoc : (volume.restrict (unitCube d)) =
      volume.restrict {x : Fin d → ℝ | ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1} := by
    rw [show {x : Fin d → ℝ | ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1} =
        Set.pi Set.univ fun _ : Fin d ↦ Set.Ioc (0 : ℝ) 1 by ext x; simp]
    rw [unitCube_def, volume_pi, Measure.restrict_pi_pi, Measure.restrict_pi_pi]
    exact congrArg Measure.pi <| funext fun _ ↦ Measure.restrict_congr_set Ico_ae_eq_Ioc
  rw [hIoc]
  simp only [Pi.zero_apply, zero_add] at hpre
  change ∫ y : UnitAddTorus (Fin d), f y =
    ∫ x in {x : Fin d → ℝ | ∀ i : Fin d, x i ∈ Set.Ioc (0 : ℝ) 1},
      f (fun i ↦ (x i : UnitAddCircle))
  convert hpre using 1
  rw [hvol_eq]
  rfl

/-- **Weyl integration on `UnitAddTorus (Fin d)`** from uniform distribution in $[0, 1]^d$: if
$\omega : \mathbb{N} \to \mathbb{R}^d$ is uniformly distributed in $[0, 1]^d$, then for every real
continuous observable $f \in C(\mathbb{T}^d, \mathbb{R})$, the $1$-indexed Cesàro averages along
$\mathrm{torusMk}(\omega_n)$ converge to $\int_{\mathbb{T}^d} f$. -/
theorem tendsto_cesaro_Icc_continuousMap_of_isUniformlyDistributedCube {d : ℕ}
    {ω : ℕ → Fin d → ℝ} (hω : IsUniformlyDistributedCube ω) (f : C(UnitAddTorus (Fin d), ℝ)) :
    Filter.Tendsto
      (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, f (UnitAddTorus.torusMk (ω n)))
      Filter.atTop (nhds (∫ y : UnitAddTorus (Fin d), f y)) := by
  classical
  let F : (Fin d → ℝ) → ℝ := fun x ↦ f (UnitAddTorus.torusMk x)
  have hF_cont : Continuous F := f.continuous.comp UnitAddTorus.continuous_torusMk
  have huc : UniformContinuousOn F (Set.Icc (0 : Fin d → ℝ) 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hF_cont.continuousOn
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 4) (by positivity)
  obtain ⟨M, hM_gt⟩ := exists_nat_gt (1 / δ)
  have hM1 : 1 ≤ M := by
    by_contra h
    obtain rfl : M = 0 := by omega
    linarith [show (0 : ℝ) < 1 / δ by positivity]
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
  have hinvM_lt : 1 / (M : ℝ) < δ := (div_lt_iff₀ hMpos).mpr
    (by have := mul_lt_mul_of_pos_right hM_gt hδ_pos; rw [div_mul_cancel₀ _ hδ_pos.ne'] at this
        linarith)
  let c (g : Fin d → Fin M) : Fin d → ℝ := fun i ↦ ((g i : ℕ) : ℝ) / (M : ℝ)
  let d' (g : Fin d → Fin M) : Fin d → ℝ := fun i ↦ (((g i : ℕ) + 1 : ℕ) : ℝ) / (M : ℝ)
  let B (g : Fin d → Fin M) : Set (Fin d → ℝ) := axisBox (c g) (d' g)
  have hc_mem (g : Fin d → Fin M) : c g ∈ Set.Icc (0 : Fin d → ℝ) 1 :=
    ⟨fun _ ↦ div_nonneg (Nat.cast_nonneg _) hMpos.le,
     fun i ↦ (div_le_one hMpos).mpr (by exact_mod_cast (g i).isLt.le)⟩
  have hd_mem (g : Fin d → Fin M) : d' g ∈ Set.Icc (0 : Fin d → ℝ) 1 :=
    ⟨fun _ ↦ div_nonneg (Nat.cast_nonneg _) hMpos.le,
     fun i ↦ (div_le_one hMpos).mpr (by exact_mod_cast Nat.succ_le_of_lt (g i).isLt)⟩
  have hcd (g : Fin d → Fin M) (i : Fin d) : c g i ≤ d' g i :=
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ _) hMpos.le
  have hB_sub (g : Fin d → Fin M) : B g ⊆ unitCube d := fun z hz ↦ mem_unitCube.mpr fun i ↦ by
    have hzi := mem_axisBox.mp hz i
    exact ⟨(hc_mem g).1 i |>.trans hzi.1, hzi.2.trans_le ((hd_mem g).2 i)⟩
  have hB_cover : ∀ z ∈ unitCube d, ∃ g : Fin d → Fin M, z ∈ B g := fun z hz ↦ by
    have hzm (i : Fin d) : ⌊z i * (M : ℝ)⌋₊ < M :=
      (Nat.floor_lt (mul_nonneg (mem_unitCube.mp hz i).1 hMpos.le)).mpr
        (by nlinarith [(mem_unitCube.mp hz i).2])
    refine ⟨fun i ↦ ⟨⌊z i * (M : ℝ)⌋₊, hzm i⟩, mem_axisBox.mpr fun i ↦ ?_⟩
    dsimp only [c, d']
    rw [Set.mem_Ico, div_le_iff₀ hMpos, lt_div_iff₀ hMpos]
    exact ⟨Nat.floor_le (mul_nonneg (mem_unitCube.mp hz i).1 hMpos.le),
      by push_cast; exact Nat.lt_floor_add_one _⟩
  have hB_disj : ∀ g₁ g₂ : Fin d → Fin M, g₁ ≠ g₂ → Disjoint (B g₁) (B g₂) := by
    intro g₁ g₂ hne
    rw [Set.disjoint_left]
    intro z hz1 hz2
    apply hne; ext i
    have h1 := mem_axisBox.mp hz1 i; have h2 := mem_axisBox.mp hz2 i
    have hlt1 : (g₁ i : ℕ) < (g₂ i : ℕ) + 1 := by
      exact_mod_cast (show ((g₁ i : ℕ) : ℝ) < (((g₂ i : ℕ) + 1 : ℕ) : ℝ) by
        have := (div_le_iff₀ hMpos).mp h1.1
        have := (lt_div_iff₀ hMpos).mp h2.2
        linarith)
    have hlt2 : (g₂ i : ℕ) < (g₁ i : ℕ) + 1 := by
      exact_mod_cast (show ((g₂ i : ℕ) : ℝ) < (((g₁ i : ℕ) + 1 : ℕ) : ℝ) by
        have := (div_le_iff₀ hMpos).mp h2.1
        have := (lt_div_iff₀ hMpos).mp h1.2
        linarith)
    omega
  have hB_approx : ∀ g : Fin d → Fin M, ∀ z ∈ B g, |F z - F (c g)| < ε / 4 := by
    intro g z hz
    have hz_Icc : z ∈ Set.Icc (0 : Fin d → ℝ) 1 :=
      ⟨fun i ↦ (mem_unitCube.mp (hB_sub g hz) i).1,
       fun i ↦ (mem_unitCube.mp (hB_sub g hz) i).2.le⟩
    have hdist : dist z (c g) < δ := by
      rw [dist_pi_lt_iff hδ_pos]
      intro i
      have hzi := mem_axisBox.mp hz i
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hzi.1)]
      have hsub : d' g i - c g i = 1 / (M : ℝ) := by
        dsimp [c, d']; push_cast; rw [← sub_div]; ring_nf
      linarith [hzi.2]
    rw [← Real.dist_eq]
    exact hδ_uc z hz_Icc (c g) (hc_mem g) hdist
  let s (x : Fin d → ℝ) : ℝ := ∑ g : Fin d → Fin M, (B g).indicator (fun _ ↦ F (c g)) x
  have hs_eq : ∀ z ∈ unitCube d, ∃ g : Fin d → Fin M, z ∈ B g ∧ s z = F (c g) := by
    intro z hz
    obtain ⟨g₀, hg₀⟩ := hB_cover z hz
    refine ⟨g₀, hg₀, ?_⟩
    dsimp [s]
    rw [Finset.sum_eq_single g₀ (fun g _ hne ↦
      Set.indicator_of_notMem (fun hmem ↦ Set.disjoint_left.mp (hB_disj g g₀ hne) hmem hg₀) _)
      (fun h ↦ (h (Finset.mem_univ g₀)).elim), Set.indicator_of_mem hg₀]
  have hs_out : ∀ z ∉ unitCube d, s z = 0 := fun z hz ↦ by
    dsimp [s]
    exact Finset.sum_eq_zero fun g _ ↦ Set.indicator_of_notMem (fun hmem ↦ hz (hB_sub g hmem)) _
  have hs_int : ∫ x in unitCube d, s x = ∑ g : Fin d → Fin M, F (c g) * volume.real (B g) := by
    have hint_g (g : Fin d → Fin M) :
        IntegrableOn ((B g).indicator (fun _ ↦ F (c g))) (unitCube d) volume :=
      (integrableOn_const (hs := by rw [volume_unitCube]; simp)).indicator
        (measurableSet_axisBox _ _)
    change ∫ x in unitCube d, (∑ g : Fin d → Fin M, (B g).indicator (fun _ ↦ F (c g)) x) = _
    rw [integral_finsetSum _ fun g _ ↦ hint_g g]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [setIntegral_indicator (measurableSet_axisBox _ _), Set.inter_eq_right.mpr (hB_sub g),
      setIntegral_const, smul_eq_mul, mul_comm]
  have hF_int : IntegrableOn F (unitCube d) volume :=
    hF_cont.continuousOn.integrableOn_Icc.mono_set fun x hx ↦
      ⟨fun i ↦ (mem_unitCube.mp hx i).1, fun i ↦ (mem_unitCube.mp hx i).2.le⟩
  have hs_int_unit : IntegrableOn s (unitCube d) volume :=
    integrable_finsetSum _ fun g _ ↦
      (integrableOn_const (hs := by rw [volume_unitCube]; simp)).indicator
        (measurableSet_axisBox _ _)
  have hInt_diff :
      |(∫ y : UnitAddTorus (Fin d), f y) - ∑ g : Fin d → Fin M, F (c g) * volume.real (B g)| ≤
        ε / 4 := by
    have hsub : (∫ x in unitCube d, F x) - ∫ x in unitCube d, s x =
        ∫ x in unitCube d, (F x - s x) := (integral_sub hF_int hs_int_unit).symm
    rw [integral_unitAddTorus_eq_setIntegral_unitCube, ← hs_int, hsub]
    refine (norm_integral_le_integral_norm (fun x ↦ F x - s x)).trans ?_
    have hbound : ∫ x in unitCube d, ‖F x - s x‖ ≤ ∫ _ in unitCube d, (ε / 4 : ℝ) := by
      refine setIntegral_mono_on ((hF_int.sub hs_int_unit).norm)
        (integrableOn_const (hs := by rw [volume_unitCube]; simp)) (measurableSet_unitCube d) ?_
      intro x hx
      obtain ⟨g, hxg, hsg⟩ := hs_eq x hx
      rw [Real.norm_eq_abs, hsg]
      exact (hB_approx g x hxg).le
    refine hbound.trans_eq ?_
    simp [volume_real_unitCube]
  have hfreq_lim : Filter.Tendsto
      (fun N : ℕ ↦ ∑ g : Fin d → Fin M,
        F (c g) * (((Finset.Icc 1 N).filter fun j ↦ ω j ∈ B g).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds (∑ g : Fin d → Fin M, F (c g) * volume.real (B g))) := by
    refine tendsto_finsetSum Finset.univ fun g _ ↦ ?_
    simp_rw [mul_div_assoc]
    exact (hω (c g) (hc_mem g) (d' g) (hd_mem g) (hcd g)).const_mul (F (c g))
  have hcube_lim : Filter.Tendsto
      (fun N : ℕ ↦ 1 - (((Finset.Icc 1 N).filter fun j ↦ ω j ∈ unitCube d).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds 0) := by
    have h1 := hω 0 ⟨le_rfl, fun _ ↦ zero_le_one⟩ 1 ⟨fun _ ↦ zero_le_one, le_rfl⟩
      (fun _ ↦ zero_le_one)
    rw [show axisBox (0 : Fin d → ℝ) 1 = unitCube d by ext z; simp [mem_axisBox, mem_unitCube],
      volume_real_unitCube] at h1
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h1
  let K : ℝ := ‖f‖ + 1
  have hK_pos : 0 < K := by positivity
  have hf_le (z : UnitAddTorus (Fin d)) : |f z| ≤ K := by
    have := f.norm_coe_le_norm z
    rw [Real.norm_eq_abs] at this
    linarith
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hfreq_lim (ε / 4) (by positivity)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hcube_lim (ε / (4 * K)) (by positivity)
  refine ⟨max (max N₁ N₂) 1, fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := (le_max_right _ 1).trans hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have h1 := hN₁ N ((le_max_left N₁ N₂).trans ((le_max_left _ 1).trans hN))
  have h2 := hN₂ N ((le_max_right N₁ N₂).trans ((le_max_left _ 1).trans hN))
  rw [Real.dist_eq] at h1 h2 ⊢
  have hsum_s : (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, s (ω n) =
      ∑ g : Fin d → Fin M,
        F (c g) * (((Finset.Icc 1 N).filter fun j ↦ ω j ∈ B g).card : ℝ) / (N : ℝ) := by
    dsimp [s]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    have hind : ∑ n ∈ Finset.Icc 1 N, (B g).indicator (fun _ ↦ F (c g)) (ω n) =
        (((Finset.Icc 1 N).filter fun j ↦ ω j ∈ B g).card : ℝ) * F (c g) := by
      rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      by_cases hn : ω n ∈ B g <;> simp [hn]
    rw [hind]; ring
  have hcomp_card :
      (((Finset.Icc 1 N).filter fun j ↦ ω j ∉ unitCube d).card : ℝ) / (N : ℝ) =
        1 - (((Finset.Icc 1 N).filter fun j ↦ ω j ∈ unitCube d).card : ℝ) / (N : ℝ) := by
    have hcompN : ((Finset.Icc 1 N).filter fun j ↦ ω j ∈ unitCube d).card +
        ((Finset.Icc 1 N).filter fun j ↦ ω j ∉ unitCube d).card = N := by
      simpa [Nat.card_Icc] using Finset.card_filter_add_card_filter_not
        (s := Finset.Icc 1 N) (p := fun j ↦ ω j ∈ unitCube d)
    have hcompR : (((Finset.Icc 1 N).filter fun j ↦ ω j ∈ unitCube d).card : ℝ) +
        (((Finset.Icc 1 N).filter fun j ↦ ω j ∉ unitCube d).card : ℝ) = (N : ℝ) := by
      exact_mod_cast hcompN
    field_simp [hNpos.ne']; linarith
  have hdiff_avg :
      |(N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, F (ω n) - (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, s (ω n)| ≤
        ε / 4 + ε / 4 := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (inv_nonneg.mpr hNpos.le)]
    have hsplit : ∑ n ∈ Finset.Icc 1 N, (F (ω n) - s (ω n)) =
        (∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ ω n ∈ unitCube d), (F (ω n) - s (ω n))) +
          ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ ω n ∉ unitCube d), (F (ω n) - s (ω n)) :=
      (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) (fun n ↦ ω n ∈ unitCube d)
        (fun n ↦ F (ω n) - s (ω n))).symm
    have h_in : |∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ ω n ∈ unitCube d),
        (F (ω n) - s (ω n))| ≤ (N : ℝ) * (ε / 4) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ ω n ∈ unitCube d), |F (ω n) - s (ω n)|
          ≤ ∑ _ ∈ (Finset.Icc 1 N).filter (fun n ↦ ω n ∈ unitCube d), (ε / 4 : ℝ) := by
            refine Finset.sum_le_sum fun n hn ↦ ?_
            obtain ⟨g, hng, hsg⟩ := hs_eq (ω n) (Finset.mem_filter.mp hn).2
            rw [hsg]; exact (hB_approx g (ω n) hng).le
        _ ≤ (N : ℝ) * (ε / 4) := by
            simp only [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast
              ((Finset.card_filter_le _ _).trans (by simp [Nat.card_Icc]))) (by positivity)
    have h_out : |∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ ω n ∉ unitCube d),
        (F (ω n) - s (ω n))| ≤
        (((Finset.Icc 1 N).filter (fun n ↦ ω n ∉ unitCube d)).card : ℝ) * K := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ ω n ∉ unitCube d), |F (ω n) - s (ω n)|
          ≤ ∑ _ ∈ (Finset.Icc 1 N).filter (fun n ↦ ω n ∉ unitCube d), K := by
            refine Finset.sum_le_sum fun n hn ↦ ?_
            rw [hs_out (ω n) (Finset.mem_filter.mp hn).2, sub_zero]
            exact hf_le _
        _ = (((Finset.Icc 1 N).filter (fun n ↦ ω n ∉ unitCube d)).card : ℝ) * K := by
            simp [nsmul_eq_mul]
    have hle_out : (N : ℝ)⁻¹ *
        (((Finset.Icc 1 N).filter (fun n ↦ ω n ∉ unitCube d)).card : ℝ) * K ≤ ε / 4 := by
      rw [inv_mul_eq_div, hcomp_card]
      have h2' : 1 - (((Finset.Icc 1 N).filter fun j ↦ ω j ∈ unitCube d).card : ℝ) / (N : ℝ) <
          ε / (4 * K) := by
        simpa [sub_zero] using (abs_lt.mp h2).2
      calc (1 - (((Finset.Icc 1 N).filter fun j ↦ ω j ∈ unitCube d).card : ℝ) / (N : ℝ)) * K
          ≤ (ε / (4 * K)) * K := mul_le_mul_of_nonneg_right h2'.le hK_pos.le
        _ = ε / 4 := by field_simp [hK_pos.ne']
    have htri := hsplit ▸ abs_add_le
      (∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ ω n ∈ unitCube d), (F (ω n) - s (ω n)))
      (∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ ω n ∉ unitCube d), (F (ω n) - s (ω n)))
    have hmul_le := mul_le_mul_of_nonneg_left (htri.trans (add_le_add h_in h_out))
      (inv_nonneg.mpr hNpos.le)
    rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hNpos.ne', one_mul, ← mul_assoc] at hmul_le
    linarith
  have htri_all :
      |(N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, F (ω n) - (∫ y : UnitAddTorus (Fin d), f y)| ≤
        |(N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, F (ω n) - (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, s (ω n)| +
        |(N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, s (ω n) -
          ∑ g : Fin d → Fin M, F (c g) * volume.real (B g)| +
        |∑ g : Fin d → Fin M, F (c g) * volume.real (B g) - (∫ y : UnitAddTorus (Fin d), f y)| :=
    by
      have h1' := abs_sub_le ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, F (ω n))
        ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, s (ω n))
        (∑ g : Fin d → Fin M, F (c g) * volume.real (B g))
      have h2' := abs_sub_le ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, F (ω n))
        (∑ g : Fin d → Fin M, F (c g) * volume.real (B g)) (∫ y : UnitAddTorus (Fin d), f y)
      linarith
  rw [hsum_s] at hdiff_avg htri_all
  rw [abs_sub_comm (∑ g : Fin d → Fin M, F (c g) * volume.real (B g)) _] at htri_all
  change |(N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, F (ω n) - (∫ y : UnitAddTorus (Fin d), f y)| < ε
  linarith

/-- Complex-valued Weyl integration on `UnitAddTorus (Fin d)` from uniform distribution in
$[0, 1]^d$. -/
theorem tendsto_cesaro_Icc_continuousMap_complex_of_isUniformlyDistributedCube {d : ℕ}
    {ω : ℕ → Fin d → ℝ} (hω : IsUniformlyDistributedCube ω) (F : C(UnitAddTorus (Fin d), ℂ)) :
    Filter.Tendsto
      (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, F (UnitAddTorus.torusMk (ω n)))
      Filter.atTop (nhds (∫ y : UnitAddTorus (Fin d), F y)) := by
  let Fre : C(UnitAddTorus (Fin d), ℝ) :=
    ⟨fun y ↦ (F y).re, Complex.continuous_re.comp F.continuous⟩
  let Fim : C(UnitAddTorus (Fin d), ℝ) :=
    ⟨fun y ↦ (F y).im, Complex.continuous_im.comp F.continuous⟩
  have hre := tendsto_cesaro_Icc_continuousMap_of_isUniformlyDistributedCube hω Fre
  have him := tendsto_cesaro_Icc_continuousMap_of_isUniformlyDistributedCube hω Fim
  have hF_int : Integrable F := F.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hcomb := (Complex.continuous_ofReal.continuousAt.tendsto.comp hre).add
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp him).mul_const Complex.I)
  have hre_eq : ∫ y : UnitAddTorus (Fin d), (F y).re = (∫ y : UnitAddTorus (Fin d), F y).re :=
    Complex.reCLM.integral_comp_comm hF_int
  have him_eq : ∫ y : UnitAddTorus (Fin d), (F y).im = (∫ y : UnitAddTorus (Fin d), F y).im :=
    Complex.imCLM.integral_comp_comm hF_int
  have hInt : (((∫ y : UnitAddTorus (Fin d), Fre y : ℝ) : ℂ) +
      ((∫ y : UnitAddTorus (Fin d), Fim y : ℝ) : ℂ) * Complex.I) =
      ∫ y : UnitAddTorus (Fin d), F y := by
    simp only [Fre, Fim, ContinuousMap.coe_mk]
    rw [hre_eq, him_eq]
    exact Complex.re_add_im _
  rw [hInt] at hcomb
  refine hcomb.congr fun N ↦ ?_
  simp only [Function.comp_apply, Fre, Fim, ContinuousMap.coe_mk]
  rw [← Complex.re_add_im ((N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, F (UnitAddTorus.torusMk (ω n)))]
  congr 1
  · simp only [← Complex.ofReal_natCast, ← Complex.ofReal_inv]
    rw [Complex.re_ofReal_mul, Complex.re_sum]
  · simp only [← Complex.ofReal_natCast, ← Complex.ofReal_inv]
    rw [Complex.im_ofReal_mul, Complex.im_sum]

/-- Converse of multidimensional Kronecker--Weyl equidistribution: if
$n \mapsto (\{n \theta_0\}, \dots, \{n \theta_{d-1}\})$ is uniformly distributed in $[0, 1]^d$,
then $\theta$ is non-resonant modulo $\mathbb{Z}^d$. -/
theorem isNonResonantModZ_of_isUniformlyDistributedCube_fract_mul {d : ℕ} {θ : Fin d → ℝ}
    (hω : IsUniformlyDistributedCube (fun n i ↦ Int.fract ((n : ℝ) * θ i))) :
    UnitAddTorus.IsNonResonantModZ θ := by
  rw [UnitAddTorus.isNonResonantModZ_iff_mFourier_torusMk_ne_one]
  intro γ hγ h1
  have hlim := tendsto_cesaro_Icc_continuousMap_complex_of_isUniformlyDistributedCube hω
    (UnitAddTorus.mFourier γ)
  simp only [TauCeti.UnitAddTorus.integral_mFourier, hγ, ↓reduceIte] at hlim
  have hev : (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
      UnitAddTorus.mFourier γ (UnitAddTorus.torusMk (fun i ↦ Int.fract ((n : ℝ) * θ i))))
      =ᶠ[Filter.atTop] fun _ ↦ (1 : ℂ) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hterm (n : ℕ) :
        UnitAddTorus.mFourier γ (UnitAddTorus.torusMk (fun i ↦ Int.fract ((n : ℝ) * θ i))) = 1 := by
      rw [torusMk_fract_nsmul, UnitAddTorus.torusMk_nsmul, UnitAddTorus.mFourier_nsmul, h1, one_pow]
    simp_rw [hterm, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega))
  exact one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
    hlim)

/-- **Multidimensional Kronecker--Weyl equivalence** (non-resonant modulo `ℤ` form):
$n \mapsto (\{n \theta_0\}, \dots, \{n \theta_{d-1}\})$ is uniformly distributed in $[0, 1]^d$ if
and only if $\theta$ is non-resonant modulo $\mathbb{Z}^d$. -/
theorem isUniformlyDistributedCube_fract_mul_iff {d : ℕ} (θ : Fin d → ℝ) :
    IsUniformlyDistributedCube (fun n i ↦ Int.fract ((n : ℝ) * θ i)) ↔
      UnitAddTorus.IsNonResonantModZ θ :=
  ⟨isNonResonantModZ_of_isUniformlyDistributedCube_fract_mul,
    isUniformlyDistributedCube_fract_mul_of_isNonResonantModZ⟩

/-- **Multidimensional Kronecker--Weyl equivalence** ($\mathbb{Q}$-linear independence form):
$n \mapsto (\{n \theta_0\}, \dots, \{n \theta_{d-1}\})$ is uniformly distributed in $[0, 1]^d$ if
and only if $1, \theta_0, \dots, \theta_{d-1}$ are linearly independent over $\mathbb{Q}$. -/
theorem isUniformlyDistributedCube_fract_mul_iff_linearIndependent {d : ℕ} (θ : Fin d → ℝ) :
    IsUniformlyDistributedCube (fun n i ↦ Int.fract ((n : ℝ) * θ i)) ↔
      LinearIndependent ℚ (Fin.cons (1 : ℝ) θ) :=
  (isUniformlyDistributedCube_fract_mul_iff θ).trans
    UnitAddTorus.isNonResonantModZ_iff_linearIndependent_cons_one

/-- **Multidimensional Weyl's theorem** ($\mathbb{Q}$-linear independence form): if
$1, \theta_0, \dots, \theta_{d-1}$ are linearly independent over $\mathbb{Q}$, then
$n \mapsto (\{n \theta_0\}, \dots, \{n \theta_{d-1}\})$ is uniformly distributed in $[0, 1]^d$. -/
theorem isUniformlyDistributedCube_fract_mul {d : ℕ} {θ : Fin d → ℝ}
    (hθ : LinearIndependent ℚ (Fin.cons (1 : ℝ) θ)) :
    IsUniformlyDistributedCube (fun n i ↦ Int.fract ((n : ℝ) * θ i)) :=
  (isUniformlyDistributedCube_fract_mul_iff_linearIndependent θ).mpr hθ

/-! ### 4. Practical Box-Frequency Asymptotics -/

/-- General asymptotic upper bound on half-open box counts for any sequence uniformly distributed in
$[0, 1]^d$. -/
theorem IsUniformlyDistributedCube.eventually_card_filter_mem_axisBox_le {d : ℕ}
    {ω : ℕ → Fin d → ℝ} (hω : IsUniformlyDistributedCube ω) {x y : Fin d → ℝ}
    (hx : x ∈ Set.Icc (0 : Fin d → ℝ) 1) (hy : y ∈ Set.Icc (0 : Fin d → ℝ) 1)
    (hxy : ∀ i, x i ≤ y i) {ε : ℝ} (hε : 0 < ε)
    [DecidablePred fun n : ℕ ↦ ω n ∈ axisBox x y] :
    ∀ᶠ N : ℕ in Filter.atTop,
      (((Finset.Icc 1 N).filter fun n : ℕ ↦ ω n ∈ axisBox x y).card : ℝ) ≤
        (volume.real (axisBox x y) + ε) * (N : ℝ) := by
  have ht := Metric.tendsto_atTop.mp (hω x hx y hy hxy) ε hε
  obtain ⟨N₀, hN₀⟩ := ht
  refine Filter.eventually_atTop.mpr ⟨max N₀ 1, fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hdist := hN₀ N ((le_max_left _ _).trans hN)
  rw [Real.dist_eq, abs_lt, Finset.filter_congr_decidable] at hdist
  exact (div_le_iff₀ hNpos).mp (by linarith [hdist.2])

/-- General asymptotic lower bound on half-open box counts for any sequence uniformly distributed in
$[0, 1]^d$. -/
theorem IsUniformlyDistributedCube.eventually_le_card_filter_mem_axisBox {d : ℕ}
    {ω : ℕ → Fin d → ℝ} (hω : IsUniformlyDistributedCube ω) {x y : Fin d → ℝ}
    (hx : x ∈ Set.Icc (0 : Fin d → ℝ) 1) (hy : y ∈ Set.Icc (0 : Fin d → ℝ) 1)
    (hxy : ∀ i, x i ≤ y i) {ε : ℝ} (hε : 0 < ε)
    [DecidablePred fun n : ℕ ↦ ω n ∈ axisBox x y] :
    ∀ᶠ N : ℕ in Filter.atTop,
      (volume.real (axisBox x y) - ε) * (N : ℝ) ≤
        (((Finset.Icc 1 N).filter fun n : ℕ ↦ ω n ∈ axisBox x y).card : ℝ) := by
  have ht := Metric.tendsto_atTop.mp (hω x hx y hy hxy) ε hε
  obtain ⟨N₀, hN₀⟩ := ht
  refine Filter.eventually_atTop.mpr ⟨max N₀ 1, fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hdist := hN₀ N ((le_max_left _ _).trans hN)
  rw [Real.dist_eq, abs_lt, Finset.filter_congr_decidable] at hdist
  exact (le_div_iff₀ hNpos).mp (by linarith [hdist.1])

/-- Asymptotic upper bound on half-open box counts for the fractional-part orbit
$n \mapsto (\{n \theta_0\}, \dots, \{n \theta_{d-1}\})$ under non-resonance modulo
$\mathbb{Z}^d$. -/
theorem eventually_card_filter_fract_mul_mem_axisBox_le {d : ℕ} {θ : Fin d → ℝ}
    (hθ : UnitAddTorus.IsNonResonantModZ θ) {x y : Fin d → ℝ}
    (hx : x ∈ Set.Icc (0 : Fin d → ℝ) 1) (hy : y ∈ Set.Icc (0 : Fin d → ℝ) 1)
    (hxy : ∀ i, x i ≤ y i) {ε : ℝ} (hε : 0 < ε)
    [DecidablePred fun n : ℕ ↦ (fun i : Fin d ↦ Int.fract ((n : ℝ) * θ i)) ∈ axisBox x y] :
    ∀ᶠ N : ℕ in Filter.atTop,
      (((Finset.Icc (1 : ℕ) N).filter fun n : ℕ ↦
        (fun i : Fin d ↦ Int.fract ((n : ℝ) * θ i)) ∈ axisBox x y).card : ℝ) ≤
        (volume.real (axisBox x y) + ε) * (N : ℝ) :=
  (isUniformlyDistributedCube_fract_mul_of_isNonResonantModZ
    hθ).eventually_card_filter_mem_axisBox_le hx hy hxy hε

/-- Asymptotic lower bound on half-open box counts for the fractional-part orbit
$n \mapsto (\{n \theta_0\}, \dots, \{n \theta_{d-1}\})$ under non-resonance modulo
$\mathbb{Z}^d$. -/
theorem eventually_le_card_filter_fract_mul_mem_axisBox {d : ℕ} {θ : Fin d → ℝ}
    (hθ : UnitAddTorus.IsNonResonantModZ θ) {x y : Fin d → ℝ}
    (hx : x ∈ Set.Icc (0 : Fin d → ℝ) 1) (hy : y ∈ Set.Icc (0 : Fin d → ℝ) 1)
    (hxy : ∀ i, x i ≤ y i) {ε : ℝ} (hε : 0 < ε)
    [DecidablePred fun n : ℕ ↦ (fun i : Fin d ↦ Int.fract ((n : ℝ) * θ i)) ∈ axisBox x y] :
    ∀ᶠ N : ℕ in Filter.atTop,
      (volume.real (axisBox x y) - ε) * (N : ℝ) ≤
        (((Finset.Icc (1 : ℕ) N).filter fun n : ℕ ↦
          (fun i : Fin d ↦ Int.fract ((n : ℝ) * θ i)) ∈ axisBox x y).card : ℝ) :=
  (isUniformlyDistributedCube_fract_mul_of_isNonResonantModZ
    hθ).eventually_le_card_filter_mem_axisBox hx hy hxy hε

/-- Asymptotic upper bound on closed box $\prod_i [x_i, y_i]$ counts for the fractional-part orbit
$n \mapsto (\{n \theta_0\}, \dots, \{n \theta_{d-1}\})$ under non-resonance modulo
$\mathbb{Z}^d$. -/
theorem eventually_card_filter_fract_mul_mem_pi_Icc_le {d : ℕ} {θ : Fin d → ℝ}
    (hθ : UnitAddTorus.IsNonResonantModZ θ) {x y : Fin d → ℝ}
    (hx : x ∈ Set.Icc (0 : Fin d → ℝ) 1) (hy : y ∈ Set.Icc (0 : Fin d → ℝ) 1)
    (hxy : ∀ i, x i ≤ y i) {ε : ℝ} (hε : 0 < ε)
    [DecidablePred fun n : ℕ ↦
      (fun i : Fin d ↦ Int.fract ((n : ℝ) * θ i)) ∈
        Set.pi Set.univ fun i ↦ Set.Icc (x i) (y i)] :
    ∀ᶠ N : ℕ in Filter.atTop,
      (((Finset.Icc (1 : ℕ) N).filter fun n : ℕ ↦
        (fun i : Fin d ↦ Int.fract ((n : ℝ) * θ i)) ∈
          Set.pi Set.univ fun i ↦ Set.Icc (x i) (y i)).card : ℝ) ≤
        (volume.real (axisBox x y) + ε) * (N : ℝ) := by
  classical
  have hx0 (i : Fin d) : 0 ≤ x i := hx.1 i
  have hx1 (i : Fin d) : x i ≤ 1 := hx.2 i
  have hy0 (i : Fin d) : 0 ≤ y i := hy.1 i
  have hy1 (i : Fin d) : y i ≤ 1 := hy.2 i
  let η : ℝ := ε / (2 * ((d : ℝ) + 1))
  have hη : 0 < η := by positivity
  let y' : Fin d → ℝ := fun i ↦ min 1 (y i + η)
  have hy' : y' ∈ Set.Icc (0 : Fin d → ℝ) 1 :=
    ⟨fun i ↦ by dsimp only [y']; rw [Pi.zero_apply]; exact le_min zero_le_one (by linarith [hy0 i]),
      fun i ↦ min_le_left _ _⟩
  have hy'1 (i : Fin d) : y' i ≤ 1 := hy'.2 i
  have hxy' : ∀ i, x i ≤ y' i := fun i ↦ le_min (hx1 i) (by linarith [hxy i])
  have hyy' : ∀ i, y i ≤ y' i := fun i ↦ le_min (hy1 i) (by linarith)
  have hdη : (d : ℝ) * η < ε / 2 := by
    have hden : (0 : ℝ) < 2 * ((d : ℝ) + 1) := by positivity
    have hlt : (d : ℝ) < (d : ℝ) + 1 := lt_add_one _
    have heq : ((d : ℝ) + 1) * η = ε / 2 := by dsimp [η]; field_simp [hden.ne']
    linarith [mul_lt_mul_of_pos_right hlt hη]
  have hvol_diff : volume.real (axisBox x y') - volume.real (axisBox x y) < ε / 2 := by
    rw [volume_real_axisBox hxy', volume_real_axisBox hxy]
    have hdiff := prod_sub_prod_le_sum_sub_kw
      (a := fun i ↦ y i - x i) (b := fun i ↦ y' i - x i)
      (fun i ↦ sub_nonneg.mpr (hxy i))
      (fun i ↦ sub_le_sub_right (hyy' i) (x i))
      (fun i ↦ by linarith [hx0 i, hy'1 i])
    have hsum : ∑ i : Fin d, ((y' i - x i) - (y i - x i)) ≤ (d : ℝ) * η := calc
      ∑ i : Fin d, ((y' i - x i) - (y i - x i))
        ≤ ∑ _ : Fin d, η :=
          Finset.sum_le_sum fun i _ ↦ by linarith [min_le_right (1 : ℝ) (y i + η)]
      _ = (d : ℝ) * η := by simp [nsmul_eq_mul]
    linarith
  have hbox := eventually_card_filter_fract_mul_mem_axisBox_le hθ hx hy' hxy' (half_pos hε)
  refine (hbox.and (Filter.eventually_ge_atTop 1)).mono fun N ⟨hNbox, hN1⟩ ↦ ?_
  have hcard_le : ((Finset.Icc (1 : ℕ) N).filter fun n : ℕ ↦
      (fun i : Fin d ↦ Int.fract ((n : ℝ) * θ i)) ∈
        Set.pi Set.univ fun i ↦ Set.Icc (x i) (y i)).card ≤
      ((Finset.Icc (1 : ℕ) N).filter fun n : ℕ ↦
        (fun i : Fin d ↦ Int.fract ((n : ℝ) * θ i)) ∈ axisBox x y').card := by
    refine Finset.card_le_card fun n hn ↦ ?_
    rw [Finset.mem_filter] at hn ⊢
    refine ⟨hn.1, mem_axisBox.mpr fun i ↦ ?_⟩
    have hi := hn.2 i (Set.mem_univ i)
    exact ⟨hi.1, lt_min (Int.fract_lt_one _) (by linarith [hi.2])⟩
  have hcard_r : (((Finset.Icc (1 : ℕ) N).filter fun n : ℕ ↦
      (fun i : Fin d ↦ Int.fract ((n : ℝ) * θ i)) ∈
        Set.pi Set.univ fun i ↦ Set.Icc (x i) (y i)).card : ℝ) ≤
      (((Finset.Icc (1 : ℕ) N).filter fun n : ℕ ↦
        (fun i : Fin d ↦ Int.fract ((n : ℝ) * θ i)) ∈ axisBox x y').card : ℝ) := by
    exact_mod_cast hcard_le
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  exact hcard_r.trans (hNbox.trans (mul_le_mul_of_nonneg_right (by linarith) hN0))

/-- Asymptotic lower bound on closed box $\prod_i [x_i, y_i]$ counts for the fractional-part orbit
$n \mapsto (\{n \theta_0\}, \dots, \{n \theta_{d-1}\})$ under non-resonance modulo
$\mathbb{Z}^d$. -/
theorem eventually_le_card_filter_fract_mul_mem_pi_Icc {d : ℕ} {θ : Fin d → ℝ}
    (hθ : UnitAddTorus.IsNonResonantModZ θ) {x y : Fin d → ℝ}
    (hx : x ∈ Set.Icc (0 : Fin d → ℝ) 1) (hy : y ∈ Set.Icc (0 : Fin d → ℝ) 1)
    (hxy : ∀ i, x i ≤ y i) {ε : ℝ} (hε : 0 < ε)
    [DecidablePred fun n : ℕ ↦
      (fun i : Fin d ↦ Int.fract ((n : ℝ) * θ i)) ∈
        Set.pi Set.univ fun i ↦ Set.Icc (x i) (y i)] :
    ∀ᶠ N : ℕ in Filter.atTop,
      (volume.real (axisBox x y) - ε) * (N : ℝ) ≤
        (((Finset.Icc (1 : ℕ) N).filter fun n : ℕ ↦
          (fun i : Fin d ↦ Int.fract ((n : ℝ) * θ i)) ∈
            Set.pi Set.univ fun i ↦ Set.Icc (x i) (y i)).card : ℝ) := by
  classical
  refine (eventually_le_card_filter_fract_mul_mem_axisBox hθ hx hy hxy hε).mono fun N hN ↦ ?_
  have hcard_le : ((Finset.Icc (1 : ℕ) N).filter fun n : ℕ ↦
      (fun i : Fin d ↦ Int.fract ((n : ℝ) * θ i)) ∈ axisBox x y).card ≤
      ((Finset.Icc (1 : ℕ) N).filter fun n : ℕ ↦
        (fun i : Fin d ↦ Int.fract ((n : ℝ) * θ i)) ∈
          Set.pi Set.univ fun i ↦ Set.Icc (x i) (y i)).card := by
    refine Finset.card_le_card fun n hn ↦ ?_
    rw [Finset.mem_filter] at hn ⊢
    exact ⟨hn.1, fun i _ ↦ ⟨(mem_axisBox.mp hn.2 i).1, (mem_axisBox.mp hn.2 i).2.le⟩⟩
  have hcard_r : (((Finset.Icc (1 : ℕ) N).filter fun n : ℕ ↦
      (fun i : Fin d ↦ Int.fract ((n : ℝ) * θ i)) ∈ axisBox x y).card : ℝ) ≤
      (((Finset.Icc (1 : ℕ) N).filter fun n : ℕ ↦
        (fun i : Fin d ↦ Int.fract ((n : ℝ) * θ i)) ∈
          Set.pi Set.univ fun i ↦ Set.Icc (x i) (y i)).card : ℝ) := by
    exact_mod_cast hcard_le
  exact hN.trans hcard_r

/-! ### 5. Positive and Negative Witnesses -/

/-- Positive $1$-dimensional Kronecker--Weyl witness: $n \mapsto (\{n\sqrt{2}\})$ is uniformly
distributed in $[0, 1]^1$. -/
theorem isUniformlyDistributedCube_fract_mul_finOne_sqrt_two :
    IsUniformlyDistributedCube (fun n (_ : Fin 1) ↦ Int.fract ((n : ℝ) * √2)) :=
  isUniformlyDistributedCube_fract_mul UnitAddTorus.linearIndependent_cons_one_sqrt_two_fin_one

/-- Positive $2$-dimensional Kronecker--Weyl witness: $(\sqrt{2}, \sqrt{3})$ is non-resonant
modulo $\mathbb{Z}^2$, hence $n \mapsto (\{n\sqrt{2}\}, \{n\sqrt{3}\})$ is uniformly distributed
in $[0, 1]^2$. -/
theorem isUniformlyDistributedCube_fract_mul_finTwo_sqrt_two_sqrt_three :
    IsUniformlyDistributedCube (fun n i ↦ Int.fract ((n : ℝ) * (![√2, √3] : Fin 2 → ℝ) i)) := by
  refine isUniformlyDistributedCube_fract_mul_of_isNonResonantModZ ?_
  intro γ hγ m hm
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hm
  have hirr3 : Irrational √3 := (by decide : Nat.Prime 3).irrational_sqrt
  have hirr6 : Irrational √6 := by
    rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, irrational_sqrt_natCast_iff]
    rintro ⟨k, hk⟩
    have hlt : k < 3 := by nlinarith
    interval_cases k <;> omega
  by_cases h0 : γ 0 = 0
  · have h1 : γ 1 ≠ 0 := fun h1 ↦ hγ (by ext i; fin_cases i <;> simp [h0, h1])
    rw [h0, Int.cast_zero, zero_mul, zero_add] at hm
    exact hirr3.ne_rational m (γ 1) (eq_div_of_mul_eq (Int.cast_ne_zero.mpr h1) (by linarith))
  · by_cases h1 : γ 1 = 0
    · rw [h1, Int.cast_zero, zero_mul, add_zero] at hm
      exact irrational_sqrt_two.ne_rational m (γ 0)
        (eq_div_of_mul_eq (Int.cast_ne_zero.mpr h0) (by linarith))
    · have hprod : √2 * √3 = √6 := by
        rw [← Real.sqrt_mul (by norm_num), show (2 : ℝ) * 3 = 6 by norm_num]
      have hm2 : ((γ 0 : ℝ) * √2 + (γ 1 : ℝ) * √3) ^ 2 = (m : ℝ) ^ 2 := by rw [hm]
      have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hsq : ((2 * γ 0 * γ 1 : ℤ) : ℝ) * √6 =
          ((m ^ 2 - 2 * γ 0 ^ 2 - 3 * γ 1 ^ 2 : ℤ) : ℝ) := by
        push_cast
        calc (2 * (γ 0 : ℝ) * (γ 1 : ℝ)) * √6
            = 2 * (γ 0 : ℝ) * (γ 1 : ℝ) * (√2 * √3) := by rw [hprod]
          _ = ((γ 0 : ℝ) * √2 + (γ 1 : ℝ) * √3) ^ 2 -
              (γ 0 : ℝ) ^ 2 * (√2 : ℝ) ^ 2 - (γ 1 : ℝ) ^ 2 * (√3 : ℝ) ^ 2 := by ring
          _ = (m : ℝ) ^ 2 - 2 * (γ 0 : ℝ) ^ 2 - 3 * (γ 1 : ℝ) ^ 2 := by
              rw [hm2, h2, h3]; ring
      exact hirr6.ne_rational (m ^ 2 - 2 * γ 0 ^ 2 - 3 * γ 1 ^ 2) (2 * γ 0 * γ 1)
        (eq_div_of_mul_eq (Int.cast_ne_zero.mpr (mul_ne_zero (mul_ne_zero two_ne_zero h0) h1))
          (by linarith))

/-- Negative $2$-dimensional witness: coordinatewise irrationality does not suffice, as
$n \mapsto (\{n\sqrt{2}\}, \{n\sqrt{2}\})$ lies on the diagonal and is not uniformly distributed in
$[0, 1]^2$. -/
theorem not_isUniformlyDistributedCube_fract_mul_finTwo_diag_sqrt_two :
    ¬ IsUniformlyDistributedCube
      (fun n i ↦ Int.fract ((n : ℝ) * (![√2, √2] : Fin 2 → ℝ) i)) := by
  rw [isUniformlyDistributedCube_fract_mul_iff]
  intro hnr
  have hne : (![1, -1] : Fin 2 → ℤ) ≠ 0 := fun h ↦ by
    have h0 := congr_fun h 0
    simp at h0
  exact hnr ![1, -1] hne 0 (by simp [Fin.sum_univ_two])

/-- Negative witness in all positive dimensions $d \ge 1$: the zero vector $\theta = 0$ is not
uniformly distributed in $[0, 1]^d$. -/
theorem not_isUniformlyDistributedCube_fract_mul_zero {d : ℕ} (hd : 1 ≤ d) :
    ¬ IsUniformlyDistributedCube (fun n i ↦ Int.fract ((n : ℝ) * (0 : Fin d → ℝ) i)) := by
  rw [isUniformlyDistributedCube_fract_mul_iff]
  let _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  exact UnitAddTorus.not_isNonResonantModZ_zero

end NumberTheory.Discrepancy

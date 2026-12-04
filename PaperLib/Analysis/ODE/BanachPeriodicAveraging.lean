/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.LyapunovComparison
public import PaperLib.Dynamics.PhaseReduction.PeriodicAverage
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Periodic Averaging of Carathéodory Differential Equations

General Banach-space periodic averaging theory for differential equations with rapid periodic
forcing and a small inverse-frequency parameter `ε > 0`:
`x'(t) = ε • F t (x t) (u t)` (in stretched fast time `t`), together with its single-period
averaged system `x_av'(t) = ε • F_av (x_av t) (u_av t)` where
`F_av x u = T⁻¹ • ∫ s in 0..T, F s x u`.

## Main declarations

- `ODE.BanachPeriodicAveraging.periodAvgVec`, `ODE.BanachPeriodicAveraging.averagedField`:
  single-period vector-field average on Banach spaces.
- `ODE.BanachPeriodicAveraging.integral_sub_periodAvgVec_eq_zero`,
  `ODE.BanachPeriodicAveraging.integral_sub_periodAvgVec_nat_mul_eq_zero`,
  `ODE.BanachPeriodicAveraging.norm_periodAvgVec_le`,
  `ODE.BanachPeriodicAveraging.norm_integral_sub_periodAvgVec_le_of_nonneg`,
  `ODE.BanachPeriodicAveraging.norm_integral_sub_periodAvgVec_le`: zero-mean oscillation bounds.
- `ODE.BanachPeriodicAveraging.le_mul_exp_of_le_add_integral`: integral Grönwall on `[0, b]`.
- `ODE.BanachPeriodicAveraging.norm_sub_averaged_le_on_Icc`: finite-horizon `O(ε)` closeness on
  `[0, L / ε]` for Carathéodory integral trajectories driven by piecewise-constant averaged
  inputs and `L¹`-close actuations.
- `ODE.BanachPeriodicAveraging.norm_sub_equilibrium_le_of_periodicAveraging`: infinite-horizon
  `O(ε)` practical exponential stability on `[0, ∞)` when the averaged flow contracts
  exponentially toward an equilibrium `xStar`.
- `ODE.BanachPeriodicAveraging.dampedOscillatoryField`,
  `ODE.BanachPeriodicAveraging.dampedOscillatory_periodic_averaging_witness`,
  `ODE.BanachPeriodicAveraging.secularDrift_counterexample`: active oscillatory witness and
  non-decaying sharpness counterexample.
-/

@[expose] public section

open Filter Finset MeasureTheory Metric Set
open scoped Topology intervalIntegral

namespace ODE.BanachPeriodicAveraging

/-! ### 1. Single-Period Vector-Field Average and Periodic Oscillation Bounds -/

section PeriodicOscillation

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Single-period Bochner average `T⁻¹ • ∫ s in 0..T, g s` of `g : ℝ → E` over `[0, T]`. -/
noncomputable def periodAvgVec (T : ℝ) (g : ℝ → E) : E :=
  T⁻¹ • ∫ s in (0 : ℝ)..T, g s

omit [CompleteSpace E] in
/-- Explicit defining formula for `ODE.BanachPeriodicAveraging.periodAvgVec`. -/
theorem periodAvgVec_def (T : ℝ) (g : ℝ → E) :
    periodAvgVec T g = T⁻¹ • ∫ s in (0 : ℝ)..T, g s := rfl

/-- Over `ℝ`, `ODE.BanachPeriodicAveraging.periodAvgVec` coincides with `Dynamics.periodAverage`. -/
@[simp]
theorem periodAvgVec_real_eq (T : ℝ) (g : ℝ → ℝ) :
    periodAvgVec T g = Dynamics.periodAverage T g := by
  rw [periodAvgVec_def, Dynamics.periodAverage_def, smul_eq_mul]

/-- Single-period average `F_av x u = T⁻¹ • ∫ s in 0..T, F s x u` of a time-dependent vector
field `F : ℝ → E → U → E`. -/
noncomputable def averagedField (T : ℝ) (F : ℝ → E → U → E) (x : E) (u : U) : E :=
  periodAvgVec T (fun s ↦ F s x u)

omit [CompleteSpace E] in
/-- Explicit defining formula for `ODE.BanachPeriodicAveraging.averagedField`. -/
theorem averagedField_def (T : ℝ) (F : ℝ → E → U → E) (x : E) (u : U) :
    averagedField T F x u = T⁻¹ • ∫ s in (0 : ℝ)..T, F s x u := rfl

/-- The zero-mean fluctuation `s ↦ g s - periodAvgVec T g` has vanishing integral over `[0, T]`
for every `T ≠ 0` whenever `g` is interval integrable on `[0, T]`. -/
theorem integral_sub_periodAvgVec_eq_zero {T : ℝ} (hT : T ≠ 0) {g : ℝ → E}
    (hg : IntervalIntegrable g volume 0 T) :
    ∫ s in (0 : ℝ)..T, (g s - periodAvgVec T g) = 0 := by
  rw [intervalIntegral.integral_sub hg intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, periodAvgVec_def, smul_smul,
    mul_inv_cancel₀ hT, one_smul, sub_self]

/-- For any `T`-periodic `g : ℝ → E` integrable on `[0, T]` (`T ≠ 0`) and every `n : ℕ`,
`∫ s in 0..(n * T), (g s - periodAvgVec T g) = 0`. -/
theorem integral_sub_periodAvgVec_nat_mul_eq_zero {T : ℝ} (hT : T ≠ 0) {g : ℝ → E}
    (hper : Function.Periodic g T) (hg : IntervalIntegrable g volume 0 T) (n : ℕ) :
    ∫ s in (0 : ℝ)..((n : ℝ) * T), (g s - periodAvgVec T g) = 0 := by
  have hsub_per : Function.Periodic (fun s ↦ g s - periodAvgVec T g) T :=
    fun s ↦ by simp [hper s]
  have hsub_int : IntervalIntegrable (fun s ↦ g s - periodAvgVec T g) volume 0 T :=
    hg.sub intervalIntegrable_const
  induction n with
  | zero => simp
  | succ k ih =>
      have hk_int : IntervalIntegrable (fun s ↦ g s - periodAvgVec T g) volume
          0 ((k : ℝ) * T) :=
        hsub_per.intervalIntegrable₀ hT hsub_int 0 ((k : ℝ) * T)
      have hk1_int : IntervalIntegrable (fun s ↦ g s - periodAvgVec T g) volume
          ((k : ℝ) * T) (((k + 1 : ℕ) : ℝ) * T) :=
        hsub_per.intervalIntegrable₀ hT hsub_int ((k : ℝ) * T) (((k + 1 : ℕ) : ℝ) * T)
      rw [← intervalIntegral.integral_add_adjacent_intervals hk_int hk1_int, ih, zero_add]
      rw [Nat.cast_succ, add_mul, one_mul, hsub_per.intervalIntegral_add_eq ((k : ℝ) * T) 0,
        zero_add, integral_sub_periodAvgVec_eq_zero hT hg]

end PeriodicOscillation

section PeriodicOscillationNoComplete

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `‖g s‖ ≤ M` on `[0, T]` (`0 < T`), then `‖periodAvgVec T g‖ ≤ M`. -/
theorem norm_periodAvgVec_le {T M : ℝ} (hT : 0 < T) {g : ℝ → E}
    (hg : ∀ s ∈ Set.Icc (0 : ℝ) T, ‖g s‖ ≤ M) :
    ‖periodAvgVec T g‖ ≤ M := by
  rw [periodAvgVec_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hT.le)]
  have hint : ‖∫ s in (0 : ℝ)..T, g s‖ ≤ M * |T - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ by
      rw [Set.uIoc_of_le hT.le] at hs
      exact hg s ⟨hs.1.le, hs.2⟩
  rw [sub_zero, abs_of_pos hT] at hint
  calc T⁻¹ * ‖∫ s in (0 : ℝ)..T, g s‖
      ≤ T⁻¹ * (M * T) := mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hT.le)
    _ = M := by field_simp [hT.ne']

end PeriodicOscillationNoComplete

section PeriodicOscillationBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Uniform bound on `∫ s in 0..t, (g s - periodAvgVec T g)` for all `t ≥ 0` when `g` is
`T`-periodic and bounded by `M`. -/
theorem norm_integral_sub_periodAvgVec_le_of_nonneg {T M : ℝ} (hT : 0 < T) (hM : 0 ≤ M)
    {g : ℝ → E} (hper : Function.Periodic g T) (hg_int : IntervalIntegrable g volume 0 T)
    (hg_bd : ∀ s, ‖g s‖ ≤ M) {t : ℝ} (ht : 0 ≤ t) :
    ‖∫ s in (0 : ℝ)..t, (g s - periodAvgVec T g)‖ ≤ 2 * M * T := by
  let n : ℕ := Nat.floor (t / T)
  have hn_le : (n : ℝ) * T ≤ t := (le_div_iff₀ hT).mp (Nat.floor_le (div_nonneg ht hT.le))
  have ht_lt : t < ((n : ℝ) + 1) * T :=
    (div_lt_iff₀ hT).mp (Nat.lt_floor_add_one (t / T))
  have hsub_per : Function.Periodic (fun s ↦ g s - periodAvgVec T g) T :=
    fun s ↦ by simp [hper s]
  have hsub_int : IntervalIntegrable (fun s ↦ g s - periodAvgVec T g) volume 0 T :=
    hg_int.sub intervalIntegrable_const
  have h0n : IntervalIntegrable (fun s ↦ g s - periodAvgVec T g) volume 0 ((n : ℝ) * T) :=
    hsub_per.intervalIntegrable₀ hT.ne' hsub_int 0 ((n : ℝ) * T)
  have hnt : IntervalIntegrable (fun s ↦ g s - periodAvgVec T g) volume ((n : ℝ) * T) t :=
    hsub_per.intervalIntegrable₀ hT.ne' hsub_int ((n : ℝ) * T) t
  rw [← intervalIntegral.integral_add_adjacent_intervals h0n hnt,
    integral_sub_periodAvgVec_nat_mul_eq_zero hT.ne' hper hg_int n, zero_add]
  have havg : ‖periodAvgVec T g‖ ≤ M :=
    norm_periodAvgVec_le hT (fun s _ ↦ hg_bd s)
  have hrem : ‖∫ s in ((n : ℝ) * T)..t, (g s - periodAvgVec T g)‖ ≤ (2 * M) * |t - (n : ℝ) * T| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun s _ ↦
      (norm_sub_le (g s) (periodAvgVec T g)).trans (by linarith [hg_bd s])
  rw [abs_of_nonneg (sub_nonneg.mpr hn_le)] at hrem
  calc ‖∫ s in ((n : ℝ) * T)..t, (g s - periodAvgVec T g)‖
      ≤ (2 * M) * (t - (n : ℝ) * T) := hrem
    _ ≤ (2 * M) * T := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 2 * M * T := by ring

/-- Uniform bound on `∫ s in a..b, (g s - periodAvgVec T g)` for all `0 ≤ a ≤ b` when `g` is
`T`-periodic and bounded by `M`. -/
theorem norm_integral_sub_periodAvgVec_le {T M : ℝ} (hT : 0 < T) (hM : 0 ≤ M)
    {g : ℝ → E} (hper : Function.Periodic g T) (hg_int : IntervalIntegrable g volume 0 T)
    (hg_bd : ∀ s, ‖g s‖ ≤ M) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ‖∫ s in a..b, (g s - periodAvgVec T g)‖ ≤ 4 * M * T := by
  have hsub_per : Function.Periodic (fun s ↦ g s - periodAvgVec T g) T :=
    fun s ↦ by simp [hper s]
  have hsub_int : IntervalIntegrable (fun s ↦ g s - periodAvgVec T g) volume 0 T :=
    hg_int.sub intervalIntegrable_const
  have h0a : IntervalIntegrable (fun s ↦ g s - periodAvgVec T g) volume 0 a :=
    hsub_per.intervalIntegrable₀ hT.ne' hsub_int 0 a
  have hab_int : IntervalIntegrable (fun s ↦ g s - periodAvgVec T g) volume a b :=
    hsub_per.intervalIntegrable₀ hT.ne' hsub_int a b
  have hsplit : ∫ s in a..b, (g s - periodAvgVec T g) =
      (∫ s in (0 : ℝ)..b, (g s - periodAvgVec T g)) -
        ∫ s in (0 : ℝ)..a, (g s - periodAvgVec T g) := by
    have hadj := intervalIntegral.integral_add_adjacent_intervals h0a hab_int
    exact eq_sub_of_add_eq' hadj
  rw [hsplit]
  calc ‖(∫ s in (0 : ℝ)..b, (g s - periodAvgVec T g)) -
          ∫ s in (0 : ℝ)..a, (g s - periodAvgVec T g)‖
      ≤ ‖∫ s in (0 : ℝ)..b, (g s - periodAvgVec T g)‖ +
          ‖∫ s in (0 : ℝ)..a, (g s - periodAvgVec T g)‖ := norm_sub_le _ _
    _ ≤ 2 * M * T + 2 * M * T := add_le_add
        (norm_integral_sub_periodAvgVec_le_of_nonneg hT hM hper hg_int hg_bd (ha.trans hab))
        (norm_integral_sub_periodAvgVec_le_of_nonneg hT hM hper hg_int hg_bd ha)
    _ = 4 * M * T := by ring

end PeriodicOscillationBounds

/-! ### 2. Integral Grönwall Inequality -/

section IntegralGronwall

private lemma exists_first_nonneg_of_continuousOn {g : ℝ → ℝ} {a u : ℝ} (hau : a ≤ u)
    (hg : ContinuousOn g (Set.Icc a u)) (hga : g a < 0) (hgu : 0 ≤ g u) :
    ∃ tstar ∈ Set.Ioc a u, g tstar = 0 ∧ ∀ s ∈ Set.Ico a tstar, g s < 0 := by
  let S : Set ℝ := {s ∈ Set.Icc a u | 0 ≤ g s}
  have hS_closed : IsClosed S := hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  let tstar := sInf S
  have hmem : tstar ∈ S := hS_closed.csInf_mem ⟨u, ⟨hau, le_rfl⟩, hgu⟩ ⟨a, fun _ hs ↦ hs.1.1⟩
  have hlt : a < tstar := lt_of_le_of_ne hmem.1.1 (fun h ↦ by linarith [h ▸ hmem.2])
  have hneg : ∀ s ∈ Set.Ico a tstar, g s < 0 := fun s hs ↦ by
    by_contra hnot
    exact (not_le_of_gt hs.2)
      (csInf_le ⟨a, fun _ h ↦ h.1.1⟩ ⟨⟨hs.1, hs.2.le.trans hmem.1.2⟩, not_lt.mp hnot⟩)
  have hle : g tstar ≤ 0 := by
    have hcont : ContinuousWithinAt g (Set.Ico a tstar) tstar :=
      (hg tstar hmem.1).mono (fun s hs ↦ ⟨hs.1, hs.2.le.trans hmem.1.2⟩)
    have hne : (𝓝[Set.Ico a tstar] tstar).NeBot := by
      rw [nhdsWithin_Ico_eq_nhdsLT hlt]; infer_instance
    exact le_of_tendsto hcont (eventually_nhdsWithin_of_forall fun s hs ↦ (hneg s hs).le)
  exact ⟨tstar, ⟨hlt, hmem.1.2⟩, le_antisymm hle hmem.2, hneg⟩

/-- **Integral Grönwall inequality on `[0, b]`**: if `u : ℝ → ℝ` is continuous on `[0, b]`
(`0 ≤ b`), `0 ≤ K`, and `u t ≤ C + K * ∫ s in 0..t, u s` for all `t ∈ [0, b]`,
then `u t ≤ C * Real.exp (K * t)` for all `t ∈ [0, b]`. -/
theorem le_mul_exp_of_le_add_integral {u : ℝ → ℝ} {b C K : ℝ}
    (hb : 0 ≤ b) (hK : 0 ≤ K)
    (hu : ContinuousOn u (Set.Icc 0 b))
    (hle : ∀ t ∈ Set.Icc 0 b, u t ≤ C + K * ∫ s in (0 : ℝ)..t, u s) :
    ∀ t ∈ Set.Icc 0 b, u t ≤ C * Real.exp (K * t) := by
  intro t ht
  rcases eq_or_lt_of_le hK with rfl | hK_pos
  · simpa using hle t ht
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · have ht0 : t = 0 := le_antisymm ht.2 ht.1
      subst ht0
      simpa using hle 0 ⟨le_rfl, le_rfl⟩
    · let W : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..r, u s
      let V : ℝ → ℝ := fun r ↦ W r + C / K
      have hW_cont : ContinuousOn W (Set.Icc 0 b) := by
        have hsub : Set.uIcc (0 : ℝ) b = Set.Icc 0 b := Set.uIcc_of_le hb
        have hint : IntervalIntegrable u volume 0 b := (hu.mono hsub.le).intervalIntegrable
        simpa only [W, hsub] using intervalIntegral.continuousOn_primitive_interval' hint
          (left_mem_uIcc (a := (0 : ℝ)) (b := b))
      have hV_cont : ContinuousOn V (Set.Icc 0 b) := hW_cont.add continuousOn_const
      have hV_deriv : ∀ r ∈ Set.Ico 0 b, HasDerivWithinAt V (u r) (Set.Ici r) r := fun r hr ↦ by
        have hint : IntervalIntegrable u volume 0 r :=
          (hu.mono (Set.Icc_subset_Icc_right hr.2.le)).intervalIntegrable_of_Icc hr.1
        have hftc : Fact (r ∈ Set.Icc 0 b) := ⟨Set.Ico_subset_Icc_self hr⟩
        have hW_icc : HasDerivWithinAt W (u r) (Set.Icc 0 b) r :=
          intervalIntegral.integral_hasDerivWithinAt_right hint
            (hu.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc r)
            (hu r (Set.Ico_subset_Icc_self hr))
        have hW_ici : HasDerivWithinAt W (u r) (Set.Ici r) r := by
          have hmem : Set.Icc 0 b ∈ 𝓝[≥] r := by
            rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
            refine ⟨Set.Iio b, IsOpen.mem_nhds isOpen_Iio hr.2, fun y hy ↦ ?_⟩
            exact ⟨hr.1.trans hy.2, (Set.mem_Iio.mp hy.1).le⟩
          exact (hW_icc.mono_of_mem_nhdsWithin hmem).mono (fun _ hy ↦ hy)
        exact hW_ici.add_const (C / K)
      have hV_le : ∀ r ∈ Set.Ico 0 b, u r ≤ -(-K) * V r := fun r hr ↦ by
        have hur := hle r (Set.Ico_subset_Icc_self hr)
        have hKV : -(-K) * V r = C + K * W r := by
          dsimp [V]
          field_simp [hK_pos.ne']
          ring
        linarith
      have hVt := le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc hV_cont hV_deriv hV_le ht
      have hV0 : V 0 = C / K := by simp [V, W]
      rw [hV0, sub_zero] at hVt
      have hVt' : V t ≤ (C / K) * Real.exp (K * t) := by
        simpa only [neg_neg, neg_mul] using hVt
      have hut := hle t ht
      have hKVt : K * V t = C + K * W t := by
        dsimp [V]
        field_simp [hK_pos.ne']
        ring
      calc u t ≤ C + K * W t := hut
        _ = K * V t := hKVt.symm
        _ ≤ K * ((C / K) * Real.exp (K * t)) := mul_le_mul_of_nonneg_left hVt' hK_pos.le
        _ = C * Real.exp (K * t) := by field_simp [hK_pos.ne']

end IntegralGronwall

/-! ### 3. Finite-Horizon and Infinite-Horizon Periodic Averaging Theorems -/

section AveragingTheorems

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup U]

/-- **Finite-horizon periodic averaging theorem (Carathéodory integral form)**:
Let `F : ℝ → E → U → E` be `T`-periodic in time (`0 < T`), Lipschitz in `x ∈ S` with constant
`L_x`, Lipschitz in `u` with constant `L_u`, and bounded by `M_F` on `S × Set.univ`.
Suppose `x, x_av : ℝ → E` are continuous trajectories in `S` on `[0, L / ε]` (`0 < ε`, `0 ≤ L`)
solving the integral equations for `ε • F` and `ε • averagedField T F`, where `u_av` is
piecewise constant across `m` subintervals partitioning `[0, L / ε]` and
`ε * ∫ s in 0..(L / ε), ‖u s - u_av s‖ ≤ η_u`. Then for every `t ∈ [0, L / ε]`,
`‖x t - x_av t‖ ≤ (‖x 0 - x_av 0‖ + L_u * η_u + (2 * L_x * M_F * L * T + 2 * m * M_F * T) * ε) *
Real.exp (L_x * L)`. -/
theorem norm_sub_averaged_le_on_Icc [CompleteSpace E]
    {T ε L L_x L_u M_F η_u : ℝ} (hT : 0 < T) (hε : 0 < ε) (hL : 0 ≤ L)
    (hLx : 0 ≤ L_x) (hLu : 0 ≤ L_u) (hMF : 0 ≤ M_F)
    {F : ℝ → E → U → E} {S : Set E}
    (hF_per : ∀ s x u, F (s + T) x u = F s x u)
    (hF_int : ∀ x u, IntervalIntegrable (fun s ↦ F s x u) volume 0 T)
    (hF_lipX : ∀ s, ∀ x ∈ S, ∀ y ∈ S, ∀ u, ‖F s x u - F s y u‖ ≤ L_x * ‖x - y‖)
    (hF_lipU : ∀ s, ∀ x ∈ S, ∀ u v, ‖F s x u - F s x v‖ ≤ L_u * ‖u - v‖)
    (hF_bd : ∀ s, ∀ x ∈ S, ∀ u, ‖F s x u‖ ≤ M_F)
    {x x_av : ℝ → E} {u u_av : ℝ → U}
    (hx_cont : ContinuousOn x (Set.Icc 0 (L / ε)))
    (hxav_cont : ContinuousOn x_av (Set.Icc 0 (L / ε)))
    (hx_mem : ∀ t ∈ Set.Icc 0 (L / ε), x t ∈ S)
    (hxav_mem : ∀ t ∈ Set.Icc 0 (L / ε), x_av t ∈ S)
    (hx_sol : ∀ t ∈ Set.Icc 0 (L / ε),
      x t = x 0 + ε • ∫ s in (0 : ℝ)..t, F s (x s) (u s))
    (hxav_sol : ∀ t ∈ Set.Icc 0 (L / ε),
      x_av t = x_av 0 + ε • ∫ s in (0 : ℝ)..t, averagedField T F (x_av s) (u_av s))
    (hx_int : IntervalIntegrable (fun s ↦ F s (x s) (u s)) volume 0 (L / ε))
    (hxav_int : IntervalIntegrable
      (fun s ↦ averagedField T F (x_av s) (u_av s)) volume 0 (L / ε))
    (hF_xav_int : IntervalIntegrable (fun s ↦ F s (x_av s) (u s)) volume 0 (L / ε))
    (hF_xav_uav_int : IntervalIntegrable (fun s ↦ F s (x_av s) (u_av s)) volume 0 (L / ε))
    (hu_diff_int : IntervalIntegrable (fun s ↦ ‖u s - u_av s‖) volume 0 (L / ε))
    (hu_L1 : ε * ∫ s in (0 : ℝ)..(L / ε), ‖u s - u_av s‖ ≤ η_u)
    {m : ℕ} {τ : ℕ → ℝ} {u_val : ℕ → U}
    (hτ_zero : τ 0 = 0) (hτ_end : τ m = L / ε)
    (hτ_mono : ∀ j < m, τ j ≤ τ (j + 1))
    (huav_pc : ∀ j < m, ∀ s ∈ Set.Ioo (τ j) (τ (j + 1)), u_av s = u_val j)
    (hcell_int : ∀ j < m, IntervalIntegrable
      (fun s ↦ F s (x_av s) (u_val j) - averagedField T F (x_av s) (u_val j))
      volume (τ j) (τ (j + 1))) :
    ∀ t ∈ Set.Icc 0 (L / ε),
      ‖x t - x_av t‖ ≤
        (‖x 0 - x_av 0‖ + L_u * η_u + (2 * L_x * M_F * L * T + 2 * (m : ℝ) * M_F * T) * ε) *
          Real.exp (L_x * L) := by
  let B : ℝ := L / ε
  have hB : 0 ≤ B := div_nonneg hL hε.le
  have hτ_mem : ∀ j ≤ m, τ j ∈ Set.Icc 0 B := by
    intro j hj
    have h0j : τ 0 ≤ τ j := by
      induction j with
      | zero => exact le_rfl
      | succ k ih => exact (ih (Nat.le_of_succ_le hj)).trans (hτ_mono k hj)
    have hjm : τ j ≤ τ m := by
      have hdiff : ∀ d, j + d ≤ m → τ j ≤ τ (j + d) := by
        intro d
        induction d with
        | zero => intro _; exact le_rfl
        | succ d ihd =>
            intro hd
            exact (ihd (Nat.le_of_succ_le hd)).trans (hτ_mono (j + d) hd)
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
      exact hdiff d le_rfl
    exact ⟨hτ_zero ▸ h0j, hjm.trans_eq hτ_end⟩
  have hFav_bd : ∀ x ∈ S, ∀ v, ‖averagedField T F x v‖ ≤ M_F := fun x hx v ↦
    norm_periodAvgVec_le hT (fun s _ ↦ hF_bd s x hx v)
  have hFav_lipX : ∀ x ∈ S, ∀ y ∈ S, ∀ v,
      ‖averagedField T F x v - averagedField T F y v‖ ≤ L_x * ‖x - y‖ := fun x hx y hy v ↦ by
    rw [averagedField_def, averagedField_def, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hT.le)]
    have hint : ‖∫ s in (0 : ℝ)..T, (F s x v - F s y v)‖ ≤ (L_x * ‖x - y‖) * |T - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun s _ ↦ hF_lipX s x hx y hy v
    rw [← intervalIntegral.integral_sub (hF_int x v) (hF_int y v)]
    rw [sub_zero, abs_of_pos hT] at hint
    calc T⁻¹ * ‖∫ s in (0 : ℝ)..T, (F s x v - F s y v)‖
        ≤ T⁻¹ * ((L_x * ‖x - y‖) * T) := mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hT.le)
      _ = L_x * ‖x - y‖ := by field_simp [hT.ne']
  have hxav_lip : ∀ a b, a ∈ Set.Icc 0 B → b ∈ Set.Icc 0 B → a ≤ b →
      ‖x_av b - x_av a‖ ≤ ε * M_F * (b - a) := fun a b ha hb hab ↦ by
    have ha_int : IntervalIntegrable (fun s ↦ averagedField T F (x_av s) (u_av s)) volume 0 a :=
      hxav_int.mono_set
        (by rw [Set.uIcc_of_le ha.1, Set.uIcc_of_le hB]; exact Set.Icc_subset_Icc_right ha.2)
    have hab_int : IntervalIntegrable (fun s ↦ averagedField T F (x_av s) (u_av s)) volume a b :=
      hxav_int.mono_set
        (by rw [Set.uIcc_of_le hab, Set.uIcc_of_le hB]; exact Set.Icc_subset_Icc ha.1 hb.2)
    have hdiff : x_av b - x_av a =
        ε • ∫ s in a..b, averagedField T F (x_av s) (u_av s) := by
      rw [hxav_sol b hb, hxav_sol a ha, add_sub_add_left_eq_sub, ← smul_sub]
      congr 1
      exact (eq_sub_of_add_eq'
        (intervalIntegral.integral_add_adjacent_intervals ha_int hab_int)).symm
    rw [hdiff, norm_smul, Real.norm_of_nonneg hε.le]
    have hint : ‖∫ s in a..b, averagedField T F (x_av s) (u_av s)‖ ≤ M_F * |b - a| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ by
        rw [Set.uIoc_of_le hab] at hs
        exact hFav_bd (x_av s) (hxav_mem s ⟨ha.1.trans hs.1.le, hs.2.trans hb.2⟩) (u_av s)
    rw [abs_of_nonneg (sub_nonneg.mpr hab)] at hint
    nlinarith
  have hosc_bound : ∀ t ∈ Set.Icc 0 B,
      ‖∫ s in (0 : ℝ)..t, (F s (x_av s) (u_av s) - averagedField T F (x_av s) (u_av s))‖ ≤
        2 * L_x * M_F * L * T + 2 * (m : ℝ) * M_F * T := fun t ht ↦ by
    let g_osc : ℝ → E := fun s ↦ F s (x_av s) (u_av s) - averagedField T F (x_av s) (u_av s)
    have hg_int : IntervalIntegrable g_osc volume 0 B := hF_xav_uav_int.sub hxav_int
    let σ : ℕ → ℝ := fun j ↦ min (τ j) t
    have hσ_zero : σ 0 = 0 := by simp [σ, hτ_zero, ht.1]
    have hσ_end : σ m = t := by dsimp [σ]; rw [hτ_end]; exact min_eq_right ht.2
    have hσ_mono : ∀ j < m, σ j ≤ σ (j + 1) :=
      fun j hj ↦ min_le_min (hτ_mono j hj) le_rfl
    have hσ_mem : ∀ j ≤ m, σ j ∈ Set.Icc 0 t := fun j hj ↦
      ⟨le_min (hτ_mem j hj).1 ht.1, min_le_right _ _⟩
    have hσ_int : ∀ j < m, IntervalIntegrable g_osc volume (σ j) (σ (j + 1)) := fun j hj ↦
      hg_int.mono_set (by
        rw [Set.uIcc_of_le (hσ_mono j hj), Set.uIcc_of_le hB]
        exact Set.Icc_subset_Icc (hσ_mem j (Nat.le_of_succ_le hj)).1
          ((hσ_mem (j + 1) hj).2.trans ht.2))
    have hsum_eq : ∫ s in (0 : ℝ)..t, g_osc s =
        ∑ j ∈ Finset.range m, ∫ s in (σ j)..(σ (j + 1)), g_osc s := by
      have hprefix : ∀ k ≤ m, ∫ s in (0 : ℝ)..(σ k), g_osc s =
          ∑ j ∈ Finset.range k, ∫ s in (σ j)..(σ (j + 1)), g_osc s := by
        intro k hk
        induction k with
        | zero => simp [hσ_zero]
        | succ k ih =>
            have h0k : IntervalIntegrable g_osc volume 0 (σ k) :=
              hg_int.mono_set (by
                rw [Set.uIcc_of_le (hσ_mem k (Nat.le_of_succ_le hk)).1, Set.uIcc_of_le hB]
                exact Set.Icc_subset_Icc_right ((hσ_mem k (Nat.le_of_succ_le hk)).2.trans ht.2))
            rw [Finset.sum_range_succ, ← ih (Nat.le_of_succ_le hk),
              intervalIntegral.integral_add_adjacent_intervals h0k (hσ_int k hk)]
      simpa [hσ_end] using hprefix m le_rfl
    have hcell_bound : ∀ j ∈ Finset.range m,
        ‖∫ s in (σ j)..(σ (j + 1)), g_osc s‖ ≤
          2 * L_x * ε * M_F * T * (σ (j + 1) - σ j) + 2 * M_F * T := fun j hj ↦ by
      rw [Finset.mem_range] at hj
      rcases eq_or_lt_of_le (hσ_mono j hj) with hσ_eq | hσ_lt
      · rw [hσ_eq, intervalIntegral.integral_same, norm_zero, sub_self]
        positivity
      · have hσj_lt_t : σ j < t := hσ_lt.trans_le (hσ_mem (j + 1) hj).2
        have hτj_lt_t : τ j < t := by
          by_contra h
          push Not at h
          have heq : σ j = t := min_eq_right h
          linarith
        have hσj_eq : σ j = τ j := min_eq_left hτj_lt_t.le
        have hσj1_le : σ (j + 1) ≤ τ (j + 1) := min_le_left _ _
        have ha_mem : σ j ∈ Set.Icc 0 B :=
          ⟨(hσ_mem j (Nat.le_of_succ_le hj)).1, (hσ_mem j (Nat.le_of_succ_le hj)).2.trans ht.2⟩
        have hb_mem : σ (j + 1) ∈ Set.Icc 0 B :=
          ⟨(hσ_mem (j + 1) hj).1, (hσ_mem (j + 1) hj).2.trans ht.2⟩
        let u₀ : U := u_val j
        let g_u0 : ℝ → E := fun s ↦ F s (x_av s) u₀ - averagedField T F (x_av s) u₀
        have hg_u0_int : IntervalIntegrable g_u0 volume (σ j) (σ (j + 1)) :=
          (hcell_int j hj).mono_set (by
            rw [Set.uIcc_of_le hσ_lt.le, Set.uIcc_of_le (hτ_mono j hj)]
            exact Set.Icc_subset_Icc hσj_eq.symm.le hσj1_le)
        have hcongr : ∫ s in (σ j)..(σ (j + 1)), g_osc s =
            ∫ s in (σ j)..(σ (j + 1)), g_u0 s := by
          have hne : ∀ᵐ s ∂volume, s ≠ σ (j + 1) := ae_iff.mpr (by simp)
          refine intervalIntegral.integral_congr_ae ?_
          filter_upwards [hne] with s hs_ne hs_mem
          rw [Set.uIoc_of_le hσ_lt.le] at hs_mem
          have hs_ioo : s ∈ Set.Ioo (τ j) (τ (j + 1)) :=
            ⟨hσj_eq ▸ hs_mem.1, lt_of_lt_of_le (lt_of_le_of_ne hs_mem.2 hs_ne) hσj1_le⟩
          simp [g_osc, g_u0, u₀, huav_pc j hj s hs_ioo]
        let p : ℕ := Nat.floor ((σ (j + 1) - σ j) / T)
        have hp_le : (p : ℝ) * T ≤ σ (j + 1) - σ j :=
          (le_div_iff₀ hT).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hσ_lt.le) hT.le))
        have hp_lt : σ (j + 1) - σ j < ((p : ℝ) + 1) * T :=
          (div_lt_iff₀ hT).mp (Nat.lt_floor_add_one ((σ (j + 1) - σ j) / T))
        let grid : ℕ → ℝ := fun q ↦ σ j + (q : ℝ) * T
        have hσj_nn : 0 ≤ σ j := (hσ_mem j (Nat.le_of_succ_le hj)).1
        have hgrid_mem : ∀ q ≤ p, grid q ∈ Set.Icc (σ j) (σ (j + 1)) := fun q hq ↦ by
          have hqT : (q : ℝ) * T ≤ (p : ℝ) * T :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hq) hT.le
          exact ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg q) hT.le),
            by dsimp [grid]; linarith⟩
        have hperiod_step : ∀ q < p,
            ‖∫ s in (grid q)..(grid (q + 1)), g_u0 s‖ ≤ 2 * L_x * ε * M_F * T ^ 2 := by
          intro q hq
          have hq_mem : grid q ∈ Set.Icc 0 B :=
            ⟨ha_mem.1.trans (hgrid_mem q (Nat.le_of_succ_le hq)).1,
              (hgrid_mem q (Nat.le_of_succ_le hq)).2.trans hb_mem.2⟩
          have hq1_mem : grid (q + 1) ∈ Set.Icc 0 B :=
            ⟨ha_mem.1.trans (hgrid_mem (q + 1) hq).1,
              (hgrid_mem (q + 1) hq).2.trans hb_mem.2⟩
          have hgrid_eq : grid (q + 1) = grid q + T := by
            dsimp [grid]; rw [Nat.cast_succ]; ring
          let x₀ : E := x_av (grid q)
          let h_frozen : ℝ → E := fun s ↦ F s x₀ u₀ - averagedField T F x₀ u₀
          have hh_per : Function.Periodic h_frozen T := fun s ↦ by
            simp [h_frozen, hF_per s x₀ u₀]
          have hh_int : IntervalIntegrable h_frozen volume (grid q) (grid (q + 1)) :=
            (Function.Periodic.intervalIntegrable₀ (fun s ↦ hF_per s x₀ u₀) hT.ne'
              (hF_int x₀ u₀) (grid q) (grid (q + 1))).sub intervalIntegrable_const
          have hh_zero : ∫ s in (grid q)..(grid (q + 1)), h_frozen s = 0 := by
            rw [hgrid_eq, hh_per.intervalIntegral_add_eq (grid q) 0, zero_add]
            exact integral_sub_periodAvgVec_eq_zero hT.ne' (hF_int x₀ u₀)
          have hgu0_sub : IntervalIntegrable g_u0 volume (grid q) (grid (q + 1)) :=
            hg_u0_int.mono_set (by
              have hq_le : grid q ≤ grid (q + 1) := by dsimp [grid]; rw [Nat.cast_succ]; linarith
              rw [Set.uIcc_of_le hq_le, Set.uIcc_of_le hσ_lt.le]
              exact Set.Icc_subset_Icc (hgrid_mem q (Nat.le_of_succ_le hq)).1
                (hgrid_mem (q + 1) hq).2)
          rw [← sub_zero (∫ s in (grid q)..(grid (q + 1)), g_u0 s), ← hh_zero,
            ← intervalIntegral.integral_sub hgu0_sub hh_int]
          have hpt : ∀ s ∈ Set.uIoc (grid q) (grid (q + 1)),
              ‖g_u0 s - h_frozen s‖ ≤ 2 * L_x * ε * M_F * T := fun s hs ↦ by
            have hq_le : grid q ≤ grid (q + 1) := by dsimp [grid]; rw [Nat.cast_succ]; linarith
            rw [Set.uIoc_of_le hq_le] at hs
            have hs_mem : s ∈ Set.Icc 0 B :=
              ⟨hq_mem.1.trans hs.1.le, hs.2.trans hq1_mem.2⟩
            have hx_diff : ‖x_av s - x₀‖ ≤ ε * M_F * T := by
              have h1 := hxav_lip (grid q) s hq_mem hs_mem hs.1.le
              have h2 : ε * M_F * (s - grid q) ≤ ε * M_F * T :=
                mul_le_mul_of_nonneg_left (by linarith [hs.2, hgrid_eq]) (by positivity)
              exact h1.trans h2
            have h1 : ‖F s (x_av s) u₀ - F s x₀ u₀‖ ≤ L_x * (ε * M_F * T) :=
              (hF_lipX s (x_av s) (hxav_mem s hs_mem) x₀ (hxav_mem (grid q) hq_mem) u₀).trans
                (mul_le_mul_of_nonneg_left hx_diff hLx)
            have h2 : ‖averagedField T F (x_av s) u₀ - averagedField T F x₀ u₀‖ ≤
                L_x * (ε * M_F * T) :=
              (hFav_lipX (x_av s) (hxav_mem s hs_mem) x₀ (hxav_mem (grid q) hq_mem) u₀).trans
                (mul_le_mul_of_nonneg_left hx_diff hLx)
            have hsub_eq : g_u0 s - h_frozen s =
                (F s (x_av s) u₀ - F s x₀ u₀) -
                  (averagedField T F (x_av s) u₀ - averagedField T F x₀ u₀) := by
              dsimp [g_u0, h_frozen]; abel
            rw [hsub_eq]
            exact (norm_sub_le _ _).trans (by linarith)
          have hle_const := intervalIntegral.norm_integral_le_of_norm_le_const hpt
          have hlen : |grid (q + 1) - grid q| = T := by
            rw [hgrid_eq, add_sub_cancel_left, abs_of_pos hT]
          rw [hlen] at hle_const
          nlinarith
        have hsplit_p : ∫ s in (σ j)..(σ (j + 1)), g_u0 s =
            (∑ q ∈ Finset.range p, ∫ s in (grid q)..(grid (q + 1)), g_u0 s) +
              ∫ s in (grid p)..(σ (j + 1)), g_u0 s := by
          have hprefix : ∀ r ≤ p, ∫ s in (σ j)..(grid r), g_u0 s =
              ∑ q ∈ Finset.range r, ∫ s in (grid q)..(grid (q + 1)), g_u0 s := by
            intro r hr
            induction r with
            | zero => simp [grid]
            | succ r ihr =>
                have h0r : IntervalIntegrable g_u0 volume (σ j) (grid r) :=
                  hg_u0_int.mono_set (by
                    have hr_le : σ j ≤ grid r := (hgrid_mem r (Nat.le_of_succ_le hr)).1
                    rw [Set.uIcc_of_le hr_le, Set.uIcc_of_le hσ_lt.le]
                    exact Set.Icc_subset_Icc le_rfl (hgrid_mem r (Nat.le_of_succ_le hr)).2)
                have hr1 : IntervalIntegrable g_u0 volume (grid r) (grid (r + 1)) :=
                  hg_u0_int.mono_set (by
                    have hle : grid r ≤ grid (r + 1) := by
                      dsimp [grid]; rw [Nat.cast_succ]; linarith
                    rw [Set.uIcc_of_le hle, Set.uIcc_of_le hσ_lt.le]
                    exact Set.Icc_subset_Icc (hgrid_mem r (Nat.le_of_succ_le hr)).1
                      (hgrid_mem (r + 1) hr).2)
                rw [Finset.sum_range_succ, ← ihr (Nat.le_of_succ_le hr),
                  intervalIntegral.integral_add_adjacent_intervals h0r hr1]
          have h0p : IntervalIntegrable g_u0 volume (σ j) (grid p) :=
            hg_u0_int.mono_set (by
              rw [Set.uIcc_of_le (hgrid_mem p le_rfl).1, Set.uIcc_of_le hσ_lt.le]
              exact Set.Icc_subset_Icc le_rfl (hgrid_mem p le_rfl).2)
          have hp1 : IntervalIntegrable g_u0 volume (grid p) (σ (j + 1)) :=
            hg_u0_int.mono_set (by
              rw [Set.uIcc_of_le (hgrid_mem p le_rfl).2, Set.uIcc_of_le hσ_lt.le]
              exact Set.Icc_subset_Icc (hgrid_mem p le_rfl).1 le_rfl)
          rw [← intervalIntegral.integral_add_adjacent_intervals h0p hp1, hprefix p le_rfl]
        have hsum_p_bd : ‖∑ q ∈ Finset.range p, ∫ s in (grid q)..(grid (q + 1)), g_u0 s‖ ≤
            2 * L_x * ε * M_F * T * (σ (j + 1) - σ j) := by
          calc ‖∑ q ∈ Finset.range p, ∫ s in (grid q)..(grid (q + 1)), g_u0 s‖
              ≤ ∑ q ∈ Finset.range p, ‖∫ s in (grid q)..(grid (q + 1)), g_u0 s‖ := norm_sum_le _ _
            _ ≤ ∑ _q ∈ Finset.range p, (2 * L_x * ε * M_F * T ^ 2) :=
                Finset.sum_le_sum fun q hq ↦ hperiod_step q (Finset.mem_range.mp hq)
            _ = (p : ℝ) * (2 * L_x * ε * M_F * T ^ 2) := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            _ = 2 * L_x * ε * M_F * T * ((p : ℝ) * T) := by ring
            _ ≤ 2 * L_x * ε * M_F * T * (σ (j + 1) - σ j) := by gcongr
        have hrem_bd : ‖∫ s in (grid p)..(σ (j + 1)), g_u0 s‖ ≤ 2 * M_F * T := by
          have hgp_le : grid p ≤ σ (j + 1) := (hgrid_mem p le_rfl).2
          have hpt : ∀ s ∈ Set.uIoc (grid p) (σ (j + 1)), ‖g_u0 s‖ ≤ 2 * M_F := fun s hs ↦ by
            rw [Set.uIoc_of_le hgp_le] at hs
            have hs_mem : s ∈ Set.Icc 0 B :=
              ⟨ha_mem.1.trans ((hgrid_mem p le_rfl).1.trans hs.1.le), hs.2.trans hb_mem.2⟩
            have h1 := hF_bd s (x_av s) (hxav_mem s hs_mem) u₀
            have h2 := hFav_bd (x_av s) (hxav_mem s hs_mem) u₀
            exact (norm_sub_le _ _).trans (by linarith)
          have hle_const := intervalIntegral.norm_integral_le_of_norm_le_const hpt
          rw [abs_of_nonneg (sub_nonneg.mpr hgp_le)] at hle_const
          have hlen_lt : σ (j + 1) - grid p < T := by dsimp [grid]; linarith
          calc ‖∫ s in (grid p)..(σ (j + 1)), g_u0 s‖
              ≤ (2 * M_F) * (σ (j + 1) - grid p) := hle_const
            _ ≤ (2 * M_F) * T := mul_le_mul_of_nonneg_left hlen_lt.le (by positivity)
            _ = 2 * M_F * T := by ring
        rw [hcongr, hsplit_p]
        exact (norm_add_le _ _).trans (add_le_add hsum_p_bd hrem_bd)
    have htel : ∑ j ∈ Finset.range m, (σ (j + 1) - σ j) = t := by
      simpa [hσ_zero, hσ_end] using Finset.sum_range_sub (fun j ↦ σ j) m
    have hL_prod : 2 * L_x * ε * M_F * T * t ≤ 2 * L_x * M_F * L * T := by
      have h1 : 2 * L_x * ε * M_F * T * t ≤ 2 * L_x * ε * M_F * T * B :=
        mul_le_mul_of_nonneg_left ht.2 (by positivity)
      have h2 : 2 * L_x * ε * M_F * T * B = 2 * L_x * M_F * L * T := by
        dsimp [B]; field_simp [hε.ne']
      linarith
    calc ‖∫ s in (0 : ℝ)..t, g_osc s‖
        = ‖∑ j ∈ Finset.range m, ∫ s in (σ j)..(σ (j + 1)), g_osc s‖ := by rw [hsum_eq]
      _ ≤ ∑ j ∈ Finset.range m, ‖∫ s in (σ j)..(σ (j + 1)), g_osc s‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range m, (2 * L_x * ε * M_F * T * (σ (j + 1) - σ j) + 2 * M_F * T) :=
          Finset.sum_le_sum hcell_bound
      _ = 2 * L_x * ε * M_F * T * (∑ j ∈ Finset.range m, (σ (j + 1) - σ j)) +
          (m : ℝ) * (2 * M_F * T) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul]
      _ = 2 * L_x * ε * M_F * T * t + 2 * (m : ℝ) * M_F * T := by rw [htel]; ring
      _ ≤ 2 * L_x * M_F * L * T + 2 * (m : ℝ) * M_F * T := by linarith
  have hηu : 0 ≤ η_u :=
    (mul_nonneg hε.le (intervalIntegral.integral_nonneg hB fun _ _ ↦ norm_nonneg _)).trans hu_L1
  let C₀ : ℝ :=
    ‖x 0 - x_av 0‖ + L_u * η_u + (2 * L_x * M_F * L * T + 2 * (m : ℝ) * M_F * T) * ε
  have hC₀ : 0 ≤ C₀ := by positivity
  have hgron : ∀ t ∈ Set.Icc 0 B,
      ‖x t - x_av t‖ ≤ C₀ + (ε * L_x) * ∫ s in (0 : ℝ)..t, ‖x s - x_av s‖ := fun t ht ↦ by
    have hx_t : IntervalIntegrable (fun s ↦ F s (x s) (u s)) volume 0 t :=
      hx_int.mono_set
        (by rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le hB]; exact Set.Icc_subset_Icc_right ht.2)
    have hxav_t : IntervalIntegrable (fun s ↦ averagedField T F (x_av s) (u_av s)) volume 0 t :=
      hxav_int.mono_set
        (by rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le hB]; exact Set.Icc_subset_Icc_right ht.2)
    have hFxav_t : IntervalIntegrable (fun s ↦ F s (x_av s) (u s)) volume 0 t :=
      hF_xav_int.mono_set
        (by rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le hB]; exact Set.Icc_subset_Icc_right ht.2)
    have hFxavuav_t : IntervalIntegrable (fun s ↦ F s (x_av s) (u_av s)) volume 0 t :=
      hF_xav_uav_int.mono_set
        (by rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le hB]; exact Set.Icc_subset_Icc_right ht.2)
    have hudiff_t : IntervalIntegrable (fun s ↦ ‖u s - u_av s‖) volume 0 t :=
      hu_diff_int.mono_set
        (by rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le hB]; exact Set.Icc_subset_Icc_right ht.2)
    have hudiff_tB : IntervalIntegrable (fun s ↦ ‖u s - u_av s‖) volume t B :=
      hu_diff_int.mono_set
        (by rw [Set.uIcc_of_le ht.2, Set.uIcc_of_le hB]; exact Set.Icc_subset_Icc_left ht.1)
    have hsplit : x t - x_av t = (x 0 - x_av 0) +
        ε • ((∫ s in (0 : ℝ)..t, (F s (x s) (u s) - F s (x_av s) (u s))) +
          ((∫ s in (0 : ℝ)..t, (F s (x_av s) (u s) - F s (x_av s) (u_av s))) +
            ∫ s in (0 : ℝ)..t, (F s (x_av s) (u_av s) - averagedField T F (x_av s) (u_av s)))) := by
      rw [hx_sol t ht, hxav_sol t ht]
      have hi1 := intervalIntegral.integral_sub hx_t hFxav_t
      have hi2 := intervalIntegral.integral_sub hFxav_t hFxavuav_t
      have hi3 := intervalIntegral.integral_sub hFxavuav_t hxav_t
      rw [hi1, hi2, hi3]
      simp only [sub_add_sub_cancel, smul_sub]
      abel
    have h1 : ‖∫ s in (0 : ℝ)..t, (F s (x s) (u s) - F s (x_av s) (u s))‖ ≤
        L_x * ∫ s in (0 : ℝ)..t, ‖x s - x_av s‖ := by
      rw [← intervalIntegral.integral_const_mul]
      have hlip_int : IntervalIntegrable (fun s ↦ L_x * ‖x s - x_av s‖) volume 0 t :=
        (((hx_cont.sub hxav_cont).mono (Set.Icc_subset_Icc_right ht.2)).norm.const_mul
          L_x).intervalIntegrable_of_Icc ht.1
      refine intervalIntegral.norm_integral_le_of_norm_le ht.1 ?_ hlip_int
      filter_upwards with s hs
      exact hF_lipX s (x s) (hx_mem s ⟨hs.1.le, hs.2.trans ht.2⟩)
        (x_av s) (hxav_mem s ⟨hs.1.le, hs.2.trans ht.2⟩) (u s)
    have h2 : ε * ‖∫ s in (0 : ℝ)..t, (F s (x_av s) (u s) - F s (x_av s) (u_av s))‖ ≤
        L_u * η_u := by
      have hi : ‖∫ s in (0 : ℝ)..t, (F s (x_av s) (u s) - F s (x_av s) (u_av s))‖ ≤
          L_u * ∫ s in (0 : ℝ)..t, ‖u s - u_av s‖ := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.norm_integral_le_of_norm_le ht.1 ?_ (hudiff_t.const_mul L_u)
        filter_upwards with s hs
        exact hF_lipU s (x_av s) (hxav_mem s ⟨hs.1.le, hs.2.trans ht.2⟩) (u s) (u_av s)
      have hmono : ∫ s in (0 : ℝ)..t, ‖u s - u_av s‖ ≤ ∫ s in (0 : ℝ)..B, ‖u s - u_av s‖ := by
        have hadj := intervalIntegral.integral_add_adjacent_intervals hudiff_t hudiff_tB
        have hnn : 0 ≤ ∫ s in t..B, ‖u s - u_av s‖ :=
          intervalIntegral.integral_nonneg ht.2 fun _ _ ↦ norm_nonneg _
        linarith
      calc ε * ‖∫ s in (0 : ℝ)..t, (F s (x_av s) (u s) - F s (x_av s) (u_av s))‖
          ≤ ε * (L_u * ∫ s in (0 : ℝ)..t, ‖u s - u_av s‖) :=
            mul_le_mul_of_nonneg_left hi hε.le
        _ ≤ ε * (L_u * ∫ s in (0 : ℝ)..B, ‖u s - u_av s‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmono hLu) hε.le
        _ = L_u * (ε * ∫ s in (0 : ℝ)..B, ‖u s - u_av s‖) := by ring
        _ ≤ L_u * η_u := mul_le_mul_of_nonneg_left hu_L1 hLu
    let I_tot : E :=
      (∫ s in (0 : ℝ)..t, (F s (x s) (u s) - F s (x_av s) (u s))) +
        ((∫ s in (0 : ℝ)..t, (F s (x_av s) (u s) - F s (x_av s) (u_av s))) +
          ∫ s in (0 : ℝ)..t, (F s (x_av s) (u_av s) - averagedField T F (x_av s) (u_av s)))
    have hnorm_sum : ‖I_tot‖ ≤
        L_x * (∫ s in (0 : ℝ)..t, ‖x s - x_av s‖) +
          ‖∫ s in (0 : ℝ)..t, (F s (x_av s) (u s) - F s (x_av s) (u_av s))‖ +
          (2 * L_x * M_F * L * T + 2 * (m : ℝ) * M_F * T) := by
      have ha1 := norm_add_le
        (∫ s in (0 : ℝ)..t, (F s (x s) (u s) - F s (x_av s) (u s)))
        ((∫ s in (0 : ℝ)..t, (F s (x_av s) (u s) - F s (x_av s) (u_av s))) +
          ∫ s in (0 : ℝ)..t, (F s (x_av s) (u_av s) - averagedField T F (x_av s) (u_av s)))
      have ha2 := norm_add_le
        (∫ s in (0 : ℝ)..t, (F s (x_av s) (u s) - F s (x_av s) (u_av s)))
        (∫ s in (0 : ℝ)..t, (F s (x_av s) (u_av s) - averagedField T F (x_av s) (u_av s)))
      have hosc := hosc_bound t ht
      change ‖I_tot‖ ≤ _
      linarith
    have hsplit' : x t - x_av t = (x 0 - x_av 0) + ε • I_tot := hsplit
    rw [hsplit']
    calc ‖(x 0 - x_av 0) + ε • I_tot‖
        ≤ ‖x 0 - x_av 0‖ + ε * ‖I_tot‖ :=
          (norm_add_le _ _).trans (by rw [norm_smul, Real.norm_of_nonneg hε.le])
      _ ≤ ‖x 0 - x_av 0‖ + ε * (L_x * (∫ s in (0 : ℝ)..t, ‖x s - x_av s‖) +
            ‖∫ s in (0 : ℝ)..t, (F s (x_av s) (u s) - F s (x_av s) (u_av s))‖ +
            (2 * L_x * M_F * L * T + 2 * (m : ℝ) * M_F * T)) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hnorm_sum hε.le)
      _ = ‖x 0 - x_av 0‖ +
            ε * ‖∫ s in (0 : ℝ)..t, (F s (x_av s) (u s) - F s (x_av s) (u_av s))‖ +
            (2 * L_x * M_F * L * T + 2 * (m : ℝ) * M_F * T) * ε +
            (ε * L_x) * ∫ s in (0 : ℝ)..t, ‖x s - x_av s‖ := by ring
      _ ≤ C₀ + (ε * L_x) * ∫ s in (0 : ℝ)..t, ‖x s - x_av s‖ := by
          dsimp [C₀]; linarith
  have hexp := le_mul_exp_of_le_add_integral hB (mul_nonneg hε.le hLx)
    (hx_cont.sub hxav_cont).norm hgron
  intro t ht
  have hrate : (ε * L_x) * t ≤ L_x * L := by
    have h1 : (ε * L_x) * t ≤ (ε * L_x) * B := mul_le_mul_of_nonneg_left ht.2 (by positivity)
    have h2 : (ε * L_x) * B = L_x * L := by dsimp [B]; field_simp [hε.ne']
    linarith
  exact (hexp t ht).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hrate) hC₀)

end AveragingTheorems

section InfiniteHorizonAveraging

variable {E : Type*} [NormedAddCommGroup E]

/-- **Infinite-horizon practical exponential stability via window-reset averaging**:
if `x : ℝ → E` is continuous on `[0, ∞)`, `‖x 0 - xStar‖ ≤ R / 2` (`R > 0`), and on every
window `[k * (L / ε), (k + 1) * (L / ε)]` (`L = Real.log 2 / lam`, `lam > 0`) any prefix
staying inside `Metric.closedBall xStar R` tracks an exponentially contracting averaged curve
within `C_win * ε` where `4 * C_win * ε < R`, then `x t ∈ Metric.closedBall xStar R` for all
`t ≥ 0` and `‖x t - xStar‖ ≤ Real.exp (-lam * ε * t) * ‖x 0 - xStar‖ + 3 * C_win * ε`. -/
theorem norm_sub_equilibrium_le_of_periodicAveraging
    {xStar : E} {R lam C_win ε : ℝ}
    (hR : 0 < R) (hlam : 0 < lam) (hC : 0 ≤ C_win) (hε : 0 < ε)
    (h_small : 4 * C_win * ε < R)
    {x : ℝ → E} (hx_cont : ContinuousOn x (Set.Ici 0))
    (hx₀ : ‖x 0 - xStar‖ ≤ R / 2)
    (hwin : ∀ (k : ℕ) (t₁ : ℝ),
      t₁ ∈ Set.Icc ((k : ℝ) * (Real.log 2 / lam / ε))
        (((k + 1 : ℕ) : ℝ) * (Real.log 2 / lam / ε)) →
      (∀ s ∈ Set.Icc ((k : ℝ) * (Real.log 2 / lam / ε)) t₁, ‖x s - xStar‖ ≤ R) →
      ∃ y : ℝ → E,
        (∀ s ∈ Set.Icc ((k : ℝ) * (Real.log 2 / lam / ε)) t₁,
          ‖y s - xStar‖ ≤
            Real.exp (-lam * ε * (s - (k : ℝ) * (Real.log 2 / lam / ε))) *
              ‖x ((k : ℝ) * (Real.log 2 / lam / ε)) - xStar‖) ∧
        (∀ s ∈ Set.Icc ((k : ℝ) * (Real.log 2 / lam / ε)) t₁, ‖x s - y s‖ ≤ C_win * ε)) :
    ∀ t ≥ 0,
      ‖x t - xStar‖ ≤ R ∧
      ‖x t - xStar‖ ≤ Real.exp (-lam * ε * t) * ‖x 0 - xStar‖ + 3 * C_win * ε := by
  let L : ℝ := Real.log 2 / lam
  let τw : ℝ := L / ε
  have hL_pos : 0 < L := div_pos (Real.log_pos (by norm_num)) hlam
  have hτw_pos : 0 < τw := div_pos hL_pos hε
  have hexp_half : Real.exp (-lam * ε * τw) = 1 / 2 := by
    have h1 : -lam * ε * τw = -Real.log 2 := by
      dsimp [τw, L]
      field_simp [hlam.ne', hε.ne']
    rw [h1, Real.exp_neg, Real.exp_log (by norm_num), one_div]
  have hind : ∀ k : ℕ,
      ‖x ((k : ℝ) * τw) - xStar‖ ≤
        (1 / 2 : ℝ) ^ k * ‖x 0 - xStar‖ + 2 * C_win * ε * (1 - (1 / 2 : ℝ) ^ k) ∧
      ‖x ((k : ℝ) * τw) - xStar‖ ≤ R / 2 ∧
      ∀ s ∈ Set.Icc ((k : ℝ) * τw) (((k + 1 : ℕ) : ℝ) * τw), ‖x s - xStar‖ ≤ R := by
    intro k
    induction k with
    | zero =>
        have hk0 : ‖x ((0 : ℕ) * τw) - xStar‖ ≤ R / 2 := by simpa using hx₀
        have hk_ball : ∀ s ∈ Set.Icc ((0 : ℕ) * τw) (((1 : ℕ) : ℝ) * τw), ‖x s - xStar‖ ≤ R := by
          intro s hs
          by_contra hnot
          push Not at hnot
          have hcont_sub : ContinuousOn (fun r ↦ ‖x r - xStar‖ - R)
              (Set.Icc ((0 : ℕ) * τw) s) :=
            ((hx_cont.mono (fun r hr ↦ by simpa using hr.1)).sub continuousOn_const).norm.sub
              continuousOn_const
          obtain ⟨t₁, ht₁, ht₁_eq, ht₁_le⟩ := exists_first_nonneg_of_continuousOn hs.1
            hcont_sub (by simp only [Nat.cast_zero, zero_mul]; linarith) (by linarith)
          have hmem : t₁ ∈ Set.Icc ((0 : ℕ) * τw) (((1 : ℕ) : ℝ) * τw) :=
            ⟨ht₁.1.le, ht₁.2.trans hs.2⟩
          obtain ⟨y, hy1, hy2⟩ := hwin 0 t₁ hmem (fun r hr ↦ by
            rcases eq_or_lt_of_le hr.2 with rfl | hlt
            · linarith [ht₁_eq]
            · linarith [ht₁_le r ⟨hr.1, hlt⟩])
          have hyt₁ : ‖y t₁ - xStar‖ ≤ ‖x 0 - xStar‖ := by
            have h := hy1 t₁ ⟨ht₁.1.le, le_rfl⟩
            have hexp1 : Real.exp (-lam * ε * (t₁ - (0 : ℕ) * τw)) ≤ 1 :=
              Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
                (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam.le) hε.le)
                (sub_nonneg.mpr ht₁.1.le))
            simpa using h.trans (mul_le_of_le_one_left (norm_nonneg _) hexp1)
          have hxt₁ : ‖x t₁ - xStar‖ ≤ R / 2 + C_win * ε := by
            calc ‖x t₁ - xStar‖ = ‖(x t₁ - y t₁) + (y t₁ - xStar)‖ := by rw [sub_add_sub_cancel]
              _ ≤ ‖x t₁ - y t₁‖ + ‖y t₁ - xStar‖ := norm_add_le _ _
              _ ≤ C_win * ε + ‖x 0 - xStar‖ := add_le_add (hy2 t₁ ⟨ht₁.1.le, le_rfl⟩) hyt₁
              _ ≤ R / 2 + C_win * ε := by linarith
          linarith
        refine ⟨by simp, hk0, hk_ball⟩
    | succ k ih =>
        rcases ih with ⟨ih_bound, ih_half, ih_ball⟩
        have hk_mem : ((k + 1 : ℕ) : ℝ) * τw ∈
            Set.Icc ((k : ℝ) * τw) (((k + 1 : ℕ) : ℝ) * τw) :=
          ⟨by rw [Nat.cast_succ]; nlinarith, le_rfl⟩
        obtain ⟨y, hy1, hy2⟩ := hwin k (((k + 1 : ℕ) : ℝ) * τw) hk_mem ih_ball
        have hstep : ‖x (((k + 1 : ℕ) : ℝ) * τw) - xStar‖ ≤
            (1 / 2 : ℝ) * ‖x ((k : ℝ) * τw) - xStar‖ + C_win * ε := by
          have hy_end := hy1 (((k + 1 : ℕ) : ℝ) * τw) hk_mem
          have hdiff : ((k + 1 : ℕ) : ℝ) * τw - (k : ℝ) * τw = τw := by
            rw [Nat.cast_succ]; ring
          rw [hdiff, hexp_half] at hy_end
          have hx_end := hy2 (((k + 1 : ℕ) : ℝ) * τw) hk_mem
          calc ‖x (((k + 1 : ℕ) : ℝ) * τw) - xStar‖
              = ‖(x (((k + 1 : ℕ) : ℝ) * τw) - y (((k + 1 : ℕ) : ℝ) * τw)) +
                  (y (((k + 1 : ℕ) : ℝ) * τw) - xStar)‖ := by rw [sub_add_sub_cancel]
            _ ≤ ‖x (((k + 1 : ℕ) : ℝ) * τw) - y (((k + 1 : ℕ) : ℝ) * τw)‖ +
                  ‖y (((k + 1 : ℕ) : ℝ) * τw) - xStar‖ := norm_add_le _ _
            _ ≤ C_win * ε + (1 / 2 : ℝ) * ‖x ((k : ℝ) * τw) - xStar‖ :=
                add_le_add hx_end hy_end
            _ = (1 / 2 : ℝ) * ‖x ((k : ℝ) * τw) - xStar‖ + C_win * ε := by ring
        have hk1_bound : ‖x (((k + 1 : ℕ) : ℝ) * τw) - xStar‖ ≤
            (1 / 2 : ℝ) ^ (k + 1) * ‖x 0 - xStar‖ +
              2 * C_win * ε * (1 - (1 / 2 : ℝ) ^ (k + 1)) := by
          rw [pow_succ']
          linarith
        have hk1_half : ‖x (((k + 1 : ℕ) : ℝ) * τw) - xStar‖ ≤ R / 2 := by linarith
        have hk1_ball : ∀ s ∈ Set.Icc (((k + 1 : ℕ) : ℝ) * τw) (((k + 2 : ℕ) : ℝ) * τw),
            ‖x s - xStar‖ ≤ R := by
          intro s hs
          by_contra hnot
          push Not at hnot
          have ha_nn : 0 ≤ ((k + 1 : ℕ) : ℝ) * τw := by positivity
          have hx_sub : ContinuousOn x (Set.Icc (((k + 1 : ℕ) : ℝ) * τw) s) :=
            hx_cont.mono (fun r hr ↦ ha_nn.trans hr.1)
          have hcont_sub : ContinuousOn (fun r ↦ ‖x r - xStar‖ - R)
              (Set.Icc (((k + 1 : ℕ) : ℝ) * τw) s) :=
            (hx_sub.sub continuousOn_const).norm.sub continuousOn_const
          obtain ⟨t₁, ht₁, ht₁_eq, ht₁_le⟩ := exists_first_nonneg_of_continuousOn hs.1
            hcont_sub (by linarith) (by linarith)
          have hmem : t₁ ∈ Set.Icc (((k + 1 : ℕ) : ℝ) * τw) (((k + 2 : ℕ) : ℝ) * τw) :=
            ⟨ht₁.1.le, ht₁.2.trans hs.2⟩
          obtain ⟨y', hy'1, hy'2⟩ := hwin (k + 1) t₁ hmem (fun r hr ↦ by
            rcases eq_or_lt_of_le hr.2 with rfl | hlt
            · linarith [ht₁_eq]
            · linarith [ht₁_le r ⟨hr.1, hlt⟩])
          have hyt₁ : ‖y' t₁ - xStar‖ ≤ ‖x (((k + 1 : ℕ) : ℝ) * τw) - xStar‖ := by
            have h := hy'1 t₁ ⟨ht₁.1.le, le_rfl⟩
            have hexp1 : Real.exp (-lam * ε * (t₁ - ((k + 1 : ℕ) : ℝ) * τw)) ≤ 1 :=
              Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
                (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam.le) hε.le)
                (sub_nonneg.mpr ht₁.1.le))
            exact h.trans (mul_le_of_le_one_left (norm_nonneg _) hexp1)
          have hxt₁ : ‖x t₁ - xStar‖ ≤ R / 2 + C_win * ε := by
            calc ‖x t₁ - xStar‖
                = ‖(x t₁ - y' t₁) + (y' t₁ - xStar)‖ := by rw [sub_add_sub_cancel]
              _ ≤ ‖x t₁ - y' t₁‖ + ‖y' t₁ - xStar‖ := norm_add_le _ _
              _ ≤ C_win * ε + ‖x (((k + 1 : ℕ) : ℝ) * τw) - xStar‖ :=
                  add_le_add (hy'2 t₁ ⟨ht₁.1.le, le_rfl⟩) hyt₁
              _ ≤ R / 2 + C_win * ε := by linarith
          linarith
        exact ⟨hk1_bound, hk1_half, hk1_ball⟩
  intro t ht
  let k : ℕ := Nat.floor (t / τw)
  have hk_le : (k : ℝ) * τw ≤ t :=
    (le_div_iff₀ hτw_pos).mp (Nat.floor_le (div_nonneg ht hτw_pos.le))
  have ht_lt : t < ((k + 1 : ℕ) : ℝ) * τw := by
    rw [Nat.cast_succ]
    exact (div_lt_iff₀ hτw_pos).mp (Nat.lt_floor_add_one (t / τw))
  have ht_mem : t ∈ Set.Icc ((k : ℝ) * τw) (((k + 1 : ℕ) : ℝ) * τw) := ⟨hk_le, ht_lt.le⟩
  rcases hind k with ⟨hk_bound, _, hk_ball⟩
  refine ⟨hk_ball t ht_mem, ?_⟩
  obtain ⟨y, hy1, hy2⟩ := hwin k (((k + 1 : ℕ) : ℝ) * τw)
    ⟨by rw [Nat.cast_succ]; nlinarith, le_rfl⟩ hk_ball
  have hyt := hy1 t ht_mem
  change ‖y t - xStar‖ ≤
    Real.exp (-lam * ε * (t - (k : ℝ) * τw)) * ‖x ((k : ℝ) * τw) - xStar‖ at hyt
  have hxt := hy2 t ht_mem
  have hexp_k : (1 / 2 : ℝ) ^ k = Real.exp (-lam * ε * ((k : ℝ) * τw)) := by
    rw [← hexp_half, ← Real.exp_nat_mul]
    congr 1
    ring
  have hexp_prod : Real.exp (-lam * ε * (t - (k : ℝ) * τw)) * (1 / 2 : ℝ) ^ k =
      Real.exp (-lam * ε * t) := by
    rw [hexp_k, ← Real.exp_add]
    congr 1
    ring
  have hexp_le1 : Real.exp (-lam * ε * (t - (k : ℝ) * τw)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam.le) hε.le)
      (sub_nonneg.mpr hk_le))
  have hterm2 : Real.exp (-lam * ε * (t - (k : ℝ) * τw)) *
      (2 * C_win * ε * (1 - (1 / 2 : ℝ) ^ k)) ≤ 2 * C_win * ε := by
    have h0 : 0 ≤ 1 - (1 / 2 : ℝ) ^ k :=
      sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
    have h1 : 1 - (1 / 2 : ℝ) ^ k ≤ 1 := sub_le_self 1 (by positivity)
    have h2 : 2 * C_win * ε * (1 - (1 / 2 : ℝ) ^ k) ≤ 2 * C_win * ε :=
      mul_le_of_le_one_right (by positivity) h1
    exact (mul_le_of_le_one_left (by positivity) hexp_le1).trans h2
  calc ‖x t - xStar‖
      = ‖(x t - y t) + (y t - xStar)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖x t - y t‖ + ‖y t - xStar‖ := norm_add_le _ _
    _ ≤ C_win * ε +
          Real.exp (-lam * ε * (t - (k : ℝ) * τw)) *
            ((1 / 2 : ℝ) ^ k * ‖x 0 - xStar‖ + 2 * C_win * ε * (1 - (1 / 2 : ℝ) ^ k)) :=
        add_le_add hxt (hyt.trans (mul_le_mul_of_nonneg_left hk_bound (Real.exp_pos _).le))
    _ = Real.exp (-lam * ε * t) * ‖x 0 - xStar‖ +
          Real.exp (-lam * ε * (t - (k : ℝ) * τw)) * (2 * C_win * ε * (1 - (1 / 2 : ℝ) ^ k)) +
          C_win * ε := by
        rw [mul_add, ← mul_assoc, hexp_prod]; ring
    _ ≤ Real.exp (-lam * ε * t) * ‖x 0 - xStar‖ + 2 * C_win * ε + C_win * ε := by
        linarith
    _ = Real.exp (-lam * ε * t) * ‖x 0 - xStar‖ + 3 * C_win * ε := by ring

end InfiniteHorizonAveraging

/-! ### 4. Active Oscillatory Witness and Non-Decaying Sharpness Counterexample -/

section Witnesses

/-- Oscillatory damped vector field `F s x = -(1 + cos (2 * s)) * x + sin s` (`2π`-periodic
in `s`), whose single-period average is `x ↦ -x`. -/
noncomputable def dampedOscillatoryField (s x : ℝ) (_ : Unit) : ℝ :=
  -(1 + Real.cos (2 * s)) * x + Real.sin s

/-- Explicit defining formula for `ODE.BanachPeriodicAveraging.dampedOscillatoryField`. -/
theorem dampedOscillatoryField_def (s x : ℝ) (u : Unit) :
    dampedOscillatoryField s x u = -(1 + Real.cos (2 * s)) * x + Real.sin s := rfl

/-- Exact period average of `ODE.BanachPeriodicAveraging.dampedOscillatoryField` over `[0, 2π]`
is `-x`. -/
theorem averagedField_dampedOscillatoryField (x : ℝ) :
    averagedField (2 * Real.pi) dampedOscillatoryField x () = -x := by
  rw [averagedField, periodAvgVec_real_eq, ← Dynamics.phaseAverage_eq_periodAverage,
    show (fun s ↦ dampedOscillatoryField s x ()) =
      fun s ↦ (-x) + (-x) * Real.cos (2 * s) + Real.sin s from
      funext fun s ↦ by simp only [dampedOscillatoryField_def]; ring]
  have hcos2 : Dynamics.phaseAverage (fun s ↦ Real.cos (2 * s)) = 0 := by
    rw [Dynamics.phaseAverage_def]
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun r ↦ (1 / 2 : ℝ) * Real.sin (2 * r)) (Real.cos (2 * s)) s := fun s _ ↦
      (((Real.hasDerivAt_sin (2 * s)).comp s ((hasDerivAt_id s).const_mul 2)).const_mul
        (1 / 2)).congr_deriv (by simp only [mul_one]; ring)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi))
    have hsin4 : Real.sin (2 * (2 * Real.pi)) = 0 := by
      rw [show 2 * (2 * Real.pi) = 2 * Real.pi + 2 * Real.pi by ring,
        Real.sin_add_two_pi, Real.sin_two_pi]
    rw [hftc, hsin4, mul_zero, show (2 : ℝ) * 0 = 0 by ring, Real.sin_zero, mul_zero,
      sub_zero, mul_zero]
  have h1 : IntervalIntegrable (fun s ↦ (-x) + (-x) * Real.cos (2 * s))
      volume 0 (2 * Real.pi) := Continuous.intervalIntegrable (by fun_prop) _ _
  have h2 : IntervalIntegrable Real.sin volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [Dynamics.phaseAverage_add h1 h2, Dynamics.phaseAverage_sin, add_zero]
  have h3 : IntervalIntegrable (fun _ : ℝ ↦ -x) volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have h4 : IntervalIntegrable (fun s ↦ (-x) * Real.cos (2 * s))
      volume 0 (2 * Real.pi) := Continuous.intervalIntegrable (by fun_prop) _ _
  rw [Dynamics.phaseAverage_add h3 h4, Dynamics.phaseAverage_smul, hcos2, mul_zero, add_zero,
    Dynamics.phaseAverage_const]

/-- **Active oscillatory averaging witness**: for `F s x = -(1 + cos (2 * s)) * x + sin s`,
any Carathéodory integral trajectory `x` starting with `|x 0| ≤ 1/2` satisfies
`|x t - Real.exp (-ε * t) * x 0| ≤ 3 * C_win * ε` globally on `[0, ∞)` for small `ε > 0`. -/
theorem dampedOscillatory_periodic_averaging_witness :
    ∃ C_win ≥ 0, ∀ ε : ℝ, 0 < ε → 4 * C_win * ε < 1 →
      ∀ x : ℝ → ℝ, ContinuousOn x (Set.Ici 0) →
        (∀ t ≥ 0, |x t| ≤ 1 →
          x t = x 0 + ε * ∫ s in (0 : ℝ)..t, dampedOscillatoryField s (x s) ()) →
        |x 0| ≤ 1 / 2 →
        ∀ t ≥ 0, |x t - Real.exp (-ε * t) * x 0| ≤ 3 * C_win * ε := by
  let L : ℝ := Real.log 2 / 1
  let C_win : ℝ := (2 * 2 * 3 * L * (2 * Real.pi) + 2 * 1 * 3 * (2 * Real.pi)) * Real.exp (2 * L)
  have hC_win : 0 ≤ C_win := by positivity
  refine ⟨C_win, hC_win, fun ε hε hsmall x hx_cont hx_sol hx₀ t ht ↦ ?_⟩
  have hwin_exact : ∀ (k : ℕ) (t₁ : ℝ),
      t₁ ∈ Set.Icc ((k : ℝ) * (Real.log 2 / 1 / ε))
        (((k + 1 : ℕ) : ℝ) * (Real.log 2 / 1 / ε)) →
      (∀ s ∈ Set.Icc ((k : ℝ) * (Real.log 2 / 1 / ε)) t₁, ‖x s - 0‖ ≤ 1) →
      ∀ s ∈ Set.Icc ((k : ℝ) * (Real.log 2 / 1 / ε)) t₁,
        |x s - Real.exp (-ε * (s - (k : ℝ) * (Real.log 2 / 1 / ε))) *
          x ((k : ℝ) * (Real.log 2 / 1 / ε))| ≤ C_win * ε := by
    intro k t₁ ht₁ hball
    let τ₀ : ℝ := (k : ℝ) * (Real.log 2 / 1 / ε)
    have hτ₀_nn : 0 ≤ τ₀ := by positivity
    let L₁ : ℝ := ε * (t₁ - τ₀)
    have hL₁_nn : 0 ≤ L₁ := mul_nonneg hε.le (sub_nonneg.mpr ht₁.1)
    have hL₁_le : L₁ ≤ L := by
      have hsub : t₁ - τ₀ ≤ Real.log 2 / 1 / ε := by
        have h1 : ((k + 1 : ℕ) : ℝ) * (Real.log 2 / 1 / ε) - τ₀ = Real.log 2 / 1 / ε := by
          dsimp [τ₀]; rw [Nat.cast_succ]; ring
        linarith [ht₁.2]
      calc L₁ = ε * (t₁ - τ₀) := rfl
        _ ≤ ε * (Real.log 2 / 1 / ε) := mul_le_mul_of_nonneg_left hsub hε.le
        _ = L := by dsimp [L]; field_simp [hε.ne']
    have hL₁_div : L₁ / ε = t₁ - τ₀ := by dsimp [L₁]; field_simp [hε.ne']
    let x_shift : ℝ → ℝ := fun r ↦ x (τ₀ + r)
    let y_shift : ℝ → ℝ := fun r ↦ Real.exp (-ε * r) * x τ₀
    have hx_shift_cont : ContinuousOn x_shift (Set.Icc 0 (L₁ / ε)) := by
      rw [hL₁_div]
      exact hx_cont.comp (continuousOn_const.add continuousOn_id)
        (fun r hr ↦ add_nonneg hτ₀_nn hr.1)
    have hy_shift_cont : ContinuousOn y_shift (Set.Icc 0 (L₁ / ε)) := by fun_prop
    have hx_shift_mem : ∀ r ∈ Set.Icc 0 (L₁ / ε), x_shift r ∈ Metric.closedBall (0 : ℝ) 1 := by
      intro r hr
      rw [hL₁_div] at hr
      simpa [x_shift, Metric.mem_closedBall, dist_zero_right] using
        hball (τ₀ + r) ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hy_shift_mem : ∀ r ∈ Set.Icc 0 (L₁ / ε), y_shift r ∈ Metric.closedBall (0 : ℝ) 1 := by
      intro r hr
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_mul,
        abs_of_pos (Real.exp_pos _)]
      have hexp1 : Real.exp (-ε * r) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε.le) hr.1)
      have hxτ₀ : |x τ₀| ≤ 1 := by
        simpa [Real.norm_eq_abs] using hball τ₀ ⟨le_rfl, ht₁.1⟩
      calc Real.exp (-ε * r) * |x τ₀| ≤ 1 * 1 := mul_le_mul hexp1 hxτ₀ (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hx_shift_sol : ∀ r ∈ Set.Icc 0 (L₁ / ε),
        x_shift r = x_shift 0 + ε • ∫ s in (0 : ℝ)..r,
          dampedOscillatoryField (τ₀ + s) (x_shift s) () := by
      intro r hr
      rw [hL₁_div] at hr
      have hx0_sol := hx_sol τ₀ hτ₀_nn (by
        simpa [Real.norm_eq_abs] using hball τ₀ ⟨le_rfl, ht₁.1⟩)
      have hxr_sol := hx_sol (τ₀ + r) (add_nonneg hτ₀_nn hr.1) (by
        simpa [Real.norm_eq_abs] using hball (τ₀ + r) ⟨by linarith [hr.1], by linarith [hr.2]⟩)
      have hi1 : IntervalIntegrable (fun s ↦ dampedOscillatoryField s (x s) ()) volume 0 τ₀ := by
        have hc : ContinuousOn (fun s ↦ dampedOscillatoryField s (x s) ()) (Set.Icc 0 τ₀) := by
          refine ContinuousOn.add (ContinuousOn.mul (by fun_prop)
            (hx_cont.mono (fun s hs ↦ hs.1))) (by fun_prop)
        exact hc.intervalIntegrable_of_Icc hτ₀_nn
      have hi2 : IntervalIntegrable (fun s ↦ dampedOscillatoryField s (x s) ())
          volume τ₀ (τ₀ + r) := by
        have hc : ContinuousOn (fun s ↦ dampedOscillatoryField s (x s) ())
            (Set.Icc τ₀ (τ₀ + r)) := by
          refine ContinuousOn.add (ContinuousOn.mul (by fun_prop)
            (hx_cont.mono (fun s hs ↦ hτ₀_nn.trans hs.1))) (by fun_prop)
        exact hc.intervalIntegrable_of_Icc (by linarith [hr.1])
      have hsub := eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals hi1 hi2)
      have hcomp : ∫ s in (0 : ℝ)..r, dampedOscillatoryField (τ₀ + s) (x (τ₀ + s)) () =
          ∫ s in τ₀..(τ₀ + r), dampedOscillatoryField s (x s) () := by
        simpa using intervalIntegral.integral_comp_add_left
          (fun s ↦ dampedOscillatoryField s (x s) ()) τ₀ (a := 0) (b := r)
      simp only [x_shift, add_zero, smul_eq_mul]
      rw [hxr_sol, hx0_sol, hcomp, hsub]
      ring
    have havg_eq : ∀ z : ℝ,
        averagedField (2 * Real.pi) (fun s w u ↦ dampedOscillatoryField (τ₀ + s) w u) z () =
          -z := fun z ↦ by
      rw [averagedField, periodAvgVec_real_eq, Dynamics.periodAverage_def]
      have hper_z : Function.Periodic (fun s ↦ dampedOscillatoryField s z ()) (2 * Real.pi) :=
        fun s ↦ by
          simp only [dampedOscillatoryField_def, show 2 * (s + 2 * Real.pi) =
            2 * s + 2 * Real.pi + 2 * Real.pi by ring, Real.cos_add_two_pi, Real.sin_add_two_pi]
      rw [intervalIntegral.integral_comp_add_left
        (fun s ↦ dampedOscillatoryField s z ()) τ₀ (a := 0) (b := 2 * Real.pi), add_zero,
        hper_z.intervalIntegral_add_eq τ₀ 0, zero_add]
      simpa [averagedField, periodAvgVec_real_eq, Dynamics.periodAverage_def] using
        averagedField_dampedOscillatoryField z
    have hy_shift_sol : ∀ r ∈ Set.Icc 0 (L₁ / ε),
        y_shift r = y_shift 0 + ε • ∫ s in (0 : ℝ)..r,
          averagedField (2 * Real.pi) (fun s z u ↦ dampedOscillatoryField (τ₀ + s) z u)
            (y_shift s) () := by
      intro r _
      have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) r,
          HasDerivAt (fun w ↦ Real.exp (-ε * w) * x τ₀) (-ε * (Real.exp (-ε * s) * x τ₀)) s :=
        fun s _ ↦ (((hasDerivAt_id' s).const_mul (-ε)).exp.mul_const (x τ₀)).congr_deriv
          (by ring)
      have hint : IntervalIntegrable (fun s ↦ -ε * (Real.exp (-ε * s) * x τ₀)) volume 0 r :=
        Continuous.intervalIntegrable (by fun_prop) _ _
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
      simp only [havg_eq, y_shift, mul_zero, Real.exp_zero, one_mul, smul_eq_mul]
      have hpull : ∫ s in (0 : ℝ)..r, -(Real.exp (-ε * s) * x τ₀) =
          ε⁻¹ * ∫ s in (0 : ℝ)..r, -ε * (Real.exp (-ε * s) * x τ₀) := by
        rw [← intervalIntegral.integral_const_mul]
        congr 1; ext s; field_simp [hε.ne']
      rw [hpull, hftc, mul_zero, Real.exp_zero, ← mul_assoc, mul_inv_cancel₀ hε.ne']
      ring
    have hF_per : ∀ s z u, dampedOscillatoryField (τ₀ + (s + 2 * Real.pi)) z u =
        dampedOscillatoryField (τ₀ + s) z u := fun s z u ↦ by
      simp only [dampedOscillatoryField_def,
        show τ₀ + (s + 2 * Real.pi) = (τ₀ + s) + 2 * Real.pi by ring, Real.sin_add_two_pi]
      congr 2
      rw [show 2 * (τ₀ + s + 2 * Real.pi) = 2 * (τ₀ + s) + 2 * Real.pi + 2 * Real.pi by ring,
        Real.cos_add_two_pi, Real.cos_add_two_pi]
    have hF_int : ∀ z u, IntervalIntegrable
        (fun s ↦ dampedOscillatoryField (τ₀ + s) z u) volume 0 (2 * Real.pi) :=
      fun _ _ ↦ Continuous.intervalIntegrable (by unfold dampedOscillatoryField; fun_prop) _ _
    have hF_lipX : ∀ s, ∀ z ∈ Metric.closedBall (0 : ℝ) 1, ∀ w ∈ Metric.closedBall (0 : ℝ) 1,
        ∀ u : Unit, ‖dampedOscillatoryField (τ₀ + s) z u -
          dampedOscillatoryField (τ₀ + s) w u‖ ≤ 2 * ‖z - w‖ := fun s z _ w _ _ ↦ by
      rw [dampedOscillatoryField_def, dampedOscillatoryField_def,
        show -(1 + Real.cos (2 * (τ₀ + s))) * z + Real.sin (τ₀ + s) -
          (-(1 + Real.cos (2 * (τ₀ + s))) * w + Real.sin (τ₀ + s)) =
          -(1 + Real.cos (2 * (τ₀ + s))) * (z - w) by ring,
        Real.norm_eq_abs, abs_mul, abs_neg, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      exact (abs_add_le (1 : ℝ) _).trans
        (by rw [abs_one]; linarith [Real.abs_cos_le_one (2 * (τ₀ + s))])
    have hF_lipU : ∀ s, ∀ z ∈ Metric.closedBall (0 : ℝ) 1, ∀ u v : Unit,
        ‖dampedOscillatoryField (τ₀ + s) z u - dampedOscillatoryField (τ₀ + s) z v‖ ≤
          0 * ‖u - v‖ := fun s z _ u v ↦ by simp
    have hF_bd : ∀ s, ∀ z ∈ Metric.closedBall (0 : ℝ) 1, ∀ u : Unit,
        ‖dampedOscillatoryField (τ₀ + s) z u‖ ≤ 3 := fun s z hz _ ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hz
      rw [dampedOscillatoryField_def, Real.norm_eq_abs]
      have hc : |-(1 + Real.cos (2 * (τ₀ + s))) * z| ≤ 2 * 1 := by
        rw [abs_mul, abs_neg]
        exact mul_le_mul
          ((abs_add_le (1 : ℝ) _).trans
            (by rw [abs_one]; linarith [Real.abs_cos_le_one (2 * (τ₀ + s))]))
          hz (abs_nonneg _) (by norm_num)
      exact (abs_add_le _ _).trans (by linarith [Real.abs_sin_le_one (τ₀ + s)])
    have hy_avg_cont : ContinuousOn (fun s ↦ averagedField (2 * Real.pi)
        (fun r z u ↦ dampedOscillatoryField (τ₀ + r) z u) (y_shift s) ())
        (Set.Icc 0 (L₁ / ε)) := by
      have heq : (fun s ↦ averagedField (2 * Real.pi)
          (fun r z u ↦ dampedOscillatoryField (τ₀ + r) z u) (y_shift s) ()) =
          fun s ↦ -y_shift s := funext fun s ↦ havg_eq (y_shift s)
      rw [heq]; exact hy_shift_cont.neg
    have havg_bound := norm_sub_averaged_le_on_Icc (T := 2 * Real.pi) (ε := ε) (L := L₁)
      (L_x := 2) (L_u := 0) (M_F := 3) (η_u := 0) Real.two_pi_pos hε hL₁_nn
      (by norm_num) le_rfl (by norm_num) hF_per hF_int hF_lipX hF_lipU hF_bd
      hx_shift_cont hy_shift_cont hx_shift_mem hy_shift_mem hx_shift_sol hy_shift_sol
      (by
        have hc : ContinuousOn (fun s ↦ dampedOscillatoryField (τ₀ + s) (x_shift s) ())
            (Set.Icc 0 (L₁ / ε)) :=
          ContinuousOn.add (ContinuousOn.mul (by fun_prop) hx_shift_cont) (by fun_prop)
        exact hc.intervalIntegrable_of_Icc (div_nonneg hL₁_nn hε.le))
      (hy_avg_cont.intervalIntegrable_of_Icc (div_nonneg hL₁_nn hε.le))
      (by
        have hc : ContinuousOn (fun s ↦ dampedOscillatoryField (τ₀ + s) (y_shift s) ())
            (Set.Icc 0 (L₁ / ε)) :=
          ContinuousOn.add (ContinuousOn.mul (by fun_prop) hy_shift_cont) (by fun_prop)
        exact hc.intervalIntegrable_of_Icc (div_nonneg hL₁_nn hε.le))
      (by
        have hc : ContinuousOn (fun s ↦ dampedOscillatoryField (τ₀ + s) (y_shift s) ())
            (Set.Icc 0 (L₁ / ε)) :=
          ContinuousOn.add (ContinuousOn.mul (by fun_prop) hy_shift_cont) (by fun_prop)
        exact hc.intervalIntegrable_of_Icc (div_nonneg hL₁_nn hε.le))
      (by simp) (by simp)
      (m := 1) (τ := fun j ↦ if j = 0 then 0 else L₁ / ε) (u_val := fun _ ↦ ())
      (by simp) (by simp)
      (fun j hj ↦ by obtain rfl : j = 0 := Nat.lt_one_iff.mp hj; simp [div_nonneg hL₁_nn hε.le])
      (fun _ _ _ _ ↦ rfl) (fun j hj ↦ by
        obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
        simp only [↓reduceIte, zero_add, Nat.one_ne_zero]
        have hc1 : ContinuousOn (fun s ↦ dampedOscillatoryField (τ₀ + s) (y_shift s) ())
            (Set.Icc 0 (L₁ / ε)) :=
          ContinuousOn.add (ContinuousOn.mul (by fun_prop) hy_shift_cont) (by fun_prop)
        exact (hc1.sub hy_avg_cont).intervalIntegrable_of_Icc (div_nonneg hL₁_nn hε.le))
    intro s hs
    have hr : s - τ₀ ∈ Set.Icc 0 (L₁ / ε) := by
      rw [hL₁_div]; exact ⟨sub_nonneg.mpr hs.1, by linarith [hs.2]⟩
    have hb := havg_bound (s - τ₀) hr
    have hsub0 : x_shift 0 - y_shift 0 = 0 := by simp [x_shift, y_shift]
    rw [hsub0, norm_zero] at hb
    have hC1 : (0 + 0 * 0 + (2 * 2 * 3 * L₁ * (2 * Real.pi) +
        2 * ((1 : ℕ) : ℝ) * 3 * (2 * Real.pi)) * ε) *
        Real.exp (2 * L₁) ≤ C_win * ε := by
      have hrw : (0 + 0 * 0 + (2 * 2 * 3 * L₁ * (2 * Real.pi) +
          2 * ((1 : ℕ) : ℝ) * 3 * (2 * Real.pi)) * ε) *
          Real.exp (2 * L₁) =
          ((2 * 2 * 3 * L₁ * (2 * Real.pi) + 2 * 1 * 3 * (2 * Real.pi)) *
            Real.exp (2 * L₁)) * ε := by ring
      rw [hrw]
      dsimp [C_win]
      gcongr
    have hfin := hb.trans hC1
    dsimp [x_shift, y_shift, τ₀] at hfin
    simpa only [add_sub_cancel] using hfin
  have hwin : ∀ (k : ℕ) (t₁ : ℝ),
      t₁ ∈ Set.Icc ((k : ℝ) * (Real.log 2 / 1 / ε))
        (((k + 1 : ℕ) : ℝ) * (Real.log 2 / 1 / ε)) →
      (∀ s ∈ Set.Icc ((k : ℝ) * (Real.log 2 / 1 / ε)) t₁, ‖x s - 0‖ ≤ 1) →
      ∃ y : ℝ → ℝ,
        (∀ s ∈ Set.Icc ((k : ℝ) * (Real.log 2 / 1 / ε)) t₁,
          ‖y s - 0‖ ≤
            Real.exp (-1 * ε * (s - (k : ℝ) * (Real.log 2 / 1 / ε))) *
              ‖x ((k : ℝ) * (Real.log 2 / 1 / ε)) - 0‖) ∧
        (∀ s ∈ Set.Icc ((k : ℝ) * (Real.log 2 / 1 / ε)) t₁, ‖x s - y s‖ ≤ C_win * ε) := by
    intro k t₁ ht₁ hball
    refine ⟨fun s ↦ Real.exp (-ε * (s - (k : ℝ) * (Real.log 2 / 1 / ε))) *
        x ((k : ℝ) * (Real.log 2 / 1 / ε)), fun s _ ↦ ?_,
      fun s hs ↦ by simpa [Real.norm_eq_abs] using hwin_exact k t₁ ht₁ hball s hs⟩
    simp only [sub_zero, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
      neg_mul, one_mul, le_rfl]
  have hmain := norm_sub_equilibrium_le_of_periodicAveraging (xStar := (0 : ℝ)) (R := 1)
    (lam := 1) (C_win := C_win) (ε := ε) one_pos one_pos hC_win hε hsmall hx_cont
    (by simpa [Real.norm_eq_abs] using hx₀) hwin
  let τw : ℝ := Real.log 2 / 1 / ε
  have hτw_pos : 0 < τw := div_pos (div_pos (Real.log_pos one_lt_two) one_pos) hε
  have hexp_half : Real.exp (-ε * τw) = 1 / 2 := by
    rw [show -ε * τw = -Real.log 2 by dsimp [τw]; field_simp [hε.ne'],
      Real.exp_neg, Real.exp_log two_pos, one_div]
  have hgrid_track : ∀ k : ℕ,
      |x ((k : ℝ) * τw) - Real.exp (-ε * ((k : ℝ) * τw)) * x 0| ≤
        2 * C_win * ε * (1 - (1 / 2 : ℝ) ^ k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        have hstep := hwin_exact k (((k + 1 : ℕ) : ℝ) * τw)
          ⟨by dsimp [τw]; rw [Nat.cast_succ]; nlinarith, le_rfl⟩
          (fun s hs ↦ (hmain s ((by dsimp [τw]; positivity : 0 ≤ (k : ℝ) * τw).trans hs.1)).1)
          (((k + 1 : ℕ) : ℝ) * τw) ⟨by dsimp [τw]; rw [Nat.cast_succ]; nlinarith, le_rfl⟩
        have hdiff_t : (((k + 1 : ℕ) : ℝ) * τw - (k : ℝ) * (Real.log 2 / 1 / ε)) = τw := by
          dsimp [τw]; rw [Nat.cast_succ]; ring
        rw [hdiff_t, hexp_half] at hstep
        have hexp_succ : Real.exp (-ε * (((k + 1 : ℕ) : ℝ) * τw)) * x 0 =
            (1 / 2 : ℝ) * (Real.exp (-ε * ((k : ℝ) * τw)) * x 0) := by
          rw [show -ε * (((k + 1 : ℕ) : ℝ) * τw) = -ε * τw + -ε * ((k : ℝ) * τw) by
            rw [Nat.cast_succ]; ring, Real.exp_add, hexp_half, mul_assoc]
        calc |x (((k + 1 : ℕ) : ℝ) * τw) - Real.exp (-ε * (((k + 1 : ℕ) : ℝ) * τw)) * x 0|
            = |(x (((k + 1 : ℕ) : ℝ) * τw) - (1 / 2 : ℝ) * x ((k : ℝ) * τw)) +
                (1 / 2 : ℝ) * (x ((k : ℝ) * τw) - Real.exp (-ε * ((k : ℝ) * τw)) * x 0)| := by
              rw [hexp_succ]; ring_nf
          _ ≤ |x (((k + 1 : ℕ) : ℝ) * τw) - (1 / 2 : ℝ) * x ((k : ℝ) * τw)| +
                |(1 / 2 : ℝ) * (x ((k : ℝ) * τw) - Real.exp (-ε * ((k : ℝ) * τw)) * x 0)| :=
              abs_add_le _ _
          _ ≤ C_win * ε + (1 / 2 : ℝ) * (2 * C_win * ε * (1 - (1 / 2 : ℝ) ^ k)) := by
              rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
              exact add_le_add hstep (mul_le_mul_of_nonneg_left ih (by norm_num))
          _ = 2 * C_win * ε * (1 - (1 / 2 : ℝ) ^ (k + 1)) := by rw [pow_succ']; ring
  let k : ℕ := Nat.floor (t / τw)
  have hk_le : (k : ℝ) * τw ≤ t :=
    (le_div_iff₀ hτw_pos).mp (Nat.floor_le (div_nonneg ht hτw_pos.le))
  have ht_lt : t < ((k + 1 : ℕ) : ℝ) * τw := by
    rw [Nat.cast_succ]; exact (div_lt_iff₀ hτw_pos).mp (Nat.lt_floor_add_one (t / τw))
  have ht_mem : t ∈ Set.Icc ((k : ℝ) * (Real.log 2 / 1 / ε))
      (((k + 1 : ℕ) : ℝ) * (Real.log 2 / 1 / ε)) := ⟨hk_le, ht_lt.le⟩
  have hcur := hwin_exact k (((k + 1 : ℕ) : ℝ) * τw)
    ⟨by dsimp [τw]; rw [Nat.cast_succ]; nlinarith, le_rfl⟩
    (fun s hs ↦ (hmain s ((by dsimp [τw]; positivity : 0 ≤ (k : ℝ) * τw).trans hs.1)).1)
    t ht_mem
  have hexp_prod : Real.exp (-ε * (t - (k : ℝ) * (Real.log 2 / 1 / ε))) *
      (Real.exp (-ε * ((k : ℝ) * τw)) * x 0) = Real.exp (-ε * t) * x 0 := by
    dsimp [τw]
    rw [← mul_assoc, ← Real.exp_add]
    congr 2; ring
  have hexp_le1 : Real.exp (-ε * (t - (k : ℝ) * (Real.log 2 / 1 / ε))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε.le)
      (sub_nonneg.mpr hk_le))
  have h0 : 0 ≤ 1 - (1 / 2 : ℝ) ^ k :=
    sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
  have h1 : 1 - (1 / 2 : ℝ) ^ k ≤ 1 := sub_le_self 1 (by positivity)
  have h2 : 2 * C_win * ε * (1 - (1 / 2 : ℝ) ^ k) ≤ 2 * C_win * ε :=
    mul_le_of_le_one_right (by positivity) h1
  have hdecomp : x t - Real.exp (-ε * t) * x 0 =
      (x t - Real.exp (-ε * (t - (k : ℝ) * (Real.log 2 / 1 / ε))) * x ((k : ℝ) * τw)) +
      Real.exp (-ε * (t - (k : ℝ) * (Real.log 2 / 1 / ε))) *
        (x ((k : ℝ) * τw) - Real.exp (-ε * ((k : ℝ) * τw)) * x 0) := by
    rw [← hexp_prod]; ring
  calc |x t - Real.exp (-ε * t) * x 0|
      = |(x t - Real.exp (-ε * (t - (k : ℝ) * (Real.log 2 / 1 / ε))) * x ((k : ℝ) * τw)) +
          Real.exp (-ε * (t - (k : ℝ) * (Real.log 2 / 1 / ε))) *
            (x ((k : ℝ) * τw) - Real.exp (-ε * ((k : ℝ) * τw)) * x 0)| := by rw [hdecomp]
    _ ≤ |x t - Real.exp (-ε * (t - (k : ℝ) * (Real.log 2 / 1 / ε))) * x ((k : ℝ) * τw)| +
          |Real.exp (-ε * (t - (k : ℝ) * (Real.log 2 / 1 / ε))) *
            (x ((k : ℝ) * τw) - Real.exp (-ε * ((k : ℝ) * τw)) * x 0)| :=
        abs_add_le _ _
    _ ≤ C_win * ε + 2 * C_win * ε := by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        refine add_le_add hcur ?_
        calc Real.exp (-ε * (t - (k : ℝ) * (Real.log 2 / 1 / ε))) *
              |x ((k : ℝ) * τw) - Real.exp (-ε * ((k : ℝ) * τw)) * x 0|
            ≤ 1 * (2 * C_win * ε * (1 - (1 / 2 : ℝ) ^ k)) :=
              mul_le_mul hexp_le1 (hgrid_track k) (abs_nonneg _) zero_le_one
          _ = 2 * C_win * ε * (1 - (1 / 2 : ℝ) ^ k) := one_mul _
          _ ≤ 2 * C_win * ε := h2
    _ = 3 * C_win * ε := by ring

/-- **Non-decaying secular drift counterexample (`lam = 0`)**: for `x_ε(t) = ε * sin t +
(1/2) * ε^2 * t - (1/4) * ε^2 * sin (2 * t)` solving `x_ε'(t) = ε * (cos t + ε * sin t ^ 2)`
with `x_ε(0) = 0`, the averaged system `x_av'(t) = 0` (`x_av(t) = 0`) tracks `x_ε` to `O(ε)`
on every finite stretched horizon `[0, L / ε]`, yet `|x_ε(t) - x_av(t)| → ∞` as `t → ∞`. -/
theorem secularDrift_counterexample :
    ∃ x : ℝ → ℝ → ℝ,
      (∀ ε t, HasDerivAt (x ε) (ε * (Real.cos t + ε * Real.sin t ^ 2)) t) ∧
      (∀ ε, x ε 0 = 0) ∧
      (∀ L : ℝ, 0 ≤ L → ∀ ε : ℝ, 0 < ε → ∀ t ∈ Set.Icc 0 (L / ε),
        |x ε t - 0| ≤ (1 + L / 2 + ε / 4) * ε) ∧
      (∀ ε > 0, Tendsto (fun t ↦ |x ε t - 0|) atTop atTop) := by
  refine ⟨fun ε t ↦ ε * Real.sin t + (1 / 2) * ε ^ 2 * t - (1 / 4) * ε ^ 2 * Real.sin (2 * t),
    fun ε t ↦ ?_, fun ε ↦ by simp, fun L hL ε hε t ht ↦ ?_, fun ε hε ↦ ?_⟩
  · have h1 : HasDerivAt (fun s ↦ ε * Real.sin s) (ε * Real.cos t) t :=
      (Real.hasDerivAt_sin t).const_mul ε
    have h2 : HasDerivAt (fun s ↦ (1 / 2) * ε ^ 2 * s) ((1 / 2) * ε ^ 2) t := by
      simpa using (hasDerivAt_id t).const_mul ((1 / 2) * ε ^ 2)
    have h3 : HasDerivAt (fun s ↦ (1 / 4) * ε ^ 2 * Real.sin (2 * s))
        ((1 / 4) * ε ^ 2 * (2 * Real.cos (2 * t))) t :=
      (((Real.hasDerivAt_sin (2 * t)).comp t ((hasDerivAt_id t).const_mul 2)).const_mul
        ((1 / 4) * ε ^ 2)).congr_deriv (by ring)
    refine ((h1.add h2).sub h3).congr_deriv ?_
    rw [Real.cos_two_mul']
    nlinarith [Real.sin_sq_add_cos_sq t]
  · rw [sub_zero]
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t ≤ L / ε := ht.2
    have h2t : (1 / 2) * ε ^ 2 * t ≤ (L / 2) * ε := by
      have : t * ε ≤ L := (le_div_iff₀ hε).mp ht1
      calc (1 / 2) * ε ^ 2 * t = (1 / 2) * ε * (t * ε) := by ring
        _ ≤ (1 / 2) * ε * L := by gcongr
        _ = (L / 2) * ε := by ring
    have h1 : |ε * Real.sin t| ≤ 1 * ε := by
      rw [abs_mul, abs_of_pos hε]
      exact mul_le_mul_of_nonneg_left (Real.abs_sin_le_one t) hε.le |>.trans_eq (by ring)
    have h2 : |(1 / 2) * ε ^ 2 * t| ≤ (L / 2) * ε := by
      rw [abs_of_nonneg (by positivity)]; exact h2t
    have h3 : |(1 / 4) * ε ^ 2 * Real.sin (2 * t)| ≤ (ε / 4) * ε := by
      have hnn : (0 : ℝ) ≤ (1 / 4) * ε ^ 2 := by positivity
      rw [abs_mul, abs_of_nonneg hnn]
      exact mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (2 * t)) hnn |>.trans_eq (by ring)
    calc |ε * Real.sin t + (1 / 2) * ε ^ 2 * t - (1 / 4) * ε ^ 2 * Real.sin (2 * t)|
        ≤ |ε * Real.sin t + (1 / 2) * ε ^ 2 * t| + |(1 / 4) * ε ^ 2 * Real.sin (2 * t)| :=
          abs_sub _ _
      _ ≤ |ε * Real.sin t| + |(1 / 2) * ε ^ 2 * t| + |(1 / 4) * ε ^ 2 * Real.sin (2 * t)| :=
          add_le_add (abs_add_le _ _) le_rfl
      _ ≤ 1 * ε + (L / 2) * ε + (ε / 4) * ε := by linarith
      _ = (1 + L / 2 + ε / 4) * ε := by ring
  · have hlin : Tendsto (fun t : ℝ ↦ (1 / 2) * ε ^ 2 * t + -(ε + (1 / 4) * ε ^ 2))
        atTop atTop :=
      (tendsto_id.const_mul_atTop (by positivity : 0 < (1 / 2) * ε ^ 2)).atTop_add
        tendsto_const_nhds
    refine tendsto_atTop_mono (fun t ↦ ?_) hlin
    rw [sub_zero]
    have h1 : |ε * Real.sin t| ≤ ε := by
      rw [abs_mul, abs_of_pos hε]; exact mul_le_of_le_one_right hε.le (Real.abs_sin_le_one t)
    have h3 : |(1 / 4) * ε ^ 2 * Real.sin (2 * t)| ≤ (1 / 4) * ε ^ 2 := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one (2 * t))
    have hle : (1 / 2) * ε ^ 2 * t + -(ε + (1 / 4) * ε ^ 2) ≤
        ε * Real.sin t + (1 / 2) * ε ^ 2 * t - (1 / 4) * ε ^ 2 * Real.sin (2 * t) := by
      linarith [(abs_le.mp h1).1, (abs_le.mp h3).2]
    exact hle.trans (le_abs_self _)

end Witnesses

end ODE.BanachPeriodicAveraging

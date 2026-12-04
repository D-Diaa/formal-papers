module

public import PaperLib.Probability.StochasticDifferentialEquation.FiniteHorizonLipschitz.EulerMaruyama
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Topology.ContinuousMap.Compact

import PaperLib.Probability.FunctionalLimit.PathConvergence
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Topology.MetricSpace.ThickenedIndicator
import TauCeti.Probability.BrownianMotion.Integral.Elementary

/-!
# Pathwise Strong Uniqueness and Uniqueness in Law for Multidimensional Lipschitz SDEs

This module establishes pathwise strong uniqueness and Yamada–Watanabe uniqueness in law on
$C([0, T], \mathbb{R}^d)$ for multidimensional Lipschitz Itô stochastic differential equations
$$\mathrm{d}X_t = b(X_t)\,\mathrm{d}t + \sigma(X_t)\,\mathrm{d}B_t, \qquad X_0 = \xi,$$
driven by an $m$-dimensional filtered independent pre-Brownian motion $B$ with continuous sample
paths:

1. **Pathwise strong uniqueness (`ProbabilityTheory.ae_forall_le_eq_of_solvesMultidimItoSDE`)**:
   deduces $\mathbb{P}(\forall t \le T,\; X_t = Y_t) = 1$ for any two strong solutions on the same
   filtered probability space by passing to the limit along dyadic refinements $M = 2^{n + r}$ of
   `ProbabilityTheory.lipschitzMultidimEulerGrid` and extending from dyadic grid times to $[0, T]$
   by sample-path continuity.
2. **Continuous path restriction and Yamada–Watanabe uniqueness in law
   (`ProbabilityTheory.continuousPathRestrict`,
   `ProbabilityTheory.map_continuousPathRestrict_eq_of_solvesMultidimItoSDE`)**:
   proves `AEMeasurable` path restriction into `C(Set.Icc (0 : ℝ≥0) T, Euc(d))`, establishes
   invariance of the joint distribution of $(X_0, \Delta B^{(M)})$ across filtered spaces when
   $X_0$ and $Y_0$ share the same law, passes to finite-dimensional distributions via $L^2$
   Euler–Maruyama approximation against bounded Lipschitz thickened indicators, and concludes
   equality of path-space laws via finite-dimensional uniqueness on $C([0, T], \mathbb{R}^d)$.
3. **Non-vacuity witness on `piGluedWienerMeasure (Fin 2)`
   (`ProbabilityTheory.exists_piGluedWienerMeasure_multidimSDE_uniqueness_witness`)**:
   instantiates strong solutions, $O(1 / M)$ Euler–Maruyama convergence, and pathwise uniqueness
   on two-dimensional canonical Wiener space.

## Main declarations

* `ProbabilityTheory.ae_forall_le_eq_of_solvesMultidimItoSDE`.
* `ProbabilityTheory.continuousPathRestrict`, `ProbabilityTheory.continuousPathRestrict_def`,
  `ProbabilityTheory.continuousPathRestrict_of_continuous`,
  `ProbabilityTheory.continuousPathRestrict_ae_apply`,
  `ProbabilityTheory.measurable_continuousPathRestrict_of_continuous`,
  `ProbabilityTheory.aemeasurable_continuousPathRestrict`,
  `ProbabilityTheory.map_continuousPathRestrict_eq_of_solvesMultidimItoSDE`.
* `ProbabilityTheory.exists_piGluedWienerMeasure_multidimSDE_uniqueness_witness`.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal Topology Matrix

namespace ProbabilityTheory

local notation3 "Euc(" k ")" => EuclideanSpace ℝ (Fin k)

/-! ### Private utilities -/

section Helpers

private lemma gridTime_le_horizon (T : ℝ≥0) {M k : ℕ} (hk : k ≤ M) :
    (k : ℝ≥0) * T / (M : ℝ≥0) ≤ T := by
  rcases eq_or_ne M 0 with rfl | hM0
  · simp
  · rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM0)), mul_comm T]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) zero_le

private lemma gridTime_monotone (T : ℝ≥0) (M : ℕ) :
    Monotone (fun k : ℕ ↦ (k : ℝ≥0) * T / (M : ℝ≥0)) := fun _ _ hkl ↦
  div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkl) zero_le) zero_le

private lemma memLp_norm_sub_of_memLp {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {f g : Ω → Euc(d)}
    (hf_sm : StronglyMeasurable f) (hg_sm : StronglyMeasurable g)
    (hf_lp : MemLp (fun ω ↦ ‖f ω‖) 2 P) (hg_lp : MemLp (fun ω ↦ ‖g ω‖) 2 P) :
    MemLp (fun ω ↦ ‖f ω - g ω‖) 2 P :=
  (hf_lp.add hg_lp).mono (hf_sm.sub hg_sm).norm.aestronglyMeasurable (.of_forall fun ω ↦ by
    dsimp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (norm_nonneg _),
      Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact norm_sub_le (f ω) (g ω))

private lemma norm_sub_sq_le_two_add {d : ℕ} (x y z : Euc(d)) :
    ‖x - z‖ ^ 2 ≤ 2 * ‖x - y‖ ^ 2 + 2 * ‖y - z‖ ^ 2 := by
  have h1 : ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (x - y) (y - z)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖x - y‖ - ‖y - z‖)]

end Helpers

/-! ### 1. Pathwise strong uniqueness -/

section PathwiseUniqueness

/-- **Pathwise strong uniqueness**: any two strong solutions `X` and `Y` of
`SolvesMultidimItoSDE hB T X₀ b σ` on the same filtered space `(Ω, ℱ, B, P)` with globally
Lipschitz coefficients `(b, σ)` and $L^2(\mathcal{F}_0, P)$ initial datum `X₀` satisfy
`∀ᵐ ω ∂P, ∀ t ≤ T, X t ω = Y t ω`. -/
theorem ae_forall_le_eq_of_solvesMultidimItoSDE
    {d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ j : Fin m, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {T : ℝ≥0} {X₀ : Ω → Euc(d)} {b : Euc(d) → Euc(d)}
    {σ : Euc(d) → Matrix (Fin d) (Fin m) ℝ} {X Y : ℝ≥0 → Ω → Euc(d)} {L : ℝ}
    (hX : SolvesMultidimItoSDE hB T X₀ b σ X)
    (hY : SolvesMultidimItoSDE hB T X₀ b σ Y)
    (hcoeff : IsMultidimLipschitzCoeff b σ L)
    (hX₀_meas : Measurable[ℱ 0] X₀)
    (hX₀_L2 : MemLp (fun ω ↦ ‖X₀ ω‖) 2 P) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, X t ω = Y t ω := by
  have := hB.isProbabilityMeasure
  obtain ⟨_, _, hX_L2, _, _⟩ :=
    memLp_and_integral_sq_le_of_solvesMultidimItoSDE hB hB_cont hX hcoeff hX₀_meas hX₀_L2
  obtain ⟨_, _, hY_L2, _, _⟩ :=
    memLp_and_integral_sq_le_of_solvesMultidimItoSDE hB hB_cont hY hcoeff hX₀_meas hX₀_L2
  obtain ⟨C_X, _, hX_em⟩ :=
    integral_norm_sub_lipschitzMultidimEulerGrid_sq_le_of_solvesMultidimItoSDE hB hB_cont hX hcoeff
      hX₀_meas hX₀_L2
  obtain ⟨C_Y, _, hY_em⟩ :=
    integral_norm_sub_lipschitzMultidimEulerGrid_sq_le_of_solvesMultidimItoSDE hB hB_cont hY hcoeff
      hX₀_meas hX₀_L2
  let dyadPt (n k : ℕ) : ℝ≥0 := ((min k (2 ^ n) : ℕ) : ℝ≥0) * T / ((2 ^ n : ℕ) : ℝ≥0)
  have hdyad_le (n k : ℕ) : dyadPt n k ≤ T := gridTime_le_horizon T (min_le_right k (2 ^ n))
  have hdyad_ae (n k : ℕ) : X (dyadPt n k) =ᵐ[P] Y (dyadPt n k) := by
    let k' := min k (2 ^ n)
    have hdiff_int := (memLp_norm_sub_of_memLp ((hX.stronglyAdapted _).mono (ℱ.le _))
      ((hY.stronglyAdapted _).mono (ℱ.le _)) (hX_L2 _ (hdyad_le n k)).1
      (hY_L2 _ (hdyad_le n k)).1).integrable_sq
    have hbound (r : ℕ) :
        ∫ ω, ‖X (dyadPt n k) ω - Y (dyadPt n k) ω‖ ^ 2 ∂P ≤
          2 * (C_X + C_Y) / ((2 ^ (n + r) : ℕ) : ℝ) := by
      let M := 2 ^ (n + r)
      let kr := k' * 2 ^ r
      have hM : 1 ≤ M := Nat.one_le_pow _ _ (by norm_num)
      have hkr : kr ≤ M := by
        dsimp only [M, kr]; rw [pow_add]
        exact Nat.mul_le_mul_right (2 ^ r) (min_le_right k (2 ^ n))
      have htime : ((kr : ℝ≥0) * T / (M : ℝ≥0)) = dyadPt n k := by
        apply NNReal.eq; dsimp only [dyadPt, M, kr, k']; push_cast; rw [pow_add]
        have h2r : ((2 : ℝ) ^ r) ≠ 0 := pow_ne_zero r (by norm_num)
        have h2n : ((2 : ℝ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
        field_simp [h2r, h2n]
      let Eω (ω : Ω) : Euc(d) :=
        lipschitzMultidimEulerGrid b σ T M (X₀ ω) (fun j t ↦ B j t ω) kr
      have hE_lp := memLp_norm_lipschitzMultidimEulerGrid hB hcoeff hX₀_meas hX₀_L2 T M kr
      have hE_sm :=
        stronglyMeasurable_lipschitzMultidimEulerGrid hcoeff (fun j ↦ hB.2.2.1 j) hX₀_meas T M kr
      have hXE_int := (memLp_norm_sub_of_memLp ((hX.stronglyAdapted _).mono (ℱ.le _))
        (hE_sm.mono (ℱ.le _)) (hX_L2 _ (hdyad_le n k)).1 hE_lp).integrable_sq
      have hYE_int := (memLp_norm_sub_of_memLp ((hY.stronglyAdapted _).mono (ℱ.le _))
        (hE_sm.mono (ℱ.le _)) (hY_L2 _ (hdyad_le n k)).1 hE_lp).integrable_sq
      have h1 := hX_em M hM kr hkr; have h2 := hY_em M hM kr hkr
      rw [htime] at h1 h2
      calc ∫ ω, ‖X (dyadPt n k) ω - Y (dyadPt n k) ω‖ ^ 2 ∂P
          ≤ ∫ ω, (2 * ‖X (dyadPt n k) ω - Eω ω‖ ^ 2 +
              2 * ‖Y (dyadPt n k) ω - Eω ω‖ ^ 2) ∂P :=
            integral_mono hdiff_int ((hXE_int.const_mul 2).add (hYE_int.const_mul 2)) fun ω ↦ by
              simpa only [norm_sub_rev (Eω ω)] using norm_sub_sq_le_two_add _ (Eω ω) _
        _ = 2 * (∫ ω, ‖X (dyadPt n k) ω - Eω ω‖ ^ 2 ∂P) +
              2 * (∫ ω, ‖Y (dyadPt n k) ω - Eω ω‖ ^ 2 ∂P) := by
            rw [integral_add (hXE_int.const_mul 2) (hYE_int.const_mul 2),
              integral_const_mul, integral_const_mul]
        _ ≤ 2 * (C_X / (M : ℝ)) + 2 * (C_Y / (M : ℝ)) :=
            add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num))
              (mul_le_mul_of_nonneg_left h2 (by norm_num))
        _ = 2 * (C_X + C_Y) / ((2 ^ (n + r) : ℕ) : ℝ) := by dsimp only [M]; ring
    have hint_zero : ∫ ω, ‖X (dyadPt n k) ω - Y (dyadPt n k) ω‖ ^ 2 ∂P = 0 := by
      refine le_antisymm ?_ (integral_nonneg fun _ ↦ sq_nonneg _)
      have htend :
          Tendsto (fun r : ℕ ↦ 2 * (C_X + C_Y) / ((2 ^ (n + r) : ℕ) : ℝ)) atTop (𝓝 0) := by
        have hrew : (fun r : ℕ ↦ 2 * (C_X + C_Y) / ((2 ^ (n + r) : ℕ) : ℝ)) =
            fun r ↦ (2 * (C_X + C_Y) / ((2 : ℝ) ^ n)) * (1 / 2 : ℝ) ^ r := by
          ext r; push_cast; rw [pow_add, one_div, inv_pow]; ring
        rw [hrew]
        simpa only [mul_zero] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one
            (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul _
      exact ge_of_tendsto htend (.of_forall hbound)
    filter_upwards
      [(integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hdiff_int).mp hint_zero]
      with ω hω
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hω))
  have hall_dyad : ∀ᵐ ω ∂P, ∀ n k : ℕ, X (dyadPt n k) ω = Y (dyadPt n k) ω :=
    ae_all_iff.mpr fun n ↦ ae_all_iff.mpr (hdyad_ae n)
  filter_upwards [hX.ae_continuous, hY.ae_continuous, hall_dyad] with ω hcX hcY hω t ht
  by_cases hT0 : T = 0
  · subst hT0; have ht0 : t = 0 := le_antisymm ht zero_le; subst ht0
    simpa [dyadPt] using hω 0 0
  · have hTpos : (0 : ℝ) < (T : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hT0)
    let kSeq (n : ℕ) : ℕ := Nat.floor (((2 : ℝ) ^ n) * ((t : ℝ) / (T : ℝ)))
    have hk_le (n : ℕ) : kSeq n ≤ 2 ^ n := Nat.floor_le_of_le (by
      have := mul_le_of_le_one_right (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n)
        ((div_le_one hTpos).mpr (NNReal.coe_le_coe.mpr ht))
      simpa using this)
    have hpt_tend : Tendsto (fun n : ℕ ↦ dyadPt n (kSeq n)) atTop (𝓝 t) := by
      rw [← NNReal.tendsto_coe]
      have hlow (n : ℕ) : (t : ℝ) - (T : ℝ) / ((2 : ℝ) ^ n) ≤ (dyadPt n (kSeq n) : ℝ) := by
        have hfl : ((2 : ℝ) ^ n) * ((t : ℝ) / (T : ℝ)) - 1 < (kSeq n : ℝ) := by
          linarith [Nat.lt_floor_add_one (((2 : ℝ) ^ n) * ((t : ℝ) / (T : ℝ)))]
        dsimp only [dyadPt]; rw [min_eq_left (hk_le n)]; push_cast
        have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        rw [le_div_iff₀ h2n]
        have hmul := mul_le_mul_of_nonneg_right hfl.le hTpos.le
        have hsimp : (((2 : ℝ) ^ n) * ((t : ℝ) / (T : ℝ)) - 1) * (T : ℝ) =
            ((t : ℝ) - (T : ℝ) / ((2 : ℝ) ^ n)) * ((2 : ℝ) ^ n) := by
          field_simp [hTpos.ne', h2n.ne']
        linarith
      have hup (n : ℕ) : (dyadPt n (kSeq n) : ℝ) ≤ (t : ℝ) := by
        have hfl := Nat.floor_le (a := ((2 : ℝ) ^ n) * ((t : ℝ) / (T : ℝ))) (by positivity)
        dsimp only [dyadPt]; rw [min_eq_left (hk_le n)]; push_cast
        have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        rw [div_le_iff₀ h2n]
        have hmul := mul_le_mul_of_nonneg_right hfl hTpos.le
        have hsimp :
            ((2 : ℝ) ^ n) * ((t : ℝ) / (T : ℝ)) * (T : ℝ) = (t : ℝ) * ((2 : ℝ) ^ n) := by
          field_simp [hTpos.ne']
        linarith
      have hlow_tend :
          Tendsto (fun n : ℕ ↦ (t : ℝ) - (T : ℝ) / ((2 : ℝ) ^ n)) atTop (𝓝 (t : ℝ)) := by
        have hrew : (fun n : ℕ ↦ (t : ℝ) - (T : ℝ) / ((2 : ℝ) ^ n)) =
            fun n ↦ (t : ℝ) - (T : ℝ) * (1 / 2 : ℝ) ^ n := by
          ext n; rw [one_div, inv_pow, div_eq_mul_inv]
        rw [hrew]
        simpa only [sub_zero, mul_zero] using tendsto_const_nhds.sub
          ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (T : ℝ))
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow_tend tendsto_const_nhds hlow hup
    exact tendsto_nhds_unique ((hcX.tendsto t).comp hpt_tend)
      (((hcY.tendsto t).comp hpt_tend).congr fun n ↦ (hω n (kSeq n)).symm)

end PathwiseUniqueness

/-! ### 2. Continuous path map and Yamada–Watanabe uniqueness in law -/

section UniquenessInLaw

/-- Restriction of a process `X : ℝ≥0 → Ω → Euc(d)` to `C(Set.Icc (0 : ℝ≥0) T, Euc(d))`,
defaulting to `0` on sample paths that fail to be continuous on `[0, T]`. -/
def continuousPathRestrict {d : ℕ} {Ω : Type*} (T : ℝ≥0)
    (X : ℝ≥0 → Ω → Euc(d)) (ω : Ω) : C(Set.Icc (0 : ℝ≥0) T, Euc(d)) :=
  @dite _ (Continuous fun t : Set.Icc (0 : ℝ≥0) T ↦ X t.1 ω)
    (Classical.propDecidable _)
    (fun h ↦ ⟨fun t ↦ X t.1 ω, h⟩) (fun _ ↦ 0)

/-- Definitional unfolding of `ProbabilityTheory.continuousPathRestrict`. -/
theorem continuousPathRestrict_def {d : ℕ} {Ω : Type*} (T : ℝ≥0)
    (X : ℝ≥0 → Ω → Euc(d)) (ω : Ω) :
    continuousPathRestrict T X ω =
      @dite _ (Continuous fun t : Set.Icc (0 : ℝ≥0) T ↦ X t.1 ω)
        (Classical.propDecidable _)
        (fun h ↦ ⟨fun t ↦ X t.1 ω, h⟩) (fun _ ↦ 0) := by
  rfl

/-- Evaluation of `continuousPathRestrict T X ω` on a continuous sample path on `[0, T]`. -/
theorem continuousPathRestrict_of_continuous {d : ℕ} {Ω : Type*} {T : ℝ≥0}
    {X : ℝ≥0 → Ω → Euc(d)} {ω : Ω}
    (h : Continuous (fun t : Set.Icc (0 : ℝ≥0) T ↦ X t.1 ω))
    (t : Set.Icc (0 : ℝ≥0) T) :
    continuousPathRestrict T X ω t = X t.1 ω := by
  simp only [continuousPathRestrict_def, h, ↓reduceDIte]
  rfl

/-- Almost-everywhere evaluation of `continuousPathRestrict T X` when `X` has a.s. continuous
sample paths. -/
theorem continuousPathRestrict_ae_apply {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (T : ℝ≥0) {X : ℝ≥0 → Ω → Euc(d)}
    (hcont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) :
    ∀ᵐ ω ∂P, ∀ t : Set.Icc (0 : ℝ≥0) T, continuousPathRestrict T X ω t = X t.1 ω :=
  hcont.mono fun _ hω t ↦ continuousPathRestrict_of_continuous (hω.comp continuous_subtype_val) t

/-- Borel measurability of `continuousPathRestrict T X` when every sample path is continuous on
`[0, T]` and `X t` is measurable for all `t ≤ T`. -/
theorem measurable_continuousPathRestrict_of_continuous {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (T : ℝ≥0) {X : ℝ≥0 → Ω → Euc(d)}
    (hmeas : ∀ t ≤ T, Measurable (X t))
    (hcont : ∀ ω, Continuous (fun t : Set.Icc (0 : ℝ≥0) T ↦ X t.1 ω)) :
    Measurable (continuousPathRestrict T X) := by
  rw [ContinuousMap.measurable_iff_eval]
  intro t
  have heq : (fun ω ↦ continuousPathRestrict T X ω t) = X t.1 :=
    funext fun ω ↦ continuousPathRestrict_of_continuous (hcont ω) t
  rw [heq]; exact hmeas t.1 t.2.2

/-- `AEMeasurable` property of `continuousPathRestrict T X` when `X t` is `AEMeasurable` for all
`t ≤ T` and `X` has `P`-a.s. continuous sample paths. -/
theorem aemeasurable_continuousPathRestrict {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (T : ℝ≥0) {X : ℝ≥0 → Ω → Euc(d)}
    (hmeas : ∀ t ≤ T, AEMeasurable (X t) P)
    (hcont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) :
    AEMeasurable (continuousPathRestrict T X) P := by
  rw [ContinuousMap.aemeasurable_iff_eval_of_dense (D := Set.univ) dense_univ]
  intro t _
  exact (hmeas t.1 t.2.2).congr
    ((continuousPathRestrict_ae_apply T hcont).mono fun _ h ↦ (h t).symm)

private lemma map_init_increments_eq {d m : ℕ}
    {Ω₁ : Type*} {mΩ₁ : MeasurableSpace Ω₁}
    {ℱ₁ : Filtration ℝ≥0 mΩ₁} {B₁ : Fin m → ℝ≥0 → Ω₁ → ℝ} {P₁ : Measure Ω₁}
    {Ω₂ : Type*} {mΩ₂ : MeasurableSpace Ω₂}
    {ℱ₂ : Filtration ℝ≥0 mΩ₂} {B₂ : Fin m → ℝ≥0 → Ω₂ → ℝ} {P₂ : Measure Ω₂}
    (hB₁ : IsFilteredIndepPreBrownian ℱ₁ B₁ P₁)
    (hB₂ : IsFilteredIndepPreBrownian ℱ₂ B₂ P₂)
    {T : ℝ≥0} {X₀ : Ω₁ → Euc(d)} {Y₀ : Ω₂ → Euc(d)}
    (hX₀_meas : Measurable[ℱ₁ 0] X₀) (hY₀_meas : Measurable[ℱ₂ 0] Y₀)
    (hlaw₀ : Measure.map X₀ P₁ = Measure.map Y₀ P₂) (M : ℕ) :
    Measure.map (fun ω ↦ (X₀ ω, fun (k : Fin M) (j : Fin m) ↦
        B₁ j (((k.1 + 1 : ℕ) : ℝ≥0) * T / (M : ℝ≥0)) ω -
          B₁ j ((k.1 : ℝ≥0) * T / (M : ℝ≥0)) ω)) P₁ =
      Measure.map (fun ω ↦ (Y₀ ω, fun (k : Fin M) (j : Fin m) ↦
        B₂ j (((k.1 + 1 : ℕ) : ℝ≥0) * T / (M : ℝ≥0)) ω -
          B₂ j ((k.1 : ℝ≥0) * T / (M : ℝ≥0)) ω)) P₂ := by
  have := hB₁.isProbabilityMeasure
  have := hB₂.isProbabilityMeasure
  let τ (k : ℕ) : ℝ≥0 := (k : ℝ≥0) * T / (M : ℝ≥0)
  let Δ₁ (k : ℕ) (ω : Ω₁) (j : Fin m) : ℝ := B₁ j (τ (k + 1)) ω - B₁ j (τ k) ω
  let Δ₂ (k : ℕ) (ω : Ω₂) (j : Fin m) : ℝ := B₂ j (τ (k + 1)) ω - B₂ j (τ k) ω
  have hstep (k : ℕ) : τ k ≤ τ (k + 1) := gridTime_monotone T M (Nat.le_succ k)
  have hB₁_m (j : Fin m) (t : ℝ≥0) : Measurable (B₁ j t) :=
    (hB₁.2.2.1 j t).mono (ℱ₁.le t) le_rfl
  have hB₂_m (j : Fin m) (t : ℝ≥0) : Measurable (B₂ j t) :=
    (hB₂.2.2.1 j t).mono (ℱ₂.le t) le_rfl
  have hΔ_law (k : ℕ) : Measure.map (Δ₁ k) P₁ = Measure.map (Δ₂ k) P₂ := by
    have h1 := (hB₁.2.2.2 (hstep k)).1.map_fun_eq_pi_map fun j ↦
      ((hB₁_m j (τ (k + 1))).sub (hB₁_m j (τ k))).aemeasurable
    have h2 := (hB₂.2.2.2 (hstep k)).1.map_fun_eq_pi_map fun j ↦
      ((hB₂_m j (τ (k + 1))).sub (hB₂_m j (τ k))).aemeasurable
    change Measure.map (fun ω j ↦ (B₁ j (τ (k + 1)) - B₁ j (τ k)) ω) P₁ =
      Measure.map (fun ω j ↦ (B₂ j (τ (k + 1)) - B₂ j (τ k)) ω) P₂
    rw [h1, h2]; congr 1; funext j
    exact ((hB₁.2.1 j).hasLaw_sub_of_le (hstep k)).map_eq.trans
      ((hB₂.2.1 j).hasLaw_sub_of_le (hstep k)).map_eq.symm
  suffices hind : ∀ n : ℕ,
      Measure.map (fun ω ↦ (X₀ ω, fun (k : Fin n) ↦ Δ₁ k.1 ω)) P₁ =
      Measure.map (fun ω ↦ (Y₀ ω, fun (k : Fin n) ↦ Δ₂ k.1 ω)) P₂ from hind M
  intro n
  induction n with
  | zero =>
    let e : Euc(d) → Euc(d) × (Fin 0 → Fin m → ℝ) := fun x ↦ (x, Fin.elim0)
    have he : Measurable e := measurable_id.prodMk (Measurable.of_eval fun k ↦ k.elim0)
    have h1 : (fun ω ↦ (X₀ ω, fun (k : Fin 0) ↦ Δ₁ k.1 ω)) = e ∘ X₀ :=
      funext fun _ ↦ Prod.ext rfl (funext fun k ↦ k.elim0)
    have h2 : (fun ω ↦ (Y₀ ω, fun (k : Fin 0) ↦ Δ₂ k.1 ω)) = e ∘ Y₀ :=
      funext fun _ ↦ Prod.ext rfl (funext fun k ↦ k.elim0)
    rw [h1, h2, ← Measure.map_map he (hX₀_meas.mono (ℱ₁.le 0) le_rfl),
      ← Measure.map_map he (hY₀_meas.mono (ℱ₂.le 0) le_rfl), hlaw₀]
  | succ n ih =>
    let P₁n (ω : Ω₁) : Euc(d) × (Fin n → Fin m → ℝ) := (X₀ ω, fun k ↦ Δ₁ k.1 ω)
    let P₂n (ω : Ω₂) : Euc(d) × (Fin n → Fin m → ℝ) := (Y₀ ω, fun k ↦ Δ₂ k.1 ω)
    have hP₁n_meas : Measurable[ℱ₁ (τ n)] P₁n :=
      (hX₀_meas.mono (ℱ₁.mono zero_le) le_rfl).prodMk
        (@Measurable.of_eval _ _ _ (ℱ₁ (τ n)) _ _ fun k ↦
          @Measurable.of_eval _ _ _ (ℱ₁ (τ n)) _ _ fun j ↦ by
            have hk1 : τ (k.1 + 1) ≤ τ n := gridTime_monotone T M (Nat.succ_le_of_lt k.2)
            exact ((hB₁.2.2.1 j _).mono (ℱ₁.mono hk1) le_rfl).sub
              ((hB₁.2.2.1 j _).mono (ℱ₁.mono ((hstep k.1).trans hk1)) le_rfl))
    have hP₂n_meas : Measurable[ℱ₂ (τ n)] P₂n :=
      (hY₀_meas.mono (ℱ₂.mono zero_le) le_rfl).prodMk
        (@Measurable.of_eval _ _ _ (ℱ₂ (τ n)) _ _ fun k ↦
          @Measurable.of_eval _ _ _ (ℱ₂ (τ n)) _ _ fun j ↦ by
            have hk1 : τ (k.1 + 1) ≤ τ n := gridTime_monotone T M (Nat.succ_le_of_lt k.2)
            exact ((hB₂.2.2.1 j _).mono (ℱ₂.mono hk1) le_rfl).sub
              ((hB₂.2.2.1 j _).mono (ℱ₂.mono ((hstep k.1).trans hk1)) le_rfl))
    have hΔ₁_meas : Measurable (Δ₁ n) :=
      Measurable.of_eval fun j ↦ (hB₁_m j (τ (n + 1))).sub (hB₁_m j (τ n))
    have hΔ₂_meas : Measurable (Δ₂ n) :=
      Measurable.of_eval fun j ↦ (hB₂_m j (τ (n + 1))).sub (hB₂_m j (τ n))
    have hind₁ : IndepFun P₁n (Δ₁ n) P₁ :=
      (IndepFun_iff_Indep _ _ _).mpr
        (indep_of_indep_of_le_left (hB₁.2.2.2 (hstep n)).2.symm hP₁n_meas.comap_le)
    have hind₂ : IndepFun P₂n (Δ₂ n) P₂ :=
      (IndepFun_iff_Indep _ _ _).mpr
        (indep_of_indep_of_le_left (hB₂.2.2.2 (hstep n)).2.symm hP₂n_meas.comap_le)
    have hprod_eq : Measure.map (fun ω ↦ (P₁n ω, Δ₁ n ω)) P₁ =
        Measure.map (fun ω ↦ (P₂n ω, Δ₂ n ω)) P₂ := by
      rw [(indepFun_iff_map_prod_eq_prod_map_map
          (hP₁n_meas.mono (ℱ₁.le _) le_rfl).aemeasurable hΔ₁_meas.aemeasurable).mp hind₁,
        (indepFun_iff_map_prod_eq_prod_map_map
          (hP₂n_meas.mono (ℱ₂.le _) le_rfl).aemeasurable hΔ₂_meas.aemeasurable).mp hind₂,
        ih, hΔ_law n]
    let snocMap : (Euc(d) × (Fin n → Fin m → ℝ)) × (Fin m → ℝ) →
        Euc(d) × (Fin (n + 1) → Fin m → ℝ) := fun q ↦ (q.1.1, Fin.snoc q.1.2 q.2)
    have hsnoc_meas : Measurable snocMap :=
      (measurable_fst.comp measurable_fst).prodMk (Measurable.of_eval fun k ↦
        Fin.lastCases (by simp only [Fin.snoc_last]; exact measurable_snd)
          (fun k' ↦ by
            simp only [Fin.snoc_castSucc]
            exact (measurable_pi_apply k').comp (measurable_snd.comp measurable_fst)) k)
    have h1 : (fun ω ↦ (X₀ ω, fun (k : Fin (n + 1)) ↦ Δ₁ k.1 ω)) =
        snocMap ∘ fun ω ↦ (P₁n ω, Δ₁ n ω) := funext fun _ ↦ Prod.ext rfl (funext fun k ↦
      Fin.lastCases (by simp [snocMap, Fin.snoc_last])
        (fun _ ↦ by simp [snocMap, P₁n, Fin.snoc_castSucc]) k)
    have h2 : (fun ω ↦ (Y₀ ω, fun (k : Fin (n + 1)) ↦ Δ₂ k.1 ω)) =
        snocMap ∘ fun ω ↦ (P₂n ω, Δ₂ n ω) := funext fun _ ↦ Prod.ext rfl (funext fun k ↦
      Fin.lastCases (by simp [snocMap, Fin.snoc_last])
        (fun _ ↦ by simp [snocMap, P₂n, Fin.snoc_castSucc]) k)
    rw [h1, h2, ← Measure.map_map hsnoc_meas ((hP₁n_meas.mono (ℱ₁.le _) le_rfl).prodMk hΔ₁_meas),
      ← Measure.map_map hsnoc_meas ((hP₂n_meas.mono (ℱ₂.le _) le_rfl).prodMk hΔ₂_meas), hprod_eq]

private lemma eulerGrid_tuple_law_eq {d m : ℕ}
    {Ω₁ : Type*} {mΩ₁ : MeasurableSpace Ω₁}
    {ℱ₁ : Filtration ℝ≥0 mΩ₁} {B₁ : Fin m → ℝ≥0 → Ω₁ → ℝ} {P₁ : Measure Ω₁}
    {Ω₂ : Type*} {mΩ₂ : MeasurableSpace Ω₂}
    {ℱ₂ : Filtration ℝ≥0 mΩ₂} {B₂ : Fin m → ℝ≥0 → Ω₂ → ℝ} {P₂ : Measure Ω₂}
    (hB₁ : IsFilteredIndepPreBrownian ℱ₁ B₁ P₁)
    (hB₂ : IsFilteredIndepPreBrownian ℱ₂ B₂ P₂)
    {T : ℝ≥0} {X₀ : Ω₁ → Euc(d)} {Y₀ : Ω₂ → Euc(d)}
    {b : Euc(d) → Euc(d)} {σ : Euc(d) → Matrix (Fin d) (Fin m) ℝ} {L : ℝ}
    (hcoeff : IsMultidimLipschitzCoeff b σ L)
    (hX₀_meas : Measurable[ℱ₁ 0] X₀) (hY₀_meas : Measurable[ℱ₂ 0] Y₀)
    (hlaw₀ : Measure.map X₀ P₁ = Measure.map Y₀ P₂)
    (M : ℕ) {ι : Type*} (kIdx : ι → ℕ) (hk : ∀ l, kIdx l ≤ M) :
    Measure.map (fun ω (l : ι) ↦
        lipschitzMultidimEulerGrid b σ T M (X₀ ω) (fun j t ↦ B₁ j t ω) (kIdx l)) P₁ =
      Measure.map (fun ω (l : ι) ↦
        lipschitzMultidimEulerGrid b σ T M (Y₀ ω) (fun j t ↦ B₂ j t ω) (kIdx l)) P₂ := by
  let g : Euc(d) × (Fin M → Fin m → ℝ) → ι → Euc(d) :=
    fun p l ↦ lipschitzMultidimEulerGridOfIncrements b σ ((T : ℝ) / (M : ℝ)) M p.1 p.2 (kIdx l)
  have hg : Measurable g := Measurable.of_eval fun l ↦
    (continuous_lipschitzMultidimEulerGridOfIncrements hcoeff.continuous_drift
      hcoeff.continuous_diff _ M (kIdx l)).measurable
  let inc₁ (ω : Ω₁) : Euc(d) × (Fin M → Fin m → ℝ) :=
    (X₀ ω, fun (k : Fin M) j ↦ B₁ j (((k.1 + 1 : ℕ) : ℝ≥0) * T / (M : ℝ≥0)) ω -
      B₁ j ((k.1 : ℝ≥0) * T / (M : ℝ≥0)) ω)
  let inc₂ (ω : Ω₂) : Euc(d) × (Fin M → Fin m → ℝ) :=
    (Y₀ ω, fun (k : Fin M) j ↦ B₂ j (((k.1 + 1 : ℕ) : ℝ≥0) * T / (M : ℝ≥0)) ω -
      B₂ j ((k.1 : ℝ≥0) * T / (M : ℝ≥0)) ω)
  have hinc₁ : Measurable inc₁ :=
    (hX₀_meas.mono (ℱ₁.le 0) le_rfl).prodMk (Measurable.of_eval fun _ ↦
      Measurable.of_eval fun j ↦
        ((hB₁.2.2.1 j _).mono (ℱ₁.le _) le_rfl).sub ((hB₁.2.2.1 j _).mono (ℱ₁.le _) le_rfl))
  have hinc₂ : Measurable inc₂ :=
    (hY₀_meas.mono (ℱ₂.le 0) le_rfl).prodMk (Measurable.of_eval fun _ ↦
      Measurable.of_eval fun j ↦
        ((hB₂.2.2.1 j _).mono (ℱ₂.le _) le_rfl).sub ((hB₂.2.2.1 j _).mono (ℱ₂.le _) le_rfl))
  have h1 : (fun ω (l : ι) ↦
      lipschitzMultidimEulerGrid b σ T M (X₀ ω) (fun j t ↦ B₁ j t ω) (kIdx l)) = g ∘ inc₁ :=
    funext fun _ ↦ funext fun l ↦
      (lipschitzMultidimEulerGridOfIncrements_eq_lipschitzMultidimEulerGrid b σ T M _ _ (hk l)).symm
  have h2 : (fun ω (l : ι) ↦
      lipschitzMultidimEulerGrid b σ T M (Y₀ ω) (fun j t ↦ B₂ j t ω) (kIdx l)) = g ∘ inc₂ :=
    funext fun _ ↦ funext fun l ↦
      (lipschitzMultidimEulerGridOfIncrements_eq_lipschitzMultidimEulerGrid b σ T M _ _ (hk l)).symm
  rw [h1, h2, ← Measure.map_map hg hinc₁, ← Measure.map_map hg hinc₂,
    map_init_increments_eq hB₁ hB₂ hX₀_meas hY₀_meas hlaw₀ M]

private lemma tendsto_integral_eulerGrid_lipschitz {d m : ℕ}
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ j : Fin m, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {T : ℝ≥0} {X₀ : Ω → Euc(d)} {b : Euc(d) → Euc(d)}
    {σ : Euc(d) → Matrix (Fin d) (Fin m) ℝ} {X : ℝ≥0 → Ω → Euc(d)} {L : ℝ}
    (hX : SolvesMultidimItoSDE hB T X₀ b σ X) (hcoeff : IsMultidimLipschitzCoeff b σ L)
    (hX₀_meas : Measurable[ℱ 0] X₀) (hX₀_L2 : MemLp (fun ω ↦ ‖X₀ ω‖) 2 P)
    {I : Finset (Set.Icc (0 : ℝ≥0) T)} {Φ : (I → Euc(d)) → ℝ} {K : ℝ≥0}
    (hΦ_lip : LipschitzWith K Φ) (hΦ_bdd : ∃ B_Φ : ℝ, ∀ x, |Φ x| ≤ B_Φ)
    (kIdx : ℕ → I → ℕ) (hkIdx_le : ∀ M s, kIdx M s ≤ M)
    (htime_err : ∀ M, 1 ≤ M → ∀ s : I,
      |((s.1.1 : ℝ) - ((((kIdx M s : ℝ≥0) * T / (M : ℝ≥0) : ℝ≥0) : ℝ)))| ≤
        (T : ℝ) / (M : ℝ)) :
    Tendsto (fun n : ℕ ↦ ∫ ω, Φ (fun s : I ↦
        lipschitzMultidimEulerGrid b σ T (n + 1) (X₀ ω) (fun j t ↦ B j t ω) (kIdx (n + 1) s)) ∂P)
      atTop (𝓝 (∫ ω, Φ (fun s : I ↦ X s.1.1 ω) ∂P)) := by
  have := hB.isProbabilityMeasure
  obtain ⟨B_Φ, hBΦ⟩ := hΦ_bdd
  obtain ⟨_, _, hX_L2, _, _⟩ :=
    memLp_and_integral_sq_le_of_solvesMultidimItoSDE hB hB_cont hX hcoeff hX₀_meas hX₀_L2
  obtain ⟨C_inc, hCi0, hX_inc⟩ :=
    integral_norm_sub_sq_le_of_solvesMultidimItoSDE hB hB_cont hX hcoeff hX₀_meas hX₀_L2
  obtain ⟨C_em, hCe0, hX_em⟩ :=
    integral_norm_sub_lipschitzMultidimEulerGrid_sq_le_of_solvesMultidimItoSDE hB hB_cont hX hcoeff
      hX₀_meas hX₀_L2
  let D : ℝ := (K : ℝ) * √((I.card : ℝ) * (2 * C_inc * (T : ℝ) + 2 * C_em))
  have hdiff_le (n : ℕ) :
      |∫ ω, Φ (fun s : I ↦
          lipschitzMultidimEulerGrid b σ T (n + 1) (X₀ ω)
            (fun j t ↦ B j t ω) (kIdx (n + 1) s)) ∂P -
        ∫ ω, Φ (fun s : I ↦ X s.1.1 ω) ∂P| ≤ D / √((n : ℝ) + 1) := by
    let M : ℕ := n + 1
    have hM : 1 ≤ M := Nat.succ_le_succ (Nat.zero_le n)
    let E_tup (ω : Ω) (s : I) : Euc(d) :=
      lipschitzMultidimEulerGrid b σ T M (X₀ ω) (fun j t ↦ B j t ω) (kIdx M s)
    let X_tup (ω : Ω) (s : I) : Euc(d) := X s.1.1 ω
    have hE_meas : Measurable E_tup := Measurable.of_eval fun s ↦
      ((stronglyMeasurable_lipschitzMultidimEulerGrid hcoeff (fun j ↦ hB.2.2.1 j) hX₀_meas T M
        (kIdx M s)).mono (ℱ.le _)).measurable
    have hX_meas : Measurable X_tup :=
      Measurable.of_eval fun s ↦ ((hX.stronglyAdapted s.1.1).mono (ℱ.le _)).measurable
    have hΦE_int : Integrable (fun ω ↦ Φ (E_tup ω)) P :=
      Integrable.of_bound (hΦ_lip.continuous.measurable.comp hE_meas).aestronglyMeasurable B_Φ
        (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hBΦ _)
    have hΦX_int : Integrable (fun ω ↦ Φ (X_tup ω)) P :=
      Integrable.of_bound (hΦ_lip.continuous.measurable.comp hX_meas).aestronglyMeasurable B_Φ
        (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hBΦ _)
    have hcoord_lp (s : I) : MemLp (fun ω ↦ ‖X_tup ω s - E_tup ω s‖) 2 P :=
      memLp_norm_sub_of_memLp ((hX.stronglyAdapted s.1.1).mono (ℱ.le _))
        ((stronglyMeasurable_lipschitzMultidimEulerGrid hcoeff (fun j ↦ hB.2.2.1 j) hX₀_meas T M
          (kIdx M s)).mono (ℱ.le _))
        (hX_L2 s.1.1 s.1.2.2).1
        (memLp_norm_lipschitzMultidimEulerGrid hB hcoeff hX₀_meas hX₀_L2 T M (kIdx M s))
    have hdist_lp : MemLp (fun ω ↦ dist (E_tup ω) (X_tup ω)) 2 P :=
      (memLp_finsetSum Finset.univ fun s _ ↦ hcoord_lp s).mono
        (hE_meas.dist hX_meas).aestronglyMeasurable (.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg dist_nonneg,
            Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _),
            dist_pi_le_iff (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
          intro s; rw [dist_comm, dist_eq_norm]
          exact Finset.single_le_sum (f := fun s : I ↦ ‖X_tup ω s - E_tup ω s‖)
            (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ s))
    have hdist_sq_le : ∫ ω, (dist (E_tup ω) (X_tup ω)) ^ 2 ∂P ≤
        ((I.card : ℝ) * (2 * C_inc * (T : ℝ) + 2 * C_em)) / (M : ℝ) := by
      have hpt (ω : Ω) : (dist (E_tup ω) (X_tup ω)) ^ 2 ≤
          ∑ s : I, ‖X_tup ω s - E_tup ω s‖ ^ 2 := by
        have hle_sum : dist (E_tup ω) (X_tup ω) ≤ √(∑ s : I, ‖X_tup ω s - E_tup ω s‖ ^ 2) := by
          rw [dist_pi_le_iff (Real.sqrt_nonneg _)]
          intro s; rw [dist_comm, dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _)]
          exact Real.sqrt_le_sqrt
            (Finset.single_le_sum (f := fun s : I ↦ ‖X_tup ω s - E_tup ω s‖ ^ 2)
              (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ s))
        exact (pow_le_pow_left₀ dist_nonneg hle_sum 2).trans_eq
          (Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      have hcoord_sq (s : I) :
          ∫ ω, ‖X_tup ω s - E_tup ω s‖ ^ 2 ∂P ≤
            (2 * C_inc * (T : ℝ) + 2 * C_em) / (M : ℝ) := by
        let t_s : ℝ≥0 := (kIdx M s : ℝ≥0) * T / (M : ℝ≥0)
        have hts_le : t_s ≤ T := gridTime_le_horizon T (hkIdx_le M s)
        have h1_int := (memLp_norm_sub_of_memLp ((hX.stronglyAdapted s.1.1).mono (ℱ.le _))
          ((hX.stronglyAdapted t_s).mono (ℱ.le _)) (hX_L2 s.1.1 s.1.2.2).1
          (hX_L2 t_s hts_le).1).integrable_sq
        have h2_int := (memLp_norm_sub_of_memLp ((hX.stronglyAdapted t_s).mono (ℱ.le _))
          ((stronglyMeasurable_lipschitzMultidimEulerGrid hcoeff (fun j ↦ hB.2.2.1 j) hX₀_meas T M
            (kIdx M s)).mono (ℱ.le _)) (hX_L2 t_s hts_le).1
          (memLp_norm_lipschitzMultidimEulerGrid hB hcoeff hX₀_meas hX₀_L2 T M
            (kIdx M s))).integrable_sq
        calc ∫ ω, ‖X_tup ω s - E_tup ω s‖ ^ 2 ∂P
            ≤ ∫ ω, (2 * ‖X s.1.1 ω - X t_s ω‖ ^ 2 + 2 * ‖X t_s ω - E_tup ω s‖ ^ 2) ∂P :=
              integral_mono (hcoord_lp s).integrable_sq
                ((h1_int.const_mul 2).add (h2_int.const_mul 2))
                fun ω ↦ norm_sub_sq_le_two_add _ (X t_s ω) _
          _ = 2 * (∫ ω, ‖X s.1.1 ω - X t_s ω‖ ^ 2 ∂P) +
                2 * (∫ ω, ‖X t_s ω - E_tup ω s‖ ^ 2 ∂P) := by
              rw [integral_add (h1_int.const_mul 2) (h2_int.const_mul 2),
                integral_const_mul, integral_const_mul]
          _ ≤ 2 * (C_inc * ((T : ℝ) / (M : ℝ))) + 2 * (C_em / (M : ℝ)) :=
              add_le_add (mul_le_mul_of_nonneg_left ((hX_inc t_s hts_le s.1.1 s.1.2.2).trans
                (mul_le_mul_of_nonneg_left (htime_err M hM s) hCi0)) (by norm_num))
                (mul_le_mul_of_nonneg_left (hX_em M hM (kIdx M s) (hkIdx_le M s)) (by norm_num))
          _ = (2 * C_inc * (T : ℝ) + 2 * C_em) / (M : ℝ) := by ring
      calc ∫ ω, (dist (E_tup ω) (X_tup ω)) ^ 2 ∂P
          ≤ ∫ ω, ∑ s : I, ‖X_tup ω s - E_tup ω s‖ ^ 2 ∂P :=
            integral_mono hdist_lp.integrable_sq
              (integrable_finsetSum Finset.univ fun s _ ↦ (hcoord_lp s).integrable_sq) hpt
        _ = ∑ s : I, ∫ ω, ‖X_tup ω s - E_tup ω s‖ ^ 2 ∂P :=
            integral_finsetSum Finset.univ fun s _ ↦ (hcoord_lp s).integrable_sq
        _ ≤ ∑ _s : I, (2 * C_inc * (T : ℝ) + 2 * C_em) / (M : ℝ) :=
            Finset.sum_le_sum fun s _ ↦ hcoord_sq s
        _ = ((I.card : ℝ) * (2 * C_inc * (T : ℝ) + 2 * C_em)) / (M : ℝ) := by
            simp [Finset.sum_const, nsmul_eq_mul, mul_div_assoc]
    have hcs :
        ∫ ω, dist (E_tup ω) (X_tup ω) ∂P ≤ √(∫ ω, (dist (E_tup ω) (X_tup ω)) ^ 2 ∂P) := by
      set c : ℝ := ∫ ω, dist (E_tup ω) (X_tup ω) ∂P
      have hnn : 0 ≤ ∫ ω, (dist (E_tup ω) (X_tup ω) - c) ^ 2 ∂P :=
        integral_nonneg fun _ ↦ sq_nonneg _
      have hsub_int : Integrable (fun ω ↦ (dist (E_tup ω) (X_tup ω)) ^ 2 -
          (2 * c) * dist (E_tup ω) (X_tup ω)) P :=
        hdist_lp.integrable_sq.sub ((hdist_lp.integrable one_le_two).const_mul (2 * c))
      have hrew : ∫ ω, (dist (E_tup ω) (X_tup ω) - c) ^ 2 ∂P =
          (∫ ω, (dist (E_tup ω) (X_tup ω)) ^ 2 ∂P) - 2 * c * c + c ^ 2 := by
        have hfun : (fun ω ↦ (dist (E_tup ω) (X_tup ω) - c) ^ 2) = fun ω ↦
            ((dist (E_tup ω) (X_tup ω)) ^ 2 -
              (2 * c) * dist (E_tup ω) (X_tup ω)) + c ^ 2 :=
          funext fun _ ↦ by ring
        rw [hfun, integral_add hsub_int (integrable_const (c ^ 2)),
          integral_sub hdist_lp.integrable_sq
            ((hdist_lp.integrable one_le_two).const_mul (2 * c)),
          integral_const_mul, integral_const, probReal_univ, one_smul]
      have hsq : c ^ 2 ≤ ∫ ω, (dist (E_tup ω) (X_tup ω)) ^ 2 ∂P := by linarith
      exact (abs_le_of_sq_le_sq' (by
        rw [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]; exact hsq)
        (Real.sqrt_nonneg _)).2
    have hnorm_le : |∫ ω, (Φ (E_tup ω) - Φ (X_tup ω)) ∂P| ≤
        ∫ ω, |Φ (E_tup ω) - Φ (X_tup ω)| ∂P := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (fun ω ↦ Φ (E_tup ω) - Φ (X_tup ω))
    calc |∫ ω, Φ (E_tup ω) ∂P - ∫ ω, Φ (X_tup ω) ∂P|
        = |∫ ω, (Φ (E_tup ω) - Φ (X_tup ω)) ∂P| := by rw [integral_sub hΦE_int hΦX_int]
      _ ≤ ∫ ω, |Φ (E_tup ω) - Φ (X_tup ω)| ∂P := hnorm_le
      _ ≤ ∫ ω, (K : ℝ) * dist (E_tup ω) (X_tup ω) ∂P :=
          integral_mono (hΦE_int.sub hΦX_int).abs
            ((hdist_lp.integrable one_le_two).const_mul (K : ℝ)) fun ω ↦ by
              simpa only [Real.dist_eq] using hΦ_lip.dist_le_mul (E_tup ω) (X_tup ω)
      _ = (K : ℝ) * ∫ ω, dist (E_tup ω) (X_tup ω) ∂P := integral_const_mul _ _
      _ ≤ (K : ℝ) * √(∫ ω, (dist (E_tup ω) (X_tup ω)) ^ 2 ∂P) :=
          mul_le_mul_of_nonneg_left hcs K.coe_nonneg
      _ ≤ (K : ℝ) * √(((I.card : ℝ) * (2 * C_inc * (T : ℝ) + 2 * C_em)) / (M : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdist_sq_le) K.coe_nonneg
      _ = D / √((n : ℝ) + 1) := by
          have hMcoe : (M : ℝ) = (n : ℝ) + 1 := by dsimp only [M]; push_cast; rfl
          rw [hMcoe, Real.sqrt_div (by positivity)]; dsimp only [D]; ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hzero : Tendsto (fun n : ℕ ↦ D / √((n : ℝ) + 1)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n : ℕ ↦ √((n : ℝ) + 1)) atTop atTop :=
      tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr
        ⟨Nat.ceil (b ^ 2), fun n hn ↦ by
          by_cases hb : b ≤ 0
          · exact hb.trans (Real.sqrt_nonneg _)
          · push Not at hb
            rw [← Real.sqrt_sq hb.le]
            exact Real.sqrt_le_sqrt (by linarith [Nat.le_ceil (b ^ 2),
              (Nat.cast_le (α := ℝ).mpr hn)])⟩
    simpa only [mul_zero, div_eq_mul_inv, Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp h2).const_mul D
  obtain ⟨N, hN⟩ := ((tendsto_order.mp hzero).2 ε hε).exists_forall_of_atTop
  exact ⟨N, fun n hn ↦ by rw [Real.dist_eq]; exact (hdiff_le n).trans_lt (hN n hn)⟩

/-- **Yamada–Watanabe uniqueness in law on `C(Set.Icc (0 : ℝ≥0) T, Euc(d))`**: any two strong
solutions `X` on `(Ω₁, ℱ₁, B₁, P₁)` and `Y` on `(Ω₂, ℱ₂, B₂, P₂)` with globally Lipschitz
coefficients `(b, σ)`, $L^2$ initial data, and identical initial distributions
`Measure.map X₀ P₁ = Measure.map Y₀ P₂` induce the exact same Borel probability measure on
`C(Set.Icc (0 : ℝ≥0) T, Euc(d))`. -/
theorem map_continuousPathRestrict_eq_of_solvesMultidimItoSDE
    {d m : ℕ}
    {Ω₁ : Type*} {mΩ₁ : MeasurableSpace Ω₁}
    {ℱ₁ : Filtration ℝ≥0 mΩ₁} {B₁ : Fin m → ℝ≥0 → Ω₁ → ℝ} {P₁ : Measure Ω₁}
    {Ω₂ : Type*} {mΩ₂ : MeasurableSpace Ω₂}
    {ℱ₂ : Filtration ℝ≥0 mΩ₂} {B₂ : Fin m → ℝ≥0 → Ω₂ → ℝ} {P₂ : Measure Ω₂}
    (hB₁ : IsFilteredIndepPreBrownian ℱ₁ B₁ P₁)
    (hB₁_cont : ∀ j : Fin m, ∀ᵐ ω ∂P₁, Continuous (fun t ↦ B₁ j t ω))
    (hB₂ : IsFilteredIndepPreBrownian ℱ₂ B₂ P₂)
    (hB₂_cont : ∀ j : Fin m, ∀ᵐ ω ∂P₂, Continuous (fun t ↦ B₂ j t ω))
    {T : ℝ≥0} {X₀ : Ω₁ → Euc(d)} {Y₀ : Ω₂ → Euc(d)}
    {b : Euc(d) → Euc(d)} {σ : Euc(d) → Matrix (Fin d) (Fin m) ℝ}
    {X : ℝ≥0 → Ω₁ → Euc(d)} {Y : ℝ≥0 → Ω₂ → Euc(d)} {L : ℝ}
    (hX : SolvesMultidimItoSDE hB₁ T X₀ b σ X)
    (hY : SolvesMultidimItoSDE hB₂ T Y₀ b σ Y)
    (hcoeff : IsMultidimLipschitzCoeff b σ L)
    (hX₀_meas : Measurable[ℱ₁ 0] X₀)
    (hY₀_meas : Measurable[ℱ₂ 0] Y₀)
    (hX₀_L2 : MemLp (fun ω ↦ ‖X₀ ω‖) 2 P₁)
    (hlaw₀ : Measure.map X₀ P₁ = Measure.map Y₀ P₂) :
    Measure.map (continuousPathRestrict T X) P₁ =
      Measure.map (continuousPathRestrict T Y) P₂ := by
  have := hB₁.isProbabilityMeasure
  have := hB₂.isProbabilityMeasure
  have hY₀_L2 : MemLp (fun ω ↦ ‖Y₀ ω‖) 2 P₂ := by
    have h1 : MemLp (fun x : Euc(d) ↦ ‖x‖) 2 (Measure.map X₀ P₁) :=
      (memLp_map_measure_iff continuous_norm.aestronglyMeasurable
        (hX₀_meas.mono (ℱ₁.le 0) le_rfl).aemeasurable).mpr hX₀_L2
    rw [hlaw₀] at h1
    exact (memLp_map_measure_iff continuous_norm.aestronglyMeasurable
      (hY₀_meas.mono (ℱ₂.le 0) le_rfl).aemeasurable).mp h1
  let μ₁ : Measure C(Set.Icc (0 : ℝ≥0) T, Euc(d)) := Measure.map (continuousPathRestrict T X) P₁
  let μ₂ : Measure C(Set.Icc (0 : ℝ≥0) T, Euc(d)) := Measure.map (continuousPathRestrict T Y) P₂
  have hRX_ae : AEMeasurable (continuousPathRestrict T X) P₁ :=
    aemeasurable_continuousPathRestrict T
      (fun t _ ↦ ((hX.stronglyAdapted t).mono (ℱ₁.le t)).measurable.aemeasurable) hX.ae_continuous
  have hRY_ae : AEMeasurable (continuousPathRestrict T Y) P₂ :=
    aemeasurable_continuousPathRestrict T
      (fun t _ ↦ ((hY.stronglyAdapted t).mono (ℱ₂.le t)).measurable.aemeasurable) hY.ae_continuous
  have : IsProbabilityMeasure μ₁ := (Measure.isProbabilityMeasure_map_iff hRX_ae).mpr inferInstance
  rw [Measure.eq_iff_forall_finset_map_evalFinset_eq]
  intro I
  have hν₁ : μ₁.map (ContinuousMap.evalFinset I) =
      Measure.map (fun ω (s : I) ↦ X s.1.1 ω) P₁ := by
    rw [AEMeasurable.map_map_of_aemeasurable
      (ContinuousMap.measurable_evalFinset I).aemeasurable hRX_ae]
    exact Measure.map_congr ((continuousPathRestrict_ae_apply T hX.ae_continuous).mono
      fun _ h ↦ funext fun s ↦ by
        simp only [Function.comp_apply, ContinuousMap.evalFinset_apply, h s.1])
  have hν₂ : μ₂.map (ContinuousMap.evalFinset I) =
      Measure.map (fun ω (s : I) ↦ Y s.1.1 ω) P₂ := by
    rw [AEMeasurable.map_map_of_aemeasurable
      (ContinuousMap.measurable_evalFinset I).aemeasurable hRY_ae]
    exact Measure.map_congr ((continuousPathRestrict_ae_apply T hY.ae_continuous).mono
      fun _ h ↦ funext fun s ↦ by
        simp only [Function.comp_apply, ContinuousMap.evalFinset_apply, h s.1])
  rw [hν₁, hν₂]
  let ν₁ : Measure (I → Euc(d)) := Measure.map (fun ω (s : I) ↦ X s.1.1 ω) P₁
  let ν₂ : Measure (I → Euc(d)) := Measure.map (fun ω (s : I) ↦ Y s.1.1 ω) P₂
  have hmX : Measurable (fun ω (s : I) ↦ X s.1.1 ω) :=
    Measurable.of_eval fun s ↦ ((hX.stronglyAdapted s.1.1).mono (ℱ₁.le _)).measurable
  have hmY : Measurable (fun ω (s : I) ↦ Y s.1.1 ω) :=
    Measurable.of_eval fun s ↦ ((hY.stronglyAdapted s.1.1).mono (ℱ₂.le _)).measurable
  have : IsProbabilityMeasure ν₁ :=
    (Measure.isProbabilityMeasure_map_iff hmX.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure ν₂ :=
    (Measure.isProbabilityMeasure_map_iff hmY.aemeasurable).mpr inferInstance
  let kIdx (M : ℕ) (s : I) : ℕ :=
    if T = 0 then 0 else min (Nat.floor ((M : ℝ) * ((s.1.1 : ℝ) / (T : ℝ)))) M
  have hkIdx_le (M : ℕ) (s : I) : kIdx M s ≤ M := by
    dsimp only [kIdx]; split_ifs
    · exact Nat.zero_le M
    · exact min_le_right _ _
  have htime_err (M : ℕ) (hM : 1 ≤ M) (s : I) :
      |((s.1.1 : ℝ) - ((((kIdx M s : ℝ≥0) * T / (M : ℝ≥0) : ℝ≥0) : ℝ)))| ≤
        (T : ℝ) / (M : ℝ) := by
    by_cases hT0 : T = 0
    · subst hT0; have hs0 : s.1.1 = 0 := le_antisymm s.1.2.2 zero_le; simp [kIdx, hs0]
    · have hTpos : (0 : ℝ) < (T : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hT0)
      have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
      have hfl_le : Nat.floor ((M : ℝ) * ((s.1.1 : ℝ) / (T : ℝ))) ≤ M :=
        Nat.floor_le_of_le (by
          have := mul_le_of_le_one_right hMpos.le
            ((div_le_one hTpos).mpr (NNReal.coe_le_coe.mpr s.1.2.2))
          simpa using this)
      have hk_eq : kIdx M s = Nat.floor ((M : ℝ) * ((s.1.1 : ℝ) / (T : ℝ))) := by
        simp [kIdx, hT0, min_eq_left hfl_le]
      rw [hk_eq]; push_cast
      have h1 := Nat.floor_le (a := (M : ℝ) * ((s.1.1 : ℝ) / (T : ℝ))) (by positivity)
      have h2 : (M : ℝ) * ((s.1.1 : ℝ) / (T : ℝ)) - 1 <
          (Nat.floor ((M : ℝ) * ((s.1.1 : ℝ) / (T : ℝ))) : ℝ) := by
        linarith [Nat.lt_floor_add_one ((M : ℝ) * ((s.1.1 : ℝ) / (T : ℝ)))]
      have hlo :
          (Nat.floor ((M : ℝ) * ((s.1.1 : ℝ) / (T : ℝ))) : ℝ) * (T : ℝ) / (M : ℝ) ≤
            (s.1.1 : ℝ) := by
        rw [div_le_iff₀ hMpos]
        have hmul := mul_le_mul_of_nonneg_right h1 hTpos.le
        have hsimp :
            (M : ℝ) * ((s.1.1 : ℝ) / (T : ℝ)) * (T : ℝ) = (s.1.1 : ℝ) * (M : ℝ) := by
          field_simp [hTpos.ne']
        linarith
      have hhi : (s.1.1 : ℝ) - (T : ℝ) / (M : ℝ) ≤
          (Nat.floor ((M : ℝ) * ((s.1.1 : ℝ) / (T : ℝ))) : ℝ) * (T : ℝ) / (M : ℝ) := by
        rw [le_div_iff₀ hMpos]
        have hmul := mul_le_mul_of_nonneg_right h2.le hTpos.le
        have hsimp : ((M : ℝ) * ((s.1.1 : ℝ) / (T : ℝ)) - 1) * (T : ℝ) =
            ((s.1.1 : ℝ) - (T : ℝ) / (M : ℝ)) * (M : ℝ) := by
          field_simp [hTpos.ne', hMpos.ne']
        linarith
      rw [abs_of_nonneg (sub_nonneg.mpr hlo)]; linarith
  refine ext_of_generate_finite {F : Set (I → Euc(d)) | IsClosed F}
    (by rw [BorelSpace.measurable_eq (α := I → Euc(d)), borel_eq_generateFrom_isClosed])
    isPiSystem_isClosed (fun F hF ↦ ?_) (by simp)
  have hclosed_real : ν₁.real F = ν₂.real F := by
    have ht₁ := tendsto_integral_thickenedIndicator_of_isClosed ν₁ hF
      (δs := fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) (fun _ ↦ by positivity)
      tendsto_one_div_add_atTop_nhds_zero_nat
    have ht₂ := tendsto_integral_thickenedIndicator_of_isClosed ν₂ hF
      (δs := fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) (fun _ ↦ by positivity)
      tendsto_one_div_add_atTop_nhds_zero_nat
    refine tendsto_nhds_unique ht₁ (ht₂.congr fun n ↦ ?_)
    let δ : ℝ := (1 : ℝ) / ((n : ℝ) + 1)
    have hδ : 0 < δ := by positivity
    let Φ : (I → Euc(d)) → ℝ := fun x ↦ (thickenedIndicator hδ F x : ℝ)
    have hΦ_lip : LipschitzWith δ.toNNReal⁻¹ Φ := by
      change LipschitzWith δ.toNNReal⁻¹ (NNReal.toReal ∘ thickenedIndicator hδ F)
      simpa only [one_mul] using
        NNReal.isometry_coe.lipschitzWith.comp (lipschitzWith_thickenedIndicator hδ F)
    have hΦ_bdd : ∃ B : ℝ, ∀ x, |Φ x| ≤ B :=
      ⟨1, fun x ↦ by
        rw [abs_of_nonneg (NNReal.coe_nonneg _)]
        exact_mod_cast thickenedIndicator_le_one hδ F x⟩
    change ∫ x, Φ x ∂ν₂ = ∫ x, Φ x ∂ν₁
    rw [integral_map hmY.aemeasurable hΦ_lip.continuous.aestronglyMeasurable,
      integral_map hmX.aemeasurable hΦ_lip.continuous.aestronglyMeasurable]
    have htX := tendsto_integral_eulerGrid_lipschitz hB₁ hB₁_cont hX hcoeff hX₀_meas hX₀_L2
      hΦ_lip hΦ_bdd kIdx hkIdx_le htime_err
    have htY := tendsto_integral_eulerGrid_lipschitz hB₂ hB₂_cont hY hcoeff hY₀_meas hY₀_L2
      hΦ_lip hΦ_bdd kIdx hkIdx_le htime_err
    have hseq (r : ℕ) :
        ∫ ω, Φ (fun s : I ↦
            lipschitzMultidimEulerGrid b σ T (r + 1) (X₀ ω)
              (fun j t ↦ B₁ j t ω) (kIdx (r + 1) s)) ∂P₁ =
        ∫ ω, Φ (fun s : I ↦
            lipschitzMultidimEulerGrid b σ T (r + 1) (Y₀ ω)
              (fun j t ↦ B₂ j t ω) (kIdx (r + 1) s)) ∂P₂ := by
      have hm₁ : Measurable (fun ω (s : I) ↦
          lipschitzMultidimEulerGrid b σ T (r + 1) (X₀ ω)
            (fun j t ↦ B₁ j t ω) (kIdx (r + 1) s)) :=
        Measurable.of_eval fun s ↦ ((stronglyMeasurable_lipschitzMultidimEulerGrid hcoeff
          (fun j ↦ hB₁.2.2.1 j) hX₀_meas T (r + 1) (kIdx (r + 1) s)).mono (ℱ₁.le _)).measurable
      have hm₂ : Measurable (fun ω (s : I) ↦
          lipschitzMultidimEulerGrid b σ T (r + 1) (Y₀ ω)
            (fun j t ↦ B₂ j t ω) (kIdx (r + 1) s)) :=
        Measurable.of_eval fun s ↦ ((stronglyMeasurable_lipschitzMultidimEulerGrid hcoeff
          (fun j ↦ hB₂.2.2.1 j) hY₀_meas T (r + 1) (kIdx (r + 1) s)).mono (ℱ₂.le _)).measurable
      rw [← integral_map hm₁.aemeasurable hΦ_lip.continuous.aestronglyMeasurable,
        ← integral_map hm₂.aemeasurable hΦ_lip.continuous.aestronglyMeasurable,
        eulerGrid_tuple_law_eq hB₁ hB₂ hcoeff hX₀_meas hY₀_meas hlaw₀ (r + 1)
          (kIdx (r + 1)) (hkIdx_le (r + 1))]
    exact (tendsto_nhds_unique htX (htY.congr fun r ↦ (hseq r).symm)).symm
  rw [← ofReal_measureReal (μ := ν₁) (s := F) (measure_ne_top ν₁ F),
    ← ofReal_measureReal (μ := ν₂) (s := F) (measure_ne_top ν₂ F), hclosed_real]

end UniquenessInLaw

/-! ### 3. Non-vacuity witness on `piGluedWienerMeasure (Fin 2)` -/

section Witness

/-- Non-degenerate two-dimensional witness on `piGluedWienerMeasure (Fin 2)` jointly realizing
`SolvesMultidimItoSDE`, $O(1 / M)$ Euler–Maruyama convergence, and pathwise uniqueness. -/
theorem exists_piGluedWienerMeasure_multidimSDE_uniqueness_witness :
    ∃ (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (Fin 2 → ℕ → C(unitInterval, ℝ))))
      (hB : IsFilteredIndepPreBrownian ℱ (piGluedWienerProcess (Fin 2))
        (piGluedWienerMeasure (Fin 2)))
      (X₀ : (Fin 2 → ℕ → C(unitInterval, ℝ)) → Euc(2))
      (b : Euc(2) → Euc(2)) (σ : Euc(2) → Matrix (Fin 2) (Fin 2) ℝ)
      (X : ℝ≥0 → (Fin 2 → ℕ → C(unitInterval, ℝ)) → Euc(2)) (C : ℝ),
      b 0 ≠ 0 ∧ σ 0 ≠ 0 ∧ 0 ≤ C ∧
      IsMultidimLipschitzCoeff b σ 0 ∧
      SolvesMultidimItoSDE hB 1 X₀ b σ X ∧
      (∀ (M : ℕ), 1 ≤ M → ∀ k ≤ M,
        ∫ ω, ‖X ((k : ℝ≥0) * 1 / (M : ℝ≥0)) ω -
          lipschitzMultidimEulerGrid b σ 1 M (X₀ ω)
            (fun j t ↦ piGluedWienerProcess (Fin 2) j t ω) k‖ ^ 2
          ∂(piGluedWienerMeasure (Fin 2)) ≤ C / (M : ℝ)) ∧
      (∀ Y : ℝ≥0 → (Fin 2 → ℕ → C(unitInterval, ℝ)) → Euc(2),
        SolvesMultidimItoSDE hB 1 X₀ b σ Y →
        ∀ᵐ ω ∂(piGluedWienerMeasure (Fin 2)), ∀ t ≤ (1 : ℝ≥0), X t ω = Y t ω) := by
  let Ω := Fin 2 → ℕ → C(unitInterval, ℝ)
  let B := piGluedWienerProcess (Fin 2)
  let P := piGluedWienerMeasure (Fin 2)
  let hmeas_B : ∀ u : ℝ≥0, StronglyMeasurable (fun ω (i : Fin 2) ↦ B i u ω) := fun u ↦
    (Measurable.of_eval fun i ↦
      (measurable_gluedWienerProcess u).comp (measurable_pi_apply i)).stronglyMeasurable
  let ℱ := Filtration.natural (fun u ω (i : Fin 2) ↦ B i u ω) hmeas_B
  have hB : IsFilteredIndepPreBrownian ℱ B P :=
    isFilteredIndepPreBrownian_piGluedWienerProcess (Fin 2)
  have := hB.isProbabilityMeasure
  have hB_cont : ∀ j : Fin 2, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω) :=
    (isIndepBrownian_piGluedWienerProcess (Fin 2)).2
  let x₀ : Euc(2) := WithLp.toLp 2 ![1, -1]
  let v₀ : Euc(2) := WithLp.toLp 2 ![2, 3]
  let X₀ : Ω → Euc(2) := fun _ ↦ x₀
  let b : Euc(2) → Euc(2) := fun _ ↦ v₀
  let σ : Euc(2) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let X : ℝ≥0 → Ω → Euc(2) :=
    fun t ω ↦ x₀ + (t : ℝ) • v₀ + WithLp.toLp 2 (fun i : Fin 2 ↦ B i t ω)
  have hcoeff : IsMultidimLipschitzCoeff b σ 0 :=
    ⟨le_rfl, fun _ _ ↦ by simp [b], fun _ _ ↦ by simp [σ]⟩
  have hX₀_meas : Measurable[ℱ 0] X₀ := measurable_const
  have hX₀_L2 : MemLp (fun ω ↦ ‖X₀ ω‖) 2 P := memLp_const (‖x₀‖)
  have hX_sa : StronglyAdapted ℱ X := fun t ↦ by
    have hB_sm : StronglyMeasurable[ℱ t] (fun ω ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ B i t ω)) :=
      ((WithLp.measurable_toLp 2 (Fin 2 → ℝ)).comp
        (@Measurable.of_eval _ _ _ (ℱ t) _ _ fun i ↦ hB.2.2.1 i t)).stronglyMeasurable
    exact (stronglyMeasurable_const.add stronglyMeasurable_const).add hB_sm
  have hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω) := by
    filter_upwards [ae_all_iff.mpr hB_cont] with ω hω
    exact (continuous_const.add (NNReal.continuous_coe.smul continuous_const)).add
      ((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ hω i))
  have hb_int (i : Fin 2) :
      ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ (b (X s ω)).ofLp i) (Set.Ioc 0 1) nnvolume :=
    .of_forall fun _ ↦ integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top)
  have hσ_loc (i j : Fin 2) : LocallyBrownianIntegrable ℱ P (fun s ω ↦ σ (X s ω) i j) :=
    locallyBrownianIntegrable_of_adapted_continuous (fun _ ↦ measurable_const)
      (fun _ ↦ continuous_const)
  have hX_solves : SolvesMultidimItoSDE hB 1 X₀ b σ X := by
    refine ⟨hX_sa, hX_cont, hb_int, hσ_loc, fun t _ i ↦ ?_⟩
    have hM_coord (j : Fin 2) :
        (hB.coord_isFilteredPreBrownianReal j).localItoIntegral
          (fun _ _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) i j) t =ᵐ[P]
          fun ω ↦ if i = j then B j t ω else 0 := by
      let hWj := hB.coord_isFilteredPreBrownianReal j
      by_cases hij : i = j
      · subst hij
        have h1 : (fun (_ : ℝ≥0) (_ : Ω) ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) i i) = 1 := by
          ext _ _; simp
        have hbi : BrownianIntegrable ℱ P (1 : ℝ≥0 → Ω → ℝ) :=
          (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 1⟩
        rw [h1]
        filter_upwards [(hWj.localItoIntegral_eq_itoIntegral_indist (hB_cont i) hbi).ae_eq_eval t,
          (hWj.itoIntegral_one_indist (hB_cont i)).ae_eq_eval t] with ω hω1 hω2
        simpa only [↓reduceIte] using hω1.trans hω2
      · have h0 : (fun (_ : ℝ≥0) (_ : Ω) ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) i j) = 0 := by
          ext _ _; simp [hij]
        have hbi : BrownianIntegrable ℱ P (0 : ℝ≥0 → Ω → ℝ) :=
          (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 0⟩
        rw [h0]
        filter_upwards [(hWj.localItoIntegral_eq_itoIntegral_indist (hB_cont j) hbi).ae_eq_eval t,
          (hWj.itoIntegral_zero_indist (hB_cont j)).ae_eq_eval t] with ω hω1 hω2
        simpa only [hij, ↓reduceIte, Pi.zero_apply] using hω1.trans hω2
    filter_upwards [ae_all_iff.mpr hM_coord] with ω hM
    simp only [X, X₀, b, σ, multiLocalItoIntegral_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, intervalIntegral.integral_const, sub_zero, Finset.sum_congr rfl fun j _ ↦ hM j,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  obtain ⟨C, hC0, hC_em⟩ :=
    integral_norm_sub_lipschitzMultidimEulerGrid_sq_le_of_solvesMultidimItoSDE hB hB_cont
      hX_solves hcoeff
      hX₀_meas hX₀_L2
  refine ⟨ℱ, hB, X₀, b, σ, X, C, ?_, ?_, hC0, hcoeff, hX_solves, hC_em, fun Y hY ↦
    ae_forall_le_eq_of_solvesMultidimItoSDE hB hB_cont hX_solves hY hcoeff hX₀_meas hX₀_L2⟩
  · intro hb0; have h0 := congrArg (fun z : Euc(2) ↦ z.ofLp 0) hb0; norm_num [b, v₀] at h0
  · intro hσ0
    have h0 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A 0 0) hσ0
    norm_num [σ] at h0

end Witness

end ProbabilityTheory

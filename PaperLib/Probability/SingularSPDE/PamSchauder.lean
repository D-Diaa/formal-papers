module

public import PaperLib.Probability.SingularSPDE.PamDuhamel

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Parabolic Schauder Estimates and Continuity for `torusDuhamelIntegral`

Under standard Lean axioms, full-gain and weighted parabolic Schauder estimates, zero-loss
$L^\infty$ time-Hölder
bounds, Besov continuity on $(0, T]$ and $[0, T]$, and the sharp little-Besov $t \to 0^+$ limit
for paraproduct Duhamel integrals.
-/

@[expose] public section

open Filter MeasureTheory Topology UnitAddTorus
open scoped ContDiff

namespace ProbabilityTheory

/-! ### Section 1: Parabolic Schauder and Time-Hölder Estimates -/

section SchauderEstimates

/-- **Full-gain parabolic Schauder estimate** ($\gamma = 0$, gain $+2$):
$\|I(w)(t)\|_{\mathcal{C}^{\beta + 2}} \le C (t + 1) \sup_{s \in (0, t]}
\|w(s)\|_{\mathcal{C}^\beta}$
with constant independent of $\beta, \chi, \varrho, t$. -/
theorem exists_duhamel_schauder_gain2_const :
    ∃ C : ℝ, 0 < C ∧ ∀ {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}, IsDyadicLPPartition 2 χ ϱ →
      ∀ (β : ℝ) {t : ℝ}, 0 ≤ t → ∀ {w : ℝ → TorusDistribution 2} {M : ℝ}, 0 ≤ M →
        HasTorusDuhamelIntegral w t →
        (∀ s ∈ Set.Ioc 0 t,
          MemTorusBesovHolder χ ϱ β (w s) ∧ torusBesovNorm χ ϱ β (w s) ≤ M) →
          MemTorusBesovHolder χ ϱ (β + 2) (torusDuhamelIntegral w t) ∧
          torusBesovNorm χ ϱ (β + 2) (torusDuhamelIntegral w t) ≤ C * (t + 1) * M := by
  obtain ⟨C_h, hC_h, hHeat⟩ := exists_heat_block_decay_const
  let C : ℝ := C_h * (4 + 2 / Real.pi ^ 2)
  refine ⟨C, by positivity, fun {χ ϱ} hLP β {t} ht {w M} hM hhas hbd ↦ ?_⟩
  have hpt : ∀ j : ℤ, -1 ≤ j → ∀ x : UnitAddTorus (Fin 2),
      ‖torusLPBlock χ ϱ j (torusDuhamelIntegral w t) x‖ ≤
        (C * (t + 1) * M) * (2 : ℝ) ^ (-(j : ℝ) * (β + 2)) := by
    intro j hj x
    rw [torusLPBlock_torusDuhamelIntegral_eq_integral hhas j x]
    have hint_blk := integrableOn_torusLPBlock_heat (χ := χ) (ϱ := ϱ) hhas j x
    rcases eq_or_lt_of_le hj with rfl | hjgt
    · have hdom : ∀ s ∈ Set.Ioc 0 t,
          ‖torusLPBlock χ ϱ (-1) (torusHeatSemigroup (t - s) (w s)) x‖ ≤
            C_h * M * (2 : ℝ) ^ β := fun s hs ↦ by
        have h1 := (hHeat hLP (sub_nonneg.mpr hs.2) (w s) x).1
        have hsup := (torusLPBlockSupNorm_le_iff χ ϱ (-1) (w s)).mpr
          ((hbd s hs).1.norm_torusLPBlock_le le_rfl)
        have h2 : (2 : ℝ) ^ (-((-1 : ℤ) : ℝ) * β) = (2 : ℝ) ^ β := by simp
        calc ‖torusLPBlock χ ϱ (-1) (torusHeatSemigroup (t - s) (w s)) x‖
            ≤ C_h * torusLPBlockSupNorm χ ϱ (-1) (w s) := h1
          _ ≤ C_h * (torusBesovNorm χ ϱ β (w s) * (2 : ℝ) ^ β) :=
              mul_le_mul_of_nonneg_left (by rwa [h2] at hsup) hC_h.le
          _ ≤ C_h * (M * (2 : ℝ) ^ β) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (hbd s hs).2 (by positivity)) hC_h.le
          _ = C_h * M * (2 : ℝ) ^ β := by ring
      have h2eq : (2 : ℝ) ^ β = (1 / 4) * (2 : ℝ) ^ (-((-1 : ℤ) : ℝ) * (β + 2)) := by
        simp only [Int.cast_neg, Int.cast_one, neg_neg, one_mul]
        rw [Real.rpow_add two_pos]; norm_num; ring
      calc ‖∫ s in Set.Ioc 0 t, torusLPBlock χ ϱ (-1) (torusHeatSemigroup (t - s) (w s)) x‖
          ≤ ∫ s in Set.Ioc 0 t, ‖torusLPBlock χ ϱ (-1) (torusHeatSemigroup (t - s) (w s)) x‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _s in Set.Ioc 0 t, C_h * M * (2 : ℝ) ^ β :=
            setIntegral_mono_on hint_blk.norm
              (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc hdom
        _ = t * (C_h * M * (2 : ℝ) ^ β) := by simp [max_eq_left ht]
        _ = (C_h * (1 / 4) * t * M) * (2 : ℝ) ^ (-((-1 : ℤ) : ℝ) * (β + 2)) := by
            rw [h2eq]; ring
        _ ≤ (C * (t + 1) * M) * (2 : ℝ) ^ (-((-1 : ℤ) : ℝ) * (β + 2)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hle : C_h * (1 / 4) * t ≤ C * (t + 1) := by
              dsimp only [C]
              have : 0 ≤ C_h * (4 + 2 / Real.pi ^ 2) := by positivity
              have : 0 ≤ C_h * (2 / Real.pi ^ 2) * t := by positivity
              nlinarith
            exact mul_le_mul_of_nonneg_right hle hM
    · have hj0 : 0 ≤ j := by omega
      let a : ℝ := (Real.pi ^ 2 / 2) * (2 : ℝ) ^ (2 * j)
      have ha : 0 < a := by positivity
      have hexp_int : IntegrableOn (fun s : ℝ ↦ Real.exp (-(a * (t - s)))) (Set.Ioc 0 t) volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp
          ((Real.continuous_exp.comp
            (continuous_const.mul (continuous_const.sub continuous_id)).neg).intervalIntegrable 0 t)
      have hdom : ∀ s ∈ Set.Ioc 0 t,
          ‖torusLPBlock χ ϱ j (torusHeatSemigroup (t - s) (w s)) x‖ ≤
            (C_h * M * (2 : ℝ) ^ (-(j : ℝ) * β)) * Real.exp (-(a * (t - s))) := fun s hs ↦ by
        have h1 := (hHeat hLP (sub_nonneg.mpr hs.2) (w s) x).2 hj0
        have hsup := (torusLPBlockSupNorm_le_iff χ ϱ j (w s)).mpr
          ((hbd s hs).1.norm_torusLPBlock_le hj)
        have harg : -(Real.pi ^ 2 / 2) * (2 : ℝ) ^ (2 * j) * (t - s) = -(a * (t - s)) := by
          dsimp only [a]; ring
        rw [harg] at h1
        calc ‖torusLPBlock χ ϱ j (torusHeatSemigroup (t - s) (w s)) x‖
            ≤ C_h * Real.exp (-(a * (t - s))) * torusLPBlockSupNorm χ ϱ j (w s) := h1
          _ ≤ C_h * Real.exp (-(a * (t - s))) * (M * (2 : ℝ) ^ (-(j : ℝ) * β)) :=
              mul_le_mul_of_nonneg_left
                (hsup.trans (mul_le_mul_of_nonneg_right (hbd s hs).2 (by positivity)))
                (by positivity)
          _ = (C_h * M * (2 : ℝ) ^ (-(j : ℝ) * β)) * Real.exp (-(a * (t - s))) := by ring
      have h2eq : (2 : ℝ) ^ (-(j : ℝ) * β) * ((2 : ℝ) ^ (2 * j))⁻¹ =
          (2 : ℝ) ^ (-(j : ℝ) * (β + 2)) := by
        rw [← zpow_neg, ← Real.rpow_intCast, ← Real.rpow_add two_pos]
        congr 1; push_cast; ring
      calc ‖∫ s in Set.Ioc 0 t, torusLPBlock χ ϱ j (torusHeatSemigroup (t - s) (w s)) x‖
          ≤ ∫ s in Set.Ioc 0 t, ‖torusLPBlock χ ϱ j (torusHeatSemigroup (t - s) (w s)) x‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ s in Set.Ioc 0 t, (C_h * M * (2 : ℝ) ^ (-(j : ℝ) * β)) *
              Real.exp (-(a * (t - s))) :=
            setIntegral_mono_on hint_blk.norm (hexp_int.const_mul _) measurableSet_Ioc hdom
        _ = (C_h * M * (2 : ℝ) ^ (-(j : ℝ) * β)) *
              ∫ s in Set.Ioc 0 t, Real.exp (-(a * (t - s))) := integral_const_mul _ _
        _ ≤ (C_h * M * (2 : ℝ) ^ (-(j : ℝ) * β)) * (1 / a) :=
            mul_le_mul_of_nonneg_left
              ((integral_exp_neg_sub_le ha ht).trans (min_le_right _ _)) (by positivity)
        _ = (C_h * (2 / Real.pi ^ 2) * M) *
              ((2 : ℝ) ^ (-(j : ℝ) * β) * ((2 : ℝ) ^ (2 * j))⁻¹) := by
            dsimp only [a]; field_simp [Real.pi_ne_zero]
        _ = (C_h * (2 / Real.pi ^ 2) * M) * (2 : ℝ) ^ (-(j : ℝ) * (β + 2)) := by rw [h2eq]
        _ ≤ (C * (t + 1) * M) * (2 : ℝ) ^ (-(j : ℝ) * (β + 2)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hle : C_h * (2 / Real.pi ^ 2) ≤ C * (t + 1) := by
              dsimp only [C]
              have h1 : C_h * (2 / Real.pi ^ 2) ≤ C_h * (4 + 2 / Real.pi ^ 2) := by
                have : 0 ≤ C_h * 4 := by positivity
                linarith
              exact h1.trans (le_mul_of_one_le_right (by positivity) (by linarith))
            exact mul_le_mul_of_nonneg_right hle hM
  exact ⟨⟨C * (t + 1) * M, by positivity, hpt⟩, torusBesovNorm_le_of_bound hpt⟩

/-- **Weighted parabolic Schauder estimate**: for $0 \le \gamma < 1$, $0 \le \delta < 2$, $0 < T$,
if $\|w(s)\|_{\mathcal{C}^\beta} \le M s^{-\gamma}$ on $(0, t]$ ($0 < t \le T$), then
$\|I(w)(t)\|_{\mathcal{C}^{\beta + \delta}} \le C(\gamma, \delta, T) t^{1 - \gamma - \delta/2} M$.
-/
theorem exists_duhamel_schauder_weighted_const {γ δ T : ℝ}
    (hγ1 : γ < 1) (hδ0 : 0 ≤ δ) (hδ2 : δ < 2) (hT : 0 < T) :
    ∃ C : ℝ, 0 < C ∧ ∀ {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}, IsDyadicLPPartition 2 χ ϱ →
      ∀ (β : ℝ) {t : ℝ}, 0 < t → t ≤ T → ∀ {w : ℝ → TorusDistribution 2} {M : ℝ}, 0 ≤ M →
        HasTorusDuhamelIntegral w t →
        (∀ s ∈ Set.Ioc 0 t,
          MemTorusBesovHolder χ ϱ β (w s) ∧ torusBesovNorm χ ϱ β (w s) ≤ M * s ^ (-γ)) →
          MemTorusBesovHolder χ ϱ (β + δ) (torusDuhamelIntegral w t) ∧
          torusBesovNorm χ ϱ (β + δ) (torusDuhamelIntegral w t) ≤
            C * t ^ (1 - γ - δ / 2) * M := by
  obtain ⟨C_h, hC_h, hHeat⟩ := exists_heat_block_decay_const
  obtain ⟨Mδ, hMδ, hExp⟩ := exists_rpow_mul_exp_neg_const_pub (p := δ / 2)
    (c := Real.pi ^ 2 / 2) (by positivity) (by positivity)
  let CB : ℝ := (2 : ℝ) ^ (max (δ / 2) 0) / (1 - γ) + (2 : ℝ) ^ (max γ 0) / (1 - δ / 2)
  have hCB : 0 < CB := by
    have : 0 < 1 - γ := by linarith
    have : 0 < 1 - δ / 2 := by linarith
    positivity
  let C1 : ℝ := C_h * (2 : ℝ) ^ δ * T ^ (δ / 2) / (1 - γ)
  let C2 : ℝ := C_h * Mδ * CB
  let C : ℝ := max C1 C2
  have hC1 : 0 < C1 := by
    have : 0 < 1 - γ := by linarith
    positivity
  refine ⟨C, lt_of_lt_of_le hC1 (le_max_left _ _),
    fun {χ ϱ} hLP β {t} ht htT {w M} hM hhas hbd ↦ ?_⟩
  have hpt : ∀ j : ℤ, -1 ≤ j → ∀ x : UnitAddTorus (Fin 2),
      ‖torusLPBlock χ ϱ j (torusDuhamelIntegral w t) x‖ ≤
        (C * t ^ (1 - γ - δ / 2) * M) * (2 : ℝ) ^ (-(j : ℝ) * (β + δ)) := by
    intro j hj x
    rw [torusLPBlock_torusDuhamelIntegral_eq_integral hhas j x]
    have hint_blk := integrableOn_torusLPBlock_heat (χ := χ) (ϱ := ϱ) hhas j x
    rcases eq_or_lt_of_le hj with rfl | hjgt
    · have hrpow := integrableOn_rpow_Ioc hγ1 ht.le
      have hdom : ∀ s ∈ Set.Ioc 0 t,
          ‖torusLPBlock χ ϱ (-1) (torusHeatSemigroup (t - s) (w s)) x‖ ≤
            (C_h * M * (2 : ℝ) ^ β) * s ^ (-γ) := fun s hs ↦ by
        have h1 := (hHeat hLP (sub_nonneg.mpr hs.2) (w s) x).1
        have hsup := (torusLPBlockSupNorm_le_iff χ ϱ (-1) (w s)).mpr
          ((hbd s hs).1.norm_torusLPBlock_le le_rfl)
        have h2 : (2 : ℝ) ^ (-((-1 : ℤ) : ℝ) * β) = (2 : ℝ) ^ β := by simp
        have hsup' : torusLPBlockSupNorm χ ϱ (-1) (w s) ≤
            torusBesovNorm χ ϱ β (w s) * (2 : ℝ) ^ β := by rwa [h2] at hsup
        calc ‖torusLPBlock χ ϱ (-1) (torusHeatSemigroup (t - s) (w s)) x‖
            ≤ C_h * torusLPBlockSupNorm χ ϱ (-1) (w s) := h1
          _ ≤ C_h * ((M * s ^ (-γ)) * (2 : ℝ) ^ β) :=
              mul_le_mul_of_nonneg_left
                (hsup'.trans (mul_le_mul_of_nonneg_right (hbd s hs).2 (by positivity))) hC_h.le
          _ = (C_h * M * (2 : ℝ) ^ β) * s ^ (-γ) := by ring
      have h2eq : (2 : ℝ) ^ β = (2 : ℝ) ^ (-δ) * (2 : ℝ) ^ (-((-1 : ℤ) : ℝ) * (β + δ)) := by
        simp only [Int.cast_neg, Int.cast_one, neg_neg, one_mul]
        rw [← Real.rpow_add two_pos]; congr 1; ring
      have h2neg : (2 : ℝ) ^ (-δ) ≤ (2 : ℝ) ^ δ :=
        Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      have ht_split : t ^ (1 - γ) = t ^ (δ / 2) * t ^ (1 - γ - δ / 2) := by
        rw [← Real.rpow_add ht]; congr 1; ring
      have ht_le : t ^ (δ / 2) ≤ T ^ (δ / 2) := Real.rpow_le_rpow ht.le htT (by positivity)
      calc ‖∫ s in Set.Ioc 0 t, torusLPBlock χ ϱ (-1) (torusHeatSemigroup (t - s) (w s)) x‖
          ≤ ∫ s in Set.Ioc 0 t, ‖torusLPBlock χ ϱ (-1) (torusHeatSemigroup (t - s) (w s)) x‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ s in Set.Ioc 0 t, (C_h * M * (2 : ℝ) ^ β) * s ^ (-γ) :=
            setIntegral_mono_on hint_blk.norm (hrpow.1.const_mul _) measurableSet_Ioc hdom
        _ = (C_h * M * (2 : ℝ) ^ β) * (t ^ (1 - γ) / (1 - γ)) := by
            rw [integral_const_mul, hrpow.2]
        _ = (C_h * (2 : ℝ) ^ (-δ) * t ^ (δ / 2) / (1 - γ) * t ^ (1 - γ - δ / 2) * M) *
              (2 : ℝ) ^ (-((-1 : ℤ) : ℝ) * (β + δ)) := by
            rw [h2eq, ht_split]; ring
        _ ≤ (C * t ^ (1 - γ - δ / 2) * M) * (2 : ℝ) ^ (-((-1 : ℤ) : ℝ) * (β + δ)) := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) hM)
              (by positivity)
            have hle1 : C_h * (2 : ℝ) ^ (-δ) * t ^ (δ / 2) / (1 - γ) ≤ C1 := by
              dsimp only [C1]
              refine div_le_div_of_nonneg_right ?_ (by linarith)
              exact mul_le_mul (mul_le_mul_of_nonneg_left h2neg hC_h.le) ht_le
                (by positivity) (by positivity)
            exact hle1.trans (le_max_left _ _)
    · have hj0 : 0 ≤ j := by omega
      have hbeta := integral_sub_rpow_mul_rpow_le (p := δ / 2) (q := γ) (t := t)
        (by linarith) hγ1 ht
      have hdom : ∀ s ∈ Set.Ioo 0 t,
          ‖torusLPBlock χ ϱ j (torusHeatSemigroup (t - s) (w s)) x‖ ≤
            (C_h * Mδ * M * (2 : ℝ) ^ (-(j : ℝ) * (β + δ))) *
              ((t - s) ^ (-(δ / 2)) * s ^ (-γ)) := fun s hs ↦ by
        have hts : 0 < t - s := sub_pos.mpr hs.2
        have h1 := (hHeat hLP hts.le (w s) x).2 hj0
        have hsup := (torusLPBlockSupNorm_le_iff χ ϱ j (w s)).mpr
          ((hbd s ⟨hs.1, hs.2.le⟩).1.norm_torusLPBlock_le hj)
        have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * j) := zpow_pos two_pos _
        have hexp_bd : Real.exp (-(Real.pi ^ 2 / 2) * (2 : ℝ) ^ (2 * j) * (t - s)) ≤
            Mδ * (2 : ℝ) ^ (-(j : ℝ) * δ) * (t - s) ^ (-(δ / 2)) := by
          have hE := hExp ((2 : ℝ) ^ (2 * j) * (t - s)) (mul_nonneg h2j_pos.le hts.le)
          rw [Real.mul_rpow h2j_pos.le hts.le] at hE
          have h2j_rpow : ((2 : ℝ) ^ (2 * j)) ^ (δ / 2) = (2 : ℝ) ^ ((j : ℝ) * δ) := by
            rw [← Real.rpow_intCast, ← Real.rpow_mul two_pos.le]; congr 1; push_cast; ring
          rw [h2j_rpow, show -(Real.pi ^ 2 / 2 * ((2 : ℝ) ^ (2 * j) * (t - s))) =
            -(Real.pi ^ 2 / 2) * (2 : ℝ) ^ (2 * j) * (t - s) by ring] at hE
          have hpos_f : (0 : ℝ) < (2 : ℝ) ^ ((j : ℝ) * δ) * (t - s) ^ (δ / 2) := by positivity
          calc Real.exp (-(Real.pi ^ 2 / 2) * (2 : ℝ) ^ (2 * j) * (t - s))
              = ((2 : ℝ) ^ (-(j : ℝ) * δ) * (t - s) ^ (-(δ / 2))) *
                  (((2 : ℝ) ^ ((j : ℝ) * δ) * (t - s) ^ (δ / 2)) *
                    Real.exp (-(Real.pi ^ 2 / 2) * (2 : ℝ) ^ (2 * j) * (t - s))) := by
                rw [Real.rpow_neg hts.le, ← mul_assoc]
                have hcancel : (2 : ℝ) ^ (-(j : ℝ) * δ) * ((t - s) ^ (δ / 2))⁻¹ *
                    ((2 : ℝ) ^ ((j : ℝ) * δ) * (t - s) ^ (δ / 2)) = 1 := by
                  have h2c : (2 : ℝ) ^ (-(j : ℝ) * δ) * (2 : ℝ) ^ ((j : ℝ) * δ) = 1 := by
                    rw [← Real.rpow_add two_pos]; simp
                  have htc : ((t - s) ^ (δ / 2))⁻¹ * (t - s) ^ (δ / 2) = 1 :=
                    inv_mul_cancel₀ (Real.rpow_pos_of_pos hts _).ne'
                  calc (2 : ℝ) ^ (-(j : ℝ) * δ) * ((t - s) ^ (δ / 2))⁻¹ *
                        ((2 : ℝ) ^ ((j : ℝ) * δ) * (t - s) ^ (δ / 2))
                      = ((2 : ℝ) ^ (-(j : ℝ) * δ) * (2 : ℝ) ^ ((j : ℝ) * δ)) *
                          (((t - s) ^ (δ / 2))⁻¹ * (t - s) ^ (δ / 2)) := by ring
                    _ = 1 := by rw [h2c, htc, mul_one]
                rw [hcancel, one_mul]
            _ ≤ ((2 : ℝ) ^ (-(j : ℝ) * δ) * (t - s) ^ (-(δ / 2))) * Mδ :=
                mul_le_mul_of_nonneg_left hE (by positivity)
            _ = Mδ * (2 : ℝ) ^ (-(j : ℝ) * δ) * (t - s) ^ (-(δ / 2)) := by ring
        have h2sum : (2 : ℝ) ^ (-(j : ℝ) * δ) * (2 : ℝ) ^ (-(j : ℝ) * β) =
            (2 : ℝ) ^ (-(j : ℝ) * (β + δ)) := by
          rw [← Real.rpow_add two_pos]; congr 1; ring
        calc ‖torusLPBlock χ ϱ j (torusHeatSemigroup (t - s) (w s)) x‖
            ≤ C_h * (Mδ * (2 : ℝ) ^ (-(j : ℝ) * δ) * (t - s) ^ (-(δ / 2))) *
                (M * s ^ (-γ) * (2 : ℝ) ^ (-(j : ℝ) * β)) :=
              h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hexp_bd hC_h.le)
                (hsup.trans (mul_le_mul_of_nonneg_right (hbd s ⟨hs.1, hs.2.le⟩).2 (by positivity)))
                (torusLPBlockSupNorm_nonneg _ _ _ _) (by positivity))
          _ = (C_h * Mδ * M * ((2 : ℝ) ^ (-(j : ℝ) * δ) * (2 : ℝ) ^ (-(j : ℝ) * β))) *
                ((t - s) ^ (-(δ / 2)) * s ^ (-γ)) := by ring
          _ = (C_h * Mδ * M * (2 : ℝ) ^ (-(j : ℝ) * (β + δ))) *
                ((t - s) ^ (-(δ / 2)) * s ^ (-γ)) := by rw [h2sum]
      have hbeta2 : ∫ s in Set.Ioc 0 t, (t - s) ^ (-(δ / 2)) * s ^ (-γ) ≤
          CB * t ^ (1 - γ - δ / 2) := by
        simpa only [show 1 - δ / 2 - γ = 1 - γ - δ / 2 by ring] using hbeta.2
      calc ‖∫ s in Set.Ioc 0 t, torusLPBlock χ ϱ j (torusHeatSemigroup (t - s) (w s)) x‖
          ≤ ∫ s in Set.Ioc 0 t, ‖torusLPBlock χ ϱ j (torusHeatSemigroup (t - s) (w s)) x‖ :=
            norm_integral_le_integral_norm _
        _ = ∫ s in Set.Ioo 0 t, ‖torusLPBlock χ ϱ j (torusHeatSemigroup (t - s) (w s)) x‖ :=
            integral_Ioc_eq_integral_Ioo
        _ ≤ ∫ s in Set.Ioo 0 t, (C_h * Mδ * M * (2 : ℝ) ^ (-(j : ℝ) * (β + δ))) *
              ((t - s) ^ (-(δ / 2)) * s ^ (-γ)) :=
            setIntegral_mono_on (IntegrableOn.mono_set hint_blk.norm Set.Ioo_subset_Ioc_self)
              (IntegrableOn.mono_set (hbeta.1.const_mul _) Set.Ioo_subset_Ioc_self)
              measurableSet_Ioo hdom
        _ = (C_h * Mδ * M * (2 : ℝ) ^ (-(j : ℝ) * (β + δ))) *
              ∫ s in Set.Ioc 0 t, (t - s) ^ (-(δ / 2)) * s ^ (-γ) := by
            rw [← integral_Ioc_eq_integral_Ioo, integral_const_mul]
        _ ≤ (C_h * Mδ * M * (2 : ℝ) ^ (-(j : ℝ) * (β + δ))) * (CB * t ^ (1 - γ - δ / 2)) :=
            mul_le_mul_of_nonneg_left hbeta2 (by positivity)
        _ = (C2 * t ^ (1 - γ - δ / 2) * M) * (2 : ℝ) ^ (-(j : ℝ) * (β + δ)) := by
            dsimp only [C2]; ring
        _ ≤ (C * t ^ (1 - γ - δ / 2) * M) * (2 : ℝ) ^ (-(j : ℝ) * (β + δ)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (le_max_right C1 C2) (by positivity)) hM)
              (by positivity)
  exact ⟨⟨C * t ^ (1 - γ - δ / 2) * M, by positivity, hpt⟩, torusBesovNorm_le_of_bound hpt⟩

/-- **Zero-loss $L^\infty$ time-Hölder bound for `torusDuhamelIntegral`**:
for $0 < \alpha < 1$, $0 < T$, if $\|w(s)\|_{\mathcal{C}^{\alpha - 2}} \le M$ on $(0, t]$
($0 \le t \le T$), then $\|I(w)(t)\|_\infty \le C(\alpha, T) t^{\alpha / 2} M$. -/
theorem exists_duhamel_time_holder_rep_const {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T) :
    ∃ C : ℝ, 0 < C ∧ ∀ {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}, IsDyadicLPPartition 2 χ ϱ →
      ∀ {t : ℝ}, 0 ≤ t → t ≤ T → ∀ {w : ℝ → TorusDistribution 2} {M : ℝ}, 0 ≤ M →
        HasTorusDuhamelIntegral w t →
        (∀ s ∈ Set.Ioc 0 t,
          MemTorusBesovHolder χ ϱ (α - 2) (w s) ∧ torusBesovNorm χ ϱ (α - 2) (w s) ≤ M) →
        ∀ x : UnitAddTorus (Fin 2),
          ‖torusContinuousRep χ ϱ (torusDuhamelIntegral w t) x‖ ≤ C * t ^ (α / 2) * M := by
  obtain ⟨C_h, hC_h, hHeat⟩ := exists_heat_block_decay_const
  obtain ⟨C_g2, _, hG2⟩ := exists_duhamel_schauder_gain2_const
  have hr_hi : (2 : ℝ) ^ (-α) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hα0)
  have hr_lo : (2 : ℝ) ^ (-(2 - α)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr (by linarith))
  let C0 : ℝ := C_h * (2 : ℝ) ^ (2 - α) * T ^ (1 - α / 2)
  let C1 : ℝ := C0 + C_h * (2 / Real.pi ^ 2) * (1 - (2 : ℝ) ^ (-α))⁻¹
  let C2 : ℝ := C0 + C_h * (1 - (2 : ℝ) ^ (-(2 - α)))⁻¹ +
    C_h * (2 / Real.pi ^ 2) * (1 - (2 : ℝ) ^ (-α))⁻¹
  have h1hi : 0 < 1 - (2 : ℝ) ^ (-α) := sub_pos.mpr hr_hi
  have h1lo : 0 < 1 - (2 : ℝ) ^ (-(2 - α)) := sub_pos.mpr hr_lo
  refine ⟨max C1 C2, lt_of_lt_of_le (by positivity : (0 : ℝ) < C1) (le_max_left _ _),
    fun {χ ϱ} hLP {t} ht htT {w M} hM hhas hbd x ↦ ?_⟩
  rcases eq_or_lt_of_le ht with rfl | htpos
  · simp only [torusDuhamelIntegral_zero_time, torusContinuousRep_zero, Pi.zero_apply, norm_zero]
    positivity
  have hmem_α : MemTorusBesovHolder χ ϱ α (torusDuhamelIntegral w t) := by
    have h := (hG2 hLP (α - 2) ht hM hhas hbd).1
    simpa only [show α - 2 + 2 = α by ring] using h
  have hsumm : Summable fun n : ℕ ↦ ‖torusLPBlock χ ϱ ((n : ℤ) - 1) (torusDuhamelIntegral w t) x‖ :=
    (summable_torusLPBlock_of_pos hα0 hmem_α x).norm
  have hrep_le : ‖torusContinuousRep χ ϱ (torusDuhamelIntegral w t) x‖ ≤
      ∑' n : ℕ, ‖torusLPBlock χ ϱ ((n : ℤ) - 1) (torusDuhamelIntegral w t) x‖ :=
    norm_tsum_le_tsum_norm hsumm
  have hint_blk : ∀ j : ℤ, IntegrableOn (fun s : ℝ ↦
      torusLPBlock χ ϱ j (torusHeatSemigroup (t - s) (w s)) x) (Set.Ioc 0 t) volume := fun j ↦
    integrableOn_torusLPBlock_heat (χ := χ) (ϱ := ϱ) hhas j x
  -- Block `-1` bound
  have hb_neg1 : ‖torusLPBlock χ ϱ (-1) (torusDuhamelIntegral w t) x‖ ≤
      C0 * t ^ (α / 2) * M := by
    rw [torusLPBlock_torusDuhamelIntegral_eq_integral hhas (-1) x]
    have hdom : ∀ s ∈ Set.Ioc 0 t,
        ‖torusLPBlock χ ϱ (-1) (torusHeatSemigroup (t - s) (w s)) x‖ ≤
          C_h * M * (2 : ℝ) ^ (2 - α) := fun s hs ↦ by
      have h1 := (hHeat hLP (sub_nonneg.mpr hs.2) (w s) x).1
      have hsup := (torusLPBlockSupNorm_le_iff χ ϱ (-1) (w s)).mpr
        ((hbd s hs).1.norm_torusLPBlock_le le_rfl)
      have h2le : (2 : ℝ) ^ (-((-1 : ℤ) : ℝ) * (α - 2)) ≤ (2 : ℝ) ^ (2 - α) := by
        simp only [Int.cast_neg, Int.cast_one, neg_neg, one_mul]
        exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      calc ‖torusLPBlock χ ϱ (-1) (torusHeatSemigroup (t - s) (w s)) x‖
          ≤ C_h * (torusBesovNorm χ ϱ (α - 2) (w s) * (2 : ℝ) ^ (-((-1 : ℤ) : ℝ) * (α - 2))) :=
            h1.trans (mul_le_mul_of_nonneg_left hsup hC_h.le)
        _ ≤ C_h * (M * (2 : ℝ) ^ (2 - α)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (hbd s hs).2 h2le (by positivity) hM) hC_h.le
        _ = C_h * M * (2 : ℝ) ^ (2 - α) := by ring
    have ht_split : t = t ^ (1 - α / 2) * t ^ (α / 2) := by
      rw [← Real.rpow_add htpos, show 1 - α / 2 + α / 2 = 1 by ring, Real.rpow_one]
    have htT_le : t ^ (1 - α / 2) ≤ T ^ (1 - α / 2) :=
      Real.rpow_le_rpow htpos.le htT (by linarith)
    calc ‖∫ s in Set.Ioc 0 t, torusLPBlock χ ϱ (-1) (torusHeatSemigroup (t - s) (w s)) x‖
        ≤ ∫ s in Set.Ioc 0 t, ‖torusLPBlock χ ϱ (-1) (torusHeatSemigroup (t - s) (w s)) x‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _s in Set.Ioc 0 t, C_h * M * (2 : ℝ) ^ (2 - α) :=
          setIntegral_mono_on (hint_blk (-1)).norm
            (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc hdom
      _ = t * (C_h * M * (2 : ℝ) ^ (2 - α)) := by simp [max_eq_left htpos.le]
      _ = (C_h * (2 : ℝ) ^ (2 - α) * t ^ (1 - α / 2)) * t ^ (α / 2) * M := by
          conv_lhs => rw [ht_split]
          ring
      _ ≤ C0 * t ^ (α / 2) * M := by
          dsimp only [C0]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left htT_le (by positivity)) (by positivity)) hM
  -- Block `j ≥ 0` bound: min(t, 2/(π² 4^j)) * 2^{j(2-α)}
  let g : ℕ → ℝ := fun j ↦ ‖torusLPBlock χ ϱ (j : ℤ) (torusDuhamelIntegral w t) x‖
  have hb_nonneg : ∀ j : ℕ,
      g j ≤ C_h * M * min (t * (2 : ℝ) ^ ((j : ℝ) * (2 - α)))
        ((2 / Real.pi ^ 2) * (2 : ℝ) ^ (-(j : ℝ) * α)) := fun j ↦ by
    dsimp only [g]
    rw [torusLPBlock_torusDuhamelIntegral_eq_integral hhas (j : ℤ) x]
    let a : ℝ := (Real.pi ^ 2 / 2) * (2 : ℝ) ^ (2 * (j : ℤ))
    have ha : 0 < a := by positivity
    have hexp_int : IntegrableOn (fun s : ℝ ↦ Real.exp (-(a * (t - s)))) (Set.Ioc 0 t) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le htpos.le).mp
        ((Real.continuous_exp.comp
          (continuous_const.mul (continuous_const.sub continuous_id)).neg).intervalIntegrable 0 t)
    have hdom : ∀ s ∈ Set.Ioc 0 t,
        ‖torusLPBlock χ ϱ (j : ℤ) (torusHeatSemigroup (t - s) (w s)) x‖ ≤
          (C_h * M * (2 : ℝ) ^ ((j : ℝ) * (2 - α))) * Real.exp (-(a * (t - s))) := fun s hs ↦ by
      have h1 := (hHeat hLP (sub_nonneg.mpr hs.2) (w s) x).2 (Nat.cast_nonneg j)
      have hsup := (torusLPBlockSupNorm_le_iff χ ϱ (j : ℤ) (w s)).mpr
        ((hbd s hs).1.norm_torusLPBlock_le (by omega))
      have harg : -(Real.pi ^ 2 / 2) * (2 : ℝ) ^ (2 * (j : ℤ)) * (t - s) = -(a * (t - s)) := by
        dsimp only [a]; ring
      rw [harg] at h1
      have hexp_eq : -((j : ℤ) : ℝ) * (α - 2) = (j : ℝ) * (2 - α) := by push_cast; ring
      rw [hexp_eq] at hsup
      calc ‖torusLPBlock χ ϱ (j : ℤ) (torusHeatSemigroup (t - s) (w s)) x‖
          ≤ C_h * Real.exp (-(a * (t - s))) * (M * (2 : ℝ) ^ ((j : ℝ) * (2 - α))) :=
            h1.trans (mul_le_mul_of_nonneg_left
              (hsup.trans (mul_le_mul_of_nonneg_right (hbd s hs).2 (by positivity)))
              (by positivity))
        _ = (C_h * M * (2 : ℝ) ^ ((j : ℝ) * (2 - α))) * Real.exp (-(a * (t - s))) := by ring
    have hbase : ‖∫ s in Set.Ioc 0 t,
          torusLPBlock χ ϱ (j : ℤ) (torusHeatSemigroup (t - s) (w s)) x‖ ≤
        (C_h * M * (2 : ℝ) ^ ((j : ℝ) * (2 - α))) * min t (1 / a) := by
      calc ‖∫ s in Set.Ioc 0 t, torusLPBlock χ ϱ (j : ℤ) (torusHeatSemigroup (t - s) (w s)) x‖
          ≤ ∫ s in Set.Ioc 0 t, ‖torusLPBlock χ ϱ (j : ℤ) (torusHeatSemigroup (t - s) (w s)) x‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ s in Set.Ioc 0 t, (C_h * M * (2 : ℝ) ^ ((j : ℝ) * (2 - α))) *
              Real.exp (-(a * (t - s))) :=
            setIntegral_mono_on (hint_blk (j : ℤ)).norm (hexp_int.const_mul _)
              measurableSet_Ioc hdom
        _ = (C_h * M * (2 : ℝ) ^ ((j : ℝ) * (2 - α))) *
              ∫ s in Set.Ioc 0 t, Real.exp (-(a * (t - s))) := integral_const_mul _ _
        _ ≤ (C_h * M * (2 : ℝ) ^ ((j : ℝ) * (2 - α))) * min t (1 / a) :=
            mul_le_mul_of_nonneg_left (integral_exp_neg_sub_le ha htpos.le) (by positivity)
    refine hbase.trans_eq ?_
    rw [mul_assoc, mul_min_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ ((j : ℝ) *
      (2 - α)))]
    congr 1
    congr 1
    · exact mul_comm _ _
    · have h2eq : (2 : ℝ) ^ ((j : ℝ) * (2 - α)) * ((2 : ℝ) ^ (2 * (j : ℤ)))⁻¹ =
          (2 : ℝ) ^ (-(j : ℝ) * α) := by
        rw [← zpow_neg, ← Real.rpow_intCast, ← Real.rpow_add two_pos]
        congr 1; push_cast; ring
      dsimp only [a]
      calc (2 : ℝ) ^ ((j : ℝ) * (2 - α)) * (1 / (Real.pi ^ 2 / 2 * (2 : ℝ) ^ (2 * (j : ℤ))))
          = (2 / Real.pi ^ 2) * ((2 : ℝ) ^ ((j : ℝ) * (2 - α)) * ((2 : ℝ) ^ (2 * (j : ℤ)))⁻¹) := by
            field_simp [Real.pi_ne_zero]
        _ = (2 / Real.pi ^ 2) * (2 : ℝ) ^ (-(j : ℝ) * α) := by rw [h2eq]
  -- Split `∑' n ≥ 0` into `n = 0` (`j = -1`) and `n = j + 1` (`j ≥ 0`)
  have hsplit0 : ∑' n : ℕ, ‖torusLPBlock χ ϱ ((n : ℤ) - 1) (torusDuhamelIntegral w t) x‖ =
      ‖torusLPBlock χ ϱ (-1) (torusDuhamelIntegral w t) x‖ + ∑' j : ℕ, g j := by
    rw [hsumm.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_sub, Nat.cast_add, Nat.cast_one, add_sub_cancel_right, g]
  have hsumm_j : Summable g := by
    have h1 := (summable_nat_add_iff 1).mpr hsumm
    simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using h1
  have hgeo_hi : Summable fun j : ℕ ↦ ((2 : ℝ) ^ (-α)) ^ j :=
    summable_geometric_of_lt_one (by positivity) hr_hi
  rcases le_or_gt 1 t with ht1 | ht1
  · have h1_le_t : (1 : ℝ) ≤ t ^ (α / 2) := Real.one_le_rpow ht1 (by positivity)
    have hsum_j : ∑' j : ℕ, g j ≤
        C_h * (2 / Real.pi ^ 2) * (1 - (2 : ℝ) ^ (-α))⁻¹ * t ^ (α / 2) * M := by
      have hterm : ∀ j : ℕ, g j ≤ (C_h * (2 / Real.pi ^ 2) * M) * ((2 : ℝ) ^ (-α)) ^ j := by
        intro j
        have h2j : (2 : ℝ) ^ (-(j : ℝ) * α) = ((2 : ℝ) ^ (-α)) ^ j := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; congr 1; ring
        refine (hb_nonneg j).trans ((mul_le_mul_of_nonneg_left (min_le_right _ _)
          (by positivity)).trans_eq ?_)
        rw [h2j]; ring
      calc ∑' j : ℕ, g j
          ≤ ∑' j : ℕ, (C_h * (2 / Real.pi ^ 2) * M) * ((2 : ℝ) ^ (-α)) ^ j :=
            hsumm_j.tsum_le_tsum hterm (hgeo_hi.mul_left _)
        _ = (C_h * (2 / Real.pi ^ 2) * M) * (1 - (2 : ℝ) ^ (-α))⁻¹ := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hr_hi]
        _ ≤ (C_h * (2 / Real.pi ^ 2) * M) * (1 - (2 : ℝ) ^ (-α))⁻¹ * t ^ (α / 2) :=
            le_mul_of_one_le_right (by positivity) h1_le_t
        _ = C_h * (2 / Real.pi ^ 2) * (1 - (2 : ℝ) ^ (-α))⁻¹ * t ^ (α / 2) * M := by ring
    have hleC : C1 ≤ max C1 C2 := le_max_left _ _
    calc ‖torusContinuousRep χ ϱ (torusDuhamelIntegral w t) x‖
        ≤ ‖torusLPBlock χ ϱ (-1) (torusDuhamelIntegral w t) x‖ + ∑' j : ℕ, g j := by
          rw [← hsplit0]; exact hrep_le
      _ ≤ C0 * t ^ (α / 2) * M +
            C_h * (2 / Real.pi ^ 2) * (1 - (2 : ℝ) ^ (-α))⁻¹ * t ^ (α / 2) * M :=
          add_le_add hb_neg1 hsum_j
      _ = C1 * t ^ (α / 2) * M := by dsimp only [C1]; ring
      _ ≤ max C1 C2 * t ^ (α / 2) * M :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hleC (by positivity)) hM
  · -- Case `0 < t < 1`: choose `N : ℕ` so `2 ^ (-(2 * N)) ≤ t` and `t < 2 ^ (-(2 * (N - 1)))`
    have hlog_pos : 0 < -Real.log t / (2 * Real.log 2) := by
      have hneg : 0 < -Real.log t := neg_pos.mpr (Real.log_neg htpos ht1)
      have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      positivity
    let N : ℕ := Nat.ceil (-Real.log t / (2 * Real.log 2))
    have hN_pos : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (by
      intro h0
      have := Nat.le_ceil (-Real.log t / (2 * Real.log 2))
      rw [show Nat.ceil (-Real.log t / (2 * Real.log 2)) = N from rfl, h0] at this
      simp at this; linarith)
    have hN_ge : -Real.log t / (2 * Real.log 2) ≤ (N : ℝ) := Nat.le_ceil _
    have hN_lt : ((N : ℝ) - 1) < -Real.log t / (2 * Real.log 2) := by
      have h1 := Nat.ceil_lt_add_one (a := -Real.log t / (2 * Real.log 2)) hlog_pos.le
      have : (N : ℝ) < -Real.log t / (2 * Real.log 2) + 1 := h1
      linarith
    have h2N_hi : (2 : ℝ) ^ (-(N : ℝ)) ≤ t ^ (1 / 2 : ℝ) := by
      rw [Real.rpow_def_of_pos two_pos, Real.rpow_def_of_pos htpos, Real.exp_le_exp]
      have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      have h1 : -Real.log t ≤ (N : ℝ) * (2 * Real.log 2) := (div_le_iff₀ (by positivity)).mp hN_ge
      linarith
    have h2N_lo : (2 : ℝ) ^ ((N : ℝ) - 1) ≤ t ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_def_of_pos two_pos, Real.rpow_def_of_pos htpos, Real.exp_le_exp]
      have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      have h1 : ((N : ℝ) - 1) * (2 * Real.log 2) < -Real.log t :=
        (lt_div_iff₀ (by positivity)).mp hN_lt
      linarith
    -- Split `∑' j` at `N`
    have hsplitN : ∑' j : ℕ, g j = (∑ j ∈ Finset.range N, g j) + ∑' m : ℕ, g (m + N) :=
      (hsumm_j.sum_add_tsum_nat_add N).symm
    have hlow : ∑ j ∈ Finset.range N, g j ≤
        C_h * (1 - (2 : ℝ) ^ (-(2 - α)))⁻¹ * t ^ (α / 2) * M := by
      have hterm : ∀ j ∈ Finset.range N,
          g j ≤ (C_h * M * t * (2 : ℝ) ^ (((N : ℝ) - 1) * (2 - α))) *
            ((2 : ℝ) ^ (-(2 - α))) ^ (N - 1 - j) := fun j hj ↦ by
        have hjlt : j < N := Finset.mem_range.mp hj
        refine (hb_nonneg j).trans ((mul_le_mul_of_nonneg_left (min_le_left _ _)
          (by positivity)).trans_eq ?_)
        have hcast : ((N - 1 - j : ℕ) : ℝ) = (N : ℝ) - 1 - (j : ℝ) := by
          have : j ≤ N - 1 := by omega
          rw [Nat.cast_sub this, Nat.cast_sub hN_pos, Nat.cast_one]
        have h2dec : ((2 : ℝ) ^ (-(2 - α))) ^ (N - 1 - j) =
            (2 : ℝ) ^ (-(2 - α) * ((N : ℝ) - 1 - (j : ℝ))) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, hcast]
        have hpow : (2 : ℝ) ^ (((N : ℝ) - 1) * (2 - α)) *
            (2 : ℝ) ^ (-(2 - α) * ((N : ℝ) - 1 - (j : ℝ))) =
            (2 : ℝ) ^ ((j : ℝ) * (2 - α)) := by
          rw [← Real.rpow_add two_pos]; congr 1; ring
        rw [h2dec]
        calc C_h * M * (t * (2 : ℝ) ^ ((j : ℝ) * (2 - α)))
            = C_h * M * t * (2 : ℝ) ^ ((j : ℝ) * (2 - α)) := by ring
          _ = C_h * M * t * ((2 : ℝ) ^ (((N : ℝ) - 1) * (2 - α)) *
                (2 : ℝ) ^ (-(2 - α) * ((N : ℝ) - 1 - (j : ℝ)))) := by rw [hpow]
          _ = C_h * M * t * (2 : ℝ) ^ (((N : ℝ) - 1) * (2 - α)) *
                (2 : ℝ) ^ (-(2 - α) * ((N : ℝ) - 1 - (j : ℝ))) := by ring
      have hrev : ∑ j ∈ Finset.range N, ((2 : ℝ) ^ (-(2 - α))) ^ (N - 1 - j) ≤
          (1 - (2 : ℝ) ^ (-(2 - α)))⁻¹ := by
        have hsum_eq : ∑ j ∈ Finset.range N, ((2 : ℝ) ^ (-(2 - α))) ^ (N - 1 - j) =
            ∑ k ∈ Finset.range N, ((2 : ℝ) ^ (-(2 - α))) ^ k := by
          refine Finset.sum_bij (fun j _ ↦ N - 1 - j) (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ h ↦ ?_)
            (fun k hk ↦ ⟨N - 1 - k, Finset.mem_range.mpr (by
              have := Finset.mem_range.mp hk; omega), by
              have := Finset.mem_range.mp hk; omega⟩) (fun _ _ ↦ rfl)
          · have := Finset.mem_range.mp hj; exact Finset.mem_range.mpr (by omega)
          · have := Finset.mem_range.mp hj₁; have := Finset.mem_range.mp hj₂; omega
        rw [hsum_eq]
        exact (summable_geometric_of_lt_one (by positivity) hr_lo).sum_le_tsum (Finset.range N)
          (fun _ _ ↦ by positivity) |>.trans_eq
            (tsum_geometric_of_lt_one (by positivity) hr_lo)
      have hpow_t : t * (2 : ℝ) ^ (((N : ℝ) - 1) * (2 - α)) ≤ t ^ (α / 2) := by
        have h1 : (2 : ℝ) ^ (((N : ℝ) - 1) * (2 - α)) ≤ t ^ (-(2 - α) / 2) := by
          rw [Real.rpow_mul two_pos.le]
          calc ((2 : ℝ) ^ ((N : ℝ) - 1)) ^ (2 - α)
              ≤ (t ^ (-(1 / 2 : ℝ))) ^ (2 - α) :=
                Real.rpow_le_rpow (by positivity) h2N_lo (by linarith)
            _ = t ^ (-(2 - α) / 2) := by rw [← Real.rpow_mul htpos.le]; congr 1; ring
        calc t * (2 : ℝ) ^ (((N : ℝ) - 1) * (2 - α))
            ≤ t * t ^ (-(2 - α) / 2) := mul_le_mul_of_nonneg_left h1 htpos.le
          _ = t ^ (1 : ℝ) * t ^ (-(2 - α) / 2) := by rw [Real.rpow_one]
          _ = t ^ (α / 2) := by rw [← Real.rpow_add htpos]; congr 1; ring
      calc ∑ j ∈ Finset.range N, g j
          ≤ ∑ j ∈ Finset.range N, (C_h * M * t * (2 : ℝ) ^ (((N : ℝ) - 1) * (2 - α))) *
              ((2 : ℝ) ^ (-(2 - α))) ^ (N - 1 - j) := Finset.sum_le_sum hterm
        _ = (C_h * M * (t * (2 : ℝ) ^ (((N : ℝ) - 1) * (2 - α)))) *
              ∑ j ∈ Finset.range N, ((2 : ℝ) ^ (-(2 - α))) ^ (N - 1 - j) := by
            rw [← Finset.mul_sum]; ring
        _ ≤ (C_h * M * t ^ (α / 2)) * (1 - (2 : ℝ) ^ (-(2 - α)))⁻¹ :=
            mul_le_mul (mul_le_mul_of_nonneg_left hpow_t (by positivity)) hrev
              (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
        _ = C_h * (1 - (2 : ℝ) ^ (-(2 - α)))⁻¹ * t ^ (α / 2) * M := by ring
    have hhigh : ∑' m : ℕ, g (m + N) ≤
        C_h * (2 / Real.pi ^ 2) * (1 - (2 : ℝ) ^ (-α))⁻¹ * t ^ (α / 2) * M := by
      have hsumm_m : Summable (fun m : ℕ ↦ g (m + N)) :=
        (summable_nat_add_iff (f := g) N).mpr hsumm_j
      have h2Nα : (2 : ℝ) ^ (-(N : ℝ) * α) ≤ t ^ (α / 2) := by
        rw [Real.rpow_mul two_pos.le]
        calc ((2 : ℝ) ^ (-(N : ℝ))) ^ α
            ≤ (t ^ (1 / 2 : ℝ)) ^ α := Real.rpow_le_rpow (by positivity) h2N_hi hα0.le
          _ = t ^ (α / 2) := by rw [← Real.rpow_mul htpos.le]; congr 1; ring
      have hterm : ∀ m : ℕ, g (m + N) ≤
          (C_h * (2 / Real.pi ^ 2) * M * (2 : ℝ) ^ (-(N : ℝ) * α)) *
            ((2 : ℝ) ^ (-α)) ^ m := fun m ↦ by
        have h2m : ((2 : ℝ) ^ (-α)) ^ m = (2 : ℝ) ^ (-α * (m : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
        have hpow : (2 : ℝ) ^ (-((m + N : ℕ) : ℝ) * α) =
            (2 : ℝ) ^ (-(N : ℝ) * α) * ((2 : ℝ) ^ (-α)) ^ m := by
          rw [h2m, ← Real.rpow_add two_pos]; congr 1; push_cast; ring
        refine (hb_nonneg (m + N)).trans ((mul_le_mul_of_nonneg_left (min_le_right _ _)
          (by positivity)).trans_eq ?_)
        rw [hpow]; ring
      calc ∑' m : ℕ, g (m + N)
          ≤ ∑' m : ℕ, (C_h * (2 / Real.pi ^ 2) * M * (2 : ℝ) ^ (-(N : ℝ) * α)) *
              ((2 : ℝ) ^ (-α)) ^ m := hsumm_m.tsum_le_tsum hterm (hgeo_hi.mul_left _)
        _ = (C_h * (2 / Real.pi ^ 2) * M * (2 : ℝ) ^ (-(N : ℝ) * α)) *
              (1 - (2 : ℝ) ^ (-α))⁻¹ := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hr_hi]
        _ ≤ (C_h * (2 / Real.pi ^ 2) * M * t ^ (α / 2)) * (1 - (2 : ℝ) ^ (-α))⁻¹ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h2Nα (by positivity)) (by positivity)
        _ = C_h * (2 / Real.pi ^ 2) * (1 - (2 : ℝ) ^ (-α))⁻¹ * t ^ (α / 2) * M := by ring
    have hleC : C2 ≤ max C1 C2 := le_max_right _ _
    calc ‖torusContinuousRep χ ϱ (torusDuhamelIntegral w t) x‖
        ≤ ‖torusLPBlock χ ϱ (-1) (torusDuhamelIntegral w t) x‖ +
            ((∑ j ∈ Finset.range N, g j) + ∑' m : ℕ, g (m + N)) := by
          rw [← hsplitN, ← hsplit0]; exact hrep_le
      _ ≤ C0 * t ^ (α / 2) * M +
            (C_h * (1 - (2 : ℝ) ^ (-(2 - α)))⁻¹ * t ^ (α / 2) * M +
              C_h * (2 / Real.pi ^ 2) * (1 - (2 : ℝ) ^ (-α))⁻¹ * t ^ (α / 2) * M) :=
          add_le_add hb_neg1 (add_le_add hlow hhigh)
      _ = C2 * t ^ (α / 2) * M := by dsimp only [C2]; ring
      _ ≤ max C1 C2 * t ^ (α / 2) * M :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hleC (by positivity)) hM

end SchauderEstimates

/-! ### Section 4: Continuity of `torusDuhamelIntegral` on $(0, T]$ and $[0, T]$ -/

section DuhamelContinuity

/-- Continuity of `torusDuhamelIntegral w` on $(0, T]$ in $\mathcal{C}^{\beta + \delta}$ for
$0 \le \gamma < 1$ and $0 \le \delta < 2$. -/
theorem isContOnTorusBesov_duhamel_Ioc_weighted {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {β γ δ T M : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hδ0 : 0 ≤ δ) (hδ2 : δ < 2) (hT : 0 < T) (hM : 0 ≤ M)
    {w : ℝ → TorusDistribution 2}
    (hcont : IsContOnTorusBesov χ ϱ β (Set.Ioc 0 T) w)
    (hbd : ∀ s ∈ Set.Ioc 0 T, torusBesovNorm χ ϱ β (w s) ≤ M * s ^ (-γ)) :
    IsContOnTorusBesov χ ϱ (β + δ) (Set.Ioc 0 T) (torusDuhamelIntegral w) := by
  let δ' : ℝ := (δ + 2) / 2
  have hδ'_gt : δ < δ' := by dsimp only [δ']; linarith
  have hδ'_lt : δ' < 2 := by dsimp only [δ']; linarith
  let θ : ℝ := (δ' - δ) / 2
  have hθ0 : 0 < θ := by dsimp only [θ]; linarith
  have hθ1 : θ ≤ 1 := by dsimp only [θ, δ']; linarith
  obtain ⟨Cw, hCw, hW⟩ := exists_duhamel_schauder_weighted_const hγ1 hδ0 hδ2 hT
  obtain ⟨Cw', hCw', hW'⟩ := exists_duhamel_schauder_weighted_const hγ1
    (by linarith : 0 ≤ δ') hδ'_lt hT
  obtain ⟨C0, hC0, hW0⟩ := exists_duhamel_schauder_weighted_const zero_lt_one hδ0 hδ2 hT
  obtain ⟨Csub, hCsub, hSub⟩ := exists_heat_sub_id_besov_const
  have hhas : ∀ t ∈ Set.Ioc 0 T, HasTorusDuhamelIntegral w t := fun t ht ↦
    hasTorusDuhamelIntegral_of_cont_weighted hLP hγ1 ht.1.le hM
      (hcont.mono_set (Set.Ioc_subset_Ioc_right ht.2))
      (fun s hs ↦ hbd s ⟨hs.1, hs.2.trans ht.2⟩)
  have hmem : ∀ t ∈ Set.Ioc 0 T, MemTorusBesovHolder χ ϱ (β + δ) (torusDuhamelIntegral w t) :=
    fun t ht ↦ (hW hLP β ht.1 ht.2 hM (hhas t ht)
      (fun s hs ↦ ⟨hcont.1 s ⟨hs.1, hs.2.trans ht.2⟩, hbd s ⟨hs.1, hs.2.trans ht.2⟩⟩)).1
  refine ⟨hmem, fun t₀ ht₀ ↦ ?_⟩
  let r₀ : ℝ := t₀ / 2
  have hr₀ : 0 < r₀ := half_pos ht₀.1
  -- Uniform bound on `I(w)(t)` in `C^(β + δ')` for `t ∈ [r₀, T]`
  let B' : ℝ := Cw' * max (r₀ ^ (1 - γ - δ' / 2)) (T ^ (1 - γ - δ' / 2)) * M
  have hB'_bd : ∀ t ∈ Set.Ioc 0 T, r₀ ≤ t →
      MemTorusBesovHolder χ ϱ (β + δ') (torusDuhamelIntegral w t) ∧
      torusBesovNorm χ ϱ (β + δ') (torusDuhamelIntegral w t) ≤ B' := fun t ht hrt ↦ by
    have h1 := hW' hLP β ht.1 ht.2 hM (hhas t ht)
      (fun s hs ↦ ⟨hcont.1 s ⟨hs.1, hs.2.trans ht.2⟩, hbd s ⟨hs.1, hs.2.trans ht.2⟩⟩)
    refine ⟨h1.1, h1.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hCw'.le) hM)⟩
    rcases le_or_gt 0 (1 - γ - δ' / 2) with hexp | hexp
    · exact (Real.rpow_le_rpow ht.1.le ht.2 hexp).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_nonpos hr₀ hrt hexp.le).trans (le_max_left _ _)
  let M₀ : ℝ := M * r₀ ^ (-γ)
  have hM₀ : 0 ≤ M₀ := by positivity
  -- Bound `‖I(w)(t) - I(w)(t₀)‖_{C^(β+δ)}` by `K₁ |t - t₀|^θ + K₂ |t - t₀|^{1 - δ/2}` for `t ≥ r₀`
  have hinc : ∀ {a b : ℝ}, a ∈ Set.Ioc 0 T → b ∈ Set.Ioc 0 T → r₀ ≤ a → a ≤ b →
      torusBesovNorm χ ϱ (β + δ) (torusDuhamelIntegral w b - torusDuhamelIntegral w a) ≤
        Csub * (b - a) ^ θ * B' + C0 * (b - a) ^ (1 - δ / 2) * M₀ := by
    intro a b ha hb hra hab
    rcases eq_or_lt_of_le hab with rfl | hab_lt
    · simp only [sub_self, torusBesovNorm_zero, Real.zero_rpow hθ0.ne',
        Real.zero_rpow (by linarith : (1 - δ / 2 : ℝ) ≠ 0), mul_zero, zero_mul, add_zero, le_refl]
    let τ : ℝ := b - a
    have hτ : 0 < τ := sub_pos.mpr hab_lt
    have hτT : τ ≤ T := by linarith [ha.1, hb.2]
    have hshift : HasTorusDuhamelIntegral (fun s ↦ w (a + s)) τ :=
      hasTorusDuhamelIntegral_shift hLP hγ0 hγ1 ha.1.le hτ.le hM
        (hcont.mono_set (Set.Ioc_subset_Ioc_right (by linarith [hb.2])))
        (fun s hs ↦ hbd s ⟨hs.1, by linarith [hs.2, hb.2]⟩)
    have hadd_eq : torusDuhamelIntegral w b - torusDuhamelIntegral w a =
        (torusHeatSemigroup τ (torusDuhamelIntegral w a) - torusDuhamelIntegral w a) +
          torusDuhamelIntegral (fun s ↦ w (a + s)) τ := by
      have hcat := torusDuhamelIntegral_add_time ha.1.le hτ.le
        (by simpa only [show a + τ = b by dsimp only [τ]; ring] using hhas b hb)
        (hhas a ha) hshift
      rw [show a + τ = b by dsimp only [τ]; ring] at hcat
      rw [hcat]; abel
    have ha' := hB'_bd a ha hra
    have h1 := hSub hLP (β + δ') hθ0.le hθ1 hτ.le ha'.1
    have hexp_eq : β + δ' - 2 * θ = β + δ := by dsimp only [θ]; ring
    rw [hexp_eq] at h1
    have h2 := hW0 hLP β hτ hτT hM₀ hshift (fun s hs ↦ by
      have has_mem : a + s ∈ Set.Ioc 0 T := ⟨by linarith [ha.1, hs.1], by linarith [hs.2, hb.2]⟩
      refine ⟨hcont.1 (a + s) has_mem, ?_⟩
      have h1s := hbd (a + s) has_mem
      have hpow : (a + s) ^ (-γ) ≤ r₀ ^ (-γ) :=
        Real.rpow_le_rpow_of_nonpos hr₀ (by linarith [hs.1]) (neg_nonpos.mpr hγ0)
      simpa only [neg_zero, Real.rpow_zero, mul_one] using
        h1s.trans (mul_le_mul_of_nonneg_left hpow hM))
    rw [hadd_eq]
    have htri := torusBesovNorm_add_le (χ := χ) (ϱ := ϱ) (β + δ) h1.1 h2.1
    have h1' : torusBesovNorm χ ϱ (β + δ)
        (torusHeatSemigroup τ (torusDuhamelIntegral w a) - torusDuhamelIntegral w a) ≤
        Csub * τ ^ θ * B' :=
      h1.2.trans (mul_le_mul_of_nonneg_left ha'.2 (by positivity))
    simpa only [sub_zero] using htri.trans (add_le_add h1' h2.2)
  have hlim_rhs : Tendsto (fun t : ℝ ↦
      Csub * |t - t₀| ^ θ * B' + C0 * |t - t₀| ^ (1 - δ / 2) * M₀) (𝓝[Set.Ioc 0 T] t₀) (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ ↦ |t - t₀|) (𝓝[Set.Ioc 0 T] t₀) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ ↦ |t - t₀|) :=
        continuous_abs.comp (continuous_id.sub continuous_const)
      simpa only [sub_self, abs_zero] using
        (hc.continuousAt (x := t₀)).tendsto.mono_left nhdsWithin_le_nhds
    have ht1 : Tendsto (fun t : ℝ ↦ Csub * |t - t₀| ^ θ * B') (𝓝[Set.Ioc 0 T] t₀) (𝓝 0) := by
      have h := (((Real.continuous_rpow_const hθ0.le).continuousAt.tendsto.comp h0).const_mul
        Csub).mul_const B'
      simpa only [Function.comp_apply, Real.zero_rpow hθ0.ne', mul_zero, zero_mul] using h
    have ht2 : Tendsto (fun t : ℝ ↦ C0 * |t - t₀| ^ (1 - δ / 2) * M₀)
        (𝓝[Set.Ioc 0 T] t₀) (𝓝 0) := by
      have h1δ : 0 < 1 - δ / 2 := by linarith
      have h := (((Real.continuous_rpow_const h1δ.le).continuousAt.tendsto.comp h0).const_mul
        C0).mul_const M₀
      simpa only [Function.comp_apply, Real.zero_rpow h1δ.ne', mul_zero, zero_mul] using h
    simpa only [add_zero] using ht1.add ht2
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ torusBesovNorm_nonneg _ _ _ _) ?_
    hlim_rhs
  have hev : ∀ᶠ t in 𝓝[Set.Ioc 0 T] t₀, t ∈ Set.Ioc 0 T ∧ r₀ ≤ t := by
    have hball : Set.Ioo (t₀ - r₀) (t₀ + r₀) ∈ 𝓝 t₀ :=
      Ioo_mem_nhds (by linarith) (by linarith)
    exact Filter.eventually_of_mem
      (Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds hball))
      fun t ⟨ht, hlo, _⟩ ↦ ⟨ht, by dsimp only [r₀] at *; linarith⟩
  filter_upwards [hev] with t ⟨ht, hrt⟩
  rcases le_total t₀ t with hle | hle
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    exact hinc ht₀ ht (by dsimp only [r₀]; linarith [ht₀.1]) hle
  · rw [show torusDuhamelIntegral w t - torusDuhamelIntegral w t₀ =
        -(torusDuhamelIntegral w t₀ - torusDuhamelIntegral w t) by abel,
      torusBesovNorm_neg, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
    exact hinc ht ht₀ hrt hle

/-- **Full-gain continuity** of `torusDuhamelIntegral w` on $(0, T]$ in $\mathcal{C}^{\beta + 2}$
via the $\eta$-splitting identity
$I(w)(t) - I(w)(t_0) = e^{\eta\Delta}(I(w)(t - \eta) - I(w)(t_0 - \eta)) +
I(s \mapsto w(t - \eta + s) - w(t_0 - \eta + s))(\eta)$. -/
theorem isContOnTorusBesov_duhamel_Ioc_gain2 {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {β γ T M : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hT : 0 < T) (hM : 0 ≤ M)
    {w : ℝ → TorusDistribution 2}
    (hcont : IsContOnTorusBesov χ ϱ β (Set.Ioc 0 T) w)
    (hbd : ∀ s ∈ Set.Ioc 0 T, torusBesovNorm χ ϱ β (w s) ≤ M * s ^ (-γ)) :
    IsContOnTorusBesov χ ϱ (β + 2) (Set.Ioc 0 T) (torusDuhamelIntegral w) := by
  obtain ⟨Cg2, hCg2, hG2⟩ := exists_duhamel_schauder_gain2_const
  obtain ⟨Csm, hCsm, hSm⟩ := exists_heat_smoothing_const (γ := 2) (T := T) (by norm_num) hT
  have hcont_β : IsContOnTorusBesov χ ϱ β (Set.Ioc 0 T) (torusDuhamelIntegral w) := by
    have h := isContOnTorusBesov_duhamel_Ioc_weighted hLP hγ0 hγ1 le_rfl two_pos hT hM hcont hbd
    simpa only [add_zero] using h
  have hhas : ∀ t ∈ Set.Ioc 0 T, HasTorusDuhamelIntegral w t := fun t ht ↦
    hasTorusDuhamelIntegral_of_cont_weighted hLP hγ1 ht.1.le hM
      (hcont.mono_set (Set.Ioc_subset_Ioc_right ht.2))
      (fun s hs ↦ hbd s ⟨hs.1, hs.2.trans ht.2⟩)
  -- Membership in `C^(β + 2)` at every `t ∈ (0, T]` via `η = t / 2` splitting!
  have hmem : ∀ t ∈ Set.Ioc 0 T, MemTorusBesovHolder χ ϱ (β + 2) (torusDuhamelIntegral w t) := by
    intro t ht
    let η : ℝ := t / 2
    have hη : 0 < η := half_pos ht.1
    have hηT : η ≤ T := by dsimp only [η]; linarith [ht.2]
    have hshift : HasTorusDuhamelIntegral (fun s ↦ w (η + s)) η :=
      hasTorusDuhamelIntegral_shift hLP hγ0 hγ1 hη.le hη.le hM
        (hcont.mono_set (Set.Ioc_subset_Ioc_right (by dsimp only [η]; linarith [ht.2])))
        (fun s hs ↦ hbd s ⟨hs.1, by dsimp only [η] at *; linarith [hs.2, ht.2]⟩)
    have hcat := torusDuhamelIntegral_add_time hη.le hη.le
      (by simpa only [show η + η = t by dsimp only [η]; ring] using hhas t ht)
      (hhas η ⟨hη, hηT⟩) hshift
    rw [show η + η = t by dsimp only [η]; ring] at hcat
    rw [hcat]
    have h1 := (hSm hLP β hη hηT (hcont_β.1 η ⟨hη, hηT⟩)).1
    have h2 := (hG2 hLP β hη.le (mul_nonneg hM (Real.rpow_nonneg hη.le _)) hshift
      fun s hs ↦ by
        have hmem_s : η + s ∈ Set.Ioc 0 T :=
          ⟨by linarith [hs.1], by have := hs.2; dsimp only [η] at this ⊢; linarith [ht.2]⟩
        refine ⟨hcont.1 _ hmem_s, (hbd _ hmem_s).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hη (by linarith [hs.1]) (neg_nonpos.mpr hγ0)) hM)⟩).1
    exact h1.add h2
  refine ⟨hmem, fun t₀ ht₀ ↦ ?_⟩
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  let η : ℝ := t₀ / 4
  have hη : 0 < η := by dsimp only [η]; linarith [ht₀.1]
  have hηT : η ≤ T := by dsimp only [η]; linarith [ht₀.2]
  have hIcc_sub : Set.Icc (t₀ / 2) T ⊆ Set.Ioc 0 T := fun s hs ↦ ⟨by linarith [hs.1, ht₀.1], hs.2⟩
  -- Uniform continuity of `w` on `[t₀ / 2, T]`
  obtain ⟨δ₁, hδ₁, hunif⟩ := isContOnTorusBesov_uniform_Icc (hcont.mono_set hIcc_sub)
    (ε / (2 * (Cg2 * (η + 1)))) (by positivity)
  -- Continuity of `I(w)` at `t₀ - η` in `C^β`
  have ht0η_mem : t₀ - η ∈ Set.Ioc 0 T := ⟨by dsimp only [η]; linarith [ht₀.1], by linarith [ht₀.2]⟩
  have hsm_pos : 0 < Csm * η ^ (-(2 / 2 : ℝ)) := by positivity
  obtain ⟨δ₂, hδ₂, hcont_I⟩ := (Metric.tendsto_nhdsWithin_nhds.mp (hcont_β.2 (t₀ - η) ht0η_mem))
    (ε / (2 * (Csm * η ^ (-(2 / 2 : ℝ))))) (by positivity)
  refine ⟨min η (min δ₁ δ₂), lt_min hη (lt_min hδ₁ hδ₂), fun t ht hdt ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (torusBesovNorm_nonneg _ _ _ _)]
  rw [Real.dist_eq] at hdt
  have hdt_η : |t - t₀| < η := lt_of_lt_of_le hdt (min_le_left _ _)
  have hdt_1 : |t - t₀| < δ₁ := lt_of_lt_of_le hdt ((min_le_right _ _).trans (min_le_left _ _))
  have hdt_2 : |t - t₀| < δ₂ := lt_of_lt_of_le hdt ((min_le_right _ _).trans (min_le_right _ _))
  have ht_lo : t₀ / 2 ≤ t - η := by
    rw [abs_lt] at hdt_η; dsimp only [η] at *; linarith
  have htη_mem : t - η ∈ Set.Ioc 0 T := ⟨by linarith [ht₀.1], by linarith [ht.2]⟩
  have hsh_t : HasTorusDuhamelIntegral (fun s ↦ w ((t - η) + s)) η :=
    hasTorusDuhamelIntegral_shift hLP hγ0 hγ1 htη_mem.1.le hη.le hM
      (hcont.mono_set (Set.Ioc_subset_Ioc_right (by linarith [ht.2])))
      (fun s hs ↦ hbd s ⟨hs.1, by linarith [hs.2, ht.2]⟩)
  have hsh_0 : HasTorusDuhamelIntegral (fun s ↦ w ((t₀ - η) + s)) η :=
    hasTorusDuhamelIntegral_shift hLP hγ0 hγ1 ht0η_mem.1.le hη.le hM
      (hcont.mono_set (Set.Ioc_subset_Ioc_right (by linarith [ht₀.2])))
      (fun s hs ↦ hbd s ⟨hs.1, by linarith [hs.2, ht₀.2]⟩)
  have hcat_t := torusDuhamelIntegral_add_time htη_mem.1.le hη.le
    (by simpa only [sub_add_cancel] using hhas t ht) (hhas (t - η) htη_mem) hsh_t
  have hcat_0 := torusDuhamelIntegral_add_time ht0η_mem.1.le hη.le
    (by simpa only [sub_add_cancel] using hhas t₀ ht₀) (hhas (t₀ - η) ht0η_mem) hsh_0
  rw [sub_add_cancel] at hcat_t hcat_0
  have hdiff_eq : torusDuhamelIntegral w t - torusDuhamelIntegral w t₀ =
      torusHeatSemigroup η (torusDuhamelIntegral w (t - η) - torusDuhamelIntegral w (t₀ - η)) +
        torusDuhamelIntegral (fun s ↦ w ((t - η) + s) - w ((t₀ - η) + s)) η := by
    rw [hcat_t, hcat_0, torusHeatSemigroup_sub, torusDuhamelIntegral_sub hsh_t hsh_0]
    abel
  have hpart1 := hSm hLP β hη hηT
    ((hcont_β.1 (t - η) htη_mem).sub (hcont_β.1 (t₀ - η) ht0η_mem))
  have hpart1_bd : torusBesovNorm χ ϱ (β + 2)
      (torusHeatSemigroup η (torusDuhamelIntegral w (t - η) - torusDuhamelIntegral w (t₀ - η))) <
      ε / 2 := by
    have hd : dist (t - η) (t₀ - η) < δ₂ := by
      rw [Real.dist_eq, show (t - η) - (t₀ - η) = t - t₀ by ring]; exact hdt_2
    have hlt := hcont_I htη_mem hd
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (torusBesovNorm_nonneg _ _ _ _)] at hlt
    calc torusBesovNorm χ ϱ (β + 2) _
        ≤ (Csm * η ^ (-(2 / 2 : ℝ))) *
            torusBesovNorm χ ϱ β
              (torusDuhamelIntegral w (t - η) - torusDuhamelIntegral w (t₀ - η)) := hpart1.2
      _ < (Csm * η ^ (-(2 / 2 : ℝ))) * (ε / (2 * (Csm * η ^ (-(2 / 2 : ℝ))))) :=
          mul_lt_mul_of_pos_left hlt hsm_pos
      _ = ε / 2 := by field_simp [hsm_pos.ne']
  let ε₂ : ℝ := ε / (2 * (Cg2 * (η + 1)))
  have hpart2 := hG2 hLP β hη.le (by positivity : 0 ≤ ε₂)
    (hasTorusDuhamelIntegral_sub hsh_t hsh_0) (fun s hs ↦ by
      have hs1 : (t - η) + s ∈ Set.Icc (t₀ / 2) T :=
        ⟨by linarith [hs.1], by linarith [hs.2, ht.2]⟩
      have hs2 : (t₀ - η) + s ∈ Set.Icc (t₀ / 2) T :=
        ⟨by dsimp only [η]; linarith [hs.1, ht₀.1], by linarith [hs.2, ht₀.2]⟩
      refine ⟨(hcont.1 _ (hIcc_sub hs1)).sub (hcont.1 _ (hIcc_sub hs2)), ?_⟩
      exact (hunif _ hs1 _ hs2 (by
        rw [show ((t - η) + s) - ((t₀ - η) + s) = t - t₀ by ring]; exact hdt_1)).le)
  have hpart2_bd : torusBesovNorm χ ϱ (β + 2)
      (torusDuhamelIntegral (fun s ↦ w ((t - η) + s) - w ((t₀ - η) + s)) η) ≤ ε / 2 := by
    refine hpart2.2.trans_eq ?_
    dsimp only [ε₂]
    field_simp [(by positivity : 0 < Cg2 * (η + 1)).ne']
  rw [hdiff_eq]
  have htri := torusBesovNorm_add_le (χ := χ) (ϱ := ϱ) (β + 2) hpart1.1 hpart2.1
  linarith

/-- Extending `IsContOnTorusBesov` from $(0, T]$ to $[0, T]$ given right-continuity at $0$. -/
theorem isContOnTorusBesov_Icc_of_Ioc_and_tendsto_zero {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {β T : ℝ} {u : ℝ → TorusDistribution 2}
    (hIoc : IsContOnTorusBesov χ ϱ β (Set.Ioc 0 T) u)
    (h0 : MemTorusBesovHolder χ ϱ β (u 0))
    (hlim : Tendsto (fun t : ℝ ↦ torusBesovNorm χ ϱ β (u t - u 0)) (𝓝[Set.Ioi 0] 0) (𝓝 0)) :
    IsContOnTorusBesov χ ϱ β (Set.Icc 0 T) u := by
  have hmem : ∀ t ∈ Set.Icc 0 T, MemTorusBesovHolder χ ϱ β (u t) := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | htpos
    · exact h0
    · exact hIoc.1 t ⟨htpos, ht.2⟩
  refine ⟨hmem, fun t₀ ht₀ ↦ ?_⟩
  rcases eq_or_lt_of_le ht₀.1 with rfl | ht₀_pos
  · rw [Metric.tendsto_nhdsWithin_nhds] at hlim ⊢
    intro ε hε
    obtain ⟨δ, hδ, hball⟩ := hlim ε hε
    refine ⟨δ, hδ, fun t ht hdt ↦ ?_⟩
    rcases eq_or_lt_of_le ht.1 with rfl | htpos
    · simpa [torusBesovNorm_zero] using hε
    · exact hball htpos hdt
  · have hnhds : 𝓝[Set.Icc 0 T] t₀ = 𝓝[Set.Ioc 0 T] t₀ := by
      have hopen : Set.Ioi (0 : ℝ) ∈ 𝓝 t₀ := Ioi_mem_nhds ht₀_pos
      have heq : Set.Ioi 0 ∩ Set.Icc 0 T = Set.Ioc 0 T := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ioi, Set.mem_Ioc]
        exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h1.le, h2⟩⟩
      rw [← nhdsWithin_inter_of_mem (nhdsWithin_le_nhds hopen), heq]
    rw [hnhds]
    exact hIoc.2 t₀ ⟨ht₀_pos, ht₀.2⟩

/-- **Sharp little-Besov $t \to 0^+$ limit for paraproduct Duhamel integrals**:
if $\xi \in c^{\alpha - 2}(\mathbb{T}^2)$ and $u$ is uniformly bounded in $\mathcal{C}^\alpha$,
then $\|I(u \prec \xi)(t)\|_{\mathcal{C}^\alpha} \to 0$ as $t \to 0^+$. -/
theorem tendsto_duhamel_paraproduct_zero_of_little {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {α T M : ℝ} (hα0 : 0 < α) (hT : 0 < T) (hM : 0 ≤ M)
    {ξ : TorusDistribution 2} (hξ_lit : MemLittleTorusBesovHolder χ ϱ (α - 2) ξ)
    {u : ℝ → TorusDistribution 2}
    (hu : ∀ s ∈ Set.Ioc 0 T, MemTorusBesovHolder χ ϱ α (u s) ∧ torusBesovNorm χ ϱ α (u s) ≤ M)
    (hhas : ∀ t ∈ Set.Ioc 0 T, HasTorusDuhamelIntegral (fun s ↦ torusParaproduct χ ϱ (u s) ξ) t) :
    Tendsto (fun t : ℝ ↦
        torusBesovNorm χ ϱ α (torusDuhamelIntegral (fun s ↦ torusParaproduct χ ϱ (u s) ξ) t))
      (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
  rw [memLittleTorusBesovHolder_iff_tendsto] at hξ_lit
  have hξ : MemTorusBesovHolder χ ϱ (α - 2) ξ := hξ_lit.1
  obtain ⟨C_h, hC_h, hHeat⟩ := exists_heat_block_decay_const
  obtain ⟨C_p, hC_p, hPara⟩ := exists_paraproduct_pos_const hLP hα0 (α - 2)
  have hr : (2 : ℝ) ^ (-α) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hα0)
  have h1r : 0 < 1 - (2 : ℝ) ^ (-α) := sub_pos.mpr hr
  let C_rep : ℝ := (2 : ℝ) ^ α + (1 - (2 : ℝ) ^ (-α))⁻¹
  have hC_rep : 0 < C_rep := by positivity
  have hrep_bd : ∀ s ∈ Set.Ioc 0 T, ∀ y : UnitAddTorus (Fin 2),
      ‖torusContinuousRep χ ϱ (u s) y‖ ≤ C_rep * M := fun s hs y ↦
    (norm_torusContinuousRep_le hα0 (hu s hs).1 y).trans
      (mul_le_mul_of_nonneg_left (hu s hs).2 hC_rep.le)
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  let K_hi : ℝ := C_h * (2 / Real.pi ^ 2) *
    (lpKernelConst χ ϱ ^ 2 * (2 : ℝ) ^ (5 * |α - 2|) * (C_rep * M) * 8) + 1
  have hK_hi : 0 < K_hi := by
    have := lpKernelConst_pos χ ϱ
    positivity
  -- Pick `J` from `MemLittleTorusBesovHolder` so high blocks of `ξ` are `< ε / (2 * K_hi)`
  have hξ_lim := (Metric.tendsto_atTop.mp hξ_lit.2) (ε / (2 * K_hi)) (by positivity)
  obtain ⟨J₀, hJ₀⟩ := hξ_lim
  let J : ℕ := J₀ + 5
  let K_lo : ℝ := C_h * C_p * M * torusBesovNorm χ ϱ (α - 2) ξ * (2 : ℝ) ^ (2 * (J : ℝ)) + 1
  have hK_lo : 0 < K_lo := by
    have := torusBesovNorm_nonneg χ ϱ (α - 2) ξ
    positivity
  let δ : ℝ := min T (ε / (2 * K_lo))
  refine ⟨δ, lt_min hT (by positivity), fun t ht hdt ↦ ?_⟩
  have ht_pos : 0 < t := ht
  have ht_lt_δ : t < δ := by
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg ht_pos.le] at hdt
  have htT : t ≤ T := (lt_of_lt_of_le ht_lt_δ (min_le_left _ _)).le
  have ht_lo : t < ε / (2 * K_lo) := lt_of_lt_of_le ht_lt_δ (min_le_right _ _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (torusBesovNorm_nonneg _ _ _ _)]
  have hhas_t := hhas t ⟨ht_pos, htT⟩
  have hpt : ∀ k₀ : ℤ, -1 ≤ k₀ → ∀ x : UnitAddTorus (Fin 2),
      ‖torusLPBlock χ ϱ k₀
          (torusDuhamelIntegral (fun s ↦ torusParaproduct χ ϱ (u s) ξ) t) x‖ ≤
        (ε / 2) * (2 : ℝ) ^ (-(k₀ : ℝ) * α) := by
    intro k₀ hk₀ x
    rw [torusLPBlock_torusDuhamelIntegral_eq_integral hhas_t k₀ x]
    have hint_x := integrableOn_torusLPBlock_heat (χ := χ) (ϱ := ϱ) hhas_t k₀ x
    by_cases hkJ : (J : ℤ) ≤ k₀
    · -- High block `k₀ ≥ J`: uniform smallness from little-Besov `ξ`
      have hk0 : 0 ≤ k₀ := by omega
      let a : ℝ := (Real.pi ^ 2 / 2) * (2 : ℝ) ^ (2 * k₀)
      have ha : 0 < a := by positivity
      have hexp_int : IntegrableOn (fun s : ℝ ↦ Real.exp (-(a * (t - s)))) (Set.Ioc 0 t) volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le ht_pos.le).mp
          ((Real.continuous_exp.comp
            (continuous_const.mul (continuous_const.sub continuous_id)).neg).intervalIntegrable 0 t)
      have hdom : ∀ s ∈ Set.Ioc 0 t,
          ‖torusLPBlock χ ϱ k₀ (torusHeatSemigroup (t - s) (torusParaproduct χ ϱ (u s) ξ)) x‖ ≤
            (C_h * (lpKernelConst χ ϱ ^ 2 * (2 : ℝ) ^ (5 * |α - 2|) * (C_rep * M) * 8 *
              (ε / (2 * K_hi))) * (2 : ℝ) ^ (-(k₀ : ℝ) * (α - 2))) *
              Real.exp (-(a * (t - s))) := fun s hs ↦ by
        have hsT : s ∈ Set.Ioc 0 T := ⟨hs.1, hs.2.trans htT⟩
        have h1 := (hHeat hLP (sub_nonneg.mpr hs.2) (torusParaproduct χ ϱ (u s) ξ) x).2 hk0
        have harg : -(Real.pi ^ 2 / 2) * (2 : ℝ) ^ (2 * k₀) * (t - s) = -(a * (t - s)) := by
          dsimp only [a]; ring
        rw [harg] at h1
        have hsup_le : torusLPBlockSupNorm χ ϱ k₀ (torusParaproduct χ ϱ (u s) ξ) ≤
            (lpKernelConst χ ϱ ^ 2 * (2 : ℝ) ^ (5 * |α - 2|) * (C_rep * M) * 8 *
              (ε / (2 * K_hi))) * (2 : ℝ) ^ (-(k₀ : ℝ) * (α - 2)) := by
          refine (torusLPBlockSupNorm_le_iff _ _ _ _).mpr fun y ↦ ?_
          have hsum := rpow_mul_norm_torusLPBlock_torusParaproduct_le_sum hLP hα0 (hu s hsT).1 hξ
            (hrep_bd s hsT) hk₀ y
          have hcard : ((Finset.Icc (k₀ - 3).toNat (k₀ + 4).toNat).card : ℝ) ≤ 8 := by
            rw [Nat.card_Icc]
            exact_mod_cast (show (k₀ + 4).toNat + 1 - (k₀ - 3).toNat ≤ 8 by omega)
          have hS : ∑ j ∈ Finset.Icc (k₀ - 3).toNat (k₀ + 4).toNat,
              (2 : ℝ) ^ ((((j : ℤ) + 1 : ℤ) : ℝ) * (α - 2)) *
                torusLPBlockSupNorm χ ϱ ((j : ℤ) + 1) ξ ≤
              8 * (ε / (2 * K_hi)) := by
            have hterm : ∀ j ∈ Finset.Icc (k₀ - 3).toNat (k₀ + 4).toNat,
                (2 : ℝ) ^ ((((j : ℤ) + 1 : ℤ) : ℝ) * (α - 2)) *
                  torusLPBlockSupNorm χ ϱ ((j : ℤ) + 1) ξ ≤
                ε / (2 * K_hi) := fun j hj ↦ by
              rw [Finset.mem_Icc] at hj
              have hge : J₀ ≤ j + 1 := by omega
              have hlt := hJ₀ (j + 1) hge
              rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity)
                (torusLPBlockSupNorm_nonneg _ _ _ _))] at hlt
              simpa only [Nat.cast_add, Nat.cast_one, Int.cast_add, Int.cast_natCast,
                Int.cast_one] using hlt.le
            calc ∑ j ∈ Finset.Icc (k₀ - 3).toNat (k₀ + 4).toNat, _
                ≤ ∑ _j ∈ Finset.Icc (k₀ - 3).toNat (k₀ + 4).toNat, (ε / (2 * K_hi)) :=
                  Finset.sum_le_sum hterm
              _ = ((Finset.Icc (k₀ - 3).toNat (k₀ + 4).toNat).card : ℝ) * (ε / (2 * K_hi)) := by
                  simp
              _ ≤ 8 * (ε / (2 * K_hi)) := mul_le_mul_of_nonneg_right hcard (by positivity)
          have hbd1 : (2 : ℝ) ^ ((k₀ : ℝ) * (α - 2)) *
              ‖torusLPBlock χ ϱ k₀ (torusParaproduct χ ϱ (u s) ξ) y‖ ≤
              lpKernelConst χ ϱ ^ 2 * (2 : ℝ) ^ (5 * |α - 2|) * (C_rep * M) * 8 *
                (ε / (2 * K_hi)) := by
            refine hsum.trans ((mul_le_mul_of_nonneg_left hS (by positivity)).trans_eq (by ring))
          calc ‖torusLPBlock χ ϱ k₀ (torusParaproduct χ ϱ (u s) ξ) y‖
              = (2 : ℝ) ^ (-(k₀ : ℝ) * (α - 2)) * ((2 : ℝ) ^ ((k₀ : ℝ) * (α - 2)) *
                  ‖torusLPBlock χ ϱ k₀ (torusParaproduct χ ϱ (u s) ξ) y‖) := by
                rw [← mul_assoc, ← Real.rpow_add two_pos,
                  show -(k₀ : ℝ) * (α - 2) + (k₀ : ℝ) * (α - 2) = 0 by ring,
                  Real.rpow_zero, one_mul]
            _ ≤ (2 : ℝ) ^ (-(k₀ : ℝ) * (α - 2)) *
                  (lpKernelConst χ ϱ ^ 2 * (2 : ℝ) ^ (5 * |α - 2|) * (C_rep * M) * 8 *
                    (ε / (2 * K_hi))) := mul_le_mul_of_nonneg_left hbd1 (by positivity)
            _ = _ := mul_comm _ _
        calc ‖torusLPBlock χ ϱ k₀ (torusHeatSemigroup (t - s) (torusParaproduct χ ϱ (u s) ξ)) x‖
            ≤ C_h * Real.exp (-(a * (t - s))) *
                ((lpKernelConst χ ϱ ^ 2 * (2 : ℝ) ^ (5 * |α - 2|) * (C_rep * M) * 8 *
                  (ε / (2 * K_hi))) * (2 : ℝ) ^ (-(k₀ : ℝ) * (α - 2))) :=
              h1.trans (mul_le_mul_of_nonneg_left hsup_le (by positivity))
          _ = _ := by ring
      have h2eq : (2 : ℝ) ^ (-(k₀ : ℝ) * (α - 2)) * ((2 : ℝ) ^ (2 * k₀))⁻¹ =
          (2 : ℝ) ^ (-(k₀ : ℝ) * α) := by
        rw [← zpow_neg, ← Real.rpow_intCast, ← Real.rpow_add two_pos]
        congr 1; push_cast; ring
      have hfac_le : C_h * (2 / Real.pi ^ 2) *
          (lpKernelConst χ ϱ ^ 2 * (2 : ℝ) ^ (5 * |α - 2|) * (C_rep * M) * 8) *
          (ε / (2 * K_hi)) ≤ ε / 2 := by
        have hle : C_h * (2 / Real.pi ^ 2) *
            (lpKernelConst χ ϱ ^ 2 * (2 : ℝ) ^ (5 * |α - 2|) * (C_rep * M) * 8) ≤ K_hi := by
          dsimp only [K_hi]; linarith
        calc _ ≤ K_hi * (ε / (2 * K_hi)) := mul_le_mul_of_nonneg_right hle (by positivity)
          _ = ε / 2 := by field_simp [hK_hi.ne']
      calc ‖∫ s in Set.Ioc 0 t,
              torusLPBlock χ ϱ k₀ (torusHeatSemigroup (t - s) (torusParaproduct χ ϱ (u s) ξ)) x‖
          ≤ ∫ s in Set.Ioc 0 t,
              ‖torusLPBlock χ ϱ k₀ (torusHeatSemigroup (t - s) (torusParaproduct χ ϱ (u s) ξ)) x‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ s in Set.Ioc 0 t,
              (C_h * (lpKernelConst χ ϱ ^ 2 * (2 : ℝ) ^ (5 * |α - 2|) * (C_rep * M) * 8 *
                (ε / (2 * K_hi))) * (2 : ℝ) ^ (-(k₀ : ℝ) * (α - 2))) *
                Real.exp (-(a * (t - s))) :=
            setIntegral_mono_on hint_x.norm (hexp_int.const_mul _) measurableSet_Ioc hdom
        _ = (C_h * (lpKernelConst χ ϱ ^ 2 * (2 : ℝ) ^ (5 * |α - 2|) * (C_rep * M) * 8 *
              (ε / (2 * K_hi))) * (2 : ℝ) ^ (-(k₀ : ℝ) * (α - 2))) *
              ∫ s in Set.Ioc 0 t, Real.exp (-(a * (t - s))) := integral_const_mul _ _
        _ ≤ (C_h * (lpKernelConst χ ϱ ^ 2 * (2 : ℝ) ^ (5 * |α - 2|) * (C_rep * M) * 8 *
              (ε / (2 * K_hi))) * (2 : ℝ) ^ (-(k₀ : ℝ) * (α - 2))) * (1 / a) :=
            mul_le_mul_of_nonneg_left
              ((integral_exp_neg_sub_le ha ht_pos.le).trans (min_le_right _ _)) (by positivity)
        _ = (C_h * (2 / Real.pi ^ 2) *
              (lpKernelConst χ ϱ ^ 2 * (2 : ℝ) ^ (5 * |α - 2|) * (C_rep * M) * 8) *
              (ε / (2 * K_hi))) * ((2 : ℝ) ^ (-(k₀ : ℝ) * (α - 2)) * ((2 : ℝ) ^ (2 * k₀))⁻¹) := by
            dsimp only [a]; field_simp [Real.pi_ne_zero]
        _ ≤ (ε / 2) * (2 : ℝ) ^ (-(k₀ : ℝ) * α) := by
            rw [h2eq]; exact mul_le_mul_of_nonneg_right hfac_le (by positivity)
    · -- Low block `-1 ≤ k₀ < J`: bounded by `t * K_lo * 2^{-k₀ α}`
      push Not at hkJ
      have hk_le : (k₀ : ℝ) ≤ (J : ℝ) := by exact_mod_cast hkJ.le
      have h2_le : (2 : ℝ) ^ (-(k₀ : ℝ) * (α - 2)) ≤
          (2 : ℝ) ^ (2 * (J : ℝ)) * (2 : ℝ) ^ (-(k₀ : ℝ) * α) := by
        rw [← Real.rpow_add two_pos]
        exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      have hdom : ∀ s ∈ Set.Ioc 0 t,
          ‖torusLPBlock χ ϱ k₀ (torusHeatSemigroup (t - s) (torusParaproduct χ ϱ (u s) ξ)) x‖ ≤
            (C_h * C_p * M * torusBesovNorm χ ϱ (α - 2) ξ * (2 : ℝ) ^ (2 * (J : ℝ))) *
              (2 : ℝ) ^ (-(k₀ : ℝ) * α) := fun s hs ↦ by
        have hsT : s ∈ Set.Ioc 0 T := ⟨hs.1, hs.2.trans htT⟩
        have hp := hPara (hu s hsT).1 hξ
        have hsup := (torusLPBlockSupNorm_le_iff χ ϱ k₀ (torusParaproduct χ ϱ (u s) ξ)).mpr
          (hp.1.norm_torusLPBlock_le hk₀)
        have hbase : ‖torusLPBlock χ ϱ k₀
            (torusHeatSemigroup (t - s) (torusParaproduct χ ϱ (u s) ξ)) x‖ ≤
            C_h * torusLPBlockSupNorm χ ϱ k₀ (torusParaproduct χ ϱ (u s) ξ) := by
          rcases eq_or_lt_of_le hk₀ with rfl | hkgt
          · exact (hHeat hLP (sub_nonneg.mpr hs.2) _ x).1
          · have h1 := (hHeat hLP (sub_nonneg.mpr hs.2)
              (torusParaproduct χ ϱ (u s) ξ) x).2 (j := k₀) (by omega)
            have hexp1 : Real.exp (-(Real.pi ^ 2 / 2) * (2 : ℝ) ^ (2 * k₀) * (t - s)) ≤ 1 :=
              Real.exp_le_one_iff.mpr (by
                have : 0 ≤ (Real.pi ^ 2 / 2) * (2 : ℝ) ^ (2 * k₀) * (t - s) :=
                  mul_nonneg (by positivity) (sub_nonneg.mpr hs.2)
                linarith)
            exact h1.trans (by
              calc C_h * Real.exp (-(Real.pi ^ 2 / 2) * (2 : ℝ) ^ (2 * k₀) * (t - s)) *
                    torusLPBlockSupNorm χ ϱ k₀ (torusParaproduct χ ϱ (u s) ξ)
                  ≤ C_h * 1 * torusLPBlockSupNorm χ ϱ k₀ (torusParaproduct χ ϱ (u s) ξ) :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp1 hC_h.le)
                      (torusLPBlockSupNorm_nonneg _ _ _ _)
                _ = C_h * torusLPBlockSupNorm χ ϱ k₀ (torusParaproduct χ ϱ (u s) ξ) := by ring)
        have hp_bd : torusBesovNorm χ ϱ (α - 2) (torusParaproduct χ ϱ (u s) ξ) ≤
            C_p * M * torusBesovNorm χ ϱ (α - 2) ξ :=
          hp.2.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hu s hsT).2 hC_p.le)
            (torusBesovNorm_nonneg _ _ _ _))
        calc ‖torusLPBlock χ ϱ k₀ (torusHeatSemigroup (t - s) (torusParaproduct χ ϱ (u s) ξ)) x‖
            ≤ C_h * ((C_p * M * torusBesovNorm χ ϱ (α - 2) ξ) *
                ((2 : ℝ) ^ (2 * (J : ℝ)) * (2 : ℝ) ^ (-(k₀ : ℝ) * α))) :=
              hbase.trans (mul_le_mul_of_nonneg_left
                (hsup.trans (mul_le_mul hp_bd h2_le (by positivity)
                  (mul_nonneg (mul_nonneg hC_p.le hM) (torusBesovNorm_nonneg _ _ _ _)))) hC_h.le)
          _ = _ := by ring
      have hfac_le : t * (C_h * C_p * M * torusBesovNorm χ ϱ (α - 2) ξ *
          (2 : ℝ) ^ (2 * (J : ℝ))) ≤ ε / 2 := by
        have hle : C_h * C_p * M * torusBesovNorm χ ϱ (α - 2) ξ *
            (2 : ℝ) ^ (2 * (J : ℝ)) ≤ K_lo := by dsimp only [K_lo]; linarith
        calc t * (C_h * C_p * M * torusBesovNorm χ ϱ (α - 2) ξ * (2 : ℝ) ^ (2 * (J : ℝ)))
            ≤ (ε / (2 * K_lo)) * K_lo := mul_le_mul ht_lo.le hle
              (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC_h.le hC_p.le) hM)
                (torusBesovNorm_nonneg _ _ _ _)) (by positivity)) (by positivity)
          _ = ε / 2 := by field_simp [hK_lo.ne']
      calc ‖∫ s in Set.Ioc 0 t,
              torusLPBlock χ ϱ k₀ (torusHeatSemigroup (t - s) (torusParaproduct χ ϱ (u s) ξ)) x‖
          ≤ ∫ s in Set.Ioc 0 t,
              ‖torusLPBlock χ ϱ k₀ (torusHeatSemigroup (t - s) (torusParaproduct χ ϱ (u s) ξ)) x‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _s in Set.Ioc 0 t,
              (C_h * C_p * M * torusBesovNorm χ ϱ (α - 2) ξ * (2 : ℝ) ^ (2 * (J : ℝ))) *
                (2 : ℝ) ^ (-(k₀ : ℝ) * α) :=
            setIntegral_mono_on hint_x.norm
              (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc hdom
        _ = (t * (C_h * C_p * M * torusBesovNorm χ ϱ (α - 2) ξ * (2 : ℝ) ^ (2 * (J : ℝ)))) *
              (2 : ℝ) ^ (-(k₀ : ℝ) * α) := by
            simp [max_eq_left ht_pos.le]; ring
        _ ≤ (ε / 2) * (2 : ℝ) ^ (-(k₀ : ℝ) * α) :=
            mul_le_mul_of_nonneg_right hfac_le (by positivity)
  have hnorm_le : torusBesovNorm χ ϱ α
      (torusDuhamelIntegral (fun s ↦ torusParaproduct χ ϱ (u s) ξ) t) ≤ ε / 2 :=
    torusBesovNorm_le_of_bound hpt
  linarith

end DuhamelContinuity

end ProbabilityTheory

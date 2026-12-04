module

public import PaperLib.Dynamics.NilfactorGowers.AnisoGaussVariation
public import PaperLib.Dynamics.NilfactorGowers.ArcParams
public import PaperLib.Dynamics.NilfactorGowers.ContBandLimit
public import PaperLib.Dynamics.NilfactorGowers.DiscDensity
public import PaperLib.Dynamics.NilfactorGowers.GaussSampling
public import PaperLib.Dynamics.NilfactorGowers.PeriodicSampling
public import PaperLib.Dynamics.NilfactorGowers.ShortStepBounds
public import PaperLib.Dynamics.NilfactorGowers.VarAssembly

import PaperLib.Dynamics.NilfactorGowers.ContPolySquare
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Periodic High-Scale Shell Models and Decay/Summability Helpers

This module provides:
1. Elementary summability and decay helpers for dyadic and short-step error sums
   (`tsum_nat_rpow_neg_tail_le`, `exists_two_pow_mul_tsum_shortCutoff_le`,
   `rpow_neg_le_of_le_activeShell`, `exists_poly_mul_two_pow_neg_le`).
2. Monotone convergence and $\ell^2$ variation reductions on counting measure
   (`eLpNorm_tsum_sq_le_of_fin_sq`, `eLpNorm_rVar_two_le_two_tsum_sq`).
3. Periodized high-scale $\ell^p$ oscillation, jump-counting, and short-step level bounds for
   `periodize Q (contPolyMult d N * smoothBump d r)` applied to any $\ell^1(\mathbb{Z}^d)$ input.
-/

@[expose] public section

open MeasureTheory Set Filter Real
open MeasureTheory.IonescuWainger MeasureTheory.ContinuousPolyVar
  MeasureTheory.GaussSampling MeasureTheory.ContPolyCurve
  MeasureTheory.DiscDensity MeasureTheory.ShortStepBounds
  MeasureTheory.VarAssembly MeasureTheory.ArcParams
  MeasureTheory.MajorArcApprox PaperLib.Dynamics.NilfactorGowers
open scoped ENNReal NNReal BigOperators

namespace MeasureTheory.PeriodicShellModel

/-! ### 1. Elementary Decay and Summability Helpers -/

private lemma partial_sum_inv_sq_le (N : ℕ) :
    ∑ k ∈ Finset.range N, (if 1 ≤ k then ((k : ℝ) ^ (2 : ℝ))⁻¹ else 0) ≤ 2 := by
  have htele : ∀ m : ℕ,
      ∑ k ∈ Finset.Ico 2 (m + 2), (((k : ℝ) ^ (2 : ℝ))⁻¹) ≤ 1 - ((m + 1 : ℕ) : ℝ)⁻¹ := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show m + 1 + 2 = (m + 2) + 1 by omega,
        Finset.sum_Ico_succ_top (by omega : 2 ≤ m + 2)]
      have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hm2 : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
      have hterm : (((m + 2 : ℕ) : ℝ) ^ (2 : ℝ))⁻¹ ≤
          ((m + 1 : ℕ) : ℝ)⁻¹ - ((m + 2 : ℕ) : ℝ)⁻¹ := by
        rw [Real.rpow_two]
        have hdiff : ((m + 1 : ℕ) : ℝ)⁻¹ - ((m + 2 : ℕ) : ℝ)⁻¹ =
            (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ))⁻¹ := by
          field_simp [hm1.ne', hm2.ne']
          push_cast; ring
        rw [hdiff]
        refine inv_anti₀ (mul_pos hm1 hm2) ?_
        have hle : ((m + 1 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
        nlinarith
      linarith
  rcases le_or_gt N 2 with hN2 | hN2
  · calc ∑ k ∈ Finset.range N, (if 1 ≤ k then ((k : ℝ) ^ (2 : ℝ))⁻¹ else 0)
        ≤ ∑ k ∈ Finset.range 2, (if 1 ≤ k then ((k : ℝ) ^ (2 : ℝ))⁻¹ else 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN2) fun _ _ _ ↦ by
            split_ifs <;> positivity
      _ ≤ 2 := by norm_num [Finset.sum_range_succ]
  · have hsplit : Finset.range N = Finset.range 2 ∪ Finset.Ico 2 N := by
      ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun k h1 h2 ↦ by
      simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega)]
    have hlow : ∑ k ∈ Finset.range 2, (if 1 ≤ k then ((k : ℝ) ^ (2 : ℝ))⁻¹ else 0) = 1 := by
      norm_num [Finset.sum_range_succ]
    have hhi : ∑ k ∈ Finset.Ico 2 N, (if 1 ≤ k then ((k : ℝ) ^ (2 : ℝ))⁻¹ else 0) =
        ∑ k ∈ Finset.Ico 2 ((N - 2) + 2), (((k : ℝ) ^ (2 : ℝ))⁻¹) := by
      rw [show (N - 2) + 2 = N by omega]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk2 : 2 ≤ k := (Finset.mem_Ico.mp hk).1
      simp only [show 1 ≤ k by omega, ↓reduceIte]
    rw [hlow, hhi]
    have hbound := htele (N - 2)
    have hpos : (0 : ℝ) ≤ ((N - 2 + 1 : ℕ) : ℝ)⁻¹ := by positivity
    linarith

private lemma summable_nat_inv_sq :
    Summable fun k : ℕ ↦ if 1 ≤ k then ((k : ℝ) ^ (2 : ℝ))⁻¹ else 0 := by
  refine summable_of_sum_range_le (c := 2) (fun k ↦ by split_ifs <;> positivity)
    partial_sum_inv_sq_le

private lemma tsum_nat_inv_sq_le_two :
    ∑' k : ℕ, (if 1 ≤ k then ((k : ℝ) ^ (2 : ℝ))⁻¹ else 0) ≤ 2 :=
  summable_nat_inv_sq.tsum_le_of_sum_range_le partial_sum_inv_sq_le

/-- Tail summability and explicit bound for $\sum_{k \ge K_0} k^{-B}$ when $K_0 \ge 1$, $B \ge 2$.
-/
theorem tsum_nat_rpow_neg_tail_le {K₀ : ℕ} (hK₀ : 1 ≤ K₀) {B : ℝ} (hB : 2 ≤ B) :
    Summable (fun k : ℕ ↦ if K₀ ≤ k then (k : ℝ) ^ (-B) else 0) ∧
      ∑' k : ℕ, (if K₀ ≤ k then (k : ℝ) ^ (-B) else 0) ≤ 2 * (K₀ : ℝ) ^ (-(B - 2)) := by
  have hK₀_pos : (0 : ℝ) < (K₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hle : ∀ k : ℕ, (if K₀ ≤ k then (k : ℝ) ^ (-B) else 0) ≤
      (K₀ : ℝ) ^ (-(B - 2)) * (if 1 ≤ k then ((k : ℝ) ^ (2 : ℝ))⁻¹ else 0) := fun k ↦ by
    split_ifs with h1 h2
    · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hK_le_k : (K₀ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr h1
      rw [show -B = -(B - 2) + (-2) by ring, Real.rpow_add hk_pos,
        show (k : ℝ) ^ (-2 : ℝ) = ((k : ℝ) ^ (2 : ℝ))⁻¹ from Real.rpow_neg hk_pos.le 2]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hK₀_pos hK_le_k (z := -(B - 2)) (by linarith)) (by positivity)
    · omega
    · positivity
    · positivity
  have hsumm : Summable fun k : ℕ ↦ if K₀ ≤ k then (k : ℝ) ^ (-B) else 0 :=
    (summable_nat_inv_sq.mul_left _).of_nonneg_of_le (fun k ↦ by split_ifs <;> positivity) hle
  refine ⟨hsumm, ?_⟩
  calc ∑' k : ℕ, (if K₀ ≤ k then (k : ℝ) ^ (-B) else 0)
      ≤ ∑' k : ℕ, (K₀ : ℝ) ^ (-(B - 2)) * (if 1 ≤ k then ((k : ℝ) ^ (2 : ℝ))⁻¹ else 0) :=
        hsumm.tsum_le_tsum hle (summable_nat_inv_sq.mul_left _)
    _ = (K₀ : ℝ) ^ (-(B - 2)) * ∑' k : ℕ, (if 1 ≤ k then ((k : ℝ) ^ (2 : ℝ))⁻¹ else 0) :=
        tsum_mul_left
    _ ≤ (K₀ : ℝ) ^ (-(B - 2)) * 2 :=
        mul_le_mul_of_nonneg_left tsum_nat_inv_sq_le_two (by positivity)
    _ = 2 * (K₀ : ℝ) ^ (-(B - 2)) := mul_comm _ _

/-- Exponential decay in the short-step level $l$ for the weighted error tail
$2 \cdot 2^l \sum_{k \ge \mathrm{shortCutoff}(p, l)} k^{-(2 + 8 / \mathrm{shortStepExp}(p))}$. -/
theorem exists_two_pow_mul_tsum_shortCutoff_le {p : ℝ≥0∞} (hp : 1 < p) (hpt : p ≠ ⊤) :
    ∃ C : ℝ, 0 < C ∧ ∀ l : ℕ,
      2 * (2 : ℝ) ^ l *
        (∑' k : ℕ, if shortCutoff p l ≤ k then
          (k : ℝ) ^ (-(2 + 8 / shortStepExp p)) else 0) ≤
        C * (2 : ℝ) ^ (-(l : ℝ)) := by
  have hesp : 0 < shortStepExp p := shortStepExp_pos hp hpt
  let E : ℝ := 8 / shortStepExp p
  have hE : 0 < E := by dsimp only [E]; positivity
  let C : ℝ := 4 * (2 : ℝ) ^ E
  refine ⟨C, by positivity, fun l ↦ ?_⟩
  have hcut1 : 1 ≤ shortCutoff p l := by have := two_le_shortCutoff p l; omega
  have hcut_pos : (0 : ℝ) < (shortCutoff p l : ℝ) := Nat.cast_pos.mpr hcut1
  have htail := (tsum_nat_rpow_neg_tail_le hcut1 (B := 2 + E) (by linarith)).2
  have hsub : 2 + E - 2 = E := by ring
  rw [hsub] at htail
  have hcut_lb : (1 / 2 : ℝ) * (2 : ℝ) ^ (shortStepExp p * (l : ℝ) / 4) ≤
      (shortCutoff p l : ℝ) := by
    have h := rpow_le_two_mul_of_shortCutoff_le (p := p) (l := l) (k := shortCutoff p l) le_rfl
    linarith
  have hrpow_le : (shortCutoff p l : ℝ) ^ (-E) ≤ (2 : ℝ) ^ E * (2 : ℝ) ^ (-2 * (l : ℝ)) := by
    calc (shortCutoff p l : ℝ) ^ (-E)
        ≤ ((1 / 2 : ℝ) * (2 : ℝ) ^ (shortStepExp p * (l : ℝ) / 4)) ^ (-E) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hcut_lb (by linarith)
      _ = (1 / 2 : ℝ) ^ (-E) * ((2 : ℝ) ^ (shortStepExp p * (l : ℝ) / 4)) ^ (-E) :=
          Real.mul_rpow (by positivity) (by positivity)
      _ = (2 : ℝ) ^ E * (2 : ℝ) ^ (-2 * (l : ℝ)) := by
          have h1 : (1 / 2 : ℝ) ^ (-E) = (2 : ℝ) ^ E := by
            rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
          have h2 : ((2 : ℝ) ^ (shortStepExp p * (l : ℝ) / 4)) ^ (-E) =
              (2 : ℝ) ^ (-2 * (l : ℝ)) := by
            rw [← Real.rpow_mul zero_le_two]
            congr 1; dsimp only [E]; field_simp [hesp.ne']; ring
          rw [h1, h2]
  calc 2 * (2 : ℝ) ^ l *
          (∑' k : ℕ, if shortCutoff p l ≤ k then (k : ℝ) ^ (-(2 + E)) else 0)
      ≤ 2 * (2 : ℝ) ^ l * (2 * (shortCutoff p l : ℝ) ^ (-E)) :=
        mul_le_mul_of_nonneg_left htail (by positivity)
    _ ≤ 2 * (2 : ℝ) ^ l * (2 * ((2 : ℝ) ^ E * (2 : ℝ) ^ (-2 * (l : ℝ)))) := by gcongr
    _ = C * ((2 : ℝ) ^ (l : ℝ) * (2 : ℝ) ^ (-2 * (l : ℝ))) := by
        dsimp only [C]; rw [Real.rpow_natCast]; ring
    _ = C * (2 : ℝ) ^ (-(l : ℝ)) := by
        rw [← Real.rpow_add zero_lt_two]; congr 2; ring

/-- Converts polynomial decay $k^{-B}$ on active shell $s \le \mathrm{activeShell}(M, k)$ into
exponential decay in $s$. -/
theorem rpow_neg_le_of_le_activeShell {M s k : ℕ} (hM : 1 ≤ M) (hk : 2 ≤ k)
    (hs : s ≤ activeShell M k) {B : ℝ} (hB : 0 < B) :
    (k : ℝ) ^ (-B) ≤
      (3 * (2 : ℝ) ^ M) ^ (B / (M : ℝ)) * (2 : ℝ) ^ (-(B / (M : ℝ)) * (s : ℝ)) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 := pow_two_rpow_le_of_le_activeShell (M := M) (s := s) (k := k) (ρ := 1)
    zero_lt_one le_rfl hs
  simp only [Real.rpow_one, mul_one, Real.rpow_natCast] at h1
  have hlog1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hk1 : (k + 1 : ℝ) ≤ 2 * (k : ℝ) := by
    have : (2 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk; linarith
  have hbase : (k + 1 : ℝ) * Real.log 2 ≤ 2 * (k : ℝ) := by
    calc (k + 1 : ℝ) * Real.log 2 ≤ (k + 1 : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hlog1 (by positivity)
      _ ≤ 2 * (k : ℝ) := by linarith
  have h2s_le : ((2 ^ s : ℕ) : ℝ) ≤ (3 * (2 : ℝ) ^ M) * (k : ℝ) ^ M := by
    have hpow : ((k + 1 : ℝ) * Real.log 2) ^ M ≤ (2 : ℝ) ^ M * (k : ℝ) ^ M := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hbase M
    have h1le : (1 : ℝ) ≤ (2 : ℝ) ^ M * (k : ℝ) ^ M := by
      have h2m : (1 : ℝ) ≤ (2 : ℝ) ^ M := one_le_pow₀ (by norm_num)
      have hkm : (1 : ℝ) ≤ (k : ℝ) ^ M := one_le_pow₀ (by exact_mod_cast (show 1 ≤ k by omega))
      nlinarith
    linarith
  have hkM_le : (k : ℝ) ^ (-(M : ℝ)) ≤ (3 * (2 : ℝ) ^ M) * (2 : ℝ) ^ (-(s : ℝ)) := by
    rw [Real.rpow_neg hkpos.le, Real.rpow_natCast, Real.rpow_neg zero_le_two, Real.rpow_natCast]
    have h2sp : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
    have hkMp : (0 : ℝ) < (k : ℝ) ^ M := by positivity
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hkMp h2sp, one_mul]
    simpa [Nat.cast_pow, Nat.cast_ofNat] using h2s_le
  have hBM : 0 < B / (M : ℝ) := div_pos hB hMpos
  have hpow_bm := Real.rpow_le_rpow (by positivity) hkM_le hBM.le
  rw [← Real.rpow_mul hkpos.le,
    show -(M : ℝ) * (B / (M : ℝ)) = -B by field_simp [hMpos.ne'],
    Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul zero_le_two,
    show -(s : ℝ) * (B / (M : ℝ)) = -(B / (M : ℝ)) * (s : ℝ) by ring] at hpow_bm
  exact hpow_bm

/-- Polynomial growth $(s + 1)^D$ is absorbed by any exponential decay $2^{-\alpha s}$
($\alpha > 0$). -/
theorem exists_poly_mul_two_pow_neg_le {α : ℝ} (hα : 0 < α) (D : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℕ, ((s + 1 : ℝ) ^ D) * (2 : ℝ) ^ (-α * (s : ℝ)) ≤ C := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let c : ℝ := α * Real.log 2
  have hc : 0 < c := mul_pos hα hlog2
  let C : ℝ := (D.factorial : ℝ) * Real.exp c / c ^ D
  refine ⟨C, by positivity, fun s ↦ ?_⟩
  have hfac : ((c * (s + 1 : ℝ)) ^ D) / (D.factorial : ℝ) ≤ Real.exp (c * (s + 1 : ℝ)) :=
    Real.pow_div_factorial_le_exp (c * (s + 1 : ℝ)) (by positivity) D
  have hpow_exp : (2 : ℝ) ^ (-α * (s : ℝ)) = Real.exp (-c * (s : ℝ)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1; dsimp only [c]; ring
  rw [hpow_exp]
  have h1 : (s + 1 : ℝ) ^ D ≤ (D.factorial : ℝ) / c ^ D * Real.exp (c * (s + 1 : ℝ)) := by
    rw [mul_pow] at hfac
    have hfacp : (0 : ℝ) < (D.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos D)
    have hcDp : (0 : ℝ) < c ^ D := pow_pos hc D
    rw [div_le_iff₀ hfacp] at hfac
    rw [div_mul_eq_mul_div, le_div_iff₀ hcDp]
    nlinarith
  calc (s + 1 : ℝ) ^ D * Real.exp (-c * (s : ℝ))
      ≤ ((D.factorial : ℝ) / c ^ D * Real.exp (c * (s + 1 : ℝ))) * Real.exp (-c * (s : ℝ)) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (D.factorial : ℝ) / c ^ D * Real.exp (c * (s + 1 : ℝ) + -c * (s : ℝ)) := by
        rw [mul_assoc, ← Real.exp_add]
    _ = C := by
        rw [show c * (s + 1 : ℝ) + -c * (s : ℝ) = c by ring]
        dsimp only [C]; ring

/-! ### 2. Monotone Convergence and $\ell^2$ Variation Reductions -/

private lemma ennreal_rpow_le_of_le_rpow_inv {a b : ℝ≥0∞} {r : ℝ} (hr : 0 < r)
    (h : a ≤ b ^ r⁻¹) : a ^ r ≤ b := by
  calc a ^ r ≤ (b ^ r⁻¹) ^ r := ENNReal.rpow_le_rpow h hr.le
    _ = b := by rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hr.ne', ENNReal.rpow_one]

private lemma iSup_rpow_eq_rpow_iSup {f : ℕ → ℝ≥0∞} {r : ℝ} (hr : 0 < r) :
    (⨆ K : ℕ, f K) ^ r = ⨆ K : ℕ, (f K) ^ r := by
  apply le_antisymm
  · refine ennreal_rpow_le_of_le_rpow_inv hr (iSup_le fun K ↦ ?_)
    have hpow := ENNReal.rpow_le_rpow (le_iSup (fun K ↦ (f K) ^ r) K) (inv_nonneg.mpr hr.le)
    rwa [← ENNReal.rpow_mul, mul_inv_cancel₀ hr.ne', ENNReal.rpow_one] at hpow
  · exact iSup_le fun K ↦ ENNReal.rpow_le_rpow (le_iSup f K) hr.le

/-- Monotone convergence for $\ell^p(\alpha, \ell^2(\mathbb{N}))$ norms from finite partial
square-function bounds. -/
theorem eLpNorm_tsum_sq_le_of_fin_sq {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤)
    (g : ℕ → α → ℂ) {B : ℝ≥0∞}
    (hfin : ∀ K : ℕ, eLpNorm (fun x : α ↦ Real.sqrt (∑ k ∈ Finset.range K, ‖g k x‖ ^ 2))
      p Measure.count ≤ B) :
    eLpNorm (fun x : α ↦ (∑' k : ℕ, ENNReal.ofReal ‖g k x‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ))
      p Measure.count ≤ B := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp).ne'
  have hpr0 : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  let u : ℕ → α → ℝ≥0∞ := fun K x ↦
    (∑ k ∈ Finset.range K, ENNReal.ofReal ‖g k x‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
  have hu_eq : ∀ K x, u K x = ‖Real.sqrt (∑ k ∈ Finset.range K, ‖g k x‖ ^ 2)‖ₑ := fun K x ↦ by
    dsimp only [u]
    rw [← ofReal_norm, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
      ← ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by norm_num),
      ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two]
  have hu_mono : Monotone fun K x ↦ (u K x) ^ p.toReal := fun K₁ K₂ hle x ↦
    ENNReal.rpow_le_rpow (ENNReal.rpow_le_rpow
      (Finset.sum_le_sum_of_subset (Finset.range_mono hle)) (by norm_num)) hpr0.le
  have hsup : ∀ x : α,
      ((∑' k : ℕ, ENNReal.ofReal ‖g k x‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ p.toReal =
        ⨆ K : ℕ, (u K x) ^ p.toReal := fun x ↦ by
    rw [ENNReal.tsum_eq_iSup_nat, iSup_rpow_eq_rpow_iSup (by norm_num : (0 : ℝ) < 1 / 2),
      iSup_rpow_eq_rpow_iSup hpr0]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt
    (measurable_of_countable _).aestronglyMeasurable]
  simp_rw [eNorm_eq_self, hsup]
  rw [MeasureTheory.lintegral_iSup (fun K ↦ (measurable_of_countable _)) hu_mono]
  refine ennreal_rpow_le_of_le_rpow_inv (by positivity : (0 : ℝ) < 1 / p.toReal)
    (iSup_le fun K ↦ ?_)
  have hK := hfin K
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt
    (measurable_of_countable _).aestronglyMeasurable] at hK
  simp_rw [← hu_eq K] at hK
  have hK' := ENNReal.rpow_le_rpow hK (by positivity : (0 : ℝ) ≤ (1 / p.toReal)⁻¹)
  rwa [← ENNReal.rpow_mul, mul_inv_cancel₀ (by positivity), ENNReal.rpow_one] at hK'

/-- Pointwise bound of the $2$-variation seminorm by $2$ times the $\ell^2$ norm over `Idx`. -/
theorem rVariationSeminorm_two_le_two_tsum_sq (Idx : Set ℕ) (a : ℕ → ℂ) :
    rVariationSeminorm Idx 2 a ≤
      2 * (∑' k : ℕ, Idx.indicator (fun k ↦ ENNReal.ofReal ‖a k‖ ^ (2 : ℝ)) k) ^ (1 / 2 : ℝ) := by
  rw [rVariationSeminorm_def]
  refine iSup_le fun K ↦ iSup_le fun _ ↦ iSup_le fun s ↦ iSup_le fun hs ↦ iSup_le fun hmem ↦ ?_
  have hterm : ∀ j : Fin K,
      ENNReal.ofReal ‖a (s j.succ) - a (s j.castSucc)‖ ^ (2 : ℝ) ≤
        2 * ENNReal.ofReal ‖a (s j.succ)‖ ^ (2 : ℝ) +
          2 * ENNReal.ofReal ‖a (s j.castSucc)‖ ^ (2 : ℝ) := fun j ↦ by
    have hr : ‖a (s j.succ) - a (s j.castSucc)‖ ^ 2 ≤
        2 * ‖a (s j.succ)‖ ^ 2 + 2 * ‖a (s j.castSucc)‖ ^ 2 := by
      have htri : ‖a (s j.succ) - a (s j.castSucc)‖ ≤ ‖a (s j.succ)‖ + ‖a (s j.castSucc)‖ :=
        norm_sub_le _ _
      nlinarith [sq_nonneg (‖a (s j.succ)‖ - ‖a (s j.castSucc)‖),
        norm_nonneg (a (s j.succ) - a (s j.castSucc)),
        norm_nonneg (a (s j.succ)), norm_nonneg (a (s j.castSucc))]
    have h1 := ENNReal.ofReal_le_ofReal hr
    rw [← Real.rpow_two, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_ofNat, ← Real.rpow_two, ← Real.rpow_two,
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)] at h1
    exact h1
  have hsum_inj : ∀ (f : Fin K → ℕ), Function.Injective f → (∀ j, f j ∈ Idx) →
      ∑ j : Fin K, ENNReal.ofReal ‖a (f j)‖ ^ (2 : ℝ) ≤
        ∑' k : ℕ, Idx.indicator (fun k ↦ ENNReal.ofReal ‖a k‖ ^ (2 : ℝ)) k := fun f hf hfmem ↦ by
    have heq : ∑ j : Fin K, ENNReal.ofReal ‖a (f j)‖ ^ (2 : ℝ) =
        ∑ k ∈ Finset.univ.image f, Idx.indicator (fun k ↦ ENNReal.ofReal ‖a k‖ ^ (2 : ℝ)) k := by
      rw [Finset.sum_image fun x _ y _ h ↦ hf h]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Set.indicator_of_mem (hfmem j)]
    rw [heq]
    exact sum_le_tsum _
  have h1 := hsum_inj (fun j : Fin K ↦ s j.succ)
    (fun i j h ↦ Fin.succ_injective K (hs.injective h)) (fun j ↦ hmem j.succ)
  have h2 := hsum_inj (fun j : Fin K ↦ s j.castSucc)
    (fun i j h ↦ Fin.castSucc_injective K (hs.injective h)) (fun j ↦ hmem j.castSucc)
  have hsum : ∑ j : Fin K, ENNReal.ofReal ‖a (s j.succ) - a (s j.castSucc)‖ ^ (2 : ℝ) ≤
      4 * ∑' k : ℕ, Idx.indicator (fun k ↦ ENNReal.ofReal ‖a k‖ ^ (2 : ℝ)) k := by
    calc ∑ j : Fin K, ENNReal.ofReal ‖a (s j.succ) - a (s j.castSucc)‖ ^ (2 : ℝ)
        ≤ ∑ j : Fin K, (2 * ENNReal.ofReal ‖a (s j.succ)‖ ^ (2 : ℝ) +
            2 * ENNReal.ofReal ‖a (s j.castSucc)‖ ^ (2 : ℝ)) :=
          Finset.sum_le_sum fun j _ ↦ hterm j
      _ = 2 * (∑ j : Fin K, ENNReal.ofReal ‖a (s j.succ)‖ ^ (2 : ℝ)) +
            2 * (∑ j : Fin K, ENNReal.ofReal ‖a (s j.castSucc)‖ ^ (2 : ℝ)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 2 * (∑' k : ℕ, Idx.indicator (fun k ↦ ENNReal.ofReal ‖a k‖ ^ (2 : ℝ)) k) +
            2 * (∑' k : ℕ, Idx.indicator (fun k ↦ ENNReal.ofReal ‖a k‖ ^ (2 : ℝ)) k) :=
          add_le_add (mul_le_mul_right h1 2) (mul_le_mul_right h2 2)
      _ = 4 * ∑' k : ℕ, Idx.indicator (fun k ↦ ENNReal.ofReal ‖a k‖ ^ (2 : ℝ)) k := by ring
  calc (∑ j : Fin K, ENNReal.ofReal ‖a (s j.succ) - a (s j.castSucc)‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
      ≤ (4 * ∑' k : ℕ, Idx.indicator (fun k ↦ ENNReal.ofReal ‖a k‖ ^ (2 : ℝ)) k) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow hsum (by norm_num)
    _ = 4 ^ (1 / 2 : ℝ) *
          (∑' k : ℕ, Idx.indicator (fun k ↦ ENNReal.ofReal ‖a k‖ ^ (2 : ℝ)) k) ^ (1 / 2 : ℝ) :=
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
    _ = 2 * (∑' k : ℕ, Idx.indicator (fun k ↦ ENNReal.ofReal ‖a k‖ ^ (2 : ℝ)) k) ^ (1 / 2 : ℝ) := by
        congr 1
        rw [show (4 : ℝ≥0∞) = (2 : ℝ≥0∞) ^ (2 : ℝ) by norm_num, ← ENNReal.rpow_mul]
        norm_num

/-- `eLpNorm` bound of `rVariationFunctional Idx 2 A` by $2$ times the $\ell^2$ norm over `Idx`. -/
theorem eLpNorm_rVar_two_le_two_tsum_sq {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤)
    (Idx : Set ℕ) (A : ℕ → α → ℂ) :
    eLpNorm (rVariationFunctional Idx 2 A) p Measure.count ≤
      2 * eLpNorm (fun x : α ↦
        (∑' k : ℕ, Idx.indicator (fun k ↦ ENNReal.ofReal ‖A k x‖ ^ (2 : ℝ)) k) ^ (1 / 2 : ℝ))
        p Measure.count := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp).ne'
  have hmono : eLpNorm (rVariationFunctional Idx 2 A) p Measure.count ≤
      eLpNorm (fun x : α ↦ 2 * (∑' k : ℕ,
        Idx.indicator (fun k ↦ ENNReal.ofReal ‖A k x‖ ^ (2 : ℝ)) k) ^ (1 / 2 : ℝ))
        p Measure.count :=
    eLpNorm_mono_eNorm (measurable_of_countable _).aestronglyMeasurable fun x ↦ by
      rw [eNorm_eq_self, eNorm_eq_self, rVariationFunctional_apply]
      exact rVariationSeminorm_two_le_two_tsum_sq Idx (fun k ↦ A k x)
  have hconst : eLpNorm (fun x : α ↦ 2 * (∑' k : ℕ,
        Idx.indicator (fun k ↦ ENNReal.ofReal ‖A k x‖ ^ (2 : ℝ)) k) ^ (1 / 2 : ℝ))
        p Measure.count =
      2 * eLpNorm (fun x : α ↦ (∑' k : ℕ,
        Idx.indicator (fun k ↦ ENNReal.ofReal ‖A k x‖ ^ (2 : ℝ)) k) ^ (1 / 2 : ℝ))
        p Measure.count := by
    have hpr0 : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt
        (measurable_of_countable _).aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt
        (measurable_of_countable _).aestronglyMeasurable]
    simp_rw [eNorm_eq_self, ENNReal.mul_rpow_of_nonneg _ _ hpr0.le]
    rw [lintegral_const_mul _ (measurable_of_countable _),
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      mul_one_div_cancel hpr0.ne', ENNReal.rpow_one]
  exact hmono.trans_eq hconst

/-! ### 3. Periodized Symbol Helpers and Main Periodic High-Scale Theorems -/

/-- On `unitCube d`, `periodize Q m` for a continuous bounded multiplier `m` supported in
`(-1/2, 1/2)^d` is measurable and bounded. -/
theorem periodize_unitCube_meas_and_bound {d Q : ℕ} (hQ : 0 < Q)
    {m : (Fin d → ℝ) → ℂ} (hmc : Continuous m) {B : ℝ} (_hB : 0 ≤ B) (hmb : ∀ ξ, ‖m ξ‖ ≤ B)
    (hsupp : ∀ ξ : Fin d → ℝ, (∃ i : Fin d, (1 / 2 : ℝ) ≤ |ξ i|) → m ξ = 0) :
    AEStronglyMeasurable (periodize Q m) (volume.restrict (unitCube d)) ∧
      ∃ C : ℝ, ∀ᵐ ξ ∂(volume.restrict (unitCube d)), ‖periodize Q m ξ‖ ≤ C := by
  have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  let L : ℕ := 2 * Q + 2
  let SL : Finset (Fin d → ℤ) :=
    Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(L : ℤ)) (L : ℤ)
  have hmeas_cube : MeasurableSet (unitCube d) := by
    change MeasurableSet (Set.pi Set.univ fun _ : Fin d ↦ Set.Ico (0 : ℝ) 1)
    exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico
  have heq_on : ∀ ξ ∈ unitCube d,
      periodize Q m ξ = ∑ ℓ ∈ SL, m (fun i ↦ ξ i - (ℓ i : ℝ) / (Q : ℝ)) := fun ξ hξ ↦ by
    change (∑' ℓ : Fin d → ℤ, m (fun i ↦ ξ i - (ℓ i : ℝ) / (Q : ℝ))) = _
    refine tsum_eq_sum fun ℓ hℓ ↦ hsupp _ ?_
    have hex : ∃ i : Fin d, ¬(-(L : ℤ) ≤ ℓ i ∧ ℓ i ≤ (L : ℤ)) := by
      by_contra hall; push Not at hall
      exact hℓ (Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr (hall i))
    obtain ⟨i, hi⟩ := hex
    refine ⟨i, ?_⟩
    have hLi : (L : ℤ) + 1 ≤ |ℓ i| := by
      rcases le_or_gt (ℓ i) 0 with hle | hgt
      · rw [abs_of_nonpos hle]; omega
      · rw [abs_of_pos hgt]; omega
    have hL_real : 2 * (Q : ℝ) + 3 ≤ |(ℓ i : ℝ)| := by
      have : ((L : ℤ) + 1 : ℝ) ≤ |(ℓ i : ℝ)| := by exact_mod_cast hLi
      have hLq : ((L : ℤ) + 1 : ℝ) = 2 * (Q : ℝ) + 3 := by dsimp only [L]; push_cast; ring
      linarith
    have hξi : 0 ≤ ξ i ∧ ξ i < 1 := hξ i (Set.mem_univ i)
    have hdiv : 1 + 1 / 2 ≤ |(ℓ i : ℝ) / (Q : ℝ)| := by
      rw [abs_div, abs_of_pos hQpos, le_div_iff₀ hQpos]
      linarith
    have htri : |(ℓ i : ℝ) / (Q : ℝ)| ≤ |ξ i - (ℓ i : ℝ) / (Q : ℝ)| + |ξ i| := by
      have h1 := abs_add_le ((ℓ i : ℝ) / (Q : ℝ) - ξ i) (ξ i)
      rw [sub_add_cancel, abs_sub_comm] at h1; exact h1
    rw [abs_of_nonneg hξi.1] at htri
    linarith
  have hcont : Continuous fun ξ : Fin d → ℝ ↦
      ∑ ℓ ∈ SL, m (fun i ↦ ξ i - (ℓ i : ℝ) / (Q : ℝ)) :=
    continuous_finsetSum SL fun ℓ _ ↦
      hmc.comp (continuous_pi fun i ↦ (continuous_apply i).sub continuous_const)
  refine ⟨hcont.aestronglyMeasurable.congr
      (ae_restrict_of_forall_mem hmeas_cube fun ξ hξ ↦ (heq_on ξ hξ).symm),
    (SL.card : ℝ) * B, ae_restrict_of_forall_mem hmeas_cube fun ξ hξ ↦ ?_⟩
  rw [heq_on ξ hξ]
  calc ‖∑ ℓ ∈ SL, m (fun i ↦ ξ i - (ℓ i : ℝ) / (Q : ℝ))‖
      ≤ ∑ ℓ ∈ SL, ‖m (fun i ↦ ξ i - (ℓ i : ℝ) / (Q : ℝ))‖ := norm_sum_le _ _
    _ ≤ ∑ _ℓ ∈ SL, B := Finset.sum_le_sum fun ℓ _ ↦ hmb _
    _ = (SL.card : ℝ) * B := by simp

/-- Subtraction linearity of `periodize Q` for multipliers supported in `(-1/2, 1/2)^d`. -/
theorem periodize_sub_of_supp {d Q : ℕ} (hQ : 0 < Q) {m₁ m₂ : (Fin d → ℝ) → ℂ}
    (hsupp₁ : ∀ ξ : Fin d → ℝ, (∃ i : Fin d, (1 / 2 : ℝ) ≤ |ξ i|) → m₁ ξ = 0)
    (hsupp₂ : ∀ ξ : Fin d → ℝ, (∃ i : Fin d, (1 / 2 : ℝ) ≤ |ξ i|) → m₂ ξ = 0)
    (ξ : Fin d → ℝ) :
    periodize Q (fun η ↦ m₁ η - m₂ η) ξ = periodize Q m₁ ξ - periodize Q m₂ ξ := by
  have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  have hsum_of : ∀ (m : (Fin d → ℝ) → ℂ),
      (∀ η : Fin d → ℝ, (∃ i : Fin d, (1 / 2 : ℝ) ≤ |η i|) → m η = 0) →
      Summable fun ℓ : Fin d → ℤ ↦ m (fun i ↦ ξ i - (ℓ i : ℝ) / (Q : ℝ)) := by
    intro m hm
    refine summable_of_ne_finset_zero (s := Fintype.piFinset fun i : Fin d ↦
      Finset.Icc (⌈(Q : ℝ) * (ξ i - 1 / 2)⌉ - 1) (⌊(Q : ℝ) * (ξ i + 1 / 2)⌋ + 1)) fun ℓ hℓ ↦ ?_
    by_contra hne
    refine hℓ (Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr ?_)
    have hlt : |ξ i - (ℓ i : ℝ) / (Q : ℝ)| < 1 / 2 := by
      by_contra hge; push Not at hge; exact hne (hm _ ⟨i, hge⟩)
    rw [abs_lt] at hlt
    have hlo : (Q : ℝ) * (ξ i - 1 / 2) < (ℓ i : ℝ) := by
      have : ξ i - 1 / 2 < (ℓ i : ℝ) / (Q : ℝ) := by linarith
      exact (lt_div_iff₀ hQpos).mp this |>.trans_eq' (mul_comm _ _)
    have hhi : (ℓ i : ℝ) < (Q : ℝ) * (ξ i + 1 / 2) := by
      have : (ℓ i : ℝ) / (Q : ℝ) < ξ i + 1 / 2 := by linarith
      exact (div_lt_iff₀ hQpos).mp this |>.trans_eq (mul_comm _ _)
    exact ⟨by have := Int.ceil_le.mpr hlo.le; linarith,
      by have := Int.le_floor.mpr hhi.le; linarith⟩
  change (∑' ℓ : Fin d → ℤ, (m₁ (fun i ↦ ξ i - (ℓ i : ℝ) / (Q : ℝ)) -
      m₂ (fun i ↦ ξ i - (ℓ i : ℝ) / (Q : ℝ)))) =
    (∑' ℓ : Fin d → ℤ, m₁ (fun i ↦ ξ i - (ℓ i : ℝ) / (Q : ℝ))) -
      (∑' ℓ : Fin d → ℤ, m₂ (fun i ↦ ξ i - (ℓ i : ℝ) / (Q : ℝ)))
  exact Summable.tsum_sub (hsum_of m₁ hsupp₁) (hsum_of m₂ hsupp₂)

/-- Uniform high-scale dyadic oscillation and jump-counting $\ell^p$ bounds for the periodized
polynomial model `periodize Q (contPolyMult d (2^k) * smoothBump d r)` applied to any
$\ell^1(\mathbb{Z}^d)$ input $h$. -/
theorem exists_eLpNorm_periodicPoly_dyadic_osc_jump_le {d : ℕ} (hd : 1 ≤ d)
    {p : ℝ≥0∞} (hp : 1 < p) (hpt : p ≠ ⊤) :
    ∃ C : ℝ≥0, ∀ (Q K₀ : ℕ) (r : ℝ), 0 < Q → 0 < r → 2 * r ≤ 1 / (4 * (Q : ℝ)) →
      1 ≤ (2 : ℝ) ^ K₀ * r →
      ∀ h : (Fin d → ℤ) → ℂ, (Summable fun n : Fin d → ℤ ↦ ‖h n‖) →
        (∀ (J : ℕ), 1 ≤ J → ∀ (seq : Fin (J + 1) → ℕ), StrictMono seq → (∀ j, K₀ ≤ seq j) →
          eLpNorm (oscillationFunctional {k : ℕ | K₀ ≤ k} J seq (fun k ↦
            discMult (periodize Q (fun ξ ↦
              contPolyMult d ((2 : ℝ) ^ k) ξ * smoothBump d r ξ)) h)) p Measure.count ≤
            (C : ℝ≥0∞) * eLpNorm h p Measure.count) ∧
        (∀ lam : ℝ, 0 < lam →
          eLpNorm (fun n ↦ ENNReal.ofReal lam *
            (jumpCountingFunctional {k : ℕ | K₀ ≤ k} lam (fun k ↦
              discMult (periodize Q (fun ξ ↦
                contPolyMult d ((2 : ℝ) ^ k) ξ * smoothBump d r ξ)) h) n).toENNReal ^
              (1 / 2 : ℝ)) p Measure.count ≤
            (C : ℝ≥0∞) * eLpNorm h p Measure.count) := by
  obtain ⟨B_g, hB_g⟩ := exists_anisoGaussAvg_oscillation_jump_le d hp hpt
  obtain ⟨C_g, hC_g⟩ := exists_periodicGaussDiscAvg_oscillation_jump_le d hp.le hpt
    (fun F hF ↦ ⟨fun J _ seq hseq ↦ (hB_g F hF).1 J seq hseq, (hB_g F hF).2.1⟩)
  obtain ⟨C_ps, hC_ps⟩ := exists_periodic_sampling_hilbert_le d
  obtain ⟨C_sq, hC_sq⟩ := exists_contPolyMult_sub_anisoGauss_smoothBump_sq_le hd hp hpt
  let C : ℝ≥0 := 4 * (C_ps * C_sq) + 2 * C_g
  refine ⟨C, fun Q K₀ r hQ hr hrQ hK₀r h hh ↦ ?_⟩
  have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  have hrQ' : r ≤ 1 / (4 * (Q : ℝ)) := by linarith
  have h2r_half : 2 * r ≤ 1 / 2 := by
    have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
    have h14 : 1 / (4 * (Q : ℝ)) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  let mP : ℕ → (Fin d → ℝ) → ℂ := fun k ξ ↦ contPolyMult d ((2 : ℝ) ^ k) ξ * smoothBump d r ξ
  let mG : ℕ → (Fin d → ℝ) → ℂ := fun k ξ ↦ anisoGaussMult d k ξ * smoothBump d r ξ
  let mD : ℕ → (Fin d → ℝ) → ℂ := fun k ξ ↦
    (contPolyMult d ((2 : ℝ) ^ k) ξ - anisoGaussMult d k ξ) * smoothBump d r ξ
  have hsupp_sb : ∀ (c : ℂ) (ξ : Fin d → ℝ),
      (∃ i : Fin d, (1 / 2 : ℝ) ≤ |ξ i|) → c * smoothBump d r ξ = 0 := fun c ξ ⟨i, hi⟩ ↦ by
    rw [smoothBump_eq_zero hr ⟨i, by linarith⟩, mul_zero]
  have hsupp_cube : ∀ (c : ℂ) (ξ : Fin d → ℝ),
      ξ ∉ symmCube d (1 / (4 * (Q : ℝ))) → c * smoothBump d r ξ = 0 := fun c ξ hξ ↦ by
    have hex : ∃ i : Fin d, 1 / (4 * (Q : ℝ)) < |ξ i| := by
      by_contra hall; push Not at hall
      exact hξ fun i _ ↦ abs_le.mp (hall i)
    obtain ⟨i, hi⟩ := hex
    rw [smoothBump_eq_zero hr ⟨i, by linarith⟩, mul_zero]
  have hP_mb : ∀ k, AEStronglyMeasurable (periodize Q (mP k)) (volume.restrict (unitCube d)) ∧
      ∃ B : ℝ, ∀ᵐ ξ ∂(volume.restrict (unitCube d)), ‖periodize Q (mP k) ξ‖ ≤ B := fun k ↦
    periodize_unitCube_meas_and_bound hQ
      ((continuous_contPolyMult d _).mul (continuous_smoothBump d r)) zero_le_one
      (fun ξ ↦ by
        rw [norm_mul]
        exact (mul_le_mul (norm_contPolyMult_le_one d _ ξ) (norm_smoothBump_le_one d r ξ)
          (norm_nonneg _) zero_le_one).trans_eq (mul_one 1))
      (fun ξ h ↦ hsupp_sb _ ξ h)
  have hG_mb : ∀ k, AEStronglyMeasurable (periodize Q (mG k)) (volume.restrict (unitCube d)) ∧
      ∃ B : ℝ, ∀ᵐ ξ ∂(volume.restrict (unitCube d)), ‖periodize Q (mG k) ξ‖ ≤ B := fun k ↦
    periodize_unitCube_meas_and_bound hQ
      ((continuous_anisoGaussMult d k).mul (continuous_smoothBump d r)) zero_le_one
      (fun ξ ↦ by
        rw [norm_mul]
        exact (mul_le_mul (norm_anisoGaussMult_le_one d k ξ) (norm_smoothBump_le_one d r ξ)
          (norm_nonneg _) zero_le_one).trans_eq (mul_one 1))
      (fun ξ h ↦ hsupp_sb _ ξ h)
  have hD_mb : ∀ k, AEStronglyMeasurable (periodize Q (mD k)) (volume.restrict (unitCube d)) ∧
      ∃ B : ℝ, ∀ᵐ ξ ∂(volume.restrict (unitCube d)), ‖periodize Q (mD k) ξ‖ ≤ B := fun k ↦
    periodize_unitCube_meas_and_bound hQ
      (((continuous_contPolyMult d _).sub (continuous_anisoGaussMult d k)).mul
        (continuous_smoothBump d r)) (B := 2) (by norm_num)
      (fun ξ ↦ by
        rw [norm_mul]
        have hsub : ‖contPolyMult d ((2 : ℝ) ^ k) ξ - anisoGaussMult d k ξ‖ ≤ 2 :=
          (norm_sub_le _ _).trans
            ((add_le_add (norm_contPolyMult_le_one d _ ξ)
              (norm_anisoGaussMult_le_one d k ξ)).trans_eq (by norm_num))
        exact (mul_le_mul hsub (norm_smoothBump_le_one d r ξ) (norm_nonneg _)
          (by norm_num)).trans_eq (mul_one 2))
      (fun ξ h ↦ hsupp_sb _ ξ h)
  have hsplit_op : ∀ k n, discMult (periodize Q (mP k)) h n =
      discMult (periodize Q (mD k)) h n + discMult (periodize Q (mG k)) h n := fun k n ↦ by
    have hmeq : periodize Q (mD k) = fun ξ ↦ periodize Q (mP k) ξ - periodize Q (mG k) ξ := by
      ext ξ
      have h1 : mD k = fun η ↦ mP k η - mG k η := funext fun η ↦ by dsimp only [mD, mP, mG]; ring
      rw [h1]
      exact periodize_sub_of_supp hQ (fun η h ↦ hsupp_sb _ η h) (fun η h ↦ hsupp_sb _ η h) ξ
    obtain ⟨BP, hBP⟩ := (hP_mb k).2
    obtain ⟨BG, hBG⟩ := (hG_mb k).2
    rw [hmeq, discMult_sub_mult (hP_mb k).1 hBP (hG_mb k).1 hBG hh n, sub_add_cancel]
  have hrew : ∀ (K : ℕ), (fun n : Fin d → ℤ ↦ Real.sqrt (∑ k ∈ Finset.range K,
        ‖discMult (periodize Q (mD (K₀ + k))) h n‖ ^ 2)) =
      fun n ↦ Real.sqrt (∑ j : Fin K,
        ‖discMult (periodize Q (mD (K₀ + j.1))) h n‖ ^ 2) := fun K ↦ by
    ext n; congr 1; rw [← Fin.sum_univ_eq_sum_range]
  -- Bound the `D` part via `rVariationFunctional` and `eLpNorm_tsum_sq_le_of_fin_sq`
  have hD_rvar : eLpNorm (rVariationFunctional {k : ℕ | K₀ ≤ k} 2
      (fun k ↦ discMult (periodize Q (mD k)) h)) p Measure.count ≤
      (2 * (C_ps * C_sq) : ℝ≥0∞) * eLpNorm h p Measure.count := by
    have hfin_sq : ∀ K : ℕ, eLpNorm (fun n : Fin d → ℤ ↦
          Real.sqrt (∑ k ∈ Finset.range K,
            ‖discMult (periodize Q (mD (K₀ + k))) h n‖ ^ 2)) p Measure.count ≤
        ((C_ps * C_sq : ℝ≥0) : ℝ≥0∞) * eLpNorm h p Measure.count := fun K ↦ by
      rw [hrew K]
      refine eLpNorm_discMult_sq_le_of_finSupport hp.le hpt
        (m := fun j : Fin K ↦ periodize Q (mD (K₀ + j.1)))
        (fun j ↦ (hD_mb (K₀ + j.1)).1) (fun j ↦ (hD_mb (K₀ + j.1)).2)
        (fun f hf ↦ ?_) hh
      exact hC_ps hp.le hpt hQ (m := fun j : Fin K ↦ mD (K₀ + j.1)) (A := C_sq)
        (fun j ↦ (((continuous_contPolyMult d _).sub (continuous_anisoGaussMult d _)).mul
          (continuous_smoothBump d r)).aestronglyMeasurable)
        (fun j ↦ ⟨2, fun ξ ↦ by
          rw [norm_mul]
          have hsub : ‖contPolyMult d ((2 : ℝ) ^ (K₀ + j.1)) ξ -
              anisoGaussMult d (K₀ + j.1) ξ‖ ≤ 2 :=
            (norm_sub_le _ _).trans
              ((add_le_add (norm_contPolyMult_le_one d _ ξ)
                (norm_anisoGaussMult_le_one d _ ξ)).trans_eq (by norm_num))
          exact (mul_le_mul hsub (norm_smoothBump_le_one d r ξ) (norm_nonneg _)
            (by norm_num)).trans_eq (mul_one 2)⟩)
        (fun j ξ hξ ↦ hsupp_cube _ ξ hξ)
        (fun F hFc hFi hFhat ↦ hC_sq hr K (fun j : Fin K ↦ K₀ + j.1)
          (fun a b hab ↦ Fin.ext (by dsimp only at hab; omega)) F hFc hFi hFhat)
        hf
    have htsum_eq : ∀ n : Fin d → ℤ,
        (∑' k : ℕ, ({k : ℕ | K₀ ≤ k}).indicator
            (fun k ↦ ENNReal.ofReal ‖discMult (periodize Q (mD k)) h n‖ ^ (2 : ℝ)) k) =
          ∑' k : ℕ, ENNReal.ofReal ‖discMult (periodize Q (mD (K₀ + k))) h n‖ ^ (2 : ℝ) := by
      intro n
      have hinj : Function.Injective (fun k : ℕ ↦ K₀ + k) := fun _ _ h ↦ by dsimp only at h; omega
      have hts := Function.Injective.tsum_eq hinj
        (f := fun k ↦ ({k : ℕ | K₀ ≤ k}).indicator
          (fun k ↦ ENNReal.ofReal ‖discMult (periodize Q (mD k)) h n‖ ^ (2 : ℝ)) k)
        (fun k hk ↦ by
          by_contra hnot
          refine hk (Set.indicator_of_notMem (fun hge ↦ hnot ⟨k - K₀, ?_⟩) _)
          change K₀ ≤ k at hge
          dsimp only; omega)
      rw [← hts]
      refine tsum_congr fun k ↦ ?_
      have hmem : K₀ + k ∈ {k : ℕ | K₀ ≤ k} := by change K₀ ≤ K₀ + k; omega
      exact Set.indicator_of_mem hmem _
    have hsq_bd := eLpNorm_tsum_sq_le_of_fin_sq hp.le hpt
      (fun k ↦ discMult (periodize Q (mD (K₀ + k))) h) hfin_sq
    calc eLpNorm (rVariationFunctional {k : ℕ | K₀ ≤ k} 2
            (fun k ↦ discMult (periodize Q (mD k)) h)) p Measure.count
        ≤ 2 * eLpNorm (fun n ↦ (∑' k : ℕ, ({k : ℕ | K₀ ≤ k}).indicator
            (fun k ↦ ENNReal.ofReal ‖discMult (periodize Q (mD k)) h n‖ ^ (2 : ℝ)) k) ^
              (1 / 2 : ℝ)) p Measure.count :=
          eLpNorm_rVar_two_le_two_tsum_sq hp.le hpt _ _
      _ = 2 * eLpNorm (fun n ↦ (∑' k : ℕ,
            ENNReal.ofReal ‖discMult (periodize Q (mD (K₀ + k))) h n‖ ^ (2 : ℝ)) ^
              (1 / 2 : ℝ)) p Measure.count := by simp_rw [htsum_eq]
      _ ≤ 2 * (((C_ps * C_sq : ℝ≥0) : ℝ≥0∞) * eLpNorm h p Measure.count) :=
          mul_le_mul_right hsq_bd 2
      _ = (2 * (C_ps * C_sq) : ℝ≥0∞) * eLpNorm h p Measure.count := by push_cast; ring
  -- Bound the `G` part via `DiscDensity` + `GaussSampling`
  have hG_osc : ∀ (J : ℕ), 1 ≤ J → ∀ (seq : Fin (J + 1) → ℕ), StrictMono seq →
      eLpNorm (oscillationFunctional {k : ℕ | K₀ ≤ k} J seq
        (fun k ↦ discMult (periodize Q (mG k)) h)) p Measure.count ≤
        (C_g : ℝ≥0∞) * eLpNorm h p Measure.count := fun J hJ seq hseq ↦
    eLpNorm_oscillation_discMult_le_of_finSupport hp.le hpt {k : ℕ | K₀ ≤ k} J seq
      (fun k ↦ (hG_mb k).1) (fun k ↦ (hG_mb k).2)
      (fun f hf ↦ (hC_g Q K₀ r hQ hr hrQ' hK₀r f hf).1 J hJ seq hseq) hh
  have hG_jump : ∀ lam : ℝ, 0 < lam →
      eLpNorm (fun n ↦ ENNReal.ofReal lam *
        (jumpCountingFunctional {k : ℕ | K₀ ≤ k} lam
          (fun k ↦ discMult (periodize Q (mG k)) h) n).toENNReal ^ (1 / 2 : ℝ))
        p Measure.count ≤ (C_g : ℝ≥0∞) * eLpNorm h p Measure.count := fun lam hlam ↦
    eLpNorm_jump_sqrt_discMult_le_of_finSupport hp.le hpt {k : ℕ | K₀ ≤ k} hlam
      (fun k ↦ (hG_mb k).1) (fun k ↦ (hG_mb k).2)
      (fun f hf ↦ (hC_g Q K₀ r hQ hr hrQ' hK₀r f hf).2 lam hlam) hh
  refine ⟨fun J hJ seq hseq hge ↦ ?_, fun lam hlam ↦ ?_⟩
  · have hD_osc :=
      (eLpNorm_oscillation_le_rVar_two {k : ℕ | K₀ ≤ k} J seq hseq hge
        (fun k ↦ discMult (periodize Q (mD k)) h) (p := p)).trans hD_rvar
    have hadd := eLpNorm_oscillation_add_le hp.le {k : ℕ | K₀ ≤ k} J seq
      (fun k ↦ discMult (periodize Q (mD k)) h) (fun k ↦ discMult (periodize Q (mG k)) h)
    have hfun : (fun k n ↦ discMult (periodize Q (mD k)) h n +
        discMult (periodize Q (mG k)) h n) = fun k ↦ discMult (periodize Q (mP k)) h := by
      ext k n; exact (hsplit_op k n).symm
    rw [hfun] at hadd
    calc eLpNorm (oscillationFunctional {k : ℕ | K₀ ≤ k} J seq
            (fun k ↦ discMult (periodize Q (mP k)) h)) p Measure.count
        ≤ (2 * (C_ps * C_sq) : ℝ≥0∞) * eLpNorm h p Measure.count +
            (C_g : ℝ≥0∞) * eLpNorm h p Measure.count :=
          hadd.trans (add_le_add hD_osc (hG_osc J hJ seq hseq))
      _ ≤ (C : ℝ≥0∞) * eLpNorm h p Measure.count := by
          rw [← add_mul]
          refine mul_le_mul_left ?_ _
          dsimp only [C]; push_cast
          have h1 : (2 : ℝ≥0∞) * (C_ps : ℝ≥0∞) * (C_sq : ℝ≥0∞) ≤
              4 * (C_ps : ℝ≥0∞) * (C_sq : ℝ≥0∞) := by
            have : (2 : ℝ≥0∞) ≤ 4 := by norm_num
            gcongr
          have h2 : (C_g : ℝ≥0∞) ≤ 2 * (C_g : ℝ≥0∞) := by
            simpa using mul_le_mul_left (show (1 : ℝ≥0∞) ≤ 2 by norm_num) (C_g : ℝ≥0∞)
          have h1' : (2 : ℝ≥0∞) * ((C_ps : ℝ≥0∞) * (C_sq : ℝ≥0∞)) ≤
              4 * ((C_ps : ℝ≥0∞) * (C_sq : ℝ≥0∞)) := by simpa [mul_assoc] using h1
          exact add_le_add h1' h2
  · have hD_jump : ∀ μ : ℝ, 0 < μ →
        eLpNorm (fun n ↦ ENNReal.ofReal μ *
          (jumpCountingFunctional {k : ℕ | K₀ ≤ k} μ
            (fun k ↦ discMult (periodize Q (mD k)) h) n).toENNReal ^ (1 / 2 : ℝ))
          p Measure.count ≤ (2 * (C_ps * C_sq) : ℝ≥0∞) * eLpNorm h p Measure.count := fun μ hμ ↦
      (eLpNorm_jump_sqrt_le_rVar_two {k : ℕ | K₀ ≤ k} hμ
        (fun k ↦ discMult (periodize Q (mD k)) h) (p := p)).trans hD_rvar
    have hadd := eLpNorm_jump_sqrt_add_le hp.le hpt {k : ℕ | K₀ ≤ k} hlam
      (fun k ↦ discMult (periodize Q (mD k)) h) (fun k ↦ discMult (periodize Q (mG k)) h)
    have hfun : (fun k n ↦ discMult (periodize Q (mD k)) h n +
        discMult (periodize Q (mG k)) h n) = fun k ↦ discMult (periodize Q (mP k)) h := by
      ext k n; exact (hsplit_op k n).symm
    rw [hfun] at hadd
    calc eLpNorm (fun n ↦ ENNReal.ofReal lam *
            (jumpCountingFunctional {k : ℕ | K₀ ≤ k} lam
              (fun k ↦ discMult (periodize Q (mP k)) h) n).toENNReal ^ (1 / 2 : ℝ))
            p Measure.count
        ≤ 2 * ((2 * (C_ps * C_sq) : ℝ≥0∞) * eLpNorm h p Measure.count) +
            2 * ((C_g : ℝ≥0∞) * eLpNorm h p Measure.count) :=
          hadd.trans (add_le_add
            (mul_le_mul_right (hD_jump (lam / 2) (half_pos hlam)) 2)
            (mul_le_mul_right (hG_jump (lam / 2) (half_pos hlam)) 2))
      _ = (C : ℝ≥0∞) * eLpNorm h p Measure.count := by dsimp only [C]; push_cast; ring

/-- Uniform high-scale short-step level-$l$ square-function bound for the periodized polynomial
model `periodize Q (contPolyMult d N * smoothBump d r)` applied to any $\ell^1(\mathbb{Z}^d)$
input $h$, with exponential decay $C \cdot 2^{-c l}$ independent of $Q$, $r$, and $S$. -/
theorem exists_eLpNorm_periodicPoly_shortLevelSq_le {d : ℕ} (hd : 1 ≤ d)
    {p : ℝ≥0∞} (hp : 1 < p) (hpt : p ≠ ⊤) :
    ∃ (C c : ℝ), 0 < C ∧ 0 < c ∧
      ∀ (Q : ℕ) (r : ℝ), 0 < Q → 0 < r → 2 * r ≤ 1 / (4 * (Q : ℝ)) →
        ∀ (l : ℕ) (S : Set ℕ), (∀ k ∈ S, l ≤ k) →
          ∀ h : (Fin d → ℤ) → ℂ, (Summable fun n : Fin d → ℤ ↦ ‖h n‖) →
            eLpNorm (shortLevelSq (fun N g ↦
                discMult (periodize Q (fun ξ ↦
                  contPolyMult d (N : ℝ) ξ * smoothBump d r ξ)) g) S l h) p Measure.count ≤
              ENNReal.ofReal (C * (2 : ℝ) ^ (-c * (l : ℝ))) * eLpNorm h p Measure.count := by
  classical
  obtain ⟨C_ps, hC_ps⟩ := exists_periodic_sampling_hilbert_le d
  obtain ⟨C_sh, c, hC_sh, hc, hC_sh_bd⟩ :=
    exists_contPolyMult_shortStep_fin_smoothBump_sq_le hd hp hpt
  let C : ℝ := ((C_ps : ℝ) + 1) * C_sh
  refine ⟨C, c, by positivity, hc, fun Q r hQ hr hrQ l S hSl h hh ↦ ?_⟩
  have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  have h2r_half : 2 * r ≤ 1 / 2 := by
    have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
    have h14 : 1 / (4 * (Q : ℝ)) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hsupp_sb : ∀ (c : ℂ) (ξ : Fin d → ℝ),
      (∃ i : Fin d, (1 / 2 : ℝ) ≤ |ξ i|) → c * smoothBump d r ξ = 0 := fun c ξ ⟨i, hi⟩ ↦ by
    rw [smoothBump_eq_zero hr ⟨i, by linarith⟩, mul_zero]
  have hsupp_cube : ∀ (c : ℂ) (ξ : Fin d → ℝ),
      ξ ∉ symmCube d (1 / (4 * (Q : ℝ))) → c * smoothBump d r ξ = 0 := fun c ξ hξ ↦ by
    have hex : ∃ i : Fin d, 1 / (4 * (Q : ℝ)) < |ξ i| := by
      by_contra hall; push Not at hall
      exact hξ fun i _ ↦ abs_le.mp (hall i)
    obtain ⟨i, hi⟩ := hex
    rw [smoothBump_eq_zero hr ⟨i, by linarith⟩, mul_zero]
  let mP : ℕ → (Fin d → ℝ) → ℂ := fun N ξ ↦ contPolyMult d (N : ℝ) ξ * smoothBump d r ξ
  let mDiff : ℕ → ℕ → (Fin d → ℝ) → ℂ := fun k j ξ ↦
    (contPolyMult d ((2 ^ k + (j + 1) * 2 ^ (k - l) : ℕ) : ℝ) ξ -
      contPolyMult d ((2 ^ k + j * 2 ^ (k - l) : ℕ) : ℝ) ξ) * smoothBump d r ξ
  have hP_mb : ∀ N, AEStronglyMeasurable (periodize Q (mP N)) (volume.restrict (unitCube d)) ∧
      ∃ B : ℝ, ∀ᵐ ξ ∂(volume.restrict (unitCube d)), ‖periodize Q (mP N) ξ‖ ≤ B := fun N ↦
    periodize_unitCube_meas_and_bound hQ
      ((continuous_contPolyMult d _).mul (continuous_smoothBump d r)) zero_le_one
      (fun ξ ↦ by
        rw [norm_mul]
        exact (mul_le_mul (norm_contPolyMult_le_one d _ ξ) (norm_smoothBump_le_one d r ξ)
          (norm_nonneg _) zero_le_one).trans_eq (mul_one 1))
      (fun ξ h ↦ hsupp_sb _ ξ h)
  have hDiff_mb : ∀ k j,
      AEStronglyMeasurable (periodize Q (mDiff k j)) (volume.restrict (unitCube d)) ∧
        ∃ B : ℝ, ∀ᵐ ξ ∂(volume.restrict (unitCube d)), ‖periodize Q (mDiff k j) ξ‖ ≤ B :=
    fun k j ↦
    periodize_unitCube_meas_and_bound hQ
      (((continuous_contPolyMult d _).sub (continuous_contPolyMult d _)).mul
        (continuous_smoothBump d r)) (B := 2) (by norm_num)
      (fun ξ ↦ by
        rw [norm_mul]
        have hsub : ‖contPolyMult d ((2 ^ k + (j + 1) * 2 ^ (k - l) : ℕ) : ℝ) ξ -
            contPolyMult d ((2 ^ k + j * 2 ^ (k - l) : ℕ) : ℝ) ξ‖ ≤ 2 :=
          (norm_sub_le _ _).trans
            ((add_le_add (norm_contPolyMult_le_one d _ ξ)
              (norm_contPolyMult_le_one d _ ξ)).trans_eq (by norm_num))
        exact (mul_le_mul hsub (norm_smoothBump_le_one d r ξ) (norm_nonneg _)
          (by norm_num)).trans_eq (mul_one 2))
      (fun ξ h ↦ hsupp_sb _ ξ h)
  have hdiff_op : ∀ k j n,
      discMult (periodize Q (mP (2 ^ k + (j + 1) * 2 ^ (k - l)))) h n -
        discMult (periodize Q (mP (2 ^ k + j * 2 ^ (k - l)))) h n =
      discMult (periodize Q (mDiff k j)) h n := fun k j n ↦ by
    have hmeq : periodize Q (mDiff k j) = fun ξ ↦
        periodize Q (mP (2 ^ k + (j + 1) * 2 ^ (k - l))) ξ -
          periodize Q (mP (2 ^ k + j * 2 ^ (k - l))) ξ := by
      ext ξ
      have h1 : mDiff k j = fun η ↦
          mP (2 ^ k + (j + 1) * 2 ^ (k - l)) η - mP (2 ^ k + j * 2 ^ (k - l)) η :=
        funext fun η ↦ by dsimp only [mDiff, mP]; ring
      rw [h1]
      exact periodize_sub_of_supp hQ (fun η h ↦ hsupp_sb _ η h) (fun η h ↦ hsupp_sb _ η h) ξ
    obtain ⟨B₁, hB₁⟩ := (hP_mb _).2
    obtain ⟨B₂, hB₂⟩ := (hP_mb _).2
    rw [hmeq, discMult_sub_mult (hP_mb _).1 hB₁ (hP_mb _).1 hB₂ hh n]
  let A_nn : ℝ≥0 := ⟨C_sh * (2 : ℝ) ^ (-c * (l : ℝ)), by positivity⟩
  have hA_coe : (A_nn : ℝ≥0∞) = ENNReal.ofReal (C_sh * (2 : ℝ) ^ (-c * (l : ℝ))) :=
    (ENNReal.ofReal_eq_coe_nnreal (by positivity)).symm
  let B_rhs : ℝ≥0∞ := ENNReal.ofReal (C * (2 : ℝ) ^ (-c * (l : ℝ))) * eLpNorm h p Measure.count
  have hCps_le : ((C_ps * A_nn : ℝ≥0) : ℝ≥0∞) ≤ ENNReal.ofReal (C * (2 : ℝ) ^ (-c * (l : ℝ))) := by
    rw [ENNReal.coe_mul, hA_coe, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    dsimp only [C]
    have : 0 ≤ C_sh * (2 : ℝ) ^ (-c * (l : ℝ)) := by positivity
    nlinarith
  -- Monotone convergence over `k < K`
  let v : ℕ → (Fin d → ℤ) → ℝ≥0∞ := fun K n ↦
    (∑ k ∈ (Finset.range K).filter (· ∈ S),
      ∑ j ∈ Finset.range (2 ^ l),
        ENNReal.ofReal ‖discMult (periodize Q (mDiff k j)) h n‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
  have hv_bd : ∀ K : ℕ, eLpNorm (v K) p Measure.count ≤ B_rhs := fun K ↦ by
    let Pset : Finset (ℕ × ℕ) := ((Finset.range K).filter (· ∈ S)) ×ˢ Finset.range (2 ^ l)
    let M : ℕ := Pset.card
    let e : Pset ≃ Fin M := (Fintype.equivFin Pset).trans (finCongr (Fintype.card_coe Pset))
    let kOf : Fin M → ℕ := fun m ↦ (e.symm m).1.1
    let jOf : Fin M → ℕ := fun m ↦ (e.symm m).1.2
    have hRange : ∀ m : Fin M, l ≤ kOf m ∧ jOf m < 2 ^ l := fun m ↦ by
      have hm := (e.symm m).2
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_range, Finset.mem_range] at hm
      exact ⟨hSl _ hm.1.2, hm.2⟩
    have hInj : Function.Injective (fun m : Fin M ↦ (kOf m, jOf m)) := fun m₁ m₂ hEq ↦ by
      have hpair : (e.symm m₁).1 = (e.symm m₂).1 := Prod.ext (congrArg Prod.fst hEq)
        (congrArg Prod.snd hEq)
      exact e.symm.injective (Subtype.ext hpair)
    have hv_eq : ∀ n : Fin d → ℤ,
        v K n = ‖Real.sqrt (∑ m : Fin M,
          ‖discMult (periodize Q (mDiff (kOf m) (jOf m))) h n‖ ^ 2)‖ₑ := fun n ↦ by
      dsimp only [v]
      rw [← ofReal_norm, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
        ← ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by norm_num),
        ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
      congr 1
      rw [← Finset.sum_product']
      have hbij : ∑ x ∈ Pset,
            ENNReal.ofReal ‖discMult (periodize Q (mDiff x.1 x.2)) h n‖ ^ (2 : ℝ) =
          ∑ m : Fin M, ENNReal.ofReal (‖discMult (periodize Q (mDiff (kOf m) (jOf m))) h n‖ ^ 2) :=
        Finset.sum_bij (fun x hx ↦ e ⟨x, hx⟩) (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ hEq ↦ congrArg Subtype.val (e.injective hEq))
          (fun m _ ↦ ⟨(e.symm m).1, (e.symm m).2, by simp⟩)
          (fun x hx ↦ by
            have h1 : kOf (e ⟨x, hx⟩) = x.1 := by simp [kOf]
            have h2 : jOf (e ⟨x, hx⟩) = x.2 := by simp [jOf]
            rw [h1, h2, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
              Real.rpow_two])
      exact hbij
    have heLp_eq : eLpNorm (v K) p Measure.count =
        eLpNorm (fun n : Fin d → ℤ ↦ Real.sqrt (∑ m : Fin M,
          ‖discMult (periodize Q (mDiff (kOf m) (jOf m))) h n‖ ^ 2)) p Measure.count := by
      refine le_antisymm
        (eLpNorm_mono_eNorm (measurable_of_countable _).aestronglyMeasurable fun n ↦ by
          rw [eNorm_eq_self, hv_eq n])
        (eLpNorm_mono_eNorm (measurable_of_countable _).aestronglyMeasurable fun n ↦ by
          rw [eNorm_eq_self, hv_eq n])
    rw [heLp_eq]
    have hsq := eLpNorm_discMult_sq_le_of_finSupport hp.le hpt
      (m := fun m : Fin M ↦ periodize Q (mDiff (kOf m) (jOf m)))
      (fun m ↦ (hDiff_mb (kOf m) (jOf m)).1) (fun m ↦ (hDiff_mb (kOf m) (jOf m)).2)
      (fun f hf ↦ hC_ps hp.le hpt hQ (m := fun m : Fin M ↦ mDiff (kOf m) (jOf m)) (A := A_nn)
        (fun m ↦ (((continuous_contPolyMult d _).sub (continuous_contPolyMult d _)).mul
          (continuous_smoothBump d r)).aestronglyMeasurable)
        (fun m ↦ ⟨2, fun ξ ↦ by
          rw [norm_mul]
          have hsub : ‖contPolyMult d ((2 ^ kOf m + (jOf m + 1) * 2 ^ (kOf m - l) : ℕ) : ℝ) ξ -
              contPolyMult d ((2 ^ kOf m + jOf m * 2 ^ (kOf m - l) : ℕ) : ℝ) ξ‖ ≤ 2 :=
            (norm_sub_le _ _).trans
              ((add_le_add (norm_contPolyMult_le_one d _ ξ)
                (norm_contPolyMult_le_one d _ ξ)).trans_eq (by norm_num))
          exact (mul_le_mul hsub (norm_smoothBump_le_one d r ξ) (norm_nonneg _)
            (by norm_num)).trans_eq (mul_one 2)⟩)
        (fun m ξ hξ ↦ hsupp_cube _ ξ hξ)
        (fun F hFc hFi hFhat ↦ by
          rw [hA_coe]
          exact hC_sh_bd hr l M kOf jOf hRange hInj F hFc hFi hFhat)
        hf) hh
    exact hsq.trans (mul_le_mul_left hCps_le _)
  -- Pass `K → ∞` by monotone convergence
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp.le).ne'
  have hpr0 : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  have hterm_eq : ∀ (k : ℕ) (n : Fin d → ℤ),
      shortScaleLevelSq (fun N g ↦ discMult (periodize Q (mP N)) g) k l h n ^ (2 : ℝ) =
        ∑ j ∈ Finset.range (2 ^ l),
          ENNReal.ofReal ‖discMult (periodize Q (mDiff k j)) h n‖ ^ (2 : ℝ) := fun k n ↦ by
    change ((∑ j ∈ Finset.range (2 ^ l),
        ENNReal.ofReal ‖discMult (periodize Q (mP (2 ^ k + (j + 1) * 2 ^ (k - l)))) h n -
          discMult (periodize Q (mP (2 ^ k + j * 2 ^ (k - l)))) h n‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^
        (2 : ℝ) = _
    rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hdiff_op k j n]
  have hv_mono : Monotone fun K n ↦ (v K n) ^ p.toReal := fun K₁ K₂ hle n ↦
    ENNReal.rpow_le_rpow (ENNReal.rpow_le_rpow
      (Finset.sum_le_sum_of_subset (Finset.filter_subset_filter _ (Finset.range_mono hle)))
      (by norm_num)) hpr0.le
  have hsup : ∀ n : Fin d → ℤ,
      (shortLevelSq (fun N g ↦ discMult (periodize Q (mP N)) g) S l h n) ^ p.toReal =
        ⨆ K : ℕ, (v K n) ^ p.toReal := fun n ↦ by
    have hinner : ∑' k : ℕ, S.indicator (fun k ↦
          shortScaleLevelSq (fun N g ↦ discMult (periodize Q (mP N)) g) k l h n ^ (2 : ℝ)) k =
        ⨆ K : ℕ, ∑ k ∈ (Finset.range K).filter (· ∈ S),
          ∑ j ∈ Finset.range (2 ^ l),
            ENNReal.ofReal ‖discMult (periodize Q (mDiff k j)) h n‖ ^ (2 : ℝ) := by
      rw [ENNReal.tsum_eq_iSup_nat]
      refine iSup_congr fun K ↦ ?_
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hk : k ∈ S
      · simp only [Set.indicator_of_mem hk, hk, ↓reduceIte, hterm_eq k n]
      · simp only [Set.indicator_of_notMem hk, hk, ↓reduceIte]
    change ((∑' k : ℕ, S.indicator (fun k ↦
        shortScaleLevelSq (fun N g ↦ discMult (periodize Q (mP N)) g) k l h n ^ (2 : ℝ)) k) ^
        (1 / 2 : ℝ)) ^ p.toReal = _
    rw [hinner, iSup_rpow_eq_rpow_iSup (by norm_num : (0 : ℝ) < 1 / 2),
      iSup_rpow_eq_rpow_iSup hpr0]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt
    (measurable_of_countable _).aestronglyMeasurable]
  simp_rw [eNorm_eq_self]
  have hlint : ∫⁻ n : Fin d → ℤ,
      (shortLevelSq (fun N g ↦ discMult (periodize Q (mP N)) g) S l h n) ^ p.toReal
        ∂Measure.count =
      ∫⁻ n : Fin d → ℤ, (⨆ K : ℕ, (v K n) ^ p.toReal) ∂Measure.count :=
    lintegral_congr hsup
  change (∫⁻ n : Fin d → ℤ,
      (shortLevelSq (fun N g ↦ discMult (periodize Q (mP N)) g) S l h n) ^ p.toReal
        ∂Measure.count) ^ (1 / p.toReal) ≤ _
  rw [hlint, MeasureTheory.lintegral_iSup (fun K ↦ (measurable_of_countable _)) hv_mono]
  refine ennreal_rpow_le_of_le_rpow_inv (by positivity : (0 : ℝ) < 1 / p.toReal)
    (iSup_le fun K ↦ ?_)
  have hK := hv_bd K
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt
    (measurable_of_countable _).aestronglyMeasurable] at hK
  simp_rw [eNorm_eq_self] at hK
  have hK' := ENNReal.rpow_le_rpow hK (by positivity : (0 : ℝ) ≤ (1 / p.toReal)⁻¹)
  rwa [← ENNReal.rpow_mul, mul_inv_cancel₀ (by positivity), ENNReal.rpow_one] at hK'

end MeasureTheory.PeriodicShellModel

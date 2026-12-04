/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SpecialFunctions.PowerSum.Basic
public import PaperLib.Analysis.SpecialFunctions.PowerSum.LogSumExp

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Hardness Monotonicity, Tropical Limits, Continuity, and Scott Continuity for Power Sums

This module extends the algebraic calculus of `ENNReal.pAdd`, `ENNReal.pCoadd`,
`ENNReal.cotensor`, and `ENNReal.mulImp` with order-theoretic, topological, and logarithmic
results on `ℝ≥0∞`:

- Hardness monotonicity in the exponent parameter `p ∈ (0, ∞]` (`PaperLib.ENNReal.antitoneOn_pAdd`,
  `PaperLib.ENNReal.monotoneOn_pCoadd`, `PaperLib.ENNReal.pAdd_le_pAdd_of_exponent_le`,
  `PaperLib.ENNReal.pCoadd_le_pCoadd_of_exponent_le`).
- Additive collapse / tropical hardness limits as `p → ⊤` in `ℝ≥0∞` and as `p → +∞` in `ℝ`
  (`PaperLib.ENNReal.tendsto_pAdd_atTop`, `PaperLib.ENNReal.tendsto_pCoadd_atTop`,
  `PaperLib.ENNReal.tendsto_pAdd_ofReal_atTop`, `PaperLib.ENNReal.tendsto_pCoadd_ofReal_atTop`).
- Continuity in the finite positive exponent `p ∈ (0, ∞)` (`PaperLib.ENNReal.continuousOn_pAdd`,
  `PaperLib.ENNReal.continuousOn_pCoadd`) and the Napier logarithmic bridge to `EReal` and
  `Real.pAddLSE` / `Real.pCoaddLSE` (`PaperLib.ENNReal.neg_log_cotensor`,
  `PaperLib.ENNReal.neg_log_pAdd_exp`, `PaperLib.ENNReal.neg_log_pCoadd_exp`,
  `PaperLib.ENNReal.negLogOrderIso_mulImp`).
- Scott continuity (`sSup` preservation bounds) for multiplication, `ENNReal.pAdd`, and
  `ENNReal.pCoadd` on `ℝ≥0∞` (`PaperLib.ENNReal.mul_sSup_le_of_forall`,
  `PaperLib.ENNReal.pAdd_sSup_le_of_forall`, `PaperLib.ENNReal.pCoadd_sSup_le_of_forall`,
  `PaperLib.ENNReal.pAdd_sSup_left`, `PaperLib.ENNReal.pAdd_sSup_right`,
  `PaperLib.ENNReal.pCoadd_sSup_left`, `PaperLib.ENNReal.pCoadd_sSup_right`).

All results are proved under standard Lean axioms.

## Main results

- `PaperLib.Real.continuousOn_pAddLSE_param`, `PaperLib.Real.continuousOn_pCoaddLSE_param`:
  continuity of `Real.pAddLSE` and `Real.pCoaddLSE` in the hardness parameter `p` on `{0}ᶜ`.
- `PaperLib.ENNReal.pAdd_le_pAdd_of_exponent_le`,
  `PaperLib.ENNReal.pCoadd_le_pCoadd_of_exponent_le`, `PaperLib.ENNReal.antitoneOn_pAdd`,
  `PaperLib.ENNReal.monotoneOn_pCoadd`: monotonicity/antitonicity in the exponent `p ∈ (0, ∞]`.
- `PaperLib.ENNReal.tendsto_pAdd_atTop`, `PaperLib.ENNReal.tendsto_pCoadd_atTop`,
  `PaperLib.ENNReal.tendsto_pAdd_ofReal_atTop`, `PaperLib.ENNReal.tendsto_pCoadd_ofReal_atTop`:
  tropical hardness limits converging to `a ⊔ b` and `a ⊓ b`.
- `PaperLib.ENNReal.neg_log_cotensor`, `PaperLib.ENNReal.negLogOrderIso_mulImp`,
  `PaperLib.ENNReal.neg_log_pAdd_exp`, `PaperLib.ENNReal.neg_log_pCoadd_exp`:
  Napier logarithmic identities bridging `ℝ≥0∞` operations to `EReal` and log-sum-exp.
- `PaperLib.ENNReal.continuousOn_pAdd`, `PaperLib.ENNReal.continuousOn_pCoadd`:
  continuity of `ENNReal.pAdd` and `ENNReal.pCoadd` in `p ∈ (0, ∞)`.
- `PaperLib.ENNReal.mul_sSup_le_of_forall`, `PaperLib.ENNReal.pAdd_sSup_le_of_forall`,
  `PaperLib.ENNReal.pCoadd_sSup_le_of_forall`, `PaperLib.ENNReal.pAdd_sSup_left`,
  `PaperLib.ENNReal.pAdd_sSup_right`, `PaperLib.ENNReal.pCoadd_sSup_left`,
  `PaperLib.ENNReal.pCoadd_sSup_right`: Scott continuity (`sSup` preservation) on `ℝ≥0∞`.

## References

- Edwin F. Beckenbach and Richard Bellman, *Inequalities*, Springer, 1961,
  doi:10.1007/978-3-642-64971-4.
- P. S. Bullen, *Handbook of Means and Their Inequalities*, Springer, 2003,
  doi:10.1007/978-94-017-0399-4.
- D. S. Mitrinović, J. E. Pečarić, and A. M. Fink, *Classical and New Inequalities in Analysis*,
  Springer, 1993, doi:10.1007/978-94-017-1043-5.
- Albert W. Marshall, Ingram Olkin, and Barry C. Arnold, *Inequalities: Theory of Majorization
  and Its Applications*, Springer, 2010, doi:10.1007/978-0-387-68276-1.
- G. L. Litvinov, *Maslov dequantization, idempotent and tropical mathematics: A brief
  introduction*, Journal of Mathematical Sciences, vol. 140, no. 3, 2006, pp. 426–444,
  doi:10.1007/s10958-007-0450-5.
- Pierre Blanchard, Desmond J. Higham, and Nicholas J. Higham, *Accurately computing the
  log-sum-exp and softmax functions*, IMA Journal of Numerical Analysis, vol. 41, no. 4, 2020,
  pp. 2311–2330, doi:10.1093/imanum/draa038.
- Shanhe Wu, *Generalization and sharpness of the power means inequality and their applications*,
  Journal of Mathematical Analysis and Applications, vol. 312, no. 2, 2005, pp. 637–652,
  doi:10.1016/j.jmaa.2005.03.050.

## Tags

power sum, log-sum-exp, tropical limit, Scott continuity, Napier isomorphism, ENNReal
-/

public section

open Filter
open scoped ENNReal Topology

namespace PaperLib

section

open Real (pAddLSE pCoaddLSE pAddLSE_def pCoaddLSE_eq_neg_pAddLSE log exp continuous_exp)

namespace Real

/-- Continuity of `Real.pAddLSE` in the hardness parameter `p` on `{0}ᶜ`. -/
@[fun_prop]
theorem continuousOn_pAddLSE_param (x y : ℝ) :
    ContinuousOn (fun p ↦ pAddLSE p x y) {0}ᶜ := by
  simp_rw [pAddLSE_def]
  refine (continuousOn_inv₀.neg).mul ?_
  refine Continuous.continuousOn (Continuous.log ?_ fun p ↦ by positivity)
  exact (continuous_exp.comp (continuous_neg.mul continuous_const)).add
    (continuous_exp.comp (continuous_neg.mul continuous_const))

/-- Continuity of `Real.pCoaddLSE` in the hardness parameter `p` on `{0}ᶜ`. -/
@[fun_prop]
theorem continuousOn_pCoaddLSE_param (x y : ℝ) :
    ContinuousOn (fun p ↦ pCoaddLSE p x y) {0}ᶜ := by
  simp only [pCoaddLSE_eq_neg_pAddLSE]
  exact (continuousOn_pAddLSE_param (-x) (-y)).neg

end Real

end

section

open ENNReal
open _root_.Real (pAddLSE pCoaddLSE neg_log_ofReal_exp_rpow_add neg_log_ofReal_exp_rpow_inv_add
  continuous_const_rpow)

namespace ENNReal

/-! ### Hardness monotonicity -/

/-- `ENNReal.pAdd` is antitone in the exponent parameter `p` on `(0, ∞]`. -/
theorem pAdd_le_pAdd_of_exponent_le (a b : ℝ≥0∞) {p q : ℝ≥0∞} (hp : 0 < p) (hpq : p ≤ q) :
    pAdd q a b ≤ pAdd p a b :=
  pAdd_le_pAdd_of_le hp hpq a b

/-- `ENNReal.pCoadd` is monotone in the exponent parameter `p` on `(0, ∞]`. -/
theorem pCoadd_le_pCoadd_of_exponent_le (a b : ℝ≥0∞) {p q : ℝ≥0∞} (hp : 0 < p) (hpq : p ≤ q) :
    pCoadd p a b ≤ pCoadd q a b :=
  pCoadd_le_pCoadd_of_le hp hpq a b

/-- As a function of the exponent `p`, `fun p ↦ pAdd p a b` is antitone on `(0, ∞]`. -/
theorem antitoneOn_pAdd (a b : ℝ≥0∞) : AntitoneOn (fun p ↦ pAdd p a b) (Set.Ioi 0) :=
  fun _ hp _ _ hpq ↦ pAdd_le_pAdd_of_exponent_le a b hp hpq

/-- As a function of the exponent `p`, `fun p ↦ pCoadd p a b` is monotone on `(0, ∞]`. -/
theorem monotoneOn_pCoadd (a b : ℝ≥0∞) : MonotoneOn (fun p ↦ pCoadd p a b) (Set.Ioi 0) :=
  fun _ hp _ _ hpq ↦ pCoadd_le_pCoadd_of_exponent_le a b hp hpq

/-! ### Additive collapse and tropical hardness limits -/

private theorem tendsto_toReal_inv_nhds_top :
    Tendsto (fun p : ℝ≥0∞ ↦ p.toReal⁻¹) (𝓝 ⊤) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  filter_upwards [Ioi_mem_nhds (natCast_lt_top (n + 1))] with p hp
  rw [_root_.Real.dist_eq, sub_zero]
  rcases eq_or_ne p ⊤ with rfl | hpt
  · simp [hε]
  · have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hlt : (n : ℝ) + 1 < p.toReal := by
      have hlt₀ := toReal_strict_mono hpt hp
      rwa [toReal_natCast, Nat.cast_add, Nat.cast_one] at hlt₀
    have hpt_pos : 0 < p.toReal := hpos.trans hlt
    rw [abs_of_pos (inv_pos.mpr hpt_pos)]
    have hinv : p.toReal⁻¹ < ((n : ℝ) + 1)⁻¹ :=
      inv_strictAnti₀ hpos hlt
    have hn' : ((n : ℝ) + 1)⁻¹ < ε := by simpa only [one_div] using hn
    exact hinv.trans hn'

private theorem tendsto_two_rpow_toReal_inv_nhds_top :
    Tendsto (fun p : ℝ≥0∞ ↦ (2 : ℝ≥0∞) ^ p.toReal⁻¹) (𝓝 ⊤) (𝓝 1) := by
  have hcont : Continuous (fun r : ℝ ↦ (2 : ℝ≥0∞) ^ r) := by
    have heq : (fun r : ℝ ↦ (2 : ℝ≥0∞) ^ r) = fun r ↦ ENNReal.ofReal ((2 : ℝ) ^ r) := by
      ext r
      rw [← ofReal_rpow_of_pos (by positivity : (0 : ℝ) < 2),
        show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num]
    rw [heq]
    exact continuous_ofReal.comp (continuous_const_rpow (by norm_num))
  have h0 := (hcont.tendsto 0).comp tendsto_toReal_inv_nhds_top
  simpa only [Function.comp_def, rpow_zero] using h0

/-- Tropical limit: `ENNReal.pAdd p a b` converges to `a ⊔ b` as `p → ⊤` in `ℝ≥0∞`. -/
theorem tendsto_pAdd_atTop (a b : ℝ≥0∞) :
    Tendsto (fun p : ℝ≥0∞ ↦ pAdd p a b) (𝓝 ⊤) (𝓝 (a ⊔ b)) := by
  rcases eq_or_ne (a ⊔ b) ⊤ with hm | hm
  · rw [hm]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioi_mem_nhds zero_lt_top] with p hp
    exact (le_top.antisymm (hm ▸ sup_le_pAdd hp a b)).symm
  have hupper : Tendsto (fun p : ℝ≥0∞ ↦ (2 : ℝ≥0∞) ^ p.toReal⁻¹ * (a ⊔ b)) (𝓝 ⊤) (𝓝 (a ⊔ b)) := by
    simpa only [one_mul] using
      Tendsto.mul_const tendsto_two_rpow_toReal_inv_nhds_top (Or.inr hm)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [Ioi_mem_nhds zero_lt_top] with p hp
    exact sup_le_pAdd hp a b
  · filter_upwards [Ioi_mem_nhds zero_lt_top] with p hp
    calc
      pAdd p a b ≤ pAdd p (a ⊔ b) (a ⊔ b) := pAdd_mono le_sup_left le_sup_right
      _ = (2 : ℝ≥0∞) ^ p.toReal⁻¹ * (a ⊔ b) := pAdd_self hp (a ⊔ b)

/-- Tropical limit: `ENNReal.pCoadd p a b` converges to `a ⊓ b` as `p → ⊤` in `ℝ≥0∞`. -/
theorem tendsto_pCoadd_atTop (a b : ℝ≥0∞) :
    Tendsto (fun p : ℝ≥0∞ ↦ pCoadd p a b) (𝓝 ⊤) (𝓝 (a ⊓ b)) := by
  have hlim : Tendsto (fun p : ℝ≥0∞ ↦ (pAdd p a⁻¹ b⁻¹)⁻¹) (𝓝 ⊤) (𝓝 ((a⁻¹ ⊔ b⁻¹)⁻¹)) :=
    (continuous_inv.tendsto (a⁻¹ ⊔ b⁻¹)).comp (tendsto_pAdd_atTop a⁻¹ b⁻¹)
  have hinf : (a⁻¹ ⊔ b⁻¹)⁻¹ = a ⊓ b := by
    calc
      (a⁻¹ ⊔ b⁻¹)⁻¹ = (pAdd ⊤ a⁻¹ b⁻¹)⁻¹ := by rw [pAdd_top]
      _ = pCoadd ⊤ a b := (pCoadd_def ⊤ a b).symm
      _ = a ⊓ b := pCoadd_top a b
  simpa only [← pCoadd_def, hinf] using hlim

/-- Real-parameter tropical limit: `ENNReal.pAdd (ENNReal.ofReal p) a b` converges to `a ⊔ b`
as `p → +∞`. -/
theorem tendsto_pAdd_ofReal_atTop (a b : ℝ≥0∞) :
    Tendsto (fun p : ℝ ↦ pAdd (ENNReal.ofReal p) a b) atTop (𝓝 (a ⊔ b)) :=
  (tendsto_pAdd_atTop a b).comp tendsto_ofReal_atTop

/-- Real-parameter tropical limit: `ENNReal.pCoadd (ENNReal.ofReal p) a b` converges to `a ⊓ b`
as `p → +∞`. -/
theorem tendsto_pCoadd_ofReal_atTop (a b : ℝ≥0∞) :
    Tendsto (fun p : ℝ ↦ pCoadd (ENNReal.ofReal p) a b) atTop (𝓝 (a ⊓ b)) :=
  (tendsto_pCoadd_atTop a b).comp tendsto_ofReal_atTop

/-! ### Napier logarithmic bridge and continuity in hardness parameter -/

/-- Napier homomorphism sending `ENNReal.cotensor` to `EReal` addition under `-ENNReal.log`. -/
theorem neg_log_cotensor (a b : ℝ≥0∞) :
    -log (cotensor a b) = -log a + -log b := by
  rw [cotensor_def]
  exact neg_log_inv_mul_inv a b

/-- Napier homomorphism sending `ENNReal.mulImp` to `-(-ENNReal.log a) + -ENNReal.log b` under
`-ENNReal.log`. -/
theorem negLogOrderIso_mulImp (a b : ℝ≥0∞) :
    -log (mulImp a b) = -(-log a) + -log b := by
  rw [mulImp_def, log_inv, neg_neg, log_mul_add, log_inv, neg_neg]

/-- Napier bridge equating `-ENNReal.log` of `ENNReal.pAdd` at exponential arguments with
`Real.pAddLSE`. -/
theorem neg_log_pAdd_exp (p x y : ℝ) (hp : 0 < p) :
    -log (pAdd (ENNReal.ofReal p) (EReal.exp (-x)) (EReal.exp (-y))) =
      (pAddLSE p x y : EReal) := by
  rw [pAdd_of_ne_top ofReal_ne_top, toReal_ofReal hp.le, ← EReal.coe_neg, ← EReal.coe_neg,
    EReal.exp_coe, EReal.exp_coe]
  exact neg_log_ofReal_exp_rpow_add p x y

/-- Napier bridge equating `-ENNReal.log` of `ENNReal.pCoadd` at exponential arguments with
`Real.pCoaddLSE`. -/
theorem neg_log_pCoadd_exp (p x y : ℝ) (hp : 0 < p) :
    -log (pCoadd (ENNReal.ofReal p) (EReal.exp (-x)) (EReal.exp (-y))) =
      (pCoaddLSE p x y : EReal) := by
  rw [pCoadd_def, pAdd_of_ne_top ofReal_ne_top, toReal_ofReal hp.le, ← EReal.coe_neg,
    ← EReal.coe_neg, EReal.exp_coe, EReal.exp_coe]
  exact neg_log_ofReal_exp_rpow_inv_add p x y

private lemma exp_neg_coe_neg_toReal_log {a : ℝ≥0∞} (ha0 : a ≠ 0) (hat : a ≠ ⊤) :
    EReal.exp (-((-(log a).toReal : ℝ) : EReal)) = a := by
  have ha_log_bot : log a ≠ ⊥ := mt log_eq_bot_iff.mp ha0
  have ha_log_top : log a ≠ ⊤ := mt log_eq_top_iff.mp hat
  rw [EReal.coe_neg, neg_neg, EReal.coe_toReal ha_log_top ha_log_bot, exp_log]

/-- Continuity of `fun p : ℝ ↦ ENNReal.pAdd (ENNReal.ofReal p) a b` on `(0, ∞)`. -/
@[fun_prop]
theorem continuousOn_pAdd (a b : ℝ≥0∞) :
    ContinuousOn (fun p : ℝ ↦ pAdd (ENNReal.ofReal p) a b) (Set.Ioi 0) := by
  -- Step 1: Handle the boundary values `{0, ⊤}`, where `p ↦ pAdd (ENNReal.ofReal p) a b` is
  -- constant.
  rcases eq_or_ne a ⊤ with rfl | hat
  · refine (continuousOn_const (c := (⊤ : ℝ≥0∞))).congr fun p hp ↦ ?_
    exact top_pAdd (ofReal_pos.mpr hp) b
  rcases eq_or_ne b ⊤ with rfl | hbt
  · refine (continuousOn_const (c := (⊤ : ℝ≥0∞))).congr fun p hp ↦ ?_
    exact pAdd_top_right (ofReal_pos.mpr hp) a
  rcases eq_or_ne a 0 with rfl | ha0
  · refine (continuousOn_const (c := b)).congr fun p hp ↦ ?_
    exact zero_pAdd (ofReal_pos.mpr hp) b
  rcases eq_or_ne b 0 with rfl | hb0
  · refine (continuousOn_const (c := a)).congr fun p hp ↦ ?_
    exact pAdd_zero (ofReal_pos.mpr hp) a
  -- Step 2: For `a, b ∈ (0, ∞)`, transport continuity from `Real.pAddLSE` via `-ENNReal.log`.
  set x : ℝ := -(log a).toReal
  set y : ℝ := -(log b).toReal
  have ha_eq : EReal.exp (-(x : EReal)) = a := exp_neg_coe_neg_toReal_log ha0 hat
  have hb_eq : EReal.exp (-(y : EReal)) = b := exp_neg_coe_neg_toReal_log hb0 hbt
  have hcont : ContinuousOn (fun p : ℝ ↦ EReal.exp (-(pAddLSE p x y : EReal))) (Set.Ioi 0) := by
    simpa only [Function.comp_def] using
      (continuous_exp.comp (continuous_neg.comp continuous_coe_real_ereal)).comp_continuousOn
        ((PaperLib.Real.continuousOn_pAddLSE_param x y).mono fun _ hp ↦
          ne_of_gt (Set.mem_Ioi.mp hp))
  refine hcont.congr fun p hp ↦ ?_
  have hlog := neg_log_pAdd_exp p x y hp
  rw [ha_eq, hb_eq] at hlog
  calc
    pAdd (ENNReal.ofReal p) a b = EReal.exp (log (pAdd (ENNReal.ofReal p) a b)) := (exp_log _).symm
    _ = EReal.exp (-(-log (pAdd (ENNReal.ofReal p) a b))) := by rw [neg_neg]
    _ = EReal.exp (-(pAddLSE p x y : EReal)) := by rw [hlog]

/-- Continuity of `fun p : ℝ ↦ ENNReal.pCoadd (ENNReal.ofReal p) a b` on `(0, ∞)`. -/
@[fun_prop]
theorem continuousOn_pCoadd (a b : ℝ≥0∞) :
    ContinuousOn (fun p : ℝ ↦ pCoadd (ENNReal.ofReal p) a b) (Set.Ioi 0) := by
  simp_rw [pCoadd_def]
  exact continuous_inv.comp_continuousOn (continuousOn_pAdd a⁻¹ b⁻¹)

/-! ### Scott continuity (`sSup` preservation bounds) -/

/-- Upper bound for `sSup S * sSup T` from elementwise bounds `a * b ≤ c`. -/
theorem mul_sSup_le_of_forall {S T : Set ℝ≥0∞} {c : ℝ≥0∞}
    (h : ∀ a ∈ S, ∀ b ∈ T, a * b ≤ c) :
    sSup S * sSup T ≤ c := by
  rw [sSup_mul]
  refine iSup₂_le fun a ha ↦ ?_
  rw [mul_sSup]
  exact iSup₂_le fun b hb ↦ h a ha b hb

/-- Upper bound for `ENNReal.pAdd p (sSup S) (sSup T)` from elementwise bounds
`pAdd p a b ≤ c` on nonempty sets `S, T` when `0 < p`. -/
theorem pAdd_sSup_le_of_forall {p : ℝ≥0∞} (hp : 0 < p) {S T : Set ℝ≥0∞}
    (hS : S.Nonempty) (hT : T.Nonempty) {c : ℝ≥0∞}
    (h : ∀ a ∈ S, ∀ b ∈ T, pAdd p a b ≤ c) :
    pAdd p (sSup S) (sSup T) ≤ c := by
  -- Step 1: Tropical case `p = ⊤` reduces to `(sSup S) ⊔ (sSup T) ≤ c`.
  rcases eq_or_ne p ⊤ with rfl | hpt
  · rw [pAdd_top, sup_le_iff]
    obtain ⟨a₀, ha₀⟩ := hS
    obtain ⟨b₀, hb₀⟩ := hT
    refine ⟨sSup_le fun a ha ↦ ?_, sSup_le fun b hb ↦ ?_⟩
    · exact le_sup_left.trans (by simpa only [pAdd_top] using h a ha b₀ hb₀)
    · exact le_sup_right.trans (by simpa only [pAdd_top] using h a₀ ha₀ b hb)
  -- Step 2: Finite exponent `0 < p < ⊤` raises to `p.toReal` and uses `biSup_add_biSup_le`.
  have hr : 0 < p.toReal := toReal_pos hp.ne' hpt
  rw [← rpow_le_rpow_iff hr, pAdd_rpow_toReal hp hpt, sSup_eq_iSup, sSup_eq_iSup,
    iSup_rpow_of_pos hr, iSup_rpow_of_pos hr]
  simp only [iSup_rpow_of_pos hr]
  refine biSup_add_biSup_le hS hT fun a ha b hb ↦ ?_
  rw [← pAdd_rpow_toReal hp hpt]
  exact rpow_le_rpow (h a ha b hb) hr.le

/-- Upper bound for `ENNReal.pCoadd p (sSup S) (sSup T)` from elementwise bounds
`pCoadd p a b ≤ c` when `0 < p`. -/
theorem pCoadd_sSup_le_of_forall {p : ℝ≥0∞} (hp : 0 < p) {S T : Set ℝ≥0∞} {c : ℝ≥0∞}
    (h : ∀ a ∈ S, ∀ b ∈ T, pCoadd p a b ≤ c) :
    pCoadd p (sSup S) (sSup T) ≤ c := by
  -- Step 1: Tropical case `p = ⊤` reduces to `(sSup S) ⊓ (sSup T) ≤ c`.
  rcases eq_or_ne p ⊤ with rfl | hpt
  · rw [pCoadd_top]
    by_contra hlt
    rw [not_le, lt_inf_iff, lt_sSup_iff, lt_sSup_iff] at hlt
    obtain ⟨⟨a, ha, hca⟩, ⟨b, hb, hcb⟩⟩ := hlt
    have hcab : c < pCoadd ⊤ a b := by
      rw [pCoadd_top]
      exact lt_inf_iff.mpr ⟨hca, hcb⟩
    exact (h a ha b hb).not_gt hcab
  -- Step 2: Finite exponent `0 < p < ⊤` inverts, raises to `p.toReal`, and uses
  -- `le_iInf₂_add_iInf₂`.
  have hr : 0 < p.toReal := toReal_pos hp.ne' hpt
  rw [pCoadd_def, inv_le_iff_inv_le, ← rpow_le_rpow_iff hr, pAdd_rpow_toReal hp hpt, inv_sSup,
    inv_sSup, iInf_rpow_of_pos hr, iInf_rpow_of_pos hr]
  simp only [iInf_rpow_of_pos hr]
  refine le_iInf₂_add_iInf₂ fun a ha b hb ↦ ?_
  rw [← pAdd_rpow_toReal hp hpt, ← inv_pCoadd]
  exact rpow_le_rpow (ENNReal.inv_le_inv.mpr (h a ha b hb)) hr.le

/-- Left Scott continuity of `ENNReal.pAdd` on nonempty sets for `0 < p`. -/
theorem pAdd_sSup_left {p : ℝ≥0∞} (hp : 0 < p) {S : Set ℝ≥0∞} (hS : S.Nonempty) (b : ℝ≥0∞) :
    pAdd p (sSup S) b = ⨆ a ∈ S, pAdd p a b := by
  refine le_antisymm ?_ (iSup₂_le fun a ha ↦ pAdd_mono (le_sSup ha) le_rfl)
  simpa only [sSup_singleton] using
    pAdd_sSup_le_of_forall hp hS (Set.singleton_nonempty b) fun a ha y hy ↦ by
      rw [Set.mem_singleton_iff.mp hy]
      exact le_biSup (fun x ↦ pAdd p x b) ha

/-- Right Scott continuity of `ENNReal.pAdd` on nonempty sets for `0 < p`. -/
theorem pAdd_sSup_right {p : ℝ≥0∞} (hp : 0 < p) (a : ℝ≥0∞) {T : Set ℝ≥0∞} (hT : T.Nonempty) :
    pAdd p a (sSup T) = ⨆ b ∈ T, pAdd p a b := by
  simp only [pAdd_comm p a]
  exact pAdd_sSup_left hp hT a

/-- Left Scott continuity of `ENNReal.pCoadd` for `0 < p`. -/
theorem pCoadd_sSup_left {p : ℝ≥0∞} (hp : 0 < p) (S : Set ℝ≥0∞) (b : ℝ≥0∞) :
    pCoadd p (sSup S) b = ⨆ a ∈ S, pCoadd p a b := by
  refine le_antisymm ?_ (iSup₂_le fun a ha ↦ pCoadd_mono (le_sSup ha) le_rfl)
  simpa only [sSup_singleton] using
    pCoadd_sSup_le_of_forall hp (T := {b}) fun a ha y hy ↦ by
      rw [Set.mem_singleton_iff.mp hy]
      exact le_biSup (fun x ↦ pCoadd p x b) ha

/-- Right Scott continuity of `ENNReal.pCoadd` for `0 < p`. -/
theorem pCoadd_sSup_right {p : ℝ≥0∞} (hp : 0 < p) (a : ℝ≥0∞) (T : Set ℝ≥0∞) :
    pCoadd p a (sSup T) = ⨆ b ∈ T, pCoadd p a b := by
  simp only [pCoadd_comm p a]
  exact pCoadd_sSup_left hp T a

end ENNReal

end

end PaperLib

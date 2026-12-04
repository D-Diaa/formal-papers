module

public import PaperLib.Optimization.DynamicNetworkTransport.NetworkIncidence
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Semicontinuity.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extended-Real Perspective Functional and Discrete Dynamic Network Kinetic Action

Variational kinetic perspective functional and discrete-time Benamou--Brenier dynamic network
transport on finite directed graphs:

1. **Extended-real perspective functional**: `Optimization.ennKineticTerm`, dual variational
   representation (`Optimization.ennKineticTerm_eq_iSup_nat`), joint convexity
   (`Optimization.ennKineticTerm_convex_comb_le`), midpoint equality characterization
   (`Optimization.ennKineticTerm_midpoint_eq_iff`), same-sign strict monotonicity
   (`Optimization.same_sign_of_ennKineticTerm_midpoint_eq`), lower semicontinuity
   (`Optimization.lowerSemicontinuous_ennKineticTerm`), and quadratic lower bound
   (`Optimization.ofReal_sq_div_two_le_ennKineticTerm`).
2. **Discrete dynamic network kinetic action**: `Optimization.discreteKineticAction`,
   `Optimization.admissibleDiscreteFlows`, convexity
   (`Optimization.discreteKineticAction_convex_comb_le`,
   `Optimization.convexOn_discreteKineticAction`), lower semicontinuity
   (`Optimization.lowerSemicontinuous_discreteKineticAction`), graph-connectivity feasibility
   (`Optimization.exists_networkDivergence_eq_of_connected`,
   `Optimization.connected_flow_nonempty_of_pos`), existence
   (`Optimization.exists_isMinOn_discreteKineticAction`,
   `Optimization.exists_isMinOn_discreteKineticAction_of_connected`), and uniqueness
   (`Optimization.eq_mul_of_isMinOn_discreteKineticAction`,
   `Optimization.eq_snd_of_isMinOn_discreteKineticAction_of_fst_eq`,
   `Optimization.eq_fst_of_isMinOn_discreteKineticAction_of_snd_eq`,
   `Optimization.unique_isMinOn_discreteKineticAction_of_le_one`,
   `Optimization.unique_isMinOn_discreteKineticAction`).

Continuous-time dynamic network kinetic energy and multi-commodity transport are developed in
`PaperLib.Optimization.DynamicNetworkTransport.ContinuousTraj` and
`PaperLib.Optimization.DynamicNetworkTransport.ContinuousFlow`.

## Main declarations

- `Optimization.ennKineticTerm`, `Optimization.ennKineticTerm_def`,
  `Optimization.ennKineticTerm_zero_right`, `Optimization.ennKineticTerm_of_pos`,
  `Optimization.ennKineticTerm_top_of_nonpos`, `Optimization.ennKineticTerm_smul_of_pos`,
  `Optimization.ennKineticTerm_eq_iSup_nat`, `Optimization.ennKineticTerm_convex_comb_le`,
  `Optimization.ennKineticTerm_midpoint_eq_iff`,
  `Optimization.same_sign_of_ennKineticTerm_midpoint_eq`,
  `Optimization.lowerSemicontinuous_ennKineticTerm`,
  `Optimization.ofReal_sq_div_two_le_ennKineticTerm`.
- `Optimization.discreteKineticAction`, `Optimization.admissibleDiscreteFlows`,
  `Optimization.convexOn_discreteKineticAction`,
  `Optimization.lowerSemicontinuous_discreteKineticAction`,
  `Optimization.isCompact_sublevelSet_discreteKineticAction`,
  `Optimization.exists_networkDivergence_eq_of_connected`,
  `Optimization.admissibleDiscreteFlows_nonempty_of_connected`,
  `Optimization.connected_flow_nonempty_of_pos`,
  `Optimization.exists_isMinOn_discreteKineticAction`,
  `Optimization.exists_isMinOn_discreteKineticAction_of_connected`,
  `Optimization.eq_mul_of_isMinOn_discreteKineticAction`,
  `Optimization.eq_snd_of_isMinOn_discreteKineticAction_of_fst_eq`,
  `Optimization.eq_fst_of_isMinOn_discreteKineticAction_of_snd_eq`,
  `Optimization.unique_isMinOn_discreteKineticAction_of_le_one`,
  `Optimization.unique_isMinOn_discreteKineticAction`.
-/

@[expose] public section

open Filter Finset Metric Set Topology
open scoped ENNReal InnerProductSpace

namespace Optimization

/-! ### 1. Extended-Real Perspective Functional -/

section PerspectiveFunctional

/-- Extended-real quadratic perspective functional `Φ(θ, w) = w ^ 2 / (2 * θ)` for `θ > 0`,
extended by `0` when `w = 0` and `⊤` when `θ ≤ 0` and `w ≠ 0`. -/
noncomputable def ennKineticTerm (θ w : ℝ) : ℝ≥0∞ :=
  if w = 0 then 0 else if θ ≤ 0 then ⊤ else ENNReal.ofReal (w ^ 2 / (2 * θ))

/-- Definitional unfolding of `Optimization.ennKineticTerm`. -/
theorem ennKineticTerm_def (θ w : ℝ) :
    ennKineticTerm θ w =
      if w = 0 then 0 else if θ ≤ 0 then ⊤ else ENNReal.ofReal (w ^ 2 / (2 * θ)) := rfl

/-- Evaluation of `Optimization.ennKineticTerm` at zero momentum flux `w = 0`. -/
@[simp, grind =]
theorem ennKineticTerm_zero_right (θ : ℝ) : ennKineticTerm θ 0 = 0 := by
  simp [ennKineticTerm]

/-- Evaluation of `Optimization.ennKineticTerm` at strictly positive density `0 < θ`. -/
@[simp, grind =]
theorem ennKineticTerm_of_pos {θ : ℝ} (hθ : 0 < θ) (w : ℝ) :
    ennKineticTerm θ w = ENNReal.ofReal (w ^ 2 / (2 * θ)) := by
  rw [ennKineticTerm_def]
  split_ifs with hw hle
  · simp [hw]
  · exact absurd hle (not_le_of_gt hθ)
  · rfl

/-- Evaluation of `Optimization.ennKineticTerm` at nonpositive density `θ ≤ 0` and nonzero
flux `w ≠ 0`. -/
@[simp, grind =]
theorem ennKineticTerm_top_of_nonpos {θ w : ℝ} (hθ : θ ≤ 0) (hw : w ≠ 0) :
    ennKineticTerm θ w = ⊤ := by
  simp [ennKineticTerm, hw, hθ]

/-- Positive `1`-homogeneity of `Optimization.ennKineticTerm`. -/
theorem ennKineticTerm_smul_of_pos {c : ℝ} (hc : 0 < c) (θ w : ℝ) :
    ennKineticTerm (c * θ) (c * w) = ENNReal.ofReal c * ennKineticTerm θ w := by
  by_cases hw : w = 0
  · simp [hw]
  · have hcw : c * w ≠ 0 := mul_ne_zero hc.ne' hw
    rcases le_or_gt θ 0 with hθ | hθ
    · have hcθ : c * θ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc.le hθ
      rw [ennKineticTerm_top_of_nonpos hcθ hcw, ennKineticTerm_top_of_nonpos hθ hw,
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne']
    · have hcθ : 0 < c * θ := mul_pos hc hθ
      rw [ennKineticTerm_of_pos hcθ, ennKineticTerm_of_pos hθ, ← ENNReal.ofReal_mul hc.le]
      congr 1
      field_simp [hc.ne', hθ.ne']

/-- Pointwise dual inequality `ENNReal.ofReal (q * w - q ^ 2 / 2 * θ) ≤ ennKineticTerm θ w`
for all `q : ℝ`, `0 ≤ θ`, and `w : ℝ`. -/
theorem ofReal_mul_sub_sq_le_ennKineticTerm (q : ℝ) {θ : ℝ} (hθ : 0 ≤ θ) (w : ℝ) :
    ENNReal.ofReal (q * w - q ^ 2 / 2 * θ) ≤ ennKineticTerm θ w := by
  rcases eq_or_lt_of_le hθ with rfl | hθ_pos
  · by_cases hw : w = 0
    · simp [hw]
    · rw [ennKineticTerm_top_of_nonpos le_rfl hw]
      exact le_top
  · rw [ennKineticTerm_of_pos hθ_pos]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsq : 0 ≤ θ / 2 * (q - w / θ) ^ 2 := by positivity
    have hid : w ^ 2 / (2 * θ) - (q * w - q ^ 2 / 2 * θ) = θ / 2 * (q - w / θ) ^ 2 := by
      field_simp [hθ_pos.ne']
      ring
    linarith

/-- Pointwise dual inequality `ENNReal.ofReal (α * w - α ^ 2 / 2 * θ) ≤ ennKineticTerm θ w`
for all `0 ≤ α`, `0 ≤ θ`, and `w : ℝ`. -/
theorem ofReal_linear_sub_sq_le_ennKineticTerm {α θ : ℝ} (_hα : 0 ≤ α) (hθ : 0 ≤ θ) (w : ℝ) :
    ENNReal.ofReal (α * w - α ^ 2 / 2 * θ) ≤ ennKineticTerm θ w :=
  ofReal_mul_sub_sq_le_ennKineticTerm α hθ w

private lemma iSup_ofReal_linear_sub_sq_eq_top_of_neg {θ : ℝ} (hθ : θ < 0) (w : ℝ) :
    (⨆ q : ℝ, ENNReal.ofReal (q * w - q ^ 2 / 2 * θ)) = ⊤ := by
  rw [eq_top_iff]
  by_contra hne
  have hb : (⨆ q : ℝ, ENNReal.ofReal (q * w - q ^ 2 / 2 * θ)) < ⊤ := not_le.mp hne
  set b : ℝ≥0∞ := ⨆ q : ℝ, ENNReal.ofReal (q * w - q ^ 2 / 2 * θ)
  have hc : 0 < -θ / 2 := by linarith
  obtain ⟨q, hq_def⟩ : ∃ q : ℝ, q = (|w| + b.toReal + 1) / (-θ / 2) + 1 := ⟨_, rfl⟩
  have hq1 : 1 ≤ q := by
    have hnonneg : 0 ≤ (|w| + b.toReal + 1) / (-θ / 2) := by positivity
    linarith
  have hq_sq : q ≤ q ^ 2 := by nlinarith
  have hqc : q * (-θ / 2) = |w| + b.toReal + 1 + (-θ / 2) := by
    rw [hq_def, add_mul, div_mul_cancel₀ _ hc.ne', one_mul]
  have hqw : -(q * |w|) ≤ q * w := by
    have h0 : 0 ≤ q := by linarith
    nlinarith [neg_abs_le w]
  have hbound : b.toReal + 1 ≤ q * w - q ^ 2 / 2 * θ := by
    have hq0 : 0 ≤ q := by linarith
    have hqq : q * (q * (-θ / 2)) ≤ q ^ 2 * (-θ / 2) := by
      have hid : q * (q * (-θ / 2)) = q ^ 2 * (-θ / 2) := by ring
      exact le_of_eq hid
    have h1 : -(q * |w|) + q * (q * (-θ / 2)) = q * (b.toReal + 1 + (-θ / 2)) := by
      rw [hqc]; ring
    have h2 : b.toReal + 1 ≤ q * (b.toReal + 1 + (-θ / 2)) := by
      have hb0 : 0 ≤ b.toReal := ENNReal.toReal_nonneg
      nlinarith
    have h3 : q * w + q ^ 2 * (-θ / 2) = q * w - q ^ 2 / 2 * θ := by ring
    linarith
  have hlt : b < ENNReal.ofReal (q * w - q ^ 2 / 2 * θ) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hb.ne]
    rw [ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg]
    linarith
  exact lt_irrefl b
    (lt_of_lt_of_le hlt (le_iSup (fun q : ℝ ↦ ENNReal.ofReal (q * w - q ^ 2 / 2 * θ)) q))

private lemma ennKineticTerm_eq_iSup_real {θ w : ℝ} (hθ : 0 ≤ θ) (hw : w ≠ 0) :
    ennKineticTerm θ w = ⨆ q : ℝ, ENNReal.ofReal (q * w - q ^ 2 / 2 * θ) := by
  refine le_antisymm ?_ (iSup_le fun q ↦ ofReal_mul_sub_sq_le_ennKineticTerm q hθ w)
  rcases eq_or_lt_of_le hθ with rfl | hθ_pos
  · rw [ennKineticTerm_top_of_nonpos le_rfl hw]
    by_contra hne
    have hb : (⨆ q : ℝ, ENNReal.ofReal (q * w - q ^ 2 / 2 * 0)) < ⊤ := not_le.mp hne
    set b : ℝ≥0∞ := ⨆ q : ℝ, ENNReal.ofReal (q * w - q ^ 2 / 2 * 0)
    let q : ℝ := (b.toReal + 1) / w
    have hqw : q * w - q ^ 2 / 2 * 0 = b.toReal + 1 := by
      dsimp [q]
      field_simp [hw]
      ring
    have hlt : b < ENNReal.ofReal (q * w - q ^ 2 / 2 * 0) := by
      rw [hqw]
      conv_lhs => rw [← ENNReal.ofReal_toReal hb.ne]
      rw [ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg]
      linarith
    exact lt_irrefl b
      (lt_of_lt_of_le hlt (le_iSup (fun q : ℝ ↦ ENNReal.ofReal (q * w - q ^ 2 / 2 * 0)) q))
  · rw [ennKineticTerm_of_pos hθ_pos]
    refine le_iSup_of_le (w / θ) (ENNReal.ofReal_le_ofReal ?_)
    have hid : w / θ * w - (w / θ) ^ 2 / 2 * θ = w ^ 2 / (2 * θ) := by
      field_simp [hθ_pos.ne']
      ring
    exact le_of_eq hid.symm

/-- Dual variational representation of `Optimization.ennKineticTerm` as a countable supremum over
bounded nonnegative multipliers `α ≥ 0` for `0 ≤ θ` and `0 ≤ w`. -/
theorem ennKineticTerm_eq_iSup_nat {θ w : ℝ} (hθ : 0 ≤ θ) (hw : 0 ≤ w) :
    ennKineticTerm θ w = ⨆ n : ℕ, ENNReal.ofReal
      (let α := if θ = 0 then (n : ℝ) else min (n : ℝ) (w / θ); α * w - α ^ 2 / 2 * θ) := by
  refine le_antisymm ?_ (iSup_le fun n ↦ ?_)
  · rcases eq_or_lt_of_le hw with rfl | hw_pos
    · simp
    · rcases eq_or_lt_of_le hθ with rfl | hθ_pos
      · rw [ennKineticTerm_top_of_nonpos le_rfl hw_pos.ne']
        by_contra hne
        have hb : (⨆ n : ℕ, ENNReal.ofReal
            (let α := if (0 : ℝ) = 0 then (n : ℝ) else min (n : ℝ) (w / 0)
             α * w - α ^ 2 / 2 * 0)) < ⊤ := not_le.mp hne
        set b : ℝ≥0∞ := ⨆ n : ℕ, ENNReal.ofReal
          (let α := if (0 : ℝ) = 0 then (n : ℝ) else min (n : ℝ) (w / 0)
           α * w - α ^ 2 / 2 * 0)
        obtain ⟨n, hn⟩ := exists_nat_ge ((b.toReal + 1) / w)
        have hnw : b.toReal + 1 ≤ (n : ℝ) * w := by
          have := mul_le_mul_of_nonneg_right hn hw_pos.le
          rwa [div_mul_cancel₀ _ hw_pos.ne'] at this
        have hlt : b < ENNReal.ofReal
            (let α := if (0 : ℝ) = 0 then (n : ℝ) else min (n : ℝ) (w / 0)
             α * w - α ^ 2 / 2 * 0) := by
          simp only [↓reduceIte, mul_zero, sub_zero]
          conv_lhs => rw [← ENNReal.ofReal_toReal hb.ne]
          rw [ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg]
          linarith
        have hle_sup : ENNReal.ofReal
            (let α := if (0 : ℝ) = 0 then (n : ℝ) else min (n : ℝ) (w / 0)
             α * w - α ^ 2 / 2 * 0) ≤ b :=
          le_iSup (fun m : ℕ ↦ ENNReal.ofReal
            (let α := if (0 : ℝ) = 0 then (m : ℝ) else min (m : ℝ) (w / 0)
             α * w - α ^ 2 / 2 * 0)) n
        exact lt_irrefl b (lt_of_lt_of_le hlt hle_sup)
      · rw [ennKineticTerm_of_pos hθ_pos]
        obtain ⟨n, hn⟩ := exists_nat_ge (w / θ)
        refine le_iSup_of_le n (ENNReal.ofReal_le_ofReal ?_)
        have hmin : min (n : ℝ) (w / θ) = w / θ := min_eq_right hn
        simp only [hθ_pos.ne', ↓reduceIte, hmin]
        have hid : w / θ * w - (w / θ) ^ 2 / 2 * θ = w ^ 2 / (2 * θ) := by
          field_simp [hθ_pos.ne']
          ring
        exact le_of_eq hid.symm
  · dsimp only
    have hα : 0 ≤ if θ = 0 then (n : ℝ) else min (n : ℝ) (w / θ) := by
      split_ifs <;> positivity
    exact ofReal_linear_sub_sq_le_ennKineticTerm hα hθ w

/-- Joint convexity of `Optimization.ennKineticTerm` on `ℝ_{≥ 0} × ℝ`. -/
theorem ennKineticTerm_convex_comb_le {θ₁ θ₂ a b : ℝ} (hθ₁ : 0 ≤ θ₁) (hθ₂ : 0 ≤ θ₂)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (_hab : a + b = 1) (w₁ w₂ : ℝ) :
    ennKineticTerm (a * θ₁ + b * θ₂) (a * w₁ + b * w₂) ≤
      ENNReal.ofReal a * ennKineticTerm θ₁ w₁ + ENNReal.ofReal b * ennKineticTerm θ₂ w₂ := by
  by_cases hw : a * w₁ + b * w₂ = 0
  · simp [hw]
  · have hθ : 0 ≤ a * θ₁ + b * θ₂ := by positivity
    rw [ennKineticTerm_eq_iSup_real hθ hw]
    refine iSup_le fun q ↦ ?_
    set A : ℝ := q * w₁ - q ^ 2 / 2 * θ₁
    set B : ℝ := q * w₂ - q ^ 2 / 2 * θ₂
    have hcomb : q * (a * w₁ + b * w₂) - q ^ 2 / 2 * (a * θ₁ + b * θ₂) = a * A + b * B := by
      dsimp [A, B]; ring
    have hle : a * A + b * B ≤ a * max A 0 + b * max B 0 :=
      add_le_add (mul_le_mul_of_nonneg_left (le_max_left A 0) ha)
        (mul_le_mul_of_nonneg_left (le_max_left B 0) hb)
    calc
      ENNReal.ofReal (q * (a * w₁ + b * w₂) - q ^ 2 / 2 * (a * θ₁ + b * θ₂))
          = ENNReal.ofReal (a * A + b * B) := by rw [hcomb]
      _ ≤ ENNReal.ofReal (a * max A 0 + b * max B 0) := ENNReal.ofReal_le_ofReal hle
      _ = ENNReal.ofReal (a * max A 0) + ENNReal.ofReal (b * max B 0) :=
          ENNReal.ofReal_add (mul_nonneg ha (le_max_right A 0)) (mul_nonneg hb (le_max_right B 0))
      _ = ENNReal.ofReal a * ENNReal.ofReal (max A 0) +
            ENNReal.ofReal b * ENNReal.ofReal (max B 0) := by
          rw [ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hb]
      _ = ENNReal.ofReal a * ENNReal.ofReal A + ENNReal.ofReal b * ENNReal.ofReal B := by
          simp
      _ ≤ ENNReal.ofReal a * ennKineticTerm θ₁ w₁ + ENNReal.ofReal b * ennKineticTerm θ₂ w₂ :=
          add_le_add
            (mul_le_mul_of_nonneg_left (ofReal_mul_sub_sq_le_ennKineticTerm q hθ₁ w₁) bot_le)
            (mul_le_mul_of_nonneg_left (ofReal_mul_sub_sq_le_ennKineticTerm q hθ₂ w₂) bot_le)

private lemma eq_zero_of_ennKineticTerm_lt_top {θ w : ℝ} (hθ : θ ≤ 0)
    (hf : ennKineticTerm θ w < ⊤) : w = 0 := by
  by_contra hw
  rw [ennKineticTerm_top_of_nonpos hθ hw] at hf
  exact lt_irrefl ⊤ hf

/-- Exact characterization of midpoint equality in `Optimization.ennKineticTerm`: for `0 ≤ θ₁, θ₂`
with finite action values, midpoint equality holds if and only if `w₁ * θ₂ = w₂ * θ₁`. -/
theorem ennKineticTerm_midpoint_eq_iff {θ₁ θ₂ w₁ w₂ : ℝ} (hθ₁ : 0 ≤ θ₁) (hθ₂ : 0 ≤ θ₂)
    (hf₁ : ennKineticTerm θ₁ w₁ < ⊤) (hf₂ : ennKineticTerm θ₂ w₂ < ⊤) :
    ennKineticTerm ((θ₁ + θ₂) / 2) ((w₁ + w₂) / 2) =
      (ennKineticTerm θ₁ w₁ + ennKineticTerm θ₂ w₂) / 2 ↔ w₁ * θ₂ = w₂ * θ₁ := by
  have htwo : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  rcases eq_or_lt_of_le hθ₁ with rfl | hθ₁_pos
  · have hw₁ : w₁ = 0 := eq_zero_of_ennKineticTerm_lt_top le_rfl hf₁
    subst hw₁
    rcases eq_or_lt_of_le hθ₂ with rfl | hθ₂_pos
    · have hw₂ : w₂ = 0 := eq_zero_of_ennKineticTerm_lt_top le_rfl hf₂
      subst hw₂
      simp
    · have hhalf : 0 < (0 + θ₂) / 2 := by linarith
      rw [ennKineticTerm_of_pos hhalf, ennKineticTerm_zero_right, ennKineticTerm_of_pos hθ₂_pos]
      simp only [zero_add]
      rw [htwo, ← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hid : (w₂ / 2) ^ 2 / (2 * (θ₂ / 2)) = w₂ ^ 2 / (2 * θ₂) / 2 := by
        field_simp [hθ₂_pos.ne']
      rw [hid]
      simp
  · rcases eq_or_lt_of_le hθ₂ with rfl | hθ₂_pos
    · have hw₂ : w₂ = 0 := eq_zero_of_ennKineticTerm_lt_top le_rfl hf₂
      subst hw₂
      have hhalf : 0 < (θ₁ + 0) / 2 := by linarith
      rw [ennKineticTerm_of_pos hhalf, ennKineticTerm_of_pos hθ₁_pos, ennKineticTerm_zero_right]
      simp only [add_zero]
      rw [htwo, ← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hid : (w₁ / 2) ^ 2 / (2 * (θ₁ / 2)) = w₁ ^ 2 / (2 * θ₁) / 2 := by
        field_simp [hθ₁_pos.ne']
      rw [hid]
      simp
    · have hhalf : 0 < (θ₁ + θ₂) / 2 := by linarith
      rw [ennKineticTerm_of_pos hhalf, ennKineticTerm_of_pos hθ₁_pos, ennKineticTerm_of_pos hθ₂_pos,
        ← ENNReal.ofReal_add (by positivity) (by positivity), htwo]
      rw [← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
        ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)]
      have hdiff :
          (w₁ ^ 2 / (2 * θ₁) + w₂ ^ 2 / (2 * θ₂)) / 2 -
            ((w₁ + w₂) / 2) ^ 2 / (2 * ((θ₁ + θ₂) / 2)) =
          (w₁ * θ₂ - w₂ * θ₁) ^ 2 / (4 * θ₁ * θ₂ * (θ₁ + θ₂)) := by
        field_simp [hθ₁_pos.ne', hθ₂_pos.ne', (add_pos hθ₁_pos hθ₂_pos).ne']
        ring
      have hden : 0 < 4 * θ₁ * θ₂ * (θ₁ + θ₂) := by positivity
      constructor
      · intro heq
        have hzero : (w₁ * θ₂ - w₂ * θ₁) ^ 2 / (4 * θ₁ * θ₂ * (θ₁ + θ₂)) = 0 := by
          linarith [hdiff, heq]
        rw [div_eq_zero_iff] at hzero
        rcases hzero with hsq | hden0
        · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
        · exact absurd hden0 hden.ne'
      · intro hmul
        have hzero : (w₁ * θ₂ - w₂ * θ₁) ^ 2 / (4 * θ₁ * θ₂ * (θ₁ + θ₂)) = 0 := by
          simp [sub_eq_zero.mpr hmul]
        linarith [hdiff, hzero]

private lemma mul_sub_pos_of_ennKineticTerm_midpoint_eq {θ₁ θ₂ w₁ w₂ : ℝ}
    (hθ₁ : 0 ≤ θ₁) (hθ₂ : 0 ≤ θ₂) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (hf₁ : ennKineticTerm θ₁ w₁ < ⊤) (hf₂ : ennKineticTerm θ₂ w₂ < ⊤)
    (hmid : ennKineticTerm ((θ₁ + θ₂) / 2) ((w₁ + w₂) / 2) =
      (ennKineticTerm θ₁ w₁ + ennKineticTerm θ₂ w₂) / 2)
    (hw : w₁ ≠ w₂) : 0 < (w₁ - w₂) * (θ₁ - θ₂) := by
  wlog hlt : w₁ < w₂ generalizing θ₁ θ₂ w₁ w₂
  · have hgt : w₂ < w₁ := (lt_or_gt_of_ne hw).resolve_left hlt
    have hmid' : ennKineticTerm ((θ₂ + θ₁) / 2) ((w₂ + w₁) / 2) =
        (ennKineticTerm θ₂ w₂ + ennKineticTerm θ₁ w₁) / 2 := by
      simpa only [add_comm] using hmid
    have hres := this hθ₂ hθ₁ hw₂ hw₁ hf₂ hf₁ hmid' hw.symm hgt
    linarith
  have hcross : w₁ * θ₂ = w₂ * θ₁ :=
    (ennKineticTerm_midpoint_eq_iff hθ₁ hθ₂ hf₁ hf₂).mp hmid
  have hw₂_pos : 0 < w₂ := by linarith
  have hθ₂_pos : 0 < θ₂ := by
    by_contra hle
    exact hw₂_pos.ne' (eq_zero_of_ennKineticTerm_lt_top (not_lt.mp hle) hf₂)
  have hprod : 0 < w₂ * (θ₂ - θ₁) := by
    have hid : w₂ * (θ₂ - θ₁) = (w₂ - w₁) * θ₂ := by linear_combination hcross
    rw [hid]
    exact mul_pos (sub_pos.mpr hlt) hθ₂_pos
  have hθ_lt : θ₁ < θ₂ := sub_pos.mp ((mul_pos_iff_of_pos_left hw₂_pos).mp hprod)
  have hid2 : (w₁ - w₂) * (θ₁ - θ₂) = (w₂ - w₁) * (θ₂ - θ₁) := by ring
  rw [hid2]
  exact mul_pos (sub_pos.mpr hlt) (sub_pos.mpr hθ_lt)

/-- Strict same-sign monotonicity from midpoint equality: whenever `w₁ ≠ w₂` and both pairs
`(θ, w)` and `(η, w)` have finite kinetic energy and satisfy midpoint equality, both `θ₁ - θ₂`
and `η₁ - η₂` are nonzero with the same strict sign as `w₁ - w₂`. -/
theorem same_sign_of_ennKineticTerm_midpoint_eq {θ₁ θ₂ η₁ η₂ w₁ w₂ : ℝ}
    (hθ₁ : 0 ≤ θ₁) (hθ₂ : 0 ≤ θ₂) (hη₁ : 0 ≤ η₁) (hη₂ : 0 ≤ η₂)
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (hfθ₁ : ennKineticTerm θ₁ w₁ < ⊤) (hfθ₂ : ennKineticTerm θ₂ w₂ < ⊤)
    (hfη₁ : ennKineticTerm η₁ w₁ < ⊤) (hfη₂ : ennKineticTerm η₂ w₂ < ⊤)
    (hmidθ : ennKineticTerm ((θ₁ + θ₂) / 2) ((w₁ + w₂) / 2) =
      (ennKineticTerm θ₁ w₁ + ennKineticTerm θ₂ w₂) / 2)
    (hmidη : ennKineticTerm ((η₁ + η₂) / 2) ((w₁ + w₂) / 2) =
      (ennKineticTerm η₁ w₁ + ennKineticTerm η₂ w₂) / 2)
    (hw : w₁ ≠ w₂) :
    0 < (θ₁ - θ₂) * (η₁ - η₂) ∧ 0 < (w₁ - w₂) * (θ₁ - θ₂) := by
  have h1 : 0 < (w₁ - w₂) * (θ₁ - θ₂) :=
    mul_sub_pos_of_ennKineticTerm_midpoint_eq hθ₁ hθ₂ hw₁ hw₂ hfθ₁ hfθ₂ hmidθ hw
  have h2 : 0 < (w₁ - w₂) * (η₁ - η₂) :=
    mul_sub_pos_of_ennKineticTerm_midpoint_eq hη₁ hη₂ hw₁ hw₂ hfη₁ hfη₂ hmidη hw
  have hmul : 0 < (w₁ - w₂) ^ 2 * ((θ₁ - θ₂) * (η₁ - η₂)) := by
    have hid : (w₁ - w₂) ^ 2 * ((θ₁ - θ₂) * (η₁ - η₂)) =
        ((w₁ - w₂) * (θ₁ - θ₂)) * ((w₁ - w₂) * (η₁ - η₂)) := by ring
    rw [hid]
    exact mul_pos h1 h2
  have hwsq : 0 < (w₁ - w₂) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hw)
  exact ⟨(mul_pos_iff_of_pos_left hwsq).mp hmul, h1⟩

/-- Lower semicontinuity of `Optimization.ennKineticTerm` on `ℝ × ℝ`. -/
theorem lowerSemicontinuous_ennKineticTerm :
    LowerSemicontinuous (fun p : ℝ × ℝ ↦ ennKineticTerm p.1 p.2) := by
  let g : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ⨆ q : ℝ, ENNReal.ofReal (q * p.2 - q ^ 2 / 2 * p.1)
  have hg_lsc : LowerSemicontinuous g :=
    lowerSemicontinuous_iSup fun q ↦
      (ENNReal.continuous_ofReal.comp (by fun_prop)).lowerSemicontinuous
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro y
  rcases eq_or_lt_of_le (le_top : y ≤ ⊤) with rfl | hy
  · simp
  · have hset : {p : ℝ × ℝ | y < ennKineticTerm p.1 p.2} =
        {p : ℝ × ℝ | p.2 ≠ 0} ∩ {p : ℝ × ℝ | y < g p} := by
      ext p
      simp only [Set.mem_ofPred_eq, mem_inter_iff]
      constructor
      · intro hp
        have hp_ne : p.2 ≠ 0 := by
          intro hw0
          rw [hw0, ennKineticTerm_zero_right] at hp
          exact not_lt_zero hp
        refine ⟨hp_ne, ?_⟩
        rcases le_or_gt 0 p.1 with h1 | h1
        · dsimp [g]
          rwa [ennKineticTerm_eq_iSup_real h1 hp_ne] at hp
        · dsimp [g]
          rw [iSup_ofReal_linear_sub_sq_eq_top_of_neg h1 p.2]
          exact hy
      · rintro ⟨hp_ne, hgp⟩
        rcases le_or_gt 0 p.1 with h1 | h1
        · rw [ennKineticTerm_eq_iSup_real h1 hp_ne]
          exact hgp
        · rw [ennKineticTerm_top_of_nonpos h1.le hp_ne]
          exact hy
    change IsOpen {p : ℝ × ℝ | y < ennKineticTerm p.1 p.2}
    rw [hset]
    exact (isOpen_ne.preimage continuous_snd).inter
      ((lowerSemicontinuous_iff_isOpen_preimage.mp hg_lsc) y)

/-- Quadratic lower bound `ENNReal.ofReal (w ^ 2 / 2) ≤ ennKineticTerm θ w` whenever `0 ≤ θ ≤ 1`. -/
theorem ofReal_sq_div_two_le_ennKineticTerm {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (w : ℝ) :
    ENNReal.ofReal (w ^ 2 / 2) ≤ ennKineticTerm θ w := by
  by_cases hw : w = 0
  · simp [hw]
  · rcases eq_or_lt_of_le hθ₀ with rfl | hθ_pos
    · rw [ennKineticTerm_top_of_nonpos le_rfl hw]
      exact le_top
    · rw [ennKineticTerm_of_pos hθ_pos]
      refine ENNReal.ofReal_le_ofReal ?_
      exact div_le_div_of_nonneg_left (sq_nonneg w) (by positivity) (by linarith)

end PerspectiveFunctional

/-! ### 2. Discrete Dynamic Network Kinetic Action -/

section DiscreteDynamicFlows

/-- Discrete-time Benamou--Brenier kinetic action on a finite directed network with `k` time
steps, edge capacities `c : E → ℝ`, boundary vertex probability distributions `ρ₀ ρK : V → ℝ`,
interior vertex distributions `ρ : Fin (k - 1) → V → ℝ`, and edge momentum fluxes
`m : Fin k → E → ℝ`. -/
noncomputable def discreteKineticAction {V E : Type*} [Fintype E] (k : ℕ)
    (tail head : E → V) (c : E → ℝ) (ρ₀ ρK : V → ℝ)
    (ρ : Fin (k - 1) → V → ℝ) (m : Fin k → E → ℝ) : ℝ≥0∞ :=
  ∑ i : Fin k, ∑ e : E,
    ENNReal.ofReal (c e)⁻¹ *
      ennKineticTerm
        ((midpointEdgeDensity tail head (fullDensityTrajectory k ρ₀ ρK ρ i.castSucc) e +
          midpointEdgeDensity tail head (fullDensityTrajectory k ρ₀ ρK ρ i.succ) e) / 2)
        (m i e)

/-- Definitional unfolding of `Optimization.discreteKineticAction`. -/
theorem discreteKineticAction_def {V E : Type*} [Fintype E] (k : ℕ)
    (tail head : E → V) (c : E → ℝ) (ρ₀ ρK : V → ℝ)
    (ρ : Fin (k - 1) → V → ℝ) (m : Fin k → E → ℝ) :
    discreteKineticAction k tail head c ρ₀ ρK ρ m =
      ∑ i : Fin k, ∑ e : E,
        ENNReal.ofReal (c e)⁻¹ *
          ennKineticTerm
            ((midpointEdgeDensity tail head (fullDensityTrajectory k ρ₀ ρK ρ i.castSucc) e +
              midpointEdgeDensity tail head (fullDensityTrajectory k ρ₀ ρK ρ i.succ) e) / 2)
            (m i e) := rfl

/-- Admissible discrete dynamic flows connecting boundary vertex distributions `ρ₀` and `ρK`
over `k` time steps. -/
def admissibleDiscreteFlows {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (k : ℕ)
    (tail head : E → V) (ρ₀ ρK : V → ℝ) :
    Set ((Fin (k - 1) → V → ℝ) × (Fin k → E → ℝ)) :=
  {p | (∀ j, p.1 j ∈ networkSimplex V) ∧ timeStepDiff k ρ₀ ρK p.1 = blockDivergence k tail head p.2}

/-- Definitional unfolding of `Optimization.admissibleDiscreteFlows`. -/
theorem admissibleDiscreteFlows_def {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (k : ℕ)
    (tail head : E → V) (ρ₀ ρK : V → ℝ) :
    admissibleDiscreteFlows k tail head ρ₀ ρK =
      {p | (∀ j, p.1 j ∈ networkSimplex V) ∧
        timeStepDiff k ρ₀ ρK p.1 = blockDivergence k tail head p.2} := rfl

/-- Membership characterization for `Optimization.admissibleDiscreteFlows`. -/
@[simp, grind =]
theorem mem_admissibleDiscreteFlows_iff {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (k : ℕ) (tail head : E → V) (ρ₀ ρK : V → ℝ)
    (p : (Fin (k - 1) → V → ℝ) × (Fin k → E → ℝ)) :
    p ∈ admissibleDiscreteFlows k tail head ρ₀ ρK ↔
      (∀ j, p.1 j ∈ networkSimplex V) ∧
        timeStepDiff k ρ₀ ρK p.1 = blockDivergence k tail head p.2 :=
  Iff.rfl

/-- Convexity of the admissible discrete flow set `Optimization.admissibleDiscreteFlows`. -/
theorem convex_admissibleDiscreteFlows {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (k : ℕ) (tail head : E → V) (ρ₀ ρK : V → ℝ) :
    Convex ℝ (admissibleDiscreteFlows k tail head ρ₀ ρK) := by
  rintro ⟨ρ₁, m₁⟩ ⟨hρ₁, hm₁⟩ ⟨ρ₂, m₂⟩ ⟨hρ₂, hm₂⟩ a b ha hb hab
  refine ⟨fun j ↦ convex_networkSimplex V (hρ₁ j) (hρ₂ j) ha hb hab, ?_⟩
  change timeStepDiff k ρ₀ ρK (a • ρ₁ + b • ρ₂) = blockDivergence k tail head (a • m₁ + b • m₂)
  rw [timeStepDiff_eq_linear_add, (timeStepDiffLinear k).map_add,
    (timeStepDiffLinear k).map_smul, (timeStepDiffLinear k).map_smul,
    ← one_smul ℝ (timeStepDiffOffset k ρ₀ ρK), ← hab, add_smul]
  have h1 : a • timeStepDiffLinear k ρ₁ + a • timeStepDiffOffset k ρ₀ ρK =
      a • timeStepDiff k ρ₀ ρK ρ₁ := by
    rw [← smul_add, ← timeStepDiff_eq_linear_add]
  have h2 : b • timeStepDiffLinear k ρ₂ + b • timeStepDiffOffset k ρ₀ ρK =
      b • timeStepDiff k ρ₀ ρK ρ₂ := by
    rw [← smul_add, ← timeStepDiff_eq_linear_add]
  calc
    a • timeStepDiffLinear k ρ₁ + b • timeStepDiffLinear k ρ₂ +
        (a • timeStepDiffOffset k ρ₀ ρK + b • timeStepDiffOffset k ρ₀ ρK)
        = (a • timeStepDiffLinear k ρ₁ + a • timeStepDiffOffset k ρ₀ ρK) +
            (b • timeStepDiffLinear k ρ₂ + b • timeStepDiffOffset k ρ₀ ρK) := by abel
    _ = a • timeStepDiff k ρ₀ ρK ρ₁ + b • timeStepDiff k ρ₀ ρK ρ₂ := by rw [h1, h2]
    _ = a • blockDivergence k tail head m₁ + b • blockDivergence k tail head m₂ := by
        rw [hm₁, hm₂]
    _ = blockDivergence k tail head (a • m₁ + b • m₂) := by
        rw [(blockDivergence k tail head).map_add, (blockDivergence k tail head).map_smul,
          (blockDivergence k tail head).map_smul]

/-- Closedness of the admissible discrete flow set `Optimization.admissibleDiscreteFlows`. -/
theorem isClosed_admissibleDiscreteFlows {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (k : ℕ) (tail head : E → V) (ρ₀ ρK : V → ℝ) :
    IsClosed (admissibleDiscreteFlows k tail head ρ₀ ρK) := by
  have h1 : IsClosed {p : (Fin (k - 1) → V → ℝ) × (Fin k → E → ℝ) |
      ∀ j, p.1 j ∈ networkSimplex V} := by
    rw [show {p : (Fin (k - 1) → V → ℝ) × (Fin k → E → ℝ) | ∀ j, p.1 j ∈ networkSimplex V} =
        ⋂ j : Fin (k - 1), (fun p : (Fin (k - 1) → V → ℝ) × (Fin k → E → ℝ) ↦ p.1 j) ⁻¹'
          networkSimplex V by ext p; simp]
    exact isClosed_iInter fun j ↦ (isClosed_networkSimplex V).preimage
      ((continuous_apply j).comp continuous_fst)
  have hcont_full : ∀ s : Fin (k + 1), ∀ v : V,
      Continuous (fun p : (Fin (k - 1) → V → ℝ) × (Fin k → E → ℝ) ↦
        fullDensityTrajectory k ρ₀ ρK p.1 s v) := by
    intro s v
    simp only [fullDensityTrajectory_def]
    split_ifs <;> fun_prop
  have hcont_diff : Continuous (fun p : (Fin (k - 1) → V → ℝ) × (Fin k → E → ℝ) ↦
      timeStepDiff k ρ₀ ρK p.1) := by
    refine continuous_pi fun i ↦ continuous_pi fun v ↦ ?_
    simp only [timeStepDiff_apply, Pi.sub_apply]
    exact (hcont_full i.succ v).sub (hcont_full i.castSucc v)
  have hcont_div : Continuous (fun p : (Fin (k - 1) → V → ℝ) × (Fin k → E → ℝ) ↦
      blockDivergence k tail head p.2) := by
    refine continuous_pi fun i ↦ continuous_pi fun v ↦ ?_
    simp only [blockDivergence_apply, networkDivergence_apply]
    fun_prop
  exact h1.inter (isClosed_eq hcont_diff hcont_div)

private lemma fullDensityTrajectory_nonneg {V : Type*} (k : ℕ) {ρ₀ ρK : V → ℝ}
    (hρ₀ : ∀ v, 0 ≤ ρ₀ v) (hρK : ∀ v, 0 ≤ ρK v)
    {ρ : Fin (k - 1) → V → ℝ} (hρ : ∀ j v, 0 ≤ ρ j v) (i : Fin (k + 1)) (v : V) :
    0 ≤ fullDensityTrajectory k ρ₀ ρK ρ i v := by
  rw [fullDensityTrajectory_def]
  dsimp only
  split_ifs
  · exact hρ₀ v
  · exact hρK v
  · exact hρ _ v

private lemma midpointEdgeDensity_fullDensity_comb {V E : Type*} (k : ℕ) (tail head : E → V)
    (ρ₀ ρK : V → ℝ) (ρ₁ ρ₂ : Fin (k - 1) → V → ℝ) (a b : ℝ) (hab : a + b = 1)
    (i : Fin k) (e : E) :
    (midpointEdgeDensity tail head
        (fullDensityTrajectory k ρ₀ ρK (a • ρ₁ + b • ρ₂) i.castSucc) e +
      midpointEdgeDensity tail head
        (fullDensityTrajectory k ρ₀ ρK (a • ρ₁ + b • ρ₂) i.succ) e) / 2 =
      a * ((midpointEdgeDensity tail head (fullDensityTrajectory k ρ₀ ρK ρ₁ i.castSucc) e +
        midpointEdgeDensity tail head (fullDensityTrajectory k ρ₀ ρK ρ₁ i.succ) e) / 2) +
      b * ((midpointEdgeDensity tail head (fullDensityTrajectory k ρ₀ ρK ρ₂ i.castSucc) e +
        midpointEdgeDensity tail head (fullDensityTrajectory k ρ₀ ρK ρ₂ i.succ) e) / 2) := by
  have hpt : ∀ s : Fin (k + 1), ∀ v : V,
      fullDensityTrajectory k ρ₀ ρK (a • ρ₁ + b • ρ₂) s v =
        a * fullDensityTrajectory k ρ₀ ρK ρ₁ s v + b * fullDensityTrajectory k ρ₀ ρK ρ₂ s v := by
    intro s v
    simp only [fullDensityTrajectory_def]
    split_ifs
    · calc
        ρ₀ v = (a + b) * ρ₀ v := by rw [hab, one_mul]
        _ = a * ρ₀ v + b * ρ₀ v := by ring
    · calc
        ρK v = (a + b) * ρK v := by rw [hab, one_mul]
        _ = a * ρK v + b * ρK v := by ring
    · simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  simp only [midpointEdgeDensity_apply, hpt]
  ring

/-- Convexity inequality for `Optimization.discreteKineticAction`. -/
theorem discreteKineticAction_convex_comb_le {V E : Type*} [Fintype E] (k : ℕ)
    (tail head : E → V) (c : E → ℝ) {ρ₀ ρK : V → ℝ}
    (hρ₀ : ∀ v, 0 ≤ ρ₀ v) (hρK : ∀ v, 0 ≤ ρK v)
    {ρ₁ ρ₂ : Fin (k - 1) → V → ℝ} (hρ₁ : ∀ j v, 0 ≤ ρ₁ j v) (hρ₂ : ∀ j v, 0 ≤ ρ₂ j v)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (m₁ m₂ : Fin k → E → ℝ) :
    discreteKineticAction k tail head c ρ₀ ρK (a • ρ₁ + b • ρ₂) (a • m₁ + b • m₂) ≤
      ENNReal.ofReal a * discreteKineticAction k tail head c ρ₀ ρK ρ₁ m₁ +
        ENNReal.ofReal b * discreteKineticAction k tail head c ρ₀ ρK ρ₂ m₂ := by
  simp only [discreteKineticAction, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun e _ ↦ ?_
  have hθ₁ : 0 ≤ (midpointEdgeDensity tail head (fullDensityTrajectory k ρ₀ ρK ρ₁ i.castSucc) e +
      midpointEdgeDensity tail head (fullDensityTrajectory k ρ₀ ρK ρ₁ i.succ) e) / 2 := by
    simp only [midpointEdgeDensity_apply]
    have h0 := fullDensityTrajectory_nonneg k hρ₀ hρK hρ₁ i.castSucc (tail e)
    have h1 := fullDensityTrajectory_nonneg k hρ₀ hρK hρ₁ i.castSucc (head e)
    have h2 := fullDensityTrajectory_nonneg k hρ₀ hρK hρ₁ i.succ (tail e)
    have h3 := fullDensityTrajectory_nonneg k hρ₀ hρK hρ₁ i.succ (head e)
    linarith
  have hθ₂ : 0 ≤ (midpointEdgeDensity tail head (fullDensityTrajectory k ρ₀ ρK ρ₂ i.castSucc) e +
      midpointEdgeDensity tail head (fullDensityTrajectory k ρ₀ ρK ρ₂ i.succ) e) / 2 := by
    simp only [midpointEdgeDensity_apply]
    have h0 := fullDensityTrajectory_nonneg k hρ₀ hρK hρ₂ i.castSucc (tail e)
    have h1 := fullDensityTrajectory_nonneg k hρ₀ hρK hρ₂ i.castSucc (head e)
    have h2 := fullDensityTrajectory_nonneg k hρ₀ hρK hρ₂ i.succ (tail e)
    have h3 := fullDensityTrajectory_nonneg k hρ₀ hρK hρ₂ i.succ (head e)
    linarith
  rw [midpointEdgeDensity_fullDensity_comb k tail head ρ₀ ρK ρ₁ ρ₂ a b hab i e]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hterm := ennKineticTerm_convex_comb_le hθ₁ hθ₂ ha hb hab (m₁ i e) (m₂ i e)
  calc
    ENNReal.ofReal (c e)⁻¹ * ennKineticTerm _ (a * m₁ i e + b * m₂ i e)
        ≤ ENNReal.ofReal (c e)⁻¹ *
            (ENNReal.ofReal a * ennKineticTerm _ (m₁ i e) +
              ENNReal.ofReal b * ennKineticTerm _ (m₂ i e)) :=
          mul_le_mul_of_nonneg_left hterm bot_le
    _ = ENNReal.ofReal a * (ENNReal.ofReal (c e)⁻¹ * ennKineticTerm _ (m₁ i e)) +
          ENNReal.ofReal b * (ENNReal.ofReal (c e)⁻¹ * ennKineticTerm _ (m₂ i e)) := by
          ring

/-- Real-valued convexity of `Optimization.discreteKineticAction` on the finite-action
admissible domain. -/
theorem convexOn_discreteKineticAction {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (k : ℕ) (tail head : E → V) (c : E → ℝ) {ρ₀ ρK : V → ℝ}
    (hρ₀ : ρ₀ ∈ networkSimplex V) (hρK : ρK ∈ networkSimplex V) :
    ConvexOn ℝ
      {p : (Fin (k - 1) → V → ℝ) × (Fin k → E → ℝ) |
        p ∈ admissibleDiscreteFlows k tail head ρ₀ ρK ∧
          discreteKineticAction k tail head c ρ₀ ρK p.1 p.2 < ⊤}
      (fun p ↦ (discreteKineticAction k tail head c ρ₀ ρK p.1 p.2).toReal) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨ρ₁, m₁⟩ ⟨hp₁, hf₁⟩ ⟨ρ₂, m₂⟩ ⟨hp₂, hf₂⟩ a b ha hb hab
    refine ⟨convex_admissibleDiscreteFlows k tail head ρ₀ ρK hp₁ hp₂ ha hb hab, ?_⟩
    have hle := discreteKineticAction_convex_comb_le k tail head c
      hρ₀.1 hρK.1 (fun j v ↦ (hp₁.1 j).1 v) (fun j v ↦ (hp₂.1 j).1 v) ha hb hab m₁ m₂
    exact lt_of_le_of_lt hle (ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf₁,
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf₂⟩)
  · rintro ⟨ρ₁, m₁⟩ ⟨hp₁, hf₁⟩ ⟨ρ₂, m₂⟩ ⟨hp₂, hf₂⟩ a b ha hb hab
    have hle := discreteKineticAction_convex_comb_le k tail head c
      hρ₀.1 hρK.1 (fun j v ↦ (hp₁.1 j).1 v) (fun j v ↦ (hp₂.1 j).1 v) ha hb hab m₁ m₂
    have hrhs : ENNReal.ofReal a * discreteKineticAction k tail head c ρ₀ ρK ρ₁ m₁ +
        ENNReal.ofReal b * discreteKineticAction k tail head c ρ₀ ρK ρ₂ m₂ ≠ ⊤ :=
      (ENNReal.add_lt_top.mpr
        ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf₁,
          ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf₂⟩).ne
    have htoReal := ENNReal.toReal_mono hrhs hle
    rw [ENNReal.toReal_add (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf₁).ne
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf₂).ne,
      ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb] at htoReal
    exact htoReal

/-- Lower semicontinuity of `Optimization.discreteKineticAction`. -/
theorem lowerSemicontinuous_discreteKineticAction {V E : Type*} [Fintype E]
    (k : ℕ) (tail head : E → V) (c : E → ℝ) (ρ₀ ρK : V → ℝ) :
    LowerSemicontinuous (fun p : (Fin (k - 1) → V → ℝ) × (Fin k → E → ℝ) ↦
      discreteKineticAction k tail head c ρ₀ ρK p.1 p.2) := by
  refine lowerSemicontinuous_sum fun i _ ↦ lowerSemicontinuous_sum fun e _ ↦ ?_
  have hcont_full : ∀ s : Fin (k + 1), ∀ v : V,
      Continuous (fun p : (Fin (k - 1) → V → ℝ) × (Fin k → E → ℝ) ↦
        fullDensityTrajectory k ρ₀ ρK p.1 s v) := by
    intro s v
    simp only [fullDensityTrajectory_def]
    split_ifs <;> fun_prop
  have hcont_pair : Continuous (fun p : (Fin (k - 1) → V → ℝ) × (Fin k → E → ℝ) ↦
      ((midpointEdgeDensity tail head (fullDensityTrajectory k ρ₀ ρK p.1 i.castSucc) e +
        midpointEdgeDensity tail head (fullDensityTrajectory k ρ₀ ρK p.1 i.succ) e) / 2,
       p.2 i e)) := by
    refine Continuous.prodMk ?_
      ((continuous_apply e).comp ((continuous_apply i).comp continuous_snd))
    simp only [midpointEdgeDensity_apply]
    have h1 := (hcont_full i.castSucc (tail e)).add (hcont_full i.castSucc (head e))
    have h2 := (hcont_full i.succ (tail e)).add (hcont_full i.succ (head e))
    exact ((h1.div_const 2).add (h2.div_const 2)).div_const 2
  have hlsc_term : LowerSemicontinuous (fun p : (Fin (k - 1) → V → ℝ) × (Fin k → E → ℝ) ↦
      ennKineticTerm
        ((midpointEdgeDensity tail head (fullDensityTrajectory k ρ₀ ρK p.1 i.castSucc) e +
          midpointEdgeDensity tail head (fullDensityTrajectory k ρ₀ ρK p.1 i.succ) e) / 2)
        (p.2 i e)) :=
    lowerSemicontinuous_ennKineticTerm.comp hcont_pair
  exact (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp_lowerSemicontinuous
    hlsc_term mul_right_mono

private lemma stepMidpointDensity_nonneg {V E : Type*} [Fintype V] (k : ℕ) (tail head : E → V)
    {ρ₀ ρK : V → ℝ} (hρ₀ : ρ₀ ∈ networkSimplex V) (hρK : ρK ∈ networkSimplex V)
    {ρ : Fin (k - 1) → V → ℝ} (hρ : ∀ j, ρ j ∈ networkSimplex V) (i : Fin k) (e : E) :
    0 ≤ (midpointEdgeDensity tail head (fullDensityTrajectory k ρ₀ ρK ρ i.castSucc) e +
      midpointEdgeDensity tail head (fullDensityTrajectory k ρ₀ ρK ρ i.succ) e) / 2 :=
  div_nonneg (add_nonneg
    (midpointEdgeDensity_nonneg tail head
      (fullDensityTrajectory_mem_networkSimplex k hρ₀ hρK hρ i.castSucc) e)
    (midpointEdgeDensity_nonneg tail head
      (fullDensityTrajectory_mem_networkSimplex k hρ₀ hρK hρ i.succ) e))
    (by norm_num)

private lemma stepMidpointDensity_le_one {V E : Type*} [Fintype V] (k : ℕ) (tail head : E → V)
    {ρ₀ ρK : V → ℝ} (hρ₀ : ρ₀ ∈ networkSimplex V) (hρK : ρK ∈ networkSimplex V)
    {ρ : Fin (k - 1) → V → ℝ} (hρ : ∀ j, ρ j ∈ networkSimplex V) (i : Fin k) (e : E) :
    (midpointEdgeDensity tail head (fullDensityTrajectory k ρ₀ ρK ρ i.castSucc) e +
      midpointEdgeDensity tail head (fullDensityTrajectory k ρ₀ ρK ρ i.succ) e) / 2 ≤ 1 := by
  linarith [midpointEdgeDensity_le_one tail head
      (fullDensityTrajectory_mem_networkSimplex k hρ₀ hρK hρ i.castSucc) e,
    midpointEdgeDensity_le_one tail head
      (fullDensityTrajectory_mem_networkSimplex k hρ₀ hρK hρ i.succ) e]

/-- **Compactness of sublevel sets of the discrete dynamic kinetic action.** Under positive
conductances `0 < c e` and simplex boundary densities `ρ₀, ρK ∈ networkSimplex V`, every finite
sublevel set `{p ∈ admissibleDiscreteFlows k tail head ρ₀ ρK |
discreteKineticAction k tail head c ρ₀ ρK p.1 p.2 ≤ ENNReal.ofReal M}` is compact. -/
theorem isCompact_sublevelSet_discreteKineticAction {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] (k : ℕ) (tail head : E → V) (c : E → ℝ) (hc : ∀ e, 0 < c e)
    {ρ₀ ρK : V → ℝ} (hρ₀ : ρ₀ ∈ networkSimplex V) (hρK : ρK ∈ networkSimplex V) (M : ℝ) :
    IsCompact (admissibleDiscreteFlows k tail head ρ₀ ρK ∩
      {p | discreteKineticAction k tail head c ρ₀ ρK p.1 p.2 ≤ ENNReal.ofReal M}) := by
  let Mpos : ℝ := max M 0
  have hMpos_nn : 0 ≤ Mpos := le_max_right M 0
  have hM_eq : ENNReal.ofReal M = ENNReal.ofReal Mpos := by
    rcases le_total 0 M with h | h <;> simp [Mpos, h]
  let S : Set ((Fin (k - 1) → V → ℝ) × (Fin k → E → ℝ)) :=
    admissibleDiscreteFlows k tail head ρ₀ ρK ∩
      {p | discreteKineticAction k tail head c ρ₀ ρK p.1 p.2 ≤ ENNReal.ofReal M}
  have hS_closed : IsClosed S :=
    (isClosed_admissibleDiscreteFlows k tail head ρ₀ ρK).inter
      ((lowerSemicontinuous_iff_isClosed_preimage.mp
        (lowerSemicontinuous_discreteKineticAction k tail head c ρ₀ ρK)) (ENNReal.ofReal M))
  let Kbox : Set ((Fin (k - 1) → V → ℝ) × (Fin k → E → ℝ)) :=
    (Set.pi Set.univ (fun _ : Fin (k - 1) ↦ networkSimplex V)) ×ˢ
      (Set.pi Set.univ (fun _ : Fin k ↦
        Set.pi Set.univ (fun e : E ↦ Icc (-√(2 * c e * Mpos)) (√(2 * c e * Mpos)))))
  have hKbox_compact : IsCompact Kbox :=
    (isCompact_univ_pi fun _ ↦ isCompact_networkSimplex V).prod
      (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun e ↦ isCompact_Icc)
  have hS_sub : S ⊆ Kbox := by
    rintro ⟨ρ, m⟩ ⟨hp_adm, hp_le⟩
    refine ⟨fun j _ ↦ hp_adm.1 j, fun i _ e _ ↦ ?_⟩
    have hθ0 := stepMidpointDensity_nonneg k tail head hρ₀ hρK hp_adm.1 i e
    have hθ1 := stepMidpointDensity_le_one k tail head hρ₀ hρK hp_adm.1 i e
    have hquad : ENNReal.ofReal (m i e ^ 2 / 2) ≤ ennKineticTerm _ (m i e) :=
      ofReal_sq_div_two_le_ennKineticTerm hθ0 hθ1 (m i e)
    have hcinv_nonneg : 0 ≤ (c e)⁻¹ := (inv_pos.mpr (hc e)).le
    let fstep : Fin k → E → ℝ≥0∞ := fun i' e' ↦ ENNReal.ofReal (c e')⁻¹ * ennKineticTerm
      ((midpointEdgeDensity tail head (fullDensityTrajectory k ρ₀ ρK ρ i'.castSucc) e' +
        midpointEdgeDensity tail head (fullDensityTrajectory k ρ₀ ρK ρ i'.succ) e') / 2)
      (m i' e')
    have hstep1 : fstep i e ≤ ∑ e' : E, fstep i e' :=
      Finset.single_le_sum (f := fstep i) (fun _ _ ↦ bot_le) (Finset.mem_univ e)
    have hstep2 : (∑ e' : E, fstep i e') ≤ ∑ i' : Fin k, ∑ e' : E, fstep i' e' :=
      Finset.single_le_sum (f := fun i' ↦ ∑ e' : E, fstep i' e')
        (fun _ _ ↦ bot_le) (Finset.mem_univ i)
    have hterm_le : ENNReal.ofReal ((c e)⁻¹ * (m i e ^ 2 / 2)) ≤ ENNReal.ofReal Mpos := by
      calc
        ENNReal.ofReal ((c e)⁻¹ * (m i e ^ 2 / 2))
            = ENNReal.ofReal (c e)⁻¹ * ENNReal.ofReal (m i e ^ 2 / 2) :=
              ENNReal.ofReal_mul hcinv_nonneg
        _ ≤ ENNReal.ofReal (c e)⁻¹ * ennKineticTerm _ (m i e) :=
              mul_le_mul_of_nonneg_left hquad bot_le
        _ ≤ ∑ i' : Fin k, ∑ e' : E, fstep i' e' := hstep1.trans hstep2
        _ ≤ ENNReal.ofReal M := hp_le
        _ = ENNReal.ofReal Mpos := hM_eq
    have hreal_le : (c e)⁻¹ * (m i e ^ 2 / 2) ≤ Mpos :=
      (ENNReal.ofReal_le_ofReal_iff hMpos_nn).mp hterm_le
    have hsq_le : m i e ^ 2 ≤ √(2 * c e * Mpos) ^ 2 := by
      have hce_pos : 0 < c e := hc e
      rw [Real.sq_sqrt (mul_nonneg (mul_nonneg (by norm_num) hce_pos.le) hMpos_nn)]
      calc
        m i e ^ 2 = c e * (2 * ((c e)⁻¹ * (m i e ^ 2 / 2))) := by field_simp [hce_pos.ne']
        _ ≤ c e * (2 * Mpos) := by nlinarith
        _ = 2 * c e * Mpos := by ring
    exact abs_le_of_sq_le_sq' hsq_le (Real.sqrt_nonneg _)
  exact hKbox_compact.of_isClosed_subset hS_closed hS_sub

/-- **Existence of an optimal discrete dynamic network flow.** Whenever every edge has positive
conductance `0 < c e`, the boundary densities `ρ₀, ρK` lie in `networkSimplex V`, and at least one
admissible flow has finite kinetic action, `Optimization.discreteKineticAction` attains its minimum
on `Optimization.admissibleDiscreteFlows`. -/
theorem exists_isMinOn_discreteKineticAction {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] (k : ℕ) (tail head : E → V) (c : E → ℝ) (hc : ∀ e, 0 < c e)
    {ρ₀ ρK : V → ℝ} (hρ₀ : ρ₀ ∈ networkSimplex V) (hρK : ρK ∈ networkSimplex V)
    (hne : ∃ p₀ ∈ admissibleDiscreteFlows k tail head ρ₀ ρK,
      discreteKineticAction k tail head c ρ₀ ρK p₀.1 p₀.2 < ⊤) :
    ∃ p ∈ admissibleDiscreteFlows k tail head ρ₀ ρK,
      IsMinOn (fun q ↦ discreteKineticAction k tail head c ρ₀ ρK q.1 q.2)
        (admissibleDiscreteFlows k tail head ρ₀ ρK) p ∧
      discreteKineticAction k tail head c ρ₀ ρK p.1 p.2 < ⊤ := by
  obtain ⟨p₀, hp₀_mem, hp₀_lt⟩ := hne
  let M : ℝ := (discreteKineticAction k tail head c ρ₀ ρK p₀.1 p₀.2).toReal
  have hM_eq : ENNReal.ofReal M = discreteKineticAction k tail head c ρ₀ ρK p₀.1 p₀.2 :=
    ENNReal.ofReal_toReal hp₀_lt.ne
  let S : Set ((Fin (k - 1) → V → ℝ) × (Fin k → E → ℝ)) :=
    admissibleDiscreteFlows k tail head ρ₀ ρK ∩
      {p | discreteKineticAction k tail head c ρ₀ ρK p.1 p.2 ≤ ENNReal.ofReal M}
  have hS_compact : IsCompact S :=
    isCompact_sublevelSet_discreteKineticAction k tail head c hc hρ₀ hρK M
  have hp₀_S : p₀ ∈ S := ⟨hp₀_mem, le_of_eq hM_eq.symm⟩
  obtain ⟨p, hp_S, hp_min⟩ := LowerSemicontinuousOn.exists_isMinOn ⟨p₀, hp₀_S⟩ hS_compact
    ((lowerSemicontinuous_discreteKineticAction k tail head c ρ₀ ρK).lowerSemicontinuousOn S)
  refine ⟨p, hp_S.1, fun q hq ↦ ?_, lt_of_le_of_lt hp_S.2 ENNReal.ofReal_lt_top⟩
  by_cases hq_le : discreteKineticAction k tail head c ρ₀ ρK q.1 q.2 ≤ ENNReal.ofReal M
  · exact hp_min ⟨hq, hq_le⟩
  · exact hp_S.2.trans (le_of_not_ge hq_le)

/-- **Divergence surjectivity on connected graphs.** When
`(underlyingSimpleGraph tail head).Connected`, every vertex vector `g : V → ℝ` with zero total mass
`∑ v : V, g v = 0` is the network divergence `networkDivergence tail head m` of some edge flux
`m : E → ℝ`. -/
theorem exists_networkDivergence_eq_of_connected {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] (tail head : E → V)
    (hconn : (underlyingSimpleGraph tail head).Connected)
    {g : V → ℝ} (hg : ∑ v : V, g v = 0) :
    ∃ m : E → ℝ, networkDivergence tail head m = g := by
  classical
  let L : EuclideanSpace ℝ E →ₗ[ℝ] EuclideanSpace ℝ V :=
    { toFun := fun m ↦ WithLp.toLp 2 (networkDivergence tail head (WithLp.ofLp m))
      map_add' := fun m₁ m₂ ↦ by ext v; simp [Finset.sum_add_distrib]; ring
      map_smul' := fun r m ↦ by
        ext v
        simp only [networkDivergence_apply, PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum,
          RingHom.id_apply]
        ring }
  have horth : ∀ x ∈ (LinearMap.range L)ᗮ, ∀ u v : V, x u = x v := by
    intro x hx u v
    have hgrad : ∀ e : E, x (head e) = x (tail e) := by
      intro e
      let me : EuclideanSpace ℝ E := WithLp.toLp 2 (Pi.single e 1)
      have hinner : ⟪L me, x⟫_ℝ = 0 := (Submodule.mem_orthogonal _ _).mp hx (L me) ⟨me, rfl⟩
      have hdot : ⟪L me, x⟫_ℝ = x (head e) - x (tail e) := by
        simp only [L, LinearMap.coe_mk, AddHom.coe_mk, PiLp.inner_apply, RCLike.inner_apply,
          conj_trivial, me]
        have hcomm : ∑ w : V, x w * networkDivergence tail head (Pi.single e 1) w =
            dotProduct (networkDivergence tail head (Pi.single e 1)) (WithLp.ofLp x) := by
          simp [dotProduct, mul_comm]
        rw [hcomm, dotProduct_networkDivergence, dotProduct_comm, dotProduct_single, mul_one,
          networkGradient_apply]
      linarith
    have hadj_eq : ∀ a b : V, (underlyingSimpleGraph tail head).Adj a b → x a = x b := by
      rintro a b ⟨_, e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact (hgrad e).symm
      · exact hgrad e
    obtain ⟨w⟩ := hconn.preconnected u v
    induction w with
    | nil => rfl
    | @cons a b c hab _ ih => exact (hadj_eq a b hab).trans ih
  let y : EuclideanSpace ℝ V := WithLp.toLp 2 g
  have hy_mem : y ∈ (LinearMap.range L)ᗮᗮ := by
    rw [Submodule.mem_orthogonal]
    intro x hx
    rcases isEmpty_or_nonempty V with hV | ⟨⟨r⟩⟩
    · simp [PiLp.inner_apply]
    · have hx_const : ∀ v : V, x v = x r := fun v ↦ horth x hx v r
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, y]
      calc
        ∑ v : V, g v * x v = ∑ v : V, g v * x r :=
          Finset.sum_congr rfl fun v _ ↦ by rw [hx_const v]
        _ = (∑ v : V, g v) * x r := (Finset.sum_mul _ _ _).symm
        _ = 0 := by rw [hg, zero_mul]
  rw [Submodule.orthogonal_orthogonal] at hy_mem
  obtain ⟨m, hm⟩ := hy_mem
  refine ⟨WithLp.ofLp m, ?_⟩
  ext v
  exact congrArg (fun z : EuclideanSpace ℝ V ↦ z v) hm

/-- **Admissible flow nonemptiness on connected graphs.** When
`(underlyingSimpleGraph tail head).Connected` and `ρ₀, ρK ∈ networkSimplex V`, the admissible
flow set
`Optimization.admissibleDiscreteFlows k tail head ρ₀ ρK` is nonempty. -/
theorem admissibleDiscreteFlows_nonempty_of_connected {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] (k : ℕ) (tail head : E → V)
    (hconn : (underlyingSimpleGraph tail head).Connected)
    {ρ₀ ρK : V → ℝ} (hρ₀ : ρ₀ ∈ networkSimplex V) (hρK : ρK ∈ networkSimplex V) :
    (admissibleDiscreteFlows k tail head ρ₀ ρK).Nonempty := by
  let ρ : Fin (k - 1) → V → ℝ := fun _ ↦ ρ₀
  have hρ : ∀ j, ρ j ∈ networkSimplex V := fun _ ↦ hρ₀
  have hflux : ∀ i : Fin k, ∃ m_i : E → ℝ,
      networkDivergence tail head m_i = timeStepDiff k ρ₀ ρK ρ i := by
    intro i
    refine exists_networkDivergence_eq_of_connected tail head hconn ?_
    have hs1 := (fullDensityTrajectory_mem_networkSimplex k hρ₀ hρK hρ i.succ).2
    have hs0 := (fullDensityTrajectory_mem_networkSimplex k hρ₀ hρK hρ i.castSucc).2
    simp only [timeStepDiff_apply, Pi.sub_apply, Finset.sum_sub_distrib, hs1, hs0, sub_self]
  choose m hm using hflux
  exact ⟨(ρ, m), hρ, (funext hm).symm⟩

/-- **Connected-network finite-action feasibility (`2 ≤ k`).** On a connected directed graph with
`2 ≤ k`, positive conductances `0 < c e`, and boundary densities `ρ₀, ρK ∈ networkSimplex V`, the
uniform interior density trajectory produces an admissible discrete dynamic flow of finite kinetic
action. -/
theorem connected_flow_nonempty_of_pos {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] (k : ℕ) (hk : 2 ≤ k) (tail head : E → V)
    (hconn : (underlyingSimpleGraph tail head).Connected)
    (c : E → ℝ) (_hc : ∀ e, 0 < c e)
    {ρ₀ ρK : V → ℝ} (hρ₀ : ρ₀ ∈ networkSimplex V) (hρK : ρK ∈ networkSimplex V) :
    ∃ p ∈ admissibleDiscreteFlows k tail head ρ₀ ρK,
      discreteKineticAction k tail head c ρ₀ ρK p.1 p.2 < ⊤ := by
  have : Nonempty V := by
    by_contra hV
    rw [not_nonempty_iff] at hV
    have h1 := hρ₀.2
    simp at h1
  have hcard : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  let u : V → ℝ := fun _ ↦ (Fintype.card V : ℝ)⁻¹
  have hu_mem : u ∈ networkSimplex V := by
    refine ⟨fun _ ↦ inv_nonneg.mpr hcard.le, ?_⟩
    simp [u, hcard.ne']
  have hu_pos : ∀ v : V, 0 < u v := fun _ ↦ inv_pos.mpr hcard
  let ρ : Fin (k - 1) → V → ℝ := fun _ ↦ u
  have hρ : ∀ j, ρ j ∈ networkSimplex V := fun _ ↦ hu_mem
  have hflux : ∀ i : Fin k, ∃ m_i : E → ℝ,
      networkDivergence tail head m_i = timeStepDiff k ρ₀ ρK ρ i := fun i ↦ by
    refine exists_networkDivergence_eq_of_connected tail head hconn ?_
    have hs1 := (fullDensityTrajectory_mem_networkSimplex k hρ₀ hρK hρ i.succ).2
    have hs0 := (fullDensityTrajectory_mem_networkSimplex k hρ₀ hρK hρ i.castSucc).2
    simp only [timeStepDiff_apply, Pi.sub_apply, Finset.sum_sub_distrib, hs1, hs0, sub_self]
  choose m hm using hflux
  refine ⟨(ρ, m), ⟨hρ, (funext hm).symm⟩, ?_⟩
  rw [discreteKineticAction_def]
  refine ENNReal.sum_lt_top.mpr fun i _ ↦ ENNReal.sum_lt_top.mpr fun e _ ↦
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  have hθ_pos : 0 < (midpointEdgeDensity tail head (fullDensityTrajectory k ρ₀ ρK ρ i.castSucc) e +
      midpointEdgeDensity tail head (fullDensityTrajectory k ρ₀ ρK ρ i.succ) e) / 2 := by
    have h0 := midpointEdgeDensity_nonneg tail head
      (fullDensityTrajectory_mem_networkSimplex k hρ₀ hρK hρ i.castSucc) e
    have h1 := midpointEdgeDensity_nonneg tail head
      (fullDensityTrajectory_mem_networkSimplex k hρ₀ hρK hρ i.succ) e
    by_cases hi0 : i.val = 0
    · have hsucc : fullDensityTrajectory k ρ₀ ρK ρ i.succ = u := by
        simp [fullDensityTrajectory_def, hi0, show (1 : ℕ) ≠ k by omega]; rfl
      have hmp : 0 < midpointEdgeDensity tail head (fullDensityTrajectory k ρ₀ ρK ρ i.succ) e := by
        rw [hsucc, midpointEdgeDensity_apply]; linarith [hu_pos (tail e), hu_pos (head e)]
      linarith
    · have hcast : fullDensityTrajectory k ρ₀ ρK ρ i.castSucc = u := by
        simp [fullDensityTrajectory_def, hi0, show i.val ≠ k by omega]; rfl
      have hmp : 0 < midpointEdgeDensity tail head
          (fullDensityTrajectory k ρ₀ ρK ρ i.castSucc) e := by
        rw [hcast, midpointEdgeDensity_apply]; linarith [hu_pos (tail e), hu_pos (head e)]
      linarith
  rw [ennKineticTerm_of_pos hθ_pos]
  exact ENNReal.ofReal_lt_top

/-- **Connected-network finite-action feasibility (`k = 1`).** On a connected directed graph,
one-step dynamic transport between `ρ₀, ρK ∈ networkSimplex V` admits a finite-action flow whenever
every edge has strictly positive endpoint-averaged density
`0 < midpointEdgeDensity tail head ρ₀ e + midpointEdgeDensity tail head ρK e`. -/
theorem connected_flow_nonempty_one_step_of_pos {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] (tail head : E → V)
    (hconn : (underlyingSimpleGraph tail head).Connected)
    (c : E → ℝ) (_hc : ∀ e, 0 < c e)
    {ρ₀ ρK : V → ℝ} (hρ₀ : ρ₀ ∈ networkSimplex V) (hρK : ρK ∈ networkSimplex V)
    (hpos : ∀ e, 0 < midpointEdgeDensity tail head ρ₀ e +
      midpointEdgeDensity tail head ρK e) :
    ∃ p ∈ admissibleDiscreteFlows 1 tail head ρ₀ ρK,
      discreteKineticAction 1 tail head c ρ₀ ρK p.1 p.2 < ⊤ := by
  obtain ⟨⟨ρ, m⟩, hp_adm, hp_div⟩ :=
    admissibleDiscreteFlows_nonempty_of_connected 1 tail head hconn hρ₀ hρK
  refine ⟨(ρ, m), ⟨hp_adm, hp_div⟩, ?_⟩
  rw [discreteKineticAction_def]
  refine ENNReal.sum_lt_top.mpr fun i _ ↦ ENNReal.sum_lt_top.mpr fun e _ ↦ ?_
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  fin_cases i
  have hcast : fullDensityTrajectory 1 ρ₀ ρK ρ (0 : Fin 1).castSucc = ρ₀ := by simp
  have hsucc : fullDensityTrajectory 1 ρ₀ ρK ρ (0 : Fin 1).succ = ρK := by
    simp [fullDensityTrajectory_def]
  have hθ_pos : 0 < (midpointEdgeDensity tail head
      (fullDensityTrajectory 1 ρ₀ ρK ρ (0 : Fin 1).castSucc) e +
      midpointEdgeDensity tail head
        (fullDensityTrajectory 1 ρ₀ ρK ρ (0 : Fin 1).succ) e) / 2 := by
    rw [hcast, hsucc]
    linarith [hpos e]
  change ennKineticTerm
      ((midpointEdgeDensity tail head (fullDensityTrajectory 1 ρ₀ ρK ρ (0 : Fin 1).castSucc) e +
        midpointEdgeDensity tail head (fullDensityTrajectory 1 ρ₀ ρK ρ (0 : Fin 1).succ) e) / 2)
      (m (0 : Fin 1) e) < ⊤
  rw [ennKineticTerm_of_pos hθ_pos]
  exact ENNReal.ofReal_lt_top

/-- **Unconditional existence of optimal discrete dynamic flows on connected networks
(`2 ≤ k`).** -/
theorem exists_isMinOn_discreteKineticAction_of_connected {V E : Type*} [Fintype V]
    [Fintype E] [DecidableEq V] (k : ℕ) (hk : 2 ≤ k) (tail head : E → V)
    (hconn : (underlyingSimpleGraph tail head).Connected)
    (c : E → ℝ) (hc : ∀ e, 0 < c e)
    {ρ₀ ρK : V → ℝ} (hρ₀ : ρ₀ ∈ networkSimplex V) (hρK : ρK ∈ networkSimplex V) :
    ∃ p ∈ admissibleDiscreteFlows k tail head ρ₀ ρK,
      IsMinOn (fun q ↦ discreteKineticAction k tail head c ρ₀ ρK q.1 q.2)
        (admissibleDiscreteFlows k tail head ρ₀ ρK) p ∧
      discreteKineticAction k tail head c ρ₀ ρK p.1 p.2 < ⊤ :=
  exists_isMinOn_discreteKineticAction k tail head c hc hρ₀ hρK
    (connected_flow_nonempty_of_pos k hk tail head hconn c hc hρ₀ hρK)

private lemma eq_of_le_of_sum_ge_ennreal {ι : Type*} (s : Finset ι)
    {f g : ι → ℝ≥0∞} (hle : ∀ x ∈ s, f x ≤ g x)
    (hge : ∑ x ∈ s, g x ≤ ∑ x ∈ s, f x) (htop : ∑ x ∈ s, f x ≠ ⊤)
    {x : ι} (hx : x ∈ s) : f x = g x := by
  classical
  refine le_antisymm (hle x hx) ?_
  have h1 : f x + ∑ y ∈ s.erase x, f y = ∑ y ∈ s, f y := Finset.add_sum_erase s f hx
  have h2 : g x + ∑ y ∈ s.erase x, g y = ∑ y ∈ s, g y := Finset.add_sum_erase s g hx
  have h3 : ∑ y ∈ s.erase x, f y ≤ ∑ y ∈ s.erase x, g y :=
    Finset.sum_le_sum fun y hy ↦ hle y (Finset.mem_of_mem_erase hy)
  have h4 : g x + ∑ y ∈ s.erase x, f y ≤ f x + ∑ y ∈ s.erase x, f y := by
    calc
      g x + ∑ y ∈ s.erase x, f y ≤ g x + ∑ y ∈ s.erase x, g y := add_le_add_right h3 (g x)
      _ = ∑ y ∈ s, g y := h2
      _ ≤ ∑ y ∈ s, f y := hge
      _ = f x + ∑ y ∈ s.erase x, f y := h1.symm
  have hne : ∑ y ∈ s.erase x, f y ≠ ⊤ := by
    have hlt : ∑ y ∈ s.erase x, f y ≤ ∑ y ∈ s, f y :=
      Finset.sum_le_sum_of_subset (Finset.erase_subset x s)
    exact (lt_of_le_of_lt hlt (lt_top_iff_ne_top.mpr htop)).ne
  exact (ENNReal.add_le_add_iff_right hne).mp h4

private lemma ennKineticTerm_lt_top_of_action {V E : Type*} [Fintype E]
    (k : ℕ) (tail head : E → V) (c : E → ℝ) {ρ₀ ρK : V → ℝ}
    {ρ : Fin (k - 1) → V → ℝ} {m : Fin k → E → ℝ}
    (hfin : discreteKineticAction k tail head c ρ₀ ρK ρ m < ⊤)
    {e : E} (hce : 0 < c e) (i : Fin k) :
    ennKineticTerm
      ((midpointEdgeDensity tail head (fullDensityTrajectory k ρ₀ ρK ρ i.castSucc) e +
        midpointEdgeDensity tail head (fullDensityTrajectory k ρ₀ ρK ρ i.succ) e) / 2)
      (m i e) < ⊤ := by
  have hce_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (c e)⁻¹ :=
    ENNReal.ofReal_pos.mpr (inv_pos.mpr hce)
  let fstep : Fin k → E → ℝ≥0∞ := fun i' e' ↦ ENNReal.ofReal (c e')⁻¹ * ennKineticTerm
    ((midpointEdgeDensity tail head (fullDensityTrajectory k ρ₀ ρK ρ i'.castSucc) e' +
      midpointEdgeDensity tail head (fullDensityTrajectory k ρ₀ ρK ρ i'.succ) e') / 2)
    (m i' e')
  have hs1 : fstep i e ≤ ∑ e' : E, fstep i e' :=
    Finset.single_le_sum (f := fstep i) (fun _ _ ↦ bot_le) (Finset.mem_univ e)
  have hs2 : (∑ e' : E, fstep i e') ≤ ∑ i' : Fin k, ∑ e' : E, fstep i' e' :=
    Finset.single_le_sum (f := fun i' ↦ ∑ e' : E, fstep i' e')
      (fun _ _ ↦ bot_le) (Finset.mem_univ i)
  rcases ENNReal.mul_lt_top_iff.mp (lt_of_le_of_lt (hs1.trans hs2) hfin) with ⟨_, hlt⟩ | h0 | h0
  · exact hlt
  · exact absurd h0 hce_pos.ne'
  · rw [h0]; exact ENNReal.zero_lt_top

/-- **Midpoint proportionality of optimal discrete dynamic flows.** At any two minimizers
`p₁, p₂ ∈ admissibleDiscreteFlows k tail head ρ₀ ρK` of finite kinetic action, the edge momentum
fluxes and step midpoint densities satisfy `p₁.2 i e * θ₂ i e = p₂.2 i e * θ₁ i e` on every
time step `i` and edge `e`. -/
theorem eq_mul_of_isMinOn_discreteKineticAction {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] (k : ℕ) (tail head : E → V) (c : E → ℝ) (hc : ∀ e, 0 < c e)
    {ρ₀ ρK : V → ℝ} (hρ₀ : ρ₀ ∈ networkSimplex V) (hρK : ρK ∈ networkSimplex V)
    {p₁ p₂ : (Fin (k - 1) → V → ℝ) × (Fin k → E → ℝ)}
    (hp₁ : p₁ ∈ admissibleDiscreteFlows k tail head ρ₀ ρK)
    (hp₂ : p₂ ∈ admissibleDiscreteFlows k tail head ρ₀ ρK)
    (hmin₁ : IsMinOn (fun p ↦ discreteKineticAction k tail head c ρ₀ ρK p.1 p.2)
      (admissibleDiscreteFlows k tail head ρ₀ ρK) p₁)
    (hmin₂ : IsMinOn (fun p ↦ discreteKineticAction k tail head c ρ₀ ρK p.1 p.2)
      (admissibleDiscreteFlows k tail head ρ₀ ρK) p₂)
    (hfin₁ : discreteKineticAction k tail head c ρ₀ ρK p₁.1 p₁.2 < ⊤) :
    ∀ (i : Fin k) (e : E),
      p₁.2 i e *
        ((midpointEdgeDensity tail head (fullDensityTrajectory k ρ₀ ρK p₂.1 i.castSucc) e +
          midpointEdgeDensity tail head (fullDensityTrajectory k ρ₀ ρK p₂.1 i.succ) e) / 2) =
      p₂.2 i e *
        ((midpointEdgeDensity tail head (fullDensityTrajectory k ρ₀ ρK p₁.1 i.castSucc) e +
          midpointEdgeDensity tail head (fullDensityTrajectory k ρ₀ ρK p₁.1 i.succ) e) / 2) := by
  let θ : (Fin (k - 1) → V → ℝ) → Fin k → E → ℝ := fun ρ i e ↦
    (midpointEdgeDensity tail head (fullDensityTrajectory k ρ₀ ρK ρ i.castSucc) e +
      midpointEdgeDensity tail head (fullDensityTrajectory k ρ₀ ρK ρ i.succ) e) / 2
  have hθ_aff : ∀ (a b : ℝ) (hab : a + b = 1) (ρ₁ ρ₂ : Fin (k - 1) → V → ℝ)
      (i : Fin k) (e : E),
      θ (a • ρ₁ + b • ρ₂) i e = a * θ ρ₁ i e + b * θ ρ₂ i e :=
    fun a b hab ρ₁ ρ₂ i e ↦ midpointEdgeDensity_fullDensity_comb k tail head ρ₀ ρK ρ₁ ρ₂ a b hab i e
  have hhalf_nonneg : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hhalf_sum : (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 := by norm_num
  let p_mid : (Fin (k - 1) → V → ℝ) × (Fin k → E → ℝ) :=
    ((1 / 2 : ℝ) • p₁.1 + (1 / 2 : ℝ) • p₂.1, (1 / 2 : ℝ) • p₁.2 + (1 / 2 : ℝ) • p₂.2)
  have hp_mid : p_mid ∈ admissibleDiscreteFlows k tail head ρ₀ ρK :=
    convex_admissibleDiscreteFlows k tail head ρ₀ ρK hp₁ hp₂ hhalf_nonneg hhalf_nonneg hhalf_sum
  have heq_val : discreteKineticAction k tail head c ρ₀ ρK p₁.1 p₁.2 =
      discreteKineticAction k tail head c ρ₀ ρK p₂.1 p₂.2 :=
    le_antisymm (hmin₁ hp₂) (hmin₂ hp₁)
  have hθ₁_nn : ∀ i e, 0 ≤ θ p₁.1 i e :=
    fun i e ↦ stepMidpointDensity_nonneg k tail head hρ₀ hρK hp₁.1 i e
  have hθ₂_nn : ∀ i e, 0 ≤ θ p₂.1 i e :=
    fun i e ↦ stepMidpointDensity_nonneg k tail head hρ₀ hρK hp₂.1 i e
  let lhs : Fin k → E → ℝ≥0∞ :=
    fun i e ↦ ENNReal.ofReal (c e)⁻¹ * ennKineticTerm (θ p_mid.1 i e) (p_mid.2 i e)
  let rhs : Fin k → E → ℝ≥0∞ := fun i e ↦
    ENNReal.ofReal (1 / 2) * (ENNReal.ofReal (c e)⁻¹ * ennKineticTerm (θ p₁.1 i e) (p₁.2 i e)) +
    ENNReal.ofReal (1 / 2) * (ENNReal.ofReal (c e)⁻¹ * ennKineticTerm (θ p₂.1 i e) (p₂.2 i e))
  have hterm_le : ∀ i e, lhs i e ≤ rhs i e := by
    intro i e
    have hconv := ennKineticTerm_convex_comb_le (hθ₁_nn i e) (hθ₂_nn i e)
      hhalf_nonneg hhalf_nonneg hhalf_sum (p₁.2 i e) (p₂.2 i e)
    have hθ_mid : θ p_mid.1 i e = (1 / 2 : ℝ) * θ p₁.1 i e + (1 / 2 : ℝ) * θ p₂.1 i e :=
      hθ_aff (1 / 2) (1 / 2) hhalf_sum p₁.1 p₂.1 i e
    have hm_mid : p_mid.2 i e = (1 / 2 : ℝ) * p₁.2 i e + (1 / 2 : ℝ) * p₂.2 i e := rfl
    dsimp [lhs, rhs]
    rw [hθ_mid, hm_mid]
    calc
      ENNReal.ofReal (c e)⁻¹ *
          ennKineticTerm ((1 / 2 : ℝ) * θ p₁.1 i e + (1 / 2 : ℝ) * θ p₂.1 i e)
            ((1 / 2 : ℝ) * p₁.2 i e + (1 / 2 : ℝ) * p₂.2 i e)
          ≤ ENNReal.ofReal (c e)⁻¹ *
              (ENNReal.ofReal (1 / 2) * ennKineticTerm (θ p₁.1 i e) (p₁.2 i e) +
                ENNReal.ofReal (1 / 2) * ennKineticTerm (θ p₂.1 i e) (p₂.2 i e)) :=
            mul_le_mul_of_nonneg_left hconv bot_le
      _ = ENNReal.ofReal (1 / 2) *
            (ENNReal.ofReal (c e)⁻¹ * ennKineticTerm (θ p₁.1 i e) (p₁.2 i e)) +
          ENNReal.ofReal (1 / 2) *
            (ENNReal.ofReal (c e)⁻¹ * ennKineticTerm (θ p₂.1 i e) (p₂.2 i e)) := by ring
  have hrhs_eq : (∑ i : Fin k, ∑ e : E, rhs i e) =
      discreteKineticAction k tail head c ρ₀ ρK p₁.1 p₁.2 := by
    dsimp [rhs]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    change ENNReal.ofReal (1 / 2) * discreteKineticAction k tail head c ρ₀ ρK p₁.1 p₁.2 +
        ENNReal.ofReal (1 / 2) * discreteKineticAction k tail head c ρ₀ ρK p₂.1 p₂.2 =
      discreteKineticAction k tail head c ρ₀ ρK p₁.1 p₁.2
    rw [← heq_val, ← add_mul, ← ENNReal.ofReal_add hhalf_nonneg hhalf_nonneg, hhalf_sum,
      ENNReal.ofReal_one, one_mul]
  have hsum_ge : (∑ i : Fin k, ∑ e : E, rhs i e) ≤ ∑ i : Fin k, ∑ e : E, lhs i e := by
    rw [hrhs_eq]
    exact hmin₁ hp_mid
  have hsum_top : (∑ i : Fin k, ∑ e : E, lhs i e) ≠ ⊤ := by
    have hle : (∑ i : Fin k, ∑ e : E, lhs i e) ≤ ∑ i : Fin k, ∑ e : E, rhs i e :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun e _ ↦ hterm_le i e
    rw [hrhs_eq] at hle
    exact (lt_of_le_of_lt hle hfin₁).ne
  intro i e
  have hi_eq := eq_of_le_of_sum_ge_ennreal Finset.univ
    (fun i' _ ↦ Finset.sum_le_sum fun e' _ ↦ hterm_le i' e') hsum_ge hsum_top (Finset.mem_univ i)
  have hi_top : (∑ e' : E, lhs i e') ≠ ⊤ := by
    have hle : (∑ e' : E, lhs i e') ≤ ∑ i' : Fin k, ∑ e' : E, lhs i' e' :=
      Finset.single_le_sum (f := fun i' ↦ ∑ e' : E, lhs i' e')
        (fun _ _ ↦ bot_le) (Finset.mem_univ i)
    exact (lt_of_le_of_lt hle (lt_top_iff_ne_top.mpr hsum_top)).ne
  have hpe := eq_of_le_of_sum_ge_ennreal Finset.univ
    (fun e' _ ↦ hterm_le i e') hi_eq.ge hi_top (Finset.mem_univ e)
  have hce_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (c e)⁻¹ :=
    ENNReal.ofReal_pos.mpr (inv_pos.mpr (hc e))
  have hmid_term : ennKineticTerm ((θ p₁.1 i e + θ p₂.1 i e) / 2) ((p₁.2 i e + p₂.2 i e) / 2) =
      (ennKineticTerm (θ p₁.1 i e) (p₁.2 i e) + ennKineticTerm (θ p₂.1 i e) (p₂.2 i e)) / 2 := by
    have hθ_mid : θ p_mid.1 i e = (θ p₁.1 i e + θ p₂.1 i e) / 2 := by
      rw [hθ_aff (1 / 2) (1 / 2) hhalf_sum p₁.1 p₂.1 i e]; ring
    have hm_mid : p_mid.2 i e = (p₁.2 i e + p₂.2 i e) / 2 := by
      change (1 / 2 : ℝ) * p₁.2 i e + (1 / 2 : ℝ) * p₂.2 i e = _; ring
    dsimp [lhs, rhs] at hpe
    rw [hθ_mid, hm_mid] at hpe
    have hhalf_eq : ENNReal.ofReal (1 / 2) = (2 : ℝ≥0∞)⁻¹ := by
      rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos (by norm_num)]
      norm_num
    have hmul_cancel : ennKineticTerm ((θ p₁.1 i e + θ p₂.1 i e) / 2) ((p₁.2 i e + p₂.2 i e) / 2) *
        ENNReal.ofReal (c e)⁻¹ =
        ((ennKineticTerm (θ p₁.1 i e) (p₁.2 i e) +
          ennKineticTerm (θ p₂.1 i e) (p₂.2 i e)) / 2) * ENNReal.ofReal (c e)⁻¹ := by
      calc
        ennKineticTerm ((θ p₁.1 i e + θ p₂.1 i e) / 2) ((p₁.2 i e + p₂.2 i e) / 2) *
            ENNReal.ofReal (c e)⁻¹
            = ENNReal.ofReal (c e)⁻¹ *
                ennKineticTerm ((θ p₁.1 i e + θ p₂.1 i e) / 2) ((p₁.2 i e + p₂.2 i e) / 2) :=
              mul_comm _ _
        _ = ENNReal.ofReal (1 / 2) *
              (ENNReal.ofReal (c e)⁻¹ * ennKineticTerm (θ p₁.1 i e) (p₁.2 i e)) +
            ENNReal.ofReal (1 / 2) *
              (ENNReal.ofReal (c e)⁻¹ * ennKineticTerm (θ p₂.1 i e) (p₂.2 i e)) := hpe
        _ = ((ennKineticTerm (θ p₁.1 i e) (p₁.2 i e) +
              ennKineticTerm (θ p₂.1 i e) (p₂.2 i e)) * ENNReal.ofReal (1 / 2)) *
              ENNReal.ofReal (c e)⁻¹ := by ring
        _ = ((ennKineticTerm (θ p₁.1 i e) (p₁.2 i e) +
              ennKineticTerm (θ p₂.1 i e) (p₂.2 i e)) / 2) * ENNReal.ofReal (c e)⁻¹ := by
            rw [hhalf_eq, div_eq_mul_inv]
    exact (ENNReal.mul_left_inj hce_pos.ne' ENNReal.ofReal_ne_top).mp hmul_cancel
  exact (ennKineticTerm_midpoint_eq_iff (hθ₁_nn i e) (hθ₂_nn i e)
    (ennKineticTerm_lt_top_of_action k tail head c hfin₁ (hc e) i)
    (ennKineticTerm_lt_top_of_action k tail head c (heq_val ▸ hfin₁) (hc e) i)).mp hmid_term

/-- **Uniqueness of optimal momentum flux given an optimal density trajectory.** Two finite-action
minimizers `(ρ, m₁)` and `(ρ, m₂)` sharing the same vertex density trajectory `ρ` have identical
momentum fluxes `m₁ = m₂`. -/
theorem eq_snd_of_isMinOn_discreteKineticAction_of_fst_eq {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] (k : ℕ) (tail head : E → V) (c : E → ℝ) (hc : ∀ e, 0 < c e)
    {ρ₀ ρK : V → ℝ} (hρ₀ : ρ₀ ∈ networkSimplex V) (hρK : ρK ∈ networkSimplex V)
    {ρ : Fin (k - 1) → V → ℝ} {m₁ m₂ : Fin k → E → ℝ}
    (hp₁ : (ρ, m₁) ∈ admissibleDiscreteFlows k tail head ρ₀ ρK)
    (hp₂ : (ρ, m₂) ∈ admissibleDiscreteFlows k tail head ρ₀ ρK)
    (hmin₁ : IsMinOn (fun p ↦ discreteKineticAction k tail head c ρ₀ ρK p.1 p.2)
      (admissibleDiscreteFlows k tail head ρ₀ ρK) (ρ, m₁))
    (hmin₂ : IsMinOn (fun p ↦ discreteKineticAction k tail head c ρ₀ ρK p.1 p.2)
      (admissibleDiscreteFlows k tail head ρ₀ ρK) (ρ, m₂))
    (hfin₁ : discreteKineticAction k tail head c ρ₀ ρK ρ m₁ < ⊤) :
    m₁ = m₂ := by
  have hmul := eq_mul_of_isMinOn_discreteKineticAction k tail head c hc hρ₀ hρK
    hp₁ hp₂ hmin₁ hmin₂ hfin₁
  ext i e
  have hθ_nn : 0 ≤ (midpointEdgeDensity tail head (fullDensityTrajectory k ρ₀ ρK ρ i.castSucc) e +
      midpointEdgeDensity tail head (fullDensityTrajectory k ρ₀ ρK ρ i.succ) e) / 2 :=
    stepMidpointDensity_nonneg k tail head hρ₀ hρK hp₁.1 i e
  rcases eq_or_lt_of_le hθ_nn with hθ0 | hθ_pos
  · have hle1 : discreteKineticAction k tail head c ρ₀ ρK ρ m₁ ≤
        discreteKineticAction k tail head c ρ₀ ρK ρ m₂ := isMinOn_iff.mp hmin₁ (ρ, m₂) hp₂
    have hle2 : discreteKineticAction k tail head c ρ₀ ρK ρ m₂ ≤
        discreteKineticAction k tail head c ρ₀ ρK ρ m₁ := isMinOn_iff.mp hmin₂ (ρ, m₁) hp₁
    have hfin₂ : discreteKineticAction k tail head c ρ₀ ρK ρ m₂ < ⊤ :=
      (le_antisymm hle1 hle2).symm ▸ hfin₁
    rw [eq_zero_of_ennKineticTerm_lt_top hθ0.symm.le
        (ennKineticTerm_lt_top_of_action k tail head c hfin₁ (hc e) i),
      eq_zero_of_ennKineticTerm_lt_top hθ0.symm.le
        (ennKineticTerm_lt_top_of_action k tail head c hfin₂ (hc e) i)]
  · exact mul_right_cancel₀ hθ_pos.ne' (hmul i e)

/-- **Uniqueness of density trajectory given an admissible momentum flux.** Two admissible flows
`(ρ₁, m)` and `(ρ₂, m)` sharing the same momentum flux `m` have identical vertex density
trajectories `ρ₁ = ρ₂`. -/
theorem eq_fst_of_isMinOn_discreteKineticAction_of_snd_eq {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] (k : ℕ) (tail head : E → V) {ρ₀ ρK : V → ℝ}
    {ρ₁ ρ₂ : Fin (k - 1) → V → ℝ} {m : Fin k → E → ℝ}
    (hp₁ : (ρ₁, m) ∈ admissibleDiscreteFlows k tail head ρ₀ ρK)
    (hp₂ : (ρ₂, m) ∈ admissibleDiscreteFlows k tail head ρ₀ ρK) :
    ρ₁ = ρ₂ := by
  have hdiff : timeStepDiffLinear k (ρ₁ - ρ₂) = 0 := by
    have h1 := hp₁.2
    have h2 := hp₂.2
    rw [timeStepDiff_eq_linear_add] at h1 h2
    have hsub : timeStepDiffLinear k ρ₁ - timeStepDiffLinear k ρ₂ = 0 := by
      calc
        timeStepDiffLinear k ρ₁ - timeStepDiffLinear k ρ₂
            = (timeStepDiffLinear k ρ₁ + timeStepDiffOffset k ρ₀ ρK) -
                (timeStepDiffLinear k ρ₂ + timeStepDiffOffset k ρ₀ ρK) := by abel
        _ = blockDivergence k tail head m - blockDivergence k tail head m := by rw [h1, h2]
        _ = 0 := sub_self _
    rwa [← map_sub] at hsub
  have hpos := sum_dotProduct_timeStepDiffLinear_pos k (ρ₁ - ρ₂)
  by_contra hne
  have hlt := hpos (sub_ne_zero.mpr hne)
  rw [hdiff] at hlt
  simp at hlt

/-- **Unconditional uniqueness of optimal one-step dynamic flows (`k ≤ 1`).** -/
theorem unique_isMinOn_discreteKineticAction_of_le_one {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] (k : ℕ) (hk : k ≤ 1) (tail head : E → V) (c : E → ℝ) (hc : ∀ e, 0 < c e)
    {ρ₀ ρK : V → ℝ} (hρ₀ : ρ₀ ∈ networkSimplex V) (hρK : ρK ∈ networkSimplex V)
    {p₁ p₂ : (Fin (k - 1) → V → ℝ) × (Fin k → E → ℝ)}
    (hp₁ : p₁ ∈ admissibleDiscreteFlows k tail head ρ₀ ρK)
    (hp₂ : p₂ ∈ admissibleDiscreteFlows k tail head ρ₀ ρK)
    (hmin₁ : IsMinOn (fun p ↦ discreteKineticAction k tail head c ρ₀ ρK p.1 p.2)
      (admissibleDiscreteFlows k tail head ρ₀ ρK) p₁)
    (hmin₂ : IsMinOn (fun p ↦ discreteKineticAction k tail head c ρ₀ ρK p.1 p.2)
      (admissibleDiscreteFlows k tail head ρ₀ ρK) p₂)
    (hfin₁ : discreteKineticAction k tail head c ρ₀ ρK p₁.1 p₁.2 < ⊤) :
    p₁ = p₂ := by
  have hfst : p₁.1 = p₂.1 := by
    ext j
    have hj := j.isLt
    exact False.elim (by omega)
  rcases p₁ with ⟨ρ₁, m₁⟩
  rcases p₂ with ⟨ρ₂, m₂⟩
  dsimp at hfst
  subst hfst
  rw [eq_snd_of_isMinOn_discreteKineticAction_of_fst_eq k tail head c hc hρ₀ hρK
    hp₁ hp₂ hmin₁ hmin₂ hfin₁]

private lemma sum_mul_networkDivergence_midpoint_eq {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] (tail head : E → V) (q : E → ℝ) (x : V → ℝ) :
    ∑ v : V, x v * networkDivergence tail head
        (fun e ↦ q e * ((x (tail e) + x (head e)) / 4)) v =
      (1 / 4 : ℝ) * ∑ v : V, networkDivergence tail head q v * x v ^ 2 := by
  have h1 : ∑ v : V, x v * networkDivergence tail head
        (fun e ↦ q e * ((x (tail e) + x (head e)) / 4)) v =
      dotProduct (networkDivergence tail head
        (fun e ↦ q e * ((x (tail e) + x (head e)) / 4))) x := by
    simp [dotProduct, mul_comm]
  rw [h1, dotProduct_networkDivergence]
  have h2 : dotProduct (fun e ↦ q e * ((x (tail e) + x (head e)) / 4))
        (networkGradient tail head x) =
      (1 / 4 : ℝ) * dotProduct q (networkGradient tail head (fun v ↦ x v ^ 2)) := by
    simp only [dotProduct, networkGradient_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    ring
  rw [h2, ← dotProduct_networkDivergence]
  simp [dotProduct, mul_comm]

private lemma eq_zero_of_sub_networkDivergence_midpoint_eq_zero {V E : Type*} [Finite V]
    [Fintype E] [DecidableEq V] (tail head : E → V) (q : E → ℝ)
    (hq : ∀ v : V, networkDivergence tail head q v < 4) (x : V → ℝ)
    (hx : ∀ v : V, x v = networkDivergence tail head
      (fun e ↦ q e * ((x (tail e) + x (head e)) / 4)) v) :
    x = 0 := by
  have : Fintype V := Fintype.ofFinite V
  let term : V → ℝ := fun v ↦ (1 - (1 / 4 : ℝ) * networkDivergence tail head q v) * x v ^ 2
  have hterm_nn : ∀ v : V, 0 ≤ term v :=
    fun v ↦ mul_nonneg (by linarith [hq v]) (sq_nonneg (x v))
  have hsum : ∑ v : V, term v = 0 := by
    have h0 : ∑ v : V, x v * (x v - networkDivergence tail head
        (fun e ↦ q e * ((x (tail e) + x (head e)) / 4)) v) = 0 :=
      Finset.sum_eq_zero fun v _ ↦ by rw [← hx v, sub_self, mul_zero]
    have hid : ∑ v : V, x v * (x v - networkDivergence tail head
        (fun e ↦ q e * ((x (tail e) + x (head e)) / 4)) v) = ∑ v : V, term v := by
      calc
        ∑ v : V, x v * (x v - networkDivergence tail head
            (fun e ↦ q e * ((x (tail e) + x (head e)) / 4)) v)
            = ∑ v : V, (x v ^ 2 - x v * networkDivergence tail head
                (fun e ↦ q e * ((x (tail e) + x (head e)) / 4)) v) := by
              refine Finset.sum_congr rfl fun v _ ↦ ?_
              ring
        _ = (∑ v : V, x v ^ 2) - ∑ v : V, x v * networkDivergence tail head
              (fun e ↦ q e * ((x (tail e) + x (head e)) / 4)) v :=
            Finset.sum_sub_distrib _ _
        _ = (∑ v : V, x v ^ 2) -
              (1 / 4 : ℝ) * ∑ v : V, networkDivergence tail head q v * x v ^ 2 := by
            rw [sum_mul_networkDivergence_midpoint_eq]
        _ = ∑ v : V, term v := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            dsimp [term]; ring
    linarith
  ext v
  have hv_le : term v ≤ ∑ w : V, term w :=
    Finset.single_le_sum (f := term) (fun w _ ↦ hterm_nn w) (Finset.mem_univ v)
  have hv_eq : term v = 0 := by linarith [hterm_nn v]
  have hcoeff : 0 < 1 - (1 / 4 : ℝ) * networkDivergence tail head q v := by linarith [hq v]
  rcases mul_eq_zero.mp hv_eq with h0 | hsq
  · exact absurd h0 hcoeff.ne'
  · exact sq_eq_zero_iff.mp hsq

/-- **Uniqueness of optimal discrete dynamic network flows.** Under positive conductances `0 < c e`,
strictly positive step midpoint densities `0 < θ₁ i e` and `0 < θ₂ i e`, and the Crank--Nicolson
step-stability condition `networkDivergence tail head (fun e ↦ p₁.2 i e / θ₁ i e) v < 4`, any two
finite-action minimizers `p₁, p₂ ∈ admissibleDiscreteFlows k tail head ρ₀ ρK` coincide. -/
theorem unique_isMinOn_discreteKineticAction {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] (k : ℕ) (tail head : E → V) (c : E → ℝ) (hc : ∀ e, 0 < c e)
    {ρ₀ ρK : V → ℝ} (hρ₀ : ρ₀ ∈ networkSimplex V) (hρK : ρK ∈ networkSimplex V)
    {p₁ p₂ : (Fin (k - 1) → V → ℝ) × (Fin k → E → ℝ)}
    (hp₁ : p₁ ∈ admissibleDiscreteFlows k tail head ρ₀ ρK)
    (hp₂ : p₂ ∈ admissibleDiscreteFlows k tail head ρ₀ ρK)
    (hmin₁ : IsMinOn (fun p ↦ discreteKineticAction k tail head c ρ₀ ρK p.1 p.2)
      (admissibleDiscreteFlows k tail head ρ₀ ρK) p₁)
    (hmin₂ : IsMinOn (fun p ↦ discreteKineticAction k tail head c ρ₀ ρK p.1 p.2)
      (admissibleDiscreteFlows k tail head ρ₀ ρK) p₂)
    (hfin₁ : discreteKineticAction k tail head c ρ₀ ρK p₁.1 p₁.2 < ⊤)
    (hpos₁ : ∀ (i : Fin k) (e : E), 0 <
      (midpointEdgeDensity tail head (fullDensityTrajectory k ρ₀ ρK p₁.1 i.castSucc) e +
        midpointEdgeDensity tail head (fullDensityTrajectory k ρ₀ ρK p₁.1 i.succ) e) / 2)
    (hpos₂ : ∀ (i : Fin k) (e : E), 0 <
      (midpointEdgeDensity tail head (fullDensityTrajectory k ρ₀ ρK p₂.1 i.castSucc) e +
        midpointEdgeDensity tail head (fullDensityTrajectory k ρ₀ ρK p₂.1 i.succ) e) / 2)
    (hstab : ∀ (i : Fin k) (v : V), networkDivergence tail head (fun e ↦ p₁.2 i e /
      ((midpointEdgeDensity tail head (fullDensityTrajectory k ρ₀ ρK p₁.1 i.castSucc) e +
        midpointEdgeDensity tail head (fullDensityTrajectory k ρ₀ ρK p₁.1 i.succ) e) / 2))
      v < 4) :
    p₁ = p₂ := by
  let θ₁ : Fin k → E → ℝ := fun i e ↦
    (midpointEdgeDensity tail head (fullDensityTrajectory k ρ₀ ρK p₁.1 i.castSucc) e +
      midpointEdgeDensity tail head (fullDensityTrajectory k ρ₀ ρK p₁.1 i.succ) e) / 2
  let θ₂ : Fin k → E → ℝ := fun i e ↦
    (midpointEdgeDensity tail head (fullDensityTrajectory k ρ₀ ρK p₂.1 i.castSucc) e +
      midpointEdgeDensity tail head (fullDensityTrajectory k ρ₀ ρK p₂.1 i.succ) e) / 2
  have hmul := eq_mul_of_isMinOn_discreteKineticAction k tail head c hc hρ₀ hρK
    hp₁ hp₂ hmin₁ hmin₂ hfin₁
  let q : Fin k → E → ℝ := fun i e ↦ p₁.2 i e / θ₁ i e
  have hm₁_eq : ∀ i e, p₁.2 i e = q i e * θ₁ i e :=
    fun i e ↦ (div_mul_cancel₀ (p₁.2 i e) (hpos₁ i e).ne').symm
  have hm₂_eq : ∀ i e, p₂.2 i e = q i e * θ₂ i e := fun i e ↦ by
    calc
      p₂.2 i e = (p₂.2 i e * θ₁ i e) / θ₁ i e := (mul_div_cancel_right₀ _ (hpos₁ i e).ne').symm
      _ = q i e * θ₂ i e := by dsimp [q]; rw [← hmul i e]; ring
  let z₁ : Fin (k + 1) → V → ℝ := fullDensityTrajectory k ρ₀ ρK p₁.1
  let z₂ : Fin (k + 1) → V → ℝ := fullDensityTrajectory k ρ₀ ρK p₂.1
  have hz_step : ∀ (i : Fin k) (v : V),
      z₁ i.succ v - z₂ i.succ v - (z₁ i.castSucc v - z₂ i.castSucc v) =
        networkDivergence tail head (fun e ↦ q i e *
          (((z₁ i.castSucc (tail e) - z₂ i.castSucc (tail e)) +
            (z₁ i.castSucc (head e) - z₂ i.castSucc (head e))) / 4 +
           ((z₁ i.succ (tail e) - z₂ i.succ (tail e)) +
            (z₁ i.succ (head e) - z₂ i.succ (head e))) / 4)) v := by
    intro i v
    have hdiv₁ := congrArg (fun f : Fin k → V → ℝ ↦ f i v) hp₁.2
    have hdiv₂ := congrArg (fun f : Fin k → V → ℝ ↦ f i v) hp₂.2
    simp only [timeStepDiff_apply, blockDivergence_apply] at hdiv₁ hdiv₂
    have hsub_div : (z₁ i.succ v - z₁ i.castSucc v) - (z₂ i.succ v - z₂ i.castSucc v) =
        networkDivergence tail head (fun e ↦ p₁.2 i e - p₂.2 i e) v := by
      have hlin : networkDivergence tail head (fun e ↦ p₁.2 i e - p₂.2 i e) =
          networkDivergence tail head (p₁.2 i) - networkDivergence tail head (p₂.2 i) :=
        map_sub (networkDivergence tail head) (p₁.2 i) (p₂.2 i)
      rw [hlin, Pi.sub_apply]
      change (fullDensityTrajectory k ρ₀ ρK p₁.1 i.succ -
          fullDensityTrajectory k ρ₀ ρK p₁.1 i.castSucc) v -
        (fullDensityTrajectory k ρ₀ ρK p₂.1 i.succ -
          fullDensityTrajectory k ρ₀ ρK p₂.1 i.castSucc) v = _
      rw [hdiv₁, hdiv₂]
    have hflux_eq : (fun e ↦ p₁.2 i e - p₂.2 i e) =
        (fun e ↦ q i e *
          (((z₁ i.castSucc (tail e) - z₂ i.castSucc (tail e)) +
            (z₁ i.castSucc (head e) - z₂ i.castSucc (head e))) / 4 +
           ((z₁ i.succ (tail e) - z₂ i.succ (tail e)) +
            (z₁ i.succ (head e) - z₂ i.succ (head e))) / 4)) := by
      ext e
      rw [hm₁_eq i e, hm₂_eq i e]
      simp only [θ₁, θ₂, midpointEdgeDensity_apply, z₁, z₂]
      ring
    rw [← hflux_eq]
    linarith
  have hz_eq : ∀ s : ℕ, (hs : s < k + 1) → z₁ ⟨s, hs⟩ = z₂ ⟨s, hs⟩ := by
    intro s
    induction s with
    | zero => intro hs; simp [z₁, z₂, fullDensityTrajectory_def]
    | succ s ih =>
      intro hs
      have hs_prev : s < k + 1 := by omega
      let i : Fin k := ⟨s, by omega⟩
      have hzero_cast : ∀ w : V, z₁ i.castSucc w - z₂ i.castSucc w = 0 :=
        fun w ↦ by rw [show i.castSucc = ⟨s, hs_prev⟩ from rfl, ih hs_prev, sub_self]
      have hstep_eq : ∀ v : V, z₁ i.succ v - z₂ i.succ v =
          networkDivergence tail head (fun e ↦ q i e *
            (((z₁ i.succ (tail e) - z₂ i.succ (tail e)) +
              (z₁ i.succ (head e) - z₂ i.succ (head e))) / 4)) v := by
        intro v
        have hzs := hz_step i v
        simp only [hzero_cast, zero_add, zero_div, sub_zero] at hzs
        exact hzs
      have hdiff0 := eq_zero_of_sub_networkDivergence_midpoint_eq_zero tail head (q i)
        (hstab i) (fun v ↦ z₁ i.succ v - z₂ i.succ v) hstep_eq
      ext v
      exact sub_eq_zero.mp (congrArg (fun f : V → ℝ ↦ f v) hdiff0)
  have hfst : p₁.1 = p₂.1 := by
    ext j v
    have hj := congrArg (fun f : V → ℝ ↦ f v) (hz_eq (j.val + 1) (by omega))
    simpa [z₁, z₂, fullDensityTrajectory_def, show j.val + 1 ≠ 0 by omega,
      show j.val + 1 ≠ k by omega] using hj
  rcases p₁ with ⟨ρ₁, m₁⟩; rcases p₂ with ⟨ρ₂, m₂⟩; dsimp at hfst; subst hfst
  rw [eq_snd_of_isMinOn_discreteKineticAction_of_fst_eq k tail head c hc hρ₀ hρK
    hp₁ hp₂ hmin₁ hmin₂ hfin₁]

end DiscreteDynamicFlows
end Optimization

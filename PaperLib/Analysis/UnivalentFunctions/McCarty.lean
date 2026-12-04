module

public import PaperLib.Analysis.Complex.PositiveRealPart
public import PaperLib.Analysis.Complex.StarlikeRadius.CaratheodoryOrder
public import PaperLib.Analysis.UnivalentFunctions.Subordination

import PaperLib.Analysis.UnivalentFunctions.Dieudonne
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity
import TauCeti.Analysis.Complex.Conformal.Moebius
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Basic

/-!
# Carathéodory Classes of Order $\alpha$, McCarty's Lemma, and Disc Möbius Bounds

This module introduces the Carathéodory class $\mathcal{P}(\alpha)$ of order $\alpha$ on
`Metric.ball (0 : ℂ) 1` together with its first-coefficient slice $\mathcal{P}(\alpha, b)$,
proves the sharp Schwarz-map bound incorporating `‖deriv ω 0‖`, establishes McCarty's
logarithmic-derivative estimate (McCarty, 1972) with its `α = 0` specialization and sharpness
witnesses for `PaperLib.Complex.mccartyExtremal` (imported from
`PaperLib.Analysis.Complex.StarlikeRadius.CaratheodoryOrder`), and records sharp disc-image
bounds for the Möbius maps `z ↦ (1 + z)⁻¹` and `z ↦ (1 - z) / (1 + z)`.

## Main declarations

- `Complex.IsCaratheodoryOfOrder`, `Complex.isCaratheodoryOfOrder_iff_isNormalizedCaratheodory`,
  `Complex.IsCaratheodoryOfOrder.norm_deriv_zero_le`: Carathéodory functions of order `α` and their
  sharp first-derivative bound `‖deriv p 0‖ ≤ 2 * (1 - α)`.
- `Complex.IsCaratheodoryWithCoeff`, `Complex.IsCaratheodoryWithCoeff.norm_le_one`:
  coefficient-sliced Carathéodory class `p 0 = 1`, `deriv p 0 = 2 * b * (1 - α)` with `‖b‖ ≤ 1`.
- `Complex.IsSchwarzMap.norm_le_div_of_deriv_zero`: sharp modulus bound for Schwarz maps in terms
  of `‖z‖` and `‖deriv ω 0‖`.
- `Complex.mccartyDen_pos`, `Complex.IsCaratheodoryWithCoeff.norm_mul_deriv_div_le`,
  `Complex.IsNormalizedCaratheodory.norm_mul_deriv_div_le_of_deriv_zero`: McCarty's lemma and its
  normalized `α = 0` specialization.
- `Complex.isCaratheodoryWithCoeff_mccartyExtremal`,
  `Complex.norm_mul_deriv_div_mccartyExtremal_ofReal`,
  `Complex.not_isCaratheodoryOfOrder_const_zero`,
  `Complex.not_isCaratheodoryWithCoeff_of_norm_gt_one`: rational extremal witnesses (extending
  `PaperLib.Complex.mccartyExtremal`) and negative obstructions.
- `Complex.norm_one_sub_div_one_add_sub_le`, `Complex.norm_one_sub_div_one_add_sub_lt`,
  `Complex.norm_inv_one_add_sub_le`, `Complex.norm_inv_one_add_sub_lt`: sharp disc Möbius bounds.
-/

public section

open Filter Metric Set Topology

namespace Complex

/-! ### Carathéodory classes of order $\alpha$ and prescribed first coefficient -/

section CaratheodoryOrder

/-- A function `p : ℂ → ℂ` belongs to the Carathéodory class of order `α : ℝ` on
`Metric.ball (0 : ℂ) 1` if it is complex differentiable on `Metric.ball 0 1`, satisfies `p 0 = 1`,
and obeys `α < (p z).re` for every `z ∈ Metric.ball 0 1`. -/
def IsCaratheodoryOfOrder' (α : ℝ) (p : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ p (Metric.ball 0 1) ∧ p 0 = 1 ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1, α < (p z).re

/-- Definitional characterization of `Complex.IsCaratheodoryOfOrder`. -/
private theorem isCaratheodoryOfOrder_def {α : ℝ} {p : ℂ → ℂ} :
    IsCaratheodoryOfOrder' α p ↔
      DifferentiableOn ℂ p (Metric.ball 0 1) ∧ p 0 = 1 ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, α < (p z).re :=
  Iff.rfl

/-- Definitional characterization of `Complex.IsCaratheodoryOfOrder`. -/
@[simp, grind =]
theorem isCaratheodoryOfOrder_iff' {α : ℝ} {p : ℂ → ℂ} :
    IsCaratheodoryOfOrder' α p ↔
      DifferentiableOn ℂ p (Metric.ball 0 1) ∧ p 0 = 1 ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, α < (p z).re :=
  Iff.rfl

/-- Every function in `Complex.IsCaratheodoryOfOrder α` is complex differentiable on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsCaratheodoryOfOrder'.differentiableOn' {α : ℝ} {p : ℂ → ℂ}
    (hp : IsCaratheodoryOfOrder' α p) : DifferentiableOn ℂ p (Metric.ball 0 1) :=
  hp.1

/-- Every function in `Complex.IsCaratheodoryOfOrder α` takes the value `1` at `0`. -/
theorem IsCaratheodoryOfOrder'.map_zero {α : ℝ} {p : ℂ → ℂ}
    (hp : IsCaratheodoryOfOrder' α p) : p 0 = 1 :=
  hp.2.1

/-- Every function in `Complex.IsCaratheodoryOfOrder α` satisfies `α < (p z).re` on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsCaratheodoryOfOrder'.re_gt' {α : ℝ} {p : ℂ → ℂ}
    (hp : IsCaratheodoryOfOrder' α p) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    α < (p z).re :=
  hp.2.2 z hz

/-- Nonemptiness of `Complex.IsCaratheodoryOfOrder α` forces `α < 1` because `p 0 = 1`. -/
private theorem IsCaratheodoryOfOrder'.lt_one {α : ℝ} {p : ℂ → ℂ}
    (hp : IsCaratheodoryOfOrder' α p) : α < 1 := by
  have h := hp.re_gt' (mem_ball_self one_pos)
  simpa [hp.map_zero] using h

/-- For `0 ≤ α`, every function in `Complex.IsCaratheodoryOfOrder α` is nowhere vanishing on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsCaratheodoryOfOrder'.ne_zero {α : ℝ} {p : ℂ → ℂ}
    (hp : IsCaratheodoryOfOrder' α p) (hα : 0 ≤ α) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    p z ≠ 0 := fun h0 ↦ by
  have h := hp.re_gt' hz
  rw [h0, zero_re] at h
  linarith

/-- Membership in `Complex.IsCaratheodoryOfOrder α` is preserved by agreement on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsCaratheodoryOfOrder'.congr {α : ℝ} {p₁ p₂ : ℂ → ℂ}
    (hp : IsCaratheodoryOfOrder' α p₁) (heq : Set.EqOn p₁ p₂ (Metric.ball 0 1)) :
    IsCaratheodoryOfOrder' α p₂ :=
  ⟨hp.differentiableOn'.congr heq.symm, (heq (mem_ball_self one_pos)).symm.trans hp.map_zero,
    fun z hz ↦ by rw [← heq hz]; exact hp.re_gt' hz⟩

/-- At order `0`, `Complex.IsCaratheodoryOfOrder 0` coincides with
`Complex.IsNormalizedCaratheodory`. -/
theorem isCaratheodoryOfOrder_zero_iff' {p : ℂ → ℂ} :
    IsCaratheodoryOfOrder' 0 p ↔ IsNormalizedCaratheodory p := by
  refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
  · rw [isNormalizedCaratheodory_iff, isCaratheodoryOnDisc_iff]
    exact ⟨⟨hp.differentiableOn', fun z hz ↦ (hp.re_gt' hz).le⟩, hp.map_zero⟩
  · rw [isCaratheodoryOfOrder_iff']
    have hp' := isNormalizedCaratheodory_iff.mp hp
    exact ⟨(isCaratheodoryOnDisc_iff.mp hp'.1).1, hp'.2, fun _ hz ↦ hp.re_pos hz⟩

/-- Affine equivalence between `Complex.IsCaratheodoryOfOrder α` and
`Complex.IsNormalizedCaratheodory`: `p` has order `α` if and only if `α < 1` and
`z ↦ (p z - α) / (1 - α)` is a normalized Carathéodory function. -/
private theorem isCaratheodoryOfOrder_iff_isNormalizedCaratheodory {α : ℝ} {p : ℂ → ℂ} :
    IsCaratheodoryOfOrder' α p ↔
      α < 1 ∧ IsNormalizedCaratheodory (fun z ↦ (p z - (α : ℂ)) / ((1 - α : ℝ) : ℂ)) := by
  refine ⟨fun hp ↦ ?_, fun ⟨hα, hq⟩ ↦ ?_⟩
  · have hα : α < 1 := hp.lt_one
    have h1α_pos : 0 < 1 - α := sub_pos.mpr hα
    have h1α_ne : ((1 - α : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr h1α_pos.ne'
    refine ⟨hα, isNormalizedCaratheodory_iff.mpr ⟨isCaratheodoryOnDisc_iff.mpr ⟨?_, ?_⟩, ?_⟩⟩
    · exact (hp.differentiableOn'.sub (differentiableOn_const _)).div_const _
    · intro z hz
      rw [div_ofReal_re, sub_re, ofReal_re]
      exact div_nonneg (sub_pos.mpr (hp.re_gt' hz)).le h1α_pos.le
    · rw [hp.map_zero, show (1 : ℂ) - (α : ℂ) = ((1 - α : ℝ) : ℂ) by push_cast; ring,
        div_self h1α_ne]
  · have h1α_pos : 0 < 1 - α := sub_pos.mpr hα
    have hq' := isNormalizedCaratheodory_iff.mp hq
    have hq_diff : DifferentiableOn ℂ
        (fun z ↦ (p z - (α : ℂ)) / ((1 - α : ℝ) : ℂ)) (Metric.ball 0 1) :=
      (isCaratheodoryOnDisc_iff.mp hq'.1).1
    have h1α_ne : ((1 - α : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr h1α_pos.ne'
    have hp_eq : p = fun z ↦
        ((1 - α : ℝ) : ℂ) * ((p z - (α : ℂ)) / ((1 - α : ℝ) : ℂ)) + (α : ℂ) := by
      ext z
      rw [mul_div_cancel₀ _ h1α_ne]
      ring
    refine ⟨?_, ?_, ?_⟩
    · rw [hp_eq]
      exact ((differentiableOn_const _).mul hq_diff).add (differentiableOn_const _)
    · have h0 := congrArg (fun w : ℂ ↦ ((1 - α : ℝ) : ℂ) * w + (α : ℂ)) hq'.2
      rw [mul_div_cancel₀ _ h1α_ne] at h0
      push_cast at h0
      linear_combination h0
    · intro z hz
      have hpos := hq.re_pos hz
      rw [div_ofReal_re, sub_re, ofReal_re, div_pos_iff_of_pos_right h1α_pos] at hpos
      linarith

/-- Sharp first-derivative bound for `Complex.IsCaratheodoryOfOrder α`: `‖deriv p 0‖ ≤ 2 * (1 - α)`.
-/
theorem IsCaratheodoryOfOrder'.norm_deriv_zero_le {α : ℝ} {p : ℂ → ℂ}
    (hp : IsCaratheodoryOfOrder' α p) : ‖deriv p 0‖ ≤ 2 * (1 - α) := by
  obtain ⟨hα, hq⟩ := isCaratheodoryOfOrder_iff_isNormalizedCaratheodory.mp hp
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα
  have hq1 := hq.norm_iteratedDeriv_zero_div_factorial_le (n := 1) le_rfl
  simp only [Nat.factorial_one, Nat.cast_one, div_one, iteratedDeriv_one] at hq1
  rw [deriv_div_const, norm_div, norm_real, Real.norm_of_nonneg h1α_pos.le,
    div_le_iff₀ h1α_pos] at hq1
  simpa using hq1

/-- The Carathéodory class of order `α` with prescribed normalized first coefficient `b : ℂ`:
`IsCaratheodoryOfOrder α p ∧ deriv p 0 = 2 * b * (1 - α)`. -/
def IsCaratheodoryWithCoeff (α : ℝ) (b : ℂ) (p : ℂ → ℂ) : Prop :=
  IsCaratheodoryOfOrder' α p ∧ deriv p 0 = 2 * b * ((1 - α : ℝ) : ℂ)

/-- Definitional characterization of `Complex.IsCaratheodoryWithCoeff`. -/
theorem isCaratheodoryWithCoeff_def {α : ℝ} {b : ℂ} {p : ℂ → ℂ} :
    IsCaratheodoryWithCoeff α b p ↔
      IsCaratheodoryOfOrder' α p ∧ deriv p 0 = 2 * b * ((1 - α : ℝ) : ℂ) :=
  Iff.rfl

/-- Definitional characterization of `Complex.IsCaratheodoryWithCoeff`. -/
@[simp, grind =]
theorem isCaratheodoryWithCoeff_iff {α : ℝ} {b : ℂ} {p : ℂ → ℂ} :
    IsCaratheodoryWithCoeff α b p ↔
      IsCaratheodoryOfOrder' α p ∧ deriv p 0 = 2 * b * ((1 - α : ℝ) : ℂ) :=
  Iff.rfl

/-- Every function in `Complex.IsCaratheodoryWithCoeff α b` belongs to
`Complex.IsCaratheodoryOfOrder α`. -/
theorem IsCaratheodoryWithCoeff.isCaratheodoryOfOrder {α : ℝ} {b : ℂ} {p : ℂ → ℂ}
    (hp : IsCaratheodoryWithCoeff α b p) : IsCaratheodoryOfOrder' α p :=
  hp.1

/-- Every function in `Complex.IsCaratheodoryWithCoeff α b` satisfies
`deriv p 0 = 2 * b * ((1 - α : ℝ) : ℂ)`. -/
theorem IsCaratheodoryWithCoeff.deriv_zero {α : ℝ} {b : ℂ} {p : ℂ → ℂ}
    (hp : IsCaratheodoryWithCoeff α b p) : deriv p 0 = 2 * b * ((1 - α : ℝ) : ℂ) :=
  hp.2

/-- Nonemptiness of `Complex.IsCaratheodoryWithCoeff α b` forces `‖b‖ ≤ 1`. -/
theorem IsCaratheodoryWithCoeff.norm_le_one {α : ℝ} {b : ℂ} {p : ℂ → ℂ}
    (hp : IsCaratheodoryWithCoeff α b p) : ‖b‖ ≤ 1 := by
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hp.isCaratheodoryOfOrder.lt_one
  have hle := hp.isCaratheodoryOfOrder.norm_deriv_zero_le
  rw [hp.deriv_zero, norm_mul, norm_mul, norm_ofNat, norm_real,
    Real.norm_of_nonneg h1α_pos.le] at hle
  nlinarith

/-- Membership in `Complex.IsCaratheodoryWithCoeff α b` is preserved by agreement on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsCaratheodoryWithCoeff.congr {α : ℝ} {b : ℂ} {p₁ p₂ : ℂ → ℂ}
    (hp : IsCaratheodoryWithCoeff α b p₁) (heq : Set.EqOn p₁ p₂ (Metric.ball 0 1)) :
    IsCaratheodoryWithCoeff α b p₂ :=
  ⟨hp.isCaratheodoryOfOrder.congr heq,
    (heq.eventuallyEq_of_mem
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))).deriv_eq.symm.trans hp.deriv_zero⟩

/-- At order `0`, `Complex.IsCaratheodoryWithCoeff 0 b p` holds if and only if
`IsNormalizedCaratheodory p ∧ deriv p 0 = 2 * b`. -/
theorem isCaratheodoryWithCoeff_zero_iff {b : ℂ} {p : ℂ → ℂ} :
    IsCaratheodoryWithCoeff 0 b p ↔ IsNormalizedCaratheodory p ∧ deriv p 0 = 2 * b := by
  rw [isCaratheodoryWithCoeff_iff, isCaratheodoryOfOrder_zero_iff']
  simp

end CaratheodoryOrder

/-! ### Sharp Schwarz bound with prescribed derivative at the origin -/

section SchwarzBound

private lemma norm_moebius_add_le {v a : ℂ} (hv : ‖v‖ < 1) (ha : ‖a‖ < 1) :
    ‖(v + a) / (1 + starRingEnd ℂ a * v)‖ ≤ (‖v‖ + ‖a‖) / (1 + ‖a‖ * ‖v‖) := by
  have hden_ne : 1 + starRingEnd ℂ a * v ≠ 0 := by
    simpa [map_neg, neg_mul] using
      TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one (z := v) (w := -a) hv.le
        (by simpa using ha)
  have hden_pos : 0 < ‖1 + starRingEnd ℂ a * v‖ := norm_pos_iff.mpr hden_ne
  have hpos : 0 < 1 + ‖a‖ * ‖v‖ := by positivity
  rw [norm_div, div_le_div_iff₀ hden_pos hpos, ← sq_le_sq₀ (by positivity) (by positivity)]
  have hsq_id : ‖1 + starRingEnd ℂ a * v‖ ^ 2 - ‖v + a‖ ^ 2 =
      (1 - ‖a‖ ^ 2) * (1 - ‖v‖ ^ 2) := by
    simp only [← normSq_eq_norm_sq, normSq_apply, add_re, add_im, mul_re, mul_im, conj_re, conj_im,
      one_re, one_im]
    ring
  have hsq_real : (1 + ‖a‖ * ‖v‖) ^ 2 - (‖v‖ + ‖a‖) ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖v‖ ^ 2) := by
    ring
  have htri : ‖v + a‖ ^ 2 ≤ (‖v‖ + ‖a‖) ^ 2 := by
    nlinarith [norm_add_le v a, norm_nonneg (v + a), norm_nonneg v, norm_nonneg a]
  have h1a : 0 ≤ 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have h1v : 0 ≤ 1 - ‖v‖ ^ 2 := by nlinarith [norm_nonneg v]
  have hprod_nonneg : 0 ≤ (1 - ‖a‖ ^ 2) * (1 - ‖v‖ ^ 2) := mul_nonneg h1a h1v
  rw [mul_pow, mul_pow]
  nlinarith [hsq_id, hsq_real, htri, hprod_nonneg]

/-- Compatibility alias for `Differentiable.differentiableOn`. -/
theorem _root_.Differentiable.differentiableOn'
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {f : E → F} (hf : Differentiable 𝕜 f) {s : Set E} :
    DifferentiableOn 𝕜 f s :=
  hf.differentiableOn

/-- **Sharp Schwarz-map bound incorporating `‖deriv ω 0‖`.** For every `ω ∈ Complex.IsSchwarzMap`
and every `z ∈ Metric.ball (0 : ℂ) 1`,
`‖ω z‖ ≤ ‖z‖ * (‖z‖ + ‖deriv ω 0‖) / (1 + ‖deriv ω 0‖ * ‖z‖)`. -/
theorem IsSchwarzMap.norm_le_div_of_deriv_zero {ω : ℂ → ℂ} (hω : IsSchwarzMap ω) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖ω z‖ ≤ ‖z‖ * (‖z‖ + ‖deriv ω 0‖) / (1 + ‖deriv ω 0‖ * ‖z‖) := by
  by_cases hz0 : z = 0
  · subst hz0
    simp [hω.map_zero]
  · let ψ : ℂ → ℂ := dslope ω 0
    have hψ_diff : DifferentiableOn ℂ ψ (Metric.ball 0 1) :=
      (_root_.Complex.differentiableOn_dslope
        (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hω.differentiableOn
    have hω_eq : ∀ w : ℂ, ω w = w * ψ w := fun w ↦ by
      have h := sub_smul_dslope ω 0 w
      rw [sub_zero, smul_eq_mul, hω.map_zero, sub_zero] at h
      exact h.symm
    have hψ0 : ψ 0 = deriv ω 0 := dslope_same ω 0
    by_cases hmax : ∃ z₀ ∈ Metric.ball (0 : ℂ) 1, ‖ψ z₀‖ = 1
    · obtain ⟨z₀, hz₀, hnorm⟩ := hmax
      have hismax : IsMaxOn (norm ∘ ψ) (Metric.ball 0 1) z₀ := fun w hw ↦ by
        simp only [Function.comp_apply, hnorm]
        exact hω.norm_dslope_le_one hw
      have hconst : Set.EqOn ψ (Function.const ℂ (ψ z₀)) (Metric.ball 0 1) :=
        eq_const_of_exists_max hψ_diff hz₀ hismax
      have hψz_norm : ‖ψ z‖ = 1 := by
        rw [hconst hz, Function.const_apply, hnorm]
      have hd0_norm : ‖deriv ω 0‖ = 1 := by
        rw [← hψ0, hconst (mem_ball_self one_pos), Function.const_apply, hnorm]
      have hpos : 0 < 1 + 1 * ‖z‖ := by positivity
      rw [hω_eq z, norm_mul, hψz_norm, hd0_norm, mul_one, mul_div_assoc]
      have hratio : (‖z‖ + 1) / (1 + 1 * ‖z‖) = 1 := by
        field_simp [hpos.ne']
        ring
      rw [hratio, mul_one]
    · push Not at hmax
      have hmaps : Set.MapsTo ψ (Metric.ball 0 1) (Metric.ball 0 1) := fun w hw ↦
        mem_ball_zero_iff.mpr (lt_of_le_of_ne (hω.norm_dslope_le_one hw) (hmax w hw))
      have ha : ‖deriv ω 0‖ < 1 := by
        simpa [hψ0, mem_ball_zero_iff] using hmaps (mem_ball_self one_pos)
      have hsp := TauCeti.pseudoHyperbolicExpr_map_le hψ_diff hmaps hz (mem_ball_self one_pos)
      rw [hψ0, TauCeti.pseudoHyperbolicExpr_zero_right, TauCeti.pseudoHyperbolicExpr_def] at hsp
      let a : ℂ := deriv ω 0
      let v : ℂ := (ψ z - a) / (1 - starRingEnd ℂ a * ψ z)
      have hv_le : ‖v‖ ≤ ‖z‖ := hsp
      have hz_norm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      have hv_lt : ‖v‖ < 1 := hv_le.trans_lt hz_norm
      have hψz_eq : ψ z = (v + a) / (1 + starRingEnd ℂ a * v) := by
        have hinv := TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one ha (hmaps hz)
        dsimp only at hinv
        simpa [v, a, sub_neg_eq_add, map_neg, neg_mul] using hinv.symm
      have hψz_le : ‖ψ z‖ ≤ (‖v‖ + ‖a‖) / (1 + ‖a‖ * ‖v‖) := by
        rw [hψz_eq]
        exact norm_moebius_add_le hv_lt ha
      have hmono : (‖v‖ + ‖a‖) / (1 + ‖a‖ * ‖v‖) ≤ (‖z‖ + ‖a‖) / (1 + ‖a‖ * ‖z‖) := by
        have hv_pos : 0 < 1 + ‖a‖ * ‖v‖ := by positivity
        have hz_pos : 0 < 1 + ‖a‖ * ‖z‖ := by positivity
        rw [div_le_div_iff₀ hv_pos hz_pos]
        have ha2 : 0 ≤ 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
        nlinarith [ha2, hv_le]
      rw [hω_eq z, norm_mul, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (hψz_le.trans hmono) (norm_nonneg z)

end SchwarzBound

/-! ### McCarty's lemma and sharp rational extremal witnesses -/

section McCartyLemma

/-- Positivity of the quadratic denominator in McCarty's logarithmic-derivative bound. -/
theorem mccartyDen_pos {α c r : ℝ} (hα1 : α < 1) (hc : 0 ≤ c) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    0 < (1 - 2 * α) * r ^ 2 + 2 * (1 - α) * c * r + 1 := by
  have h1r : 0 < 1 - r ^ 2 := by nlinarith
  have h2 : 0 ≤ 2 * (1 - α) * r ^ 2 := by positivity
  have h3 : 0 ≤ 2 * (1 - α) * c * r := by positivity
  linarith

private lemma norm_one_sub_mul_one_add_ge {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {u : ℂ}
    (hu : ‖u‖ < 1) :
    (1 - ‖u‖) * (1 + (1 - 2 * α) * ‖u‖) ≤
      ‖(1 - u) * (1 + ((1 - 2 * α : ℝ) : ℂ) * u)‖ := by
  let t : ℝ := ‖u‖
  let k : ℝ := 1 - 2 * α
  have ht0 : 0 ≤ t := norm_nonneg u
  have ht1 : t < 1 := hu
  have hk_lo : -1 < k := by dsimp [k]; linarith
  have hk_hi : k ≤ 1 := by dsimp [k]; linarith
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have h1kt : 0 < 1 + k * t := by nlinarith
  rw [← sq_le_sq₀ (mul_pos h1t h1kt).le (norm_nonneg _), norm_mul, mul_pow]
  have hx_lo : -t ≤ u.re := (abs_le.mp (abs_re_le_norm u)).1
  have hx_hi : u.re ≤ t := re_le_norm u
  have hnu : u.re ^ 2 + u.im ^ 2 = t ^ 2 := by
    change u.re ^ 2 + u.im ^ 2 = ‖u‖ ^ 2
    rw [← normSq_eq_norm_sq, normSq_apply]
    ring
  have h1u_sq : ‖1 - u‖ ^ 2 = 1 + t ^ 2 - 2 * u.re := by
    rw [← normSq_eq_norm_sq, normSq_apply, sub_re, sub_im, one_re, one_im]
    linarith [hnu]
  have h2u_sq : ‖1 + ((k : ℝ) : ℂ) * u‖ ^ 2 = 1 + k ^ 2 * t ^ 2 + 2 * k * u.re := by
    rw [← normSq_eq_norm_sq, normSq_apply, add_re, add_im, one_re, one_im, mul_re, mul_im,
      ofReal_re, ofReal_im]
    nlinarith [hnu]
  have h1u_sq' : ‖1 - u‖ ^ 2 = 1 + t ^ 2 - 2 * u.re := h1u_sq
  have h2u_sq' : ‖1 + ((1 - 2 * α : ℝ) : ℂ) * u‖ ^ 2 = 1 + k ^ 2 * t ^ 2 + 2 * k * u.re :=
    h2u_sq
  have hdiff : (1 + t ^ 2 - 2 * u.re) * (1 + k ^ 2 * t ^ 2 + 2 * k * u.re) -
      (1 - t) ^ 2 * (1 + k * t) ^ 2 =
      (t - u.re) * (2 * (1 - k) * (1 - k * t ^ 2) + 4 * k * (t + u.re)) := by ring
  have hdiff_alt : 2 * (1 - k) * (1 - k * t ^ 2) + 4 * k * (t + u.re) =
      2 * (1 + k * t) ^ 2 + 2 * (-k) * (1 - t) ^ 2 + 4 * (-k) * (t - u.re) := by ring
  have hbracket : 0 ≤ 2 * (1 - k) * (1 - k * t ^ 2) + 4 * k * (t + u.re) := by
    by_cases hk0 : 0 ≤ k
    · have h1 : 0 ≤ (1 - k) * (1 - k * t ^ 2) :=
        mul_nonneg (sub_nonneg.mpr hk_hi) (by nlinarith)
      have h2 : 0 ≤ k * (t + u.re) := mul_nonneg hk0 (by linarith)
      linarith
    · push Not at hk0
      rw [hdiff_alt]
      have h1 : 0 ≤ (1 + k * t) ^ 2 := sq_nonneg _
      have h2 : 0 ≤ (-k) * (1 - t) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
      have h3 : 0 ≤ (-k) * (t - u.re) := mul_nonneg (by linarith) (by linarith)
      linarith
  have hmain : 0 ≤ (t - u.re) * (2 * (1 - k) * (1 - k * t ^ 2) + 4 * k * (t + u.re)) :=
    mul_nonneg (sub_nonneg.mpr hx_hi) hbracket
  rw [mul_pow, h1u_sq', h2u_sq']
  linarith

/-- **McCarty's lemma.** If `0 ≤ α` and `p` belongs to `Complex.IsCaratheodoryWithCoeff α b` (so
`α < 1`, `‖b‖ ≤ 1`, `p 0 = 1`, `deriv p 0 = 2 * b * (1 - α)`, and `α < (p z).re` on
`Metric.ball (0 : ℂ) 1`), then for every `z ∈ Metric.ball (0 : ℂ) 1`,
`‖z * deriv p z / p z‖ ≤ 2 * (1 - α) * ‖z‖ / (1 - ‖z‖ ^ 2) *`
`((‖b‖ * ‖z‖ ^ 2 + 2 * ‖z‖ + ‖b‖) / ((1 - 2 * α) * ‖z‖ ^ 2 + 2 * (1 - α) * ‖b‖ * ‖z‖ + 1))`. -/
theorem IsCaratheodoryWithCoeff.norm_mul_deriv_div_le {α : ℝ} {b : ℂ} {p : ℂ → ℂ}
    (hp : IsCaratheodoryWithCoeff α b p) (hα : 0 ≤ α) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖z * deriv p z / p z‖ ≤ 2 * (1 - α) * ‖z‖ / (1 - ‖z‖ ^ 2) *
      ((‖b‖ * ‖z‖ ^ 2 + 2 * ‖z‖ + ‖b‖) /
        ((1 - 2 * α) * ‖z‖ ^ 2 + 2 * (1 - α) * ‖b‖ * ‖z‖ + 1)) := by
  have hα1 : α < 1 := hp.isCaratheodoryOfOrder.lt_one
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα1
  have hb : ‖b‖ ≤ 1 := hp.norm_le_one
  let r : ℝ := ‖z‖
  have hr0 : 0 ≤ r := norm_nonneg z
  have hr1 : r < 1 := mem_ball_zero_iff.mp hz
  have h1r2_pos : 0 < 1 - r ^ 2 := by nlinarith
  have hden_pos : 0 < (1 - 2 * α) * r ^ 2 + 2 * (1 - α) * ‖b‖ * r + 1 :=
    mccartyDen_pos hα1 (norm_nonneg b) hr0 hr1
  by_cases hz0 : z = 0
  · subst hz0
    simp
  · obtain ⟨_, hq⟩ := isCaratheodoryOfOrder_iff_isNormalizedCaratheodory.mp hp.isCaratheodoryOfOrder
    let q : ℂ → ℂ := fun w ↦ (p w - (α : ℂ)) / ((1 - α : ℝ) : ℂ)
    let ω : ℂ → ℂ := cayleySchwarzMap q
    obtain ⟨hω_diff, hω0, hω_norm, hq_eq⟩ := hq.cayleySchwarzMap_spec
    have hω : IsSchwarzMap ω := by
      rw [isSchwarzMap_iff]
      exact ⟨hω_diff, fun w hw ↦
        mem_ball_zero_iff.mpr ((hω_norm w hw).trans_lt (mem_ball_zero_iff.mp hw)), hω0⟩
    have h1α_ne : ((1 - α : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr h1α_pos.ne'
    have hω_lt : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖ω w‖ < 1 := fun w hw ↦
      mem_ball_zero_iff.mp (hω.mapsTo hw)
    have hp_rep : ∀ w ∈ Metric.ball (0 : ℂ) 1,
        p w = (1 + ((1 - 2 * α : ℝ) : ℂ) * ω w) / (1 - ω w) := fun w hw ↦ by
      have h1ω : 1 - ω w ≠ 0 := (isUnit_one_sub_of_norm_lt_one (hω_lt w hw)).ne_zero
      have hqw := hq_eq w hw
      have hp_lin : p w = (α : ℂ) + ((1 - α : ℝ) : ℂ) * ((1 + ω w) / (1 - ω w)) := by
        change (p w - (α : ℂ)) / ((1 - α : ℝ) : ℂ) = (1 + ω w) / (1 - ω w) at hqw
        rw [← hqw, mul_div_cancel₀ _ h1α_ne]
        ring
      rw [hp_lin]
      field_simp [h1ω]
      push_cast
      ring
    have hderiv_rep : ∀ w ∈ Metric.ball (0 : ℂ) 1,
        deriv p w = 2 * ((1 - α : ℝ) : ℂ) * deriv ω w / (1 - ω w) ^ 2 := fun w hw ↦ by
      have hev : p =ᶠ[𝓝 w] fun s ↦ (1 + ((1 - 2 * α : ℝ) : ℂ) * ω s) / (1 - ω s) :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hw) hp_rep
      have hωd : HasDerivAt ω (deriv ω w) w :=
        (hω.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
      have hnum : HasDerivAt (fun s ↦ 1 + ((1 - 2 * α : ℝ) : ℂ) * ω s)
          (((1 - 2 * α : ℝ) : ℂ) * deriv ω w) w :=
        (hωd.const_mul _).const_add 1
      have hden : HasDerivAt (fun s ↦ 1 - ω s) (-deriv ω w) w := hωd.const_sub 1
      have h1ω : 1 - ω w ≠ 0 := (isUnit_one_sub_of_norm_lt_one (hω_lt w hw)).ne_zero
      have hdiv := (hnum.div hden h1ω).deriv
      change deriv (fun s ↦ (1 + ((1 - 2 * α : ℝ) : ℂ) * ω s) / (1 - ω s)) w = _ at hdiv
      rw [hev.deriv_eq, hdiv]
      field_simp [h1ω]
      push_cast
      ring
    have hω'_0 : deriv ω 0 = b := by
      have hd0 := hderiv_rep 0 (mem_ball_self one_pos)
      rw [hω.map_zero, sub_zero, one_pow, div_one, hp.deriv_zero] at hd0
      have h2α_ne : (2 : ℂ) * ((1 - α : ℝ) : ℂ) ≠ 0 := mul_ne_zero two_ne_zero h1α_ne
      exact mul_left_cancel₀ h2α_ne (by linear_combination -hd0)
    have h1ωz_ne : 1 - ω z ≠ 0 := (isUnit_one_sub_of_norm_lt_one (hω_lt z hz)).ne_zero
    have h1kω_ne : 1 + ((1 - 2 * α : ℝ) : ℂ) * ω z ≠ 0 := by
      intro h0
      have hpz := hp_rep z hz
      rw [h0, zero_div] at hpz
      exact hp.isCaratheodoryOfOrder.ne_zero hα hz hpz
    have hlog_eq : z * deriv p z / p z =
        2 * ((1 - α : ℝ) : ℂ) * (z * deriv ω z) /
          ((1 - ω z) * (1 + ((1 - 2 * α : ℝ) : ℂ) * ω z)) := by
      rw [hderiv_rep z hz, hp_rep z hz]
      field_simp [h1ωz_ne, h1kω_ne]
    let t : ℝ := ‖ω z‖
    have ht0 : 0 ≤ t := norm_nonneg _
    have ht1 : t < 1 := hω_lt z hz
    have hdieud : ‖z * deriv ω z‖ ≤ (1 - t) * (t + r ^ 2) / (1 - r ^ 2) := by
      have hd := hω.norm_mul_deriv_sub_le hz
      have htri : ‖z * deriv ω z‖ ≤ ‖ω z‖ + ‖z * deriv ω z - ω z‖ := by
        simpa [sub_add_cancel] using norm_add_le (ω z) (z * deriv ω z - ω z)
      have hsum : t + (r ^ 2 - t ^ 2) / (1 - r ^ 2) = (1 - t) * (t + r ^ 2) / (1 - r ^ 2) := by
        field_simp [h1r2_pos.ne']
        ring
      exact htri.trans (by linarith [hd, hsum])
    have hden_ge : (1 - t) * (1 + (1 - 2 * α) * t) ≤
        ‖(1 - ω z) * (1 + ((1 - 2 * α : ℝ) : ℂ) * ω z)‖ :=
      norm_one_sub_mul_one_add_ge hα hα1 (hω_lt z hz)
    have h1t_pos : 0 < 1 - t := sub_pos.mpr ht1
    have h1kt_pos : 0 < 1 + (1 - 2 * α) * t := by nlinarith
    have hquot1 : ‖z * deriv p z / p z‖ ≤
        2 * (1 - α) * ((t + r ^ 2) / ((1 - r ^ 2) * (1 + (1 - 2 * α) * t))) := by
      rw [hlog_eq, norm_div, norm_mul, norm_mul, norm_ofNat, norm_real,
        Real.norm_of_nonneg h1α_pos.le]
      have hcomb : 2 * (1 - α) * ‖z * deriv ω z‖ /
            ‖(1 - ω z) * (1 + ((1 - 2 * α : ℝ) : ℂ) * ω z)‖ ≤
          2 * (1 - α) * ((1 - t) * (t + r ^ 2) / (1 - r ^ 2)) /
            ((1 - t) * (1 + (1 - 2 * α) * t)) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hdieud (by positivity))
          (mul_pos h1t_pos h1kt_pos) hden_ge
      have hcancel : 2 * (1 - α) * ((1 - t) * (t + r ^ 2) / (1 - r ^ 2)) /
            ((1 - t) * (1 + (1 - 2 * α) * t)) =
          2 * (1 - α) * ((t + r ^ 2) / ((1 - r ^ 2) * (1 + (1 - 2 * α) * t))) := by
        field_simp [h1t_pos.ne', h1r2_pos.ne', h1kt_pos.ne']
      exact hcomb.trans_eq hcancel
    let T : ℝ := r * (r + ‖b‖) / (1 + ‖b‖ * r)
    have ht_le_T : t ≤ T := by
      simpa [t, r, T, hω'_0] using hω.norm_le_div_of_deriv_zero hz
    have hT0 : 0 ≤ T := by positivity
    have h1kT_pos : 0 < 1 + (1 - 2 * α) * T := by
      have hT_le_r : T ≤ r := by
        have h1br : 0 < 1 + ‖b‖ * r := by positivity
        rw [div_le_iff₀ h1br]
        have h1r : 0 ≤ 1 - r := by linarith
        have h1b : 0 ≤ 1 - ‖b‖ := sub_nonneg.mpr hb
        nlinarith [mul_nonneg h1r h1b, hr0]
      nlinarith [hT_le_r, hr1]
    have hmono_t : (t + r ^ 2) / (1 + (1 - 2 * α) * t) ≤ (T + r ^ 2) / (1 + (1 - 2 * α) * T) := by
      rw [div_le_div_iff₀ h1kt_pos h1kT_pos]
      have h1kr2 : 0 ≤ 1 - (1 - 2 * α) * r ^ 2 := by nlinarith
      nlinarith [ht_le_T, h1kr2]
    have hT_simp : (T + r ^ 2) / (1 + (1 - 2 * α) * T) =
        r * ((‖b‖ * r ^ 2 + 2 * r + ‖b‖) /
          ((1 - 2 * α) * r ^ 2 + 2 * (1 - α) * ‖b‖ * r + 1)) := by
      have h1br : 1 + ‖b‖ * r ≠ 0 := by positivity
      dsimp only [T]
      field_simp [h1br, hden_pos.ne']
      ring
    have hstep1 : 2 * (1 - α) * ((t + r ^ 2) / ((1 - r ^ 2) * (1 + (1 - 2 * α) * t))) =
        2 * (1 - α) / (1 - r ^ 2) * ((t + r ^ 2) / (1 + (1 - 2 * α) * t)) := by
      field_simp [h1r2_pos.ne', h1kt_pos.ne']
    calc ‖z * deriv p z / p z‖
        ≤ 2 * (1 - α) * ((t + r ^ 2) / ((1 - r ^ 2) * (1 + (1 - 2 * α) * t))) := hquot1
      _ = 2 * (1 - α) / (1 - r ^ 2) * ((t + r ^ 2) / (1 + (1 - 2 * α) * t)) := hstep1
      _ ≤ 2 * (1 - α) / (1 - r ^ 2) * ((T + r ^ 2) / (1 + (1 - 2 * α) * T)) :=
          mul_le_mul_of_nonneg_left hmono_t (by positivity)
      _ = 2 * (1 - α) * r / (1 - r ^ 2) *
            ((‖b‖ * r ^ 2 + 2 * r + ‖b‖) /
              ((1 - 2 * α) * r ^ 2 + 2 * (1 - α) * ‖b‖ * r + 1)) := by
          rw [hT_simp]; ring

/-- Specialization of McCarty's lemma to `α = 0` (`Complex.IsNormalizedCaratheodory`):
`‖z * deriv p z / p z‖ ≤ ‖z‖ / (1 - ‖z‖ ^ 2) *`
`((‖deriv p 0‖ * ‖z‖ ^ 2 + 4 * ‖z‖ + ‖deriv p 0‖) / (‖z‖ ^ 2 + ‖deriv p 0‖ * ‖z‖ + 1))`. -/
theorem IsNormalizedCaratheodory.norm_mul_deriv_div_le_of_deriv_zero {p : ℂ → ℂ}
    (hp : IsNormalizedCaratheodory p) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖z * deriv p z / p z‖ ≤ ‖z‖ / (1 - ‖z‖ ^ 2) *
      ((‖deriv p 0‖ * ‖z‖ ^ 2 + 4 * ‖z‖ + ‖deriv p 0‖) /
        (‖z‖ ^ 2 + ‖deriv p 0‖ * ‖z‖ + 1)) := by
  let b : ℂ := deriv p 0 / 2
  have hb_eq : deriv p 0 = 2 * b := by dsimp [b]; ring
  have hcw : IsCaratheodoryWithCoeff 0 b p := isCaratheodoryWithCoeff_zero_iff.mpr ⟨hp, hb_eq⟩
  have hm := hcw.norm_mul_deriv_div_le le_rfl hz
  have hnorm_b : ‖b‖ = ‖deriv p 0‖ / 2 := by rw [hb_eq, norm_mul, norm_ofNat]; ring
  have hden_ne : ‖z‖ ^ 2 + ‖deriv p 0‖ * ‖z‖ + 1 ≠ 0 := by positivity
  have h1z_ne : 1 - ‖z‖ ^ 2 ≠ 0 := by
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    nlinarith [norm_nonneg z]
  rw [hnorm_b] at hm
  refine hm.trans_eq ?_
  field_simp [h1z_ne, hden_ne]
  ring

/-- Positive witness: for every `α < 1` and `‖b‖ ≤ 1`, `PaperLib.Complex.mccartyExtremal α b`
belongs to `Complex.IsCaratheodoryWithCoeff α b`. -/
theorem isCaratheodoryWithCoeff_mccartyExtremal {α : ℝ} {b : ℂ} (hα : α < 1) (hb : ‖b‖ ≤ 1) :
    IsCaratheodoryWithCoeff α b (PaperLib.Complex.mccartyExtremal α b) := by
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα
  have h1α_ne : ((1 - α : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr h1α_pos.ne'
  let ω : ℂ → ℂ := fun z ↦ z * (z + b) / (1 + starRingEnd ℂ b * z)
  have hden_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 + starRingEnd ℂ b * z ≠ 0 := fun z hz ↦ by
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hprod : ‖starRingEnd ℂ b * z‖ < 1 := by
      rw [norm_mul, norm_conj]
      calc ‖b‖ * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hb (norm_nonneg z)
        _ < 1 := by simpa using hz1
    have hne : 1 - -(starRingEnd ℂ b * z) ≠ 0 :=
      (isUnit_one_sub_of_norm_lt_one (by simpa using hprod)).ne_zero
    simpa [sub_neg_eq_add] using hne
  have hω_diff : DifferentiableOn ℂ ω (Metric.ball 0 1) :=
    (differentiableOn_id.mul (differentiableOn_id.add (differentiableOn_const b))).div
      ((differentiableOn_const 1).add ((differentiableOn_const _).mul differentiableOn_id))
      hden_ne
  have hω0 : ω 0 = 0 := by simp [ω]
  have hω_norm : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖ω z‖ ≤ ‖z‖ := fun z hz ↦ by
    rcases hb.eq_or_lt with hb1 | hb1
    · have hbb : starRingEnd ℂ b * b = 1 := by
        rw [conj_mul', hb1]
        norm_num
      have hz_eq : z + b = b * (1 + starRingEnd ℂ b * z) := by
        calc z + b = (starRingEnd ℂ b * b) * z + b := by rw [hbb, one_mul]
          _ = b * (1 + starRingEnd ℂ b * z) := by ring
      have hω_eq : ω z = b * z := by
        dsimp only [ω]
        rw [hz_eq, show z * (b * (1 + starRingEnd ℂ b * z)) =
          b * z * (1 + starRingEnd ℂ b * z) by ring, mul_div_cancel_right₀ _ (hden_ne z hz)]
      rw [hω_eq, norm_mul, hb1, one_mul]
    · have hmaps := TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one
        (a := -b) (by simpa using hb1) hz
      have hlt : ‖(z + b) / (1 + starRingEnd ℂ b * z)‖ < 1 := by
        simpa [mem_ball_zero_iff, sub_neg_eq_add, map_neg, neg_mul] using hmaps
      dsimp only [ω]
      rw [mul_div_assoc, norm_mul]
      calc ‖z‖ * ‖(z + b) / (1 + starRingEnd ℂ b * z)‖
          ≤ ‖z‖ * 1 := mul_le_mul_of_nonneg_left hlt.le (norm_nonneg z)
        _ = ‖z‖ := mul_one _
  have hω_lt : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖ω z‖ < 1 := fun z hz ↦
    (hω_norm z hz).trans_lt (mem_ball_zero_iff.mp hz)
  have h1ω_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 - ω z ≠ 0 := fun z hz ↦
    (isUnit_one_sub_of_norm_lt_one (hω_lt z hz)).ne_zero
  let q : ℂ → ℂ := fun z ↦ (1 + ω z) / (1 - ω z)
  have hq : IsNormalizedCaratheodory q :=
    isNormalizedCaratheodory_iff_exists_schwarz.mpr ⟨ω, hω_diff, hω0, hω_norm, fun _ _ ↦ rfl⟩
  have hm_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      (PaperLib.Complex.mccartyExtremal α b z - (α : ℂ)) / ((1 - α : ℝ) : ℂ) = q z :=
    fun z hz ↦ by
      have hD1 : 1 + starRingEnd ℂ b * z ≠ 0 := hden_ne z hz
      have hD2 : 1 - ω z ≠ 0 := h1ω_ne z hz
      have hD3 : 1 + (starRingEnd ℂ b - b) * z - z ^ 2 ≠ 0 := by
        have hfac : 1 + (starRingEnd ℂ b - b) * z - z ^ 2 =
            (1 + starRingEnd ℂ b * z) * (1 - ω z) := by
          dsimp only [ω]
          field_simp [hD1]
          ring
        rw [hfac]
        exact mul_ne_zero hD1 hD2
      have h1ω_exp : 1 - ω z = (1 + (starRingEnd ℂ b - b) * z - z ^ 2) /
          (1 + starRingEnd ℂ b * z) := by
        dsimp only [ω]
        rw [one_sub_div hD1]
        congr 1
        ring
      have h1pω_exp : 1 + ω z = (1 + (starRingEnd ℂ b + b) * z + z ^ 2) /
          (1 + starRingEnd ℂ b * z) := by
        dsimp only [ω]
        rw [one_add_div hD1]
        congr 1
        ring
      have hq_exp : q z = (1 + (starRingEnd ℂ b + b) * z + z ^ 2) /
          (1 + (starRingEnd ℂ b - b) * z - z ^ 2) := by
        dsimp only [q]
        rw [h1pω_exp, h1ω_exp, div_div_div_cancel_right₀ hD1]
      rw [PaperLib.Complex.mccartyExtremal_apply, hq_exp, div_eq_iff h1α_ne]
      calc
        (1 + (starRingEnd ℂ b + ((1 - 2 * α : ℝ) : ℂ) * b) * z +
            ((1 - 2 * α : ℝ) : ℂ) * z ^ 2) /
            (1 + (starRingEnd ℂ b - b) * z - z ^ 2) - (α : ℂ)
          = ((1 + (starRingEnd ℂ b + ((1 - 2 * α : ℝ) : ℂ) * b) * z +
                ((1 - 2 * α : ℝ) : ℂ) * z ^ 2) -
              (α : ℂ) * (1 + (starRingEnd ℂ b - b) * z - z ^ 2)) /
              (1 + (starRingEnd ℂ b - b) * z - z ^ 2) := by
            rw [eq_div_iff hD3, sub_mul, div_mul_cancel₀ _ hD3]
        _ = ((1 + (starRingEnd ℂ b + b) * z + z ^ 2) * ((1 - α : ℝ) : ℂ)) /
              (1 + (starRingEnd ℂ b - b) * z - z ^ 2) := by
            congr 1
            push_cast
            ring
        _ = ((1 + (starRingEnd ℂ b + b) * z + z ^ 2) /
              (1 + (starRingEnd ℂ b - b) * z - z ^ 2)) * ((1 - α : ℝ) : ℂ) := by
            ring
  have hq_diff : DifferentiableOn ℂ q (Metric.ball 0 1) :=
    (isCaratheodoryOnDisc_iff.mp (isNormalizedCaratheodory_iff.mp hq).1).1
  have hm_q : IsNormalizedCaratheodory (fun z ↦ (PaperLib.Complex.mccartyExtremal α b z - (α : ℂ)) /
      ((1 - α : ℝ) : ℂ)) := by
    rw [isNormalizedCaratheodory_iff, isCaratheodoryOnDisc_iff]
    refine ⟨⟨hq_diff.congr fun z hz ↦ hm_eq z hz, fun z hz ↦ ?_⟩, ?_⟩
    · rw [hm_eq z hz]
      exact (hq.re_pos hz).le
    · rw [hm_eq 0 (mem_ball_self one_pos), (isNormalizedCaratheodory_iff.mp hq).2]
  have hp_ord : IsCaratheodoryOfOrder' α (PaperLib.Complex.mccartyExtremal α b) :=
    isCaratheodoryOfOrder_iff_isNormalizedCaratheodory.mpr ⟨hα, hm_q⟩
  refine ⟨hp_ord, ?_⟩
  have hev_p : PaperLib.Complex.mccartyExtremal α b =ᶠ[𝓝 (0 : ℂ)]
      fun z ↦ (α : ℂ) + ((1 - α : ℝ) : ℂ) * q z := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with z hz
    have h := hm_eq z hz
    rw [div_eq_iff h1α_ne] at h
    linear_combination h
  have hωd0 : HasDerivAt ω b 0 := by
    have hnum : HasDerivAt (fun z : ℂ ↦ z * (z + b)) (1 * (0 + b) + 0 * 1) 0 :=
      (hasDerivAt_id (0 : ℂ)).mul ((hasDerivAt_id (0 : ℂ)).add_const b)
    have hden : HasDerivAt (fun z : ℂ ↦ 1 + starRingEnd ℂ b * z) (starRingEnd ℂ b) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (starRingEnd ℂ b)).const_add 1
    have hd : HasDerivAt (fun z : ℂ ↦ z * (z + b) / (1 + starRingEnd ℂ b * z))
        (((1 * (0 + b) + 0 * 1) * (1 + starRingEnd ℂ b * 0) -
          (0 * (0 + b)) * starRingEnd ℂ b) / (1 + starRingEnd ℂ b * 0) ^ 2) 0 :=
      hnum.div hden (by simp)
    simpa [ω] using hd
  have hqd0 : HasDerivAt q (2 * b) 0 := by
    have h1 : HasDerivAt (fun z : ℂ ↦ (1 + ω z) / (1 - ω z))
        ((b * (1 - ω 0) - (1 + ω 0) * -b) / (1 - ω 0) ^ 2) 0 :=
      (hωd0.const_add 1).div (hωd0.const_sub 1) (by simp [hω0])
    simpa [q, hω0, two_mul] using h1
  have hpd0 : HasDerivAt (fun z ↦ (α : ℂ) + ((1 - α : ℝ) : ℂ) * q z)
      (((1 - α : ℝ) : ℂ) * (2 * b)) 0 :=
    (hqd0.const_mul _).const_add (α : ℂ)
  rw [hev_p.deriv_eq, hpd0.deriv]
  ring

/-- Exact radial formula for `‖z * deriv p z / p z‖` on
`PaperLib.Complex.mccartyExtremal α (b : ℂ)` at `z = (r : ℂ)` when `α < 1`, `0 ≤ b`, and
`0 ≤ r < 1` (attaining equality in McCarty's bound when `0 ≤ α < 1` and `0 ≤ b ≤ 1`). -/
theorem norm_mul_deriv_div_mccartyExtremal_ofReal {α b r : ℝ} (hα1 : α < 1) (hb0 : 0 ≤ b)
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ‖(r : ℂ) * deriv (PaperLib.Complex.mccartyExtremal α (b : ℂ)) (r : ℂ) /
        PaperLib.Complex.mccartyExtremal α (b : ℂ) (r : ℂ)‖ =
      2 * (1 - α) * r / (1 - r ^ 2) *
        ((b * r ^ 2 + 2 * r + b) /
          ((1 - 2 * α) * r ^ 2 + 2 * (1 - α) * b * r + 1)) := by
  have h1r2_pos : 0 < 1 - r ^ 2 := by nlinarith
  have h1r2_c_ne : ((1 - r ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr h1r2_pos.ne'
  have hden_pos : 0 < (1 - 2 * α) * r ^ 2 + 2 * (1 - α) * b * r + 1 :=
    mccartyDen_pos hα1 hb0 hr0 hr1
  have hN_deriv : HasDerivAt
      (fun z : ℂ ↦ 1 + (starRingEnd ℂ (b : ℂ) + ((1 - 2 * α : ℝ) : ℂ) * (b : ℂ)) * z +
        ((1 - 2 * α : ℝ) : ℂ) * z ^ 2)
      ((starRingEnd ℂ (b : ℂ) + ((1 - 2 * α : ℝ) : ℂ) * (b : ℂ)) +
        ((1 - 2 * α : ℝ) : ℂ) * (2 * (r : ℂ))) (r : ℂ) := by
    have h1 := ((hasDerivAt_id (r : ℂ)).const_mul
      (starRingEnd ℂ (b : ℂ) + ((1 - 2 * α : ℝ) : ℂ) * (b : ℂ))).const_add 1
    have h2 := (hasDerivAt_pow 2 (r : ℂ)).const_mul ((1 - 2 * α : ℝ) : ℂ)
    exact (HasDerivAt.add h1 h2).congr_deriv (by ring)
  have hD_deriv : HasDerivAt (fun z : ℂ ↦ 1 + (starRingEnd ℂ (b : ℂ) - (b : ℂ)) * z - z ^ 2)
      ((starRingEnd ℂ (b : ℂ) - (b : ℂ)) - 2 * (r : ℂ)) (r : ℂ) := by
    have h1 := ((hasDerivAt_id (r : ℂ)).const_mul (starRingEnd ℂ (b : ℂ) - (b : ℂ))).const_add 1
    have h2 := hasDerivAt_pow 2 (r : ℂ)
    exact (HasDerivAt.sub h1 h2).congr_deriv (by ring)
  have hD_r : 1 + (starRingEnd ℂ (b : ℂ) - (b : ℂ)) * (r : ℂ) - (r : ℂ) ^ 2 =
      ((1 - r ^ 2 : ℝ) : ℂ) := by
    simp only [conj_ofReal, sub_self, zero_mul, add_zero]
    push_cast
    ring
  have hdiv : HasDerivAt (fun z : ℂ ↦
      (1 + (starRingEnd ℂ (b : ℂ) + ((1 - 2 * α : ℝ) : ℂ) * (b : ℂ)) * z +
        ((1 - 2 * α : ℝ) : ℂ) * z ^ 2) /
      (1 + (starRingEnd ℂ (b : ℂ) - (b : ℂ)) * z - z ^ 2))
      (((starRingEnd ℂ (b : ℂ) + ((1 - 2 * α : ℝ) : ℂ) * (b : ℂ) +
          ((1 - 2 * α : ℝ) : ℂ) * (2 * (r : ℂ))) *
          (1 + (starRingEnd ℂ (b : ℂ) - (b : ℂ)) * (r : ℂ) - (r : ℂ) ^ 2) -
        (1 + (starRingEnd ℂ (b : ℂ) + ((1 - 2 * α : ℝ) : ℂ) * (b : ℂ)) * (r : ℂ) +
          ((1 - 2 * α : ℝ) : ℂ) * (r : ℂ) ^ 2) *
          ((starRingEnd ℂ (b : ℂ) - (b : ℂ)) - 2 * (r : ℂ))) /
        (1 + (starRingEnd ℂ (b : ℂ) - (b : ℂ)) * (r : ℂ) - (r : ℂ) ^ 2) ^ 2) (r : ℂ) :=
    hN_deriv.div hD_deriv (by rw [hD_r]; exact h1r2_c_ne)
  have hderiv_val : deriv (PaperLib.Complex.mccartyExtremal α (b : ℂ)) (r : ℂ) =
      (((2 * (1 - α) * (b * r ^ 2 + 2 * r + b)) / (1 - r ^ 2) ^ 2 : ℝ) : ℂ) := by
    rw [PaperLib.Complex.mccartyExtremal_def, hdiv.deriv]
    simp only [conj_ofReal, sub_self, zero_sub]
    push_cast
    field_simp [h1r2_pos.ne']
    ring
  have hval : PaperLib.Complex.mccartyExtremal α (b : ℂ) (r : ℂ) =
      ((((1 - 2 * α) * r ^ 2 + 2 * (1 - α) * b * r + 1) / (1 - r ^ 2) : ℝ) : ℂ) := by
    rw [PaperLib.Complex.mccartyExtremal_apply]
    simp only [conj_ofReal, sub_self, zero_mul, add_zero]
    push_cast
    ring
  rw [hderiv_val, hval]
  have hquot_eq : (r : ℂ) * (((2 * (1 - α) * (b * r ^ 2 + 2 * r + b)) / (1 - r ^ 2) ^ 2 : ℝ) : ℂ) /
        ((((1 - 2 * α) * r ^ 2 + 2 * (1 - α) * b * r + 1) / (1 - r ^ 2) : ℝ) : ℂ) =
      ((2 * (1 - α) * r / (1 - r ^ 2) *
        ((b * r ^ 2 + 2 * r + b) /
          ((1 - 2 * α) * r ^ 2 + 2 * (1 - α) * b * r + 1)) : ℝ) : ℂ) := by
    push_cast
    field_simp [h1r2_pos.ne', hden_pos.ne']
  have hnonneg : 0 ≤ 2 * (1 - α) * r / (1 - r ^ 2) *
      ((b * r ^ 2 + 2 * r + b) / ((1 - 2 * α) * r ^ 2 + 2 * (1 - α) * b * r + 1)) := by
    have h1α : 0 ≤ 1 - α := (sub_pos.mpr hα1).le
    positivity
  rw [hquot_eq, norm_real, Real.norm_of_nonneg hnonneg]

/-- Negative witness: the constant zero map does not belong to
`Complex.IsCaratheodoryOfOrder α`. -/
theorem not_isCaratheodoryOfOrder_const_zero (α : ℝ) :
    ¬ IsCaratheodoryOfOrder' α (fun _ ↦ 0) := fun hp ↦
  zero_ne_one hp.map_zero

/-- Negative witness: no function belongs to `Complex.IsCaratheodoryWithCoeff α b` when `1 < ‖b‖`.
-/
theorem not_isCaratheodoryWithCoeff_of_norm_gt_one {α : ℝ} {b : ℂ} (hb : 1 < ‖b‖) (p : ℂ → ℂ) :
    ¬ IsCaratheodoryWithCoeff α b p := fun hp ↦
  not_le_of_gt hb hp.norm_le_one

end McCartyLemma

/-! ### Disc Möbius image bounds -/

section DiscMoebiusBounds

private lemma norm_inv_one_add_sub_sq {z : ℂ} {r : ℝ} (hr0 : 0 ≤ r) (hz : ‖z‖ < 1) (hr : r < 1) :
    (r / (1 - r ^ 2)) ^ 2 - ‖(1 + z)⁻¹ - ((1 - r ^ 2 : ℝ) : ℂ)⁻¹‖ ^ 2 =
      ((r ^ 2 - ‖z‖ ^ 2) / ((1 - r ^ 2) * ‖1 + z‖ ^ 2)) := by
  have h1z_ne : 1 + z ≠ 0 := by
    have h := (isUnit_one_sub_of_norm_lt_one (by simpa using hz : ‖-z‖ < 1)).ne_zero
    simpa [sub_neg_eq_add] using h
  have h1z_pos : 0 < ‖1 + z‖ := norm_pos_iff.mpr h1z_ne
  have h1r2_pos : 0 < 1 - r ^ 2 := by nlinarith
  have h1r2_ne : 1 - r ^ 2 ≠ 0 := h1r2_pos.ne'
  have h1r2_c : ((1 - r ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr h1r2_ne
  have hdiff : (1 + z)⁻¹ - ((1 - r ^ 2 : ℝ) : ℂ)⁻¹ =
      -(z + ((r ^ 2 : ℝ) : ℂ)) / ((1 + z) * ((1 - r ^ 2 : ℝ) : ℂ)) := by
    field_simp [h1z_ne, h1r2_c]
    push_cast
    ring
  rw [hdiff, norm_div, norm_neg, norm_mul, norm_real, Real.norm_of_nonneg h1r2_pos.le]
  have hnum_id : r ^ 2 * ‖1 + z‖ ^ 2 - ‖z + ((r ^ 2 : ℝ) : ℂ)‖ ^ 2 =
      (1 - r ^ 2) * (r ^ 2 - ‖z‖ ^ 2) := by
    simp only [← normSq_eq_norm_sq, normSq_apply, add_re, add_im, one_re, one_im, ofReal_re,
      ofReal_im, add_zero]
    ring
  rw [div_pow, div_pow, mul_pow]
  field_simp [h1z_pos.ne', h1r2_ne]
  nlinarith [hnum_id]

/-- Closed-disc Möbius image bound for `z ↦ (1 + z)⁻¹`: whenever `‖z‖ ≤ r` and `r < 1`,
`‖(1 + z)⁻¹ - ((1 - r ^ 2)⁻¹ : ℂ)‖ ≤ r / (1 - r ^ 2)`. -/
theorem norm_inv_one_add_sub_le {z : ℂ} {r : ℝ} (hz : ‖z‖ ≤ r) (hr : r < 1) :
    ‖(1 + z)⁻¹ - ((1 - r ^ 2)⁻¹ : ℂ)‖ ≤ r / (1 - r ^ 2) := by
  have hr0 : 0 ≤ r := (norm_nonneg z).trans hz
  have hz1 : ‖z‖ < 1 := hz.trans_lt hr
  have h1r2_pos : 0 < 1 - r ^ 2 := by nlinarith
  have hpos : 0 ≤ r / (1 - r ^ 2) := div_nonneg hr0 h1r2_pos.le
  rw [← sq_le_sq₀ (norm_nonneg _) hpos]
  have hid := norm_inv_one_add_sub_sq hr0 hz1 hr
  have hrhs : 0 ≤ (r ^ 2 - ‖z‖ ^ 2) / ((1 - r ^ 2) * ‖1 + z‖ ^ 2) :=
    div_nonneg (by nlinarith [norm_nonneg z]) (mul_nonneg h1r2_pos.le (sq_nonneg _))
  push_cast at hid ⊢
  linarith

/-- Open-disc Möbius image bound for `z ↦ (1 + z)⁻¹`: whenever `‖z‖ < r` and `r < 1`,
`‖(1 + z)⁻¹ - ((1 - r ^ 2)⁻¹ : ℂ)‖ < r / (1 - r ^ 2)`. -/
theorem norm_inv_one_add_sub_lt {z : ℂ} {r : ℝ} (hz : ‖z‖ < r) (hr : r < 1) :
    ‖(1 + z)⁻¹ - ((1 - r ^ 2)⁻¹ : ℂ)‖ < r / (1 - r ^ 2) := by
  have hr0 : 0 < r := (norm_nonneg z).trans_lt hz
  have hz1 : ‖z‖ < 1 := hz.trans hr
  have h1r2_pos : 0 < 1 - r ^ 2 := by nlinarith
  have hpos : 0 ≤ r / (1 - r ^ 2) := div_nonneg hr0.le h1r2_pos.le
  rw [← sq_lt_sq₀ (norm_nonneg _) hpos]
  have hid := norm_inv_one_add_sub_sq hr0.le hz1 hr
  have h1z_ne : 1 + z ≠ 0 := by
    have h := (isUnit_one_sub_of_norm_lt_one (by simpa using hz1 : ‖-z‖ < 1)).ne_zero
    simpa [sub_neg_eq_add] using h
  have h1z_pos : 0 < ‖1 + z‖ := norm_pos_iff.mpr h1z_ne
  have hrhs : 0 < (r ^ 2 - ‖z‖ ^ 2) / ((1 - r ^ 2) * ‖1 + z‖ ^ 2) :=
    div_pos (by nlinarith [norm_nonneg z]) (mul_pos h1r2_pos (sq_pos_of_pos h1z_pos))
  push_cast at hid ⊢
  linarith

private lemma one_sub_div_one_add_sub_eq {z : ℂ} {r : ℝ} (hr0 : 0 ≤ r) (hz : ‖z‖ < 1) (hr : r < 1) :
    (1 - z) / (1 + z) - ((1 + r ^ 2) / (1 - r ^ 2) : ℂ) =
      2 * ((1 + z)⁻¹ - ((1 - r ^ 2)⁻¹ : ℂ)) := by
  have h1z_ne : 1 + z ≠ 0 := by
    have h := (isUnit_one_sub_of_norm_lt_one (by simpa using hz : ‖-z‖ < 1)).ne_zero
    simpa [sub_neg_eq_add] using h
  have h1r2_ne : 1 - r ^ 2 ≠ 0 := by nlinarith
  have h1r2_c : (1 : ℂ) - (r : ℂ) ^ 2 ≠ 0 := by
    rw [show (1 : ℂ) - (r : ℂ) ^ 2 = ((1 - r ^ 2 : ℝ) : ℂ) by push_cast; ring]
    exact ofReal_ne_zero.mpr h1r2_ne
  field_simp [h1z_ne, h1r2_c]
  ring

/-- Closed-disc Möbius image bound for `z ↦ (1 - z) / (1 + z)`: whenever `‖z‖ ≤ r` and `r < 1`,
`‖(1 - z) / (1 + z) - ((1 + r ^ 2) / (1 - r ^ 2) : ℂ)‖ ≤ 2 * r / (1 - r ^ 2)`. -/
theorem norm_one_sub_div_one_add_sub_le {z : ℂ} {r : ℝ} (hz : ‖z‖ ≤ r) (hr : r < 1) :
    ‖(1 - z) / (1 + z) - ((1 + r ^ 2) / (1 - r ^ 2) : ℂ)‖ ≤ 2 * r / (1 - r ^ 2) := by
  have hr0 : 0 ≤ r := (norm_nonneg z).trans hz
  rw [one_sub_div_one_add_sub_eq hr0 (hz.trans_lt hr) hr, norm_mul, norm_ofNat,
    show 2 * r / (1 - r ^ 2) = 2 * (r / (1 - r ^ 2)) by ring]
  exact mul_le_mul_of_nonneg_left (norm_inv_one_add_sub_le hz hr) zero_le_two

/-- Open-disc Möbius image bound for `z ↦ (1 - z) / (1 + z)`: whenever `‖z‖ < r` and `r < 1`,
`‖(1 - z) / (1 + z) - ((1 + r ^ 2) / (1 - r ^ 2) : ℂ)‖ < 2 * r / (1 - r ^ 2)`. -/
theorem norm_one_sub_div_one_add_sub_lt {z : ℂ} {r : ℝ} (hz : ‖z‖ < r) (hr : r < 1) :
    ‖(1 - z) / (1 + z) - ((1 + r ^ 2) / (1 - r ^ 2) : ℂ)‖ < 2 * r / (1 - r ^ 2) := by
  have hr0 : 0 ≤ r := (norm_nonneg z).trans hz.le
  rw [one_sub_div_one_add_sub_eq hr0 (hz.trans hr) hr, norm_mul, norm_ofNat,
    show 2 * r / (1 - r ^ 2) = 2 * (r / (1 - r ^ 2)) by ring]
  exact mul_lt_mul_of_pos_left (norm_inv_one_add_sub_lt hz hr) zero_lt_two

end DiscMoebiusBounds

end Complex

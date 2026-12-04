module

public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Vector `p`-Laplace Nonlinearity and Tartar–Lindqvist Inequalities

This module defines the vector `p`-Laplace nonlinearity `J_p(ξ) = ‖ξ‖ ^ (p - 2) • ξ` on a real
inner product space `E` and proves its algebraic, continuity, subgradient convexity, strict
monotonicity, and quantitative superquadratic (`2 ≤ p`) and subquadratic (`1 < p ≤ 2`)
Tartar–Lindqvist inequalities.

## Main declarations

* `TauCeti.PDE.pLaplaceVec`, `TauCeti.PDE.pLaplaceVec_smul_of_nonneg`,
  `TauCeti.PDE.inner_pLaplaceVec_self`, `TauCeti.PDE.norm_pLaplaceVec`,
  `TauCeti.PDE.continuous_pLaplaceVec`, `TauCeti.PDE.abs_inner_pLaplaceVec_le`,
  `TauCeti.PDE.inner_pLaplaceVec_le`.
* `TauCeti.PDE.rpow_div_add_inner_pLaplaceVec_lt_of_ne`,
  `TauCeti.PDE.rpow_div_add_inner_pLaplaceVec_le`,
  `TauCeti.PDE.rpow_div_add_inner_pLaplaceVec_eq_iff`,
  `TauCeti.PDE.inner_pLaplaceVec_sub_nonneg`,
  `TauCeti.PDE.inner_pLaplaceVec_sub_pos_of_ne`,
  `TauCeti.PDE.inner_pLaplaceVec_sub_eq_zero_iff`,
  `TauCeti.PDE.inner_pLaplaceVec_sub_eq`.
* `TauCeti.PDE.two_rpow_mul_norm_sub_rpow_le_inner_pLaplaceVec_sub`,
  `TauCeti.PDE.subquadratic_mul_norm_sub_sq_le_inner_pLaplaceVec_sub`,
  `TauCeti.PDE.subquadratic_mul_norm_sub_rpow_le_rpow_inner_pLaplaceVec_sub`.
-/

public section

noncomputable section

open Filter
open scoped InnerProductSpace Topology

/-! ### Vector `p`-Laplace nonlinearity and Tartar–Lindqvist inequalities -/

namespace TauCeti.PDE

section VectorInequalities

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The vector `p`-Laplace nonlinearity `J_p(ξ) = ‖ξ‖ ^ (p - 2) • ξ` on a real inner product
space `E`. -/
def pLaplaceVec (p : ℝ) (ξ : E) : E := ‖ξ‖ ^ (p - 2) • ξ

/-- Definitional unfolding of `pLaplaceVec p ξ` as `‖ξ‖ ^ (p - 2) • ξ`. -/
theorem pLaplaceVec_def (p : ℝ) (ξ : E) : pLaplaceVec p ξ = ‖ξ‖ ^ (p - 2) • ξ := by rfl

/-- The vector `p`-Laplace nonlinearity vanishes at `0`. -/
@[simp, grind =] theorem pLaplaceVec_zero (p : ℝ) : pLaplaceVec p (0 : E) = 0 := by
  simp [pLaplaceVec]

/-- For `p = 2`, the vector `p`-Laplace nonlinearity reduces to the identity map. -/
@[simp] theorem pLaplaceVec_two (ξ : E) : pLaplaceVec 2 ξ = ξ := by simp [pLaplaceVec]

/-- Oddness of the vector `p`-Laplace nonlinearity: `J_p(-ξ) = -J_p(ξ)`. -/
@[simp] theorem pLaplaceVec_neg (p : ℝ) (ξ : E) : pLaplaceVec p (-ξ) = -pLaplaceVec p ξ := by
  simp [pLaplaceVec]

/-- Positive homogeneity of degree `p - 1` of `pLaplaceVec p` for `1 < p` and `0 ≤ t`. -/
theorem pLaplaceVec_smul_of_nonneg {p t : ℝ} (hp : 1 < p) (ht : 0 ≤ t) (ξ : E) :
    pLaplaceVec p (t • ξ) = t ^ (p - 1) • pLaplaceVec p ξ := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos; · simp [Real.zero_rpow (sub_ne_zero.mpr hp.ne')]
  rcases eq_or_ne ξ 0 with rfl | hξ; · simp
  rw [pLaplaceVec, pLaplaceVec, norm_smul, Real.norm_of_nonneg ht_pos.le,
    Real.mul_rpow ht_pos.le (norm_nonneg ξ), smul_smul, smul_smul]; congr 1
  have ht_pow : t ^ (p - 2) * t = t ^ (p - 1) := by
    rw [← Real.rpow_add_one ht_pos.ne' (p - 2)]; congr 1; ring
  linear_combination ‖ξ‖ ^ (p - 2) * ht_pow

/-- Diagonal evaluation `⟪J_p(ξ), ξ⟫ = ‖ξ‖ ^ p` for `1 < p`. -/
theorem inner_pLaplaceVec_self {p : ℝ} (hp : 1 < p) (ξ : E) :
    ⟪pLaplaceVec p ξ, ξ⟫_ℝ = ‖ξ‖ ^ p := by
  rcases eq_or_ne ξ 0 with rfl | hξ; · simp [Real.zero_rpow (zero_lt_one.trans hp).ne']
  rw [pLaplaceVec, real_inner_smul_left, real_inner_self_eq_norm_sq,
    ← Real.rpow_natCast ‖ξ‖ 2, ← Real.rpow_add (norm_pos_iff.mpr hξ)]; congr 1; push_cast; ring

/-- Norm identity `‖J_p(ξ)‖ = ‖ξ‖ ^ (p - 1)` for `1 < p`. -/
theorem norm_pLaplaceVec {p : ℝ} (hp : 1 < p) (ξ : E) : ‖pLaplaceVec p ξ‖ = ‖ξ‖ ^ (p - 1) := by
  rcases eq_or_ne ξ 0 with rfl | hξ; · simp [Real.zero_rpow (sub_ne_zero.mpr hp.ne')]
  have hpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  rw [pLaplaceVec, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _),
    ← Real.rpow_add_one hpos.ne']; congr 1; ring

/-- Continuity of `ξ ↦ J_p(ξ)` on `E` for `1 < p`. -/
theorem continuous_pLaplaceVec {p : ℝ} (hp : 1 < p) : Continuous (pLaplaceVec p : E → E) := by
  rw [continuous_iff_continuousAt]; intro ξ
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [ContinuousAt, pLaplaceVec_zero, tendsto_zero_iff_norm_tendsto_zero]
    have hcont : ContinuousAt (fun y : E ↦ ‖y‖ ^ (p - 1)) 0 :=
      continuousAt_id.norm.rpow_const (Or.inr (sub_pos.mpr hp).le)
    simpa [norm_pLaplaceVec hp, Real.zero_rpow (sub_ne_zero.mpr hp.ne')] using hcont.tendsto
  · exact (continuousAt_id.norm.rpow_const (Or.inl (norm_ne_zero_iff.mpr hξ))).smul continuousAt_id

/-- Pointwise Cauchy–Schwarz growth bound `|⟪J_p(ξ), η⟫| ≤ ‖ξ‖ ^ (p - 1) * ‖η‖` for `1 < p`. -/
theorem abs_inner_pLaplaceVec_le {p : ℝ} (hp : 1 < p) (ξ η : E) :
    |⟪pLaplaceVec p ξ, η⟫_ℝ| ≤ ‖ξ‖ ^ (p - 1) * ‖η‖ := by
  simpa [norm_pLaplaceVec hp] using abs_real_inner_le_norm (pLaplaceVec p ξ) η

/-- One-sided Cauchy–Schwarz bound `⟪J_p(ξ), η⟫ ≤ ‖ξ‖ ^ (p - 1) * ‖η‖` for `1 < p`. -/
theorem inner_pLaplaceVec_le {p : ℝ} (hp : 1 < p) (ξ η : E) :
    ⟪pLaplaceVec p ξ, η⟫_ℝ ≤ ‖ξ‖ ^ (p - 1) * ‖η‖ :=
  (le_abs_self _).trans (abs_inner_pLaplaceVec_le hp ξ η)

private lemma rpow_div_add_mul_sub_lt {p a b : ℝ} (hp : 1 < p) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a ≠ b) : a ^ p / p + a ^ (p - 1) * (b - a) < b ^ p / p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hg_cont : Continuous (fun s : ℝ ↦ s ^ p / p) :=
    (continuous_id.rpow_const fun _ ↦ Or.inr hp0.le).div_const p
  have hg_deriv : ∀ s > 0, HasDerivAt (fun s ↦ s ^ p / p) (s ^ (p - 1)) s := fun s hs ↦ by
    simpa [mul_div_cancel_left₀ _ hp0.ne'] using
      (Real.hasDerivAt_rpow_const (x := s) (p := p) (Or.inl hs.ne')).div_const p
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · obtain ⟨c, ⟨hac, _⟩, hc⟩ := exists_hasDerivAt_eq_slope _ _ hlt hg_cont.continuousOn
      fun s hs ↦ hg_deriv s (ha.trans_lt hs.1)
    rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hc
    linarith [mul_lt_mul_of_pos_right (Real.rpow_lt_rpow ha hac (sub_pos.mpr hp)) (sub_pos.mpr hlt)]
  · obtain ⟨c, ⟨hbc, hca⟩, hc⟩ := exists_hasDerivAt_eq_slope _ _ hgt hg_cont.continuousOn
      fun s hs ↦ hg_deriv s (hb.trans_lt hs.1)
    rw [eq_div_iff (sub_pos.mpr hgt).ne'] at hc
    linarith [mul_lt_mul_of_pos_right (Real.rpow_lt_rpow (hb.trans_lt hbc).le hca (sub_pos.mpr hp))
      (sub_pos.mpr hgt)]

/-- Strict subgradient convexity inequality for `ξ ↦ ‖ξ‖ ^ p / p` when `1 < p` and `ξ ≠ η`. -/
theorem rpow_div_add_inner_pLaplaceVec_lt_of_ne {p : ℝ} (hp : 1 < p) {ξ η : E} (hne : ξ ≠ η) :
    ‖ξ‖ ^ p / p + ⟪pLaplaceVec p ξ, η - ξ⟫_ℝ < ‖η‖ ^ p / p := by
  rw [inner_sub_right, inner_pLaplaceVec_self hp]
  by_cases hnorm : ‖ξ‖ = ‖η‖
  · have hξ0 : ξ ≠ 0 := fun h0 ↦
      hne (h0.trans (norm_eq_zero.mp (hnorm.symm.trans (by simp [h0]))).symm)
    have hsq : 0 < ‖ξ - η‖ ^ 2 := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) 2
    rw [norm_sub_sq_real, ← hnorm] at hsq
    have hp_in : ⟪pLaplaceVec p ξ, η⟫_ℝ < ‖ξ‖ ^ p := by
      rw [← inner_pLaplaceVec_self hp, pLaplaceVec, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq]
      exact mul_lt_mul_of_pos_left (by linarith) (Real.rpow_pos_of_pos (norm_pos_iff.mpr hξ0) _)
    rw [← hnorm]; linarith
  · have hmul : ‖ξ‖ ^ (p - 1) * (‖η‖ - ‖ξ‖) = ‖ξ‖ ^ (p - 1) * ‖η‖ - ‖ξ‖ ^ p := by
      rw [mul_sub]; congr 1; rcases eq_or_ne ξ 0 with rfl | hξ
      · simp [Real.zero_rpow (zero_lt_one.trans hp).ne']
      · rw [← Real.rpow_add_one (norm_ne_zero_iff.mpr hξ) (p - 1)]; congr 1; ring
    linarith [inner_pLaplaceVec_le hp ξ η,
      rpow_div_add_mul_sub_lt hp (norm_nonneg ξ) (norm_nonneg η) hnorm]

/-- First-order subgradient convexity inequality `(1 / p) ‖ξ‖ ^ p + ⟪J_p(ξ), η - ξ⟫ ≤
(1 / p) ‖η‖ ^ p` for `1 < p`. -/
theorem rpow_div_add_inner_pLaplaceVec_le {p : ℝ} (hp : 1 < p) (ξ η : E) :
    ‖ξ‖ ^ p / p + ⟪pLaplaceVec p ξ, η - ξ⟫_ℝ ≤ ‖η‖ ^ p / p := by
  rcases eq_or_ne ξ η with rfl | hne; · simp
  exact (rpow_div_add_inner_pLaplaceVec_lt_of_ne hp hne).le

/-- Equality in the subgradient convexity inequality holds if and only if `ξ = η`. -/
theorem rpow_div_add_inner_pLaplaceVec_eq_iff {p : ℝ} (hp : 1 < p) {ξ η : E} :
    ‖ξ‖ ^ p / p + ⟪pLaplaceVec p ξ, η - ξ⟫_ℝ = ‖η‖ ^ p / p ↔ ξ = η :=
  ⟨fun heq ↦ by_contra fun hne ↦ (rpow_div_add_inner_pLaplaceVec_lt_of_ne hp hne).ne heq,
    fun h ↦ by simp [h]⟩

/-- Monotonicity `0 ≤ ⟪J_p(ξ) - J_p(η), ξ - η⟫` for `1 < p`. -/
theorem inner_pLaplaceVec_sub_nonneg {p : ℝ} (hp : 1 < p) (ξ η : E) :
    0 ≤ ⟪pLaplaceVec p ξ - pLaplaceVec p η, ξ - η⟫_ℝ := by
  have h : ⟪pLaplaceVec p ξ, ξ - η⟫_ℝ = -⟪pLaplaceVec p ξ, η - ξ⟫_ℝ := by
    rw [← inner_neg_right, neg_sub]
  rw [inner_sub_left, h]
  linarith [rpow_div_add_inner_pLaplaceVec_le hp ξ η, rpow_div_add_inner_pLaplaceVec_le hp η ξ]

/-- Strict monotonicity `0 < ⟪J_p(ξ) - J_p(η), ξ - η⟫` whenever `1 < p` and `ξ ≠ η`. -/
theorem inner_pLaplaceVec_sub_pos_of_ne {p : ℝ} (hp : 1 < p) {ξ η : E} (hne : ξ ≠ η) :
    0 < ⟪pLaplaceVec p ξ - pLaplaceVec p η, ξ - η⟫_ℝ := by
  have h : ⟪pLaplaceVec p ξ, ξ - η⟫_ℝ = -⟪pLaplaceVec p ξ, η - ξ⟫_ℝ := by
    rw [← inner_neg_right, neg_sub]
  rw [inner_sub_left, h]
  linarith [rpow_div_add_inner_pLaplaceVec_lt_of_ne hp hne,
    rpow_div_add_inner_pLaplaceVec_lt_of_ne hp hne.symm]

/-- Strict monotonicity characterization `⟪J_p(ξ) - J_p(η), ξ - η⟫ = 0 ↔ ξ = η` for `1 < p`. -/
@[simp] theorem inner_pLaplaceVec_sub_eq_zero_iff {p : ℝ} (hp : 1 < p) {ξ η : E} :
    ⟪pLaplaceVec p ξ - pLaplaceVec p η, ξ - η⟫_ℝ = 0 ↔ ξ = η :=
  ⟨fun h0 ↦ by_contra fun hne ↦ (inner_pLaplaceVec_sub_pos_of_ne hp hne).ne' h0,
    fun h ↦ by simp [h]⟩

/-- Exact algebraic polarization identity for `⟪J_p(ξ) - J_p(η), ξ - η⟫`, valid unconditionally
for all real exponents `p : ℝ` and vectors `ξ, η : E`. -/
theorem inner_pLaplaceVec_sub_eq (p : ℝ) (ξ η : E) :
    ⟪pLaplaceVec p ξ - pLaplaceVec p η, ξ - η⟫_ℝ =
      ((‖ξ‖ ^ (p - 2) + ‖η‖ ^ (p - 2)) / 2) * ‖ξ - η‖ ^ 2 +
        (‖ξ‖ ^ (p - 2) - ‖η‖ ^ (p - 2)) * (‖ξ‖ ^ 2 - ‖η‖ ^ 2) / 2 := by
  rw [norm_sub_sq_real, inner_sub_left, inner_sub_right, inner_sub_right, pLaplaceVec, pLaplaceVec,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm η ξ]; ring

/-- **Superquadratic Tartar–Lindqvist strong `p`-monotonicity (`2 ≤ p`).** For all `ξ, η : E`,
`2 ^ (1 - p) * ‖ξ - η‖ ^ p ≤ ⟪J_p(ξ) - J_p(η), ξ - η⟫`. -/
theorem two_rpow_mul_norm_sub_rpow_le_inner_pLaplaceVec_sub {p : ℝ} (hp : 2 ≤ p) (ξ η : E) :
    (2 : ℝ) ^ (1 - p) * ‖ξ - η‖ ^ p ≤ ⟪pLaplaceVec p ξ - pLaplaceVec p η, ξ - η⟫_ℝ := by
  have hp2 : 0 ≤ p - 2 := sub_nonneg.mpr hp
  have hmono_term : 0 ≤ (‖ξ‖ ^ (p - 2) - ‖η‖ ^ (p - 2)) * (‖ξ‖ ^ 2 - ‖η‖ ^ 2) / 2 := by
    refine div_nonneg ?_ zero_le_two
    rcases le_total ‖ξ‖ ‖η‖ with hle | hge
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (Real.rpow_le_rpow (norm_nonneg ξ) hle hp2))
        (sub_nonpos.mpr (pow_le_pow_left₀ (norm_nonneg ξ) hle 2))
    · exact mul_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow (norm_nonneg η) hge hp2))
        (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg η) hge 2))
  rcases eq_or_ne ξ η with rfl | hne
  · simp [Real.zero_rpow (lt_of_lt_of_le zero_lt_two hp).ne']
  · have hdiff_pos : 0 < ‖ξ - η‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have htri : ‖ξ - η‖ ≤ 2 * max ‖ξ‖ ‖η‖ := by
      linarith [norm_sub_le ξ η, le_max_left ‖ξ‖ ‖η‖, le_max_right ‖ξ‖ ‖η‖]
    have hmax_pow : (max ‖ξ‖ ‖η‖) ^ (p - 2) ≤ ‖ξ‖ ^ (p - 2) + ‖η‖ ^ (p - 2) := by
      rcases max_cases ‖ξ‖ ‖η‖ with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
      · exact le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg η) _)
      · exact le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg ξ) _)
    have hrpow_bound : ‖ξ - η‖ ^ (p - 2) ≤ 2 ^ (p - 2) * (‖ξ‖ ^ (p - 2) + ‖η‖ ^ (p - 2)) :=
      (Real.rpow_le_rpow hdiff_pos.le htri hp2).trans <|
        (Real.mul_rpow zero_le_two ((norm_nonneg ξ).trans (le_max_left _ _))).trans_le <|
          mul_le_mul_of_nonneg_left hmax_pow (by positivity)
    have h2pow : (2 : ℝ) ^ (1 - p) * (2 : ℝ) ^ (p - 2) = 1 / 2 := by
      rw [← Real.rpow_add zero_lt_two, show (1 - p) + (p - 2) = -1 by ring, Real.rpow_neg_one]; ring
    have hnorm_split : ‖ξ - η‖ ^ p = ‖ξ - η‖ ^ (p - 2) * ‖ξ - η‖ ^ 2 := by
      rw [← Real.rpow_natCast ‖ξ - η‖ 2, ← Real.rpow_add hdiff_pos]; congr 1; push_cast; ring
    have hstep : (2 : ℝ) ^ (1 - p) * ‖ξ - η‖ ^ p ≤
        ((‖ξ‖ ^ (p - 2) + ‖η‖ ^ (p - 2)) / 2) * ‖ξ - η‖ ^ 2 := by
      calc (2 : ℝ) ^ (1 - p) * ‖ξ - η‖ ^ p
          = (2 : ℝ) ^ (1 - p) * ‖ξ - η‖ ^ (p - 2) * ‖ξ - η‖ ^ 2 := by rw [hnorm_split]; ring
        _ ≤ (2 : ℝ) ^ (1 - p) * (2 ^ (p - 2) * (‖ξ‖ ^ (p - 2) + ‖η‖ ^ (p - 2))) *
              ‖ξ - η‖ ^ 2 := by gcongr
        _ = ((‖ξ‖ ^ (p - 2) + ‖η‖ ^ (p - 2)) / 2) * ‖ξ - η‖ ^ 2 := by
            linear_combination (‖ξ‖ ^ (p - 2) + ‖η‖ ^ (p - 2)) * ‖ξ - η‖ ^ 2 * h2pow
    rw [inner_pLaplaceVec_sub_eq]; linarith

/-- **Subquadratic singular Tartar–Lindqvist monotonicity (`1 < p ≤ 2`).** Whenever
`0 < ‖ξ‖ + ‖η‖`, one has
`(p - 1) * (‖ξ‖ + ‖η‖) ^ (p - 2) * ‖ξ - η‖ ^ 2 ≤ ⟪J_p(ξ) - J_p(η), ξ - η⟫`. -/
theorem subquadratic_mul_norm_sub_sq_le_inner_pLaplaceVec_sub {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    {ξ η : E} (hpos : 0 < ‖ξ‖ + ‖η‖) :
    (p - 1) * (‖ξ‖ + ‖η‖) ^ (p - 2) * ‖ξ - η‖ ^ 2 ≤
      ⟪pLaplaceVec p ξ - pLaplaceVec p η, ξ - η⟫_ℝ := by
  rcases eq_or_ne ξ η with rfl | hne; · simp
  set δ := ξ - η
  have hreg : ∀ ε > (0 : ℝ), (p - 1) * ((‖ξ‖ + ‖η‖) ^ 2 + ε) ^ ((p - 2) / 2) * ‖δ‖ ^ 2 ≤
      (‖ξ‖ ^ 2 + ε) ^ ((p - 2) / 2) * ⟪ξ, δ⟫_ℝ - (‖η‖ ^ 2 + ε) ^ ((p - 2) / 2) * ⟪η, δ⟫_ℝ := by
    intro ε hε
    let γ : ℝ → E := fun t ↦ η + t • δ
    let g : ℝ → ℝ := fun t ↦ (‖γ t‖ ^ 2 + ε) ^ ((p - 2) / 2) * ⟪γ t, δ⟫_ℝ
    let g' : ℝ → ℝ := fun t ↦ (‖γ t‖ ^ 2 + ε) ^ ((p - 2) / 2) * ‖δ‖ ^ 2 +
      (p - 2) * (‖γ t‖ ^ 2 + ε) ^ ((p - 2) / 2 - 1) * ⟪γ t, δ⟫_ℝ ^ 2
    have hderiv : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t ↦ by
      have hγ : HasDerivAt γ δ t := by simpa [γ] using ((hasDerivAt_id t).smul_const δ).const_add η
      have hsq : HasDerivAt (fun s : ℝ ↦ ‖γ s‖ ^ 2 + ε) (2 * ⟪γ t, δ⟫_ℝ) t := by
        simpa [Function.comp_def, smul_eq_mul] using
          ((hasStrictFDerivAt_norm_sq (γ t)).hasFDerivAt.comp_hasDerivAt t hγ).add_const ε
      have hpos_t : 0 < ‖γ t‖ ^ 2 + ε := by positivity
      have hrpow : HasDerivAt (fun s : ℝ ↦ (‖γ s‖ ^ 2 + ε) ^ ((p - 2) / 2))
          ((p - 2) * (‖γ t‖ ^ 2 + ε) ^ ((p - 2) / 2 - 1) * ⟪γ t, δ⟫_ℝ) t :=
        (hsq.rpow_const (p := (p - 2) / 2) (Or.inl hpos_t.ne')).congr_deriv (by ring)
      have hlin : HasDerivAt (fun s : ℝ ↦ ⟪γ s, δ⟫_ℝ) (‖δ‖ ^ 2) t := by
        simpa [real_inner_self_eq_norm_sq] using hγ.inner ℝ (hasDerivAt_const t δ)
      exact (hrpow.mul hlin).congr_deriv (by dsimp only [g']; ring)
    obtain ⟨t, ⟨ht0, ht1⟩, hslope⟩ := exists_hasDerivAt_eq_slope g g' zero_lt_one
      (fun s _ ↦ (hderiv s).continuousAt.continuousWithinAt) (fun s _ ↦ hderiv s)
    have hpos_t : 0 < ‖γ t‖ ^ 2 + ε := by positivity
    have hcs : ⟪γ t, δ⟫_ℝ ^ 2 ≤ (‖γ t‖ ^ 2 + ε) * ‖δ‖ ^ 2 := by
      have h1 := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (γ t) δ) 2
      rw [sq_abs, mul_pow] at h1; exact h1.trans (by gcongr; linarith)
    have hrpow_combine : (‖γ t‖ ^ 2 + ε) ^ ((p - 2) / 2 - 1) * (‖γ t‖ ^ 2 + ε) =
        (‖γ t‖ ^ 2 + ε) ^ ((p - 2) / 2) := by
      rw [← Real.rpow_add_one hpos_t.ne' ((p - 2) / 2 - 1)]; congr 1; ring
    have hg'_lower1 : (p - 1) * (‖γ t‖ ^ 2 + ε) ^ ((p - 2) / 2) * ‖δ‖ ^ 2 ≤ g' t := by
      have hmul1 : (‖γ t‖ ^ 2 + ε) ^ ((p - 2) / 2 - 1) * ⟪γ t, δ⟫_ℝ ^ 2 ≤
          (‖γ t‖ ^ 2 + ε) ^ ((p - 2) / 2) * ‖δ‖ ^ 2 :=
        (mul_le_mul_of_nonneg_left hcs (by positivity)).trans_eq
          (by linear_combination ‖δ‖ ^ 2 * hrpow_combine)
      have hmul2 := mul_le_mul_of_nonpos_left hmul1 (sub_nonpos.mpr hp2)
      dsimp only [g']; linarith
    have hγ_norm : ‖γ t‖ ≤ ‖ξ‖ + ‖η‖ := by
      have hγ_eq : γ t = (1 - t) • η + t • ξ := by
        simp only [γ, δ, smul_sub, sub_smul, one_smul]; abel
      rw [hγ_eq]; refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht0.le]
      nlinarith [norm_nonneg ξ, norm_nonneg η]
    have hg'_lower2 : (p - 1) * ((‖ξ‖ + ‖η‖) ^ 2 + ε) ^ ((p - 2) / 2) * ‖δ‖ ^ 2 ≤ g' t :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hpos_t (by gcongr) (by linarith)) (sub_pos.mpr hp1).le)
        (sq_nonneg _)).trans hg'_lower1
    have hg1 : g 1 = (‖ξ‖ ^ 2 + ε) ^ ((p - 2) / 2) * ⟪ξ, δ⟫_ℝ := by simp [g, γ, δ]
    have hg0 : g 0 = (‖η‖ ^ 2 + ε) ^ ((p - 2) / 2) * ⟪η, δ⟫_ℝ := by simp [g, γ]
    rw [sub_zero, div_one, hg1, hg0] at hslope; linarith
  let εseq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hε_lim : Tendsto εseq atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hpt_lim : ∀ v : E, Tendsto (fun n ↦ (‖v‖ ^ 2 + εseq n) ^ ((p - 2) / 2) * ⟪v, δ⟫_ℝ) atTop
      (𝓝 ⟪pLaplaceVec p v, δ⟫_ℝ) := fun v ↦ by
    rcases eq_or_ne v 0 with rfl | hv; · simp
    have hbase : Tendsto (fun n ↦ ‖v‖ ^ 2 + εseq n) atTop (𝓝 (‖v‖ ^ 2)) := by
      simpa using tendsto_const_nhds.add hε_lim
    have hval : (‖v‖ ^ 2) ^ ((p - 2) / 2) * ⟪v, δ⟫_ℝ = ⟪pLaplaceVec p v, δ⟫_ℝ := by
      rw [← Real.rpow_natCast ‖v‖ 2, ← Real.rpow_mul (norm_nonneg v),
        show (2 : ℕ) * ((p - 2) / 2) = p - 2 by push_cast; ring, pLaplaceVec, real_inner_smul_left]
    simpa [Function.comp_def, hval] using ((Real.continuousAt_rpow_const (‖v‖ ^ 2)
      ((p - 2) / 2) (Or.inl (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)))).tendsto.comp
      hbase).mul_const ⟪v, δ⟫_ℝ
  have hlhs_lim : Tendsto
      (fun n ↦ (p - 1) * ((‖ξ‖ + ‖η‖) ^ 2 + εseq n) ^ ((p - 2) / 2) * ‖δ‖ ^ 2) atTop
      (𝓝 ((p - 1) * (‖ξ‖ + ‖η‖) ^ (p - 2) * ‖δ‖ ^ 2)) := by
    have hbase : Tendsto (fun n ↦ (‖ξ‖ + ‖η‖) ^ 2 + εseq n) atTop (𝓝 ((‖ξ‖ + ‖η‖) ^ 2)) := by
      simpa using tendsto_const_nhds.add hε_lim
    have hval : ((‖ξ‖ + ‖η‖) ^ 2) ^ ((p - 2) / 2) = (‖ξ‖ + ‖η‖) ^ (p - 2) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hpos.le]; congr 1; push_cast; ring
    simpa [Function.comp_def, hval] using (((Real.continuousAt_rpow_const _ ((p - 2) / 2)
      (Or.inl (pow_ne_zero 2 hpos.ne'))).tendsto.comp hbase).const_mul (p - 1)).mul_const (‖δ‖ ^ 2)
  have hrhs_lim : Tendsto (fun n ↦ (‖ξ‖ ^ 2 + εseq n) ^ ((p - 2) / 2) * ⟪ξ, δ⟫_ℝ -
      (‖η‖ ^ 2 + εseq n) ^ ((p - 2) / 2) * ⟪η, δ⟫_ℝ) atTop
      (𝓝 ⟪pLaplaceVec p ξ - pLaplaceVec p η, δ⟫_ℝ) := by
    simpa [inner_sub_left] using (hpt_lim ξ).sub (hpt_lim η)
  exact le_of_tendsto_of_tendsto' hlhs_lim hrhs_lim fun n ↦ hreg (εseq n) (by positivity)

/-- **Unconditional subquadratic Hölder-form Tartar–Lindqvist inequality (`1 < p ≤ 2`).** For all
`ξ, η : E` (including `ξ = η = 0`),
`(p - 1) * ‖ξ - η‖ ^ p ≤ ⟪J_p(ξ) - J_p(η), ξ - η⟫ ^ (p / 2) * (‖ξ‖ + ‖η‖) ^ (p * (2 - p) / 2)`. -/
theorem subquadratic_mul_norm_sub_rpow_le_rpow_inner_pLaplaceVec_sub {p : ℝ}
    (hp1 : 1 < p) (hp2 : p ≤ 2) (ξ η : E) :
    (p - 1) * ‖ξ - η‖ ^ p ≤
      ⟪pLaplaceVec p ξ - pLaplaceVec p η, ξ - η⟫_ℝ ^ (p / 2) *
        (‖ξ‖ + ‖η‖) ^ (p * (2 - p) / 2) := by
  set S := ‖ξ‖ + ‖η‖; set D := ⟪pLaplaceVec p ξ - pLaplaceVec p η, ξ - η⟫_ℝ
  have hD_nonneg : 0 ≤ D := inner_pLaplaceVec_sub_nonneg hp1 ξ η
  rcases eq_or_lt_of_le (add_nonneg (norm_nonneg ξ) (norm_nonneg η) : 0 ≤ S) with hS0 | hS_pos
  · have hξ : ξ = 0 := norm_eq_zero.mp (by linarith [norm_nonneg ξ, norm_nonneg η])
    have hη : η = 0 := norm_eq_zero.mp (by linarith [norm_nonneg ξ, norm_nonneg η])
    subst hξ hη
    simp only [sub_self, norm_zero, Real.zero_rpow (zero_lt_one.trans hp1).ne', mul_zero]
    positivity
  · have hsing := subquadratic_mul_norm_sub_sq_le_inner_pLaplaceVec_sub hp1 hp2 hS_pos
    have hmul_S : (p - 1) * ‖ξ - η‖ ^ 2 ≤ D * S ^ (2 - p) := by
      have hcancel : S ^ (p - 2) * S ^ (2 - p) = 1 := by
        rw [← Real.rpow_add hS_pos, show (p - 2) + (2 - p) = 0 by ring, Real.rpow_zero]
      calc (p - 1) * ‖ξ - η‖ ^ 2
          = ((p - 1) * S ^ (p - 2) * ‖ξ - η‖ ^ 2) * S ^ (2 - p) := by
              linear_combination -(p - 1) * ‖ξ - η‖ ^ 2 * hcancel
        _ ≤ D * S ^ (2 - p) := mul_le_mul_of_nonneg_right hsing (by positivity)
    have hp_pos : 0 < p := zero_lt_one.trans hp1
    have hp1_pos : 0 < p - 1 := sub_pos.mpr hp1
    have hrpow_le := Real.rpow_le_rpow (by positivity) hmul_S (half_pos hp_pos).le
    have hle1 : p - 1 ≤ 1 := by linarith
    have hp2_le1 : p / 2 ≤ 1 := by linarith
    have hlhs : (p - 1) * ‖ξ - η‖ ^ p ≤ ((p - 1) * ‖ξ - η‖ ^ 2) ^ (p / 2) := by
      rw [Real.mul_rpow hp1_pos.le (sq_nonneg _), ← Real.rpow_natCast ‖ξ - η‖ 2,
        ← Real.rpow_mul (norm_nonneg _), show (2 : ℕ) * (p / 2) = p by push_cast; ring]
      exact mul_le_mul_of_nonneg_right
        (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hp1_pos hle1 hp2_le1)
        (by positivity)
    have hrhs : (D * S ^ (2 - p)) ^ (p / 2) = D ^ (p / 2) * S ^ (p * (2 - p) / 2) := by
      rw [Real.mul_rpow hD_nonneg (by positivity), ← Real.rpow_mul hS_pos.le]; congr 2; ring
    exact hlhs.trans (hrpow_le.trans_eq hrhs)

end VectorInequalities

end TauCeti.PDE

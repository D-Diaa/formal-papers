module

public import PaperLib.Analysis.ODE.OptimalDecayBarrier
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Topology.EMetricSpace.Lipschitz

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Normed.Field.Lipschitz
import TauCeti.Topology.EMetricSpace.Lipschitz

/-!
# Optimal-Decay Quadratic Programs, Nonsmooth Superlevel Comparison, and Half-Sontag Synthesis

Closed-form Hilbert-space synthesis (`ODE.odQPControl`, `ODE.odQPDecay`), global optimality,
uniqueness, and `ContinuousOn` / `LocallyLipschitzOn` regularity for affine-halfspace optimal-decay
quadratic programs; nonsmooth right-derivative superlevel and zero-level comparison principles;
smooth Half-Sontag universal feedback (`ODE.halfSontagUniversal`); and concrete planar witnesses.

## Main declarations

- Optimal-decay QP synthesis & regularity: `ODE.relu`, `ODE.odQPLambda`, `ODE.odQPPsi`,
  `ODE.odQPRawControl`, `ODE.odQPRawDecay`, `ODE.odQPControl`, `ODE.odQPDecay`,
  `ODE.odQPControl_eq_add_raw`, `ODE.odQPDecay_eq_add_raw`, `ODE.odQPDecay_ge`,
  `ODE.odQPDecay_eq_of_nonpos`, `ODE.odQPPsi_eq_cost`, `ODE.odQP_feasible`, `ODE.odQP_isLeast`,
  `ODE.odQP_eq_of_isMin`, `ODE.continuousOn_odQPRawPair`, `ODE.locallyLipschitzOn_odQPRawPair`,
  `ODE.continuousOn_odQPControl`, `ODE.locallyLipschitzOn_odQPControl`,
  `ODE.continuousOn_odQPDecay`, `ODE.locallyLipschitzOn_odQPDecay`.
- Nonsmooth right-derivative superlevel comparison:
  `ODE.isForwardInvariant_superlevel_of_sublevel_comparison`,
  `ODE.isForwardInvariant_superlevel_of_sublevel_comparison_ici`,
  `ODE.isForwardInvariant_superlevelZero_of_pos_slope`,
  `ODE.isForwardInvariant_superlevelZero_of_pos_slope_ici`.
- Half-Sontag universal synthesis & planar witnesses: `ODE.halfSontagWeight`,
  `ODE.halfSontag_margin`, `ODE.contDiffOn_halfSontagWeight`, `ODE.halfSontagUniversal`,
  `ODE.halfSontagUniversal_pos`, `ODE.contDiffOn_halfSontagUniversal`,
  `ODE.exists_planar_odQP_halfSontag_witness`,
  `ODE.exists_planar_sublevel_comparison_sharpness_witness`.
-/

@[expose] public section

open Filter Function Metric Set Topology
open scoped NNReal RealInnerProductSpace

namespace ODE

/-! ## 1. Closed-Form Hilbert-Space Optimal-Decay Quadratic Program -/

section OptimalDecayQP

/-- Positive-part (ReLU) function `max 0 r`. -/
def relu (r : ℝ) : ℝ := max 0 r

theorem relu_def (r : ℝ) : relu r = max 0 r := rfl

@[simp] theorem relu_nonneg (r : ℝ) : 0 ≤ relu r := le_max_left 0 r

@[simp, grind =] theorem relu_of_nonneg {r : ℝ} (hr : 0 ≤ r) : relu r = r := max_eq_right hr

@[simp, grind =] theorem relu_of_nonpos {r : ℝ} (hr : r ≤ 0) : relu r = 0 := max_eq_left hr

@[simp, grind =] theorem self_add_relu_neg (r : ℝ) : r + relu (-r) = relu r := by
  rcases le_total 0 r with hr | hr <;> simp [hr]

/-- Global `LocallyLipschitz` regularity of `ODE.relu`. -/
theorem locallyLipschitz_relu : LocallyLipschitz relu := LocallyLipschitz.id.const_max 0

private lemma relu_mul_self (r : ℝ) : relu r * r = relu r ^ 2 := by
  rcases le_total 0 r with hr | hr <;> simp [hr, sq]

/-- Closed-form Lagrange multiplier `λ = 2 p max(0, -υ) / (2 p ξ + max(0, ζ)^2)` for the
affine-halfspace optimal-decay quadratic program. -/
noncomputable def odQPLambda (υ ξ ζ p : ℝ) : ℝ :=
  2 * p * relu (-υ) / (2 * p * ξ + relu ζ ^ 2)

theorem odQPLambda_def (υ ξ ζ p : ℝ) :
    odQPLambda υ ξ ζ p = 2 * p * relu (-υ) / (2 * p * ξ + relu ζ ^ 2) := rfl

@[simp] theorem odQPLambda_of_nonneg {υ : ℝ} (hυ : 0 ≤ υ) (ξ ζ p : ℝ) :
    odQPLambda υ ξ ζ p = 0 := by
  rw [odQPLambda_def, relu_of_nonpos (neg_nonpos.mpr hυ)]
  ring

theorem odQPLambda_nonneg (υ : ℝ) {ξ : ℝ} (hξ : 0 ≤ ξ) (ζ : ℝ) {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ odQPLambda υ ξ ζ p := by
  rw [odQPLambda_def]
  have := relu_nonneg (-υ)
  positivity

/-- Closed-form optimal value `Ψ = p max(0, -υ)^2 / (2 p ξ + max(0, ζ)^2)` of the
affine-halfspace optimal-decay quadratic program. -/
noncomputable def odQPPsi (υ ξ ζ p : ℝ) : ℝ :=
  p * relu (-υ) ^ 2 / (2 * p * ξ + relu ζ ^ 2)

theorem odQPPsi_def (υ ξ ζ p : ℝ) :
    odQPPsi υ ξ ζ p = p * relu (-υ) ^ 2 / (2 * p * ξ + relu ζ ^ 2) := rfl

@[simp] theorem odQPPsi_of_nonneg {υ : ℝ} (hυ : 0 ≤ υ) (ξ ζ p : ℝ) :
    odQPPsi υ ξ ζ p = 0 := by
  rw [odQPPsi_def, relu_of_nonpos (neg_nonpos.mpr hυ)]
  ring

theorem odQPPsi_nonneg (υ : ℝ) {ξ : ℝ} (hξ : 0 ≤ ξ) (ζ : ℝ) {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ odQPPsi υ ξ ζ p := by
  rw [odQPPsi_def]
  positivity

/-- Raw control offset `odQPLambda υ (‖b‖ ^ 2) ζ p • b` on the feasibility locus. -/
noncomputable def odQPRawControl {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (p : ℝ) (υ : ℝ) (b : U) (ζ : ℝ) : U :=
  odQPLambda υ (‖b‖ ^ 2) ζ p • b

theorem odQPRawControl_def {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (p : ℝ) (υ : ℝ) (b : U) (ζ : ℝ) :
    odQPRawControl p υ b ζ = odQPLambda υ (‖b‖ ^ 2) ζ p • b := rfl

/-- Raw decay-rate offset `odQPLambda υ (‖b‖ ^ 2) ζ p * relu ζ / (2 * p)` on the feasibility
locus. -/
noncomputable def odQPRawDecay {U : Type*} [NormedAddCommGroup U]
    (p : ℝ) (υ : ℝ) (b : U) (ζ : ℝ) : ℝ :=
  odQPLambda υ (‖b‖ ^ 2) ζ p * relu ζ / (2 * p)

theorem odQPRawDecay_def {U : Type*} [NormedAddCommGroup U]
    (p : ℝ) (υ : ℝ) (b : U) (ζ : ℝ) :
    odQPRawDecay p υ b ζ = odQPLambda υ (‖b‖ ^ 2) ζ p * relu ζ / (2 * p) := rfl

section QPOptimality

variable {E U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- Closed-form optimal decay rate `ω*(x)` minimizing `(1 / 2) * ‖u - kd x‖ ^ 2 + p * (ω - θd) ^ 2`
subject to `θd ≤ ω` and `a x + L x u + ω * ζ x ≥ 0`. -/
noncomputable def odQPDecay (a : E → ℝ) (L : E → (U →L[ℝ] ℝ)) (ζ : E → ℝ)
    (kd : E → U) (θd p : ℝ) (x : E) : ℝ :=
  let υ := a x + L x (kd x) + θd * ζ x
  θd + odQPLambda υ (‖L x‖ ^ 2) (ζ x) p * relu (ζ x) / (2 * p)

theorem odQPDecay_def (a : E → ℝ) (L : E → (U →L[ℝ] ℝ)) (ζ : E → ℝ)
    (kd : E → U) (θd p : ℝ) (x : E) :
    odQPDecay a L ζ kd θd p x =
      let υ := a x + L x (kd x) + θd * ζ x
      θd + odQPLambda υ (‖L x‖ ^ 2) (ζ x) p * relu (ζ x) / (2 * p) := rfl

/-- The optimal decay rate `ODE.odQPDecay` satisfies `θd ≤ odQPDecay ... x` whenever `0 < p`. -/
theorem odQPDecay_ge (a : E → ℝ) (L : E → (U →L[ℝ] ℝ)) (ζ : E → ℝ)
    (kd : E → U) (θd : ℝ) {p : ℝ} (hp : 0 < p) (x : E) :
    θd ≤ odQPDecay a L ζ kd θd p x := by
  rw [odQPDecay_def]
  dsimp only
  have hlam := odQPLambda_nonneg (a x + L x (kd x) + θd * ζ x) (sq_nonneg ‖L x‖) (ζ x) hp.le
  linarith [div_nonneg (mul_nonneg hlam (relu_nonneg (ζ x))) (by positivity : (0 : ℝ) ≤ 2 * p)]

/-- Whenever `ζ x ≤ 0`, `ODE.odQPDecay` collapses to `θd`. -/
theorem odQPDecay_eq_of_nonpos (a : E → ℝ) (L : E → (U →L[ℝ] ℝ)) (ζ : E → ℝ)
    (kd : E → U) (θd p : ℝ) {x : E} (hζ : ζ x ≤ 0) :
    odQPDecay a L ζ kd θd p x = θd := by
  rw [odQPDecay_def]
  dsimp only
  rw [relu_of_nonpos hζ]
  ring

variable [CompleteSpace U]

/-- Closed-form optimal control `u*(x)` minimizing `(1 / 2) * ‖u - kd x‖ ^ 2 + p * (ω - θd) ^ 2`
subject to `θd ≤ ω` and `a x + L x u + ω * ζ x ≥ 0`. -/
noncomputable def odQPControl (a : E → ℝ) (L : E → (U →L[ℝ] ℝ)) (ζ : E → ℝ)
    (kd : E → U) (θd p : ℝ) (x : E) : U :=
  let υ := a x + L x (kd x) + θd * ζ x
  kd x + odQPLambda υ (‖L x‖ ^ 2) (ζ x) p • (InnerProductSpace.toDual ℝ U).symm (L x)

theorem odQPControl_def (a : E → ℝ) (L : E → (U →L[ℝ] ℝ)) (ζ : E → ℝ)
    (kd : E → U) (θd p : ℝ) (x : E) :
    odQPControl a L ζ kd θd p x =
      let υ := a x + L x (kd x) + θd * ζ x
      kd x + odQPLambda υ (‖L x‖ ^ 2) (ζ x) p • (InnerProductSpace.toDual ℝ U).symm (L x) := rfl

/-- Decomposition of `ODE.odQPControl` in terms of `ODE.odQPRawControl`. -/
theorem odQPControl_eq_add_raw (a : E → ℝ) (L : E → (U →L[ℝ] ℝ)) (ζ : E → ℝ)
    (kd : E → U) (θd p : ℝ) (x : E) :
    odQPControl a L ζ kd θd p x =
      kd x + odQPRawControl p (a x + L x (kd x) + θd * ζ x)
        ((InnerProductSpace.toDual ℝ U).symm (L x)) (ζ x) := by
  rw [odQPControl_def, odQPRawControl_def, LinearIsometryEquiv.norm_map]

/-- Decomposition of `ODE.odQPDecay` in terms of `ODE.odQPRawDecay`. -/
theorem odQPDecay_eq_add_raw (a : E → ℝ) (L : E → (U →L[ℝ] ℝ)) (ζ : E → ℝ)
    (kd : E → U) (θd p : ℝ) (x : E) :
    odQPDecay a L ζ kd θd p x =
      θd + odQPRawDecay p (a x + L x (kd x) + θd * ζ x)
        ((InnerProductSpace.toDual ℝ U).symm (L x)) (ζ x) := by
  rw [odQPDecay_def, odQPRawDecay_def, LinearIsometryEquiv.norm_map]

private lemma toDual_symm_inner_eq (ℓ : U →L[ℝ] ℝ) (u : U) :
    ⟪(InnerProductSpace.toDual ℝ U).symm ℓ, u⟫ = ℓ u :=
  DFunLike.congr_fun ((InnerProductSpace.toDual ℝ U).apply_symm_apply ℓ) u

/-- Exact identity equating the optimal-decay QP objective at `(odQPControl, odQPDecay)` to
`ODE.odQPPsi`. -/
theorem odQPPsi_eq_cost (a : E → ℝ) (L : E → (U →L[ℝ] ℝ)) (ζ : E → ℝ)
    (kd : E → U) (θd : ℝ) {p : ℝ} (hp : 0 < p) (x : E) :
    (1 / 2 : ℝ) * ‖odQPControl a L ζ kd θd p x - kd x‖ ^ 2 +
        p * (odQPDecay a L ζ kd θd p x - θd) ^ 2 =
      odQPPsi (a x + L x (kd x) + θd * ζ x) (‖L x‖ ^ 2) (ζ x) p := by
  set υ := a x + L x (kd x) + θd * ζ x
  set ξ := ‖L x‖ ^ 2
  set z := ζ x
  rw [show odQPControl a L ζ kd θd p x - kd x =
      odQPLambda υ ξ z p • (InnerProductSpace.toDual ℝ U).symm (L x) by
    rw [odQPControl_def]; dsimp only; exact add_sub_cancel_left _ _,
    show odQPDecay a L ζ kd θd p x - θd = odQPLambda υ ξ z p * relu z / (2 * p) by
    rw [odQPDecay_def]; dsimp only; exact add_sub_cancel_left _ _,
    norm_smul, Real.norm_of_nonneg (odQPLambda_nonneg _ (sq_nonneg _) _ hp.le),
    mul_pow, LinearIsometryEquiv.norm_map, odQPPsi_def]
  change (1 / 2 : ℝ) * (odQPLambda υ ξ z p ^ 2 * ξ) +
      p * (odQPLambda υ ξ z p * relu z / (2 * p)) ^ 2 =
    p * relu (-υ) ^ 2 / (2 * p * ξ + relu z ^ 2)
  rcases (by positivity : 0 ≤ 2 * p * ξ + relu z ^ 2).eq_or_lt with hden0 | hden_pos
  · rw [show odQPLambda υ ξ z p = 0 by rw [odQPLambda_def, ← hden0, div_zero], ← hden0, div_zero]
    ring
  · rw [odQPLambda_def]
    field_simp [hp.ne', hden_pos.ne']

private lemma odQP_cost_bound {a : E → ℝ} {L : E → (U →L[ℝ] ℝ)} {ζ : E → ℝ}
    {θd p : ℝ} (hp : 0 < p) (kd : E → U) (x : E) {u : U} {ω : ℝ} (hω : θd ≤ ω)
    (hfeas : 0 ≤ a x + L x u + ω * ζ x) :
    (1 / 2 : ℝ) * ‖odQPControl a L ζ kd θd p x - kd x‖ ^ 2 +
        p * (odQPDecay a L ζ kd θd p x - θd) ^ 2 +
        ((1 / 2 : ℝ) * ‖u - odQPControl a L ζ kd θd p x‖ ^ 2 +
          p * (ω - odQPDecay a L ζ kd θd p x) ^ 2) ≤
      (1 / 2 : ℝ) * ‖u - kd x‖ ^ 2 + p * (ω - θd) ^ 2 := by
  set ustar := odQPControl a L ζ kd θd p x
  set ωstar := odQPDecay a L ζ kd θd p x
  set υ := a x + L x (kd x) + θd * ζ x
  set ξ := ‖L x‖ ^ 2
  set z := ζ x
  set lam := odQPLambda υ ξ z p
  set b : U := (InnerProductSpace.toDual ℝ U).symm (L x)
  have hlam_nn : 0 ≤ lam := odQPLambda_nonneg _ (sq_nonneg _) _ hp.le
  have hustar_sub : ustar - kd x = lam • b := by
    dsimp only [ustar]
    rw [odQPControl_def]
    dsimp only
    exact add_sub_cancel_left _ _
  have hωstar_sub : ωstar - θd = lam * relu z / (2 * p) := by
    dsimp only [ωstar]
    rw [odQPDecay_def]
    dsimp only
    exact add_sub_cancel_left _ _
  have hnorm_id : ‖u - kd x‖ ^ 2 =
      ‖ustar - kd x‖ ^ 2 + 2 * ⟪ustar - kd x, u - ustar⟫ + ‖u - ustar‖ ^ 2 := by
    rw [show u - kd x = (ustar - kd x) + (u - ustar) by abel, norm_add_sq_real]
  have hsq_id : (ω - θd) ^ 2 =
      (ωstar - θd) ^ 2 + 2 * (ωstar - θd) * (ω - ωstar) + (ω - ωstar) ^ 2 := by ring
  have hinner : ⟪ustar - kd x, u - ustar⟫ = lam * L x (u - ustar) := by
    rw [hustar_sub, real_inner_smul_left, toDual_symm_inner_eq]
  have hb_apply : L x b = ξ := by
    rw [← toDual_symm_inner_eq, real_inner_self_eq_norm_sq, LinearIsometryEquiv.norm_map]
  have hcompl : lam * (υ + L x (ustar - kd x) + (ωstar - θd) * z) = 0 := by
    rw [hustar_sub, map_smul, smul_eq_mul, hb_apply, hωstar_sub, div_mul_eq_mul_div,
      mul_assoc, relu_mul_self]
    rcases (by positivity : 0 ≤ 2 * p * ξ + relu z ^ 2).eq_or_lt with hden0 | hden_pos
    · rw [show lam = 0 by dsimp only [lam]; rw [odQPLambda_def, ← hden0, div_zero], zero_mul]
    · rcases le_or_gt υ 0 with hυ | hυ
      · have hlam_eq : lam = 2 * p * (-υ) / (2 * p * ξ + relu z ^ 2) := by
          dsimp only [lam]
          rw [odQPLambda_def, relu_of_nonneg (neg_nonneg.mpr hυ)]
        rw [show υ + lam * ξ + lam * relu z ^ 2 / (2 * p) = 0 by
          rw [hlam_eq]; field_simp [hp.ne', hden_pos.ne']; ring, mul_zero]
      · rw [show lam = 0 by
          dsimp only [lam]; rw [odQPLambda_def, relu_of_nonpos (neg_nonpos.mpr hυ.le)]; ring,
          zero_mul]
  have hcross : 0 ≤ lam * L x (u - ustar) + 2 * p * (ωstar - θd) * (ω - ωstar) := by
    have hmap_sub : L x (u - ustar) = L x (u - kd x) - L x (ustar - kd x) := by
      rw [← map_sub]
      congr 1
      abel
    have h1 : 2 * p * (ωstar - θd) = lam * relu z := by rw [hωstar_sub]; field_simp [hp.ne']
    have h2 : lam * ((ωstar - θd) * z) = (lam * relu z) * (ωstar - θd) := by
      rw [hωstar_sub, div_mul_eq_mul_div, mul_assoc, relu_mul_self]
      field_simp [hp.ne']
    have h1_nonneg : 0 ≤ lam * (υ + L x (u - kd x) + (ω - θd) * z) :=
      mul_nonneg hlam_nn (by rw [map_sub]; dsimp only [υ, z]; linarith)
    have h1_eq : lam * (υ + L x (u - kd x) + (ω - θd) * z) =
        lam * L x (u - ustar) + lam * ((ω - θd) * z - (ωstar - θd) * z) := by
      linear_combination hcompl - lam * hmap_sub
    have hω_alg : 2 * p * (ωstar - θd) * (ω - ωstar) =
        lam * ((ω - θd) * z - (ωstar - θd) * z) + lam * (relu z - z) * (ω - θd) := by
      linear_combination (ω - ωstar) * h1 + h2
    linarith [h1_nonneg, h1_eq, hω_alg, show 0 ≤ lam * (relu z - z) * (ω - θd) from
      mul_nonneg (mul_nonneg hlam_nn (sub_nonneg.mpr (le_max_right 0 z))) (sub_nonneg.mpr hω)]
  nlinarith [hnorm_id, hsq_id, hinner, hcross]

/-- Pointwise feasibility of `(odQPControl, odQPDecay)` under strict feasibility on the
unactuated nonpositive-decay kernel `L x = 0 ∧ ζ x ≤ 0 → 0 ≤ a x + θd * ζ x`. -/
theorem odQP_feasible {a : E → ℝ} {L : E → (U →L[ℝ] ℝ)} {ζ : E → ℝ}
    {kd : E → U} {θd p : ℝ} (hp : 0 < p) {x : E}
    (hfeas0 : L x = 0 → ζ x ≤ 0 → 0 ≤ a x + θd * ζ x) :
    θd ≤ odQPDecay a L ζ kd θd p x ∧
      0 ≤ a x + L x (odQPControl a L ζ kd θd p x) + odQPDecay a L ζ kd θd p x * ζ x := by
  refine ⟨odQPDecay_ge a L ζ kd θd hp x, ?_⟩
  rw [odQPControl_def, odQPDecay_def]
  dsimp only
  set υ := a x + L x (kd x) + θd * ζ x
  set ξ := ‖L x‖ ^ 2
  set z := ζ x
  set lam := odQPLambda υ ξ z p
  have hb_apply : L x ((InnerProductSpace.toDual ℝ U).symm (L x)) = ξ := by
    rw [← toDual_symm_inner_eq, real_inner_self_eq_norm_sq, LinearIsometryEquiv.norm_map]
  have hexp : a x + L x (kd x + lam • (InnerProductSpace.toDual ℝ U).symm (L x)) +
      (θd + lam * relu z / (2 * p)) * z =
      υ + lam * ξ + lam * relu z ^ 2 / (2 * p) := by
    rw [map_add, map_smul, smul_eq_mul, hb_apply, add_mul,
      show lam * relu z / (2 * p) * z = lam * relu z ^ 2 / (2 * p) by
        rw [div_mul_eq_mul_div, mul_assoc, relu_mul_self]]
    linarith
  rcases (by positivity : 0 ≤ 2 * p * ξ + relu z ^ 2).eq_or_lt with hden0 | hden_pos
  · have hpair0 := (add_eq_zero_iff_of_nonneg (by positivity) (sq_nonneg _)).mp hden0.symm
    have hL0 : L x = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp hpair0.1).resolve_left (by positivity)))
    have hz0 : relu z = 0 := sq_eq_zero_iff.mp hpair0.2
    have hz_le : z ≤ 0 := by
      by_contra hpos
      rw [relu_of_nonneg (not_le.mp hpos).le] at hz0
      linarith [not_le.mp hpos]
    have hkd0 : L x (kd x) = 0 := by rw [hL0]; simp
    have hυ_nn : 0 ≤ υ := by dsimp only [υ, z]; linarith [hfeas0 hL0 hz_le]
    have hlam0 : lam = 0 := by
      dsimp only [lam]
      rw [odQPLambda_def, relu_of_nonpos (neg_nonpos.mpr hυ_nn)]
      ring
    rw [hexp, hlam0, zero_mul, zero_mul, zero_div, add_zero, add_zero]
    exact hυ_nn
  · have hadd : lam * ξ + lam * relu z ^ 2 / (2 * p) = relu (-υ) := by
      rw [show lam = 2 * p * relu (-υ) / (2 * p * ξ + relu z ^ 2) from rfl]
      field_simp [hp.ne', hden_pos.ne']
    rw [hexp, add_assoc υ, hadd, self_add_relu_neg]
    exact relu_nonneg υ

/-- Global optimality (`IsLeast`) of `(odQPControl, odQPDecay)` for the affine-halfspace
optimal-decay quadratic program. -/
theorem odQP_isLeast {a : E → ℝ} {L : E → (U →L[ℝ] ℝ)} {ζ : E → ℝ}
    {kd : E → U} {θd p : ℝ} (hp : 0 < p) {x : E}
    (hfeas0 : L x = 0 → ζ x ≤ 0 → 0 ≤ a x + θd * ζ x) :
    IsLeast ((fun q : U × ℝ ↦ (1 / 2 : ℝ) * ‖q.1 - kd x‖ ^ 2 + p * (q.2 - θd) ^ 2) ''
        {q : U × ℝ | θd ≤ q.2 ∧ 0 ≤ a x + L x q.1 + q.2 * ζ x})
      ((1 / 2 : ℝ) * ‖odQPControl a L ζ kd θd p x - kd x‖ ^ 2 +
        p * (odQPDecay a L ζ kd θd p x - θd) ^ 2) := by
  refine ⟨⟨(odQPControl a L ζ kd θd p x, odQPDecay a L ζ kd θd p x),
    odQP_feasible hp hfeas0, rfl⟩, ?_⟩
  rintro _ ⟨⟨u, ω⟩, ⟨hω, hfeas⟩, rfl⟩
  linarith [odQP_cost_bound hp kd x hω hfeas,
    show 0 ≤ (1 / 2 : ℝ) * ‖u - odQPControl a L ζ kd θd p x‖ ^ 2 +
      p * (ω - odQPDecay a L ζ kd θd p x) ^ 2 by positivity]

/-- Strict uniqueness (`IsMinOn`) of the optimal-decay QP minimizer `(odQPControl, odQPDecay)`. -/
theorem odQP_eq_of_isMin {a : E → ℝ} {L : E → (U →L[ℝ] ℝ)} {ζ : E → ℝ}
    {kd : E → U} {θd p : ℝ} (hp : 0 < p) {x : E}
    (hfeas0 : L x = 0 → ζ x ≤ 0 → 0 ≤ a x + θd * ζ x)
    {q : U × ℝ}
    (hq_feas : θd ≤ q.2 ∧ 0 ≤ a x + L x q.1 + q.2 * ζ x)
    (hq_min : IsMinOn (fun r : U × ℝ ↦ (1 / 2 : ℝ) * ‖r.1 - kd x‖ ^ 2 + p * (r.2 - θd) ^ 2)
      {r : U × ℝ | θd ≤ r.2 ∧ 0 ≤ a x + L x r.1 + r.2 * ζ x} q) :
    q = (odQPControl a L ζ kd θd p x, odQPDecay a L ζ kd θd p x) := by
  have hmem_opt : (odQPControl a L ζ kd θd p x, odQPDecay a L ζ kd θd p x) ∈
      {r : U × ℝ | θd ≤ r.2 ∧ 0 ≤ a x + L x r.1 + r.2 * ζ x} :=
    odQP_feasible hp hfeas0
  have hle_opt : (1 / 2 : ℝ) * ‖q.1 - kd x‖ ^ 2 + p * (q.2 - θd) ^ 2 ≤
      (1 / 2 : ℝ) * ‖odQPControl a L ζ kd θd p x - kd x‖ ^ 2 +
        p * (odQPDecay a L ζ kd θd p x - θd) ^ 2 := hq_min hmem_opt
  have hb := odQP_cost_bound hp kd x hq_feas.1 hq_feas.2
  have hu_nn : 0 ≤ (1 / 2 : ℝ) * ‖q.1 - odQPControl a L ζ kd θd p x‖ ^ 2 := by positivity
  have hω_nn : 0 ≤ p * (q.2 - odQPDecay a L ζ kd θd p x) ^ 2 := by positivity
  ext
  · exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)))
  · exact sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp (by linarith : p * _ = 0)).resolve_left hp.ne'))

end QPOptimality

section QPRegularity

private lemma locallyLipschitzOn_congr {α β : Type*} [PseudoEMetricSpace α]
    [PseudoEMetricSpace β] {s : Set α} {f g : α → β} (hf : LocallyLipschitzOn s f)
    (hfg : EqOn f g s) : LocallyLipschitzOn s g := fun x hx ↦ by
  obtain ⟨K, t, ht, hK⟩ := hf hx
  refine ⟨K, t ∩ s, inter_mem ht self_mem_nhdsWithin, fun u hu v hv ↦ ?_⟩
  rw [← hfg hu.2, ← hfg hv.2]
  exact hK hu.1 hv.1

private lemma locallyLipschitzOn_union_of_isOpen {α β : Type*} [PseudoEMetricSpace α]
    [PseudoEMetricSpace β] {s t : Set α} {f : α → β} (hs : IsOpen s) (ht : IsOpen t)
    (hfs : LocallyLipschitzOn s f) (hft : LocallyLipschitzOn t f) :
    LocallyLipschitzOn (s ∪ t) f := by
  rintro x (hx | hx)
  · obtain ⟨K, u, hu, hlip⟩ := hfs hx
    exact ⟨K, u, nhdsWithin_le_nhds (nhdsWithin_eq_nhds.mpr (hs.mem_nhds hx) ▸ hu), hlip⟩
  · obtain ⟨K, u, hu, hlip⟩ := hft hx
    exact ⟨K, u, nhdsWithin_le_nhds (nhdsWithin_eq_nhds.mpr (ht.mem_nhds hx) ▸ hu), hlip⟩

private lemma locallyLipschitzOn_prodMk {α β γ : Type*} [PseudoEMetricSpace α]
    [PseudoEMetricSpace β] [PseudoEMetricSpace γ] {s : Set α} {f : α → β} {g : α → γ}
    (hf : LocallyLipschitzOn s f) (hg : LocallyLipschitzOn s g) :
    LocallyLipschitzOn s (fun x ↦ (f x, g x)) := fun x hx ↦ by
  obtain ⟨Kf, t₁, ht₁, hKf⟩ := hf hx
  obtain ⟨Kg, t₂, ht₂, hKg⟩ := hg hx
  exact ⟨max Kf Kg, t₁ ∩ t₂, inter_mem ht₁ ht₂,
    (hKf.mono inter_subset_left).prodMk (hKg.mono inter_subset_right)⟩

private lemma locallyLipschitzOn_comp {α β γ : Type*} [PseudoEMetricSpace α]
    [PseudoEMetricSpace β] [PseudoEMetricSpace γ] {S : Set α} {T : Set β}
    {g : β → γ} {f : α → β} (hg : LocallyLipschitzOn T g) (hf : LocallyLipschitzOn S f)
    (hmaps : MapsTo f S T) : LocallyLipschitzOn S (g ∘ f) := fun x₀ hx₀ ↦ by
  obtain ⟨Kf, t, ht, hKf⟩ := hf hx₀
  obtain ⟨Kg, u, hu, hKg⟩ := hg (hmaps hx₀)
  obtain ⟨V, hV_open, hx₀V, hVu⟩ := mem_nhdsWithin.mp hu
  exact ⟨Kg * Kf, t ∩ S ∩ f ⁻¹' V,
    inter_mem (inter_mem ht self_mem_nhdsWithin)
      (hf.continuousOn x₀ hx₀ (hV_open.mem_nhds hx₀V)),
    hKg.comp ((hKf.mono inter_subset_left).mono inter_subset_left)
      fun _ hx ↦ hVu ⟨hx.2, hmaps hx.1.2⟩⟩

private lemma locallyLipschitz_bilinear {V₁ V₂ V₃ : Type*} [NormedAddCommGroup V₁]
    [NormedAddCommGroup V₂] [NormedAddCommGroup V₃] (op : V₁ → V₂ → V₃)
    (hop : ∀ x₁ x₂ y₁ y₂, ‖op x₁ y₁ - op x₂ y₂‖ ≤ ‖x₁ - x₂‖ * ‖y₁‖ + ‖x₂‖ * ‖y₁ - y₂‖) :
    LocallyLipschitz (fun p : V₁ × V₂ ↦ op p.1 p.2) := fun p₀ ↦ by
  let M : ℝ≥0 := ‖p₀.2‖₊ + 1 + (‖p₀.1‖₊ + 1)
  refine ⟨M, Metric.ball p₀ 1, Metric.ball_mem_nhds p₀ zero_lt_one,
    LipschitzOnWith.of_dist_le_mul fun p hp q hq ↦ ?_⟩
  have hbnd : ∀ {a b : ℝ}, |a - b| < 1 → a ≤ b + 1 := fun h ↦ by linarith [(abs_le.mp h.le).2]
  have hp2 : ‖p.2‖ ≤ ‖p₀.2‖ + 1 := hbnd ((abs_norm_sub_norm_le p.2 p₀.2).trans_lt
    (by simpa [dist_eq_norm] using (le_max_right (dist p.1 p₀.1) (dist p.2 p₀.2)).trans_lt hp))
  have hq1 : ‖q.1‖ ≤ ‖p₀.1‖ + 1 := hbnd ((abs_norm_sub_norm_le q.1 p₀.1).trans_lt
    (by simpa [dist_eq_norm] using (le_max_left (dist q.1 p₀.1) (dist q.2 p₀.2)).trans_lt hq))
  have hd1 : ‖p.1 - q.1‖ ≤ dist p q :=
    (le_of_eq (dist_eq_norm _ _).symm).trans (le_max_left (dist p.1 q.1) (dist p.2 q.2))
  have hd2 : ‖p.2 - q.2‖ ≤ dist p q :=
    (le_of_eq (dist_eq_norm _ _).symm).trans (le_max_right (dist p.1 q.1) (dist p.2 q.2))
  rw [dist_eq_norm]
  exact (hop p.1 q.1 p.2 q.2).trans ((add_le_add (mul_le_mul hd1 hp2 (norm_nonneg _) dist_nonneg)
    (mul_le_mul hq1 hd2 (norm_nonneg _) (by positivity))).trans_eq
    (by dsimp only [M]; push_cast; ring))

private lemma locallyLipschitzOn_smul {X V : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {s : Set X} {f : X → ℝ} {g : X → V}
    (hf : LocallyLipschitzOn s f) (hg : LocallyLipschitzOn s g) :
    LocallyLipschitzOn s (fun x ↦ f x • g x) :=
  (locallyLipschitz_bilinear (· • ·) fun r₁ r₂ v₁ v₂ ↦ by
    rw [show r₁ • v₁ - r₂ • v₂ = (r₁ - r₂) • v₁ + r₂ • (v₁ - v₂) by rw [sub_smul, smul_sub]; abel,
      ← norm_smul, ← norm_smul]
    exact norm_add_le _ _).comp_locallyLipschitzOn (locallyLipschitzOn_prodMk hf hg)

private lemma locallyLipschitzOn_mul_real {X : Type*} [PseudoMetricSpace X]
    {s : Set X} {f g : X → ℝ} (hf : LocallyLipschitzOn s f) (hg : LocallyLipschitzOn s g) :
    LocallyLipschitzOn s (fun x ↦ f x * g x) :=
  locallyLipschitzOn_smul hf hg

private lemma locallyLipschitzOn_inv_of_ne_zero {X : Type*} [PseudoMetricSpace X]
    {s : Set X} {f : X → ℝ} (hf : LocallyLipschitzOn s f) (hf0 : ∀ x ∈ s, f x ≠ 0) :
    LocallyLipschitzOn s (fun x ↦ (f x)⁻¹) := fun x₀ hx₀ ↦ by
  obtain ⟨Kf, t, ht, hKf⟩ := hf hx₀
  have hx₀_pos : 0 < ‖f x₀‖₊ := nnNorm_pos.mpr (hf0 x₀ hx₀)
  let m : ℝ≥0 := ‖f x₀‖₊ / 2
  exact ⟨Kf / m ^ 2, t ∩ {x : X | (m : ℝ) < ‖f x‖}, inter_mem ht
    ((hf.continuousOn x₀ hx₀).norm (Ioi_mem_nhds (NNReal.coe_lt_coe.mpr (half_lt_self hx₀_pos)))),
    (hKf.mono inter_subset_left).inv_of_le_norm (half_pos hx₀_pos) fun _ hx ↦ hx.2.le⟩

private lemma locallyLipschitzOn_div_of_ne_zero {X : Type*} [PseudoMetricSpace X]
    {s : Set X} {f g : X → ℝ} (hf : LocallyLipschitzOn s f) (hg : LocallyLipschitzOn s g)
    (hg0 : ∀ x ∈ s, g x ≠ 0) : LocallyLipschitzOn s (fun x ↦ f x / g x) := by
  simpa only [div_eq_mul_inv] using
    locallyLipschitzOn_mul_real hf (locallyLipschitzOn_inv_of_ne_zero hg hg0)

private lemma locallyLipschitzOn_clm_apply {X V W : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {s : Set X} {A : X → (V →L[ℝ] W)} {u : X → V}
    (hA : LocallyLipschitzOn s A) (hu : LocallyLipschitzOn s u) :
    LocallyLipschitzOn s (fun x ↦ A x (u x)) :=
  (locallyLipschitz_bilinear (fun (ℓ : V →L[ℝ] W) (v : V) ↦ ℓ v) fun A₁ A₂ v₁ v₂ ↦ by
    rw [show A₁ v₁ - A₂ v₂ = (A₁ - A₂) v₁ + A₂ (v₁ - v₂) by rw [sub_apply, map_sub]; abel]
    exact (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.le_opNorm _ _)
      (ContinuousLinearMap.le_opNorm _ _))).comp_locallyLipschitzOn
    (locallyLipschitzOn_prodMk hA hu)

private lemma locallyLipschitz_norm_real {V : Type*} [SeminormedAddCommGroup V] :
    LocallyLipschitz (norm : V → ℝ) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ by
    simpa only [Real.dist_eq, Real.norm_eq_abs, dist_eq_norm, NNReal.coe_one, one_mul] using
      abs_norm_sub_norm_le x y).locallyLipschitz

private lemma raw_locus_eq_union {U : Type*} [NormedAddCommGroup U] {p : ℝ} (hp : 0 < p) :
    {q : ℝ × U × ℝ | q.2.1 ≠ 0 ∨ 0 < q.2.2 ∨ 0 < q.1} =
      {q : ℝ × U × ℝ | 0 < q.1} ∪
        {q : ℝ × U × ℝ | 0 < 2 * p * ‖q.2.1‖ ^ 2 + relu q.2.2 ^ 2} := by
  ext q
  simp only [mem_ofPred_eq, mem_union]
  refine ⟨?_, ?_⟩
  · rintro (hb | hζ | hυ)
    · right
      have : 0 < 2 * p * ‖q.2.1‖ ^ 2 := by positivity [norm_pos_iff.mpr hb]
      linarith [sq_nonneg (relu q.2.2)]
    · right
      have : 0 < relu q.2.2 ^ 2 := by rw [relu_of_nonneg hζ.le]; positivity
      linarith [show 0 ≤ 2 * p * ‖q.2.1‖ ^ 2 by positivity]
    · exact Or.inl hυ
  · rintro (hυ | hden)
    · exact Or.inr (Or.inr hυ)
    · by_cases hb : q.2.1 = 0
      · by_cases hζ : 0 < q.2.2
        · exact Or.inr (Or.inl hζ)
        · exfalso
          rw [hb, norm_zero, relu_of_nonpos (not_lt.mp hζ)] at hden
          norm_num at hden
      · exact Or.inl hb

private lemma isOpen_raw_pos_υ {U : Type*} [TopologicalSpace U] :
    IsOpen {q : ℝ × U × ℝ | 0 < q.1} :=
  isOpen_Ioi.preimage continuous_fst

private lemma isOpen_raw_pos_den {U : Type*} [NormedAddCommGroup U] (p : ℝ) :
    IsOpen {q : ℝ × U × ℝ | 0 < 2 * p * ‖q.2.1‖ ^ 2 + relu q.2.2 ^ 2} :=
  isOpen_Ioi.preimage ((continuous_const.mul
    ((continuous_norm.comp (continuous_fst.comp continuous_snd)).pow 2)).add
    ((continuous_const.max (continuous_snd.comp continuous_snd)).pow 2))

/-- Continuity of the raw optimal-decay QP offset pair `(odQPRawControl, odQPRawDecay)` on the
open strict-feasibility locus `{q | q.2.1 ≠ 0 ∨ 0 < q.2.2 ∨ 0 < q.1}`. -/
theorem continuousOn_odQPRawPair {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {p : ℝ} (hp : 0 < p) : ContinuousOn
      (fun q : ℝ × U × ℝ ↦ (odQPRawControl p q.1 q.2.1 q.2.2, odQPRawDecay p q.1 q.2.1 q.2.2))
      {q : ℝ × U × ℝ | q.2.1 ≠ 0 ∨ 0 < q.2.2 ∨ 0 < q.1} := by
  rw [raw_locus_eq_union hp]
  refine ContinuousOn.union_of_isOpen ?_ ?_ isOpen_raw_pos_υ (isOpen_raw_pos_den p)
  · refine (continuousOn_const (c := ((0 : U), (0 : ℝ)))).congr fun q hq ↦ ?_
    simp [odQPRawControl_def, odQPRawDecay_def,
      odQPLambda_of_nonneg (le_of_lt hq) (‖q.2.1‖ ^ 2) q.2.2 p]
  · set O₂ := {q : ℝ × U × ℝ | 0 < 2 * p * ‖q.2.1‖ ^ 2 + relu q.2.2 ^ 2}
    have hqb : ContinuousOn (fun q : ℝ × U × ℝ ↦ q.2.1) O₂ :=
      (continuous_fst.comp continuous_snd).continuousOn
    have hrelu_ζ : ContinuousOn (fun q : ℝ × U × ℝ ↦ relu q.2.2) O₂ :=
      (continuous_const.max continuous_id).comp_continuousOn
        (continuous_snd.comp continuous_snd).continuousOn
    have hlam : ContinuousOn (fun q : ℝ × U × ℝ ↦ odQPLambda q.1 (‖q.2.1‖ ^ 2) q.2.2 p) O₂ :=
      (ContinuousOn.mul continuousOn_const ((continuous_const.max continuous_id).comp_continuousOn
        continuous_fst.continuousOn.neg)).div ((ContinuousOn.mul continuousOn_const
        (hqb.norm.pow 2)).add (hrelu_ζ.pow 2)) fun _ (hq : 0 < _ + _) ↦ hq.ne'
    exact (hlam.smul hqb).prodMk ((hlam.mul hrelu_ζ).div_const (2 * p))

/-- Local Lipschitz regularity of the raw optimal-decay QP offset pair
`(odQPRawControl, odQPRawDecay)` on `{q | q.2.1 ≠ 0 ∨ 0 < q.2.2 ∨ 0 < q.1}`. -/
theorem locallyLipschitzOn_odQPRawPair {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {p : ℝ} (hp : 0 < p) : LocallyLipschitzOn {q : ℝ × U × ℝ | q.2.1 ≠ 0 ∨ 0 < q.2.2 ∨ 0 < q.1}
      (fun q : ℝ × U × ℝ ↦
        (odQPRawControl p q.1 q.2.1 q.2.2, odQPRawDecay p q.1 q.2.1 q.2.2)) := by
  rw [raw_locus_eq_union hp]
  refine locallyLipschitzOn_union_of_isOpen isOpen_raw_pos_υ (isOpen_raw_pos_den p) ?_ ?_
  · refine locallyLipschitzOn_congr (LocallyLipschitz.const ((0 : U), (0 : ℝ))).locallyLipschitzOn
      fun q hq ↦ ?_
    simp [odQPRawControl_def, odQPRawDecay_def,
      odQPLambda_of_nonneg (le_of_lt hq) (‖q.2.1‖ ^ 2) q.2.2 p]
  · set O₂ := {q : ℝ × U × ℝ | 0 < 2 * p * ‖q.2.1‖ ^ 2 + relu q.2.2 ^ 2}
    have hqb : LocallyLipschitzOn O₂ (fun q : ℝ × U × ℝ ↦ q.2.1) :=
      (LipschitzWith.prod_fst.comp LipschitzWith.prod_snd).locallyLipschitz.locallyLipschitzOn
    have hrelu_ζ : LocallyLipschitzOn O₂ (fun q : ℝ × U × ℝ ↦ relu q.2.2) :=
      locallyLipschitz_relu.comp_locallyLipschitzOn
        (LipschitzWith.prod_snd.comp LipschitzWith.prod_snd).locallyLipschitz.locallyLipschitzOn
    have hnorm_b : LocallyLipschitzOn O₂ (fun q : ℝ × U × ℝ ↦ ‖q.2.1‖) :=
      locallyLipschitz_norm_real.comp_locallyLipschitzOn hqb
    have hlam : LocallyLipschitzOn O₂
        (fun q : ℝ × U × ℝ ↦ odQPLambda q.1 (‖q.2.1‖ ^ 2) q.2.2 p) :=
      locallyLipschitzOn_div_of_ne_zero (locallyLipschitzOn_mul_real
        (LocallyLipschitz.const (2 * p)).locallyLipschitzOn
        (locallyLipschitz_relu.comp_locallyLipschitzOn
          LipschitzWith.prod_fst.locallyLipschitz.locallyLipschitzOn.neg))
        ((locallyLipschitzOn_mul_real (LocallyLipschitz.const (2 * p)).locallyLipschitzOn
          (by simpa only [sq] using locallyLipschitzOn_mul_real hnorm_b hnorm_b)).add
          (by simpa only [sq] using locallyLipschitzOn_mul_real hrelu_ζ hrelu_ζ))
        fun _ (hq : 0 < _ + _) ↦ hq.ne'
    exact locallyLipschitzOn_prodMk (locallyLipschitzOn_smul hlam hqb) (by
      simpa only [odQPRawDecay_def, div_eq_mul_inv] using
        locallyLipschitzOn_mul_real (locallyLipschitzOn_mul_real hlam hrelu_ζ)
          (LocallyLipschitz.const ((2 * p)⁻¹ : ℝ)).locallyLipschitzOn)

section StateRegularity

variable {E U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

private noncomputable def odQPArg (a : E → ℝ) (L : E → (U →L[ℝ] ℝ)) (ζ : E → ℝ)
    (kd : E → U) (θd : ℝ) (x : E) : ℝ × U × ℝ :=
  (a x + L x (kd x) + θd * ζ x, (InnerProductSpace.toDual ℝ U).symm (L x), ζ x)

private lemma mapsTo_odQPArg {D : Set E} {a : E → ℝ} {L : E → (U →L[ℝ] ℝ)} {ζ : E → ℝ}
    (kd : E → U) (θd : ℝ)
    (hstrict : ∀ x ∈ D, L x = 0 → ζ x ≤ 0 → 0 < a x + θd * ζ x) :
    MapsTo (odQPArg a L ζ kd θd) D {q : ℝ × U × ℝ | q.2.1 ≠ 0 ∨ 0 < q.2.2 ∨ 0 < q.1} := by
  intro x hx
  by_cases hL0 : L x = 0
  · rcases le_or_gt (ζ x) 0 with hζ_le | hζ_pos
    · right
      right
      have hkd0 : L x (kd x) = 0 := by rw [hL0]; simp
      dsimp only [odQPArg]
      linarith [hstrict x hx hL0 hζ_le]
    · exact Or.inr (Or.inl hζ_pos)
  · left
    intro hsymm
    apply hL0
    simpa [odQPArg] using congrArg (InnerProductSpace.toDual ℝ U) hsymm

private lemma continuousOn_odQPArg [TopologicalSpace E] {D : Set E}
    {a : E → ℝ} {L : E → (U →L[ℝ] ℝ)} {ζ : E → ℝ} {kd : E → U} {θd : ℝ}
    (ha : ContinuousOn a D) (hL : ContinuousOn L D) (hζ : ContinuousOn ζ D)
    (hkd : ContinuousOn kd D) :
    ContinuousOn (odQPArg a L ζ kd θd) D :=
  ((ha.add (hL.clm_apply hkd)).add (continuousOn_const.mul hζ)).prodMk
    (((InnerProductSpace.toDual ℝ U).symm.continuous.comp_continuousOn hL).prodMk hζ)

private lemma locallyLipschitzOn_odQPArg [PseudoMetricSpace E] {D : Set E}
    {a : E → ℝ} {L : E → (U →L[ℝ] ℝ)} {ζ : E → ℝ} {kd : E → U} {θd : ℝ}
    (ha : LocallyLipschitzOn D a) (hL : LocallyLipschitzOn D L)
    (hζ : LocallyLipschitzOn D ζ) (hkd : LocallyLipschitzOn D kd) :
    LocallyLipschitzOn D (odQPArg a L ζ kd θd) :=
  locallyLipschitzOn_prodMk
    (((ha.add (locallyLipschitzOn_clm_apply hL hkd)).add
      (locallyLipschitzOn_mul_real (LocallyLipschitz.const θd).locallyLipschitzOn hζ)))
    (locallyLipschitzOn_prodMk
      ((InnerProductSpace.toDual ℝ U).symm.lipschitzWith.locallyLipschitz.comp_locallyLipschitzOn
        hL) hζ)

/-- Continuity of `ODE.odQPControl` on `D` under continuous data and strict kernel feasibility
`L x = 0 → ζ x ≤ 0 → 0 < a x + θd * ζ x`. -/
theorem continuousOn_odQPControl [TopologicalSpace E] {D : Set E}
    {a : E → ℝ} {L : E → (U →L[ℝ] ℝ)} {ζ : E → ℝ} {kd : E → U} {θd p : ℝ}
    (hp : 0 < p) (ha : ContinuousOn a D) (hL : ContinuousOn L D) (hζ : ContinuousOn ζ D)
    (hkd : ContinuousOn kd D)
    (hstrict : ∀ x ∈ D, L x = 0 → ζ x ≤ 0 → 0 < a x + θd * ζ x) :
    ContinuousOn (odQPControl a L ζ kd θd p) D :=
  (hkd.add (continuous_fst.comp_continuousOn ((continuousOn_odQPRawPair (U := U) hp).comp
    (continuousOn_odQPArg ha hL hζ hkd) (mapsTo_odQPArg kd θd hstrict)))).congr
    fun x _ ↦ odQPControl_eq_add_raw a L ζ kd θd p x

/-- Continuity of `ODE.odQPDecay` on `D` under continuous data and strict kernel feasibility
`L x = 0 → ζ x ≤ 0 → 0 < a x + θd * ζ x`. -/
theorem continuousOn_odQPDecay [TopologicalSpace E] {D : Set E}
    {a : E → ℝ} {L : E → (U →L[ℝ] ℝ)} {ζ : E → ℝ} {kd : E → U} {θd p : ℝ}
    (hp : 0 < p) (ha : ContinuousOn a D) (hL : ContinuousOn L D) (hζ : ContinuousOn ζ D)
    (hkd : ContinuousOn kd D)
    (hstrict : ∀ x ∈ D, L x = 0 → ζ x ≤ 0 → 0 < a x + θd * ζ x) :
    ContinuousOn (odQPDecay a L ζ kd θd p) D :=
  ((continuousOn_const (c := θd)).add (continuous_snd.comp_continuousOn
    ((continuousOn_odQPRawPair (U := U) hp).comp
      (continuousOn_odQPArg ha hL hζ hkd) (mapsTo_odQPArg kd θd hstrict)))).congr
    fun x _ ↦ odQPDecay_eq_add_raw a L ζ kd θd p x

/-- Local Lipschitz regularity of `ODE.odQPControl` on `D` under locally Lipschitz data and strict
kernel feasibility `L x = 0 → ζ x ≤ 0 → 0 < a x + θd * ζ x`. -/
theorem locallyLipschitzOn_odQPControl [PseudoMetricSpace E] {D : Set E}
    {a : E → ℝ} {L : E → (U →L[ℝ] ℝ)} {ζ : E → ℝ} {kd : E → U} {θd p : ℝ}
    (hp : 0 < p) (ha : LocallyLipschitzOn D a) (hL : LocallyLipschitzOn D L)
    (hζ : LocallyLipschitzOn D ζ) (hkd : LocallyLipschitzOn D kd)
    (hstrict : ∀ x ∈ D, L x = 0 → ζ x ≤ 0 → 0 < a x + θd * ζ x) :
    LocallyLipschitzOn D (odQPControl a L ζ kd θd p) :=
  locallyLipschitzOn_congr (hkd.add (LipschitzWith.prod_fst.locallyLipschitz.comp_locallyLipschitzOn
    (locallyLipschitzOn_comp (locallyLipschitzOn_odQPRawPair (U := U) hp)
      (locallyLipschitzOn_odQPArg ha hL hζ hkd) (mapsTo_odQPArg kd θd hstrict))))
    fun x _ ↦ (odQPControl_eq_add_raw a L ζ kd θd p x).symm

/-- Local Lipschitz regularity of `ODE.odQPDecay` on `D` under locally Lipschitz data and strict
kernel feasibility `L x = 0 → ζ x ≤ 0 → 0 < a x + θd * ζ x`. -/
theorem locallyLipschitzOn_odQPDecay [PseudoMetricSpace E] {D : Set E}
    {a : E → ℝ} {L : E → (U →L[ℝ] ℝ)} {ζ : E → ℝ} {kd : E → U} {θd p : ℝ}
    (hp : 0 < p) (ha : LocallyLipschitzOn D a) (hL : LocallyLipschitzOn D L)
    (hζ : LocallyLipschitzOn D ζ) (hkd : LocallyLipschitzOn D kd)
    (hstrict : ∀ x ∈ D, L x = 0 → ζ x ≤ 0 → 0 < a x + θd * ζ x) :
    LocallyLipschitzOn D (odQPDecay a L ζ kd θd p) :=
  locallyLipschitzOn_congr ((LocallyLipschitz.const θd).locallyLipschitzOn.add
    (LipschitzWith.prod_snd.locallyLipschitz.comp_locallyLipschitzOn
      (locallyLipschitzOn_comp (locallyLipschitzOn_odQPRawPair (U := U) hp)
        (locallyLipschitzOn_odQPArg ha hL hζ hkd) (mapsTo_odQPArg kd θd hstrict))))
    fun x _ ↦ (odQPDecay_eq_add_raw a L ζ kd θd p x).symm

end StateRegularity
end QPRegularity
end OptimalDecayQP

/-! ## 2. Nonsmooth Right-Derivative Superlevel Comparison Principles -/

section NonsmoothSuperlevelComparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma exists_last_nonpos_of_continuousOn {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b)) (hga : g a ≤ 0) (hgb : 0 < g b) :
    ∃ tstar ∈ Ico a b, g tstar = 0 ∧ ∀ s ∈ Ioc tstar b, 0 < g s := by
  let S : Set ℝ := {s ∈ Icc a b | g s ≤ 0}
  have hS_closed : IsClosed S := hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  let tstar := sSup S
  have hmem : tstar ∈ S := hS_closed.csSup_mem ⟨a, ⟨le_rfl, hab⟩, hga⟩ ⟨b, fun _ hs ↦ hs.1.2⟩
  have hlt : tstar < b := lt_of_le_of_ne hmem.1.2 (fun h ↦ by linarith [h ▸ hmem.2])
  have hpos : ∀ s ∈ Ioc tstar b, 0 < g s := fun s hs ↦ by
    by_contra hnot
    exact (not_le_of_gt hs.1)
      (le_csSup ⟨b, fun _ h ↦ h.1.2⟩ ⟨⟨hmem.1.1.trans hs.1.le, hs.2⟩, not_lt.mp hnot⟩)
  have hge : 0 ≤ g tstar := by
    have hne : (𝓝[Ioc tstar b] tstar).NeBot := by rw [nhdsWithin_Ioc_eq_nhdsGT hlt]; infer_instance
    have hmono : Ioc tstar b ⊆ Icc a b := fun _ hs ↦ ⟨hmem.1.1.trans hs.1.le, hs.2⟩
    exact ge_of_tendsto ((hg tstar hmem.1).mono hmono)
      (eventually_nhdsWithin_of_forall fun s hs ↦ (hpos s hs).le)
  exact ⟨tstar, ⟨hmem.1.1, hlt⟩, le_antisymm hmem.2 hge, hpos⟩

private lemma exists_violation_subinterval {y : ℝ → ℝ} {c T : ℝ} {P : ℝ → Prop}
    (hT0 : 0 ≤ T) (hy_cont : ContinuousOn y (Icc 0 T)) (hy0 : c ≤ y 0) (hyT : y T < c)
    (hP : ∀ tstar ∈ Ico 0 T, y tstar = c → {s ∈ Icc tstar T | P s} ∈ 𝓝[Icc tstar T] tstar) :
    ∃ tstar ∈ Ico 0 T, ∃ t₁ ∈ Ioc tstar T,
      y tstar = c ∧ y t₁ < c ∧ ∀ s ∈ Ico tstar t₁, y s ≤ c ∧ P s := by
  obtain ⟨tstar, htstar, hstar0, hpos⟩ := exists_last_nonpos_of_continuousOn hT0
    (g := fun s ↦ c - y s) (continuousOn_const.sub hy_cont) (by linarith) (by linarith)
  have hstar_eq : y tstar = c := by linarith
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.nhdsWithin_basis_ball.mem_iff.mp (hP tstar htstar hstar_eq)
  let t₁ : ℝ := min T (tstar + δ₁ / 2)
  have htstar_lt_t₁ : tstar < t₁ := lt_min htstar.2 (by linarith)
  have ht₁_le_T : t₁ ≤ T := min_le_left _ _
  refine ⟨tstar, htstar, t₁, ⟨htstar_lt_t₁, ht₁_le_T⟩, hstar_eq,
    by linarith [show 0 < c - y t₁ from hpos t₁ ⟨htstar_lt_t₁, ht₁_le_T⟩], fun s hs ↦
      ⟨hs.1.eq_or_lt.elim (fun h ↦ h ▸ hstar_eq.le)
        fun hgt ↦ by linarith [show 0 < c - y s from hpos s ⟨hgt, hs.2.le.trans ht₁_le_T⟩],
        (hδ₁ ⟨?_, hs.1, hs.2.le.trans ht₁_le_T⟩).2⟩⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
  linarith [hs.2, min_le_right T (tstar + δ₁ / 2)]

private lemma le_of_hasDerivWithinAt_nonneg_on {V V' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hV : ContinuousOn V (Icc a b))
    (hVd : ∀ s ∈ Ico a b, HasDerivWithinAt V (V' s) (Ici s) s)
    (hnn : ∀ s ∈ Ico a b, 0 ≤ V' s) : V a ≤ V b := by
  have hcomp := le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (V := fun s ↦ -V s)
    (V' := fun s ↦ -V' s) (a := a) (b := b) (lam := 0) hV.neg
    (fun s hs ↦ (hVd s hs).neg) (fun s hs ↦ by simpa using neg_nonpos.mpr (hnn s hs)) ⟨hab, le_rfl⟩
  simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at hcomp
  linarith

private lemma nhdsWithin_Ici_of_subset {J : Set ℝ} {s T : ℝ} (hsub : Icc 0 T ⊆ J)
    (hs0 : 0 ≤ s) (hsT : s < T) : J ∩ Ici s ∈ 𝓝[Ici s] s :=
  mem_of_superset (inter_mem_nhdsWithin (Ici s) (Iio_mem_nhds hsT)) fun _ hu ↦
    ⟨hsub ⟨hs0.trans hu.1, hu.2.le⟩, hu.1⟩

private lemma hasDerivWithinAt_barrier_along_vec {v : ℝ → E → E} {D : Set E} {h : E → ℝ}
    {J : Set ℝ} {x₀ : E} {x : ℝ → E} (hdiff : ∀ z ∈ D, DifferentiableAt ℝ h z)
    (hx : IsForwardODESolutionOn v D J x₀ x)
    {s T : ℝ} (hsub : Icc 0 T ⊆ J) (hs0 : 0 ≤ s) (hsT : s < T) :
    HasDerivWithinAt (fun t ↦ h (x t)) (fderiv ℝ h (x s) (v s (x s))) (Ici s) s := by
  have hsJ : s ∈ J := hsub ⟨hs0, hsT.le⟩
  exact (hdiff (x s) (hx.mem_domain hsJ)).hasFDerivAt.comp_hasDerivWithinAt s
    (hx.hasDerivWithinAt_Ici_of_nhdsWithin hsJ (nhdsWithin_Ici_of_subset hsub hs0 hsT))

private lemma continuousOn_barrier_along_vec {v : ℝ → E → E} {D : Set E} {h : E → ℝ}
    {J : Set ℝ} {x₀ : E} {x : ℝ → E} (hdiff : ∀ z ∈ D, DifferentiableAt ℝ h z)
    (hx : IsForwardODESolutionOn v D J x₀ x) {T : ℝ} (hsub : Icc 0 T ⊆ J) :
    ContinuousOn (fun s ↦ h (x s)) (Icc 0 T) := fun s hs ↦
  (hdiff (x s) (hx.mem_domain (hsub hs))).continuousAt.comp_continuousWithinAt
    ((hx.continuousOn.mono hsub) s hs)

/-- **Nonsmooth right-derivative superlevel comparison** on a forward-time domain `J`: if `m < c`,
`c ≤ h x₀`, and along any crossing of level `c` the right derivative
`(fderiv ℝ h (x s)) (v s (x s))` is nonnegative whenever `m < h (x s) ≤ c` and a local persistence
predicate `P (x s)` holds, then `c ≤ h (x t)` for all `t ∈ J` with `0 ≤ t`. -/
theorem isForwardInvariant_superlevel_of_sublevel_comparison
    {v : ℝ → E → E} {D : Set E} {h : E → ℝ} {J : Set ℝ} {x₀ : E} {x : ℝ → E}
    (hdiff : ∀ z ∈ D, DifferentiableAt ℝ h z) (hJ : ∀ T ∈ J, Icc 0 T ⊆ J)
    (hx : IsForwardODESolutionOn v D J x₀ x)
    {c m : ℝ} (hm_lt : m < c) (hx₀ : c ≤ h x₀)
    {P : E → Prop}
    (hP_ev : ∀ T, Icc 0 T ⊆ J → ∀ tstar ∈ Ico 0 T, h (x tstar) = c →
      {s ∈ Icc tstar T | P (x s)} ∈ 𝓝[Icc tstar T] tstar)
    (hderiv_nn : ∀ t ∈ J, 0 ≤ t → x t ∈ D → m < h (x t) → h (x t) ≤ c → P (x t) →
      0 ≤ fderiv ℝ h (x t) (v t (x t))) :
    ∀ t ∈ J, 0 ≤ t → c ≤ h (x t) := by
  intro T hT hT0
  have hsub : Icc 0 T ⊆ J := hJ T hT
  have hcont_hx := continuousOn_barrier_along_vec hdiff hx hsub
  by_contra hnot
  obtain ⟨tstar, htstar, t₁, ht₁, hstar_eq, ht₁_lt, hband⟩ :=
    exists_violation_subinterval (P := fun s ↦ m < h (x s) ∧ P (x s)) hT0 hcont_hx
      (by rwa [hx.apply_zero]) (not_le.mp hnot) fun tstar htstar hstar_eq ↦ by
        have h1 : {s ∈ Icc tstar T | m < h (x s)} ∈ 𝓝[Icc tstar T] tstar :=
          inter_mem self_mem_nhdsWithin (((hcont_hx tstar ⟨htstar.1, htstar.2.le⟩).mono
            (s := Icc tstar T) fun _ hs ↦ ⟨htstar.1.trans hs.1, hs.2⟩)
            (Ioi_mem_nhds (by linarith)))
        exact Filter.mem_of_superset (inter_mem h1 (hP_ev T hsub tstar htstar hstar_eq))
          fun _ hs ↦ ⟨hs.1.1, hs.1.2, hs.2.2⟩
  have hle := le_of_hasDerivWithinAt_nonneg_on ht₁.1.le
    (hcont_hx.mono fun _ hs ↦ ⟨htstar.1.trans hs.1, hs.2.trans ht₁.2⟩)
    (fun s hs ↦ hasDerivWithinAt_barrier_along_vec hdiff hx hsub (htstar.1.trans hs.1)
      (hs.2.trans_le ht₁.2))
    fun s hs ↦ by
      have hsJ : s ∈ J := hsub ⟨htstar.1.trans hs.1, hs.2.le.trans ht₁.2⟩
      exact hderiv_nn s hsJ (htstar.1.trans hs.1) (hx.mem_domain hsJ)
        (hband s hs).2.1 (hband s hs).1 (hband s hs).2.2
  linarith

/-- `[0, ∞)` specialization of `ODE.isForwardInvariant_superlevel_of_sublevel_comparison`. -/
theorem isForwardInvariant_superlevel_of_sublevel_comparison_ici
    {v : ℝ → E → E} {D : Set E} {h : E → ℝ} {x₀ : E} {x : ℝ → E}
    (hdiff : ∀ z ∈ D, DifferentiableAt ℝ h z)
    (hx : IsForwardODESolutionIciOn v D x₀ x)
    {c m : ℝ} (hm_lt : m < c) (hx₀ : c ≤ h x₀)
    {P : E → Prop}
    (hP_ev : ∀ T ≥ 0, ∀ tstar ∈ Ico 0 T, h (x tstar) = c →
      {s ∈ Icc tstar T | P (x s)} ∈ 𝓝[Icc tstar T] tstar)
    (hderiv_nn : ∀ t ∈ Ici 0, x t ∈ D → m < h (x t) → h (x t) ≤ c → P (x t) →
      0 ≤ fderiv ℝ h (x t) (v t (x t))) :
    ∀ t ∈ Ici 0, c ≤ h (x t) :=
  fun t ht ↦ isForwardInvariant_superlevel_of_sublevel_comparison hdiff
    (fun _ _ ↦ Icc_subset_Ici_self) hx.isForwardODESolutionOn hm_lt hx₀
    (fun T _ tstar htstar hstar_eq ↦ hP_ev T (htstar.1.trans htstar.2.le) tstar htstar hstar_eq)
    (fun s hs _ ↦ hderiv_nn s hs) t ht ht

/-- **Strict zero-level slope forward invariance**: if `x₀ ∈ superlevelSafeSet h` and at every time
`t ∈ J` (`0 ≤ t`) with `x t ∈ D ∩ superlevelZeroSet h` the directional derivative
`fderiv ℝ h (x t) (v t (x t))` is strictly positive, then `x t ∈ superlevelSafeSet h` for all
`t ∈ J` with `0 ≤ t`. -/
theorem isForwardInvariant_superlevelZero_of_pos_slope
    {v : ℝ → E → E} {D : Set E} {h : E → ℝ} {J : Set ℝ} {x₀ : E} {x : ℝ → E}
    (hdiff : ∀ z ∈ D, DifferentiableAt ℝ h z) (hJ : ∀ T ∈ J, Icc 0 T ⊆ J)
    (hx₀ : x₀ ∈ superlevelSafeSet h)
    (hx : IsForwardODESolutionOn v D J x₀ x)
    (hpos_zero : ∀ t ∈ J, 0 ≤ t → x t ∈ D ∩ superlevelZeroSet h →
      0 < fderiv ℝ h (x t) (v t (x t))) :
    ∀ t ∈ J, 0 ≤ t → x t ∈ superlevelSafeSet h := by
  intro T hT hT0
  have hsub : Icc 0 T ⊆ J := hJ T hT
  rw [mem_superlevelSafeSet_iff]
  by_contra hnot
  obtain ⟨tstar, htstar, hstar0, hpos⟩ := exists_last_nonpos_of_continuousOn hT0
    (g := fun s ↦ 0 - h (x s))
    (continuousOn_const.sub (continuousOn_barrier_along_vec hdiff hx hsub))
    (by have := mem_superlevelSafeSet_iff.mp hx₀; rw [← hx.apply_zero] at this; linarith)
    (by linarith [not_le.mp hnot])
  have hstar_eq : h (x tstar) = 0 := by linarith
  have htstar_J : tstar ∈ J := hsub ⟨htstar.1, htstar.2.le⟩
  have hd_pos : 0 < fderiv ℝ h (x tstar) (v tstar (x tstar)) :=
    hpos_zero tstar htstar_J htstar.1 ⟨hx.mem_domain htstar_J, hstar_eq⟩
  obtain ⟨s, hs_pos, hs_Ioo⟩ := (((hasDerivWithinAt_iff_tendsto_slope.mp
    (hasDerivWithinAt_barrier_along_vec hdiff hx hsub htstar.1 htstar.2)).mono_left
    (nhdsWithin_mono tstar (s := Ioi tstar) fun _ hs ↦ ⟨hs.le, hs.ne'⟩)).eventually
    (Ioi_mem_nhds hd_pos) |>.and (Ioo_mem_nhdsGT htstar.2)).exists
  have hmul := (div_pos_iff_of_pos_right (sub_pos.mpr hs_Ioo.1)).mp
    (by simpa [slope_def_field] using hs_pos : 0 < (h (x s) - h (x tstar)) / (s - tstar))
  linarith [show 0 < 0 - h (x s) from hpos s ⟨hs_Ioo.1, hs_Ioo.2.le⟩]

/-- `[0, ∞)` specialization of `ODE.isForwardInvariant_superlevelZero_of_pos_slope`. -/
theorem isForwardInvariant_superlevelZero_of_pos_slope_ici
    {v : ℝ → E → E} {D : Set E} {h : E → ℝ} {x₀ : E} {x : ℝ → E}
    (hdiff : ∀ z ∈ D, DifferentiableAt ℝ h z)
    (hx₀ : x₀ ∈ superlevelSafeSet h)
    (hx : IsForwardODESolutionIciOn v D x₀ x)
    (hpos_zero : ∀ t ∈ Ici 0, x t ∈ D ∩ superlevelZeroSet h →
      0 < fderiv ℝ h (x t) (v t (x t))) :
    ∀ t ∈ Ici 0, x t ∈ superlevelSafeSet h :=
  fun t ht ↦ isForwardInvariant_superlevelZero_of_pos_slope hdiff
    (fun _ _ ↦ Icc_subset_Ici_self) hx₀ hx.isForwardODESolutionOn
    (fun s hs _ ↦ hpos_zero s hs) t ht ht

end NonsmoothSuperlevelComparison

/-! ## 3. Smooth Half-Sontag Universal Feedback Synthesis -/

section HalfSontagController

/-- Scalar Half-Sontag weight `b / (2 * (a + √(a^2 + b^2)))`. -/
noncomputable def halfSontagWeight (a b : ℝ) : ℝ := b / (2 * (a + Real.sqrt (a ^ 2 + b ^ 2)))

theorem halfSontagWeight_def (a b : ℝ) :
    halfSontagWeight a b = b / (2 * (a + Real.sqrt (a ^ 2 + b ^ 2))) := rfl

@[simp] theorem halfSontagWeight_zero_right (a : ℝ) : halfSontagWeight a 0 = 0 := by
  simp [halfSontagWeight_def]

private lemma halfSontag_denom_pos {a b : ℝ} (h : b ≠ 0 ∨ 0 < a) :
    0 < a + Real.sqrt (a ^ 2 + b ^ 2) := by
  rcases h with hb | ha
  · have hlt : |a| < Real.sqrt (a ^ 2 + b ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg a) (lt_add_of_pos_right _ (sq_pos_of_ne_zero hb))
    linarith [neg_le_abs a]
  · linarith [Real.sqrt_nonneg (a ^ 2 + b ^ 2)]

/-- Algebraic margin identity for `ODE.halfSontagWeight`:
`a + halfSontagWeight a b * b = (a + √(a^2 + b^2)) / 2 > 0` whenever `b ≠ 0 ∨ 0 < a`. -/
theorem halfSontag_margin {a b : ℝ} (h : b ≠ 0 ∨ 0 < a) :
    a + halfSontagWeight a b * b = (a + Real.sqrt (a ^ 2 + b ^ 2)) / 2 := by
  rw [halfSontagWeight_def]
  have hs2 : Real.sqrt (a ^ 2 + b ^ 2) ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  have hpos : 0 < a + Real.sqrt (a ^ 2 + b ^ 2) := halfSontag_denom_pos h
  field_simp [hpos.ne']
  linear_combination -hs2

/-- Smooth (`ContDiffOn ℝ ⊤`) regularity of `ODE.halfSontagWeight` on
`{(a, b) : ℝ × ℝ | b ≠ 0 ∨ 0 < a}`. -/
theorem contDiffOn_halfSontagWeight : ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ ↦ halfSontagWeight p.1 p.2)
      {p : ℝ × ℝ | p.2 ≠ 0 ∨ 0 < p.1} := by
  have hsum : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2) := by fun_prop
  exact contDiff_snd.contDiffOn.div (contDiffOn_const.mul (contDiff_fst.contDiffOn.add
    (hsum.contDiffOn.sqrt fun p hp ↦ by rcases hp with hb | ha <;> positivity)))
    fun p hp ↦ (mul_pos two_pos (halfSontag_denom_pos hp)).ne'

section HalfSontagUniversal

variable {E U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- General Half-Sontag universal feedback law enforcing `a x + L x (k x) > 0` around a nominal
controller `kd : E → U`:
`kd x + halfSontagWeight (a x + L x (kd x)) (‖L x‖ ^ 2) • (L x)♯`. -/
noncomputable def halfSontagUniversal (kd : E → U) (a : E → ℝ) (L : E → (U →L[ℝ] ℝ))
    (x : E) : U :=
  let υ := a x + L x (kd x)
  kd x + halfSontagWeight υ (‖L x‖ ^ 2) • (InnerProductSpace.toDual ℝ U).symm (L x)

theorem halfSontagUniversal_def (kd : E → U) (a : E → ℝ) (L : E → (U →L[ℝ] ℝ)) (x : E) :
    halfSontagUniversal kd a L x =
      let υ := a x + L x (kd x)
      kd x + halfSontagWeight υ (‖L x‖ ^ 2) • (InnerProductSpace.toDual ℝ U).symm (L x) := rfl

/-- Strict affine-inequality positivity `0 < a x + L x (halfSontagUniversal kd a L x)` whenever
`L x = 0 → 0 < a x`. -/
theorem halfSontagUniversal_pos {kd : E → U} {a : E → ℝ} {L : E → (U →L[ℝ] ℝ)} {x : E}
    (hstrict : L x = 0 → 0 < a x) :
    0 < a x + L x (halfSontagUniversal kd a L x) := by
  set υ := a x + L x (kd x)
  set ξ := ‖L x‖ ^ 2
  have hb : L x ((InnerProductSpace.toDual ℝ U).symm (L x)) = ξ := by
    rw [← toDual_symm_inner_eq, real_inner_self_eq_norm_sq, LinearIsometryEquiv.norm_map]
  have hor : ξ ≠ 0 ∨ 0 < υ := by
    by_cases hL0 : L x = 0
    · right
      have hkd0 : L x (kd x) = 0 := by rw [hL0]; simp
      dsimp only [υ]
      linarith [hstrict hL0]
    · exact Or.inl (pow_ne_zero 2 (norm_ne_zero_iff.mpr hL0))
  rw [show a x + L x (halfSontagUniversal kd a L x) = υ + halfSontagWeight υ ξ * ξ by
    rw [halfSontagUniversal_def]; dsimp only; rw [map_add, map_smul, smul_eq_mul, hb]; linarith,
    halfSontag_margin hor]
  exact div_pos (halfSontag_denom_pos hor) two_pos

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma contDiffOn_dual_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {n : WithTop ℕ∞} {D : Set E}
    {L : E → (H →L[ℝ] ℝ)} (hL : ContDiffOn ℝ n L D) : ContDiffOn ℝ n (fun x ↦ ‖L x‖ ^ 2) D := by
  let Φ : (H →L[ℝ] ℝ) →L[ℝ] H :=
    (InnerProductSpace.toDual ℝ H).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hv : ContDiffOn ℝ n (fun x ↦ Φ (L x)) D := Φ.contDiff.comp_contDiffOn hL
  exact (hv.inner ℝ hv).congr fun x _ ↦ by
    dsimp only [Φ]
    rw [real_inner_self_eq_norm_sq]
    exact congrArg (· ^ 2) ((InnerProductSpace.toDual ℝ H).symm.norm_map (L x)).symm

/-- `C^n` (`ContDiffOn ℝ n`) smoothness of `ODE.halfSontagUniversal` on `D` whenever `kd`, `a`,
and `L` are `C^n` on `D` and `L x = 0 → 0 < a x` on `D`. -/
theorem contDiffOn_halfSontagUniversal {n : WithTop ℕ∞} {D : Set E}
    {kd : E → U} {a : E → ℝ} {L : E → (U →L[ℝ] ℝ)}
    (hkd : ContDiffOn ℝ n kd D) (ha : ContDiffOn ℝ n a D) (hL : ContDiffOn ℝ n L D)
    (hstrict : ∀ x ∈ D, L x = 0 → 0 < a x) :
    ContDiffOn ℝ n (halfSontagUniversal kd a L) D := by
  have hυ : ContDiffOn ℝ n (fun x ↦ a x + L x (kd x)) D := ha.add (hL.clm_apply hkd)
  let Φ : (U →L[ℝ] ℝ) →L[ℝ] U :=
    (InnerProductSpace.toDual ℝ U).symm.toContinuousLinearEquiv.toContinuousLinearMap
  exact hkd.add (((contDiffOn_halfSontagWeight.of_le le_top).comp
    (hυ.prodMk (contDiffOn_dual_norm_sq hL)) fun x hx ↦ by
      by_cases hL0 : L x = 0
      · right
        have hkd0 : L x (kd x) = 0 := by rw [hL0]; simp
        dsimp only
        linarith [hstrict x hx hL0]
      · exact Or.inl (pow_ne_zero 2 (norm_ne_zero_iff.mpr hL0))).smul
    (Φ.contDiff.comp_contDiffOn hL))

end HalfSontagUniversal
end HalfSontagController

/-! ## 4. Concrete `EuclideanSpace ℝ (Fin 2)` Synthesis and Sharpness Witnesses -/

section PlanarWitnesses

private lemma opNorm_smulRight_one_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) (v : E) :
    ‖L.comp (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v)‖ = |L v| := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun u ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      one_apply_eq_self, map_smul, smul_eq_mul, Real.norm_eq_abs, abs_mul, mul_comm]
    exact le_rfl
  · simpa [Real.norm_eq_abs] using ContinuousLinearMap.le_opNorm
      (L.comp (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v)) 1

/-- **Active planar OD-CBF, optimal-decay QP, and Half-Sontag witness** on
`EuclideanSpace ℝ (Fin 2)`: exhibits `f`, `g`, `h(x) = 1 - ‖x‖ ^ 2`, and `kd = 0` such that `h`
is an OD-CBF on `ℝ²`, the optimal-decay QP control is strictly active at `e₀ ∈ Z(h)` (`u_qp e₀ =
-3`), the optimal decay rate strictly exceeds `θd = 1` in the interior at `(1 / 2) • e₀`, and the
Half-Sontag universal law is `C^∞` on `ℝ²` and enforces strict barrier positivity everywhere. -/
theorem exists_planar_odQP_halfSontag_witness :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (g : EuclideanSpace ℝ (Fin 2) → (ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)))
      (h : EuclideanSpace ℝ (Fin 2) → ℝ) (kd : EuclideanSpace ℝ (Fin 2) → ℝ),
      let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
      let a := fun x ↦ lieDeriv f h x
      let L := fun x ↦ lieDerivMap g h x
      let u_qp := odQPControl a L h kd 1 1
      let θ_qp := odQPDecay a L h kd 1 1
      let u_hs := halfSontagUniversal kd (fun x ↦ a x + h x) L
      IsODCBFWithOn f g univ h id 1 ∧ IsODCBFOn f g univ h ∧ e₀ ∈ superlevelZeroSet h ∧
      a e₀ + L e₀ (kd e₀) + 1 * h e₀ < 0 ∧
      u_qp e₀ = -3 ∧
      IsForwardODESolutionIciOn (fun _ y ↦ f y + g y (u_qp y)) univ e₀ (fun _ ↦ e₀) ∧
      1 < θ_qp ((1 / 2 : ℝ) • e₀) ∧
      ContDiffOn ℝ ⊤ u_hs univ ∧ (∀ x, 0 < a x + h x + L x (u_hs x)) := by
  let E2 := EuclideanSpace ℝ (Fin 2)
  let e₀ : E2 := EuclideanSpace.single 0 1
  let h : E2 → ℝ := fun x ↦ 1 - ‖x‖ ^ 2
  let f : E2 → E2 := fun x ↦ (4 * x 0) • e₀ - x
  let g : E2 → (ℝ →L[ℝ] E2) := fun _ ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) e₀
  let kd : E2 → ℝ := fun _ ↦ 0
  have he₀_norm : ‖e₀‖ = 1 := by dsimp only [e₀]; rw [PiLp.norm_single, norm_one]
  have he₀_0 : e₀ 0 = 1 := by simp [e₀]
  have hinner_e₀ : ∀ x : E2, ⟪x, e₀⟫ = x 0 := fun x ↦ by
    dsimp only [e₀]; rw [EuclideanSpace.inner_single_right]; simp
  have hfd : ∀ x : E2, HasFDerivAt h (-(2 • innerSL ℝ x)) x := fun x ↦
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_sub 1
  have hfderiv : ∀ x : E2, fderiv ℝ h x = -(2 • innerSL ℝ x) := fun x ↦ (hfd x).fderiv
  have hLf : ∀ x : E2, lieDeriv f h x = 2 * ‖x‖ ^ 2 - 8 * (x 0) ^ 2 := fun x ↦ by
    rw [lieDeriv_apply, hfderiv]
    simp only [f, neg_apply, smul_apply, innerSL_apply_apply, inner_sub_right,
      inner_smul_right, hinner_e₀, real_inner_self_eq_norm_sq]
    ring
  have hLg_apply : ∀ (x : E2) (u : ℝ), lieDerivMap g h x u = -2 * (x 0) * u := fun x u ↦ by
    rw [lieDerivMap_apply, hfderiv]; simp [g, hinner_e₀]; ring
  have hLg_norm : ∀ x : E2, ‖lieDerivMap g h x‖ = 2 * |x 0| := fun x ↦ by
    rw [lieDerivMap_def, hfderiv]; dsimp only [g]
    rw [opNorm_smulRight_one_comp, neg_apply, smul_apply, innerSL_apply_apply, hinner_e₀,
      nsmul_eq_mul, Nat.cast_ofNat, abs_neg, abs_mul, abs_of_pos two_pos]
  have h0_dom : (0 : ℝ) ∈ barrierClassKDomain h := ⟨by
    rw [barrierLowerRadius_def, (EReal.eq_bot_iff_forall_lt _).mpr fun c ↦
      (iInf_le (fun y : E2 ↦ (h y : EReal)) ((|c| + 2) • e₀)).trans_lt (EReal.coe_lt_coe_iff.mpr
        (by dsimp only [h]; rw [norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg (by positivity)]
            nlinarith [abs_nonneg c, neg_abs_le c]))]
    exact EReal.bot_lt_coe 0, Or.inl <|
      (EReal.coe_lt_coe_iff.mpr (by simp [h] : (0 : ℝ) < h 0)).trans_le
      (le_iSup (fun y : E2 ↦ (h y : EReal)) 0)⟩
  have hstrict : ∀ x : E2, lieDerivMap g h x = 0 → 0 < lieDeriv f h x + h x := fun x hg0 ↦ by
    have hx0 : x 0 = 0 := by
      have h1 := DFunLike.congr_fun hg0 1
      rw [hLg_apply, zero_apply] at h1
      linarith
    rw [hLf, hx0]
    dsimp only [h]
    nlinarith [sq_nonneg ‖x‖]
  have h_od_with : IsODCBFWithOn f g univ h id 1 :=
    isODCBFWithOn_iff_nonpos_and_lieDerivMap_eq_zero.mpr
      ⟨fun x _ ↦ (hfd x).differentiableAt, zero_lt_one,
        isExtendedClassKOn_id_barrierClassKDomain h0_dom, fun x _ _ hg0 ↦ by
          simpa using hstrict x hg0⟩
  have hhe₀ : h e₀ = 0 := by simp [h, he₀_norm]
  have hLfe₀ : lieDeriv f h e₀ = -6 := by rw [hLf, he₀_norm, he₀_0]; ring
  have hu_e₀ : odQPControl (fun x ↦ lieDeriv f h x) (fun x ↦ lieDerivMap g h x) h kd 1 1 e₀ =
      -3 := by
    have hdual_e₀ : (InnerProductSpace.toDual ℝ ℝ).symm (lieDerivMap g h e₀) = -2 := by
      apply (InnerProductSpace.toDual ℝ ℝ).injective
      refine ContinuousLinearMap.ext fun u ↦ ?_
      rw [LinearIsometryEquiv.apply_symm_apply, hLg_apply, he₀_0,
        InnerProductSpace.toDual_apply_apply]
      simp
      ring
    rw [odQPControl_def]
    dsimp only
    rw [show lieDeriv f h e₀ + lieDerivMap g h e₀ (kd e₀) + 1 * h e₀ = -6 by
      rw [hLfe₀, hLg_apply, he₀_0, hhe₀]; dsimp only [kd]; ring,
      hhe₀,
      show odQPLambda (-6) (‖lieDerivMap g h e₀‖ ^ 2) 0 1 = 3 / 2 by
        rw [hLg_norm, he₀_0, abs_one, odQPLambda_def, relu_of_nonneg (by norm_num),
          relu_of_nonpos le_rfl]
        norm_num,
      hdual_e₀]
    dsimp only [kd]
    norm_num
  have hsol_e₀ : IsForwardODESolutionIciOn
      (fun _ y ↦ f y + g y
        (odQPControl (fun x ↦ lieDeriv f h x) (fun x ↦ lieDerivMap g h x) h kd 1 1 y))
      univ e₀ (fun _ ↦ e₀) := ⟨continuousOn_const, rfl, fun _ _ ↦ mem_univ _, fun t _ ↦ by
    have hvec : f e₀ + g e₀
        (odQPControl (fun x ↦ lieDeriv f h x) (fun x ↦ lieDerivMap g h x) h kd 1 1 e₀) = 0 := by
      rw [hu_e₀]; dsimp only [f, g]; rw [he₀_0]; simp; module
    dsimp only
    rw [hvec]
    exact hasDerivWithinAt_const t (Ici t) e₀⟩
  let x₁ : E2 := (1 / 2 : ℝ) • e₀
  have hx₁_0 : x₁ 0 = 1 / 2 := by
    change ((1 / 2 : ℝ) • e₀) 0 = 1 / 2
    rw [PiLp.smul_apply, he₀_0, smul_eq_mul, mul_one]
  have hx₁_norm : ‖x₁‖ = 1 / 2 := by
    rw [norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg (by norm_num)]
  have hθ_x₁ :
      1 < odQPDecay (fun x ↦ lieDeriv f h x) (fun x ↦ lieDerivMap g h x) h kd 1 1 x₁ := by
    have hh1 : h x₁ = 3 / 4 := by dsimp only [h]; rw [hx₁_norm]; norm_num
    rw [odQPDecay_def]
    dsimp only
    rw [show lieDeriv f h x₁ + lieDerivMap g h x₁ (kd x₁) + 1 * h x₁ = -3 / 4 by
      rw [hLf, hLg_apply, hx₁_norm, hx₁_0, hh1]; dsimp only [kd]; ring,
      hh1,
      show odQPLambda (-3 / 4) (‖lieDerivMap g h x₁‖ ^ 2) (3 / 4) 1 = 24 / 41 by
        rw [hLg_norm, hx₁_0, abs_of_pos (by norm_num), odQPLambda_def,
          relu_of_nonneg (by norm_num), relu_of_nonneg (by norm_num)]
        norm_num,
      relu_of_nonneg (by norm_num)]
    norm_num
  have hf_smooth : ContDiffOn ℝ ⊤ f univ := by
    rw [show f = fun x : E2 ↦ (4 * innerSL ℝ e₀ x) • e₀ - x by
      ext x; dsimp only [f]; rw [innerSL_apply_apply, real_inner_comm, hinner_e₀]]
    exact (((contDiff_const.mul (innerSL ℝ e₀).contDiff).smul contDiff_const).sub
      contDiff_id).contDiffOn
  have hh'_smooth : ContDiffOn ℝ ⊤ (fderiv ℝ h) univ := by
    rw [show fderiv ℝ h = fun x : E2 ↦ -(2 • innerSL ℝ x) from funext hfderiv]
    exact ((innerSL ℝ).contDiff.const_smul (2 : ℕ)).neg.contDiffOn
  have hh_smooth : ContDiffOn ℝ ⊤ h univ := by
    rw [show h = fun x : E2 ↦ 1 - ⟪x, x⟫ by ext x; simp [h]]
    exact (contDiff_const.sub (contDiff_id.inner ℝ contDiff_id)).contDiffOn
  have ha_smooth : ContDiffOn ℝ ⊤ (fun x : E2 ↦ lieDeriv f h x + h x) univ :=
    (hh'_smooth.clm_apply hf_smooth).add hh_smooth
  have hL_smooth : ContDiffOn ℝ ⊤ (fun x : E2 ↦ lieDerivMap g h x) univ :=
    hh'_smooth.clm_comp contDiffOn_const
  refine ⟨f, g, h, kd, h_od_with, ⟨id, 1, h_od_with⟩, hhe₀, ?_, hu_e₀, hsol_e₀, hθ_x₁,
    contDiffOn_halfSontagUniversal contDiffOn_const ha_smooth hL_smooth
      (fun x _ hg0 ↦ hstrict x hg0),
    fun x ↦ halfSontagUniversal_pos (kd := kd) (a := fun y ↦ lieDeriv f h y + h y)
      (L := fun y ↦ lieDerivMap g h y) (x := x) (fun hg0 ↦ hstrict x hg0)⟩
  change lieDeriv f h e₀ + lieDerivMap g h e₀ (kd e₀) + 1 * h e₀ < 0
  rw [hLfe₀, hLg_apply, he₀_0, hhe₀]
  dsimp only [kd]
  norm_num

/-- **Superlevel-comparison sharpness witness** on `EuclideanSpace ℝ (Fin 2)`: for any `θd > 0`
and `M > 0`, exhibits a smooth autonomous vector field `v` and linear barrier `h(y) = -y₀` such
that `(fderiv ℝ h y) (v y) ≥ 0` holds whenever `h(y) ≤ -M` (and strictly on `{h < -M}`), while the
forward trajectory starting at `0 ∈ superlevelZeroSet h` exits `superlevelThickening h η` for every
`η < M` (whilst remaining inside `superlevelThickening h M` for all `t ≥ 0`). -/
theorem exists_planar_sublevel_comparison_sharpness_witness {θd M : ℝ}
    (hθd : 0 < θd) (hM : 0 < M) :
    ∃ (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (h : EuclideanSpace ℝ (Fin 2) → ℝ) (x : ℝ → EuclideanSpace ℝ (Fin 2)),
      (∀ y, DifferentiableAt ℝ h y) ∧
      (∀ y, h y ≤ -M → 0 ≤ fderiv ℝ h y (v y)) ∧
      x 0 ∈ superlevelZeroSet h ∧
      IsForwardODESolutionIciOn (fun _ y ↦ v y) univ (x 0) x ∧
      (∀ t ∈ Ici 0, x t ∈ superlevelThickening h M) ∧
      (∀ η : ℝ, η < M → ∃ T ∈ Ici 0, x T ∉ superlevelThickening h η) := by
  let E2 := EuclideanSpace ℝ (Fin 2)
  let e₀ : E2 := EuclideanSpace.single 0 1
  let e₁ : E2 := EuclideanSpace.single 1 1
  let h : E2 → ℝ := fun y ↦ -(innerSL ℝ e₀ y)
  let v : E2 → E2 := fun y ↦
    (-θd * innerSL ℝ e₀ y + θd * M * (1 - Real.exp (-(innerSL ℝ e₁ y)))) • e₀ + (2 * θd) • e₁
  let x : ℝ → E2 := fun t ↦ (M * (1 - Real.exp (-θd * t)) ^ 2) • e₀ + (2 * θd * t) • e₁
  have hsingle : ∀ i j : Fin 2, innerSL ℝ (EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single j 1) = if i = j then 1 else 0 := fun i j ↦ by
    rw [innerSL_apply_apply, EuclideanSpace.inner_single_right]; simp [eq_comm]
  have ⟨he₀_inner, he₁_inner, he₀_e₁, he₁_e₀⟩ :
      innerSL ℝ e₀ e₀ = 1 ∧ innerSL ℝ e₁ e₁ = 1 ∧ innerSL ℝ e₀ e₁ = 0 ∧ innerSL ℝ e₁ e₀ = 0 :=
    ⟨hsingle 0 0, hsingle 1 1, hsingle 0 1, hsingle 1 0⟩
  have hfderiv : ∀ y : E2, fderiv ℝ h y = -(innerSL ℝ e₀) :=
    fun _ ↦ (-(innerSL ℝ e₀)).hasFDerivAt.fderiv
  have hslope : ∀ y : E2,
      fderiv ℝ h y (v y) = -θd * (h y + M) + θd * M * Real.exp (-(innerSL ℝ e₁ y)) := fun y ↦ by
    rw [hfderiv]; dsimp only [v, h]
    simp only [neg_apply, map_add, map_smul, smul_eq_mul, he₀_inner, he₀_e₁]
    ring
  have hx0 : x 0 = 0 := by simp [x]
  have hsol : IsForwardODESolutionIciOn (fun _ y ↦ v y) univ (x 0) x :=
    ⟨(((continuous_const.mul ((continuous_const.sub
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).pow 2)).smul
        continuous_const).add ((continuous_const.mul continuous_id).smul
        continuous_const)).continuousOn, rfl, fun _ _ ↦ mem_univ _, fun t _ ↦ by
      have hexp_d : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-θd * s))
          (θd * Real.exp (-θd * t)) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ -θd * s) (-θd) t := by
          simpa using (hasDerivAt_id t).const_mul (-θd)
        convert h1.exp.const_sub 1 using 1
        ring
      have hsc0 : HasDerivAt (fun s : ℝ ↦ M * (1 - Real.exp (-θd * s)) ^ 2)
          (M * (2 * (1 - Real.exp (-θd * t)) * (θd * Real.exp (-θd * t)))) t := by
        convert (hexp_d.pow 2).const_mul M using 1
        ring
      have hvec : (M * (2 * (1 - Real.exp (-θd * t)) * (θd * Real.exp (-θd * t)))) • e₀ +
          (2 * θd) • e₁ = v (x t) := by
        dsimp only [v, x]
        simp only [map_add, map_smul, smul_eq_mul, he₀_inner, he₁_inner, he₀_e₁, he₁_e₀,
          mul_one, mul_zero, zero_add, add_zero]
        congr 2
        rw [show Real.exp (-(2 * θd * t)) = Real.exp (-θd * t) ^ 2 by
          rw [← Real.exp_nat_mul]; congr 1; ring]
        ring
      dsimp only
      rw [← hvec]
      exact ((hsc0.smul_const e₀).add
        ((by simpa using (hasDerivAt_id t).const_mul (2 * θd) :
          HasDerivAt (fun s : ℝ ↦ 2 * θd * s) (2 * θd) t).smul_const e₁)).hasDerivWithinAt⟩
  have hdiff : ∀ y : E2, DifferentiableAt ℝ h y := fun _ ↦ (-(innerSL ℝ e₀)).differentiableAt
  have hband : ∀ y : E2, h y ≤ -M → 0 ≤ fderiv ℝ h y (v y) := fun y hy ↦ by
    rw [hslope]
    have h1 : 0 ≤ -θd * (h y + M) := mul_nonneg_of_nonpos_of_nonpos
      (neg_nonpos.mpr hθd.le) (by linarith)
    linarith [mul_pos (mul_pos hθd hM) (Real.exp_pos (-(innerSL ℝ e₁ y)))]
  have hin_M : ∀ t ∈ Ici 0, x t ∈ superlevelThickening h M := by
    have hcomp := isForwardInvariant_superlevel_of_sublevel_comparison_ici
      (fun z _ ↦ hdiff z) hsol
      (c := -M) (m := -M - 1) (P := fun _ ↦ True) (by linarith)
      (by rw [hx0]; simp [h]; linarith)
      (fun _ _ _ _ _ ↦ Filter.mem_of_superset self_mem_nhdsWithin fun _ hs ↦ ⟨hs, trivial⟩)
      (fun t _ _ _ hle _ ↦ hband (x t) hle)
    intro t ht
    rw [mem_superlevelThickening_iff]
    linarith [hcomp t ht]
  refine ⟨v, h, x, hdiff, hband, by rw [hx0, mem_superlevelZeroSet_iff]; simp [h], hsol, hin_M,
    fun η hη ↦ ?_⟩
  rcases lt_or_ge η 0 with hη_neg | hη_nn
  · exact ⟨0, le_rfl, by rw [mem_superlevelThickening_iff, not_le, hx0]; simp [h, hη_neg]⟩
  · let T : ℝ := max 0 ((Real.log ((2 * M) / (M - η)) + 1) / θd)
    refine ⟨T, le_max_left _ _, ?_⟩
    rw [mem_superlevelThickening_iff, not_le]
    have hmul : Real.log ((2 * M) / (M - η)) + 1 ≤ θd * T := by
      linarith [(div_le_iff₀ hθd).mp (le_max_right 0 ((Real.log ((2 * M) / (M - η)) + 1) / θd))]
    have hexp : Real.exp (-θd * T) < (M - η) / (2 * M) := by
      have hlog : Real.log ((M - η) / (2 * M)) = -Real.log ((2 * M) / (M - η)) := by
        rw [← Real.log_inv, inv_div]
      rw [← Real.exp_log (div_pos (sub_pos.mpr hη) (by positivity))]
      exact Real.exp_lt_exp.mpr (by linarith : -θd * T < Real.log ((M - η) / (2 * M)))
    have hmul_M : 2 * M * Real.exp (-θd * T) < M - η := by
      simpa only [mul_div_cancel₀ _ (by positivity : (2 * M) ≠ 0)] using
        mul_lt_mul_of_pos_left hexp (by positivity : 0 < 2 * M)
    have hhT : h (x T) = -(M * (1 - Real.exp (-θd * T)) ^ 2) := by
      dsimp only [h, x]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, he₀_inner, he₀_e₁]
      ring
    linarith [mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (Real.exp (-θd * T))] :
      1 - 2 * Real.exp (-θd * T) ≤ (1 - Real.exp (-θd * T)) ^ 2) hM.le]

end PlanarWitnesses

end ODE


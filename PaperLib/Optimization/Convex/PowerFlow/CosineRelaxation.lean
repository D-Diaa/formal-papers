module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Pi-Equivalent AC Branch Flows, Quadratic Cosine Envelopes, and Linearized Power Flow

Foundations for steady-state alternating-current (AC) transmission and distribution branch flows in
the standard Π-equivalent circuit model, the Coffrin--Hijazi--Van Hentenryck convex quadratic
cosine relaxation, first-order Taylor linearized power-flow (LPAC) approximations around the flat
voltage profile `(1, 1, 0)`, and decoupled linearized branch-flow approximations:

- Exact sending-end active and reactive power flows `PaperLib.Optimization.acBranchActiveFlow` and
  `PaperLib.Optimization.acBranchReactiveFlow` across a Π-equivalent AC branch with series
  conductance `g`, series susceptance `b`, and total line-charging shunt susceptance `bSh`,
  symmetric two-endpoint active-loss and reactive-demand identities
  (`PaperLib.Optimization.acBranchActiveFlow_add_rev`,
  `PaperLib.Optimization.acBranchReactiveFlow_add_rev`), nonnegativity and zero-loss
  characterization of active branch dissipation (`PaperLib.Optimization.acBranchActiveLoss_nonneg`,
  `PaperLib.Optimization.acBranchActiveLoss_eq_zero_iff`), and flat-voltage and zero-angle
  specializations (§1).
- The Coffrin--Hijazi--Van Hentenryck quadratic cosine secant factor
  `PaperLib.Optimization.cosSecantFactor`, parabolic upper envelope
  `PaperLib.Optimization.cosQuadUpper`, and convex cosine-relaxation predicate
  `PaperLib.Optimization.IsCosineRelaxed`: boundary interpolation at `0` and `±θMax`, strict
  antitonicity `PaperLib.Optimization.strictAntiOn_cosSecantFactor` on `(0, π]`, global soundness
  and strict interiority (`PaperLib.Optimization.cos_le_cosQuadUpper`,
  `PaperLib.Optimization.cos_lt_cosQuadUpper`, `PaperLib.Optimization.isCosineRelaxed_cos`), joint
  convexity `PaperLib.Optimization.convex_isCosineRelaxed`, closed-form evaluation and rational
  enclosure at `θMax = π / 6`, and sharpness of the phase-bound threshold `θMax ≥ π / 6` versus
  `0 < θMax < π / 6` (§2).
- First-order Fréchet Taylor linearization around `(vFrom, vTo, θDiff) = (1, 1, 0)` separating
  fixed-voltage angle terms (`PaperLib.Optimization.acActiveFixedV`,
  `PaperLib.Optimization.acReactiveFixedV`) from voltage-perturbation residuals
  (`PaperLib.Optimization.hasFDerivAt_acBranchActiveFlow_sub_fixedV`,
  `PaperLib.Optimization.hasFDerivAt_acBranchReactiveFlow_sub_fixedV`), deriving the cosine-lifted
  LPAC active and reactive branch-flow equations (`PaperLib.Optimization.lpacActiveFlow`,
  `PaperLib.Optimization.lpacReactiveFlow`), symmetric two-endpoint LPAC loss and reactive-demand
  bounds (`PaperLib.Optimization.lpacActiveLoss_ge`, `PaperLib.Optimization.lpacReactiveDemand_ge`),
  and exact equivalence between fictitious active dissipation and fictitious reactive consumption
  under strict cosine relaxation slack (`PaperLib.Optimization.lpac_fictitious_active_iff_reactive`)
  (§3).
- Decoupled linearized branch-flow approximations (`PaperLib.Optimization.decoupledActiveFlow`,
  `PaperLib.Optimization.decoupledReactiveFlow`) obtained at `cs = 1`, lossless active conservation
  and shunt-only reactive balance, and the complex series impedance-to-admittance inversion bridge
  (`PaperLib.Optimization.seriesConductance`, `PaperLib.Optimization.seriesSusceptance`,
  `PaperLib.Optimization.complex_inv_seriesImpedance`,
  `PaperLib.Optimization.dcLoss_sub_conductanceLoss_eq`) (§4).
- Concrete resistive-inductive AC-exact, strict-interior LPAC fictitious-loss, nonconvex exact
  cosine graph, and domain-sharpness counterexamples (non-vacuity witnesses are verified as
  `private` theorems) (§5).

## Main declarations

- `PaperLib.Optimization.acBranchActiveFlow`, `PaperLib.Optimization.acBranchReactiveFlow`,
  `PaperLib.Optimization.acBranchActiveFlow_add_rev`,
  `PaperLib.Optimization.acBranchActiveLoss_nonneg`,
  `PaperLib.Optimization.acBranchActiveLoss_eq_zero_iff`,
  `PaperLib.Optimization.acBranchReactiveFlow_add_rev`.
- `PaperLib.Optimization.cosSecantFactor`, `PaperLib.Optimization.cosQuadUpper`,
  `PaperLib.Optimization.IsCosineRelaxed`, `PaperLib.Optimization.strictAntiOn_cosSecantFactor`,
  `PaperLib.Optimization.cos_le_cosQuadUpper`, `PaperLib.Optimization.cos_lt_cosQuadUpper`,
  `PaperLib.Optimization.isCosineRelaxed_cos`, `PaperLib.Optimization.convex_isCosineRelaxed`,
  `PaperLib.Optimization.two_mul_cosSecantFactor_pi_div_six_lt`,
  `PaperLib.Optimization.two_mul_cosSecantFactor_pi_div_six_gt`,
  `PaperLib.Optimization.two_mul_cosSecantFactor_lt_of_ge_pi_div_six`,
  `PaperLib.Optimization.exists_two_mul_cosSecantFactor_gt_in_Ioo_pi_div_six`.
- `PaperLib.Optimization.acActiveFixedV`, `PaperLib.Optimization.acReactiveFixedV`,
  `PaperLib.Optimization.lpacActiveFlow`, `PaperLib.Optimization.lpacReactiveFlow`,
  `PaperLib.Optimization.hasFDerivAt_acBranchActiveFlow_sub_fixedV`,
  `PaperLib.Optimization.hasFDerivAt_acBranchReactiveFlow_sub_fixedV`,
  `PaperLib.Optimization.lpacActiveFlow_add_rev`, `PaperLib.Optimization.lpacActiveLoss_ge`,
  `PaperLib.Optimization.lpacReactiveFlow_add_rev`, `PaperLib.Optimization.lpacReactiveDemand_ge`,
  `PaperLib.Optimization.lpac_fictitious_active_iff_reactive`.
- `PaperLib.Optimization.decoupledActiveFlow`, `PaperLib.Optimization.decoupledReactiveFlow`,
  `PaperLib.Optimization.seriesConductance`, `PaperLib.Optimization.seriesSusceptance`,
  `PaperLib.Optimization.complex_inv_seriesImpedance`,
  `PaperLib.Optimization.dcLoss_sub_conductanceLoss_eq`.
- `PaperLib.Optimization.not_convex_exact_cosine_graph`,
  `PaperLib.Optimization.not_cos_le_cosQuadUpper_three_pi`,
  `PaperLib.Optimization.not_cos_le_cosQuadUpper_outside_bound`.
-/

public section

namespace PaperLib.Optimization

/-! ### 1. Exact Π-Equivalent AC Branch Flows and Symmetric Loss Identities -/

section ACBranchFlow

/-- Exact sending-end active power flow across a Π-equivalent AC branch with series conductance
`g`, series susceptance `b`, sending-end voltage magnitude `vFrom`, receiving-end voltage magnitude
`vTo`, and voltage phase-angle difference `θDiff = θFrom - θTo`. -/
noncomputable def acBranchActiveFlow (g b vFrom vTo θDiff : ℝ) : ℝ :=
  g * vFrom ^ 2 - vFrom * vTo * g * Real.cos θDiff - vFrom * vTo * b * Real.sin θDiff

theorem acBranchActiveFlow_def (g b vFrom vTo θDiff : ℝ) :
    acBranchActiveFlow g b vFrom vTo θDiff =
      g * vFrom ^ 2 - vFrom * vTo * g * Real.cos θDiff - vFrom * vTo * b * Real.sin θDiff := by rfl

/-- Exact sending-end reactive power flow across a Π-equivalent AC branch with series conductance
`g`, series susceptance `b`, total shunt charging susceptance `bSh`, sending-end voltage magnitude
`vFrom`, receiving-end voltage magnitude `vTo`, and phase-angle difference `θDiff = θFrom - θTo`. -/
noncomputable def acBranchReactiveFlow (g b bSh vFrom vTo θDiff : ℝ) : ℝ :=
  -(b + bSh / 2) * vFrom ^ 2 - vFrom * vTo * g * Real.sin θDiff +
    vFrom * vTo * b * Real.cos θDiff

theorem acBranchReactiveFlow_def (g b bSh vFrom vTo θDiff : ℝ) :
    acBranchReactiveFlow g b bSh vFrom vTo θDiff =
      -(b + bSh / 2) * vFrom ^ 2 - vFrom * vTo * g * Real.sin θDiff +
        vFrom * vTo * b * Real.cos θDiff := by rfl

/-- At zero phase-angle difference (`θDiff = 0`), the AC active branch flow reduces to
`g * vFrom * (vFrom - vTo)`. -/
@[simp, grind =] theorem acBranchActiveFlow_zero_angle (g b vFrom vTo : ℝ) :
    acBranchActiveFlow g b vFrom vTo 0 = g * vFrom * (vFrom - vTo) := by
  rw [acBranchActiveFlow_def, Real.cos_zero, Real.sin_zero]; ring

/-- At flat unit voltage magnitudes (`vFrom = 1`, `vTo = 1`), the AC active branch flow reduces to
`g * (1 - Real.cos θDiff) - b * Real.sin θDiff`. -/
@[simp, grind =] theorem acBranchActiveFlow_flat_voltage (g b θDiff : ℝ) :
    acBranchActiveFlow g b 1 1 θDiff = g * (1 - Real.cos θDiff) - b * Real.sin θDiff := by
  rw [acBranchActiveFlow_def]; ring

/-- At zero sending-end voltage (`vFrom = 0`), sending-end AC active power flow vanishes. -/
@[simp] theorem acBranchActiveFlow_zero_vFrom (g b vTo θDiff : ℝ) :
    acBranchActiveFlow g b 0 vTo θDiff = 0 := by rw [acBranchActiveFlow_def]; ring

/-- At zero phase-angle difference (`θDiff = 0`), the AC reactive branch flow reduces to
`-(bSh / 2) * vFrom ^ 2 - b * vFrom * (vFrom - vTo)`. -/
@[simp, grind =] theorem acBranchReactiveFlow_zero_angle (g b bSh vFrom vTo : ℝ) :
    acBranchReactiveFlow g b bSh vFrom vTo 0 =
      -(bSh / 2) * vFrom ^ 2 - b * vFrom * (vFrom - vTo) := by
  rw [acBranchReactiveFlow_def, Real.cos_zero, Real.sin_zero]; ring

/-- At flat unit voltage magnitudes (`vFrom = 1`, `vTo = 1`), the AC reactive branch flow reduces
to `-(bSh / 2) - b * (1 - Real.cos θDiff) - g * Real.sin θDiff`. -/
@[simp, grind =] theorem acBranchReactiveFlow_flat_voltage (g b bSh θDiff : ℝ) :
    acBranchReactiveFlow g b bSh 1 1 θDiff =
      -(bSh / 2) - b * (1 - Real.cos θDiff) - g * Real.sin θDiff := by
  rw [acBranchReactiveFlow_def]; ring

/-- At zero sending-end voltage (`vFrom = 0`), sending-end AC reactive power flow vanishes. -/
@[simp] theorem acBranchReactiveFlow_zero_vFrom (g b bSh vTo θDiff : ℝ) :
    acBranchReactiveFlow g b bSh 0 vTo θDiff = 0 := by rw [acBranchReactiveFlow_def]; ring

/-- **Symmetric two-endpoint AC active branch loss identity** (sum-of-squares form): summing
forward and reverse sending-end active flows cancels the susceptance term and yields
`g * ((vFrom - vTo) ^ 2 + 2 * vFrom * vTo * (1 - Real.cos θDiff))`. -/
theorem acBranchActiveFlow_add_rev (g b vFrom vTo θDiff : ℝ) :
    acBranchActiveFlow g b vFrom vTo θDiff + acBranchActiveFlow g b vTo vFrom (-θDiff) =
      g * ((vFrom - vTo) ^ 2 + 2 * vFrom * vTo * (1 - Real.cos θDiff)) := by
  rw [acBranchActiveFlow_def, acBranchActiveFlow_def, Real.cos_neg, Real.sin_neg]; ring

/-- **Symmetric two-endpoint AC active branch loss identity** (law-of-cosines form): summing
forward and reverse sending-end active flows equals
`g * (vFrom ^ 2 + vTo ^ 2 - 2 * vFrom * vTo * Real.cos θDiff)`. -/
theorem acBranchActiveFlow_add_rev_eq_law_of_cosines (g b vFrom vTo θDiff : ℝ) :
    acBranchActiveFlow g b vFrom vTo θDiff + acBranchActiveFlow g b vTo vFrom (-θDiff) =
      g * (vFrom ^ 2 + vTo ^ 2 - 2 * vFrom * vTo * Real.cos θDiff) := by
  rw [acBranchActiveFlow_add_rev]; ring

/-- **Nonnegativity of AC active branch dissipation**: for `0 ≤ g`, the net active power dissipated
across the branch is nonnegative (in particular whenever `0 ≤ vFrom` and `0 ≤ vTo`). -/
theorem acBranchActiveLoss_nonneg {g : ℝ} (b vFrom vTo θDiff : ℝ) (hg : 0 ≤ g) :
    0 ≤ acBranchActiveFlow g b vFrom vTo θDiff + acBranchActiveFlow g b vTo vFrom (-θDiff) := by
  rw [acBranchActiveFlow_add_rev_eq_law_of_cosines]
  refine mul_nonneg hg ?_
  rcases le_or_gt 0 (vFrom * vTo) with hvv | hvv
  · nlinarith [Real.cos_le_one θDiff, sq_nonneg (vFrom - vTo)]
  · nlinarith [Real.neg_one_le_cos θDiff, sq_nonneg (vFrom + vTo)]

private lemma cos_eq_one_iff_eq_zero_of_abs_le_pi {θ : ℝ} (hθ : |θ| ≤ Real.pi) :
    Real.cos θ = 1 ↔ θ = 0 := by
  refine ⟨fun hcos ↦ ?_, fun h0 ↦ by rw [h0, Real.cos_zero]⟩
  have hsq : Real.sin (θ / 2) ^ 2 = 0 := by
    have h2 := Real.cos_two_mul (θ / 2)
    have hsc := Real.sin_sq_add_cos_sq (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h2; linarith
  have hsin0 : Real.sin (θ / 2) = 0 := sq_eq_zero_iff.mp hsq
  by_contra hne
  have habs_pos : 0 < |θ / 2| := abs_pos.mpr (div_ne_zero hne two_ne_zero)
  have habs_le : |θ / 2| ≤ Real.pi / 2 := by
    rw [abs_div, abs_of_pos (zero_lt_two' ℝ)]
    exact div_le_div_of_nonneg_right hθ zero_le_two
  have hsin_pos : 0 < Real.sin |θ / 2| :=
    Real.sin_pos_of_pos_of_lt_pi habs_pos (by linarith [Real.pi_pos])
  rcases le_or_gt 0 (θ / 2) with hpos | hneg
  · rw [abs_of_nonneg hpos, hsin0] at hsin_pos; exact lt_irrefl 0 hsin_pos
  · rw [abs_of_neg hneg, Real.sin_neg, hsin0, neg_zero] at hsin_pos; exact lt_irrefl 0 hsin_pos

/-- **Zero-loss characterization for Π-equivalent AC branches**: when `0 < g`, `0 < vFrom`,
`0 < vTo`, and `|θDiff| ≤ π`, net active branch loss vanishes if and only if voltage magnitudes
match (`vFrom = vTo`) and the phase-angle difference vanishes (`θDiff = 0`). -/
theorem acBranchActiveLoss_eq_zero_iff {g b vFrom vTo θDiff : ℝ}
    (hg : 0 < g) (hvFrom : 0 < vFrom) (hvTo : 0 < vTo) (hθ : |θDiff| ≤ Real.pi) :
    acBranchActiveFlow g b vFrom vTo θDiff + acBranchActiveFlow g b vTo vFrom (-θDiff) = 0 ↔
      vFrom = vTo ∧ θDiff = 0 := by
  rw [acBranchActiveFlow_add_rev, mul_eq_zero]
  refine ⟨fun h ↦ ?_, fun ⟨hv, hθ0⟩ ↦ Or.inr (by rw [hv, hθ0, Real.cos_zero]; ring)⟩
  rcases h with rfl | hsum
  · exact absurd rfl hg.ne'
  · have hvv : 0 < 2 * vFrom * vTo := by positivity
    have hcos_le : 0 ≤ 1 - Real.cos θDiff := sub_nonneg.mpr (Real.cos_le_one θDiff)
    have h2 : 0 ≤ 2 * vFrom * vTo * (1 - Real.cos θDiff) := mul_nonneg hvv.le hcos_le
    have hsq0 : (vFrom - vTo) ^ 2 = 0 := by nlinarith [sq_nonneg (vFrom - vTo)]
    have hcos0 : 1 - Real.cos θDiff = 0 :=
      (mul_eq_zero.mp (by linarith : 2 * vFrom * vTo * (1 - Real.cos θDiff) = 0)).resolve_left
        hvv.ne'
    exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0),
      (cos_eq_one_iff_eq_zero_of_abs_le_pi hθ).mp (by linarith)⟩

/-- **Symmetric two-endpoint AC reactive power balance**: summing forward and reverse sending-end
reactive flows decomposes into capacitive shunt charging `-(bSh / 2) * (vFrom ^ 2 + vTo ^ 2)` and
series reactive absorption `-b * ((vFrom - vTo) ^ 2 + 2 * vFrom * vTo * (1 - Real.cos θDiff))`. -/
theorem acBranchReactiveFlow_add_rev (g b bSh vFrom vTo θDiff : ℝ) :
    acBranchReactiveFlow g b bSh vFrom vTo θDiff +
        acBranchReactiveFlow g b bSh vTo vFrom (-θDiff) =
      -(bSh / 2) * (vFrom ^ 2 + vTo ^ 2) -
        b * ((vFrom - vTo) ^ 2 + 2 * vFrom * vTo * (1 - Real.cos θDiff)) := by
  rw [acBranchReactiveFlow_def, acBranchReactiveFlow_def, Real.cos_neg, Real.sin_neg]; ring

end ACBranchFlow

/-! ### 2. Coffrin--Hijazi--Van Hentenryck Quadratic Cosine Envelope -/

section CosineEnvelope

/-- Quadratic cosine secant factor `(1 - cos θMax) / θMax ^ 2` governing the parabolic upper
envelope of `cos θ` on `[-θMax, θMax]`. At `θMax = 0`, Lean's division convention sets this value to
`0`, preserving nonnegativity everywhere on `ℝ`. -/
noncomputable def cosSecantFactor (θMax : ℝ) : ℝ := (1 - Real.cos θMax) / θMax ^ 2

theorem cosSecantFactor_def (θMax : ℝ) :
    cosSecantFactor θMax = (1 - Real.cos θMax) / θMax ^ 2 := by rfl

/-- At `θMax = 0`, `cosSecantFactor 0 = 0`. -/
@[simp, grind =] theorem cosSecantFactor_zero : cosSecantFactor 0 = 0 := by
  simp [cosSecantFactor_def]

/-- Evenness of `cosSecantFactor`. -/
@[simp, grind =] theorem cosSecantFactor_neg (θMax : ℝ) :
    cosSecantFactor (-θMax) = cosSecantFactor θMax := by
  rw [cosSecantFactor_def, cosSecantFactor_def, Real.cos_neg, neg_sq]

/-- Evenness of `cosSecantFactor` under absolute value. -/
@[simp] theorem cosSecantFactor_abs (θMax : ℝ) :
    cosSecantFactor |θMax| = cosSecantFactor θMax := by
  rcases abs_cases θMax with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]
  · rw [h, cosSecantFactor_neg]

/-- Global nonnegativity of `cosSecantFactor θMax` for every `θMax : ℝ`. -/
theorem cosSecantFactor_nonneg (θMax : ℝ) : 0 ≤ cosSecantFactor θMax :=
  div_nonneg (sub_nonneg.mpr (Real.cos_le_one θMax)) (sq_nonneg θMax)

private lemma one_sub_cos_eq_two_mul_sin_half_sq (x : ℝ) :
    1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
  have h2 := Real.cos_two_mul (x / 2)
  have hsc := Real.sin_sq_add_cos_sq (x / 2)
  rw [show 2 * (x / 2) = x by ring] at h2; linarith

/-- Half-angle squared-sinc representation of `cosSecantFactor` away from zero. -/
theorem cosSecantFactor_eq_half_mul_sinc_sq {x : ℝ} (hx : x ≠ 0) :
    cosSecantFactor x = (1 / 2) * (Real.sin (x / 2) / (x / 2)) ^ 2 := by
  rw [cosSecantFactor_def, one_sub_cos_eq_two_mul_sin_half_sq]; field_simp [hx]

/-- Strict positivity of `cosSecantFactor θMax` on `(0, 2π)`. -/
theorem cosSecantFactor_pos {θMax : ℝ} (hpos : 0 < θMax) (hlt : θMax < 2 * Real.pi) :
    0 < cosSecantFactor θMax := by
  rw [cosSecantFactor_def, one_sub_cos_eq_two_mul_sin_half_sq]
  have hsin : 0 < Real.sin (θMax / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  positivity

/-- Strict upper bound `cosSecantFactor θMax < 1 / 2` for every nonzero `θMax : ℝ`, reflecting the
concavity gap below the second-order Taylor curvature `1 / 2` of `cos` at `0`. -/
theorem cosSecantFactor_lt_half {θMax : ℝ} (hθ : θMax ≠ 0) : cosSecantFactor θMax < 1 / 2 := by
  rw [cosSecantFactor_def, div_lt_iff₀ (sq_pos_of_ne_zero hθ)]
  linarith [Real.one_sub_sq_div_two_lt_cos hθ]

/-- Weak upper bound `cosSecantFactor θMax ≤ 1 / 2` for every `θMax : ℝ`. -/
theorem cosSecantFactor_le_half (θMax : ℝ) : cosSecantFactor θMax ≤ 1 / 2 := by
  rcases eq_or_ne θMax 0 with rfl | hθ
  · rw [cosSecantFactor_zero]; norm_num
  · exact (cosSecantFactor_lt_half hθ).le

/-- Coffrin--Hijazi--Van Hentenryck quadratic upper-envelope function
`1 - ((1 - cos θMax) / θMax ^ 2) * θ ^ 2` for `cos θ` on `[-θMax, θMax]`. -/
noncomputable def cosQuadUpper (θMax θ : ℝ) : ℝ := 1 - cosSecantFactor θMax * θ ^ 2

theorem cosQuadUpper_def (θMax θ : ℝ) :
    cosQuadUpper θMax θ = 1 - cosSecantFactor θMax * θ ^ 2 := by rfl

/-- Evenness of `cosQuadUpper` in the phase angle `θ`. -/
@[simp, grind =] theorem cosQuadUpper_neg_right (θMax θ : ℝ) :
    cosQuadUpper θMax (-θ) = cosQuadUpper θMax θ := by
  rw [cosQuadUpper_def, cosQuadUpper_def, neg_sq]

/-- Evenness of `cosQuadUpper` in the phase bound `θMax`. -/
@[simp, grind =] theorem cosQuadUpper_neg_left (θMax θ : ℝ) :
    cosQuadUpper (-θMax) θ = cosQuadUpper θMax θ := by
  rw [cosQuadUpper_def, cosQuadUpper_def, cosSecantFactor_neg]

/-- Exactness of `cosQuadUpper` at `θ = 0`: `cosQuadUpper θMax 0 = 1 = cos 0`. -/
@[simp, grind =] theorem cosQuadUpper_zero (θMax : ℝ) : cosQuadUpper θMax 0 = 1 := by
  simp [cosQuadUpper_def]

/-- Exactness of `cosQuadUpper` at the positive boundary `θ = θMax` (`θMax ≠ 0`). -/
theorem cosQuadUpper_self {θMax : ℝ} (hθ : θMax ≠ 0) :
    cosQuadUpper θMax θMax = Real.cos θMax := by
  rw [cosQuadUpper_def, cosSecantFactor_def, div_mul_cancel₀ _ (pow_ne_zero 2 hθ)]; ring

/-- Exactness of `cosQuadUpper` at the negative boundary `θ = -θMax` (`θMax ≠ 0`). -/
theorem cosQuadUpper_neg_self {θMax : ℝ} (hθ : θMax ≠ 0) :
    cosQuadUpper θMax (-θMax) = Real.cos θMax := by
  rw [cosQuadUpper_neg_right, cosQuadUpper_self hθ]

/-- Every value of `cosQuadUpper θMax θ` is bounded above by `1`. -/
theorem cosQuadUpper_le_one (θMax θ : ℝ) : cosQuadUpper θMax θ ≤ 1 := by
  rw [cosQuadUpper_def]; linarith [mul_nonneg (cosSecantFactor_nonneg θMax) (sq_nonneg θ)]

/-- Convex quadratic relaxation predicate `IsCosineRelaxed θMax θ cs` for the lifted cosine variable
`cs` approximating `cos θ` on `[-θMax, θMax]`: `cos θMax ≤ cs ≤ 1` and `cs ≤ cosQuadUpper θMax θ`.
-/
def IsCosineRelaxed (θMax θ cs : ℝ) : Prop :=
  Real.cos θMax ≤ cs ∧ cs ≤ 1 ∧ cs ≤ cosQuadUpper θMax θ

theorem isCosineRelaxed_def (θMax θ cs : ℝ) :
    IsCosineRelaxed θMax θ cs = (Real.cos θMax ≤ cs ∧ cs ≤ 1 ∧ cs ≤ cosQuadUpper θMax θ) := by rfl

@[grind =] theorem isCosineRelaxed_iff (θMax θ cs : ℝ) :
    IsCosineRelaxed θMax θ cs ↔ Real.cos θMax ≤ cs ∧ cs ≤ 1 ∧ cs ≤ cosQuadUpper θMax θ := by rfl

private lemma sin_sub_mul_cos_pos {u : ℝ} (hu0 : 0 < u) (hupi : u < Real.pi / 2) :
    0 < Real.sin u - u * Real.cos u := by
  let φ : ℝ → ℝ := fun t ↦ Real.sin t - t * Real.cos t
  have hderiv : ∀ t, HasDerivAt φ (t * Real.sin t) t := fun t ↦ by
    have hmul : HasDerivAt (fun s ↦ s * Real.cos s) (1 * Real.cos t + t * (-Real.sin t)) t :=
      (hasDerivAt_id t).mul (Real.hasDerivAt_cos t)
    convert (Real.hasDerivAt_sin t).sub hmul using 1; ring
  have hmono : StrictMonoOn φ (Set.Icc 0 u) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 u)
      (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt) fun t ht ↦ ?_
    rw [interior_Icc] at ht; rw [(hderiv t).deriv]
    exact mul_pos ht.1 (Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, Real.pi_pos]))
  simpa [φ] using hmono ⟨le_rfl, hu0.le⟩ ⟨hu0.le, le_rfl⟩ hu0

private lemma strictAntiOn_sinc_Ioc :
    StrictAntiOn (fun u ↦ Real.sin u / u) (Set.Ioc 0 (Real.pi / 2)) := by
  let g : ℝ → ℝ := fun u ↦ Real.sin u / u
  have hcont : ContinuousOn g (Set.Ioc 0 (Real.pi / 2)) :=
    Real.continuous_sin.continuousOn.div continuousOn_id fun u hu ↦ hu.1.ne'
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 (Real.pi / 2)) hcont fun u hu ↦ ?_
  rw [interior_Ioc] at hu
  have hdg : HasDerivAt g ((Real.cos u * u - Real.sin u * 1) / u ^ 2) u :=
    (Real.hasDerivAt_sin u).div (hasDerivAt_id u) hu.1.ne'
  rw [hdg.deriv]
  exact div_neg_of_neg_of_pos (by linarith [sin_sub_mul_cos_pos hu.1 hu.2]) (sq_pos_of_pos hu.1)

/-- **Strict antitonicity of `cosSecantFactor` on `(0, π]`**: as the phase-angle bound `θMax`
widens across `(0, π]`, the secant curvature `(1 - cos θMax) / θMax ^ 2` strictly decreases. -/
theorem strictAntiOn_cosSecantFactor :
    StrictAntiOn cosSecantFactor (Set.Ioc 0 Real.pi) := by
  intro x hx y hy hxy
  rw [cosSecantFactor_eq_half_mul_sinc_sq hx.1.ne', cosSecantFactor_eq_half_mul_sinc_sq hy.1.ne']
  have hx2 : x / 2 ∈ Set.Ioc 0 (Real.pi / 2) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hy2 : y / 2 ∈ Set.Ioc 0 (Real.pi / 2) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hlt : Real.sin (y / 2) / (y / 2) < Real.sin (x / 2) / (x / 2) :=
    strictAntiOn_sinc_Ioc hx2 hy2 (by linarith)
  have hy_nonneg : 0 ≤ Real.sin (y / 2) / (y / 2) := by
    refine div_nonneg ?_ hy2.1.le
    exact Real.sin_nonneg_of_nonneg_of_le_pi hy2.1.le (by linarith [hy.2, Real.pi_pos])
  have hsq : (Real.sin (y / 2) / (y / 2)) ^ 2 < (Real.sin (x / 2) / (x / 2)) ^ 2 :=
    pow_lt_pow_left₀ hlt hy_nonneg two_ne_zero
  linarith

/-- Strict antitonicity of the doubled secant factor `2 * cosSecantFactor θMax` on `(0, π]`. -/
theorem strictAntiOn_two_mul_cosSecantFactor :
    StrictAntiOn (fun θMax ↦ 2 * cosSecantFactor θMax) (Set.Ioc 0 Real.pi) :=
  fun _ hx _ hy hxy ↦ mul_lt_mul_of_pos_left (strictAntiOn_cosSecantFactor hx hy hxy) zero_lt_two

/-- **Soundness of the quadratic cosine upper envelope**: for `0 < θMax ≤ π` and `|θ| ≤ θMax`,
`cos θ ≤ cosQuadUpper θMax θ`. -/
theorem cos_le_cosQuadUpper {θMax θ : ℝ} (hpos : 0 < θMax) (hle : θMax ≤ Real.pi)
    (hθ : |θ| ≤ θMax) : Real.cos θ ≤ cosQuadUpper θMax θ := by
  rcases eq_or_ne θ 0 with rfl | hne
  · rw [Real.cos_zero, cosQuadUpper_zero]
  · have habs_mem : |θ| ∈ Set.Ioc 0 Real.pi := ⟨abs_pos.mpr hne, hθ.trans hle⟩
    have hmax_mem : θMax ∈ Set.Ioc 0 Real.pi := ⟨hpos, hle⟩
    have hsec : cosSecantFactor θMax ≤ cosSecantFactor |θ| :=
      strictAntiOn_cosSecantFactor.antitoneOn habs_mem hmax_mem hθ
    rw [cosSecantFactor_abs, cosSecantFactor_def (θMax := θ),
      le_div_iff₀ (sq_pos_of_ne_zero hne)] at hsec
    rw [cosQuadUpper_def]; linarith

/-- **Strict interiority of the quadratic cosine upper envelope**: for `θMax ≤ π` and
`0 < |θ| < θMax`, `cos θ < cosQuadUpper θMax θ`. -/
theorem cos_lt_cosQuadUpper {θMax θ : ℝ} (hle : θMax ≤ Real.pi) (hθpos : 0 < |θ|)
    (hθlt : |θ| < θMax) : Real.cos θ < cosQuadUpper θMax θ := by
  have hne : θ ≠ 0 := abs_pos.mp hθpos
  have habs_mem : |θ| ∈ Set.Ioc 0 Real.pi := ⟨hθpos, hθlt.le.trans hle⟩
  have hmax_mem : θMax ∈ Set.Ioc 0 Real.pi := ⟨hθpos.trans hθlt, hle⟩
  have hsec : cosSecantFactor θMax < cosSecantFactor |θ| :=
    strictAntiOn_cosSecantFactor habs_mem hmax_mem hθlt
  rw [cosSecantFactor_abs, cosSecantFactor_def (θMax := θ),
    lt_div_iff₀ (sq_pos_of_ne_zero hne)] at hsec
  rw [cosQuadUpper_def]; linarith

/-- Lower bound `cos θMax ≤ cos θ` whenever `θMax ≤ π` and `|θ| ≤ θMax`. -/
theorem cos_le_cos_of_abs_le {θMax θ : ℝ} (hle : θMax ≤ Real.pi) (hθ : |θ| ≤ θMax) :
    Real.cos θMax ≤ Real.cos θ := by
  rw [← Real.cos_abs θ]
  exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg θ, hθ.trans hle⟩
    ⟨(abs_nonneg θ).trans hθ, hle⟩ hθ

/-- **Exact soundness of `IsCosineRelaxed`**: for every `0 < θMax ≤ π` and `|θ| ≤ θMax`, the true
cosine pair `(θ, cos θ)` satisfies `IsCosineRelaxed θMax θ (cos θ)`. -/
theorem isCosineRelaxed_cos {θMax θ : ℝ} (hpos : 0 < θMax) (hle : θMax ≤ Real.pi)
    (hθ : |θ| ≤ θMax) : IsCosineRelaxed θMax θ (Real.cos θ) :=
  ⟨cos_le_cos_of_abs_le hle hθ, Real.cos_le_one θ, cos_le_cosQuadUpper hpos hle hθ⟩

/-- **Joint convexity of the quadratic cosine relaxation set**
`{(θ, cs) : ℝ × ℝ | IsCosineRelaxed θMax θ cs}` for every `θMax : ℝ`. -/
theorem convex_isCosineRelaxed (θMax : ℝ) :
    Convex ℝ {p : ℝ × ℝ | IsCosineRelaxed θMax p.1 p.2} := by
  rintro ⟨θ₁, cs₁⟩ ⟨hlo₁, hhi₁, hq₁⟩ ⟨θ₂, cs₂⟩ ⟨hlo₂, hhi₂, hq₂⟩ a b ha hb hab
  refine ⟨by change Real.cos θMax ≤ a * cs₁ + b * cs₂; nlinarith,
    by change a * cs₁ + b * cs₂ ≤ 1; nlinarith, ?_⟩
  change a * cs₁ + b * cs₂ ≤ 1 - cosSecantFactor θMax * (a * θ₁ + b * θ₂) ^ 2
  rw [cosQuadUpper_def] at hq₁ hq₂
  have hquad : (a * θ₁ + b * θ₂) ^ 2 ≤ a * θ₁ ^ 2 + b * θ₂ ^ 2 := by
    have hdiff : a * θ₁ ^ 2 + b * θ₂ ^ 2 - (a * θ₁ + b * θ₂) ^ 2 =
        a * b * (θ₁ - θ₂) ^ 2 + (1 - (a + b)) * (a * θ₁ ^ 2 + b * θ₂ ^ 2) := by ring
    rw [hab, sub_self, zero_mul, add_zero] at hdiff
    linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (θ₁ - θ₂))]
  have hmul := mul_le_mul_of_nonneg_left hquad (cosSecantFactor_nonneg θMax)
  nlinarith

/-- Closed-form algebraic expression for `2 * cosSecantFactor (π / 6)`. -/
theorem two_mul_cosSecantFactor_pi_div_six :
    2 * cosSecantFactor (Real.pi / 6) = 72 * (1 - Real.sqrt 3 / 2) / Real.pi ^ 2 := by
  rw [cosSecantFactor_def, Real.cos_pi_div_six]
  field_simp [Real.pi_pos.ne']; ring

/-- Tight rational upper bound `2 * cosSecantFactor (π / 6) < 0.9774` at the standard `30°`
transmission phase-angle limit. -/
theorem two_mul_cosSecantFactor_pi_div_six_lt :
    2 * cosSecantFactor (Real.pi / 6) < 9774 / 10000 := by
  rw [two_mul_cosSecantFactor_pi_div_six, div_lt_iff₀ (sq_pos_of_pos Real.pi_pos)]
  have hpi : (3141592 / 1000000 : ℝ) < Real.pi := by
    simpa [show (3.141592 : ℝ) = 3141592 / 1000000 by norm_num] using Real.pi_gt_d6
  have hpisq : (3141592 / 1000000 : ℝ) ^ 2 < Real.pi ^ 2 :=
    pow_lt_pow_left₀ hpi (by norm_num) two_ne_zero
  have hsqrt3 : (17320508 / 10000000 : ℝ) < Real.sqrt 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 17320508 / 10000000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  nlinarith

/-- Tight rational lower bound `0.9770 < 2 * cosSecantFactor (π / 6)` at the standard `30°`
transmission phase-angle limit. -/
theorem two_mul_cosSecantFactor_pi_div_six_gt :
    9770 / 10000 < 2 * cosSecantFactor (Real.pi / 6) := by
  rw [two_mul_cosSecantFactor_pi_div_six, lt_div_iff₀ (sq_pos_of_pos Real.pi_pos)]
  have hpi : Real.pi < 3141593 / 1000000 := by
    simpa [show (3.141593 : ℝ) = 3141593 / 1000000 by norm_num] using Real.pi_lt_d6
  have hpisq : Real.pi ^ 2 < (3141593 / 1000000 : ℝ) ^ 2 :=
    pow_lt_pow_left₀ hpi Real.pi_pos.le two_ne_zero
  have hsqrt3 : Real.sqrt 3 < 17320509 / 10000000 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 17320509 / 10000000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  nlinarith

/-- **Uniform upper bound on `[π / 6, π]`**: for every phase-angle bound `θMax ∈ [π / 6, π]`,
`2 * cosSecantFactor θMax < 0.9774`. -/
theorem two_mul_cosSecantFactor_lt_of_ge_pi_div_six {θMax : ℝ}
    (hlo : Real.pi / 6 ≤ θMax) (hhi : θMax ≤ Real.pi) :
    2 * cosSecantFactor θMax < 9774 / 10000 := by
  have hpi6_mem : Real.pi / 6 ∈ Set.Ioc 0 Real.pi :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  exact (strictAntiOn_two_mul_cosSecantFactor.antitoneOn hpi6_mem
    ⟨hpi6_mem.1.trans_le hlo, hhi⟩ hlo).trans_lt two_mul_cosSecantFactor_pi_div_six_lt

/-- Fourth-order upper bound `cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24` for all `x : ℝ`. -/
theorem cos_le_one_sub_sq_div_two_add_pow_four_div_twenty_four (x : ℝ) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  suffices hnonneg : ∀ t : ℝ, 0 ≤ t → Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 by
    rcases le_total 0 x with hx | hx
    · exact hnonneg x hx
    · simpa [Real.cos_neg, neg_sq, Even.neg_pow (by decide : Even 4)] using
        hnonneg (-x) (neg_nonneg.mpr hx)
  intro t ht
  let f : ℝ → ℝ := fun s ↦ 1 - s ^ 2 / 2 + s ^ 4 / 24 - Real.cos s
  let f' : ℝ → ℝ := fun s ↦ -s + s ^ 3 / 6 + Real.sin s
  have hdf : ∀ s, HasDerivAt f (f' s) s := fun s ↦ by
    have hpow2 := (hasDerivAt_pow 2 s).div_const 2
    have hpow4 := (hasDerivAt_pow 4 s).div_const 24
    convert (((hasDerivAt_const s (1 : ℝ)).sub hpow2).add hpow4).sub (Real.hasDerivAt_cos s) using 1
    simp only [f']; ring
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun s _ ↦ (hdf s).continuousAt.continuousWithinAt) (fun s _ ↦ (hdf s).hasDerivWithinAt)
      (fun s hs ↦ by
        dsimp only [f']
        linarith [Real.sin_ge_sub_cube (interior_Ici (a := (0 : ℝ)) ▸ hs).le])
  have h0t : f 0 ≤ f t := hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht ht
  simp only [f, Real.cos_zero] at h0t; linarith

/-- Lower bound `1 - x ^ 2 / 12 ≤ 2 * cosSecantFactor x` for every nonzero `x : ℝ`. -/
theorem one_sub_sq_div_twelve_le_two_mul_cosSecantFactor {x : ℝ} (hx : x ≠ 0) :
    1 - x ^ 2 / 12 ≤ 2 * cosSecantFactor x := by
  rw [cosSecantFactor_def]
  have hcos := cos_le_one_sub_sq_div_two_add_pow_four_div_twenty_four x
  have hdiv := div_le_div_of_nonneg_right (by linarith : x ^ 2 / 2 - x ^ 4 / 24 ≤ 1 - Real.cos x)
    (sq_nonneg x)
  rw [show (x ^ 2 / 2 - x ^ 4 / 24) / x ^ 2 = (1 - x ^ 2 / 12) / 2 by field_simp [hx]; ring] at hdiv
  linarith

/-- **Failure of the `0.9774` upper bound on `(0, π / 6)`**: as `θMax` shrinks below `π / 6` toward
`0`, `2 * cosSecantFactor θMax` approaches `1` and exceeds `0.9774` (witnessed explicitly at
`θMax = 1 / 10`). -/
theorem exists_two_mul_cosSecantFactor_gt_in_Ioo_pi_div_six :
    ∃ θMax ∈ Set.Ioo 0 (Real.pi / 6), 9774 / 10000 < 2 * cosSecantFactor θMax := by
  refine ⟨1 / 10, ⟨by norm_num, by linarith [Real.pi_gt_three]⟩, ?_⟩
  linarith [one_sub_sq_div_twelve_le_two_mul_cosSecantFactor (by norm_num : (1 / 10 : ℝ) ≠ 0)]

end CosineEnvelope

/-! ### 3. First-Order Taylor / LPAC Linearized Branch Flows and Loss Bounds -/

section LPACFlow

/-- Fixed-unit-voltage AC active power flow `acBranchActiveFlow g b 1 1 θDiff`. -/
noncomputable def acActiveFixedV (g b θDiff : ℝ) : ℝ := acBranchActiveFlow g b 1 1 θDiff

theorem acActiveFixedV_def (g b θDiff : ℝ) :
    acActiveFixedV g b θDiff = acBranchActiveFlow g b 1 1 θDiff := by rfl

@[simp, grind =] theorem acActiveFixedV_apply (g b θDiff : ℝ) :
    acActiveFixedV g b θDiff = g * (1 - Real.cos θDiff) - b * Real.sin θDiff :=
  acBranchActiveFlow_flat_voltage g b θDiff

/-- Fixed-unit-voltage AC reactive power flow `acBranchReactiveFlow g b bSh 1 1 θDiff`. -/
noncomputable def acReactiveFixedV (g b bSh θDiff : ℝ) : ℝ := acBranchReactiveFlow g b bSh 1 1 θDiff

theorem acReactiveFixedV_def (g b bSh θDiff : ℝ) :
    acReactiveFixedV g b bSh θDiff = acBranchReactiveFlow g b bSh 1 1 θDiff := by rfl

@[simp, grind =] theorem acReactiveFixedV_apply (g b bSh θDiff : ℝ) :
    acReactiveFixedV g b bSh θDiff =
      -(bSh / 2) - b * (1 - Real.cos θDiff) - g * Real.sin θDiff :=
  acBranchReactiveFlow_flat_voltage g b bSh θDiff

/-- Coffrin--Van Hentenryck Linear-Programming AC (`LPAC`) sending-end active branch flow with
lifted cosine variable `cs` approximating `cos θDiff` and small-angle sine approximation `θDiff`. -/
def lpacActiveFlow (g b vFrom vTo θDiff cs : ℝ) : ℝ :=
  g * (vFrom - vTo) + g * (1 - cs) - b * θDiff

theorem lpacActiveFlow_def (g b vFrom vTo θDiff cs : ℝ) :
    lpacActiveFlow g b vFrom vTo θDiff cs = g * (vFrom - vTo) + g * (1 - cs) - b * θDiff := by rfl

/-- Coffrin--Van Hentenryck Linear-Programming AC (`LPAC`) sending-end reactive branch flow with
total shunt charging susceptance `bSh` and lifted cosine variable `cs`. -/
noncomputable def lpacReactiveFlow (g b bSh vFrom vTo θDiff cs : ℝ) : ℝ :=
  -(bSh / 2) * (2 * vFrom - 1) - b * (vFrom - vTo) - b * (1 - cs) - g * θDiff

theorem lpacReactiveFlow_def (g b bSh vFrom vTo θDiff cs : ℝ) :
    lpacReactiveFlow g b bSh vFrom vTo θDiff cs =
      -(bSh / 2) * (2 * vFrom - 1) - b * (vFrom - vTo) - b * (1 - cs) - g * θDiff := by rfl

/-- Flat-voltage specialization of `lpacActiveFlow` (`vFrom = 1`, `vTo = 1`). -/
@[simp, grind =] theorem lpacActiveFlow_flat_voltage (g b θDiff cs : ℝ) :
    lpacActiveFlow g b 1 1 θDiff cs = g * (1 - cs) - b * θDiff := by
  rw [lpacActiveFlow_def]; ring

/-- Flat-voltage specialization of `lpacReactiveFlow` (`vFrom = 1`, `vTo = 1`). -/
@[simp, grind =] theorem lpacReactiveFlow_flat_voltage (g b bSh θDiff cs : ℝ) :
    lpacReactiveFlow g b bSh 1 1 θDiff cs = -(bSh / 2) - b * (1 - cs) - g * θDiff := by
  rw [lpacReactiveFlow_def]; ring

/-- Continuous linear map `(dvFrom, (dvTo, dθ)) ↦ g * (dvFrom - dvTo)` representing the exact
Fréchet derivative of the voltage-perturbation active-flow residual at `(1, (1, 0))`. -/
def activeResidualFDeriv (g : ℝ) : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  g • (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) -
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))

theorem activeResidualFDeriv_def (g : ℝ) :
    activeResidualFDeriv g = g • (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) -
      (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) := by rfl

@[simp, grind =] theorem activeResidualFDeriv_apply (g : ℝ) (d : ℝ × ℝ × ℝ) :
    activeResidualFDeriv g d = g * (d.1 - d.2.1) := by simp [activeResidualFDeriv_def]

/-- Continuous linear map `(dvFrom, (dvTo, dθ)) ↦ -bSh * dvFrom - b * (dvFrom - dvTo)`
representing the exact Fréchet derivative of the voltage-perturbation reactive-flow residual at
`(1, (1, 0))`. -/
def reactiveResidualFDeriv (b bSh : ℝ) : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  (-bSh) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) -
    b • (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) -
      (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))

theorem reactiveResidualFDeriv_def (b bSh : ℝ) :
    reactiveResidualFDeriv b bSh = (-bSh) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) -
      b • (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) -
        (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) := by rfl

@[simp, grind =] theorem reactiveResidualFDeriv_apply (b bSh : ℝ) (d : ℝ × ℝ × ℝ) :
    reactiveResidualFDeriv b bSh d = -bSh * d.1 - b * (d.1 - d.2.1) := by
  simp [reactiveResidualFDeriv_def]

private lemma hasFDerivAt_vFrom_sq :
    HasFDerivAt (fun x : ℝ × ℝ × ℝ ↦ x.1 ^ 2)
      ((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) (1, (1, 0)) := by
  have h1 : HasFDerivAt (fun x : ℝ × ℝ × ℝ ↦ x.1)
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) (1, (1, 0)) := hasFDerivAt_fst
  rw [show (fun x : ℝ × ℝ × ℝ ↦ x.1 ^ 2) = fun x ↦ x.1 * x.1 from funext fun x ↦ sq x.1]
  refine (h1.mul h1).congr_fderiv (ContinuousLinearMap.ext fun ⟨u, v, w⟩ ↦ ?_)
  simp; ring

private lemma hasFDerivAt_vProd_sub_one :
    HasFDerivAt (fun x : ℝ × ℝ × ℝ ↦ x.1 * x.2.1 - 1)
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
        (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
      (1, (1, 0)) := by
  have h1 : HasFDerivAt (fun x : ℝ × ℝ × ℝ ↦ x.1)
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) (1, (1, 0)) := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun x : ℝ × ℝ × ℝ ↦ x.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) (1, (1, 0)) :=
    hasFDerivAt_fst.comp (1, (1, 0)) hasFDerivAt_snd
  refine ((h1.mul h2).sub_const 1).congr_fderiv (ContinuousLinearMap.ext fun ⟨u, v, w⟩ ↦ ?_)
  simp [add_comm]

private lemma hasFDerivAt_cos_coord :
    HasFDerivAt (fun x : ℝ × ℝ × ℝ ↦ Real.cos x.2.2)
      (0 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) (1, (1, 0)) := by
  have h3 : HasFDerivAt (fun x : ℝ × ℝ × ℝ ↦ x.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) (1, (1, 0)) :=
    hasFDerivAt_snd.comp (1, (1, 0)) hasFDerivAt_snd
  have hcos : HasDerivAt Real.cos 0 0 := by simpa using Real.hasDerivAt_cos 0
  exact (hcos.comp_hasFDerivAt (1, (1, 0)) h3).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨_, _, _⟩ ↦ by simp)

private lemma hasFDerivAt_sin_coord :
    HasFDerivAt (fun x : ℝ × ℝ × ℝ ↦ Real.sin x.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) (1, (1, 0)) := by
  have h3 : HasFDerivAt (fun x : ℝ × ℝ × ℝ ↦ x.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) (1, (1, 0)) :=
    hasFDerivAt_snd.comp (1, (1, 0)) hasFDerivAt_snd
  have hsin : HasDerivAt Real.sin 1 0 := by simpa using Real.hasDerivAt_sin 0
  exact (hsin.comp_hasFDerivAt (1, (1, 0)) h3).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨_, _, _⟩ ↦ by simp)

/-- **Exact Fréchet derivative of the AC active-flow voltage residual at `(1, 1, 0)`**: subtracting
the fixed-voltage profile `acActiveFixedV` from `acBranchActiveFlow` has Fréchet derivative
`(dvFrom, dvTo, dθ) ↦ 2 * g * dvFrom - g * (dvFrom + dvTo) = g * (dvFrom - dvTo)` at `(1, 1, 0)`. -/
theorem hasFDerivAt_acBranchActiveFlow_sub_fixedV (g b : ℝ) :
    HasFDerivAt
      (fun x : ℝ × ℝ × ℝ ↦ acBranchActiveFlow g b x.1 x.2.1 x.2.2 - acActiveFixedV g b x.2.2)
      (activeResidualFDeriv g) (1, (1, 0)) := by
  have hfun : (fun x : ℝ × ℝ × ℝ ↦
      acBranchActiveFlow g b x.1 x.2.1 x.2.2 - acActiveFixedV g b x.2.2) =
      fun x : ℝ × ℝ × ℝ ↦ g * (x.1 ^ 2 - 1) - g * ((x.1 * x.2.1 - 1) * Real.cos x.2.2) -
        b * ((x.1 * x.2.1 - 1) * Real.sin x.2.2) := by
    ext x; rw [acBranchActiveFlow_def, acActiveFixedV_apply]; ring
  rw [hfun]
  have ht1 := (hasFDerivAt_vFrom_sq.sub_const 1).const_mul g
  have ht2 := (hasFDerivAt_vProd_sub_one.mul hasFDerivAt_cos_coord).const_mul g
  have ht3 := (hasFDerivAt_vProd_sub_one.mul hasFDerivAt_sin_coord).const_mul b
  refine ((ht1.sub ht2).sub ht3).congr_fderiv (ContinuousLinearMap.ext fun ⟨u, v, w⟩ ↦ ?_)
  simp [activeResidualFDeriv_apply]; ring

/-- **Exact Fréchet derivative of the AC reactive-flow voltage residual at `(1, 1, 0)`**:
subtracting the fixed-voltage profile `acReactiveFixedV` from `acBranchReactiveFlow` has Fréchet
derivative `(dvFrom, dvTo, dθ) ↦ -bSh * dvFrom - b * (dvFrom - dvTo)` at `(1, 1, 0)`. -/
theorem hasFDerivAt_acBranchReactiveFlow_sub_fixedV (g b bSh : ℝ) :
    HasFDerivAt
      (fun x : ℝ × ℝ × ℝ ↦
        acBranchReactiveFlow g b bSh x.1 x.2.1 x.2.2 - acReactiveFixedV g b bSh x.2.2)
      (reactiveResidualFDeriv b bSh) (1, (1, 0)) := by
  have hfun : (fun x : ℝ × ℝ × ℝ ↦
      acBranchReactiveFlow g b bSh x.1 x.2.1 x.2.2 - acReactiveFixedV g b bSh x.2.2) =
      fun x : ℝ × ℝ × ℝ ↦ -(b + bSh / 2) * (x.1 ^ 2 - 1) -
        g * ((x.1 * x.2.1 - 1) * Real.sin x.2.2) + b * ((x.1 * x.2.1 - 1) * Real.cos x.2.2) := by
    ext x; rw [acBranchReactiveFlow_def, acReactiveFixedV_apply]; ring
  rw [hfun]
  have ht1 := (hasFDerivAt_vFrom_sq.sub_const 1).const_mul (-(b + bSh / 2))
  have ht2 := (hasFDerivAt_vProd_sub_one.mul hasFDerivAt_sin_coord).const_mul g
  have ht3 := (hasFDerivAt_vProd_sub_one.mul hasFDerivAt_cos_coord).const_mul b
  refine ((ht1.sub ht2).add ht3).congr_fderiv (ContinuousLinearMap.ext fun ⟨u, v, w⟩ ↦ ?_)
  simp [reactiveResidualFDeriv_apply]; ring

/-- **Taylor assembly identity for `lpacActiveFlow`**: combining the fixed-voltage cosine-lifted
active term `g - g * cs - b * θDiff` with the first-order voltage Taylor differential
`2 * g * (vFrom - 1) - g * (vFrom + vTo - 2)` yields `lpacActiveFlow g b vFrom vTo θDiff cs`. -/
theorem lpacActiveFlow_eq_fixedV_add_fderiv (g b vFrom vTo θDiff cs : ℝ) :
    (g - g * cs - b * θDiff) + activeResidualFDeriv g (vFrom - 1, (vTo - 1, θDiff)) =
      lpacActiveFlow g b vFrom vTo θDiff cs ∧
      2 * g * (vFrom - 1) - g * (vFrom + vTo - 2) =
        activeResidualFDeriv g (vFrom - 1, (vTo - 1, θDiff)) := by
  rw [activeResidualFDeriv_apply, lpacActiveFlow_def]; exact ⟨by ring, by ring⟩

/-- **Taylor assembly identity for `lpacReactiveFlow`**: combining the fixed-voltage cosine-lifted
reactive term `-(b + bSh / 2) - g * θDiff + b * cs` with the first-order voltage Taylor
differential `-2 * (b + bSh / 2) * (vFrom - 1) + b * (vFrom + vTo - 2)` yields
`lpacReactiveFlow g b bSh vFrom vTo θDiff cs`. -/
theorem lpacReactiveFlow_eq_fixedV_add_fderiv (g b bSh vFrom vTo θDiff cs : ℝ) :
    (-(b + bSh / 2) - g * θDiff + b * cs) +
        reactiveResidualFDeriv b bSh (vFrom - 1, (vTo - 1, θDiff)) =
      lpacReactiveFlow g b bSh vFrom vTo θDiff cs ∧
      -2 * (b + bSh / 2) * (vFrom - 1) + b * (vFrom + vTo - 2) =
        reactiveResidualFDeriv b bSh (vFrom - 1, (vTo - 1, θDiff)) := by
  rw [reactiveResidualFDeriv_apply, lpacReactiveFlow_def]; exact ⟨by ring, by ring⟩

/-- **Symmetric two-endpoint LPAC active loss identity**: summing forward and reverse LPAC active
flows cancels both `g * (vFrom - vTo)` and `-b * θDiff`, leaving `2 * g * (1 - cs)`. -/
theorem lpacActiveFlow_add_rev (g b vFrom vTo θDiff cs : ℝ) :
    lpacActiveFlow g b vFrom vTo θDiff cs + lpacActiveFlow g b vTo vFrom (-θDiff) cs =
      2 * g * (1 - cs) := by
  rw [lpacActiveFlow_def, lpacActiveFlow_def]; ring

/-- **LPAC active branch loss lower bound**: under `0 ≤ g` and `cs ≤ cosQuadUpper θMax θDiff`, net
LPAC active branch loss is bounded below by `2 * g * cosSecantFactor θMax * θDiff ^ 2`. -/
theorem lpacActiveLoss_ge {g b vFrom vTo θMax θDiff cs : ℝ} (hg : 0 ≤ g)
    (hcs : cs ≤ cosQuadUpper θMax θDiff) :
    2 * g * cosSecantFactor θMax * θDiff ^ 2 ≤
      lpacActiveFlow g b vFrom vTo θDiff cs + lpacActiveFlow g b vTo vFrom (-θDiff) cs := by
  rw [lpacActiveFlow_add_rev]; rw [cosQuadUpper_def] at hcs
  have hsub : cosSecantFactor θMax * θDiff ^ 2 ≤ 1 - cs := by linarith
  linarith [mul_le_mul_of_nonneg_left hsub (mul_nonneg zero_le_two hg)]

/-- **Symmetric two-endpoint LPAC reactive demand identity**: summing forward and reverse LPAC
reactive flows yields `-bSh * (vFrom + vTo - 1) - 2 * b * (1 - cs)`. -/
theorem lpacReactiveFlow_add_rev (g b bSh vFrom vTo θDiff cs : ℝ) :
    lpacReactiveFlow g b bSh vFrom vTo θDiff cs +
        lpacReactiveFlow g b bSh vTo vFrom (-θDiff) cs =
      -bSh * (vFrom + vTo - 1) - 2 * b * (1 - cs) := by
  rw [lpacReactiveFlow_def, lpacReactiveFlow_def]; ring

/-- **LPAC reactive branch demand lower bound**: on an inductive branch (`b ≤ 0`) satisfying
`cs ≤ cosQuadUpper θMax θDiff`, net LPAC reactive power absorbed by the branch is bounded below by
`-bSh * (vFrom + vTo - 1) - 2 * b * cosSecantFactor θMax * θDiff ^ 2`. -/
theorem lpacReactiveDemand_ge {g b bSh vFrom vTo θMax θDiff cs : ℝ} (hb : b ≤ 0)
    (hcs : cs ≤ cosQuadUpper θMax θDiff) :
    -bSh * (vFrom + vTo - 1) - 2 * b * cosSecantFactor θMax * θDiff ^ 2 ≤
      lpacReactiveFlow g b bSh vFrom vTo θDiff cs +
        lpacReactiveFlow g b bSh vTo vFrom (-θDiff) cs := by
  rw [lpacReactiveFlow_add_rev]; rw [cosQuadUpper_def] at hcs
  have hsub : cosSecantFactor θMax * θDiff ^ 2 ≤ 1 - cs := by linarith
  linarith [mul_le_mul_of_nonneg_left hsub (by linarith : 0 ≤ -2 * b)]

/-- Strict slack characterization for LPAC active losses when `0 < g`. -/
theorem lpacActiveLoss_gt_iff {g : ℝ} (b vFrom vTo θMax θDiff cs : ℝ) (hg : 0 < g) :
    2 * g * cosSecantFactor θMax * θDiff ^ 2 <
        lpacActiveFlow g b vFrom vTo θDiff cs + lpacActiveFlow g b vTo vFrom (-θDiff) cs ↔
      cs < cosQuadUpper θMax θDiff := by
  rw [lpacActiveFlow_add_rev, cosQuadUpper_def]
  have h2g : 0 < 2 * g := by positivity
  constructor <;> intro h
  · have hlt : cosSecantFactor θMax * θDiff ^ 2 < 1 - cs :=
      lt_of_mul_lt_mul_left (by linarith) h2g.le
    linarith
  · have hmul := mul_lt_mul_of_pos_left (by linarith : cosSecantFactor θMax * θDiff ^ 2 < 1 - cs)
      h2g
    linarith

/-- Strict slack characterization for LPAC reactive consumption when `b < 0`. -/
theorem lpacReactiveDemand_gt_iff {b : ℝ} (g bSh vFrom vTo θMax θDiff cs : ℝ) (hb : b < 0) :
    -bSh * (vFrom + vTo - 1) - 2 * b * cosSecantFactor θMax * θDiff ^ 2 <
        lpacReactiveFlow g b bSh vFrom vTo θDiff cs +
          lpacReactiveFlow g b bSh vTo vFrom (-θDiff) cs ↔
      cs < cosQuadUpper θMax θDiff := by
  rw [lpacReactiveFlow_add_rev, cosQuadUpper_def]
  have h2b : 0 < -2 * b := by linarith
  constructor <;> intro h
  · have hlt : cosSecantFactor θMax * θDiff ^ 2 < 1 - cs :=
      lt_of_mul_lt_mul_left (by linarith) h2b.le
    linarith
  · have hmul := mul_lt_mul_of_pos_left (by linarith : cosSecantFactor θMax * θDiff ^ 2 < 1 - cs)
      h2b
    linarith

/-- **Simultaneous coupling of fictitious active loss and fictitious reactive consumption**: on any
resistive-inductive branch (`0 < g`, `b < 0`), strict relaxation slack in LPAC active branch loss
occurs if and only if strict relaxation slack occurs in LPAC reactive power consumption (both
equivalent to `cs < cosQuadUpper θMax θDiff`). -/
theorem lpac_fictitious_active_iff_reactive {g b : ℝ} (bSh vFrom vTo θMax θDiff cs : ℝ)
    (hg : 0 < g) (hb : b < 0) :
    (2 * g * cosSecantFactor θMax * θDiff ^ 2 <
        lpacActiveFlow g b vFrom vTo θDiff cs + lpacActiveFlow g b vTo vFrom (-θDiff) cs) ↔
      (-bSh * (vFrom + vTo - 1) - 2 * b * cosSecantFactor θMax * θDiff ^ 2 <
        lpacReactiveFlow g b bSh vFrom vTo θDiff cs +
          lpacReactiveFlow g b bSh vTo vFrom (-θDiff) cs) :=
  (lpacActiveLoss_gt_iff b vFrom vTo θMax θDiff cs hg).trans
    (lpacReactiveDemand_gt_iff g bSh vFrom vTo θMax θDiff cs hb).symm

end LPACFlow

/-! ### 4. Decoupled Linearized Branch Flows and Series Impedance-Admittance Bridge -/

section DecoupledFlow

/-- Decoupled (cosine-flat, `cs = 1`) linearized sending-end active branch flow
`g * (vFrom - vTo) - b * θDiff`. -/
def decoupledActiveFlow (g b vFrom vTo θDiff : ℝ) : ℝ :=
  g * (vFrom - vTo) - b * θDiff

theorem decoupledActiveFlow_def (g b vFrom vTo θDiff : ℝ) :
    decoupledActiveFlow g b vFrom vTo θDiff = g * (vFrom - vTo) - b * θDiff := by rfl

/-- `decoupledActiveFlow` coincides with `lpacActiveFlow` evaluated at `cs = 1`. -/
@[simp, grind =] theorem lpacActiveFlow_one (g b vFrom vTo θDiff : ℝ) :
    lpacActiveFlow g b vFrom vTo θDiff 1 = decoupledActiveFlow g b vFrom vTo θDiff := by
  rw [lpacActiveFlow_def, decoupledActiveFlow_def]; ring

/-- Lossless skew-symmetry of `decoupledActiveFlow` across a branch: forward and reverse active
flows sum identically to zero. -/
@[simp, grind =] theorem decoupledActiveFlow_add_rev (g b vFrom vTo θDiff : ℝ) :
    decoupledActiveFlow g b vFrom vTo θDiff + decoupledActiveFlow g b vTo vFrom (-θDiff) = 0 := by
  rw [decoupledActiveFlow_def, decoupledActiveFlow_def]; ring

/-- Decoupled (cosine-flat, `cs = 1`) linearized sending-end reactive branch flow
`-(bSh / 2) * (2 * vFrom - 1) - b * (vFrom - vTo) - g * θDiff`. -/
noncomputable def decoupledReactiveFlow (g b bSh vFrom vTo θDiff : ℝ) : ℝ :=
  -(bSh / 2) * (2 * vFrom - 1) - b * (vFrom - vTo) - g * θDiff

theorem decoupledReactiveFlow_def (g b bSh vFrom vTo θDiff : ℝ) :
    decoupledReactiveFlow g b bSh vFrom vTo θDiff =
      -(bSh / 2) * (2 * vFrom - 1) - b * (vFrom - vTo) - g * θDiff := by rfl

/-- `decoupledReactiveFlow` coincides with `lpacReactiveFlow` evaluated at `cs = 1`. -/
@[simp, grind =] theorem lpacReactiveFlow_one (g b bSh vFrom vTo θDiff : ℝ) :
    lpacReactiveFlow g b bSh vFrom vTo θDiff 1 =
      decoupledReactiveFlow g b bSh vFrom vTo θDiff := by
  rw [lpacReactiveFlow_def, decoupledReactiveFlow_def]; ring

/-- Symmetric two-endpoint reactive balance of `decoupledReactiveFlow`: series susceptance terms
cancel, leaving linearized shunt charging `-bSh * (vFrom + vTo - 1)`. -/
@[simp, grind =] theorem decoupledReactiveFlow_add_rev (g b bSh vFrom vTo θDiff : ℝ) :
    decoupledReactiveFlow g b bSh vFrom vTo θDiff +
        decoupledReactiveFlow g b bSh vTo vFrom (-θDiff) =
      -bSh * (vFrom + vTo - 1) := by
  rw [decoupledReactiveFlow_def, decoupledReactiveFlow_def]; ring

/-- Series branch conductance `r / (r ^ 2 + x ^ 2)` associated with series resistance `r` and
series reactance `x`. -/
noncomputable def seriesConductance (r x : ℝ) : ℝ := r / (r ^ 2 + x ^ 2)

theorem seriesConductance_def (r x : ℝ) : seriesConductance r x = r / (r ^ 2 + x ^ 2) := by rfl

/-- Series branch susceptance `-x / (r ^ 2 + x ^ 2)` associated with series resistance `r` and
series reactance `x`. -/
noncomputable def seriesSusceptance (r x : ℝ) : ℝ := -x / (r ^ 2 + x ^ 2)

theorem seriesSusceptance_def (r x : ℝ) : seriesSusceptance r x = -x / (r ^ 2 + x ^ 2) := by rfl

/-- Strictly positive resistance `0 < r` implies strictly positive series conductance
`0 < seriesConductance r x`. -/
theorem seriesConductance_pos_of_pos {r : ℝ} (hr : 0 < r) (x : ℝ) : 0 < seriesConductance r x :=
  div_pos hr (by positivity)

/-- Strictly positive inductive reactance `0 < x` implies strictly negative series susceptance
`seriesSusceptance r x < 0`. -/
theorem seriesSusceptance_neg_of_pos (r : ℝ) {x : ℝ} (hx : 0 < x) : seriesSusceptance r x < 0 :=
  div_neg_of_neg_of_pos (neg_neg_of_pos hx) (by positivity)

/-- **Complex series impedance-to-admittance inversion identity**: for every nonzero impedance
`z = r + i x` (`r ^ 2 + x ^ 2 ≠ 0`), `z⁻¹ = seriesConductance r x + i * seriesSusceptance r x`. -/
theorem complex_inv_seriesImpedance {r x : ℝ} (hz : r ^ 2 + x ^ 2 ≠ 0) :
    (⟨r, x⟩ : ℂ)⁻¹ = ⟨seriesConductance r x, seriesSusceptance r x⟩ := by
  refine inv_eq_of_mul_eq_one_right (Complex.ext ?_ ?_)
  · simp only [Complex.mul_re, Complex.one_re, seriesConductance_def, seriesSusceptance_def]
    field_simp [hz]; ring
  · simp only [Complex.mul_im, Complex.one_im, seriesConductance_def, seriesSusceptance_def]
    field_simp [hz]; ring

/-- **Exact discrepancy between quadratic DC-flow loss proxy `r * (θDiff / x) ^ 2` and true
conductance loss proxy `g * θDiff ^ 2`**: when `x ≠ 0`, their difference equals
`seriesConductance r x * (r / x) ^ 2 * θDiff ^ 2`. -/
theorem dcLoss_sub_conductanceLoss_eq (r : ℝ) {x : ℝ} (θDiff : ℝ) (hx : x ≠ 0) :
    r * (θDiff / x) ^ 2 - seriesConductance r x * θDiff ^ 2 =
      seriesConductance r x * (r / x) ^ 2 * θDiff ^ 2 := by
  have hz : r ^ 2 + x ^ 2 ≠ 0 := by positivity
  rw [seriesConductance_def]; field_simp [hx, hz]; ring

end DecoupledFlow

/-! ### 5. Concrete Witnesses and Sharpness Counterexamples -/

section Witnesses

/-- Concrete resistive-inductive Π-equivalent branch benchmark (`r = 1 / 10`, `x = 1 / 5`,
`g = 2 > 0`, `b = -4 < 0`, `bSh = 1 / 20 > 0`, `θMax = π / 6`, `θDiff = π / 12`) satisfying
`IsCosineRelaxed` at the exact cosine value `cs = cos (π / 12)` with strictly positive active
branch dissipation. -/
private theorem resistiveInductive_cosineRelaxed_witness :
    let g : ℝ := seriesConductance (1 / 10) (1 / 5); let b : ℝ := seriesSusceptance (1 / 10) (1 / 5)
    let bSh : ℝ := 1 / 20; let θMax : ℝ := Real.pi / 6; let θDiff : ℝ := Real.pi / 12
    let cs : ℝ := Real.cos θDiff
    0 < g ∧ b < 0 ∧ 0 < bSh ∧ IsCosineRelaxed θMax θDiff cs ∧
      cs < cosQuadUpper θMax θDiff ∧
      0 < acBranchActiveFlow g b 1 1 θDiff + acBranchActiveFlow g b 1 1 (-θDiff) := by
  intro g b bSh θMax θDiff cs
  have hg : 0 < g := seriesConductance_pos_of_pos (by norm_num) (1 / 5)
  have hb : b < 0 := seriesSusceptance_neg_of_pos (1 / 10) (by norm_num)
  have hbSh : 0 < bSh := by norm_num
  have hθMax_pos : 0 < θMax := by dsimp [θMax]; linarith [Real.pi_pos]
  have hθMax_le : θMax ≤ Real.pi := by dsimp [θMax]; linarith [Real.pi_pos]
  have hθDiff_pos : 0 < |θDiff| := abs_pos.mpr (by dsimp [θDiff]; linarith [Real.pi_pos])
  have hθDiff_lt : |θDiff| < θMax := by
    dsimp [θDiff, θMax]; rw [abs_of_pos (by linarith [Real.pi_pos])]; linarith [Real.pi_pos]
  refine ⟨hg, hb, hbSh, isCosineRelaxed_cos hθMax_pos hθMax_le hθDiff_lt.le,
    cos_lt_cosQuadUpper hθMax_le hθDiff_pos hθDiff_lt, ?_⟩
  rw [acBranchActiveFlow_add_rev]
  have hcos_lt : Real.cos θDiff < 1 := by
    by_contra hge
    have heq : Real.cos θDiff = 1 := le_antisymm (Real.cos_le_one θDiff) (not_lt.mp hge)
    have h0 := (cos_eq_one_iff_eq_zero_of_abs_le_pi (hθDiff_lt.le.trans hθMax_le)).mp heq
    dsimp [θDiff] at h0; linarith [Real.pi_pos]
  exact mul_pos hg (by linarith : 0 < (1 - 1 : ℝ) ^ 2 + 2 * 1 * 1 * (1 - Real.cos θDiff))

/-- Concrete strict-interior LPAC relaxation witness (`g = 2 > 0`, `b = -4 < 0`, `bSh = 1 / 20`,
`θMax = π / 6`, `θDiff = 0`, `cs = cos (π / 6)`) satisfying `IsCosineRelaxed` with
`cs < cosQuadUpper` and exhibiting simultaneous fictitious active loss and reactive consumption. -/
private theorem strictInterior_lpac_fictitiousLoss_witness :
    let g : ℝ := 2; let b : ℝ := -4; let bSh : ℝ := 1 / 20
    let θMax : ℝ := Real.pi / 6; let θDiff : ℝ := 0; let cs : ℝ := Real.cos θMax
    IsCosineRelaxed θMax θDiff cs ∧ cs < cosQuadUpper θMax θDiff ∧
      2 * g * cosSecantFactor θMax * θDiff ^ 2 <
        lpacActiveFlow g b 1 1 θDiff cs + lpacActiveFlow g b 1 1 (-θDiff) cs ∧
      -bSh * (1 + 1 - 1) - 2 * b * cosSecantFactor θMax * θDiff ^ 2 <
        lpacReactiveFlow g b bSh 1 1 θDiff cs + lpacReactiveFlow g b bSh 1 1 (-θDiff) cs := by
  intro g b bSh θMax θDiff cs
  have hcs_lt_one : cs < 1 := by
    dsimp [cs, θMax]; rw [Real.cos_pi_div_six]
    have : Real.sqrt 3 < 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hcs_lt_quad : cs < cosQuadUpper θMax θDiff := by simpa [θDiff] using hcs_lt_one
  have hact : 2 * g * cosSecantFactor θMax * θDiff ^ 2 <
      lpacActiveFlow g b 1 1 θDiff cs + lpacActiveFlow g b 1 1 (-θDiff) cs :=
    (lpacActiveLoss_gt_iff b 1 1 θMax θDiff cs (by norm_num : (0 : ℝ) < g)).mpr hcs_lt_quad
  have hreact := (lpac_fictitious_active_iff_reactive bSh 1 1 θMax θDiff cs
    (by norm_num : (0 : ℝ) < g) (by norm_num : b < 0)).mp hact
  exact ⟨⟨le_rfl, hcs_lt_one.le, hcs_lt_quad.le⟩, hcs_lt_quad, hact, hreact⟩

/-- Nonconvexity of the exact cosine graph `{(θ, cs) : ℝ × ℝ | |θ| ≤ π / 2 ∧ cs = cos θ}`
motivating the convex envelope `IsCosineRelaxed`. -/
theorem not_convex_exact_cosine_graph :
    ¬ Convex ℝ {p : ℝ × ℝ | |p.1| ≤ Real.pi / 2 ∧ p.2 = Real.cos p.1} := by
  intro hconv
  have hp₁ : (0, (1 : ℝ)) ∈ {p : ℝ × ℝ | |p.1| ≤ Real.pi / 2 ∧ p.2 = Real.cos p.1} :=
    ⟨by rw [abs_zero]; linarith [Real.pi_pos], by simp⟩
  have hp₂ : (Real.pi / 2, (0 : ℝ)) ∈ {p : ℝ × ℝ | |p.1| ≤ Real.pi / 2 ∧ p.2 = Real.cos p.1} :=
    ⟨by rw [abs_of_pos (by linarith [Real.pi_pos])], Real.cos_pi_div_two.symm⟩
  have hmid := hconv hp₁ hp₂ (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have hmid2 : (1 / 2 : ℝ) * 1 + (1 / 2) * 0 = Real.cos ((1 / 2) * 0 + (1 / 2) * (Real.pi / 2)) :=
    hmid.2
  rw [show (1 / 2 : ℝ) * 1 + (1 / 2) * 0 = 1 / 2 by ring,
    show (1 / 2 : ℝ) * 0 + (1 / 2) * (Real.pi / 2) = Real.pi / 4 by ring,
    Real.cos_pi_div_four] at hmid2
  have hsq := congrArg (fun t : ℝ ↦ t ^ 2) hmid2
  simp only [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq
  norm_num at hsq

/-- **Sharpness of the `θMax ≤ π` hypothesis in `cos_le_cosQuadUpper`**: at `θMax = 3π > π` and
`θ = 2π` (satisfying `|θ| ≤ θMax`), `cos θ = 1 > cosQuadUpper (3π) (2π) = 1 / 9`. -/
theorem not_cos_le_cosQuadUpper_three_pi :
    |2 * Real.pi| ≤ 3 * Real.pi ∧ ¬ (Real.cos (2 * Real.pi) ≤
      cosQuadUpper (3 * Real.pi) (2 * Real.pi)) := by
  refine ⟨by rw [abs_of_pos (by linarith [Real.pi_pos])]; linarith [Real.pi_pos], ?_⟩
  rw [Real.cos_two_pi, cosQuadUpper_def, cosSecantFactor_def]
  rw [show 3 * Real.pi = Real.pi + 2 * Real.pi by ring, Real.cos_add_two_pi, Real.cos_pi,
    show Real.pi + 2 * Real.pi = 3 * Real.pi by ring]
  rw [show 1 - (1 - (-1 : ℝ)) / (3 * Real.pi) ^ 2 * (2 * Real.pi) ^ 2 = 1 / 9 by
    field_simp [Real.pi_pos.ne']; ring]
  norm_num

/-- **Sharpness of the `|θ| ≤ θMax` hypothesis in `cos_le_cosQuadUpper`**: at `θMax = π / 2 ≤ π`
and `θ = 2π` (violating `|θ| ≤ θMax`), `cos θ = 1 > cosQuadUpper (π / 2) (2π) = -15`. -/
theorem not_cos_le_cosQuadUpper_outside_bound :
    0 < Real.pi / 2 ∧ Real.pi / 2 ≤ Real.pi ∧
      ¬ (Real.cos (2 * Real.pi) ≤ cosQuadUpper (Real.pi / 2) (2 * Real.pi)) := by
  refine ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos], ?_⟩
  rw [Real.cos_two_pi, cosQuadUpper_def, cosSecantFactor_def, Real.cos_pi_div_two]
  rw [show 1 - (1 - (0 : ℝ)) / (Real.pi / 2) ^ 2 * (2 * Real.pi) ^ 2 = -15 by
    field_simp [Real.pi_pos.ne']; ring]
  norm_num

end Witnesses

end PaperLib.Optimization

module

public import PaperLib.Dynamics.Billiard.LemonBadNeighborhood

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Asymmetric Lemon Billiard Chord-Length Differentiation and Monotonicity

This module develops closed-form chord-length formulas, exact first derivatives with respect to
the position angle $\Phi$ and reflection angle $\theta$, and strict monotonicity theorems for
cross-arc billiard chords starting on the large circular arc $\Gamma_R$ of an asymmetric lemon
billiard table (`Dynamics.LemonParams`), covering:

- Forward chord length $\tau_1(\Phi, \theta)$ (`LemonParams.forwardChordSmall`), backward chord
  length $\tau_0(\Phi, \theta)$ (`LemonParams.backwardChordSmall`), excess chord length
  $L_0(\Phi, \theta) = 2 d_0 - \tau_0$ (`LemonParams.backwardExcessSmall`), and half-chords
  $d_2, d_0$.
- Normal-coordinate radius $\rho(\Phi)$ and angle discrepancy
  $\delta(\Phi) = \arcsin(R \sin \Phi / \rho(\Phi)) - \Phi$ together with sign characterizations
  of $b \cos(\theta - \Phi) - R \cos \theta$.
- Exact `HasDerivAt` identities and `StrictMonoOn`/`StrictAntiOn` monotonicity in $\theta$ (for
  $\tau_1$ and $L_0$) and in $\Phi$ (for $\tau_1$, $L_0$, $\tau_0$, and $d_0$).
- Smooth small-circle hit angles $\alpha(\Phi), \beta(\Phi)$, tangent-intersection height $y_S$,
  non-coincidence $y_P \neq y_S$ on $(0, \varsigma)$, comparison $y_P'(0) < y_S'(0)$ at the
  midpoint, and strict anti-monotonicity of the ratio $L_0 / \tau_1$ on $[0, \varsigma)$.

All results are proved under standard Lean axioms.
-/

public section

namespace Dynamics

/-! ### Section 1: Chord-length and normal-coordinate definitions -/

section ChordDefs

/-- Forward small-circle exit chord length $\tau_1(\Phi, \theta)$ from $\gamma_R(\Phi)$ in
direction `billiardVel Φ θ`. -/
@[expose] noncomputable def LemonParams.forwardChordSmall (p : LemonParams) (Φ θ : ℝ) : ℝ :=
  p.exitTimeSmall (p.gammaLarge Φ) (billiardVel Φ θ)

/-- Backward small-circle exit chord length $\tau_0(\Phi, \theta)$ from $\gamma_R(\Phi)$ along
the incoming direction `billiardVel Φ (Real.pi - θ)`. -/
@[expose] noncomputable def LemonParams.backwardChordSmall (p : LemonParams) (Φ θ : ℝ) : ℝ :=
  p.exitTimeSmall (p.gammaLarge Φ) (billiardVel Φ (Real.pi - θ))

/-- Backward chord extension length $L_0(\Phi, \theta) = 2 d_0 - \tau_0$ from $\gamma_R(\Phi)$
along `-billiardVel Φ (Real.pi - θ)`. -/
@[expose] noncomputable def LemonParams.backwardExcessSmall (p : LemonParams) (Φ θ : ℝ) : ℝ :=
  p.exitTimeSmall (p.gammaLarge Φ) (-billiardVel Φ (Real.pi - θ))

/-- Forward small-circle half-chord length $d_2(\Phi, \theta)$ along the ray from
$\gamma_R(\Phi)$ in direction `billiardVel Φ θ`. -/
@[expose] noncomputable def LemonParams.forwardHalfChordSmall (p : LemonParams) (Φ θ : ℝ) : ℝ :=
  Real.sqrt
    (planarDot (p.gammaLarge Φ) (billiardVel Φ θ) ^ 2 + p.r ^ 2 -
      planarNormSq (p.gammaLarge Φ))

/-- Backward small-circle half-chord length $d_0(\Phi, \theta)$ along the incoming ray at
$\gamma_R(\Phi)$. -/
@[expose] noncomputable def LemonParams.backwardHalfChordSmall (p : LemonParams) (Φ θ : ℝ) : ℝ :=
  Real.sqrt
    (planarDot (p.gammaLarge Φ) (billiardVel Φ (Real.pi - θ)) ^ 2 + p.r ^ 2 -
      planarNormSq (p.gammaLarge Φ))

/-- Radial distance $\rho(\Phi) = \| \gamma_R(\Phi) \|$ from the small-circle center $O_r$ to
$\gamma_R(\Phi)$. -/
@[expose] noncomputable def LemonParams.largeRadialDist (p : LemonParams) (Φ : ℝ) : ℝ :=
  planarNorm (p.gammaLarge Φ)

/-- Normal-coordinate angle discrepancy
$\delta(\Phi) = \arcsin(R \sin \Phi / \rho(\Phi)) - \Phi$ at $\gamma_R(\Phi)$. -/
@[expose] noncomputable def LemonParams.largeNormalDelta (p : LemonParams) (Φ : ℝ) : ℝ :=
  Real.arcsin (p.R * Real.sin Φ / p.largeRadialDist Φ) - Φ

/-- Small-circle landing point $Q(\Phi, \theta)$ along the forward ray from $\gamma_R(\Phi)$. -/
@[expose] noncomputable def LemonParams.forwardHitSmallPt (p : LemonParams) (Φ θ : ℝ) : ℝ × ℝ :=
  let q := p.gammaLarge Φ; let v := billiardVel Φ θ; let τ := p.forwardChordSmall Φ θ
  (q.1 + τ * v.1, q.2 + τ * v.2)

/-- Small-circle origin point $T_0(\Phi, \theta)$ along the incoming ray at $\gamma_R(\Phi)$. -/
@[expose] noncomputable def LemonParams.backwardHitSmallPt (p : LemonParams) (Φ θ : ℝ) : ℝ × ℝ :=
  let q := p.gammaLarge Φ; let v := billiardVel Φ (Real.pi - θ)
  let τ := p.backwardChordSmall Φ θ; (q.1 + τ * v.1, q.2 + τ * v.2)

/-- Opposite small-circle chord intercept $T(\Phi, \theta)$ along the extension of $T_0 P$. -/
@[expose] noncomputable def LemonParams.backwardExtSmallPt (p : LemonParams) (Φ θ : ℝ) : ℝ × ℝ :=
  let q := p.gammaLarge Φ; let v := -billiardVel Φ (Real.pi - θ)
  let L := p.backwardExcessSmall Φ θ; (q.1 + L * v.1, q.2 + L * v.2)

/-- Small-circle polar angle $\alpha(\Phi, \theta)$ of $Q(\Phi, \theta)$ measured from $(0, -r)$
in the lower semicircle. -/
@[expose] noncomputable def LemonParams.forwardHitAngleSmall (p : LemonParams) (Φ θ : ℝ) : ℝ :=
  Real.arctan ((p.forwardHitSmallPt Φ θ).1 / -(p.forwardHitSmallPt Φ θ).2)

/-- Small-circle polar angle $\beta(\Phi, \theta)$ of $T(\Phi, \theta)$ measured from $(0, -r)$
in the lower semicircle. -/
@[expose] noncomputable def LemonParams.backwardExtAngleSmall (p : LemonParams) (Φ θ : ℝ) : ℝ :=
  Real.arctan ((p.backwardExtSmallPt Φ θ).1 / -(p.backwardExtSmallPt Φ θ).2)

/-- Height $y_S(r, \alpha, \beta)$ of the intersection of the tangents to $C_r$ at polar angles
$\alpha$ and $\beta$. -/
@[expose] noncomputable def tangentMeetY (r α β : ℝ) : ℝ :=
  -r * Real.cos ((α + β) / 2) / Real.cos ((α - β) / 2)

/-- Definitional expansion of `LemonParams.forwardChordSmall`. -/
lemma LemonParams.forwardChordSmall_def (p : LemonParams) (Φ θ : ℝ) :
    p.forwardChordSmall Φ θ = p.exitTimeSmall (p.gammaLarge Φ) (billiardVel Φ θ) := rfl

/-- Definitional expansion of `LemonParams.backwardChordSmall`. -/
@[simp] lemma LemonParams.backwardChordSmall_def (p : LemonParams) (Φ θ : ℝ) :
    p.backwardChordSmall Φ θ =
      p.exitTimeSmall (p.gammaLarge Φ) (billiardVel Φ (Real.pi - θ)) := rfl

/-- Definitional expansion of `LemonParams.backwardExcessSmall`. -/
lemma LemonParams.backwardExcessSmall_def (p : LemonParams) (Φ θ : ℝ) :
    p.backwardExcessSmall Φ θ =
      p.exitTimeSmall (p.gammaLarge Φ) (-billiardVel Φ (Real.pi - θ)) := rfl

/-- Definitional expansion of `LemonParams.forwardHalfChordSmall`. -/
lemma LemonParams.forwardHalfChordSmall_def (p : LemonParams) (Φ θ : ℝ) :
    p.forwardHalfChordSmall Φ θ = Real.sqrt
      (planarDot (p.gammaLarge Φ) (billiardVel Φ θ) ^ 2 + p.r ^ 2 -
        planarNormSq (p.gammaLarge Φ)) := rfl

/-- Definitional expansion of `LemonParams.backwardHalfChordSmall`. -/
lemma LemonParams.backwardHalfChordSmall_def (p : LemonParams) (Φ θ : ℝ) :
    p.backwardHalfChordSmall Φ θ = Real.sqrt
      (planarDot (p.gammaLarge Φ) (billiardVel Φ (Real.pi - θ)) ^ 2 + p.r ^ 2 -
        planarNormSq (p.gammaLarge Φ)) := rfl

/-- Definitional expansion of `LemonParams.largeRadialDist`. -/
lemma LemonParams.largeRadialDist_def (p : LemonParams) (Φ : ℝ) :
    p.largeRadialDist Φ = planarNorm (p.gammaLarge Φ) := rfl

/-- Definitional expansion of `LemonParams.largeNormalDelta`. -/
@[simp] lemma LemonParams.largeNormalDelta_def (p : LemonParams) (Φ : ℝ) :
    p.largeNormalDelta Φ = Real.arcsin (p.R * Real.sin Φ / p.largeRadialDist Φ) - Φ := rfl

/-- Definitional expansion of `LemonParams.forwardHitSmallPt`. -/
lemma LemonParams.forwardHitSmallPt_def (p : LemonParams) (Φ θ : ℝ) :
    p.forwardHitSmallPt Φ θ =
      ((p.gammaLarge Φ).1 + p.forwardChordSmall Φ θ * (billiardVel Φ θ).1,
        (p.gammaLarge Φ).2 + p.forwardChordSmall Φ θ * (billiardVel Φ θ).2) := rfl

/-- Definitional expansion of `LemonParams.backwardHitSmallPt`. -/
lemma LemonParams.backwardHitSmallPt_def (p : LemonParams) (Φ θ : ℝ) :
    p.backwardHitSmallPt Φ θ =
      ((p.gammaLarge Φ).1 + p.backwardChordSmall Φ θ * (billiardVel Φ (Real.pi - θ)).1,
        (p.gammaLarge Φ).2 + p.backwardChordSmall Φ θ * (billiardVel Φ (Real.pi - θ)).2) := rfl

/-- Definitional expansion of `LemonParams.backwardExtSmallPt`. -/
lemma LemonParams.backwardExtSmallPt_def (p : LemonParams) (Φ θ : ℝ) :
    p.backwardExtSmallPt Φ θ =
      ((p.gammaLarge Φ).1 + p.backwardExcessSmall Φ θ * (-billiardVel Φ (Real.pi - θ)).1,
        (p.gammaLarge Φ).2 + p.backwardExcessSmall Φ θ * (-billiardVel Φ (Real.pi - θ)).2) := rfl

/-- Definitional expansion of `LemonParams.forwardHitAngleSmall`. -/
lemma LemonParams.forwardHitAngleSmall_def (p : LemonParams) (Φ θ : ℝ) :
    p.forwardHitAngleSmall Φ θ =
      Real.arctan ((p.forwardHitSmallPt Φ θ).1 / -(p.forwardHitSmallPt Φ θ).2) := rfl

/-- Definitional expansion of `LemonParams.backwardExtAngleSmall`. -/
lemma LemonParams.backwardExtAngleSmall_def (p : LemonParams) (Φ θ : ℝ) :
    p.backwardExtAngleSmall Φ θ =
      Real.arctan ((p.backwardExtSmallPt Φ θ).1 / -(p.backwardExtSmallPt Φ θ).2) := rfl

/-- Definitional expansion of `tangentMeetY`. -/
lemma tangentMeetY_def (r α β : ℝ) :
    tangentMeetY r α β = -r * Real.cos ((α + β) / 2) / Real.cos ((α - β) / 2) := rfl

end ChordDefs

/-! ### Section 2: Algebraic identities, positivity, and reflection symmetry -/

section ChordIdentities

/-- Inner product of `gammaLarge Φ` with `billiardVel Φ θ` equals
$b \sin(\Phi + \theta) - R \sin \theta$. -/
theorem LemonParams.planarDot_gammaLarge_billiardVel (p : LemonParams) (Φ θ : ℝ) :
    planarDot (p.gammaLarge Φ) (billiardVel Φ θ) =
      p.centerDist * Real.sin (Φ + θ) - p.R * Real.sin θ := by
  simp only [LemonParams.gammaLarge_def, billiardVel_apply, planarDot_apply]
  have hs := Real.sin_sub Φ (Φ + θ); rw [show Φ - (Φ + θ) = -θ by ring, Real.sin_neg] at hs
  linear_combination -p.R * hs

private lemma billiardVel_pi_sub_apply (Φ θ : ℝ) :
    billiardVel Φ (Real.pi - θ) = (-Real.cos (θ - Φ), Real.sin (θ - Φ)) := by
  rw [billiardVel_apply, show Φ + (Real.pi - θ) = Real.pi - (θ - Φ) by ring,
    Real.cos_pi_sub, Real.sin_pi_sub]

/-- Negated incoming velocity `-billiardVel Φ (Real.pi - θ)` in coordinate form. -/
theorem neg_billiardVel_pi_sub_apply (Φ θ : ℝ) :
    -billiardVel Φ (Real.pi - θ) = (Real.cos (θ - Φ), -Real.sin (θ - Φ)) := by
  rw [billiardVel_pi_sub_apply]; ext <;> simp

/-- Inner product of `gammaLarge Φ` with `-billiardVel Φ (Real.pi - θ)` equals
$R \sin \theta - b \sin(\theta - \Phi)$. -/
theorem LemonParams.planarDot_gammaLarge_neg_billiardVel_pi_sub (p : LemonParams) (Φ θ : ℝ) :
    planarDot (p.gammaLarge Φ) (-billiardVel Φ (Real.pi - θ)) =
      p.R * Real.sin θ - p.centerDist * Real.sin (θ - Φ) := by
  rw [neg_billiardVel_pi_sub_apply, LemonParams.gammaLarge_def, planarDot_apply]
  have hs := Real.sin_add Φ (θ - Φ); rw [show Φ + (θ - Φ) = θ by ring] at hs; rw [hs]; ring

private lemma LemonParams.planarDot_gammaLarge_billiardVel_pi_sub (p : LemonParams) (Φ θ : ℝ) :
    planarDot (p.gammaLarge Φ) (billiardVel Φ (Real.pi - θ)) =
      -(p.R * Real.sin θ - p.centerDist * Real.sin (θ - Φ)) := by
  rw [← p.planarDot_gammaLarge_neg_billiardVel_pi_sub, planarDot_apply, planarDot_apply,
    Prod.fst_neg, Prod.snd_neg]; ring

private lemma LemonParams.r_sq_sub_gammaLarge_eq (p : LemonParams) (Φ : ℝ) :
    p.r ^ 2 - planarNormSq (p.gammaLarge Φ) =
      2 * p.centerDist * p.R * (Real.cos Φ - Real.cos p.ς) := by
  rw [p.planarNormSq_gammaLarge]; ring

private lemma LemonParams.r_sq_sub_gammaLarge_pos (p : LemonParams) {Φ : ℝ}
    (hΦ : Φ ∈ Set.Ioo (-p.ς) p.ς) : 0 < p.r ^ 2 - planarNormSq (p.gammaLarge Φ) := by
  linarith [p.planarNormSq_gammaLarge_lt_r_sq hΦ]

private lemma LemonParams.forwardHalfChordSmall_eq_sqrt (p : LemonParams) (Φ θ : ℝ) :
    p.forwardHalfChordSmall Φ θ = Real.sqrt ((p.centerDist * Real.sin (Φ + θ) -
      p.R * Real.sin θ) ^ 2 + 2 * p.centerDist * p.R * (Real.cos Φ - Real.cos p.ς)) := by
  rw [LemonParams.forwardHalfChordSmall_def, p.planarDot_gammaLarge_billiardVel,
    p.planarNormSq_gammaLarge]; ring_nf

private lemma LemonParams.backwardHalfChordSmall_eq_sqrt (p : LemonParams) (Φ θ : ℝ) :
    p.backwardHalfChordSmall Φ θ = Real.sqrt ((p.R * Real.sin θ - p.centerDist *
      Real.sin (θ - Φ)) ^ 2 + 2 * p.centerDist * p.R * (Real.cos Φ - Real.cos p.ς)) := by
  rw [LemonParams.backwardHalfChordSmall_def, p.planarDot_gammaLarge_billiardVel_pi_sub, neg_sq,
    p.planarNormSq_gammaLarge]; ring_nf

/-- Closed form for `forwardChordSmall`:
$\tau_1 = -(b \sin(\Phi + \theta) - R \sin \theta) + d_2$. -/
theorem LemonParams.forwardChordSmall_eq (p : LemonParams) (Φ θ : ℝ) :
    p.forwardChordSmall Φ θ =
      -(p.centerDist * Real.sin (Φ + θ) - p.R * Real.sin θ) + p.forwardHalfChordSmall Φ θ := by
  rw [LemonParams.forwardChordSmall_def, LemonParams.exitTimeSmall_def, billiardExitTimeCircle_def]
  simp only [sub_zero,
    LemonParams.forwardHalfChordSmall_def]; rw [p.planarDot_gammaLarge_billiardVel]

/-- Sum identity $\tau_1 + b \sin(\Phi + \theta) - R \sin \theta = d_2$. -/
theorem LemonParams.forwardChordSmall_add_eq_forwardHalfChordSmall (p : LemonParams) (Φ θ : ℝ) :
    p.forwardChordSmall Φ θ + p.centerDist * Real.sin (Φ + θ) - p.R * Real.sin θ =
      p.forwardHalfChordSmall Φ θ := by linarith [p.forwardChordSmall_eq Φ θ]

/-- Closed form for `backwardExcessSmall`:
$L_0 = -(R \sin \theta - b \sin(\theta - \Phi)) + d_0$. -/
theorem LemonParams.backwardExcessSmall_eq_formula (p : LemonParams) (Φ θ : ℝ) :
    p.backwardExcessSmall Φ θ =
      -(p.R * Real.sin θ - p.centerDist * Real.sin (θ - Φ)) + p.backwardHalfChordSmall Φ θ := by
  rw [LemonParams.backwardExcessSmall_def, LemonParams.exitTimeSmall_def,
    billiardExitTimeCircle_def]
  simp only [sub_zero, LemonParams.backwardHalfChordSmall_def]
  rw [p.planarDot_gammaLarge_neg_billiardVel_pi_sub, p.planarDot_gammaLarge_billiardVel_pi_sub,
    neg_sq]

/-- Sum identity $L_0 - b \sin(\theta - \Phi) + R \sin \theta = d_0$. -/
theorem LemonParams.backwardExcessSmall_add_eq_backwardHalfChordSmall (p : LemonParams) (Φ θ : ℝ) :
    p.backwardExcessSmall Φ θ - p.centerDist * Real.sin (θ - Φ) + p.R * Real.sin θ =
      p.backwardHalfChordSmall Φ θ := by linarith [p.backwardExcessSmall_eq_formula Φ θ]

/-- Relation $L_0 = 2 d_0 - \tau_0$ between `backwardExcessSmall`, `backwardHalfChordSmall`, and
`backwardChordSmall`. -/
theorem LemonParams.backwardExcessSmall_eq_two_mul_sub (p : LemonParams) (Φ θ : ℝ) :
    p.backwardExcessSmall Φ θ = 2 * p.backwardHalfChordSmall Φ θ - p.backwardChordSmall Φ θ := by
  rw [LemonParams.backwardChordSmall_def, LemonParams.exitTimeSmall_def, billiardExitTimeCircle_def]
  simp only [sub_zero]; rw [LemonParams.backwardExcessSmall_eq_formula,
    LemonParams.backwardHalfChordSmall_def, p.planarDot_gammaLarge_billiardVel_pi_sub, neg_sq]; ring

private lemma LemonParams.planarDot_gammaLarge_symJ (p : LemonParams) (Φ θ : ℝ) :
    planarDot (p.gammaLarge Φ) (billiardVel Φ (Real.pi - θ)) =
      planarDot (p.gammaLarge (-Φ)) (billiardVel (-Φ) θ) := by
  rw [billiardVel_pi_sub_apply, LemonParams.gammaLarge_def, LemonParams.gammaLarge_def,
    billiardVel_apply, planarDot_apply, planarDot_apply, Real.sin_neg, Real.cos_neg,
    show -Φ + θ = θ - Φ by ring]; ring

/-- Fold symmetry $J$ identifies `backwardChordSmall Φ θ` with `forwardChordSmall (-Φ) θ`. -/
theorem LemonParams.backwardChordSmall_eq_forwardChordSmall_neg (p : LemonParams) (Φ θ : ℝ) :
    p.backwardChordSmall Φ θ = p.forwardChordSmall (-Φ) θ := by
  rw [LemonParams.backwardChordSmall_def, LemonParams.forwardChordSmall_def,
    LemonParams.exitTimeSmall_def, LemonParams.exitTimeSmall_def, billiardExitTimeCircle_def,
    billiardExitTimeCircle_def]; simp only [sub_zero]
  rw [p.planarDot_gammaLarge_symJ, p.planarNormSq_gammaLarge, p.planarNormSq_gammaLarge,
    Real.cos_neg]

/-- Fold symmetry identifies `backwardHalfChordSmall Φ θ` with `forwardHalfChordSmall (-Φ) θ`. -/
theorem LemonParams.backwardHalfChordSmall_eq_forwardHalfChordSmall_neg (p : LemonParams)
    (Φ θ : ℝ) : p.backwardHalfChordSmall Φ θ = p.forwardHalfChordSmall (-Φ) θ := by
  rw [LemonParams.backwardHalfChordSmall_def, LemonParams.forwardHalfChordSmall_def,
    p.planarDot_gammaLarge_symJ, p.planarNormSq_gammaLarge, p.planarNormSq_gammaLarge, Real.cos_neg]

/-- Fold symmetry relates the $x$-coordinates of $T_0(\Phi, \theta)$ and $Q(-\Phi, \theta)$. -/
theorem LemonParams.backwardHitSmallPt_fst_eq_neg (p : LemonParams) (Φ θ : ℝ) :
    (p.backwardHitSmallPt Φ θ).1 = -(p.forwardHitSmallPt (-Φ) θ).1 := by
  rw [LemonParams.backwardHitSmallPt_def, LemonParams.forwardHitSmallPt_def,
    p.backwardChordSmall_eq_forwardChordSmall_neg, LemonParams.gammaLarge_def,
    LemonParams.gammaLarge_def, billiardVel_pi_sub_apply, billiardVel_apply, Real.sin_neg,
    show -Φ + θ = θ - Φ by ring]; ring

/-- Positivity of `forwardHalfChordSmall` for $\Phi \in (-\varsigma, \varsigma)$. -/
theorem LemonParams.forwardHalfChordSmall_pos (p : LemonParams) {Φ : ℝ}
    (hΦ : Φ ∈ Set.Ioo (-p.ς) p.ς) (θ : ℝ) : 0 < p.forwardHalfChordSmall Φ θ := by
  rw [LemonParams.forwardHalfChordSmall_def, Real.sqrt_pos]
  nlinarith [sq_nonneg (planarDot (p.gammaLarge Φ) (billiardVel Φ θ)), p.r_sq_sub_gammaLarge_pos hΦ]

/-- Positivity of `backwardHalfChordSmall` for $\Phi \in (-\varsigma, \varsigma)$. -/
theorem LemonParams.backwardHalfChordSmall_pos (p : LemonParams) {Φ : ℝ}
    (hΦ : Φ ∈ Set.Ioo (-p.ς) p.ς) (θ : ℝ) : 0 < p.backwardHalfChordSmall Φ θ := by
  rw [p.backwardHalfChordSmall_eq_forwardHalfChordSmall_neg]
  exact p.forwardHalfChordSmall_pos ⟨by linarith [hΦ.2], by linarith [hΦ.1]⟩ θ

private lemma neg_add_sqrt_pos {a s : ℝ} (hs : 0 < s) : 0 < -a + Real.sqrt (a ^ 2 + s) := by
  have hsq : |a| < Real.sqrt (a ^ 2 + s) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg a) (by linarith)
  linarith [le_abs_self a]

/-- Positivity of `forwardChordSmall` for $\Phi \in (-\varsigma, \varsigma)$. -/
theorem LemonParams.forwardChordSmall_pos (p : LemonParams) {Φ : ℝ}
    (hΦ : Φ ∈ Set.Ioo (-p.ς) p.ς) (θ : ℝ) : 0 < p.forwardChordSmall Φ θ := by
  rw [LemonParams.forwardChordSmall_eq, LemonParams.forwardHalfChordSmall_def,
    ← p.planarDot_gammaLarge_billiardVel, add_sub_assoc]
  exact neg_add_sqrt_pos (p.r_sq_sub_gammaLarge_pos hΦ)

/-- Positivity of `backwardChordSmall` for $\Phi \in (-\varsigma, \varsigma)$. -/
theorem LemonParams.backwardChordSmall_pos (p : LemonParams) {Φ : ℝ}
    (hΦ : Φ ∈ Set.Ioo (-p.ς) p.ς) (θ : ℝ) : 0 < p.backwardChordSmall Φ θ := by
  rw [p.backwardChordSmall_eq_forwardChordSmall_neg]
  exact p.forwardChordSmall_pos ⟨by linarith [hΦ.2], by linarith [hΦ.1]⟩ θ

/-- Positivity of `backwardExcessSmall` for $\Phi \in (-\varsigma, \varsigma)$. -/
theorem LemonParams.backwardExcessSmall_pos (p : LemonParams) {Φ : ℝ}
    (hΦ : Φ ∈ Set.Ioo (-p.ς) p.ς) (θ : ℝ) : 0 < p.backwardExcessSmall Φ θ := by
  rw [LemonParams.backwardExcessSmall_eq_formula, LemonParams.backwardHalfChordSmall_def,
    ← p.planarDot_gammaLarge_neg_billiardVel_pi_sub, p.planarDot_gammaLarge_billiardVel_pi_sub,
    neg_sq, ← p.planarDot_gammaLarge_neg_billiardVel_pi_sub, add_sub_assoc]
  exact neg_add_sqrt_pos (p.r_sq_sub_gammaLarge_pos hΦ)

/-- Symmetry $d_2(0, \theta) = d_0(0, \theta)$ at the midpoint $\Phi = 0$. -/
theorem LemonParams.forwardHalfChordSmall_zero_eq_backwardHalfChordSmall (p : LemonParams)
    (θ : ℝ) : p.forwardHalfChordSmall 0 θ = p.backwardHalfChordSmall 0 θ := by
  rw [p.backwardHalfChordSmall_eq_forwardHalfChordSmall_neg, neg_zero]

/-- Comparison $L_0(\Phi, \theta) < \tau_1(\Phi, \theta)$ for all
$\Phi \in (-\varsigma, \varsigma)$ and $\theta \in (0, \pi)$. -/
theorem LemonParams.backwardExcessSmall_lt_forwardChordSmall (p : LemonParams) {Φ θ : ℝ}
    (hΦ : Φ ∈ Set.Ioo (-p.ς) p.ς) (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    p.backwardExcessSmall Φ θ < p.forwardChordSmall Φ θ := by
  set d₀ := p.backwardHalfChordSmall Φ θ; set d₂ := p.forwardHalfChordSmall Φ θ
  set L₀ := p.backwardExcessSmall Φ θ; set τ₁ := p.forwardChordSmall Φ θ
  set a₀ := p.R * Real.sin θ - p.centerDist * Real.sin (θ - Φ)
  set a := p.centerDist * Real.sin (Φ + θ) - p.R * Real.sin θ
  have hdiff : 0 < 2 * p.centerDist * p.R * (Real.cos Φ - Real.cos p.ς) := by
    linarith [p.r_sq_sub_gammaLarge_eq Φ, p.r_sq_sub_gammaLarge_pos hΦ]
  have hd₀_sq : d₀ ^ 2 = a₀ ^ 2 + 2 * p.centerDist * p.R * (Real.cos Φ - Real.cos p.ς) := by
    dsimp only [d₀]; rw [p.backwardHalfChordSmall_eq_sqrt]; exact Real.sq_sqrt (by positivity)
  have hd₂_sq : d₂ ^ 2 = a ^ 2 + 2 * p.centerDist * p.R * (Real.cos Φ - Real.cos p.ς) := by
    dsimp only [d₂]; rw [p.forwardHalfChordSmall_eq_sqrt]; exact Real.sq_sqrt (by positivity)
  have ha_pos : 0 < a₀ - a := by
    rw [show a₀ - a = 2 * (p.R - p.centerDist * Real.cos Φ) * Real.sin θ by
      dsimp only [a₀, a]; rw [Real.sin_sub θ Φ, Real.sin_add Φ θ]; ring]
    exact mul_pos (mul_pos two_pos (p.R_sub_centerDist_cos_pos Φ))
      (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)
  have hfac : (τ₁ - L₀) * (d₀ + d₂) = (a₀ - a) * (L₀ + τ₁) := by
    dsimp only [τ₁, L₀]; rw [p.forwardChordSmall_eq Φ θ, p.backwardExcessSmall_eq_formula Φ θ]
    linear_combination -(by linarith : d₀ ^ 2 - d₂ ^ 2 = a₀ ^ 2 - a ^ 2)
  nlinarith [p.backwardHalfChordSmall_pos hΦ θ, p.forwardHalfChordSmall_pos hΦ θ,
    mul_pos ha_pos (add_pos (p.backwardExcessSmall_pos hΦ θ) (p.forwardChordSmall_pos hΦ θ))]

private lemma LemonParams.planarNormSq_exitTimeSmall (p : LemonParams) {Φ : ℝ}
    (hΦ : Φ ∈ Set.Ioo (-p.ς) p.ς) {v : ℝ × ℝ} (hv : planarNormSq v = 1) :
    let t := p.exitTimeSmall (p.gammaLarge Φ) v
    planarNormSq ((p.gammaLarge Φ).1 + t * v.1, (p.gammaLarge Φ).2 + t * v.2) = p.r ^ 2 := by
  have hdisc : 0 ≤ planarDot (p.gammaLarge Φ) v ^ 2 + p.r ^ 2 - planarNormSq (p.gammaLarge Φ) := by
    linarith [sq_nonneg (planarDot (p.gammaLarge Φ) v), p.r_sq_sub_gammaLarge_pos hΦ]
  simpa [LemonParams.exitTimeSmall_def] using
    planarNormSq_add_exitTime_eq (c := (0, 0)) hv (by simpa using hdisc)

/-- Point `forwardHitSmallPt Φ θ` lies on the small circle $C_r$. -/
theorem LemonParams.planarNormSq_forwardHitSmallPt (p : LemonParams) {Φ : ℝ}
    (hΦ : Φ ∈ Set.Ioo (-p.ς) p.ς) (θ : ℝ) : planarNormSq (p.forwardHitSmallPt Φ θ) = p.r ^ 2 := by
  simpa [LemonParams.forwardHitSmallPt_def, LemonParams.forwardChordSmall_def] using
    p.planarNormSq_exitTimeSmall hΦ (planarNormSq_billiardVel Φ θ)

/-- Point `backwardExtSmallPt Φ θ` lies on the small circle $C_r$. -/
theorem LemonParams.planarNormSq_backwardExtSmallPt (p : LemonParams) {Φ : ℝ}
    (hΦ : Φ ∈ Set.Ioo (-p.ς) p.ς) (θ : ℝ) :
    planarNormSq (p.backwardExtSmallPt Φ θ) = p.r ^ 2 := by
  have h := p.planarNormSq_exitTimeSmall hΦ (v := -billiardVel Φ (Real.pi - θ))
    (by rw [planarNormSq_neg, planarNormSq_billiardVel])
  simpa [LemonParams.backwardExtSmallPt_def, LemonParams.backwardExcessSmall_def] using h

end ChordIdentities

/-! ### Section 3: Normal coordinates and angular sign comparisons -/

section NormalCoords

/-- Radial distance $\rho(\Phi) = \| \gamma_R(\Phi) \|$ is strictly positive. -/
theorem LemonParams.largeRadialDist_pos (p : LemonParams) (Φ : ℝ) : 0 < p.largeRadialDist Φ := by
  rw [LemonParams.largeRadialDist_def, planarNorm_apply, Real.sqrt_pos]
  have h2 : (p.gammaLarge Φ).1 ^ 2 + (p.gammaLarge Φ).2 ^ 2 =
      (p.R - p.centerDist * Real.cos Φ) ^ 2 + (p.centerDist * Real.sin Φ) ^ 2 := by
    rw [LemonParams.gammaLarge_def]
    linear_combination (p.R ^ 2 - p.centerDist ^ 2) * Real.sin_sq_add_cos_sq Φ
  nlinarith [sq_pos_of_pos (p.R_sub_centerDist_cos_pos Φ), sq_nonneg (p.centerDist * Real.sin Φ)]

/-- Explicit square-root formula for `largeRadialDist`. -/
theorem LemonParams.largeRadialDist_eq_sqrt (p : LemonParams) (Φ : ℝ) :
    p.largeRadialDist Φ =
      Real.sqrt (p.R ^ 2 + p.centerDist ^ 2 - 2 * p.centerDist * p.R * Real.cos Φ) := by
  rw [LemonParams.largeRadialDist_def, planarNorm_apply, LemonParams.gammaLarge_def]
  congr 1; linear_combination p.R ^ 2 * Real.sin_sq_add_cos_sq Φ

private lemma LemonParams.cos_lt_cos_of_mem_Ioo (p : LemonParams) {Φ : ℝ}
    (hΦ : Φ ∈ Set.Ioo (-p.ς) p.ς) : Real.cos p.ς < Real.cos Φ := by
  rw [← Real.cos_abs Φ]
  exact Real.strictAntiOn_cos ⟨abs_nonneg Φ, by linarith [abs_lt.mpr hΦ, p.ς_lt_pi_div_two,
    Real.pi_pos]⟩ ⟨p.ς_pos.le, by linarith [p.ς_lt_pi_div_two, Real.pi_pos]⟩ (abs_lt.mpr hΦ)

private lemma LemonParams.R_cos_sub_centerDist_pos_of_mem (p : LemonParams) {Φ : ℝ}
    (hΦ : Φ ∈ Set.Icc (-p.ς) p.ς) : 0 < p.R * Real.cos Φ - p.centerDist := by
  have hcos : Real.cos p.ς ≤ Real.cos Φ := by
    rw [← Real.cos_abs Φ]
    exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg Φ, by linarith [abs_le.mpr hΦ,
      p.ς_lt_pi_div_two, Real.pi_pos]⟩ ⟨p.ς_pos.le, by linarith [p.ς_lt_pi_div_two, Real.pi_pos]⟩
      (abs_le.mpr hΦ)
  rw [LemonParams.centerDist_def]
  nlinarith [mul_le_mul_of_nonneg_left hcos p.R_pos.le, mul_pos p.hr p.cos_ζ_pos]

private lemma LemonParams.gammaLarge_normSq_eq (p : LemonParams) (Φ : ℝ) :
    (p.R * Real.sin Φ) ^ 2 + (p.R * Real.cos Φ - p.centerDist) ^ 2 =
      (p.largeRadialDist Φ) ^ 2 := by
  rw [LemonParams.largeRadialDist_def, planarNorm_apply, Real.sq_sqrt (by positivity),
    LemonParams.gammaLarge_def]; ring

private lemma LemonParams.largeNormalAlpha_props (p : LemonParams) {Φ : ℝ}
    (hΦ : Φ ∈ Set.Ioo (-p.ς) p.ς) :
    let ψ := Real.arcsin (p.R * Real.sin Φ / p.largeRadialDist Φ)
    ψ = Real.arctan (p.R * Real.sin Φ / (p.R * Real.cos Φ - p.centerDist)) ∧
      Real.sin ψ = p.R * Real.sin Φ / p.largeRadialDist Φ ∧
      Real.cos ψ = (p.R * Real.cos Φ - p.centerDist) / p.largeRadialDist Φ := by
  intro ψ
  have hy := p.R_cos_sub_centerDist_pos_of_mem ⟨hΦ.1.le, hΦ.2.le⟩
  have hρ := p.largeRadialDist_pos Φ
  set x := p.R * Real.sin Φ; set y := p.R * Real.cos Φ - p.centerDist
  have hrt : Real.sqrt (1 + (x / y) ^ 2) = p.largeRadialDist Φ / y := by
    have h1 : 1 + (x / y) ^ 2 = (p.largeRadialDist Φ / y) ^ 2 := by
      have := p.gammaLarge_normSq_eq Φ; field_simp [hy.ne']; linarith
    rw [h1, Real.sqrt_sq (div_pos hρ hy).le]
  have hsin : Real.sin (Real.arctan (x / y)) = x / p.largeRadialDist Φ := by
    rw [Real.sin_arctan, hrt]; field_simp [hy.ne', hρ.ne']
  have hψ : ψ = Real.arctan (x / y) := by
    dsimp only [ψ]; rw [← hsin, Real.arcsin_sin (Real.neg_pi_div_two_lt_arctan _).le
      (Real.arctan_lt_pi_div_two _).le]
  refine ⟨hψ, by rw [hψ, hsin], by rw [hψ, Real.cos_arctan, hrt]; field_simp [hy.ne', hρ.ne']⟩

/-- Expression of `largeNormalDelta` via `Real.arctan` for $\Phi \in (-\varsigma, \varsigma)$. -/
theorem LemonParams.largeNormalDelta_eq_arctan (p : LemonParams) {Φ : ℝ}
    (hΦ : Φ ∈ Set.Ioo (-p.ς) p.ς) :
    p.largeNormalDelta Φ =
      Real.arctan (p.R * Real.sin Φ / (p.R * Real.cos Φ - p.centerDist)) - Φ := by
  rw [LemonParams.largeNormalDelta_def, (p.largeNormalAlpha_props hΦ).1]

/-- Bounds $0 \le \delta(\Phi) < \zeta$ for $\Phi \in [0, \varsigma)$, and $0 < \delta(\Phi)$
when $0 < \Phi$. -/
theorem LemonParams.largeNormalDelta_bounds (p : LemonParams) {Φ : ℝ} (hΦ0 : 0 ≤ Φ)
    (hΦ : Φ < p.ς) :
    0 ≤ p.largeNormalDelta Φ ∧ p.largeNormalDelta Φ < p.ζ ∧
      (0 < Φ → 0 < p.largeNormalDelta Φ) := by
  obtain ⟨hψ_eq, hsin_eq, hcos_eq⟩ := p.largeNormalAlpha_props ⟨by linarith [p.ς_pos], hΦ⟩
  set ψ := Real.arcsin (p.R * Real.sin Φ / p.largeRadialDist Φ)
  have hy := p.R_cos_sub_centerDist_pos_of_mem ⟨by linarith [p.ς_pos], hΦ.le⟩
  have hρ := p.largeRadialDist_pos Φ
  have hsin_nn := Real.sin_nonneg_of_nonneg_of_le_pi hΦ0 (by linarith [p.ς_lt_pi_div_two,
    Real.pi_pos])
  have hsin_lt : p.R * Real.sin Φ < p.r * Real.sin p.ζ := by
    rw [← p.R_mul_sin_ς]; exact mul_lt_mul_of_pos_left (Real.strictMonoOn_sin
      ⟨by linarith [Real.pi_pos], by linarith [p.ς_lt_pi_div_two]⟩
      ⟨by linarith [Real.pi_pos], p.ς_lt_pi_div_two.le⟩ hΦ) p.R_pos
  have hy_gt : p.r * Real.cos p.ζ < p.R * Real.cos Φ - p.centerDist := by
    have := Real.strictAntiOn_cos ⟨hΦ0, by linarith [p.ς_lt_pi_div_two, Real.pi_pos]⟩
      ⟨p.ς_pos.le, by linarith [p.ς_lt_pi_div_two, Real.pi_pos]⟩ hΦ
    rw [LemonParams.centerDist_def]; nlinarith [p.R_pos]
  have htan_lt : Real.tan ψ < Real.tan p.ζ := by
    rw [hψ_eq, Real.tan_arctan, Real.tan_eq_sin_div_cos, div_lt_div_iff₀ hy p.cos_ζ_pos]
    nlinarith [p.hr, p.cos_ζ_pos, mul_nonneg p.R_pos.le hsin_nn]
  have hψ_gt : -(Real.pi / 2) < ψ := hψ_eq ▸ Real.neg_pi_div_two_lt_arctan _
  have hψ_lt_ζ : ψ < p.ζ := (Real.strictMonoOn_tan.lt_iff_lt ⟨hψ_gt,
    hψ_eq ▸ Real.arctan_lt_pi_div_two _⟩ ⟨by linarith [p.hζ_pos, Real.pi_pos], p.hζ_lt⟩).mp htan_lt
  have hsin_delta : p.largeRadialDist Φ * Real.sin (ψ - Φ) = p.centerDist * Real.sin Φ := by
    rw [Real.sin_sub, hsin_eq, hcos_eq]; field_simp [hρ.ne']; ring
  have hdelta_nn : 0 ≤ ψ - Φ := by
    by_contra hlt; push Not at hlt
    have hs_neg : Real.sin (ψ - Φ) < 0 := by
      rw [← neg_neg (ψ - Φ), Real.sin_neg, neg_lt_zero]
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hΦ, p.ς_lt_pi_div_two, hψ_gt])
    linarith [mul_neg_of_pos_of_neg hρ hs_neg, mul_nonneg p.centerDist_pos.le hsin_nn]
  rw [LemonParams.largeNormalDelta_def]
  refine ⟨hdelta_nn, by linarith, fun hΦ_pos => ?_⟩
  have hsin_pos := Real.sin_pos_of_pos_of_lt_pi hΦ_pos (by linarith [p.ς_lt_pi_div_two,
    Real.pi_pos])
  by_contra hle; push Not at hle
  rw [le_antisymm hle hdelta_nn, Real.sin_zero, mul_zero] at hsin_delta
  linarith [mul_pos p.centerDist_pos hsin_pos]

/-- Exact trigonometric identity
$b \cos(\theta - \Phi) - R \cos \theta = -\rho(\Phi) \cos(\theta + \delta(\Phi))$. -/
theorem LemonParams.centerDist_cos_sub_R_cos_eq (p : LemonParams) {Φ : ℝ}
    (hΦ : Φ ∈ Set.Ioo (-p.ς) p.ς) (θ : ℝ) :
    p.centerDist * Real.cos (θ - Φ) - p.R * Real.cos θ =
      -p.largeRadialDist Φ * Real.cos (θ + p.largeNormalDelta Φ) := by
  obtain ⟨_, hsin_ψ, hcos_ψ⟩ := p.largeNormalAlpha_props hΦ
  have hρ_ne : p.largeRadialDist Φ ≠ 0 := (p.largeRadialDist_pos Φ).ne'
  rw [LemonParams.largeNormalDelta_def, Real.cos_add, Real.cos_sub, Real.sin_sub, Real.cos_sub,
    hsin_ψ, hcos_ψ]
  field_simp [hρ_ne]; linear_combination p.R * Real.cos θ * Real.sin_sq_add_cos_sq Φ

/-- Strict inequality $b \cos(\theta - \Phi) < R \cos \theta$ for
$\theta \in [0, \pi / 2 - \delta(\Phi))$. -/
theorem LemonParams.centerDist_cos_lt_R_cos_of_lt (p : LemonParams) {Φ : ℝ} (hΦ0 : 0 ≤ Φ)
    (hΦ : Φ < p.ς) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < Real.pi / 2 - p.largeNormalDelta Φ) :
    p.centerDist * Real.cos (θ - Φ) < p.R * Real.cos θ := by
  have hδ := p.largeNormalDelta_bounds hΦ0 hΦ
  have hcos_pos : 0 < Real.cos (θ + p.largeNormalDelta Φ) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos, hθ0, hδ.1], by linarith [hθ]⟩
  have hid := p.centerDist_cos_sub_R_cos_eq ⟨by linarith [p.ς_pos], hΦ⟩ θ
  linarith [mul_pos (p.largeRadialDist_pos Φ) hcos_pos]

/-- Reverse inequality $R \cos \theta \le b \cos(\theta - \Phi)$ for
$\theta \in [\pi / 2 - \delta(\Phi), \pi / 2]$. -/
theorem LemonParams.R_cos_le_centerDist_cos_of_ge (p : LemonParams) {Φ : ℝ} (hΦ0 : 0 ≤ Φ)
    (hΦ : Φ < p.ς) {θ : ℝ} (hθ_lo : Real.pi / 2 - p.largeNormalDelta Φ ≤ θ)
    (hθ_hi : θ ≤ Real.pi / 2) :
    p.R * Real.cos θ ≤ p.centerDist * Real.cos (θ - Φ) := by
  have hδ := p.largeNormalDelta_bounds hΦ0 hΦ
  have hs : 0 ≤ Real.sin (θ + p.largeNormalDelta Φ - Real.pi / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hδ.2.1, p.hζ_lt])
  have hc : Real.cos (θ + p.largeNormalDelta Φ) =
      -Real.sin (θ + p.largeNormalDelta Φ - Real.pi / 2) := by
    simpa [sub_add_cancel] using Real.cos_add_pi_div_two (θ + p.largeNormalDelta Φ - Real.pi / 2)
  have hid := p.centerDist_cos_sub_R_cos_eq ⟨by linarith [p.ς_pos], hΦ⟩ θ
  rw [hc] at hid; nlinarith [(p.largeRadialDist_pos Φ).le, hs]

/-- Forward transverse comparison $0 \le R \cos \theta - b \cos(\Phi + \theta)$ for
$\Phi \in [0, \varsigma)$ and $\theta \in [0, \pi / 2]$, strictly positive unless
$\Phi = 0$ and $\theta = \pi / 2$. -/
theorem LemonParams.R_cos_sub_centerDist_cos_add_nonneg (p : LemonParams) {Φ θ : ℝ}
    (hΦ0 : 0 ≤ Φ) (hΦ : Φ < p.ς) (hθ0 : 0 ≤ θ) (hθ : θ ≤ Real.pi / 2) :
    0 ≤ p.R * Real.cos θ - p.centerDist * Real.cos (Φ + θ) ∧
      ((0 < Φ ∨ θ < Real.pi / 2) → 0 < p.R * Real.cos θ - p.centerDist * Real.cos (Φ + θ)) := by
  have hcos_nn := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθ⟩
  rcases le_or_gt (Φ + θ) (Real.pi / 2) with hle | hgt
  · have hcle := Real.strictAntiOn_cos.antitoneOn ⟨hθ0, by linarith [Real.pi_pos]⟩
      ⟨by linarith, by linarith [Real.pi_pos]⟩ (by linarith : θ ≤ Φ + θ)
    refine ⟨by nlinarith [p.centerDist_lt_R, p.centerDist_pos], fun hne => ?_⟩
    rcases hne with hΦp | hθlt
    · have hclt := Real.strictAntiOn_cos ⟨hθ0, by linarith [Real.pi_pos]⟩
        ⟨by linarith, by linarith [Real.pi_pos]⟩ (by linarith : θ < Φ + θ)
      nlinarith [p.centerDist_lt_R, p.centerDist_pos]
    · have := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθlt⟩
      nlinarith [p.centerDist_lt_R, p.centerDist_pos]
  · have hs : 0 < Real.sin (Φ + θ - Real.pi / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [p.ς_lt_pi_div_two, hθ])
    have hcos_neg : Real.cos (Φ + θ) < 0 := by
      have := Real.cos_add_pi_div_two (Φ + θ - Real.pi / 2)
      rw [show Φ + θ = (Φ + θ - Real.pi / 2) + Real.pi / 2 by ring, this]; linarith
    have hpos : 0 < p.R * Real.cos θ - p.centerDist * Real.cos (Φ + θ) := by
      nlinarith [p.R_pos, p.centerDist_pos]
    exact ⟨hpos.le, fun _ => hpos⟩

end NormalCoords

/-! ### Section 4: Derivatives and monotonicity in $\theta$ and $\Phi$ -/

section ThetaAndPhiMonotonicity

private lemma hasDerivAt_sqrt_sq_add {a s : ℝ → ℝ} {a' s' x : ℝ}
    (ha : HasDerivAt a a' x) (hs : HasDerivAt s s' x) (hpos : 0 < a x ^ 2 + s x) :
    HasDerivAt (fun y ↦ Real.sqrt (a y ^ 2 + s y))
      ((a x * a' + s' / 2) / Real.sqrt (a x ^ 2 + s x)) x := by
  have hsq : HasDerivAt (fun y ↦ a y ^ 2 + s y) (2 * a x * a' + s') x := by
    simpa [pow_one] using ((ha.fun_pow 2).fun_add hs)
  refine (hsq.sqrt hpos.ne').congr_deriv ?_
  have hd : Real.sqrt (a x ^ 2 + s x) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp [hd]

private lemma hasDerivAt_neg_add_sqrt {a s : ℝ → ℝ} {a' s' x : ℝ}
    (ha : HasDerivAt a a' x) (hs : HasDerivAt s s' x) (hpos : 0 < a x ^ 2 + s x) :
    HasDerivAt (fun y ↦ -a y + Real.sqrt (a y ^ 2 + s y))
      ((-(-a x + Real.sqrt (a x ^ 2 + s x)) * a' + s' / 2) / Real.sqrt (a x ^ 2 + s x)) x := by
  refine (ha.fun_neg.fun_add (hasDerivAt_sqrt_sq_add ha hs hpos)).congr_deriv ?_
  have hd : Real.sqrt (a x ^ 2 + s x) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp [hd]; ring

private lemma LemonParams.hasDerivAt_r_sq_sub_gammaLarge (p : LemonParams) (Φ : ℝ) :
    HasDerivAt (fun u ↦ 2 * p.centerDist * p.R * (Real.cos u - Real.cos p.ς))
      (-2 * p.centerDist * p.R * Real.sin Φ) Φ :=
  (((Real.hasDerivAt_cos Φ).fun_sub (hasDerivAt_const Φ (Real.cos p.ς))).const_mul
    (2 * p.centerDist * p.R)).congr_deriv (by ring)

private lemma LemonParams.hasDerivAt_chord (p : LemonParams) {Φ x s' : ℝ}
    (hΦ : Φ ∈ Set.Ioo (-p.ς) p.ς) {a s f : ℝ → ℝ} {a' : ℝ}
    (ha : HasDerivAt a a' x) (hs : HasDerivAt s s' x)
    (hs_eq : s x = 2 * p.centerDist * p.R * (Real.cos Φ - Real.cos p.ς))
    (hf : ∀ y, f y = -a y + Real.sqrt (a y ^ 2 + s y)) :
    HasDerivAt f ((-(f x) * a' + s' / 2) / Real.sqrt (a x ^ 2 + s x)) x := by
  have hpos : 0 < a x ^ 2 + s x := by
    have := p.r_sq_sub_gammaLarge_pos hΦ; rw [p.r_sq_sub_gammaLarge_eq, ← hs_eq] at this; positivity
  refine ((funext fun y ↦ (hf y).symm) ▸ hasDerivAt_neg_add_sqrt ha hs hpos).congr_deriv ?_
  rw [hf x]

/-- Exact derivative of $\theta \mapsto \tau_1(\Phi, \theta)$ for
$\Phi \in (-\varsigma, \varsigma)$:
$\frac{\partial \tau_1}{\partial \theta} =
  \frac{(R \cos \theta - b \cos(\Phi + \theta)) \tau_1}{d_2}$. -/
theorem LemonParams.hasDerivAt_forwardChordSmall_theta (p : LemonParams) {Φ : ℝ}
    (hΦ : Φ ∈ Set.Ioo (-p.ς) p.ς) (θ : ℝ) :
    HasDerivAt (fun t ↦ p.forwardChordSmall Φ t)
      ((p.R * Real.cos θ - p.centerDist * Real.cos (Φ + θ)) *
        p.forwardChordSmall Φ θ / p.forwardHalfChordSmall Φ θ) θ := by
  let a : ℝ → ℝ := fun t ↦ p.centerDist * Real.sin (Φ + t) - p.R * Real.sin t
  have ha : HasDerivAt a (p.centerDist * Real.cos (Φ + θ) - p.R * Real.cos θ) θ :=
    ((((hasDerivAt_const θ Φ).fun_add (hasDerivAt_id θ)).sin.const_mul p.centerDist).fun_sub
      ((Real.hasDerivAt_sin θ).const_mul p.R)).congr_deriv (by simp)
  refine (p.hasDerivAt_chord hΦ ha (hasDerivAt_const θ _) rfl fun t ↦ by
    rw [p.forwardChordSmall_eq, p.forwardHalfChordSmall_eq_sqrt]).congr_deriv ?_
  dsimp only [a]; rw [← p.forwardHalfChordSmall_eq_sqrt]; ring

/-- Strict monotonicity of $\theta \mapsto \tau_1(\Phi, \theta)$ on
$[\arcsin(2r / R), \pi / 2]$ for fixed $\Phi \in [0, \varsigma)$. -/
theorem LemonParams.strictMonoOn_forwardChordSmall_theta (p : LemonParams) {Φ : ℝ}
    (hΦ0 : 0 ≤ Φ) (hΦ : Φ < p.ς) :
    StrictMonoOn (fun θ ↦ p.forwardChordSmall Φ θ)
      (Set.Icc (Real.arcsin (2 * p.r / p.R)) (Real.pi / 2)) := by
  have hΦ_Ioo : Φ ∈ Set.Ioo (-p.ς) p.ς := ⟨by linarith [p.ς_pos], hΦ⟩
  have hderiv := fun t ↦ p.hasDerivAt_forwardChordSmall_theta hΦ_Ioo t
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (continuous_iff_continuousAt.mpr fun t ↦
    (hderiv t).continuousAt).continuousOn fun t ht ↦ ?_
  rw [interior_Icc] at ht; rw [(hderiv t).deriv]
  have h0 := Real.arcsin_nonneg.mpr (div_nonneg (mul_nonneg zero_le_two p.hr.le) p.R_pos.le)
  have hnum := (p.R_cos_sub_centerDist_cos_add_nonneg hΦ0 hΦ (by linarith [ht.1]) ht.2.le).2
    (Or.inr ht.2)
  exact div_pos (mul_pos hnum (p.forwardChordSmall_pos hΦ_Ioo t)) (p.forwardHalfChordSmall_pos
    hΦ_Ioo t)

/-- Exact derivative of $\theta \mapsto L_0(\Phi, \theta)$ for $\Phi \in (-\varsigma, \varsigma)$:
$\frac{\partial L_0}{\partial \theta} = \frac{(b \cos(\theta - \Phi) - R \cos \theta) L_0}{d_0}$. -/
theorem LemonParams.hasDerivAt_backwardExcessSmall_theta (p : LemonParams) {Φ : ℝ}
    (hΦ : Φ ∈ Set.Ioo (-p.ς) p.ς) (θ : ℝ) :
    HasDerivAt (fun t ↦ p.backwardExcessSmall Φ t)
      ((p.centerDist * Real.cos (θ - Φ) - p.R * Real.cos θ) *
        p.backwardExcessSmall Φ θ / p.backwardHalfChordSmall Φ θ) θ := by
  let a : ℝ → ℝ := fun t ↦ p.R * Real.sin t - p.centerDist * Real.sin (t - Φ)
  have ha : HasDerivAt a (p.R * Real.cos θ - p.centerDist * Real.cos (θ - Φ)) θ :=
    (((Real.hasDerivAt_sin θ).const_mul p.R).fun_sub (((hasDerivAt_id θ).fun_sub
      (hasDerivAt_const θ Φ)).sin.const_mul p.centerDist)).congr_deriv (by simp)
  refine (p.hasDerivAt_chord hΦ ha (hasDerivAt_const θ _) rfl fun t ↦ by
    rw [p.backwardExcessSmall_eq_formula, p.backwardHalfChordSmall_eq_sqrt]).congr_deriv ?_
  dsimp only [a]; rw [← p.backwardHalfChordSmall_eq_sqrt]; ring

/-- Strict anti-monotonicity of $\theta \mapsto L_0(\Phi, \theta)$ on
$[\arcsin(2r / R), \pi / 2 - \delta(\Phi)]$ for fixed $\Phi \in [0, \varsigma)$. -/
theorem LemonParams.strictAntiOn_backwardExcessSmall_theta (p : LemonParams) {Φ : ℝ}
    (hΦ0 : 0 ≤ Φ) (hΦ : Φ < p.ς) :
    StrictAntiOn (fun θ ↦ p.backwardExcessSmall Φ θ)
      (Set.Icc (Real.arcsin (2 * p.r / p.R)) (Real.pi / 2 - p.largeNormalDelta Φ)) := by
  have hΦ_Ioo : Φ ∈ Set.Ioo (-p.ς) p.ς := ⟨by linarith [p.ς_pos], hΦ⟩
  have hderiv := fun t ↦ p.hasDerivAt_backwardExcessSmall_theta hΦ_Ioo t
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (continuous_iff_continuousAt.mpr fun t ↦
    (hderiv t).continuousAt).continuousOn fun t ht ↦ ?_
  rw [interior_Icc] at ht; rw [(hderiv t).deriv]
  have h0 := Real.arcsin_nonneg.mpr (div_nonneg (mul_nonneg zero_le_two p.hr.le) p.R_pos.le)
  have hnum := sub_neg.mpr (p.centerDist_cos_lt_R_cos_of_lt hΦ0 hΦ (by linarith [ht.1]) ht.2)
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hnum (p.backwardExcessSmall_pos hΦ_Ioo t))
    (p.backwardHalfChordSmall_pos hΦ_Ioo t)

/-- Exact derivative of $\Phi \mapsto \tau_1(\Phi, \theta)$ for $\Phi \in (-\varsigma, \varsigma)$:
$\frac{\partial \tau_1}{\partial \Phi} = -\frac{b x_Q}{d_2}$. -/
theorem LemonParams.hasDerivAt_forwardChordSmall_phi (p : LemonParams) {Φ : ℝ}
    (hΦ : Φ ∈ Set.Ioo (-p.ς) p.ς) (θ : ℝ) :
    HasDerivAt (fun u ↦ p.forwardChordSmall u θ)
      (-p.centerDist * (p.forwardHitSmallPt Φ θ).1 / p.forwardHalfChordSmall Φ θ) Φ := by
  let a : ℝ → ℝ := fun u ↦ p.centerDist * Real.sin (u + θ) - p.R * Real.sin θ
  have ha : HasDerivAt a (p.centerDist * Real.cos (Φ + θ)) Φ :=
    ((((hasDerivAt_id Φ).fun_add (hasDerivAt_const Φ θ)).sin.const_mul p.centerDist).fun_sub
      (hasDerivAt_const Φ (p.R * Real.sin θ))).congr_deriv (by simp)
  refine (p.hasDerivAt_chord hΦ ha (p.hasDerivAt_r_sq_sub_gammaLarge Φ) rfl fun u ↦ by
    rw [p.forwardChordSmall_eq, p.forwardHalfChordSmall_eq_sqrt]).congr_deriv ?_
  dsimp only [a]; rw [← p.forwardHalfChordSmall_eq_sqrt, p.forwardHitSmallPt_def,
    p.forwardChordSmall_eq, LemonParams.gammaLarge_def, billiardVel_apply]; ring

/-- Strict anti-monotonicity of $\Phi \mapsto \tau_1(\Phi, \theta)$ on any convex subinterval
of $(-\varsigma, \varsigma)$ where $x_Q > 0$ on the interior. -/
theorem LemonParams.strictAntiOn_forwardChordSmall_phi (p : LemonParams) {θ : ℝ} {I : Set ℝ}
    (hI_conv : Convex ℝ I) (hI_sub : I ⊆ Set.Ioo (-p.ς) p.ς)
    (hx_pos : ∀ Φ ∈ interior I, 0 < (p.forwardHitSmallPt Φ θ).1) :
    StrictAntiOn (fun Φ ↦ p.forwardChordSmall Φ θ) I := by
  refine strictAntiOn_of_deriv_neg hI_conv (fun Φ hΦ ↦ (p.hasDerivAt_forwardChordSmall_phi
    (hI_sub hΦ) θ).continuousAt.continuousWithinAt) fun Φ hΦ ↦ ?_
  have hΦ_Ioo := hI_sub (interior_subset hΦ)
  rw [(p.hasDerivAt_forwardChordSmall_phi hΦ_Ioo θ).deriv]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos p.centerDist_pos)
    (hx_pos Φ hΦ)) (p.forwardHalfChordSmall_pos hΦ_Ioo θ)

/-- Exact derivative of $\Phi \mapsto L_0(\Phi, \theta)$ for $\Phi \in (-\varsigma, \varsigma)$:
$\frac{\partial L_0}{\partial \Phi} = -\frac{b x_T}{d_0}$. -/
theorem LemonParams.hasDerivAt_backwardExcessSmall_phi (p : LemonParams) {Φ : ℝ}
    (hΦ : Φ ∈ Set.Ioo (-p.ς) p.ς) (θ : ℝ) :
    HasDerivAt (fun u ↦ p.backwardExcessSmall u θ)
      (-p.centerDist * (p.backwardExtSmallPt Φ θ).1 / p.backwardHalfChordSmall Φ θ) Φ := by
  let a : ℝ → ℝ := fun u ↦ p.R * Real.sin θ - p.centerDist * Real.sin (θ - u)
  have ha : HasDerivAt a (p.centerDist * Real.cos (θ - Φ)) Φ :=
    ((hasDerivAt_const Φ (p.R * Real.sin θ)).fun_sub (((hasDerivAt_const Φ θ).fun_sub
      (hasDerivAt_id Φ)).sin.const_mul p.centerDist)).congr_deriv (by simp)
  refine (p.hasDerivAt_chord hΦ ha (p.hasDerivAt_r_sq_sub_gammaLarge Φ) rfl fun u ↦ by
    rw [p.backwardExcessSmall_eq_formula, p.backwardHalfChordSmall_eq_sqrt]).congr_deriv ?_
  dsimp only [a]; rw [← p.backwardHalfChordSmall_eq_sqrt, p.backwardExtSmallPt_def,
    p.backwardExcessSmall_eq_formula, LemonParams.gammaLarge_def, neg_billiardVel_pi_sub_apply]
  ring

/-- Strict anti-monotonicity of $\Phi \mapsto L_0(\Phi, \theta)$ on any convex subinterval
of $(-\varsigma, \varsigma)$ where $x_T > 0$ on the interior. -/
theorem LemonParams.strictAntiOn_backwardExcessSmall_phi (p : LemonParams) {θ : ℝ} {I : Set ℝ}
    (hI_conv : Convex ℝ I) (hI_sub : I ⊆ Set.Ioo (-p.ς) p.ς)
    (hx_pos : ∀ Φ ∈ interior I, 0 < (p.backwardExtSmallPt Φ θ).1) :
    StrictAntiOn (fun Φ ↦ p.backwardExcessSmall Φ θ) I := by
  refine strictAntiOn_of_deriv_neg hI_conv (fun Φ hΦ ↦ (p.hasDerivAt_backwardExcessSmall_phi
    (hI_sub hΦ) θ).continuousAt.continuousWithinAt) fun Φ hΦ ↦ ?_
  have hΦ_Ioo := hI_sub (interior_subset hΦ)
  rw [(p.hasDerivAt_backwardExcessSmall_phi hΦ_Ioo θ).deriv]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos p.centerDist_pos)
    (hx_pos Φ hΦ)) (p.backwardHalfChordSmall_pos hΦ_Ioo θ)

/-- Exact derivative of $\Phi \mapsto \tau_0(\Phi, \theta)$ for $\Phi \in (-\varsigma, \varsigma)$:
$\frac{\partial \tau_0}{\partial \Phi} = -\frac{b x_{T_0}}{d_0}$. -/
theorem LemonParams.hasDerivAt_backwardChordSmall_phi (p : LemonParams) {Φ : ℝ}
    (hΦ : Φ ∈ Set.Ioo (-p.ς) p.ς) (θ : ℝ) :
    HasDerivAt (fun u ↦ p.backwardChordSmall u θ)
      (-p.centerDist * (p.backwardHitSmallPt Φ θ).1 / p.backwardHalfChordSmall Φ θ) Φ := by
  have hfwd := p.hasDerivAt_forwardChordSmall_phi (Φ := -Φ)
    ⟨by linarith [hΦ.2], by linarith [hΦ.1]⟩ θ
  have hfun : (fun u ↦ p.forwardChordSmall (-u) θ) = fun u ↦ p.backwardChordSmall u θ :=
    funext fun u ↦ (p.backwardChordSmall_eq_forwardChordSmall_neg u θ).symm
  rw [← hfun]; refine (hfwd.comp Φ (hasDerivAt_id Φ).neg).congr_deriv ?_
  rw [p.backwardHitSmallPt_fst_eq_neg, p.backwardHalfChordSmall_eq_forwardHalfChordSmall_neg]; ring

/-- Strict monotonicity of $\Phi \mapsto \tau_0(\Phi, \theta)$ on any convex subinterval
of $(-\varsigma, \varsigma)$ where $x_{T_0} < 0$ on the interior. -/
theorem LemonParams.strictMonoOn_backwardChordSmall_phi (p : LemonParams) {θ : ℝ} {I : Set ℝ}
    (hI_conv : Convex ℝ I) (hI_sub : I ⊆ Set.Ioo (-p.ς) p.ς)
    (hx_neg : ∀ Φ ∈ interior I, (p.backwardHitSmallPt Φ θ).1 < 0) :
    StrictMonoOn (fun Φ ↦ p.backwardChordSmall Φ θ) I := by
  refine strictMonoOn_of_deriv_pos hI_conv (fun Φ hΦ ↦ (p.hasDerivAt_backwardChordSmall_phi
    (hI_sub hΦ) θ).continuousAt.continuousWithinAt) fun Φ hΦ ↦ ?_
  have hΦ_Ioo := hI_sub (interior_subset hΦ)
  rw [(p.hasDerivAt_backwardChordSmall_phi hΦ_Ioo θ).deriv]
  exact div_pos (mul_pos_of_neg_of_neg (neg_neg_of_pos p.centerDist_pos) (hx_neg Φ hΦ))
    (p.backwardHalfChordSmall_pos hΦ_Ioo θ)

/-- Exact derivative of $\Phi \mapsto d_0(\Phi, \theta)$ for $\Phi \in (-\varsigma, \varsigma)$:
$\frac{\partial d_0}{\partial \Phi} =
\frac{b \sin(\theta - \Phi) (R \cos \theta - b \cos(\theta - \Phi))}{d_0}$. -/
theorem LemonParams.hasDerivAt_backwardHalfChordSmall_phi (p : LemonParams) {Φ : ℝ}
    (hΦ : Φ ∈ Set.Ioo (-p.ς) p.ς) (θ : ℝ) :
    HasDerivAt (fun u ↦ p.backwardHalfChordSmall u θ)
      (p.centerDist * Real.sin (θ - Φ) *
        (p.R * Real.cos θ - p.centerDist * Real.cos (θ - Φ)) /
        p.backwardHalfChordSmall Φ θ) Φ := by
  let a : ℝ → ℝ := fun u ↦ p.R * Real.sin θ - p.centerDist * Real.sin (θ - u)
  have ha : HasDerivAt a (p.centerDist * Real.cos (θ - Φ)) Φ :=
    ((hasDerivAt_const Φ (p.R * Real.sin θ)).fun_sub (((hasDerivAt_const Φ θ).fun_sub
      (hasDerivAt_id Φ)).sin.const_mul p.centerDist)).congr_deriv (by simp)
  have hpos : 0 < a Φ ^ 2 + 2 * p.centerDist * p.R * (Real.cos Φ - Real.cos p.ς) := by
    have := p.r_sq_sub_gammaLarge_pos hΦ; rw [p.r_sq_sub_gammaLarge_eq] at this; positivity
  have hfun : (fun u ↦ Real.sqrt (a u ^ 2 + 2 * p.centerDist * p.R * (Real.cos u - Real.cos p.ς))) =
      fun u ↦ p.backwardHalfChordSmall u θ := funext fun u ↦ (p.backwardHalfChordSmall_eq_sqrt
        u θ).symm
  refine (hfun ▸ hasDerivAt_sqrt_sq_add ha (p.hasDerivAt_r_sq_sub_gammaLarge Φ) hpos).congr_deriv ?_
  rw [p.backwardHalfChordSmall_eq_sqrt]
  have hid : Real.sin θ * Real.cos (θ - Φ) - Real.sin Φ = Real.sin (θ - Φ) * Real.cos θ := by
    have hs1 := Real.sin_add (θ - Φ) Φ; rw [sub_add_cancel] at hs1
    have hc1 := Real.cos_add Φ (θ - Φ); rw [add_sub_cancel] at hc1
    rw [hs1, hc1]; linear_combination Real.sin Φ * Real.sin_sq_add_cos_sq (θ - Φ)
  dsimp only [a]; linear_combination p.centerDist * p.R * hid / Real.sqrt ((p.R * Real.sin θ -
    p.centerDist * Real.sin (θ - Φ)) ^ 2 + 2 * p.centerDist * p.R * (Real.cos Φ - Real.cos p.ς))

private lemma two_mul_le_pi_mul_sin {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ Real.pi / 2) :
    2 * x ≤ Real.pi * Real.sin x := by
  calc 2 * x = Real.pi * (2 / Real.pi * x) := by field_simp [Real.pi_pos.ne']
    _ ≤ Real.pi * Real.sin x := mul_le_mul_of_nonneg_left (Real.mul_le_sin hx0 hx) Real.pi_pos.le

private lemma LemonParams.standing_angle_bounds (p : LemonParams)
    (hζ : p.ζ < Real.arctan (1 / 3)) (hR : 1700 * p.r < p.R) :
    p.ς < 1 / 1000 ∧ Real.arcsin (Real.sqrt (4 * p.r / p.R)) < 1 / 10 ∧
      p.ζ < 2 / 5 ∧ 9 / 10 < Real.cos p.ζ ∧ p.ς < Real.arcsin (2 * p.r / p.R) ∧
      Real.arcsin (2 * p.r / p.R) < Real.arcsin (Real.sqrt (4 * p.r / p.R)) := by
  have hpi := Real.pi_lt_d2
  have hζ_lt : p.ζ < 2 / 5 := by linarith [hζ.trans arctan_one_third_lt_pi_div_eight]
  have hcos_gt : 9 / 10 < Real.cos p.ζ := by
    have htan := Real.strictMonoOn_tan ⟨by linarith [p.hζ_pos, Real.pi_pos], p.hζ_lt⟩
      ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩ hζ
    rw [Real.tan_arctan, Real.tan_eq_sin_div_cos] at htan
    have hsin := (div_lt_iff₀ p.cos_ζ_pos).mp htan
    nlinarith [p.sin_ζ_pos, p.cos_ζ_pos, Real.sin_sq_add_cos_sq p.ζ]
  have hpr : 0 < p.r / p.R := div_pos p.hr p.R_pos
  have hdiv : p.r / p.R < 1 / 1700 := (div_lt_div_iff₀ p.R_pos (by norm_num)).mpr (by linarith)
  have hς_sin : Real.sin p.ς < 1 / 1700 := by
    rw [LemonParams.ς_def, Real.sin_arcsin (by linarith [mul_nonneg hpr.le p.sin_ζ_pos.le])
      (by nlinarith [Real.sin_le_one p.ζ, p.sin_ζ_pos, hpr])]
    nlinarith [Real.sin_le_one p.ζ, p.sin_ζ_pos, hpr]
  have hς_lt : p.ς < 1 / 1000 := by
    have := two_mul_le_pi_mul_sin p.ς_pos.le p.ς_lt_pi_div_two.le; nlinarith [Real.pi_pos]
  have hsq_lt : Real.sqrt (4 * p.r / p.R) < 1 / 20 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 20)]
    refine Real.sqrt_lt_sqrt (div_nonneg (mul_nonneg (by norm_num) p.hr.le) p.R_pos.le) ?_
    rw [div_lt_iff₀ p.R_pos, show (1 / 20 : ℝ) ^ 2 = 1 / 400 by norm_num]; linarith [p.hr]
  have hθhi_lt : Real.arcsin (Real.sqrt (4 * p.r / p.R)) < 1 / 10 := by
    have h1 : 2 * Real.arcsin (Real.sqrt (4 * p.r / p.R)) ≤
        Real.pi * Real.sin (Real.arcsin (Real.sqrt (4 * p.r / p.R))) :=
      two_mul_le_pi_mul_sin (Real.arcsin_nonneg.mpr (Real.sqrt_nonneg _))
        (Real.arcsin_le_pi_div_two _)
    rw [Real.sin_arcsin (by linarith [Real.sqrt_nonneg (4 * p.r / p.R)]) (by linarith)] at h1
    nlinarith [Real.pi_pos]
  have h2rR_nn : 0 ≤ 2 * p.r / p.R := div_nonneg (mul_nonneg zero_le_two p.hr.le) p.R_pos.le
  have h4 : 4 * p.r / p.R = 4 * (p.r / p.R) := by ring
  have h2 : 2 * p.r / p.R = 2 * (p.r / p.R) := by ring
  have h2rR_lt_sq : 2 * p.r / p.R < Real.sqrt (4 * p.r / p.R) := by
    rw [← Real.sqrt_sq h2rR_nn]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith [hpr, h4, h2])
  have hς_lt_2rR : p.ς < Real.arcsin (2 * p.r / p.R) := by
    rw [LemonParams.ς_def]
    exact Real.arcsin_lt_arcsin (by linarith [mul_nonneg hpr.le p.sin_ζ_pos.le])
      (by nlinarith [Real.sin_le_one p.ζ, p.sin_ζ_pos, hpr, h2]) (by linarith)
  exact ⟨hς_lt, hθhi_lt, hζ_lt, hcos_gt, hς_lt_2rR,
    Real.arcsin_lt_arcsin (by linarith [h2rR_nn]) h2rR_lt_sq (by linarith)⟩

/-- Under $0 < \zeta < \arctan(1/3)$ and $1700 r < R$, for any $\Phi \in (-\varsigma, \varsigma)$
and $0 < \theta \le \arcsin(\sqrt{4r/R})$: $R \cos \theta - b \cos(\theta - \Phi) > 0$,
both small-circle hits lie in the lower semicircle, and $\Phi \mapsto d_0(\Phi, \theta)$ is
strictly increasing on any convex subinterval where $\Phi < \theta$ on the interior. -/
theorem LemonParams.small_theta_lower_semicircle_and_R_cos_gt (p : LemonParams)
    (hζ : p.ζ < Real.arctan (1 / 3)) (hR : 1700 * p.r < p.R) {Φ θ : ℝ}
    (hΦ : Φ ∈ Set.Ioo (-p.ς) p.ς) (hθ0 : 0 < θ)
    (hθ : θ ≤ Real.arcsin (Real.sqrt (4 * p.r / p.R))) :
    0 < p.R * Real.cos θ - p.centerDist * Real.cos (θ - Φ) ∧
      (p.forwardHitSmallPt Φ θ).2 < 0 ∧ (p.backwardExtSmallPt Φ θ).2 < 0 := by
  obtain ⟨hς_lt, hθhi_lt, _, hcos_gt, _, _⟩ := p.standing_angle_bounds hζ hR
  have hcos_diff : 0 < p.R * Real.cos θ - p.centerDist * Real.cos (θ - Φ) := by
    rcases le_or_gt 0 Φ with h0 | h0
    · linarith [p.centerDist_cos_lt_R_cos_of_lt h0 hΦ.2 hθ0.le (by linarith [Real.pi_gt_three,
        (p.largeNormalDelta_bounds h0 hΦ.2).2.1])]
    · have hclt := Real.strictAntiOn_cos ⟨hθ0.le, by linarith [Real.pi_gt_three]⟩
        ⟨by linarith, by linarith [Real.pi_gt_three, hΦ.1]⟩ (by linarith : θ < θ - Φ)
      have hcp : 0 < Real.cos (θ - Φ) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ0,
        h0], by linarith [Real.pi_gt_three, hθ, hθhi_lt, hΦ.1, hς_lt]⟩
      nlinarith [p.centerDist_lt_R, p.centerDist_pos]
  have hyP : (p.gammaLarge Φ).2 < -(9 / 10 : ℝ) * p.r := by
    have := p.cos_lt_cos_of_mem_Ioo hΦ
    rw [LemonParams.gammaLarge_def, LemonParams.centerDist_def]; nlinarith [p.R_pos, p.hr]
  have hchord_le : ∀ (v : ℝ × ℝ) (t : ℝ), planarNormSq v = 1 → 0 < t →
      planarNormSq ((p.gammaLarge Φ).1 + t * v.1, (p.gammaLarge Φ).2 + t * v.2) = p.r ^ 2 →
      t ≤ 2 * p.r := by
    intro v t hv ht hnorm; rw [planarNormSq_apply] at hv hnorm
    have hP : (p.gammaLarge Φ).1 ^ 2 + (p.gammaLarge Φ).2 ^ 2 < p.r ^ 2 := by
      simpa [planarNormSq_apply] using p.planarNormSq_gammaLarge_lt_r_sq hΦ
    have htv : (t * v.1) ^ 2 + (t * v.2) ^ 2 = t ^ 2 := by linear_combination t ^ 2 * hv
    have hsq : t ^ 2 ≤ (2 * p.r) ^ 2 := by
      nlinarith [sq_nonneg ((p.gammaLarge Φ).1 * 2 + t * v.1),
        sq_nonneg ((p.gammaLarge Φ).2 * 2 + t * v.2), p.hr, htv]
    nlinarith [p.hr, ht]
  have hτ_le := hchord_le _ _ (planarNormSq_billiardVel Φ θ) (p.forwardChordSmall_pos hΦ θ)
    (by simpa [LemonParams.forwardHitSmallPt_def] using p.planarNormSq_forwardHitSmallPt hΦ θ)
  have hyQ : (p.forwardHitSmallPt Φ θ).2 < 0 := by
    rw [LemonParams.forwardHitSmallPt_def, billiardVel_apply]
    have hsin_ub : Real.sin (Φ + θ) ≤ 11 / 100 := (le_abs_self _).trans
      (Real.abs_sin_le_abs.trans (abs_lt.mpr ⟨by linarith [hΦ.1], by linarith [hΦ.2]⟩).le)
    nlinarith [p.forwardChordSmall_pos hΦ θ, p.hr]
  have hyT : (p.backwardExtSmallPt Φ θ).2 < 0 := by
    rw [LemonParams.backwardExtSmallPt_def, neg_billiardVel_pi_sub_apply]
    rcases le_or_gt 0 (θ - Φ) with h0 | h0
    · have := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_gt_three, hΦ.1])
      nlinarith [(p.backwardExcessSmall_pos hΦ θ).le, p.hr]
    · have hL_le := hchord_le _ _
        (by rw [planarNormSq_neg (billiardVel Φ (Real.pi - θ)), planarNormSq_billiardVel])
        (p.backwardExcessSmall_pos hΦ θ)
        (by simpa [LemonParams.backwardExtSmallPt_def] using p.planarNormSq_backwardExtSmallPt hΦ θ)
      have hneg_sin : -Real.sin (θ - Φ) ≤ 11 / 100 := by
        linarith [neg_le_abs (Real.sin (θ - Φ)), Real.abs_sin_le_abs (x := θ - Φ),
          (abs_lt.mpr ⟨by linarith [hΦ.2], by linarith [hΦ.1]⟩ : |θ - Φ| < 11 / 100).le]
      nlinarith [p.backwardExcessSmall_pos hΦ θ, p.hr]
  exact ⟨hcos_diff, hyQ, hyT⟩

/-- Strict monotonicity of $\Phi \mapsto d_0(\Phi, \theta)$ on any convex subinterval of
$(-\varsigma, \varsigma)$ with $\Phi < \theta$ on the interior, when $0 < \zeta < \arctan(1/3)$,
$1700 r < R$, and $0 < \theta < \arcsin(\sqrt{4r/R})$. -/
theorem LemonParams.strictMonoOn_backwardHalfChordSmall_phi (p : LemonParams)
    (hζ : p.ζ < Real.arctan (1 / 3)) (hR : 1700 * p.r < p.R) {θ : ℝ} (hθ0 : 0 < θ)
    (hθ : θ < Real.arcsin (Real.sqrt (4 * p.r / p.R))) {I : Set ℝ} (hI_conv : Convex ℝ I)
    (hI_sub : I ⊆ Set.Ioo (-p.ς) p.ς) (hΦ_lt : ∀ Φ ∈ interior I, Φ < θ) :
    StrictMonoOn (fun Φ ↦ p.backwardHalfChordSmall Φ θ) I := by
  obtain ⟨hς_lt, hθhi_lt, _, _, _, _⟩ := p.standing_angle_bounds hζ hR
  refine strictMonoOn_of_deriv_pos hI_conv (fun Φ hΦ ↦ (p.hasDerivAt_backwardHalfChordSmall_phi
    (hI_sub hΦ) θ).continuousAt.continuousWithinAt) fun Φ hΦ ↦ ?_
  have hΦ_Ioo := hI_sub (interior_subset hΦ)
  rw [(p.hasDerivAt_backwardHalfChordSmall_phi hΦ_Ioo θ).deriv]
  have hsin_pos : 0 < Real.sin (θ - Φ) := Real.sin_pos_of_pos_of_lt_pi (by linarith [hΦ_lt Φ hΦ])
    (by linarith [hθ, hθhi_lt, hς_lt, hΦ_Ioo.1, Real.pi_gt_three])
  exact div_pos (mul_pos (mul_pos p.centerDist_pos hsin_pos)
    (p.small_theta_lower_semicircle_and_R_cos_gt hζ hR hΦ_Ioo hθ0 hθ.le).1)
    (p.backwardHalfChordSmall_pos hΦ_Ioo θ)

/-- Incoming geometric bounds for $(\Phi, \theta) \in M_R^{\mathrm{in}}$ with
$0 < \theta < \arcsin(\sqrt{4r/R})$: $x_{T_0} < 0$, $y_{T_0} < 0$, and $y_S < y_{T_0} < 0$
where $y_S = b - R \cos \theta / \cos(\theta - \Phi)$. -/
theorem LemonParams.backwardHitSmallPt_neg_of_mem_incoming (p : LemonParams)
    (hζ : p.ζ < Real.arctan (1 / 3)) (hR : 1700 * p.r < p.R) {Φ θ : ℝ}
    (hx : LemonPhase.large Φ θ ∈ p.largeComponentInt ∩ p.billiardMap '' p.smallComponentInt)
    (hθ : θ < Real.arcsin (Real.sqrt (4 * p.r / p.R))) :
    Φ < θ ∧ θ - Φ < Real.pi / 2 ∧
      (p.backwardHitSmallPt Φ θ).1 < 0 ∧ (p.backwardHitSmallPt Φ θ).2 < 0 ∧
      p.centerDist - p.R * Real.cos θ / Real.cos (θ - Φ) < (p.backwardHitSmallPt Φ θ).2 := by
  obtain ⟨hς_lt, hθhi_lt, hζ_lt, _, _, _⟩ := p.standing_angle_bounds hζ hR
  obtain ⟨Φ', θ', h_eq, hΦ', hθ', hψ'⟩ := (p.mem_large_inter_billiardMap_image_small_iff _).mp hx
  injection h_eq with hΦ_eq hθ_eq; subst hΦ_eq hθ_eq
  have hΦ_lt_θ : Φ < θ := by linarith [hΦ'.2, hψ'.2]
  have hdiff_lt : θ - Φ < Real.pi / 2 := by linarith [Real.pi_gt_three, hΦ'.1]
  have hsin_pos : 0 < Real.sin (θ - Φ) :=
    Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hΦ_lt_θ) (by linarith [Real.pi_gt_three])
  have hcos_pos : 0 < Real.cos (θ - Φ) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hΦ_lt_θ], hdiff_lt⟩
  set x₁ : LemonPhase := .large Φ θ
  have hinv : p.billiardMapInv x₁ ∈ p.smallComponentInt := by
    rw [LemonParams.billiardMapInv_def, p.symI_mem_smallComponentInt_iff]
    exact ((p.mem_large_inter_billiardMap_preimage_small_iff _).mpr ⟨Φ, Real.pi - θ, rfl, hΦ',
      ⟨by linarith [hθ'.2], by linarith [hθ'.1]⟩, by simpa [sub_sub_cancel] using hψ'⟩).2
  obtain ⟨φ₀, θ₀, h_eq0, hφ₀, _, hψ₀⟩ := (p.mem_small_inter_billiardMap_preimage_large_iff _).mp
    ⟨hinv, by rw [p.billiardMap_billiardMapInv (Or.inr hx.1) (Or.inl hinv)]; exact hx.1⟩
  have hmap := p.billiardMap_large_eq_small (θ := Real.pi - θ) hΦ'
    ⟨by linarith [hθ'.2], by linarith [hθ'.1]⟩ (by simpa [sub_sub_cancel] using hψ')
  have hmap_eq : LemonPhase.small _ _ = .small φ₀ (Real.pi - θ₀) := hmap.2.2.1.symm.trans (by
    simpa [x₁, LemonParams.billiardMapInv_def, LemonPhase.symI_large, LemonPhase.symI_symI,
      LemonPhase.symI_small] using congrArg LemonPhase.symI h_eq0)
  injection hmap_eq with hφ_eq hθ₀_eq
  have hφ₀_gt : 3 * Real.pi / 2 < φ₀ := by
    have : 2 * Real.pi - p.ζ + 2 * (Φ - θ) < φ₀ := by linarith [hψ₀.2]
    linarith [Real.pi_gt_three, hΦ'.1, hς_lt, hθ, hθhi_lt, hζ_lt]
  have hφ₀_lt : φ₀ < 2 * Real.pi := by linarith [hφ₀.2, p.hζ_pos]
  have hpt_eq : p.backwardHitSmallPt Φ θ = p.gammaSmall φ₀ := by
    rw [LemonParams.backwardHitSmallPt_def, LemonParams.backwardChordSmall_def]
    exact hmap.2.2.2.2.1.symm.trans (congrArg p.gammaSmall hφ_eq)
  have hxT0 : (p.backwardHitSmallPt Φ θ).1 < 0 := by
    rw [hpt_eq, LemonParams.gammaSmall_def, ← Real.sin_sub_two_pi φ₀,
      ← neg_neg (φ₀ - 2 * Real.pi), Real.sin_neg]
    exact mul_neg_of_pos_of_neg p.hr (neg_lt_zero.mpr (Real.sin_pos_of_pos_of_lt_pi (by linarith)
      (by linarith [Real.pi_gt_three])))
  have hyT0 : (p.backwardHitSmallPt Φ θ).2 < 0 := by
    rw [hpt_eq, LemonParams.gammaSmall_def, ← Real.cos_two_pi_sub φ₀]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos p.hr) (Real.cos_pos_of_mem_Ioo
      (x := 2 * Real.pi -
        φ₀) ⟨by linarith [Real.pi_pos, hφ₀_lt], by linarith [Real.pi_pos, hφ₀_gt]⟩)
  have hyS_lt : p.centerDist - p.R * Real.cos θ / Real.cos (θ - Φ) <
      (p.backwardHitSmallPt Φ θ).2 := by
    rw [LemonParams.backwardHitSmallPt_def, LemonParams.gammaLarge_def,
      billiardVel_pi_sub_apply] at hxT0 hyT0 ⊢
    have hτ_gt : p.R * Real.sin Φ / Real.cos (θ - Φ) < p.backwardChordSmall Φ θ := by
      rw [div_lt_iff₀ hcos_pos]; linarith
    have hid : p.centerDist - p.R * Real.cos θ / Real.cos (θ - Φ) = p.centerDist -
        p.R * Real.cos Φ + p.R * Real.sin Φ / Real.cos (θ - Φ) * Real.sin (θ - Φ) := by
      have hc2 := Real.cos_add Φ (θ - Φ); rw [show Φ + (θ - Φ) = θ by ring] at hc2
      field_simp [hcos_pos.ne']; linear_combination -p.R * hc2
    nlinarith [mul_lt_mul_of_pos_right hτ_gt hsin_pos]
  exact ⟨hΦ_lt_θ, hdiff_lt, hxT0, hyT0, hyS_lt⟩

end ThetaAndPhiMonotonicity

/-! ### Section 5: Tangent intersection, non-coincidence, and ratio monotonicity -/

section RatioMonotonicity

private lemma hasDerivAt_arctan_div_neg {x y : ℝ → ℝ} {x' y' Φ r : ℝ} (hr : 0 < r)
    (hx : HasDerivAt x x' Φ) (hy : HasDerivAt y y' Φ) (hy_neg : y Φ < 0)
    (hcirc : x Φ ^ 2 + y Φ ^ 2 = r ^ 2) :
    HasDerivAt (fun u ↦ Real.arctan (x u / -y u)) ((x' * (-y Φ) + x Φ * y') / r ^ 2) Φ := by
  have hny_ne : -y Φ ≠ 0 := by linarith
  refine ((hx.fun_div hy.fun_neg hny_ne).arctan).congr_deriv ?_
  have hden : 1 + (x Φ / -y Φ) ^ 2 = r ^ 2 / (-y Φ) ^ 2 := by
    rw [div_pow, neg_sq]; field_simp [hy_neg.ne]; linarith
  rw [hden]; field_simp [hny_ne, hy_neg.ne, hr.ne']; ring

private lemma LemonParams.gammaSmall_arctan_div_neg (p : LemonParams) {x y : ℝ}
    (hy : y < 0) (hcirc : x ^ 2 + y ^ 2 = p.r ^ 2) :
    p.gammaSmall (Real.arctan (x / -y)) = (x, y) := by
  have hny : 0 < -y := by linarith
  have hrt : Real.sqrt (1 + (x / -y) ^ 2) = p.r / -y := by
    have h1 : 1 + (x / -y) ^ 2 = (p.r / -y) ^ 2 := by
      rw [div_pow, neg_sq]; field_simp [hy.ne]; linarith
    rw [h1, Real.sqrt_sq (div_pos p.hr hny).le]
  rw [LemonParams.gammaSmall_def]; ext
  · rw [Real.sin_arctan, hrt]; field_simp [hny.ne', hy.ne, p.hr.ne']
  · rw [Real.cos_arctan, hrt]; field_simp [hny.ne', hy.ne, p.hr.ne']

/-- Coordinate representation and angle bounds for `forwardHitAngleSmall` and
`backwardExtAngleSmall` under small reflection angle $\theta$. -/
theorem LemonParams.small_theta_hit_angles (p : LemonParams)
    (hζ : p.ζ < Real.arctan (1 / 3)) (hR : 1700 * p.r < p.R) {Φ θ : ℝ}
    (hΦ : Φ ∈ Set.Ioo (-p.ς) p.ς) (hθ_lo : Real.arcsin (2 * p.r / p.R) ≤ θ)
    (hθ_hi : θ ≤ Real.arcsin (Real.sqrt (4 * p.r / p.R))) :
    let α := p.forwardHitAngleSmall Φ θ
    let β := p.backwardExtAngleSmall Φ θ
    p.forwardHitSmallPt Φ θ = p.gammaSmall α ∧ p.backwardExtSmallPt Φ θ = p.gammaSmall β ∧
      α ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧
      β ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧
      p.forwardHalfChordSmall Φ θ = p.r * Real.sin (α - Φ - θ) ∧
      p.backwardHalfChordSmall Φ θ = p.r * Real.sin (β + θ - Φ) ∧
      (0 ≤ Φ → β ∈ Set.Ioo 0 p.ζ ∧ α ∈ Set.Ioo p.ζ (Real.pi / 2)) := by
  intro α β
  obtain ⟨hς_lt, hθhi_lt, _, _, hς_lt_2rR, _⟩ := p.standing_angle_bounds hζ hR
  have hθ_pos : 0 < θ := lt_of_lt_of_le (p.ς_pos.trans hς_lt_2rR) hθ_lo
  obtain ⟨_, hyQ, hyT⟩ := p.small_theta_lower_semicircle_and_R_cos_gt hζ hR hΦ hθ_pos hθ_hi
  have hQ_eq : p.forwardHitSmallPt Φ θ = p.gammaSmall α := (p.gammaSmall_arctan_div_neg hyQ
    ((planarNormSq_apply _).symm.trans (p.planarNormSq_forwardHitSmallPt hΦ θ))).symm
  have hT_eq : p.backwardExtSmallPt Φ θ = p.gammaSmall β := (p.gammaSmall_arctan_div_neg hyT
    ((planarNormSq_apply _).symm.trans (p.planarNormSq_backwardExtSmallPt hΦ θ))).symm
  have hQp := hQ_eq; have hTp := hT_eq
  rw [LemonParams.forwardHitSmallPt_def, billiardVel_apply, LemonParams.gammaSmall_def] at hQp
  rw [LemonParams.backwardExtSmallPt_def, neg_billiardVel_pi_sub_apply,
    LemonParams.gammaSmall_def] at hTp
  obtain ⟨hQ1, hQ2⟩ := Prod.ext_iff.mp hQp; obtain ⟨hT1, hT2⟩ := Prod.ext_iff.mp hTp
  have hd₂_eq : p.forwardHalfChordSmall Φ θ = p.r * Real.sin (α - Φ - θ) := by
    have hdot := p.planarDot_gammaLarge_billiardVel Φ θ
    rw [billiardVel_apply, planarDot_apply] at hdot
    rw [show α - Φ - θ = α - (Φ + θ) by ring, Real.sin_sub]
    linear_combination -(p.forwardChordSmall_add_eq_forwardHalfChordSmall Φ θ) - hdot -
      p.forwardChordSmall Φ θ * Real.sin_sq_add_cos_sq (Φ + θ) +
      Real.cos (Φ + θ) * hQ1 + Real.sin (Φ + θ) * hQ2
  have hd₀_eq : p.backwardHalfChordSmall Φ θ = p.r * Real.sin (β + θ - Φ) := by
    have hdot := p.planarDot_gammaLarge_neg_billiardVel_pi_sub Φ θ
    rw [neg_billiardVel_pi_sub_apply, planarDot_apply] at hdot
    rw [show β + θ - Φ = β + (θ - Φ) by ring, Real.sin_add]
    linear_combination -(p.backwardExcessSmall_add_eq_backwardHalfChordSmall Φ θ) - hdot -
      p.backwardExcessSmall Φ θ * Real.sin_sq_add_cos_sq (θ - Φ) +
      Real.cos (θ - Φ) * hT1 - Real.sin (θ - Φ) * hT2
  refine ⟨hQ_eq, hT_eq, ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩,
    ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩, hd₂_eq, hd₀_eq, fun hΦ0 => ?_⟩
  have hxP_nn : 0 ≤ (p.gammaLarge Φ).1 := by
    rw [LemonParams.gammaLarge_def]; exact mul_nonneg p.R_pos.le
      (Real.sin_nonneg_of_nonneg_of_le_pi hΦ0 (by linarith [hΦ.2, p.ς_lt_pi_div_two, Real.pi_pos]))
  have hcos1 : 0 < Real.cos (Φ + θ) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hΦ0,
    hθ_pos], by linarith [Real.pi_gt_three, hΦ.2, hς_lt, hθ_hi, hθhi_lt]⟩
  have hcos2 : 0 < Real.cos (θ - Φ) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hΦ.2,
    hθ_pos, hς_lt_2rR], by linarith [Real.pi_gt_three, hΦ0, hθ_hi, hθhi_lt]⟩
  have hxQ_pos : 0 < (p.forwardHitSmallPt Φ θ).1 := by
    rw [LemonParams.forwardHitSmallPt_def, billiardVel_apply]; linarith [mul_pos
      (p.forwardChordSmall_pos hΦ θ) hcos1]
  have hxT_pos : 0 < (p.backwardExtSmallPt Φ θ).1 := by
    rw [LemonParams.backwardExtSmallPt_def, neg_billiardVel_pi_sub_apply]; linarith [mul_pos
      (p.backwardExcessSmall_pos hΦ θ) hcos2]
  have hβ_pos : 0 < β := by
    dsimp only [β]; rw [LemonParams.backwardExtAngleSmall_def, Real.arctan_pos]
    exact div_pos hxT_pos (by linarith)
  have hβ_lt_pi : β ≤ Real.pi := (Real.arctan_lt_pi_div_two _).le.trans (by linarith [Real.pi_pos])
  have hβ_lt_ζ : β < p.ζ := by
    have hyT_lt : (p.backwardExtSmallPt Φ θ).2 < -p.r * Real.cos p.ζ := by
      have := p.cos_lt_cos_of_mem_Ioo hΦ
      have : (p.gammaLarge Φ).2 < -p.r * Real.cos p.ζ := by
        rw [LemonParams.gammaLarge_def, LemonParams.centerDist_def]; nlinarith [p.R_pos]
      rw [LemonParams.backwardExtSmallPt_def, neg_billiardVel_pi_sub_apply]
      have hsp : 0 < Real.sin (θ - Φ) := Real.sin_pos_of_pos_of_lt_pi
        (by linarith [hΦ.2, hς_lt_2rR, hθ_lo]) (by linarith [Real.pi_gt_three, hΦ0, hθ_hi, hθhi_lt])
      nlinarith [p.backwardExcessSmall_pos hΦ θ]
    rw [hT_eq, LemonParams.gammaSmall_def] at hyT_lt
    exact (Real.strictAntiOn_cos.lt_iff_gt ⟨by linarith [p.hζ_pos, Real.pi_pos],
      by linarith [p.hζ_lt, Real.pi_pos]⟩ ⟨hβ_pos.le, hβ_lt_pi⟩).mp (by nlinarith [p.hr])
  have hα_pos : 0 < α := by
    dsimp only [α]; rw [LemonParams.forwardHitAngleSmall_def, Real.arctan_pos]
    exact div_pos hxQ_pos (by linarith)
  have hα_lt_2pi : α < 2 * Real.pi := (Real.arctan_lt_pi_div_two _).trans (by
    linarith [Real.pi_pos])
  obtain ⟨hφ₂, _, _, _, hγ₂, _⟩ := p.billiardMap_large_eq_small hΦ ⟨hθ_pos, by linarith [
    Real.pi_gt_three]⟩ ⟨by linarith [hς_lt_2rR], by linarith [hΦ.2, hθ_hi, hθhi_lt, hς_lt,
    Real.pi_gt_three]⟩
  simp only [← LemonParams.forwardChordSmall_def, ← LemonParams.forwardHitSmallPt_def] at hφ₂ hγ₂
  have hφ₂_eq_α : billiardCircleAngleSmall (p.forwardHitSmallPt Φ θ) = α := by
    have h1 := congrArg billiardCircleAngleSmall (hγ₂.trans hQ_eq)
    rwa [p.billiardCircleAngleSmall_gammaSmall (lt_trans p.hζ_pos hφ₂.1) (lt_trans hφ₂.2
      (by linarith [p.hζ_pos])), p.billiardCircleAngleSmall_gammaSmall hα_pos hα_lt_2pi] at h1
  exact ⟨⟨hβ_pos, hβ_lt_ζ⟩, ⟨hφ₂_eq_α ▸ hφ₂.1, Real.arctan_lt_pi_div_two _⟩⟩

private lemma hasDerivAt_ray_hit_angle {f : ℝ → ℝ} {R b r Φ ψ α d : ℝ}
    (hr : 0 < r) (hd : 0 < d) (hf : HasDerivAt f (-b * (r * Real.sin α) / d) Φ)
    (hpt1 : R * Real.sin Φ + f Φ * Real.cos (Φ + ψ) = r * Real.sin α)
    (hpt2 : b - R * Real.cos Φ + f Φ * Real.sin (Φ + ψ) = -r * Real.cos α)
    (hy_neg : -r * Real.cos α < 0) (hd_eq : d = r * Real.sin (α - Φ - ψ)) :
    HasDerivAt (fun u ↦ Real.arctan ((R * Real.sin u + f u * Real.cos (u + ψ)) /
      -(b - R * Real.cos u + f u * Real.sin (u + ψ)))) (1 - b * Real.sin (Φ + ψ) / d) Φ := by
  have hadd : HasDerivAt (fun u ↦ u + ψ) 1 Φ := by
    simpa using (hasDerivAt_id Φ).fun_add (hasDerivAt_const Φ ψ)
  have hx : HasDerivAt (fun u ↦ R * Real.sin u + f u * Real.cos (u + ψ))
      (b + r * Real.cos α - b * (r * Real.sin α) / d * Real.cos (Φ + ψ)) Φ :=
    (((Real.hasDerivAt_sin Φ).const_mul R).fun_add (hf.fun_mul hadd.cos)).congr_deriv
      (by linear_combination -hpt2)
  have hy : HasDerivAt (fun u ↦ b - R * Real.cos u + f u * Real.sin (u + ψ))
      (r * Real.sin α - b * (r * Real.sin α) / d * Real.sin (Φ + ψ)) Φ :=
    (((hasDerivAt_const Φ b).fun_sub ((Real.hasDerivAt_cos Φ).const_mul R)).fun_add
      (hf.fun_mul hadd.sin)).congr_deriv (by linear_combination hpt1)
  have hcirc : (R * Real.sin Φ + f Φ * Real.cos (Φ + ψ)) ^ 2 +
      (b - R * Real.cos Φ + f Φ * Real.sin (Φ + ψ)) ^ 2 = r ^ 2 := by
    rw [hpt1, hpt2]; linear_combination r ^ 2 * Real.sin_sq_add_cos_sq α
  refine (hasDerivAt_arctan_div_neg hr hx hy (by rwa [hpt2]) hcirc).congr_deriv ?_
  rw [hpt1, hpt2]; field_simp [hr.ne', hd.ne']; rw [hd_eq]
  have hsin := Real.sin_sub α (Φ + ψ); rw [show α - (Φ + ψ) = α - Φ - ψ by ring] at hsin
  linear_combination (r ^ 2 * Real.sin (α - Φ - ψ) - b * r * Real.sin (Φ + ψ)) *
    Real.sin_sq_add_cos_sq α + b * r * Real.cos α * hsin

/-- Exact derivative $\frac{d \alpha}{d \Phi} = 1 - \frac{b \sin(\Phi + \theta)}{d_2}$ on
$(-\varsigma, \varsigma)$ for small $\theta$. -/
theorem LemonParams.hasDerivAt_forwardHitAngleSmall_phi (p : LemonParams)
    (hζ : p.ζ < Real.arctan (1 / 3)) (hR : 1700 * p.r < p.R) {Φ θ : ℝ}
    (hΦ : Φ ∈ Set.Ioo (-p.ς) p.ς) (hθ_lo : Real.arcsin (2 * p.r / p.R) ≤ θ)
    (hθ_hi : θ ≤ Real.arcsin (Real.sqrt (4 * p.r / p.R))) :
    HasDerivAt (fun u ↦ p.forwardHitAngleSmall u θ)
      (1 - p.centerDist * Real.sin (Φ + θ) / p.forwardHalfChordSmall Φ θ) Φ := by
  have hθ_pos : 0 < θ := lt_of_lt_of_le (p.ς_pos.trans (p.standing_angle_bounds
    hζ hR).2.2.2.2.1) hθ_lo
  obtain ⟨_, hyQ, _⟩ := p.small_theta_lower_semicircle_and_R_cos_gt hζ hR hΦ hθ_pos hθ_hi
  obtain ⟨hQ_eq, _, _, _, hd₂_eq, _, _⟩ := p.small_theta_hit_angles hζ hR hΦ hθ_lo hθ_hi
  set α := p.forwardHitAngleSmall Φ θ
  have hQp := hQ_eq; rw [LemonParams.gammaSmall_def] at hQp
  obtain ⟨hQx, hQy⟩ := Prod.ext_iff.mp hQp
  have hy_neg : -p.r * Real.cos α < 0 := by dsimp only at hQy; rw [← hQy]; exact hyQ
  have hτ : HasDerivAt (fun u ↦ p.forwardChordSmall u θ)
      (-p.centerDist * (p.r * Real.sin α) / p.forwardHalfChordSmall Φ θ) Φ := by
    simpa [hQx] using p.hasDerivAt_forwardChordSmall_phi hΦ θ
  rw [LemonParams.forwardHitSmallPt_def, LemonParams.gammaLarge_def, billiardVel_apply] at hQx hQy
  have hfun : (fun u ↦ Real.arctan ((p.R * Real.sin u + p.forwardChordSmall u θ *
      Real.cos (u + θ)) / -(p.centerDist - p.R * Real.cos u + p.forwardChordSmall u θ *
      Real.sin (u + θ)))) = fun u ↦ p.forwardHitAngleSmall u θ := funext fun u ↦ by simp only [
    LemonParams.forwardHitAngleSmall_def, LemonParams.forwardHitSmallPt_def,
    LemonParams.gammaLarge_def, billiardVel_apply]
  exact hfun ▸ hasDerivAt_ray_hit_angle p.hr (p.forwardHalfChordSmall_pos hΦ θ) hτ hQx hQy
    hy_neg hd₂_eq

/-- Exact derivative $\frac{d \beta}{d \Phi} = 1 + \frac{b \sin(\theta - \Phi)}{d_0}$ on
$(-\varsigma, \varsigma)$ for small $\theta$. -/
theorem LemonParams.hasDerivAt_backwardExtAngleSmall_phi (p : LemonParams)
    (hζ : p.ζ < Real.arctan (1 / 3)) (hR : 1700 * p.r < p.R) {Φ θ : ℝ}
    (hΦ : Φ ∈ Set.Ioo (-p.ς) p.ς) (hθ_lo : Real.arcsin (2 * p.r / p.R) ≤ θ)
    (hθ_hi : θ ≤ Real.arcsin (Real.sqrt (4 * p.r / p.R))) :
    HasDerivAt (fun u ↦ p.backwardExtAngleSmall u θ)
      (1 + p.centerDist * Real.sin (θ - Φ) / p.backwardHalfChordSmall Φ θ) Φ := by
  have hθ_pos : 0 < θ := lt_of_lt_of_le (p.ς_pos.trans (p.standing_angle_bounds
    hζ hR).2.2.2.2.1) hθ_lo
  obtain ⟨_, _, hyT⟩ := p.small_theta_lower_semicircle_and_R_cos_gt hζ hR hΦ hθ_pos hθ_hi
  obtain ⟨_, hT_eq, _, _, _, hd₀_eq, _⟩ := p.small_theta_hit_angles hζ hR hΦ hθ_lo hθ_hi
  set β := p.backwardExtAngleSmall Φ θ
  have hTp := hT_eq; rw [LemonParams.gammaSmall_def] at hTp
  obtain ⟨hTx, hTy⟩ := Prod.ext_iff.mp hTp
  have hy_neg : -p.r * Real.cos β < 0 := by dsimp only at hTy; rw [← hTy]; exact hyT
  have hL : HasDerivAt (fun u ↦ p.backwardExcessSmall u θ)
      (-p.centerDist * (p.r * Real.sin β) / p.backwardHalfChordSmall Φ θ) Φ := by
    simpa [hTx] using p.hasDerivAt_backwardExcessSmall_phi hΦ θ
  dsimp only at hTx hTy; rw [LemonParams.backwardExtSmallPt_def, LemonParams.gammaLarge_def,
    neg_billiardVel_pi_sub_apply] at hTx hTy
  have hfun : (fun u ↦ Real.arctan ((p.R * Real.sin u + p.backwardExcessSmall u θ *
      Real.cos (u + -θ)) / -(p.centerDist - p.R * Real.cos u + p.backwardExcessSmall u θ *
      Real.sin (u + -θ)))) = fun u ↦ p.backwardExtAngleSmall u θ := funext fun u ↦ by
    rw [LemonParams.backwardExtAngleSmall_def, LemonParams.backwardExtSmallPt_def,
      LemonParams.gammaLarge_def, neg_billiardVel_pi_sub_apply,
      show u + -θ = -(θ - u) by ring, Real.cos_neg, Real.sin_neg]
  have h := hfun ▸ hasDerivAt_ray_hit_angle (ψ := -θ) p.hr (p.backwardHalfChordSmall_pos hΦ θ) hL
    (by rw [show Φ + -θ = -(θ - Φ) by ring, Real.cos_neg]; exact hTx) (by
    rw [show Φ + -θ = -(θ - Φ) by ring, Real.sin_neg]; exact hTy) hy_neg (by
    rw [show β - Φ - -θ = β + θ - Φ by ring]; exact hd₀_eq)
  refine h.congr_deriv ?_; rw [show Φ + -θ = -(θ - Φ) by ring, Real.sin_neg]; ring

private lemma LemonParams.ratio_deriv_numerator_eq (p : LemonParams)
    (hζ : p.ζ < Real.arctan (1 / 3)) (hR : 1700 * p.r < p.R) {Φ θ : ℝ}
    (hΦ : Φ ∈ Set.Ioo (-p.ς) p.ς) (hθ_lo : Real.arcsin (2 * p.r / p.R) ≤ θ)
    (hθ_hi : θ ≤ Real.arcsin (Real.sqrt (4 * p.r / p.R))) :
    let α := p.forwardHitAngleSmall Φ θ
    let β := p.backwardExtAngleSmall Φ θ
    (p.forwardHitSmallPt Φ θ).1 *
        (p.backwardHalfChordSmall Φ θ * p.backwardExcessSmall Φ θ) -
      (p.backwardExtSmallPt Φ θ).1 *
        (p.forwardHalfChordSmall Φ θ * p.forwardChordSmall Φ θ) =
      p.r ^ 2 * Real.sin (α - β) * ((p.gammaLarge Φ).2 - tangentMeetY p.r α β) := by
  intro α β; dsimp only [α, β]
  obtain ⟨hQ_eq, hT_eq, hα_rng, hβ_rng, hd₂_eq, hd₀_eq, _⟩ :=
    p.small_theta_hit_angles hζ hR hΦ hθ_lo hθ_hi
  set α₀ := p.forwardHitAngleSmall Φ θ; set β₀ := p.backwardExtAngleSmall Φ θ
  change p.forwardHitSmallPt Φ θ = p.gammaSmall α₀ at hQ_eq
  change p.backwardExtSmallPt Φ θ = p.gammaSmall β₀ at hT_eq
  change p.forwardHalfChordSmall Φ θ = p.r * Real.sin (α₀ - Φ - θ) at hd₂_eq
  change p.backwardHalfChordSmall Φ θ = p.r * Real.sin (β₀ + θ - Φ) at hd₀_eq
  have hcos_pos : 0 < Real.cos ((α₀ - β₀) / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hα_rng.1, hβ_rng.2], by linarith [hα_rng.2, hβ_rng.1]⟩
  have hQp := hQ_eq; have hTp := hT_eq
  rw [LemonParams.forwardHitSmallPt_def, billiardVel_apply, LemonParams.gammaSmall_def] at hQp
  rw [LemonParams.backwardExtSmallPt_def, neg_billiardVel_pi_sub_apply,
    LemonParams.gammaSmall_def] at hTp
  obtain ⟨hQ1, hQ2⟩ := Prod.ext_iff.mp hQp; obtain ⟨hT1, hT2⟩ := Prod.ext_iff.mp hTp
  have hd₂_tau : p.forwardHalfChordSmall Φ θ * p.forwardChordSmall Φ θ =
      p.r * (p.r - (p.gammaLarge Φ).1 * Real.sin α₀ + (p.gammaLarge Φ).2 * Real.cos α₀) := by
    rw [hd₂_eq, show α₀ - Φ - θ = α₀ - (Φ + θ) by ring, Real.sin_sub]
    linear_combination p.r * Real.sin α₀ * hQ1 - p.r * Real.cos α₀ * hQ2 +
      p.r ^ 2 * Real.sin_sq_add_cos_sq α₀
  have hd₀_L₀ : p.backwardHalfChordSmall Φ θ * p.backwardExcessSmall Φ θ =
      p.r * (p.r - (p.gammaLarge Φ).1 * Real.sin β₀ + (p.gammaLarge Φ).2 * Real.cos β₀) := by
    rw [hd₀_eq, show β₀ + θ - Φ = β₀ + (θ - Φ) by ring, Real.sin_add]
    linear_combination p.r * Real.sin β₀ * hT1 - p.r * Real.cos β₀ * hT2 +
      p.r ^ 2 * Real.sin_sq_add_cos_sq β₀
  rw [hQ_eq, hT_eq, LemonParams.gammaSmall_def, LemonParams.gammaSmall_def, hd₀_L₀, hd₂_tau,
    tangentMeetY_def]; field_simp [hcos_pos.ne']
  have hsin_two : Real.sin (α₀ - β₀) = 2 * Real.sin ((α₀ - β₀) / 2) * Real.cos ((α₀ - β₀) / 2) :=
    by simpa [show 2 * ((α₀ - β₀) / 2) = α₀ - β₀ by ring] using Real.sin_two_mul ((α₀ - β₀) / 2)
  have hsin_diff : Real.sin α₀ - Real.sin β₀ = 2 * Real.sin ((α₀ - β₀) / 2) *
      Real.cos ((α₀ + β₀) / 2) := by
    have ha := Real.sin_add ((α₀ + β₀) / 2) ((α₀ - β₀) / 2)
    have hb := Real.sin_sub ((α₀ + β₀) / 2) ((α₀ - β₀) / 2)
    rw [show (α₀ + β₀) / 2 + (α₀ - β₀) / 2 = α₀ by ring] at ha
    rw [show (α₀ + β₀) / 2 - (α₀ - β₀) / 2 = β₀ by ring] at hb; linarith
  linear_combination -p.r ^ 2 * (p.gammaLarge Φ).2 * Real.cos ((α₀ - β₀) / 2) *
    Real.sin_sub α₀ β₀ + p.r ^ 3 * Real.cos ((α₀ - β₀) / 2) * hsin_diff -
    p.r ^ 3 * Real.cos ((α₀ + β₀) / 2) * hsin_two

/-- Exact derivative of the chord ratio $\Phi \mapsto L_0(\Phi, \theta) / \tau_1(\Phi, \theta)$ on
$(-\varsigma, \varsigma)$ for small $\theta$. -/
theorem LemonParams.hasDerivAt_backwardExcessSmall_div_forwardChordSmall (p : LemonParams)
    (hζ : p.ζ < Real.arctan (1 / 3)) (hR : 1700 * p.r < p.R) {Φ θ : ℝ}
    (hΦ : Φ ∈ Set.Ioo (-p.ς) p.ς) (hθ_lo : Real.arcsin (2 * p.r / p.R) ≤ θ)
    (hθ_hi : θ ≤ Real.arcsin (Real.sqrt (4 * p.r / p.R))) :
    let α := p.forwardHitAngleSmall Φ θ
    let β := p.backwardExtAngleSmall Φ θ
    HasDerivAt (fun u ↦ p.backwardExcessSmall u θ / p.forwardChordSmall u θ)
      ((p.centerDist * p.r ^ 2 * Real.sin (α - β) /
        (p.backwardHalfChordSmall Φ θ * p.forwardHalfChordSmall Φ θ *
          p.forwardChordSmall Φ θ ^ 2)) *
        ((p.gammaLarge Φ).2 - tangentMeetY p.r α β)) Φ := by
  intro α β; have hτ_pos := p.forwardChordSmall_pos hΦ θ
  refine ((p.hasDerivAt_backwardExcessSmall_phi hΦ θ).fun_div
    (p.hasDerivAt_forwardChordSmall_phi hΦ θ) hτ_pos.ne').congr_deriv ?_
  have hnum := p.ratio_deriv_numerator_eq hζ hR hΦ hθ_lo hθ_hi; dsimp only at hnum
  field_simp [(p.backwardHalfChordSmall_pos hΦ θ).ne',
    (p.forwardHalfChordSmall_pos hΦ θ).ne', hτ_pos.ne']
  linear_combination p.centerDist * hnum

private lemma tangentMeetY_chord_sin_eq {r α β γ δ τ u xP yP : ℝ}
    (hcos : Real.cos ((α - β) / 2) ≠ 0) (hcosδ : Real.cos δ = Real.cos ((α - β) / 2))
    (hγ : γ - δ = (α + β) / 2) (hS : yP = tangentMeetY r α β)
    (hx : xP + τ * Real.cos u = r * Real.sin γ) (hy : yP + τ * Real.sin u = -r * Real.cos γ) :
    τ * Real.sin (u - δ) = xP * Real.sin δ := by
  have hc : yP * Real.cos δ + r * Real.cos (γ - δ) = 0 := by
    rw [hS, tangentMeetY_def, hcosδ, hγ]; field_simp [hcos]; ring
  rw [Real.sin_sub]
  linear_combination Real.cos δ * hy - Real.sin δ * hx + r * Real.cos_sub γ δ - hc

/-- At $\Phi = 0$, the large-circle reflection point $P(0, \theta)$ has height equal to the
tangent-intersection height $y_S(r, \alpha(0, \theta), \beta(0, \theta))$. -/
theorem LemonParams.tangent_intersection_height_eq_zero (p : LemonParams)
    (hζ : p.ζ < Real.arctan (1 / 3)) (hR : 1700 * p.r < p.R) {θ : ℝ}
    (hθ_lo : Real.arcsin (2 * p.r / p.R) ≤ θ)
    (hθ_hi : θ ≤ Real.arcsin (Real.sqrt (4 * p.r / p.R))) :
    (p.gammaLarge 0).2 =
      tangentMeetY p.r (p.forwardHitAngleSmall 0 θ) (p.backwardExtAngleSmall 0 θ) := by
  have hΦ0 : (0 : ℝ) ∈ Set.Ioo (-p.ς) p.ς := ⟨neg_lt_zero.mpr p.ς_pos, p.ς_pos⟩
  obtain ⟨hβ_mem, hα_mem⟩ := (p.small_theta_hit_angles hζ hR hΦ0 hθ_lo hθ_hi).2.2.2.2.2.2 le_rfl
  set α := p.forwardHitAngleSmall 0 θ; set β := p.backwardExtAngleSmall 0 θ
  have hnum := p.ratio_deriv_numerator_eq hζ hR hΦ0 hθ_lo hθ_hi; dsimp only at hnum
  have hQx : (p.forwardHitSmallPt 0 θ).1 = p.forwardChordSmall 0 θ * Real.cos θ := by
    simp [LemonParams.forwardHitSmallPt_def, LemonParams.gammaLarge_def, billiardVel_apply]
  have hTx : (p.backwardExtSmallPt 0 θ).1 = p.backwardExcessSmall 0 θ * Real.cos θ := by
    simp [LemonParams.backwardExtSmallPt_def, LemonParams.gammaLarge_def]
  have hzero : p.r ^ 2 * Real.sin (α - β) * ((p.gammaLarge 0).2 - tangentMeetY p.r α β) = 0 := by
    rw [← hnum, hQx, hTx, p.forwardHalfChordSmall_zero_eq_backwardHalfChordSmall θ]; ring
  have hsin : 0 < Real.sin (α - β) := Real.sin_pos_of_pos_of_lt_pi
    (by linarith [hβ_mem.2, hα_mem.1]) (by linarith [hβ_mem.1, hα_mem.2, Real.pi_gt_three])
  exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left
    (mul_ne_zero (sq_pos_of_pos p.hr).ne' hsin.ne'))

/-- Non-coincidence $y_P(\Phi) \neq y_S(r, \alpha(\Phi, \theta), \beta(\Phi, \theta))$ for
$\Phi \in (0, \varsigma)$ and small $\theta$. -/
theorem LemonParams.tangent_intersection_height_ne (p : LemonParams)
    (hζ : p.ζ < Real.arctan (1 / 3)) (hR : 1700 * p.r < p.R) {Φ θ : ℝ}
    (hΦ : Φ ∈ Set.Ioo 0 p.ς) (hθ_lo : Real.arcsin (2 * p.r / p.R) ≤ θ)
    (hθ_hi : θ ≤ Real.arcsin (Real.sqrt (4 * p.r / p.R))) :
    (p.gammaLarge Φ).2 ≠
      tangentMeetY p.r (p.forwardHitAngleSmall Φ θ) (p.backwardExtAngleSmall Φ θ) := by
  have hΦ_Ioo : Φ ∈ Set.Ioo (-p.ς) p.ς := ⟨by linarith [p.ς_pos, hΦ.1], hΦ.2⟩
  obtain ⟨hς_lt, hθhi_lt, _, _, hς_lt_2rR, _⟩ := p.standing_angle_bounds hζ hR
  have hθ_pos : 0 < θ := lt_of_lt_of_le (p.ς_pos.trans hς_lt_2rR) hθ_lo
  obtain ⟨hQ_eq, hT_eq, _, _, _, _, hbounds⟩ := p.small_theta_hit_angles hζ hR hΦ_Ioo hθ_lo hθ_hi
  obtain ⟨hβ_mem, hα_mem⟩ := hbounds hΦ.1.le
  set α := p.forwardHitAngleSmall Φ θ; set β := p.backwardExtAngleSmall Φ θ
  have hhalf_pos : 0 < (α - β) / 2 := by linarith [hβ_mem.2, hα_mem.1]
  have hhalf_lt : (α - β) / 2 < Real.pi / 2 := by linarith [hβ_mem.1, hα_mem.2, Real.pi_pos]
  have hcos_pos : 0 < Real.cos ((α - β) / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hhalf_pos, Real.pi_pos], hhalf_lt⟩
  have hsin_half_pos : 0 < Real.sin ((α - β) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi hhalf_pos (by linarith [hhalf_lt, Real.pi_pos])
  intro heq; have hQp := hQ_eq; have hTp := hT_eq
  rw [LemonParams.forwardHitSmallPt_def, billiardVel_apply, LemonParams.gammaSmall_def] at hQp
  rw [LemonParams.backwardExtSmallPt_def, neg_billiardVel_pi_sub_apply,
    LemonParams.gammaSmall_def] at hTp
  obtain ⟨hQ1, hQ2⟩ := Prod.ext_iff.mp hQp; obtain ⟨hT1, hT2⟩ := Prod.ext_iff.mp hTp
  have hQ_line := tangentMeetY_chord_sin_eq hcos_pos.ne' rfl
    (by ring : α - (α - β) / 2 = (α + β) / 2) heq hQ1 hQ2
  have hT_line : p.backwardExcessSmall Φ θ * Real.sin (θ - Φ - (α - β) / 2) =
      (p.gammaLarge Φ).1 * Real.sin ((α - β) / 2) := by
    have h := tangentMeetY_chord_sin_eq (u := -(θ - Φ)) hcos_pos.ne' (Real.cos_neg ((α - β) / 2))
      (by ring : β - -((α - β) / 2) = (α + β) / 2) heq (by
      dsimp only at hT1; rw [Real.cos_neg]; exact hT1) (by
      dsimp only at hT2; rw [Real.sin_neg]; exact hT2)
    rw [show -(θ - Φ) - -((α - β) / 2) = -(θ - Φ - (α - β) / 2) by ring, Real.sin_neg,
      Real.sin_neg] at h; linarith
  have hxP_pos : 0 < (p.gammaLarge Φ).1 := by
    rw [LemonParams.gammaLarge_def]; exact mul_pos p.R_pos (Real.sin_pos_of_pos_of_lt_pi hΦ.1
      (by linarith [hΦ.2, p.ς_lt_pi_div_two, Real.pi_pos]))
  have hrhs_pos := mul_pos hxP_pos hsin_half_pos
  set u₁ := Φ + θ - (α - β) / 2; set u₂ := θ - Φ - (α - β) / 2
  have hsin_u₂_pos : 0 < Real.sin u₂ := by nlinarith [hT_line, p.backwardExcessSmall_pos hΦ_Ioo θ]
  have hu₂_pos : 0 < u₂ := by
    by_contra hle; push Not at hle
    have := Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr hle)
      (by dsimp only [u₂]; linarith [hΦ.2, hβ_mem.1, hα_mem.2, Real.pi_gt_three])
    rw [Real.sin_neg] at this; linarith
  have hu₁_lt : u₁ < Real.pi / 2 := by
    dsimp only [u₁]; linarith [hΦ.2, hς_lt, hθ_hi, hθhi_lt, hhalf_pos, Real.pi_gt_three]
  have hsin_lt : Real.sin u₂ < Real.sin u₁ := Real.strictMonoOn_sin
    ⟨by linarith [Real.pi_pos, hu₂_pos], by linarith [hu₁_lt, hΦ.1]⟩
    ⟨by linarith [Real.pi_pos, hu₂_pos, hΦ.1], hu₁_lt.le⟩ (by dsimp only [u₁, u₂]; linarith [hΦ.1])
  have hL_lt_τ := p.backwardExcessSmall_lt_forwardChordSmall hΦ_Ioo
    ⟨hθ_pos, by linarith [hθ_hi, hθhi_lt, Real.pi_gt_three]⟩
  nlinarith [p.forwardChordSmall_pos hΦ_Ioo θ, p.backwardExcessSmall_pos hΦ_Ioo θ]

private lemma LemonParams.hasDerivAt_tangentMeetY_sub_gammaLarge_snd (p : LemonParams)
    (hζ : p.ζ < Real.arctan (1 / 3)) (hR : 1700 * p.r < p.R) {Φ θ : ℝ}
    (hΦ : Φ ∈ Set.Ioo (-p.ς) p.ς) (hθ_lo : Real.arcsin (2 * p.r / p.R) ≤ θ)
    (hθ_hi : θ ≤ Real.arcsin (Real.sqrt (4 * p.r / p.R))) :
    let α := p.forwardHitAngleSmall Φ θ
    let β := p.backwardExtAngleSmall Φ θ
    let α' := 1 - p.centerDist * Real.sin (Φ + θ) / p.forwardHalfChordSmall Φ θ
    let β' := 1 + p.centerDist * Real.sin (θ - Φ) / p.backwardHalfChordSmall Φ θ
    HasDerivAt (fun u ↦ tangentMeetY p.r (p.forwardHitAngleSmall u θ)
        (p.backwardExtAngleSmall u θ) - (p.gammaLarge u).2)
      (p.r * (α' * Real.sin β + β' * Real.sin α) /
        (2 * Real.cos ((α - β) / 2) ^ 2) - p.R * Real.sin Φ) Φ := by
  intro α β α' β'
  have hα := p.hasDerivAt_forwardHitAngleSmall_phi hζ hR hΦ hθ_lo hθ_hi
  have hβ := p.hasDerivAt_backwardExtAngleSmall_phi hζ hR hΦ hθ_lo hθ_hi
  obtain ⟨_, _, hα_rng, hβ_rng, _, _, _⟩ := p.small_theta_hit_angles hζ hR hΦ hθ_lo hθ_hi
  have hcos_pos : 0 < Real.cos ((α - β) / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hα_rng.1, hβ_rng.2], by linarith [hα_rng.2, hβ_rng.1]⟩
  have hS : HasDerivAt (fun u ↦ tangentMeetY p.r (p.forwardHitAngleSmall u θ)
      (p.backwardExtAngleSmall u θ)) _ Φ := (((hα.fun_add hβ).div_const 2).cos.const_mul
    (-p.r)).fun_div ((hα.fun_sub hβ).div_const 2).cos hcos_pos.ne'
  have hyP : HasDerivAt (fun u ↦ (p.gammaLarge u).2) (p.R * Real.sin Φ) Φ :=
    ((funext fun u ↦ by rw [LemonParams.gammaLarge_def] : (fun x ↦ p.centerDist -
      p.R * Real.cos x) = fun u ↦ (p.gammaLarge u).2) ▸ ((hasDerivAt_const Φ p.centerDist).fun_sub
        ((Real.hasDerivAt_cos Φ).const_mul p.R))).congr_deriv (by ring)
  refine (hS.fun_sub hyP).congr_deriv ?_; dsimp only [α, β, α', β']
  have hs1 := Real.sin_sub ((α + β) / 2) ((α - β) / 2)
  have hs2 := Real.sin_add ((α + β) / 2) ((α - β) / 2)
  rw [show (α + β) / 2 - (α - β) / 2 = β by ring] at hs1
  rw [show (α + β) / 2 + (α - β) / 2 = α by ring] at hs2
  congr 1; rw [div_eq_div_iff (sq_pos_of_pos hcos_pos).ne' (mul_pos two_pos
    (sq_pos_of_pos hcos_pos)).ne']; linear_combination -p.r * α' * Real.cos ((α - β) / 2) ^ 2 *
      hs1 - p.r * β' * Real.cos ((α - β) / 2) ^ 2 * hs2

/-- At $\Phi = 0$, the derivative of $\Phi \mapsto y_S(\Phi, \theta) - y_P(\Phi)$ is strictly
positive, i.e., $y_P'(0) < y_S'(0)$. -/
theorem LemonParams.deriv_tangentMeetY_sub_gammaLarge_snd_zero (p : LemonParams)
    (hζ : p.ζ < Real.arctan (1 / 3)) (hR : 1700 * p.r < p.R) {θ : ℝ}
    (hθ_lo : Real.arcsin (2 * p.r / p.R) ≤ θ)
    (hθ_hi : θ ≤ Real.arcsin (Real.sqrt (4 * p.r / p.R))) :
    0 < deriv (fun u ↦ tangentMeetY p.r (p.forwardHitAngleSmall u θ)
      (p.backwardExtAngleSmall u θ) - (p.gammaLarge u).2) 0 := by
  have hΦ0 : (0 : ℝ) ∈ Set.Ioo (-p.ς) p.ς := ⟨neg_lt_zero.mpr p.ς_pos, p.ς_pos⟩
  obtain ⟨_, hθhi_lt, _, _, hς_lt_2rR, _⟩ := p.standing_angle_bounds hζ hR
  have hθ_pos : 0 < θ := lt_of_lt_of_le (p.ς_pos.trans hς_lt_2rR) hθ_lo
  obtain ⟨hβ_mem, hα_mem⟩ := (p.small_theta_hit_angles hζ hR hΦ0 hθ_lo hθ_hi).2.2.2.2.2.2 le_rfl
  rw [(p.hasDerivAt_tangentMeetY_sub_gammaLarge_snd hζ hR hΦ0 hθ_lo hθ_hi).deriv]
  set α := p.forwardHitAngleSmall 0 θ; set β := p.backwardExtAngleSmall 0 θ
  have hsin_θ : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [hθ_hi, hθhi_lt, Real.pi_gt_three])
  have hsin_βα : Real.sin β < Real.sin α := Real.strictMonoOn_sin
    ⟨by linarith [hβ_mem.1, Real.pi_pos], hβ_mem.2.le.trans p.hζ_lt.le⟩
    ⟨by linarith [hα_mem.1, p.hζ_pos, Real.pi_pos], hα_mem.2.le⟩ (lt_trans hβ_mem.2 hα_mem.1)
  have hsin_β_pos : 0 < Real.sin β :=
    Real.sin_pos_of_pos_of_lt_pi hβ_mem.1 (by linarith [hβ_mem.2, p.hζ_lt, Real.pi_gt_three])
  have hcos_pos : 0 < Real.cos ((α - β) / 2) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [hβ_mem.2, hα_mem.1, Real.pi_pos], by linarith [hβ_mem.1, hα_mem.2, Real.pi_pos]⟩
  have hnum_pos : 0 < (1 - p.centerDist * Real.sin (0 + θ) / p.forwardHalfChordSmall 0 θ) *
      Real.sin β + (1 + p.centerDist * Real.sin (θ - 0) / p.backwardHalfChordSmall 0 θ) *
      Real.sin α := by
    rw [zero_add, sub_zero, ← p.forwardHalfChordSmall_zero_eq_backwardHalfChordSmall θ]
    have := div_pos (mul_pos p.centerDist_pos hsin_θ) (p.forwardHalfChordSmall_pos hΦ0 θ); nlinarith
  rw [Real.sin_zero, mul_zero, sub_zero]
  exact div_pos (mul_pos p.hr hnum_pos) (mul_pos two_pos (sq_pos_of_pos hcos_pos))

/-- Strict vertical separation $y_P(\Phi) < y_S(r, \alpha(\Phi, \theta), \beta(\Phi, \theta))$
for all $\Phi \in (0, \varsigma)$ and small $\theta$. -/
theorem LemonParams.gammaLarge_snd_lt_tangentMeetY (p : LemonParams)
    (hζ : p.ζ < Real.arctan (1 / 3)) (hR : 1700 * p.r < p.R) {Φ θ : ℝ}
    (hΦ : Φ ∈ Set.Ioo 0 p.ς) (hθ_lo : Real.arcsin (2 * p.r / p.R) ≤ θ)
    (hθ_hi : θ ≤ Real.arcsin (Real.sqrt (4 * p.r / p.R))) :
    (p.gammaLarge Φ).2 <
      tangentMeetY p.r (p.forwardHitAngleSmall Φ θ) (p.backwardExtAngleSmall Φ θ) := by
  let f : ℝ → ℝ := fun u ↦ tangentMeetY p.r (p.forwardHitAngleSmall u θ)
    (p.backwardExtAngleSmall u θ) - (p.gammaLarge u).2
  have hΦ0 : (0 : ℝ) ∈ Set.Ioo (-p.ς) p.ς := ⟨neg_lt_zero.mpr p.ς_pos, p.ς_pos⟩
  have hf_cont : ContinuousOn f (Set.Ico 0 p.ς) := fun u hu ↦
    (p.hasDerivAt_tangentMeetY_sub_gammaLarge_snd hζ hR ⟨by linarith [p.ς_pos, hu.1], hu.2⟩
      hθ_lo hθ_hi).continuousAt.continuousWithinAt
  have hf0 : f 0 = 0 := by dsimp only [f]; rw [p.tangent_intersection_height_eq_zero hζ hR hθ_lo
    hθ_hi, sub_self]
  have hderiv0 := p.hasDerivAt_tangentMeetY_sub_gammaLarge_snd hζ hR hΦ0 hθ_lo hθ_hi
  have hf'_pos := p.deriv_tangentMeetY_sub_gammaLarge_snd_zero hζ hR hθ_lo hθ_hi
  rw [hderiv0.deriv] at hf'_pos
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp hderiv0.tendsto_slope_zero_right _
    hf'_pos
  set Φ₀ := min (δ / 2) (p.ς / 2)
  have hΦ₀_mem : Φ₀ ∈ Set.Ioo 0 p.ς := ⟨lt_min (half_pos hδ_pos) (half_pos p.ς_pos),
    (min_le_right _ _).trans_lt (half_lt_self p.ς_pos)⟩
  have hdist : dist Φ₀ 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hΦ₀_mem.1]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
  have hlt := hδ hΦ₀_mem.1 hdist
  change dist (Φ₀⁻¹ • (f (0 + Φ₀) - f 0)) _ < _ at hlt
  rw [zero_add, hf0, sub_zero, smul_eq_mul, Real.dist_eq, abs_lt] at hlt
  have hf₀_pos : 0 < f Φ₀ := by
    have := mul_pos hΦ₀_mem.1 (by linarith [hlt.1] : 0 < Φ₀⁻¹ * f Φ₀)
    rwa [mul_inv_cancel_left₀ hΦ₀_mem.1.ne'] at this
  by_contra hle; push Not at hle
  have hf_neg : f Φ < 0 := lt_of_le_of_ne (sub_nonpos.mpr hle)
    (sub_ne_zero.mpr (p.tangent_intersection_height_ne hζ hR hΦ hθ_lo hθ_hi).symm)
  rcases le_or_gt Φ Φ₀ with hΦ_le | hΦ₀_lt
  · obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc hΦ_le (hf_cont.mono fun u hu ↦
      ⟨hΦ.1.le.trans hu.1, hu.2.trans_lt hΦ₀_mem.2⟩) ⟨hf_neg.le, hf₀_pos.le⟩
    exact absurd (sub_eq_zero.mp hfc).symm (p.tangent_intersection_height_ne hζ hR
      ⟨hΦ.1.trans_le hc.1, hc.2.trans_lt hΦ₀_mem.2⟩ hθ_lo hθ_hi)
  · obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc' hΦ₀_lt.le (hf_cont.mono fun u hu ↦
      ⟨hΦ₀_mem.1.le.trans hu.1, hu.2.trans_lt hΦ.2⟩) ⟨hf_neg.le, hf₀_pos.le⟩
    exact absurd (sub_eq_zero.mp hfc).symm (p.tangent_intersection_height_ne hζ hR
      ⟨hΦ₀_mem.1.trans_le hc.1, hc.2.trans_lt hΦ.2⟩ hθ_lo hθ_hi)

/-- Strict anti-monotonicity of $\Phi \mapsto L_0(\Phi, \theta) / \tau_1(\Phi, \theta)$ on
$[0, \varsigma)$ for small $\theta \in [\arcsin(2r/R), \arcsin(\sqrt{4r/R})]$. -/
theorem LemonParams.strictAntiOn_backwardExcessSmall_div_forwardChordSmall (p : LemonParams)
    (hζ : p.ζ < Real.arctan (1 / 3)) (hR : 1700 * p.r < p.R) {θ : ℝ}
    (hθ_lo : Real.arcsin (2 * p.r / p.R) ≤ θ)
    (hθ_hi : θ ≤ Real.arcsin (Real.sqrt (4 * p.r / p.R))) :
    StrictAntiOn (fun Φ ↦ p.backwardExcessSmall Φ θ / p.forwardChordSmall Φ θ)
      (Set.Ico 0 p.ς) := by
  refine strictAntiOn_of_deriv_neg (convex_Ico 0 p.ς) (fun Φ hΦ ↦
      (p.hasDerivAt_backwardExcessSmall_div_forwardChordSmall hζ hR
        ⟨by linarith [p.ς_pos, hΦ.1], hΦ.2⟩ hθ_lo hθ_hi).continuousAt.continuousWithinAt)
    fun Φ hΦ ↦ ?_
  rw [interior_Ico] at hΦ
  have hΦ_Ioo : Φ ∈ Set.Ioo (-p.ς) p.ς := ⟨by linarith [p.ς_pos, hΦ.1], hΦ.2⟩
  rw [(p.hasDerivAt_backwardExcessSmall_div_forwardChordSmall hζ hR hΦ_Ioo hθ_lo hθ_hi).deriv]
  obtain ⟨hβ_mem, hα_mem⟩ :=
    (p.small_theta_hit_angles hζ hR hΦ_Ioo hθ_lo hθ_hi).2.2.2.2.2.2 hΦ.1.le
  have hsin : 0 < Real.sin (p.forwardHitAngleSmall Φ θ - p.backwardExtAngleSmall Φ θ) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hβ_mem.2, hα_mem.1])
      (by linarith [hβ_mem.1, hα_mem.2, Real.pi_gt_three])
  have hden := mul_pos (mul_pos (p.backwardHalfChordSmall_pos hΦ_Ioo θ)
    (p.forwardHalfChordSmall_pos hΦ_Ioo θ)) (sq_pos_of_pos (p.forwardChordSmall_pos hΦ_Ioo θ))
  exact mul_neg_of_pos_of_neg
    (div_pos (mul_pos (mul_pos p.centerDist_pos (sq_pos_of_pos p.hr)) hsin) hden)
    (sub_neg.mpr (p.gammaLarge_snd_lt_tangentMeetY hζ hR hΦ hθ_lo hθ_hi))

end RatioMonotonicity

end Dynamics

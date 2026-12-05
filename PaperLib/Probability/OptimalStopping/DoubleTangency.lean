module

public import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv

/-!
# Parametric Double-Tangency Implicit Function Theory and Chord Envelopes

One-dimensional parametric double-tangency (chord pasting) system for a left obstacle
$H_l : \mathbb{R} \to \mathbb{R}$ and right obstacle family
$H_r : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ (spatial coordinate $y$, parameter $c$): spatial
Jacobian and explicit inverse, local and global $C^n$ implicit function regularity via
`TauCeti.Analysis.Calculus.ImplicitFunctionTheorem`, exact Crámer implicit derivative formulas, and
global $C^1$ smooth-fit, convexity, and parameter-sensitivity theory for the chord envelope.

## Main declarations

All declarations live in `ProbabilityTheory`:
* Predicate & residual: `IsDoubleTangency`, `doubleTangencyResidual`,
  `isDoubleTangency_iff_residual_eq_zero`, `isDoubleTangency_congr`.
* Spatial Jacobian: `doubleTangencyJacobian`, `doubleTangencyJacobianInv`,
  `doubleTangencyJacobianEquiv`, `hasFDerivAt_doubleTangencyResidual_snd`,
  `isInvertible_fderiv_doubleTangencyResidual_comp_inr`.
* Implicit function & regularity: `contDiffAt_doubleTangencyResidual`,
  `contDiffAt_doubleTangencyResidual_of_contDiffAt`, `exists_isOpen_contDiffOn_doubleTangency`,
  `exists_isOpen_contDiffOn_doubleTangency_of_contDiffAt`,
  `contDiffAt_of_continuousAt_isDoubleTangency`, `contDiffOn_of_continuousOn_isDoubleTangency`
  (`_c2` variants).
* Crámer implicit derivatives: `mul_deriv_second_left_eq_deriv_param`,
  `deriv_second_left_mul_eq_deriv_param_div`, `hasDerivAt_leftContact_eq`,
  `deriv_second_right_mul_eq`, `hasDerivAt_rightContact_eq`, `leftContact_deriv_neg_iff`,
  `leftContact_deriv_nonpos_iff`, `leftContact_deriv_pos_iff`, `rightContact_deriv_neg_iff`.
* Chord envelope: `doubleTangencyEnvelope`, `doubleTangencyEnvelopeDeriv`,
  `hasDerivAt_doubleTangencyEnvelope`, `continuous_doubleTangencyEnvelope`,
  `continuous_deriv_doubleTangencyEnvelope`, `contDiff_one_doubleTangencyEnvelope`,
  `convexOn_doubleTangencyEnvelope`, `hasDerivAt_doubleTangencyEnvelope_param_chord`,
  `hasDerivAt_doubleTangencyEnvelope_param_chord_eq_ratio`,
  `deriv_doubleTangencyEnvelope_param_chord_neg_iff`,
  `deriv_doubleTangencyEnvelope_param_chord_neg`.
* Witnesses on `ℝ`: `isDoubleTangency_quadratic_witness`, `exists_isDoubleTangency`,
  `not_isDoubleTangency_quadratic_witness`, `exists_not_isDoubleTangency`,
  `hasDerivAt_doubleTangencyEnvelope_quadratic_param`.
-/

@[expose] public section

open Filter Set
open scoped ContDiff Topology

namespace ProbabilityTheory

/-! ### Double-tangency predicate and residual map -/

section Predicate
variable {Hl : ℝ → ℝ} {Hr : ℝ → ℝ → ℝ}

/-- Parametric double-tangency between left obstacle `Hl` and right obstacle `Hr · c` at contact
points `y₁ < y₂`: matching slopes and tangent chord meeting `(y₂, Hr y₂ c)`. -/
def IsDoubleTangency (Hl : ℝ → ℝ) (Hr : ℝ → ℝ → ℝ) (c y₁ y₂ : ℝ) : Prop :=
  y₁ < y₂ ∧ deriv Hl y₁ = deriv (Hr · c) y₂ ∧ Hr y₂ c - Hl y₁ = (y₂ - y₁) * deriv Hl y₁

theorem isDoubleTangency_def (Hl : ℝ → ℝ) (Hr : ℝ → ℝ → ℝ) (c y₁ y₂ : ℝ) :
    IsDoubleTangency Hl Hr c y₁ y₂ ↔
      y₁ < y₂ ∧ deriv Hl y₁ = deriv (Hr · c) y₂ ∧ Hr y₂ c - Hl y₁ = (y₂ - y₁) * deriv Hl y₁ :=
  Iff.rfl

namespace IsDoubleTangency
variable {c y₁ y₂ : ℝ}
theorem lt (h : IsDoubleTangency Hl Hr c y₁ y₂) : y₁ < y₂ := h.1

theorem ne (h : IsDoubleTangency Hl Hr c y₁ y₂) : y₁ ≠ y₂ := h.1.ne

theorem sub_pos (h : IsDoubleTangency Hl Hr c y₁ y₂) : 0 < y₂ - y₁ := _root_.sub_pos.mpr h.1

theorem sub_ne_zero (h : IsDoubleTangency Hl Hr c y₁ y₂) : y₂ - y₁ ≠ 0 := h.sub_pos.ne'

theorem deriv_eq (h : IsDoubleTangency Hl Hr c y₁ y₂) : deriv Hl y₁ = deriv (Hr · c) y₂ := h.2.1

theorem chord_eq (h : IsDoubleTangency Hl Hr c y₁ y₂) :
    Hr y₂ c - Hl y₁ = (y₂ - y₁) * deriv Hl y₁ := h.2.2

theorem chord_value_eq (h : IsDoubleTangency Hl Hr c y₁ y₂) :
    Hr y₂ c = Hl y₁ + (y₂ - y₁) * deriv Hl y₁ := by linarith [h.chord_eq]

theorem slope_eq (h : IsDoubleTangency Hl Hr c y₁ y₂) :
    (Hr y₂ c - Hl y₁) / (y₂ - y₁) = deriv Hl y₁ := by
  rw [h.chord_eq, mul_div_cancel_left₀ _ h.sub_ne_zero]
end IsDoubleTangency

/-- Congruence for `IsDoubleTangency` under local agreement of `Hl` and `Hr · c`. -/
theorem isDoubleTangency_congr {Hl₁ Hl₂ : ℝ → ℝ} {Hr₁ Hr₂ : ℝ → ℝ → ℝ} {c y₁ y₂ : ℝ}
    (hHl : Hl₁ =ᶠ[𝓝 y₁] Hl₂) (hHr : (Hr₁ · c) =ᶠ[𝓝 y₂] (Hr₂ · c)) :
    IsDoubleTangency Hl₁ Hr₁ c y₁ y₂ ↔ IsDoubleTangency Hl₂ Hr₂ c y₁ y₂ := by
  simp only [isDoubleTangency_def, hHl.eq_of_nhds, hHr.eq_of_nhds, hHl.deriv_eq, hHr.deriv_eq]

/-- Residual map `ℝ × (ℝ × ℝ) → ℝ × ℝ` encoding the two scalar double-tangency equations. -/
noncomputable def doubleTangencyResidual (Hl : ℝ → ℝ) (Hr : ℝ → ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ :=
  (deriv Hl p.2.1 - deriv (Hr · p.1) p.2.2,
    Hr p.2.2 p.1 - Hl p.2.1 - (p.2.2 - p.2.1) * deriv Hl p.2.1)

theorem doubleTangencyResidual_def (Hl : ℝ → ℝ) (Hr : ℝ → ℝ → ℝ) :
    doubleTangencyResidual Hl Hr = fun p ↦ (deriv Hl p.2.1 - deriv (Hr · p.1) p.2.2,
      Hr p.2.2 p.1 - Hl p.2.1 - (p.2.2 - p.2.1) * deriv Hl p.2.1) := rfl

@[simp] theorem doubleTangencyResidual_apply (Hl : ℝ → ℝ) (Hr : ℝ → ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    doubleTangencyResidual Hl Hr p = (deriv Hl p.2.1 - deriv (Hr · p.1) p.2.2,
      Hr p.2.2 p.1 - Hl p.2.1 - (p.2.2 - p.2.1) * deriv Hl p.2.1) := rfl

theorem doubleTangencyResidual_eq_zero_iff {c y₁ y₂ : ℝ} :
    doubleTangencyResidual Hl Hr (c, (y₁, y₂)) = 0 ↔
      deriv Hl y₁ = deriv (Hr · c) y₂ ∧ Hr y₂ c - Hl y₁ = (y₂ - y₁) * deriv Hl y₁ := by
  simp [Prod.ext_iff, sub_eq_zero]

/-- Double tangency holds iff `y₁ < y₂` and the residual vanishes at `(c, (y₁, y₂))`. -/
theorem isDoubleTangency_iff_residual_eq_zero {c y₁ y₂ : ℝ} :
    IsDoubleTangency Hl Hr c y₁ y₂ ↔ y₁ < y₂ ∧ doubleTangencyResidual Hl Hr (c, (y₁, y₂)) = 0 := by
  rw [isDoubleTangency_def, doubleTangencyResidual_eq_zero_iff]

theorem IsDoubleTangency.residual_eq_zero {c y₁ y₂ : ℝ} (h : IsDoubleTangency Hl Hr c y₁ y₂) :
    doubleTangencyResidual Hl Hr (c, (y₁, y₂)) = 0 := (isDoubleTangency_iff_residual_eq_zero.mp h).2
end Predicate

/-! ### Exact spatial Jacobian and invertibility -/

section Jacobian
open ContinuousLinearMap (fst snd)

/-- Spatial Jacobian `(δ₁, δ₂) ↦ (a * δ₁ - b * δ₂, -(d * a) * δ₁)` of the double-tangency
residual, where `a = Hl''(y₁)`, `b = ∂_yy Hr(y₂, c)`, and `d = y₂ - y₁`. -/
def doubleTangencyJacobian (a b d : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (a • fst ℝ ℝ ℝ - b • snd ℝ ℝ ℝ).prod ((-(d * a)) • fst ℝ ℝ ℝ)

theorem doubleTangencyJacobian_def (a b d : ℝ) : doubleTangencyJacobian a b d =
    (a • fst ℝ ℝ ℝ - b • snd ℝ ℝ ℝ).prod ((-(d * a)) • fst ℝ ℝ ℝ) := rfl

@[simp] theorem doubleTangencyJacobian_apply (a b d : ℝ) (δ : ℝ × ℝ) :
    doubleTangencyJacobian a b d δ = (a * δ.1 - b * δ.2, -(d * a) * δ.1) := by
  simp [doubleTangencyJacobian]

/-- Explicit inverse of `doubleTangencyJacobian a b d` when `a ≠ 0`, `b ≠ 0`, and `d ≠ 0`. -/
noncomputable def doubleTangencyJacobianInv (a b d : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  ((-(d * a)⁻¹) • snd ℝ ℝ ℝ).prod ((-b⁻¹) • fst ℝ ℝ ℝ - (d * b)⁻¹ • snd ℝ ℝ ℝ)

theorem doubleTangencyJacobianInv_def (a b d : ℝ) : doubleTangencyJacobianInv a b d =
    ((-(d * a)⁻¹) • snd ℝ ℝ ℝ).prod ((-b⁻¹) • fst ℝ ℝ ℝ - (d * b)⁻¹ • snd ℝ ℝ ℝ) := rfl

@[simp] theorem doubleTangencyJacobianInv_apply (a b d : ℝ) (u : ℝ × ℝ) :
    doubleTangencyJacobianInv a b d u = (-(d * a)⁻¹ * u.2, -b⁻¹ * u.1 - (d * b)⁻¹ * u.2) := by
  simp [doubleTangencyJacobianInv]

section Inv
variable {a b d : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0)
include ha hb hd
theorem doubleTangencyJacobianInv_apply_div (u : ℝ × ℝ) :
    doubleTangencyJacobianInv a b d u = (-u.2 / (d * a), -(d * u.1 + u.2) / (d * b)) := by
  simp only [doubleTangencyJacobianInv_apply]; exact Prod.ext (by field_simp) (by field_simp; ring)

theorem doubleTangencyJacobian_left_inv :
    Function.LeftInverse (doubleTangencyJacobianInv a b d) (doubleTangencyJacobian a b d) := by
  intro δ; simp only [doubleTangencyJacobianInv_apply, doubleTangencyJacobian_apply]
  exact Prod.ext (by field_simp) (by field_simp; ring)

theorem doubleTangencyJacobian_right_inv :
    Function.RightInverse (doubleTangencyJacobianInv a b d) (doubleTangencyJacobian a b d) := by
  intro u; simp only [doubleTangencyJacobianInv_apply, doubleTangencyJacobian_apply]
  exact Prod.ext (by field_simp; ring) (by field_simp)
end Inv

/-- Explicit continuous linear equivalence for the non-degenerate spatial Jacobian. -/
noncomputable def doubleTangencyJacobianEquiv (a b d : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0) :
    (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  ContinuousLinearEquiv.equivOfInverse (doubleTangencyJacobian a b d)
    (doubleTangencyJacobianInv a b d) (doubleTangencyJacobian_left_inv ha hb hd)
    (doubleTangencyJacobian_right_inv ha hb hd)
section EquivAPI
variable (a b d : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0)
theorem doubleTangencyJacobianEquiv_def : doubleTangencyJacobianEquiv a b d ha hb hd =
    ContinuousLinearEquiv.equivOfInverse (doubleTangencyJacobian a b d)
      (doubleTangencyJacobianInv a b d) (doubleTangencyJacobian_left_inv ha hb hd)
      (doubleTangencyJacobian_right_inv ha hb hd) := rfl

@[simp] theorem coe_doubleTangencyJacobianEquiv :
    (doubleTangencyJacobianEquiv a b d ha hb hd : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) =
      doubleTangencyJacobian a b d := ContinuousLinearMap.ext fun _ ↦ rfl

@[simp] theorem doubleTangencyJacobianEquiv_apply (δ : ℝ × ℝ) :
    doubleTangencyJacobianEquiv a b d ha hb hd δ = (a * δ.1 - b * δ.2, -(d * a) * δ.1) := by
  simp [doubleTangencyJacobianEquiv]

@[simp] theorem doubleTangencyJacobianEquiv_symm_apply (u : ℝ × ℝ) :
    (doubleTangencyJacobianEquiv a b d ha hb hd).symm u =
      (-(d * a)⁻¹ * u.2, -b⁻¹ * u.1 - (d * b)⁻¹ * u.2) := by simp [doubleTangencyJacobianEquiv]
end EquivAPI

/-- The spatial Jacobian is invertible whenever `a ≠ 0`, `b ≠ 0`, and `d ≠ 0`. -/
theorem isInvertible_doubleTangencyJacobian {a b d : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0) :
    (doubleTangencyJacobian a b d).IsInvertible :=
  ⟨doubleTangencyJacobianEquiv a b d ha hb hd, coe_doubleTangencyJacobianEquiv a b d ha hb hd⟩

private theorem hasFDerivAt_comp_linear {f : ℝ → ℝ} {L : (ℝ × ℝ) →L[ℝ] ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f (L p)) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ f (L q)) (deriv f (L p) • L) p := by
  have h := hf.hasDerivAt.hasFDerivAt.comp p L.hasFDerivAt
  rwa [show (ContinuousLinearMap.toSpanSingleton ℝ (deriv f (L p))).comp L = deriv f (L p) • L from
    ContinuousLinearMap.ext fun _ ↦ by
      simp [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm]] at h

section SpatialFDeriv
variable {Hl : ℝ → ℝ} {Hr : ℝ → ℝ → ℝ} {c y₁ y₂ : ℝ}
  (hHl₁ : DifferentiableAt ℝ Hl y₁) (hHl₂ : DifferentiableAt ℝ (deriv Hl) y₁)
  (hHr₁ : DifferentiableAt ℝ (Hr · c) y₂) (hHr₂ : DifferentiableAt ℝ (deriv (Hr · c)) y₂)
include hHl₁ hHl₂ hHr₁ hHr₂

/-- At `(y₁, y₂)` with matching slopes, the Fréchet derivative of
`q ↦ doubleTangencyResidual Hl Hr (c, q)` equals `doubleTangencyJacobian`. -/
theorem hasFDerivAt_doubleTangencyResidual_snd (hslope : deriv Hl y₁ = deriv (Hr · c) y₂) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ doubleTangencyResidual Hl Hr (c, q))
      (doubleTangencyJacobian (deriv (deriv Hl) y₁) (deriv (deriv (Hr · c)) y₂) (y₂ - y₁))
      (y₁, y₂) := by
  let F := fst ℝ ℝ ℝ; let S := snd ℝ ℝ ℝ
  have h1l := hasFDerivAt_comp_linear (L := F) (p := (y₁, y₂)) hHl₂
  have h1r := hasFDerivAt_comp_linear (L := S) (p := (y₁, y₂)) hHr₂
  have h2Hr := hasFDerivAt_comp_linear (L := S) (p := (y₁, y₂)) hHr₁
  have h2Hl := hasFDerivAt_comp_linear (L := F) (p := (y₁, y₂)) hHl₁
  have hL : (deriv (Hr · c) y₂ • S - deriv Hl y₁ • F) -
      ((y₂ - y₁) • (deriv (deriv Hl) y₁ • F) + deriv Hl y₁ • (S - F)) =
      (-((y₂ - y₁) * deriv (deriv Hl) y₁)) • F := ContinuousLinearMap.ext fun _ ↦ by
    simp only [F, S, sub_apply, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul]; rw [hslope]; ring
  have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ deriv Hl q.1 - deriv (Hr · c) q.2)
      (deriv (deriv Hl) y₁ • F - deriv (deriv (Hr · c)) y₂ • S) (y₁, y₂) := h1l.sub h1r
  have h2 : HasFDerivAt (fun q : ℝ × ℝ ↦ Hr q.2 c - Hl q.1 - (q.2 - q.1) * deriv Hl q.1)
      ((-((y₂ - y₁) * deriv (deriv Hl) y₁)) • F) (y₁, y₂) :=
    hL ▸ (h2Hr.sub h2Hl).sub ((hasFDerivAt_snd.sub hasFDerivAt_fst).mul h1l)
  exact h1.prodMk h2

/-- Identification of the spatial partial Fréchet derivative with `doubleTangencyJacobian`. -/
theorem fderiv_doubleTangencyResidual_comp_inr
    (hdiff : DifferentiableAt ℝ (doubleTangencyResidual Hl Hr) (c, (y₁, y₂)))
    (hslope : deriv Hl y₁ = deriv (Hr · c) y₂) :
    fderiv ℝ (doubleTangencyResidual Hl Hr) (c, (y₁, y₂)) ∘L
        ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ) =
      doubleTangencyJacobian (deriv (deriv Hl) y₁) (deriv (deriv (Hr · c)) y₂) (y₂ - y₁) :=
  (hdiff.hasFDerivAt.comp (y₁, y₂)
    ((hasFDerivAt_const c (y₁, y₂)).prodMk (hasFDerivAt_id (y₁, y₂)))).unique
    (hasFDerivAt_doubleTangencyResidual_snd hHl₁ hHl₂ hHr₁ hHr₂ hslope)

/-- Non-degeneracy of the spatial partial Fréchet derivative when `Hl''(y₁) ≠ 0`, `∂_yy Hr ≠ 0`. -/
theorem isInvertible_fderiv_doubleTangencyResidual_comp_inr
    (hdiff : DifferentiableAt ℝ (doubleTangencyResidual Hl Hr) (c, (y₁, y₂)))
    (hdt : IsDoubleTangency Hl Hr c y₁ y₂)
    (ha : deriv (deriv Hl) y₁ ≠ 0) (hb : deriv (deriv (Hr · c)) y₂ ≠ 0) :
    (fderiv ℝ (doubleTangencyResidual Hl Hr) (c, (y₁, y₂)) ∘L
      ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)).IsInvertible := by
  rw [fderiv_doubleTangencyResidual_comp_inr hHl₁ hHl₂ hHr₁ hHr₂ hdiff hdt.deriv_eq]
  exact isInvertible_doubleTangencyJacobian ha hb hdt.sub_ne_zero
end SpatialFDeriv
end Jacobian

/-! ### Smoothness lifting and implicit function regularity -/

section ImplicitFunction
variable {Hl : ℝ → ℝ} {Hr : ℝ → ℝ → ℝ}

/-- Componentwise `C^n` regularity lifts to `doubleTangencyResidual Hl Hr`. -/
theorem contDiffAt_doubleTangencyResidual {c y₁ y₂ : ℝ} {n : ℕ∞ω}
    (hHl : ContDiffAt ℝ n Hl y₁) (hHl' : ContDiffAt ℝ n (deriv Hl) y₁)
    (hHr : ContDiffAt ℝ n (Function.uncurry Hr) (y₂, c))
    (hHr' : ContDiffAt ℝ n (fun p : ℝ × ℝ ↦ deriv (Hr · p.2) p.1) (y₂, c)) :
    ContDiffAt ℝ n (doubleTangencyResidual Hl Hr) (c, (y₁, y₂)) := by
  let p₀ := (c, (y₁, y₂))
  have hy₁ : ContDiffAt ℝ n (fun p : _ × _ × _ ↦ p.2.1) p₀ := contDiffAt_fst.comp p₀ contDiffAt_snd
  have hy₂ : ContDiffAt ℝ n (fun p : _ × _ × _ ↦ p.2.2) p₀ := contDiffAt_snd.comp p₀ contDiffAt_snd
  have hpair := hy₂.prodMk (contDiffAt_fst : ContDiffAt ℝ n (fun p : ℝ × (ℝ × ℝ) ↦ p.1) _)
  rw [doubleTangencyResidual_def]
  exact ((hHl'.comp p₀ hy₁).sub (hHr'.comp p₀ hpair)).prodMk
    (((hHr.comp p₀ hpair).sub (hHl.comp p₀ hy₁)).sub ((hy₂.sub hy₁).mul (hHl'.comp p₀ hy₁)))

private theorem deriv_fst_eq_fderiv {p : ℝ × ℝ}
    (h : DifferentiableAt ℝ (Function.uncurry Hr) p) :
    deriv (Hr · p.2) p.1 = fderiv ℝ (Function.uncurry Hr) p (1, 0) := by
  have hm : HasDerivAt (fun y : ℝ ↦ (y, p.2)) (1, 0) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  simpa only [Function.comp_def, Function.uncurry_apply_pair] using
    (h.hasFDerivAt.comp_hasDerivAt p.1 hm).deriv

/-- If `Function.uncurry Hr` is `C^m` at `p` (`n + 1 ≤ m`), its spatial partial is `C^n`. -/
theorem contDiffAt_partial_fst_of_contDiffAt {p : ℝ × ℝ} {m n : ℕ∞ω}
    (hHr : ContDiffAt ℝ m (Function.uncurry Hr) p) (hnm : n + 1 ≤ m) :
    ContDiffAt ℝ n (fun q : ℝ × ℝ ↦ deriv (Hr · q.2) q.1) p := by
  have h1m : (1 : ℕ∞ω) ≤ m := le_trans (by simp) hnm
  have heq : (fun q : ℝ × ℝ ↦ deriv (Hr · q.2) q.1) =ᶠ[𝓝 p]
      (fun q : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry Hr) q (1, 0)) :=
    ((hHr.of_le h1m).eventually (by simp)).mono fun _ hq ↦
      deriv_fst_eq_fderiv (hq.differentiableAt one_ne_zero)
  exact ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.contDiffAt.comp p
    (hHr.fderiv_right hnm)).congr_of_eventuallyEq heq

/-- Lifting `C^m` regularity (`n + 1 ≤ m`) of `Hl` and `Hr` to `C^n` of the residual. -/
theorem contDiffAt_doubleTangencyResidual_of_contDiffAt {c y₁ y₂ : ℝ} {m n : ℕ∞ω}
    (hHl : ContDiffAt ℝ m Hl y₁) (hHr : ContDiffAt ℝ m (Function.uncurry Hr) (y₂, c))
    (hnm : n + 1 ≤ m) : ContDiffAt ℝ n (doubleTangencyResidual Hl Hr) (c, (y₁, y₂)) :=
  contDiffAt_doubleTangencyResidual (hHl.of_le (le_trans le_self_add hnm)) (hHl.derivWithin hnm)
    (hHr.of_le (le_trans le_self_add hnm)) (contDiffAt_partial_fst_of_contDiffAt hHr hnm)

private theorem diff_hypotheses_of_contDiffAt_two {c y₁ y₂ : ℝ}
    (hHl : ContDiffAt ℝ 2 Hl y₁) (hHr : ContDiffAt ℝ 2 (Function.uncurry Hr) (y₂, c)) :
    DifferentiableAt ℝ Hl y₁ ∧ DifferentiableAt ℝ (deriv Hl) y₁ ∧
      DifferentiableAt ℝ (Hr · c) y₂ ∧ DifferentiableAt ℝ (deriv (Hr · c)) y₂ :=
  ⟨(hHl.of_le (by norm_cast)).differentiableAt one_ne_zero,
    (hHl.derivWithin (m := 1) (by norm_cast)).differentiableAt one_ne_zero,
    ((hHr.comp y₂ (contDiffAt_id.prodMk contDiffAt_const)).of_le (by norm_cast)).differentiableAt
      one_ne_zero,
    ((contDiffAt_partial_fst_of_contDiffAt hHr (n := 1) (by norm_cast)).comp y₂
      (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt one_ne_zero⟩

/-- **Local implicit function theorem for double tangency.** Produces open neighborhoods `U` of `c`
and `V` of `(y₁, y₂)` with a `C^n` map `g` on `U`, `g c = (y₁, y₂)`, unique in `U ×ˢ V`. -/
theorem exists_isOpen_contDiffOn_doubleTangency {s : Set (ℝ × (ℝ × ℝ))} {c y₁ y₂ : ℝ} {n : ℕ∞ω}
    (hres : ContDiffOn ℝ n (doubleTangencyResidual Hl Hr) s) (hs : IsOpen s)
    (hmem : (c, (y₁, y₂)) ∈ s) (hn : n ≠ 0) (hdt : IsDoubleTangency Hl Hr c y₁ y₂)
    (hHl₁ : DifferentiableAt ℝ Hl y₁) (hHl₂ : DifferentiableAt ℝ (deriv Hl) y₁)
    (hHr₁ : DifferentiableAt ℝ (Hr · c) y₂) (hHr₂ : DifferentiableAt ℝ (deriv (Hr · c)) y₂)
    (ha : deriv (deriv Hl) y₁ ≠ 0) (hb : deriv (deriv (Hr · c)) y₂ ≠ 0) :
    ∃ (U : Set ℝ) (V : Set (ℝ × ℝ)) (g : ℝ → ℝ × ℝ),
      IsOpen U ∧ c ∈ U ∧ IsOpen V ∧ (y₁, y₂) ∈ V ∧ ContDiffOn ℝ n g U ∧ g c = (y₁, y₂) ∧
      (∀ u ∈ U, g u ∈ V) ∧ (∀ u ∈ U, IsDoubleTangency Hl Hr u (g u).1 (g u).2) ∧
      (∀ u ∈ U, ∀ q ∈ V, doubleTangencyResidual Hl Hr (u, q) = 0 ↔ g u = q) := by
  have hres_at := hres.contDiffAt (hs.mem_nhds hmem)
  have hinv := isInvertible_fderiv_doubleTangencyResidual_comp_inr hHl₁ hHl₂ hHr₁ hHr₂
    (hres_at.differentiableAt hn) hdt ha hb
  obtain ⟨U₀, hU₀, hcU₀, hgU₀⟩ := hres.exists_isOpen_contDiffOn_implicitFunction hs hmem hn hinv
  let g := hres_at.implicitFunction hn hinv
  have hg_self : g c = (y₁, y₂) := hres_at.implicitFunction_apply_self hn hinv
  obtain ⟨U₁, hU₁, V₀, hV₀, hUV₀⟩ := mem_nhds_prod_iff.mp
    (hdt.residual_eq_zero ▸ hres_at.eventually_apply_eq_iff_implicitFunction hn hinv)
  obtain ⟨U₂, hU₂_sub, hU₂_open, hcU₂⟩ := mem_nhds_iff.mp hU₁
  obtain ⟨V₁, hV₁_sub, hV₁_open, hqV₁⟩ := mem_nhds_iff.mp hV₀
  let V : Set (ℝ × ℝ) := V₁ ∩ {q : ℝ × ℝ | q.1 < q.2}
  have hV_open : IsOpen V := hV₁_open.inter (isOpen_lt continuous_fst continuous_snd)
  let U : Set ℝ := (U₀ ∩ g ⁻¹' V) ∩ U₂
  have huniq : ∀ u ∈ U, ∀ q ∈ V, doubleTangencyResidual Hl Hr (u, q) = 0 ↔ g u = q :=
    fun u hu q hq ↦ hUV₀ (Set.mk_mem_prod (hU₂_sub hu.2) (hV₁_sub hq.1))
  exact ⟨U, V, g, (hgU₀.continuousOn.isOpen_inter_preimage hU₀ hV_open).inter hU₂_open,
    ⟨⟨hcU₀, by simpa [Set.mem_preimage, hg_self] using ⟨hqV₁, hdt.lt⟩⟩, hcU₂⟩, hV_open,
    ⟨hqV₁, hdt.lt⟩, hgU₀.mono fun _ hu ↦ hu.1.1, hg_self, fun _ hu ↦ hu.1.2,
    fun u hu ↦ isDoubleTangency_iff_residual_eq_zero.mpr
      ⟨hu.1.2.2, (huniq u hu (g u) hu.1.2).mpr rfl⟩, huniq⟩

/-- `C^1` local implicit function theorem directly from `C^2` regularity of `Hl` and `Hr`. -/
theorem exists_isOpen_contDiffOn_doubleTangency_of_contDiffAt {c y₁ y₂ : ℝ}
    (hHl : ContDiffAt ℝ 2 Hl y₁) (hHr : ContDiffAt ℝ 2 (Function.uncurry Hr) (y₂, c))
    (hdt : IsDoubleTangency Hl Hr c y₁ y₂)
    (ha : deriv (deriv Hl) y₁ ≠ 0) (hb : deriv (deriv (Hr · c)) y₂ ≠ 0) :
    ∃ (U : Set ℝ) (V : Set (ℝ × ℝ)) (g : ℝ → ℝ × ℝ),
      IsOpen U ∧ c ∈ U ∧ IsOpen V ∧ (y₁, y₂) ∈ V ∧ ContDiffOn ℝ 1 g U ∧ g c = (y₁, y₂) ∧
      (∀ u ∈ U, g u ∈ V) ∧ (∀ u ∈ U, IsDoubleTangency Hl Hr u (g u).1 (g u).2) ∧
      (∀ u ∈ U, ∀ q ∈ V, doubleTangencyResidual Hl Hr (u, q) = 0 ↔ g u = q) := by
  have hres_at := contDiffAt_doubleTangencyResidual_of_contDiffAt hHl hHr (n := 1) (by norm_cast)
  obtain ⟨s, hs_sub, hs_open, hmem⟩ := mem_nhds_iff.mp (hres_at.eventually (by simp))
  obtain ⟨hHl₁, hHl₂, hHr₁, hHr₂⟩ := diff_hypotheses_of_contDiffAt_two hHl hHr
  exact exists_isOpen_contDiffOn_doubleTangency (fun _ hp ↦ (hs_sub hp).contDiffWithinAt)
    hs_open hmem one_ne_zero hdt hHl₁ hHl₂ hHr₁ hHr₂ ha hb

section CurveReg
variable {y₁ y₂ : ℝ → ℝ}

/-- **Local curve regularity.** Any continuous branch solving double tangency near `c` at a
non-degenerate solution is `C^n` at `c` (hence differentiable at `c`). -/
theorem contDiffAt_of_continuousAt_isDoubleTangency {c : ℝ} {n : ℕ∞ω}
    (hres : ContDiffAt ℝ n (doubleTangencyResidual Hl Hr) (c, (y₁ c, y₂ c))) (hn : n ≠ 0)
    (hy₁_cont : ContinuousAt y₁ c) (hy₂_cont : ContinuousAt y₂ c)
    (hdt_near : ∀ᶠ u in 𝓝 c, IsDoubleTangency Hl Hr u (y₁ u) (y₂ u))
    (hHl₁ : DifferentiableAt ℝ Hl (y₁ c)) (hHl₂ : DifferentiableAt ℝ (deriv Hl) (y₁ c))
    (hHr₁ : DifferentiableAt ℝ (Hr · c) (y₂ c)) (hHr₂ : DifferentiableAt ℝ (deriv (Hr · c)) (y₂ c))
    (ha : deriv (deriv Hl) (y₁ c) ≠ 0) (hb : deriv (deriv (Hr · c)) (y₂ c) ≠ 0) :
    ContDiffAt ℝ n (fun u ↦ (y₁ u, y₂ u)) c := by
  have hdt := hdt_near.self_of_nhds
  have hinv := isInvertible_fderiv_doubleTangencyResidual_comp_inr hHl₁ hHl₂ hHr₁ hHr₂
    (hres.differentiableAt hn) hdt ha hb
  have hc : ContinuousAt (fun u ↦ (u, (y₁ u, y₂ u))) c :=
    continuousAt_id.prodMk (hy₁_cont.prodMk hy₂_cont)
  exact (hres.contDiffAt_implicitFunction hn hinv).congr_of_eventuallyEq <| by
    filter_upwards [hdt_near, hc.preimage_mem_nhds
      (hdt.residual_eq_zero ▸ hres.eventually_apply_eq_iff_implicitFunction hn hinv)] with _ hu hi
    exact (hi.mp hu.residual_eq_zero).symm

/-- `C^1` local curve regularity directly from `C^2` regularity of `Hl` and `Hr`. -/
theorem contDiffAt_of_continuousAt_isDoubleTangency_c2 {c : ℝ}
    (hHl : ContDiffAt ℝ 2 Hl (y₁ c)) (hHr : ContDiffAt ℝ 2 (Function.uncurry Hr) (y₂ c, c))
    (hy₁_cont : ContinuousAt y₁ c) (hy₂_cont : ContinuousAt y₂ c)
    (hdt_near : ∀ᶠ u in 𝓝 c, IsDoubleTangency Hl Hr u (y₁ u) (y₂ u))
    (ha : deriv (deriv Hl) (y₁ c) ≠ 0) (hb : deriv (deriv (Hr · c)) (y₂ c) ≠ 0) :
    ContDiffAt ℝ 1 (fun u ↦ (y₁ u, y₂ u)) c := by
  obtain ⟨hHl₁, hHl₂, hHr₁, hHr₂⟩ := diff_hypotheses_of_contDiffAt_two hHl hHr
  exact contDiffAt_of_continuousAt_isDoubleTangency
    (contDiffAt_doubleTangencyResidual_of_contDiffAt hHl hHr (n := 1) (by norm_cast))
    one_ne_zero hy₁_cont hy₂_cont hdt_near hHl₁ hHl₂ hHr₁ hHr₂ ha hb

/-- **Global curve regularity on an open set** (e.g. `Set.Ioo a b`). -/
theorem contDiffOn_of_continuousOn_isDoubleTangency {I : Set ℝ} {n : ℕ∞ω} (hI : IsOpen I)
    (hn : n ≠ 0) (hy₁_cont : ContinuousOn y₁ I) (hy₂_cont : ContinuousOn y₂ I)
    (hdt : ∀ u ∈ I, IsDoubleTangency Hl Hr u (y₁ u) (y₂ u))
    (hres : ∀ u ∈ I, ContDiffAt ℝ n (doubleTangencyResidual Hl Hr) (u, (y₁ u, y₂ u)))
    (hHl₁ : ∀ u ∈ I, DifferentiableAt ℝ Hl (y₁ u))
    (hHl₂ : ∀ u ∈ I, DifferentiableAt ℝ (deriv Hl) (y₁ u))
    (hHr₁ : ∀ u ∈ I, DifferentiableAt ℝ (Hr · u) (y₂ u))
    (hHr₂ : ∀ u ∈ I, DifferentiableAt ℝ (deriv (Hr · u)) (y₂ u))
    (ha : ∀ u ∈ I, deriv (deriv Hl) (y₁ u) ≠ 0) (hb : ∀ u ∈ I, deriv (deriv (Hr · u)) (y₂ u) ≠ 0) :
    ContDiffOn ℝ n (fun u ↦ (y₁ u, y₂ u)) I := fun c hc ↦
  (contDiffAt_of_continuousAt_isDoubleTangency (hres c hc) hn
    (hy₁_cont.continuousAt (hI.mem_nhds hc)) (hy₂_cont.continuousAt (hI.mem_nhds hc))
    (eventually_of_mem (hI.mem_nhds hc) hdt)
    (hHl₁ c hc) (hHl₂ c hc) (hHr₁ c hc) (hHr₂ c hc) (ha c hc) (hb c hc)).contDiffWithinAt

/-- `C^1` global curve regularity on an open set `I` directly from `C^2` obstacle regularity. -/
theorem contDiffOn_of_continuousOn_isDoubleTangency_c2 {I : Set ℝ} (hI : IsOpen I)
    (hy₁_cont : ContinuousOn y₁ I) (hy₂_cont : ContinuousOn y₂ I)
    (hdt : ∀ u ∈ I, IsDoubleTangency Hl Hr u (y₁ u) (y₂ u))
    (hHl : ∀ u ∈ I, ContDiffAt ℝ 2 Hl (y₁ u))
    (hHr : ∀ u ∈ I, ContDiffAt ℝ 2 (Function.uncurry Hr) (y₂ u, u))
    (ha : ∀ u ∈ I, deriv (deriv Hl) (y₁ u) ≠ 0) (hb : ∀ u ∈ I, deriv (deriv (Hr · u)) (y₂ u) ≠ 0) :
    ContDiffOn ℝ 1 (fun u ↦ (y₁ u, y₂ u)) I := fun c hc ↦
  (contDiffAt_of_continuousAt_isDoubleTangency_c2 (hHl c hc) (hHr c hc)
    (hy₁_cont.continuousAt (hI.mem_nhds hc)) (hy₂_cont.continuousAt (hI.mem_nhds hc))
    (eventually_of_mem (hI.mem_nhds hc) hdt) (ha c hc) (hb c hc)).contDiffWithinAt
end CurveReg
end ImplicitFunction

/-! ### Exact Crámer implicit derivative formulas -/

section CramerDerivatives

private theorem hasDerivAt_uncurry_comp {f : ℝ → ℝ → ℝ} {y : ℝ → ℝ} {y' c : ℝ}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (y c, c)) (hy : HasDerivAt y y' c) :
    HasDerivAt (fun u ↦ f (y u) u) (deriv (f · c) (y c) * y' + deriv (f (y c)) c) c := by
  have hpair : HasDerivAt (fun u ↦ (y u, u)) (y', 1) c := hy.prodMk (hasDerivAt_id c)
  have hcomp := hf.hasFDerivAt.comp_hasDerivAt (f := fun u ↦ (y u, u)) c hpair
  have h2 : deriv (f (y c)) c = fderiv ℝ (Function.uncurry f) (y c, c) (0, 1) := by
    have hm : HasDerivAt (fun u : ℝ ↦ (y c, u)) (0, 1) c :=
      (hasDerivAt_const c (y c)).prodMk (hasDerivAt_id c)
    simpa only [Function.comp_def, Function.uncurry_apply_pair] using
      (hf.hasFDerivAt.comp_hasDerivAt c hm).deriv
  have hvec : (y', (1 : ℝ)) = y' • ((1 : ℝ), (0 : ℝ)) + (1 : ℝ) • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rwa [show fderiv ℝ (Function.uncurry f) (y c, c) (y', 1) =
      deriv (f · c) (y c) * y' + deriv (f (y c)) c by
    rw [hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← deriv_fst_eq_fderiv hf,
      ← h2]; ring] at hcomp

section LeftContact
variable {Hl : ℝ → ℝ} {Hr : ℝ → ℝ → ℝ} {y₁ y₂ : ℝ → ℝ} {y₁' y₂' c : ℝ}
  (hy₁ : HasDerivAt y₁ y₁' c) (hy₂ : HasDerivAt y₂ y₂' c)
  (hdt_near : ∀ᶠ u in 𝓝 c, IsDoubleTangency Hl Hr u (y₁ u) (y₂ u))
  (hHl₁ : DifferentiableAt ℝ Hl (y₁ c)) (hHl₂ : DifferentiableAt ℝ (deriv Hl) (y₁ c))
  (hHr : DifferentiableAt ℝ (Function.uncurry Hr) (y₂ c, c))
include hy₁ hy₂ hdt_near hHl₁ hHl₂ hHr

/-- Multiplicative Crámer identity: `(y₂ c - y₁ c) * Hl''(y₁ c) * y₁' = ∂_c Hr(y₂ c, c)`. -/
theorem mul_deriv_second_left_eq_deriv_param :
    (y₂ c - y₁ c) * deriv (deriv Hl) (y₁ c) * y₁' = deriv (Hr (y₂ c)) c := by
  have hres2 : HasDerivAt (fun u ↦ Hr (y₂ u) u - Hl (y₁ u) - (y₂ u - y₁ u) * deriv Hl (y₁ u))
      ((deriv (Hr · c) (y₂ c) * y₂' + deriv (Hr (y₂ c)) c) - deriv Hl (y₁ c) * y₁' -
        ((y₂' - y₁') * deriv Hl (y₁ c) + (y₂ c - y₁ c) * (deriv (deriv Hl) (y₁ c) * y₁'))) c :=
    ((hasDerivAt_uncurry_comp hHr hy₂).sub (hHl₁.hasDerivAt.comp c hy₁)).sub
      ((hy₂.sub hy₁).mul (hHl₂.hasDerivAt.comp c hy₁))
  have heq := hres2.unique <| (hasDerivAt_const c (0 : ℝ)).congr_of_eventuallyEq <|
    hdt_near.mono fun _ hu ↦ by linarith [hu.chord_eq]
  rw [← hdt_near.self_of_nhds.deriv_eq] at heq; linarith

/-- Slope-rate identity `Hl''(y₁ c) * y₁' = ∂_c Hr(y₂ c, c) / (y₂ c - y₁ c)` (no `Hl'' ≠ 0`). -/
theorem deriv_second_left_mul_eq_deriv_param_div :
    deriv (deriv Hl) (y₁ c) * y₁' = deriv (Hr (y₂ c)) c / (y₂ c - y₁ c) := by
  rw [eq_div_iff hdt_near.self_of_nhds.sub_ne_zero]
  linarith [mul_deriv_second_left_eq_deriv_param hy₁ hy₂ hdt_near hHl₁ hHl₂ hHr]

/-- Exact Crámer formula: `y₁' = ∂_c Hr(y₂ c, c) / ((y₂ c - y₁ c) * Hl''(y₁ c))`. -/
theorem hasDerivAt_leftContact_eq (ha : deriv (deriv Hl) (y₁ c) ≠ 0) :
    y₁' = deriv (Hr (y₂ c)) c / ((y₂ c - y₁ c) * deriv (deriv Hl) (y₁ c)) := by
  rw [eq_div_iff (mul_ne_zero hdt_near.self_of_nhds.sub_ne_zero ha), mul_comm y₁']
  exact mul_deriv_second_left_eq_deriv_param hy₁ hy₂ hdt_near hHl₁ hHl₂ hHr

/-- When `Hl''(y₁ c) > 0`, `y₁' < 0` iff `∂_c Hr(y₂ c, c) < 0`. -/
theorem leftContact_deriv_neg_iff (ha : 0 < deriv (deriv Hl) (y₁ c)) :
    y₁' < 0 ↔ deriv (Hr (y₂ c)) c < 0 := by
  rw [hasDerivAt_leftContact_eq hy₁ hy₂ hdt_near hHl₁ hHl₂ hHr ha.ne',
    div_lt_iff₀ (mul_pos hdt_near.self_of_nhds.sub_pos ha), zero_mul]

/-- When `Hl''(y₁ c) > 0`, `y₁' ≤ 0` iff `∂_c Hr(y₂ c, c) ≤ 0`. -/
theorem leftContact_deriv_nonpos_iff (ha : 0 < deriv (deriv Hl) (y₁ c)) :
    y₁' ≤ 0 ↔ deriv (Hr (y₂ c)) c ≤ 0 := by
  rw [hasDerivAt_leftContact_eq hy₁ hy₂ hdt_near hHl₁ hHl₂ hHr ha.ne',
    div_le_iff₀ (mul_pos hdt_near.self_of_nhds.sub_pos ha), zero_mul]

/-- When `Hl''(y₁ c) > 0`, `0 < y₁'` iff `0 < ∂_c Hr(y₂ c, c)`. -/
theorem leftContact_deriv_pos_iff (ha : 0 < deriv (deriv Hl) (y₁ c)) :
    0 < y₁' ↔ 0 < deriv (Hr (y₂ c)) c := by
  rw [hasDerivAt_leftContact_eq hy₁ hy₂ hdt_near hHl₁ hHl₂ hHr ha.ne',
    lt_div_iff₀ (mul_pos hdt_near.self_of_nhds.sub_pos ha), zero_mul]
end LeftContact

section RightContact
variable {Hl : ℝ → ℝ} {Hr : ℝ → ℝ → ℝ} {y₁ y₂ : ℝ → ℝ} {y₁' y₂' c : ℝ}
  (hy₁ : HasDerivAt y₁ y₁' c) (hy₂ : HasDerivAt y₂ y₂' c)
  (hdt_near : ∀ᶠ u in 𝓝 c, IsDoubleTangency Hl Hr u (y₁ u) (y₂ u))
  (hHl₂ : DifferentiableAt ℝ (deriv Hl) (y₁ c))
  (hHr' : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ deriv (Hr · p.2) p.1) (y₂ c, c))
include hy₁ hy₂ hdt_near hHl₂ hHr'

/-- Multiplicative Crámer identity for `y₂'`. -/
theorem deriv_second_right_mul_eq :
    deriv (deriv (Hr · c)) (y₂ c) * y₂' =
      deriv (deriv Hl) (y₁ c) * y₁' - deriv (fun u ↦ deriv (Hr · u) (y₂ c)) c := by
  let G : ℝ → ℝ → ℝ := fun y u ↦ deriv (Hr · u) y
  have hdiff : HasDerivAt (fun u ↦ deriv Hl (y₁ u) - G (y₂ u) u)
      (deriv (deriv Hl) (y₁ c) * y₁' - (deriv (G · c) (y₂ c) * y₂' + deriv (G (y₂ c)) c)) c :=
    (hHl₂.hasDerivAt.comp c hy₁).sub (hasDerivAt_uncurry_comp (f := G) hHr' hy₂)
  have heq := hdiff.unique <| (hasDerivAt_const c (0 : ℝ)).congr_of_eventuallyEq <|
    hdt_near.mono fun _ hu ↦ sub_eq_zero.mpr hu.deriv_eq
  dsimp [G] at heq; linarith

/-- Exact Crámer formula for `y₂'`. -/
theorem hasDerivAt_rightContact_eq (hb : deriv (deriv (Hr · c)) (y₂ c) ≠ 0) :
    y₂' = (deriv (deriv Hl) (y₁ c) * y₁' - deriv (fun u ↦ deriv (Hr · u) (y₂ c)) c) /
      deriv (deriv (Hr · c)) (y₂ c) := by
  rw [eq_div_iff hb, mul_comm y₂']; exact deriv_second_right_mul_eq hy₁ hy₂ hdt_near hHl₂ hHr'

/-- When `∂_yy Hr(y₂ c, c) > 0`, `y₂' < 0` iff `∂_c Hr / (y₂ - y₁) < ∂_c (∂_y Hr)`. -/
theorem rightContact_deriv_neg_iff
    (hHl₁ : DifferentiableAt ℝ Hl (y₁ c)) (hHr : DifferentiableAt ℝ (Function.uncurry Hr) (y₂ c, c))
    (hb : 0 < deriv (deriv (Hr · c)) (y₂ c)) :
    y₂' < 0 ↔ deriv (Hr (y₂ c)) c / (y₂ c - y₁ c) < deriv (fun u ↦ deriv (Hr · u) (y₂ c)) c := by
  rw [hasDerivAt_rightContact_eq hy₁ hy₂ hdt_near hHl₂ hHr' hb.ne',
    deriv_second_left_mul_eq_deriv_param_div hy₁ hy₂ hdt_near hHl₁ hHl₂ hHr,
    div_lt_iff₀ hb, zero_mul, sub_lt_zero]
end RightContact
end CramerDerivatives

/-! ### Double-tangency chord envelope -/

section Envelope

/-- Piecewise double-tangency chord envelope `W(y; c)`: `Hl y` for `y ≤ y₁`, affine tangent chord
`Hl y₁ + (y - y₁) * deriv Hl y₁` for `y₁ < y < y₂`, and `Hr y c` for `y₂ ≤ y` (when `y₁ < y₂`). -/
noncomputable def doubleTangencyEnvelope (Hl : ℝ → ℝ) (Hr : ℝ → ℝ → ℝ) (y₁ y₂ c y : ℝ) : ℝ :=
  if y ≤ y₁ then Hl y else if y < y₂ then Hl y₁ + (y - y₁) * deriv Hl y₁ else Hr y c

theorem doubleTangencyEnvelope_def (Hl : ℝ → ℝ) (Hr : ℝ → ℝ → ℝ) (y₁ y₂ c y : ℝ) :
    doubleTangencyEnvelope Hl Hr y₁ y₂ c y =
      if y ≤ y₁ then Hl y else if y < y₂ then Hl y₁ + (y - y₁) * deriv Hl y₁ else Hr y c := rfl

/-- Piecewise spatial derivative matching `doubleTangencyEnvelope`: `deriv Hl y` for `y ≤ y₁`,
constant slope `deriv Hl y₁` on `(y₁, y₂)`, and `deriv (Hr · c) y` for `y₂ ≤ y`. -/
noncomputable def doubleTangencyEnvelopeDeriv (Hl : ℝ → ℝ) (Hr : ℝ → ℝ → ℝ) (y₁ y₂ c y : ℝ) : ℝ :=
  if y ≤ y₁ then deriv Hl y else if y < y₂ then deriv Hl y₁ else deriv (Hr · c) y

theorem doubleTangencyEnvelopeDeriv_def (Hl : ℝ → ℝ) (Hr : ℝ → ℝ → ℝ) (y₁ y₂ c y : ℝ) :
    doubleTangencyEnvelopeDeriv Hl Hr y₁ y₂ c y =
      if y ≤ y₁ then deriv Hl y else if y < y₂ then deriv Hl y₁ else deriv (Hr · c) y := rfl

variable {Hl : ℝ → ℝ} {Hr : ℝ → ℝ → ℝ} {y₁ y₂ c y : ℝ}

theorem doubleTangencyEnvelope_eq_left (hy : y ≤ y₁) :
    doubleTangencyEnvelope Hl Hr y₁ y₂ c y = Hl y := by
  simp only [doubleTangencyEnvelope_def, ite_eq_left_iff]; exact fun h ↦ absurd hy h

@[simp] theorem doubleTangencyEnvelope_at_left (Hl : ℝ → ℝ) (Hr : ℝ → ℝ → ℝ) (y₁ y₂ c : ℝ) :
    doubleTangencyEnvelope Hl Hr y₁ y₂ c y₁ = Hl y₁ := doubleTangencyEnvelope_eq_left le_rfl

theorem doubleTangencyEnvelope_eq_chord (h1 : y₁ < y) (h2 : y < y₂) :
    doubleTangencyEnvelope Hl Hr y₁ y₂ c y = Hl y₁ + (y - y₁) * deriv Hl y₁ := by
  simp [doubleTangencyEnvelope_def, not_le.mpr h1, h2]

theorem doubleTangencyEnvelope_eq_right (h12 : y₁ < y₂) (hy : y₂ ≤ y) :
    doubleTangencyEnvelope Hl Hr y₁ y₂ c y = Hr y c := by
  simp [doubleTangencyEnvelope_def, not_le.mpr (lt_of_lt_of_le h12 hy), not_lt.mpr hy]

theorem doubleTangencyEnvelope_at_right (h12 : y₁ < y₂) :
    doubleTangencyEnvelope Hl Hr y₁ y₂ c y₂ = Hr y₂ c := doubleTangencyEnvelope_eq_right h12 le_rfl

theorem doubleTangencyEnvelope_eq_chord_of_mem_Icc
    (hdt : IsDoubleTangency Hl Hr c y₁ y₂) (hy : y ∈ Set.Icc y₁ y₂) :
    doubleTangencyEnvelope Hl Hr y₁ y₂ c y = Hl y₁ + (y - y₁) * deriv Hl y₁ := by
  rcases eq_or_lt_of_le hy.1 with rfl | h1; · simp
  rcases eq_or_lt_of_le hy.2 with rfl | h2
  · exact (doubleTangencyEnvelope_at_right hdt.lt).trans hdt.chord_value_eq
  · exact doubleTangencyEnvelope_eq_chord h1 h2

theorem doubleTangencyEnvelopeDeriv_eq_left (hy : y ≤ y₁) :
    doubleTangencyEnvelopeDeriv Hl Hr y₁ y₂ c y = deriv Hl y := by
  simp only [doubleTangencyEnvelopeDeriv_def, ite_eq_left_iff]; exact fun h ↦ absurd hy h

@[simp] theorem doubleTangencyEnvelopeDeriv_at_left (Hl : ℝ → ℝ) (Hr : ℝ → ℝ → ℝ) (y₁ y₂ c : ℝ) :
    doubleTangencyEnvelopeDeriv Hl Hr y₁ y₂ c y₁ = deriv Hl y₁ :=
  doubleTangencyEnvelopeDeriv_eq_left le_rfl

theorem doubleTangencyEnvelopeDeriv_eq_chord (h1 : y₁ < y) (h2 : y < y₂) :
    doubleTangencyEnvelopeDeriv Hl Hr y₁ y₂ c y = deriv Hl y₁ := by
  simp [doubleTangencyEnvelopeDeriv_def, not_le.mpr h1, h2]

theorem doubleTangencyEnvelopeDeriv_eq_right (h12 : y₁ < y₂) (hy : y₂ ≤ y) :
    doubleTangencyEnvelopeDeriv Hl Hr y₁ y₂ c y = deriv (Hr · c) y := by
  simp [doubleTangencyEnvelopeDeriv_def, not_le.mpr (lt_of_lt_of_le h12 hy), not_lt.mpr hy]

theorem doubleTangencyEnvelopeDeriv_eq_chord_of_mem_Icc
    (hdt : IsDoubleTangency Hl Hr c y₁ y₂) (hy : y ∈ Set.Icc y₁ y₂) :
    doubleTangencyEnvelopeDeriv Hl Hr y₁ y₂ c y = deriv Hl y₁ := by
  rcases eq_or_lt_of_le hy.1 with rfl | h1; · simp
  rcases eq_or_lt_of_le hy.2 with rfl | h2
  · exact (doubleTangencyEnvelopeDeriv_eq_right hdt.lt le_rfl).trans hdt.deriv_eq.symm
  · exact doubleTangencyEnvelopeDeriv_eq_chord h1 h2

private theorem hasDerivAt_chord_affine (Hl : ℝ → ℝ) (y₁ y : ℝ) :
    HasDerivAt (fun z ↦ Hl y₁ + (z - y₁) * deriv Hl y₁) (deriv Hl y₁) y := by
  simpa [one_mul] using (((hasDerivAt_id y).sub_const y₁).mul_const (deriv Hl y₁)).const_add (Hl y₁)

/-- **Everywhere differentiability (smooth fit) of the chord envelope**, including `y₁` and `y₂`. -/
theorem hasDerivAt_doubleTangencyEnvelope (hdt : IsDoubleTangency Hl Hr c y₁ y₂)
    (hHl : y ≤ y₁ → DifferentiableAt ℝ Hl y) (hHr : y₂ ≤ y → DifferentiableAt ℝ (Hr · c) y) :
    HasDerivAt (doubleTangencyEnvelope Hl Hr y₁ y₂ c)
      (doubleTangencyEnvelopeDeriv Hl Hr y₁ y₂ c y) y := by
  let W := doubleTangencyEnvelope Hl Hr y₁ y₂ c
  rcases lt_trichotomy y y₁ with hy | hy | hy1
  · rw [doubleTangencyEnvelopeDeriv_eq_left hy.le]
    exact (hHl hy.le).hasDerivAt.congr_of_eventuallyEq <|
      eventually_of_mem (isOpen_Iio.mem_nhds hy) fun _ hz ↦ doubleTangencyEnvelope_eq_left hz.le
  · subst y; rw [doubleTangencyEnvelopeDeriv_at_left]
    have hl : HasDerivWithinAt W (deriv Hl y₁) (Iic y₁) y₁ :=
      (hHl le_rfl).hasDerivAt.hasDerivWithinAt.congr (fun _ ↦ doubleTangencyEnvelope_eq_left)
        (doubleTangencyEnvelope_at_left _ _ _ _ _)
    have hr : HasDerivWithinAt W (deriv Hl y₁) (Ici y₁) y₁ :=
      (hasDerivAt_chord_affine Hl y₁ y₁).hasDerivWithinAt.congr_of_eventuallyEq
        (by filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hdt.lt), self_mem_nhdsWithin]
            with _ h2 h1; exact doubleTangencyEnvelope_eq_chord_of_mem_Icc hdt ⟨h1, h2.le⟩)
        (by simp [W])
    simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using hl.union hr
  · rcases lt_trichotomy y y₂ with hy2 | hy2 | hy2
    · rw [doubleTangencyEnvelopeDeriv_eq_chord hy1 hy2]
      exact (hasDerivAt_chord_affine Hl y₁ y).congr_of_eventuallyEq <| eventually_of_mem
        (isOpen_Ioo.mem_nhds ⟨hy1, hy2⟩) fun _ hz ↦ doubleTangencyEnvelope_eq_chord hz.1 hz.2
    · subst y; rw [doubleTangencyEnvelopeDeriv_eq_right hdt.lt le_rfl, ← hdt.deriv_eq]
      have hl : HasDerivWithinAt W (deriv Hl y₁) (Iic y₂) y₂ :=
        (hasDerivAt_chord_affine Hl y₁ y₂).hasDerivWithinAt.congr_of_eventuallyEq
          (by filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hdt.lt), self_mem_nhdsWithin]
              with _ h1 h2; exact doubleTangencyEnvelope_eq_chord_of_mem_Icc hdt ⟨h1.le, h2⟩)
          (doubleTangencyEnvelope_eq_chord_of_mem_Icc hdt ⟨hdt.lt.le, le_rfl⟩)
      have hr : HasDerivWithinAt W (deriv Hl y₁) (Ici y₂) y₂ := hdt.deriv_eq.symm ▸
        (hHr le_rfl).hasDerivAt.hasDerivWithinAt.congr
          (fun _ ↦ doubleTangencyEnvelope_eq_right hdt.lt) (doubleTangencyEnvelope_at_right hdt.lt)
      simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using hl.union hr
    · rw [doubleTangencyEnvelopeDeriv_eq_right hdt.lt hy2.le]
      exact (hHr hy2.le).hasDerivAt.congr_of_eventuallyEq <| eventually_of_mem
        (isOpen_Ioi.mem_nhds hy2) fun _ hz ↦ doubleTangencyEnvelope_eq_right hdt.lt hz.le

/-- Pointwise evaluation of `deriv (doubleTangencyEnvelope Hl Hr y₁ y₂ c) y`. -/
theorem deriv_doubleTangencyEnvelope (hdt : IsDoubleTangency Hl Hr c y₁ y₂)
    (hHl : y ≤ y₁ → DifferentiableAt ℝ Hl y) (hHr : y₂ ≤ y → DifferentiableAt ℝ (Hr · c) y) :
    deriv (doubleTangencyEnvelope Hl Hr y₁ y₂ c) y = doubleTangencyEnvelopeDeriv Hl Hr y₁ y₂ c y :=
  (hasDerivAt_doubleTangencyEnvelope hdt hHl hHr).deriv

private theorem continuous_of_pieces {f : ℝ → ℝ} (y₁ y₂ : ℝ) (hc1 : ContinuousOn f (Iic y₁))
    (hc2 : ContinuousOn f (Icc y₁ y₂)) (hc3 : ContinuousOn f (Ici y₂)) : Continuous f := by
  have hunion : (Iic y₁ ∪ Icc y₁ y₂) ∪ Ici y₂ = univ := by
    ext z; simp only [mem_union, mem_Iic, mem_Icc, mem_Ici, mem_univ, iff_true]
    exact (le_or_gt z y₁).elim (Or.inl ∘ Or.inl) fun h1 ↦
      (le_or_gt z y₂).elim (fun h2 ↦ Or.inl (Or.inr ⟨h1.le, h2⟩)) (fun h2 ↦ Or.inr h2.le)
  exact continuousOn_univ.mp <| hunion ▸ (hc1.union_of_isClosed hc2 isClosed_Iic
    isClosed_Icc).union_of_isClosed hc3 (isClosed_Iic.union isClosed_Icc) isClosed_Ici

/-- Global continuity of `doubleTangencyEnvelope`. -/
theorem continuous_doubleTangencyEnvelope (hdt : IsDoubleTangency Hl Hr c y₁ y₂)
    (hHl : ContinuousOn Hl (Iic y₁)) (hHr : ContinuousOn (Hr · c) (Ici y₂)) :
    Continuous (doubleTangencyEnvelope Hl Hr y₁ y₂ c) :=
  continuous_of_pieces y₁ y₂ (hHl.congr fun _ ↦ doubleTangencyEnvelope_eq_left)
    ((by fun_prop : Continuous fun z ↦ Hl y₁ + (z - y₁) * deriv Hl y₁).continuousOn.congr
      fun _ ↦ doubleTangencyEnvelope_eq_chord_of_mem_Icc hdt)
    (hHr.congr fun _ ↦ doubleTangencyEnvelope_eq_right hdt.lt)

/-- Global continuity of `doubleTangencyEnvelopeDeriv`. -/
theorem continuous_doubleTangencyEnvelopeDeriv (hdt : IsDoubleTangency Hl Hr c y₁ y₂)
    (hHl' : ContinuousOn (deriv Hl) (Iic y₁)) (hHr' : ContinuousOn (deriv (Hr · c)) (Ici y₂)) :
    Continuous (doubleTangencyEnvelopeDeriv Hl Hr y₁ y₂ c) :=
  continuous_of_pieces y₁ y₂ (hHl'.congr fun _ ↦ doubleTangencyEnvelopeDeriv_eq_left)
    (continuousOn_const.congr fun _ ↦ doubleTangencyEnvelopeDeriv_eq_chord_of_mem_Icc hdt)
    (hHr'.congr fun _ ↦ doubleTangencyEnvelopeDeriv_eq_right hdt.lt)

section SmoothFitC1
variable (hdt : IsDoubleTangency Hl Hr c y₁ y₂)
  (hHl : ∀ z ≤ y₁, DifferentiableAt ℝ Hl z) (hHr : ∀ z ≥ y₂, DifferentiableAt ℝ (Hr · c) z)
  (hHl' : ContinuousOn (deriv Hl) (Iic y₁)) (hHr' : ContinuousOn (deriv (Hr · c)) (Ici y₂))
include hdt hHl hHr hHl' hHr'
/-- Global continuity of `deriv (doubleTangencyEnvelope Hl Hr y₁ y₂ c)`. -/
theorem continuous_deriv_doubleTangencyEnvelope :
    Continuous (deriv (doubleTangencyEnvelope Hl Hr y₁ y₂ c)) := by
  rw [show deriv (doubleTangencyEnvelope Hl Hr y₁ y₂ c) = doubleTangencyEnvelopeDeriv Hl Hr y₁ y₂ c
    from funext fun z ↦ deriv_doubleTangencyEnvelope hdt (hHl z) (hHr z)]
  exact continuous_doubleTangencyEnvelopeDeriv hdt hHl' hHr'

/-- Global `C^1` smooth-fit regularity of the double-tangency chord envelope. -/
theorem contDiff_one_doubleTangencyEnvelope : ContDiff ℝ 1 (doubleTangencyEnvelope Hl Hr y₁ y₂ c) :=
  contDiff_one_iff_deriv.mpr
    ⟨fun z ↦ (hasDerivAt_doubleTangencyEnvelope hdt (hHl z) (hHr z)).differentiableAt,
      continuous_deriv_doubleTangencyEnvelope hdt hHl hHr hHl' hHr'⟩
end SmoothFitC1

/-- **Convexity preservation for the chord envelope** on any convex set `s ⊆ ℝ`. -/
theorem convexOn_doubleTangencyEnvelope {s : Set ℝ} (hs : Convex ℝ s)
    (hdt : IsDoubleTangency Hl Hr c y₁ y₂)
    (hHl_conv : ConvexOn ℝ (Iic y₁ ∩ s) Hl) (hHr_conv : ConvexOn ℝ (Ici y₂ ∩ s) (Hr · c))
    (hHl_diff : ∀ z ∈ Iic y₁ ∩ s, DifferentiableAt ℝ Hl z)
    (hHr_diff : ∀ z ∈ Ici y₂ ∩ s, DifferentiableAt ℝ (Hr · c) z) :
    ConvexOn ℝ s (doubleTangencyEnvelope Hl Hr y₁ y₂ c) := by
  have hhas : ∀ z ∈ s, HasDerivAt (doubleTangencyEnvelope Hl Hr y₁ y₂ c)
      (doubleTangencyEnvelopeDeriv Hl Hr y₁ y₂ c z) z := fun z hz ↦
    hasDerivAt_doubleTangencyEnvelope hdt (fun h ↦ hHl_diff z ⟨h, hz⟩) (fun h ↦ hHr_diff z ⟨h, hz⟩)
  have hml := hHl_conv.monotoneOn_deriv hHl_diff; have hmr := hHr_conv.monotoneOn_deriv hHr_diff
  have hmono : MonotoneOn (deriv (doubleTangencyEnvelope Hl Hr y₁ y₂ c)) s := by
    intro a ha b hb hab; rw [(hhas a ha).deriv, (hhas b hb).deriv]
    have hright : ∀ (h1 : a ≤ y₂) (h2 : y₂ ≤ b),
        deriv Hl y₁ ≤ doubleTangencyEnvelopeDeriv Hl Hr y₁ y₂ c b := fun h1 h2 ↦ by
      rw [doubleTangencyEnvelopeDeriv_eq_right hdt.lt h2, hdt.deriv_eq]
      exact hmr ⟨le_rfl, hs.ordConnected.out ha hb ⟨h1, h2⟩⟩ ⟨h2, hb⟩ h2
    by_cases ha1 : a ≤ y₁
    · rw [doubleTangencyEnvelopeDeriv_eq_left ha1]
      by_cases hb1 : b ≤ y₁
      · rw [doubleTangencyEnvelopeDeriv_eq_left hb1]; exact hml ⟨ha1, ha⟩ ⟨hb1, hb⟩ hab
      · have hle := hml ⟨ha1, ha⟩ ⟨le_rfl, hs.ordConnected.out ha hb ⟨ha1, (not_le.mp hb1).le⟩⟩ ha1
        by_cases hb2 : b < y₂
        · rwa [doubleTangencyEnvelopeDeriv_eq_chord (not_le.mp hb1) hb2]
        · exact hle.trans (hright (ha1.trans hdt.lt.le) (not_lt.mp hb2))
    · by_cases ha2 : a < y₂
      · rw [doubleTangencyEnvelopeDeriv_eq_chord (not_le.mp ha1) ha2]
        by_cases hb2 : b < y₂
        · rw [doubleTangencyEnvelopeDeriv_eq_chord ((not_le.mp ha1).trans_le hab) hb2]
        · exact hright ha2.le (not_lt.mp hb2)
      · rw [doubleTangencyEnvelopeDeriv_eq_right hdt.lt (not_lt.mp ha2),
          doubleTangencyEnvelopeDeriv_eq_right hdt.lt ((not_lt.mp ha2).trans hab)]
        exact hmr ⟨not_lt.mp ha2, ha⟩ ⟨(not_lt.mp ha2).trans hab, hb⟩ hab
  exact (hmono.mono interior_subset).convexOn_of_deriv hs
    (fun z hz ↦ (hhas z hz).continuousAt.continuousWithinAt)
    (fun z hz ↦ (hhas z (interior_subset hz)).differentiableAt.differentiableWithinAt)
end Envelope

section EnvelopeParam
variable {Hl : ℝ → ℝ} {Hr : ℝ → ℝ → ℝ} {y₁ y₂ : ℝ → ℝ} {y₁' y₂' c y : ℝ}

/-- **Parameter derivative of the chord envelope in terms of `y₁'`.** For `y ∈ Ioo (y₁ c) (y₂ c)`,
`∂_c W(y; c) = (y - y₁ c) * Hl''(y₁ c) * y₁'`. -/
theorem hasDerivAt_doubleTangencyEnvelope_param_chord
    (hy₁ : HasDerivAt y₁ y₁' c) (hy₂_cont : ContinuousAt y₂ c)
    (hHl₁ : DifferentiableAt ℝ Hl (y₁ c)) (hHl₂ : DifferentiableAt ℝ (deriv Hl) (y₁ c))
    (hy : y ∈ Set.Ioo (y₁ c) (y₂ c)) :
    HasDerivAt (fun u ↦ doubleTangencyEnvelope Hl Hr (y₁ u) (y₂ u) u y)
      ((y - y₁ c) * deriv (deriv Hl) (y₁ c) * y₁') c := by
  have heq : (fun u ↦ doubleTangencyEnvelope Hl Hr (y₁ u) (y₂ u) u y) =ᶠ[𝓝 c]
      fun u ↦ Hl (y₁ u) + (y - y₁ u) * deriv Hl (y₁ u) := by
    filter_upwards [hy₁.continuousAt.preimage_mem_nhds (isOpen_Iio.mem_nhds hy.1),
      hy₂_cont.preimage_mem_nhds (isOpen_Ioi.mem_nhds hy.2)] with u h1 h2
    exact doubleTangencyEnvelope_eq_chord h1 h2
  have hsum := (hHl₁.hasDerivAt.comp c hy₁).add ((hy₁.const_sub y).mul (hHl₂.hasDerivAt.comp c hy₁))
  dsimp only [Function.comp_apply] at hsum
  rw [show deriv Hl (y₁ c) * y₁' +
      ((-y₁') * deriv Hl (y₁ c) + (y - y₁ c) * (deriv (deriv Hl) (y₁ c) * y₁')) =
      (y - y₁ c) * deriv (deriv Hl) (y₁ c) * y₁' by ring] at hsum
  exact hsum.congr_of_eventuallyEq heq

section Ratio
variable (hy₁ : HasDerivAt y₁ y₁' c) (hy₂ : HasDerivAt y₂ y₂' c)
  (hdt_near : ∀ᶠ u in 𝓝 c, IsDoubleTangency Hl Hr u (y₁ u) (y₂ u))
  (hHl₁ : DifferentiableAt ℝ Hl (y₁ c)) (hHl₂ : DifferentiableAt ℝ (deriv Hl) (y₁ c))
  (hHr : DifferentiableAt ℝ (Function.uncurry Hr) (y₂ c, c)) (hy : y ∈ Set.Ioo (y₁ c) (y₂ c))
include hy₁ hy₂ hdt_near hHl₁ hHl₂ hHr hy

/-- **Parameter derivative of the chord envelope in ratio form** (without needing `Hl'' ≠ 0`). -/
theorem hasDerivAt_doubleTangencyEnvelope_param_chord_eq_ratio :
    HasDerivAt (fun u ↦ doubleTangencyEnvelope Hl Hr (y₁ u) (y₂ u) u y)
      (((y - y₁ c) / (y₂ c - y₁ c)) * deriv (Hr (y₂ c)) c) c := by
  have hbase := hasDerivAt_doubleTangencyEnvelope_param_chord (Hr := Hr)
    hy₁ hy₂.continuousAt hHl₁ hHl₂ hy
  rwa [show (y - y₁ c) * deriv (deriv Hl) (y₁ c) * y₁' =
      ((y - y₁ c) / (y₂ c - y₁ c)) * deriv (Hr (y₂ c)) c by
    rw [mul_assoc, deriv_second_left_mul_eq_deriv_param_div hy₁ hy₂ hdt_near hHl₁ hHl₂ hHr]
    ring] at hbase

/-- For `y ∈ Ioo (y₁ c) (y₂ c)`, `∂_c W(y; c) < 0` iff `∂_c Hr(y₂ c, c) < 0`. -/
theorem deriv_doubleTangencyEnvelope_param_chord_neg_iff :
    deriv (fun u ↦ doubleTangencyEnvelope Hl Hr (y₁ u) (y₂ u) u y) c < 0 ↔
      deriv (Hr (y₂ c)) c < 0 := by
  have hd := (hasDerivAt_doubleTangencyEnvelope_param_chord_eq_ratio
    hy₁ hy₂ hdt_near hHl₁ hHl₂ hHr hy).deriv
  have hw := div_pos (sub_pos.mpr hy.1) (sub_pos.mpr (hy.1.trans hy.2))
  rw [hd]; exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_neg_of_pos_of_neg hw h⟩

/-- Sign corollary: if `∂_c Hr(y₂ c, c) < 0` and `y ∈ Ioo (y₁ c) (y₂ c)`, then `∂_c W(y; c) < 0`. -/
theorem deriv_doubleTangencyEnvelope_param_chord_neg (hneg : deriv (Hr (y₂ c)) c < 0) :
    deriv (fun u ↦ doubleTangencyEnvelope Hl Hr (y₁ u) (y₂ u) u y) c < 0 :=
  (deriv_doubleTangencyEnvelope_param_chord_neg_iff hy₁ hy₂ hdt_near hHl₁ hHl₂ hHr hy).mpr hneg
end Ratio
end EnvelopeParam

/-! ### Non-vacuity and negative witnesses -/

section Witnesses

private theorem hasDerivAt_quad_shift (a x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (y - a) ^ 2) (2 * (x - a)) x := by
  have h := ((hasDerivAt_id' x).sub_const a).pow 2
  rwa [show (2 : ℕ) * (x - a) ^ (2 - 1) * 1 = 2 * (x - a) by ring] at h

/-- Explicit nontrivial witness: `Hl y = (y - 1)^2` and `Hr y c = (y - 3)^2 - c` admit the
moving double-tangency pair `y₁(c) = 1 - c / 4`, `y₂(c) = 3 - c / 4` for every `c : ℝ`. -/
theorem isDoubleTangency_quadratic_witness (c : ℝ) :
    IsDoubleTangency (fun y ↦ (y - 1) ^ 2) (fun y u ↦ (y - 3) ^ 2 - u)
      c (1 - c / 4) (3 - c / 4) := by
  have h1 : deriv (fun y : ℝ ↦ (y - 1) ^ 2) (1 - c / 4) = -c / 2 := by
    rw [(hasDerivAt_quad_shift 1 _).deriv]; ring
  have h2 : deriv (fun y : ℝ ↦ (y - 3) ^ 2 - c) (3 - c / 4) = -c / 2 := by
    rw [((hasDerivAt_quad_shift 3 _).sub_const c).deriv]; ring
  exact ⟨by linarith, by rw [h1, h2], by rw [h1]; ring⟩

/-- Positive non-vacuity witness for `IsDoubleTangency`. -/
theorem exists_isDoubleTangency :
    ∃ (Hl : ℝ → ℝ) (Hr : ℝ → ℝ → ℝ) (c y₁ y₂ : ℝ), IsDoubleTangency Hl Hr c y₁ y₂ :=
  ⟨_, _, 0, _, _, isDoubleTangency_quadratic_witness 0⟩

/-- Explicit negative witness: at `c = 0`, `(1, 2)` fails slope matching for the quadratic pair. -/
theorem not_isDoubleTangency_quadratic_witness :
    ¬ IsDoubleTangency (fun y ↦ (y - 1) ^ 2) (fun y u ↦ (y - 3) ^ 2 - u) 0 1 2 := fun h ↦ by
  have hs := h.deriv_eq
  rw [(hasDerivAt_quad_shift 1 1).deriv, ((hasDerivAt_quad_shift 3 2).sub_const 0).deriv] at hs
  norm_num at hs

/-- Negative non-vacuity witness for `IsDoubleTangency`. -/
theorem exists_not_isDoubleTangency :
    ∃ (Hl : ℝ → ℝ) (Hr : ℝ → ℝ → ℝ) (c y₁ y₂ : ℝ), ¬ IsDoubleTangency Hl Hr c y₁ y₂ :=
  ⟨_, _, 0, 1, 2, not_isDoubleTangency_quadratic_witness⟩

/-- Active witness exercising the chord parameter-derivative formula on the quadratic family,
where `y₁'(c) = -1/4`, `∂_c Hr = -1 < 0`, and `∂_c W(y; c) = -(y - (1 - c/4)) / 2 < 0`. -/
theorem hasDerivAt_doubleTangencyEnvelope_quadratic_param (c y : ℝ)
    (hy : y ∈ Set.Ioo (1 - c / 4) (3 - c / 4)) :
    HasDerivAt (fun u ↦ doubleTangencyEnvelope (fun z ↦ (z - 1) ^ 2)
      (fun z v ↦ (z - 3) ^ 2 - v) (1 - u / 4) (3 - u / 4) u y) (-((y - (1 - c / 4)) / 2)) c := by
  have hHl₂ : DifferentiableAt ℝ (deriv fun z : ℝ ↦ (z - 1) ^ 2) (1 - c / 4) := by
    rw [show (deriv fun z : ℝ ↦ (z - 1) ^ 2) = fun z ↦ 2 * (z - 1) from
      funext fun z ↦ (hasDerivAt_quad_shift 1 z).deriv]
    exact (((hasDerivAt_id' (1 - c / 4)).sub_const 1).const_mul 2).differentiableAt
  have hres := hasDerivAt_doubleTangencyEnvelope_param_chord_eq_ratio
    (y₁' := -(1 / 4 : ℝ)) (y₂' := -(1 / 4 : ℝ))
    (((hasDerivAt_id' c).div_const 4).const_sub 1) (((hasDerivAt_id' c).div_const 4).const_sub 3)
    (Eventually.of_forall isDoubleTangency_quadratic_witness)
    (hasDerivAt_quad_shift 1 (1 - c / 4)).differentiableAt hHl₂
    (((differentiableAt_fst.sub (differentiableAt_const 3)).pow 2).sub differentiableAt_snd) hy
  rwa [show (y - (1 - c / 4)) / (3 - c / 4 - (1 - c / 4)) *
      deriv (fun v : ℝ ↦ (3 - c / 4 - 3) ^ 2 - v) c = -((y - (1 - c / 4)) / 2) by
    rw [((hasDerivAt_id' c).const_sub ((3 - c / 4 - 3) ^ 2)).deriv]; ring] at hres
end Witnesses

end ProbabilityTheory

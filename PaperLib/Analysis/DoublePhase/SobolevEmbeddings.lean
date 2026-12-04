/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.DoublePhase.SobolevSpace
public import PaperLib.Analysis.Sobolev.SubcriticalTrace

import PaperLib.Analysis.Sobolev.RobinEigenvalue
import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-!
# Double-Phase Sobolev Modular Relations and Compact Embeddings

Modular-norm power bounds (`fullModular_le_rpow_p_of_norm_le_one`,
`fullModular_le_rpow_q_of_one_le_norm`, `two_neg_q_mul_rpow_q_le_fullModular_of_norm_le_one`,
`two_neg_q_mul_rpow_p_le_fullModular_of_one_le_norm`), equivalence between norm and modular
convergence/divergence on `DoublePhase.DoublePhaseW1H Ω p q a`, normalized gradient modular
`gradPhi`, and continuous and compact Sobolev and trace embeddings (`toValLpCLM`, `toValSubLpCLM`,
`toValWeightedLpCLM`, `toGradLpCLM`, `toGradWeightedLpCLM`, `toSubW1rCLM`,
`toSubcriticalInteriorLpCLM`, `boundaryTraceCLM`, `toSubcriticalBoundaryTraceCLM`,
`isCompactOperator_valCLM`).

## Main declarations
* `DoublePhase.DoublePhaseW1H.valModular`, `DoublePhase.DoublePhaseW1H.gradModular`,
  `DoublePhase.DoublePhaseW1H.fullModular`, `DoublePhase.DoublePhaseW1H.gradPhi`,
  `DoublePhase.DoublePhaseW1H.fullModular_le_rpow_p_of_norm_le_one`,
  `DoublePhase.DoublePhaseW1H.fullModular_le_rpow_q_of_one_le_norm`,
  `DoublePhase.DoublePhaseW1H.two_neg_q_mul_rpow_q_le_fullModular_of_norm_le_one`,
  `DoublePhase.DoublePhaseW1H.two_neg_q_mul_rpow_p_le_fullModular_of_one_le_norm`,
  `DoublePhase.DoublePhaseW1H.tendsto_norm_zero_iff_tendsto_fullModular_zero`,
  `DoublePhase.DoublePhaseW1H.tendsto_norm_atTop_iff_tendsto_fullModular_atTop`,
  `DoublePhase.DoublePhaseW1H.tendsto_grad_norm_zero_iff_tendsto_gradModular_zero`,
  `DoublePhase.DoublePhaseW1H.tendsto_grad_norm_zero_iff_tendsto_gradPhi_zero`.
* `DoublePhase.DoublePhaseW1H.toValLpCLM`, `DoublePhase.DoublePhaseW1H.toValSubLpCLM`,
  `DoublePhase.DoublePhaseW1H.toValWeightedLpCLM`, `DoublePhase.DoublePhaseW1H.toGradLpCLM`,
  `DoublePhase.DoublePhaseW1H.toGradWeightedLpCLM`, `DoublePhase.DoublePhaseW1H.toSubW1rCLM`,
  `DoublePhase.DoublePhaseW1H.toSubcriticalInteriorLpCLM`,
  `DoublePhase.DoublePhaseW1H.isCompactOperator_toSubcriticalInteriorLpCLM`,
  `DoublePhase.DoublePhaseW1H.boundaryTraceCLM`,
  `DoublePhase.DoublePhaseW1H.toSubcriticalBoundaryTraceCLM`,
  `DoublePhase.DoublePhaseW1H.isCompactOperator_toSubcriticalBoundaryTraceCLM`,
  `DoublePhase.DoublePhaseW1H.isCompactOperator_valCLM`,
  `DoublePhase.DoublePhaseW1H.isCompactOperator_toValLpCLM`,
  `DoublePhase.DoublePhaseW1H.isCompactOperator_toValWeightedLpCLM`.
-/

public section
noncomputable section

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace DoublePhase
namespace DoublePhaseW1H

/-! ### 1. Modulars and sharp modular–norm power bounds -/

section ModularNorm

variable {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))} {p q : ℝ}
  {a : EuclideanSpace ℝ (Fin N) → ℝ}
  [h : IsDoublePhase (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) p q a]

/-- Function-value modular `ϱ_H(u) = ∫_Ω (|u|^p + a(x) |u|^q) dx`. -/
def valModular (u : DoublePhaseW1H Ω p q a) : ℝ := DoublePhaseLp.lpModular u.val

theorem valModular_def (u : DoublePhaseW1H Ω p q a) :
    valModular u = DoublePhaseLp.lpModular u.val := by rfl

@[grind =] theorem valModular_apply (u : DoublePhaseW1H Ω p q a) :
    valModular u = DoublePhaseLp.lpModular u.val := by rfl

theorem valModular_nonneg (u : DoublePhaseW1H Ω p q a) : 0 ≤ valModular u :=
  DoublePhaseLp.lpModular_nonneg u.val

@[simp] theorem valModular_zero : valModular (0 : DoublePhaseW1H Ω p q a) = 0 := by
  rw [valModular_apply, val_zero, DoublePhaseLp.lpModular_zero]

@[simp] theorem valModular_neg (u : DoublePhaseW1H Ω p q a) : valModular (-u) = valModular u := by
  rw [valModular_apply, valModular_apply, val_neg, DoublePhaseLp.lpModular_neg]

/-- Gradient modular `ϱ_H(∇u) = ∫_Ω (‖∇u‖^p + a(x) ‖∇u‖^q) dx`. -/
def gradModular (u : DoublePhaseW1H Ω p q a) : ℝ := DoublePhaseLp.lpModular u.grad

theorem gradModular_def (u : DoublePhaseW1H Ω p q a) :
    gradModular u = DoublePhaseLp.lpModular u.grad := by rfl

@[grind =] theorem gradModular_apply (u : DoublePhaseW1H Ω p q a) :
    gradModular u = DoublePhaseLp.lpModular u.grad := by rfl

theorem gradModular_nonneg (u : DoublePhaseW1H Ω p q a) : 0 ≤ gradModular u :=
  DoublePhaseLp.lpModular_nonneg u.grad

@[simp] theorem gradModular_zero : gradModular (0 : DoublePhaseW1H Ω p q a) = 0 := by
  rw [gradModular_apply, grad_zero, DoublePhaseLp.lpModular_zero]

@[simp] theorem gradModular_neg (u : DoublePhaseW1H Ω p q a) :
    gradModular (-u) = gradModular u := by
  rw [gradModular_apply, gradModular_apply, grad_neg, DoublePhaseLp.lpModular_neg]

/-- Complete double-phase modular `ϱ̂_H(u) = ϱ_H(∇u) + ϱ_H(u)`. -/
def fullModular (u : DoublePhaseW1H Ω p q a) : ℝ := gradModular u + valModular u

theorem fullModular_def (u : DoublePhaseW1H Ω p q a) :
    fullModular u = gradModular u + valModular u := by rfl

@[grind =] theorem fullModular_apply (u : DoublePhaseW1H Ω p q a) :
    fullModular u = gradModular u + valModular u := by rfl

theorem fullModular_nonneg (u : DoublePhaseW1H Ω p q a) : 0 ≤ fullModular u :=
  add_nonneg (gradModular_nonneg u) (valModular_nonneg u)

@[simp] theorem fullModular_zero : fullModular (0 : DoublePhaseW1H Ω p q a) = 0 := by
  simp [fullModular_apply]

@[simp] theorem fullModular_neg (u : DoublePhaseW1H Ω p q a) :
    fullModular (-u) = fullModular u := by
  simp [fullModular_apply]

@[simp] theorem fullModular_eq_zero_iff {u : DoublePhaseW1H Ω p q a} :
    fullModular u = 0 ↔ u = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hu ↦ by rw [hu, fullModular_zero]⟩
  rw [fullModular_apply] at h0
  have hg : gradModular u = 0 := by linarith [gradModular_nonneg u, valModular_nonneg u, h0]
  have hv : valModular u = 0 := by linarith [gradModular_nonneg u, valModular_nonneg u, h0]
  exact ext (DoublePhaseLp.lpModular_eq_zero_iff.mp hv)
    (DoublePhaseLp.lpModular_eq_zero_iff.mp hg)

/-- Normalized gradient double-phase functional
`φ_H(∇u) = (1 / p) ∫_Ω ‖∇u‖^p dx + (1 / q) ∫_Ω a(x) ‖∇u‖^q dx`. -/
def gradPhi (u : DoublePhaseW1H Ω p q a) : ℝ :=
  (1 / p) * ∫ x, ‖u.grad x‖ ^ p ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) +
    (1 / q) * ∫ x, a x * ‖u.grad x‖ ^ q
      ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))

theorem gradPhi_def (u : DoublePhaseW1H Ω p q a) :
    gradPhi u =
      (1 / p) * ∫ x, ‖u.grad x‖ ^ p ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) +
        (1 / q) * ∫ x, a x * ‖u.grad x‖ ^ q
          ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) := by rfl

@[grind =] theorem gradPhi_apply (u : DoublePhaseW1H Ω p q a) :
    gradPhi u =
      (1 / p) * ∫ x, ‖u.grad x‖ ^ p ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) +
        (1 / q) * ∫ x, a x * ‖u.grad x‖ ^ q
          ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) := by rfl

theorem gradPhi_eq_integral (u : DoublePhaseW1H Ω p q a) :
    gradPhi u = ∫ x, (‖u.grad x‖ ^ p / p + a x * ‖u.grad x‖ ^ q / q)
      ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) := by
  have hint := integrable_parts_of_mem (DoublePhaseLp.memDoublePhaseLp u.grad)
  rw [gradPhi_apply, integral_add (hint.1.div_const p) (hint.2.div_const q),
    integral_div, integral_div]
  ring

theorem gradPhi_nonneg (u : DoublePhaseW1H Ω p q a) : 0 ≤ gradPhi u := by
  have hp0 : 0 ≤ 1 / p := div_nonneg zero_le_one h.p_pos.le
  have hq0 : 0 ≤ 1 / q := div_nonneg zero_le_one h.q_pos.le
  have h1 : 0 ≤ ∫ x, ‖u.grad x‖ ^ p ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
    integral_nonneg fun _ ↦ by positivity
  have h2 : 0 ≤ ∫ x, a x * ‖u.grad x‖ ^ q
      ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
    integral_nonneg_of_ae (h.weight_nonneg_ae.mono fun _ hx ↦ mul_nonneg hx (by positivity))
  exact add_nonneg (mul_nonneg hp0 h1) (mul_nonneg hq0 h2)

@[simp] theorem gradPhi_zero : gradPhi (0 : DoublePhaseW1H Ω p q a) = 0 := by
  have hae1 : (fun x ↦ ‖((0 : DoublePhaseW1H Ω p q a).grad :
      EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) x‖ ^ p)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))] fun _ ↦ 0 :=
    DoublePhaseLp.coeFn_zero.mono fun _ hx ↦ by
      dsimp only [Pi.zero_apply] at hx ⊢
      rw [grad_zero, hx, norm_zero, Real.zero_rpow h.p_pos.ne']
  have hae2 : (fun x ↦ a x * ‖((0 : DoublePhaseW1H Ω p q a).grad :
      EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) x‖ ^ q)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))] fun _ ↦ 0 :=
    DoublePhaseLp.coeFn_zero.mono fun _ hx ↦ by
      dsimp only [Pi.zero_apply] at hx ⊢
      rw [grad_zero, hx, norm_zero, Real.zero_rpow h.q_pos.ne', mul_zero]
  rw [gradPhi_apply, integral_congr_ae hae1, integral_congr_ae hae2, integral_zero,
    mul_zero, mul_zero, add_zero]

@[simp] theorem gradPhi_neg (u : DoublePhaseW1H Ω p q a) : gradPhi (-u) = gradPhi u := by
  have hae1 : (fun x ↦ ‖((-u).grad :
      EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) x‖ ^ p)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))] fun x ↦ ‖u.grad x‖ ^ p :=
    (grad_neg u ▸ DoublePhaseLp.coeFn_neg u.grad).mono fun _ hx ↦ by
      dsimp only [Pi.neg_apply] at hx ⊢; rw [hx, norm_neg]
  have hae2 : (fun x ↦ a x * ‖((-u).grad :
      EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) x‖ ^ q)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))] fun x ↦ a x * ‖u.grad x‖ ^ q :=
    (grad_neg u ▸ DoublePhaseLp.coeFn_neg u.grad).mono fun _ hx ↦ by
      dsimp only [Pi.neg_apply] at hx ⊢; rw [hx, norm_neg]
  rw [gradPhi_apply, gradPhi_apply, integral_congr_ae hae1, integral_congr_ae hae2]

theorem gradModular_div_q_le_gradPhi (u : DoublePhaseW1H Ω p q a) :
    gradModular u / q ≤ gradPhi u := by
  set ν := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))
  set I₁ := ∫ x, ‖u.grad x‖ ^ p ∂ν
  set I₂ := ∫ x, a x * ‖u.grad x‖ ^ q ∂ν
  have h1 : 0 ≤ I₁ := integral_nonneg fun _ ↦ by positivity
  have hdiv : 1 / q ≤ 1 / p := one_div_le_one_div_of_le h.p_pos h.p_le_q
  rw [gradModular_apply, DoublePhaseLp.lpModular_eq_add_parts, gradPhi_apply]
  calc (I₁ + I₂) / q = (1 / q) * I₁ + (1 / q) * I₂ := by ring
    _ ≤ (1 / p) * I₁ + (1 / q) * I₂ :=
        add_le_add (mul_le_mul_of_nonneg_right hdiv h1) le_rfl

theorem gradPhi_le_gradModular_div_p (u : DoublePhaseW1H Ω p q a) :
    gradPhi u ≤ gradModular u / p := by
  set ν := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))
  set I₁ := ∫ x, ‖u.grad x‖ ^ p ∂ν
  set I₂ := ∫ x, a x * ‖u.grad x‖ ^ q ∂ν
  have h2 : 0 ≤ I₂ :=
    integral_nonneg_of_ae (h.weight_nonneg_ae.mono fun _ hx ↦ mul_nonneg hx (by positivity))
  have hdiv : 1 / q ≤ 1 / p := one_div_le_one_div_of_le h.p_pos h.p_le_q
  rw [gradModular_apply, DoublePhaseLp.lpModular_eq_add_parts, gradPhi_apply]
  calc (1 / p) * I₁ + (1 / q) * I₂ ≤ (1 / p) * I₁ + (1 / p) * I₂ :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right hdiv h2)
    _ = (I₁ + I₂) / p := by ring

theorem gradPhi_le_gradModular (u : DoublePhaseW1H Ω p q a) : gradPhi u ≤ gradModular u :=
  (gradPhi_le_gradModular_div_p u).trans
    (div_le_self (gradModular_nonneg u) h.one_lt_p.le)

@[simp] theorem gradPhi_eq_zero_iff {u : DoublePhaseW1H Ω p q a} :
    gradPhi u = 0 ↔ u.grad = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hg ↦ by
    have h0 : gradModular u = 0 := by rw [gradModular_apply, hg, DoublePhaseLp.lpModular_zero]
    linarith [gradPhi_nonneg u, gradPhi_le_gradModular u]⟩
  have hm0 : gradModular u = 0 := by
    have h1 := gradModular_div_q_le_gradPhi u
    have h2 : gradModular u / q ≤ 0 := h1.trans h0.le
    have h3 : 0 ≤ gradModular u := gradModular_nonneg u
    have hq : 0 < q := h.q_pos
    nlinarith [(div_le_iff₀ hq).mp h2]
  rwa [gradModular_apply, DoublePhaseLp.lpModular_eq_zero_iff] at hm0

private lemma rpow_add_rpow_le_add_rpow {x y r : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hr : 1 ≤ r) :
    x ^ r + y ^ r ≤ (x + y) ^ r := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  rcases eq_or_lt_of_le (add_nonneg hx hy) with h0 | hpos
  · have hx0 : x = 0 := by linarith
    have hy0 : y = 0 := by linarith
    simp [hx0, hy0, Real.zero_rpow hr0.ne']
  · have hle : (x / (x + y)) ^ r + (y / (x + y)) ^ r ≤ 1 := by
      calc (x / (x + y)) ^ r + (y / (x + y)) ^ r
          ≤ x / (x + y) + y / (x + y) := add_le_add
            (Real.rpow_le_self_of_le_one (by positivity)
              (div_le_one_of_le₀ (by linarith) hpos.le) hr)
            (Real.rpow_le_self_of_le_one (by positivity)
              (div_le_one_of_le₀ (by linarith) hpos.le) hr)
        _ = 1 := by rw [← add_div, div_self hpos.ne']
    rw [Real.div_rpow hx hpos.le, Real.div_rpow hy hpos.le, ← add_div,
      div_le_one (Real.rpow_pos_of_pos hpos r)] at hle
    exact hle

private lemma rpow_q_add_le_add_rpow_q {x y q : ℝ} (hx1 : 1 ≤ x) (hy : 0 ≤ y) (hq : 1 ≤ q) :
    x ^ q + y ≤ (x + y) ^ q := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  have hxy0 : 0 < x + y := by linarith
  have hxy1 : 1 ≤ x + y := by linarith
  have hq1 : 0 ≤ q - 1 := sub_nonneg.mpr hq
  have hx_eq : x ^ q = x * x ^ (q - 1) := by
    calc x ^ q = x ^ (1 + (q - 1)) := by ring_nf
      _ = x ^ (1 : ℝ) * x ^ (q - 1) := Real.rpow_add hx0 1 (q - 1)
      _ = x * x ^ (q - 1) := by rw [Real.rpow_one]
  have hxy_eq : (x + y) ^ q = (x + y) * (x + y) ^ (q - 1) := by
    calc (x + y) ^ q = (x + y) ^ (1 + (q - 1)) := by ring_nf
      _ = (x + y) ^ (1 : ℝ) * (x + y) ^ (q - 1) := Real.rpow_add hxy0 1 (q - 1)
      _ = (x + y) * (x + y) ^ (q - 1) := by rw [Real.rpow_one]
  have hpow_le : x ^ (q - 1) ≤ (x + y) ^ (q - 1) :=
    Real.rpow_le_rpow hx0.le (by linarith) hq1
  have hone_le : 1 ≤ (x + y) ^ (q - 1) := by
    simpa [Real.one_rpow] using Real.rpow_le_rpow zero_le_one hxy1 hq1
  rw [hx_eq, hxy_eq]
  nlinarith [mul_le_mul_of_nonneg_left hpow_le hx0.le, mul_le_mul_of_nonneg_left hone_le hy]

/-- Sharp upper `p`-power modular bound on the closed unit ball `‖u‖ ≤ 1`. -/
theorem fullModular_le_rpow_p_of_norm_le_one {u : DoublePhaseW1H Ω p q a} (hu : ‖u‖ ≤ 1) :
    fullModular u ≤ ‖u‖ ^ p := by
  have hv1 : ‖u.val‖ ≤ 1 := (norm_val_le u).trans hu
  have hg1 : ‖u.grad‖ ≤ 1 := (norm_grad_le u).trans hu
  rw [fullModular_apply, valModular_apply, gradModular_apply, norm_def]
  calc DoublePhaseLp.lpModular u.grad + DoublePhaseLp.lpModular u.val
      ≤ ‖u.grad‖ ^ p + ‖u.val‖ ^ p := add_le_add
        (DoublePhaseLp.modular_le_rpow_p_of_norm_le_one hg1)
        (DoublePhaseLp.modular_le_rpow_p_of_norm_le_one hv1)
    _ ≤ (‖u.grad‖ + ‖u.val‖) ^ p :=
        rpow_add_rpow_le_add_rpow (norm_nonneg _) (norm_nonneg _) h.one_lt_p.le
    _ = (‖u.val‖ + ‖u.grad‖) ^ p := by rw [add_comm]

/-- Sharp upper `q`-power modular bound outside the open unit ball `1 ≤ ‖u‖`. -/
theorem fullModular_le_rpow_q_of_one_le_norm {u : DoublePhaseW1H Ω p q a} (hu : 1 ≤ ‖u‖) :
    fullModular u ≤ ‖u‖ ^ q := by
  rw [fullModular_apply, valModular_apply, gradModular_apply]
  rcases le_or_gt ‖u.val‖ 1 with hv | hv <;> rcases le_or_gt ‖u.grad‖ 1 with hg | hg
  · have hv_le : DoublePhaseLp.lpModular u.val ≤ ‖u.val‖ :=
      (DoublePhaseLp.modular_le_rpow_p_of_norm_le_one hv).trans
        (Real.rpow_le_self_of_le_one (norm_nonneg _) hv h.one_lt_p.le)
    have hg_le : DoublePhaseLp.lpModular u.grad ≤ ‖u.grad‖ :=
      (DoublePhaseLp.modular_le_rpow_p_of_norm_le_one hg).trans
        (Real.rpow_le_self_of_le_one (norm_nonneg _) hg h.one_lt_p.le)
    calc DoublePhaseLp.lpModular u.grad + DoublePhaseLp.lpModular u.val
        ≤ ‖u.grad‖ + ‖u.val‖ := add_le_add hg_le hv_le
      _ = ‖u‖ ^ (1 : ℝ) := by rw [Real.rpow_one, norm_def, add_comm]
      _ ≤ ‖u‖ ^ q := Real.rpow_le_rpow_of_exponent_le hu h.one_lt_q.le
  · have hv_le : DoublePhaseLp.lpModular u.val ≤ ‖u.val‖ :=
      (DoublePhaseLp.modular_le_rpow_p_of_norm_le_one hv).trans
        (Real.rpow_le_self_of_le_one (norm_nonneg _) hv h.one_lt_p.le)
    have hg_le : DoublePhaseLp.lpModular u.grad ≤ ‖u.grad‖ ^ q :=
      DoublePhaseLp.modular_le_rpow_q_of_one_le_norm hg.le
    calc DoublePhaseLp.lpModular u.grad + DoublePhaseLp.lpModular u.val
        ≤ ‖u.grad‖ ^ q + ‖u.val‖ := add_le_add hg_le hv_le
      _ ≤ (‖u.grad‖ + ‖u.val‖) ^ q :=
          rpow_q_add_le_add_rpow_q hg.le (norm_nonneg _) h.one_lt_q.le
      _ = ‖u‖ ^ q := by rw [norm_def, add_comm]
  · have hg_le : DoublePhaseLp.lpModular u.grad ≤ ‖u.grad‖ :=
      (DoublePhaseLp.modular_le_rpow_p_of_norm_le_one hg).trans
        (Real.rpow_le_self_of_le_one (norm_nonneg _) hg h.one_lt_p.le)
    have hv_le : DoublePhaseLp.lpModular u.val ≤ ‖u.val‖ ^ q :=
      DoublePhaseLp.modular_le_rpow_q_of_one_le_norm hv.le
    calc DoublePhaseLp.lpModular u.grad + DoublePhaseLp.lpModular u.val
        ≤ ‖u.val‖ ^ q + ‖u.grad‖ := by linarith
      _ ≤ (‖u.val‖ + ‖u.grad‖) ^ q :=
          rpow_q_add_le_add_rpow_q hv.le (norm_nonneg _) h.one_lt_q.le
      _ = ‖u‖ ^ q := by rw [norm_def]
  · calc DoublePhaseLp.lpModular u.grad + DoublePhaseLp.lpModular u.val
        ≤ ‖u.grad‖ ^ q + ‖u.val‖ ^ q := add_le_add
          (DoublePhaseLp.modular_le_rpow_q_of_one_le_norm hg.le)
          (DoublePhaseLp.modular_le_rpow_q_of_one_le_norm hv.le)
      _ ≤ (‖u.grad‖ + ‖u.val‖) ^ q :=
          rpow_add_rpow_le_add_rpow (norm_nonneg _) (norm_nonneg _) h.one_lt_q.le
      _ = ‖u‖ ^ q := by rw [norm_def, add_comm]

/-- Sharp lower `q`-power modular bound on the closed unit ball `‖u‖ ≤ 1`. -/
theorem two_neg_q_mul_rpow_q_le_fullModular_of_norm_le_one {u : DoublePhaseW1H Ω p q a}
    (hu : ‖u‖ ≤ 1) : (2 : ℝ) ^ (-q) * ‖u‖ ^ q ≤ fullModular u := by
  have hv1 : ‖u.val‖ ≤ 1 := (norm_val_le u).trans hu
  have hg1 : ‖u.grad‖ ≤ 1 := (norm_grad_le u).trans hu
  set m : ℝ := max ‖u.val‖ ‖u.grad‖
  have hm_ge : ‖u‖ / 2 ≤ m := by
    rw [norm_def]; linarith [le_max_left ‖u.val‖ ‖u.grad‖, le_max_right ‖u.val‖ ‖u.grad‖]
  have hmul : (2 : ℝ) ^ (-q) * ‖u‖ ^ q = (‖u‖ / 2) ^ q := by
    rw [Real.rpow_neg zero_le_two, Real.div_rpow (norm_nonneg u) zero_le_two, inv_mul_eq_div]
  have hm_pow : m ^ q ≤ fullModular u := by
    rw [fullModular_apply, valModular_apply, gradModular_apply]
    rcases le_total ‖u.val‖ ‖u.grad‖ with hle | hle
    · have hmq : m ^ q = ‖u.grad‖ ^ q := by dsimp [m]; rw [max_eq_right hle]
      rw [hmq]
      linarith [DoublePhaseLp.rpow_q_le_modular_of_norm_le_one hg1,
        DoublePhaseLp.lpModular_nonneg u.val]
    · have hmq : m ^ q = ‖u.val‖ ^ q := by dsimp [m]; rw [max_eq_left hle]
      rw [hmq]
      linarith [DoublePhaseLp.rpow_q_le_modular_of_norm_le_one hv1,
        DoublePhaseLp.lpModular_nonneg u.grad]
  exact hmul ▸ (Real.rpow_le_rpow (by positivity) hm_ge h.q_pos.le).trans hm_pow

/-- Sharp lower `p`-power modular bound outside the open unit ball `1 ≤ ‖u‖`. -/
theorem two_neg_q_mul_rpow_p_le_fullModular_of_one_le_norm {u : DoublePhaseW1H Ω p q a}
    (hu : 1 ≤ ‖u‖) : (2 : ℝ) ^ (-q) * ‖u‖ ^ p ≤ fullModular u := by
  set m : ℝ := max ‖u.val‖ ‖u.grad‖
  have hm_ge : ‖u‖ / 2 ≤ m := by
    rw [norm_def]; linarith [le_max_left ‖u.val‖ ‖u.grad‖, le_max_right ‖u.val‖ ‖u.grad‖]
  rcases le_or_gt 1 m with hm1 | hm1
  · have h2 : (2 : ℝ) ^ (-q) ≤ (2 : ℝ) ^ (-p) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg h.p_le_q)
    have hmul : (2 : ℝ) ^ (-p) * ‖u‖ ^ p = (‖u‖ / 2) ^ p := by
      rw [Real.rpow_neg zero_le_two, Real.div_rpow (norm_nonneg u) zero_le_two, inv_mul_eq_div]
    have hm_pow : m ^ p ≤ fullModular u := by
      rw [fullModular_apply, valModular_apply, gradModular_apply]
      rcases le_total ‖u.val‖ ‖u.grad‖ with hle | hle
      · have hmp : m ^ p = ‖u.grad‖ ^ p := by dsimp [m]; rw [max_eq_right hle]
        have hg1 : 1 ≤ ‖u.grad‖ := by dsimp only [m] at hm1; rwa [max_eq_right hle] at hm1
        rw [hmp]
        linarith [DoublePhaseLp.rpow_p_le_modular_of_one_le_norm hg1,
          DoublePhaseLp.lpModular_nonneg u.val]
      · have hmp : m ^ p = ‖u.val‖ ^ p := by dsimp [m]; rw [max_eq_left hle]
        have hv1 : 1 ≤ ‖u.val‖ := by dsimp only [m] at hm1; rwa [max_eq_left hle] at hm1
        rw [hmp]
        linarith [DoublePhaseLp.rpow_p_le_modular_of_one_le_norm hv1,
          DoublePhaseLp.lpModular_nonneg u.grad]
    calc (2 : ℝ) ^ (-q) * ‖u‖ ^ p ≤ (2 : ℝ) ^ (-p) * ‖u‖ ^ p :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (‖u‖ / 2) ^ p := hmul
      _ ≤ m ^ p := Real.rpow_le_rpow (by positivity) hm_ge h.p_pos.le
      _ ≤ fullModular u := hm_pow
  · have hupq : ‖u‖ ^ p ≤ ‖u‖ ^ q := Real.rpow_le_rpow_of_exponent_le hu h.p_le_q
    have hmul : (2 : ℝ) ^ (-q) * ‖u‖ ^ q = (‖u‖ / 2) ^ q := by
      rw [Real.rpow_neg zero_le_two, Real.div_rpow (norm_nonneg u) zero_le_two, inv_mul_eq_div]
    have hm_pow : m ^ q ≤ fullModular u := by
      rw [fullModular_apply, valModular_apply, gradModular_apply]
      rcases le_total ‖u.val‖ ‖u.grad‖ with hle | hle
      · have hmq : m ^ q = ‖u.grad‖ ^ q := by dsimp [m]; rw [max_eq_right hle]
        rw [hmq]
        linarith [DoublePhaseLp.rpow_q_le_modular_of_norm_le_one (by
            simpa only [m, max_eq_right hle] using hm1.le),
          DoublePhaseLp.lpModular_nonneg u.val]
      · have hmq : m ^ q = ‖u.val‖ ^ q := by dsimp [m]; rw [max_eq_left hle]
        rw [hmq]
        linarith [DoublePhaseLp.rpow_q_le_modular_of_norm_le_one (by
            simpa only [m, max_eq_left hle] using hm1.le),
          DoublePhaseLp.lpModular_nonneg u.grad]
    calc (2 : ℝ) ^ (-q) * ‖u‖ ^ p ≤ (2 : ℝ) ^ (-q) * ‖u‖ ^ q :=
          mul_le_mul_of_nonneg_left hupq (by positivity)
      _ = (‖u‖ / 2) ^ q := hmul
      _ ≤ m ^ q := Real.rpow_le_rpow (by positivity) hm_ge h.q_pos.le
      _ ≤ fullModular u := hm_pow

/-- Norm convergence to `0` in `DoublePhaseW1H` is equivalent to `fullModular` convergence
to `0`. -/
theorem tendsto_norm_zero_iff_tendsto_fullModular_zero (uSeq : ℕ → DoublePhaseW1H Ω p q a) :
    Tendsto (fun j ↦ ‖uSeq j‖) atTop (𝓝 0) ↔
      Tendsto (fun j ↦ fullModular (uSeq j)) atTop (𝓝 0) := by
  constructor <;> intro hlim
  · have hv0 : Tendsto (fun j ↦ ‖(uSeq j).val‖) atTop (𝓝 0) :=
      squeeze_zero (fun j ↦ norm_nonneg _) (fun j ↦ norm_val_le (uSeq j)) hlim
    have hg0 : Tendsto (fun j ↦ ‖(uSeq j).grad‖) atTop (𝓝 0) :=
      squeeze_zero (fun j ↦ norm_nonneg _) (fun j ↦ norm_grad_le (uSeq j)) hlim
    have hmv := (DoublePhaseLp.tendsto_norm_zero_iff_tendsto_modular_zero
      (fun j ↦ (uSeq j).val)).mp hv0
    have hmg := (DoublePhaseLp.tendsto_norm_zero_iff_tendsto_modular_zero
      (fun j ↦ (uSeq j).grad)).mp hg0
    simpa only [add_zero, fullModular_apply, valModular_apply, gradModular_apply] using hmg.add hmv
  · have hmg : Tendsto (fun j ↦ DoublePhaseLp.lpModular (uSeq j).grad) atTop (𝓝 0) :=
      squeeze_zero (fun j ↦ DoublePhaseLp.lpModular_nonneg _) (fun j ↦ by
        rw [← gradModular_apply, fullModular_apply]; linarith [valModular_nonneg (uSeq j)]) hlim
    have hmv : Tendsto (fun j ↦ DoublePhaseLp.lpModular (uSeq j).val) atTop (𝓝 0) :=
      squeeze_zero (fun j ↦ DoublePhaseLp.lpModular_nonneg _) (fun j ↦ by
        rw [← valModular_apply, fullModular_apply]; linarith [gradModular_nonneg (uSeq j)]) hlim
    have hg0 := (DoublePhaseLp.tendsto_norm_zero_iff_tendsto_modular_zero
      (fun j ↦ (uSeq j).grad)).mpr hmg
    have hv0 := (DoublePhaseLp.tendsto_norm_zero_iff_tendsto_modular_zero
      (fun j ↦ (uSeq j).val)).mpr hmv
    simpa only [add_zero, norm_def] using hv0.add hg0

/-- Norm divergence to `+∞` in `DoublePhaseW1H` is equivalent to `fullModular` divergence
to `+∞`. -/
theorem tendsto_norm_atTop_iff_tendsto_fullModular_atTop (uSeq : ℕ → DoublePhaseW1H Ω p q a) :
    Tendsto (fun j ↦ ‖uSeq j‖) atTop atTop ↔
      Tendsto (fun j ↦ fullModular (uSeq j)) atTop atTop := by
  constructor <;> intro hlim
  · refine tendsto_atTop_mono' atTop
      ((hlim.eventually_ge_atTop 1).mono fun _ hj ↦
        two_neg_q_mul_rpow_p_le_fullModular_of_one_le_norm hj)
      (((tendsto_rpow_atTop h.p_pos).comp hlim).const_mul_atTop (by positivity))
  · refine tendsto_atTop_mono' atTop ((hlim.eventually_ge_atTop 1).mono fun j hj ↦ ?_)
      ((tendsto_rpow_atTop (one_div_pos.mpr h.q_pos)).comp hlim)
    have hge1 : 1 ≤ ‖uSeq j‖ := by
      by_contra hlt
      have hu1 := fullModular_le_rpow_p_of_norm_le_one (not_le.mp hlt).le
      have hrp : ‖uSeq j‖ ^ p < 1 :=
        Real.rpow_lt_one (norm_nonneg _) (not_le.mp hlt) h.p_pos
      linarith
    have hr := Real.rpow_le_rpow (fullModular_nonneg _)
      (fullModular_le_rpow_q_of_one_le_norm hge1) (one_div_pos.mpr h.q_pos).le
    rwa [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel h.q_pos.ne', Real.rpow_one] at hr

/-- Convergence `‖∇u_j‖_H → 0` is equivalent to `gradModular u_j → 0`. -/
theorem tendsto_grad_norm_zero_iff_tendsto_gradModular_zero (uSeq : ℕ → DoublePhaseW1H Ω p q a) :
    Tendsto (fun j ↦ ‖(uSeq j).grad‖) atTop (𝓝 0) ↔
      Tendsto (fun j ↦ gradModular (uSeq j)) atTop (𝓝 0) :=
  DoublePhaseLp.tendsto_norm_zero_iff_tendsto_modular_zero (fun j ↦ (uSeq j).grad)

/-- Convergence `‖∇u_j‖_H → 0` is equivalent to `gradPhi u_j → 0`. -/
theorem tendsto_grad_norm_zero_iff_tendsto_gradPhi_zero (uSeq : ℕ → DoublePhaseW1H Ω p q a) :
    Tendsto (fun j ↦ ‖(uSeq j).grad‖) atTop (𝓝 0) ↔
      Tendsto (fun j ↦ gradPhi (uSeq j)) atTop (𝓝 0) := by
  rw [tendsto_grad_norm_zero_iff_tendsto_gradModular_zero]
  constructor <;> intro hlim
  · exact squeeze_zero (fun j ↦ gradPhi_nonneg (uSeq j))
      (fun j ↦ gradPhi_le_gradModular (uSeq j)) hlim
  · refine squeeze_zero (fun j ↦ gradModular_nonneg (uSeq j)) (fun j ↦ ?_)
      (by simpa only [mul_zero] using hlim.const_mul q)
    exact ((div_le_iff₀ h.q_pos).mp (gradModular_div_q_le_gradPhi (uSeq j))).trans_eq
      (mul_comm _ _)

end ModularNorm

/-! ### 2. Continuous and compact Sobolev and trace embeddings -/

section Embeddings

variable {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))} {p q : ℝ}
  {a : EuclideanSpace ℝ (Fin N) → ℝ}
  [h : IsDoublePhase (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) p q a]

/-- Continuous linear value embedding into `Lp ℝ (ofReal p) (volume.restrict Ω)`. -/
def toValLpCLM [Fact (1 ≤ ENNReal.ofReal p)] :
    DoublePhaseW1H Ω p q a →L[ℝ]
      Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
  DoublePhaseLp.toLpCLM.comp valCLM

theorem toValLpCLM_def [Fact (1 ≤ ENNReal.ofReal p)] :
    (toValLpCLM (Ω := Ω) (p := p) (q := q) (a := a)) = DoublePhaseLp.toLpCLM.comp valCLM := by
  rfl

@[simp, grind =] theorem toValLpCLM_apply [Fact (1 ≤ ENNReal.ofReal p)]
    (u : DoublePhaseW1H Ω p q a) :
    toValLpCLM u = DoublePhaseLp.toLpCLM u.val := by
  rw [toValLpCLM, ContinuousLinearMap.comp_apply, valCLM_apply]

theorem coeFn_toValLpCLM [Fact (1 ≤ ENNReal.ofReal p)] (u : DoublePhaseW1H Ω p q a) :
    (toValLpCLM u : EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))] u.val := by
  rw [toValLpCLM_apply]
  exact DoublePhaseLp.coeFn_toLpCLM u.val

theorem norm_toValLpCLM_le [Fact (1 ≤ ENNReal.ofReal p)] (u : DoublePhaseW1H Ω p q a) :
    ‖toValLpCLM u‖ ≤ ‖u‖ := by
  rw [toValLpCLM_apply]
  exact (DoublePhaseLp.norm_toLpCLM_le u.val).trans (norm_val_le u)

theorem norm_toValLpCLM_rpow [Fact (1 ≤ ENNReal.ofReal p)] (u : DoublePhaseW1H Ω p q a) :
    ‖toValLpCLM u‖ ^ p =
      ∫ x, ‖(u.val : EuclideanSpace ℝ (Fin N) → ℝ) x‖ ^ p
        ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) := by
  rw [toValLpCLM_apply]
  exact DoublePhaseLp.norm_toLpCLM_rpow u.val

/-- Continuous linear value embedding into `Lp ℝ (ofReal r) (volume.restrict Ω)` for
`1 ≤ r ≤ p` when `volume.restrict Ω` is finite. -/
def toValSubLpCLM [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))]
    (r : ℝ) [Fact (1 ≤ ENNReal.ofReal r)] (hr1 : 1 ≤ r) (hrp : r ≤ p) :
    DoublePhaseW1H Ω p q a →L[ℝ]
      Lp ℝ (ENNReal.ofReal r) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
  (DoublePhaseLp.toSubLpCLM r hr1 hrp).comp valCLM

theorem toValSubLpCLM_def [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))]
    (r : ℝ) [Fact (1 ≤ ENNReal.ofReal r)] (hr1 : 1 ≤ r) (hrp : r ≤ p) :
    (toValSubLpCLM (Ω := Ω) (p := p) (q := q) (a := a) r hr1 hrp) =
      (DoublePhaseLp.toSubLpCLM r hr1 hrp).comp valCLM := by rfl

@[simp, grind =] theorem toValSubLpCLM_apply
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))]
    (r : ℝ) [Fact (1 ≤ ENNReal.ofReal r)] (hr1 : 1 ≤ r) (hrp : r ≤ p)
    (u : DoublePhaseW1H Ω p q a) :
    toValSubLpCLM r hr1 hrp u = DoublePhaseLp.toSubLpCLM r hr1 hrp u.val := by
  rw [toValSubLpCLM, ContinuousLinearMap.comp_apply, valCLM_apply]

theorem coeFn_toValSubLpCLM
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))]
    (r : ℝ) [Fact (1 ≤ ENNReal.ofReal r)] (hr1 : 1 ≤ r) (hrp : r ≤ p)
    (u : DoublePhaseW1H Ω p q a) :
    (toValSubLpCLM r hr1 hrp u : EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))] u.val := by
  rw [toValSubLpCLM_apply]
  exact DoublePhaseLp.coeFn_toSubLpCLM r hr1 hrp u.val

/-- Continuous linear value embedding into weighted
`Lp ℝ (ofReal q) (weightedMeasure (volume.restrict Ω) a)`. -/
def toValWeightedLpCLM [Fact (1 ≤ ENNReal.ofReal q)] :
    DoublePhaseW1H Ω p q a →L[ℝ] Lp ℝ (ENNReal.ofReal q)
      (weightedMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) a) :=
  DoublePhaseLp.toWeightedLpCLM.comp valCLM

theorem toValWeightedLpCLM_def [Fact (1 ≤ ENNReal.ofReal q)] :
    (toValWeightedLpCLM (Ω := Ω) (p := p) (q := q) (a := a)) =
      DoublePhaseLp.toWeightedLpCLM.comp valCLM := by rfl

@[simp, grind =] theorem toValWeightedLpCLM_apply [Fact (1 ≤ ENNReal.ofReal q)]
    (u : DoublePhaseW1H Ω p q a) :
    toValWeightedLpCLM u = DoublePhaseLp.toWeightedLpCLM u.val := by
  rw [toValWeightedLpCLM, ContinuousLinearMap.comp_apply, valCLM_apply]

theorem coeFn_toValWeightedLpCLM [Fact (1 ≤ ENNReal.ofReal q)] (u : DoublePhaseW1H Ω p q a) :
    (toValWeightedLpCLM u : EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[weightedMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) a] u.val := by
  rw [toValWeightedLpCLM_apply]
  exact DoublePhaseLp.coeFn_toWeightedLpCLM u.val

theorem norm_toValWeightedLpCLM_le [Fact (1 ≤ ENNReal.ofReal q)] (u : DoublePhaseW1H Ω p q a) :
    ‖toValWeightedLpCLM u‖ ≤ ‖u‖ := by
  rw [toValWeightedLpCLM_apply]
  exact (DoublePhaseLp.norm_toWeightedLpCLM_le u.val).trans (norm_val_le u)

theorem norm_toValWeightedLpCLM_rpow [Fact (1 ≤ ENNReal.ofReal q)] (u : DoublePhaseW1H Ω p q a) :
    ‖toValWeightedLpCLM u‖ ^ q =
      ∫ x, a x * ‖(u.val : EuclideanSpace ℝ (Fin N) → ℝ) x‖ ^ q
        ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) := by
  rw [toValWeightedLpCLM_apply]
  exact DoublePhaseLp.norm_toWeightedLpCLM_rpow u.val

/-- Continuous linear gradient embedding into
`Lp (ℝ^N) (ofReal p) (volume.restrict Ω)`. -/
def toGradLpCLM [Fact (1 ≤ ENNReal.ofReal p)] :
    DoublePhaseW1H Ω p q a →L[ℝ] Lp (EuclideanSpace ℝ (Fin N)) (ENNReal.ofReal p)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
  DoublePhaseLp.toLpCLM.comp gradCLM

theorem toGradLpCLM_def [Fact (1 ≤ ENNReal.ofReal p)] :
    (toGradLpCLM (Ω := Ω) (p := p) (q := q) (a := a)) = DoublePhaseLp.toLpCLM.comp gradCLM := by
  rfl

@[simp, grind =] theorem toGradLpCLM_apply [Fact (1 ≤ ENNReal.ofReal p)]
    (u : DoublePhaseW1H Ω p q a) :
    toGradLpCLM u = DoublePhaseLp.toLpCLM u.grad := by
  rw [toGradLpCLM, ContinuousLinearMap.comp_apply, gradCLM_apply]

theorem coeFn_toGradLpCLM [Fact (1 ≤ ENNReal.ofReal p)] (u : DoublePhaseW1H Ω p q a) :
    (toGradLpCLM u : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))] u.grad := by
  rw [toGradLpCLM_apply]
  exact DoublePhaseLp.coeFn_toLpCLM u.grad

theorem norm_toGradLpCLM_le [Fact (1 ≤ ENNReal.ofReal p)] (u : DoublePhaseW1H Ω p q a) :
    ‖toGradLpCLM u‖ ≤ ‖u‖ := by
  rw [toGradLpCLM_apply]
  exact (DoublePhaseLp.norm_toLpCLM_le u.grad).trans (norm_grad_le u)

theorem norm_toGradLpCLM_rpow [Fact (1 ≤ ENNReal.ofReal p)] (u : DoublePhaseW1H Ω p q a) :
    ‖toGradLpCLM u‖ ^ p =
      ∫ x, ‖u.grad x‖ ^ p ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) := by
  rw [toGradLpCLM_apply]
  exact DoublePhaseLp.norm_toLpCLM_rpow u.grad

/-- Continuous linear gradient embedding into weighted
`Lp (ℝ^N) (ofReal q) (weightedMeasure (volume.restrict Ω) a)`. -/
def toGradWeightedLpCLM [Fact (1 ≤ ENNReal.ofReal q)] :
    DoublePhaseW1H Ω p q a →L[ℝ] Lp (EuclideanSpace ℝ (Fin N)) (ENNReal.ofReal q)
      (weightedMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) a) :=
  DoublePhaseLp.toWeightedLpCLM.comp gradCLM

theorem toGradWeightedLpCLM_def [Fact (1 ≤ ENNReal.ofReal q)] :
    (toGradWeightedLpCLM (Ω := Ω) (p := p) (q := q) (a := a)) =
      DoublePhaseLp.toWeightedLpCLM.comp gradCLM := by rfl

@[simp, grind =] theorem toGradWeightedLpCLM_apply [Fact (1 ≤ ENNReal.ofReal q)]
    (u : DoublePhaseW1H Ω p q a) :
    toGradWeightedLpCLM u = DoublePhaseLp.toWeightedLpCLM u.grad := by
  rw [toGradWeightedLpCLM, ContinuousLinearMap.comp_apply, gradCLM_apply]

theorem coeFn_toGradWeightedLpCLM [Fact (1 ≤ ENNReal.ofReal q)] (u : DoublePhaseW1H Ω p q a) :
    (toGradWeightedLpCLM u : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
      =ᵐ[weightedMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) a] u.grad := by
  rw [toGradWeightedLpCLM_apply]
  exact DoublePhaseLp.coeFn_toWeightedLpCLM u.grad

theorem norm_toGradWeightedLpCLM_le [Fact (1 ≤ ENNReal.ofReal q)] (u : DoublePhaseW1H Ω p q a) :
    ‖toGradWeightedLpCLM u‖ ≤ ‖u‖ := by
  rw [toGradWeightedLpCLM_apply]
  exact (DoublePhaseLp.norm_toWeightedLpCLM_le u.grad).trans (norm_grad_le u)

theorem norm_toGradWeightedLpCLM_rpow [Fact (1 ≤ ENNReal.ofReal q)] (u : DoublePhaseW1H Ω p q a) :
    ‖toGradWeightedLpCLM u‖ ^ q =
      ∫ x, a x * ‖u.grad x‖ ^ q ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) := by
  rw [toGradWeightedLpCLM_apply]
  exact DoublePhaseLp.norm_toWeightedLpCLM_rpow u.grad

private def toSubW1r_mk [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))]
    (r : ℝ) [Fact (1 ≤ ENNReal.ofReal r)] (hr1 : 1 ≤ r) (hrp : r ≤ p)
    (u : DoublePhaseW1H Ω p q a) : TauCeti.W1p volume Ω (ENNReal.ofReal r) :=
  TauCeti.W1p.mk (DoublePhaseLp.toSubLpCLM r hr1 hrp u.val)
    (DoublePhaseLp.toSubLpCLM r hr1 hrp u.grad)
    ((u.hasWeakFDeriv.congr_ae (DoublePhaseLp.coeFn_toSubLpCLM r hr1 hrp u.val).symm)
      |>.congr_ae_deriv ((DoublePhaseLp.coeFn_toSubLpCLM r hr1 hrp u.grad).mono fun _ hx ↦ by
        dsimp only at hx ⊢; rw [hx]))

private lemma value_toSubW1r_mk
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))]
    (r : ℝ) [Fact (1 ≤ ENNReal.ofReal r)] (hr1 : 1 ≤ r) (hrp : r ≤ p)
    (u : DoublePhaseW1H Ω p q a) :
    TauCeti.W1p.value (toSubW1r_mk r hr1 hrp u) = DoublePhaseLp.toSubLpCLM r hr1 hrp u.val :=
  TauCeti.W1p.value_mk _ _ _

private lemma gradient_toSubW1r_mk
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))]
    (r : ℝ) [Fact (1 ≤ ENNReal.ofReal r)] (hr1 : 1 ≤ r) (hrp : r ≤ p)
    (u : DoublePhaseW1H Ω p q a) :
    TauCeti.W1p.gradient (toSubW1r_mk r hr1 hrp u) =
      DoublePhaseLp.toSubLpCLM r hr1 hrp u.grad :=
  TauCeti.W1p.gradient_mk _ _ _

private lemma toSubW1r_mk_add
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))]
    (r : ℝ) [Fact (1 ≤ ENNReal.ofReal r)] (hr1 : 1 ≤ r) (hrp : r ≤ p)
    (u v : DoublePhaseW1H Ω p q a) :
    toSubW1r_mk r hr1 hrp (u + v) = toSubW1r_mk r hr1 hrp u + toSubW1r_mk r hr1 hrp v := by
  refine TauCeti.W1p.ext_value ?_
  have h1 : TauCeti.W1p.value (toSubW1r_mk r hr1 hrp (u + v)) =
      DoublePhaseLp.toSubLpCLM r hr1 hrp u.val + DoublePhaseLp.toSubLpCLM r hr1 hrp v.val := by
    rw [value_toSubW1r_mk, val_add, map_add]
  have h2 : TauCeti.W1p.value (toSubW1r_mk r hr1 hrp u + toSubW1r_mk r hr1 hrp v) =
      DoublePhaseLp.toSubLpCLM r hr1 hrp u.val + DoublePhaseLp.toSubLpCLM r hr1 hrp v.val := by
    rw [← TauCeti.W1p.valueL_apply, map_add, TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply,
      value_toSubW1r_mk, value_toSubW1r_mk]
  exact h1.trans h2.symm

private lemma toSubW1r_mk_smul
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))]
    (r : ℝ) [Fact (1 ≤ ENNReal.ofReal r)] (hr1 : 1 ≤ r) (hrp : r ≤ p)
    (c : ℝ) (u : DoublePhaseW1H Ω p q a) :
    toSubW1r_mk r hr1 hrp (c • u) = c • toSubW1r_mk r hr1 hrp u := by
  refine TauCeti.W1p.ext_value ?_
  have h1 : TauCeti.W1p.value (toSubW1r_mk r hr1 hrp (c • u)) =
      c • DoublePhaseLp.toSubLpCLM r hr1 hrp u.val := by
    rw [value_toSubW1r_mk, val_smul, map_smul]
  have h2 : TauCeti.W1p.value (c • toSubW1r_mk r hr1 hrp u) =
      c • DoublePhaseLp.toSubLpCLM r hr1 hrp u.val := by
    rw [← TauCeti.W1p.valueL_apply, map_smul, TauCeti.W1p.valueL_apply, value_toSubW1r_mk]
  exact h1.trans h2.symm

/-- Continuous linear Sobolev embedding into `TauCeti.W1p volume Ω (ofReal r)`
for `1 ≤ r ≤ p` when `volume.restrict Ω` is finite. -/
def toSubW1rCLM [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))]
    (r : ℝ) [Fact (1 ≤ ENNReal.ofReal r)] (hr1 : 1 ≤ r) (hrp : r ≤ p) :
    DoublePhaseW1H Ω p q a →L[ℝ] TauCeti.W1p volume Ω (ENNReal.ofReal r) :=
  let ν := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))
  let Tv := DoublePhaseLp.toSubLpCLM (E := ℝ) (μ := ν) r hr1 hrp
  let Tg := DoublePhaseLp.toSubLpCLM (E := EuclideanSpace ℝ (Fin N)) (μ := ν) r hr1 hrp
  LinearMap.mkContinuous
    { toFun := toSubW1r_mk r hr1 hrp
      map_add' := toSubW1r_mk_add r hr1 hrp
      map_smul' := fun c u ↦ toSubW1r_mk_smul r hr1 hrp c u }
    (max ‖Tv‖ ‖Tg‖) fun u ↦ by
      refine (TauCeti.W1p.norm_le_norm_value_add_norm_gradient _).trans ?_
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [value_toSubW1r_mk, gradient_toSubW1r_mk, norm_def]
      have h1 : ‖Tv u.val‖ ≤ max ‖Tv‖ ‖Tg‖ * ‖u.val‖ :=
        (Tv.le_opNorm _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
      have h2 : ‖Tg u.grad‖ ≤ max ‖Tv‖ ‖Tg‖ * ‖u.grad‖ :=
        (Tg.le_opNorm _).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
      linarith

theorem value_toSubW1rCLM_ae
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))]
    (r : ℝ) [Fact (1 ≤ ENNReal.ofReal r)] (hr1 : 1 ≤ r) (hrp : r ≤ p)
    (u : DoublePhaseW1H Ω p q a) :
    TauCeti.W1p.value (toSubW1rCLM r hr1 hrp u)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))] u.val := by
  change TauCeti.W1p.value (toSubW1r_mk r hr1 hrp u) =ᵐ[_] _
  rw [value_toSubW1r_mk]
  exact DoublePhaseLp.coeFn_toSubLpCLM r hr1 hrp u.val

theorem gradient_toSubW1rCLM_ae
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))]
    (r : ℝ) [Fact (1 ≤ ENNReal.ofReal r)] (hr1 : 1 ≤ r) (hrp : r ≤ p)
    (u : DoublePhaseW1H Ω p q a) :
    TauCeti.W1p.gradient (toSubW1rCLM r hr1 hrp u)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))] u.grad := by
  change TauCeti.W1p.gradient (toSubW1r_mk r hr1 hrp u) =ᵐ[_] _
  rw [gradient_toSubW1r_mk]
  exact DoublePhaseLp.coeFn_toSubLpCLM r hr1 hrp u.grad

/-- Subcritical interior Sobolev embedding
`DoublePhaseW1H Ω p q a →L[ℝ] Lp ℝ (ofReal r) (volume.restrict Ω)` for `1 ≤ r < p^*`. -/
def toSubcriticalInteriorLpCLM [Fact (1 ≤ ENNReal.ofReal p)] {r : ℝ} [Fact (1 ≤ ENNReal.ofReal r)]
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hN : 2 ≤ N) (hpN : p < (N : ℝ)) (hr : 1 ≤ r)
    (hr_sub : r < PaperLib.Analysis.Sobolev.sobolevCriticalExp N p) :
    DoublePhaseW1H Ω p q a →L[ℝ]
      Lp ℝ (ENNReal.ofReal r) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
  (PaperLib.Analysis.Sobolev.subcriticalInteriorEmbeddingL
    Ω hΩ hN h.one_lt_p hpN hr hr_sub).comp toW1pCLM

theorem toSubcriticalInteriorLpCLM_def [Fact (1 ≤ ENNReal.ofReal p)] {r : ℝ}
    [Fact (1 ≤ ENNReal.ofReal r)]
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hN : 2 ≤ N) (hpN : p < (N : ℝ)) (hr : 1 ≤ r)
    (hr_sub : r < PaperLib.Analysis.Sobolev.sobolevCriticalExp N p) :
    toSubcriticalInteriorLpCLM (Ω := Ω) (p := p) (q := q) (a := a) hΩ hN hpN hr hr_sub =
      (PaperLib.Analysis.Sobolev.subcriticalInteriorEmbeddingL
        Ω hΩ hN h.one_lt_p hpN hr hr_sub).comp toW1pCLM :=
  by rfl

@[simp, grind =] theorem toSubcriticalInteriorLpCLM_apply [Fact (1 ≤ ENNReal.ofReal p)] {r : ℝ}
    [Fact (1 ≤ ENNReal.ofReal r)]
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hN : 2 ≤ N) (hpN : p < (N : ℝ)) (hr : 1 ≤ r)
    (hr_sub : r < PaperLib.Analysis.Sobolev.sobolevCriticalExp N p)
    (u : DoublePhaseW1H Ω p q a) :
    toSubcriticalInteriorLpCLM hΩ hN hpN hr hr_sub u =
      PaperLib.Analysis.Sobolev.subcriticalInteriorEmbeddingL
        Ω hΩ hN h.one_lt_p hpN hr hr_sub (toW1pCLM u) := by
  rfl

theorem toSubcriticalInteriorLpCLM_ae_eq_val [Fact (1 ≤ ENNReal.ofReal p)] {r : ℝ}
    [Fact (1 ≤ ENNReal.ofReal r)]
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hN : 2 ≤ N) (hpN : p < (N : ℝ)) (hr : 1 ≤ r)
    (hr_sub : r < PaperLib.Analysis.Sobolev.sobolevCriticalExp N p)
    (u : DoublePhaseW1H Ω p q a) :
    (toSubcriticalInteriorLpCLM hΩ hN hpN hr hr_sub u : EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))] u.val := by
  rw [toSubcriticalInteriorLpCLM_apply]
  exact (PaperLib.Analysis.Sobolev.subcriticalInteriorEmbeddingL_ae_eq_value
    Ω hΩ hN h.one_lt_p hpN hr hr_sub (toW1pCLM u)).trans (value_toW1pCLM_ae u)

theorem isCompactOperator_toSubcriticalInteriorLpCLM [Fact (1 ≤ ENNReal.ofReal p)] {r : ℝ}
    [Fact (1 ≤ ENNReal.ofReal r)]
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hN : 2 ≤ N) (hpN : p < (N : ℝ)) (hr : 1 ≤ r)
    (hr_sub : r < PaperLib.Analysis.Sobolev.sobolevCriticalExp N p) :
    IsCompactOperator
      (toSubcriticalInteriorLpCLM (Ω := Ω) (p := p) (q := q) (a := a)
        hΩ hN hpN hr hr_sub) := by
  rw [toSubcriticalInteriorLpCLM_def]
  exact (PaperLib.Analysis.Sobolev.isCompactOperator_subcriticalInteriorEmbeddingL
    Ω hΩ hN h.one_lt_p hpN hr hr_sub).comp_clm toW1pCLM

/-- Euclidean frontier trace
`DoublePhaseW1H Ω p q a →L[ℝ] Lp ℝ (ofReal p) (euclideanSurfaceMeasure Ω)`
on a bounded Lipschitz domain `Ω ⊆ ℝ^N` (`1 ≤ N`). -/
def boundaryTraceCLM [Fact (1 ≤ ENNReal.ofReal p)]
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N)))) (_hN : 1 ≤ N) :
    DoublePhaseW1H Ω p q a →L[ℝ]
      Lp ℝ (ENNReal.ofReal p)
        (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
  (PaperLib.Analysis.Sobolev.euclideanFrontierTraceLpL ENNReal.ofReal_ne_top Ω hΩ).comp toW1pCLM

theorem boundaryTraceCLM_def [Fact (1 ≤ ENNReal.ofReal p)]
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N)))) (hN : 1 ≤ N) :
    boundaryTraceCLM (Ω := Ω) (p := p) (q := q) (a := a) hΩ hN =
      (PaperLib.Analysis.Sobolev.euclideanFrontierTraceLpL ENNReal.ofReal_ne_top Ω hΩ).comp
        toW1pCLM := by rfl

@[simp, grind =] theorem boundaryTraceCLM_apply [Fact (1 ≤ ENNReal.ofReal p)]
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N)))) (hN : 1 ≤ N)
    (u : DoublePhaseW1H Ω p q a) :
    boundaryTraceCLM hΩ hN u =
      PaperLib.Analysis.Sobolev.euclideanFrontierTraceLpL ENNReal.ofReal_ne_top Ω hΩ
        (toW1pCLM u) := by rfl

theorem boundaryTraceCLM_ae_eq_of_continuousOn [Fact (1 ≤ ENNReal.ofReal p)]
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N)))) (hN : 1 ≤ N)
    {u : DoublePhaseW1H Ω p q a} {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hu : (u.val : EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))] f) :
    (boundaryTraceCLM hΩ hN u : EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))] f := by
  rw [boundaryTraceCLM_apply]
  exact PaperLib.Analysis.Sobolev.euclideanFrontierTraceLpL_ae_eq_of_continuousOn
    ENNReal.ofReal_ne_top Ω hΩ hf ((value_toW1pCLM_ae u).trans hu)

theorem boundaryTraceCLM_const_ae [Fact (1 ≤ ENNReal.ofReal p)]
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N)))) (hN : 1 ≤ N)
    (ha_bdd : ∃ M ≥ 0, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), a x ≤ M)
    (c : ℝ) :
    let _instFin : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
      PaperLib.Analysis.Sobolev.isFiniteMeasure_restrict_of_isBoundedLipschitzDomain hΩ
    (boundaryTraceCLM hΩ hN (const (p := p) (q := q) ha_bdd c) :
      EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))]
        fun _ ↦ c := by
  intro _instFin
  exact boundaryTraceCLM_ae_eq_of_continuousOn hΩ hN continuousOn_const
    (const_val_ae (p := p) (q := q) ha_bdd c)

/-- Subcritical boundary trace
`DoublePhaseW1H Ω p q a →L[ℝ] Lp ℝ (ofReal r) (euclideanSurfaceMeasure Ω)`
for `1 ≤ r < p_*` on a bounded Lipschitz domain `Ω ⊆ ℝ^N` (`2 ≤ N`, `p < N`). -/
def toSubcriticalBoundaryTraceCLM [Fact (1 ≤ ENNReal.ofReal p)] {r : ℝ}
    [Fact (1 ≤ ENNReal.ofReal r)]
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hN : 2 ≤ N) (hpN : p < (N : ℝ)) (hr : 1 ≤ r)
    (hr_sub : r < PaperLib.Analysis.Sobolev.traceCriticalExp N p) :
    DoublePhaseW1H Ω p q a →L[ℝ]
      Lp ℝ (ENNReal.ofReal r)
        (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
  (Sobolev.subcriticalBoundaryTraceL Ω hΩ hN h.one_lt_p hpN hr hr_sub).comp toW1pCLM

theorem toSubcriticalBoundaryTraceCLM_def [Fact (1 ≤ ENNReal.ofReal p)] {r : ℝ}
    [Fact (1 ≤ ENNReal.ofReal r)]
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hN : 2 ≤ N) (hpN : p < (N : ℝ)) (hr : 1 ≤ r)
    (hr_sub : r < PaperLib.Analysis.Sobolev.traceCriticalExp N p) :
    toSubcriticalBoundaryTraceCLM (Ω := Ω) (p := p) (q := q) (a := a) hΩ hN hpN hr hr_sub =
      (Sobolev.subcriticalBoundaryTraceL Ω hΩ hN h.one_lt_p hpN hr hr_sub).comp toW1pCLM := by
  rfl

@[simp, grind =] theorem toSubcriticalBoundaryTraceCLM_apply [Fact (1 ≤ ENNReal.ofReal p)] {r : ℝ}
    [Fact (1 ≤ ENNReal.ofReal r)]
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hN : 2 ≤ N) (hpN : p < (N : ℝ)) (hr : 1 ≤ r)
    (hr_sub : r < PaperLib.Analysis.Sobolev.traceCriticalExp N p)
    (u : DoublePhaseW1H Ω p q a) :
    toSubcriticalBoundaryTraceCLM hΩ hN hpN hr hr_sub u =
      Sobolev.subcriticalBoundaryTraceL Ω hΩ hN h.one_lt_p hpN hr hr_sub (toW1pCLM u) := by rfl

theorem toSubcriticalBoundaryTraceCLM_ae_eq_boundaryTraceCLM [Fact (1 ≤ ENNReal.ofReal p)] {r : ℝ}
    [Fact (1 ≤ ENNReal.ofReal r)]
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hN : 2 ≤ N) (hpN : p < (N : ℝ)) (hr : 1 ≤ r)
    (hr_sub : r < PaperLib.Analysis.Sobolev.traceCriticalExp N p)
    (u : DoublePhaseW1H Ω p q a) :
    (toSubcriticalBoundaryTraceCLM hΩ hN hpN hr hr_sub u : EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))]
        boundaryTraceCLM hΩ (by omega) u := by
  rw [toSubcriticalBoundaryTraceCLM_apply, boundaryTraceCLM_apply]
  exact Sobolev.subcriticalBoundaryTraceL_ae_eq_euclideanFrontierTraceL
    Ω hΩ hN h.one_lt_p hpN hr hr_sub (toW1pCLM u)

theorem toSubcriticalBoundaryTraceCLM_ae_eq_of_continuousOn [Fact (1 ≤ ENNReal.ofReal p)] {r : ℝ}
    [Fact (1 ≤ ENNReal.ofReal r)]
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hN : 2 ≤ N) (hpN : p < (N : ℝ)) (hr : 1 ≤ r)
    (hr_sub : r < PaperLib.Analysis.Sobolev.traceCriticalExp N p)
    {u : DoublePhaseW1H Ω p q a} {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hu : (u.val : EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))] f) :
    (toSubcriticalBoundaryTraceCLM hΩ hN hpN hr hr_sub u : EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))] f :=
  (toSubcriticalBoundaryTraceCLM_ae_eq_boundaryTraceCLM hΩ hN hpN hr hr_sub u).trans
    (boundaryTraceCLM_ae_eq_of_continuousOn hΩ (by omega) hf hu)

theorem isCompactOperator_toSubcriticalBoundaryTraceCLM [Fact (1 ≤ ENNReal.ofReal p)] {r : ℝ}
    [Fact (1 ≤ ENNReal.ofReal r)]
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hN : 2 ≤ N) (hpN : p < (N : ℝ)) (hr : 1 ≤ r)
    (hr_sub : r < PaperLib.Analysis.Sobolev.traceCriticalExp N p) :
    IsCompactOperator
      (toSubcriticalBoundaryTraceCLM (Ω := Ω) (p := p) (q := q) (a := a)
        hΩ hN hpN hr hr_sub) := by
  rw [toSubcriticalBoundaryTraceCLM_def]
  exact (Sobolev.isCompactOperator_subcriticalBoundaryTraceL
    Ω hΩ hN h.one_lt_p hpN hr hr_sub).comp_clm toW1pCLM

/-- Compactness of `valCLM : DoublePhaseW1H Ω p q a →L[ℝ] DoublePhaseLp ℝ ν p q a`
when `2 ≤ N`, `p < N`, `q < p^*`, `Ω` is a bounded Lipschitz domain, and `a` is essentially
bounded above. -/
theorem isCompactOperator_valCLM
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hN : 2 ≤ N) (hpN : p < (N : ℝ)) (hq_sub : q < PaperLib.Analysis.Sobolev.sobolevCriticalExp N p)
    (ha_bdd : ∃ M ≥ 0, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), a x ≤ M) :
    IsCompactOperator (valCLM (Ω := Ω) (p := p) (q := q) (a := a)) := by
  let _hfp : Fact (1 ≤ ENNReal.ofReal p) := h.fact_one_le_ofReal_p
  let _hfq : Fact (1 ≤ ENNReal.ofReal q) := h.fact_one_le_ofReal_q
  let _instFin : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
    PaperLib.Analysis.Sobolev.isFiniteMeasure_restrict_of_isBoundedLipschitzDomain hΩ
  let T : DoublePhaseW1H Ω p q a →L[ℝ]
      DoublePhaseLp ℝ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) p q a :=
    (DoublePhaseLp.ofLpQCLM ha_bdd).comp
      (toSubcriticalInteriorLpCLM hΩ hN hpN h.one_lt_q.le hq_sub)
  have hT_comp : IsCompactOperator T :=
    (isCompactOperator_toSubcriticalInteriorLpCLM hΩ hN hpN h.one_lt_q.le hq_sub).clm_comp
      (DoublePhaseLp.ofLpQCLM ha_bdd)
  have hT_eq : valCLM (Ω := Ω) (p := p) (q := q) (a := a) = T := by
    ext1 u
    refine DoublePhaseLp.ext ?_
    rw [valCLM_apply]
    dsimp only [T, ContinuousLinearMap.comp_apply]
    exact ((DoublePhaseLp.coeFn_ofLpQCLM ha_bdd _).trans
      (toSubcriticalInteriorLpCLM_ae_eq_val hΩ hN hpN h.one_lt_q.le hq_sub u)).symm
  rwa [hT_eq]

/-- Compactness of `toValLpCLM : DoublePhaseW1H Ω p q a →L[ℝ] Lp ℝ (ofReal p) (volume.restrict Ω)`
under subcritical `q < p^*` and bounded weight `a`. -/
theorem isCompactOperator_toValLpCLM [Fact (1 ≤ ENNReal.ofReal p)]
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hN : 2 ≤ N) (hpN : p < (N : ℝ)) (hq_sub : q < PaperLib.Analysis.Sobolev.sobolevCriticalExp N p)
    (ha_bdd : ∃ M ≥ 0, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), a x ≤ M) :
    IsCompactOperator (toValLpCLM (Ω := Ω) (p := p) (q := q) (a := a)) := by
  rw [toValLpCLM_def]
  exact (isCompactOperator_valCLM hΩ hN hpN hq_sub ha_bdd).clm_comp DoublePhaseLp.toLpCLM

/-- Compactness of `toValWeightedLpCLM` under subcritical `q < p^*` and bounded weight `a`. -/
theorem isCompactOperator_toValWeightedLpCLM [Fact (1 ≤ ENNReal.ofReal q)]
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hN : 2 ≤ N) (hpN : p < (N : ℝ)) (hq_sub : q < PaperLib.Analysis.Sobolev.sobolevCriticalExp N p)
    (ha_bdd : ∃ M ≥ 0, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), a x ≤ M) :
    IsCompactOperator (toValWeightedLpCLM (Ω := Ω) (p := p) (q := q) (a := a)) := by
  rw [toValWeightedLpCLM_def]
  exact (isCompactOperator_valCLM hΩ hN hpN hq_sub ha_bdd).clm_comp DoublePhaseLp.toWeightedLpCLM

end Embeddings

end DoublePhaseW1H
end DoublePhase

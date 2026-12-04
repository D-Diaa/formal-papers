/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.RelaxationOscillation.Geometry
public import TauCeti.Analysis.ODE.GlobalSolution

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Trapping Channels and Section Approach for Relaxation Oscillators

Slow-manifold trapping channel barriers (`PaperLib.ODE.channelRadius`), symmetric one-sided
geometric bounds
(`PaperLib.ODE.OneSidedBounds`), reflection equivariance (`PaperLib.ODE.globalSolution_reflect`),
left/right channel
traversal (`PaperLib.ODE.leftChannel_traverse`,
`PaperLib.ODE.OneSidedBounds.rightChannel_traverse_of_le`,
`PaperLib.ODE.rightChannel_traverse`), and horizontal Poincaré-section approach
(`PaperLib.ODE.section_approach_to_leftChannel`) for `ODE.IsRelaxationOscillatorOn`, proved under
standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Filter Metric Set Topology
open scoped NNReal

open ODE

namespace PaperLib.ODE

/-! ## 1. Rational Trapping Channel Barrier -/

section ChannelBarrier

/-- Rational trapping channel radius $r(x) = A\varepsilon / (x_m - x + \varepsilon^{1/3})$ along an
attracting slow branch ending at the fold $x_m$. -/
noncomputable def channelRadius (A ε xm x : ℝ) : ℝ := A * ε / (xm - x + ε ^ ((1 : ℝ) / 3))

/-- Defining equality for `PaperLib.ODE.channelRadius`. -/
theorem channelRadius_def :
    channelRadius = fun A ε xm x ↦ A * ε / (xm - x + ε ^ ((1 : ℝ) / 3)) := by rfl

/-- Pointwise evaluation of `PaperLib.ODE.channelRadius`. -/
@[simp, grind =]
theorem channelRadius_apply (A ε xm x : ℝ) :
    channelRadius A ε xm x = A * ε / (xm - x + ε ^ ((1 : ℝ) / 3)) := by rfl

/-- Positivity of the rational trapping channel radius for `0 < A`, `0 < ε`, and `x ≤ xm`. -/
lemma channelRadius_pos {A ε xm x : ℝ} (hA : 0 < A) (hε : 0 < ε) (hx : x ≤ xm) :
    0 < channelRadius A ε xm x := by
  rw [channelRadius_apply]
  exact div_pos (mul_pos hA hε) (by linarith [Real.rpow_pos_of_pos hε ((1 : ℝ) / 3)])

/-- Uniform $O(\varepsilon^{2/3})$ upper bound for `channelRadius` on `x ≤ xm`. -/
lemma channelRadius_le {A ε xm x : ℝ} (hA : 0 < A) (hε : 0 < ε) (hx : x ≤ xm) :
    channelRadius A ε xm x ≤ A * ε ^ ((2 : ℝ) / 3) := by
  rw [channelRadius_apply]
  have h13 : 0 < ε ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hε _
  have hden : ε ^ ((1 : ℝ) / 3) ≤ xm - x + ε ^ ((1 : ℝ) / 3) := by linarith
  have hsp : ε ^ ((2 : ℝ) / 3) * ε ^ ((1 : ℝ) / 3) = ε := by rw [← Real.rpow_add hε]; norm_num
  rw [div_le_iff₀ (lt_of_lt_of_le h13 hden)]
  exact (show A * ε = A * ε ^ ((2 : ℝ) / 3) * ε ^ ((1 : ℝ) / 3) by rw [mul_assoc, hsp]) ▸
    mul_le_mul_of_nonneg_left hden (by positivity)

/-- Spatial derivative of `x ↦ channelRadius A ε xm x` on `x ≤ xm`. -/
lemma hasDerivAt_channelRadius {A ε xm x : ℝ} (hε : 0 < ε) (hx : x ≤ xm) :
    HasDerivAt (fun u ↦ channelRadius A ε xm u)
      (A * ε / (xm - x + ε ^ ((1 : ℝ) / 3)) ^ 2) x := by
  have hden : 0 < xm - x + ε ^ ((1 : ℝ) / 3) := by
    linarith [Real.rpow_pos_of_pos hε ((1 : ℝ) / 3)]
  have hd_den : HasDerivAt (fun u ↦ xm - u + ε ^ ((1 : ℝ) / 3)) (-1) x := by
    simpa using ((hasDerivAt_const x xm).sub (hasDerivAt_id' x)).add_const (ε ^ ((1 : ℝ) / 3))
  have hval : (0 * (xm - x + ε ^ ((1 : ℝ) / 3)) - A * ε * -1) /
      (xm - x + ε ^ ((1 : ℝ) / 3)) ^ 2 = A * ε / (xm - x + ε ^ ((1 : ℝ) / 3)) ^ 2 := by ring
  simpa only [channelRadius_apply, hval] using (hasDerivAt_const x (A * ε)).fun_div hd_den hden.ne'

end ChannelBarrier

/-! ## 2. One-Sided Geometric Bounds Bundle (`OneSidedBounds`) -/

section OneSided

private lemma infEDist_neg_preimage_neg {K : Set (ℝ × ℝ)} (p : ℝ × ℝ) :
    Metric.infEDist (-p) (Neg.neg ⁻¹' K) = Metric.infEDist p K := by
  simp only [Metric.infEDist]
  exact le_antisymm
    (le_iInf fun (q : ℝ × ℝ) ↦ le_iInf fun (hq : q ∈ K) ↦
      iInf_le_of_le (-q) (iInf_le_of_le (by simpa using hq) (by rw [edist_neg_neg])))
    (le_iInf fun (q : ℝ × ℝ) ↦ le_iInf fun (hq : -q ∈ K) ↦
      iInf_le_of_le (-q) (iInf_le_of_le hq (by rw [← edist_neg_neg, neg_neg])))

private lemma cthickening_preimage_neg' {K : Set (ℝ × ℝ)} (r : ℝ) :
    Metric.cthickening r (Neg.neg ⁻¹' K) = Neg.neg ⁻¹' Metric.cthickening r K := by
  ext p; simp only [Metric.mem_cthickening_iff, mem_preimage]
  rw [← infEDist_neg_preimage_neg (-p), neg_neg]

private lemma deriv_neg_comp_neg' (ψ : ℝ → ℝ) (x : ℝ) :
    deriv (fun u ↦ -ψ (-u)) x = deriv ψ (-x) := by
  rw [show deriv (fun u ↦ -ψ (-u)) x = -deriv (fun u ↦ ψ (-u)) x from deriv.neg,
    deriv_comp_neg, neg_neg]

private lemma partialY_reflect' (f : ℝ → ℝ → ℝ) (x y : ℝ) :
    partialY (fun u v ↦ -f (-u) (-v)) x y = partialY f (-x) (-y) := by
  simp only [partialY_def]; exact deriv_neg_comp_neg' (fun v ↦ f (-x) v) y

private lemma abs_neg_sub_phi_neg (φ : ℝ → ℝ) (x y : ℝ) : |-y - φ (-x)| = |y - -φ (-x)| := by
  rw [show -y - φ (-x) = -(y - -φ (-x)) by ring, abs_neg]

variable {I J : Set ℝ} {f g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {xA xm xM xC : ℝ}

/-- One-sided left-to-right uniform compact geometric bounds for a domain-localized relaxation
oscillator, symmetric under reflection without referencing an interior Poincaré-section point. -/
structure OneSidedBounds (h : IsRelaxationOscillatorOn I J f g φ xA xm xM xC)
    (W : Set (ℝ × ℝ)) where
  /-- Singular-cycle neighborhood thickening scale. -/ δW : ℝ
  /-- Slow-branch tubular radius. -/ δ₀ : ℝ
  /-- Fold-neighborhood quadratic-approximation radius. -/ δ₁ : ℝ
  /-- Fast-jump landing-box radius. -/ δ₂ : ℝ
  /-- Positive lower bound on `-∂_y f` along attracting branches. -/ mY : ℝ
  /-- Positive upper bound on `-∂_y f` along attracting branches. -/ MY : ℝ
  /-- Positive lower bound on `|g|` along attracting branches. -/ mG : ℝ
  /-- Positive upper bound on `|g|` along attracting branches. -/ MG : ℝ
  /-- Positive lower linear fold-slope coefficient for `-φ'`. -/ c₁ : ℝ
  /-- Positive upper linear fold-slope coefficient for `-φ'`. -/ C₁ : ℝ
  /-- Positive lower quadratic fold-curvature constant for `φ`. -/ cφ : ℝ
  /-- Positive upper quadratic fold-curvature constant for `φ`. -/ Cφ : ℝ
  /-- Positive lower slope bound for `-φ'` near the landing point. -/ c₃ : ℝ
  /-- Positive upper slope bound for `-φ'` near the landing point. -/ C₃ : ℝ
  /-- Uniform bound on `|g|` on the `3 * δW` thickening. -/ MGAll : ℝ
  hδW_pos : 0 < δW
  hK_sub_W : Metric.cthickening (4 * δW) (singularCycleClosure φ xA xm xM xC) ⊆ W
  hI_pad : Set.Icc (xA - 4 * δW) (xC + 4 * δW) ⊆ I
  hJ_pad : Set.Icc (φ xm - 4 * δW) (φ xM + 4 * δW) ⊆ J
  hδ₀_pos : 0 < δ₀
  hδ₁_pos : 0 < δ₁
  hδ₂_pos : 0 < δ₂
  hδ₀_lt : δ₀ < min δW (min ((xm - xA) / 4) (min ((xC - xM) / 4) ((xM - xm) / 4)))
  hδ₁_le : δ₁ ≤ δ₀
  hδ₂_le : δ₂ ≤ δ₀
  hm_y : 0 < mY
  hMy : mY ≤ MY
  hm_g : 0 < mG
  hMg : mG ≤ MG
  hc₁ : 0 < c₁
  hC₁ : c₁ ≤ C₁
  hc_φ : 0 < cφ
  hC_φ : cφ ≤ Cφ
  hc₃ : 0 < c₃
  hC₃ : c₃ ≤ C₃
  hδ₂_scale : (2 * C₃ + 2) * δ₂ ≤ δ₀
  hM_g_all : 0 < MGAll
  hK3_g : ∀ p ∈ Metric.cthickening (3 * δW) (singularCycleClosure φ xA xm xM xC),
    |g p.1 p.2| ≤ MGAll
  hleft_box_K : ∀ x ∈ Set.Icc (xA - δ₀) (xm + δ₀), ∀ y, |y - φ x| ≤ δ₀ →
    (x, y) ∈ Metric.cthickening (2 * δW) (singularCycleClosure φ xA xm xM xC)
  hleft_fy : ∀ x ∈ Set.Icc (xA - δ₀) (xm + δ₀), ∀ y, |y - φ x| ≤ δ₀ →
    -MY ≤ partialY f x y ∧ partialY f x y ≤ -mY
  hleft_g : ∀ x ∈ Set.Icc (xA - δ₀) (xm + δ₀), ∀ y, |y - φ x| ≤ δ₀ →
    -MG ≤ g x y ∧ g x y ≤ -mG
  hleft_dphi : ∀ x ∈ Set.Icc (xA - δ₀) xm,
    c₁ * (xm - x) ≤ -deriv φ x ∧ -deriv φ x ≤ C₁ * (xm - x)
  hfold_m_phi : ∀ x ∈ Set.Icc (xm - δ₁) (xm + δ₁),
    cφ * (x - xm) ^ 2 ≤ φ x - φ xm ∧ φ x - φ xm ≤ Cφ * (x - xm) ^ 2
  hland_C_box_K : ∀ x ∈ Set.Icc (xC - δ₂) (xC + δ₂),
    ∀ y ∈ Set.Icc (φ xC - (C₃ + 2) * δ₂) (φ xC + (C₃ + 2) * δ₂),
    (x, y) ∈ Metric.cthickening (2 * δW) (singularCycleClosure φ xA xm xM xC)
  hland_C_fy : ∀ x ∈ Set.Icc (xC - δ₂) (xC + δ₂),
    ∀ y ∈ Set.Icc (φ xC - (C₃ + 2) * δ₂) (φ xC + (C₃ + 2) * δ₂),
    -MY ≤ partialY f x y ∧ partialY f x y ≤ -mY
  hland_C_g : ∀ x ∈ Set.Icc (xC - δ₂) (xC + δ₂),
    ∀ y ∈ Set.Icc (φ xC - (C₃ + 2) * δ₂) (φ xC + (C₃ + 2) * δ₂),
    mG ≤ g x y ∧ g x y ≤ MG
  hland_C_dphi : ∀ x ∈ Set.Icc (xC - δ₂) (xC + δ₂), c₃ ≤ -deriv φ x ∧ -deriv φ x ≤ C₃
  hland_C_phi_near : ∀ x ∈ Set.Icc (xC - δ₂) (xC + δ₂), |φ x - φ xC| ≤ C₃ * δ₂
  hright_box_K : ∀ x ∈ Set.Icc (xM - δ₀) (xC + δ₀), ∀ y, |y - φ x| ≤ δ₀ →
    (x, y) ∈ Metric.cthickening (2 * δW) (singularCycleClosure φ xA xm xM xC)
  hright_fy : ∀ x ∈ Set.Icc (xM - δ₀) (xC + δ₀), ∀ y, |y - φ x| ≤ δ₀ →
    -MY ≤ partialY f x y ∧ partialY f x y ≤ -mY
  hright_g : ∀ x ∈ Set.Icc (xM - δ₀) (xC + δ₀), ∀ y, |y - φ x| ≤ δ₀ →
    mG ≤ g x y ∧ g x y ≤ MG
  hright_dphi : ∀ x ∈ Set.Icc xM (xC + δ₀),
    c₁ * (x - xM) ≤ -deriv φ x ∧ -deriv φ x ≤ C₁ * (x - xM)

variable {h : IsRelaxationOscillatorOn I J f g φ xA xm xM xC} {W : Set (ℝ × ℝ)}

/-- Canonical symmetric trapping channel constant depending only on `MG`, `c₁`, and `mY`. -/
noncomputable def OneSidedBounds.channelConst (S : OneSidedBounds h W) : ℝ :=
  max (4 * S.MG / (S.c₁ * S.mY) + 1) (Real.sqrt (8 * S.MG / S.mY) + 1)

/-- Defining equality for `OneSidedBounds.channelConst`. -/
theorem OneSidedBounds.channelConst_def (S : OneSidedBounds h W) :
    S.channelConst = max (4 * S.MG / (S.c₁ * S.mY) + 1) (Real.sqrt (8 * S.MG / S.mY) + 1) := by
  rfl

/-- The canonical trapping channel constant is strictly positive. -/
lemma OneSidedBounds.channelConst_pos (S : OneSidedBounds h W) : 0 < S.channelConst := by
  rw [S.channelConst_def]
  exact lt_of_lt_of_le (add_pos (div_pos (mul_pos (by norm_num) (lt_of_lt_of_le S.hm_g S.hMg))
    (mul_pos S.hc₁ S.hm_y)) one_pos) (le_max_left _ _)

/-- Projection of `RelaxationBounds` to left-to-right `OneSidedBounds`. -/
def RelaxationBounds.toLeftOneSided (B : RelaxationBounds h W) : OneSidedBounds h W :=
  { B with
    hδ₀_lt := by
      have hlt := B.hδ₀_lt; simp only [lt_min_iff] at hlt ⊢
      exact ⟨hlt.1, by linarith [hlt.2.1, B.hx₀.1], hlt.2.2.2.1, hlt.2.2.2.2⟩ }

/-- Projection of `RelaxationBounds` to reflected right-to-left `OneSidedBounds`. -/
def RelaxationBounds.toRightOneSided (B : RelaxationBounds h W) :
    OneSidedBounds (IsRelaxationOscillatorOn.reflect h) (Neg.neg ⁻¹' W) :=
  { B with
    hK_sub_W := by
      rw [singularCycleClosure_reflect, cthickening_preimage_neg']; exact fun _ hp ↦ B.hK_sub_W hp
    hI_pad := fun _ hx ↦ B.hI_pad ⟨by linarith [hx.2], by linarith [hx.1]⟩
    hJ_pad := fun _ hy ↦ by
      simp only [neg_neg] at hy; exact B.hJ_pad ⟨by linarith [hy.2], by linarith [hy.1]⟩
    hδ₀_lt := by
      have hlt := B.hδ₀_lt; simp only [lt_min_iff] at hlt ⊢
      exact ⟨hlt.1, by linarith [hlt.2.2.2.1], by linarith [hlt.2.1, B.hx₀.1],
        by linarith [hlt.2.2.2.2]⟩
    hK3_g := fun p hp ↦ by
      rw [singularCycleClosure_reflect, cthickening_preimage_neg'] at hp
      simpa [abs_neg] using B.hK3_g (-p) hp
    hleft_box_K := fun x hx y hy ↦ by
      rw [singularCycleClosure_reflect, cthickening_preimage_neg']
      exact B.hright_box_K (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ (-y)
        (by rwa [abs_neg_sub_phi_neg])
    hleft_fy := fun x hx y hy ↦ by
      rw [partialY_reflect']; exact B.hright_fy (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ (-y)
        (by rwa [abs_neg_sub_phi_neg])
    hleft_g := fun x hx y hy ↦ by
      have hb := B.hright_g (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ (-y)
        (by rwa [abs_neg_sub_phi_neg]); exact ⟨by linarith [hb.2], by linarith [hb.1]⟩
    hleft_dphi := fun x hx ↦ by
      rw [deriv_neg_comp_neg', show -xM - x = -x - xM by ring]
      exact B.hright_dphi (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
    hfold_m_phi := fun x hx ↦ by
      have hb := B.hfold_M_phi (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
      rwa [show (x - -xM) ^ 2 = (xM - -x) ^ 2 by ring,
        show -φ (-x) - -φ (-(-xM)) = φ xM - φ (-x) by simp; ring]
    hland_C_box_K := fun x hx y hy ↦ by
      rw [singularCycleClosure_reflect, cthickening_preimage_neg']; simp only [neg_neg] at hy
      exact B.hland_A_box_K (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ (-y)
        ⟨by linarith [hy.2], by linarith [hy.1]⟩
    hland_C_fy := fun x hx y hy ↦ by
      rw [partialY_reflect']; simp only [neg_neg] at hy
      exact B.hland_A_fy (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ (-y)
        ⟨by linarith [hy.2], by linarith [hy.1]⟩
    hland_C_g := fun x hx y hy ↦ by
      simp only [neg_neg] at hy
      have hb := B.hland_A_g (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ (-y)
        ⟨by linarith [hy.2], by linarith [hy.1]⟩; exact ⟨by linarith [hb.2], by linarith [hb.1]⟩
    hland_C_dphi := fun x hx ↦ by
      rw [deriv_neg_comp_neg']; exact B.hland_A_dphi (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
    hland_C_phi_near := fun x hx ↦ by
      simp only [neg_neg]; rw [show -φ (-x) - -φ xA = -(φ (-x) - φ xA) by ring, abs_neg]
      exact B.hland_A_phi_near (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
    hright_box_K := fun x hx y hy ↦ by
      rw [singularCycleClosure_reflect, cthickening_preimage_neg']
      exact B.hleft_box_K (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ (-y)
        (by rwa [abs_neg_sub_phi_neg])
    hright_fy := fun x hx y hy ↦ by
      rw [partialY_reflect']; exact B.hleft_fy (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ (-y)
        (by rwa [abs_neg_sub_phi_neg])
    hright_g := fun x hx y hy ↦ by
      have hb := B.hleft_g (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ (-y)
        (by rwa [abs_neg_sub_phi_neg]); exact ⟨by linarith [hb.2], by linarith [hb.1]⟩
    hright_dphi := fun x hx ↦ by
      rw [deriv_neg_comp_neg', show x - -xm = xm - -x by ring]
      exact B.hleft_dphi (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ }

/-- The canonical trapping channel constant is identical for left and right projections. -/
theorem RelaxationBounds.toRightOneSided_channelConst (B : RelaxationBounds h W) :
    B.toRightOneSided.channelConst = B.toLeftOneSided.channelConst := by
  simp [toRightOneSided, toLeftOneSided, OneSidedBounds.channelConst_def]

/-- `δW` is preserved by `RelaxationBounds.toRightOneSided`. -/
theorem RelaxationBounds.toRightOneSided_δW (B : RelaxationBounds h W) :
    B.toRightOneSided.δW = B.δW := by simp [toRightOneSided]

end OneSided

/-! ## 3. Trajectory, Reflection, Exit-Time, and Drift Helpers -/

section FlowHelpers

private abbrev IsSolField (ε δW : ℝ) (f g : ℝ → ℝ → ℝ) (φ : ℝ → ℝ) (xA xm xM xC : ℝ)
    (V : ℝ × ℝ → ℝ × ℝ) : Prop :=
  ∀ p ∈ Metric.cthickening (3 * δW) (singularCycleClosure φ xA xm xM xC),
    V p = slowFastField ε f g p

/-- Reflection equivariance of `ODE.globalSolution` under `p ↦ -p`. -/
theorem globalSolution_reflect {V : ℝ × ℝ → ℝ × ℝ} {L : ℝ≥0} (hLip : LipschitzWith L V)
    {Vref : ℝ × ℝ → ℝ × ℝ} {Lref : ℝ≥0} (hLipRef : LipschitzWith Lref Vref)
    (hV : ∀ q, Vref q = -V (-q)) (p : ℝ × ℝ) (t : ℝ) :
    globalSolution Vref hLipRef (-p) t = -globalSolution V hLip p t := by
  let γ : ℝ → ℝ × ℝ := fun s ↦ -globalSolution V hLip p s
  have hγ : ∀ s, HasDerivAt γ (Vref (γ s)) s := fun s ↦ by
    have hd := (hasDerivAt_globalSolution V hLip p s).neg
    rwa [show -V (globalSolution V hLip p s) = Vref (γ s) by simp [γ, hV]] at hd
  have heq := eq_globalSolution Vref hLipRef hγ
  rw [show γ 0 = -p by simp [γ, globalSolution_zero]] at heq; exact (congrFun heq t).symm

private lemma lipschitzWith_reflect {V : ℝ × ℝ → ℝ × ℝ} {L : ℝ≥0} (hLip : LipschitzWith L V) :
    LipschitzWith L (fun q ↦ -V (-q)) := by
  have hneg : LipschitzWith 1 (Neg.neg : ℝ × ℝ → ℝ × ℝ) :=
    LipschitzWith.of_dist_le_mul fun a b ↦ by simp [dist_neg_neg]
  simpa [Function.comp_def] using (hneg.comp hLip).comp hneg

private lemma reflect_field_eq {ε δW : ℝ} {f g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {xA xm xM xC : ℝ}
    {Vtilde : ℝ × ℝ → ℝ × ℝ} (hV : IsSolField ε δW f g φ xA xm xM xC Vtilde) :
    IsSolField ε δW (fun x y ↦ -f (-x) (-y)) (fun x y ↦ -g (-x) (-y)) (fun x ↦ -φ (-x))
      (-xC) (-xM) (-xm) (-xA) (fun q ↦ -Vtilde (-q)) := fun p hp ↦ by
  rw [singularCycleClosure_reflect, cthickening_preimage_neg'] at hp
  have h1 := slowFastField_reflect ε f g (-p); rw [neg_neg] at h1; rw [h1, ← hV (-p) hp]

private lemma sol_derivs_on {ε δW : ℝ} {f g : ℝ → ℝ → ℝ} {K : Set (ℝ × ℝ)}
    {Vtilde : ℝ × ℝ → ℝ × ℝ} {L : ℝ≥0} (hLip : LipschitzWith L Vtilde) (hδW : 0 < δW)
    (hV_eq : ∀ p ∈ Metric.cthickening (3 * δW) K, Vtilde p = slowFastField ε f g p)
    {p0 : ℝ × ℝ} {t : ℝ} (hK2 : globalSolution Vtilde hLip p0 t ∈ Metric.cthickening (2 * δW) K) :
    HasDerivAt (fun s ↦ (globalSolution Vtilde hLip p0 s).1)
      (f (globalSolution Vtilde hLip p0 t).1 (globalSolution Vtilde hLip p0 t).2 / ε) t ∧
    HasDerivAt (fun s ↦ (globalSolution Vtilde hLip p0 s).2)
      (g (globalSolution Vtilde hLip p0 t).1 (globalSolution Vtilde hLip p0 t).2) t := by
  have hV := hV_eq _ (Metric.cthickening_mono (by linarith) K hK2)
  have hd := hasDerivAt_globalSolution Vtilde hLip p0 t
  exact ⟨by simpa [Function.comp_def, hV, slowFastField_apply] using
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd,
    by simpa [Function.comp_def, hV, slowFastField_apply] using
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd⟩

private lemma eventually_gt_right_of_hasDerivAt_pos {u : ℝ → ℝ} {a c d : ℝ}
    (hd : HasDerivAt u d a) (h0 : u a = c) (hd_pos : 0 < d) : ∀ᶠ t in 𝓝[>] a, c < u t := by
  have hsl := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
    (nhdsWithin_mono a fun _ hx ↦ ne_of_gt (Set.mem_Ioi.mp hx)) (Ioi_mem_nhds hd_pos)
  filter_upwards [hsl, self_mem_nhdsWithin] with t ht hgt
  change 0 < slope u a t at ht; rw [slope_def_field, h0] at ht
  linarith [(div_pos_iff_of_pos_right (sub_pos.mpr hgt)).mp ht]

private lemma first_exit_from_open {a T : ℝ} (haT : a < T) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {z : ℝ → ℝ × ℝ} (hz : Continuous z) (hright : ∀ᶠ t in 𝓝[>] a, z t ∈ U) :
    ∃ tStar ∈ Ioc a T, (∀ t ∈ Ioo a tStar, z t ∈ U) ∧ (tStar < T → z tStar ∉ U) := by
  obtain ⟨η, hη_pos, hη⟩ := Metric.mem_nhdsWithin_iff.mp hright
  set t_a : ℝ := a + min (η / 2) ((T - a) / 2)
  have hta : a < t_a := by linarith [lt_min (half_pos hη_pos) (half_pos (sub_pos.mpr haT))]
  have hle_a : ∀ t ∈ Ioc a t_a, z t ∈ U := fun t ht ↦ hη ⟨by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]
    linarith [ht.2, min_le_left (η / 2) ((T - a) / 2)], ht.1⟩
  set Bad : Set ℝ := {t ∈ Icc t_a T | z t ∉ U}
  have hcl : IsClosed Bad := isClosed_Icc.inter (hU.isClosed_compl.preimage hz)
  have hbdd : BddBelow Bad := ⟨t_a, fun _ hs ↦ hs.1.1⟩
  by_cases hne : Bad.Nonempty
  · set tStar := sInf Bad; have hmem : tStar ∈ Bad := hcl.csInf_mem hne hbdd
    have hgt : t_a < tStar := hmem.1.1.lt_of_ne' fun e ↦ hmem.2 (e ▸ hle_a t_a ⟨hta, le_rfl⟩)
    refine ⟨tStar, ⟨hta.trans hgt, hmem.1.2⟩, fun t ht ↦ ?_, fun _ ↦ hmem.2⟩
    rcases le_or_gt t t_a with h1 | h1
    · exact hle_a t ⟨ht.1, h1⟩
    · by_contra hn
      exact absurd (csInf_le hbdd ⟨⟨h1.le, ht.2.le.trans hmem.1.2⟩, hn⟩) (not_le.mpr ht.2)
  · refine ⟨T, ⟨haT, le_rfl⟩, fun t ht ↦ ?_, fun hlt ↦ absurd hlt (lt_irrefl T)⟩
    rcases le_or_gt t t_a with h1 | h1
    · exact hle_a t ⟨ht.1, h1⟩
    · by_contra hn; exact hne ⟨t, ⟨h1.le, ht.2.le⟩, hn⟩

private lemma box_exit_on_Icc {T x1 x2 r : ℝ} (hT : 0 < T) {z : ℝ → ℝ × ℝ} (hz : Continuous z)
    {ψ₁ ψ₂ : ℝ × ℝ → ℝ} (hψ₁ : ∀ p, p.1 ∈ Icc x1 x2 → ContinuousAt ψ₁ p)
    (hψ₂ : ∀ p, p.1 ∈ Icc x1 x2 → ContinuousAt ψ₂ p)
    (hx0 : (z 0).1 ∈ Icc x1 x2) (hψ₁0 : ψ₁ (z 0) < r) (hψ₂0 : 0 < ψ₂ (z 0))
    (hright_x : ∀ᶠ t in 𝓝[>] 0, (z t).1 ∈ Ioo x1 x2) :
    ∃ tStar ∈ Ioc 0 T,
      (∀ t ∈ Ioo 0 tStar, (z t).1 ∈ Ioo x1 x2 ∧ ψ₁ (z t) < r ∧ 0 < ψ₂ (z t)) ∧
      (∀ t ∈ Icc 0 tStar, (z t).1 ∈ Icc x1 x2 ∧ ψ₁ (z t) ≤ r ∧ 0 ≤ ψ₂ (z t)) ∧
      (tStar < T → ¬((z tStar).1 ∈ Ioo x1 x2 ∧ ψ₁ (z tStar) < r ∧ 0 < ψ₂ (z tStar))) := by
  let U : Set (ℝ × ℝ) := {p | p.1 ∈ Ioo x1 x2 ∧ ψ₁ p < r ∧ 0 < ψ₂ p}
  have hU : IsOpen U := isOpen_iff_mem_nhds.mpr fun p hp ↦
    Filter.inter_mem ((isOpen_Ioo.preimage continuous_fst).mem_nhds hp.1)
      (Filter.inter_mem (hψ₁ p (Ioo_subset_Icc_self hp.1) (Iio_mem_nhds hp.2.1))
        (hψ₂ p (Ioo_subset_Icc_self hp.1) (Ioi_mem_nhds hp.2.2)))
  obtain ⟨tStar, htStar_Ioc, hin, hexit⟩ := first_exit_from_open hT hU hz (by
    filter_upwards [hright_x,
      nhdsWithin_le_nhds (((hψ₁ (z 0) hx0).comp hz.continuousAt) (Iio_mem_nhds hψ₁0)),
      nhdsWithin_le_nhds (((hψ₂ (z 0) hx0).comp hz.continuousAt) (Ioi_mem_nhds hψ₂0))]
      with t h1 h2 h3 using ⟨h1, h2, h3⟩)
  refine ⟨tStar, htStar_Ioc, hin, fun t ht ↦ ?_, hexit⟩
  rcases ht.1.eq_or_lt with rfl | hgt
  · exact ⟨hx0, hψ₁0.le, hψ₂0.le⟩
  · rcases ht.2.eq_or_lt with heq | hlt
    · rw [heq]
      have hle : ∀ {u : ℝ → ℝ} {c : ℝ}, ContinuousAt u tStar → (∀ s ∈ Ioo 0 tStar, u s < c) →
          u tStar ≤ c := fun hc hlt ↦ le_of_tendsto (hc.tendsto.mono_left nhdsWithin_le_nhds)
        (by filter_upwards [Ioo_mem_nhdsLT htStar_Ioc.1] with s hs using (hlt s hs).le)
      have hge : ∀ {u : ℝ → ℝ} {c : ℝ}, ContinuousAt u tStar → (∀ s ∈ Ioo 0 tStar, c < u s) →
          c ≤ u tStar := fun hc hgt ↦ ge_of_tendsto (hc.tendsto.mono_left nhdsWithin_le_nhds)
        (by filter_upwards [Ioo_mem_nhdsLT htStar_Ioc.1] with s hs using (hgt s hs).le)
      have hx1 := hge hz.fst.continuousAt fun s hs ↦ (hin s hs).1.1
      have hx2 := hle hz.fst.continuousAt fun s hs ↦ (hin s hs).1.2
      exact ⟨⟨hx1, hx2⟩, hle ((hψ₁ (z tStar) ⟨hx1, hx2⟩).comp hz.continuousAt) fun s hs ↦
        (hin s hs).2.1,
        hge ((hψ₂ (z tStar) ⟨hx1, hx2⟩).comp hz.continuousAt) fun s hs ↦ (hin s hs).2.2⟩
    · exact ⟨Ioo_subset_Icc_self (hin t ⟨hgt, hlt⟩).1, (hin t ⟨hgt, hlt⟩).2.1.le,
        (hin t ⟨hgt, hlt⟩).2.2.le⟩

private lemma drift_le {u u' : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hcont : ContinuousOn u (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt u (u' t) t ∧ u' t ≤ c) : u b ≤ u a + c * (b - a) := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  · obtain ⟨t, ht, heq⟩ := exists_hasDerivAt_eq_slope u u' hlt hcont fun t ht ↦ (hd t ht).1
    have := (div_le_iff₀ (sub_pos.mpr hlt)).mp (heq.symm ▸ (hd t ht).2); linarith

private lemma drift_ge {u u' : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hcont : ContinuousOn u (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt u (u' t) t ∧ c ≤ u' t) : u a + c * (b - a) ≤ u b := by
  have h := drift_le (u := fun s ↦ -u s) (u' := fun s ↦ -u' s) (c := -c) hab hcont.neg
    fun t ht ↦ ⟨(hd t ht).1.neg, by linarith [(hd t ht).2]⟩
  linarith

private lemma sol_drift_bds {u u' : ℝ → ℝ} {T lo hi : ℝ} (hcont : ContinuousOn u (Icc 0 T))
    (hd : ∀ s ∈ Ioo 0 T, HasDerivAt u (u' s) s ∧ lo ≤ u' s ∧ u' s ≤ hi) :
    ∀ t ∈ Icc 0 T, u 0 + lo * t ≤ u t ∧ u t ≤ u 0 + hi * t := fun t ht ↦
  ⟨by simpa only [sub_zero] using drift_ge ht.1 (hcont.mono (Icc_subset_Icc_right ht.2))
        fun s hs ↦ ⟨(hd s ⟨hs.1, hs.2.trans_le ht.2⟩).1, (hd s ⟨hs.1, hs.2.trans_le ht.2⟩).2.1⟩,
   by simpa only [sub_zero] using drift_le ht.1 (hcont.mono (Icc_subset_Icc_right ht.2))
        fun s hs ↦ ⟨(hd s ⟨hs.1, hs.2.trans_le ht.2⟩).1, (hd s ⟨hs.1, hs.2.trans_le ht.2⟩).2.2⟩⟩

private lemma f_below_of_box {I J : Set ℝ} {f g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {xA xm xM xC : ℝ}
    (h : IsRelaxationOscillatorOn I J f g φ xA xm xM xC) {W : Set (ℝ × ℝ)} (hW_sub : W ⊆ I ×ˢ J)
    {δW δ₀ mY MY x y : ℝ} (hδW : 0 < δW)
    (hK_sub_W : Metric.cthickening (4 * δW) (singularCycleClosure φ xA xm xM xC) ⊆ W)
    (hxI : x ∈ I) (hy1 : y ≤ φ x) (hy2 : φ x - y ≤ δ₀)
    (hbox : ∀ v, |v - φ x| ≤ δ₀ →
      (x, v) ∈ Metric.cthickening (2 * δW) (singularCycleClosure φ xA xm xM xC) ∧
      -MY ≤ partialY f x v ∧ partialY f x v ≤ -mY) :
    mY * (φ x - y) ≤ f x y ∧ f x y ≤ MY * (φ x - y) := by
  have hseg : ∀ v ∈ Icc y (φ x), v ∈ J ∧ -MY ≤ partialY f x v ∧ partialY f x v ≤ -mY :=
    fun v hv ↦ by
      have hb := hbox v (by rw [abs_of_nonpos (sub_nonpos.mpr hv.2)]; linarith [hv.1])
      exact ⟨(hW_sub (hK_sub_W (Metric.cthickening_mono (by linarith) _ hb.1))).2, hb.2⟩
  have hd : ∀ v ∈ Ioo y (φ x), HasDerivAt (fun t ↦ f x t) (partialY f x v) v := fun v hv ↦ by
    simpa [Function.comp_def, smul_eq_mul] using
      (h.hasFDerivAt_f hxI (hseg v (Ioo_subset_Icc_self hv)).1).comp_hasDerivAt v
        ((hasDerivAt_const v x).prodMk (hasDerivAt_id' v))
  have hc : ContinuousOn (fun t ↦ f x t) (Icc y (φ x)) :=
    h.smooth_f.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
      fun v hv ↦ ⟨hxI, (hseg v hv).1⟩
  have hlo := drift_ge (c := -MY) hy1 hc fun v hv ↦
    ⟨hd v hv, (hseg v (Ioo_subset_Icc_self hv)).2.1⟩
  have hhi := drift_le (c := -mY) hy1 hc fun v hv ↦
    ⟨hd v hv, (hseg v (Ioo_subset_Icc_self hv)).2.2⟩
  rw [h.f_phi_eq_zero hxI] at hlo hhi; exact ⟨by linarith, by linarith⟩

private lemma mul_rpow_two_thirds_of_lt {A δ₀ ε : ℝ} (hA : 0 < A) (hδ₀ : 0 < δ₀) (hε : 0 < ε)
    (hbd : ε ≤ (δ₀ / (2 * A)) ^ ((3 : ℝ) / 2)) : A * ε ^ ((2 : ℝ) / 3) ≤ δ₀ / 2 := by
  have hp : ε ^ ((2 : ℝ) / 3) ≤ δ₀ / (2 * A) :=
    (Real.rpow_le_rpow hε.le hbd (by norm_num)).trans_eq
      (by rw [← Real.rpow_mul (by positivity)]; norm_num)
  exact (mul_le_mul_of_nonneg_left hp hA.le).trans_eq (by field_simp [hA.ne'])

private lemma rpow_inv_nat_le {ε r : ℝ} {n : ℕ} (hn : n ≠ 0) (hε : 0 < ε) (hr : 0 < r)
    (hbd : ε ≤ r ^ n) : ε ^ ((1 : ℝ) / n) ≤ r :=
  (Real.rpow_le_rpow hε.le hbd (by positivity)).trans_eq (by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le, mul_one_div_cancel (Nat.cast_ne_zero.mpr hn),
      Real.rpow_one])

private lemma approach_time_log_eps {T a0 b0 δ ε : ℝ} (hT : 0 ≤ T)
    (ha0 : 0 < a0) (hb0 : 0 < b0) (hδ : 0 < δ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    {u u' : ℝ → ℝ} (hcont : ContinuousOn u (Icc 0 T))
    (hderiv : ∀ t ∈ Ioo 0 T, HasDerivAt u (u' t) t) (h0 : u 0 ≤ δ) (hnn : ∀ t ∈ Icc 0 T, 0 ≤ u t)
    (hdecay : ∀ t ∈ Ioo 0 T, u' t ≤ -(a0 / ε * u t + b0)) :
    T ≤ (1 / a0 * max (Real.log (1 + a0 * δ / b0)) 1) * ε * (1 + Real.log (1 / ε)) := by
  have hlog := approach_time_log_bound hT (div_pos ha0 hε) hb0 hcont hderiv h0 hnn hdecay
  have hK : 0 < a0 * δ / b0 := div_pos (mul_pos ha0 hδ) hb0
  have hlog_nn : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε).mpr hε1)
  have hle : Real.log (1 + a0 * δ / b0 / ε) ≤
      max (Real.log (1 + a0 * δ / b0)) 1 * (1 + Real.log (1 / ε)) := by
    have h1 := Real.log_le_log (by positivity) (by
      have := (one_le_div hε).mpr hε1
      linarith [show (1 + a0 * δ / b0) * (1 / ε) = 1 / ε + a0 * δ / b0 / ε by ring] :
        1 + a0 * δ / b0 / ε ≤ (1 + a0 * δ / b0) * (1 / ε))
    rw [Real.log_mul (by positivity) (by positivity)] at h1
    nlinarith [le_max_left (Real.log (1 + a0 * δ / b0)) 1,
      le_max_right (Real.log (1 + a0 * δ / b0)) 1]
  rw [show 1 / (a0 / ε) = 1 / a0 * ε by field_simp [ha0.ne', hε.ne'],
    show a0 / ε * δ / b0 = a0 * δ / b0 / ε by ring] at hlog
  exact hlog.trans ((mul_le_mul_of_nonneg_left hle
    (mul_pos (div_pos one_pos ha0) hε).le).trans_eq (by ring))

end FlowHelpers

/-! ## 4. Left- and Right-Branch Trapping Channel Traversal -/

section ChannelTraversal

variable {I J : Set ℝ} {f g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {xA xm xM xC : ℝ}

private lemma channel_upper_inward_pos {mY MG c₁ A ε xm xt dphi fval gval : ℝ}
    (hm_y : 0 < mY) (hMg : 0 < MG) (hc₁ : 0 < c₁) (hA : 0 < A)
    (hA_lin : 4 * MG / (c₁ * mY) < A) (hA_quad : Real.sqrt (8 * MG / mY) < A)
    (hε : 0 < ε) (hxt : xt ≤ xm)
    (hfe_ge : mY * A / (xm - xt + ε ^ ((1 : ℝ) / 3)) ≤ fval / ε)
    (hdphi : c₁ * (xm - xt) ≤ -dphi) (hg_ge : -MG ≤ gval) :
    0 < (A * ε / (xm - xt + ε ^ ((1 : ℝ) / 3)) ^ 2 - dphi) * (fval / ε) + gval := by
  set D := xm - xt + ε ^ ((1 : ℝ) / 3)
  have h13 : 0 < ε ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hε _
  have hD : 0 < D := by dsimp [D]; linarith
  have hprod : (A * ε / D ^ 2 + c₁ * (xm - xt)) * (mY * A / D) ≤
      (A * ε / D ^ 2 - dphi) * (fval / ε) :=
    mul_le_mul (by linarith) hfe_ge (by positivity)
      (by linarith [show 0 ≤ A * ε / D ^ 2 by positivity, mul_nonneg hc₁.le (sub_nonneg.mpr hxt)])
  have hsplit : (A * ε / D ^ 2 + c₁ * (xm - xt)) * (mY * A / D) =
      mY * A ^ 2 * (ε / D ^ 3) + c₁ * mY * A * ((xm - xt) / D) := by field_simp [hD.ne']
  rcases le_total (ε ^ ((1 : ℝ) / 3)) (xm - xt) with hA' | hB'
  · have hfrac : (1 : ℝ) / 2 ≤ (xm - xt) / D := by
      rw [div_le_div_iff₀ two_pos hD]; dsimp [D]; linarith
    have hA1 : 4 * MG < c₁ * mY * A := by linarith [(div_lt_iff₀ (mul_pos hc₁ hm_y)).mp hA_lin]
    have hlin : 2 * MG < c₁ * mY * A * ((xm - xt) / D) := by
      nlinarith [mul_pos (mul_pos hc₁ hm_y) hA]
    have hq_nn : 0 ≤ mY * A ^ 2 * (ε / D ^ 3) := by positivity
    linarith
  · have hD3 : D ^ 3 ≤ 8 * ε :=
      (pow_le_pow_left₀ hD.le (by dsimp [D]; linarith : D ≤ 2 * ε ^ ((1 : ℝ) / 3)) 3).trans_eq (by
        rw [mul_pow, ← Real.rpow_natCast (ε ^ ((1 : ℝ) / 3)) 3, ← Real.rpow_mul hε.le]; norm_num)
    have hfrac : (1 : ℝ) / 8 ≤ ε / D ^ 3 := by
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 8) (pow_pos hD 3)]; linarith
    have hA2 : 8 * MG / mY < A ^ 2 := by
      have hsq := Real.mul_self_sqrt (div_nonneg (by linarith : 0 ≤ 8 * MG) hm_y.le)
      linarith [mul_self_lt_mul_self (Real.sqrt_nonneg _) hA_quad, show A * A = A ^ 2 by ring]
    have h1 : 8 * MG < mY * A ^ 2 := by
      rw [mul_comm mY (A ^ 2)]; exact (div_lt_iff₀ hm_y).mp hA2
    have hquad : MG < mY * A ^ 2 * (ε / D ^ 3) := by nlinarith [mul_pos hm_y (sq_pos_of_pos hA)]
    have hl_nn : 0 ≤ c₁ * mY * A * ((xm - xt) / D) :=
      mul_nonneg (by positivity) (div_nonneg (sub_nonneg.mpr hxt) hD.le)
    linarith

private lemma leftChannel_core {h : IsRelaxationOscillatorOn I J f g φ xA xm xM xC}
    {W : Set (ℝ × ℝ)} (hW_sub : W ⊆ I ×ˢ J) {δW δ₀ mY MY mG MG c₁ C₁ ε x_s y_s : ℝ}
    (hδW : 0 < δW) (hδ₀ : 0 < δ₀) (hδ₀_W : δ₀ < δW)
    (hm_y : 0 < mY) (hm_g : 0 < mG) (hMg_ge : mG ≤ MG) (hc₁ : 0 < c₁)
    (hK_sub_W : Metric.cthickening (4 * δW) (singularCycleClosure φ xA xm xM xC) ⊆ W)
    (hI_pad : Set.Icc (xA - 4 * δW) (xC + 4 * δW) ⊆ I)
    (hleft_box_K : ∀ x ∈ Icc (xA - δ₀) (xm + δ₀), ∀ y, |y - φ x| ≤ δ₀ →
      (x, y) ∈ Metric.cthickening (2 * δW) (singularCycleClosure φ xA xm xM xC))
    (hleft_fy : ∀ x ∈ Icc (xA - δ₀) (xm + δ₀), ∀ y, |y - φ x| ≤ δ₀ →
      -MY ≤ partialY f x y ∧ partialY f x y ≤ -mY)
    (hleft_g : ∀ x ∈ Icc (xA - δ₀) (xm + δ₀), ∀ y, |y - φ x| ≤ δ₀ →
      -MG ≤ g x y ∧ g x y ≤ -mG)
    (hleft_dphi : ∀ x ∈ Icc (xA - δ₀) xm,
      c₁ * (xm - x) ≤ -deriv φ x ∧ -deriv φ x ≤ C₁ * (xm - x))
    (hε : 0 < ε)
    (hε_rad : max (4 * MG / (c₁ * mY) + 1) (Real.sqrt (8 * MG / mY) + 1) *
      ε ^ ((2 : ℝ) / 3) ≤ δ₀ / 2)
    {Vtilde : ℝ × ℝ → ℝ × ℝ} {L : ℝ≥0} (hLip : LipschitzWith L Vtilde)
    (hV_eq : IsSolField ε δW f g φ xA xm xM xC Vtilde)
    (hx_s : x_s ∈ Icc (xA - δ₀ / 2) xm) (hw0_nn : 0 ≤ φ x_s - y_s)
    (hw0_lt : φ x_s - y_s <
      channelRadius (max (4 * MG / (c₁ * mY) + 1) (Real.sqrt (8 * MG / mY) + 1)) ε xm x_s) :
    let A := max (4 * MG / (c₁ * mY) + 1) (Real.sqrt (8 * MG / mY) + 1)
    let z := globalSolution Vtilde hLip (x_s, y_s)
    ∃ t_m ≥ 0, t_m ≤ (φ x_s - φ xm + A * ε ^ ((2 : ℝ) / 3)) / mG ∧ (z t_m).1 = xm ∧
      (∀ t ∈ Icc 0 t_m, z t ∈ Metric.cthickening (2 * δW) (singularCycleClosure φ xA xm xM xC) ∧
        (z t).1 ∈ Icc x_s xm ∧ 0 ≤ φ (z t).1 - (z t).2 ∧
        φ (z t).1 - (z t).2 < channelRadius A ε xm (z t).1) ∧
      (∀ t ∈ Ioc 0 t_m, 0 < φ (z t).1 - (z t).2) ∧
      (0 < φ x_s - y_s → ∀ t ∈ Icc 0 t_m, 0 < φ (z t).1 - (z t).2) ∧
      StrictMonoOn (fun t ↦ (z t).1) (Icc 0 t_m) ∧ StrictAntiOn (fun t ↦ (z t).2) (Icc 0 t_m) := by
  intro A z
  have hMg : 0 < MG := lt_of_lt_of_le hm_g hMg_ge
  have hεA : A * ε ^ ((2 : ℝ) / 3) ≤ δ₀ / 2 := hε_rad
  have hA : 0 < A := lt_of_lt_of_le (add_pos (by positivity) one_pos) (le_max_left _ _)
  have hA_lin : 4 * MG / (c₁ * mY) < A := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hA_quad : Real.sqrt (8 * MG / mY) < A := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hsub_I : Icc (xA - δ₀) (xm + δ₀) ⊆ I := fun x hx ↦
    hI_pad ⟨by linarith [hx.1], by linarith [hx.2, h.xm_lt_xM, h.xM_lt_xC]⟩
  have hphi_anti : AntitoneOn φ (Icc (xA - δ₀) xm) :=
    antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (h.continuousOn_phi.mono fun x hx ↦ hsub_I ⟨hx.1, by linarith [hx.2]⟩)
      (fun x hx ↦ (h.differentiableAt_phi (hsub_I ⟨(interior_subset hx).1,
        by linarith [(interior_subset hx).2]⟩)).differentiableWithinAt)
      (fun x hx ↦ by
        rw [interior_Icc] at hx; nlinarith [(hleft_dphi x (Ioo_subset_Icc_self hx)).1, hx.2])
  rcases hx_s.2.eq_or_lt with rfl | hxs_lt
  · refine ⟨0, le_rfl, div_nonneg (by simp only [sub_self, zero_add]; positivity) hm_g.le,
      by simp [z, globalSolution_zero], fun t ht ↦ ?_, fun t ht ↦ by linarith [ht.1, ht.2],
      fun hp t ht ↦ by
        obtain rfl : t = 0 := le_antisymm ht.2 ht.1; simpa [z, globalSolution_zero] using hp,
      fun a ha b hb _ ↦ by linarith [ha.1, ha.2, hb.1, hb.2],
      fun a ha b hb _ ↦ by linarith [ha.1, ha.2, hb.1, hb.2]⟩
    obtain rfl : t = 0 := le_antisymm ht.2 ht.1
    have habs : |y_s - φ x_s| ≤ δ₀ := by
      rw [abs_sub_comm, abs_of_nonneg hw0_nn]; linarith [channelRadius_le hA hε (le_refl x_s)]
    simpa only [z, globalSolution_zero] using
      ⟨hleft_box_K x_s ⟨by linarith [hx_s.1], by linarith⟩ y_s habs, ⟨le_rfl, le_rfl⟩, hw0_nn,
        hw0_lt⟩
  · set K := singularCycleClosure φ xA xm xM xC
    have hphi_ge : φ xm ≤ φ x_s := hphi_anti ⟨by linarith [hx_s.1], hxs_lt.le⟩
      ⟨by linarith [h.xA_lt_xm], le_rfl⟩ hxs_lt.le
    set T_max : ℝ := (φ x_s - φ xm + A * ε ^ ((2 : ℝ) / 3)) / mG + 1
    have hT_pos : 0 < T_max := by
      have := mul_pos hA (Real.rpow_pos_of_pos hε ((2 : ℝ) / 3))
      linarith [div_nonneg (by linarith : 0 ≤ φ x_s - φ xm + A * ε ^ ((2 : ℝ) / 3)) hm_g.le]
    have hz_cont : Continuous z := continuous_globalSolution_apply Vtilde hLip (x_s, y_s)
    have h0x : (z 0).1 ∈ Ioo (xA - δ₀) xm := by
      simp only [z, globalSolution_zero]; exact ⟨by linarith [hx_s.1], hxs_lt⟩
    obtain ⟨tStar, htStar_Ioc, _, hbox_on, htStar_exit⟩ := box_exit_on_Icc
      (ψ₁ := fun q : ℝ × ℝ ↦ |q.2 - φ q.1|) (ψ₂ := fun _ ↦ (1 : ℝ)) (r := δ₀) hT_pos hz_cont
      (fun p hp ↦ (continuousAt_snd.sub ((h.continuousOn_phi.continuousAt (h.open_I.mem_nhds
        (hsub_I ⟨hp.1, by linarith [hp.2]⟩))).comp continuousAt_fst)).abs)
      (fun _ _ ↦ continuousAt_const) (Ioo_subset_Icc_self h0x)
      (by simp only [z, globalSolution_zero]; rw [abs_sub_comm, abs_of_nonneg hw0_nn]
          linarith [channelRadius_le hA hε hxs_lt.le])
      one_pos (nhdsWithin_le_nhds (hz_cont.fst.continuousAt (isOpen_Ioo.mem_nhds h0x)))
    have hx_l : ∀ t ∈ Icc 0 tStar, (z t).1 ∈ Icc (xA - δ₀) (xm + δ₀) := fun t ht ↦
      ⟨(hbox_on t ht).1.1, by linarith [(hbox_on t ht).1.2]⟩
    have hK2_on : ∀ t ∈ Icc 0 tStar, z t ∈ Metric.cthickening (2 * δW) K := fun t ht ↦
      hleft_box_K (z t).1 (hx_l t ht) (z t).2 (hbox_on t ht).2.1
    have hdx_on : ∀ t ∈ Icc 0 tStar, HasDerivAt (fun s ↦ (z s).1) (f (z t).1 (z t).2 / ε) t :=
      fun t ht ↦ (sol_derivs_on hLip hδW hV_eq (hK2_on t ht)).1
    have hdy_on : ∀ t ∈ Icc 0 tStar, HasDerivAt (fun s ↦ (z s).2) (g (z t).1 (z t).2) t :=
      fun t ht ↦ (sol_derivs_on hLip hδW hV_eq (hK2_on t ht)).2
    let w : ℝ → ℝ := fun t ↦ φ (z t).1 - (z t).2
    let w' : ℝ → ℝ := fun t ↦ deriv φ (z t).1 * (f (z t).1 (z t).2 / ε) - g (z t).1 (z t).2
    have hw_deriv : ∀ t ∈ Icc 0 tStar, HasDerivAt w (w' t) t := fun t ht ↦
      ((h.differentiableAt_phi (hsub_I (hx_l t ht))).hasDerivAt.comp t (hdx_on t ht)).fun_sub
        (hdy_on t ht)
    have hw_pos : ∀ t ∈ Ioc 0 tStar, 0 < w t := stay_above_barrier_of_strict_inward htStar_Ioc.1.le
      (fun t ht ↦ (hw_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hw_deriv t (Ioc_subset_Icc_self ht)).hasDerivWithinAt)
      (by simpa [w, z, globalSolution_zero] using hw0_nn)
      (fun h0 ↦ by
        have hg0 := (hleft_g x_s ⟨by linarith [hx_s.1], by linarith⟩ y_s (by
          rw [abs_sub_comm, abs_of_nonneg hw0_nn]; linarith [channelRadius_le hA hε hxs_lt.le])).2
        have hfx0 : f x_s y_s = 0 := by
          rw [show y_s = φ x_s by simp only [w, z, globalSolution_zero] at h0; linarith]
          exact h.f_phi_eq_zero (hsub_I ⟨by linarith [hx_s.1], by linarith⟩)
        exact eventually_gt_right_of_hasDerivAt_pos (hw_deriv 0 ⟨le_rfl, htStar_Ioc.1.le⟩) h0
          (by simp only [w', z, globalSolution_zero, hfx0, zero_div, mul_zero, zero_sub]; linarith))
      fun t ht hwt ↦ by
        have htI := Ioc_subset_Icc_self ht
        have hf0 : f (z t).1 (z t).2 = 0 := by
          rw [show (z t).2 = φ (z t).1 by dsimp [w] at hwt; linarith]
          exact h.f_phi_eq_zero (hsub_I (hx_l t htI))
        have hg_le := (hleft_g (z t).1 (hx_l t htI) (z t).2 (hbox_on t htI).2.1).2
        simp only [w', hf0, zero_div, mul_zero, zero_sub]; linarith
    let hh : ℝ → ℝ := fun t ↦ channelRadius A ε xm (z t).1 - w t
    let hh' : ℝ → ℝ := fun t ↦
      (A * ε / (xm - (z t).1 + ε ^ ((1 : ℝ) / 3)) ^ 2 - deriv φ (z t).1) *
        (f (z t).1 (z t).2 / ε) + g (z t).1 (z t).2
    have hh_deriv : ∀ t ∈ Icc 0 tStar, HasDerivAt hh (hh' t) t := fun t ht ↦ by
      have hsub := ((hasDerivAt_channelRadius (A := A) hε
        (hbox_on t ht).1.2).comp t (hdx_on t ht)).fun_sub (hw_deriv t ht)
      simpa only [hh, Function.comp_apply, show A * ε / (xm - (z t).1 + ε ^ ((1 : ℝ) / 3)) ^ 2 *
        (f (z t).1 (z t).2 / ε) - w' t = hh' t by dsimp only [hh', w']; ring] using hsub
    have hh_pos : ∀ t ∈ Icc 0 tStar, 0 < hh t := stay_pos_of_strict_inward htStar_Ioc.1.le
      (fun t ht ↦ (hh_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hh_deriv t (Ioc_subset_Icc_self ht)).hasDerivWithinAt)
      (by simpa [hh, w, z, globalSolution_zero] using sub_pos.mpr hw0_lt) fun t ht hht ↦ by
        have htI := Ioc_subset_Icc_self ht
        set xt := (z t).1; set yt := (z t).2; set den := xm - xt + ε ^ ((1 : ℝ) / 3)
        have hden : 0 < den := by
          dsimp [den]; linarith [Real.rpow_pos_of_pos hε ((1 : ℝ) / 3), (hbox_on t htI).1.2]
        have hwt_eq : φ xt - yt = A * ε / den := by
          have : φ xt - yt = channelRadius A ε xm xt := by dsimp [hh, w] at hht; linarith
          rw [this, channelRadius_apply]
        have hf_ge := (f_below_of_box h hW_sub hδW hK_sub_W (x := xt) (y := yt)
          (hsub_I (hx_l t htI)) (by linarith [div_pos (mul_pos hA hε) hden])
          (by have := channelRadius_le hA hε (hbox_on t htI).1.2; dsimp [hh, w] at hht; linarith)
          fun v hv ↦ ⟨hleft_box_K xt (hx_l t htI) v hv, hleft_fy xt (hx_l t htI) v hv⟩).1
        have hfe_ge : mY * A / den ≤ f xt yt / ε := by
          rw [div_le_div_iff₀ hden hε]
          exact (div_le_iff₀ hden).mp ((show mY * A * ε / den = mY * (φ xt - yt) by
            rw [hwt_eq]; ring).symm ▸ hf_ge)
        exact channel_upper_inward_pos hm_y hMg hc₁ hA hA_lin hA_quad hε (hbox_on t htI).1.2
          hfe_ge (hleft_dphi xt (hbox_on t htI).1).1
          (hleft_g xt (hx_l t htI) yt (hbox_on t htI).2.1).1
    have hx_mono : StrictMonoOn (fun t ↦ (z t).1) (Icc 0 tStar) :=
      strictMonoOn_of_deriv_pos (convex_Icc 0 tStar) hz_cont.fst.continuousOn fun t ht ↦ by
        rw [interior_Icc] at ht; have htI := Ioo_subset_Icc_self ht; rw [(hdx_on t htI).deriv]
        have hht := hh_pos t htI; have hwt := hw_pos t ⟨ht.1, ht.2.le⟩
        have hrad := channelRadius_le hA hε (hbox_on t htI).1.2
        have hf := (f_below_of_box h hW_sub hδW hK_sub_W (hsub_I (hx_l t htI))
          (by dsimp [w] at hwt; linarith) (by dsimp [hh, w] at hht; linarith)
          fun v hv ↦ ⟨hleft_box_K (z t).1 (hx_l t htI) v hv,
            hleft_fy (z t).1 (hx_l t htI) v hv⟩).1
        exact div_pos (lt_of_lt_of_le (mul_pos hm_y hwt) hf) hε
    have hy_anti : StrictAntiOn (fun t ↦ (z t).2) (Icc 0 tStar) :=
      strictAntiOn_of_deriv_neg (convex_Icc 0 tStar) hz_cont.snd.continuousOn fun t ht ↦ by
        rw [interior_Icc] at ht; have htI := Ioo_subset_Icc_self ht; rw [(hdy_on t htI).deriv]
        linarith [(hleft_g (z t).1 (hx_l t htI) (z t).2 (hbox_on t htI).2.1).2]
    have htM : tStar ∈ Icc 0 tStar := ⟨htStar_Ioc.1.le, le_rfl⟩
    have hy_drop : (z tStar).2 ≤ y_s - mG * tStar := by
      have hle := drift_le (c := -mG) htStar_Ioc.1.le hz_cont.snd.continuousOn fun t ht ↦
        ⟨hdy_on t (Ioo_subset_Icc_self ht), (hleft_g (z t).1 (hx_l t (Ioo_subset_Icc_self ht))
          (z t).2 (hbox_on t (Ioo_subset_Icc_self ht)).2.1).2⟩
      simp only [z, globalSolution_zero, sub_zero] at hle; linarith
    have htStar_le : tStar ≤ (φ x_s - φ xm + A * ε ^ ((2 : ℝ) / 3)) / mG := by
      have hphi_tStar := hphi_anti (hbox_on tStar htM).1 ⟨by linarith [h.xA_lt_xm], le_rfl⟩
        (hbox_on tStar htM).1.2
      have hrad := channelRadius_le hA hε (hbox_on tStar htM).1.2
      have hht := hh_pos tStar htM; rw [le_div_iff₀ hm_g]; dsimp [hh, w] at hht; linarith
    have hxtStar_eq : (z tStar).1 = xm := by
      have hx_ge : x_s ≤ (z tStar).1 := by
        simpa [z, globalSolution_zero] using
          hx_mono.monotoneOn ⟨le_rfl, htStar_Ioc.1.le⟩ htM htStar_Ioc.1.le
      have hwt := hw_pos tStar ⟨htStar_Ioc.1, le_rfl⟩
      have hht := hh_pos tStar htM; have hrad := channelRadius_le hA hε (hbox_on tStar htM).1.2
      have habs : |(z tStar).2 - φ (z tStar).1| < δ₀ := by
        rw [abs_sub_comm, abs_of_pos hwt]; dsimp [hh, w] at hht; linarith
      refine le_antisymm (hbox_on tStar htM).1.2 ?_
      by_contra! hlt; exact htStar_exit (by linarith) ⟨⟨by linarith [hx_s.1], hlt⟩, habs, one_pos⟩
    refine ⟨tStar, htStar_Ioc.1.le, htStar_le, hxtStar_eq, fun t ht ↦ ?_, hw_pos,
      fun hp t ht ↦ ht.1.eq_or_lt.elim
        (fun e ↦ by rw [← e]; simpa [z, globalSolution_zero] using hp)
        (fun hlt ↦ hw_pos t ⟨hlt, ht.2⟩),
      hx_mono, hy_anti⟩
    have hx_ge : x_s ≤ (z t).1 := by
      simpa [z, globalSolution_zero] using hx_mono.monotoneOn ⟨le_rfl, htStar_Ioc.1.le⟩ ht ht.1
    have hw_nn : 0 ≤ w t := ht.1.eq_or_lt.elim
      (fun e ↦ by rw [← e]; simpa [w, z, globalSolution_zero] using hw0_nn)
      (fun hlt ↦ (hw_pos t ⟨hlt, ht.2⟩).le)
    exact ⟨hK2_on t ht, ⟨hx_ge, (hbox_on t ht).1.2⟩, hw_nn, sub_pos.mp (hh_pos t ht)⟩

/-- **Left-branch trapping channel traversal**: for sufficiently small `ε > 0`, any trajectory
starting below the left attracting branch inside the rational trapping channel stays inside the
channel and hits the fold line `x = xm` in time at most `(φ x_s - φ xm + A ε^(2/3)) / mG` with
strictly increasing `x` and strictly decreasing `y`. -/
theorem leftChannel_traverse {h : IsRelaxationOscillatorOn I J f g φ xA xm xM xC} {W : Set (ℝ × ℝ)}
    (S : OneSidedBounds h W) (hW_sub : W ⊆ I ×ˢ J) :
    let A := S.channelConst
    ∃ ε₁ > 0, ∀ ε ∈ Set.Ioo 0 ε₁,
      ∀ {Vtilde : ℝ × ℝ → ℝ × ℝ} {L : ℝ≥0} (hLip : LipschitzWith L Vtilde),
        (∀ p ∈ Metric.cthickening (3 * S.δW) (singularCycleClosure φ xA xm xM xC),
          Vtilde p = slowFastField ε f g p) →
        ∀ {x_s y_s : ℝ}, x_s ∈ Set.Icc (xA - S.δ₀ / 2) xm →
          0 ≤ φ x_s - y_s → φ x_s - y_s < channelRadius A ε xm x_s →
          let z : ℝ → ℝ × ℝ := globalSolution Vtilde hLip (x_s, y_s)
          ∃ t_m ≥ 0,
            t_m ≤ (φ x_s - φ xm + A * ε ^ ((2 : ℝ) / 3)) / S.mG ∧
            (z t_m).1 = xm ∧
            (∀ t ∈ Set.Icc 0 t_m,
              z t ∈ Metric.cthickening (2 * S.δW) (singularCycleClosure φ xA xm xM xC) ∧
              (z t).1 ∈ Set.Icc x_s xm ∧
              0 ≤ φ (z t).1 - (z t).2 ∧
              φ (z t).1 - (z t).2 < channelRadius A ε xm (z t).1) ∧
            (∀ t ∈ Set.Ioc 0 t_m, 0 < φ (z t).1 - (z t).2) ∧
            (0 < φ x_s - y_s → ∀ t ∈ Set.Icc 0 t_m, 0 < φ (z t).1 - (z t).2) ∧
            StrictMonoOn (fun t ↦ (z t).1) (Set.Icc 0 t_m) ∧
            StrictAntiOn (fun t ↦ (z t).2) (Set.Icc 0 t_m) := by
  intro A; have hA : 0 < A := S.channelConst_pos
  set ε₁ : ℝ := (S.δ₀ / (2 * A)) ^ ((3 : ℝ) / 2)
  refine ⟨ε₁, Real.rpow_pos_of_pos (div_pos S.hδ₀_pos (mul_pos two_pos hA)) _,
    fun ε hε Vtilde L hLip hV_eq x_s y_s hx_s hw0_nn hw0_lt ↦
      leftChannel_core (h := h) hW_sub S.hδW_pos S.hδ₀_pos (S.hδ₀_lt.trans_le (min_le_left _ _))
        S.hm_y S.hm_g S.hMg S.hc₁ S.hK_sub_W S.hI_pad S.hleft_box_K S.hleft_fy S.hleft_g
        S.hleft_dphi hε.1 (mul_rpow_two_thirds_of_lt hA S.hδ₀_pos hε.1 hε.2.le)
        hLip hV_eq hx_s hw0_nn hw0_lt⟩

/-- **One-sided right-branch trapping channel traversal**: given `OneSidedBounds` and an explicit
channel-width bound `S.channelConst * ε ^ (2 / 3) ≤ S.δ₀ / 2`, any trajectory starting above the
right attracting branch inside the reflected trapping channel traverses monotonically to `x = xM`.
-/
theorem OneSidedBounds.rightChannel_traverse_of_le
    {h : IsRelaxationOscillatorOn I J f g φ xA xm xM xC} {W : Set (ℝ × ℝ)}
    (S : OneSidedBounds h W) (hW_sub : W ⊆ I ×ˢ J) {ε : ℝ} (hε : 0 < ε)
    (hε_rad : S.channelConst * ε ^ ((2 : ℝ) / 3) ≤ S.δ₀ / 2)
    {Vtilde : ℝ × ℝ → ℝ × ℝ} {L : ℝ≥0} (hLip : LipschitzWith L Vtilde)
    (hV_eq : ∀ p ∈ Metric.cthickening (3 * S.δW) (singularCycleClosure φ xA xm xM xC),
      Vtilde p = slowFastField ε f g p)
    {x_s y_s : ℝ} (hx_s : x_s ∈ Set.Icc xM (xC + S.δ₀ / 2))
    (hw0_nn : 0 ≤ y_s - φ x_s)
    (hw0_lt : y_s - φ x_s < channelRadius S.channelConst ε (-xM) (-x_s)) :
    let A := S.channelConst
    let z : ℝ → ℝ × ℝ := globalSolution Vtilde hLip (x_s, y_s)
    ∃ t_M ≥ 0,
      t_M ≤ (φ xM - φ x_s + A * ε ^ ((2 : ℝ) / 3)) / S.mG ∧ (z t_M).1 = xM ∧
      (∀ t ∈ Set.Icc 0 t_M,
        z t ∈ Metric.cthickening (2 * S.δW) (singularCycleClosure φ xA xm xM xC) ∧
        (z t).1 ∈ Set.Icc xM x_s ∧ 0 ≤ (z t).2 - φ (z t).1 ∧
        (z t).2 - φ (z t).1 < channelRadius A ε (-xM) (-(z t).1)) ∧
      (∀ t ∈ Set.Ioc 0 t_M, 0 < (z t).2 - φ (z t).1) ∧
      (0 < y_s - φ x_s → ∀ t ∈ Set.Icc 0 t_M, 0 < (z t).2 - φ (z t).1) ∧
      StrictAntiOn (fun t ↦ (z t).1) (Set.Icc 0 t_M) ∧
      StrictMonoOn (fun t ↦ (z t).2) (Set.Icc 0 t_M) := by
  intro A z; let Vref : ℝ × ℝ → ℝ × ℝ := fun q ↦ -Vtilde (-q)
  have hLipRef : LipschitzWith L Vref := lipschitzWith_reflect hLip
  have href : ∀ t, globalSolution Vref hLipRef (-x_s, -y_s) t = -z t :=
    fun t ↦ globalSolution_reflect hLip hLipRef (fun _ ↦ rfl) (x_s, y_s) t
  obtain ⟨t_M, ht_M, ht_le, hxM, hinv, hpos_Ioc, hpos_Icc, hmono, hanti⟩ :=
    leftChannel_core (h := (IsRelaxationOscillatorOn.reflect h)) (W := Neg.neg ⁻¹' W)
      (fun _ hp ↦ ⟨(hW_sub hp).1, (hW_sub hp).2⟩)
      S.hδW_pos S.hδ₀_pos (S.hδ₀_lt.trans_le (min_le_left _ _)) S.hm_y S.hm_g S.hMg S.hc₁
      (by rw [singularCycleClosure_reflect, cthickening_preimage_neg']
          exact fun _ hp ↦ S.hK_sub_W hp)
      (fun _ hx ↦ S.hI_pad ⟨by linarith [hx.2], by linarith [hx.1]⟩)
      (fun x hx y hy ↦ by
        rw [singularCycleClosure_reflect, cthickening_preimage_neg']
        exact S.hright_box_K (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ (-y)
          (by rwa [abs_neg_sub_phi_neg]))
      (fun x hx y hy ↦ by
        rw [partialY_reflect']; exact S.hright_fy (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ (-y)
          (by rwa [abs_neg_sub_phi_neg]))
      (fun x hx y hy ↦ by
        have hb := S.hright_g (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ (-y)
          (by rwa [abs_neg_sub_phi_neg]); exact ⟨by linarith [hb.2], by linarith [hb.1]⟩)
      (fun x hx ↦ by
        rw [deriv_neg_comp_neg', show -xM - x = -x - xM by ring]
        exact S.hright_dphi (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩)
      hε (by rw [OneSidedBounds.channelConst_def] at hε_rad; exact hε_rad)
      hLipRef (reflect_field_eq hV_eq) (x_s := -x_s) (y_s := -y_s)
      ⟨by linarith [hx_s.2], by linarith [hx_s.1]⟩ (by simp only [neg_neg]; linarith)
      (by rw [S.channelConst_def] at hw0_lt; simp only [neg_neg]; linarith)
  simp only [href, singularCycleClosure_reflect, cthickening_preimage_neg', mem_preimage,
    Prod.fst_neg, Prod.snd_neg, neg_neg] at ht_le hxM hinv hpos_Ioc hpos_Icc
  rw [show -φ x_s - -φ xM = φ xM - φ x_s by ring] at ht_le
  refine ⟨t_M, ht_M, by dsimp [A]; rw [S.channelConst_def]; exact ht_le, by linarith,
    fun t ht ↦ ?_, fun t ht ↦ by linarith [hpos_Ioc t ht],
    fun h0 t ht ↦ by linarith [hpos_Icc (by linarith) t ht],
    fun a ha b hb hab ↦ by
      have h1 := hmono ha hb hab; dsimp only at h1; rw [href a, href b] at h1
      simp only [Prod.fst_neg] at h1; linarith,
    fun a ha b hb hab ↦ by
      have h1 := hanti ha hb hab; dsimp only at h1; rw [href a, href b] at h1
      simp only [Prod.snd_neg] at h1; linarith⟩
  have hi := hinv t ht
  exact ⟨hi.1, ⟨by linarith [hi.2.1.2], by linarith [hi.2.1.1]⟩,
    by linarith [hi.2.2.1], by dsimp [A]; rw [S.channelConst_def]; linarith [hi.2.2.2]⟩

/-- **Right-branch trapping channel traversal**: reflected counterpart of
`PaperLib.ODE.leftChannel_traverse`
along the upper-right attracting branch ending at `xM`, using the same canonical constant
`A := B.toLeftOneSided.channelConst`. -/
theorem rightChannel_traverse {h : IsRelaxationOscillatorOn I J f g φ xA xm xM xC}
    {W : Set (ℝ × ℝ)} (B : RelaxationBounds h W) (hW_sub : W ⊆ I ×ˢ J) :
    let A := B.toLeftOneSided.channelConst
    ∃ ε₁ > 0, ∀ ε ∈ Set.Ioo 0 ε₁,
      ∀ {Vtilde : ℝ × ℝ → ℝ × ℝ} {L : ℝ≥0} (hLip : LipschitzWith L Vtilde),
        (∀ p ∈ Metric.cthickening (3 * B.δW) (singularCycleClosure φ xA xm xM xC),
          Vtilde p = slowFastField ε f g p) →
        ∀ {x_s y_s : ℝ}, x_s ∈ Set.Icc xM (xC + B.δ₀ / 2) →
          0 ≤ y_s - φ x_s → y_s - φ x_s < channelRadius A ε (-xM) (-x_s) →
          let z : ℝ → ℝ × ℝ := globalSolution Vtilde hLip (x_s, y_s)
          ∃ t_M ≥ 0,
            t_M ≤ (φ xM - φ x_s + A * ε ^ ((2 : ℝ) / 3)) / B.mG ∧ (z t_M).1 = xM ∧
            (∀ t ∈ Set.Icc 0 t_M,
              z t ∈ Metric.cthickening (2 * B.δW) (singularCycleClosure φ xA xm xM xC) ∧
              (z t).1 ∈ Set.Icc xM x_s ∧ 0 ≤ (z t).2 - φ (z t).1 ∧
              (z t).2 - φ (z t).1 < channelRadius A ε (-xM) (-(z t).1)) ∧
            (∀ t ∈ Set.Ioc 0 t_M, 0 < (z t).2 - φ (z t).1) ∧
            (0 < y_s - φ x_s → ∀ t ∈ Set.Icc 0 t_M, 0 < (z t).2 - φ (z t).1) ∧
            StrictAntiOn (fun t ↦ (z t).1) (Set.Icc 0 t_M) ∧
            StrictMonoOn (fun t ↦ (z t).2) (Set.Icc 0 t_M) := by
  intro A; have hA : 0 < A := B.toLeftOneSided.channelConst_pos
  set ε₁ : ℝ := (B.δ₀ / (2 * A)) ^ ((3 : ℝ) / 2)
  refine ⟨ε₁, Real.rpow_pos_of_pos (div_pos B.hδ₀_pos (mul_pos two_pos hA)) _,
    fun ε hε Vtilde L hLip hV_eq x_s y_s hx_s hw0_nn hw0_lt ↦
      B.toLeftOneSided.rightChannel_traverse_of_le hW_sub hε.1
        (mul_rpow_two_thirds_of_lt hA B.hδ₀_pos hε.1 hε.2.le) hLip hV_eq hx_s hw0_nn hw0_lt⟩

end ChannelTraversal

/-! ## 5. Section Approach to the Left Trapping Channel -/

section SectionApproach

variable {I J : Set ℝ} {f g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {xA xm xM xC : ℝ}
  {h : IsRelaxationOscillatorOn I J f g φ xA xm xM xC} {W : Set (ℝ × ℝ)}
  {Vtilde : ℝ × ℝ → ℝ × ℝ} {L : ℝ≥0}

private lemma section_below_decay_bound {mY MG c₁ A ε xA xm x0 xt wt dphi fval gval : ℝ}
    (hm_y : 0 < mY) (hc₁ : 0 < c₁) (hA_pos : 0 < A) (hA_lin : 4 * MG < c₁ * mY * A)
    (hε_pos : 0 < ε) (hε1 : ε ≤ 1) (hxm0 : 0 < xm - x0) (hxA : xA ≤ xt)
    (hxt_le : xt ≤ x0 + (xm - x0) / 4) (hε_13 : ε ^ ((1 : ℝ) / 3) ≤ 3 * (xm - x0) / 4)
    (hw_ge : (3 / 4 : ℝ) * channelRadius A ε xm xt ≤ wt)
    (hf_ge : mY * wt ≤ fval) (hdphi : c₁ * (xm - xt) ≤ -dphi) (hg_ge : -MG ≤ gval) :
    dphi * (fval / ε) - gval ≤
      -(c₁ * (3 * (xm - x0) / 4) * mY / (6 * ε) * wt +
        c₁ * (3 * (xm - x0) / 4) * mY * ((3 / 4 : ℝ) * A / (xm - xA + 1)) / 6) := by
  set c_sec := c₁ * (3 * (xm - x0) / 4); set b₀ := (3 / 4 : ℝ) * A / (xm - xA + 1)
  have hc_sec : 0 < c_sec := mul_pos hc₁ (by positivity)
  have hxm_ge : 3 * (xm - x0) / 4 ≤ xm - xt := by linarith
  have hxt_xm : xt ≤ xm := by linarith
  have hD_pos : 0 < xm - xt + ε ^ ((1 : ℝ) / 3) := by
    linarith [Real.rpow_pos_of_pos hε_pos ((1 : ℝ) / 3)]
  have hwt_nn : 0 ≤ wt := by linarith [channelRadius_pos hA_pos hε_pos hxt_xm]
  have hterm_ge : c₁ * (xm - xt) * (mY * wt / ε) ≤ -dphi * (fval / ε) :=
    mul_le_mul hdphi (div_le_div_of_nonneg_right hf_ge hε_pos.le) (by positivity) (by nlinarith)
  have hfrac : (1 : ℝ) / 2 ≤ (xm - xt) / (xm - xt + ε ^ ((1 : ℝ) / 3)) := by
    rw [div_le_div_iff₀ two_pos hD_pos]; linarith
  have hbig : (3 / 2 : ℝ) * MG < c₁ * (xm - xt) * (mY * wt / ε) := by
    have h1 : (3 / 4 : ℝ) * (A * ε / (xm - xt + ε ^ ((1 : ℝ) / 3))) ≤ wt := by
      simpa [channelRadius_apply] using hw_ge
    have h2 := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hm_y.le) hε_pos.le)
      (mul_nonneg hc₁.le (sub_nonneg.mpr hxt_xm))
    rw [show c₁ * (xm - xt) * (mY * ((3 / 4) * (A * ε / (xm - xt + ε ^ ((1 : ℝ) / 3)))) / ε) =
        (3 / 4) * (c₁ * mY * A) * ((xm - xt) / (xm - xt + ε ^ ((1 : ℝ) / 3))) by
      field_simp [hε_pos.ne', hD_pos.ne']] at h2
    nlinarith [mul_pos (mul_pos hc₁ hm_y) hA_pos]
  have h13 : (1 / 3 : ℝ) * (c_sec * (mY * wt / ε)) ≤
      (1 / 3) * (c₁ * (xm - xt) * (mY * wt / ε)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxm_ge hc₁.le)
      (by positivity)) (by norm_num)
  have hwb0 : b₀ * ε ≤ wt := by
    have hden_le : xm - xt + ε ^ ((1 : ℝ) / 3) ≤ xm - xA + 1 := by
      linarith [Real.rpow_le_one hε_pos.le hε1 (by norm_num : (0 : ℝ) ≤ 1 / 3)]
    have hr_ge : A * ε / (xm - xA + 1) ≤ channelRadius A ε xm xt := by
      rw [channelRadius_apply]; exact div_le_div_of_nonneg_left (by positivity) hD_pos hden_le
    linarith [show b₀ * ε = (3 / 4) * (A * ε / (xm - xA + 1)) by dsimp [b₀]; ring]
  have hsplit : c_sec * mY / (6 * ε) * wt + c_sec * mY * b₀ / 6 ≤
      (1 / 3 : ℝ) * (c_sec * (mY * wt / ε)) := by
    have h1 := mul_le_mul_of_nonneg_left hwb0 (by positivity : 0 ≤ c_sec * mY / (6 * ε))
    linarith [show c_sec * mY / (6 * ε) * (b₀ * ε) = c_sec * mY * b₀ / 6 by
        field_simp [hε_pos.ne'],
      show (1 / 3 : ℝ) * (c_sec * (mY * wt / ε)) = 2 * (c_sec * mY / (6 * ε) * wt) by ring]
  linarith

private lemma section_approach_below (B : RelaxationBounds h W) (hW_sub : W ⊆ I ×ˢ J)
    {δ_S ε C_log1 x : ℝ} (hδS_pos : 0 < δ_S)
    (hδS_le : δ_S ≤ min (B.δ₀ / 4) (min ((xm - B.x₀) / 8) ((B.x₀ - xA) / 8)))
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hε_13 : ε ^ ((1 : ℝ) / 3) ≤ 3 * (xm - B.x₀) / 4)
    (hClog1 : (6 / (B.c₁ * (3 * (xm - B.x₀) / 4) * B.mY)) *
      max (Real.log (1 + B.δ₀ / (4 * ((3 / 4) * B.toLeftOneSided.channelConst / (xm - xA + 1))))) 1
      ≤ C_log1)
    (hε_x : (B.MG / (B.c₁ * (3 * (xm - B.x₀) / 4))) *
      (C_log1 * ε * (1 + Real.log (1 / ε))) < (xm - B.x₀) / 4)
    (hLip : LipschitzWith L Vtilde) (hV_eq : IsSolField ε B.δW f g φ xA xm xM xC Vtilde)
    (hx : x ∈ Icc (B.x₀ - δ_S) B.x₀)
    (hw0_ge : channelRadius B.toLeftOneSided.channelConst ε xm x ≤ φ x - B.y₀)
    (hw0_le : φ x - B.y₀ ≤ B.δ₀ / 4) :
    let A := B.toLeftOneSided.channelConst
    let z := globalSolution Vtilde hLip (x, B.y₀)
    ∃ t_ent ≥ 0, t_ent ≤ C_log1 * ε * (1 + Real.log (1 / ε)) ∧
      (∀ t ∈ Icc 0 t_ent,
        z t ∈ Metric.cthickening (2 * B.δW) (singularCycleClosure φ xA xm xM xC) ∧
        (z t).1 ∈ Icc (B.x₀ - δ_S) (B.x₀ + (xm - B.x₀) / 4) ∧
        |(z t).2 - φ (z t).1| ≤ B.δ₀ / 2) ∧
      (∀ t ∈ Ioc 0 t_ent, (z t).2 < B.y₀) ∧ 0 ≤ φ (z t_ent).1 - (z t_ent).2 ∧
      φ (z t_ent).1 - (z t_ent).2 < channelRadius A ε xm (z t_ent).1 := by
  intro A z
  have hA := B.toLeftOneSided.channelConst_pos; have hc₁ := B.hc₁; have hmy := B.hm_y
  have hmg := B.hm_g; have hδ₀ := B.hδ₀_pos; have hMg : 0 < B.MG := lt_of_lt_of_le hmg B.hMg
  have hxm0 : 0 < xm - B.x₀ := sub_pos.mpr B.hx₀.2; have hδS_b :=
    hδS_le; simp only [le_min_iff] at hδS_b
  set c_sec := B.c₁ * (3 * (xm - B.x₀) / 4); have hc_sec : 0 < c_sec := by positivity
  set b₀ := (3 / 4 : ℝ) * A / (xm - xA + 1); have hb₀ : 0 < b₀ :=
    div_pos (by positivity) (by linarith [h.xA_lt_xm])
  set xR := B.x₀ + (xm - B.x₀) / 4; set K := singularCycleClosure φ xA xm xM xC
  have hsub_left : Icc (B.x₀ - δ_S) xR ⊆ Icc (xA - B.δ₀) xm := fun u hu ↦
    ⟨by linarith [hu.1, hδS_b.2.2], by dsimp [xR] at hu; linarith [hu.2]⟩
  have hsub_I : Icc (B.x₀ - δ_S) xR ⊆ I := fun u hu ↦ B.hI_pad
    ⟨by linarith [hu.1, B.hδW_pos, hδS_b.2.2], by dsimp [xR] at hu; linarith [hu.2, h.xm_lt_xM,
      h.xM_lt_xC, B.hδW_pos]⟩
  have hlog_nn : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε).mpr hε1)
  have hClog1_pos : 0 < C_log1 :=
    lt_of_lt_of_le (mul_pos (div_pos (by norm_num) (mul_pos hc_sec hmy))
    (lt_of_lt_of_le one_pos (le_max_right _ _))) hClog1
  set T_bd := C_log1 * ε * (1 + Real.log (1 / ε))
  have hz_cont : Continuous z := continuous_globalSolution_apply Vtilde hLip (x, B.y₀)
  have hz0x : (z 0).1 = x := by simp [z, globalSolution_zero]
  have hz0y : (z 0).2 = B.y₀ := by simp [z, globalSolution_zero]
  have h0_rpos : 0 < channelRadius A ε xm x := channelRadius_pos hA hε (by linarith [hx.2])
  have hx_l0 : x ∈ Icc (xA - B.δ₀) (xm + B.δ₀) :=
    ⟨by linarith [hx.1, hδS_b.2.2], by linarith [hx.2]⟩
  have hdx0 : HasDerivAt (fun s ↦ (z s).1) (f x B.y₀ / ε) 0 := by
    have hK2 := B.hleft_box_K x hx_l0 B.y₀
      (by rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith)
    simpa [z, globalSolution_zero] using (sol_derivs_on hLip B.hδW_pos hV_eq (t := 0)
      (by simpa [globalSolution_zero] using hK2)).1
  have hf0 : 0 < f x B.y₀ / ε := div_pos (lt_of_lt_of_le (mul_pos hmy (by linarith))
    (B.f_ge_of_left_below hW_sub hx_l0 (by linarith) (by linarith)).1) hε
  obtain ⟨tStar, htStar_Ioc, _, hbox_on, htStar_exit⟩ := box_exit_on_Icc
    (ψ₁ := fun p : ℝ × ℝ ↦ |p.2 - φ p.1|)
    (ψ₂ := fun p : ℝ × ℝ ↦ φ p.1 - p.2 - (3 / 4 : ℝ) * channelRadius A ε xm p.1)
    (r := B.δ₀ / 2) (by nlinarith [mul_pos hClog1_pos hε] : (0 : ℝ) < T_bd + 1) hz_cont
    (fun p hp ↦ (continuousAt_snd.sub ((h.continuousOn_phi.continuousAt (h.open_I.mem_nhds
      (hsub_I hp))).comp continuousAt_fst)).abs)
    (fun p hp ↦ (((h.continuousOn_phi.continuousAt (h.open_I.mem_nhds (hsub_I hp))).comp
      continuousAt_fst).sub continuousAt_snd).sub (continuousAt_const.mul
        ((hasDerivAt_channelRadius (A := A) hε (hsub_left hp).2).continuousAt.comp
          continuousAt_fst)))
    (by rw [hz0x]; exact ⟨hx.1, by dsimp [xR]; linarith [hx.2]⟩)
    (show |(z 0).2 - φ (z 0).1| < B.δ₀ / 2 by
      rw [hz0x, hz0y, abs_sub_comm, abs_of_nonneg (by linarith)]; linarith)
    (show 0 < φ (z 0).1 - (z 0).2 - (3 / 4 : ℝ) * channelRadius A ε xm (z 0).1 by
      rw [hz0x, hz0y]; linarith)
    (by
      filter_upwards [hx.1.eq_or_lt.elim
          (fun e ↦ eventually_gt_right_of_hasDerivAt_pos hdx0 (by rw [hz0x, ← e]) hf0)
          (fun hgt ↦ nhdsWithin_le_nhds (hz_cont.fst.continuousAt
            (Ioi_mem_nhds (by rw [hz0x]; exact hgt)))),
        nhdsWithin_le_nhds (hz_cont.fst.continuousAt (Iio_mem_nhds
          (show (z 0).1 < xR by rw [hz0x]; dsimp [xR]; linarith [hx.2])))] with t h1 h2 using
        ⟨h1, h2⟩)
  have hx_l : ∀ t ∈ Icc 0 tStar, (z t).1 ∈ Icc (xA - B.δ₀) (xm + B.δ₀) := fun t ht ↦
    ⟨(hsub_left (hbox_on t ht).1).1, by linarith [(hsub_left (hbox_on t ht).1).2]⟩
  have hK2_on : ∀ t ∈ Icc 0 tStar, z t ∈ Metric.cthickening (2 * B.δW) K := fun t ht ↦
    B.hleft_box_K (z t).1 (hx_l t ht) (z t).2 (by linarith [(hbox_on t ht).2.1])
  have hdx_on : ∀ t ∈ Icc 0 tStar, HasDerivAt (fun s ↦ (z s).1) (f (z t).1 (z t).2 / ε) t :=
    fun t ht ↦ (sol_derivs_on hLip B.hδW_pos hV_eq (hK2_on t ht)).1
  have hdy_on : ∀ t ∈ Icc 0 tStar, HasDerivAt (fun s ↦ (z s).2) (g (z t).1 (z t).2) t :=
    fun t ht ↦ (sol_derivs_on hLip B.hδW_pos hV_eq (hK2_on t ht)).2
  let w : ℝ → ℝ := fun t ↦ φ (z t).1 - (z t).2
  have hw_deriv : ∀ t ∈ Icc 0 tStar,
      HasDerivAt w (deriv φ (z t).1 * (f (z t).1 (z t).2 / ε) - g (z t).1 (z t).2) t :=
    fun t ht ↦
      ((h.differentiableAt_phi (hsub_I (hbox_on t ht).1)).hasDerivAt.comp t (hdx_on t ht)).fun_sub
        (hdy_on t ht)
  have hA_lin : 4 * B.MG < B.c₁ * B.mY * A := by
    have h1 : 4 * B.MG / (B.c₁ * B.mY) < A := by
      dsimp [A]; rw [B.toLeftOneSided.channelConst_def]; dsimp [RelaxationBounds.toLeftOneSided]
      exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
    linarith [(div_lt_iff₀ (mul_pos hc₁ hmy)).mp h1]
  have hw_decay : ∀ t ∈ Icc 0 tStar,
      deriv φ (z t).1 * (f (z t).1 (z t).2 / ε) - g (z t).1 (z t).2 ≤
      -(c_sec * B.mY / 6 / ε * w t + c_sec * B.mY * b₀ / 6) := fun t ht ↦ by
    have hwt_nn : 0 ≤ w t := by
      linarith [(hbox_on t ht).2.2, channelRadius_pos hA hε (hsub_left (hbox_on t ht).1).2]
    have hd := section_below_decay_bound (xA := xA) (wt := w t) hmy hc₁ hA hA_lin hε hε1 hxm0
      (by linarith [(hbox_on t ht).1.1, hδS_b.2.2]) (hbox_on t ht).1.2 hε_13
      (by linarith [(hbox_on t ht).2.2])
      (B.f_ge_of_left_below hW_sub (hx_l t ht) (by dsimp [w] at hwt_nn; linarith)
        (by linarith [(abs_le.mp (hbox_on t ht).2.1).1])).1
      (B.hleft_dphi (z t).1 (hsub_left (hbox_on t ht).1)).1
      (B.hleft_g (z t).1 (hx_l t ht) (z t).2 (by linarith [(hbox_on t ht).2.1])).1
    have heq : c_sec * B.mY / (6 * ε) * w t = c_sec * B.mY / 6 / ε * w t := by ring
    dsimp [c_sec, b₀] at heq ⊢; linarith
  have htStar_le : tStar ≤ T_bd := by
    have hlog := approach_time_log_eps (a0 := c_sec * B.mY / 6) (b0 := c_sec * B.mY * b₀ / 6)
      (δ := B.δ₀ / 4) htStar_Ioc.1.le (by positivity) (by positivity) (by positivity) hε hε1
      (fun t ht ↦ (hw_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ hw_deriv t (Ioo_subset_Icc_self ht))
      (by simpa [w, z, globalSolution_zero] using hw0_le)
      (fun t ht ↦ by linarith [(hbox_on t ht).2.2,
        channelRadius_pos hA hε (hsub_left (hbox_on t ht).1).2])
      fun t ht ↦ hw_decay t (Ioo_subset_Icc_self ht)
    rw [show 1 / (c_sec * B.mY / 6) = 6 / (c_sec * B.mY) by field_simp [hc_sec.ne', hmy.ne'],
      show c_sec * B.mY / 6 * (B.δ₀ / 4) / (c_sec * B.mY * b₀ / 6) = B.δ₀ / (4 * b₀) by
        field_simp [hc_sec.ne', hmy.ne', hb₀.ne']] at hlog
    exact hlog.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hClog1 hε.le) (by linarith))
  have hy_bds : ∀ t ∈ Icc 0 tStar, B.y₀ - B.MG * t ≤ (z t).2 ∧ (z t).2 ≤ B.y₀ - B.mG * t := by
    have hb := sol_drift_bds (u := fun s ↦ (z s).2) (lo := -B.MG) (hi := -B.mG)
      hz_cont.snd.continuousOn fun s hs ↦ by
        have hsI := Ioo_subset_Icc_self hs
        exact ⟨hdy_on s hsI,
          B.hleft_g (z s).1 (hx_l s hsI) (z s).2 (by linarith [(hbox_on s hsI).2.1])⟩
    intro t ht; have hbt := hb t ht; simp only [z, globalSolution_zero] at hbt
    exact ⟨by linarith, by linarith⟩
  have htM : tStar ∈ Icc 0 tStar := ⟨htStar_Ioc.1.le, le_rfl⟩
  have hw_end_nn : 0 ≤ w tStar := by
    linarith [(hbox_on tStar htM).2.2, channelRadius_pos hA hε (hsub_left (hbox_on tStar htM).1).2]
  have hw_end_lt : w tStar < channelRadius A ε xm (z tStar).1 := by
    have hx_gt : B.x₀ - δ_S < (z tStar).1 := lt_of_le_of_lt hx.1 (by
      have hm := strictMonoOn_of_deriv_pos (convex_Icc 0 tStar) hz_cont.fst.continuousOn
        fun s hs ↦ by
          rw [interior_Icc] at hs; have hsI := Ioo_subset_Icc_self hs; rw [(hdx_on s hsI).deriv]
          have hp : 0 < w s := by
            linarith [(hbox_on s hsI).2.2, channelRadius_pos hA hε (hsub_left (hbox_on s hsI).1).2]
          exact div_pos (lt_of_lt_of_le (mul_pos hmy hp) (B.f_ge_of_left_below hW_sub (hx_l s hsI)
            (by dsimp [w] at hp; linarith) (by linarith [(abs_le.mp (hbox_on s hsI).2.1).1])).1) hε
      simpa [z, globalSolution_zero] using hm ⟨le_rfl, htStar_Ioc.1.le⟩ htM htStar_Ioc.1)
    have hx_lt : (z tStar).1 < xR := by
      rcases le_or_gt (z tStar).1 B.x₀ with hle | hgt
      · dsimp [xR]; linarith
      · have hle_phi := drift_le (u := φ) (c := -c_sec) hgt.le
          (h.continuousOn_phi.mono fun u hu ↦ hsub_I ⟨by linarith [hu.1],
            hu.2.trans (hbox_on tStar htM).1.2⟩) fun u hu ↦ by
            have huI : u ∈ Icc (B.x₀ - δ_S) xR :=
              ⟨by linarith [hu.1], hu.2.le.trans (hbox_on tStar htM).1.2⟩
            have hd := (B.hleft_dphi u (hsub_left huI)).1
            exact ⟨(h.differentiableAt_phi (hsub_I huI)).hasDerivAt, by
              dsimp [c_sec, xR] at *; nlinarith [huI.2]⟩
        have h1 : c_sec * ((z tStar).1 - B.x₀) ≤ B.MG * T_bd := by
          have := mul_le_mul_of_nonneg_left htStar_le hMg.le
          dsimp [w] at hw_end_nn; linarith [(hy_bds tStar htM).1, B.hφx₀]
        have h2 := (le_div_iff₀' hc_sec).mpr h1
        dsimp [xR]; linarith [show B.MG * T_bd / c_sec = B.MG / c_sec * T_bd by ring]
    have habs_lt : |(z tStar).2 - φ (z tStar).1| < B.δ₀ / 2 := by
      have hw_le := drift_le (u := w) (c := 0) htStar_Ioc.1.le
        (fun t ht ↦ (hw_deriv t ht).continuousAt.continuousWithinAt) fun t ht ↦ by
          have htI := Ioo_subset_Icc_self ht
          have hwt := (hbox_on t htI).2.2
          have hrp := channelRadius_pos hA hε (hsub_left (hbox_on t htI).1).2
          have hwnn : 0 ≤ c_sec * B.mY / 6 / ε * w t := by
            have : 0 ≤ w t := by linarith
            positivity
          exact ⟨hw_deriv t htI,
            by linarith [hw_decay t htI, show 0 < c_sec * B.mY * b₀ / 6 by positivity]⟩
      simp only [w, z, globalSolution_zero, zero_mul, add_zero] at hw_le
      rw [abs_sub_comm, abs_of_nonneg hw_end_nn]; linarith
    have hle_34 : w tStar ≤ (3 / 4 : ℝ) * channelRadius A ε xm (z tStar).1 := by
      by_contra! hgt; exact htStar_exit (by linarith) ⟨⟨hx_gt, hx_lt⟩, habs_lt, sub_pos.mpr hgt⟩
    linarith [channelRadius_pos hA hε (hsub_left (hbox_on tStar htM).1).2]
  exact ⟨tStar, htStar_Ioc.1.le, htStar_le,
    fun t ht ↦ ⟨hK2_on t ht, (hbox_on t ht).1, (hbox_on t ht).2.1⟩,
    fun t ht ↦ by linarith [(hy_bds t (Ioc_subset_Icc_self ht)).2, mul_pos hmg ht.1],
    hw_end_nn, hw_end_lt⟩

private lemma section_approach_above (B : RelaxationBounds h W) (hW_sub : W ⊆ I ×ˢ J)
    {δ_S ε C_log2 x : ℝ} (hδS_pos : 0 < δ_S)
    (hδS_le : δ_S ≤ min (B.δ₀ / 4) (min ((xm - B.x₀) / 8) ((B.x₀ - xA) / 8)))
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hClog2 : (1 / (B.c₁ * (3 * (xm - B.x₀) / 4) * B.mY)) *
      max (Real.log (1 + B.c₁ * (3 * (xm - B.x₀) / 4) * B.mY * (B.δ₀ / 4) / B.mG)) 1 ≤ C_log2)
    (hLip : LipschitzWith L Vtilde) (hV_eq : IsSolField ε B.δW f g φ xA xm xM xC Vtilde)
    (hx : x ∈ Ioc B.x₀ (B.x₀ + δ_S)) (hv0_le : B.y₀ - φ x ≤ B.δ₀ / 4) :
    let A := B.toLeftOneSided.channelConst
    let z := globalSolution Vtilde hLip (x, B.y₀)
    ∃ t_ent ≥ 0, t_ent ≤ C_log2 * ε * (1 + Real.log (1 / ε)) ∧
      (∀ t ∈ Icc 0 t_ent,
        z t ∈ Metric.cthickening (2 * B.δW) (singularCycleClosure φ xA xm xM xC) ∧
        (z t).1 ∈ Icc (B.x₀ - δ_S) (B.x₀ + (xm - B.x₀) / 4) ∧
        |(z t).2 - φ (z t).1| ≤ B.δ₀ / 2) ∧
      (∀ t ∈ Ioc 0 t_ent, (z t).2 < B.y₀) ∧ 0 ≤ φ (z t_ent).1 - (z t_ent).2 ∧
      φ (z t_ent).1 - (z t_ent).2 < channelRadius A ε xm (z t_ent).1 := by
  intro A z
  have hA := B.toLeftOneSided.channelConst_pos; have hc₁ := B.hc₁; have hmy := B.hm_y
  have hmg := B.hm_g; have hδ₀ := B.hδ₀_pos; have hxm0 : 0 < xm - B.x₀ := sub_pos.mpr B.hx₀.2
  have hδS_b := hδS_le; simp only [le_min_iff] at hδS_b
  set c_sec := B.c₁ * (3 * (xm - B.x₀) / 4); have hc_sec : 0 < c_sec := by positivity
  set xR := B.x₀ + (xm - B.x₀) / 4; set K := singularCycleClosure φ xA xm xM xC
  have hsub_left : Icc (B.x₀ - δ_S) xR ⊆ Icc (xA - B.δ₀) xm := fun u hu ↦
    ⟨by linarith [hu.1, hδS_b.2.2], by dsimp [xR] at hu; linarith [hu.2]⟩
  have hsub_I : Icc (B.x₀ - δ_S) xR ⊆ I := fun u hu ↦ B.hI_pad
    ⟨by linarith [hu.1, B.hδW_pos, hδS_b.2.2],
     by dsimp [xR] at hu; linarith [hu.2, h.xm_lt_xM, h.xM_lt_xC, B.hδW_pos]⟩
  have hphi_anti : StrictAntiOn φ (Icc (B.x₀ - δ_S) xR) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) (h.continuousOn_phi.mono hsub_I) fun u hu ↦ by
      rw [interior_Icc] at hu; dsimp [xR] at hu
      exact h.deriv_neg_left (hsub_I (Ioo_subset_Icc_self hu)) (by linarith [hu.2])
  have hv0_pos : 0 < B.y₀ - φ x := by
    rw [← B.hφx₀]; exact sub_pos.mpr (hphi_anti ⟨by linarith, by dsimp [xR]; linarith⟩
      ⟨by linarith [hx.1], by dsimp [xR]; linarith [hx.2, hδS_b.2.1]⟩ hx.1)
  have hlog_nn : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε).mpr hε1)
  have hClog2_pos : 0 < C_log2 := lt_of_lt_of_le (mul_pos (div_pos one_pos (mul_pos hc_sec hmy))
    (lt_of_lt_of_le one_pos (le_max_right _ _))) hClog2
  set T_bd := C_log2 * ε * (1 + Real.log (1 / ε))
  have hz_cont : Continuous z := continuous_globalSolution_apply Vtilde hLip (x, B.y₀)
  have hψ₂_c : ∀ p : ℝ × ℝ, p.1 ∈ Icc (B.x₀ - δ_S) xR →
      ContinuousAt (fun q : ℝ × ℝ ↦ q.2 - φ q.1) p := fun p hp ↦
    continuousAt_snd.sub ((h.continuousOn_phi.continuousAt (h.open_I.mem_nhds
      (hsub_I hp))).comp continuousAt_fst)
  have h0x : (z 0).1 ∈ Ioo (B.x₀ - δ_S) xR := by
    simp only [z, globalSolution_zero]
    exact ⟨by linarith [hx.1], by dsimp [xR]; linarith [hx.2, hδS_b.2.1]⟩
  obtain ⟨tStar, htStar_Ioc, _, hbox_on, htStar_exit⟩ := box_exit_on_Icc
    (ψ₁ := fun p : ℝ × ℝ ↦ |p.2 - φ p.1|) (ψ₂ := fun p : ℝ × ℝ ↦ p.2 - φ p.1) (r := B.δ₀ / 2)
    (by nlinarith [mul_pos hClog2_pos hε] : (0 : ℝ) < T_bd + 1) hz_cont
    (fun p hp ↦ (hψ₂_c p hp).abs) hψ₂_c (Ioo_subset_Icc_self h0x)
    (by simp only [z, globalSolution_zero]; rw [abs_of_pos hv0_pos]; linarith)
    (by simpa [z, globalSolution_zero] using hv0_pos)
    (nhdsWithin_le_nhds (hz_cont.fst.continuousAt (isOpen_Ioo.mem_nhds h0x)))
  have hx_l : ∀ t ∈ Icc 0 tStar, (z t).1 ∈ Icc (xA - B.δ₀) (xm + B.δ₀) := fun t ht ↦
    ⟨(hsub_left (hbox_on t ht).1).1, by linarith [(hsub_left (hbox_on t ht).1).2]⟩
  have hK2_on : ∀ t ∈ Icc 0 tStar, z t ∈ Metric.cthickening (2 * B.δW) K := fun t ht ↦
    B.hleft_box_K (z t).1 (hx_l t ht) (z t).2 (by linarith [(hbox_on t ht).2.1])
  have hdx_on : ∀ t ∈ Icc 0 tStar, HasDerivAt (fun s ↦ (z s).1) (f (z t).1 (z t).2 / ε) t :=
    fun t ht ↦ (sol_derivs_on hLip B.hδW_pos hV_eq (hK2_on t ht)).1
  have hdy_on : ∀ t ∈ Icc 0 tStar, HasDerivAt (fun s ↦ (z s).2) (g (z t).1 (z t).2) t :=
    fun t ht ↦ (sol_derivs_on hLip B.hδW_pos hV_eq (hK2_on t ht)).2
  let v : ℝ → ℝ := fun t ↦ (z t).2 - φ (z t).1
  have hv_deriv : ∀ t ∈ Icc 0 tStar,
      HasDerivAt v (g (z t).1 (z t).2 - deriv φ (z t).1 * (f (z t).1 (z t).2 / ε)) t :=
    fun t ht ↦ (hdy_on t ht).fun_sub
      ((h.differentiableAt_phi (hsub_I (hbox_on t ht).1)).hasDerivAt.comp t (hdx_on t ht))
  have hv_decay : ∀ t ∈ Icc 0 tStar,
      g (z t).1 (z t).2 - deriv φ (z t).1 * (f (z t).1 (z t).2 / ε) ≤
      -(c_sec * B.mY / ε * v t + B.mG) := fun t ht ↦ by
    have hf_le := (B.f_le_of_left_above hW_sub (y := (z t).2) (hx_l t ht)
      (by linarith [(hbox_on t ht).2.2]) (by linarith [(abs_le.mp (hbox_on t ht).2.1).2])).2
    have hg_le := (B.hleft_g (z t).1 (hx_l t ht) (z t).2 (by linarith [(hbox_on t ht).2.1])).2
    have hd_ge : c_sec ≤ -deriv φ (z t).1 := by
      have hd := (B.hleft_dphi (z t).1 (hsub_left (hbox_on t ht).1)).1
      have hxR : (z t).1 ≤ B.x₀ + (xm - B.x₀) / 4 := (hbox_on t ht).1.2
      have h2 := mul_le_mul_of_nonneg_left (by linarith : 3 * (xm - B.x₀) / 4 ≤ xm - (z t).1) hc₁.le
      dsimp [c_sec]; linarith
    have hneg_f : B.mY * v t / ε ≤ -(f (z t).1 (z t).2 / ε) := by
      have := div_le_div_of_nonneg_right hf_le hε.le; rw [neg_mul, neg_div] at this
      dsimp [v]; linarith
    have hvnn : 0 ≤ v t := (hbox_on t ht).2.2
    have hmul := mul_le_mul hd_ge hneg_f (by positivity) (by linarith)
    linarith [show c_sec * (B.mY * v t / ε) = c_sec * B.mY / ε * v t by ring]
  have htStar_le : tStar ≤ T_bd :=
    (approach_time_log_eps (a0 := c_sec * B.mY) (b0 := B.mG) (δ := B.δ₀ / 4) htStar_Ioc.1.le
      (by positivity) hmg (by positivity) hε hε1
      (fun t ht ↦ (hv_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ hv_deriv t (Ioo_subset_Icc_self ht))
      (by simpa [v, z, globalSolution_zero] using hv0_le)
      (fun t ht ↦ (hbox_on t ht).2.2) fun t ht ↦ hv_decay t (Ioo_subset_Icc_self ht)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hClog2 hε.le) (by linarith))
  have hy_lt : ∀ t ∈ Ioc 0 tStar, (z t).2 < B.y₀ := fun t ht ↦ by
    have hle := drift_le (u := fun s ↦ (z s).2) (c := -B.mG) ht.1.le
      (hz_cont.snd.continuousOn.mono (Icc_subset_Icc_right ht.2)) fun s hs ↦ by
        have hsI : s ∈ Icc 0 tStar := ⟨hs.1.le, hs.2.le.trans ht.2⟩
        exact ⟨hdy_on s hsI,
          (B.hleft_g (z s).1 (hx_l s hsI) (z s).2 (by linarith [(hbox_on s hsI).2.1])).2⟩
    simp only [z, globalSolution_zero, sub_zero] at hle; linarith [mul_pos hmg ht.1]
  have htM : tStar ∈ Icc 0 tStar := ⟨htStar_Ioc.1.le, le_rfl⟩
  have hv_end : v tStar = 0 := by
    have hx_le : (z tStar).1 < xR := lt_of_le_of_lt (b := x) (by
      have hle := drift_le (u := fun s ↦ (z s).1) (c := 0) htStar_Ioc.1.le
        hz_cont.fst.continuousOn fun s hs ↦ by
          have hsI := Ioo_subset_Icc_self hs
          have hf := (B.f_le_of_left_above hW_sub (y := (z s).2) (hx_l s hsI)
            (by linarith [(hbox_on s hsI).2.2]) (by linarith [(abs_le.mp (hbox_on s hsI).2.1).2])).2
          exact ⟨hdx_on s hsI,
            div_nonpos_of_nonpos_of_nonneg (by nlinarith [(hbox_on s hsI).2.2]) hε.le⟩
      simpa [z, globalSolution_zero] using hle) (by dsimp [xR]; linarith [hx.2, hδS_b.2.1])
    have hx_ge : B.x₀ ≤ (z tStar).1 := by
      by_contra! hlt
      have hφ := hphi_anti (hbox_on tStar htM).1 ⟨by linarith, by dsimp [xR]; linarith⟩ hlt
      linarith [B.hφx₀, hy_lt tStar ⟨htStar_Ioc.1, le_rfl⟩, (hbox_on tStar htM).2.2]
    have hv_le : v tStar ≤ B.δ₀ / 4 := by
      have hle := drift_le (u := v) (c := 0) htStar_Ioc.1.le
        (fun t ht ↦ (hv_deriv t ht).continuousAt.continuousWithinAt) fun t ht ↦ by
          have htI := Ioo_subset_Icc_self ht
          have hvnn : 0 ≤ v t := (hbox_on t htI).2.2
          have hnn : 0 ≤ c_sec * B.mY / ε * v t := by positivity
          exact ⟨hv_deriv t htI, by linarith [hv_decay t htI]⟩
      simp only [v, z, globalSolution_zero, zero_mul, add_zero] at hle; linarith
    have habs_lt : |(z tStar).2 - φ (z tStar).1| < B.δ₀ / 2 := by
      rw [abs_of_nonneg (hbox_on tStar htM).2.2]; dsimp [v] at hv_le; linarith
    refine le_antisymm ?_ (hbox_on tStar htM).2.2
    by_contra! hpos; exact htStar_exit (by linarith) ⟨⟨by linarith, hx_le⟩, habs_lt, hpos⟩
  exact ⟨tStar, htStar_Ioc.1.le, htStar_le,
    fun t ht ↦ ⟨hK2_on t ht, (hbox_on t ht).1, (hbox_on t ht).2.1⟩, hy_lt,
    by dsimp [v] at hv_end; linarith,
    by dsimp [v] at hv_end; linarith [channelRadius_pos hA hε (hsub_left (hbox_on tStar htM).1).2]⟩

/-- **Horizontal section approach to the left trapping channel**: any trajectory starting on the
short horizontal segment `[B.x₀ - δ_S, B.x₀ + δ_S] × {B.y₀}` enters the left-branch trapping
channel within `O(ε (1 + log (1 / ε)))` time while remaining below `y = B.y₀` for `t > 0`. -/
theorem section_approach_to_leftChannel (B : RelaxationBounds h W) (hW_sub : W ⊆ I ×ˢ J) :
    let A := B.toLeftOneSided.channelConst
    ∃ δ_S ε₃ C_log : ℝ, 0 < δ_S ∧ 0 < ε₃ ∧ 0 < C_log ∧
      δ_S ≤ min (B.δ₀ / 4) (min ((xm - B.x₀) / 8) ((B.x₀ - xA) / 8)) ∧
      ∀ ε ∈ Set.Ioo 0 ε₃,
        ∀ {Vtilde : ℝ × ℝ → ℝ × ℝ} {L : ℝ≥0} (hLip : LipschitzWith L Vtilde),
          (∀ p ∈ Metric.cthickening (3 * B.δW) (singularCycleClosure φ xA xm xM xC),
            Vtilde p = slowFastField ε f g p) →
          ∀ x ∈ Set.Icc (B.x₀ - δ_S) (B.x₀ + δ_S),
            let z : ℝ → ℝ × ℝ := globalSolution Vtilde hLip (x, B.y₀)
            ∃ t_ent ≥ 0, t_ent ≤ C_log * ε * (1 + Real.log (1 / ε)) ∧
              (∀ t ∈ Set.Icc 0 t_ent,
                z t ∈ Metric.cthickening (2 * B.δW) (singularCycleClosure φ xA xm xM xC) ∧
                (z t).1 ∈ Set.Icc (B.x₀ - δ_S) (B.x₀ + (xm - B.x₀) / 4) ∧
                |(z t).2 - φ (z t).1| ≤ B.δ₀ / 2) ∧
              (∀ t ∈ Set.Ioc 0 t_ent, (z t).2 < B.y₀) ∧
              0 ≤ φ (z t_ent).1 - (z t_ent).2 ∧
              φ (z t_ent).1 - (z t_ent).2 < channelRadius A ε xm (z t_ent).1 := by
  intro A
  have hA : 0 < A := B.toLeftOneSided.channelConst_pos
  have hc₁ := B.hc₁; have hmy := B.hm_y; have hmg := B.hm_g; have hδ₀ := B.hδ₀_pos
  have hMg : 0 < B.MG := lt_of_lt_of_le hmg B.hMg; have hC₁ : 0 < B.C₁ := lt_of_lt_of_le hc₁ B.hC₁
  have hxm0 : 0 < xm - B.x₀ := sub_pos.mpr B.hx₀.2; have hx0A : 0 < B.x₀ - xA := sub_pos.mpr B.hx₀.1
  set c_sec := B.c₁ * (3 * (xm - B.x₀) / 4); have hc_sec : 0 < c_sec := by positivity
  set C_sec := B.C₁ * (xm - xA); have hC_sec : 0 < C_sec := mul_pos hC₁ (sub_pos.mpr h.xA_lt_xm)
  set δ_S := min (min (B.δ₀ / 4) (min ((xm - B.x₀) / 8) ((B.x₀ - xA) / 8))) (B.δ₀ / (4 * C_sec))
  have hδS_pos : 0 < δ_S := by
    dsimp [δ_S]; simp only [lt_min_iff]; exact ⟨⟨by positivity, ⟨by positivity, by positivity⟩⟩,
      by positivity⟩
  have hδS_le : δ_S ≤ min (B.δ₀ / 4) (min ((xm - B.x₀) / 8) ((B.x₀ - xA) / 8)) := min_le_left _ _
  have hδS_b := hδS_le; simp only [le_min_iff] at hδS_b
  set b₀ := (3 / 4 : ℝ) * A / (xm - xA + 1)
  set C_log1 := (6 / (c_sec * B.mY)) * max (Real.log (1 + B.δ₀ / (4 * b₀))) 1
  set C_log2 := (1 / (c_sec * B.mY)) * max (Real.log (1 + c_sec * B.mY * (B.δ₀ / 4) / B.mG)) 1
  set C_log := max C_log1 C_log2
  have hClog_pos : 0 < C_log := lt_of_lt_of_le (mul_pos (div_pos (by norm_num) (mul_pos hc_sec hmy))
    (lt_of_lt_of_le one_pos (le_max_right _ _))) (le_max_left _ _)
  set M_x := (B.MG / c_sec) * C_log * 7; have hMx : 0 < M_x := by positivity
  set ε₃ := min 1 (min ((3 * (xm - B.x₀) / 4) ^ (3 : ℕ)) (((xm - B.x₀) / (8 * M_x)) ^ (2 : ℕ)))
  have hε₃ : 0 < ε₃ :=
    lt_min one_pos (lt_min (pow_pos (by positivity) 3) (pow_pos (by positivity) 2))
  refine ⟨δ_S, ε₃, C_log, hδS_pos, hε₃, hClog_pos, hδS_le, fun ε hε Vtilde L hLip hV_eq x hx ↦ ?_⟩
  have hε1 := hε.1; have hεb := hε.2.le; dsimp only [ε₃] at hεb; simp only [le_min_iff] at hεb
  have hε_13 : ε ^ ((1 : ℝ) / 3) ≤ 3 * (xm - B.x₀) / 4 :=
    rpow_inv_nat_le (n := 3) (by norm_num) hε1 (by positivity) hεb.2.1
  have hε_x : (B.MG / c_sec) * (C_log * ε * (1 + Real.log (1 / ε))) < (xm - B.x₀) / 4 := by
    have hlog6 : Real.log (1 / ε) ≤ 6 * (1 / ε) ^ ((1 : ℝ) / 6) := by
      have h1 := Real.log_le_sub_one_of_pos
        (Real.rpow_pos_of_pos (one_div_pos.mpr hε1) ((1 : ℝ) / 6))
      rw [Real.log_rpow (one_div_pos.mpr hε1)] at h1; linarith
    have h16 : (1 / ε) ^ ((1 : ℝ) / 6) ≤ ε ^ (-(1 : ℝ) / 2) := by
      rw [one_div, Real.inv_rpow hε1.le, ← Real.rpow_neg hε1.le]
      exact Real.rpow_le_rpow_of_exponent_ge hε1 hεb.1 (by norm_num)
    have h1_le : 1 ≤ ε ^ (-(1 : ℝ) / 2) := by
      rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg hε1.le]
      exact (one_le_inv₀ (Real.rpow_pos_of_pos hε1 _)).mpr
        (Real.rpow_le_one hε1.le hεb.1 (by norm_num))
    have hprod : ε * (1 + Real.log (1 / ε)) ≤ 7 * ε ^ ((1 : ℝ) / 2) := by
      have hpow : ε * ε ^ (-(1 : ℝ) / 2) = ε ^ ((1 : ℝ) / 2) := by
        rw [show ε * ε ^ (-(1 : ℝ) / 2) = ε ^ (1 : ℝ) * ε ^ (-(1 : ℝ) / 2) by simp,
          ← Real.rpow_add hε1]; norm_num
      nlinarith
    have h12 := rpow_inv_nat_le (n := 2) (by norm_num) hε1 (by positivity) hεb.2.2
    have hstep := mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ B.MG / c_sec * C_log)
    have hbd : M_x * ε ^ ((1 : ℝ) / 2) ≤ (xm - B.x₀) / 8 :=
      (mul_le_mul_of_nonneg_left h12 hMx.le).trans_eq (by field_simp [hMx.ne'])
    dsimp [M_x] at hbd; linarith
  have hphi_near : |φ x - B.y₀| ≤ B.δ₀ / 4 := by
    rw [← B.hφx₀]
    have hlip : ∀ a b : ℝ, a ≤ b → a ∈ Icc (B.x₀ - δ_S) (B.x₀ + δ_S) →
        b ∈ Icc (B.x₀ - δ_S) (B.x₀ + δ_S) → |φ b - φ a| ≤ C_sec * (b - a) := fun a b hab ha hb ↦ by
      have hsub : Icc a b ⊆ I := fun u hu ↦ B.hI_pad
        ⟨by linarith [ha.1, hu.1, B.hδW_pos, hδS_b.2.2],
         by linarith [hb.2, hu.2, h.xm_lt_xM, h.xM_lt_xC, B.hδW_pos, hδS_b.2.1]⟩
      have hd_bds : ∀ u ∈ Ioo a b,
          HasDerivAt φ (deriv φ u) u ∧ -C_sec ≤ deriv φ u ∧ deriv φ u ≤ 0 := fun u hu ↦ by
        have hu_l : u ∈ Icc (xA - B.δ₀) xm :=
          ⟨by linarith [ha.1, hu.1, hδS_b.2.2], by linarith [hb.2, hu.2, hδS_b.2.1]⟩
        have h1 := B.hleft_dphi u hu_l
        exact ⟨(h.differentiableAt_phi (hsub (Ioo_subset_Icc_self hu))).hasDerivAt,
          by nlinarith [h1.2, ha.1, hu.1, hδS_b.2.2], by nlinarith [h1.1, hu_l.2]⟩
      have hlo := drift_ge (u := φ) (c := -C_sec) hab (h.continuousOn_phi.mono hsub)
        fun u hu ↦ ⟨(hd_bds u hu).1, (hd_bds u hu).2.1⟩
      have hhi := drift_le (u := φ) (c := 0) hab (h.continuousOn_phi.mono hsub)
        fun u hu ↦ ⟨(hd_bds u hu).1, (hd_bds u hu).2.2⟩
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hbd : |φ x - φ B.x₀| ≤ C_sec * δ_S := (le_total x B.x₀).elim
      (fun hle ↦ by
        rw [abs_sub_comm]
        exact (hlip x B.x₀ hle hx ⟨by linarith, by linarith⟩).trans
          (mul_le_mul_of_nonneg_left (by linarith [hx.1]) hC_sec.le))
      (fun hge ↦ (hlip B.x₀ x hge ⟨by linarith, by linarith⟩ hx).trans
        (mul_le_mul_of_nonneg_left (by linarith [hx.2]) hC_sec.le))
    exact hbd.trans ((mul_le_mul_of_nonneg_left (min_le_right _ _) hC_sec.le).trans_eq
      (by field_simp [hC_sec.ne']))
  rcases le_or_gt x B.x₀ with hle | hgt
  · have hw0_nn : 0 ≤ φ x - B.y₀ := by
      have hsub : Icc x B.x₀ ⊆ I := fun u hu ↦ B.hI_pad
        ⟨by linarith [hx.1, hu.1, B.hδW_pos, hδS_b.2.2],
         by linarith [hu.2, B.hx₀.2, h.xm_lt_xM, h.xM_lt_xC, B.hδW_pos]⟩
      have hle_p := drift_le (u := φ) (c := 0) hle (h.continuousOn_phi.mono hsub) fun u hu ↦
        ⟨(h.differentiableAt_phi (hsub (Ioo_subset_Icc_self hu))).hasDerivAt,
          (h.deriv_neg_left (hsub (Ioo_subset_Icc_self hu)) (by linarith [hu.2, B.hx₀.2])).le⟩
      linarith [B.hφx₀]
    rcases lt_or_ge (φ x - B.y₀) (channelRadius A ε xm x) with hlt | hge
    · refine ⟨0, le_rfl, mul_nonneg (by positivity)
        (by linarith [Real.log_nonneg ((one_le_div hε1).mpr hεb.1)]), fun t ht ↦ ?_,
        fun t ht ↦ by linarith [ht.1, ht.2], by simpa [globalSolution_zero] using hw0_nn,
        by simpa [globalSolution_zero] using hlt⟩
      obtain rfl : t = 0 := le_antisymm ht.2 ht.1
      simpa only [globalSolution_zero] using ⟨B.hleft_box_K x ⟨by linarith [hx.1, hδS_b.2.2],
        by linarith⟩ B.y₀ (by rw [abs_sub_comm]; linarith), ⟨hx.1, by linarith⟩,
        by rw [abs_sub_comm]; linarith⟩
    · exact section_approach_below B hW_sub hδS_pos hδS_le hε1 hεb.1 hε_13 (le_max_left _ _) hε_x
        hLip hV_eq ⟨hx.1, hle⟩ hge (by linarith [(abs_le.mp hphi_near).2])
  · exact section_approach_above B hW_sub hδS_pos hδS_le hε1 hεb.1 (le_max_right _ _) hLip hV_eq
      ⟨hgt, hx.2⟩ (by linarith [(abs_le.mp hphi_near).1])
end SectionApproach
end PaperLib.ODE

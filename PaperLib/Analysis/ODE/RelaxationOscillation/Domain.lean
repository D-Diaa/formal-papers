/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.RelaxationOscillation.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.Order.IntermediateValue

/-!
# Domain-Localized Planar Slow-Fast Relaxation Oscillation Setups

Extends `ODE.IsRelaxationOscillator` to open product rectangles `I ×ˢ J ⊆ ℝ × ℝ` containing
the closed singular cycle `singularCycleClosure φ xA xm xM xC`, so that chemical reaction network
(CRN) models obtained by multiplying vector fields by species coordinates (`f x y * x`, `g x y * y`)
satisfy the exact Krupa--Szmolyan relaxation oscillation hypotheses whenever `I, J ⊆ Ioi 0`:

1. **Domain-localized setup**: `ODE.IsRelaxationOscillatorOn I J f g φ xA xm xM xC` with
   `IsRelaxationOscillator.toOn` (`I = univ`, `J = univ`).
2. **Core manifold, sign, and equilibrium theory**: `singularCycleClosure_subset`, `deriv_neg_left`,
   `deriv_pos_mid`, `deriv_neg_right`, `partialY_neg_on_manifold`, `g_neg_le_xm`, `g_pos_ge_xM`,
   `existsUnique_equilibrium_affine`, and `not_isLyapunovStable_equilibrium_affine`.
3. **Positive-orthant CRN multiplier invariance**: `IsRelaxationOscillatorOn.mul_coords`
   preserving the setup under `(f, g) ↦ (f * x, g * y)` on `I, J ⊆ Ioi 0`, plus the concrete active
   witness `ODE.shiftedCubic_crn_setupOn` on `Ioo 0 (505 / 100) ×ˢ Ioi 0`.

## Main declarations

- `ODE.IsRelaxationOscillatorOn`, `ODE.IsRelaxationOscillator.toOn`,
  `ODE.IsRelaxationOscillatorOn.singularCycleClosure_subset`,
  `ODE.IsRelaxationOscillatorOn.deriv_neg_left`,
  `ODE.IsRelaxationOscillatorOn.deriv_pos_mid`,
  `ODE.IsRelaxationOscillatorOn.deriv_neg_right`,
  `ODE.IsRelaxationOscillatorOn.partialY_neg_on_manifold`,
  `ODE.IsRelaxationOscillatorOn.g_neg_le_xm`,
  `ODE.IsRelaxationOscillatorOn.g_pos_ge_xM`,
  `ODE.IsRelaxationOscillatorOn.existsUnique_equilibrium_affine`,
  `ODE.IsRelaxationOscillatorOn.not_isLyapunovStable_equilibrium_affine`,
  `ODE.IsRelaxationOscillatorOn.mul_coords`,
  `ODE.shiftedCubic_crn_setupOn`.
-/

@[expose] public section

open Filter Matrix Metric Set Topology
open scoped ContDiff NNReal

namespace ODE

/-! ## 1. Domain-Localized Relaxation Oscillation Setup -/

section DomainOscillator

/-- Domain-localized Krupa--Szmolyan slow-fast relaxation oscillation setup on an open rectangle
`I ×ˢ J ⊆ ℝ × ℝ` containing `[xA, xC] × [φ xm, φ xM]`. -/
@[mk_iff]
class IsRelaxationOscillatorOn
    (I J : Set ℝ) (f g : ℝ → ℝ → ℝ) (φ : ℝ → ℝ) (xA xm xM xC : ℝ) : Prop where
  open_I : IsOpen I
  convex_I : Convex ℝ I
  open_J : IsOpen J
  xA_lt_xm : xA < xm
  xm_lt_xM : xm < xM
  xM_lt_xC : xM < xC
  Icc_sub_I : Icc xA xC ⊆ I
  phi_mem_J : ∀ x ∈ I, φ x ∈ J
  smooth_f : ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ ↦ f p.1 p.2) (I ×ˢ J)
  smooth_g : ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ ↦ g p.1 p.2) (I ×ˢ J)
  smooth_phi : ContDiffOn ℝ ⊤ φ I
  critical_manifold_iff : ∀ x ∈ I, ∀ y ∈ J, f x y = 0 ↔ y = φ x
  deriv_phi_eq_zero_iff : ∀ x ∈ I, deriv φ x = 0 ↔ x = xm ∨ x = xM
  min_nondegen : 0 < deriv (deriv φ) xm
  max_nondegen : deriv (deriv φ) xM < 0
  anchor_left : φ xA = φ xM
  anchor_right : φ xC = φ xm
  attracting_left : ∀ x ∈ I, x < xm → partialX f x (φ x) < 0
  repelling_mid : ∀ x, xm < x → x < xM → 0 < partialX f x (φ x)
  attracting_right : ∀ x ∈ I, xM < x → partialX f x (φ x) < 0
  fold_fxx_xm : partialXX f xm (φ xm) ≠ 0
  fold_fy_xm : partialY f xm (φ xm) ≠ 0
  fold_g_xm : g xm (φ xm) ≠ 0
  fold_fxx_xM : partialXX f xM (φ xM) ≠ 0
  fold_fy_xM : partialY f xM (φ xM) ≠ 0
  fold_g_xM : g xM (φ xM) ≠ 0
  slow_flow_left : ∀ x ∈ I, x < xm → 0 < g x (φ x) / deriv φ x
  slow_flow_right : ∀ x ∈ I, xM < x → g x (φ x) / deriv φ x < 0

/-- Every global `IsRelaxationOscillator` induces `IsRelaxationOscillatorOn univ univ`.
-/
theorem IsRelaxationOscillator.toOn
    {f g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {xA xm xM xC : ℝ}
    (h : IsRelaxationOscillator f g φ xA xm xM xC) :
    IsRelaxationOscillatorOn univ univ f g φ xA xm xM xC :=
  { open_I := isOpen_univ
    convex_I := convex_univ
    open_J := isOpen_univ
    xA_lt_xm := h.xA_lt_xm
    xm_lt_xM := h.xm_lt_xM
    xM_lt_xC := h.xM_lt_xC
    Icc_sub_I := subset_univ _
    phi_mem_J := fun _ _ ↦ mem_univ _
    smooth_f := h.smooth_f.contDiffOn
    smooth_g := h.smooth_g.contDiffOn
    smooth_phi := h.smooth_phi.contDiffOn
    critical_manifold_iff := fun x _ y _ ↦ h.critical_manifold_iff x y
    deriv_phi_eq_zero_iff := fun x _ ↦ h.deriv_phi_eq_zero_iff x
    min_nondegen := h.min_nondegen
    max_nondegen := h.max_nondegen
    anchor_left := h.anchor_left
    anchor_right := h.anchor_right
    attracting_left := fun x _ hx ↦ h.attracting_left x hx
    repelling_mid := h.repelling_mid
    attracting_right := fun x _ hx ↦ h.attracting_right x hx
    fold_fxx_xm := h.fold_fxx_xm
    fold_fy_xm := h.fold_fy_xm
    fold_g_xm := h.fold_g_xm
    fold_fxx_xM := h.fold_fxx_xM
    fold_fy_xM := h.fold_fy_xM
    fold_g_xM := h.fold_g_xM
    slow_flow_left := fun x _ hx ↦ h.slow_flow_left x hx
    slow_flow_right := fun x _ hx ↦ h.slow_flow_right x hx }

namespace IsRelaxationOscillatorOn

variable {I J : Set ℝ} {f g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {xA xm xM xC : ℝ}
  (h : IsRelaxationOscillatorOn I J f g φ xA xm xM xC)

include h

lemma xA_mem : xA ∈ I :=
  h.Icc_sub_I ⟨le_rfl, (h.xA_lt_xm.trans (h.xm_lt_xM.trans h.xM_lt_xC)).le⟩

lemma xm_mem : xm ∈ I :=
  h.Icc_sub_I ⟨h.xA_lt_xm.le, (h.xm_lt_xM.trans h.xM_lt_xC).le⟩

lemma xM_mem : xM ∈ I :=
  h.Icc_sub_I ⟨(h.xA_lt_xm.trans h.xm_lt_xM).le, h.xM_lt_xC.le⟩

lemma xC_mem : xC ∈ I :=
  h.Icc_sub_I ⟨(h.xA_lt_xm.trans (h.xm_lt_xM.trans h.xM_lt_xC)).le, le_rfl⟩

lemma mem_I_of_Ioo_mid {x : ℝ} (hx1 : xm < x) (hx2 : x < xM) : x ∈ I :=
  h.Icc_sub_I ⟨(h.xA_lt_xm.trans hx1).le, (hx2.trans h.xM_lt_xC).le⟩

lemma mem_I_of_Icc_left {x : ℝ} (hx1 : xA ≤ x) (hx2 : x ≤ xm) : x ∈ I :=
  h.Icc_sub_I ⟨hx1, hx2.trans (h.xm_lt_xM.trans h.xM_lt_xC).le⟩

lemma mem_I_of_Icc_right {x : ℝ} (hx1 : xM ≤ x) (hx2 : x ≤ xC) : x ∈ I :=
  h.Icc_sub_I ⟨(h.xA_lt_xm.trans h.xm_lt_xM).le.trans hx1, hx2⟩

lemma singularCycleClosure_subset :
    singularCycleClosure φ xA xm xM xC ⊆ I ×ˢ J := by
  rintro ⟨x, y⟩ (((⟨hx, hy⟩ | ⟨hx, hy⟩) | ⟨hx, hy⟩) | ⟨hx, hy⟩)
  · dsimp only at hx hy; subst y
    have hxI := h.mem_I_of_Icc_left hx.1 hx.2
    exact ⟨hxI, h.phi_mem_J x hxI⟩
  · dsimp only at hx hy; subst y
    have hxI : x ∈ I := h.Icc_sub_I ⟨h.xA_lt_xm.le.trans hx.1, hx.2⟩
    exact ⟨hxI, h.phi_mem_J xm h.xm_mem⟩
  · dsimp only at hx hy; subst y
    have hxI := h.mem_I_of_Icc_right hx.1 hx.2
    exact ⟨hxI, h.phi_mem_J x hxI⟩
  · dsimp only at hx hy; subst y
    have hxI : x ∈ I := h.Icc_sub_I ⟨hx.1, hx.2.trans h.xM_lt_xC.le⟩
    exact ⟨hxI, h.phi_mem_J xM h.xM_mem⟩

lemma differentiableAt_phi {x : ℝ} (hx : x ∈ I) : DifferentiableAt ℝ φ x :=
  (h.smooth_phi.contDiffAt (h.open_I.mem_nhds hx)).differentiableAt (by simp)

lemma continuousOn_phi : ContinuousOn φ I :=
  h.smooth_phi.continuousOn

lemma contDiffOn_deriv_phi : ContDiffOn ℝ ∞ (deriv φ) I :=
  ((contDiffOn_infty_iff_deriv_of_isOpen h.open_I).mp (h.smooth_phi.of_le (by simp))).2

lemma continuousOn_deriv_phi : ContinuousOn (deriv φ) I :=
  h.contDiffOn_deriv_phi.continuousOn

lemma differentiableAt_deriv_phi {x : ℝ} (hx : x ∈ I) : DifferentiableAt ℝ (deriv φ) x :=
  (h.contDiffOn_deriv_phi.contDiffAt (h.open_I.mem_nhds hx)).differentiableAt (by simp)

lemma hasFDerivAt_f {x y : ℝ} (hx : x ∈ I) (hy : y ∈ J) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ f p.1 p.2)
      ((partialX f x y • ContinuousLinearMap.fst ℝ ℝ ℝ) +
        (partialY f x y • ContinuousLinearMap.snd ℝ ℝ ℝ)) (x, y) := by
  have hdiff : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ f p.1 p.2) (x, y) :=
    (h.smooth_f.contDiffAt ((h.open_I.prod h.open_J).mem_nhds ⟨hx, hy⟩)).differentiableAt
      (by simp)
  set D := fderiv ℝ (fun p : ℝ × ℝ ↦ f p.1 p.2) (x, y)
  have hDx : D (1, 0) = partialX f x y := by
    have h1 : HasDerivAt (fun u : ℝ ↦ (u, y)) (1, 0) x :=
      (hasDerivAt_id' x).prodMk (hasDerivAt_const x y)
    exact (hdiff.hasFDerivAt.comp_hasDerivAt x h1).deriv.symm
  have hDy : D (0, 1) = partialY f x y := by
    have h1 : HasDerivAt (fun v : ℝ ↦ (x, v)) (0, 1) y :=
      (hasDerivAt_const y x).prodMk (hasDerivAt_id' y)
    exact (hdiff.hasFDerivAt.comp_hasDerivAt y h1).deriv.symm
  have heq : D = (partialX f x y • ContinuousLinearMap.fst ℝ ℝ ℝ) +
      (partialY f x y • ContinuousLinearMap.snd ℝ ℝ ℝ) := by
    refine ContinuousLinearMap.ext fun p ↦ ?_
    have huv : p = p.1 • ((1 : ℝ), (0 : ℝ)) + p.2 • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    have hD : D p = p.1 * partialX f x y + p.2 * partialY f x y := by
      conv_lhs => rw [huv]
      rw [map_add, map_smul, map_smul, hDx, hDy, smul_eq_mul, smul_eq_mul]
    simp [hD]; ring
  rw [← heq]
  exact hdiff.hasFDerivAt

lemma hasFDerivAt_g {x y : ℝ} (hx : x ∈ I) (hy : y ∈ J) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ g p.1 p.2)
      ((partialX g x y • ContinuousLinearMap.fst ℝ ℝ ℝ) +
        (partialY g x y • ContinuousLinearMap.snd ℝ ℝ ℝ)) (x, y) := by
  have hdiff : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ g p.1 p.2) (x, y) :=
    (h.smooth_g.contDiffAt ((h.open_I.prod h.open_J).mem_nhds ⟨hx, hy⟩)).differentiableAt
      (by simp)
  set D := fderiv ℝ (fun p : ℝ × ℝ ↦ g p.1 p.2) (x, y)
  have hDx : D (1, 0) = partialX g x y := by
    have h1 : HasDerivAt (fun u : ℝ ↦ (u, y)) (1, 0) x :=
      (hasDerivAt_id' x).prodMk (hasDerivAt_const x y)
    exact (hdiff.hasFDerivAt.comp_hasDerivAt x h1).deriv.symm
  have hDy : D (0, 1) = partialY g x y := by
    have h1 : HasDerivAt (fun v : ℝ ↦ (x, v)) (0, 1) y :=
      (hasDerivAt_const y x).prodMk (hasDerivAt_id' y)
    exact (hdiff.hasFDerivAt.comp_hasDerivAt y h1).deriv.symm
  have heq : D = (partialX g x y • ContinuousLinearMap.fst ℝ ℝ ℝ) +
      (partialY g x y • ContinuousLinearMap.snd ℝ ℝ ℝ) := by
    refine ContinuousLinearMap.ext fun p ↦ ?_
    have huv : p = p.1 • ((1 : ℝ), (0 : ℝ)) + p.2 • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    have hD : D p = p.1 * partialX g x y + p.2 * partialY g x y := by
      conv_lhs => rw [huv]
      rw [map_add, map_smul, map_smul, hDx, hDy, smul_eq_mul, smul_eq_mul]
    simp [hD]; ring
  rw [← heq]
  exact hdiff.hasFDerivAt

lemma continuousOn_partialY_f : ContinuousOn (fun x : ℝ ↦ partialY f x (φ x)) I := by
  have hf1 : ContinuousOn (fderiv ℝ (fun p : ℝ × ℝ ↦ f p.1 p.2)) (I ×ˢ J) := by
    intro p hp
    have hc : ContDiffAt ℝ ⊤ (fun q : ℝ × ℝ ↦ f q.1 q.2) p :=
      h.smooth_f.contDiffAt ((h.open_I.prod h.open_J).mem_nhds hp)
    exact (hc.fderiv_right (m := 0) (by simp)).continuousAt.continuousWithinAt
  have happly : ContinuousOn
      (fun p : ℝ × ℝ ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ f q.1 q.2) p (0, 1)) (I ×ˢ J) :=
    hf1.clm_apply continuousOn_const
  have hcomp : ContinuousOn
      (fun x : ℝ ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ f q.1 q.2) (x, φ x) (0, 1)) I :=
    happly.comp (continuousOn_id.prodMk h.continuousOn_phi) fun x hx ↦ ⟨hx, h.phi_mem_J x hx⟩
  refine hcomp.congr fun x hx ↦ ?_
  have hd := (h.hasFDerivAt_f hx (h.phi_mem_J x hx)).fderiv
  simp [hd]

lemma f_phi_eq_zero {x : ℝ} (hx : x ∈ I) : f x (φ x) = 0 :=
  (h.critical_manifold_iff x hx (φ x) (h.phi_mem_J x hx)).mpr rfl

lemma deriv_phi_xm : deriv φ xm = 0 :=
  (h.deriv_phi_eq_zero_iff xm h.xm_mem).mpr (Or.inl rfl)

lemma deriv_phi_xM : deriv φ xM = 0 :=
  (h.deriv_phi_eq_zero_iff xM h.xM_mem).mpr (Or.inr rfl)

lemma deriv_phi_ne_zero_left {x : ℝ} (hxI : x ∈ I) (hx : x < xm) : deriv φ x ≠ 0 := by
  intro hz
  rcases (h.deriv_phi_eq_zero_iff x hxI).mp hz with rfl | rfl
  · exact lt_irrefl _ hx
  · exact absurd (hx.trans h.xm_lt_xM) (lt_irrefl _)

lemma deriv_phi_ne_zero_mid {x : ℝ} (hx1 : xm < x) (hx2 : x < xM) : deriv φ x ≠ 0 := by
  intro hz
  rcases (h.deriv_phi_eq_zero_iff x (h.mem_I_of_Ioo_mid hx1 hx2)).mp hz with rfl | rfl
  · exact lt_irrefl _ hx1
  · exact lt_irrefl _ hx2

lemma deriv_phi_ne_zero_right {x : ℝ} (hxI : x ∈ I) (hx : xM < x) : deriv φ x ≠ 0 := by
  intro hz
  rcases (h.deriv_phi_eq_zero_iff x hxI).mp hz with rfl | rfl
  · exact absurd (h.xm_lt_xM.trans hx) (lt_irrefl _)
  · exact lt_irrefl _ hx

/-- On the left branch `x ∈ I ∩ (-∞, xm)`, `φ'(x) < 0`. -/
lemma deriv_neg_left {x : ℝ} (hxI : x ∈ I) (hx : x < xm) : deriv φ x < 0 := by
  have hd : HasDerivAt (deriv φ) (deriv (deriv φ) xm) xm :=
    (h.differentiableAt_deriv_phi h.xm_mem).hasDerivAt
  have hlim := hd.tendsto_slope_zero_left
  have hneg_near : ∃ x₁ ∈ I, x₁ < xm ∧ deriv φ x₁ < 0 := by
    have hlt : ∀ᶠ t : ℝ in 𝓝[<] 0, deriv φ (xm + t) < 0 := by
      have hpos : ∀ᶠ t : ℝ in 𝓝[<] 0, 0 < t⁻¹ * (deriv φ (xm + t) - deriv φ xm) :=
        hlim (Ioi_mem_nhds h.min_nondegen)
      filter_upwards [hpos, self_mem_nhdsWithin] with t ht ht0
      rw [h.deriv_phi_xm, sub_zero] at ht
      have ht_neg : t < 0 := ht0
      have hmul := mul_neg_of_pos_of_neg ht ht_neg
      have heq : t⁻¹ * deriv φ (xm + t) * t = deriv φ (xm + t) := by
        field_simp [ht_neg.ne]
      linarith
    have hmemI : ∀ᶠ t : ℝ in 𝓝[<] 0, xm + t ∈ I := by
      have hcont : ContinuousAt (fun t : ℝ ↦ xm + t) 0 := continuousAt_const.add continuousAt_id
      exact nhdsWithin_le_nhds (hcont.preimage_mem_nhds (by simpa using h.open_I.mem_nhds h.xm_mem))
    obtain ⟨t, ht1, htI, ht0⟩ := (hlt.and (hmemI.and self_mem_nhdsWithin)).exists
    exact ⟨xm + t, htI, by linarith [show t < 0 from ht0], ht1⟩
  obtain ⟨x₁, hx₁I, hx₁, hdx₁⟩ := hneg_near
  by_contra! hge
  have hle : 0 < deriv φ x := lt_of_le_of_ne hge (h.deriv_phi_ne_zero_left hxI hx).symm
  rcases le_total x x₁ with hxx₁ | hx₁x
  · have hsub : Icc x x₁ ⊆ I := Icc_subset_segment.trans (h.convex_I.segment_subset hxI hx₁I)
    obtain ⟨c, hc, hcz⟩ := intermediate_value_Icc' hxx₁
      (h.continuousOn_deriv_phi.mono hsub) ⟨hdx₁.le, hle.le⟩
    exact h.deriv_phi_ne_zero_left (hsub hc) (lt_of_le_of_lt hc.2 hx₁) hcz
  · have hsub : Icc x₁ x ⊆ I := Icc_subset_segment.trans (h.convex_I.segment_subset hx₁I hxI)
    obtain ⟨c, hc, hcz⟩ := intermediate_value_Icc hx₁x
      (h.continuousOn_deriv_phi.mono hsub) ⟨hdx₁.le, hle.le⟩
    exact h.deriv_phi_ne_zero_left (hsub hc) (lt_of_le_of_lt hc.2 hx) hcz

/-- On the middle branch `xm < x < xM`, `0 < φ'(x)`. -/
lemma deriv_pos_mid {x : ℝ} (hx1 : xm < x) (hx2 : x < xM) : 0 < deriv φ x := by
  have hd : HasDerivAt (deriv φ) (deriv (deriv φ) xm) xm :=
    (h.differentiableAt_deriv_phi h.xm_mem).hasDerivAt
  have hlim := hd.tendsto_slope_zero_right
  have hpos_near : ∃ x₁ ∈ Ioo xm xM, 0 < deriv φ x₁ := by
    have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t⁻¹ * (deriv φ (xm + t) - deriv φ xm) :=
      hlim (Ioi_mem_nhds h.min_nondegen)
    have hlt_xM : ∀ᶠ t : ℝ in 𝓝[>] 0, t < xM - xm :=
      nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr h.xm_lt_xM))
    obtain ⟨t, ht1, ht2, ht0⟩ := (hpos.and (hlt_xM.and self_mem_nhdsWithin)).exists
    rw [h.deriv_phi_xm, sub_zero] at ht1
    refine ⟨xm + t, ⟨by linarith [show 0 < t from ht0], by linarith⟩, ?_⟩
    exact (mul_pos_iff_of_pos_left (inv_pos.mpr ht0)).mp ht1
  obtain ⟨x₁, hx₁, hdx₁⟩ := hpos_near
  by_contra! hle
  have hlt : deriv φ x < 0 := lt_of_le_of_ne hle (h.deriv_phi_ne_zero_mid hx1 hx2)
  have hxI := h.mem_I_of_Ioo_mid hx1 hx2
  have hx₁I := h.mem_I_of_Ioo_mid hx₁.1 hx₁.2
  rcases le_total x x₁ with hxx₁ | hx₁x
  · have hsub : Icc x x₁ ⊆ I := Icc_subset_segment.trans (h.convex_I.segment_subset hxI hx₁I)
    obtain ⟨c, hc, hcz⟩ := intermediate_value_Icc hxx₁
      (h.continuousOn_deriv_phi.mono hsub) ⟨hlt.le, hdx₁.le⟩
    exact h.deriv_phi_ne_zero_mid (hx1.trans_le hc.1) (hc.2.trans_lt hx₁.2) hcz
  · have hsub : Icc x₁ x ⊆ I := Icc_subset_segment.trans (h.convex_I.segment_subset hx₁I hxI)
    obtain ⟨c, hc, hcz⟩ := intermediate_value_Icc' hx₁x
      (h.continuousOn_deriv_phi.mono hsub) ⟨hlt.le, hdx₁.le⟩
    exact h.deriv_phi_ne_zero_mid (hx₁.1.trans_le hc.1) (hc.2.trans_lt hx2) hcz

/-- On the right branch `x ∈ I ∩ (xM, ∞)`, `φ'(x) < 0`. -/
lemma deriv_neg_right {x : ℝ} (hxI : x ∈ I) (hx : xM < x) : deriv φ x < 0 := by
  have hd : HasDerivAt (deriv φ) (deriv (deriv φ) xM) xM :=
    (h.differentiableAt_deriv_phi h.xM_mem).hasDerivAt
  have hlim := hd.tendsto_slope_zero_right
  have hneg_near : ∃ x₁ ∈ I, xM < x₁ ∧ deriv φ x₁ < 0 := by
    have hneg : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ * (deriv φ (xM + t) - deriv φ xM) < 0 :=
      hlim (Iio_mem_nhds h.max_nondegen)
    have hmemI : ∀ᶠ t : ℝ in 𝓝[>] 0, xM + t ∈ I := by
      have hcont : ContinuousAt (fun t : ℝ ↦ xM + t) 0 := continuousAt_const.add continuousAt_id
      exact nhdsWithin_le_nhds (hcont.preimage_mem_nhds (by simpa using h.open_I.mem_nhds h.xM_mem))
    obtain ⟨t, ht1, htI, ht0⟩ := (hneg.and (hmemI.and self_mem_nhdsWithin)).exists
    rw [h.deriv_phi_xM, sub_zero] at ht1
    refine ⟨xM + t, htI, by linarith [show 0 < t from ht0], ?_⟩
    have ht_pos : 0 < t := ht0
    have := mul_neg_of_neg_of_pos ht1 ht_pos
    have heq : t⁻¹ * deriv φ (xM + t) * t = deriv φ (xM + t) := by
      field_simp [ht_pos.ne']
    linarith
  obtain ⟨x₁, hx₁I, hx₁, hdx₁⟩ := hneg_near
  by_contra! hge
  have hpos : 0 < deriv φ x := lt_of_le_of_ne hge (h.deriv_phi_ne_zero_right hxI hx).symm
  rcases le_total x x₁ with hxx₁ | hx₁x
  · have hsub : Icc x x₁ ⊆ I := Icc_subset_segment.trans (h.convex_I.segment_subset hxI hx₁I)
    obtain ⟨c, hc, hcz⟩ := intermediate_value_Icc' hxx₁
      (h.continuousOn_deriv_phi.mono hsub) ⟨hdx₁.le, hpos.le⟩
    exact h.deriv_phi_ne_zero_right (hsub hc) (lt_of_lt_of_le hx hc.1) hcz
  · have hsub : Icc x₁ x ⊆ I := Icc_subset_segment.trans (h.convex_I.segment_subset hx₁I hxI)
    obtain ⟨c, hc, hcz⟩ := intermediate_value_Icc hx₁x
      (h.continuousOn_deriv_phi.mono hsub) ⟨hdx₁.le, hpos.le⟩
    exact h.deriv_phi_ne_zero_right (hsub hc) (lt_of_lt_of_le hx₁ hc.1) hcz

lemma partialX_add_partialY_mul_deriv {x : ℝ} (hx : x ∈ I) :
    partialX f x (φ x) + partialY f x (φ x) * deriv φ x = 0 := by
  have hcomp : HasDerivAt (fun u ↦ f u (φ u))
      (partialX f x (φ x) * 1 + partialY f x (φ x) * deriv φ x) x := by
    have hcurve : HasDerivAt (fun u ↦ (u, φ u)) (1, deriv φ x) x :=
      (hasDerivAt_id' x).prodMk (h.differentiableAt_phi hx).hasDerivAt
    simpa [Function.comp_def, smul_eq_mul] using
      (h.hasFDerivAt_f hx (h.phi_mem_J x hx)).comp_hasDerivAt x hcurve
  have hzero : HasDerivAt (fun u ↦ f u (φ u)) 0 x :=
    (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (h.open_I.mem_nhds hx) fun u hu ↦ h.f_phi_eq_zero hu)
  simpa only [mul_one] using hcomp.unique hzero

/-- Everywhere along the critical manifold `S ∩ (I ×ˢ J)`, `∂_y f(x, φ x) < 0`. -/
lemma partialY_neg_on_manifold {x : ℝ} (hx : x ∈ I) : partialY f x (φ x) < 0 := by
  have hlt : ∀ t ∈ I, t ≠ xm → t ≠ xM → partialY f t (φ t) < 0 := fun t ht htm htM ↦ by
    have hid := h.partialX_add_partialY_mul_deriv ht
    rcases lt_trichotomy t xm with ht1 | rfl | ht2
    · have h1 := h.attracting_left t ht ht1
      have h2 := h.deriv_neg_left ht ht1
      nlinarith
    · exact absurd rfl htm
    · rcases lt_trichotomy t xM with ht3 | rfl | ht4
      · have h1 := h.repelling_mid t ht2 ht3
        have h2 := h.deriv_pos_mid ht2 ht3
        nlinarith
      · exact absurd rfl htM
      · have h1 := h.attracting_right t ht ht4
        have h2 := h.deriv_neg_right ht ht4
        nlinarith
  have hle : partialY f x (φ x) ≤ 0 := by
    by_cases hxm : x = xm
    · subst hxm
      have hlt_ev : ∀ᶠ t in 𝓝[<] x, partialY f t (φ t) < 0 := by
        have hmem : ∀ᶠ t in 𝓝[<] x, t ∈ I :=
          nhdsWithin_le_nhds (h.open_I.mem_nhds hx)
        filter_upwards [hmem, self_mem_nhdsWithin] with t htI (ht : t < x)
        exact hlt t htI ht.ne (ht.trans h.xm_lt_xM).ne
      exact le_of_tendsto
        ((h.continuousOn_partialY_f.continuousAt (h.open_I.mem_nhds hx)).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Iio x)))
        (hlt_ev.mono fun _ ht ↦ ht.le)
    · by_cases hxM : x = xM
      · subst hxM
        have hlt_ev : ∀ᶠ t in 𝓝[>] x, partialY f t (φ t) < 0 := by
          have hmem : ∀ᶠ t in 𝓝[>] x, t ∈ I :=
            nhdsWithin_le_nhds (h.open_I.mem_nhds hx)
          filter_upwards [hmem, self_mem_nhdsWithin] with t htI (ht : x < t)
          exact hlt t htI (h.xm_lt_xM.trans ht).ne' ht.ne'
        exact le_of_tendsto
          ((h.continuousOn_partialY_f.continuousAt (h.open_I.mem_nhds hx)).tendsto.mono_left
            (nhdsWithin_le_nhds (s := Ioi x)))
          (hlt_ev.mono fun _ ht ↦ ht.le)
      · exact (hlt x hx hxm hxM).le
  by_cases hxm : x = xm
  · subst hxm; exact lt_of_le_of_ne hle h.fold_fy_xm
  · by_cases hxM : x = xM
    · subst hxM; exact lt_of_le_of_ne hle h.fold_fy_xM
    · exact hlt x hx hxm hxM

lemma g_neg_left {x : ℝ} (hxI : x ∈ I) (hx : x < xm) : g x (φ x) < 0 := by
  have hs := h.slow_flow_left x hxI hx
  have hd := h.deriv_neg_left hxI hx
  rcases div_pos_iff.mp hs with ⟨_, h2⟩ | ⟨h1, _⟩
  · exact absurd h2 hd.not_gt
  · exact h1

lemma g_pos_right {x : ℝ} (hxI : x ∈ I) (hx : xM < x) : 0 < g x (φ x) := by
  have hs := h.slow_flow_right x hxI hx
  have hd := h.deriv_neg_right hxI hx
  rcases div_neg_iff.mp hs with ⟨h1, _⟩ | ⟨_, h2⟩
  · exact h1
  · exact absurd h2 hd.not_gt

lemma g_xm_neg : g xm (φ xm) < 0 := by
  have hcont : ContinuousOn (fun t ↦ g t (φ t)) I :=
    h.smooth_g.continuousOn.comp (continuousOn_id.prodMk h.continuousOn_phi)
      fun t ht ↦ ⟨ht, h.phi_mem_J t ht⟩
  have hle : g xm (φ xm) ≤ 0 := by
    refine le_of_tendsto
      ((hcont.continuousAt (h.open_I.mem_nhds h.xm_mem)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Iio xm))) ?_
    have hmem : ∀ᶠ t in 𝓝[<] xm, t ∈ I :=
      nhdsWithin_le_nhds (h.open_I.mem_nhds h.xm_mem)
    filter_upwards [hmem, self_mem_nhdsWithin] with t htI (ht : t < xm)
    exact (h.g_neg_left htI ht).le
  exact lt_of_le_of_ne hle h.fold_g_xm

lemma g_xM_pos : 0 < g xM (φ xM) := by
  have hcont : ContinuousOn (fun t ↦ g t (φ t)) I :=
    h.smooth_g.continuousOn.comp (continuousOn_id.prodMk h.continuousOn_phi)
      fun t ht ↦ ⟨ht, h.phi_mem_J t ht⟩
  have hge : 0 ≤ g xM (φ xM) := by
    refine ge_of_tendsto
      ((hcont.continuousAt (h.open_I.mem_nhds h.xM_mem)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi xM))) ?_
    have hmem : ∀ᶠ t in 𝓝[>] xM, t ∈ I :=
      nhdsWithin_le_nhds (h.open_I.mem_nhds h.xM_mem)
    filter_upwards [hmem, self_mem_nhdsWithin] with t htI (ht : xM < t)
    exact (h.g_pos_right htI ht).le
  exact lt_of_le_of_ne hge h.fold_g_xM.symm

lemma g_neg_le_xm {x : ℝ} (hxI : x ∈ I) (hx : x ≤ xm) : g x (φ x) < 0 := by
  rcases hx.lt_or_eq with hlt | rfl
  · exact h.g_neg_left hxI hlt
  · exact h.g_xm_neg

lemma g_pos_ge_xM {x : ℝ} (hxI : x ∈ I) (hx : xM ≤ x) : 0 < g x (φ x) := by
  rcases hx.lt_or_eq with hlt | rfl
  · exact h.g_pos_right hxI hlt
  · exact h.g_xM_pos

/-- Unique equilibrium on `S_m` when `g(x, y) = (x + μ * y + λ) * m(x, y)` or directly
`g(x, y) = x + μ * y + λ` inside `I ×ˢ J`. -/
theorem existsUnique_equilibrium_affine {μ lam : ℝ}
    (hg_eq : ∀ x ∈ I, ∀ y ∈ J, g x y = x + μ * y + lam)
    (hmu_small : ∀ x ∈ Icc xm xM, 0 < 1 + μ * deriv φ x) {ε : ℝ} :
    ∃! p : ℝ × ℝ, p ∈ I ×ˢ J ∧ slowFastField ε f g p = 0 ∧
      xm < p.1 ∧ p.1 < xM ∧ p.2 = φ p.1 := by
  have hcont : ContinuousOn (fun t ↦ g t (φ t)) (Icc xm xM) :=
    (h.smooth_g.continuousOn.comp (continuousOn_id.prodMk h.continuousOn_phi)
      fun t ht ↦ ⟨ht, h.phi_mem_J t ht⟩).mono fun t ht ↦
      h.Icc_sub_I ⟨h.xA_lt_xm.le.trans ht.1, ht.2.trans h.xM_lt_xC.le⟩
  obtain ⟨xStar, hxStar_mem, hgx⟩ := intermediate_value_Ioo h.xm_lt_xM.le hcont
    ⟨h.g_xm_neg, h.g_xM_pos⟩
  have hxStar_I := h.mem_I_of_Ioo_mid hxStar_mem.1 hxStar_mem.2
  have hE : slowFastField ε f g (xStar, φ xStar) = 0 := by
    ext <;> simp [slowFastField_apply, h.f_phi_eq_zero hxStar_I, hgx]
  refine ⟨(xStar, φ xStar),
    ⟨⟨hxStar_I, h.phi_mem_J xStar hxStar_I⟩, hE, hxStar_mem.1, hxStar_mem.2, rfl⟩, ?_⟩
  rintro ⟨x, y⟩ ⟨hpIJ, heq, hx1, hx2, hy⟩
  dsimp only at hx1 hx2 hy
  subst y
  have hx_eq : g x (φ x) = 0 := by simpa [slowFastField_apply] using congrArg Prod.snd heq
  have hxStar_eq : g xStar (φ xStar) = 0 := by
    simpa [slowFastField_apply] using congrArg Prod.snd hE
  have hIcc : Icc xm xM ⊆ I := fun t ht ↦
    h.Icc_sub_I ⟨h.xA_lt_xm.le.trans ht.1, ht.2.trans h.xM_lt_xC.le⟩
  have hmono : StrictMonoOn (fun t ↦ g t (φ t)) (Icc xm xM) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc xm xM) hcont fun t ht ↦ ?_
    have htI : t ∈ I := hIcc (interior_subset ht)
    have hd : HasDerivAt (fun s ↦ s + μ * φ s + lam) (1 + μ * deriv φ t) t :=
      (((hasDerivAt_id' t).add ((h.differentiableAt_phi htI).hasDerivAt.const_mul μ)).add_const
        lam)
    have hev : (fun s ↦ g s (φ s)) =ᶠ[𝓝 t] fun s ↦ s + μ * φ s + lam := by
      filter_upwards [h.open_I.mem_nhds htI] with s hs
      exact hg_eq s hs (φ s) (h.phi_mem_J s hs)
    rw [hev.deriv_eq, hd.deriv]
    exact hmu_small t (interior_subset ht)
  have hxeq : x = xStar := by
    rcases lt_trichotomy x xStar with hlt | rfl | hgt
    · exact absurd (hx_eq.trans hxStar_eq.symm)
        (hmono ⟨hx1.le, hx2.le⟩ (Ioo_subset_Icc_self hxStar_mem) hlt).ne
    · rfl
    · exact absurd (hxStar_eq.trans hx_eq.symm)
        (hmono (Ioo_subset_Icc_self hxStar_mem) ⟨hx1.le, hx2.le⟩ hgt).ne
  rw [hxeq]

/-- Under `IsRelaxationOscillatorOn` and `g x y = x + μ * y + λ` inside `I ×ˢ J` with
`0 < 1 + μ * φ'(x)` on `[xm, xM]`, the unique equilibrium `E = (x*, φ x*) ∈ I ×ˢ J` is not
Lyapunov stable for every `ε > 0` satisfying `0 < ∂_x f(x*, φ x*) / ε + μ`. -/
theorem not_isLyapunovStable_equilibrium_affine {μ lam ε : ℝ}
    (hg_eq : ∀ x ∈ I, ∀ y ∈ J, g x y = x + μ * y + lam)
    (hmu_small : ∀ x ∈ Icc xm xM, 0 < 1 + μ * deriv φ x)
    (hε_pos : 0 < ε)
    (hε_small : ∀ x ∈ Ioo xm xM, g x (φ x) = 0 → 0 < partialX f x (φ x) / ε + μ) :
    ∃ E : ℝ × ℝ, E ∈ I ×ˢ J ∧ slowFastField ε f g E = 0 ∧
      xm < E.1 ∧ E.1 < xM ∧ E.2 = φ E.1 ∧
      ¬ IsLyapunovStable (slowFastField ε f g) E := by
  obtain ⟨E, ⟨hE_IJ, hE0, hE1, hE2, hE3⟩, _⟩ :=
    h.existsUnique_equilibrium_affine (ε := ε) hg_eq hmu_small
  refine ⟨E, hE_IJ, hE0, hE1, hE2, hE3, ?_⟩
  have hgE : g E.1 (φ E.1) = 0 := by
    have := congrArg Prod.snd hE0
    simpa [slowFastField_apply, hE3] using this
  let M : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => partialX f E.1 E.2 / ε
      | 0, 1 => partialY f E.1 E.2 / ε
      | 1, 0 => 1
      | 1, 1 => μ
  have hIJ_open : IsOpen (I ×ˢ J) := h.open_I.prod h.open_J
  have hv_c1 : ContDiffAt ℝ 1 (slowFastField ε f g) E := by
    have hf1 : ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ f p.1 p.2 / ε) E :=
      ((h.smooth_f.contDiffAt (hIJ_open.mem_nhds hE_IJ)).of_le (by simp)).div_const ε
    have hg1 : ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ g p.1 p.2) E :=
      (h.smooth_g.contDiffAt (hIJ_open.mem_nhds hE_IJ)).of_le (by simp)
    exact hf1.prodMk hg1
  have hv' : HasFDerivAt (slowFastField ε f g) (prodMatrixCLM M) E := by
    have hf' : HasFDerivAt (fun p : ℝ × ℝ ↦ f p.1 p.2 / ε)
        ((ε⁻¹) • (partialX f E.1 E.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
          partialY f E.1 E.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)) E := by
      have hm := (h.hasFDerivAt_f hE_IJ.1 hE_IJ.2).const_mul (ε⁻¹)
      refine hm.congr_of_eventuallyEq (Eventually.of_forall fun p ↦ ?_)
      simp [div_eq_mul_inv, mul_comm]
    have hg' : HasFDerivAt (fun p : ℝ × ℝ ↦ g p.1 p.2)
        ((1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + μ • ContinuousLinearMap.snd ℝ ℝ ℝ) E := by
      have hd := ((ContinuousLinearMap.fst ℝ ℝ ℝ +
        μ • ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := E)).add_const lam
      refine (hd.congr_of_eventuallyEq ?_).congr_fderiv ?_
      · filter_upwards [hIJ_open.mem_nhds hE_IJ] with p hp
        exact hg_eq p.1 hp.1 p.2 hp.2
      · refine ContinuousLinearMap.ext fun p ↦ ?_; simp [one_smul]
    have hpair := hf'.prodMk hg'
    refine hpair.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun p ↦ ?_
    ext <;> simp [M, prodMatrixCLM_apply, div_eq_mul_inv]; ring
  have htr : 0 < M.trace := by
    have ht := hε_small E.1 ⟨hE1, hE2⟩ hgE
    rw [Matrix.trace_fin_two]
    simpa [M, hE3] using ht
  have hdet : 0 < M.det := by
    have hfx : 0 < partialX f E.1 (φ E.1) := h.repelling_mid E.1 hE1 hE2
    have hφ' : 0 < deriv φ E.1 := h.deriv_pos_mid hE1 hE2
    have hid := h.partialX_add_partialY_mul_deriv hE_IJ.1
    have hmu1 : 0 < 1 + μ * deriv φ E.1 := hmu_small E.1 ⟨hE1.le, hE2.le⟩
    have hfy_eq : partialY f E.1 (φ E.1) = -(partialX f E.1 (φ E.1)) / deriv φ E.1 := by
      field_simp [hφ'.ne']; linarith
    rw [Matrix.det_fin_two]
    dsimp [M]
    rw [hE3, hfy_eq]
    have hcalc : partialX f E.1 (φ E.1) / ε * μ -
        (-partialX f E.1 (φ E.1) / deriv φ E.1) / ε * 1 =
        (partialX f E.1 (φ E.1) / (ε * deriv φ E.1)) * (1 + μ * deriv φ E.1) := by
      field_simp [hε_pos.ne', hφ'.ne']; ring
    rw [hcalc]
    exact mul_pos (div_pos hfx (mul_pos hε_pos hφ')) hmu1
  exact not_isLyapunovStable_of_contDiffAt_trace_pos_det_pos hE0 hv_c1 hv' htr hdet


/-- On `I ×ˢ J`, multiplying `f` by `x` and `g` by `y` preserves `IsRelaxationOscillatorOn`
whenever `I ⊆ Ioi 0` and `J ⊆ Ioi 0` (the mass-action CRN realization of planar relaxation
oscillators). -/
theorem mul_coords (hI_pos : I ⊆ Ioi 0) (hJ_pos : J ⊆ Ioi 0) :
    IsRelaxationOscillatorOn I J
      (fun x y ↦ f x y * x) (fun x y ↦ g x y * y) φ xA xm xM xC := by
  have hx_pos : ∀ x ∈ I, 0 < x := fun x hx ↦ hI_pos hx
  have hphi_pos : ∀ x ∈ I, 0 < φ x := fun x hx ↦ hJ_pos (h.phi_mem_J x hx)
  have hpx : ∀ x ∈ I, ∀ y ∈ J, partialX (fun u v ↦ f u v * u) x y =
      partialX f x y * x + f x y := fun x hx y hy ↦ by
    rw [partialX_def, partialX_def]
    have hf1 : HasDerivAt (fun u ↦ f u y) (partialX f x y) x := by
      have h1 : HasDerivAt (fun u : ℝ ↦ (u, y)) (1, 0) x :=
        (hasDerivAt_id' x).prodMk (hasDerivAt_const x y)
      have hc := (h.hasFDerivAt_f hx hy).comp_hasDerivAt x h1
      simpa [Function.comp_def, smul_eq_mul] using hc
    have hmul := hf1.fun_mul (hasDerivAt_id' x)
    rw [hmul.deriv, partialX_def]; ring
  have hpy : ∀ x ∈ I, ∀ y ∈ J, partialY (fun u v ↦ f u v * u) x y =
      partialY f x y * x := fun x hx y hy ↦ by
    rw [partialY_def, partialY_def]
    have hf2 : HasDerivAt (fun v ↦ f x v) (partialY f x y) y := by
      have h1 : HasDerivAt (fun v : ℝ ↦ (x, v)) (0, 1) y :=
        (hasDerivAt_const y x).prodMk (hasDerivAt_id' y)
      have hc := (h.hasFDerivAt_f hx hy).comp_hasDerivAt y h1
      simpa [Function.comp_def, smul_eq_mul] using hc
    exact (hf2.mul_const x).deriv
  have hpxx_fold : ∀ {x₀ : ℝ} (hx₀ : x₀ ∈ I), deriv φ x₀ = 0 →
      partialXX (fun u v ↦ f u v * u) x₀ (φ x₀) = partialXX f x₀ (φ x₀) * x₀ := by
    intro x₀ hx₀ hφ0
    have hy₀ : φ x₀ ∈ J := h.phi_mem_J x₀ hx₀
    have hf0 : f x₀ (φ x₀) = 0 := h.f_phi_eq_zero hx₀
    have hfx0 : partialX f x₀ (φ x₀) = 0 := by
      have hid := h.partialX_add_partialY_mul_deriv hx₀
      rw [hφ0, mul_zero, add_zero] at hid
      exact hid
    have hfx_diff : HasDerivAt (fun u ↦ partialX f u (φ x₀)) (partialXX f x₀ (φ x₀)) x₀ := by
      have hdiff_at : DifferentiableAt ℝ (fun u ↦ partialX f u (φ x₀)) x₀ := by
        have hda : DifferentiableAt ℝ
            (fun u ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ f q.1 q.2) (u, φ x₀) (1, 0)) x₀ := by
          have hc0 : ContDiffAt ℝ ⊤ (fun q : ℝ × ℝ ↦ f q.1 q.2) (x₀, φ x₀) :=
            h.smooth_f.contDiffAt ((h.open_I.prod h.open_J).mem_nhds ⟨hx₀, hy₀⟩)
          have hf1 : ContDiffAt ℝ 1
              (fun p : ℝ × ℝ ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ f q.1 q.2) p (1, 0)) (x₀, φ x₀) :=
            (hc0.fderiv_right (m := 1) (by simp)).clm_apply contDiffAt_const
          have hpair : ContDiffAt ℝ 1 (fun u : ℝ ↦ (u, φ x₀)) x₀ :=
            contDiffAt_id.prodMk contDiffAt_const
          exact (hf1.comp x₀ hpair).differentiableAt (by simp)
        refine hda.congr_of_eventuallyEq ?_
        filter_upwards [h.open_I.mem_nhds hx₀] with u hu
        have hd := (h.hasFDerivAt_f hu hy₀).fderiv
        simp [hd]
      rw [partialXX_def]
      exact hdiff_at.hasDerivAt
    have hf_diff : HasDerivAt (fun u ↦ f u (φ x₀)) (partialX f x₀ (φ x₀)) x₀ := by
      have h1 : HasDerivAt (fun u : ℝ ↦ (u, φ x₀)) (1, 0) x₀ :=
        (hasDerivAt_id' x₀).prodMk (hasDerivAt_const x₀ (φ x₀))
      simpa [Function.comp_def, smul_eq_mul] using
        (h.hasFDerivAt_f hx₀ hy₀).comp_hasDerivAt x₀ h1
    have hsum := (hfx_diff.fun_mul (hasDerivAt_id' x₀)).fun_add hf_diff
    have hev : (fun u ↦ partialX (fun a b ↦ f a b * a) u (φ x₀)) =ᶠ[𝓝 x₀]
        fun u ↦ partialX f u (φ x₀) * u + f u (φ x₀) := by
      filter_upwards [h.open_I.mem_nhds hx₀] with u hu
      exact hpx u hu (φ x₀) hy₀
    rw [partialXX_def, hev.deriv_eq]
    have hval := hsum.deriv
    rw [hval, hfx0]; ring
  refine
    { open_I := h.open_I
      convex_I := h.convex_I
      open_J := h.open_J
      xA_lt_xm := h.xA_lt_xm
      xm_lt_xM := h.xm_lt_xM
      xM_lt_xC := h.xM_lt_xC
      Icc_sub_I := h.Icc_sub_I
      phi_mem_J := h.phi_mem_J
      smooth_f := h.smooth_f.mul contDiffOn_fst
      smooth_g := h.smooth_g.mul contDiffOn_snd
      smooth_phi := h.smooth_phi
      critical_manifold_iff := fun x hx y _hy ↦ by
        rw [mul_eq_zero, or_iff_left (hx_pos x hx).ne']
        exact h.critical_manifold_iff x hx y _hy
      deriv_phi_eq_zero_iff := h.deriv_phi_eq_zero_iff
      min_nondegen := h.min_nondegen
      max_nondegen := h.max_nondegen
      anchor_left := h.anchor_left
      anchor_right := h.anchor_right
      attracting_left := fun x hx hx_lt ↦ by
        rw [hpx x hx (φ x) (h.phi_mem_J x hx), h.f_phi_eq_zero hx, add_zero]
        exact mul_neg_of_neg_of_pos (h.attracting_left x hx hx_lt) (hx_pos x hx)
      repelling_mid := fun x hx1 hx2 ↦ by
        have hxI := h.mem_I_of_Ioo_mid hx1 hx2
        rw [hpx x hxI (φ x) (h.phi_mem_J x hxI), h.f_phi_eq_zero hxI, add_zero]
        exact mul_pos (h.repelling_mid x hx1 hx2) (hx_pos x hxI)
      attracting_right := fun x hx hx_gt ↦ by
        rw [hpx x hx (φ x) (h.phi_mem_J x hx), h.f_phi_eq_zero hx, add_zero]
        exact mul_neg_of_neg_of_pos (h.attracting_right x hx hx_gt) (hx_pos x hx)
      fold_fxx_xm := by
        rw [hpxx_fold h.xm_mem h.deriv_phi_xm]
        exact mul_ne_zero h.fold_fxx_xm (hx_pos xm h.xm_mem).ne'
      fold_fy_xm := by
        rw [hpy xm h.xm_mem (φ xm) (h.phi_mem_J xm h.xm_mem)]
        exact mul_ne_zero h.fold_fy_xm (hx_pos xm h.xm_mem).ne'
      fold_g_xm := mul_ne_zero h.fold_g_xm (hphi_pos xm h.xm_mem).ne'
      fold_fxx_xM := by
        rw [hpxx_fold h.xM_mem h.deriv_phi_xM]
        exact mul_ne_zero h.fold_fxx_xM (hx_pos xM h.xM_mem).ne'
      fold_fy_xM := by
        rw [hpy xM h.xM_mem (φ xM) (h.phi_mem_J xM h.xM_mem)]
        exact mul_ne_zero h.fold_fy_xM (hx_pos xM h.xM_mem).ne'
      fold_g_xM := mul_ne_zero h.fold_g_xM (hphi_pos xM h.xM_mem).ne'
      slow_flow_left := fun x hx hx_lt ↦ by
        rw [mul_div_right_comm]
        exact mul_pos (h.slow_flow_left x hx hx_lt) (hphi_pos x hx)
      slow_flow_right := fun x hx hx_gt ↦ by
        rw [mul_div_right_comm]
        exact mul_neg_of_neg_of_pos (h.slow_flow_right x hx hx_gt) (hphi_pos x hx) }

end IsRelaxationOscillatorOn

end DomainOscillator

/-! ## 2. Concrete Positive-Quadrant CRN Witness -/

section CrnWitness

/-- The shifted cubic CRN system
`f_crn(x, y) = shiftedCubicF x y * x`, `g_crn(x, y) = shiftedCubicG x y * y` satisfies
`IsRelaxationOscillatorOn (Ioo 0 (505 / 100)) (Ioi 0)` unconditionally under standard Lean
axioms. -/
theorem shiftedCubic_crn_setupOn :
    IsRelaxationOscillatorOn (Ioo (0 : ℝ) (505 / 100)) (Ioi (0 : ℝ))
      (fun x y ↦ shiftedCubicF x y * x) (fun x y ↦ shiftedCubicG x y * y)
      shiftedCubicPhi 1 2 4 5 := by
  have hbase := isRelaxationOscillator_shiftedCubic.1.toOn
  have hsub : IsRelaxationOscillatorOn (Ioo (0 : ℝ) (505 / 100)) (Ioi (0 : ℝ))
      shiftedCubicF shiftedCubicG shiftedCubicPhi 1 2 4 5 :=
    { open_I := isOpen_Ioo
      convex_I := convex_Ioo _ _
      open_J := isOpen_Ioi
      xA_lt_xm := hbase.xA_lt_xm
      xm_lt_xM := hbase.xm_lt_xM
      xM_lt_xC := hbase.xM_lt_xC
      Icc_sub_I := fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
      phi_mem_J := fun x hx ↦ by
        rw [mem_Ioi]
        have hfact : shiftedCubicPhi x = (x - 2) ^ 2 * (5 - x) + 1 := by
          rw [shiftedCubicPhi_apply]; ring
        rw [hfact]
        rcases le_or_gt x 5 with hle | hgt
        · have : 0 ≤ (x - 2) ^ 2 * (5 - x) := mul_nonneg (sq_nonneg _) (by linarith)
          linarith
        · have hx2 : (x - 2) ^ 2 < (305 / 100 : ℝ) ^ 2 := by
            rw [mem_Ioo] at hx
            nlinarith [hx.2]
          have hx5 : 5 - x > -(5 / 100 : ℝ) := by
            rw [mem_Ioo] at hx; linarith [hx.2]
          nlinarith [sq_nonneg (x - 2)]
      smooth_f := hbase.smooth_f.mono (fun _ _ ↦ ⟨mem_univ _, mem_univ _⟩)
      smooth_g := hbase.smooth_g.mono (fun _ _ ↦ ⟨mem_univ _, mem_univ _⟩)
      smooth_phi := hbase.smooth_phi.mono (subset_univ _)
      critical_manifold_iff := fun x _ y _ ↦
        hbase.critical_manifold_iff x (mem_univ _) y (mem_univ _)
      deriv_phi_eq_zero_iff := fun x _ ↦ hbase.deriv_phi_eq_zero_iff x (mem_univ _)
      min_nondegen := hbase.min_nondegen
      max_nondegen := hbase.max_nondegen
      anchor_left := hbase.anchor_left
      anchor_right := hbase.anchor_right
      attracting_left := fun x _ hx ↦ hbase.attracting_left x (mem_univ _) hx
      repelling_mid := hbase.repelling_mid
      attracting_right := fun x _ hx ↦ hbase.attracting_right x (mem_univ _) hx
      fold_fxx_xm := hbase.fold_fxx_xm
      fold_fy_xm := hbase.fold_fy_xm
      fold_g_xm := hbase.fold_g_xm
      fold_fxx_xM := hbase.fold_fxx_xM
      fold_fy_xM := hbase.fold_fy_xM
      fold_g_xM := hbase.fold_g_xM
      slow_flow_left := fun x _ hx ↦ hbase.slow_flow_left x (mem_univ _) hx
      slow_flow_right := fun x _ hx ↦ hbase.slow_flow_right x (mem_univ _) hx }
  exact hsub.mul_coords (fun x hx ↦ hx.1) (fun y hy ↦ hy)

end CrnWitness

end ODE

end

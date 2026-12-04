/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.OneDimensionalExtension.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Restriction

import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Interface Gluing and Piecewise Sobolev Assembly in One Dimension

This module formalizes weak-derivative interface gluing across isolated points and finite
partitions in one dimension, together with higher-order piecewise Sobolev assembly and subdomain
restriction helpers over `TauCeti.Wkp`.

## Main declarations

* **Interface gluing:** `OneDimensionalSobolev.hasWeakLineDerivOn_split_of_continuousOn`,
  `OneDimensionalSobolev.hasWeakLineDerivOn_split_at`,
  `OneDimensionalSobolev.hasWeakLineDerivOn_split_of_continuousAt_ae`,
  `OneDimensionalSobolev.hasWeakLineDerivOn_of_compl_finset`,
  `OneDimensionalSobolev.hasWeakLineDerivOn_compl_range_of_intervals`,
  `OneDimensionalSobolev.hasWeakLineDerivOn_piecewise`,
  `OneDimensionalSobolev.hasWeakLineDerivOn_piecewise_intervals`.
* **Piecewise `W^{k,p}` assembly & restriction helpers:**
  `OneDimensionalSobolev.exists_wkp_of_piecewise_hasWeakLineDerivOn`,
  `OneDimensionalSobolev.exists_wkp_of_piecewise_intervals_hasWeakLineDerivOn`,
  `OneDimensionalSobolev.derivWkp_restrictL`, `OneDimensionalSobolev.partialIter_restrictL_ae`,
  `OneDimensionalSobolev.exists_lowerOrder_of_le`,
  `OneDimensionalSobolev.exists_ofExponentLE_interval`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti TopologicalSpace intervalIntegral
open scoped ContDiff Distributions ENNReal Interval Topology

namespace OneDimensionalSobolev


/-! ### Section 1: Interface gluing of scalar weak derivatives -/

section WeakDerivGluing

private theorem integrableOn_u'_Ioo_of_locallyIntegrableOn {F : Type*} [NormedAddCommGroup F]
    {Omega : Opens ℝ} {u' : ℝ → F} (hu' : LocallyIntegrableOn u' Omega volume)
    {a b : ℝ} (hsub : Icc a b ⊆ Omega) : IntegrableOn u' (Ioo a b) volume :=
  (hu'.integrableOn_compact_subset hsub isCompact_Icc).mono_set Ioo_subset_Icc_self

private theorem integral_deriv_smul_cutoff_eq {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {Omega : Opens ℝ} {c δ₁ : ℝ} (hδ₁ : 0 < δ₁)
    (hIcc : Icc (c - δ₁) (c + δ₁) ⊆ Omega) {u u' g : ℝ → F}
    (hu' : LocallyIntegrableOn u' Omega volume)
    (hneg : HasWeakLineDerivOn volume ⟨Ioo (c - δ₁) c, isOpen_Ioo⟩ u u' 1)
    (hpos : HasWeakLineDerivOn volume ⟨Ioo c (c + δ₁), isOpen_Ioo⟩ u u' 1)
    (hgCont : ContinuousOn g (Icc (c - δ₁) (c + δ₁)))
    (hgAe : u =ᵐ[volume.restrict (Ioo (c - δ₁) (c + δ₁))] g)
    (φ₀ : 𝓓(Omega, ℝ)) (hφ₀Supp : ∀ x ∉ Ioo (c - δ₁) (c + δ₁), (φ₀ : ℝ → ℝ) x = 0) :
    ∫ x, lineDeriv ℝ (φ₀ : ℝ → ℝ) x 1 • u x = -∫ x, (φ₀ : ℝ → ℝ) x • u' x := by
  have := hneg.completeSpace
  have hφ₀cd : ContDiff ℝ 1 (φ₀ : ℝ → ℝ) := φ₀.contDiff.of_le (by simp)
  have hφ₀d : Continuous (deriv (φ₀ : ℝ → ℝ)) := hφ₀cd.continuous_deriv le_rfl
  have hIccL : Icc (c - δ₁) c ⊆ Icc (c - δ₁) (c + δ₁) := Icc_subset_Icc_right (by linarith)
  have hIccR : Icc c (c + δ₁) ⊆ Icc (c - δ₁) (c + δ₁) := Icc_subset_Icc_left (by linarith)
  have hibpL := hneg.integral_deriv_smul_eq_sub
    (integrableOn_u'_Ioo_of_locallyIntegrableOn hu' (hIccL.trans hIcc)) (hgCont.mono hIccL)
    (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right (by linarith)) hgAe)
    (by linarith) hφ₀cd
  have hibpR := hpos.integral_deriv_smul_eq_sub
    (integrableOn_u'_Ioo_of_locallyIntegrableOn hu' (hIccR.trans hIcc)) (hgCont.mono hIccR)
    (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_left (by linarith)) hgAe)
    (by linarith) hφ₀cd
  have h0L : (φ₀ : ℝ → ℝ) (c - δ₁) = 0 := hφ₀Supp _ (by simp)
  have h0R : (φ₀ : ℝ → ℝ) (c + δ₁) = 0 := hφ₀Supp _ (by simp)
  have hderiv_off : ∀ x ∉ Icc (c - δ₁) (c + δ₁), deriv (φ₀ : ℝ → ℝ) x = 0 := by
    intro x hx; rw [mem_Icc, not_and_or, not_le, not_le] at hx
    have hnhds : (φ₀ : ℝ → ℝ) =ᶠ[𝓝 x] fun _ ↦ 0 := by
      rcases hx with hx | hx
      · exact eventually_of_mem (Iio_mem_nhds hx) fun y hy ↦
          hφ₀Supp y fun hm ↦ (hy.trans_le hm.1.le).false
      · exact eventually_of_mem (Ioi_mem_nhds hx) fun y hy ↦
          hφ₀Supp y fun hm ↦ (hm.2.le.trans_lt hy).false
    rw [hnhds.deriv_eq, deriv_const]
  have hL_eq : ∫ x, lineDeriv ℝ (φ₀ : ℝ → ℝ) x 1 • u x =
      ∫ x in (c - δ₁)..(c + δ₁), deriv (φ₀ : ℝ → ℝ) x • g x := by
    simp_rw [TauCeti.lineDeriv_one]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (c - δ₁) (c + δ₁))
      fun x hx ↦ by rw [hderiv_off x hx, zero_smul], integral_Icc_eq_integral_Ioo,
      MeasureTheory.integral_congr_ae (hgAe.mono fun x hx ↦ by rw [hx]),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith)]
  have hR_eq : ∫ x, (φ₀ : ℝ → ℝ) x • u' x =
      ∫ x in (c - δ₁)..(c + δ₁), (φ₀ : ℝ → ℝ) x • u' x := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (c - δ₁) (c + δ₁))
      fun x hx ↦ by rw [hφ₀Supp x (fun h ↦ hx (Ioo_subset_Icc_self h)), zero_smul],
      integral_Icc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith)]
  have hiL : IntervalIntegrable (fun t ↦ deriv (φ₀ : ℝ → ℝ) t • g t) volume (c - δ₁) c := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le (by linarith)]; exact hφ₀d.continuousOn.smul (hgCont.mono hIccL)
  have hiR : IntervalIntegrable (fun t ↦ deriv (φ₀ : ℝ → ℝ) t • g t) volume c (c + δ₁) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le (by linarith)]; exact hφ₀d.continuousOn.smul (hgCont.mono hIccR)
  rw [hL_eq, hR_eq, ← intervalIntegral.integral_add_adjacent_intervals hiL hiR,
    ← intervalIntegral.integral_add_adjacent_intervals (φ₀.integrable_smul hu').intervalIntegrable
      (φ₀.integrable_smul hu').intervalIntegrable,
    hibpL, hibpR, h0L, h0R, zero_smul, zero_smul, sub_zero, zero_sub]
  abel

private theorem exists_testFunction_side_neg {Omega : Opens ℝ} {c δ₂ : ℝ} (hδ₂ : 0 < δ₂)
    {ψ : ℝ → ℝ} (hψCD : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψOne : ∀ y ∈ Ioo (c - δ₂) (c + δ₂), ψ y = 1)
    (φ : 𝓓(Omega, ℝ)) :
    ∃ φN : 𝓓(Omega ⊓ ⟨Iio c, isOpen_Iio⟩, ℝ),
      ∀ x, (φN : ℝ → ℝ) x = if x < c then (1 - ψ x) * (φ : ℝ → ℝ) x else 0 := by
  let f : ℝ → ℝ := fun x ↦ if x < c then (1 - ψ x) * (φ : ℝ → ℝ) x else 0
  have hfCD : ContDiff ℝ (⊤ : ℕ∞) f := contDiff_iff_contDiffAt.2 fun x ↦ by
    rcases lt_or_ge x c with hx | hx
    · have hev : f =ᶠ[𝓝 x] fun y ↦ (1 - ψ y) * (φ : ℝ → ℝ) y :=
        eventually_of_mem (Iio_mem_nhds hx) fun y (hy : y < c) ↦ by simp [f, hy]
      exact (((contDiff_const.sub hψCD).mul φ.contDiff).contDiffAt).congr_of_eventuallyEq hev
    · have hev : f =ᶠ[𝓝 x] fun _ ↦ 0 := by
        refine eventually_of_mem (Ioi_mem_nhds (by linarith : c - δ₂ < x)) fun y hy ↦ ?_
        by_cases hyc : y < c
        · simp [f, hyc, hψOne y ⟨hy, hyc.trans (by linarith)⟩]
        · simp [f, hyc]
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev
  have hfSupp : Function.support f ⊆ Iic (c - δ₂) ∩ Function.support (φ : ℝ → ℝ) := fun x hx ↦ by
    rw [Function.mem_support] at hx
    refine ⟨?_, fun hφx ↦ hx (by simp [f, hφx])⟩
    by_contra hgt; rw [mem_Iic, not_le] at hgt
    by_cases hxc : x < c
    · exact hx (by simp [f, hxc, hψOne x ⟨hgt, hxc.trans (by linarith)⟩])
    · exact hx (by simp [f, hxc])
  have hfTsupp : tsupport f ⊆ ((Omega ⊓ ⟨Iio c, isOpen_Iio⟩ : Opens ℝ) : Set ℝ) := by
    refine (closure_mono hfSupp).trans ((closure_inter_subset_inter_closure _ _).trans ?_)
    rw [isClosed_Iic.closure_eq]
    exact fun x ⟨hxI, hxφ⟩ ↦ ⟨φ.tsupport_subset hxφ, lt_of_le_of_lt hxI (by linarith)⟩
  exact ⟨⟨f, hfCD, φ.hasCompactSupport.mono fun x hx ↦ (hfSupp hx).2, hfTsupp⟩, fun _ ↦ rfl⟩

private theorem exists_testFunction_side_pos {Omega : Opens ℝ} {c δ₂ : ℝ} (hδ₂ : 0 < δ₂)
    {ψ : ℝ → ℝ} (hψCD : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψOne : ∀ y ∈ Ioo (c - δ₂) (c + δ₂), ψ y = 1)
    (φ : 𝓓(Omega, ℝ)) :
    ∃ φP : 𝓓(Omega ⊓ ⟨Ioi c, isOpen_Ioi⟩, ℝ),
      ∀ x, (φP : ℝ → ℝ) x = if c < x then (1 - ψ x) * (φ : ℝ → ℝ) x else 0 := by
  let f : ℝ → ℝ := fun x ↦ if c < x then (1 - ψ x) * (φ : ℝ → ℝ) x else 0
  have hfCD : ContDiff ℝ (⊤ : ℕ∞) f := contDiff_iff_contDiffAt.2 fun x ↦ by
    rcases lt_or_ge c x with hx | hx
    · have hev : f =ᶠ[𝓝 x] fun y ↦ (1 - ψ y) * (φ : ℝ → ℝ) y :=
        eventually_of_mem (Ioi_mem_nhds hx) fun y (hy : c < y) ↦ by simp [f, hy]
      exact (((contDiff_const.sub hψCD).mul φ.contDiff).contDiffAt).congr_of_eventuallyEq hev
    · have hev : f =ᶠ[𝓝 x] fun _ ↦ 0 := by
        refine eventually_of_mem (Iio_mem_nhds (by linarith : x < c + δ₂)) fun y hy ↦ ?_
        by_cases hyc : c < y
        · simp [f, hyc, hψOne y ⟨(by linarith : c - δ₂ < c).trans hyc, hy⟩]
        · simp [f, hyc]
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev
  have hfSupp : Function.support f ⊆ Ici (c + δ₂) ∩ Function.support (φ : ℝ → ℝ) := fun x hx ↦ by
    rw [Function.mem_support] at hx
    refine ⟨?_, fun hφx ↦ hx (by simp [f, hφx])⟩
    by_contra hlt; rw [mem_Ici, not_le] at hlt
    by_cases hxc : c < x
    · exact hx (by simp [f, hxc, hψOne x ⟨(by linarith : c - δ₂ < c).trans hxc, hlt⟩])
    · exact hx (by simp [f, hxc])
  have hfTsupp : tsupport f ⊆ ((Omega ⊓ ⟨Ioi c, isOpen_Ioi⟩ : Opens ℝ) : Set ℝ) := by
    refine (closure_mono hfSupp).trans ((closure_inter_subset_inter_closure _ _).trans ?_)
    rw [isClosed_Ici.closure_eq]
    exact fun x ⟨hxI, hxφ⟩ ↦ ⟨φ.tsupport_subset hxφ, lt_of_lt_of_le (by linarith) hxI⟩
  exact ⟨⟨f, hfCD, φ.hasCompactSupport.mono fun x hx ↦ (hfSupp hx).2, hfTsupp⟩, fun _ ↦ rfl⟩

/-- **One-dimensional interface gluing (Part (i)).** If `u` and `u'` are locally integrable on an
open set `Ω ⊆ ℝ`, `u'` is the weak derivative of `u` along `1` on `Ω ∩ (-∞, c)` and on
`Ω ∩ (c, ∞)`, and `u` agrees almost everywhere on a neighborhood `(c - δ, c + δ) ⊆ Ω` of `c` with
a continuous function `g`, then `u'` is the weak derivative of `u` along `1` on all of `Ω`. -/
theorem hasWeakLineDerivOn_split_of_continuousOn
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Omega : Opens ℝ} {c : ℝ} {u u' : ℝ → F}
    (hu : LocallyIntegrableOn u Omega volume)
    (hu' : LocallyIntegrableOn u' Omega volume)
    (hneg : HasWeakLineDerivOn volume (Omega ⊓ ⟨Iio c, isOpen_Iio⟩) u u' 1)
    (hpos : HasWeakLineDerivOn volume (Omega ⊓ ⟨Ioi c, isOpen_Ioi⟩) u u' 1)
    (hcont : ∃ δ > 0, Ioo (c - δ) (c + δ) ⊆ Omega ∧
      ∃ g : ℝ → F, ContinuousOn g (Ioo (c - δ) (c + δ)) ∧
        u =ᵐ[volume.restrict (Ioo (c - δ) (c + δ))] g) :
    HasWeakLineDerivOn volume Omega u u' 1 := by
  have := hneg.completeSpace
  refine hasWeakLineDerivOn_iff_testFunction.2 ⟨inferInstance, hu, hu', fun φ ↦ ?_⟩
  obtain ⟨δ, hδ, hδΩ, g, hgCont, hgAe⟩ := hcont
  let δ₁ := δ / 2
  let δ₂ := δ / 4
  have hδ₁ : 0 < δ₁ := by dsimp [δ₁]; positivity
  have hδ₂ : 0 < δ₂ := by dsimp [δ₂]; positivity
  obtain ⟨ψ, hψc, -, -, hψ0, hψ1, -⟩ :=
    exists_contDiff_plateau (a := c - δ₁) (b := c + δ₁) hδ₂
  have hψCD : ContDiff ℝ (⊤ : ℕ∞) ψ := hψc.of_le (by simp)
  have hIccSub : Icc (c - δ₁) (c + δ₁) ⊆ Ioo (c - δ) (c + δ) :=
    Icc_subset_Ioo (by dsimp [δ₁]; linarith) (by dsimp [δ₁]; linarith)
  have hφ₀Supp : tsupport (fun x ↦ ψ x * (φ : ℝ → ℝ) x) ⊆ Icc (c - δ₁) (c + δ₁) :=
    (closure_mono fun x hx ↦ by
      rw [Function.mem_support] at hx
      by_contra hnot
      exact hx (by simp [hψ0 x fun h ↦ hnot (Ioo_subset_Icc_self h)])).trans
      isClosed_Icc.closure_eq.subset
  let φ₀ : 𝓓(Omega, ℝ) :=
    ⟨fun x ↦ ψ x * (φ : ℝ → ℝ) x, hψCD.mul φ.contDiff, φ.hasCompactSupport.mul_left,
      hφ₀Supp.trans (hIccSub.trans hδΩ)⟩
  have hψOne : ∀ y ∈ Ioo (c - δ₂) (c + δ₂), ψ y = 1 := fun y hy ↦
    hψ1 y ⟨by dsimp [δ₁, δ₂] at *; linarith [hy.1], by dsimp [δ₁, δ₂] at *; linarith [hy.2]⟩
  obtain ⟨φNeg, hφNeg⟩ := exists_testFunction_side_neg hδ₂ hψCD hψOne φ
  obtain ⟨φPos, hφPos⟩ := exists_testFunction_side_pos hδ₂ hψCD hψOne φ
  have hsplit : (φ : ℝ → ℝ) = fun x ↦ (φ₀ : ℝ → ℝ) x + ((φNeg : ℝ → ℝ) x + (φPos : ℝ → ℝ) x) := by
    ext x
    rw [hφNeg, hφPos]
    rcases lt_trichotomy x c with hlt | hEq | hgt
    · simp [φ₀, hlt, hlt.not_gt]; ring
    · have hψc1 : ψ c = 1 := hψOne c ⟨by linarith, by linarith⟩
      subst hEq; simp [φ₀, hψc1]
    · simp [φ₀, hgt, hgt.not_gt]; ring
  have hderivSplit : ∀ x, lineDeriv ℝ (φ : ℝ → ℝ) x 1 = lineDeriv ℝ (φ₀ : ℝ → ℝ) x 1 +
      (lineDeriv ℝ (φNeg : ℝ → ℝ) x 1 + lineDeriv ℝ (φPos : ℝ → ℝ) x 1) := fun x ↦ by
    simp_rw [TauCeti.lineDeriv_one]
    exact ((((φ₀.contDiff.differentiable (by simp)) x).hasDerivAt.add
      (((φNeg.contDiff.differentiable (by simp)) x).hasDerivAt.add
        ((φPos.contDiff.differentiable (by simp)) x).hasDerivAt)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ congrFun hsplit y)).deriv
  have hI0 : ∫ x, lineDeriv ℝ (φ₀ : ℝ → ℝ) x 1 • u x = -∫ x, (φ₀ : ℝ → ℝ) x • u' x :=
    integral_deriv_smul_cutoff_eq hδ₁ (hIccSub.trans hδΩ) hu'
      (hneg.mono fun x hx ↦ ⟨hδΩ (hIccSub (Ioo_subset_Icc_self
        ⟨hx.1, hx.2.trans (by linarith)⟩)), hx.2⟩)
      (hpos.mono fun x hx ↦ ⟨hδΩ (hIccSub (Ioo_subset_Icc_self
        ⟨(by linarith : c - δ₁ < c).trans hx.1, hx.2⟩)), hx.1⟩)
      (hgCont.mono hIccSub) (ae_restrict_of_ae_restrict_of_subset
        (Ioo_subset_Ioo (by dsimp [δ₁]; linarith) (by dsimp [δ₁]; linarith)) hgAe)
      φ₀ (fun x hx ↦ by simp only [φ₀, TestFunction.coe_mk, hψ0 x hx, zero_mul])
  have hi0 := integrable_lineDeriv_smul_of_locallyIntegrableOn hu φ₀ 1
  have hiN := integrable_lineDeriv_smul_of_locallyIntegrableOn (hu.mono_set inf_le_left) φNeg 1
  have hiP := integrable_lineDeriv_smul_of_locallyIntegrableOn (hu.mono_set inf_le_left) φPos 1
  have hi0' := φ₀.integrable_smul hu'
  have hiN' := φNeg.integrable_smul (hu'.mono_set inf_le_left)
  have hiP' := φPos.integrable_smul (hu'.mono_set inf_le_left)
  have hLsum : ∫ x, lineDeriv ℝ (φ : ℝ → ℝ) x 1 • u x =
      (∫ x, lineDeriv ℝ (φ₀ : ℝ → ℝ) x 1 • u x) +
        ((∫ x, lineDeriv ℝ (φNeg : ℝ → ℝ) x 1 • u x) +
          ∫ x, lineDeriv ℝ (φPos : ℝ → ℝ) x 1 • u x) := by
    simp_rw [hderivSplit, add_smul]
    exact (MeasureTheory.integral_add hi0 (hiN.add hiP)).trans
      (congrArg _ (MeasureTheory.integral_add hiN hiP))
  have hRsum : ∫ x, (φ : ℝ → ℝ) x • u' x = (∫ x, (φ₀ : ℝ → ℝ) x • u' x) +
      ((∫ x, (φNeg : ℝ → ℝ) x • u' x) + ∫ x, (φPos : ℝ → ℝ) x • u' x) := by
    have hsplit' : ∀ x, (φ : ℝ → ℝ) x • u' x =
        (φ₀ : ℝ → ℝ) x • u' x + ((φNeg : ℝ → ℝ) x • u' x + (φPos : ℝ → ℝ) x • u' x) :=
      fun x ↦ by rw [hsplit]; simp only [add_smul]
    simp_rw [hsplit']
    exact (MeasureTheory.integral_add hi0' (hiN'.add hiP')).trans
      (congrArg _ (MeasureTheory.integral_add hiN' hiP'))
  rw [hLsum, hRsum, hI0, hneg.integral_lineDeriv_smul_eq_neg_integral_smul φNeg,
    hpos.integral_lineDeriv_smul_eq_neg_integral_smul φPos]
  abel

private theorem eq_of_continuousAt_ae_eq_Ioo {F : Type*} [NormedAddCommGroup F]
    {c a b : ℝ} (hc : c ∈ Icc a b) {s : Set ℝ} (hsM : MeasurableSet s) (hs : s ⊆ Icc a b)
    (hsBall : ∀ r > 0, (ae (volume.restrict (s ∩ Metric.ball c r))).NeBot)
    {u g : ℝ → F} (hu : ContinuousAt u c) (hg : ContinuousOn g (Icc a b))
    (hae : u =ᵐ[volume.restrict s] g) : g c = u c := by
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  obtain ⟨r₁, hr₁, hgr₁⟩ := Metric.continuousWithinAt_iff.1
    (hg.continuousWithinAt hc) (ε / 2) (half_pos hε)
  obtain ⟨r₂, hr₂, hur₂⟩ := Metric.continuousAt_iff.1 hu (ε / 2) (half_pos hε)
  have hne : (ae (volume.restrict (s ∩ Metric.ball c (min r₁ r₂)))).NeBot :=
    hsBall (min r₁ r₂) (lt_min hr₁ hr₂)
  obtain ⟨x, hxeq, hxSB⟩ := ((ae_restrict_of_ae_restrict_of_subset
    (inter_subset_left : s ∩ Metric.ball c (min r₁ r₂) ⊆ s) hae).and
    (ae_restrict_mem (hsM.inter measurableSet_ball))).exists
  have hx1 : dist x c < r₁ := lt_of_lt_of_le (Metric.mem_ball.1 hxSB.2) (min_le_left _ _)
  have hx2 : dist x c < r₂ := lt_of_lt_of_le (Metric.mem_ball.1 hxSB.2) (min_le_right _ _)
  calc dist (g c) (u c) ≤ dist (g c) (g x) + dist (g x) (u c) := dist_triangle _ _ _
    _ = dist (g x) (g c) + dist (u x) (u c) := by rw [dist_comm (g c) (g x), ← hxeq]
    _ ≤ ε / 2 + ε / 2 := add_le_add (hgr₁ (hs hxSB.1) hx1).le (hur₂ hx2).le
    _ = ε := add_halves ε

private theorem ae_restrict_Ioo_ball_neBot_left {c a r : ℝ} (hac : a < c) (hr : 0 < r) :
    (ae (volume.restrict (Ioo a c ∩ Metric.ball c r))).NeBot := by
  rw [Real.ball_eq_Ioo, Ioo_inter_Ioo, min_eq_left (by linarith)]
  have hm : max a (c - r) < c := max_lt hac (sub_lt_self c hr)
  exact ae_restrict_neBot.2 ((isOpen_Ioo (a := max a (c - r)) (b := c)).measure_ne_zero volume
    ⟨(max a (c - r) + c) / 2, by linarith, by linarith⟩)

private theorem ae_restrict_Ioo_ball_neBot_right {c b r : ℝ} (hcb : c < b) (hr : 0 < r) :
    (ae (volume.restrict (Ioo c b ∩ Metric.ball c r))).NeBot := by
  rw [Real.ball_eq_Ioo, Ioo_inter_Ioo, max_eq_left (by linarith)]
  have hm : c < min b (c + r) := lt_min hcb (lt_add_of_pos_right c hr)
  exact ae_restrict_neBot.2 ((isOpen_Ioo (a := c) (b := min b (c + r))).measure_ne_zero volume
    ⟨(c + min b (c + r)) / 2, by linarith, by linarith⟩)

/-- **Interface gluing at a point of continuity.** If `u` and `u'` are locally integrable on an
open set `Ω ⊆ ℝ`, `u'` is the weak derivative of `u` along `1` on `Ω ∩ (-∞, c)` and on
`Ω ∩ (c, ∞)`, `c ∈ Ω`, and `u` is continuous at `c`, then `u'` is the weak derivative of `u`
along `1` on all of `Ω`. -/
theorem hasWeakLineDerivOn_split_at
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Omega : Opens ℝ} {c : ℝ} (hc : c ∈ Omega) {u u' : ℝ → F}
    (hu : LocallyIntegrableOn u Omega volume) (hu' : LocallyIntegrableOn u' Omega volume)
    (hneg : HasWeakLineDerivOn volume (Omega ⊓ ⟨Iio c, isOpen_Iio⟩) u u' 1)
    (hpos : HasWeakLineDerivOn volume (Omega ⊓ ⟨Ioi c, isOpen_Ioi⟩) u u' 1)
    (hcont : ContinuousAt u c) : HasWeakLineDerivOn volume Omega u u' 1 := by
  classical
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (Omega.isOpen.mem_nhds hc)
  have hδΩ : Ioo (c - δ) (c + δ) ⊆ Omega := by simpa only [Real.ball_eq_Ioo] using hball
  let δ₁ := δ / 2; have hδ₁ : 0 < δ₁ := by dsimp [δ₁]; positivity
  have hIccL : Icc (c - δ₁) c ⊆ Omega :=
    (Icc_subset_Ioo (by dsimp [δ₁]; linarith) (by linarith)).trans hδΩ
  have hIccR : Icc c (c + δ₁) ⊆ Omega :=
    (Icc_subset_Ioo (by linarith) (by dsimp [δ₁]; linarith)).trans hδΩ
  obtain ⟨gL, hgLCont, hgLAe⟩ := (hneg.mono fun x (hx : x ∈ Ioo (c - δ₁) c) ↦
    ⟨hIccL (Ioo_subset_Icc_self hx), hx.2⟩).exists_continuousOn_ae_eq
    (integrableOn_u'_Ioo_of_locallyIntegrableOn hu' hIccL)
  obtain ⟨gR, hgRCont, hgRAe⟩ := (hpos.mono fun x (hx : x ∈ Ioo c (c + δ₁)) ↦
    ⟨hIccR (Ioo_subset_Icc_self hx), hx.1⟩).exists_continuousOn_ae_eq
    (integrableOn_u'_Ioo_of_locallyIntegrableOn hu' hIccR)
  have hgLc : gL c = u c := eq_of_continuousAt_ae_eq_Ioo (right_mem_Icc.2 (by linarith))
    measurableSet_Ioo Ioo_subset_Icc_self (fun r hr ↦ ae_restrict_Ioo_ball_neBot_left
      (by linarith) hr) hcont hgLCont hgLAe
  have hgRc : gR c = u c := eq_of_continuousAt_ae_eq_Ioo (left_mem_Icc.2 (by linarith))
    measurableSet_Ioo Ioo_subset_Icc_self (fun r hr ↦ ae_restrict_Ioo_ball_neBot_right
      (by linarith) hr) hcont hgRCont hgRAe
  let g : ℝ → F := fun x ↦ if x ≤ c then gL x else gR x
  have hgContL : ContinuousOn g (Icc (c - δ₁) c) := hgLCont.congr fun x hx ↦ ite_eq_left hx.2
  have hgContR : ContinuousOn g (Icc c (c + δ₁)) := hgRCont.congr fun x hx ↦ by
    rcases eq_or_lt_of_le hx.1 with rfl | hgt
    · simp [g, hgLc, hgRc]
    · exact ite_eq_right hgt.not_ge
  have hgContIcc : ContinuousOn g (Icc (c - δ₁) (c + δ₁)) := by
    rw [← Icc_union_Icc_eq_Icc (by linarith : c - δ₁ ≤ c) (by linarith : c ≤ c + δ₁)]
    exact hgContL.union_of_isClosed hgContR isClosed_Icc isClosed_Icc
  have hgAe : u =ᵐ[volume.restrict (Ioo (c - δ₁) (c + δ₁))] g := by
    have hL := (ae_restrict_iff' measurableSet_Ioo).1 hgLAe
    have hR := (ae_restrict_iff' measurableSet_Ioo).1 hgRAe
    change ∀ᵐ x ∂volume.restrict (Ioo (c - δ₁) (c + δ₁)), u x = g x
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hL, hR, volume.ae_ne c] with x hxL hxR hxc hxI
    rcases lt_or_gt_of_ne hxc with hlt | hgt
    · rw [show g x = gL x from ite_eq_left hlt.le]; exact hxL ⟨hxI.1, hlt⟩
    · rw [show g x = gR x from ite_eq_right hgt.not_ge]; exact hxR ⟨hgt, hxI.2⟩
  exact hasWeakLineDerivOn_split_of_continuousOn hu hu' hneg hpos
    ⟨δ₁, hδ₁, (Ioo_subset_Ioo (by dsimp [δ₁]; linarith) (by dsimp [δ₁]; linarith)).trans hδΩ,
      g, hgContIcc.mono Ioo_subset_Icc_self, hgAe⟩

/-- **Interface gluing from an a.e. continuous-at-`c` representative.** Weakens the local
continuity requirement in `OneDimensionalSobolev.hasWeakLineDerivOn_split_of_continuousOn` from
`ContinuousOn` on `(c - δ, c + δ)` to `ContinuousAt g c`. -/
theorem hasWeakLineDerivOn_split_of_continuousAt_ae
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Omega : Opens ℝ} {c : ℝ} {u u' : ℝ → F}
    (hu : LocallyIntegrableOn u Omega volume) (hu' : LocallyIntegrableOn u' Omega volume)
    (hneg : HasWeakLineDerivOn volume (Omega ⊓ ⟨Iio c, isOpen_Iio⟩) u u' 1)
    (hpos : HasWeakLineDerivOn volume (Omega ⊓ ⟨Ioi c, isOpen_Ioi⟩) u u' 1)
    (hcont : ∃ δ > 0, Ioo (c - δ) (c + δ) ⊆ Omega ∧
      ∃ g : ℝ → F, ContinuousAt g c ∧ u =ᵐ[volume.restrict (Ioo (c - δ) (c + δ))] g) :
    HasWeakLineDerivOn volume Omega u u' 1 := by
  obtain ⟨δ, hδ, hδΩ, g, hgAt, hgAe⟩ := hcont
  let V : Opens ℝ := ⟨Ioo (c - δ) (c + δ), isOpen_Ioo⟩
  have hVneg : HasWeakLineDerivOn volume (V ⊓ ⟨Iio c, isOpen_Iio⟩) g u' 1 :=
    (hneg.mono fun x (hx : x ∈ (V ⊓ ⟨Iio c, isOpen_Iio⟩ : Opens ℝ)) ↦
      ⟨hδΩ hx.1, hx.2⟩).congr_ae (ae_restrict_of_ae_restrict_of_subset inf_le_left hgAe)
  have hVpos : HasWeakLineDerivOn volume (V ⊓ ⟨Ioi c, isOpen_Ioi⟩) g u' 1 :=
    (hpos.mono fun x (hx : x ∈ (V ⊓ ⟨Ioi c, isOpen_Ioi⟩ : Opens ℝ)) ↦
      ⟨hδΩ hx.1, hx.2⟩).congr_ae (ae_restrict_of_ae_restrict_of_subset inf_le_left hgAe)
  have hVu : HasWeakLineDerivOn volume V u u' 1 :=
    (hasWeakLineDerivOn_split_at (by simp [V, hδ]) ((hu.mono_set hδΩ).congr hgAe)
      (hu'.mono_set hδΩ) hVneg hVpos hgAt).congr_ae hgAe.symm
  have hcov : (Omega ⊓ ⟨Iio c, isOpen_Iio⟩) ⊔ (Omega ⊓ ⟨Ioi c, isOpen_Ioi⟩) ⊔ V = Omega := by
    apply SetLike.coe_injective; ext x; constructor
    · rintro ((⟨hxΩ, _⟩ | ⟨hxΩ, _⟩) | hxV) <;> [exact hxΩ; exact hxΩ; exact hδΩ hxV]
    · intro hxΩ; rcases lt_trichotomy x c with hlt | rfl | hgt
      · exact Or.inl (Or.inl ⟨hxΩ, hlt⟩)
      · exact Or.inr (by simp [V, hδ])
      · exact Or.inl (Or.inr ⟨hxΩ, hgt⟩)
  rw [← hcov]
  exact (hneg.sup hpos).sup hVu

/-- **Gluing weak line derivatives across a finite exceptional set.** If `u, u' ∈ L¹_loc(Ω)` satisfy
`HasWeakLineDerivOn` on `Ω \ s` for a finite set `s : Finset ℝ`, and around every `c ∈ s ∩ Ω` the
function `u` agrees a.e. with a function continuous at `c`, then `HasWeakLineDerivOn` holds on `Ω`.
-/
theorem hasWeakLineDerivOn_of_compl_finset
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Omega : Opens ℝ} {u u' : ℝ → F}
    (hu : LocallyIntegrableOn u Omega volume) (hu' : LocallyIntegrableOn u' Omega volume)
    (s : Finset ℝ) (hd : HasWeakLineDerivOn volume
      (Omega ⊓ ⟨(s : Set ℝ)ᶜ, s.finite_toSet.isClosed.isOpen_compl⟩) u u' 1)
    (hcont : ∀ c ∈ s, c ∈ Omega → ∃ δ > 0, Ioo (c - δ) (c + δ) ⊆ Omega ∧
      ∃ g : ℝ → F, ContinuousAt g c ∧ u =ᵐ[volume.restrict (Ioo (c - δ) (c + δ))] g) :
    HasWeakLineDerivOn volume Omega u u' 1 := by
  classical
  induction s using Finset.induction generalizing Omega with
  | empty =>
      have htop : Omega ⊓ ⟨((∅ : Finset ℝ) : Set ℝ)ᶜ,
          (∅ : Finset ℝ).finite_toSet.isClosed.isOpen_compl⟩ = Omega := by
        apply SetLike.coe_injective; simp
      rwa [htop] at hd
  | @insert c s hcs ih =>
      let Omega' : Opens ℝ := Omega ⊓ ⟨(s : Set ℝ)ᶜ, s.finite_toSet.isClosed.isOpen_compl⟩
      have hd' : HasWeakLineDerivOn volume Omega' u u' 1 := by
        by_cases hcΩ : c ∈ Omega
        · obtain ⟨ε, hε, hεball⟩ := Metric.mem_nhds_iff.1 (Omega'.isOpen.mem_nhds ⟨hcΩ, hcs⟩)
          have hεΩ' : Ioo (c - ε) (c + ε) ⊆ Omega' := by simpa only [Real.ball_eq_Ioo] using hεball
          obtain ⟨δ, hδ, -, g, hgAt, hgAe⟩ := hcont c (Finset.mem_insert_self c s) hcΩ
          have hneg : HasWeakLineDerivOn volume (Omega' ⊓ ⟨Iio c, isOpen_Iio⟩) u u' 1 :=
            hd.mono fun x ⟨⟨hxΩ, hxs⟩, hxc⟩ ↦ ⟨hxΩ, fun h ↦
              (Finset.mem_insert.1 h).elim (fun h1 ↦ hxc.ne h1) hxs⟩
          have hpos : HasWeakLineDerivOn volume (Omega' ⊓ ⟨Ioi c, isOpen_Ioi⟩) u u' 1 :=
            hd.mono fun x ⟨⟨hxΩ, hxs⟩, hxc⟩ ↦ ⟨hxΩ, fun h ↦
              (Finset.mem_insert.1 h).elim (fun h1 ↦ hxc.ne' h1) hxs⟩
          have hsub : Ioo (c - min δ ε) (c + min δ ε) ⊆ Ioo (c - δ) (c + δ) :=
            Ioo_subset_Ioo (by linarith [min_le_left δ ε]) (by linarith [min_le_left δ ε])
          exact hasWeakLineDerivOn_split_of_continuousAt_ae (hu.mono_set inf_le_left)
            (hu'.mono_set inf_le_left) hneg hpos
            ⟨min δ ε, lt_min hδ hε, (Ioo_subset_Ioo (by linarith [min_le_right δ ε])
              (by linarith [min_le_right δ ε])).trans hεΩ',
              g, hgAt, ae_restrict_of_ae_restrict_of_subset hsub hgAe⟩
        · have heq : Omega ⊓ ⟨((insert c s : Finset ℝ) : Set ℝ)ᶜ,
              (insert c s).finite_toSet.isClosed.isOpen_compl⟩ = Omega' := by
            apply SetLike.coe_injective; ext x
            simp only [Opens.coe_inf, Opens.coe_mk, mem_inter_iff, mem_compl_iff,
              Finset.mem_coe, Finset.mem_insert, not_or]
            exact ⟨fun ⟨hxΩ, _, hxs⟩ ↦ ⟨hxΩ, hxs⟩,
              fun ⟨hxΩ, hxs⟩ ↦ ⟨hxΩ, fun hxc ↦ hcΩ (hxc ▸ hxΩ), hxs⟩⟩
          rwa [heq] at hd
      exact ih hu hu' hd' fun a ha haΩ ↦ hcont a (Finset.mem_insert_of_mem ha) haΩ

private theorem compl_range_eq_iUnion_intervals {m : ℕ} {t : Fin (m + 1) → ℝ} (ht : StrictMono t) :
    ((Set.range t)ᶜ : Set ℝ) =
      Iio (t 0) ∪ (⋃ i : Fin m, Ioo (t i.castSucc) (t i.succ)) ∪ Ioi (t (Fin.last m)) := by
  ext x; constructor
  · intro hx; rw [mem_compl_iff, mem_range, not_exists] at hx
    let S : Finset (Fin (m + 1)) := Finset.univ.filter fun i ↦ t i < x
    have hS : ∀ {i j : Fin (m + 1)}, i < j → j ∈ S → i ∈ S := fun hij hj ↦ by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact (ht hij).trans hj
    rcases eq_or_ne S.card 0 with h0 | hpos
    · have h0not : (0 : Fin (m + 1)) ∉ S := by simp [Finset.card_eq_zero.mp h0]
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at h0not
      exact Or.inl (Or.inl (lt_of_le_of_ne h0not (Ne.symm (hx 0))))
    · have hk_le : S.card ≤ m + 1 :=
        (Finset.card_le_univ S).trans_eq (Fintype.card_fin (m + 1))
      have hmem : ∀ i : Fin (m + 1), i ∈ S ↔ i.1 < S.card := fun i ↦ by
        constructor
        · intro hi
          have hcard := Finset.card_le_card (fun j (hj : j ∈ Finset.Iic i) ↦
            (eq_or_lt_of_le (Finset.mem_Iic.1 hj)).elim (· ▸ hi) (fun h ↦ hS h hi))
          rw [Fin.card_Iic] at hcard; omega
        · intro hi; by_contra hnot
          have hsub : S ⊆ Finset.Iio i := by
            intro j hj; rw [Finset.mem_Iio]; by_contra hji
            rcases eq_or_lt_of_le (not_lt.mp hji) with rfl | hlt
            · exact hnot hj
            · exact hnot (hS hlt hj)
          have hcard := Finset.card_le_card hsub
          rw [Fin.card_Iio] at hcard; omega
      rcases eq_or_lt_of_le hk_le with hfull | hlt
      · have hlast : Fin.last m ∈ S := (hmem _).2 (by simp [hfull])
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hlast
        exact Or.inr hlast
      · let i : Fin m := ⟨S.card - 1, by omega⟩
        have hiL : i.castSucc ∈ S := by rw [hmem]; change S.card - 1 < S.card; omega
        have hiR : i.succ ∉ S := by rw [hmem]; change ¬ (S.card - 1 + 1 < S.card); omega
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hiL hiR
        exact Or.inl (Or.inr (mem_iUnion.2 ⟨i, hiL, lt_of_le_of_ne hiR (Ne.symm (hx i.succ))⟩))
  · rintro ((hx | hx) | hx) ⟨j, rfl⟩
    · linarith [ht.monotone (Fin.zero_le j), mem_Iio.mp hx]
    · obtain ⟨i, hxi⟩ := mem_iUnion.1 hx
      rcases lt_or_ge j i.succ with hj | hj
      · linarith [ht.monotone (Fin.le_castSucc_iff.2 hj), hxi.1]
      · linarith [ht.monotone hj, hxi.2]
    · linarith [ht.monotone (Fin.le_last j), mem_Ioi.mp hx]

/-- **Piecewise weak derivatives on `m + 1` intervals glue onto `Ω \ range t`.** For
`t : Fin (m + 1) → ℝ` strictly monotone, weak differentiability on `Ω ∩ (-∞, t 0)`, each
`Ω ∩ (t i, t (i + 1))`, and `Ω ∩ (t m, ∞)` implies weak differentiability on `Ω \ range t`. -/
theorem hasWeakLineDerivOn_compl_range_of_intervals
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Omega : Opens ℝ} {m : ℕ} {t : Fin (m + 1) → ℝ} (ht : StrictMono t) {u u' : ℝ → F}
    (hleft : HasWeakLineDerivOn volume (Omega ⊓ ⟨Iio (t 0), isOpen_Iio⟩) u u' 1)
    (hmid : ∀ i : Fin m,
      HasWeakLineDerivOn volume (Omega ⊓ ⟨Ioo (t i.castSucc) (t i.succ), isOpen_Ioo⟩) u u' 1)
    (hright : HasWeakLineDerivOn volume (Omega ⊓ ⟨Ioi (t (Fin.last m)), isOpen_Ioi⟩) u u' 1) :
    HasWeakLineDerivOn volume
      (Omega ⊓ ⟨(Set.range t)ᶜ, (Set.finite_range t).isClosed.isOpen_compl⟩) u u' 1 := by
  have := hleft.completeSpace
  have hcov : Omega ⊓ ⟨(Set.range t)ᶜ, (Set.finite_range t).isClosed.isOpen_compl⟩ =
      (Omega ⊓ ⟨Iio (t 0), isOpen_Iio⟩) ⊔
        (⨆ i : Fin m, Omega ⊓ ⟨Ioo (t i.castSucc) (t i.succ), isOpen_Ioo⟩) ⊔
        (Omega ⊓ ⟨Ioi (t (Fin.last m)), isOpen_Ioi⟩) := by
    apply SetLike.coe_injective
    simp only [Opens.coe_inf, Opens.coe_mk, Opens.coe_sup, Opens.coe_iSup,
      compl_range_eq_iUnion_intervals ht]
    ext x; simp only [mem_inter_iff, mem_union, mem_iUnion]
    constructor
    · rintro ⟨hxΩ, ((h | ⟨i, h⟩) | h)⟩
      · exact Or.inl (Or.inl ⟨hxΩ, h⟩)
      · exact Or.inl (Or.inr ⟨i, hxΩ, h⟩)
      · exact Or.inr ⟨hxΩ, h⟩
    · rintro ((⟨hxΩ, h⟩ | ⟨i, hxΩ, h⟩) | ⟨hxΩ, h⟩)
      · exact ⟨hxΩ, Or.inl (Or.inl h)⟩
      · exact ⟨hxΩ, Or.inl (Or.inr ⟨i, h⟩)⟩
      · exact ⟨hxΩ, Or.inr h⟩
  rw [hcov]
  exact (hleft.sup ((hasWeakLineDerivOn_iSup_iff _).2 hmid)).sup hright

/-- **Piecewise interface gluing across finitely many split points.** Let `t : Fin M → ℝ` be
strictly monotone with `t i ∈ Ω`. If `u, u' ∈ L¹_loc(Ω)` satisfy `HasWeakLineDerivOn` on
`Ω \ range t` and around each `t i` the function `u` agrees a.e. on `(t i - δ, t i + δ) ⊆ Ω`
with a function continuous at `t i`, then `HasWeakLineDerivOn` holds on `Ω`. -/
theorem hasWeakLineDerivOn_piecewise
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Omega : Opens ℝ} {M : ℕ} {t : Fin M → ℝ} (ht : StrictMono t) (htΩ : ∀ i, t i ∈ Omega)
    {u u' : ℝ → F}
    (hu : LocallyIntegrableOn u Omega volume)
    (hu' : LocallyIntegrableOn u' Omega volume)
    (hd : HasWeakLineDerivOn volume
      (Omega ⊓ ⟨(Set.range t)ᶜ, (Set.finite_range t).isClosed.isOpen_compl⟩) u u' 1)
    (hcont : ∀ i : Fin M, ∃ δ > 0, Ioo (t i - δ) (t i + δ) ⊆ Omega ∧
      ∃ g : ℝ → F, ContinuousAt g (t i) ∧
        u =ᵐ[volume.restrict (Ioo (t i - δ) (t i + δ))] g) :
    HasWeakLineDerivOn volume Omega u u' 1 := by
  have _ := ht
  have _ := htΩ
  have hs : ((Finset.univ.image t : Finset ℝ) : Set ℝ) = Set.range t := by simp
  have hd' : HasWeakLineDerivOn volume
      (Omega ⊓ ⟨((Finset.univ.image t : Finset ℝ) : Set ℝ)ᶜ,
        (Finset.univ.image t).finite_toSet.isClosed.isOpen_compl⟩) u u' 1 := by
    convert hd using 2
    apply SetLike.coe_injective
    simp [hs]
  refine hasWeakLineDerivOn_of_compl_finset hu hu' (Finset.univ.image t) hd' fun c hc _ ↦ ?_
  rw [Finset.mem_image] at hc
  obtain ⟨i, -, rfl⟩ := hc
  exact hcont i

/-- **Piecewise interface gluing across `m + 1` explicit split intervals.** -/
theorem hasWeakLineDerivOn_piecewise_intervals
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Omega : Opens ℝ} {m : ℕ} {t : Fin (m + 1) → ℝ} (ht : StrictMono t) (htΩ : ∀ i, t i ∈ Omega)
    {u u' : ℝ → F}
    (hu : LocallyIntegrableOn u Omega volume)
    (hu' : LocallyIntegrableOn u' Omega volume)
    (hleft : HasWeakLineDerivOn volume (Omega ⊓ ⟨Iio (t 0), isOpen_Iio⟩) u u' 1)
    (hmid : ∀ i : Fin m,
      HasWeakLineDerivOn volume (Omega ⊓ ⟨Ioo (t i.castSucc) (t i.succ), isOpen_Ioo⟩) u u' 1)
    (hright : HasWeakLineDerivOn volume (Omega ⊓ ⟨Ioi (t (Fin.last m)), isOpen_Ioi⟩) u u' 1)
    (hcont : ∀ i : Fin (m + 1), ∃ δ > 0, Ioo (t i - δ) (t i + δ) ⊆ Omega ∧
      ∃ g : ℝ → F, ContinuousAt g (t i) ∧
        u =ᵐ[volume.restrict (Ioo (t i - δ) (t i + δ))] g) :
    HasWeakLineDerivOn volume Omega u u' 1 :=
  hasWeakLineDerivOn_piecewise ht htΩ hu hu'
    (hasWeakLineDerivOn_compl_range_of_intervals ht hleft hmid hright) hcont

end WeakDerivGluing

/-! ### Section 2: Higher-order piecewise assembly and restriction helpers in `W^{k,p}` -/


section PiecewiseAssembly

variable {mu : Measure ℝ} [mu.IsAddHaarMeasure] {Omega : Opens ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

private theorem locallyIntegrableOn_of_memLp {f : ℝ → ℝ}
    (hf : MemLp f p (volume.restrict Omega)) : LocallyIntegrableOn f Omega volume :=
  (MeasureTheory.Lp.locallyIntegrableOn (hf.toLp f) Fact.out).congr hf.coeFn_toLp

/-- **Higher-order piecewise Sobolev assembly (Part (ii)).** Let `Ω ⊆ ℝ` be open, `1 ≤ k`,
`t : Fin M → ℝ` strictly monotone with `t i ∈ Ω`, and `f : Fin (k + 1) → ℝ → ℝ` with every
`f j ∈ L^p(Ω)`. Suppose `HasWeakLineDerivOn` holds from `f j.castSucc` to `f j.succ` on
`Ω \ range t` for all `j : Fin k`, and every `f j.castSucc` agrees a.e. on a neighborhood
`(t i - δ, t i + δ) ⊆ Ω` with a function continuous at `t i`. Then there exists a unique
`u ∈ W^{k,p}(Ω)` with `partialIter k j _ u =ᵐ f j` on `Ω` for all `0 ≤ j ≤ k`. -/
theorem exists_wkp_of_piecewise_hasWeakLineDerivOn
    {k M : ℕ} (hk : 1 ≤ k) {t : Fin M → ℝ} (ht : StrictMono t) (htΩ : ∀ i, t i ∈ Omega)
    (f : Fin (k + 1) → ℝ → ℝ) (hf : ∀ j : Fin (k + 1), MemLp (f j) p (volume.restrict Omega))
    (hd : ∀ j : Fin k, HasWeakLineDerivOn volume
      (Omega ⊓ ⟨(Set.range t)ᶜ, (Set.finite_range t).isClosed.isOpen_compl⟩)
      (f j.castSucc) (f j.succ) 1)
    (hcont : ∀ (j : Fin k) (i : Fin M), ∃ δ > 0, Ioo (t i - δ) (t i + δ) ⊆ Omega ∧
      ∃ g : ℝ → ℝ, ContinuousAt g (t i) ∧
        f j.castSucc =ᵐ[volume.restrict (Ioo (t i - δ) (t i + δ))] g) :
    ∃! u : Wkp volume Omega p k, ∀ j : Fin (k + 1),
      partialIter k j.1 (Nat.lt_succ_iff.mp j.2) u =ᵐ[volume.restrict Omega] f j := by
  have hglued : ∀ j : Fin k, HasWeakLineDerivOn volume Omega (f j.castSucc) (f j.succ) 1 :=
    fun j ↦ hasWeakLineDerivOn_piecewise ht htΩ (locallyIntegrableOn_of_memLp (hf j.castSucc))
      (locallyIntegrableOn_of_memLp (hf j.succ)) (hd j) (hcont j)
  cases k with
  | zero => exact absurd hk (by omega)
  | succ m => exact exists_wkp_of_hasWeakLineDerivOn_fin (m + 1) f hf hglued

/-- **Higher-order piecewise Sobolev assembly on `m + 1` explicit intervals.** -/
theorem exists_wkp_of_piecewise_intervals_hasWeakLineDerivOn
    {k m : ℕ} (hk : 1 ≤ k) {t : Fin (m + 1) → ℝ} (ht : StrictMono t) (htΩ : ∀ i, t i ∈ Omega)
    (f : Fin (k + 1) → ℝ → ℝ) (hf : ∀ j : Fin (k + 1), MemLp (f j) p (volume.restrict Omega))
    (hleft : ∀ j : Fin k,
      HasWeakLineDerivOn volume (Omega ⊓ ⟨Iio (t 0), isOpen_Iio⟩) (f j.castSucc) (f j.succ) 1)
    (hmid : ∀ (j : Fin k) (i : Fin m), HasWeakLineDerivOn volume
      (Omega ⊓ ⟨Ioo (t i.castSucc) (t i.succ), isOpen_Ioo⟩) (f j.castSucc) (f j.succ) 1)
    (hright : ∀ j : Fin k, HasWeakLineDerivOn volume
      (Omega ⊓ ⟨Ioi (t (Fin.last m)), isOpen_Ioi⟩) (f j.castSucc) (f j.succ) 1)
    (hcont : ∀ (j : Fin k) (i : Fin (m + 1)), ∃ δ > 0, Ioo (t i - δ) (t i + δ) ⊆ Omega ∧
      ∃ g : ℝ → ℝ, ContinuousAt g (t i) ∧
        f j.castSucc =ᵐ[volume.restrict (Ioo (t i - δ) (t i + δ))] g) :
    ∃! u : Wkp volume Omega p k, ∀ j : Fin (k + 1),
      partialIter k j.1 (Nat.lt_succ_iff.mp j.2) u =ᵐ[volume.restrict Omega] f j :=
  exists_wkp_of_piecewise_hasWeakLineDerivOn hk ht htΩ f hf
    (fun j ↦ hasWeakLineDerivOn_compl_range_of_intervals ht (hleft j) (hmid j) (hright j)) hcont

/-- Restriction to an open subdomain `U ≤ Ω` commutes with `derivWkp`. -/
theorem derivWkp_restrictL {U : Opens ℝ} (hU : U ≤ Omega) (k : ℕ)
    (u : Wkp mu Omega p (k + 1)) :
    derivWkp k (Wkp.restrictL hU (k + 1) u) = Wkp.restrictL hU k (derivWkp k u) := by
  apply Wkp.ext k; apply Lp.ext
  have h1 := (hasWeakLineDerivOn_derivWkp k (Wkp.restrictL hU (k + 1) u)).congr_ae
    (Wkp.value_restrictL_ae hU (k + 1) u)
  exact (h1.ae_eq ((hasWeakLineDerivOn_derivWkp k u).mono hU)).trans
    (Wkp.value_restrictL_ae hU k (derivWkp k u)).symm

/-- Iterated scalar weak derivatives commute almost everywhere with restriction to an open
subdomain `U ≤ Ω`. -/
theorem partialIter_restrictL_ae {U : Opens ℝ} (hU : U ≤ Omega) :
    ∀ (k j : ℕ) (hj : j ≤ k) (u : Wkp mu Omega p k),
      (partialIter k j hj (Wkp.restrictL hU k u) : ℝ → ℝ) =ᵐ[mu.restrict U] partialIter k j hj u
  | k, 0, hj, u => by simpa only [partialIter_zero] using Wkp.value_restrictL_ae hU k u
  | 0, j + 1, hj, _ => absurd hj (Nat.not_succ_le_zero j)
  | k + 1, j + 1, hj, u => by
      rw [partialIter_succ, partialIter_succ, derivWkp_restrictL hU k u]
      exact partialIter_restrictL_ae hU k j (Nat.succ_le_succ_iff.mp hj) (derivWkp k u)

/-- Lowering Sobolev order from `k` to `m ≤ k` preserves all iterated weak derivatives up to `m`.
-/
theorem exists_lowerOrder_of_le {m k : ℕ} (hmk : m ≤ k) (w : Wkp mu Omega p k) :
    ∃ v : Wkp mu Omega p m, ∀ (j : ℕ) (hj : j ≤ m),
      partialIter m j hj v = partialIter k j (hj.trans hmk) w := by
  induction k generalizing m with
  | zero =>
      obtain rfl : m = 0 := Nat.le_zero.mp hmk; exact ⟨w, fun j hj ↦ partialIter_congr rfl hj _ w⟩
  | succ k ih =>
      rcases Nat.lt_or_eq_of_le hmk with hlt | rfl
      · have hmk' : m ≤ k := Nat.lt_succ_iff.mp hlt
        obtain ⟨v, hv⟩ := ih hmk' (Wkp.lowerOrder k w)
        exact ⟨v, fun j hj ↦ (hv j hj).trans (partialIter_lowerOrder k j (hj.trans hmk') w).symm⟩
      · exact ⟨w, fun j hj ↦ partialIter_congr rfl hj _ w⟩

/-- On a bounded open interval `(a, b)`, lowering the integrability exponent `q ≤ p` preserves the
`W^{k,p}` element and all its iterated weak derivatives almost everywhere. -/
theorem exists_ofExponentLE_interval {a b : ℝ} {q : ℝ≥0∞} [Fact (1 ≤ q)] (hqp : q ≤ p) (k : ℕ)
    (w : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p k) :
    ∃ v : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ q k, ∀ (j : ℕ) (hj : j ≤ k),
      (partialIter k j hj v : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] partialIter k j hj w := by
  have _ : IsFiniteMeasure (volume.restrict (Ioo a b)) := Real.isFiniteMeasure_restrict_Ioo a b
  let f : Fin (k + 1) → ℝ → ℝ := fun j x ↦ partialIter k j.1 (Nat.lt_succ_iff.mp j.2) w x
  obtain ⟨v, hv, -⟩ := exists_wkp_of_hasWeakLineDerivOn_fin (mu := volume)
    (Omega := ⟨Ioo a b, isOpen_Ioo⟩) (p := q) k f
    (fun j ↦ (Lp.memLp (partialIter k j.1 (Nat.lt_succ_iff.mp j.2) w)).mono_exponent hqp)
    (fun j ↦ hasWeakLineDerivOn_partialIter k j.1 j.2 w)
  exact ⟨v, fun j hj ↦ hv ⟨j, Nat.lt_succ_of_le hj⟩⟩

end PiecewiseAssembly


end OneDimensionalSobolev

end

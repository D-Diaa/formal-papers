/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.BlochBMOA
public import PaperLib.Analysis.Complex.ConformalDistortion
public import PaperLib.Analysis.Complex.LengthDistortion
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import TauCeti.Topology.JordanCurve.Basic

import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.Jordan.Unbounded
import TauCeti.Analysis.Complex.Conformal.UnitDisc.Automorphism.Classification
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley
import TauCeti.Analysis.Convex.SimplyConnected
import TauCeti.Topology.Covering.Convex
import TauCeti.Topology.JordanCurve.OnePoint

/-!
# Graph Domains and BMO Domains

This module defines upper and lower graph domains `upperGraphDomain f` and `lowerGraphDomain f`,
the upper half-plane BMO domain predicate `IsBMODomainUHP`, and proves that every graph domain
of a continuous real function is a BMO domain.

## Main declarations

* `Complex.upperGraphDomain`, `Complex.lowerGraphDomain`, `Complex.graphSet`,
  `Complex.IsBMODomainUHP`: graph domains, their boundary graph, and BMO domains.
* `Complex.isJordanCurve_insert_infty_graphSet`,
  `Complex.exists_caratheodory_extension_upperGraphDomain`: topology of graph domains and
  Carathéodory boundary extension for conformal maps `ℍ → upperGraphDomain f` fixing `∞`.
* `Complex.exists_continuousArgBranch_conformalDiffQuot_upperGraphDomain`: existence and uniform
  boundary bound `< 3π / 2` for a symmetric continuous branch of `arg (conformalDiffQuot F)`.
* `Complex.exists_bound_argBranch_deriv_upperGraphDomain`: boundedness of every continuous branch
  of `arg (deriv F)` on `{z : ℂ | 0 < z.im}` for a conformal map `F : ℍ → upperGraphDomain f`
  with `F(∞) = ∞`.
* `Complex.isBMOAUHP_of_bounded_argBranch_deriv`,
  `Complex.exists_logDeriv_isBMOAUHP_of_bounded_argBranch`: bounded continuous branch of `arg F'`
  on `ℍ` implies `log F' ∈ BMOA(ℍ)`.
* `Complex.exists_conformal_and_logDeriv_upperGraphDomain`,
  `Complex.isBMODomainUHP_upperGraphDomain`, `Complex.isBMODomainUHP_lowerGraphDomain`,
  `Complex.isBMODomainUHP_sqrtAbs`: every graph domain is a BMO domain, including the
  cusp/non-quasicircle graph `f(x) = √|x|`.
-/

@[expose] public section
noncomputable section

open Bornology Filter MeasureTheory Metric Set Topology
open scoped ENNReal OnePoint Real UpperHalfPlane

namespace Complex

/-! ### Graph domains and BMO domains -/

/-- The upper graph domain `{z : ℂ | f z.re < z.im}` above the graph of `f : ℝ → ℝ`. -/
def upperGraphDomain (f : ℝ → ℝ) : Set ℂ := {z : ℂ | f z.re < z.im}

/-- The lower graph domain `{z : ℂ | z.im < f z.re}` below the graph of `f : ℝ → ℝ`. -/
def lowerGraphDomain (f : ℝ → ℝ) : Set ℂ := {z : ℂ | z.im < f z.re}

/-- The graph `{z : ℂ | z.im = f z.re}` of `f : ℝ → ℝ` in `ℂ`. -/
def graphSet (f : ℝ → ℝ) : Set ℂ := {z : ℂ | z.im = f z.re}

/-- A planar domain `Ω ⊆ ℂ` is a `BMO` domain (with respect to the upper half-plane) if for
every conformal map `F : ℍ → Ω` sending `∞` to `∞` and every holomorphic branch `Φ` of
`log F'` on `ℍ`, `Φ ∈ BMOA(ℍ)`. -/
def IsBMODomainUHP (Ω : Set ℂ) : Prop :=
  ∀ F : ℂ → ℂ, DifferentiableOn ℂ F {z : ℂ | 0 < z.im} →
    BijOn F {z : ℂ | 0 < z.im} Ω →
    Tendsto F (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 < z.im}) (cobounded ℂ) →
    ∀ Φ : ℂ → ℂ, DifferentiableOn ℂ Φ {z : ℂ | 0 < z.im} →
      (∀ z : ℂ, 0 < z.im → Complex.exp (Φ z) = deriv F z) →
      IsBMOAUHP Φ

lemma upperGraphDomain_def (f : ℝ → ℝ) : upperGraphDomain f = {z : ℂ | f z.re < z.im} := rfl

lemma lowerGraphDomain_def (f : ℝ → ℝ) : lowerGraphDomain f = {z : ℂ | z.im < f z.re} := rfl

lemma graphSet_def (f : ℝ → ℝ) : graphSet f = {z : ℂ | z.im = f z.re} := rfl

lemma isBMODomainUHP_def (Ω : Set ℂ) :
    IsBMODomainUHP Ω =
      (∀ F : ℂ → ℂ, DifferentiableOn ℂ F {z : ℂ | 0 < z.im} →
        BijOn F {z : ℂ | 0 < z.im} Ω →
        Tendsto F (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 < z.im}) (cobounded ℂ) →
        ∀ Φ : ℂ → ℂ, DifferentiableOn ℂ Φ {z : ℂ | 0 < z.im} →
          (∀ z : ℂ, 0 < z.im → Complex.exp (Φ z) = deriv F z) →
          IsBMOAUHP Φ) := rfl

@[simp, grind =]
lemma mem_upperGraphDomain {f : ℝ → ℝ} {z : ℂ} :
    z ∈ upperGraphDomain f ↔ f z.re < z.im := Iff.rfl

@[simp, grind =]
lemma mem_lowerGraphDomain {f : ℝ → ℝ} {z : ℂ} :
    z ∈ lowerGraphDomain f ↔ z.im < f z.re := Iff.rfl

@[simp, grind =]
lemma mem_graphSet {f : ℝ → ℝ} {z : ℂ} : z ∈ graphSet f ↔ z.im = f z.re := Iff.rfl

@[simp, grind =]
lemma isBMODomainUHP_iff {Ω : Set ℂ} :
    IsBMODomainUHP Ω ↔
      ∀ F : ℂ → ℂ, DifferentiableOn ℂ F {z : ℂ | 0 < z.im} →
        BijOn F {z : ℂ | 0 < z.im} Ω →
        Tendsto F (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 < z.im}) (cobounded ℂ) →
        ∀ Φ : ℂ → ℂ, DifferentiableOn ℂ Φ {z : ℂ | 0 < z.im} →
          (∀ z : ℂ, 0 < z.im → Complex.exp (Φ z) = deriv F z) →
          IsBMOAUHP Φ := Iff.rfl

/-! ### Topological properties of graph domains and Carathéodory extension -/

private lemma isOpen_uhp : IsOpen {z : ℂ | 0 < z.im} :=
  isOpen_lt continuous_const Complex.continuous_im

/-- `upperGraphDomain f` is open when `f` is continuous. -/
theorem isOpen_upperGraphDomain {f : ℝ → ℝ} (hf : Continuous f) :
    IsOpen (upperGraphDomain f) :=
  isOpen_lt (hf.comp Complex.continuous_re) Complex.continuous_im

/-- `lowerGraphDomain f` is open when `f` is continuous. -/
theorem isOpen_lowerGraphDomain {f : ℝ → ℝ} (hf : Continuous f) :
    IsOpen (lowerGraphDomain f) :=
  isOpen_lt Complex.continuous_im (hf.comp Complex.continuous_re)

/-- `upperGraphDomain f` is homeomorphic to `{z : ℂ | 0 < z.im}` via `(x, y) ↦ x + i(y + f x)`
and hence connected when `f` is continuous. -/
theorem isConnected_upperGraphDomain {f : ℝ → ℝ} (hf : Continuous f) :
    IsConnected (upperGraphDomain f) := by
  let g : ℂ → ℂ := fun z ↦ (z.re : ℂ) + ((z.im + f z.re : ℝ) : ℂ) * I
  have hg_cont : Continuous g := by unfold g; fun_prop
  have hg_img : g '' {z : ℂ | 0 < z.im} = upperGraphDomain f := by
    ext w
    simp only [mem_image, Set.mem_ofPred_eq, mem_upperGraphDomain, g]
    constructor
    · rintro ⟨z, hz, rfl⟩
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero, add_im, mul_im, zero_add]
      linarith
    · intro hw
      refine ⟨(w.re : ℂ) + ((w.im - f w.re : ℝ) : ℂ) * I, by simp; linarith, ?_⟩
      apply Complex.ext <;> simp
  rw [← hg_img]
  exact ((convex_halfSpace_im_gt 0).isConnected ⟨I, by simp⟩).image g hg_cont.continuousOn

/-- The closure of `upperGraphDomain f` for continuous `f` is `{z : ℂ | f z.re ≤ z.im}`. -/
theorem closure_upperGraphDomain {f : ℝ → ℝ} (hf : Continuous f) :
    closure (upperGraphDomain f) = {z : ℂ | f z.re ≤ z.im} := by
  refine subset_antisymm (closure_minimal (fun z hz ↦ show f z.re ≤ z.im from le_of_lt hz)
    (isClosed_le (hf.comp Complex.continuous_re) Complex.continuous_im)) fun z hz ↦ ?_
  rw [mem_closure_iff_seq_limit]
  refine ⟨fun n : ℕ ↦ (z.re : ℂ) + ((z.im + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) * I,
    fun n ↦ ?_, ?_⟩
  · rw [mem_upperGraphDomain]
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add]
    linarith [show f z.re ≤ z.im from hz]
  · have hlim :
        Tendsto (fun n : ℕ ↦ (z.re : ℂ) + ((z.im + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) * I)
          atTop (𝓝 ((z.re : ℂ) + ((z.im + 0 : ℝ) : ℂ) * I)) :=
      tendsto_const_nhds.add (((Complex.continuous_ofReal.tendsto (z.im + 0)).comp
        (tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat)).mul_const I)
    simpa using hlim

/-- The frontier of `upperGraphDomain f` for continuous `f` is `graphSet f`. -/
theorem frontier_upperGraphDomain {f : ℝ → ℝ} (hf : Continuous f) :
    frontier (upperGraphDomain f) = graphSet f := by
  rw [frontier, closure_upperGraphDomain hf, (isOpen_upperGraphDomain hf).interior_eq]
  ext z
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, mem_upperGraphDomain, mem_graphSet, not_lt]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ le_antisymm h₂ h₁, fun h ↦ ⟨h.ge, h.le⟩⟩

/-- For continuous `f : ℝ → ℝ`, the graph `graphSet f` together with `∞` is a Jordan curve
in the Riemann sphere `OnePoint ℂ`. -/
theorem isJordanCurve_insert_infty_graphSet {f : ℝ → ℝ} (hf : Continuous f) :
    TauCeti.IsJordanCurve
      (insert (∞ : OnePoint ℂ) (((↑) : ℂ → OnePoint ℂ) '' graphSet f)) := by
  let γ : ℝ → ℂ := fun x ↦ (x : ℂ) + (f x : ℂ) * I
  have hγ_range : range γ = graphSet f := by
    ext z; simp only [mem_range, mem_graphSet, γ]
    exact ⟨by rintro ⟨x, rfl⟩; simp,
      fun hz ↦ ⟨z.re, by apply Complex.ext <;> simp [hz]⟩⟩
  rw [← hγ_range]
  refine TauCeti.isJordanCurve_insert_infty_range_of_isProperMap ?_ (fun x y hxy ↦ by
    simpa [γ] using congrArg Complex.re hxy)
  refine isProperMap_iff_tendsto_cocompact.mpr
    ⟨Complex.continuous_ofReal.add
      ((Complex.continuous_ofReal.comp hf).mul continuous_const), ?_⟩
  rw [← Metric.cobounded_eq_cocompact, ← Metric.cobounded_eq_cocompact]
  refine tendsto_norm_atTop_iff_cobounded.mp (tendsto_atTop_mono (fun x ↦ ?_)
    (tendsto_norm_cobounded_atTop (E := ℝ)))
  simpa [γ, Real.norm_eq_abs] using abs_re_le_norm (γ x)

private lemma exists_real_affine_of_biholomorph_uhp_tendsto_cobounded {ψ : ℂ → ℂ}
    (hψd : DifferentiableOn ℂ ψ {z : ℂ | 0 < z.im})
    (hψbij : BijOn ψ {z : ℂ | 0 < z.im} {z : ℂ | 0 < z.im})
    (hψinf : Tendsto ψ (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 < z.im}) (cobounded ℂ)) :
    ∃ a b : ℝ, 0 < a ∧ ∀ z : ℂ, 0 < z.im → ψ z = (a : ℂ) * z + (b : ℂ) := by
  let κ := cayleyDiskToUHP
  let κinv := cayleyUHPToDisk
  let g : ℂ → ℂ := fun ξ ↦ κinv (ψ (κ ξ))
  let ψinv : ℂ → ℂ := Function.invFunOn ψ {z : ℂ | 0 < z.im}
  let h : ℂ → ℂ := fun ξ ↦ κinv (ψinv (κ ξ))
  have hκ := bijOn_cayleyDiskToUHP
  have hκi := bijOn_cayleyUHPToDisk
  have hg_bij : BijOn g (Metric.ball 0 1) (Metric.ball 0 1) := hκi.comp (hψbij.comp hκ)
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) :=
    differentiableOn_cayleyUHPToDisk.comp (hψd.comp differentiableOn_cayleyDiskToUHP hκ.mapsTo)
      (hψbij.mapsTo.comp hκ.mapsTo)
  have hψi_bij : BijOn ψinv {z : ℂ | 0 < z.im} {z : ℂ | 0 < z.im} :=
    hψbij.symm ⟨fun _ hw ↦ hψbij.surjOn.rightInvOn_invFunOn hw,
      fun _ hz ↦ hψbij.injOn.leftInvOn_invFunOn hz⟩
  have hψi_diff : DifferentiableOn ℂ ψinv {z : ℂ | 0 < z.im} := by
    simpa only [hψbij.image_eq] using DifferentiableOn.invFunOn hψd isOpen_uhp hψbij.injOn
  have hh_diff : DifferentiableOn ℂ h (Metric.ball 0 1) :=
    differentiableOn_cayleyUHPToDisk.comp
      (hψi_diff.comp differentiableOn_cayleyDiskToUHP hκ.mapsTo)
      (hψi_bij.mapsTo.comp hκ.mapsTo)
  have hh_maps : MapsTo h (Metric.ball 0 1) (Metric.ball 0 1) :=
    hκi.mapsTo.comp (hψi_bij.mapsTo.comp hκ.mapsTo)
  have hleft : LeftInvOn h g (Metric.ball 0 1) := fun ξ hξ ↦ by
    have hκξ : 0 < (κ ξ).im := hκ.mapsTo hξ
    dsimp only [h, g, κ, κinv, ψinv]
    rw [cayleyDiskToUHP_cayleyUHPToDisk
        (TauCeti.add_I_ne_zero_of_im_nonneg (hψbij.mapsTo hκξ).le),
      hψbij.injOn.leftInvOn_invFunOn hκξ]
    exact cayleyUHPToDisk_cayleyDiskToUHP (by rintro rfl; simp at hξ)
  have hright : RightInvOn h g (Metric.ball 0 1) := fun ξ hξ ↦ by
    have hκξ : 0 < (κ ξ).im := hκ.mapsTo hξ
    dsimp only [h, g, κ, κinv, ψinv]
    rw [cayleyDiskToUHP_cayleyUHPToDisk
        (TauCeti.add_I_ne_zero_of_im_nonneg (hψi_bij.mapsTo hκξ).le),
      hψbij.surjOn.rightInvOn_invFunOn hκξ]
    exact cayleyUHPToDisk_cayleyDiskToUHP (by rintro rfl; simp at hξ)
  obtain ⟨u, c, -, hclass⟩ :=
    TauCeti.exists_forall_unitDisc_eq_unitDiscStandardAutomorphismEquiv
      hg_diff hh_diff hg_bij.mapsTo hh_maps hleft hright
  have hg_form : ∀ ξ ∈ Metric.ball (0 : ℂ) 1,
      g ξ = (u : ℂ) * ((ξ - (c : ℂ)) / (1 - (starRingEnd ℂ) (c : ℂ) * ξ)) := by
    intro ξ hξ
    have hcl := hclass (Complex.UnitDisc.mk ξ (mem_ball_zero_iff.mp hξ))
    rw [TauCeti.coe_unitDiscStandardAutomorphismEquiv_apply] at hcl; exact hcl
  have hg_tendsto_one : Tendsto g (𝓝[Metric.ball 0 1] 1) (𝓝 1) := by
    have h1 : Tendsto κ (𝓝[Metric.ball 0 1] 1) (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 < z.im}) :=
      TauCeti.tendsto_I_mul_one_add_div_one_sub_nhdsWithin_one.congr fun ξ ↦ by
        dsimp [κ]; rw [cayleyDiskToUHP_def, mul_div_assoc]
    have h2 : Tendsto κinv (cobounded ℂ) (𝓝 1) :=
      TauCeti.tendsto_sub_I_div_add_I_cobounded.congr fun w ↦ (cayleyUHPToDisk_def w).symm
    exact h2.comp (hψinf.comp h1)
  have hc1 : ‖(c : ℂ)‖ < 1 := c.norm_lt_one
  set cc : ℂ := (starRingEnd ℂ) (c : ℂ)
  have h1mc : 1 - (c : ℂ) ≠ 0 := fun h0 ↦ by
    linarith [show ‖(c : ℂ)‖ = 1 by rw [(sub_eq_zero.mp h0).symm, norm_one]]
  have h1mcc : 1 - cc ≠ 0 := fun h0 ↦ by
    have h1 : cc = 1 := (sub_eq_zero.mp h0).symm
    linarith [show ‖(c : ℂ)‖ = 1 by simpa [cc, norm_conj] using congrArg norm h1]
  have hlim_eq : (u : ℂ) * ((1 - (c : ℂ)) / (1 - cc * 1)) = 1 := by
    have hcont : ContinuousAt (fun ξ : ℂ ↦ (u : ℂ) * ((ξ - (c : ℂ)) / (1 - cc * ξ))) 1 :=
      continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).div
        (by fun_prop) (by simpa using h1mcc))
    have hnb : (𝓝[Metric.ball (0 : ℂ) 1] 1).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
      (by rw [closure_ball (0 : ℂ) one_ne_zero, mem_closedBall_zero_iff, norm_one])
    refine tendsto_nhds_unique (hcont.continuousWithinAt.tendsto.congr' ?_) hg_tendsto_one
    filter_upwards [self_mem_nhdsWithin] with ξ hξ; exact (hg_form ξ hξ).symm
  have hu_eq : (u : ℂ) = (1 - cc) / (1 - (c : ℂ)) := by
    rw [mul_one] at hlim_eq
    have hmul := congrArg (· * ((1 - cc) / (1 - (c : ℂ)))) hlim_eq
    field_simp [h1mcc, h1mc] at hmul ⊢; simpa [mul_comm] using hmul
  set a : ℝ := ‖1 - (c : ℂ)‖ ^ 2 / (1 - ‖(c : ℂ)‖ ^ 2)
  set b : ℝ := (2 * (c : ℂ).im) / (1 - ‖(c : ℂ)‖ ^ 2)
  refine ⟨a, b, div_pos (sq_pos_of_pos (norm_pos_iff.mpr h1mc))
    (by nlinarith [norm_nonneg (c : ℂ)]), fun z hz ↦ ?_⟩
  set ξ : ℂ := κinv z
  have hξ_mem : ξ ∈ Metric.ball (0 : ℂ) 1 := hκi.mapsTo hz
  have hψz : ψ z = κ (g ξ) := by
    dsimp only [g, ξ, κ, κinv]
    rw [cayleyDiskToUHP_cayleyUHPToDisk (TauCeti.add_I_ne_zero_of_im_nonneg hz.le)]
    exact (cayleyDiskToUHP_cayleyUHPToDisk
      (TauCeti.add_I_ne_zero_of_im_nonneg (hψbij.mapsTo hz).le)).symm
  have hξ_eq : ξ = (z - I) / (z + I) := cayleyUHPToDisk_def z
  have hzI : z + I ≠ 0 := TauCeti.add_I_ne_zero_of_im_nonneg hz.le
  have h1mccξ : 1 - cc * ξ ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one (mem_ball_zero_iff.mp hξ_mem).le
      hc1
  have hnorm_1mc : (‖1 - (c : ℂ)‖ : ℂ) ^ 2 = (1 - (c : ℂ)) * (1 - cc) := by
    rw [← ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, map_sub,
      map_one]; ring
  have hnorm_c : (‖(c : ℂ)‖ : ℂ) ^ 2 = (c : ℂ) * cc := by
    rw [← ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]; ring
  have him_c : (2 * (c : ℂ).im : ℂ) = I * (cc - (c : ℂ)) := by
    apply Complex.ext <;> simp [cc, conj_re, conj_im]; ring
  have hnum_id : 1 + (1 - cc) / (1 - (c : ℂ)) * ((ξ - (c : ℂ)) / (1 - cc * ξ)) =
      ((1 - (c : ℂ)) * (1 - cc * ξ) + (1 - cc) * (ξ - (c : ℂ))) /
        ((1 - (c : ℂ)) * (1 - cc * ξ)) := by field_simp [h1mc, h1mccξ]
  have hden_id : 1 - (1 - cc) / (1 - (c : ℂ)) * ((ξ - (c : ℂ)) / (1 - cc * ξ)) =
      ((1 - (c : ℂ)) * (1 - cc * ξ) - (1 - cc) * (ξ - (c : ℂ))) /
        ((1 - (c : ℂ)) * (1 - cc * ξ)) := by field_simp [h1mc, h1mccξ]
  have hden_simpl : (1 - (c : ℂ)) * (1 - cc * ξ) - (1 - cc) * (ξ - (c : ℂ)) =
      2 * I * (1 - (c : ℂ) * cc) / (z + I) := by
    rw [hξ_eq]; field_simp [hzI]; ring
  have hnum_simpl : I * ((1 - (c : ℂ)) * (1 - cc * ξ) + (1 - cc) * (ξ - (c : ℂ))) =
      2 * I * ((1 - (c : ℂ)) * (1 - cc) * z + I * (cc - (c : ℂ))) / (z + I) := by
    rw [hξ_eq]; field_simp [hzI]; ring
  rw [hψz, show κ (g ξ) = I * ((1 + g ξ) / (1 - g ξ)) from cayleyDiskToUHP_def (g ξ),
    hg_form ξ hξ_mem, hu_eq]
  dsimp only [a, b]; push_cast; rw [hnorm_c, him_c, hnorm_1mc]
  rw [hnum_id, hden_id, div_div_div_cancel_right₀ (mul_ne_zero h1mc h1mccξ),
    mul_div_assoc', hnum_simpl, hden_simpl, div_div_div_cancel_right₀ hzI]
  have h2I : (2 : ℂ) * I ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
  have h1m_ccc : 1 - (c : ℂ) * cc ≠ 0 := by
    rw [← hnorm_c]
    exact_mod_cast (show 1 - ‖(c : ℂ)‖ ^ 2 ≠ 0 by nlinarith [norm_nonneg (c : ℂ)])
  field_simp [h2I, h1m_ccc]

/-- **Carathéodory boundary extension for upper graph domains:** every conformal map
`F : ℍ → Ω⁺` onto the upper graph domain of a continuous `f : ℝ → ℝ` sending `∞` to `∞`
extends continuously and bijectively to `{z : ℂ | 0 ≤ z.im} → closure (upperGraphDomain f)`
and maps `{z : ℂ | z.im = 0}` bijectively onto `graphSet f`. -/
theorem exists_caratheodory_extension_upperGraphDomain {f : ℝ → ℝ} (hf : Continuous f)
    {F : ℂ → ℂ} (hFd : DifferentiableOn ℂ F {z : ℂ | 0 < z.im})
    (hFbij : BijOn F {z : ℂ | 0 < z.im} (upperGraphDomain f))
    (hFinf : Tendsto F (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 < z.im}) (cobounded ℂ)) :
    ∃ Fext : ℂ → ℂ, EqOn Fext F {z : ℂ | 0 < z.im} ∧
      ContinuousOn Fext {z : ℂ | 0 ≤ z.im} ∧
      BijOn Fext {z : ℂ | 0 ≤ z.im} (closure (upperGraphDomain f)) ∧
      BijOn Fext {z : ℂ | z.im = 0} (graphSet f) := by
  have hJ : TauCeti.IsJordanCurve (insert (∞ : OnePoint ℂ)
      (((↑) : ℂ → OnePoint ℂ) '' frontier (upperGraphDomain f))) := by
    rw [frontier_upperGraphDomain hf]; exact isJordanCurve_insert_infty_graphSet hf
  obtain ⟨F₀, hF₀c, hF₀d, hF₀H, hF₀cl, hF₀R, hF₀inf⟩ :=
    TauCeti.exists_continuousOn_bijOn_upperHalfPlaneSet_of_isJordanCurve_insert_infty
      (isOpen_upperGraphDomain hf) (isConnected_upperGraphDomain hf) hJ
  change BijOn F₀ {z : ℂ | 0 < z.im} (upperGraphDomain f) at hF₀H
  change DifferentiableOn ℂ F₀ {z : ℂ | 0 < z.im} at hF₀d
  rw [frontier_upperGraphDomain hf] at hF₀R
  let Hbar : Set ℂ := {z : ℂ | 0 ≤ z.im}
  let ClΩ : Set ℂ := closure (upperGraphDomain f)
  let F₀inv : ℂ → ℂ := Function.invFunOn F₀ Hbar
  have hF₀inv_bij : BijOn F₀inv ClΩ Hbar :=
    hF₀cl.symm ⟨fun _ hw ↦ hF₀cl.surjOn.rightInvOn_invFunOn hw,
      fun _ hz ↦ hF₀cl.injOn.leftInvOn_invFunOn hz⟩
  have hHbar_cl : IsClosed Hbar := isClosed_le continuous_const Complex.continuous_im
  have hF₀_proper : IsProperMap (fun z : Hbar ↦ (⟨F₀ z, hF₀cl.mapsTo z.2⟩ : ClΩ)) := by
    refine isProperMap_iff_tendsto_cocompact.mpr
      ⟨(hF₀c.comp_continuous continuous_subtype_val fun z ↦ z.2).subtype_mk _, ?_⟩
    have h1 : Tendsto (fun x : Hbar ↦ F₀ (x : ℂ)) (cocompact Hbar) (cocompact ℂ) := by
      rw [← Metric.cobounded_eq_cocompact (α := ℂ)]
      refine hF₀inf.comp (tendsto_inf.mpr
        ⟨?_, tendsto_principal.mpr (Eventually.of_forall fun x : Hbar ↦ x.2)⟩)
      rw [Metric.cobounded_eq_cocompact (α := ℂ)]
      exact hHbar_cl.isClosedEmbedding_subtypeVal.tendsto_cocompact
    rw [hasBasis_cocompact.tendsto_right_iff]
    intro K hK
    filter_upwards [(hasBasis_cocompact.tendsto_right_iff.mp h1) _
      (hK.image continuous_subtype_val)] with x hx hxK
    exact hx ⟨⟨F₀ x, hF₀cl.mapsTo x.2⟩, hxK, rfl⟩
  have hF₀inv_cocompact :
      Tendsto (fun w : ClΩ ↦ F₀inv w) (cocompact ClΩ) (cobounded ℂ) := by
    let g : Hbar → ClΩ := fun z ↦ ⟨F₀ z, hF₀cl.mapsTo z.2⟩
    have hcont_inv :
        Continuous (fun w : ClΩ ↦ (⟨F₀inv w, hF₀inv_bij.mapsTo w.2⟩ : Hbar)) := by
      rw [continuous_iff_isClosed]; intro s hs
      have hpre : (fun w : ClΩ ↦
          (⟨F₀inv w, hF₀inv_bij.mapsTo w.2⟩ : Hbar)) ⁻¹' s = g '' s := by
        ext w; simp only [mem_preimage, mem_image, Subtype.exists, g, F₀inv]
        refine ⟨fun hw ↦ ⟨F₀inv w, hF₀inv_bij.mapsTo w.2, hw,
          Subtype.ext (hF₀cl.surjOn.rightInvOn_invFunOn w.2)⟩, ?_⟩
        rintro ⟨z, hz, hzs, hzw⟩
        have heq : F₀inv w = z := by
          rw [← congrArg Subtype.val hzw]; exact hF₀cl.injOn.leftInvOn_invFunOn hz
        convert hzs using 2
      rw [hpre]; exact hF₀_proper.isClosedMap s hs
    let e : Hbar ≃ₜ ClΩ :=
      { toFun := g, invFun := fun w ↦ ⟨F₀inv w, hF₀inv_bij.mapsTo w.2⟩,
        left_inv := fun z ↦ Subtype.ext (hF₀cl.injOn.leftInvOn_invFunOn z.2),
        right_inv := fun w ↦ Subtype.ext (hF₀cl.surjOn.rightInvOn_invFunOn w.2),
        continuous_toFun := hF₀_proper.continuous, continuous_invFun := hcont_inv }
    rw [Metric.cobounded_eq_cocompact]
    exact (isProperMap_iff_tendsto_cocompact.mp
      hHbar_cl.isClosedEmbedding_subtypeVal.isProperMap).2.comp
      (isProperMap_iff_tendsto_cocompact.mp e.symm.isProperMap).2
  let ψ : ℂ → ℂ := fun z ↦ F₀inv (F z)
  have hψ_maps : MapsTo ψ {z : ℂ | 0 < z.im} {z : ℂ | 0 < z.im} := fun z hz ↦ by
    have hFz := hFbij.mapsTo hz
    have hF₀inv_mem : 0 ≤ (F₀inv (F z)).im := hF₀inv_bij.mapsTo (subset_closure hFz)
    have hF₀_eq : F₀ (F₀inv (F z)) = F z :=
      hF₀cl.surjOn.rightInvOn_invFunOn (subset_closure hFz)
    by_contra hle
    have hmem : F₀ (F₀inv (F z)) ∈ graphSet f :=
      hF₀R.mapsTo (le_antisymm (not_lt.mp hle) hF₀inv_mem)
    rw [hF₀_eq, mem_graphSet] at hmem; linarith [show f (F z).re < (F z).im from hFz]
  have hψ_bij : BijOn ψ {z : ℂ | 0 < z.im} {z : ℂ | 0 < z.im} :=
    ⟨hψ_maps, fun z₁ hz₁ z₂ hz₂ h ↦ hFbij.injOn hz₁ hz₂
        ((hF₀cl.surjOn.rightInvOn_invFunOn (subset_closure (hFbij.mapsTo hz₁))).symm.trans
          ((congrArg F₀ h).trans
            (hF₀cl.surjOn.rightInvOn_invFunOn (subset_closure (hFbij.mapsTo hz₂))))),
      fun w hw ↦ by
        obtain ⟨z, hz, hFz⟩ := hFbij.surjOn (hF₀H.mapsTo hw)
        refine ⟨z, hz, ?_⟩
        dsimp [ψ]; rw [hFz]
        exact hF₀cl.injOn.leftInvOn_invFunOn (show 0 ≤ w.im from le_of_lt hw)⟩
  have hψ_diff : DifferentiableOn ℂ ψ {z : ℂ | 0 < z.im} := by
    have hF₀i_uhp : DifferentiableOn ℂ (Function.invFunOn F₀ {z : ℂ | 0 < z.im})
        (upperGraphDomain f) := by
      simpa only [hF₀H.image_eq] using DifferentiableOn.invFunOn hF₀d isOpen_uhp hF₀H.injOn
    refine (hF₀i_uhp.comp hFd hFbij.mapsTo).congr fun z hz ↦ ?_
    have hF₀_eq : F₀ (ψ z) = F z :=
      hF₀cl.surjOn.rightInvOn_invFunOn (subset_closure (hFbij.mapsTo hz))
    exact (hF₀H.injOn.leftInvOn_invFunOn (hψ_maps hz)).symm.trans (congrArg _ hF₀_eq)
  have hψ_inf : Tendsto ψ (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 < z.im}) (cobounded ℂ) := by
    classical
    have hmem_cl : ∀ z : ℂ, z ∈ {z : ℂ | 0 < z.im} → F z ∈ ClΩ :=
      fun z hz ↦ subset_closure (hFbij.mapsTo hz)
    let fCl : ℂ → ClΩ := fun z ↦
      if hz : F z ∈ ClΩ then ⟨F z, hz⟩ else ⟨F I, hmem_cl I (by simp)⟩
    have h1 : Tendsto fCl (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 < z.im}) (cocompact ClΩ) := by
      rw [hasBasis_cocompact.tendsto_right_iff]; intro K hK
      have hmem_cob : (((↑) : ClΩ → ℂ) '' K)ᶜ ∈ cobounded ℂ := by
        rw [Metric.cobounded_eq_cocompact]
        exact (hK.image continuous_subtype_val).compl_mem_cocompact
      filter_upwards [hFinf hmem_cob, mem_inf_of_right (mem_principal_self {z : ℂ | 0 < z.im})]
        with z hz_cob hz_im hfK
      exact hz_cob ⟨⟨F z, hmem_cl z hz_im⟩, by simpa [fCl, hmem_cl z hz_im] using hfK, rfl⟩
    refine (hF₀inv_cocompact.comp h1).congr' ?_
    filter_upwards [mem_inf_of_right (mem_principal_self {z : ℂ | 0 < z.im})] with z hz
    simp [fCl, hmem_cl z hz, ψ]
  obtain ⟨a, b, ha, hψ_aff⟩ := exists_real_affine_of_biholomorph_uhp_tendsto_cobounded
    hψ_diff hψ_bij hψ_inf
  let A : ℂ → ℂ := fun z ↦ (a : ℂ) * z + (b : ℂ)
  have hA_im : ∀ z : ℂ, (A z).im = a * z.im := fun z ↦ by
    simp [A, add_im, mul_im, ofReal_re, ofReal_im]
  have hA_inj : Function.Injective A := fun z₁ z₂ h ↦
    mul_left_cancel₀ (ofReal_ne_zero.mpr ha.ne') (add_right_cancel h)
  have hA_inv : ∀ w : ℂ, A ((w - (b : ℂ)) / (a : ℂ)) = w := fun w ↦ by
    dsimp [A]; rw [mul_div_cancel₀ _ (ofReal_ne_zero.mpr ha.ne'), sub_add_cancel]
  refine ⟨fun z ↦ F₀ (A z), fun z hz ↦ ?_, ?_, ?_, ?_⟩
  · change F₀ (A z) = F z; rw [show A z = ψ z from (hψ_aff z hz).symm]
    exact hF₀cl.surjOn.rightInvOn_invFunOn (subset_closure (hFbij.mapsTo hz))
  · exact hF₀c.comp (by unfold A; fun_prop : Continuous A).continuousOn fun z hz ↦
      show 0 ≤ (A z).im by rw [hA_im]; exact mul_nonneg ha.le hz
  · exact hF₀cl.comp ⟨fun z hz ↦
        show 0 ≤ (A z).im by rw [hA_im]; exact mul_nonneg ha.le hz,
      hA_inj.injOn, fun w hw ↦ ⟨(w - (b : ℂ)) / (a : ℂ),
        show 0 ≤ ((w - (b : ℂ)) / (a : ℂ)).im by
          rw [div_ofReal_im, sub_im, ofReal_im, sub_zero]; exact div_nonneg hw ha.le, hA_inv w⟩⟩
  · exact hF₀R.comp ⟨fun z hz ↦
        show (A z).im = 0 by rw [hA_im, show z.im = 0 from hz, mul_zero],
      hA_inj.injOn, fun w hw ↦ ⟨(w - (b : ℂ)) / (a : ℂ),
        show ((w - (b : ℂ)) / (a : ℂ)).im = 0 by
          rw [div_ofReal_im, sub_im, ofReal_im, sub_zero, show w.im = 0 from hw, zero_div],
        hA_inv w⟩⟩

/-! ### Continuous argument branch of the conformal difference quotient -/

private lemma continuousOn_conformalDiffQuot {F : ℂ → ℂ}
    (hFd : DifferentiableOn ℂ F {z : ℂ | 0 < z.im})
    (hFc : ContinuousOn F {z : ℂ | 0 ≤ z.im}) :
    ContinuousOn (fun p : ℂ × ℂ ↦ conformalDiffQuot F p.1 p.2)
      ({z : ℂ | 0 < z.im} ×ˢ {z : ℂ | 0 ≤ z.im}) := by
  rintro ⟨z₀, ζ₀⟩ ⟨hz₀, hζ₀⟩
  rcases eq_or_ne z₀ ζ₀ with rfl | hne
  · refine ContinuousAt.continuousWithinAt (Metric.continuousAt_iff.mpr fun ε hε ↦ ?_)
    have hd_cont : ContinuousAt (deriv F) z₀ :=
      ((hFd.deriv isOpen_uhp).differentiableAt (isOpen_uhp.mem_nhds hz₀)).continuousAt
    obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.isOpen_iff.mp isOpen_uhp z₀ hz₀
    obtain ⟨δ₂, hδ₂, hball₂⟩ :=
      Metric.continuousAt_iff.mp hd_cont (ε / 2) (half_pos hε)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ⟨z, ζ⟩ hp ↦ ?_⟩
    have hz_ball : z ∈ Metric.ball z₀ (min δ₁ δ₂) := (le_max_left _ _).trans_lt hp
    have hζ_ball : ζ ∈ Metric.ball z₀ (min δ₁ δ₂) := (le_max_right _ _).trans_lt hp
    have hsub : Metric.ball z₀ (min δ₁ δ₂) ⊆ {w : ℂ | 0 < w.im} :=
      (Metric.ball_subset_ball (min_le_left _ _)).trans hball₁
    have hbd : ∀ w ∈ Metric.ball z₀ (min δ₁ δ₂),
        ‖deriv F w - deriv F z₀‖ ≤ ε / 2 := by
      intro w hw
      have h := hball₂ ((Metric.ball_subset_ball (min_le_right _ _)) hw)
      rw [dist_eq_norm] at h; exact h.le
    rw [conformalDiffQuot_self, dist_eq_norm]
    rcases eq_or_ne z ζ with rfl | hzζ
    · rw [conformalDiffQuot_self]; exact (hbd z hz_ball).trans_lt (half_lt_self hε)
    · let g : ℂ → ℂ := fun w ↦ F w - deriv F z₀ * w
      have hg_diff : ∀ w ∈ Metric.ball z₀ (min δ₁ δ₂), DifferentiableAt ℂ g w := by
        intro w hw
        exact (hFd.differentiableAt (isOpen_uhp.mem_nhds (hsub hw))).sub
          (differentiableAt_id.const_mul _)
      have hg_bd : ∀ w ∈ Metric.ball z₀ (min δ₁ δ₂), ‖deriv g w‖ ≤ ε / 2 := by
        intro w hw
        have hFw := (hFd.differentiableAt (isOpen_uhp.mem_nhds (hsub hw))).hasDerivAt
        have hderiv : deriv g w = deriv F w - deriv F z₀ :=
          (hFw.sub ((hasDerivAt_id w).const_mul (deriv F z₀))).deriv.trans (by simp)
        rw [hderiv]; exact hbd w hw
      have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le hg_diff hg_bd
        (convex_ball z₀ (min δ₁ δ₂)) hζ_ball hz_ball
      have hdiff_eq : conformalDiffQuot F z ζ - deriv F z₀ = (g z - g ζ) / (z - ζ) := by
        rw [conformalDiffQuot_of_ne F hzζ]; dsimp [g]; field_simp [sub_ne_zero.mpr hzζ]; ring
      rw [hdiff_eq, norm_div]
      exact ((div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hzζ))).mpr hmvt).trans_lt
        (half_lt_self hε)
  · have hopen : IsOpen {p : ℂ × ℂ | p.1 ≠ p.2} :=
      isOpen_ne_fun continuous_fst continuous_snd
    have hcont_q : ContinuousWithinAt (fun p : ℂ × ℂ ↦ (F p.1 - F p.2) / (p.1 - p.2))
        ({z : ℂ | 0 < z.im} ×ˢ {z : ℂ | 0 ≤ z.im}) (z₀, ζ₀) := by
      have h1 : ContinuousWithinAt (fun p : ℂ × ℂ ↦ F p.1)
          ({z : ℂ | 0 < z.im} ×ˢ {z : ℂ | 0 ≤ z.im}) (z₀, ζ₀) :=
        (hFc.comp (s := {z : ℂ | 0 < z.im} ×ˢ {z : ℂ | 0 ≤ z.im}) continuousOn_fst
          fun p hp ↦ show 0 ≤ p.1.im from le_of_lt hp.1) (z₀, ζ₀) ⟨hz₀, hζ₀⟩
      have h2 : ContinuousWithinAt (fun p : ℂ × ℂ ↦ F p.2)
          ({z : ℂ | 0 < z.im} ×ˢ {z : ℂ | 0 ≤ z.im}) (z₀, ζ₀) :=
        (hFc.comp (s := {z : ℂ | 0 < z.im} ×ˢ {z : ℂ | 0 ≤ z.im}) continuousOn_snd
          fun _ hp ↦ hp.2) (z₀, ζ₀) ⟨hz₀, hζ₀⟩
      exact (h1.sub h2).div (continuousAt_fst.sub continuousAt_snd).continuousWithinAt
        (sub_ne_zero.mpr hne)
    refine hcont_q.congr_of_eventuallyEq ?_ (conformalDiffQuot_of_ne F hne)
    filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hne)] with p hp
    exact conformalDiffQuot_of_ne F hp

private lemma exists_continuousArgBranch_of_convex {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] {S : Set V}
    (hS : Convex ℝ S) {g : V → ℂ} (hgc : ContinuousOn g S) (hgne : ∀ x ∈ S, g x ≠ 0) :
    ∃ θ : V → ℝ, IsContinuousArgBranch g S θ := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨fun _ ↦ 0,
      isContinuousArgBranch_iff.mpr ⟨continuousOn_empty _, fun _ hx ↦ hx.elim⟩⟩
  let gSub : C(S, {z : ℂ // z ≠ 0}) :=
    ⟨fun x ↦ ⟨g x.1, hgne x.1 x.2⟩, hgc.domRestrict.subtype_mk _⟩
  obtain ⟨L, ⟨-, hL_lift⟩, -⟩ :=
    Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts_of_convex hS gSub ⟨x₀, hx₀⟩
      (Complex.log (g x₀)) (Subtype.ext (Complex.exp_log (hgne x₀ hx₀)))
  let Lext : V → ℂ := fun x ↦ if hx : x ∈ S then L ⟨x, hx⟩ else 0
  have hLext_cont : ContinuousOn Lext S := continuousOn_iff_continuous_domRestrict.mpr
    (L.continuous.congr fun x ↦ by simp [Lext, x.2])
  have hLext_exp : EqOn (Complex.exp ∘ Lext) g S := fun x hx ↦ by
    have h := congrArg (fun (f : S → {z : ℂ // z ≠ 0}) ↦ (f ⟨x, hx⟩).1) hL_lift
    have h1 : Lext x = L ⟨x, hx⟩ := by simp [Lext, hx]
    change Complex.exp (Lext x) = g x; rw [h1]; exact h
  exact ⟨fun x ↦ (Lext x).im, isContinuousArgBranch_im_of_eqOn_exp_comp hLext_cont hLext_exp⟩

/-- **Continuous argument branch for graph domains:** if
`F : ℍ̄ → closure (upperGraphDomain f)` is a Carathéodory-extended conformal map of the upper
graph domain of a continuous `f`, then there exists a continuous branch `φ : ℂ × ℂ → ℝ` of
`arg (conformalDiffQuot F)` on `ℍ × ℍ̄` satisfying `|φ (z, ζ)| < 3 * π / 2` for
`z ∈ ℍ, ζ ∈ ℝ`, symmetric on `ℍ × ℍ`, and restricting on the diagonal to a continuous branch
of `arg (deriv F)` on `ℍ`. -/
theorem exists_continuousArgBranch_conformalDiffQuot_upperGraphDomain {f : ℝ → ℝ}
    {F : ℂ → ℂ} (hFd : DifferentiableOn ℂ F {z : ℂ | 0 < z.im})
    (hFc : ContinuousOn F {z : ℂ | 0 ≤ z.im})
    (hFH : BijOn F {z : ℂ | 0 < z.im} (upperGraphDomain f))
    (hFcl : BijOn F {z : ℂ | 0 ≤ z.im} (closure (upperGraphDomain f)))
    (hFR : BijOn F {z : ℂ | z.im = 0} (graphSet f)) :
    ∃ φ : ℂ × ℂ → ℝ,
      IsContinuousArgBranch (fun p : ℂ × ℂ ↦ conformalDiffQuot F p.1 p.2)
        ({z : ℂ | 0 < z.im} ×ˢ {z : ℂ | 0 ≤ z.im}) φ ∧
      (∀ z ζ : ℂ, 0 < z.im → ζ.im = 0 → |φ (z, ζ)| < 3 * Real.pi / 2) ∧
      (∀ z ζ : ℂ, 0 < z.im → 0 < ζ.im → φ (z, ζ) = φ (ζ, z)) ∧
      IsContinuousArgBranch (deriv F) {z : ℂ | 0 < z.im} (fun z ↦ φ (z, z)) := by
  let S : Set (ℂ × ℂ) := {z : ℂ | 0 < z.im} ×ˢ {z : ℂ | 0 ≤ z.im}
  have hS_conv : Convex ℝ S := (convex_halfSpace_im_gt 0).prod (convex_halfSpace_im_ge 0)
  have hq_ne : ∀ p ∈ S, conformalDiffQuot F p.1 p.2 ≠ 0 := by
    rintro ⟨z, ζ⟩ ⟨hz, hζ⟩
    rcases eq_or_ne z ζ with rfl | hne
    · rw [conformalDiffQuot_self]
      exact TauCeti.deriv_ne_zero_of_injOn hFd isOpen_uhp hFH.injOn hz
    · rw [conformalDiffQuot_of_ne F hne]
      exact div_ne_zero (sub_ne_zero.mpr fun h ↦
        hne (hFcl.injOn (show 0 ≤ z.im from le_of_lt hz) hζ h)) (sub_ne_zero.mpr hne)
  obtain ⟨φ₀, hφ₀⟩ := exists_continuousArgBranch_of_convex hS_conv
    (continuousOn_conformalDiffQuot hFd hFc) hq_ne
  let HR : Set (ℂ × ℂ) := {z : ℂ | 0 < z.im} ×ˢ {z : ℂ | z.im = 0}
  have hHR_sub : HR ⊆ S := fun p hp ↦
    ⟨hp.1, show 0 ≤ p.2.im from (show p.2.im = 0 from hp.2).ge⟩
  have hR_conv : Convex ℝ {z : ℂ | z.im = 0} := fun z₁ hz₁ z₂ hz₂ a b _ _ _ ↦ by
    change (a • z₁ + b • z₂).im = 0
    simp [show z₁.im = 0 from hz₁, show z₂.im = 0 from hz₂]
  have hHR_conn : IsPreconnected HR :=
    (convex_halfSpace_im_gt 0).isPreconnected.prod hR_conv.isPreconnected
  let w : ℂ × ℂ → ℂ := fun p ↦ -I * (F p.1 - F p.2)
  let α : ℂ × ℂ → ℝ := fun p ↦ (w p).arg + Real.pi / 2 - (p.1 - p.2).arg
  have hw_slit : ∀ p ∈ HR, w p ∈ Complex.slitPlane := fun ⟨z, ζ⟩ ⟨hz, hζ⟩ ↦ by
    have hFz : f (F z).re < (F z).im := hFH.mapsTo hz
    have hFζ : (F ζ).im = f (F ζ).re := hFR.mapsTo hζ
    rw [mem_slitPlane_iff]
    by_cases hre : (F z).re = (F ζ).re
    · left; simp only [w, neg_mul, neg_re, mul_re, I_re, zero_mul, I_im, one_mul, zero_sub,
        neg_neg, sub_im, hFζ, ← hre]; linarith
    · right; simp only [w, neg_mul, neg_im, mul_im, I_re, zero_mul, I_im, one_mul, zero_add,
        sub_re, ne_eq, neg_eq_zero]; exact sub_ne_zero.mpr hre
  have hsub_slit : ∀ p ∈ HR, p.1 - p.2 ∈ Complex.slitPlane := by
    rintro ⟨z, ζ⟩ ⟨hz, hζ⟩
    exact mem_slitPlane_iff.mpr (Or.inr (by
      simp [show ζ.im = 0 from hζ, (show 0 < z.im from hz).ne']))
  have hα_branch :
      IsContinuousArgBranch (fun p : ℂ × ℂ ↦ conformalDiffQuot F p.1 p.2) HR α := by
    have hw_cont : ContinuousOn w HR := continuousOn_const.mul
      ((hFc.comp (s := HR) continuousOn_fst fun p hp ↦ show 0 ≤ p.1.im from le_of_lt hp.1).sub
        (hFc.comp (s := HR) continuousOn_snd fun p hp ↦
          show 0 ≤ p.2.im from (show p.2.im = 0 from hp.2).ge))
    have hα_cont : ContinuousOn α HR :=
      ((continuousOn_arg.comp hw_cont hw_slit).add continuousOn_const).sub
        (continuousOn_arg.comp (continuousOn_fst.sub continuousOn_snd) hsub_slit)
    refine isContinuousArgBranch_iff.mpr ⟨hα_cont, fun ⟨z, ζ⟩ hp ↦ ?_⟩
    refine ⟨hq_ne (z, ζ) (hHR_sub hp), ?_⟩
    have hne : z ≠ ζ := fun h ↦ by
      have him := congrArg Complex.im h
      linarith [show 0 < z.im from hp.1, show ζ.im = 0 from hp.2]
    rw [conformalDiffQuot_of_ne F hne]
    have hnum_eq : F z - F ζ = (‖F z - F ζ‖ : ℂ) *
        Complex.exp ((((w (z, ζ)).arg + Real.pi / 2 : ℝ) : ℂ) * I) := by
      have hw_norm : ‖w (z, ζ)‖ = ‖F z - F ζ‖ := by simp [w]
      have harg_w := Complex.norm_mul_exp_arg_mul_I (w (z, ζ))
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_pi_div_two_mul_I, ← mul_assoc, ← hw_norm,
        harg_w]
      dsimp only [w]; linear_combination (F z - F ζ) * I_sq
    conv_lhs => rw [hnum_eq, (Complex.norm_mul_exp_arg_mul_I (z - ζ)).symm]
    rw [norm_div, ofReal_div, mul_div_mul_comm, ← Complex.exp_sub]
    dsimp only [α]; push_cast; rw [sub_mul]
  obtain ⟨k, hk⟩ := (hφ₀.mono hHR_sub).exists_eq_add_int_mul_two_pi hHR_conn hα_branch
  let φ : ℂ × ℂ → ℝ := fun p ↦ φ₀ p + ((-k : ℤ) : ℝ) * (2 * Real.pi)
  have hφ_branch :
      IsContinuousArgBranch (fun p : ℂ × ℂ ↦ conformalDiffQuot F p.1 p.2) S φ :=
    hφ₀.add_int_mul_two_pi (-k)
  refine ⟨φ, hφ_branch, fun z ζ hz hζ ↦ ?_, fun z ζ hz hζ ↦ ?_, ?_⟩
  · have hφ_eq : φ (z, ζ) = α (z, ζ) := by
      have h := hk (z, ζ) ⟨hz, hζ⟩; dsimp only [φ]; push_cast; linarith
    rw [hφ_eq]
    have hw_arg_lt : (w (z, ζ)).arg < Real.pi := by
      rcases mem_slitPlane_iff.mp (hw_slit (z, ζ) ⟨hz, hζ⟩) with hre | him
      · exact arg_lt_pi_iff.mpr (Or.inl hre.le)
      · exact arg_lt_pi_iff.mpr (Or.inr him)
    have hsub_im : 0 < (z - ζ).im := by simp [show ζ.im = 0 from hζ, hz]
    have hsub_pos : 0 < (z - ζ).arg := lt_of_le_of_ne (arg_nonneg_iff.mpr hsub_im.le) fun h ↦
      hsub_im.ne' (arg_eq_zero_iff.mp h.symm).2
    have hsub_lt : (z - ζ).arg < Real.pi := arg_lt_pi_iff.mpr (Or.inr hsub_im.ne')
    rw [abs_lt]; dsimp only [α]; constructor <;> linarith [neg_pi_lt_arg (w (z, ζ))]
  · let HH : Set (ℂ × ℂ) := {z : ℂ | 0 < z.im} ×ˢ {z : ℂ | 0 < z.im}
    have hHH_conn : IsPreconnected HH :=
      (convex_halfSpace_im_gt 0).isPreconnected.prod (convex_halfSpace_im_gt 0).isPreconnected
    have hHH_sub : HH ⊆ S := fun p hp ↦ ⟨hp.1, show 0 ≤ p.2.im from le_of_lt hp.2⟩
    have hswap : IsContinuousArgBranch (fun p : ℂ × ℂ ↦ conformalDiffQuot F p.1 p.2) HH
        (fun p ↦ φ (p.2, p.1)) := by
      rw [isContinuousArgBranch_iff] at hφ_branch ⊢
      refine ⟨hφ_branch.1.comp continuous_swap.continuousOn
        (fun p hp ↦ ⟨hp.2, show 0 ≤ p.1.im from le_of_lt hp.1⟩), fun p hp ↦ ?_⟩
      simpa only [conformalDiffQuot_comm F p.1 p.2] using
        hφ_branch.2 (p.2, p.1) ⟨hp.2, show 0 ≤ p.1.im from le_of_lt hp.1⟩
    exact (hφ_branch.mono hHH_sub).eqOn_of_eq hHH_conn hswap (x₀ := (I, I))
      ⟨by simp, by simp⟩ rfl ⟨hz, hζ⟩
  · rw [isContinuousArgBranch_iff] at hφ_branch ⊢
    refine ⟨hφ_branch.1.comp (continuousOn_id.prodMk continuousOn_id) fun z hz ↦
        ⟨hz, show 0 ≤ z.im from le_of_lt hz⟩, fun z hz ↦ ?_⟩
    simpa only [conformalDiffQuot_self] using
      hφ_branch.2 (z, z) ⟨hz, show 0 ≤ z.im from le_of_lt hz⟩

/-! ### Boundedness of `arg F'` for graph domains -/

private lemma tanh_monotone : Monotone Real.tanh := fun x y hxy ↦ by
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
    Real.sinh_eq, Real.cosh_eq, Real.sinh_eq, Real.cosh_eq,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : Real.exp x * Real.exp (-y) ≤ 1 := by
    rw [← Real.exp_add]; exact Real.exp_le_one_iff.mpr (by linarith)
  have h2 : 1 ≤ Real.exp y * Real.exp (-x) := by
    rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
  nlinarith [Real.exp_pos x, Real.exp_pos y, Real.exp_pos (-x), Real.exp_pos (-y)]

private lemma hasDerivAt_argBranch_of_hasDerivAt {h : ℝ → ℂ} {θ : ℝ → ℝ} {r : ℝ}
    {h' : ℂ} {J : Set ℝ} (hJ : J ∈ 𝓝 r) (hθ : IsContinuousArgBranch h J θ)
    (hh : HasDerivAt h h' r) : HasDerivAt θ ((h' / h r).im) r := by
  rw [isContinuousArgBranch_iff] at hθ
  have hr_mem : r ∈ J := mem_of_mem_nhds hJ
  have hhr_ne : h r ≠ 0 := (hθ.2 r hr_mem).1
  have h1_slit : (1 : ℂ) ∈ Complex.slitPlane := mem_slitPlane_iff.mpr (Or.inl zero_lt_one)
  have hev_slit : ∀ᶠ t in 𝓝 r, h t / h r ∈ Complex.slitPlane :=
    (hh.continuousAt.div_const (h r)).preimage_mem_nhds
      (by simpa [div_self hhr_ne] using isOpen_slitPlane.mem_nhds h1_slit)
  have hev_pi : ∀ᶠ t in 𝓝 r, |θ t - θ r| < Real.pi := by
    have h0 : θ r - θ r ∈ Metric.ball (0 : ℝ) Real.pi := by simp [Real.pi_pos]
    have h := (((hθ.1 r hr_mem).continuousAt hJ).sub continuousAt_const).preimage_mem_nhds
      (Metric.isOpen_ball.mem_nhds h0)
    filter_upwards [h] with t ht; simpa [Real.dist_eq] using ht
  have hev_eq : θ =ᶠ[𝓝 r] fun t ↦ θ r + (Complex.log (h t / h r)).im := by
    filter_upwards [hJ, hev_slit, hev_pi] with t ht hslit hpi
    obtain ⟨hht_ne, hht_eq⟩ := hθ.2 t ht
    obtain ⟨-, hhr_eq⟩ := hθ.2 r hr_mem
    have hq_eq : h t / h r =
        (‖h t / h r‖ : ℂ) * Complex.exp (((θ t - θ r : ℝ) : ℂ) * I) := by
      rw [norm_div, ofReal_div]; conv_lhs => rw [hht_eq, hhr_eq]
      rw [mul_div_mul_comm, ← Complex.exp_sub]; push_cast; rw [sub_mul]
    have hnorm_ne : (‖h t / h r‖ : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (div_ne_zero hht_ne hhr_ne))
    have hexp_eq : Complex.exp (((θ t - θ r : ℝ) : ℂ) * I) =
        Complex.exp (((h t / h r).arg : ℂ) * I) :=
      mul_left_cancel₀ hnorm_ne
        (hq_eq.symm.trans (Complex.norm_mul_exp_arg_mul_I (h t / h r)).symm)
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
    have him := congrArg Complex.im hk
    simp only [ofReal_re, add_im, mul_im, intCast_re, intCast_im, zero_mul, add_zero, mul_re,
      ofReal_im, sub_zero, I_im, I_re, mul_one, mul_zero, re_ofNat, im_ofNat] at him
    have harg_lt : |(h t / h r).arg| < Real.pi := by
      rw [abs_lt]; refine ⟨neg_pi_lt_arg _, ?_⟩
      rcases mem_slitPlane_iff.mp hslit with hre | him'
      · exact arg_lt_pi_iff.mpr (Or.inl hre.le)
      · exact arg_lt_pi_iff.mpr (Or.inr him')
    have hk0 : k = 0 := by
      by_contra hk_ne
      have habs : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk_ne
      have h1 : 2 * Real.pi ≤ |(k : ℝ) * (2 * Real.pi)| := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]; nlinarith [Real.pi_pos]
      have h2 : |(θ t - θ r) - (h t / h r).arg| < 2 * Real.pi := by
        rw [abs_lt] at hpi harg_lt ⊢; constructor <;> linarith
      rw [show (θ t - θ r) - (h t / h r).arg = (k : ℝ) * (2 * Real.pi) by linarith] at h2
      linarith
    rw [hk0, Int.cast_zero, zero_mul, add_zero] at him; rw [Complex.log_im]; linarith
  have hd_log : HasDerivAt (fun t ↦ Complex.log (h t / h r)) (h' / h r / (h r / h r)) r :=
    (hh.div_const (h r)).clog_real (by simp [div_self hhr_ne, h1_slit])
  rw [div_self hhr_ne, div_one] at hd_log
  have hd_im : HasDerivAt (fun t ↦ θ r + (Complex.log (h t / h r)).im) ((h' / h r).im) r := by
    simpa using (Complex.imCLM.hasFDerivAt.comp_hasDerivAt r hd_log).const_add (θ r)
  exact hd_im.congr_of_eventuallyEq hev_eq

/-- **Boundedness of `arg F'` on the upper half-plane for graph domains:** if `f : ℝ → ℝ`
is continuous and `F : ℍ → upperGraphDomain f` is a conformal map sending `∞` to `∞`, then
every continuous branch `θ` of `arg (deriv F)` on `{z : ℂ | 0 < z.im}` is bounded. -/
theorem exists_bound_argBranch_deriv_upperGraphDomain {f : ℝ → ℝ} (hf : Continuous f)
    {F : ℂ → ℂ} (hFd : DifferentiableOn ℂ F {z : ℂ | 0 < z.im})
    (hFbij : BijOn F {z : ℂ | 0 < z.im} (upperGraphDomain f))
    (hFinf : Tendsto F (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 < z.im}) (cobounded ℂ))
    {θ : ℂ → ℝ} (hθ : IsContinuousArgBranch (deriv F) {z : ℂ | 0 < z.im} θ) :
    ∃ M : ℝ, ∀ z : ℂ, 0 < z.im → |θ z| ≤ M := by
  obtain ⟨Fext, hFext_eq, hFext_cont, hFext_cl, hFext_R⟩ :=
    exists_caratheodory_extension_upperGraphDomain hf hFd hFbij hFinf
  have hFext_d : DifferentiableOn ℂ Fext {z : ℂ | 0 < z.im} := hFd.congr hFext_eq
  have hFext_H : BijOn Fext {z : ℂ | 0 < z.im} (upperGraphDomain f) := hFbij.congr hFext_eq.symm
  obtain ⟨φ, hφ_branch, hφ_bdry, hφ_symm, hφ_diag⟩ :=
    exists_continuousArgBranch_conformalDiffQuot_upperGraphDomain hFext_d hFext_cont
      hFext_H hFext_cl hFext_R
  have hderiv_eq : EqOn (deriv Fext) (deriv F) {z : ℂ | 0 < z.im} := fun z hz ↦
    Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (isOpen_uhp.mem_nhds hz) hFext_eq)
  obtain ⟨k, hk⟩ := hθ.exists_eq_add_int_mul_two_pi (convex_halfSpace_im_gt 0).isPreconnected
    (hφ_diag.congr_fun hderiv_eq)
  obtain ⟨C₁, hC₁, C₂, hC₂, hlen_thm⟩ := exists_uhpGeodesicRay_length_le
  have htanh1_pos : 0 < Real.tanh 1 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr zero_lt_one) (Real.cosh_pos 1)
  set M₀ : ℝ := 3 * Real.pi / 2 + (4 + Real.pi / 2) + Real.pi / 2 +
    4 * (C₁ * Real.exp (2 * C₂)) / Real.tanh 1
  refine ⟨M₀ + |(k : ℝ) * (2 * Real.pi)|, fun z hz ↦ ?_⟩
  suffices hφ_bound : |φ (z, z)| ≤ M₀ by
    rw [hk z hz]; exact (abs_add_le _ _).trans (add_le_add hφ_bound le_rfl)
  obtain ⟨θ₀, hθ₀_Ioo, hζ_mem, hγ_im, hlen⟩ :=
    hlen_thm Fext hFext_d hFext_H.injOn z hz (z.re - z.im) (z.re + z.im) (by linarith)
  rw [harmonicMeasureUHP_symmetric_eq_half hz, div_div_eq_mul_div, div_one, mul_comm C₂ 2] at hlen
  let γ : ℝ → ℂ := uhpGeodesicRay z θ₀
  set ζ : ℂ := γ 1
  have hζ_im : ζ.im = 0 := by rcases hζ_mem with ⟨x, -, hx⟩; simp [ζ, γ, ← hx]
  set r₀ : ℝ := Real.tanh (1 / 2)
  have hr₀_pos : 0 < r₀ := by
    dsimp [r₀]; rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr (by norm_num)) (Real.cosh_pos _)
  have hr₀_lt : r₀ < 1 := by
    dsimp [r₀]; rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos _),
      Real.sinh_eq, Real.cosh_eq]; linarith [Real.exp_pos (-(1 / 2 : ℝ))]
  have hlog_r₀ : Real.log ((1 + r₀) / (1 - r₀)) = 1 := by
    have h1 : (1 + r₀) / (1 - r₀) = Real.exp 1 := by
      dsimp [r₀]; rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
      have hmul : Real.exp (-(1 / 2 : ℝ)) * Real.exp 1 = Real.exp (1 / 2 : ℝ) := by
        rw [← Real.exp_add]; norm_num
      field_simp [(by positivity : Real.exp (1 / 2) + Real.exp (-(1 / 2)) ≠ 0)]
      linarith
    rw [h1, Real.log_exp]
  have hhyp_eq : ∀ r ∈ Ico (0 : ℝ) 1,
      uhpHyperbolicDist z (γ r) = Real.log ((1 + r) / (1 - r)) := fun r hr ↦ by
    obtain ⟨-, hdist, -⟩ := uhpHyperbolicDist_eq_log_cayley hz (hγ_im r hr)
    have hξ :
        cayleyUHPToDisk (uhpAffine z (γ r)) = (r : ℂ) * Complex.exp ((θ₀ : ℂ) * I) := by
      dsimp [γ]; rw [uhpGeodesicRay_def, uhpAffine_uhpAffineInv hz.ne']
      refine cayleyUHPToDisk_cayleyDiskToUHP fun h1 ↦ ?_
      have hnorm : ‖(r : ℂ) * Complex.exp ((θ₀ : ℂ) * I)‖ = 1 := by rw [h1, norm_one]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1, norm_exp_ofReal_mul_I,
        mul_one] at hnorm
      linarith [hr.2]
    rw [hdist, hξ, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
      norm_exp_ofReal_mul_I, mul_one]
  set dF : ℝ := conformalBoundaryDist Fext {w : ℂ | 0 < w.im} z
  have hdF_pos : 0 < dF := by
    obtain ⟨hΘd, hΘinj, -, hΘimg⟩ := diskPullback_properties hFext_d hFext_H.injOn hz
    have hkoebe := one_fourth_norm_deriv_le_conformalBoundaryDist_disk hΘd hΘinj
    have hd0 : deriv (diskPullback Fext z) 0 ≠ 0 :=
      TauCeti.deriv_ne_zero_of_injOn hΘd isOpen_ball hΘinj (mem_ball_self one_pos)
    have hd_eq : conformalBoundaryDist (diskPullback Fext z) (Metric.ball 0 1) 0 = dF := by
      dsimp only [dF]; rw [conformalBoundaryDist_def, conformalBoundaryDist_def, hΘimg]; simp
    rw [← hd_eq]; exact lt_of_lt_of_le (by positivity [norm_pos_iff.mpr hd0]) hkoebe
  have hstep1 : |φ (z, z) - φ (z, γ r₀)| ≤ 4 + Real.pi / 2 := by
    have hsym := hφ_symm (γ r₀) z (hγ_im r₀ ⟨hr₀_pos.le, hr₀_lt⟩) hz
    have hdist := abs_argBranch_sub_diag_le hFext_d hFext_H.injOn
      (hφ_branch.mono fun p hp ↦ ⟨hp.1, show 0 ≤ p.2.im from le_of_lt hp.2⟩)
      hz (hγ_im r₀ ⟨hr₀_pos.le, hr₀_lt⟩)
    rw [uhpHyperbolicDist_comm, hhyp_eq r₀ ⟨hr₀_pos.le, hr₀_lt⟩, hlog_r₀,
      mul_one] at hdist
    rw [abs_sub_comm, ← hsym]; exact hdist
  have hγ_cont : ContinuousOn γ (Icc (r₀ / 2) 1) := by
    have hu_ne : Complex.exp ((θ₀ : ℂ) * I) ≠ 1 := fun h ↦ by
      obtain ⟨n, hn⟩ := exp_eq_one_iff.mp h
      have hθn : θ₀ = n * (2 * Real.pi) := by
        simpa [mul_assoc, mul_im, ofReal_im, ofReal_re] using congrArg im hn
      rcases le_or_gt n 0 with hn0 | hn1
      · nlinarith [hθ₀_Ioo.1, Real.pi_pos, (by exact_mod_cast hn0 : (n : ℝ) ≤ 0)]
      · nlinarith [hθ₀_Ioo.2, Real.pi_pos, (by exact_mod_cast hn1 : (1 : ℝ) ≤ (n : ℝ))]
    have hden_ne :
        ∀ r ∈ Icc (r₀ / 2) 1, 1 - (r : ℂ) * Complex.exp ((θ₀ : ℂ) * I) ≠ 0 := by
      intro r hr h0
      have h1 : (r : ℂ) * Complex.exp ((θ₀ : ℂ) * I) = 1 := (sub_eq_zero.mp h0).symm
      have hr1 : r = 1 := by
        have := congrArg norm h1
        rwa [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [hr.1]),
          norm_exp_ofReal_mul_I, mul_one, norm_one] at this
      exact hu_ne (by simpa [hr1] using h1)
    have hκ_cont : ContinuousOn (fun r : ℝ ↦
        cayleyDiskToUHP ((r : ℂ) * Complex.exp ((θ₀ : ℂ) * I))) (Icc (r₀ / 2) 1) := by
      simp_rw [cayleyDiskToUHP_def]
      exact continuousOn_const.mul ((continuousOn_const.add
        (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)).div
        (continuousOn_const.sub (Complex.continuous_ofReal.continuousOn.mul continuousOn_const))
        hden_ne)
    rw [show γ = uhpAffineInv z ∘ fun r : ℝ ↦
        cayleyDiskToUHP ((r : ℂ) * Complex.exp ((θ₀ : ℂ) * I)) from
      funext (uhpGeodesicRay_def z θ₀)]
    exact (differentiable_uhpAffineInv z).continuous.comp_continuousOn hκ_cont
  have hγ_im_ge : ∀ r ∈ Icc (r₀ / 2) 1, 0 ≤ (γ r).im := fun r hr ↦ by
    rcases eq_or_lt_of_le hr.2 with rfl | hlt
    · exact hζ_im.ge
    · exact (hγ_im r ⟨by linarith [hr.1], hlt⟩).le
  let β : ℝ → ℝ := fun r ↦ ((γ r - z) / (ζ - z)).arg
  let α : ℝ → ℝ := fun r ↦ φ (z, γ r) + β r
  have hre_pos : ∀ r ∈ Icc (r₀ / 2) 1, 0 < ((γ r - z) / (ζ - z)).re := fun r hr ↦
    re_div_uhpGeodesicRay_pos hz hθ₀_Ioo ⟨by linarith [hr.1], hr.2⟩
  have hβ_cont : ContinuousOn β (Icc (r₀ / 2) 1) :=
    continuousOn_arg.comp ((hγ_cont.sub continuousOn_const).div_const _)
      (fun r hr ↦ mem_slitPlane_iff.mpr (Or.inl (hre_pos r hr)))
  have hβ_lt : |β r₀| < Real.pi / 2 :=
    abs_arg_lt_pi_div_two_iff.mpr (Or.inl (hre_pos r₀ ⟨by linarith, hr₀_lt.le⟩))
  have hζz : ζ - z ≠ 0 := fun h0 ↦ by
    have h := congrArg Complex.im (sub_eq_zero.mp h0); linarith [hz, hζ_im]
  have hβ_one : β 1 = 0 := by dsimp [β]; rw [div_self hζz, arg_one]
  have hα_cont : ContinuousOn α (Icc (r₀ / 2) 1) :=
    ((isContinuousArgBranch_iff.mp hφ_branch).1.comp (continuousOn_const.prodMk hγ_cont)
      fun r hr ↦ ⟨hz, hγ_im_ge r hr⟩).add hβ_cont
  let hfun : ℝ → ℂ := fun r ↦ (Fext (γ r) - Fext z) / (ζ - z)
  have hα_branch : IsContinuousArgBranch hfun (Icc (r₀ / 2) 1) α := by
    rw [isContinuousArgBranch_iff]
    refine ⟨hα_cont, fun r hr ↦ ?_⟩
    have hγz : γ r ≠ z := fun h0 ↦ by
      have hre := hre_pos r hr; rw [h0, sub_self, zero_div, zero_re] at hre
      exact lt_irrefl _ hre
    obtain ⟨_, hq_eq⟩ :=
      (isContinuousArgBranch_iff.mp hφ_branch).2 (z, γ r) ⟨hz, hγ_im_ge r hr⟩
    have hq_norm_eq : (Fext (γ r) - Fext z) / (γ r - z) =
        (‖(Fext (γ r) - Fext z) / (γ r - z)‖ : ℂ) *
          Complex.exp ((φ (z, γ r) : ℂ) * I) := by
      rwa [conformalDiffQuot_of_ne Fext hγz.symm, ← neg_div_neg_eq, neg_sub, neg_sub] at hq_eq
    have hprod :
        hfun r = ((Fext (γ r) - Fext z) / (γ r - z)) * ((γ r - z) / (ζ - z)) := by
      dsimp [hfun]; field_simp [sub_ne_zero.mpr hγz, hζz]
    refine ⟨div_ne_zero (sub_ne_zero.mpr fun h ↦
      hγz (hFext_cl.injOn (hγ_im_ge r hr) hz.le h)) hζz, ?_⟩
    conv_lhs =>
      rw [hprod, hq_norm_eq, (Complex.norm_mul_exp_arg_mul_I ((γ r - z) / (ζ - z))).symm]
    rw [mul_mul_mul_comm, ← ofReal_mul, ← norm_mul, ← hprod, ← Complex.exp_add]
    dsimp [α, β]; push_cast; rw [add_mul]
  have hα_var : ∀ ρ ∈ Ioo r₀ 1,
      |α ρ - α r₀| ≤ 4 * (C₁ * Real.exp (2 * C₂)) / Real.tanh 1 := fun ρ hρ ↦ by
    have hΘ_diff := (diskPullback_properties hFext_d hFext_H.injOn hz).1
    have hγ_deriv : ∀ r ∈ Ioo (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ Fext (γ t))
          (Complex.exp ((θ₀ : ℂ) * I) • deriv (diskPullback Fext z)
            ((r : ℂ) * Complex.exp ((θ₀ : ℂ) * I))) r := fun r hr ↦ by
      have h1 : DifferentiableAt ℂ (diskPullback Fext z)
          ((r : ℂ) * Complex.exp ((θ₀ : ℂ) * I)) :=
        hΘ_diff.differentiableAt (isOpen_ball.mem_nhds (by
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le,
            norm_exp_ofReal_mul_I, mul_one]; exact hr.2))
      have h2 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * Complex.exp ((θ₀ : ℂ) * I))
          (Complex.exp ((θ₀ : ℂ) * I)) r := by
        simpa using ((hasDerivAt_id r).ofReal_comp).mul_const (Complex.exp ((θ₀ : ℂ) * I))
      exact (h1.hasDerivAt.scomp r h2).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
        dsimp [γ]; rw [uhpGeodesicRay_def, diskPullback_def])
    have hγ_deriv_cont :
        ContinuousOn (fun r : ℝ ↦ deriv (fun t : ℝ ↦ Fext (γ t)) r) (Icc r₀ ρ) := by
      have hmaps : MapsTo (fun r : ℝ ↦ (r : ℂ) * Complex.exp ((θ₀ : ℂ) * I))
          (Icc r₀ ρ) (Metric.ball 0 1) := fun r hr ↦ by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (hr₀_pos.le.trans hr.1), norm_exp_ofReal_mul_I, mul_one]
        exact hr.2.trans_lt hρ.2
      have hΘ'_cont : ContinuousOn (fun r : ℝ ↦
          Complex.exp ((θ₀ : ℂ) * I) * deriv (diskPullback Fext z)
            ((r : ℂ) * Complex.exp ((θ₀ : ℂ) * I))) (Icc r₀ ρ) :=
        continuousOn_const.mul ((hΘ_diff.deriv isOpen_ball).continuousOn.comp
          (Complex.continuous_ofReal.continuousOn.mul continuousOn_const) hmaps)
      exact hΘ'_cont.congr fun r hr ↦ by
        have hd := (hγ_deriv r ⟨hr₀_pos.trans_le hr.1, hr.2.trans_lt hρ.2⟩).deriv
        simpa [smul_eq_mul] using hd
    let α' : ℝ → ℝ :=
      fun r ↦ (deriv (fun t : ℝ ↦ Fext (γ t)) r / (Fext (γ r) - Fext z)).im
    have hα_hasDeriv : ∀ r ∈ uIcc r₀ ρ, HasDerivAt α (α' r) r := fun r hr ↦ by
      rw [uIcc_of_le hρ.1.le] at hr
      have hr01 : r ∈ Ioo (0 : ℝ) 1 := ⟨hr₀_pos.trans_le hr.1, hr.2.trans_lt hρ.2⟩
      have hh : HasDerivAt hfun (deriv (fun t : ℝ ↦ Fext (γ t)) r / (ζ - z)) r := by
        have hd := hγ_deriv r hr01; rw [← hd.deriv] at hd
        exact (hd.sub_const (Fext z)).div_const (ζ - z)
      have hderiv_val := hasDerivAt_argBranch_of_hasDerivAt
        (Icc_mem_nhds (by linarith [hr.1]) (hr.2.trans_lt hρ.2)) hα_branch hh
      have hquot : deriv (fun t : ℝ ↦ Fext (γ t)) r / (ζ - z) / hfun r =
          deriv (fun t : ℝ ↦ Fext (γ t)) r / (Fext (γ r) - Fext z) := by
        dsimp [hfun]; field_simp [hζz]
      rwa [hquot] at hderiv_val
    have hsub_lb : ∀ r ∈ Icc r₀ ρ,
        (1 / 4 : ℝ) * Real.tanh 1 * dF ≤ ‖Fext (γ r) - Fext z‖ := fun r hr ↦ by
      have hr01 : r ∈ Ico (0 : ℝ) 1 := ⟨hr₀_pos.le.trans hr.1, hr.2.trans_lt hρ.2⟩
      have hgrowth := one_fourth_tanh_mul_conformalBoundaryDist_le_norm_sub hFext_d hFext_H.injOn
        hz (hγ_im r hr01)
      have hhyp_ge : 1 ≤ uhpHyperbolicDist z (γ r) := by
        rw [hhyp_eq r hr01, ← hlog_r₀]
        refine Real.log_le_log (div_pos (by linarith) (by linarith)) ?_
        rw [div_le_div_iff₀ (by linarith [hr₀_lt]) (by linarith [hr₀_lt, hr.2, hρ.2])]
        nlinarith [hr.1]
      have htanh_ge := tanh_monotone hhyp_ge
      have h1 : 0 ≤ (1 / 4 : ℝ) * dF := by positivity
      linarith [mul_le_mul_of_nonneg_left htanh_ge h1]
    have hα'_cont : ContinuousOn α' (uIcc r₀ ρ) := by
      rw [uIcc_of_le hρ.1.le]
      have hsub_Icc : Icc r₀ ρ ⊆ Icc (r₀ / 2) 1 := fun r hr ↦
        ⟨by linarith [hr.1], le_trans hr.2 hρ.2.le⟩
      have hFγ_cont : ContinuousOn (fun r : ℝ ↦ Fext (γ r) - Fext z) (Icc r₀ ρ) :=
        (hFext_cont.comp (hγ_cont.mono hsub_Icc) fun r hr ↦ hγ_im_ge r (hsub_Icc hr)).sub
          continuousOn_const
      have hFγ_ne : ∀ r ∈ Icc r₀ ρ, Fext (γ r) - Fext z ≠ 0 := fun r hr ↦
        norm_pos_iff.mp ((by positivity : 0 < (1 / 4 : ℝ) * Real.tanh 1 * dF).trans_le
          (hsub_lb r hr))
      exact Complex.continuous_im.comp_continuousOn (hγ_deriv_cont.div hFγ_cont hFγ_ne)
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hα_hasDeriv
      hα'_cont.intervalIntegrable
    let C : ℝ := 4 / (Real.tanh 1 * dF)
    have hpt : ∀ r ∈ Icc r₀ ρ,
        |α' r| ≤ C * ‖deriv (fun t : ℝ ↦ Fext (γ t)) r‖ := by
      intro r hr
      have h1 : |α' r| ≤
          ‖deriv (fun t : ℝ ↦ Fext (γ t)) r‖ / ‖Fext (γ r) - Fext z‖ := by
        rw [← norm_div]; exact Complex.abs_im_le_norm _
      have h2 := div_le_div_of_nonneg_left (norm_nonneg (deriv (fun t : ℝ ↦ Fext (γ t)) r))
        (by positivity : 0 < (1 / 4 : ℝ) * Real.tanh 1 * dF) (hsub_lb r hr)
      exact h1.trans (h2.trans_eq (by dsimp [C]; ring))
    have hnorm_int : IntervalIntegrable (fun r ↦ ‖deriv (fun t : ℝ ↦ Fext (γ t)) r‖)
        volume r₀ ρ := (uIcc_of_le hρ.1.le ▸ hγ_deriv_cont).norm.intervalIntegrable
    have hint1 : |α ρ - α r₀| ≤
        C * ∫ r in r₀..ρ, ‖deriv (fun t : ℝ ↦ Fext (γ t)) r‖ := by
      rw [← hFTC, ← intervalIntegral.integral_const_mul]
      exact (intervalIntegral.abs_integral_le_integral_abs hρ.1.le).trans
        (intervalIntegral.integral_mono_on hρ.1.le hα'_cont.abs.intervalIntegrable
          (hnorm_int.const_mul C) hpt)
    have hint3 : ∫ r in r₀..ρ, ‖deriv (fun t : ℝ ↦ Fext (γ t)) r‖ ≤
        C₁ * Real.exp (2 * C₂) * dF := by
      rw [intervalIntegral.integral_of_le hρ.1.le]
      have hof :
          ENNReal.ofReal (∫ r in Ioc r₀ ρ, ‖deriv (fun t : ℝ ↦ Fext (γ t)) r‖) ≤
            ENNReal.ofReal (C₁ * dF * Real.exp (2 * C₂)) := by
        rw [ofReal_integral_eq_lintegral_ofReal hnorm_int.1
          (Eventually.of_forall fun _ ↦ norm_nonneg _)]
        have hsub : Ioc r₀ ρ ⊆ Ioo (0 : ℝ) 1 := fun t ht ↦
          ⟨lt_trans hr₀_pos ht.1, lt_of_le_of_lt ht.2 hρ.2⟩
        refine (lintegral_mono_set hsub).trans ?_
        simpa only [ofReal_norm] using hlen
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hof |>.trans_eq (by ring)
    calc
      |α ρ - α r₀| ≤ C * (C₁ * Real.exp (2 * C₂) * dF) :=
        hint1.trans (mul_le_mul_of_nonneg_left hint3 (by positivity))
      _ = 4 * (C₁ * Real.exp (2 * C₂)) / Real.tanh 1 := by
        dsimp [C]; field_simp [hdF_pos.ne', htanh1_pos.ne']
  have hα_lim : |α 1 - α r₀| ≤ 4 * (C₁ * Real.exp (2 * C₂)) / Real.tanh 1 := by
    have hmem_Icc : Icc (r₀ / 2) 1 ∈ 𝓝[<] (1 : ℝ) :=
      Filter.mem_of_superset (Ioo_mem_nhdsLT hr₀_lt)
        fun t ht ↦ ⟨by linarith [ht.1], ht.2.le⟩
    have h1 : ContinuousWithinAt α (Iio 1) 1 :=
      (hα_cont 1 ⟨by linarith, le_rfl⟩).mono_of_mem_nhdsWithin hmem_Icc
    exact le_of_tendsto (h1.sub continuousWithinAt_const).abs.tendsto
      (Filter.eventually_of_mem (Ioo_mem_nhdsLT hr₀_lt) hα_var)
  have hstep2 : |φ (z, γ r₀) - φ (z, ζ)| ≤
      Real.pi / 2 + 4 * (C₁ * Real.exp (2 * C₂)) / Real.tanh 1 := by
    rw [show φ (z, γ r₀) - φ (z, ζ) = (α r₀ - α 1) - β r₀ by
      dsimp [α, ζ]; rw [hβ_one]; ring]
    calc
      |(α r₀ - α 1) - β r₀| ≤ |α 1 - α r₀| + |β r₀| := by
        rw [abs_sub_comm (α 1)]; exact abs_sub _ _
      _ ≤ Real.pi / 2 + 4 * (C₁ * Real.exp (2 * C₂)) / Real.tanh 1 :=
        by linarith [hα_lim, hβ_lt]
  have hstep3 : |φ (z, ζ)| < 3 * Real.pi / 2 := hφ_bdry z ζ hz hζ_im
  have htri : |φ (z, z)| ≤
      |φ (z, z) - φ (z, γ r₀)| + |φ (z, γ r₀) - φ (z, ζ)| + |φ (z, ζ)| := by
    calc
      |φ (z, z)| =
          |(φ (z, z) - φ (z, γ r₀)) + (φ (z, γ r₀) - φ (z, ζ)) + φ (z, ζ)| :=
        by ring_nf
      _ ≤ |(φ (z, z) - φ (z, γ r₀)) + (φ (z, γ r₀) - φ (z, ζ))| + |φ (z, ζ)| :=
        abs_add_le _ _
      _ ≤ _ := add_le_add (abs_add_le _ _) le_rfl
  change |φ (z, z)| ≤ 3 * Real.pi / 2 + (4 + Real.pi / 2) + Real.pi / 2 +
    4 * (C₁ * Real.exp (2 * C₂)) / Real.tanh 1
  linarith [hstep1, hstep2, hstep3, htri]

/-! ### Graph domains are BMO domains -/

/-- **Non-vacuity of `IsBMODomainUHP` on graph domains:** for every continuous `f : ℝ → ℝ`,
there exist a conformal map `F : ℍ → upperGraphDomain f` sending `∞` to `∞` and a
holomorphic logarithm `Φ : ℍ → ℂ` of `deriv F` on `ℍ`. -/
theorem exists_conformal_and_logDeriv_upperGraphDomain {f : ℝ → ℝ} (hf : Continuous f) :
    ∃ (F Φ : ℂ → ℂ),
      DifferentiableOn ℂ F {z : ℂ | 0 < z.im} ∧
      BijOn F {z : ℂ | 0 < z.im} (upperGraphDomain f) ∧
      Tendsto F (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 < z.im}) (cobounded ℂ) ∧
      DifferentiableOn ℂ Φ {z : ℂ | 0 < z.im} ∧
      ∀ z : ℂ, 0 < z.im → Complex.exp (Φ z) = deriv F z := by
  have hJ : TauCeti.IsJordanCurve (insert (∞ : OnePoint ℂ)
      (((↑) : ℂ → OnePoint ℂ) '' frontier (upperGraphDomain f))) := by
    rw [frontier_upperGraphDomain hf]; exact isJordanCurve_insert_infty_graphSet hf
  obtain ⟨F, -, hFd, hFH, -, -, hFinf⟩ :=
    TauCeti.exists_continuousOn_bijOn_upperHalfPlaneSet_of_isJordanCurve_insert_infty
      (isOpen_upperGraphDomain hf) (isConnected_upperGraphDomain hf) hJ
  change BijOn F {z : ℂ | 0 < z.im} (upperGraphDomain f) at hFH
  change DifferentiableOn ℂ F {z : ℂ | 0 < z.im} at hFd
  have hsc : IsSimplyConnected {z : ℂ | 0 < z.im} :=
    (convex_halfSpace_im_gt 0).isSimplyConnected ⟨I, by simp⟩
  have h0 : (0 : ℂ) ∉ deriv F '' {z : ℂ | 0 < z.im} := by
    rintro ⟨z, hz, hz0⟩; exact TauCeti.deriv_ne_zero_of_injOn hFd isOpen_uhp hFH.injOn hz hz0
  obtain ⟨Φ, hΦd, hΦexp⟩ :=
    TauCeti.exists_differentiableOn_eqOn_exp_comp hsc isOpen_uhp (hFd.deriv isOpen_uhp) h0
  refine ⟨F, Φ, hFd, hFH, ?_, hΦd, fun z hz ↦ hΦexp hz⟩
  exact hFinf.mono_left (inf_le_inf_left _
    (principal_mono.mpr fun z hz ↦ show 0 ≤ z.im from le_of_lt hz))

/-- **Bounded continuous branch of `arg F'` implies `log F' ∈ BMOA(ℍ)`:**
if `F` is holomorphic on `ℍ`, admits a bounded continuous argument branch `θ` of `deriv F` on `ℍ`,
and `Φ` is any holomorphic logarithm of `deriv F` on `ℍ`, then `Φ ∈ BMOA(ℍ)`. -/
theorem isBMOAUHP_of_bounded_argBranch_deriv {F Φ : ℂ → ℂ} {θ : ℂ → ℝ} {M : ℝ}
    (hθ : IsContinuousArgBranch (deriv F) {z : ℂ | 0 < z.im} θ)
    (hM : ∀ z : ℂ, 0 < z.im → |θ z| ≤ M)
    (hΦ : DifferentiableOn ℂ Φ {z : ℂ | 0 < z.im})
    (hexp : ∀ z : ℂ, 0 < z.im → Complex.exp (Φ z) = deriv F z) :
    IsBMOAUHP Φ := by
  have hΦ_branch : IsContinuousArgBranch (deriv F) {z : ℂ | 0 < z.im} (fun z ↦ (Φ z).im) :=
    isContinuousArgBranch_im_of_eqOn_exp_comp hΦ.continuousOn fun z hz ↦ hexp z hz
  obtain ⟨k, hk⟩ := hΦ_branch.exists_eq_add_int_mul_two_pi
    (convex_halfSpace_im_gt 0).isPreconnected hθ
  have hM_nn : 0 ≤ M := (abs_nonneg (θ I)).trans (hM I (by simp))
  refine isBMOAUHP_of_bounded_im hΦ (by positivity : 0 ≤ M + |(k : ℝ)| * (2 * Real.pi))
    fun z hz ↦ ?_
  rw [hk z hz]
  calc
    |θ z + (k : ℝ) * (2 * Real.pi)| ≤ |θ z| + |(k : ℝ) * (2 * Real.pi)| := abs_add_le _ _
    _ = |θ z| + |(k : ℝ)| * (2 * Real.pi) := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    _ ≤ M + |(k : ℝ)| * (2 * Real.pi) := by linarith [hM z hz]

/-- **Existence of a `BMOA(ℍ)` holomorphic logarithm of `F'` from a bounded branch of `arg F'`:**
if `F` is holomorphic on `ℍ` and `deriv F` admits a bounded continuous argument branch `θ` on `ℍ`,
then `deriv F` has a holomorphic logarithm `Φ` on `ℍ` with `Φ ∈ BMOA(ℍ)`. -/
theorem exists_logDeriv_isBMOAUHP_of_bounded_argBranch {F : ℂ → ℂ} {θ : ℂ → ℝ} {M : ℝ}
    (hF : DifferentiableOn ℂ F {z : ℂ | 0 < z.im})
    (hθ : IsContinuousArgBranch (deriv F) {z : ℂ | 0 < z.im} θ)
    (hM : ∀ z : ℂ, 0 < z.im → |θ z| ≤ M) :
    ∃ Φ : ℂ → ℂ, DifferentiableOn ℂ Φ {z : ℂ | 0 < z.im} ∧
      (∀ z : ℂ, 0 < z.im → Complex.exp (Φ z) = deriv F z) ∧ IsBMOAUHP Φ := by
  have hsc : IsSimplyConnected {z : ℂ | 0 < z.im} :=
    (convex_halfSpace_im_gt 0).isSimplyConnected ⟨I, by simp⟩
  have h0 : (0 : ℂ) ∉ deriv F '' {z : ℂ | 0 < z.im} := by
    rintro ⟨z, hz, hz0⟩; exact ((isContinuousArgBranch_iff.mp hθ).2 z hz).1 hz0
  obtain ⟨Φ, hΦd, hΦexp⟩ :=
    TauCeti.exists_differentiableOn_eqOn_exp_comp hsc isOpen_uhp (hF.deriv isOpen_uhp) h0
  exact ⟨Φ, hΦd, fun z hz ↦ hΦexp hz,
    isBMOAUHP_of_bounded_argBranch_deriv hθ hM hΦd fun z hz ↦ hΦexp hz⟩

/-- **Graph domains are BMO domains (upper graph):** for every continuous `f : ℝ → ℝ`,
`upperGraphDomain f` is a `BMO` domain. -/
theorem isBMODomainUHP_upperGraphDomain {f : ℝ → ℝ} (hf : Continuous f) :
    IsBMODomainUHP (upperGraphDomain f) := by
  intro F hFd hFbij hFinf Φ hΦd hΦexp
  have hbranch : IsContinuousArgBranch (deriv F) {z : ℂ | 0 < z.im} (fun z ↦ (Φ z).im) :=
    isContinuousArgBranch_im_of_eqOn_exp_comp hΦd.continuousOn fun z hz ↦ hΦexp z hz
  obtain ⟨M, hM⟩ := exists_bound_argBranch_deriv_upperGraphDomain hf hFd hFbij hFinf hbranch
  exact isBMOAUHP_of_bounded_argBranch_deriv hbranch hM hΦd hΦexp

/-- **Graph domains are BMO domains (lower graph):** for every continuous `f : ℝ → ℝ`,
`lowerGraphDomain f` is a `BMO` domain. -/
theorem isBMODomainUHP_lowerGraphDomain {f : ℝ → ℝ} (hf : Continuous f) :
    IsBMODomainUHP (lowerGraphDomain f) := by
  intro F hFd hFbij hFinf Φ hΦd hΦexp
  let g : ℝ → ℝ := fun x ↦ -f (-x)
  let G : ℂ → ℂ := fun z ↦ -F z
  have hGbij : BijOn G {z : ℂ | 0 < z.im} (upperGraphDomain g) := by
    refine ⟨fun z hz ↦ ?_,
      fun z₁ hz₁ z₂ hz₂ h ↦ hFbij.injOn hz₁ hz₂ (neg_injective h), fun w hw ↦ ?_⟩
    · have hFz : (F z).im < f (F z).re := hFbij.mapsTo hz
      change -f (-(-F z).re) < (-F z).im; simp only [neg_re, neg_neg, neg_im]; linarith
    · have hnegw : -w ∈ lowerGraphDomain f := by
        have hw' : -f (-w.re) < w.im := hw
        change (-w).im < f (-w).re; simp only [neg_im, neg_re]; linarith
      obtain ⟨z, hz, hFz⟩ := hFbij.surjOn hnegw
      exact ⟨z, hz, by simp [G, hFz]⟩
  have hGinf : Tendsto G (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 < z.im}) (cobounded ℂ) :=
    tendsto_norm_atTop_iff_cobounded.mp
      (by simpa [G, norm_neg] using tendsto_norm_atTop_iff_cobounded.mpr hFinf)
  let Ψ : ℂ → ℂ := fun z ↦ Φ z + (Real.pi : ℂ) * I
  have hΨexp : ∀ z : ℂ, 0 < z.im → Complex.exp (Ψ z) = deriv G z := fun z hz ↦ by
    have hderiv : deriv G z = -deriv F z :=
      (hFd.differentiableAt (isOpen_uhp.mem_nhds hz)).hasDerivAt.neg.deriv
    dsimp [Ψ]; rw [Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one, hΦexp z hz, hderiv]
  have hΨ_bmoa : IsBMOAUHP Ψ := isBMODomainUHP_upperGraphDomain (hf.comp continuous_neg).neg
    G hFd.neg hGbij hGinf Ψ (hΦd.add (differentiableOn_const _)) hΨexp
  rw [show Φ = fun z ↦ Ψ z + (-(Real.pi : ℂ) * I) by ext z; dsimp [Ψ]; ring]
  exact hΨ_bmoa.add (isVMOAUHP_const _).1

/-- **Non-quasicircle cusp witness:** both the upper and lower graph domains of `f(x) = √|x|`
are `BMO` domains. -/
theorem isBMODomainUHP_sqrtAbs :
    IsBMODomainUHP (upperGraphDomain (fun x : ℝ ↦ Real.sqrt |x|)) ∧
      IsBMODomainUHP (lowerGraphDomain (fun x : ℝ ↦ Real.sqrt |x|)) :=
  ⟨isBMODomainUHP_upperGraphDomain continuous_abs.sqrt,
   isBMODomainUHP_lowerGraphDomain continuous_abs.sqrt⟩

end Complex

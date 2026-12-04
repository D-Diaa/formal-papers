/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.RankinSelberg.ShiftedRankinEuler
public import PaperLib.NumberTheory.Automorphic.IsobaricMultiplicityOne.TopShiftElimination
public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.HeckeCharacterL
public import TauCeti.NumberTheory.NumberField.DedekindZeta

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Analytic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Restrict

/-!
# Half-Plane Rankin–Selberg Peeling and Unconditional Rank-One Isobaric Multiplicity One

Establishes half-plane continuation across finite pole sets, uniform and pairwise real-shift polar
peeling, all-rank $\mathrm{GL}_n(\mathbb{A}_F)$ isobaric strong multiplicity one reductions, and the
unconditional unitary Hecke kernel (`\label{sec:ars-hpp-overview}`).
-/

public noncomputable section

open AutomorphicForm

open Complex Filter IsDedekindDomain Matrix NumberField
open TauCeti TauCeti.GlobalNumberFields TauCeti.LFunctions
open scoped BigOperators MatrixGroups NumberField nonZeroDivisors Topology

namespace PaperLib

open IsobaricMultiplicityOne RankinSelbergConvolution

namespace AutomorphicForm.RankinSelberg.AdelicRankinSelberg

/-! ### 1. Half-Plane Continuation Across Finite Pole Sets and Real-Shift Peeling -/

section HalfPlanePeeling

private def halfPlaneHomeoMap (σ₀ : ℝ) (u : ℂ) : ℂ :=
  ((σ₀ + Real.exp u.re : ℝ) : ℂ) + Complex.I * (u.im : ℂ)

private lemma continuous_halfPlaneHomeoMap (σ₀ : ℝ) : Continuous (halfPlaneHomeoMap σ₀) :=
  (Complex.continuous_ofReal.comp
      (continuous_const.add (Real.continuous_exp.comp Complex.continuous_re))).add
    (continuous_const.mul (Complex.continuous_ofReal.comp Complex.continuous_im))

private lemma injective_halfPlaneHomeoMap (σ₀ : ℝ) :
    Function.Injective (halfPlaneHomeoMap σ₀) := fun u₁ u₂ h ↦ by
  have hre := congrArg Complex.re h
  simp only [halfPlaneHomeoMap, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, add_zero] at hre
  have him := congrArg Complex.im h
  simp only [halfPlaneHomeoMap, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
    Complex.I_re, Complex.I_im, one_mul, mul_zero, zero_add] at him
  exact Complex.ext (Real.exp_injective (by linarith)) him

private lemma isPreconnected_halfPlane_diff_finset (σ₀ : ℝ) (P : Finset ℂ) :
    IsPreconnected ({z : ℂ | σ₀ < z.re} \ (P : Set ℂ)) := by
  let φ := halfPlaneHomeoMap σ₀
  have h1 : 1 < Module.rank ℝ ℂ := by
    rw [← Complex.basisOneI.mk_eq_rank'']
    simp
  have hpre_compl : IsPreconnected (φ ⁻¹' (P : Set ℂ))ᶜ :=
    ((P.finite_toSet.preimage (injective_halfPlaneHomeoMap σ₀).injOn).countable
      |>.isConnected_compl_of_one_lt_rank h1).isPreconnected
  have himg : φ '' (φ ⁻¹' (P : Set ℂ))ᶜ = {z : ℂ | σ₀ < z.re} \ (P : Set ℂ) := by
    ext z
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨?_, hu⟩
      simp only [Set.mem_ofPred_eq, φ, halfPlaneHomeoMap, Complex.add_re, Complex.ofReal_re,
        Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero,
        sub_zero, add_zero]
      linarith [Real.exp_pos u.re]
    · rintro ⟨hz_re, hzP⟩
      let u : ℂ := (Real.log (z.re - σ₀) : ℂ) + Complex.I * (z.im : ℂ)
      have hφu : φ u = z := Complex.ext
        (by simp [φ, halfPlaneHomeoMap, u, Real.exp_log (sub_pos.mpr hz_re)])
        (by simp [φ, halfPlaneHomeoMap, u])
      exact ⟨u, fun huP ↦ hzP (hφu ▸ huP), hφu⟩
  rw [← himg]
  exact hpre_compl.image φ (continuous_halfPlaneHomeoMap σ₀).continuousOn

/-- **Half-Plane Analytic Continuation Uniqueness Across a Finite Pole Set**. -/
theorem eqOn_halfPlane_diff_of_eqOn_rightHalfPlane {σ₀ : ℝ} {f g : ℂ → ℂ} (P : Finset ℂ)
    (hf : ∀ z : ℂ, σ₀ < z.re → z ∉ P → AnalyticAt ℂ f z)
    (hg : ∀ z : ℂ, σ₀ < z.re → z ∉ P → AnalyticAt ℂ g z)
    {M : ℝ} (hfg : Set.EqOn f g {z : ℂ | M < z.re}) :
    Set.EqOn f g ({z : ℂ | σ₀ < z.re} \ (P : Set ℂ)) := by
  let x₀ : ℝ := max (max (M + 1) (σ₀ + 1)) (1 + ∑ p ∈ P, ‖p‖)
  let w₀ : ℂ := (x₀ : ℂ)
  have hx₀_gt_M : M < x₀ :=
    lt_of_lt_of_le (lt_add_one M) ((le_max_left _ _).trans (le_max_left _ _))
  have hx₀_gt_σ₀ : σ₀ < x₀ :=
    lt_of_lt_of_le (lt_add_one σ₀) ((le_max_right _ _).trans (le_max_left _ _))
  have hw₀_notMem : w₀ ∉ (P : Set ℂ) := fun hw₀P ↦ by
    have hle_sum : ‖w₀‖ ≤ ∑ p ∈ P, ‖p‖ := Finset.single_le_sum (fun p _ ↦ norm_nonneg p) hw₀P
    have hsum_nn : 0 ≤ ∑ p ∈ P, ‖p‖ := Finset.sum_nonneg fun p _ ↦ norm_nonneg p
    have hx₀_ge : 1 + ∑ p ∈ P, ‖p‖ ≤ x₀ := le_max_right _ _
    have hnorm_w₀ : ‖w₀‖ = x₀ := by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  have hev : f =ᶠ[𝓝 w₀] g := Filter.eventuallyEq_iff_exists_mem.mpr
    ⟨{z : ℂ | M < z.re}, (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by simpa [w₀] using hx₀_gt_M), fun z hz ↦ hfg hz⟩
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (fun z hz ↦ hf z hz.1 hz.2)
    (fun z hz ↦ hg z hz.1 hz.2) (isPreconnected_halfPlane_diff_finset σ₀ P)
    ⟨by simpa [w₀] using hx₀_gt_σ₀, hw₀_notMem⟩ hev

/-- **Meromorphic Order Continuation on `{σ₀ < z.re}`**. -/
theorem meromorphicOrderAt_eq_of_eqOn_rightHalfPlane_halfPlane {σ₀ : ℝ} {f g : ℂ → ℂ}
    (P : Finset ℂ) (hf : ∀ z : ℂ, σ₀ < z.re → z ∉ P → AnalyticAt ℂ f z)
    (hg : ∀ z : ℂ, σ₀ < z.re → z ∉ P → AnalyticAt ℂ g z)
    {M : ℝ} (hfg : Set.EqOn f g {z : ℂ | M < z.re}) {z₀ : ℂ} (hz₀ : σ₀ < z₀.re) :
    meromorphicOrderAt f z₀ = meromorphicOrderAt g z₀ := by
  classical
  have heq_diff := eqOn_halfPlane_diff_of_eqOn_rightHalfPlane P hf hg hfg
  refine meromorphicOrderAt_congr ?_
  filter_upwards [nhdsWithin_le_nhds ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      hz₀), nhdsWithin_le_nhds ((P.erase z₀).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)),
    self_mem_nhdsWithin] with z hz_re hz_erase hz_ne
  exact heq_diff
    ⟨hz_re, fun hzP ↦ hz_erase (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hz_ne, hzP⟩))⟩

/-- Uniform `σ₀`-half-plane real-shift Rankin–Selberg polar kernel. -/
@[expose]
def IsHalfPlaneRealShiftKernel {Rep : Type*} (σ₀ : ℝ) (rel : Rep → Rep → Prop)
    (L : Rep → Rep → ℂ → ℂ) : Prop :=
  (∀ (τ π : Rep) (z : ℂ), σ₀ < z.re → MeromorphicAt (L τ π) z) ∧
    (∀ τ π : Rep, ∃ P : Finset ℂ, ∀ z : ℂ, σ₀ < z.re → z ∉ P → AnalyticAt ℂ (L τ π) z) ∧
    (∀ τ π : Rep, rel τ π → meromorphicOrderAt (L τ π) 1 = (-1 : ℤ)) ∧
    (∀ (τ π : Rep) (x : ℝ), 1 ≤ x → ¬ (rel τ π ∧ x = 1) →
      meromorphicOrderAt (L τ π) (x : ℂ) = (0 : ℤ)) ∧
    ∀ τ π : Rep, ∃ M_nz : ℝ, ∀ z : ℂ, M_nz < z.re → L τ π z ≠ 0

/-- Definitional unfolding of `IsHalfPlaneRealShiftKernel`. -/
theorem isHalfPlaneRealShiftKernel_def {Rep : Type*} (σ₀ : ℝ) (rel : Rep → Rep → Prop)
    (L : Rep → Rep → ℂ → ℂ) :
    IsHalfPlaneRealShiftKernel σ₀ rel L =
      ((∀ (τ π : Rep) (z : ℂ), σ₀ < z.re → MeromorphicAt (L τ π) z) ∧
        (∀ τ π : Rep, ∃ P : Finset ℂ, ∀ z : ℂ, σ₀ < z.re → z ∉ P → AnalyticAt ℂ (L τ π) z) ∧
        (∀ τ π : Rep, rel τ π → meromorphicOrderAt (L τ π) 1 = (-1 : ℤ)) ∧
        (∀ (τ π : Rep) (x : ℝ), 1 ≤ x → ¬ (rel τ π ∧ x = 1) →
          meromorphicOrderAt (L τ π) (x : ℂ) = (0 : ℤ)) ∧
        ∀ τ π : Rep, ∃ M_nz : ℝ, ∀ z : ℂ, M_nz < z.re → L τ π z ≠ 0) :=
  rfl

/-- Pairwise half-plane real-shift Rankin–Selberg polar kernel with per-pair `σ₀(τ, π) < 1`. -/
@[expose]
def HasPairHalfPlaneRealShiftPolar {Rep : Type*} (rel : Rep → Rep → Prop)
    (L : Rep → Rep → ℂ → ℂ) : Prop :=
  ∀ τ π : Rep, ∃ (σ₀ : ℝ) (P : Finset ℂ) (M_nz : ℝ), σ₀ < 1 ∧
    (∀ z : ℂ, σ₀ < z.re → MeromorphicAt (L τ π) z) ∧
    (∀ z : ℂ, σ₀ < z.re → z ∉ P → AnalyticAt ℂ (L τ π) z) ∧
    (rel τ π → meromorphicOrderAt (L τ π) 1 = (-1 : ℤ)) ∧
    (∀ x : ℝ, 1 ≤ x → ¬ (rel τ π ∧ x = 1) → meromorphicOrderAt (L τ π) (x : ℂ) = (0 : ℤ)) ∧
    ∀ z : ℂ, M_nz < z.re → L τ π z ≠ 0

/-- Definitional unfolding of `HasPairHalfPlaneRealShiftPolar`. -/
theorem hasPairHalfPlaneRealShiftPolar_def {Rep : Type*} (rel : Rep → Rep → Prop)
    (L : Rep → Rep → ℂ → ℂ) :
    HasPairHalfPlaneRealShiftPolar rel L =
      (∀ τ π : Rep, ∃ (σ₀ : ℝ) (P : Finset ℂ) (M_nz : ℝ), σ₀ < 1 ∧
        (∀ z : ℂ, σ₀ < z.re → MeromorphicAt (L τ π) z) ∧
        (∀ z : ℂ, σ₀ < z.re → z ∉ P → AnalyticAt ℂ (L τ π) z) ∧
        (rel τ π → meromorphicOrderAt (L τ π) 1 = (-1 : ℤ)) ∧
        (∀ x : ℝ, 1 ≤ x → ¬ (rel τ π ∧ x = 1) → meromorphicOrderAt (L τ π) (x : ℂ) = (0 : ℤ)) ∧
        ∀ z : ℂ, M_nz < z.re → L τ π z ≠ 0) :=
  rfl

/-- On `[Finite Rep]`, `HasPairHalfPlaneRealShiftPolar` yields `IsHalfPlaneRealShiftKernel`. -/
theorem exists_isHalfPlaneRealShiftKernel_of_hasPairPolar {Rep : Type*} [Finite Rep]
    {rel : Rep → Rep → Prop} {L : Rep → Rep → ℂ → ℂ}
    (hpair : HasPairHalfPlaneRealShiftPolar rel L) :
    ∃ σ₀ : ℝ, σ₀ < 1 ∧ IsHalfPlaneRealShiftKernel σ₀ rel L := by
  choose σ_p P_p M_p hσ_lt hmero han hpole hzero hnz using hpair
  let ft : Fintype (Rep × Rep) := @Fintype.ofFinite (Rep × Rep) inferInstance
  let U : Finset (Rep × Rep) := @Finset.univ (Rep × Rep) ft
  by_cases hne : U.Nonempty
  · let σ₀ : ℝ := U.sup' hne (fun q ↦ σ_p q.1 q.2)
    have hle : ∀ τ π : Rep, σ_p τ π ≤ σ₀ := fun τ π ↦
      Finset.le_sup' (f := fun q : Rep × Rep ↦ σ_p q.1 q.2) (@Finset.mem_univ _ ft (τ, π))
    exact ⟨σ₀, (Finset.sup'_lt_iff hne).mpr fun q _ ↦ hσ_lt q.1 q.2,
      fun τ π z hz ↦ hmero τ π z (lt_of_le_of_lt (hle τ π) hz),
      fun τ π ↦ ⟨P_p τ π, fun z hz ↦ han τ π z (lt_of_le_of_lt (hle τ π) hz)⟩,
      hpole, hzero, fun τ π ↦ ⟨M_p τ π, hnz τ π⟩⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hemp : Rep → Rep → False := fun τ π ↦
      Finset.notMem_empty _ (hne ▸ (show (τ, π) ∈ U from @Finset.mem_univ _ ft (τ, π)))
    exact ⟨0, zero_lt_one, fun τ π ↦ (hemp τ π).elim, fun τ π ↦ (hemp τ π).elim,
      fun τ π ↦ (hemp τ π).elim, fun τ π ↦ (hemp τ π).elim, fun τ π ↦ (hemp τ π).elim⟩

private lemma meromorphicAt_shiftedProduct_of_dom {Rep : Type*} {σ₀ : ℝ} {L : Rep → Rep → ℂ → ℂ}
    (hmero : ∀ (τ π : Rep) (z : ℂ), σ₀ < z.re → MeromorphicAt (L τ π) z)
    (summands : List (Rep × ℂ)) (τ : Rep) (w : ℂ)
    (hdom : ∀ p ∈ summands, p.2.re ≤ w.re) {z : ℂ} (hz : σ₀ < z.re) :
    MeromorphicAt (TopShift.shiftedProduct L summands τ w) z := by
  induction summands with
  | nil => exact MeromorphicAt.const 1 z
  | cons p rest ih =>
    have hre : σ₀ < (z + (w - p.2)).re := by
      simp only [Complex.add_re, Complex.sub_re]
      linarith [hdom p List.mem_cons_self]
    rw [show TopShift.shiftedProduct L (p :: rest) τ w =
      (fun u ↦ L τ p.1 (u + (w - p.2))) * TopShift.shiftedProduct L rest τ w from
      funext (TopShift.shiftedProduct_cons L p rest τ w)]
    exact (MeromorphicAt.comp_analyticAt (f := L τ p.1) (g := fun u : ℂ ↦ u + (w - p.2))
      (hmero τ p.1 (z + (w - p.2)) hre) (analyticAt_id.add analyticAt_const)).mul
      (ih fun q hq ↦ hdom q (List.mem_cons_of_mem p hq))

private lemma exists_finset_analyticAt_shiftedProduct_of_dom {Rep : Type*} {σ₀ : ℝ}
    {L : Rep → Rep → ℂ → ℂ}
    (han : ∀ τ π : Rep, ∃ P : Finset ℂ, ∀ z : ℂ, σ₀ < z.re → z ∉ P → AnalyticAt ℂ (L τ π) z)
    (summands : List (Rep × ℂ)) (τ : Rep) (w : ℂ) (hdom : ∀ p ∈ summands, p.2.re ≤ w.re) :
    ∃ Q : Finset ℂ,
      ∀ z : ℂ, σ₀ < z.re → z ∉ Q → AnalyticAt ℂ (TopShift.shiftedProduct L summands τ w) z := by
  classical
  induction summands with
  | nil => exact ⟨∅, fun _ _ _ ↦ analyticAt_const⟩
  | cons p rest ih =>
    obtain ⟨P₁, hP₁⟩ := han τ p.1
    obtain ⟨Q₂, hQ₂⟩ := ih fun q hq ↦ hdom q (List.mem_cons_of_mem p hq)
    refine ⟨(P₁.image fun u ↦ u - (w - p.2)) ∪ Q₂, fun z hz_re hzQ ↦ ?_⟩
    have hshift_re : σ₀ < (z + (w - p.2)).re := by
      simp only [Complex.add_re, Complex.sub_re]
      linarith [hdom p List.mem_cons_self]
    rw [show TopShift.shiftedProduct L (p :: rest) τ w =
      (fun u ↦ L τ p.1 (u + (w - p.2))) * TopShift.shiftedProduct L rest τ w from
      funext (TopShift.shiftedProduct_cons L p rest τ w)]
    exact ((hP₁ (z + (w - p.2)) hshift_re fun hmem ↦
      hzQ (Finset.mem_union_left Q₂ (Finset.mem_image.mpr ⟨z + (w - p.2), hmem, by ring⟩)))
        |>.comp_of_eq (analyticAt_id.add analyticAt_const) (by simp)).mul
      (hQ₂ z hz_re fun hm ↦ hzQ (Finset.mem_union_right _ hm))

/-- **Dominant Real-Shift Pole-Multiplicity Formula on `{σ₀ < z.re}`**. -/
theorem meromorphicOrderAt_shiftedProduct_one_of_halfPlaneRealShift {Rep : Type*}
    {σ₀ : ℝ} (hσ₀ : σ₀ < 1) {rel : Rep → Rep → Prop} {L : Rep → Rep → ℂ → ℂ}
    (hL : IsHalfPlaneRealShiftKernel σ₀ rel L)
    (summands : List (Rep × ℂ)) (τ : Rep) (w : ℂ) (hw_im : w.im = 0)
    (hreal : ∀ p ∈ summands, p.2.im = 0) (hdom : ∀ p ∈ summands, p.2.re ≤ w.re) :
    meromorphicOrderAt (TopShift.shiftedProduct L summands τ w) 1 =
      ((- (TopShift.summandMultiplicity rel summands τ w : ℤ)) : ℤ) := by
  induction summands with
  | nil =>
    rw [show TopShift.shiftedProduct L [] τ w = fun _ ↦ (1 : ℂ) from rfl,
      TopShift.summandMultiplicity_nil, meromorphicOrderAt_const]
    simp
  | cons p rest ih =>
    have hp_le : p.2.re ≤ w.re := hdom p List.mem_cons_self
    have hp_im : p.2.im = 0 := hreal p List.mem_cons_self
    have hrest_dom : ∀ q ∈ rest, q.2.re ≤ w.re := fun q hq ↦ hdom q (List.mem_cons_of_mem p hq)
    have hrest_real : ∀ q ∈ rest, q.2.im = 0 := fun q hq ↦ hreal q (List.mem_cons_of_mem p hq)
    have hshift_re : σ₀ < ((1 : ℂ) + (w - p.2)).re := by
      simp only [Complex.add_re, Complex.one_re, Complex.sub_re]
      linarith
    have hhead_mero : MeromorphicAt (fun u ↦ L τ p.1 (u + (w - p.2))) 1 :=
      MeromorphicAt.comp_analyticAt (f := L τ p.1) (g := fun u : ℂ ↦ u + (w - p.2))
        (hL.1 τ p.1 (1 + (w - p.2)) hshift_re) (analyticAt_id.add analyticAt_const)
    have htail_mero : MeromorphicAt (TopShift.shiftedProduct L rest τ w) 1 :=
      meromorphicAt_shiftedProduct_of_dom hL.1 rest τ w hrest_dom
        (by simpa only [Complex.one_re] using hσ₀)
    rw [show TopShift.shiftedProduct L (p :: rest) τ w =
        (fun u ↦ L τ p.1 (u + (w - p.2))) * TopShift.shiftedProduct L rest τ w from
        funext (TopShift.shiftedProduct_cons L p rest τ w),
      meromorphicOrderAt_mul hhead_mero htail_mero,
      meromorphicOrderAt_fun_comp_add_const_eq_meromorphicOrderAt, ih hrest_real hrest_dom]
    let x : ℝ := 1 + (w.re - p.2.re)
    have hx_ge : 1 ≤ x := by linarith [show x = 1 + (w.re - p.2.re) from rfl]
    by_cases hm : rel τ p.1 ∧ p.2 = w
    · rw [show (1 : ℂ) + (w - p.2) = 1 by rw [hm.2, sub_self, add_zero],
        hL.2.2.1 τ p.1 hm.1, TopShift.summandMultiplicity_cons_of_match hm, ← WithTop.coe_add]
      exact WithTop.coe_inj.mpr (by omega)
    · have hnot_x : ¬ (rel τ p.1 ∧ x = 1) := fun ⟨hr, _⟩ ↦
        hm ⟨hr, Complex.ext (by linarith [show x = 1 + (w.re - p.2.re) from rfl])
          (by rw [hp_im, hw_im])⟩
      rw [show (1 : ℂ) + (w - p.2) = (x : ℂ) from
          Complex.ext (by simp [x]) (by simp [hw_im, hp_im]),
        hL.2.2.2.1 τ p.1 x hx_ge hnot_x,
        TopShift.summandMultiplicity_cons_of_not_match hm, ← WithTop.coe_add]
      exact WithTop.coe_inj.mpr (by omega)

private def listShiftedProd {Rep : Type*} (L : Rep → Rep → ℂ → ℂ)
    (summands : List (Rep × ℂ)) (τ : Rep) (z : ℂ) : ℂ :=
  (summands.map fun p ↦ L τ p.1 (z - p.2)).prod

private lemma shiftedProduct_eq_listShiftedProd {Rep : Type*} (L : Rep → Rep → ℂ → ℂ)
    (summands : List (Rep × ℂ)) (τ : Rep) (w z : ℂ) :
    TopShift.shiftedProduct L summands τ w z = listShiftedProd L summands τ (z + w) := by
  rw [TopShift.shiftedProduct_def, listShiftedProd]
  exact congrArg List.prod (List.map_congr_left fun p _ ↦ congrArg (L τ p.1) (by ring))

private lemma exists_perm_forall₂_of_halfPlaneRealShift_aux {Rep : Type*}
    {σ₀ : ℝ} (hσ₀ : σ₀ < 1) {rel : Rep → Rep → Prop} (hequiv : Equivalence rel)
    {L : Rep → Rep → ℂ → ℂ} (hL : IsHalfPlaneRealShiftKernel σ₀ rel L)
    (hrel_rhp : ∀ (τ π₁ π₂ : Rep), rel π₁ π₂ →
      ∃ M₀ : ℝ, Set.EqOn (L τ π₁) (L τ π₂) {z : ℂ | M₀ < z.re}) :
    ∀ (N : ℕ) (summands₁ summands₂ : List (Rep × ℂ)),
      summands₁.length + summands₂.length = N →
      (∀ p ∈ summands₁, p.2.im = 0) →
      (∀ q ∈ summands₂, q.2.im = 0) →
      (∀ τ : Rep, ∃ M : ℝ,
        Set.EqOn (listShiftedProd L summands₁ τ) (listShiftedProd L summands₂ τ)
          {z : ℂ | M < z.re}) →
      ∃ s' : List (Rep × ℂ),
        summands₁.Perm s' ∧
          List.Forall₂ (fun p q ↦ rel p.1 q.1 ∧ p.2 = q.2) s' summands₂ := by
  classical
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro summands₁ summands₂ hlen hreal₁ hreal₂ hrhp
    by_cases hempty : summands₁ ++ summands₂ = []
    · obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hempty
      exact ⟨[], List.Perm.nil, List.Forall₂.nil⟩
    · obtain ⟨p₀, hp₀_mem, hp₀_max⟩ := TopShift.exists_mem_max_re hempty
      have hdom₁ : ∀ p ∈ summands₁, p.2.re ≤ p₀.2.re :=
        fun p hp ↦ hp₀_max p (List.mem_append_left _ hp)
      have hdom₂ : ∀ q ∈ summands₂, q.2.re ≤ p₀.2.re :=
        fun q hq ↦ hp₀_max q (List.mem_append_right _ hq)
      have hp₀_im : p₀.2.im = 0 := (List.mem_append.mp hp₀_mem).elim (hreal₁ p₀) (hreal₂ p₀)
      obtain ⟨Q₁, hQ₁⟩ := exists_finset_analyticAt_shiftedProduct_of_dom hL.2.1
        summands₁ p₀.1 p₀.2 hdom₁
      obtain ⟨Q₂, hQ₂⟩ := exists_finset_analyticAt_shiftedProduct_of_dom hL.2.1
        summands₂ p₀.1 p₀.2 hdom₂
      obtain ⟨M_top, hM_top⟩ := hrhp p₀.1
      have hord_eq :
          meromorphicOrderAt (TopShift.shiftedProduct L summands₁ p₀.1 p₀.2) 1 =
            meromorphicOrderAt (TopShift.shiftedProduct L summands₂ p₀.1 p₀.2) 1 := by
        refine meromorphicOrderAt_eq_of_eqOn_rightHalfPlane_halfPlane (Q₁ ∪ Q₂)
          (fun z hz_re hzQ ↦ hQ₁ z hz_re fun hm ↦ hzQ (Finset.mem_union_left Q₂ hm))
          (fun z hz_re hzQ ↦ hQ₂ z hz_re fun hm ↦ hzQ (Finset.mem_union_right Q₁ hm))
          (M := M_top - p₀.2.re) (fun z hz ↦ ?_) (by simpa only [Complex.one_re] using hσ₀)
        rw [shiftedProduct_eq_listShiftedProd, shiftedProduct_eq_listShiftedProd]
        exact hM_top (by
          simp only [Set.mem_ofPred_eq, Complex.add_re] at hz ⊢
          linarith)
      rw [meromorphicOrderAt_shiftedProduct_one_of_halfPlaneRealShift hσ₀ hL
            summands₁ p₀.1 p₀.2 hp₀_im hreal₁ hdom₁,
          meromorphicOrderAt_shiftedProduct_one_of_halfPlaneRealShift hσ₀ hL
            summands₂ p₀.1 p₀.2 hp₀_im hreal₂ hdom₂] at hord_eq
      have hmult : TopShift.summandMultiplicity rel summands₁ p₀.1 p₀.2 =
          TopShift.summandMultiplicity rel summands₂ p₀.1 p₀.2 :=
        Nat.cast_inj.mp (neg_inj.mp (WithTop.coe_inj.mp hord_eq))
      have hpos_both : 0 < TopShift.summandMultiplicity rel summands₁ p₀.1 p₀.2 ∧
          0 < TopShift.summandMultiplicity rel summands₂ p₀.1 p₀.2 := by
        rcases List.mem_append.mp hp₀_mem with hm₁ | hm₂
        · have hp₁ := TopShift.summandMultiplicity_pos_iff.mpr ⟨p₀, hm₁, hequiv.refl p₀.1, rfl⟩
          exact ⟨hp₁, hmult ▸ hp₁⟩
        · have hp₂ := TopShift.summandMultiplicity_pos_iff.mpr ⟨p₀, hm₂, hequiv.refl p₀.1, rfl⟩
          exact ⟨hmult.symm ▸ hp₂, hp₂⟩
      obtain ⟨p₁, hp₁_mem, hp₁_rel, hp₁_snd⟩ := TopShift.summandMultiplicity_pos_iff.mp hpos_both.1
      obtain ⟨p₂, hp₂_mem, hp₂_rel, hp₂_snd⟩ := TopShift.summandMultiplicity_pos_iff.mp hpos_both.2
      have hp₁₂_rel : rel p₁.1 p₂.1 := hequiv.trans (hequiv.symm hp₁_rel) hp₂_rel
      have hp₁₂_snd : p₁.2 = p₂.2 := hp₁_snd.trans hp₂_snd.symm
      obtain ⟨a₁, b₁, rfl⟩ := List.mem_iff_append.mp hp₁_mem
      obtain ⟨a₂, b₂, rfl⟩ := List.mem_iff_append.mp hp₂_mem
      let rest₁ := a₁ ++ b₁
      let rest₂ := a₂ ++ b₂
      have hperm₁ : (a₁ ++ p₁ :: b₁).Perm (p₁ :: rest₁) := List.perm_middle
      have hperm₂ : (a₂ ++ p₂ :: b₂).Perm (p₂ :: rest₂) := List.perm_middle
      have hlen_lt : rest₁.length + rest₂.length < N := by
        simp only [rest₁, rest₂, List.length_append, List.length_cons] at hlen ⊢
        omega
      have hreal_rest₁ : ∀ p ∈ rest₁, p.2.im = 0 := fun p hp ↦
        hreal₁ p ((List.mem_append.mp hp).elim (List.mem_append_left _)
          fun hpb ↦ List.mem_append_right _ (List.mem_cons_of_mem p₁ hpb))
      have hreal_rest₂ : ∀ q ∈ rest₂, q.2.im = 0 := fun q hq ↦
        hreal₂ q ((List.mem_append.mp hq).elim (List.mem_append_left _)
          fun hqb ↦ List.mem_append_right _ (List.mem_cons_of_mem p₂ hqb))
      have hrhp_rest : ∀ τ : Rep, ∃ M' : ℝ,
          Set.EqOn (listShiftedProd L rest₁ τ) (listShiftedProd L rest₂ τ)
            {z : ℂ | M' < z.re} := fun τ ↦ by
        obtain ⟨M₁, hM₁⟩ := hrhp τ
        obtain ⟨M₀, hM₀⟩ := hrel_rhp τ p₁.1 p₂.1 hp₁₂_rel
        obtain ⟨M_nz, hM_nz⟩ := hL.2.2.2.2 τ p₂.1
        refine ⟨max M₁ (p₂.2.re + max M₀ M_nz), fun z hz ↦ ?_⟩
        change max M₁ (p₂.2.re + max M₀ M_nz) < z.re at hz
        have hz_sub : p₂.2.re + max M₀ M_nz < z.re := lt_of_le_of_lt (le_max_right _ _) hz
        have hu_M₀ : M₀ < (z - p₂.2).re := by
          rw [Complex.sub_re]
          linarith [le_max_left M₀ M_nz]
        have hu_nz : M_nz < (z - p₂.2).re := by
          rw [Complex.sub_re]
          linarith [le_max_right M₀ M_nz]
        have hfull := hM₁ (lt_of_le_of_lt (le_max_left _ _) hz)
        dsimp only [listShiftedProd] at hfull
        rw [(hperm₁.map fun p ↦ L τ p.1 (z - p.2)).prod_eq,
          (hperm₂.map fun p ↦ L τ p.1 (z - p.2)).prod_eq, List.map_cons, List.prod_cons,
          List.map_cons, List.prod_cons, hp₁₂_snd, hM₀ hu_M₀] at hfull
        exact mul_left_cancel₀ (hM_nz (z - p₂.2) hu_nz) hfull
      obtain ⟨s'_rest, hperm_rest, hrel_rest⟩ :=
        ih (rest₁.length + rest₂.length) hlen_lt rest₁ rest₂ rfl hreal_rest₁ hreal_rest₂ hrhp_rest
      refine ⟨List.take a₂.length s'_rest ++ p₁ :: List.drop a₂.length s'_rest, ?_,
        List.rel_append (List.forall₂_take_append s'_rest a₂ b₂ hrel_rest)
          (List.Forall₂.cons ⟨hp₁₂_rel, hp₁₂_snd⟩
            (List.forall₂_drop_append s'_rest a₂ b₂ hrel_rest))⟩
      refine hperm₁.trans (List.Perm.trans ?_ List.perm_middle.symm)
      rw [List.take_append_drop a₂.length s'_rest]
      exact hperm_rest.cons p₁

private def liftFinEquiv {n m : ℕ} (e : Fin n ≃ Fin m) : Fin (n + 1) ≃ Fin (m + 1) where
  toFun := Fin.cases 0 (fun i ↦ (e i).succ)
  invFun := Fin.cases 0 (fun j ↦ (e.symm j).succ)
  left_inv := Fin.cases rfl (fun k ↦ by simp)
  right_inv := Fin.cases rfl (fun k ↦ by simp)

private lemma exists_permFinEquiv {α : Type*} {l₁ l₂ : List α} (h : l₁.Perm l₂) :
    ∃ e : Fin l₁.length ≃ Fin l₂.length, ∀ i : Fin l₁.length, l₁[i] = l₂[e i] := by
  induction h with
  | nil => exact ⟨Equiv.refl (Fin 0), fun i ↦ Fin.elim0 i⟩
  | cons _ _ ih =>
    obtain ⟨e, he⟩ := ih
    exact ⟨liftFinEquiv e, Fin.cases rfl fun k ↦ he k⟩
  | swap x y l =>
    let i₀ : Fin (l.length + 2) := ⟨0, Nat.zero_lt_succ _⟩
    let i₁ : Fin (l.length + 2) := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩
    refine ⟨Equiv.swap i₀ i₁, Fin.cases (by simp [i₀, i₁])
      (Fin.cases (by simp [i₀, i₁]) fun k ↦ ?_)⟩
    have hne₁ : k.succ.succ ≠ i₁ := fun h1 ↦ by
      have hv : k.val + 2 = 1 := congrArg Fin.val h1
      omega
    change (y :: x :: l)[k.succ.succ] = (x :: y :: l)[Equiv.swap i₀ i₁ k.succ.succ]
    rw [Equiv.swap_apply_of_ne_of_ne (fun h0 ↦ Nat.succ_ne_zero _ (congrArg Fin.val h0)) hne₁]
    rfl
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨e₁, he₁⟩ := ih₁
    obtain ⟨e₂, he₂⟩ := ih₂
    exact ⟨e₁.trans e₂, fun i ↦ (he₁ i).trans (he₂ (e₁ i))⟩

/-- **Half-Plane Real-Shift Isobaric Peeling (`Fin r₁ ≃ Fin r₂` Uniform `σ₀ < 1` Form)**. -/
theorem exists_equiv_of_halfPlaneRealShift_eqOn_rightHalfPlane {Rep : Type*} {r₁ r₂ : ℕ}
    {σ₀ : ℝ} (hσ₀ : σ₀ < 1) {rel : Rep → Rep → Prop} (hequiv : Equivalence rel)
    {L : Rep → Rep → ℂ → ℂ} (hL : IsHalfPlaneRealShiftKernel σ₀ rel L)
    (hrel_rhp : ∀ (τ π₁ π₂ : Rep), rel π₁ π₂ →
      ∃ M₀ : ℝ, Set.EqOn (L τ π₁) (L τ π₂) {z : ℂ | M₀ < z.re})
    {π₁ : Fin r₁ → Rep} {σ₁ : Fin r₁ → ℝ} {π₂ : Fin r₂ → Rep} {σ₂ : Fin r₂ → ℝ}
    (hrhp : ∀ τ : Rep, ∃ M : ℝ,
      Set.EqOn (fun z : ℂ ↦ ∏ i : Fin r₁, L τ (π₁ i) (z + (σ₁ i : ℂ)))
        (fun z : ℂ ↦ ∏ j : Fin r₂, L τ (π₂ j) (z + (σ₂ j : ℂ))) {z : ℂ | M < z.re}) :
    ∃ e : Fin r₁ ≃ Fin r₂, ∀ i : Fin r₁, rel (π₁ i) (π₂ (e i)) ∧ σ₁ i = σ₂ (e i) := by
  let l₁ := List.ofFn fun i : Fin r₁ ↦ (π₁ i, -(σ₁ i : ℂ))
  let l₂ := List.ofFn fun j : Fin r₂ ↦ (π₂ j, -(σ₂ j : ℂ))
  have hreal : ∀ {r : ℕ} (π : Fin r → Rep) (σ : Fin r → ℝ),
      ∀ p ∈ List.ofFn (fun i : Fin r ↦ (π i, -(σ i : ℂ))), p.2.im = 0 := fun _ _ _ hp ↦ by
    obtain ⟨_, rfl⟩ := List.mem_ofFn.mp hp
    simp
  have hlist_eq : ∀ {r : ℕ} (π : Fin r → Rep) (σ : Fin r → ℝ) (τ : Rep) (z : ℂ),
      listShiftedProd L (List.ofFn fun i : Fin r ↦ (π i, -(σ i : ℂ))) τ z =
        ∏ i : Fin r, L τ (π i) (z + (σ i : ℂ)) := fun π σ τ z ↦ by
    rw [listShiftedProd, List.map_ofFn,
      show ((fun p : Rep × ℂ ↦ L τ p.1 (z - p.2)) ∘ fun i ↦ (π i, -(σ i : ℂ))) =
        fun i ↦ L τ (π i) (z + (σ i : ℂ)) from funext fun _ ↦ by simp [sub_neg_eq_add],
      Fin.prod_ofFn]
  obtain ⟨s', hperm, hrel₂⟩ :=
    exists_perm_forall₂_of_halfPlaneRealShift_aux hσ₀ hequiv hL hrel_rhp
      (l₁.length + l₂.length) l₁ l₂ rfl (hreal π₁ σ₁) (hreal π₂ σ₂) fun τ ↦ by
        obtain ⟨M, hM⟩ := hrhp τ
        exact ⟨M, fun z hz ↦ by simpa only [l₁, l₂, hlist_eq] using hM hz⟩
  have hlen_s' : s'.length = l₂.length := hrel₂.length_eq
  have hl₁ : l₁.length = r₁ := List.length_ofFn
  have hl₂ : l₂.length = r₂ := List.length_ofFn
  obtain ⟨e₀, he₀⟩ := exists_permFinEquiv hperm
  let e_mid : Fin l₁.length ≃ Fin l₂.length := e₀.trans (finCongr hlen_s')
  let e : Fin r₁ ≃ Fin r₂ := (finCongr hl₁.symm).trans (e_mid.trans (finCongr hl₂))
  refine ⟨e, fun i ↦ ?_⟩
  let idx₁ : Fin l₁.length := finCongr hl₁.symm i
  have hlt₂ : (e₀ idx₁).val < l₂.length := hlen_s' ▸ (e₀ idx₁).isLt
  have hget := hrel₂.get (e₀ idx₁).isLt hlt₂
  rw [show (⟨(e₀ idx₁).val, hlt₂⟩ : Fin l₂.length) = e_mid idx₁ from Fin.ext rfl] at hget
  have hget_l₂ : l₂.get (e_mid idx₁) = (π₂ (e i), -(σ₂ (e i) : ℂ)) := by
    simp only [l₂, e, idx₁, List.get_eq_getElem, List.getElem_ofFn, Equiv.trans_apply,
      finCongr_apply, Prod.mk.injEq, neg_inj, Complex.ofReal_inj]
    exact ⟨congrArg π₂ (Fin.ext rfl), congrArg σ₂ (Fin.ext rfl)⟩
  rw [show s'.get (e₀ idx₁) = s'[e₀ idx₁] from rfl, ← he₀ idx₁,
    show l₁[idx₁] = (π₁ i, -(σ₁ i : ℂ)) by simp [l₁, idx₁], hget_l₂] at hget
  exact ⟨hget.1, Complex.ofReal_inj.mp (neg_inj.mp hget.2)⟩

/-- **Pairwise Half-Plane Real-Shift Isobaric Peeling (`HasPairHalfPlaneRealShiftPolar` Form)**. -/
theorem exists_equiv_of_pairHalfPlaneRealShift_eqOn_rightHalfPlane {Rep : Type*} {r₁ r₂ : ℕ}
    {rel : Rep → Rep → Prop} (hequiv : Equivalence rel)
    {L : Rep → Rep → ℂ → ℂ} (hpair : HasPairHalfPlaneRealShiftPolar rel L)
    (hrel_rhp : ∀ (τ π₁ π₂ : Rep), rel π₁ π₂ →
      ∃ M₀ : ℝ, Set.EqOn (L τ π₁) (L τ π₂) {z : ℂ | M₀ < z.re})
    {π₁ : Fin r₁ → Rep} {σ₁ : Fin r₁ → ℝ} {π₂ : Fin r₂ → Rep} {σ₂ : Fin r₂ → ℝ}
    (hrhp : ∀ τ : Rep, ∃ M : ℝ,
      Set.EqOn (fun z : ℂ ↦ ∏ i : Fin r₁, L τ (π₁ i) (z + (σ₁ i : ℂ)))
        (fun z : ℂ ↦ ∏ j : Fin r₂, L τ (π₂ j) (z + (σ₂ j : ℂ))) {z : ℂ | M < z.re}) :
    ∃ e : Fin r₁ ≃ Fin r₂, ∀ i : Fin r₁, rel (π₁ i) (π₂ (e i)) ∧ σ₁ i = σ₂ (e i) := by
  let SubRep := {r : Rep // (∃ i : Fin r₁, π₁ i = r) ∨ (∃ j : Fin r₂, π₂ j = r)}
  let emb : Fin r₁ ⊕ Fin r₂ → SubRep :=
    Sum.elim (fun i ↦ ⟨π₁ i, Or.inl ⟨i, rfl⟩⟩) (fun j ↦ ⟨π₂ j, Or.inr ⟨j, rfl⟩⟩)
  let hfin : Finite SubRep := Finite.of_surjective emb fun
    | ⟨_, Or.inl ⟨i, rfl⟩⟩ => ⟨Sum.inl i, rfl⟩
    | ⟨_, Or.inr ⟨j, rfl⟩⟩ => ⟨Sum.inr j, rfl⟩
  let relS : SubRep → SubRep → Prop := fun a b ↦ rel a.1 b.1
  let LS : SubRep → SubRep → ℂ → ℂ := fun a b ↦ L a.1 b.1
  obtain ⟨σ₀, hσ₀, hLS⟩ := @exists_isHalfPlaneRealShiftKernel_of_hasPairPolar SubRep hfin relS LS
    (fun a b ↦ hpair a.1 b.1)
  exact exists_equiv_of_halfPlaneRealShift_eqOn_rightHalfPlane (rel := relS) hσ₀
    ⟨fun a ↦ hequiv.refl a.1, fun h ↦ hequiv.symm h, fun h₁ h₂ ↦ hequiv.trans h₁ h₂⟩
    hLS (fun a b₁ b₂ h ↦ hrel_rhp a.1 b₁.1 b₂.1 h)
    (π₁ := fun i ↦ (⟨π₁ i, Or.inl ⟨i, rfl⟩⟩ : SubRep))
    (π₂ := fun j ↦ (⟨π₂ j, Or.inr ⟨j, rfl⟩⟩ : SubRep))
    (fun a ↦ hrhp a.1)

end HalfPlanePeeling

/-! ### 2. All-Rank `GL_n(𝔸_F)` Isobaric Strong Multiplicity One Master Reduction -/

section AllRankIsobaricReduction

section SummandIntertwinedVars

variable {R : Type*} [CommRing R]
  (castEquiv : ∀ {a b : ℕ}, a = b → GL (Fin a) R ≃* GL (Fin b) R)
  {r₁ r₂ : ℕ} {n₁ : Fin r₁ → ℕ} {n₂ : Fin r₂ → ℕ}
  {H₁ : Fin r₁ → Type*} {H₂ : Fin r₂ → Type*}
  [∀ i, NormedAddCommGroup (H₁ i)] [∀ i, InnerProductSpace ℂ (H₁ i)]
  [∀ j, NormedAddCommGroup (H₂ j)] [∀ j, InnerProductSpace ℂ (H₂ j)]
  (π₁ : ∀ i : Fin r₁, ContRepresentation ℂ (GL (Fin (n₁ i)) R) (H₁ i))
  (π₂ : ∀ j : Fin r₂, ContRepresentation ℂ (GL (Fin (n₂ j)) R) (H₂ j))

/-- Universe-polymorphic `castEquiv`-intertwining relation on `Fin r₁ ⊕ Fin r₂`. -/
@[expose]
def summandIntertwined : (Fin r₁ ⊕ Fin r₂) → (Fin r₁ ⊕ Fin r₂) → Prop
  | Sum.inl i₁, Sum.inl i₂ => CastIntertwined castEquiv (π₁ i₁) (π₁ i₂)
  | Sum.inl i₁, Sum.inr j₂ => CastIntertwined castEquiv (π₁ i₁) (π₂ j₂)
  | Sum.inr j₁, Sum.inl i₂ => CastIntertwined castEquiv (π₂ j₁) (π₁ i₂)
  | Sum.inr j₁, Sum.inr j₂ => CastIntertwined castEquiv (π₂ j₁) (π₂ j₂)

/-- Definitional unfolding of `summandIntertwined` on `(Sum.inl i, Sum.inr j)`. -/
theorem summandIntertwined_def (i : Fin r₁) (j : Fin r₂) :
    summandIntertwined castEquiv π₁ π₂ (Sum.inl i) (Sum.inr j) =
      CastIntertwined castEquiv (π₁ i) (π₂ j) :=
  rfl

/-- `summandIntertwined` is an equivalence relation on `Fin r₁ ⊕ Fin r₂`. -/
theorem equivalence_summandIntertwined
    (hcast_rfl : ∀ n : ℕ, castEquiv (rfl : n = n) = MulEquiv.refl (GL (Fin n) R)) :
    Equivalence (summandIntertwined castEquiv π₁ π₂) where
  refl
    | .inl i => castIntertwined_refl castEquiv hcast_rfl (π₁ i)
    | .inr j => castIntertwined_refl castEquiv hcast_rfl (π₂ j)
  symm {x y} := match x, y with
    | .inl _, .inl _ | .inl _, .inr _
    | .inr _, .inl _ | .inr _, .inr _ => castIntertwined_symm castEquiv hcast_rfl
  trans {x y z} := match x, y, z with
    | .inl _, .inl _, .inl _ | .inl _, .inl _, .inr _
    | .inl _, .inr _, .inl _ | .inl _, .inr _, .inr _
    | .inr _, .inl _, .inl _ | .inr _, .inl _, .inr _
    | .inr _, .inr _, .inl _ | .inr _, .inr _, .inr _ =>
      castIntertwined_trans castEquiv hcast_rfl

end SummandIntertwinedVars

variable {F : Type*} [Field F] [NumberField F]

/-- Disjoint-union Satake-parameter selector on `Fin r₁ ⊕ Fin r₂`. -/
@[expose]
def summandSatake {r₁ r₂ : ℕ} {n₁ : Fin r₁ → ℕ} {n₂ : Fin r₂ → ℕ}
    (α₁ : ∀ i : Fin r₁, HeightOneSpectrum (𝓞 F) → Fin (n₁ i) → ℂˣ)
    (α₂ : ∀ j : Fin r₂, HeightOneSpectrum (𝓞 F) → Fin (n₂ j) → ℂˣ) :
    ∀ a : Fin r₁ ⊕ Fin r₂, HeightOneSpectrum (𝓞 F) → Fin (Sum.elim n₁ n₂ a) → ℂˣ
  | Sum.inl i => α₁ i
  | Sum.inr j => α₂ j

omit [NumberField F] in
/-- Definitional unfolding of `summandSatake` on `Sum.inl`. -/
theorem summandSatake_def {r₁ r₂ : ℕ} {n₁ : Fin r₁ → ℕ} {n₂ : Fin r₂ → ℕ}
    (α₁ : ∀ i : Fin r₁, HeightOneSpectrum (𝓞 F) → Fin (n₁ i) → ℂˣ)
    (α₂ : ∀ j : Fin r₂, HeightOneSpectrum (𝓞 F) → Fin (n₂ j) → ℂˣ) (i : Fin r₁) :
    summandSatake α₁ α₂ (Sum.inl i) = α₁ i :=
  rfl

omit [NumberField F] in
/-- Evaluation of `summandSatake` on a left summand `Sum.inl i`. -/
@[simp]
theorem summandSatake_inl {r₁ r₂ : ℕ} {n₁ : Fin r₁ → ℕ} {n₂ : Fin r₂ → ℕ}
    (α₁ : ∀ i : Fin r₁, HeightOneSpectrum (𝓞 F) → Fin (n₁ i) → ℂˣ)
    (α₂ : ∀ j : Fin r₂, HeightOneSpectrum (𝓞 F) → Fin (n₂ j) → ℂˣ) (i : Fin r₁) :
    summandSatake α₁ α₂ (Sum.inl i) = α₁ i :=
  rfl

omit [NumberField F] in
/-- Evaluation of `summandSatake` on a right summand `Sum.inr j`. -/
@[simp]
theorem summandSatake_inr {r₁ r₂ : ℕ} {n₁ : Fin r₁ → ℕ} {n₂ : Fin r₂ → ℕ}
    (α₁ : ∀ i : Fin r₁, HeightOneSpectrum (𝓞 F) → Fin (n₁ i) → ℂˣ)
    (α₂ : ∀ j : Fin r₂, HeightOneSpectrum (𝓞 F) → Fin (n₂ j) → ℂˣ) (j : Fin r₂) :
    summandSatake α₁ α₂ (Sum.inr j) = α₂ j :=
  rfl

section MasterReductionVars

variable
  (castEquiv : ∀ {a b : ℕ}, a = b →
    GL (Fin a) (AdeleRing (𝓞 F) F) ≃* GL (Fin b) (AdeleRing (𝓞 F) F))
  (hcast_rfl : ∀ n : ℕ,
    castEquiv (rfl : n = n) = MulEquiv.refl (GL (Fin n) (AdeleRing (𝓞 F) F)))
  {r₁ r₂ : ℕ} {n₁ : Fin r₁ → ℕ} {n₂ : Fin r₂ → ℕ}
  {H₁ : Fin r₁ → Type*} {H₂ : Fin r₂ → Type*}
  [∀ i, NormedAddCommGroup (H₁ i)] [∀ i, InnerProductSpace ℂ (H₁ i)]
  [∀ j, NormedAddCommGroup (H₂ j)] [∀ j, InnerProductSpace ℂ (H₂ j)]
  {ω₁ : Fin r₁ → HeckeCharacter F} {ω₂ : Fin r₂ → HeckeCharacter F}
  {π₁ : ∀ i : Fin r₁, ContRepresentation ℂ (GL (Fin (n₁ i)) (AdeleRing (𝓞 F) F)) (H₁ i)}
  {π₂ : ∀ j : Fin r₂, ContRepresentation ℂ (GL (Fin (n₂ j)) (AdeleRing (𝓞 F) F)) (H₂ j)}
  (hz₁ : ∀ (i : Fin r₁) (z : IdeleGroup (𝓞 F) F) (x : H₁ i),
    π₁ i (Matrix.GeneralLinearGroup.scalar (Fin (n₁ i)) z) x =
      (ω₁ i (QuotientGroup.mk z) : ℂ) • x)
  (hz₂ : ∀ (j : Fin r₂) (z : IdeleGroup (𝓞 F) F) (y : H₂ j),
    π₂ j (Matrix.GeneralLinearGroup.scalar (Fin (n₂ j)) z) y =
      (ω₂ j (QuotientGroup.mk z) : ℂ) • y)
  (σ₁ : Fin r₁ → ℝ) (σ₂ : Fin r₂ → ℝ)
  (S S' : Finset (HeightOneSpectrum (𝓞 F))) (hSS' : S ⊆ S')
  (α₁ : ∀ i : Fin r₁, HeightOneSpectrum (𝓞 F) → Fin (n₁ i) → ℂˣ)
  (α₂ : ∀ j : Fin r₂, HeightOneSpectrum (𝓞 F) → Fin (n₂ j) → ℂˣ)
  (hα₁ : ∀ i : Fin r₁, ∀ v ∉ S, HasUnramifiedSatakeParameter (π₁ i) v (α₁ i v))
  {c : ℝ}
  (hbnd : ∀ (a : Fin r₁ ⊕ Fin r₂), ∀ v ∉ S', ∀ k : Fin (Sum.elim n₁ n₂ a),
    ‖(summandSatake α₁ α₂ a v k : ℂ)‖ ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ c)
  (hsat_inv : ∀ (a b : Fin r₁ ⊕ Fin r₂),
    summandIntertwined castEquiv π₁ π₂ a b →
      ∀ v ∉ S',
        unramifiedSatakeInvPoly (fun k ↦ (summandSatake α₁ α₂ a v k : ℂ)) =
          unramifiedSatakeInvPoly (fun k ↦ (summandSatake α₁ α₂ b v k : ℂ)))
  {L : (Fin r₁ ⊕ Fin r₂) → (Fin r₁ ⊕ Fin r₂) → ℂ → ℂ}
  (heq_LSeries : ∀ τ π : Fin r₁ ⊕ Fin r₂, ∃ M_eq : ℝ,
    Set.EqOn (L τ π)
      (LSeries (normCoeff F
        (partialRankinSelbergIdealCoeff S'
          (fun v k ↦ (summandSatake α₁ α₂ π v k : ℂ))
          (fun v l ↦ (summandSatake α₁ α₂ τ v l : ℂ)))))
      {z : ℂ | M_eq < z.re})
  (hpole : ∀ τ π : Fin r₁ ⊕ Fin r₂,
    summandIntertwined castEquiv π₁ π₂ τ π → meromorphicOrderAt (L τ π) 1 = (-1 : ℤ))
  (hzero : ∀ (τ π : Fin r₁ ⊕ Fin r₂) (x : ℝ), 1 ≤ x →
    ¬ (summandIntertwined castEquiv π₁ π₂ τ π ∧ x = 1) →
    meromorphicOrderAt (L τ π) (x : ℂ) = (0 : ℤ))
  (heq : ∀ v ∉ S,
    (∏ i : Fin r₁, unramifiedSatakeInvPoly (fun k ↦
      ((Ideal.absNorm v.asIdeal : ℂ) ^ (-(σ₁ i : ℂ))) * (α₁ i v k : ℂ))) =
    (∏ j : Fin r₂, unramifiedSatakeInvPoly (fun k ↦
      ((Ideal.absNorm v.asIdeal : ℂ) ^ (-(σ₂ j : ℂ))) * (α₂ j v k : ℂ))))

include hcast_rfl hz₁ hz₂ hSS' hα₁ hbnd hsat_inv heq_LSeries hpole hzero heq in
/-- **All-Rank $\mathrm{GL}_n(\mathbb{A}_F)$ Isobaric Multiplicity One (Pairwise `σ₀ < 1`)**. -/
theorem exists_equiv_of_pairHalfPlane_rankinSelberg_and_satake
    (hpair_mero : ∀ τ π : Fin r₁ ⊕ Fin r₂, ∃ (σ₀ : ℝ) (P : Finset ℂ),
      σ₀ < 1 ∧ (∀ z : ℂ, σ₀ < z.re → MeromorphicAt (L τ π) z) ∧
      ∀ z : ℂ, σ₀ < z.re → z ∉ P → AnalyticAt ℂ (L τ π) z) :
    ∃ e : Fin r₁ ≃ Fin r₂,
      (∀ i : Fin r₁, σ₁ i = σ₂ (e i)) ∧
      (∀ i : Fin r₁, ω₁ i = ω₂ (e i)) ∧
      ∀ i : Fin r₁, ∃ hn : n₁ i = n₂ (e i),
        Nonempty ((π₁ i).Equiv (ContRepresentation.ofMonoidHom
          ((π₂ (e i)).toMonoidHom.comp (castEquiv hn).toMonoidHom))) := by
  have hpair : HasPairHalfPlaneRealShiftPolar (summandIntertwined castEquiv π₁ π₂) L :=
    fun τ π ↦ by
      obtain ⟨σ₀, P, hσ₀, hmero, han⟩ := hpair_mero τ π
      obtain ⟨M_eq, hM_eq⟩ := heq_LSeries τ π
      refine ⟨σ₀, P, max M_eq (1 + c + c), hσ₀, hmero, han, hpole τ π, hzero τ π, fun z hz ↦ ?_⟩
      rw [hM_eq (lt_of_le_of_lt (le_max_left _ _) hz)]
      have hz_c : 1 + c + c < z.re := lt_of_le_of_lt (le_max_right _ _) hz
      exact (summable_and_ne_zero_of_selfDual_summable S'
        (summable_idealTerm_partialRankinSelbergIdealCoeff S' (hbnd π) (hbnd π) hz_c)
        (summable_idealTerm_partialRankinSelbergIdealCoeff S' (hbnd τ) (hbnd τ) hz_c)).2
  have hrel_rhp : ∀ (τ a b : Fin r₁ ⊕ Fin r₂),
      summandIntertwined castEquiv π₁ π₂ a b →
        ∃ M₀ : ℝ, Set.EqOn (L τ a) (L τ b) {z : ℂ | M₀ < z.re} := fun τ a b hab ↦ by
    obtain ⟨M_a, hM_a⟩ := heq_LSeries τ a
    obtain ⟨M_b, hM_b⟩ := heq_LSeries τ b
    obtain ⟨M_s, hM_s⟩ := shiftedProduct_LSeries_eq_of_isobaricSatake_eq_outside
      (shifts₁ := fun _ : Fin 1 ↦ (0 : ℂ)) (shifts₂ := fun _ : Fin 1 ↦ (0 : ℂ))
      (Finset.Subset.refl S') (fun _ ↦ hbnd a) (fun _ ↦ hbnd b) (hbnd τ)
      (fun v hv ↦ by
        simp only [Fin.prod_univ_one, neg_zero, Complex.cpow_zero, one_mul]
        exact hsat_inv a b hab v hv) 0
    refine ⟨max M_s (max M_a M_b), fun z hz ↦ ?_⟩
    change max M_s (max M_a M_b) < z.re at hz
    have hz_ab : max M_a M_b < z.re := lt_of_le_of_lt (le_max_right _ _) hz
    rw [hM_a (lt_of_le_of_lt (le_max_left _ _) hz_ab),
      hM_b (lt_of_le_of_lt (le_max_right _ _) hz_ab)]
    simpa only [Fin.prod_univ_one, add_zero] using hM_s z (lt_of_le_of_lt (le_max_left _ _) hz)
  have hrhp : ∀ τ : Fin r₁ ⊕ Fin r₂, ∃ M : ℝ,
      Set.EqOn (fun z : ℂ ↦ ∏ i : Fin r₁, L τ (Sum.inl i) (z + (σ₁ i : ℂ)))
        (fun z : ℂ ↦ ∏ j : Fin r₂, L τ (Sum.inr j) (z + (σ₂ j : ℂ))) {z : ℂ | M < z.re} := by
    intro τ
    obtain ⟨M_prod, hM_prod⟩ := shiftedProduct_LSeries_eq_of_isobaricSatake_eq_outside
      (shifts₁ := fun i ↦ (σ₁ i : ℂ)) (shifts₂ := fun j ↦ (σ₂ j : ℂ)) hSS'
      (fun i ↦ hbnd (Sum.inl i)) (fun j ↦ hbnd (Sum.inr j)) (hbnd τ) heq 0
    choose M_eq hM_eq using fun a : Fin r₁ ⊕ Fin r₂ ↦ heq_LSeries τ a
    let B₁ : ℝ := ∑ i : Fin r₁, (|M_eq (Sum.inl i)| + |σ₁ i|)
    let B₂ : ℝ := ∑ j : Fin r₂, (|M_eq (Sum.inr j)| + |σ₂ j|)
    refine ⟨max M_prod (1 + B₁ + B₂), fun z hz ↦ ?_⟩
    change max M_prod (1 + B₁ + B₂) < z.re at hz
    have hz_B : 1 + B₁ + B₂ < z.re := lt_of_le_of_lt (le_max_right _ _) hz
    have hside : ∀ {r : ℕ} (emb : Fin r → Fin r₁ ⊕ Fin r₂) (σ : Fin r → ℝ),
        (∑ k : Fin r, (|M_eq (emb k)| + |σ k|)) ≤ B₁ + B₂ →
        (∏ k : Fin r, L τ (emb k) (z + (σ k : ℂ))) =
        ∏ k : Fin r, LSeries (normCoeff F
          (partialRankinSelbergIdealCoeff S'
            (fun v m ↦ (summandSatake α₁ α₂ (emb k) v m : ℂ))
            (fun v l ↦ (summandSatake α₁ α₂ τ v l : ℂ)))) (z + 0 + (σ k : ℂ)) :=
      fun emb σ hle ↦ Finset.prod_congr rfl fun k _ ↦ by
        have hk := Finset.single_le_sum (f := fun k' ↦ |M_eq (emb k')| + |σ k'|)
          (fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ k)
        rw [add_zero]
        exact hM_eq (emb k) (by
          simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.ofReal_re]
          linarith [le_abs_self (M_eq (emb k)), neg_abs_le (σ k)])
    have hB₁_nn : 0 ≤ B₁ := Finset.sum_nonneg fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)
    have hB₂_nn : 0 ≤ B₂ := Finset.sum_nonneg fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)
    dsimp only
    rw [hside Sum.inl σ₁ (le_add_of_nonneg_right hB₂_nn),
      hside Sum.inr σ₂ (le_add_of_nonneg_left hB₁_nn)]
    exact hM_prod z (lt_of_le_of_lt (le_max_left _ _) hz)
  obtain ⟨e, he⟩ := exists_equiv_of_pairHalfPlaneRealShift_eqOn_rightHalfPlane
    (equivalence_summandIntertwined castEquiv π₁ π₂ hcast_rfl) hpair hrel_rhp hrhp
  obtain ⟨v₀, hv₀⟩ := exists_notMem_finset_heightOneSpectrum S
  refine ⟨e, fun i ↦ (he i).2, fun i ↦ ?_, fun i ↦ (he i).1⟩
  obtain ⟨x₀, _, hx₀, _⟩ := (hasUnramifiedSatakeParameter_iff _ _ _).mp (hα₁ i v₀ hv₀)
  let hnt : Nontrivial (H₁ i) := ⟨⟨x₀, 0, hx₀⟩⟩
  exact @heckeCharacter_eq_of_castEquiv F _ _ castEquiv hcast_rfl _ _ (H₁ i) (H₂ (e i)) _ _
    hnt _ _ (ω₁ i) (ω₂ (e i)) (π₁ i) (π₂ (e i)) (hz₁ i) (hz₂ (e i)) (he i).1

variable {σ₀ : ℝ} (hσ₀ : σ₀ < 1)
  (hmero : ∀ (τ π : Fin r₁ ⊕ Fin r₂) (z : ℂ), σ₀ < z.re → MeromorphicAt (L τ π) z)
  (han : ∀ τ π : Fin r₁ ⊕ Fin r₂, ∃ P : Finset ℂ,
    ∀ z : ℂ, σ₀ < z.re → z ∉ P → AnalyticAt ℂ (L τ π) z)

include hcast_rfl hz₁ hz₂ hSS' hα₁ hbnd hsat_inv heq_LSeries hpole hzero heq hσ₀ hmero han in
/-- **All-Rank $\mathrm{GL}_n(\mathbb{A}_F)$ Isobaric Multiplicity One (Uniform `σ₀ < 1` Form)**. -/
theorem exists_equiv_of_halfPlane_rankinSelberg_and_satake :
    ∃ e : Fin r₁ ≃ Fin r₂,
      (∀ i : Fin r₁, σ₁ i = σ₂ (e i)) ∧
      (∀ i : Fin r₁, ω₁ i = ω₂ (e i)) ∧
      ∀ i : Fin r₁, ∃ hn : n₁ i = n₂ (e i),
        Nonempty ((π₁ i).Equiv (ContRepresentation.ofMonoidHom
          ((π₂ (e i)).toMonoidHom.comp (castEquiv hn).toMonoidHom))) :=
  exists_equiv_of_pairHalfPlane_rankinSelberg_and_satake castEquiv hcast_rfl hz₁ hz₂ σ₁ σ₂
    S S' hSS' α₁ α₂ hα₁ hbnd hsat_inv heq_LSeries hpole hzero heq fun τ π ↦ by
      obtain ⟨P, hP⟩ := han τ π
      exact ⟨σ₀, P, hσ₀, hmero τ π, hP⟩

end MasterReductionVars

end AllRankIsobaricReduction

/-! ### 3. Unconditional Number-Field Unitary Hecke Kernel and Rank-One Isobaric Multiplicity One -/

section UnitaryHeckeKernel

variable {F : Type*} [Field F] [NumberField F]

private lemma meromorphicOrderAt_eq_zero_of_analyticAt_ne_zero {f : ℂ → ℂ} {z : ℂ}
    (han : AnalyticAt ℂ f z) (hne : f z ≠ 0) : meromorphicOrderAt f z = (0 : ℤ) := by
  rw [han.meromorphicOrderAt_eq, han.analyticOrderAt_eq_zero.mpr hne, ENat.map_zero]
  rfl

/-- Meromorphic continuation to `{1 - 1 / [F : ℚ] < z.re}` of the full unitary Hecke $L$-series. -/
@[expose]
def fullUnitaryHeckeCont (χ : HeckeCharacter F) (hχ : χ.shift = 0) : ℂ → ℂ :=
  @ite _ (χ = 1) (Classical.dec _)
    (fun z ↦ Classical.choose (TauCeti.exists_differentiableOn_eq_dedekindZeta_sub F) z +
      (NumberField.dedekindZeta_residue F : ℂ) / (z - 1))
    (@dite _ (∃ t : ℝ, χ = HeckeCharacter.normPow F (Complex.I * t)) (Classical.dec _)
      (fun hex z ↦
        Classical.choose (TauCeti.exists_differentiableOn_eq_dedekindZeta_sub F)
          (z + Complex.I * Classical.choose hex) +
        (NumberField.dedekindZeta_residue F : ℂ) /
          (z + Complex.I * Classical.choose hex - 1))
      (fun hnot ↦
        Classical.choose (exists_analyticOnNhd_eqOn_LSeries_unitaryHeckeCharacter hχ
          fun t ht ↦ hnot ⟨t, ht⟩)))

/-- Definitional unfolding of `fullUnitaryHeckeCont` at `χ = 1`. -/
theorem fullUnitaryHeckeCont_def (hχ : (1 : HeckeCharacter F).shift = 0) :
    fullUnitaryHeckeCont (1 : HeckeCharacter F) hχ =
      fun z ↦ Classical.choose (TauCeti.exists_differentiableOn_eq_dedekindZeta_sub F) z +
        (NumberField.dedekindZeta_residue F : ℂ) / (z - 1) := by
  simp [fullUnitaryHeckeCont]

/-- Partial unitary Hecke Rankin–Selberg polar kernel on `{χ : HeckeCharacter F // χ.shift = 0}`. -/
@[expose]
def unitaryHeckeRSKernel (S : Finset (HeightOneSpectrum (𝓞 F)))
    (τ π : {χ : HeckeCharacter F // χ.shift = 0}) (z : ℂ) : ℂ :=
  let hψ : (π.1 * (τ.1)⁻¹).shift = 0 := by
    rw [HeckeCharacter.shift_mul, HeckeCharacter.shift_inv, π.2, τ.2, neg_zero, add_zero]
  fullUnitaryHeckeCont (π.1 * (τ.1)⁻¹) hψ z *
    ∏ v ∈ S, (1 - (unitaryHeckeWeight (π.1 * (τ.1)⁻¹) hψ).1 v.asIdeal / (v.asIdeal.absNorm : ℂ) ^ z)

/-- Definitional unfolding of `unitaryHeckeRSKernel`. -/
theorem unitaryHeckeRSKernel_def (S : Finset (HeightOneSpectrum (𝓞 F)))
    (τ π : {χ : HeckeCharacter F // χ.shift = 0}) (z : ℂ) :
    unitaryHeckeRSKernel S τ π z =
      let hψ : (π.1 * (τ.1)⁻¹).shift = 0 := by
        rw [HeckeCharacter.shift_mul, HeckeCharacter.shift_inv, π.2, τ.2, neg_zero, add_zero]
      fullUnitaryHeckeCont (π.1 * (τ.1)⁻¹) hψ z *
        ∏ v ∈ S, (1 - (unitaryHeckeWeight (π.1 * (τ.1)⁻¹) hψ).1 v.asIdeal /
          (v.asIdeal.absNorm : ℂ) ^ z) :=
  rfl

private def finiteBadPrimeCorr (S : Finset (HeightOneSpectrum (𝓞 F)))
    (χ : HeckeCharacter F) (hχ : χ.shift = 0) (z : ℂ) : ℂ :=
  ∏ v ∈ S, (1 - (unitaryHeckeWeight χ hχ).1 v.asIdeal / (v.asIdeal.absNorm : ℂ) ^ z)

private lemma dedekindCut_nonneg_and_lt_one :
    0 ≤ (1 - 1 / (Module.finrank ℚ F : ℝ)) ∧ (1 - 1 / (Module.finrank ℚ F : ℝ)) < 1 := by
  have hge1 : (1 : ℝ) ≤ (Module.finrank ℚ F : ℝ) :=
    by exact_mod_cast (Nat.succ_le_of_lt Module.finrank_pos)
  have hpos : (0 : ℝ) < (Module.finrank ℚ F : ℝ) := lt_of_lt_of_le zero_lt_one hge1
  exact ⟨by linarith [div_le_one_of_le₀ hge1 hpos.le], by linarith [one_div_pos.mpr hpos]⟩

private lemma analyticAt_finiteBadPrimeCorr (S : Finset (HeightOneSpectrum (𝓞 F)))
    (χ : HeckeCharacter F) (hχ : χ.shift = 0) (z : ℂ) :
    AnalyticAt ℂ (finiteBadPrimeCorr S χ hχ) z := by
  classical
  have hdiff : Differentiable ℂ (finiteBadPrimeCorr S χ hχ) := by
    unfold finiteBadPrimeCorr
    refine Finset.induction_on S (differentiable_const 1) fun v T hv ih ↦ ?_
    simp_rw [Finset.prod_insert hv]
    have h0 : (v.asIdeal.absNorm : ℂ) ≠ 0 := v.natCast_absNorm_ne_zero
    exact ((differentiable_const 1).sub
      ((differentiable_const _).div (differentiable_id.const_cpow (Or.inl h0))
        fun _ ↦ Complex.cpow_ne_zero_iff.mpr (Or.inl h0))).mul ih
  exact (hdiff.differentiableOn (s := Set.univ)).analyticAt Filter.univ_mem

private lemma finiteBadPrimeCorr_ne_zero_of_re_pos (S : Finset (HeightOneSpectrum (𝓞 F)))
    (χ : HeckeCharacter F) (hχ : χ.shift = 0) {z : ℂ} (hz : 0 < z.re) :
    finiteBadPrimeCorr S χ hχ z ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun v _ h0 ↦ ?_
  have hnorm1 : ‖(unitaryHeckeWeight χ hχ).1 v.asIdeal / (v.asIdeal.absNorm : ℂ) ^ z‖ = 1 := by
    rw [(sub_eq_zero.mp h0).symm, norm_one]
  have hw_le1 : ‖(unitaryHeckeWeight χ hχ).1 v.asIdeal‖ ≤ 1 := by
    by_cases hbad : v ∈ (unitaryHeckeWeight χ hχ).1.badPrimes
    · rw [MultiplicativeIdealWeight.mem_badPrimes.mp hbad, norm_zero]
      exact zero_le_one
    · rw [(unitaryHeckeWeight χ hχ).2 v hbad]
  have hgt1 : 1 < ‖(v.asIdeal.absNorm : ℂ) ^ z‖ := v.one_lt_norm_absNorm_cpow hz
  have hlt1 : ‖(unitaryHeckeWeight χ hχ).1 v.asIdeal / (v.asIdeal.absNorm : ℂ) ^ z‖ < 1 := by
    rw [norm_div]
    exact (div_le_div_of_nonneg_right hw_le1 (by linarith)).trans_lt
      (div_lt_one (by linarith) |>.mpr hgt1)
  linarith

private lemma LSeries_unitaryHeckeWeight_normPow (t : ℝ) (z : ℂ) :
    LSeries (normCoeff F
        (unitaryHeckeWeight (HeckeCharacter.normPow F (Complex.I * t))
          (by simp)).1.toIdealArithmeticFunction) z =
      NumberField.dedekindZeta F (z + Complex.I * t) := by
  have hw : unitaryHeckeWeight (HeckeCharacter.normPow F (Complex.I * t)) (by simp) =
      UnitaryIdealWeight.normTwist (Complex.I * t) (by simp) (1 : UnitaryIdealWeight F) := by
    have hmul := unitaryHeckeWeight_mul_normPow (1 : HeckeCharacter F) HeckeCharacter.shift_one t
    rw [unitaryHeckeWeight_one] at hmul
    convert hmul using 2
    ext x
    simp
  rw [← UnitaryIdealWeight.toIdealArithmeticFunction_eq_val, hw,
    funext (UnitaryIdealWeight.normCoeff_normTwist (Complex.I * t) (by simp)
      (1 : UnitaryIdealWeight F)), LSeries.LSeries_mul_natCast_cpow_neg,
    UnitaryIdealWeight.toIdealArithmeticFunction_one,
    TauCeti.dedekindZeta_eq_LSeries_normCoeff_one]

private lemma summable_restrictAway_unitaryHeckeWeight (S : Finset (HeightOneSpectrum (𝓞 F)))
    (χ : HeckeCharacter F) (hχ : χ.shift = 0) {z : ℂ} (hz : 1 < z.re) :
    Summable (idealTerm F
      ((unitaryHeckeWeight χ hχ).1.restrictAway
        (S : Set (HeightOneSpectrum (𝓞 F))) S.finite_toSet).toIdealArithmeticFunction z) := by
  have hsum : Summable (idealTerm F (unitaryHeckeWeight χ hχ).1.toIdealArithmeticFunction z) := by
    have hs := summable_idealTerm_of_unitary_of_one_lt_re (unitaryHeckeWeight χ hχ) hz
    rwa [UnitaryIdealWeight.toIdealArithmeticFunction_eq_val] at hs
  have hd := EulerProductData.summable_idealTerm_restrictAway
    (EulerProductData.ofMultiplicativeIdealWeight (unitaryHeckeWeight χ hχ).1)
    (S : Set (HeightOneSpectrum (𝓞 F))) (by simpa using hsum)
  have hdata : EulerProductData.ofMultiplicativeIdealWeight
      ((unitaryHeckeWeight χ hχ).1.restrictAway (S : Set (HeightOneSpectrum (𝓞 F)))
        S.finite_toSet) =
      (EulerProductData.ofMultiplicativeIdealWeight (unitaryHeckeWeight χ hχ).1).restrictAway
        (S : Set (HeightOneSpectrum (𝓞 F))) := EulerProductData.ext fun _ ↦ by simp
  rw [← hdata] at hd
  simpa only [EulerProductData.toIdealArithmeticFunction_ofMultiplicativeIdealWeight] using hd

private lemma eqOn_fullUnitaryHeckeCont_mul_corr (S : Finset (HeightOneSpectrum (𝓞 F)))
    (χ : HeckeCharacter F) (hχ : χ.shift = 0) {z : ℂ} (hz : 1 < z.re) :
    fullUnitaryHeckeCont χ hχ z * finiteBadPrimeCorr S χ hχ z =
      LSeries (normCoeff F
        ((unitaryHeckeWeight χ hχ).1.restrictAway
          (S : Set (HeightOneSpectrum (𝓞 F))) S.finite_toSet).toIdealArithmeticFunction) z := by
  have hsum : Summable (idealTerm F (unitaryHeckeWeight χ hχ).1.toIdealArithmeticFunction z) := by
    have hs := summable_idealTerm_of_unitary_of_one_lt_re (unitaryHeckeWeight χ hχ) hz
    rwa [UnitaryIdealWeight.toIdealArithmeticFunction_eq_val] at hs
  rw [MultiplicativeIdealWeight.LSeries_restrictAway _ S hsum, finiteBadPrimeCorr]
  congr 1
  unfold fullUnitaryHeckeCont
  have hG_spec := Classical.choose_spec (TauCeti.exists_differentiableOn_eq_dedekindZeta_sub F)
  by_cases h1 : χ = 1
  · subst h1
    simp only [↓reduceIte]
    rw [hG_spec.2 z hz, sub_add_cancel, unitaryHeckeWeight_one,
      ← UnitaryIdealWeight.toIdealArithmeticFunction_eq_val,
      UnitaryIdealWeight.toIdealArithmeticFunction_one,
      TauCeti.dedekindZeta_eq_LSeries_normCoeff_one]
  · simp only [h1, ↓reduceIte]
    by_cases hex : ∃ t : ℝ, χ = HeckeCharacter.normPow F (Complex.I * t)
    · simp only [hex, ↓reduceDIte]
      obtain ⟨t₀, ht₀_def, ht₀⟩ :
          ∃ t₀ : ℝ, Classical.choose hex = t₀ ∧ χ = HeckeCharacter.normPow F (Complex.I * t₀) :=
        ⟨Classical.choose hex, rfl, Classical.choose_spec hex⟩
      rw [ht₀_def]
      clear ht₀_def hex h1 hsum
      subst ht₀
      rw [hG_spec.2 (z + Complex.I * t₀) (by simpa using hz), sub_add_cancel,
        LSeries_unitaryHeckeWeight_normPow t₀ z]
    · simp only [hex, ↓reduceDIte]
      have hf_spec := Classical.choose_spec
        (exists_analyticOnNhd_eqOn_LSeries_unitaryHeckeCharacter hχ fun t ht ↦ hex ⟨t, ht⟩)
      rw [hf_spec.2 hz, UnitaryIdealWeight.toIdealArithmeticFunction_eq_val]

private def shiftedZetaCont (t₀ : ℝ) (z : ℂ) : ℂ :=
  Classical.choose (TauCeti.exists_differentiableOn_eq_dedekindZeta_sub F)
    (z + Complex.I * (t₀ : ℂ)) +
  (NumberField.dedekindZeta_residue F : ℂ) / (z + Complex.I * (t₀ : ℂ) - 1)

private lemma shiftedZetaCont_props (t₀ : ℝ) :
    let σ₀ := 1 - 1 / (Module.finrank ℚ F : ℝ)
    (∀ z : ℂ, σ₀ < z.re → MeromorphicAt (shiftedZetaCont (F := F) t₀) z) ∧
      (∀ z : ℂ, σ₀ < z.re → z ∉ ({1 - Complex.I * (t₀ : ℂ)} : Finset ℂ) →
        AnalyticAt ℂ (shiftedZetaCont (F := F) t₀) z) ∧
      (t₀ = 0 → meromorphicOrderAt (shiftedZetaCont (F := F) t₀) 1 = (-1 : ℤ)) ∧
      (∀ x : ℝ, 1 ≤ x → ¬ (t₀ = 0 ∧ x = 1) →
        meromorphicOrderAt (shiftedZetaCont (F := F) t₀) (x : ℂ) = (0 : ℤ)) := by
  intro σ₀
  have hσ₀_bounds := dedekindCut_nonneg_and_lt_one (F := F)
  have hU_open : IsOpen {s : ℂ | σ₀ < s.re} := isOpen_lt continuous_const Complex.continuous_re
  let G := Classical.choose (TauCeti.exists_differentiableOn_eq_dedekindZeta_sub F)
  have hG := Classical.choose_spec (TauCeti.exists_differentiableOn_eq_dedekindZeta_sub F)
  have hG_an : ∀ z : ℂ, σ₀ < z.re → AnalyticAt ℂ (fun w ↦ G (w + Complex.I * (t₀ : ℂ))) z :=
    fun z hz ↦ by
      have hz_mem : z + Complex.I * (t₀ : ℂ) ∈ {s : ℂ | σ₀ < s.re} := by
        simpa only [Set.mem_ofPred_eq, Complex.add_re, Complex.mul_re, Complex.I_re, zero_mul,
          Complex.I_im, one_mul, Complex.ofReal_im, sub_zero, add_zero] using hz
      exact (hG.1.analyticAt (hU_open.mem_nhds hz_mem)).comp_of_eq
        (analyticAt_id.add analyticAt_const) (by simp)
  have han_away : ∀ z : ℂ, σ₀ < z.re → z + Complex.I * (t₀ : ℂ) - 1 ≠ 0 →
      AnalyticAt ℂ (shiftedZetaCont (F := F) t₀) z := fun z hz hne ↦
    (hG_an z hz).add (analyticAt_const.div
      ((analyticAt_id.add analyticAt_const).sub analyticAt_const) hne)
  refine ⟨fun z hz ↦ (hG_an z hz).meromorphicAt.add
      ((MeromorphicAt.const _ z).div
        (((MeromorphicAt.id z).add (MeromorphicAt.const _ z)).sub (MeromorphicAt.const 1 z))),
    fun z hz hzP ↦ han_away z hz
      (fun h0 ↦ hzP (Finset.mem_singleton.mpr (by linear_combination h0))),
    fun ht₀ ↦ ?_, fun x hx hnot ↦ ?_⟩
  · subst ht₀
    have hfn : shiftedZetaCont (F := F) 0 =
        fun z ↦ G z + (NumberField.dedekindZeta_residue F : ℂ) / (z - 1) :=
      funext fun _ ↦ by
        dsimp only [shiftedZetaCont, G]
        simp
    rw [hfn]
    let H : ℂ → ℂ := fun z ↦ (z - 1) * G z + (NumberField.dedekindZeta_residue F : ℂ)
    have h1_mem : (1 : ℂ) ∈ {s : ℂ | σ₀ < s.re} := by
      simpa only [Set.mem_ofPred_eq, Complex.one_re] using hσ₀_bounds.2
    have hH_an : AnalyticAt ℂ H 1 :=
      ((analyticAt_id.sub analyticAt_const).mul (hG.1.analyticAt (hU_open.mem_nhds h1_mem))).add
        analyticAt_const
    have hev : (fun z ↦ G z + (NumberField.dedekindZeta_residue F : ℂ) / (z - 1)) =ᶠ[𝓝[≠] (1 : ℂ)]
        (H * (fun z : ℂ ↦ z - 1)⁻¹) := by
      filter_upwards [self_mem_nhdsWithin] with z hz_ne
      dsimp only [H, Pi.mul_apply, Pi.inv_apply]
      field_simp [sub_ne_zero.mpr hz_ne]
    have hsub_mero : MeromorphicAt (fun z : ℂ ↦ z - 1) 1 :=
      (analyticAt_id.sub (analyticAt_const (v := (1 : ℂ)))).meromorphicAt
    have hρ_ne : (NumberField.dedekindZeta_residue F : ℂ) ≠ 0 :=
      by exact_mod_cast (NumberField.dedekindZeta_residue_pos F).ne'
    rw [meromorphicOrderAt_congr hev, meromorphicOrderAt_mul hH_an.meromorphicAt hsub_mero.inv,
      meromorphicOrderAt_eq_zero_of_analyticAt_ne_zero hH_an (by simpa [H] using hρ_ne),
      meromorphicOrderAt_inv, meromorphicOrderAt_id_sub_const]
    rfl
  · have hne_pole : (x : ℂ) + Complex.I * (t₀ : ℂ) - 1 ≠ 0 := fun h0 ↦ by
      have hre := congrArg Complex.re h0
      simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero,
        add_zero, Complex.one_re, Complex.zero_re] at hre
      exact hnot ⟨by simpa using congrArg Complex.im h0, by linarith⟩
    refine meromorphicOrderAt_eq_zero_of_analyticAt_ne_zero
      (han_away (x : ℂ) (lt_of_lt_of_le hσ₀_bounds.2 (by simpa only [Complex.ofReal_re] using hx))
        hne_pole) ?_
    dsimp only [shiftedZetaCont]
    rcases lt_or_eq_of_le hx with hx_gt | rfl
    · have hx_re : 1 < ((x : ℂ) + Complex.I * (t₀ : ℂ)).re := by simpa using hx_gt
      rw [hG.2 _ hx_re, sub_add_cancel]
      exact TauCeti.dedekindZeta_ne_zero_of_one_lt_re hx_re
    · let T : ℂ → ℂ := fun w ↦ G w + (NumberField.dedekindZeta_residue F : ℂ) / (w - 1)
      have hw_re : (((1 : ℝ) : ℂ) + Complex.I * (t₀ : ℂ)).re = 1 := by simp
      have hw_mem : ((1 : ℝ) : ℂ) + Complex.I * (t₀ : ℂ) ∈ {s : ℂ | σ₀ < s.re} := by
        simpa only [Set.mem_ofPred_eq, hw_re] using hσ₀_bounds.2
      exact TauCeti.ne_zero_of_eqOn_dedekindZeta (f := T) hw_re
        (fun h ↦ hne_pole (sub_eq_zero.mpr h))
        (((hG.1.analyticAt (hU_open.mem_nhds hw_mem)).differentiableAt).add
          ((differentiableAt_const _).div
            (differentiableAt_id.sub (differentiableAt_const 1)) hne_pole))
        fun w hw ↦ by
          dsimp only [T, G]
          rw [hG.2 w hw, sub_add_cancel]

private lemma fullUnitaryHeckeCont_props (χ : HeckeCharacter F) (hχ : χ.shift = 0) :
    let σ₀ := 1 - 1 / (Module.finrank ℚ F : ℝ)
    (∀ z : ℂ, σ₀ < z.re → MeromorphicAt (fullUnitaryHeckeCont χ hχ) z) ∧
      (∃ P : Finset ℂ, ∀ z : ℂ, σ₀ < z.re → z ∉ P → AnalyticAt ℂ (fullUnitaryHeckeCont χ hχ) z) ∧
      (χ = 1 → meromorphicOrderAt (fullUnitaryHeckeCont χ hχ) 1 = (-1 : ℤ)) ∧
      (∀ x : ℝ, 1 ≤ x → ¬ (χ = 1 ∧ x = 1) →
        meromorphicOrderAt (fullUnitaryHeckeCont χ hχ) (x : ℂ) = (0 : ℤ)) := by
  intro σ₀
  by_cases h1 : χ = 1
  · subst h1
    rw [show fullUnitaryHeckeCont (1 : HeckeCharacter F) hχ = shiftedZetaCont (F := F) 0 from
      funext fun _ ↦ by simp [fullUnitaryHeckeCont_def, shiftedZetaCont]]
    obtain ⟨hm, ha, hp, hz⟩ := shiftedZetaCont_props (F := F) 0
    exact ⟨hm, ⟨{1 - Complex.I * (0 : ℂ)}, ha⟩, fun _ ↦ hp rfl,
      fun x hx hnot ↦ hz x hx fun h ↦ hnot ⟨rfl, h.2⟩⟩
  · by_cases hex : ∃ t : ℝ, χ = HeckeCharacter.normPow F (Complex.I * t)
    · let t₀ := Classical.choose hex
      have ht₀ : χ = HeckeCharacter.normPow F (Complex.I * t₀) := Classical.choose_spec hex
      have ht₀_ne : t₀ ≠ 0 := fun h0 ↦ h1 (by
        rw [ht₀, h0, Complex.ofReal_zero, mul_zero, HeckeCharacter.normPow_zero])
      rw [show fullUnitaryHeckeCont χ hχ = shiftedZetaCont (F := F) t₀ from
        funext fun _ ↦ by simp [fullUnitaryHeckeCont, h1, hex, t₀, shiftedZetaCont]]
      obtain ⟨hm, ha, _, hz⟩ := shiftedZetaCont_props (F := F) t₀
      exact ⟨hm, ⟨{1 - Complex.I * (t₀ : ℂ)}, ha⟩, fun hc ↦ absurd hc h1,
        fun x hx _ ↦ hz x hx fun h ↦ ht₀_ne h.1⟩
    · have hnt : ∀ t : ℝ, χ ≠ HeckeCharacter.normPow F (Complex.I * t) := fun t ht ↦ hex ⟨t, ht⟩
      rw [show fullUnitaryHeckeCont χ hχ =
          Classical.choose (exists_analyticOnNhd_eqOn_LSeries_unitaryHeckeCharacter hχ hnt) from
        funext fun _ ↦ by simp [fullUnitaryHeckeCont, h1, hex]]
      have hf := Classical.choose_spec
        (exists_analyticOnNhd_eqOn_LSeries_unitaryHeckeCharacter hχ hnt)
      have hσ₀_nn := (dedekindCut_nonneg_and_lt_one (F := F)).1
      refine ⟨fun z hz ↦ (hf.1 z (lt_of_le_of_lt hσ₀_nn hz)).meromorphicAt,
        ⟨∅, fun z hz _ ↦ hf.1 z (lt_of_le_of_lt hσ₀_nn hz)⟩,
        fun hc ↦ absurd hc h1, fun x hx _ ↦ ?_⟩
      have hx_pos : 0 < (x : ℂ).re := by
        simpa only [Complex.ofReal_re] using lt_of_lt_of_le zero_lt_one hx
      exact meromorphicOrderAt_eq_zero_of_analyticAt_ne_zero (hf.1 (x : ℂ) hx_pos)
        (unitaryHeckeLFunction_ne_zero_of_one_le_re hχ hnt hf.1 hf.2
          (by simpa only [Set.mem_ofPred_eq, Complex.ofReal_re] using hx))

/-- **Number-Field Unitary Hecke Rankin–Selberg Kernel Producer**. -/
theorem isHalfPlaneRealShiftKernel_unitaryHeckeRSKernel
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    IsHalfPlaneRealShiftKernel (1 - 1 / (Module.finrank ℚ F : ℝ))
      (Eq : {χ : HeckeCharacter F // χ.shift = 0} → {χ : HeckeCharacter F // χ.shift = 0} → Prop)
      (unitaryHeckeRSKernel S) := by
  have hσ₀_bounds := dedekindCut_nonneg_and_lt_one (F := F)
  have hshift_zero : ∀ τ π : {χ : HeckeCharacter F // χ.shift = 0},
      (π.1 * (τ.1)⁻¹).shift = 0 := fun τ π ↦ by
    rw [HeckeCharacter.shift_mul, HeckeCharacter.shift_inv, π.2, τ.2, neg_zero, add_zero]
  have hord_eq : ∀ (τ π : {χ : HeckeCharacter F // χ.shift = 0}) (w : ℂ),
      0 < w.re → 1 - 1 / (Module.finrank ℚ F : ℝ) < w.re →
      meromorphicOrderAt (unitaryHeckeRSKernel S τ π) w =
        meromorphicOrderAt (fullUnitaryHeckeCont (π.1 * (τ.1)⁻¹) (hshift_zero τ π)) w :=
    fun τ π w hw_pos hw_σ₀ ↦ by
      let hψ := hshift_zero τ π
      obtain ⟨hmero, _, _, _⟩ := fullUnitaryHeckeCont_props (π.1 * (τ.1)⁻¹) hψ
      have hcorr_an := analyticAt_finiteBadPrimeCorr S _ hψ w
      rw [show unitaryHeckeRSKernel S τ π = fullUnitaryHeckeCont _ hψ * finiteBadPrimeCorr S _ hψ
          from funext fun _ ↦ rfl, meromorphicOrderAt_mul (hmero w hw_σ₀) hcorr_an.meromorphicAt,
        meromorphicOrderAt_eq_zero_of_analyticAt_ne_zero hcorr_an
          (finiteBadPrimeCorr_ne_zero_of_re_pos S _ hψ hw_pos), WithTop.coe_zero, add_zero]
  refine ⟨fun τ π z hz ↦ ?_, fun τ π ↦ ?_, fun τ π hτπ ↦ ?_, fun τ π x hx hnot ↦ ?_,
    fun τ π ↦ ⟨1, fun z hz ↦ ?_⟩⟩
  · obtain ⟨hmero, _, _, _⟩ := fullUnitaryHeckeCont_props (π.1 * (τ.1)⁻¹) (hshift_zero τ π)
    exact (hmero z hz).mul (analyticAt_finiteBadPrimeCorr S _ _ z).meromorphicAt
  · obtain ⟨_, ⟨P, hP⟩, _, _⟩ := fullUnitaryHeckeCont_props (π.1 * (τ.1)⁻¹) (hshift_zero τ π)
    exact ⟨P, fun z hz hzP ↦ (hP z hz hzP).mul (analyticAt_finiteBadPrimeCorr S _ _ z)⟩
  · subst hτπ
    rw [hord_eq τ τ 1 (by norm_num) (by simpa only [Complex.one_re] using hσ₀_bounds.2)]
    exact (fullUnitaryHeckeCont_props (τ.1 * (τ.1)⁻¹) (hshift_zero τ τ)).2.2.1 (mul_inv_cancel τ.1)
  · have hx_pos : 0 < (x : ℂ).re := by
      simpa only [Complex.ofReal_re] using lt_of_lt_of_le zero_lt_one hx
    rw [hord_eq τ π (x : ℂ) hx_pos
      (lt_of_lt_of_le hσ₀_bounds.2 (by simpa only [Complex.ofReal_re] using hx))]
    exact (fullUnitaryHeckeCont_props (π.1 * (τ.1)⁻¹) (hshift_zero τ π)).2.2.2 x hx
      fun ⟨hψ1, hx1⟩ ↦ hnot ⟨Subtype.ext (mul_inv_eq_one.mp hψ1).symm, hx1⟩
  · let hψ := hshift_zero τ π
    change fullUnitaryHeckeCont (π.1 * (τ.1)⁻¹) hψ z *
      finiteBadPrimeCorr S (π.1 * (τ.1)⁻¹) hψ z ≠ 0
    rw [eqOn_fullUnitaryHeckeCont_mul_corr S _ hψ hz]
    exact MultiplicativeIdealWeight.LSeries_ne_zero_of_summable_idealTerm _
      (summable_restrictAway_unitaryHeckeWeight S _ hψ hz)

private lemma star_eq_inv_of_norm_eq_one {u : ℂ} (hu : ‖u‖ = 1) : star u = u⁻¹ := by
  have hu_ne : u ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at hu
    norm_num at hu
  have hmul : u * star u = 1 := by
    change u * (starRingEnd ℂ) u = 1
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu, one_pow, Complex.ofReal_one]
  exact mul_left_cancel₀ hu_ne (hmul.trans (mul_inv_cancel₀ hu_ne).symm)

/-- Agreement of `unitaryHeckeRSKernel S' τ π` with the partial `LSeries` on `{1 < z.re}`. -/
theorem eqOn_unitaryHeckeRSKernel_partialRankinSelberg
    (S' : Finset (HeightOneSpectrum (𝓞 F)))
    (τ π : {χ : HeckeCharacter F // χ.shift = 0})
    (hτ_cond : (finiteConductorModulus τ.1).support ⊆ S')
    (hπ_cond : (finiteConductorModulus π.1).support ⊆ S') :
    Set.EqOn (unitaryHeckeRSKernel S' τ π)
      (LSeries (normCoeff F
        (partialRankinSelbergIdealCoeff S'
          (fun v (_ : Fin 1) ↦ (unitaryHeckeWeight π.1 π.2).1 v.asIdeal)
          (fun v (_ : Fin 1) ↦ (unitaryHeckeWeight τ.1 τ.2).1 v.asIdeal))))
      {z : ℂ | 1 < z.re} := by
  intro z hz
  let ψ := π.1 * (τ.1)⁻¹
  let hψ : ψ.shift = 0 := by
    rw [HeckeCharacter.shift_mul, HeckeCharacter.shift_inv, π.2, τ.2, neg_zero, add_zero]
  change fullUnitaryHeckeCont ψ hψ z * finiteBadPrimeCorr S' ψ hψ z = _
  rw [eqOn_fullUnitaryHeckeCont_mul_corr S' ψ hψ hz]
  let W := (unitaryHeckeWeight ψ hψ).1.restrictAway (S' : Set (HeightOneSpectrum (𝓞 F)))
    S'.finite_toSet
  have hprod_W := MultiplicativeIdealWeight.hasProd_eulerFactor W
    (summable_restrictAway_unitaryHeckeWeight S' ψ hψ hz)
  have hbnd : ∀ (χ : {χ : HeckeCharacter F // χ.shift = 0}),
      (finiteConductorModulus χ.1).support ⊆ S' → ∀ v ∉ S', ∀ _ : Fin 1,
      ‖(unitaryHeckeWeight χ.1 χ.2).1 v.asIdeal‖ ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ (0 : ℝ) :=
    fun χ hcond v hv _ ↦ by
      rw [Real.rpow_zero, (unitaryHeckeWeight χ.1 χ.2).2 v (by
        rw [badPrimes_unitaryHeckeWeight]
        exact fun hm ↦ hv (hcond hm))]
  refine hprod_W.unique ((hasProd_partialRankinSelberg_localEulerFactor S'
    (hbnd π hπ_cond) (hbnd τ hτ_cond) (by simpa using hz)).congr_fun fun v ↦ ?_)
  by_cases hv : v ∈ S'
  · have hnot : ¬ Ideal.IsPrimeTo v.asIdeal (S' : Set (HeightOneSpectrum (𝓞 F))) :=
      fun hp ↦ (Ideal.isPrimeTo_asIdeal_iff.mp hp) hv
    simp [hv, W, MultiplicativeIdealWeight.restrictAway_apply, hnot]
  · have hWv : W v.asIdeal = (unitaryHeckeWeight ψ hψ).1 v.asIdeal := by
      simp [W, MultiplicativeIdealWeight.restrictAway_apply, Ideal.isPrimeTo_asIdeal_iff.mpr hv]
    have hndvd_π : ¬ v.asIdeal ∣ π.1.finiteConductor :=
      fun hd ↦ hv (hπ_cond ((mem_support_finiteConductorModulus_iff π.1 v).mpr hd))
    have hndvd_τ : ¬ v.asIdeal ∣ τ.1.finiteConductor :=
      fun hd ↦ hv (hτ_cond ((mem_support_finiteConductorModulus_iff τ.1 v).mpr hd))
    have hndvd_ψ : ¬ v.asIdeal ∣ ψ.finiteConductor := by
      rw [HeckeCharacter.dvd_finiteConductor_iff] at hndvd_π hndvd_τ ⊢
      push Not at hndvd_π hndvd_τ ⊢
      rw [HeckeCharacter.conductorExponent_eq_zero_iff] at hndvd_π hndvd_τ ⊢
      intro u hu
      have h1 : (ψ * τ.1).finiteComponent v u = 1 :=
        (inv_mul_cancel_right π.1 τ.1).symm ▸ hndvd_π u hu
      rwa [HeckeCharacter.finiteComponent_mul, ContinuousMonoidHom.mul_apply, hndvd_τ u hu,
        mul_one] at h1
    obtain ⟨ϖ, hϖ⟩ := TauCeti.exists_isUniformizer (v.adicCompletion F)
    have hϖ_val := v.isUniformizer_iff_valued_eq_exp_neg_one.mp hϖ
    have hnorm_τ : ‖(τ.1.finiteComponent v ϖ : ℂ)‖ = 1 := by
      rw [HeckeCharacter.finiteComponent_apply, HeckeCharacter.norm_apply_eq_rpow_shift, τ.2,
        Real.rpow_zero]
    have hmul_val : (unitaryHeckeWeight ψ hψ).1 v.asIdeal =
        (unitaryHeckeWeight π.1 π.2).1 v.asIdeal *
          star ((unitaryHeckeWeight τ.1 τ.2).1 v.asIdeal) := by
      rw [val_unitaryHeckeWeight, val_unitaryHeckeWeight, val_unitaryHeckeWeight,
        heckeMultiplicativeWeight_apply_prime ψ hndvd_ψ ϖ hϖ_val,
        heckeMultiplicativeWeight_apply_prime π.1 hndvd_π ϖ hϖ_val,
        heckeMultiplicativeWeight_apply_prime τ.1 hndvd_τ ϖ hϖ_val,
        star_eq_inv_of_norm_eq_one hnorm_τ]
      have hcomp_mul : (ψ.finiteComponent v ϖ : ℂ) * (τ.1.finiteComponent v ϖ : ℂ) =
          (π.1.finiteComponent v ϖ : ℂ) := by
        rw [← Units.val_mul, ← ContinuousMonoidHom.mul_apply, ← HeckeCharacter.finiteComponent_mul,
          inv_mul_cancel_right]
      rw [← hcomp_mul, mul_assoc, mul_inv_cancel₀ (Units.ne_zero _), mul_one]
    have hmem : v ∈ (S' : Set (HeightOneSpectrum (𝓞 F)))ᶜ := by simp [hv]
    simp only [Set.mulIndicator_of_mem hmem, ResidueCriterion.localEulerFactor_apply,
      Fin.prod_univ_one, hWv, hmul_val, Complex.ofReal_natCast, Complex.cpow_neg, div_eq_mul_inv]

/-- **Unconditional Number-Field Hecke-Character Isobaric Strong Multiplicity One**. -/
theorem heckeCharacter_isobaric_multiplicity_one_outside
    {r₁ r₂ : ℕ} {ω₁ : Fin r₁ → HeckeCharacter F} {ω₂ : Fin r₂ → HeckeCharacter F}
    (hω₁ : ∀ i : Fin r₁, (ω₁ i).shift = 0) (hω₂ : ∀ j : Fin r₂, (ω₂ j).shift = 0)
    (σ₁ : Fin r₁ → ℝ) (σ₂ : Fin r₂ → ℝ) (S : Finset (HeightOneSpectrum (𝓞 F)))
    (heq : ∀ v ∉ S,
      (∏ i : Fin r₁, (1 - Polynomial.C (((Ideal.absNorm v.asIdeal : ℂ) ^ (-(σ₁ i : ℂ))) *
          (unitaryHeckeWeight (ω₁ i) (hω₁ i)).1 v.asIdeal) * Polynomial.X)) =
      (∏ j : Fin r₂, (1 - Polynomial.C (((Ideal.absNorm v.asIdeal : ℂ) ^ (-(σ₂ j : ℂ))) *
          (unitaryHeckeWeight (ω₂ j) (hω₂ j)).1 v.asIdeal) * Polynomial.X))) :
    ∃ e : Fin r₁ ≃ Fin r₂,
      (∀ i : Fin r₁, σ₁ i = σ₂ (e i)) ∧ ∀ i : Fin r₁, ω₁ i = ω₂ (e i) := by
  classical
  let S' : Finset (HeightOneSpectrum (𝓞 F)) :=
    S ∪ (Finset.univ.biUnion fun i : Fin r₁ ↦ (finiteConductorModulus (ω₁ i)).support) ∪
      (Finset.univ.biUnion fun j : Fin r₂ ↦ (finiteConductorModulus (ω₂ j)).support)
  have hSS' : S ⊆ S' := Finset.subset_union_left.trans Finset.subset_union_left
  let RepS := {χ : HeckeCharacter F // χ.shift = 0 ∧ (finiteConductorModulus χ).support ⊆ S'}
  let u₁ : Fin r₁ → RepS := fun i ↦ ⟨ω₁ i, hω₁ i, fun v hv ↦
    Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hv⟩))⟩
  let u₂ : Fin r₂ → RepS := fun j ↦ ⟨ω₂ j, hω₂ j, fun v hv ↦
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hv⟩)⟩
  let L_sub : RepS → RepS → ℂ → ℂ := fun τ π ↦ unitaryHeckeRSKernel S' ⟨τ.1, τ.2.1⟩ ⟨π.1, π.2.1⟩
  have hK_full := isHalfPlaneRealShiftKernel_unitaryHeckeRSKernel (F := F) S'
  have hK_sub : IsHalfPlaneRealShiftKernel (1 - 1 / (Module.finrank ℚ F : ℝ))
      (Eq : RepS → RepS → Prop) L_sub :=
    ⟨fun τ π z hz ↦ hK_full.1 _ _ z hz, fun τ π ↦ hK_full.2.1 _ _,
      fun τ π hτπ ↦ hτπ ▸ hK_full.2.2.1 _ _ rfl,
      fun τ π x hx hnot ↦ hK_full.2.2.2.1 _ _ x hx fun ⟨h_eq, hx1⟩ ↦
        hnot ⟨Subtype.ext (Subtype.mk.inj h_eq), hx1⟩,
      fun τ π ↦ hK_full.2.2.2.2 _ _⟩
  let αu : RepS → HeightOneSpectrum (𝓞 F) → Fin 1 → ℂˣ := fun χ v _ ↦
    if hv : v ∈ (unitaryHeckeWeight χ.1 χ.2.1).1.badPrimes then 1
    else Units.mk0 ((unitaryHeckeWeight χ.1 χ.2.1).1 v.asIdeal) fun h0 ↦ by
      have hn := (unitaryHeckeWeight χ.1 χ.2.1).2 v hv
      rw [h0, norm_zero] at hn
      norm_num at hn
  have hαu_val : ∀ (χ : RepS), ∀ v ∉ S', ∀ k : Fin 1,
      (αu χ v k : ℂ) = (unitaryHeckeWeight χ.1 χ.2.1).1 v.asIdeal := fun χ v hv _ ↦ by
    have hv_not : v ∉ (unitaryHeckeWeight χ.1 χ.2.1).1.badPrimes := by
      rw [badPrimes_unitaryHeckeWeight]
      exact fun hm ↦ hv (χ.2.2 hm)
    simp only [αu, hv_not, ↓reduceDIte, Units.val_mk0]
  have hαu_bnd : ∀ (χ : RepS), ∀ v ∉ S', ∀ k : Fin 1,
      ‖(αu χ v k : ℂ)‖ ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ (0 : ℝ) := fun χ v hv k ↦ by
    rw [Real.rpow_zero, hαu_val χ v hv k, (unitaryHeckeWeight χ.1 χ.2.1).2 v (by
      rw [badPrimes_unitaryHeckeWeight]
      exact fun hm ↦ hv (χ.2.2 hm))]
  have heq' : ∀ v ∉ S',
      (∏ i : Fin r₁, unramifiedSatakeInvPoly (fun k : Fin 1 ↦
        ((Ideal.absNorm v.asIdeal : ℂ) ^ (-(σ₁ i : ℂ))) * (αu (u₁ i) v k : ℂ))) =
      (∏ j : Fin r₂, unramifiedSatakeInvPoly (fun k : Fin 1 ↦
        ((Ideal.absNorm v.asIdeal : ℂ) ^ (-(σ₂ j : ℂ))) * (αu (u₂ j) v k : ℂ))) := fun v hv' ↦ by
    have hside : ∀ {r : ℕ} (u : Fin r → RepS) (σ : Fin r → ℝ),
        (∏ i : Fin r, unramifiedSatakeInvPoly (fun k : Fin 1 ↦
          ((Ideal.absNorm v.asIdeal : ℂ) ^ (-(σ i : ℂ))) * (αu (u i) v k : ℂ))) =
        ∏ i : Fin r, (1 - Polynomial.C (((Ideal.absNorm v.asIdeal : ℂ) ^ (-(σ i : ℂ))) *
          (unitaryHeckeWeight (u i).1 (u i).2.1).1 v.asIdeal) * Polynomial.X) := fun u σ ↦
      Finset.prod_congr rfl fun i _ ↦ by
        rw [unramifiedSatakeInvPoly_def, Fin.prod_univ_one, hαu_val (u i) v hv' 0]
    rw [hside u₁ σ₁, hside u₂ σ₂]
    exact heq v fun hm ↦ hv' (hSS' hm)
  have hrhp : ∀ τ : RepS, ∃ M : ℝ,
      Set.EqOn (fun z : ℂ ↦ ∏ i : Fin r₁, L_sub τ (u₁ i) (z + (σ₁ i : ℂ)))
        (fun z : ℂ ↦ ∏ j : Fin r₂, L_sub τ (u₂ j) (z + (σ₂ j : ℂ))) {z : ℂ | M < z.re} := by
    intro τ
    obtain ⟨M_prod, hM_prod⟩ := shiftedProduct_LSeries_eq_of_isobaricSatake_eq_outside
      (shifts₁ := fun i ↦ (σ₁ i : ℂ)) (shifts₂ := fun j ↦ (σ₂ j : ℂ)) (Finset.Subset.refl S')
      (fun i ↦ hαu_bnd (u₁ i)) (fun j ↦ hαu_bnd (u₂ j)) (hαu_bnd τ) heq' 0
    let B : ℝ := 2 + (∑ i : Fin r₁, |σ₁ i|) + (∑ j : Fin r₂, |σ₂ j|)
    refine ⟨max M_prod B, fun z hz ↦ ?_⟩
    change max M_prod B < z.re at hz
    have hz_B : B < z.re := lt_of_le_of_lt (le_max_right _ _) hz
    have h_coeff : ∀ ρ₁ ρ₂ : RepS,
        partialRankinSelbergIdealCoeff S'
          (fun v m ↦ (αu ρ₁ v m : ℂ)) (fun v l ↦ (αu ρ₂ v l : ℂ)) =
        partialRankinSelbergIdealCoeff S'
          (fun v (_ : Fin 1) ↦ (unitaryHeckeWeight ρ₁.1 ρ₁.2.1).1 v.asIdeal)
          (fun v (_ : Fin 1) ↦ (unitaryHeckeWeight ρ₂.1 ρ₂.2.1).1 v.asIdeal) :=
      fun ρ₁ ρ₂ ↦ funext fun I ↦ by
        have h_ind : ∀ ρ : RepS,
            (S' : Set (HeightOneSpectrum (𝓞 F)))ᶜ.indicator (fun v k ↦ (αu ρ v k : ℂ)) =
            (S' : Set (HeightOneSpectrum (𝓞 F)))ᶜ.indicator
              (fun v (_ : Fin 1) ↦ (unitaryHeckeWeight ρ.1 ρ.2.1).1 v.asIdeal) :=
          fun ρ ↦ Set.indicator_congr fun v hv ↦ funext (hαu_val ρ v (by simpa using hv))
        rw [partialRankinSelbergIdealCoeff_apply, partialRankinSelbergIdealCoeff_apply,
          h_ind ρ₁, h_ind ρ₂]
    have hside : ∀ {r : ℕ} (u : Fin r → RepS) (σ : Fin r → ℝ),
        (∑ k : Fin r, |σ k|) ≤ (∑ i : Fin r₁, |σ₁ i|) + (∑ j : Fin r₂, |σ₂ j|) →
        (∏ k : Fin r, L_sub τ (u k) (z + (σ k : ℂ))) =
        ∏ k : Fin r, LSeries (normCoeff F
          (partialRankinSelbergIdealCoeff S'
            (fun v m ↦ (αu (u k) v m : ℂ)) (fun v l ↦ (αu τ v l : ℂ)))) (z + 0 + (σ k : ℂ)) :=
      fun u σ hsum_le ↦ Finset.prod_congr rfl fun k _ ↦ by
        have hk := Finset.single_le_sum (f := fun k' ↦ |σ k'|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ k)
        rw [add_zero, h_coeff (u k) τ]
        exact eqOn_unitaryHeckeRSKernel_partialRankinSelberg S' ⟨τ.1, τ.2.1⟩
          ⟨(u k).1, (u k).2.1⟩ τ.2.2 (u k).2.2 (by
            simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.ofReal_re]
            dsimp only [B] at hz_B
            linarith [neg_abs_le (σ k)])
    dsimp only
    rw [hside u₁ σ₁ (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)),
      hside u₂ σ₂ (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))]
    exact hM_prod z (lt_of_le_of_lt (le_max_left _ _) hz)
  obtain ⟨e, he⟩ := exists_equiv_of_halfPlaneRealShift_eqOn_rightHalfPlane
    (dedekindCut_nonneg_and_lt_one (F := F)).2 ⟨Eq.refl, Eq.symm, Eq.trans⟩ hK_sub
    (fun _ _ _ h ↦ h ▸ ⟨0, fun _ _ ↦ rfl⟩) hrhp
  exact ⟨e, fun i ↦ (he i).2, fun i ↦ congrArg Subtype.val (he i).1⟩

private lemma unramifiedSatakeInvPoly_of_rank_one_satake {m : ℕ} (hm : m = 1) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ω : HeckeCharacter F} (hω : ω.shift = 0)
    {π : ContRepresentation ℂ (GL (Fin m) (AdeleRing (𝓞 F) F)) H}
    (hz : ∀ (z : IdeleGroup (𝓞 F) F) (x : H),
      π (Matrix.GeneralLinearGroup.scalar (Fin m) z) x = (ω (QuotientGroup.mk z) : ℂ) • x)
    (σ : ℝ) {v : HeightOneSpectrum (𝓞 F)} {α : Fin m → ℂˣ}
    (hα : HasUnramifiedSatakeParameter π v α) :
    unramifiedSatakeInvPoly (fun k ↦ ((Ideal.absNorm v.asIdeal : ℂ) ^ (-(σ : ℂ))) * (α k : ℂ)) =
      (1 - Polynomial.C (((Ideal.absNorm v.asIdeal : ℂ) ^ (-(σ : ℂ))) *
        (unitaryHeckeWeight ω hω).1 v.asIdeal) * Polynomial.X) := by
  subst hm
  have hdet := prod_satake_eq_unitaryHeckeWeight_of_rank_one rfl hω hz hα
  rw [Fin.prod_univ_one] at hdet
  rw [unramifiedSatakeInvPoly_def, Fin.prod_univ_one, hdet]

private lemma castIntertwined_heckeCharContRep_of_rank_one
    (castEquiv : ∀ {a b : ℕ}, a = b →
      GL (Fin a) (AdeleRing (𝓞 F) F) ≃* GL (Fin b) (AdeleRing (𝓞 F) F))
    (hcast_rfl : ∀ n : ℕ,
      castEquiv (rfl : n = n) = MulEquiv.refl (GL (Fin n) (AdeleRing (𝓞 F) F)))
    {m : ℕ} (hm : m = 1) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ω : HeckeCharacter F} {π : ContRepresentation ℂ (GL (Fin m) (AdeleRing (𝓞 F) F)) H}
    (hirr : TopologicalGroup.IsTopologicallyIrreducible π)
    (hz : ∀ (z : IdeleGroup (𝓞 F) F) (x : H),
      π (Matrix.GeneralLinearGroup.scalar (Fin m) z) x = (ω (QuotientGroup.mk z) : ℂ) • x) :
    CastIntertwined castEquiv (heckeCharContRep ω) π := by
  subst hm
  obtain ⟨E⟩ := nonempty_heckeCharContRep_equiv_of_rank_one hirr hz
  refine ⟨rfl, ?_⟩
  dsimp only
  rw [hcast_rfl 1, show ContRepresentation.ofMonoidHom
    (π.toMonoidHom.comp (MulEquiv.refl (GL (Fin 1) (AdeleRing (𝓞 F) F))).toMonoidHom) = π by
    cases π
    rfl]
  exact ⟨E⟩

/-- **Unconditional Arbitrary-Hilbert Rank-One Isobaric Strong Multiplicity One**. -/
theorem exists_equiv_of_rank_one_isobaricSatakeInvPoly_eq_outside
    (castEquiv : ∀ {a b : ℕ}, a = b →
      GL (Fin a) (AdeleRing (𝓞 F) F) ≃* GL (Fin b) (AdeleRing (𝓞 F) F))
    (hcast_rfl : ∀ n : ℕ,
      castEquiv (rfl : n = n) = MulEquiv.refl (GL (Fin n) (AdeleRing (𝓞 F) F)))
    {r₁ r₂ : ℕ} {n₁ : Fin r₁ → ℕ} {n₂ : Fin r₂ → ℕ}
    (hn₁ : ∀ i : Fin r₁, n₁ i = 1) (hn₂ : ∀ j : Fin r₂, n₂ j = 1)
    {H₁ : Fin r₁ → Type*} {H₂ : Fin r₂ → Type*}
    [∀ i, NormedAddCommGroup (H₁ i)] [∀ i, InnerProductSpace ℂ (H₁ i)]
    [∀ j, NormedAddCommGroup (H₂ j)] [∀ j, InnerProductSpace ℂ (H₂ j)]
    {ω₁ : Fin r₁ → HeckeCharacter F} {ω₂ : Fin r₂ → HeckeCharacter F}
    (hω₁ : ∀ i : Fin r₁, (ω₁ i).shift = 0) (hω₂ : ∀ j : Fin r₂, (ω₂ j).shift = 0)
    {π₁ : ∀ i : Fin r₁, ContRepresentation ℂ (GL (Fin (n₁ i)) (AdeleRing (𝓞 F) F)) (H₁ i)}
    {π₂ : ∀ j : Fin r₂, ContRepresentation ℂ (GL (Fin (n₂ j)) (AdeleRing (𝓞 F) F)) (H₂ j)}
    (hirr₁ : ∀ i : Fin r₁, TopologicalGroup.IsTopologicallyIrreducible (π₁ i))
    (hirr₂ : ∀ j : Fin r₂, TopologicalGroup.IsTopologicallyIrreducible (π₂ j))
    (hz₁ : ∀ (i : Fin r₁) (z : IdeleGroup (𝓞 F) F) (x : H₁ i),
      π₁ i (Matrix.GeneralLinearGroup.scalar (Fin (n₁ i)) z) x =
        (ω₁ i (QuotientGroup.mk z) : ℂ) • x)
    (hz₂ : ∀ (j : Fin r₂) (z : IdeleGroup (𝓞 F) F) (y : H₂ j),
      π₂ j (Matrix.GeneralLinearGroup.scalar (Fin (n₂ j)) z) y =
        (ω₂ j (QuotientGroup.mk z) : ℂ) • y)
    (σ₁ : Fin r₁ → ℝ) (σ₂ : Fin r₂ → ℝ) (S : Finset (HeightOneSpectrum (𝓞 F)))
    (α₁ : ∀ i : Fin r₁, HeightOneSpectrum (𝓞 F) → Fin (n₁ i) → ℂˣ)
    (α₂ : ∀ j : Fin r₂, HeightOneSpectrum (𝓞 F) → Fin (n₂ j) → ℂˣ)
    (hα₁ : ∀ i : Fin r₁, ∀ v ∉ S, HasUnramifiedSatakeParameter (π₁ i) v (α₁ i v))
    (hα₂ : ∀ j : Fin r₂, ∀ v ∉ S, HasUnramifiedSatakeParameter (π₂ j) v (α₂ j v))
    (heq : ∀ v ∉ S,
      (∏ i : Fin r₁, unramifiedSatakeInvPoly (fun k ↦
        ((Ideal.absNorm v.asIdeal : ℂ) ^ (-(σ₁ i : ℂ))) * (α₁ i v k : ℂ))) =
      (∏ j : Fin r₂, unramifiedSatakeInvPoly (fun k ↦
        ((Ideal.absNorm v.asIdeal : ℂ) ^ (-(σ₂ j : ℂ))) * (α₂ j v k : ℂ)))) :
    ∃ e : Fin r₁ ≃ Fin r₂,
      (∀ i : Fin r₁, σ₁ i = σ₂ (e i)) ∧
      (∀ i : Fin r₁, ω₁ i = ω₂ (e i)) ∧
      ∀ i : Fin r₁, ∃ hn : n₁ i = n₂ (e i),
        Nonempty ((π₁ i).Equiv (ContRepresentation.ofMonoidHom
          ((π₂ (e i)).toMonoidHom.comp (castEquiv hn).toMonoidHom))) := by
  obtain ⟨e, hσ_eq, hω_eq⟩ :=
    heckeCharacter_isobaric_multiplicity_one_outside hω₁ hω₂ σ₁ σ₂ S fun v hv ↦ by
      have h := heq v hv
      rwa [Finset.prod_congr (s₁ := Finset.univ) rfl fun i _ ↦
          unramifiedSatakeInvPoly_of_rank_one_satake (hn₁ i) (hω₁ i) (hz₁ i) (σ₁ i) (hα₁ i v hv),
        Finset.prod_congr (s₁ := Finset.univ) rfl fun j _ ↦
          unramifiedSatakeInvPoly_of_rank_one_satake (hn₂ j) (hω₂ j) (hz₂ j) (σ₂ j) (hα₂ j v hv)]
        at h
  refine ⟨e, hσ_eq, hω_eq, fun i ↦ ?_⟩
  have h1 := castIntertwined_symm castEquiv hcast_rfl
    (castIntertwined_heckeCharContRep_of_rank_one castEquiv hcast_rfl (hn₁ i) (hirr₁ i) (hz₁ i))
  have h2 := castIntertwined_heckeCharContRep_of_rank_one castEquiv hcast_rfl
    (hn₂ (e i)) (hirr₂ (e i)) (hz₂ (e i))
  rw [← hω_eq i] at h2
  exact castIntertwined_trans castEquiv hcast_rfl h1 h2

end UnitaryHeckeKernel

end AutomorphicForm.RankinSelberg.AdelicRankinSelberg

end PaperLib

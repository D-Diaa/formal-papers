/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.HeckeAnalytic.SecB_7_1P2.Defs
public import PaperLib.NumberTheory.HeckeAnalytic.SecB_7_1P2.DualGrowth

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.Basic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.Deriv
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.PrimeSum

/-!
# Blaschke–Borel–Carathéodory, 3-4-1, and Growth Infrastructure for Zero-Free Regions

Using the polynomial vertical-strip growth of normalized unitary Hecke L-functions from
`DualGrowth` and the local Blaschke–Borel–Carathéodory–Landau method, this module proves:

1. **General Blaschke–Borel–Carathéodory–Landau lemmas** on disks `closedBall s₀ R`:
   - `neg_re_logDeriv_le_of_analyticOnNhd_closedBall`,
   - `neg_re_logDeriv_le_of_analyticOnNhd_closedBall_drop`,
   - `norm_logDeriv_le_of_zero_free_ball`,
   - `borelCaratheodory_ratio_chain`.
2. **Dirichlet-series inverse, pole, and 3-4-1 bounds** for unitary Hecke L-functions on
   `1 < s.re`:
   - `exists_inv_norm_LSeries_unitary_le`: `‖L(s, χ)⁻¹‖ ≤ C / (s.re - 1)` for `1 < s.re ≤ 2`,
   - `exists_neg_re_logDeriv_dedekindZetaC_real_le`: `-(logDeriv ζ_K σ).re ≤ 1 / (σ - 1) + C₀`,
   - `three_four_one_unitaryHeckeL`:
     `0 ≤ 3 * (-logDeriv ζ_K(σ)).re + 4 * (-logDeriv L(σ + it, χ)).re +`
     `(-logDeriv L(σ + 2it, χ²)).re + C_cond`.
3. **Vertical-strip polynomial growth wrappers** for `unitaryHeckeL` and `dedekindZetaC`.

## Main declarations

* `TauCeti.LFunctions.exists_zero_free_and_logDeriv_bound_dedekindZetaC`: classical
  de la Vallée Poussin zero-free region `σ > 1 - C / log (|t| + 3)` and
  `‖logDeriv (dedekindZetaC K) (σ + it)‖ ≤ M * (log (|t| + 3)) ^ 2` for `|t| ≥ 1` on
  `σ ≥ 1 - α * C / log (|t| + 3)`.
* `TauCeti.LFunctions.exists_zero_free_and_logDeriv_bound_unitaryHeckeL`: classical
  zero-free region `σ > 1 - C / log (|t| + 3)` and
  `‖logDeriv (unitaryHeckeL χ hχ) (σ + it)‖ ≤ M * (log (|t| + 3)) ^ 2` on
  `σ ≥ 1 - α * C / log (|t| + 3)` for every unitary Hecke character `χ` not equal to an
  imaginary norm power.
-/

public noncomputable section

open Complex Filter IsDedekindDomain Metric NumberField Set Topology
  TauCeti TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open scoped BigOperators ComplexConjugate NumberField Real nonZeroDivisors

namespace TauCeti.LFunctions

attribute [local instance] Classical.propDecidable

/-! ### 1. Local Blaschke–Borel–Carathéodory–Landau and Zero-Free Logarithmic-Derivative Bounds -/

section ComplexAnalysisHelpers

private lemma differentiableAt_finset_prod {ι : Type*} (S : Finset ι) (f : ι → ℂ → ℂ) {z : ℂ}
    (h : ∀ i ∈ S, DifferentiableAt ℂ (f i) z) :
    DifferentiableAt ℂ (fun w ↦ ∏ i ∈ S, f i w) z := by
  classical
  induction S using Finset.cons_induction with
  | empty => simp [differentiableAt_const]
  | cons a s has ih =>
    have hfun : (fun w ↦ ∏ i ∈ Finset.cons a s has, f i w) =
        (fun w ↦ f a w) * (fun w ↦ ∏ i ∈ s, f i w) := by
      ext w; simp only [Finset.prod_cons, Pi.mul_apply]
    rw [hfun]
    exact (h a (Finset.mem_cons_self a s)).mul
      (ih fun i hi ↦ h i (Finset.mem_cons_of_mem hi))

private lemma differentiable_finset_prod {ι : Type*} (S : Finset ι) (f : ι → ℂ → ℂ)
    (h : ∀ i ∈ S, Differentiable ℂ (f i)) :
    Differentiable ℂ (fun w ↦ ∏ i ∈ S, f i w) :=
  fun z ↦ differentiableAt_finset_prod S f fun i hi ↦ h i hi z

private lemma logDeriv_finset_prod_pow {ι : Type*} (S : Finset ι) (f : ι → ℂ → ℂ)
    (m : ι → ℕ) {z : ℂ} (hne : ∀ i ∈ S, f i z ≠ 0)
    (hdiff : ∀ i ∈ S, DifferentiableAt ℂ (f i) z) :
    logDeriv (fun w ↦ ∏ i ∈ S, (f i w) ^ m i) z =
      ∑ i ∈ S, (m i : ℂ) * logDeriv (f i) z := by
  classical
  induction S using Finset.cons_induction with
  | empty => simp [logDeriv_apply]
  | cons a s has ih =>
    have hfun : (fun w ↦ ∏ i ∈ Finset.cons a s has, (f i w) ^ m i) =
        (fun w ↦ (f a w) ^ m a) * (fun w ↦ ∏ i ∈ s, (f i w) ^ m i) := by
      ext w; simp only [Finset.prod_cons, Pi.mul_apply]
    have hfa_ne : (f a z) ^ m a ≠ 0 := pow_ne_zero _ (hne a (Finset.mem_cons_self a s))
    have hs_ne : (∏ i ∈ s, (f i z) ^ m i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi ↦ pow_ne_zero _ (hne i (Finset.mem_cons_of_mem hi))
    have hfa_diff : DifferentiableAt ℂ (fun w ↦ (f a w) ^ m a) z :=
      (hdiff a (Finset.mem_cons_self a s)).pow (m a)
    have hs_diff : DifferentiableAt ℂ (fun w ↦ ∏ i ∈ s, (f i w) ^ m i) z :=
      differentiableAt_finset_prod s (fun i w ↦ (f i w) ^ m i) fun i hi ↦
        (hdiff i (Finset.mem_cons_of_mem hi)).pow (m i)
    rw [hfun, logDeriv_mul z hfa_ne hs_ne hfa_diff hs_diff,
      ih (fun i hi ↦ hne i (Finset.mem_cons_of_mem hi))
        (fun i hi ↦ hdiff i (Finset.mem_cons_of_mem hi)),
      Finset.sum_cons]
    congr 1
    have hdp : HasDerivAt (fun w ↦ (f a w) ^ m a)
        ((m a : ℂ) * (f a z) ^ (m a - 1) * deriv (f a) z) z :=
      (hdiff a (Finset.mem_cons_self a s)).hasDerivAt.pow (m a)
    rw [logDeriv_apply, logDeriv_apply, hdp.deriv]
    rcases m a with _ | k
    · simp
    · simp only [Nat.add_sub_cancel]; rw [pow_succ]
      field_simp [hne a (Finset.mem_cons_self a s)]

private lemma blaschke_factor_sphere_norm {s₀ ρ z : ℂ} {R : ℝ} (hR : 0 < R)
    (hz : z ∈ sphere s₀ R) :
    ‖((R : ℂ)⁻¹ * ((R : ℂ) ^ 2 - conj (ρ - s₀) * (z - s₀)))‖ = ‖z - ρ‖ := by
  have hw : ‖z - s₀‖ = R := by simpa only [mem_sphere, dist_eq_norm] using hz
  have hww : (z - s₀) * conj (z - s₀) = (R : ℂ) ^ 2 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]; push_cast; rfl
  have hconj : conj (z - ρ) = conj (z - s₀) - conj (ρ - s₀) := by
    rw [← map_sub]; congr 1; ring
  have hid : (R : ℂ) ^ 2 - conj (ρ - s₀) * (z - s₀) = (z - s₀) * conj (z - ρ) := by
    rw [← hww, hconj]; ring
  rw [hid, norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hR, hw, Complex.norm_conj, inv_mul_cancel_left₀ hR.ne']

private lemma meromorphicOrderAt_prod_sub_pow (S : Finset ℂ) (m : ℂ → ℕ) (z : ℂ) :
    meromorphicOrderAt (fun w : ℂ ↦ ∏ ρ ∈ S, (w - ρ) ^ m ρ) z =
      if z ∈ S then ((m z : ℤ) : WithTop ℤ) else 0 := by
  classical
  induction S using Finset.cons_induction with
  | empty =>
    simp only [Finset.prod_empty, Finset.notMem_empty, ↓reduceIte]
    rw [(analyticAt_const (v := (1 : ℂ))).meromorphicOrderAt_eq,
      (analyticAt_const (v := (1 : ℂ))).analyticOrderAt_eq_zero.mpr one_ne_zero]; rfl
  | cons a s has ih =>
    have hfn : (fun w : ℂ ↦ ∏ ρ ∈ Finset.cons a s has, (w - ρ) ^ m ρ) =
        (fun w : ℂ ↦ (w - a) ^ m a) * (fun w : ℂ ↦ ∏ ρ ∈ s, (w - ρ) ^ m ρ) := by
      ext w; simp only [Finset.prod_cons, Pi.mul_apply]
    have hm1 : MeromorphicAt (fun w : ℂ ↦ (w - a) ^ m a) z :=
      ((analyticAt_id.sub analyticAt_const).pow (m a)).meromorphicAt
    have hm2 : MeromorphicAt (fun w : ℂ ↦ ∏ ρ ∈ s, (w - ρ) ^ m ρ) z :=
      ((differentiable_finset_prod s (fun ρ w ↦ (w - ρ) ^ m ρ) fun ρ _ ↦
        (differentiable_id.sub_const ρ).pow (m ρ)).analyticAt z).meromorphicAt
    rw [hfn, meromorphicOrderAt_mul hm1 hm2, ih]
    have hpow_ord : meromorphicOrderAt (fun w : ℂ ↦ (w - a) ^ m a) z =
        if z = a then ((m a : ℤ) : WithTop ℤ) else 0 := by
      have hsub_an : AnalyticAt ℂ (fun w : ℂ ↦ w - a) z := analyticAt_id.sub analyticAt_const
      change meromorphicOrderAt ((fun w : ℂ ↦ w - a) ^ m a) z = _
      rw [meromorphicOrderAt_pow hsub_an.meromorphicAt]
      by_cases hza : z = a
      · subst hza; simp [meromorphicOrderAt_id_sub_const]
      · simp only [hza, ↓reduceIte]
        have h0 : meromorphicOrderAt (fun w : ℂ ↦ w - a) z = 0 := by
          rw [hsub_an.meromorphicOrderAt_eq,
            hsub_an.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hza)]; rfl
        simp [h0]
    rw [hpow_ord]
    by_cases hza : z = a
    · subst hza; simp [has]
    · simp only [Finset.mem_cons, hza, false_or, ↓reduceIte, zero_add]

private lemma blaschke_logDeriv_eq {F g : ℂ → ℂ} {S : Finset ℂ} {m : ℂ → ℕ} {s₀ : ℂ} {R : ℝ}
    (hR_pos : 0 < R) (hF_diff : DifferentiableOn ℂ F (closedBall s₀ R))
    (hg_diff : DifferentiableOn ℂ g (closedBall s₀ R))
    (hs₀_notS : s₀ ∉ S) (hFs₀_ne : F s₀ ≠ 0) (hgs₀_ne : g s₀ ≠ 0)
    (hgp_eq : ∀ z ∈ closedBall s₀ R,
      g z * (∏ ρ ∈ S, (z - ρ) ^ m ρ) =
        F z * (∏ ρ ∈ S, ((R : ℂ)⁻¹ * ((R : ℂ) ^ 2 - conj (ρ - s₀) * (z - s₀))) ^ m ρ)) :
    logDeriv g s₀ =
      logDeriv F s₀ -
        ∑ ρ ∈ S, (m ρ : ℂ) * ((s₀ - ρ)⁻¹ - conj (s₀ - ρ) / (R : ℂ) ^ 2) := by
  set P : ℂ → ℂ := fun z ↦ ∏ ρ ∈ S, (z - ρ) ^ m ρ
  set fD : ℂ → ℂ → ℂ := fun ρ z ↦
    (R : ℂ)⁻¹ * ((R : ℂ) ^ 2 - conj (ρ - s₀) * (z - s₀))
  set D : ℂ → ℂ := fun z ↦ ∏ ρ ∈ S, (fD ρ z) ^ m ρ
  have hP_diff : Differentiable ℂ P :=
    differentiable_finset_prod S (fun ρ z ↦ (z - ρ) ^ m ρ) fun ρ _ ↦
      (differentiable_id.sub_const ρ).pow _
  have hD_diff : Differentiable ℂ D :=
    differentiable_finset_prod S (fun ρ z ↦ (fD ρ z) ^ m ρ) fun ρ _ ↦
      ((differentiable_const _).sub
        ((differentiable_const _).mul (differentiable_id.sub_const s₀))).const_mul _ |>.pow _
  have hPs₀_ne : P s₀ ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun ρ hρ ↦ pow_ne_zero _ (sub_ne_zero.mpr fun h ↦ hs₀_notS (h ▸ hρ))
  have hfD_s₀ : ∀ ρ, fD ρ s₀ = (R : ℂ) := fun ρ ↦ by
    dsimp only [fD]
    simp [sq, inv_mul_cancel_left₀ (show (R : ℂ) ≠ 0 by exact_mod_cast hR_pos.ne')]
  have hDs₀_ne : D s₀ ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun ρ _ ↦ pow_ne_zero _ (by rw [hfD_s₀]; exact_mod_cast hR_pos.ne')
  have hgp_nhds : (fun z ↦ g z * P z) =ᶠ[𝓝 s₀] (fun z ↦ F z * D z) := by
    filter_upwards [closedBall_mem_nhds s₀ hR_pos] with z hz using hgp_eq z hz
  have hld_eq : logDeriv (fun z ↦ g z * P z) s₀ = logDeriv (fun z ↦ F z * D z) s₀ := by
    rw [logDeriv_apply, logDeriv_apply, hgp_nhds.deriv_eq, hgp_nhds.eq_of_nhds]
  have hg_at : DifferentiableAt ℂ g s₀ :=
    (hg_diff.mono ball_subset_closedBall s₀ (mem_ball_self hR_pos)).differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_self hR_pos))
  have hF_at : DifferentiableAt ℂ F s₀ :=
    (hF_diff.mono ball_subset_closedBall s₀ (mem_ball_self hR_pos)).differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_self hR_pos))
  rw [show (fun z ↦ g z * P z) = g * P from rfl,
    show (fun z ↦ F z * D z) = F * D from rfl,
    logDeriv_mul s₀ hgs₀_ne hPs₀_ne hg_at (hP_diff s₀),
    logDeriv_mul s₀ hFs₀_ne hDs₀_ne hF_at (hD_diff s₀)] at hld_eq
  have hld_P : logDeriv P s₀ = ∑ ρ ∈ S, (m ρ : ℂ) * (s₀ - ρ)⁻¹ := by
    have h1 := logDeriv_finset_prod_pow (S := S) (f := fun ρ w ↦ w - ρ) (m := m) (z := s₀)
      (fun ρ hρ ↦ sub_ne_zero.mpr fun h ↦ hs₀_notS (h ▸ hρ))
      (fun ρ _ ↦ differentiableAt_id.sub_const ρ)
    refine h1.trans (Finset.sum_congr rfl fun ρ _ ↦ ?_)
    have hd1 : HasDerivAt (fun w : ℂ ↦ w - ρ) 1 s₀ := (hasDerivAt_id s₀).sub_const ρ
    rw [logDeriv_apply, hd1.deriv, one_div]
  have hld_D : logDeriv D s₀ = ∑ ρ ∈ S, (m ρ : ℂ) * (conj (s₀ - ρ) / (R : ℂ) ^ 2) := by
    have h1 := logDeriv_finset_prod_pow (S := S) (f := fD) (m := m) (z := s₀)
      (fun ρ _ ↦ by rw [hfD_s₀]; exact_mod_cast hR_pos.ne')
      (fun ρ _ ↦ (((differentiableAt_const _).sub
        ((differentiableAt_const _).mul (differentiableAt_id.sub_const s₀))).const_mul _))
    refine h1.trans (Finset.sum_congr rfl fun ρ _ ↦ ?_)
    have hhd : HasDerivAt (fD ρ) ((R : ℂ)⁻¹ * (-conj (ρ - s₀))) s₀ := by
      have hsub : HasDerivAt (fun w : ℂ ↦ w - s₀) 1 s₀ := (hasDerivAt_id s₀).sub_const s₀
      have hmul : HasDerivAt (fun w : ℂ ↦ conj (ρ - s₀) * (w - s₀)) (conj (ρ - s₀)) s₀ := by
        simpa only [mul_one] using hsub.const_mul (conj (ρ - s₀))
      exact (hmul.const_sub ((R : ℂ) ^ 2)).const_mul (R : ℂ)⁻¹
    rw [logDeriv_apply, hhd.deriv, hfD_s₀,
      show -conj (ρ - s₀) = conj (s₀ - ρ) by rw [← map_neg, neg_sub]]
    congr 1; field_simp [show (R : ℂ) ≠ 0 by exact_mod_cast hR_pos.ne']
  rw [hld_P, hld_D] at hld_eq
  have hsub_sum : (∑ ρ ∈ S, (m ρ : ℂ) * (s₀ - ρ)⁻¹) -
      (∑ ρ ∈ S, (m ρ : ℂ) * (conj (s₀ - ρ) / (R : ℂ) ^ 2)) =
      ∑ ρ ∈ S, (m ρ : ℂ) * ((s₀ - ρ)⁻¹ - conj (s₀ - ρ) / (R : ℂ) ^ 2) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun ρ _ ↦ by ring
  linear_combination hld_eq - hsub_sum

/-- **Local Blaschke–Borel–Carathéodory–Landau lemma** for a function `F` analytic on an open
neighborhood of `closedBall s₀ R`, with `F s₀ ≠ 0` and `‖F z / F s₀‖ ≤ M` on `closedBall s₀ R`,
where all zeros of `F` in `closedBall s₀ (R / 2)` satisfy `ρ.re < s₀.re`. -/
theorem neg_re_logDeriv_le_of_analyticOnNhd_closedBall
    {F : ℂ → ℂ} {s₀ : ℂ} {R M : ℝ} (hR : 0 < R) (hM : 2 ≤ M)
    (hF_an : AnalyticOnNhd ℂ F (closedBall s₀ R))
    (hFs₀_ne : F s₀ ≠ 0)
    (hbound : ∀ z ∈ closedBall s₀ R, ‖F z / F s₀‖ ≤ M)
    (hzero_re : ∀ ρ ∈ closedBall s₀ (R / 2), F ρ = 0 → ρ.re < s₀.re) :
    ∀ ρ₀ ∈ closedBall s₀ (R / 2), F ρ₀ = 0 →
      -(logDeriv F s₀).re +
        ((s₀.re - ρ₀.re) / ‖s₀ - ρ₀‖ ^ 2 - (s₀.re - ρ₀.re) / R ^ 2) ≤
      8 * Real.log M / R := by
  classical
  have hF_ord_ne_top : ∀ z ∈ closedBall s₀ (R / 2), analyticOrderAt F z ≠ ⊤ := by
    intro z hz
    have hconn : IsPreconnected (ball s₀ R) := (convex_ball s₀ R).isPreconnected
    have hz_ball : z ∈ ball s₀ R := closedBall_subset_ball (by linarith) hz
    have hs₀_ball : s₀ ∈ ball s₀ R := mem_ball_self hR
    have hF_an_ball : AnalyticOnNhd ℂ F (ball s₀ R) := hF_an.mono ball_subset_closedBall
    intro htop
    have heq0 := hF_an_ball.eqOn_zero_of_preconnected_of_eventuallyEq_zero hconn hz_ball
      (analyticOrderAt_eq_top.mp htop)
    exact hFs₀_ne (heq0 hs₀_ball)
  have hS_fin : (closedBall s₀ (R / 2) ∩ {z | F z = 0}).Finite := by
    have hisol : ∀ z ∈ closedBall s₀ (R / 2) ∩ {z | F z = 0},
        ∃ U ∈ 𝓝 z, U ∩ (closedBall s₀ (R / 2) ∩ {z | F z = 0}) = {z} := by
      intro z ⟨hz_cl, hz0⟩
      have hne : ∀ᶠ w in 𝓝[≠] z, F w ≠ 0 := by
        have h := (hF_an z (closedBall_subset_closedBall (by linarith)
          hz_cl)).eventually_eq_zero_or_eventually_ne_zero
        exact h.resolve_left fun hev ↦ hF_ord_ne_top z hz_cl (analyticOrderAt_eq_top.mpr hev)
      rw [eventually_nhdsWithin_iff] at hne
      obtain ⟨U, hU_mem, hU_prop⟩ := eventually_iff_exists_mem.mp hne
      refine ⟨U, hU_mem, ?_⟩
      ext w
      simp only [mem_inter_iff, mem_singleton_iff]
      refine ⟨fun ⟨hwU, hw_cl, hw0⟩ ↦ ?_, fun h ↦ h ▸ ⟨mem_of_mem_nhds hU_mem, hz_cl, hz0⟩⟩
      by_contra hne'
      exact hU_prop w hwU hne' hw0
    have hdisc : IsDiscrete (closedBall s₀ (R / 2) ∩ {z | F z = 0}) := by
      rw [isDiscrete_iff_nhdsNE]
      intro z hz
      obtain ⟨U, hU_mem, hU_eq⟩ := hisol z hz
      rw [Filter.inf_principal_eq_bot]
      have hsub : U \ {z} ⊆ (closedBall s₀ (R / 2) ∩ {z | F z = 0})ᶜ := by
        intro w ⟨hwU, hwnz⟩ hwmem
        have : w ∈ U ∩ (closedBall s₀ (R / 2) ∩ {z | F z = 0}) := ⟨hwU, hwmem⟩
        rw [hU_eq] at this
        exact hwnz this
      exact Filter.mem_of_superset
        (Filter.inter_mem (nhdsWithin_le_nhds hU_mem) self_mem_nhdsWithin) hsub
    have hcomp : IsCompact (closedBall s₀ (R / 2) ∩ {z | F z = 0}) := by
      have hclosed : IsClosed (closedBall s₀ (R / 2) ∩ {z | F z = 0}) := by
        have hcont : ContinuousOn F (closedBall s₀ (R / 2)) :=
          (hF_an.mono (closedBall_subset_closedBall (by linarith))).continuousOn
        simpa [Set.preimage, Set.mem_singleton_iff] using
          hcont.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_singleton
      exact (isCompact_closedBall s₀ (R / 2)).of_isClosed_subset hclosed inter_subset_left
    exact hcomp.finite hdisc
  set S : Finset ℂ := hS_fin.toFinset
  have hS_mem (z : ℂ) : z ∈ S ↔ z ∈ closedBall s₀ (R / 2) ∧ F z = 0 := by simp [S]
  set m : ℂ → ℕ := fun z ↦ analyticOrderNatAt F z
  set P : ℂ → ℂ := fun z ↦ ∏ ρ ∈ S, (z - ρ) ^ m ρ
  have hP_diff : Differentiable ℂ P :=
    differentiable_finset_prod S (fun ρ z ↦ (z - ρ) ^ m ρ) fun ρ _ ↦
      (differentiable_id.sub_const ρ).pow _
  set q : ℂ → ℂ := toMeromorphicNFOn (fun z ↦ F z / P z) (closedBall s₀ R)
  have hqm : MeromorphicOn (fun z ↦ F z / P z) (closedBall s₀ R) :=
    fun z hz ↦ (hF_an z hz).meromorphicAt.div (hP_diff.analyticAt z).meromorphicAt
  have hqnf : MeromorphicNFOn q (closedBall s₀ R) := meromorphicNFOn_toMeromorphicNFOn _ _
  have hqord (z : ℂ) (hz : z ∈ closedBall s₀ R) :
      meromorphicOrderAt q z = if z ∈ S then 0 else meromorphicOrderAt F z := by
    dsimp only [q]
    rw [meromorphicOrderAt_toMeromorphicNFOn hqm hz,
      fun_meromorphicOrderAt_div (hF_an z hz).meromorphicAt (hP_diff.analyticAt z).meromorphicAt,
      meromorphicOrderAt_prod_sub_pow S m z]
    by_cases hzS : z ∈ S
    · rw [ite_eq_left hzS, ite_eq_left hzS]
      have hne_top : analyticOrderAt F z ≠ ⊤ := hF_ord_ne_top z ((hS_mem z).mp hzS).1
      rw [(hF_an z hz).meromorphicOrderAt_eq]
      obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hne_top
      have hmk : m z = k := by
        change (analyticOrderAt F z).toNat = k
        rw [← hk]
        rfl
      rw [← hk, hmk]
      exact LinearOrderedAddCommGroupWithTop.sub_self_eq_zero_of_ne_top WithTop.coe_ne_top
    · rw [ite_eq_right hzS, ite_eq_right hzS, sub_zero]
  have hq_an : AnalyticOnNhd ℂ q (closedBall s₀ R) := fun z hz ↦ by
    refine (hqnf hz).meromorphicOrderAt_nonneg_iff_analyticAt.mp ?_
    rw [hqord z hz]
    split_ifs
    · exact le_rfl
    · rw [(hF_an z hz).meromorphicOrderAt_eq]
      cases analyticOrderAt F z with
      | top => exact le_top
      | coe k => exact WithTop.coe_le_coe.mpr (Int.natCast_nonneg k)
  have hP_ne_of_notMem : ∀ z : ℂ, z ∉ S → P z ≠ 0 := fun z hzS ↦
    Finset.prod_ne_zero_iff.mpr fun ρ hρ ↦ pow_ne_zero _ (sub_ne_zero.mpr fun h ↦ hzS (h ▸ hρ))
  have hprod : ∀ z ∈ closedBall s₀ R, F z = P z * q z := fun z hz ↦ by
    have hge : F =ᶠ[𝓝[≠] z] fun w ↦ P w * q w := by
      have hPne : ∀ᶠ w in 𝓝[≠] z, P w ≠ 0 := by
        have hnot : ∀ᶠ w in 𝓝[≠] z, w ∉ (S : Set ℂ) := by
          have : ((S : Set ℂ) \ {z})ᶜ ∈ 𝓝[≠] z :=
            nhdsWithin_le_nhds
              ((S.finite_toSet.subset Set.sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp))
          filter_upwards [this, self_mem_nhdsWithin] with w hw hne' hwS
          exact hw ⟨hwS, hne'⟩
        filter_upwards [hnot] with w hw using hP_ne_of_notMem w hw
      filter_upwards [hqm.toMeromorphicNFOn_eq_self_on_nhdsNE hz, hPne] with w hqw hPw
      have hqw' : q w = F w / P w := hqw
      rw [hqw', mul_div_cancel₀ _ hPw]
    exact (((hF_an z hz).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
      ((hP_diff.analyticAt z).mul (hq_an z hz)).continuousAt).mp hge).eq_of_nhds
  have hq_ne : ∀ z ∈ closedBall s₀ (R / 2), q z ≠ 0 := fun z hz ↦ by
    have hzR : z ∈ closedBall s₀ R := closedBall_subset_closedBall (by linarith) hz
    refine (hqnf hzR).meromorphicOrderAt_eq_zero_iff.mp ?_
    rw [hqord z hzR]
    split_ifs with hzS
    · rfl
    · have hnz : F z ≠ 0 := fun h0 ↦ hzS ((hS_mem z).mpr ⟨hz, h0⟩)
      rw [(hF_an z hzR).meromorphicOrderAt_eq, (hF_an z hzR).analyticOrderAt_eq_zero.mpr hnz]; rfl
  have hs₀_notS : s₀ ∉ S := fun h ↦ hFs₀_ne ((hS_mem s₀).mp h).2
  set fD : ℂ → ℂ → ℂ := fun ρ z ↦
    (R : ℂ)⁻¹ * ((R : ℂ) ^ 2 - conj (ρ - s₀) * (z - s₀))
  set D : ℂ → ℂ := fun z ↦ ∏ ρ ∈ S, (fD ρ z) ^ m ρ
  set g : ℂ → ℂ := fun z ↦ D z * q z
  have hD_diff : Differentiable ℂ D :=
    differentiable_finset_prod S (fun ρ z ↦ (fD ρ z) ^ m ρ) fun ρ _ ↦
      ((differentiable_const _).sub
        ((differentiable_const _).mul (differentiable_id.sub_const s₀))).const_mul _ |>.pow _
  have hfD_ne : ∀ z ∈ closedBall s₀ R, ∀ ρ ∈ S, fD ρ z ≠ 0 := fun z hz ρ hρ ↦ by
    dsimp only [fD]
    refine mul_ne_zero (inv_ne_zero (by exact_mod_cast hR.ne')) ?_
    have hzR : ‖z - s₀‖ ≤ R := by simpa only [mem_closedBall, dist_eq_norm] using hz
    have hρR : ‖ρ - s₀‖ ≤ R / 2 := by
      simpa only [mem_closedBall, dist_eq_norm] using ((hS_mem ρ).mp hρ).1
    have hlt : ‖conj (ρ - s₀) * (z - s₀)‖ < ‖(R : ℂ) ^ 2‖ := by
      rw [norm_mul, Complex.norm_conj, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
      nlinarith [norm_nonneg (ρ - s₀), norm_nonneg (z - s₀)]
    intro h0; rw [sub_eq_zero.mp h0] at hlt; exact lt_irrefl _ hlt
  have hD_ne : ∀ z ∈ closedBall s₀ R, D z ≠ 0 := fun z hz ↦
    Finset.prod_ne_zero_iff.mpr fun ρ hρ ↦ pow_ne_zero _ (hfD_ne z hz ρ hρ)
  have hg_diff : DifferentiableOn ℂ g (closedBall s₀ R) :=
    hD_diff.differentiableOn.mul hq_an.differentiableOn
  have hgp_eq : ∀ z ∈ closedBall s₀ R, g z * P z = F z * D z := fun z hz ↦ by
    dsimp only [g, P]; rw [hprod z hz]; ring
  have hs₀_mem : s₀ ∈ closedBall s₀ R := mem_closedBall_self hR.le
  have hPs₀_ne : P s₀ ≠ 0 := hP_ne_of_notMem s₀ hs₀_notS
  have hgs₀_ne : g s₀ ≠ 0 := by
    have h1 := hgp_eq s₀ hs₀_mem
    intro h0; rw [h0, zero_mul] at h1
    exact mul_ne_zero hFs₀_ne (hD_ne s₀ hs₀_mem) h1.symm
  have hgs₀_ge : ‖F s₀‖ ≤ ‖g s₀‖ := by
    have hP_le_D : ‖P s₀‖ ≤ ‖D s₀‖ := by
      rw [norm_prod, norm_prod]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun ρ hρ ↦ ?_
      rw [norm_pow, norm_pow]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
      have hfD_s₀ : fD ρ s₀ = (R : ℂ) := by
        dsimp only [fD]
        simp [sq, inv_mul_cancel_left₀ (show (R : ℂ) ≠ 0 by exact_mod_cast hR.ne')]
      rw [hfD_s₀, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
      have hρR : ‖s₀ - ρ‖ ≤ R / 2 := by
        rw [norm_sub_rev]
        simpa only [mem_closedBall, dist_eq_norm] using ((hS_mem ρ).mp hρ).1
      linarith
    have h1 := congrArg norm (hgp_eq s₀ hs₀_mem)
    rw [norm_mul (g s₀) (P s₀), norm_mul (F s₀) (D s₀)] at h1
    have hPpos : 0 < ‖P s₀‖ := norm_pos_iff.mpr hPs₀_ne
    nlinarith [norm_nonneg (F s₀)]
  have hg_sphere : ∀ z ∈ sphere s₀ R, ‖g z‖ ≤ M * ‖g s₀‖ := fun z hz ↦ by
    have hz_cl : z ∈ closedBall s₀ R := sphere_subset_closedBall hz
    have hz_notS : z ∉ S := fun h ↦ by
      have h1 : ‖z - s₀‖ = R := by simpa only [mem_sphere, dist_eq_norm] using hz
      have h2 : ‖z - s₀‖ ≤ R / 2 := by
        simpa only [mem_closedBall, dist_eq_norm] using ((hS_mem z).mp h).1
      linarith
    have hPz_ne : P z ≠ 0 := hP_ne_of_notMem z hz_notS
    have hPD_eq : ‖D z‖ = ‖P z‖ := by
      rw [norm_prod, norm_prod]
      refine Finset.prod_congr rfl fun ρ _ ↦ ?_
      rw [norm_pow, norm_pow, blaschke_factor_sphere_norm hR hz]
    have hgz_eq : ‖g z‖ = ‖F z‖ := by
      have h1 := congrArg norm (hgp_eq z hz_cl)
      rw [norm_mul (g z) (P z), norm_mul (F z) (D z), hPD_eq] at h1
      exact mul_right_cancel₀ (norm_pos_iff.mpr hPz_ne).ne' h1
    rw [hgz_eq]
    have hbd := hbound z hz_cl
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hFs₀_ne)] at hbd
    exact hbd.trans (mul_le_mul_of_nonneg_left hgs₀_ge (by linarith))
  have hg_ball : ∀ z ∈ closedBall s₀ R, ‖g z‖ ≤ M * ‖g s₀‖ := fun z hz ↦ by
    have hdiffcl : DiffContOnCl ℂ g (ball s₀ R) :=
      ⟨hg_diff.mono ball_subset_closedBall,
        hg_diff.continuousOn.mono (by rw [closure_ball s₀ hR.ne'])⟩
    exact Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdiffcl
      (fun w hw ↦ hg_sphere w (frontier_ball_subset_sphere hw))
      (by rwa [closure_ball s₀ hR.ne'])
  have hg_ne_half : ∀ z ∈ ball s₀ (R / 2), g z ≠ 0 := fun z hz ↦ by
    have hz_cl : z ∈ closedBall s₀ (R / 2) := ball_subset_closedBall hz
    have hz_R : z ∈ closedBall s₀ R := closedBall_subset_closedBall (by linarith) hz_cl
    exact mul_ne_zero (hD_ne z hz_R) (hq_ne z hz_cl)
  have hsc : IsSimplyConnected (ball s₀ (R / 2)) := by
    have : ContractibleSpace (ball s₀ (R / 2)) := contractibleSpace_ball (by positivity)
    exact SimplyConnectedSpace.ofContractible _
  obtain ⟨LogG, hLd, hLeq⟩ := TauCeti.exists_differentiableOn_eqOn_exp_comp hsc isOpen_ball
    (hg_diff.mono (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))))
    (by rintro ⟨z, hz, hz0⟩; exact hg_ne_half z hz hz0)
  set L₀ : ℂ → ℂ := fun w ↦ LogG (s₀ + w) - LogG s₀
  have hL₀_diff : DifferentiableOn ℂ L₀ (ball 0 (R / 2)) := fun w hw ↦ by
    have hsw : s₀ + w ∈ ball s₀ (R / 2) := by
      simpa only [mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero] using hw
    have hcomp : DifferentiableAt ℂ (fun u ↦ LogG (s₀ + u)) w :=
      ((hLd (s₀ + w) hsw).differentiableAt (isOpen_ball.mem_nhds hsw)).comp w
        (differentiableAt_id.const_add s₀)
    exact (hcomp.sub_const (LogG s₀)).differentiableWithinAt
  have hlogM_pos : 0 < Real.log M := Real.log_pos (by linarith)
  have hLeq' : ∀ z ∈ ball s₀ (R / 2), Complex.exp (LogG z) = g z := hLeq
  have hL₀_re : Set.MapsTo L₀ (ball 0 (R / 2)) {z | z.re ≤ Real.log M} := fun w hw ↦ by
    have hsw : s₀ + w ∈ ball s₀ (R / 2) := by
      simpa only [mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero] using hw
    have hsw_R : s₀ + w ∈ closedBall s₀ R :=
      closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hsw)
    have hs₀_half : s₀ ∈ ball s₀ (R / 2) := mem_ball_self (by positivity)
    have hexp_eq : Complex.exp (L₀ w) = g (s₀ + w) / g s₀ := by
      dsimp only [L₀]; rw [Complex.exp_sub, hLeq' _ hsw, hLeq' _ hs₀_half]
    have hnorm_exp : Real.exp (L₀ w).re = ‖g (s₀ + w)‖ / ‖g s₀‖ := by
      rw [← Complex.norm_exp, hexp_eq, norm_div]
    rw [Set.mem_ofPred_eq, ← Real.log_exp (L₀ w).re, hnorm_exp]
    exact Real.log_le_log (div_pos (norm_pos_iff.mpr (hg_ne_half _ hsw))
      (norm_pos_iff.mpr hgs₀_ne))
      ((div_le_iff₀ (norm_pos_iff.mpr hgs₀_ne)).mpr (hg_ball _ hsw_R))
  have hL₀_sphere : ∀ w ∈ sphere (0 : ℂ) (R / 4), ‖L₀ w‖ ≤ 2 * Real.log M := fun w hw ↦ by
    have hwn : ‖w‖ = R / 4 := by simpa only [mem_sphere, dist_zero_right] using hw
    have hw_ball : w ∈ ball (0 : ℂ) (R / 2) := by rw [mem_ball, dist_zero_right, hwn]; linarith
    have hbc := Complex.borelCaratheodory_zero hlogM_pos hL₀_diff hL₀_re (by positivity)
      hw_ball (by simp [L₀])
    rw [hwn] at hbc
    exact hbc.trans_eq (by field_simp [hR.ne']; ring)
  have hdiffcl_L₀ : DiffContOnCl ℂ L₀ (ball 0 (R / 4)) := by
    have hsub : closedBall (0 : ℂ) (R / 4) ⊆ ball (0 : ℂ) (R / 2) :=
      closedBall_subset_ball (by linarith)
    exact ⟨hL₀_diff.mono (ball_subset_closedBall.trans hsub),
      hL₀_diff.continuousOn.mono (by rw [closure_ball (0 : ℂ) (by positivity)]; exact hsub)⟩
  have hderiv_bd : ‖deriv L₀ 0‖ ≤ 8 * Real.log M / R :=
    (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity) hdiffcl_L₀
      hL₀_sphere).trans_eq (by field_simp [hR.ne']; ring)
  have hs₀_half : s₀ ∈ ball s₀ (R / 2) := mem_ball_self (by positivity)
  have hderiv_L₀ : deriv L₀ 0 = logDeriv g s₀ := by
    have h1 : HasDerivAt LogG (deriv LogG s₀) s₀ :=
      ((hLd s₀ hs₀_half).differentiableAt (isOpen_ball.mem_nhds hs₀_half)).hasDerivAt
    have h1' : HasDerivAt LogG (deriv LogG (s₀ + 0)) (s₀ + 0) := by simpa only [add_zero] using h1
    have h3 : HasDerivAt L₀ (deriv LogG (s₀ + 0) * 1) 0 :=
      (h1'.comp 0 ((hasDerivAt_id 0).const_add s₀)).sub_const (LogG s₀)
    rw [h3.deriv, add_zero, mul_one]
    exact TauCeti.deriv_eq_logDeriv_of_eqOn_exp_comp isOpen_ball hLd hLeq hs₀_half
  have hlogDeriv_g :=
    blaschke_logDeriv_eq hR hF_an.differentiableOn hg_diff hs₀_notS hFs₀_ne hgs₀_ne hgp_eq
  have hre_neg : -(logDeriv g s₀).re ≤ 8 * Real.log M / R := by
    calc -(logDeriv g s₀).re = (-deriv L₀ 0).re := by rw [hderiv_L₀, neg_re]
      _ ≤ ‖-deriv L₀ 0‖ := Complex.re_le_norm _
      _ = ‖deriv L₀ 0‖ := norm_neg _
      _ ≤ 8 * Real.log M / R := hderiv_bd
  have hre_sum :
      (∑ ρ ∈ S, (m ρ : ℂ) * ((s₀ - ρ)⁻¹ - conj (s₀ - ρ) / (R : ℂ) ^ 2)).re =
      ∑ ρ ∈ S, (m ρ : ℝ) * ((s₀.re - ρ.re) / ‖s₀ - ρ‖ ^ 2 - (s₀.re - ρ.re) / R ^ 2) := by
    rw [Complex.re_sum]; refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul, sub_re]
    congr 1
    have h1 : ((s₀ - ρ)⁻¹).re = (s₀.re - ρ.re) / ‖s₀ - ρ‖ ^ 2 := by
      rw [Complex.inv_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero, Complex.normSq_eq_norm_sq, sub_re, div_eq_mul_inv]
    have h2 : (conj (s₀ - ρ) / (R : ℂ) ^ 2).re = (s₀.re - ρ.re) / R ^ 2 := by
      rw [← Complex.ofReal_pow, div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm,
        Complex.re_ofReal_mul, Complex.conj_re, sub_re, div_eq_mul_inv, mul_comm]
    rw [h1, h2]
  have hfull : -(logDeriv F s₀).re +
      ∑ ρ ∈ S, (m ρ : ℝ) * ((s₀.re - ρ.re) / ‖s₀ - ρ‖ ^ 2 - (s₀.re - ρ.re) / R ^ 2) ≤
      8 * Real.log M / R := by
    rw [hlogDeriv_g, sub_re, hre_sum] at hre_neg
    linarith
  intro ρ₀ hρ₀_ball hρ₀_zero
  have hterm_nn : ∀ ρ ∈ S,
      0 ≤ (m ρ : ℝ) * ((s₀.re - ρ.re) / ‖s₀ - ρ‖ ^ 2 - (s₀.re - ρ.re) / R ^ 2) := by
    intro ρ hρ
    refine mul_nonneg (Nat.cast_nonneg _) ?_
    obtain ⟨hρ_cl, hρ0⟩ := (hS_mem ρ).mp hρ
    have hlt : ρ.re < s₀.re := hzero_re ρ hρ_cl hρ0
    have hdist : ‖s₀ - ρ‖ ≤ R / 2 := by
      rw [norm_sub_rev]; simpa only [mem_closedBall, dist_eq_norm] using hρ_cl
    have hpos : 0 < ‖s₀ - ρ‖ := norm_pos_iff.mpr fun h ↦ by
      have := congrArg Complex.re (sub_eq_zero.mp h); linarith
    rw [sub_nonneg]
    exact div_le_div_of_nonneg_left (by linarith) (sq_pos_of_pos hpos)
      (by nlinarith [norm_nonneg (s₀ - ρ)])
  have hρ₀_mem : ρ₀ ∈ S := (hS_mem ρ₀).mpr ⟨hρ₀_ball, hρ₀_zero⟩
  have hmρ₀_ge : 1 ≤ m ρ₀ := by
    have hne_top := hF_ord_ne_top ρ₀ hρ₀_ball
    have hne_zero : analyticOrderAt F ρ₀ ≠ 0 := by
      intro h0
      exact ((hF_an ρ₀ (closedBall_subset_closedBall (by linarith)
        hρ₀_ball)).analyticOrderAt_eq_zero.mp h0) hρ₀_zero
    obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hne_top
    have hk0 : k ≠ 0 := fun h ↦ hne_zero (by rw [← hk, h]; rfl)
    have hmk : m ρ₀ = k := by
      change (analyticOrderAt F ρ₀).toNat = k
      rw [← hk]
      rfl
    omega
  have hρ₀_term_nn : 0 ≤ (s₀.re - ρ₀.re) / ‖s₀ - ρ₀‖ ^ 2 - (s₀.re - ρ₀.re) / R ^ 2 := by
    have hlt : ρ₀.re < s₀.re := hzero_re ρ₀ hρ₀_ball hρ₀_zero
    have hdist : ‖s₀ - ρ₀‖ ≤ R / 2 := by
      rw [norm_sub_rev]; simpa only [mem_closedBall, dist_eq_norm] using hρ₀_ball
    have hpos : 0 < ‖s₀ - ρ₀‖ := norm_pos_iff.mpr fun h ↦ by
      have := congrArg Complex.re (sub_eq_zero.mp h); linarith
    rw [sub_nonneg]
    exact div_le_div_of_nonneg_left (by linarith) (sq_pos_of_pos hpos)
      (by nlinarith [norm_nonneg (s₀ - ρ₀)])
  have hsingle : (s₀.re - ρ₀.re) / ‖s₀ - ρ₀‖ ^ 2 - (s₀.re - ρ₀.re) / R ^ 2 ≤
      ∑ ρ ∈ S, (m ρ : ℝ) * ((s₀.re - ρ.re) / ‖s₀ - ρ‖ ^ 2 - (s₀.re - ρ.re) / R ^ 2) := by
    have h1 : (s₀.re - ρ₀.re) / ‖s₀ - ρ₀‖ ^ 2 - (s₀.re - ρ₀.re) / R ^ 2 ≤
        (m ρ₀ : ℝ) * ((s₀.re - ρ₀.re) / ‖s₀ - ρ₀‖ ^ 2 - (s₀.re - ρ₀.re) / R ^ 2) :=
      le_mul_of_one_le_left hρ₀_term_nn (by exact_mod_cast hmρ₀_ge)
    exact h1.trans (Finset.single_le_sum hterm_nn hρ₀_mem)
  linarith

/-- Dropping all zeros from the Blaschke lemma yields `-(logDeriv F s₀).re ≤ 8 * log M / R`. -/
theorem neg_re_logDeriv_le_of_analyticOnNhd_closedBall_drop
    {F : ℂ → ℂ} {s₀ : ℂ} {R M : ℝ} (hR : 0 < R) (hM : 2 ≤ M)
    (hF_an : AnalyticOnNhd ℂ F (closedBall s₀ R))
    (hFs₀_ne : F s₀ ≠ 0)
    (hbound : ∀ z ∈ closedBall s₀ R, ‖F z / F s₀‖ ≤ M)
    (hzero_re : ∀ ρ ∈ closedBall s₀ (R / 2), F ρ = 0 → ρ.re < s₀.re) :
    -(logDeriv F s₀).re ≤ 8 * Real.log M / R := by
  by_cases hex : ∃ ρ₀ ∈ closedBall s₀ (R / 2), F ρ₀ = 0
  · obtain ⟨ρ₀, hρ₀_ball, hρ₀_zero⟩ := hex
    have h := neg_re_logDeriv_le_of_analyticOnNhd_closedBall hR hM hF_an hFs₀_ne hbound hzero_re
      ρ₀ hρ₀_ball hρ₀_zero
    have hlt : ρ₀.re < s₀.re := hzero_re ρ₀ hρ₀_ball hρ₀_zero
    have hdist : ‖s₀ - ρ₀‖ ≤ R / 2 := by
      rw [norm_sub_rev]; simpa only [mem_closedBall, dist_eq_norm] using hρ₀_ball
    have hpos : 0 < ‖s₀ - ρ₀‖ := norm_pos_iff.mpr fun h0 ↦ by
      have := congrArg Complex.re (sub_eq_zero.mp h0); linarith
    have hterm_nn : 0 ≤ (s₀.re - ρ₀.re) / ‖s₀ - ρ₀‖ ^ 2 - (s₀.re - ρ₀.re) / R ^ 2 := by
      rw [sub_nonneg]
      exact div_le_div_of_nonneg_left (by linarith) (sq_pos_of_pos hpos)
        (by nlinarith [norm_nonneg (s₀ - ρ₀)])
    linarith
  · push Not at hex
    have hsc : IsSimplyConnected (ball s₀ (R / 2)) := by
      have : ContractibleSpace (ball s₀ (R / 2)) := contractibleSpace_ball (by positivity)
      exact SimplyConnectedSpace.ofContractible _
    obtain ⟨LogF, hLd, hLeq⟩ := TauCeti.exists_differentiableOn_eqOn_exp_comp hsc isOpen_ball
      (hF_an.differentiableOn.mono
        (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))))
      (by rintro ⟨z, hz, hz0⟩; exact hex z (ball_subset_closedBall hz) hz0)
    set L₀ : ℂ → ℂ := fun w ↦ LogF (s₀ + w) - LogF s₀
    have hL₀_diff : DifferentiableOn ℂ L₀ (ball 0 (R / 2)) := fun w hw ↦ by
      have hsw : s₀ + w ∈ ball s₀ (R / 2) := by
        simpa only [mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero] using hw
      have hcomp : DifferentiableAt ℂ (fun u ↦ LogF (s₀ + u)) w :=
        ((hLd (s₀ + w) hsw).differentiableAt (isOpen_ball.mem_nhds hsw)).comp w
          (differentiableAt_id.const_add s₀)
      exact (hcomp.sub_const (LogF s₀)).differentiableWithinAt
    have hlogM_pos : 0 < Real.log M := Real.log_pos (by linarith)
    have hLeq' : ∀ z ∈ ball s₀ (R / 2), Complex.exp (LogF z) = F z := hLeq
    have hL₀_re : Set.MapsTo L₀ (ball 0 (R / 2)) {z | z.re ≤ Real.log M} := fun w hw ↦ by
      have hsw : s₀ + w ∈ ball s₀ (R / 2) := by
        simpa only [mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero] using hw
      have hsw_R : s₀ + w ∈ closedBall s₀ R :=
        closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hsw)
      have hs₀_half : s₀ ∈ ball s₀ (R / 2) := mem_ball_self (by positivity)
      have hexp_eq : Complex.exp (L₀ w) = F (s₀ + w) / F s₀ := by
        dsimp only [L₀]; rw [Complex.exp_sub, hLeq' _ hsw, hLeq' _ hs₀_half]
      have hnorm_exp : Real.exp (L₀ w).re = ‖F (s₀ + w) / F s₀‖ := by
        rw [← Complex.norm_exp, hexp_eq]
      rw [Set.mem_ofPred_eq, ← Real.log_exp (L₀ w).re, hnorm_exp]
      exact Real.log_le_log
        (norm_pos_iff.mpr (div_ne_zero (hex _ (ball_subset_closedBall hsw)) hFs₀_ne))
        (hbound _ hsw_R)
    have hL₀_sphere : ∀ w ∈ sphere (0 : ℂ) (R / 4), ‖L₀ w‖ ≤ 2 * Real.log M := fun w hw ↦ by
      have hwn : ‖w‖ = R / 4 := by simpa only [mem_sphere, dist_zero_right] using hw
      have hw_ball : w ∈ ball (0 : ℂ) (R / 2) := by rw [mem_ball, dist_zero_right, hwn]; linarith
      have hbc := Complex.borelCaratheodory_zero hlogM_pos hL₀_diff hL₀_re (by positivity)
        hw_ball (by simp [L₀])
      rw [hwn] at hbc
      exact hbc.trans_eq (by field_simp [hR.ne']; ring)
    have hdiffcl_L₀ : DiffContOnCl ℂ L₀ (ball 0 (R / 4)) := by
      have hsub : closedBall (0 : ℂ) (R / 4) ⊆ ball (0 : ℂ) (R / 2) :=
        closedBall_subset_ball (by linarith)
      exact ⟨hL₀_diff.mono (ball_subset_closedBall.trans hsub),
        hL₀_diff.continuousOn.mono (by rw [closure_ball (0 : ℂ) (by positivity)]; exact hsub)⟩
    have hderiv_bd : ‖deriv L₀ 0‖ ≤ 8 * Real.log M / R :=
      (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity) hdiffcl_L₀
        hL₀_sphere).trans_eq (by field_simp [hR.ne']; ring)
    have hs₀_half : s₀ ∈ ball s₀ (R / 2) := mem_ball_self (by positivity)
    have hderiv_L₀ : deriv L₀ 0 = logDeriv F s₀ := by
      have h1 : HasDerivAt LogF (deriv LogF s₀) s₀ :=
        ((hLd s₀ hs₀_half).differentiableAt (isOpen_ball.mem_nhds hs₀_half)).hasDerivAt
      have h1' : HasDerivAt LogF (deriv LogF (s₀ + 0)) (s₀ + 0) := by simpa only [add_zero] using h1
      have h3 : HasDerivAt L₀ (deriv LogF (s₀ + 0) * 1) 0 :=
        (h1'.comp 0 ((hasDerivAt_id 0).const_add s₀)).sub_const (LogF s₀)
      rw [h3.deriv, add_zero, mul_one]
      exact TauCeti.deriv_eq_logDeriv_of_eqOn_exp_comp isOpen_ball hLd hLeq hs₀_half
    calc -(logDeriv F s₀).re = (-deriv L₀ 0).re := by rw [hderiv_L₀, neg_re]
      _ ≤ ‖-deriv L₀ 0‖ := Complex.re_le_norm _
      _ = ‖deriv L₀ 0‖ := norm_neg _
      _ ≤ 8 * Real.log M / R := hderiv_bd

/-- **Zero-free Borel–Carathéodory–Cauchy logarithmic-derivative bound on an inner ball:**
if `F` is holomorphic and nonvanishing on `ball s₀ r` with `‖F z / F s₀‖ ≤ M` (`M ≥ 2`), then
for every `z ∈ closedBall s₀ (r / 2)` we have `‖logDeriv F z‖ ≤ 24 * log M / r`. -/
theorem norm_logDeriv_le_of_zero_free_ball
    {F : ℂ → ℂ} {s₀ : ℂ} {r M : ℝ} (hr : 0 < r) (hM : 2 ≤ M)
    (hF_diff : DifferentiableOn ℂ F (ball s₀ r))
    (hF_ne : ∀ z ∈ ball s₀ r, F z ≠ 0)
    (hbound : ∀ z ∈ ball s₀ r, ‖F z / F s₀‖ ≤ M)
    {z : ℂ} (hz : z ∈ closedBall s₀ (r / 2)) :
    ‖logDeriv F z‖ ≤ 24 * Real.log M / r := by
  have hsc : IsSimplyConnected (ball s₀ r) := by
    have : ContractibleSpace (ball s₀ r) := contractibleSpace_ball hr
    exact SimplyConnectedSpace.ofContractible _
  obtain ⟨LogF, hLd, hLeq⟩ := TauCeti.exists_differentiableOn_eqOn_exp_comp hsc isOpen_ball
    hF_diff (by rintro ⟨w, hw, hw0⟩; exact hF_ne w hw hw0)
  set L₀ : ℂ → ℂ := fun w ↦ LogF (s₀ + w) - LogF s₀
  have hL₀_diff : DifferentiableOn ℂ L₀ (ball 0 r) := fun w hw ↦ by
    have hsw : s₀ + w ∈ ball s₀ r := by
      simpa only [mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero] using hw
    have hcomp : DifferentiableAt ℂ (fun u ↦ LogF (s₀ + u)) w :=
      ((hLd (s₀ + w) hsw).differentiableAt (isOpen_ball.mem_nhds hsw)).comp w
        (differentiableAt_id.const_add s₀)
    exact (hcomp.sub_const (LogF s₀)).differentiableWithinAt
  have hlogM_pos : 0 < Real.log M := Real.log_pos (by linarith)
  have hLeq' : ∀ w ∈ ball s₀ r, Complex.exp (LogF w) = F w := hLeq
  have hFs₀_ne : F s₀ ≠ 0 := hF_ne s₀ (mem_ball_self hr)
  have hL₀_re : Set.MapsTo L₀ (ball 0 r) {w | w.re ≤ Real.log M} := fun w hw ↦ by
    have hsw : s₀ + w ∈ ball s₀ r := by
      simpa only [mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero] using hw
    have hexp_eq : Complex.exp (L₀ w) = F (s₀ + w) / F s₀ := by
      dsimp only [L₀]; rw [Complex.exp_sub, hLeq' _ hsw, hLeq' _ (mem_ball_self hr)]
    have hnorm_exp : Real.exp (L₀ w).re = ‖F (s₀ + w) / F s₀‖ := by
      rw [← Complex.norm_exp, hexp_eq]
    rw [Set.mem_ofPred_eq, ← Real.log_exp (L₀ w).re, hnorm_exp]
    exact Real.log_le_log (norm_pos_iff.mpr (div_ne_zero (hF_ne _ hsw) hFs₀_ne)) (hbound _ hsw)
  have hz_norm : ‖z - s₀‖ ≤ r / 2 := by simpa only [mem_closedBall, dist_eq_norm] using hz
  have hL₀_sphere : ∀ w ∈ sphere (z - s₀) (r / 4), ‖L₀ w‖ ≤ 6 * Real.log M := fun w hw ↦ by
    have hw_dist : ‖w - (z - s₀)‖ = r / 4 := by simpa only [mem_sphere, dist_eq_norm] using hw
    have hw_le : ‖w‖ ≤ 3 * r / 4 := by
      have htri := norm_le_norm_sub_add w (z - s₀)
      linarith
    have hw_ball : w ∈ ball (0 : ℂ) r := by rw [mem_ball, dist_zero_right]; linarith
    have hbc := Complex.borelCaratheodory_zero hlogM_pos hL₀_diff hL₀_re hr hw_ball (by simp [L₀])
    have hden : r / 4 ≤ r - ‖w‖ := by linarith
    have hnum : 2 * Real.log M * ‖w‖ ≤ 2 * Real.log M * (3 * r / 4) :=
      mul_le_mul_of_nonneg_left hw_le (by positivity)
    calc ‖L₀ w‖ ≤ 2 * Real.log M * ‖w‖ / (r - ‖w‖) := hbc
      _ ≤ (2 * Real.log M * (3 * r / 4)) / (r / 4) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = 6 * Real.log M := by field_simp [hr.ne']; ring
  have hsub : closedBall (z - s₀) (r / 4) ⊆ ball (0 : ℂ) r := fun w hw ↦ by
    have hw_d : ‖w - (z - s₀)‖ ≤ r / 4 := by simpa only [mem_closedBall, dist_eq_norm] using hw
    have htri := norm_le_norm_sub_add w (z - s₀)
    rw [mem_ball, dist_zero_right]; linarith
  have hdiffcl : DiffContOnCl ℂ L₀ (ball (z - s₀) (r / 4)) :=
    ⟨hL₀_diff.mono (ball_subset_closedBall.trans hsub),
      hL₀_diff.continuousOn.mono (by rw [closure_ball (z - s₀) (by positivity)]; exact hsub)⟩
  have hderiv_bd : ‖deriv L₀ (z - s₀)‖ ≤ 24 * Real.log M / r :=
    (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity) hdiffcl
      hL₀_sphere).trans_eq (by field_simp [hr.ne']; ring)
  have hz_ball : z ∈ ball s₀ r := closedBall_subset_ball (by linarith) hz
  have hderiv_eq : deriv L₀ (z - s₀) = logDeriv F z := by
    have h1 : HasDerivAt LogF (deriv LogF z) z :=
      ((hLd z hz_ball).differentiableAt (isOpen_ball.mem_nhds hz_ball)).hasDerivAt
    have h1' : HasDerivAt LogF (deriv LogF (s₀ + (z - s₀))) (s₀ + (z - s₀)) := by
      simpa only [add_sub_cancel] using h1
    have h3 : HasDerivAt L₀ (deriv LogF (s₀ + (z - s₀)) * 1) (z - s₀) :=
      (h1'.comp (z - s₀) ((hasDerivAt_id (z - s₀)).const_add s₀)).sub_const (LogF s₀)
    rw [h3.deriv, add_sub_cancel, mul_one]
    exact TauCeti.deriv_eq_logDeriv_of_eqOn_exp_comp isOpen_ball hLd hLeq hz_ball
  rwa [← hderiv_eq]


/-- Iterative Borel–Carathéodory ratio chaining along a sequence of overlapping disks of radius `r`
with step size `≤ r / 2`: if `F` is holomorphic, nonvanishing, and bounded by `U` on each
`ball (c j) r`, and `U / ‖F (c 0)‖ ≤ M₀` with `2 ≤ M₀`, then `U / ‖F (c k)‖ ≤ M₀ ^ (3 ^ k)`. -/
theorem borelCaratheodory_ratio_chain {F : ℂ → ℂ} {r U : ℝ} (hr : 0 < r) (hU : 0 < U)
    {k : ℕ} {c : ℕ → ℂ} {M₀ : ℝ} (hM₀ : 2 ≤ M₀)
    (hdiff : ∀ j ≤ k, DifferentiableOn ℂ F (ball (c j) r))
    (hF : ∀ j ≤ k, ∀ z ∈ ball (c j) r, F z ≠ 0 ∧ ‖F z‖ ≤ U)
    (hstep : ∀ j < k, c (j + 1) ∈ closedBall (c j) (r / 2))
    (hbase : U / ‖F (c 0)‖ ≤ M₀) :
    U / ‖F (c k)‖ ≤ M₀ ^ (3 ^ k) := by
  induction k with
  | zero => simpa using hbase
  | succ k ih =>
    have hMk : U / ‖F (c k)‖ ≤ M₀ ^ (3 ^ k) :=
      ih (fun j hj ↦ hdiff j (Nat.le_succ_of_le hj))
        (fun j hj ↦ hF j (Nat.le_succ_of_le hj))
        (fun j hj ↦ hstep j (Nat.lt_succ_of_lt hj))
    set Mk : ℝ := M₀ ^ (3 ^ k)
    have hMk_ge2 : 2 ≤ Mk :=
      hM₀.trans (le_self_pow₀ (by linarith) (pow_ne_zero k (by norm_num)))
    have hsc : IsSimplyConnected (ball (c k) r) := by
      have : ContractibleSpace (ball (c k) r) := contractibleSpace_ball hr
      exact SimplyConnectedSpace.ofContractible _
    obtain ⟨LogF, hLd, hLeq⟩ := TauCeti.exists_differentiableOn_eqOn_exp_comp hsc isOpen_ball
      (hdiff k (Nat.le_succ k)) (by rintro ⟨w, hw, hw0⟩; exact (hF k (Nat.le_succ k) w hw).1 hw0)
    set L₀ : ℂ → ℂ := fun w ↦ LogF (c k + w) - LogF (c k)
    have hL₀_diff : DifferentiableOn ℂ L₀ (ball 0 r) := fun w hw ↦ by
      have hsw : c k + w ∈ ball (c k) r := by
        simpa only [mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero] using hw
      exact (((hLd (c k + w) hsw).differentiableAt (isOpen_ball.mem_nhds hsw)).comp w
        (differentiableAt_id.const_add (c k))).sub_const (LogF (c k)) |>.differentiableWithinAt
    have hLeq' : ∀ w ∈ ball (c k) r, Complex.exp (LogF w) = F w := hLeq
    have hFck_ne : F (c k) ≠ 0 := (hF k (Nat.le_succ k) (c k) (mem_ball_self hr)).1
    have hL₀_re : Set.MapsTo L₀ (ball 0 r) {w | w.re ≤ Real.log Mk} := fun w hw ↦ by
      have hsw : c k + w ∈ ball (c k) r := by
        simpa only [mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero] using hw
      have hexp_eq : Complex.exp (L₀ w) = F (c k + w) / F (c k) := by
        dsimp only [L₀]; rw [Complex.exp_sub, hLeq' _ hsw, hLeq' _ (mem_ball_self hr)]
      have hnorm_exp : Real.exp (L₀ w).re = ‖F (c k + w)‖ / ‖F (c k)‖ := by
        rw [← Complex.norm_exp, hexp_eq, norm_div]
      rw [Set.mem_ofPred_eq, ← Real.log_exp (L₀ w).re, hnorm_exp]
      have hrat : ‖F (c k + w)‖ / ‖F (c k)‖ ≤ Mk :=
        (div_le_div_of_nonneg_right (hF k (Nat.le_succ k) _ hsw).2 (norm_nonneg _)).trans hMk
      exact Real.log_le_log (div_pos (norm_pos_iff.mpr (hF k (Nat.le_succ k) _ hsw).1)
        (norm_pos_iff.mpr hFck_ne)) hrat
    have hstep_k : c (k + 1) - c k ∈ ball (0 : ℂ) r := by
      have hd : ‖c (k + 1) - c k‖ ≤ r / 2 := by
        simpa only [mem_closedBall, dist_eq_norm] using hstep k (Nat.lt_succ_self k)
      rw [mem_ball, dist_zero_right]; linarith
    have hlogMk_pos : 0 < Real.log Mk := Real.log_pos (by linarith)
    have hbc := Complex.borelCaratheodory_zero hlogMk_pos hL₀_diff hL₀_re hr
      hstep_k (by simp [L₀])
    have hw_le : ‖c (k + 1) - c k‖ ≤ r / 2 := by
      simpa only [mem_closedBall, dist_eq_norm] using hstep k (Nat.lt_succ_self k)
    have hL₀_bd : ‖L₀ (c (k + 1) - c k)‖ ≤ 2 * Real.log Mk := by
      calc ‖L₀ (c (k + 1) - c k)‖
          ≤ 2 * Real.log Mk * ‖c (k + 1) - c k‖ / (r - ‖c (k + 1) - c k‖) := hbc
        _ ≤ (2 * Real.log Mk * (r / 2)) / (r / 2) :=
            div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_left hw_le (by positivity)) (by positivity) (by linarith)
        _ = 2 * Real.log Mk := by field_simp [hr.ne']
    have hratio_step : ‖F (c k)‖ / ‖F (c (k + 1))‖ ≤ Mk ^ 2 := by
      have hmem_next : c (k + 1) ∈ ball (c k) r :=
        closedBall_subset_ball (by linarith) (hstep k (Nat.lt_succ_self k))
      have hexp_step : Complex.exp (-L₀ (c (k + 1) - c k)) = F (c k) / F (c (k + 1)) := by
        dsimp only [L₀]
        rw [neg_sub, Complex.exp_sub, hLeq' _ (mem_ball_self hr), add_sub_cancel,
          hLeq' _ hmem_next]
      have hnorm_step : ‖F (c k)‖ / ‖F (c (k + 1))‖ =
          Real.exp (-L₀ (c (k + 1) - c k)).re := by
        rw [← Complex.norm_exp, hexp_step, norm_div]
      rw [hnorm_step, show Mk ^ 2 = Real.exp (2 * Real.log Mk) by
        rw [mul_comm, Real.exp_mul, Real.exp_log (by linarith), Real.rpow_two]]
      refine Real.exp_le_exp.mpr ?_
      calc (-L₀ (c (k + 1) - c k)).re ≤ ‖-L₀ (c (k + 1) - c k)‖ := Complex.re_le_norm _
        _ = ‖L₀ (c (k + 1) - c k)‖ := norm_neg _
        _ ≤ 2 * Real.log Mk := hL₀_bd
    have hFck_pos : 0 < ‖F (c k)‖ := norm_pos_iff.mpr hFck_ne
    have hpow_eq : M₀ ^ (3 ^ (k + 1)) = Mk * Mk ^ 2 := by
      dsimp only [Mk]; rw [← pow_succ', pow_succ, pow_mul, pow_succ]
    rw [hpow_eq]
    calc U / ‖F (c (k + 1))‖ = (U / ‖F (c k)‖) * (‖F (c k)‖ / ‖F (c (k + 1))‖) := by
          field_simp [hFck_pos.ne']
      _ ≤ Mk * Mk ^ 2 := mul_le_mul hMk hratio_step (by positivity) (by positivity)

end ComplexAnalysisHelpers

/-! ### 2. Inverse Bound, Pole Bound, and 3-4-1 Inequality for Unitary Hecke L-Functions -/

section UnitaryHeckeZfr

variable {K : Type*} [Field K] [NumberField K]

private lemma norm_inv_LSeries_le_norm_dedekindZetaC
    (w : UnitaryIdealWeight K) {s : ℂ} (hs1 : 1 < s.re) :
    ‖(LSeries (normCoeff K w.toIdealArithmeticFunction) s)⁻¹‖ ≤
      ‖dedekindZetaC K (s.re : ℂ)‖ := by
  have hsum_w : Summable (idealTerm K w.1.toIdealArithmeticFunction s) := by
    rw [← UnitaryIdealWeight.toIdealArithmeticFunction_eq_val]
    exact summable_idealTerm_of_unitary_of_one_lt_re w hs1
  have hsum_1 : Summable (idealTerm K (1 : MultiplicativeIdealWeight K).toIdealArithmeticFunction
      (s.re : ℂ)) := by
    rw [← UnitaryIdealWeight.val_one (K := K),
      ← UnitaryIdealWeight.toIdealArithmeticFunction_eq_val]
    exact summable_idealTerm_of_unitary_of_one_lt_re 1 (by simpa using hs1)
  have hexp_w := w.1.exp_tsum_neg_log_one_sub_eq_LSeries hsum_w
  have hexp_1 := (1 : MultiplicativeIdealWeight K).exp_tsum_neg_log_one_sub_eq_LSeries hsum_1
  have hlog_w := w.1.summable_neg_log_one_sub hsum_w
  have hlog_1 := (1 : MultiplicativeIdealWeight K).summable_neg_log_one_sub hsum_1
  have hterm_le : ∀ P : HeightOneSpectrum (𝓞 K),
      -(-Complex.log (1 - w.1 P.asIdeal / (Ideal.absNorm P.asIdeal : ℂ) ^ s)).re ≤
        (-Complex.log (1 - (1 : MultiplicativeIdealWeight K) P.asIdeal /
          (Ideal.absNorm P.asIdeal : ℂ) ^ (s.re : ℂ))).re := by
    intro P
    have hN2 : (2 : ℝ) ≤ (Ideal.absNorm P.asIdeal : ℝ) := TauCeti.two_le_absNorm_asIdeal_real P
    have hNpos : (0 : ℝ) < (Ideal.absNorm P.asIdeal : ℝ) := by linarith
    have hNnat : 0 < Ideal.absNorm P.asIdeal := by exact_mod_cast hNpos
    set r : ℝ := ((Ideal.absNorm P.asIdeal : ℝ) ^ s.re)⁻¹
    have hr_pos : 0 < r := inv_pos.mpr (Real.rpow_pos_of_pos hNpos _)
    have hr_lt1 : r < 1 := by
      dsimp only [r]
      rw [inv_lt_one_iff₀]; right
      calc (1 : ℝ) < 2 := by norm_num
        _ ≤ (Ideal.absNorm P.asIdeal : ℝ) := hN2
        _ = (Ideal.absNorm P.asIdeal : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (Ideal.absNorm P.asIdeal : ℝ) ^ s.re :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) hs1.le
    set z : ℂ := w.1 P.asIdeal / (Ideal.absNorm P.asIdeal : ℂ) ^ s
    have hz_norm : ‖z‖ ≤ r := by
      dsimp only [z, r]
      rw [norm_div, Complex.norm_natCast_cpow_of_pos hNnat, ← one_div]
      exact div_le_div_of_nonneg_right (w.norm_le_one _) (Real.rpow_nonneg hNpos.le _)
    have h1z_pos : 0 < ‖1 - z‖ := by
      have h : 1 - ‖z‖ ≤ ‖1 - z‖ := by
        simpa only [norm_one] using norm_sub_norm_le (1 : ℂ) z
      linarith
    have h1z_le : ‖1 - z‖ ≤ 1 + r := (norm_sub_le (1 : ℂ) z).trans (by rw [norm_one]; linarith)
    have h1mr_pos : 0 < 1 - r := by linarith
    have hre_lhs : -(-Complex.log (1 - z)).re = Real.log ‖1 - z‖ := by
      rw [Complex.neg_re, neg_neg, Complex.log_re]
    have h1_arg : (1 : ℂ) - (1 : MultiplicativeIdealWeight K) P.asIdeal /
        (Ideal.absNorm P.asIdeal : ℂ) ^ (s.re : ℂ) = ((1 - r : ℝ) : ℂ) := by
      rw [MultiplicativeIdealWeight.one_apply, ite_eq_right P.ne_bot,
        ← Complex.ofReal_natCast, ← Complex.ofReal_cpow hNpos.le,
        ← Complex.ofReal_one, ← Complex.ofReal_div, ← Complex.ofReal_sub, one_div]
    have hre_rhs : (-Complex.log (1 - (1 : MultiplicativeIdealWeight K) P.asIdeal /
        (Ideal.absNorm P.asIdeal : ℂ) ^ (s.re : ℂ))).re = Real.log (1 - r)⁻¹ := by
      rw [h1_arg, Complex.neg_re, ← Complex.ofReal_log h1mr_pos.le, Complex.ofReal_re,
        Real.log_inv]
    rw [hre_lhs, hre_rhs]
    refine Real.log_le_log h1z_pos ?_
    calc ‖1 - z‖ ≤ 1 + r := h1z_le
      _ ≤ (1 - r)⁻¹ := by
          rw [← one_div, le_div_iff₀ h1mr_pos]
          nlinarith [sq_nonneg r]
  have hre_le : -(∑' P : HeightOneSpectrum (𝓞 K),
      -Complex.log (1 - w.1 P.asIdeal / (Ideal.absNorm P.asIdeal : ℂ) ^ s)).re ≤
      (∑' P : HeightOneSpectrum (𝓞 K),
        -Complex.log (1 - (1 : MultiplicativeIdealWeight K) P.asIdeal /
          (Ideal.absNorm P.asIdeal : ℂ) ^ (s.re : ℂ))).re := by
    rw [Complex.re_tsum hlog_w, Complex.re_tsum hlog_1, ← tsum_neg]
    exact (Complex.reCLM.summable hlog_w).neg.tsum_le_tsum hterm_le (Complex.reCLM.summable hlog_1)
  have hζ_eq : LSeries (normCoeff K (1 : MultiplicativeIdealWeight K).toIdealArithmeticFunction)
      (s.re : ℂ) = dedekindZetaC K (s.re : ℂ) := by
    rw [← UnitaryIdealWeight.val_one (K := K),
      ← UnitaryIdealWeight.toIdealArithmeticFunction_eq_val,
      ← unitaryHeckeWeight_one, ← unitaryHeckeL_eq_LSeries _ _ (by simpa using hs1),
      unitaryHeckeL_one]
  rw [UnitaryIdealWeight.toIdealArithmeticFunction_eq_val, ← hexp_w, ← Complex.exp_neg,
    Complex.norm_exp, Complex.neg_re, ← hζ_eq, ← hexp_1, Complex.norm_exp]
  exact Real.exp_le_exp.mpr hre_le

/-- Uniform upper bound `‖L(s, w)⁻¹‖ ≤ C / (s.re - 1)` for `1 < s.re ≤ 2`, valid for every
unitary ideal weight `w : UnitaryIdealWeight K`. -/
theorem exists_inv_norm_LSeries_unitary_le :
    ∃ C > (0 : ℝ), ∀ (w : UnitaryIdealWeight K) {s : ℂ}, 1 < s.re → s.re ≤ 2 →
      ‖(LSeries (normCoeff K w.toIdealArithmeticFunction) s)⁻¹‖ ≤ C / (s.re - 1) := by
  obtain ⟨G, hG_an, -, hG_eq⟩ := exists_analyticOnNhd_sub_one_mul_dedekindZetaC (K := K)
  have hcont : ContinuousOn (fun σ : ℝ ↦ G (σ : ℂ)) (Set.Icc 1 2) :=
    (hG_an.continuousOn.mono fun z hz ↦ hz).comp
      Complex.continuous_ofReal.continuousOn fun σ hσ ↦ by
        change 0 < ((σ : ℂ)).re; simp; linarith [hσ.1]
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  set C : ℝ := max M 0 + 1
  refine ⟨C, by positivity, fun w s hs1 hs2 ↦ ?_⟩
  refine (norm_inv_LSeries_le_norm_dedekindZetaC w hs1).trans ?_
  have hne1 : (s.re : ℂ) ≠ 1 := fun h ↦ by
    have := congrArg Complex.re h; simp at this; linarith
  have hG := hG_eq (s.re : ℂ) (by simpa using zero_lt_one.trans hs1) hne1
  have hnorm_sub : ‖(s.re : ℂ) - 1‖ = s.re - 1 := by
    rw [show (s.re : ℂ) - 1 = ((s.re - 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
  have hmul_norm : (s.re - 1) * ‖dedekindZetaC K (s.re : ℂ)‖ = ‖G (s.re : ℂ)‖ := by
    rw [← hnorm_sub, ← norm_mul, hG]
  rw [le_div_iff₀ (by linarith : 0 < s.re - 1), mul_comm, hmul_norm]
  have hGM := hM s.re ⟨hs1.le, hs2⟩
  dsimp only [C]
  linarith [le_max_left M 0]

/-- Pole upper bound for `-(logDeriv (dedekindZetaC K) σ).re` on `1 < σ ≤ 2`. -/
theorem exists_neg_re_logDeriv_dedekindZetaC_real_le :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
      -(logDeriv (dedekindZetaC K) (σ : ℂ)).re ≤ 1 / (σ - 1) + C₀ := by
  obtain ⟨H, hH_an, -, hH_eq⟩ :=
    exists_analyticOnNhd_logDeriv_dedekindZetaC_sub_inv_one_sub (K := K)
  have hcont : ContinuousOn (fun σ : ℝ ↦ H (σ : ℂ)) (Set.Icc 1 2) := by
    refine (hH_an.continuousOn.comp Complex.continuous_ofReal.continuousOn fun σ hσ ↦ ?_)
    refine ⟨by simp; linarith [hσ.1], ?_⟩
    rcases eq_or_lt_of_le hσ.1 with rfl | hgt
    · exact Or.inl (by simp)
    · exact Or.inr (dedekindZetaC_ne_zero_of_one_le_re (by simpa using hσ.1)
        (fun h ↦ by have := congrArg Complex.re h; simp at this; linarith))
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨max M 0 + 1, by linarith [le_max_right M 0], fun σ hσ1 hσ2 ↦ ?_⟩
  have hne1 : (σ : ℂ) ≠ 1 := fun h ↦ by
    have := congrArg Complex.re h; simp at this; linarith
  have hζne : dedekindZetaC K (σ : ℂ) ≠ 0 :=
    dedekindZetaC_ne_zero_of_one_le_re (by simpa using hσ1.le) hne1
  have hH_val := hH_eq (σ : ℂ) (by simp; linarith) hne1 hζne
  have hre : -(logDeriv (dedekindZetaC K) (σ : ℂ)).re = 1 / (σ - 1) - (H (σ : ℂ)).re := by
    have h1 : logDeriv (dedekindZetaC K) (σ : ℂ) = H (σ : ℂ) + 1 / (1 - (σ : ℂ)) := by
      rw [hH_val]; ring
    rw [h1, add_re]
    have hinv : (1 / (1 - (σ : ℂ))).re = -(1 / (σ - 1)) := by
      rw [show 1 / (1 - (σ : ℂ)) = ((-(1 / (σ - 1)) : ℝ) : ℂ) by
        push_cast; field_simp [show (σ : ℂ) - 1 ≠ 0 from sub_ne_zero.mpr hne1,
          show 1 - (σ : ℂ) ≠ 0 from sub_ne_zero.mpr hne1.symm]; ring,
        Complex.ofReal_re]
    rw [hinv]; ring
  have hHb : -(H (σ : ℂ)).re ≤ M := by
    calc -(H (σ : ℂ)).re ≤ |(H (σ : ℂ)).re| := neg_le_abs _
      _ ≤ ‖H (σ : ℂ)‖ := Complex.abs_re_le_norm _
      _ ≤ M := hM σ ⟨hσ1.le, hσ2⟩
  linarith [le_max_left M 0]

/-- Real-part prime-power expansion of `-logDeriv (unitaryHeckeL χ hχ) s` on `1 < s.re`. -/
private theorem re_neg_logDeriv_unitaryHeckeL_eq_tsum (χ : HeckeCharacter K) (hχ : χ.shift = 0)
    {s : ℂ} (hs : 1 < s.re) :
    Summable (fun pe : HeightOneSpectrum (𝓞 K) × ℕ ↦
      Real.log (Ideal.absNorm pe.1.asIdeal) *
        (((unitaryHeckeWeight χ hχ).1 pe.1.asIdeal /
          (Ideal.absNorm pe.1.asIdeal : ℂ) ^ s) ^ (pe.2 + 1)).re) ∧
    (-(logDeriv (unitaryHeckeL χ hχ) s).re) =
      ∑' pe : HeightOneSpectrum (𝓞 K) × ℕ,
        Real.log (Ideal.absNorm pe.1.asIdeal) *
          (((unitaryHeckeWeight χ hχ).1 pe.1.asIdeal /
            (Ideal.absNorm pe.1.asIdeal : ℂ) ^ s) ^ (pe.2 + 1)).re := by
  set w := unitaryHeckeWeight χ hχ
  have habs : idealAbscissaOfAbsConv K w.1.toIdealArithmeticFunction < s.re :=
    idealAbscissaOfAbsConv_lt_re_of_bounded (C := 1) (fun I ↦ by
      simpa [MultiplicativeIdealWeight.toIdealArithmeticFunction_apply] using w.norm_le_one I.1) hs
  have hlog_eq : logDeriv (unitaryHeckeL χ hχ) s =
      logDeriv (LSeries (normCoeff K w.1.toIdealArithmeticFunction)) s := by
    refine (logDeriv_congr_nhds ?_).eq_of_nhds
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with z hz
    rw [unitaryHeckeL_eq_LSeries χ hχ hz, UnitaryIdealWeight.toIdealArithmeticFunction_eq_val]
  have htsum := w.1.logDeriv_LSeries_eq_tsum_prime_pow habs
  obtain ⟨σ₀, h1σ, hσs⟩ := exists_between hs
  have hsum0 : Summable (idealTerm K w.1.toIdealArithmeticFunction (σ₀ : ℂ)) := by
    rw [← UnitaryIdealWeight.toIdealArithmeticFunction_eq_val]
    exact summable_idealTerm_of_unitary_of_one_lt_re w (by simpa)
  have hcsum_norm := w.1.summable_log_absNorm_mul_norm_prime_pow (s := (σ₀ : ℂ)) (s' := s)
    (by simpa using hσs) hsum0
  have hcsum : Summable fun pe : HeightOneSpectrum (𝓞 K) × ℕ ↦
      Complex.log (Ideal.absNorm pe.1.asIdeal : ℂ) *
        (w.1 pe.1.asIdeal / (Ideal.absNorm pe.1.asIdeal : ℂ) ^ s) ^ (pe.2 + 1) := by
    refine Summable.of_norm (hcsum_norm.congr fun pe ↦ ?_)
    have hN : (1 : ℝ) ≤ (Ideal.absNorm pe.1.asIdeal : ℝ) :=
      one_le_two.trans (TauCeti.two_le_absNorm_asIdeal_real pe.1)
    rw [norm_mul, norm_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_log (by linarith),
      Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg hN)]
  have hcongr (pe : HeightOneSpectrum (𝓞 K) × ℕ) :
      (Complex.log (Ideal.absNorm pe.1.asIdeal : ℂ) *
        (w.1 pe.1.asIdeal / (Ideal.absNorm pe.1.asIdeal : ℂ) ^ s) ^ (pe.2 + 1)).re =
      Real.log (Ideal.absNorm pe.1.asIdeal) *
        ((w.1 pe.1.asIdeal / (Ideal.absNorm pe.1.asIdeal : ℂ) ^ s) ^ (pe.2 + 1)).re := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg _), Complex.re_ofReal_mul]
  refine ⟨(Complex.reCLM.summable hcsum).congr hcongr, ?_⟩
  rw [hlog_eq, htsum, ← Complex.neg_re, ← tsum_neg]
  simp only [neg_neg]
  rw [Complex.re_tsum hcsum]
  exact tsum_congr hcongr

/-- **3-4-1 inequality for unitary Hecke L-functions:** for every unitary Hecke character `χ`
(`χ.shift = 0`), every `σ > 1`, and every `t : ℝ`,
`0 ≤ 3 * (-logDeriv ζ_K(σ)).re + 4 * (-logDeriv L(σ + it, χ)).re +`
`(-logDeriv L(σ + 2it, χ²)).re + C_cond`
where `C_cond ≥ 0` depends only on the finite conductor primes of `χ` (and `C_cond = 0` when
`χ = 1`). -/
theorem three_four_one_unitaryHeckeL (χ : HeckeCharacter K) (hχ : χ.shift = 0) :
    ∃ C_cond ≥ (0 : ℝ), ∀ {σ : ℝ}, 1 < σ → ∀ t : ℝ,
      0 ≤ 3 * (-(logDeriv (dedekindZetaC K) (σ : ℂ)).re) +
          4 * (-(logDeriv (unitaryHeckeL χ hχ) ((σ : ℂ) + (t : ℂ) * I)).re) +
          (-(logDeriv (unitaryHeckeL (χ ^ 2) (by rw [sq, HeckeCharacter.shift_mul, hχ, add_zero]))
            ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * I)).re) + C_cond := by
  have hχ2 : (χ ^ 2).shift = 0 := by rw [sq, HeckeCharacter.shift_mul, hχ, add_zero]
  set S := (finiteConductorModulus χ).support
  set C_cond : ℝ := ∑ P ∈ S, Real.log (Ideal.absNorm P.asIdeal)
  have hC_nn : 0 ≤ C_cond := Finset.sum_nonneg fun P _ ↦
    Real.log_nonneg (one_le_two.trans (TauCeti.two_le_absNorm_asIdeal_real P))
  refine ⟨C_cond, hC_nn, fun {σ} hσ t ↦ ?_⟩
  have h1 := re_neg_logDeriv_unitaryHeckeL_eq_tsum (1 : HeckeCharacter K) HeckeCharacter.shift_one
    (s := (σ : ℂ)) (by simpa using hσ)
  rw [unitaryHeckeL_one] at h1
  have h2 := re_neg_logDeriv_unitaryHeckeL_eq_tsum χ hχ
    (s := (σ : ℂ) + (t : ℂ) * I) (by simp [hσ])
  have h3 := re_neg_logDeriv_unitaryHeckeL_eq_tsum (χ ^ 2) hχ2
    (s := (σ : ℂ) + ((2 * t : ℝ) : ℂ) * I) (by simp [hσ])
  -- Bound the bad-prime mismatch between `(unitaryHeckeWeight χ)^2` and `unitaryHeckeWeight (χ^2)`.
  have hbad_sum : ∑' pe : HeightOneSpectrum (𝓞 K) × ℕ,
      (if pe.1 ∈ S then Real.log (Ideal.absNorm pe.1.asIdeal) *
        (Ideal.absNorm pe.1.asIdeal : ℝ) ^ (-((pe.2 + 1 : ℕ) : ℝ) * σ) else 0) ≤ C_cond := by
    have hP_sum (P : HeightOneSpectrum (𝓞 K)) :
        HasSum (fun e : ℕ ↦ Real.log (Ideal.absNorm P.asIdeal) *
            (Ideal.absNorm P.asIdeal : ℝ) ^ (-((e + 1 : ℕ) : ℝ) * σ))
          (Real.log (Ideal.absNorm P.asIdeal) *
            ((Ideal.absNorm P.asIdeal : ℝ) ^ (-σ) *
              (1 - (Ideal.absNorm P.asIdeal : ℝ) ^ (-σ))⁻¹)) := by
      have hN2 : (2 : ℝ) ≤ (Ideal.absNorm P.asIdeal : ℝ) := TauCeti.two_le_absNorm_asIdeal_real P
      set r : ℝ := (Ideal.absNorm P.asIdeal : ℝ) ^ (-σ)
      have hr_nn : 0 ≤ r := Real.rpow_nonneg (by linarith) _
      have hr_lt : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
      have hgeo := (hasSum_geometric_of_lt_one hr_nn hr_lt).mul_left r
      have hcongr (e : ℕ) :
          r * r ^ e = (Ideal.absNorm P.asIdeal : ℝ) ^ (-((e + 1 : ℕ) : ℝ) * σ) := by
        rw [← pow_succ', show r ^ (e + 1) = (Ideal.absNorm P.asIdeal : ℝ) ^ (-σ * ((e + 1 : ℕ) : ℝ))
          from (Real.rpow_mul_natCast (by linarith) (-σ) (e + 1)).symm]
        congr 1; ring
      simpa only [hcongr] using hgeo.mul_left (Real.log (Ideal.absNorm P.asIdeal))
    have hP_le (P : HeightOneSpectrum (𝓞 K)) :
        Real.log (Ideal.absNorm P.asIdeal) *
          ((Ideal.absNorm P.asIdeal : ℝ) ^ (-σ) * (1 - (Ideal.absNorm P.asIdeal : ℝ) ^ (-σ))⁻¹) ≤
          Real.log (Ideal.absNorm P.asIdeal) := by
      have hN2 : (2 : ℝ) ≤ (Ideal.absNorm P.asIdeal : ℝ) := TauCeti.two_le_absNorm_asIdeal_real P
      have hlog_nn : 0 ≤ Real.log (Ideal.absNorm P.asIdeal) := Real.log_nonneg (by linarith)
      have hr_le : (Ideal.absNorm P.asIdeal : ℝ) ^ (-σ) ≤ 1 / 2 := by
        rw [Real.rpow_neg (by linarith), one_div]
        exact inv_anti₀ zero_lt_two (calc (2 : ℝ) ≤ (Ideal.absNorm P.asIdeal : ℝ) := hN2
          _ = (Ideal.absNorm P.asIdeal : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (Ideal.absNorm P.asIdeal : ℝ) ^ σ :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) hσ.le)
      have hfrac : (Ideal.absNorm P.asIdeal : ℝ) ^ (-σ) *
          (1 - (Ideal.absNorm P.asIdeal : ℝ) ^ (-σ))⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one (by linarith)]
        linarith
      exact mul_le_of_le_one_right hlog_nn hfrac
    have hsum_P (P : HeightOneSpectrum (𝓞 K)) :
        Summable (fun e : ℕ ↦ if P ∈ S then Real.log (Ideal.absNorm P.asIdeal) *
            (Ideal.absNorm P.asIdeal : ℝ) ^ (-((e + 1 : ℕ) : ℝ) * σ) else 0) := by
      by_cases hPS : P ∈ S
      · simp only [hPS, ↓reduceIte]; exact (hP_sum P).summable
      · simp only [hPS, ↓reduceIte]; exact summable_zero
    have hsum_all : Summable fun pe : HeightOneSpectrum (𝓞 K) × ℕ ↦
        if pe.1 ∈ S then Real.log (Ideal.absNorm pe.1.asIdeal) *
          (Ideal.absNorm pe.1.asIdeal : ℝ) ^ (-((pe.2 + 1 : ℕ) : ℝ) * σ) else 0 := by
      refine Summable.of_nonneg_of_le (fun pe ↦ by
        split_ifs
        · exact mul_nonneg (Real.log_nonneg
            (one_le_two.trans (TauCeti.two_le_absNorm_asIdeal_real pe.1)))
            (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        · exact le_rfl) (fun pe ↦ ?_) (h1.1)
      split_ifs
      · have hNpos : (0 : ℝ) < (Ideal.absNorm pe.1.asIdeal : ℝ) :=
          lt_of_lt_of_le zero_lt_two (TauCeti.two_le_absNorm_asIdeal_real pe.1)
        rw [unitaryHeckeWeight_one, UnitaryIdealWeight.val_one, MultiplicativeIdealWeight.one_apply,
          ite_eq_right pe.1.ne_bot, ← Complex.ofReal_natCast, ← Complex.ofReal_cpow hNpos.le,
          ← Complex.ofReal_one, ← Complex.ofReal_div, ← Complex.ofReal_pow, Complex.ofReal_re,
          one_div, ← Real.rpow_neg hNpos.le, ← Real.rpow_mul_natCast hNpos.le]
        exact le_of_eq (by congr 2; ring)
      · have hNpos : (0 : ℝ) < (Ideal.absNorm pe.1.asIdeal : ℝ) :=
          lt_of_lt_of_le zero_lt_two (TauCeti.two_le_absNorm_asIdeal_real pe.1)
        rw [unitaryHeckeWeight_one, UnitaryIdealWeight.val_one, MultiplicativeIdealWeight.one_apply,
          ite_eq_right pe.1.ne_bot, ← Complex.ofReal_natCast, ← Complex.ofReal_cpow hNpos.le,
          ← Complex.ofReal_one, ← Complex.ofReal_div, ← Complex.ofReal_pow, Complex.ofReal_re]
        exact mul_nonneg (Real.log_nonneg (by linarith [TauCeti.two_le_absNorm_asIdeal_real pe.1]))
          (pow_nonneg (div_nonneg zero_le_one (Real.rpow_nonneg hNpos.le _)) _)
    rw [hsum_all.tsum_prod' hsum_P, tsum_eq_sum (s := S) (fun P hP ↦ by simp [hP])]
    refine Finset.sum_le_sum fun P hP ↦ ?_
    simp only [hP, ↓reduceIte, (hP_sum P).tsum_eq]
    exact hP_le P
  -- Now combine the four `tsum`s termwise!
  have hsum_bad : Summable fun pe : HeightOneSpectrum (𝓞 K) × ℕ ↦
      if pe.1 ∈ S then Real.log (Ideal.absNorm pe.1.asIdeal) *
        (Ideal.absNorm pe.1.asIdeal : ℝ) ^ (-((pe.2 + 1 : ℕ) : ℝ) * σ) else 0 := by
    refine Summable.of_nonneg_of_le (fun pe ↦ by
      split_ifs
      · exact mul_nonneg (Real.log_nonneg
          (one_le_two.trans (TauCeti.two_le_absNorm_asIdeal_real pe.1)))
          (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      · exact le_rfl) (fun pe ↦ ?_) h1.1
    have hNpos : (0 : ℝ) < (Ideal.absNorm pe.1.asIdeal : ℝ) :=
      lt_of_lt_of_le zero_lt_two (TauCeti.two_le_absNorm_asIdeal_real pe.1)
    rw [unitaryHeckeWeight_one, UnitaryIdealWeight.val_one, MultiplicativeIdealWeight.one_apply,
      ite_eq_right pe.1.ne_bot, ← Complex.ofReal_natCast, ← Complex.ofReal_cpow hNpos.le,
      ← Complex.ofReal_one, ← Complex.ofReal_div, ← Complex.ofReal_pow, Complex.ofReal_re,
      one_div, ← Real.rpow_neg hNpos.le, ← Real.rpow_mul_natCast hNpos.le]
    split_ifs
    · exact le_of_eq (by congr 2; ring)
    · exact mul_nonneg (Real.log_nonneg (by linarith [TauCeti.two_le_absNorm_asIdeal_real pe.1]))
        (Real.rpow_nonneg hNpos.le _)
  have hterm_nn : ∀ pe : HeightOneSpectrum (𝓞 K) × ℕ,
      0 ≤ 3 * (Real.log (Ideal.absNorm pe.1.asIdeal) *
            (((unitaryHeckeWeight 1 HeckeCharacter.shift_one).1 pe.1.asIdeal /
              (Ideal.absNorm pe.1.asIdeal : ℂ) ^ (σ : ℂ)) ^ (pe.2 + 1)).re) +
          4 * (Real.log (Ideal.absNorm pe.1.asIdeal) *
            (((unitaryHeckeWeight χ hχ).1 pe.1.asIdeal /
              (Ideal.absNorm pe.1.asIdeal : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I)) ^ (pe.2 + 1)).re) +
          (Real.log (Ideal.absNorm pe.1.asIdeal) *
            (((unitaryHeckeWeight (χ ^ 2) hχ2).1 pe.1.asIdeal /
              (Ideal.absNorm pe.1.asIdeal : ℂ) ^
                ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * I)) ^ (pe.2 + 1)).re) +
          (if pe.1 ∈ S then Real.log (Ideal.absNorm pe.1.asIdeal) *
            (Ideal.absNorm pe.1.asIdeal : ℝ) ^ (-((pe.2 + 1 : ℕ) : ℝ) * σ) else 0) := by
    intro pe
    have hNpos : (0 : ℝ) < (Ideal.absNorm pe.1.asIdeal : ℝ) :=
      lt_of_lt_of_le zero_lt_two (TauCeti.two_le_absNorm_asIdeal_real pe.1)
    have hN0 : (Ideal.absNorm pe.1.asIdeal : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by exact_mod_cast hNpos.ne')
    have hlog_nn : 0 ≤ Real.log (Ideal.absNorm pe.1.asIdeal) :=
      Real.log_nonneg (one_le_two.trans (TauCeti.two_le_absNorm_asIdeal_real pe.1))
    set r : ℝ := Real.log (Ideal.absNorm pe.1.asIdeal) *
      (Ideal.absNorm pe.1.asIdeal : ℝ) ^ (-((pe.2 + 1 : ℕ) : ℝ) * σ)
    have hr_nn : 0 ≤ r := mul_nonneg hlog_nn (Real.rpow_nonneg hNpos.le _)
    have h1_val : Real.log (Ideal.absNorm pe.1.asIdeal) *
        (((unitaryHeckeWeight 1 HeckeCharacter.shift_one).1 pe.1.asIdeal /
          (Ideal.absNorm pe.1.asIdeal : ℂ) ^ (σ : ℂ)) ^ (pe.2 + 1)).re = r := by
      rw [unitaryHeckeWeight_one, UnitaryIdealWeight.val_one, MultiplicativeIdealWeight.one_apply,
        ite_eq_right pe.1.ne_bot, ← Complex.ofReal_natCast, ← Complex.ofReal_cpow hNpos.le,
        ← Complex.ofReal_one, ← Complex.ofReal_div, ← Complex.ofReal_pow, Complex.ofReal_re,
        one_div, ← Real.rpow_neg hNpos.le, ← Real.rpow_mul_natCast hNpos.le]
      dsimp only [r]; congr 2; ring
    have hsplit_pow (c : ℂ) (y : ℝ) :
        ((c / (Ideal.absNorm pe.1.asIdeal : ℂ) ^ ((σ : ℂ) + (y : ℂ) * I)) ^ (pe.2 + 1)).re =
          (Ideal.absNorm pe.1.asIdeal : ℝ) ^ (-((pe.2 + 1 : ℕ) : ℝ) * σ) *
            ((c * (Ideal.absNorm pe.1.asIdeal : ℂ) ^ (-((y : ℂ) * I))) ^ (pe.2 + 1)).re := by
      have hdiv : (Ideal.absNorm pe.1.asIdeal : ℂ) ^ (-((σ : ℂ) + (y : ℂ) * I)) =
          (((Ideal.absNorm pe.1.asIdeal : ℝ) ^ (-σ) : ℝ) : ℂ) *
            (Ideal.absNorm pe.1.asIdeal : ℂ) ^ (-((y : ℂ) * I)) := by
        rw [neg_add, Complex.cpow_add _ _ hN0, ← Complex.ofReal_natCast,
          ← Complex.ofReal_neg, ← Complex.ofReal_cpow hNpos.le]
      have hpow_r : (((Ideal.absNorm pe.1.asIdeal : ℝ) ^ (-σ) : ℝ) : ℂ) ^ (pe.2 + 1) =
          (((Ideal.absNorm pe.1.asIdeal : ℝ) ^ (-((pe.2 + 1 : ℕ) : ℝ) * σ) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_pow, ← Real.rpow_mul_natCast hNpos.le]; congr 2; ring
      have hrew : (c / (Ideal.absNorm pe.1.asIdeal : ℂ) ^ ((σ : ℂ) + (y : ℂ) * I)) ^ (pe.2 + 1) =
          (((Ideal.absNorm pe.1.asIdeal : ℝ) ^ (-((pe.2 + 1 : ℕ) : ℝ) * σ) : ℝ) : ℂ) *
            (c * (Ideal.absNorm pe.1.asIdeal : ℂ) ^ (-((y : ℂ) * I))) ^ (pe.2 + 1) := by
        rw [div_eq_mul_inv, ← Complex.cpow_neg, hdiv,
          show c * ((((Ideal.absNorm pe.1.asIdeal : ℝ) ^ (-σ) : ℝ) : ℂ) *
              (Ideal.absNorm pe.1.asIdeal : ℂ) ^ (-((y : ℂ) * I))) =
            (((Ideal.absNorm pe.1.asIdeal : ℝ) ^ (-σ) : ℝ) : ℂ) *
              (c * (Ideal.absNorm pe.1.asIdeal : ℂ) ^ (-((y : ℂ) * I))) by ring,
          mul_pow, hpow_r]
      rw [hrew, Complex.re_ofReal_mul]
    rw [h1_val, hsplit_pow _ t, hsplit_pow _ (2 * t)]
    by_cases hPS : pe.1 ∈ S
    · rw [ite_eq_left hPS]
      have hnot_cop : ¬ (finiteConductorModulus χ).IsCoprimeTo pe.1.asIdeal := fun hc ↦
        (Modulus.isCoprimeTo_iff.mp hc).2 pe.1 hPS dvd_rfl
      have hχ0 : (unitaryHeckeWeight χ hχ).1 pe.1.asIdeal = 0 := by
        rw [val_unitaryHeckeWeight]
        exact heckeMultiplicativeWeight_apply_of_not_isCoprimeTo χ hnot_cop
      rw [hχ0, zero_mul, zero_pow (Nat.succ_ne_zero _), Complex.zero_re, mul_zero, mul_zero,
        mul_zero, add_zero]
      have h3_ge : -1 ≤ (((unitaryHeckeWeight (χ ^ 2) hχ2).1 pe.1.asIdeal *
          (Ideal.absNorm pe.1.asIdeal : ℂ) ^ (-(((2 * t : ℝ) : ℂ) * I))) ^ (pe.2 + 1)).re := by
        have hnorm_le : ‖((unitaryHeckeWeight (χ ^ 2) hχ2).1 pe.1.asIdeal *
            (Ideal.absNorm pe.1.asIdeal : ℂ) ^ (-(((2 * t : ℝ) : ℂ) * I))) ^ (pe.2 + 1)‖ ≤ 1 := by
          rw [norm_pow, norm_mul, ← Complex.ofReal_natCast,
            Complex.norm_cpow_eq_rpow_re_of_pos hNpos]
          simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
            Complex.ofReal_im, Complex.I_im, mul_one, sub_self, neg_zero, Real.rpow_zero, mul_one]
          exact pow_le_one₀ (norm_nonneg _) ((unitaryHeckeWeight (χ ^ 2) hχ2).norm_le_one _)
        linarith [(abs_le.mp ((Complex.abs_re_le_norm _).trans hnorm_le)).1]
      have hr3 : -r ≤ Real.log (Ideal.absNorm pe.1.asIdeal) *
          ((Ideal.absNorm pe.1.asIdeal : ℝ) ^ (-((pe.2 + 1 : ℕ) : ℝ) * σ) *
            (((unitaryHeckeWeight (χ ^ 2) hχ2).1 pe.1.asIdeal *
              (Ideal.absNorm pe.1.asIdeal : ℂ) ^ (-(((2 * t : ℝ) : ℂ) * I))) ^ (pe.2 + 1)).re) := by
        calc -r = r * (-1) := by ring
          _ ≤ r * _ := mul_le_mul_of_nonneg_left h3_ge hr_nn
          _ = _ := by dsimp only [r]; ring
      linarith
    · rw [ite_eq_right hPS, add_zero]
      have hbad : pe.1 ∉ (unitaryHeckeWeight χ hχ).1.badPrimes := by
        rw [badPrimes_unitaryHeckeWeight χ hχ]; exact hPS
      have hnorm1 : ‖(unitaryHeckeWeight χ hχ).1 pe.1.asIdeal‖ = 1 :=
        (unitaryHeckeWeight χ hχ).2 pe.1 hbad
      have hsq_val : (unitaryHeckeWeight (χ ^ 2) hχ2).1 pe.1.asIdeal =
          ((unitaryHeckeWeight χ hχ).1 pe.1.asIdeal) ^ 2 := by
        have hsq := unitaryHeckeWeight_sq_eq_restrictAway χ hχ
        have hpt := congrArg (fun u : UnitaryIdealWeight K ↦ u.1 pe.1.asIdeal) hsq
        rw [UnitaryIdealWeight.val_pow, MultiplicativeIdealWeight.pow_apply _ two_ne_zero,
          UnitaryIdealWeight.val_restrictAway, MultiplicativeIdealWeight.restrictAway_apply] at hpt
        have hprimeTo : pe.1.asIdeal.IsPrimeTo (S : Set (HeightOneSpectrum (𝓞 K))) :=
          Ideal.isPrimeTo_asIdeal_iff.mpr hPS
        rw [ite_eq_left hprimeTo] at hpt
        exact hpt.symm
      set z : ℂ := ((unitaryHeckeWeight χ hχ).1 pe.1.asIdeal *
        (Ideal.absNorm pe.1.asIdeal : ℂ) ^ (-((t : ℂ) * I))) ^ (pe.2 + 1)
      have hz_norm : ‖z‖ = 1 := by
        have hcpow : ‖(Ideal.absNorm pe.1.asIdeal : ℂ) ^ (-((t : ℂ) * I))‖ = 1 := by
          rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hNpos]; simp
        rw [norm_pow, norm_mul, hnorm1, hcpow, mul_one, one_pow]
      have hz2_eq : ((unitaryHeckeWeight (χ ^ 2) hχ2).1 pe.1.asIdeal *
          (Ideal.absNorm pe.1.asIdeal : ℂ) ^ (-(((2 * t : ℝ) : ℂ) * I))) ^ (pe.2 + 1) = z ^ 2 := by
        have hcp : (Ideal.absNorm pe.1.asIdeal : ℂ) ^ (-(((2 * t : ℝ) : ℂ) * I)) =
            ((Ideal.absNorm pe.1.asIdeal : ℂ) ^ (-((t : ℂ) * I))) ^ 2 := by
          rw [sq, ← Complex.cpow_add _ _ hN0]; congr 1; push_cast; ring
        rw [hsq_val, hcp, ← mul_pow, ← pow_mul, mul_comm 2 (pe.2 + 1), pow_mul]
      have hnormsq : z.re ^ 2 + z.im ^ 2 = 1 := by
        have := Complex.sq_norm z
        rw [hz_norm, one_pow, Complex.normSq_apply] at this; linarith
      have htrig : 0 ≤ 3 + 4 * z.re + (z ^ 2).re := by rw [sq, Complex.mul_re]; nlinarith
      rw [hz2_eq]
      have hcomb : 3 * r +
          4 * (Real.log (Ideal.absNorm pe.1.asIdeal) *
            ((Ideal.absNorm pe.1.asIdeal : ℝ) ^ (-((pe.2 + 1 : ℕ) : ℝ) * σ) * z.re)) +
          Real.log (Ideal.absNorm pe.1.asIdeal) *
            ((Ideal.absNorm pe.1.asIdeal : ℝ) ^ (-((pe.2 + 1 : ℕ) : ℝ) * σ) * (z ^ 2).re) =
          r * (3 + 4 * z.re + (z ^ 2).re) := by dsimp only [r]; ring
      rw [hcomb]
      exact mul_nonneg hr_nn htrig
  have htsum_nn : (0 : ℝ) ≤ ∑' pe : HeightOneSpectrum (𝓞 K) × ℕ,
      (3 * (Real.log (Ideal.absNorm pe.1.asIdeal) *
            (((unitaryHeckeWeight 1 HeckeCharacter.shift_one).1 pe.1.asIdeal /
              (Ideal.absNorm pe.1.asIdeal : ℂ) ^ (σ : ℂ)) ^ (pe.2 + 1)).re) +
          4 * (Real.log (Ideal.absNorm pe.1.asIdeal) *
            (((unitaryHeckeWeight χ hχ).1 pe.1.asIdeal /
              (Ideal.absNorm pe.1.asIdeal : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I)) ^ (pe.2 + 1)).re) +
          (Real.log (Ideal.absNorm pe.1.asIdeal) *
            (((unitaryHeckeWeight (χ ^ 2) hχ2).1 pe.1.asIdeal /
              (Ideal.absNorm pe.1.asIdeal : ℂ) ^
                ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * I)) ^ (pe.2 + 1)).re) +
          (if pe.1 ∈ S then Real.log (Ideal.absNorm pe.1.asIdeal) *
            (Ideal.absNorm pe.1.asIdeal : ℝ) ^ (-((pe.2 + 1 : ℕ) : ℝ) * σ) else 0)) :=
    tsum_nonneg hterm_nn
  rw [(((h1.1.mul_left 3).add (h2.1.mul_left 4)).add h3.1).tsum_add hsum_bad,
    ((h1.1.mul_left 3).add (h2.1.mul_left 4)).tsum_add h3.1,
    (h1.1.mul_left 3).tsum_add (h2.1.mul_left 4), tsum_mul_left, tsum_mul_left,
    ← h1.2, ← h2.2, ← h3.2] at htsum_nn
  linarith

/-! ### 3. Polynomial Growth Wrapper for Arbitrary Unitary Hecke Characters -/

/-- For every unitary Hecke character `χ` (`χ.shift = 0`) that is not a pure imaginary norm power,
`unitaryHeckeL χ hχ` has polynomial growth `O((|s.im| + 3) ^ ([K : ℚ] + 2))` on `1/4 ≤ s.re`. -/
theorem exists_norm_unitaryHeckeL_le_of_not_normPow
    {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    (hnt : ∀ t : ℝ, χ ≠ HeckeCharacter.normPow K (Complex.I * t)) :
    ∃ C > (0 : ℝ), ∀ s : ℂ, 1 / 4 ≤ s.re →
      ‖unitaryHeckeL χ hχ s‖ ≤ C * (|s.im| + 3) ^ (Module.finrank ℚ K + 2) := by
  set t₀ : ℝ := heckeAvgImShift χ
  set χ₀ : HeckeCharacter K := χ * HeckeCharacter.normPow K (Complex.I * (-t₀ : ℝ))
  have hcast : Complex.I * ((-t₀ : ℝ) : ℂ) = -(Complex.I * (t₀ : ℂ)) := by push_cast; ring
  have hχ₀_shift : χ₀.shift = 0 := shift_mul_normPow_I_mul hχ (-t₀)
  have hχ₀_avg : heckeAvgImShift χ₀ = 0 := by
    simpa only [χ₀, hcast] using heckeAvgImShift_mul_normPow_neg χ
  have hχ₀_ne : χ₀ ≠ 1 := by
    intro h1; apply hnt t₀
    have hmul := congrArg (· * HeckeCharacter.normPow K (Complex.I * t₀)) h1
    simp only [χ₀, hcast, mul_assoc, ← HeckeCharacter.normPow_add, neg_add_cancel,
      HeckeCharacter.normPow_zero, mul_one, one_mul] at hmul
    exact hmul
  obtain ⟨F, hF_mero, hF_an, hF_eq, C₀, hC₀_pos, hC₀⟩ :=
    exists_analyticOnNhd_LSeries_normalized_with_growth hχ₀_shift hχ₀_avg hχ₀_ne
  have hL_eq : ∀ s : ℂ, 0 < s.re → unitaryHeckeL χ hχ s = F (s + Complex.I * t₀) := by
    intro s hs
    have hχ_eq : χ = χ₀ * HeckeCharacter.normPow K (Complex.I * t₀) := by
      simp only [χ₀, hcast, mul_assoc, ← HeckeCharacter.normPow_add, neg_add_cancel,
        HeckeCharacter.normPow_zero, mul_one]
    have h1 : unitaryHeckeL χ hχ s = unitaryHeckeL χ₀ hχ₀_shift (s + Complex.I * t₀) := by
      have h := unitaryHeckeL_mul_normPow χ₀ hχ₀_shift t₀ s
      convert h using 2
    rw [h1, unitaryHeckeL_def]
    exact meromorphicContinuation_apply hF_mero
      (hF_an.mono fun z (hz : 1 < z.re) ↦ zero_lt_one.trans hz)
      (fun z hz ↦ hF_eq z hz) (hF_an (s + Complex.I * t₀) (by simpa using hs))
  set d : ℕ := Module.finrank ℚ K + 2
  set K_t : ℝ := (1 + |t₀|) ^ d
  refine ⟨C₀ * K_t, by positivity, fun s hs ↦ ?_⟩
  rw [hL_eq s (by linarith)]
  have him_le : |(s + Complex.I * t₀).im| + 3 ≤ (1 + |t₀|) * (|s.im| + 3) := by
    have him : (s + Complex.I * t₀).im = s.im + t₀ := by simp
    rw [him]
    have htri := abs_add_le s.im t₀
    nlinarith [abs_nonneg s.im, abs_nonneg t₀]
  calc ‖F (s + Complex.I * t₀)‖
      ≤ C₀ * (|(s + Complex.I * t₀).im| + 3) ^ d := hC₀ _ (by simpa using hs)
    _ ≤ C₀ * ((1 + |t₀|) * (|s.im| + 3)) ^ d := by
        gcongr
    _ = (C₀ * K_t) * (|s.im| + 3) ^ d := by rw [mul_pow]; dsimp only [K_t]; ring

/-- For `dedekindZetaC K`, on `{s | 1 / 4 ≤ s.re ∧ s.re ≤ 3 ∧ 1 / 2 ≤ |s.im|}`,
`‖dedekindZetaC K s‖ ≤ C * (|s.im| + 3) ^ ([K : ℚ] + 2)`. -/
theorem exists_norm_dedekindZetaC_le_away_from_one :
    ∃ C > (0 : ℝ), ∀ s : ℂ, 1 / 4 ≤ s.re → 1 / 2 ≤ |s.im| →
      ‖dedekindZetaC K s‖ ≤ C * (|s.im| + 3) ^ (Module.finrank ℚ K + 2) := by
  obtain ⟨G, hG_mero, hG_an, hG_eq, -, C_G, hCG_pos, hCG⟩ :=
    exists_analyticOnNhd_sub_one_mul_LSeries_normalized_with_growth (K := K)
      HeckeCharacter.shift_one heckeAvgImShift_one
  have hG_zeta : ∀ s : ℂ, 0 < s.re → s ≠ 1 → G s = (s - 1) * dedekindZetaC K s := by
    intro s hs hs1
    let g : ℂ → ℂ := fun z ↦ G z / (z - 1)
    have hg_mer : Meromorphic g := fun z ↦
      (hG_mero z).div (analyticAt_id.sub analyticAt_const).meromorphicAt
    have hg_an : AnalyticOnNhd ℂ g {z : ℂ | 0 < z.re ∧ z ≠ 1} := fun z ⟨hz0, hz1⟩ ↦
      (hG_an z hz0).div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr hz1)
    have hg_eq : Set.EqOn g (dedekindZeta K) {z : ℂ | 1 < z.re} := fun z hz ↦ by
      have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ by simp [h] at hz
      have h := hG_eq z hz
      rw [unitaryHeckeWeight_one, UnitaryIdealWeight.toIdealArithmeticFunction_one,
        ← dedekindZeta_eq_LSeries_normCoeff_one] at h
      dsimp only [g]; rw [h, mul_div_cancel_left₀ _ hz1]
    have hζ : dedekindZetaC K s = g s := by
      rw [dedekindZetaC_def]
      exact meromorphicContinuation_apply hg_mer
        (hg_an.mono fun z (hz : 1 < z.re) ↦ ⟨zero_lt_one.trans hz, fun h ↦ by simp [h] at hz⟩)
        hg_eq (hg_an s ⟨hs, hs1⟩)
    rw [hζ]; exact (mul_div_cancel₀ _ (sub_ne_zero.mpr hs1)).symm
  -- Also uniform bound for `Re s ≥ 2`:
  have hsum2 := summable_idealTerm_of_unitary_of_one_lt_re (1 : UnitaryIdealWeight K)
    (s := (2 : ℂ)) (by norm_num)
  set C₂ : ℝ := ∑' I : (Ideal (𝓞 K))⁰,
    ‖idealTerm K (1 : UnitaryIdealWeight K).toIdealArithmeticFunction (2 : ℂ) I‖
  have hC₂_nn : 0 ≤ C₂ := tsum_nonneg fun _ ↦ norm_nonneg _
  set d : ℕ := Module.finrank ℚ K + 2
  set C : ℝ := max (2 * C_G) C₂ + 1
  refine ⟨C, by positivity, fun s hs14 him ↦ ?_⟩
  have hpow_ge1 : (1 : ℝ) ≤ (|s.im| + 3) ^ d := one_le_pow₀ (by linarith [abs_nonneg s.im])
  rcases le_or_gt s.re 2 with hle2 | hgt2
  · have hs1 : s ≠ 1 := fun h ↦ by simp [h] at him; linarith
    have hnorm_sub : (1 / 2 : ℝ) ≤ ‖s - 1‖ := by
      have := Complex.abs_im_le_norm (s - 1)
      simp only [Complex.sub_im, Complex.one_im, sub_zero] at this
      linarith
    have hG := hG_zeta s (by linarith) hs1
    have hnorm_G : ‖s - 1‖ * ‖dedekindZetaC K s‖ = ‖G s‖ := by rw [← norm_mul, ← hG]
    have hdiv : ‖dedekindZetaC K s‖ = ‖G s‖ / ‖s - 1‖ := by
      rw [eq_div_iff (by linarith)]; linarith
    rw [hdiv]
    calc ‖G s‖ / ‖s - 1‖ ≤ (C_G * (|s.im| + 3) ^ d) / (1 / 2 : ℝ) :=
          div_le_div₀ (by positivity) (hCG s hs14 (by linarith)) (by norm_num) hnorm_sub
      _ = (2 * C_G) * (|s.im| + 3) ^ d := by ring
      _ ≤ C * (|s.im| + 3) ^ d := by
          gcongr; dsimp only [C]; linarith [le_max_left (2 * C_G) C₂]
  · rw [← unitaryHeckeL_one, unitaryHeckeL_eq_LSeries _ _ (by linarith),
      LSeries_normCoeff K (summable_idealTerm_of_unitary_of_one_lt_re _ (by linarith))]
    have hle : ‖∑' I : (Ideal (𝓞 K))⁰,
        idealTerm K (unitaryHeckeWeight (1 : HeckeCharacter K)
          HeckeCharacter.shift_one).toIdealArithmeticFunction s I‖ ≤ C₂ := by
      rw [unitaryHeckeWeight_one]
      refine tsum_of_norm_bounded hsum2.norm.hasSum fun I ↦ ?_
      have hNpos : 0 < Ideal.absNorm (I : Ideal (𝓞 K)) :=
        Nat.pos_of_ne_zero ((Ideal.absNorm_eq_zero_iff (I := (I : Ideal (𝓞 K)))).not.mpr
          (nonZeroDivisors.coe_ne_zero I))
      simp only [idealTerm_def, norm_div, Complex.norm_natCast_cpow_of_pos hNpos, Complex.re_ofNat]
      exact div_le_div_of_nonneg_left (norm_nonneg _)
        (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hNpos) _)
        (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hNpos) hgt2.le)
    calc _ ≤ C₂ := hle
      _ ≤ C := by dsimp only [C]; linarith [le_max_right (2 * C_G) C₂]
      _ ≤ C * (|s.im| + 3) ^ d := le_mul_of_one_le_right (by positivity) hpow_ge1


end UnitaryHeckeZfr

end TauCeti.LFunctions

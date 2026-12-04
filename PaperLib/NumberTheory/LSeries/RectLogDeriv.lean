/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import TauCeti.Analysis.Contour.Curve.Rectangle

import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Contour.Argument.Rectangle.Basic

/-!
# Logarithmic Derivatives on Rectangles and Littlewood's Argument-Integral Identity

This module establishes two foundational contour-integration tools for analytic functions on closed
rectangles in `namespace PaperLib.LSeries`:

1. **Local pole factorization and two-dimensional `L¹` integrability of `logDeriv f`**:
   if `f` is analytic on an open neighborhood `U` of `[σ₁, σ₂] × [T₁, T₂]` and not identically
   zero on the rectangle, then `f` factors locally as `∏ (s - ρ) ^ m_ρ * q(s)` with `logDeriv q`
   continuous on the rectangle, and both `Re (logDeriv f)` and `Im (logDeriv f)` are integrable
   with respect to two-dimensional Lebesgue measure on `(σ₁, σ₂] × (T₁, T₂]`.
2. **Littlewood's integrated rectangle formula**:
   when `f` has no zeros on the top, bottom, and right edges of `[σ₁, σ₂] × [T₁, T₂]`, integrating
   the rectangular argument principle over `σ' ∈ [σ₁, σ₂]` and applying Fubini's theorem yields
   interval integrability of `t ↦ Real.log ‖f (σ₁ + t * I)‖` together with the exact identity
   relating `2 * π * ∑ ord_z(f) * (z.re - σ₁)` to the boundary integrals of `Real.log ‖f‖`,
   `Re (logDeriv f)`, and `Im (logDeriv f)`.

## Main results

- `PaperLib.LSeries.hasDerivAt_log_norm_horiz`, `PaperLib.LSeries.hasDerivAt_log_norm_vert`:
  real horizontal and vertical Cauchy–Riemann derivatives of `Real.log ‖f (σ + t * I)‖`.
- `PaperLib.LSeries.exists_logDeriv_decomp_rect`: local finite zero-sum decomposition of
  `logDeriv f` on a closed rectangle inside an analytic domain.
- `PaperLib.LSeries.integrable_re_im_logDeriv_rect`: two-dimensional product integrability of
  `Re (logDeriv f)` and `Im (logDeriv f)` on a rectangle.
- `PaperLib.LSeries.littlewood_rectangle_zero_sum`: Littlewood's rectangle zero-sum formula.

## References

- J. E. Littlewood, *Researches in the theory of the Riemann ζ-function*, Proc. London Math. Soc.
  (2) **20** (1922), Records xxii–xxviii.
- E. C. Titchmarsh, *The Theory of the Riemann Zeta-Function*, 2nd ed. (rev. D. R. Heath-Brown),
  Oxford University Press, 1986, ISBN 978-0-19-853369-6, §9.9.
-/

public section

open Complex Filter MeasureTheory Metric Real Set Topology
open scoped Interval

namespace PaperLib.LSeries

/-! ### 1. Poisson Kernel Integrals and Local Pole Factorization on Rectangles -/

private lemma hasDerivAt_arctan_shift_div {d γ u : ℝ} (hd : 0 < d) :
    HasDerivAt (fun x : ℝ ↦ Real.arctan ((x - γ) / d))
      (d / (d ^ 2 + (u - γ) ^ 2)) u := by
  have hlin : HasDerivAt (fun x : ℝ ↦ (x - γ) / d) (1 / d) u :=
    ((hasDerivAt_id u).sub_const γ).div_const d
  refine (hlin.arctan).congr_deriv ?_
  have hd_ne : d ≠ 0 := hd.ne'
  have hden : d ^ 2 + (u - γ) ^ 2 ≠ 0 := by positivity
  field_simp [hd_ne, hden]

private lemma lintegral_poisson_Ioc_le_pi (c γ : ℝ) {a b : ℝ} (hab : a ≤ b) :
    ∫⁻ u in Set.Ioc a b, ENNReal.ofReal (|c| / (c ^ 2 + (u - γ) ^ 2)) ≤
      ENNReal.ofReal Real.pi := by
  by_cases hc : c = 0
  · subst hc
    simp
  · set d : ℝ := |c|
    have hd : 0 < d := abs_pos.mpr hc
    have hsq : c ^ 2 = d ^ 2 := (sq_abs c).symm
    let g : ℝ → ℝ := fun u ↦ d / (d ^ 2 + (u - γ) ^ 2)
    have hg_nn : ∀ u : ℝ, 0 ≤ g u := fun u ↦ by dsimp only [g]; positivity
    have hg_cont : Continuous g := by
      refine continuous_const.div (by fun_prop) fun u ↦ ?_
      positivity
    have hg_int : IntegrableOn g (Set.Ioc a b) volume :=
      hg_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hl_eq : (∫⁻ u in Set.Ioc a b, ENNReal.ofReal (|c| / (c ^ 2 + (u - γ) ^ 2))) =
        ENNReal.ofReal (∫ u in Set.Ioc a b, g u) := by
      simp_rw [hsq]
      exact (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hg_int
        (Eventually.of_forall hg_nn)).symm
    rw [hl_eq, ← intervalIntegral.integral_of_le hab]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ ↦ hasDerivAt_arctan_shift_div hd (γ := γ) (u := u))
      (hg_cont.intervalIntegrable a b)
    rw [hftc]
    refine ENNReal.ofReal_le_ofReal ?_
    have hhi := (Real.arctan_lt_pi_div_two ((b - γ) / d)).le
    have hlo := (Real.neg_pi_div_two_lt_arctan ((a - γ) / d)).le
    linarith

private lemma prod_sub_pow_logDeriv {Z : Finset ℂ} (m : ℂ → ℕ) {z : ℂ}
    (hz : ∀ w ∈ Z, z ≠ w) :
    logDeriv (fun u : ℂ ↦ ∏ w ∈ Z, (u - w) ^ m w) z =
      ∑ w ∈ Z, (m w : ℂ) / (z - w) := by
  induction Z using Finset.cons_induction with
  | empty =>
    simp [logDeriv_const]
  | cons a s has ih =>
    have hza : z ≠ a := hz a (Finset.mem_cons_self a s)
    have hzs : ∀ w ∈ s, z ≠ w := fun w hw ↦ hz w (Finset.mem_cons_of_mem hw)
    have hf_ne : (z - a) ^ m a ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hza)
    have hg_ne : (∏ w ∈ s, (z - w) ^ m w) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun w hw ↦ pow_ne_zero _ (sub_ne_zero.mpr (hzs w hw))
    have hf_d : DifferentiableAt ℂ (fun u : ℂ ↦ (u - a) ^ m a) z := by fun_prop
    have hg_d : DifferentiableAt ℂ (fun u : ℂ ↦ ∏ w ∈ s, (u - w) ^ m w) z :=
      DifferentiableAt.fun_finsetProd fun w _ ↦ by fun_prop
    have hfn : (fun u : ℂ ↦ ∏ w ∈ Finset.cons a s has, (u - w) ^ m w) =
        (fun u : ℂ ↦ (u - a) ^ m a) * (fun u : ℂ ↦ ∏ w ∈ s, (u - w) ^ m w) := by
      ext u
      simp only [Finset.prod_cons, Pi.mul_apply]
    rw [hfn, logDeriv_mul z hf_ne hg_ne hf_d hg_d, Finset.sum_cons, ih hzs]
    congr 1
    rw [logDeriv_apply]
    have hderiv : deriv (fun u : ℂ ↦ (u - a) ^ m a) z = (m a : ℂ) * (z - a) ^ (m a - 1) := by
      simp
    rw [hderiv]
    rcases Nat.eq_zero_or_pos (m a) with hm0 | hmpos
    · simp [hm0]
    · have hsub : z - a ≠ 0 := sub_ne_zero.mpr hza
      have hpow : (z - a) ^ m a = (z - a) ^ (m a - 1) * (z - a) := by
        rw [← pow_succ, Nat.sub_add_cancel hmpos]
      rw [hpow]
      field_simp [hsub, pow_ne_zero _ hsub]

private lemma meromorphicOrderAt_prod_sub_pow_local (S : Finset ℂ) (m : ℂ → ℕ) (z : ℂ) :
    meromorphicOrderAt (fun w : ℂ ↦ ∏ ρ ∈ S, (w - ρ) ^ m ρ) z =
      if z ∈ S then ((m z : ℤ) : WithTop ℤ) else 0 := by
  classical
  induction S using Finset.cons_induction with
  | empty =>
    simp only [Finset.prod_empty, Finset.notMem_empty, ↓reduceIte]
    rw [(analyticAt_const (v := (1 : ℂ))).meromorphicOrderAt_eq,
      (analyticAt_const (v := (1 : ℂ))).analyticOrderAt_eq_zero.mpr one_ne_zero]
    rfl
  | cons a s has ih =>
    have hfn : (fun w : ℂ ↦ ∏ ρ ∈ Finset.cons a s has, (w - ρ) ^ m ρ) =
        (fun w : ℂ ↦ (w - a) ^ m a) * (fun w : ℂ ↦ ∏ ρ ∈ s, (w - ρ) ^ m ρ) := by
      ext w
      simp only [Finset.prod_cons, Pi.mul_apply]
    have hm1 : MeromorphicAt (fun w : ℂ ↦ (w - a) ^ m a) z :=
      ((analyticAt_id.sub analyticAt_const).pow (m a)).meromorphicAt
    have hm2 : MeromorphicAt (fun w : ℂ ↦ ∏ ρ ∈ s, (w - ρ) ^ m ρ) z := by
      have hdiff : Differentiable ℂ (fun w : ℂ ↦ ∏ ρ ∈ s, (w - ρ) ^ m ρ) :=
        Differentiable.fun_finsetProd fun ρ _ ↦ (differentiable_id.sub_const ρ).pow (m ρ)
      exact (hdiff.analyticAt z).meromorphicAt
    rw [hfn, meromorphicOrderAt_mul hm1 hm2, ih]
    have hpow_ord : meromorphicOrderAt (fun w : ℂ ↦ (w - a) ^ m a) z =
        if z = a then ((m a : ℤ) : WithTop ℤ) else 0 := by
      have hsub_an : AnalyticAt ℂ (fun w : ℂ ↦ w - a) z := analyticAt_id.sub analyticAt_const
      change meromorphicOrderAt ((fun w : ℂ ↦ w - a) ^ m a) z = _
      rw [meromorphicOrderAt_pow hsub_an.meromorphicAt]
      by_cases hza : z = a
      · subst hza
        simp [meromorphicOrderAt_id_sub_const]
      · simp only [hza, ↓reduceIte]
        have hnz : z - a ≠ 0 := sub_ne_zero.mpr hza
        have h0 : meromorphicOrderAt (fun w : ℂ ↦ w - a) z = 0 := by
          rw [hsub_an.meromorphicOrderAt_eq, hsub_an.analyticOrderAt_eq_zero.mpr hnz]
          rfl
        simp [h0]
    rw [hpow_ord]
    by_cases hza : z = a
    · subst hza
      simp [has]
    · simp only [Finset.mem_cons, hza, false_or, ↓reduceIte, zero_add]

/-- Local finite zero-sum decomposition of `logDeriv f` on any closed rectangle inside an open
analytic domain where `f` is not identically zero. -/
theorem exists_logDeriv_decomp_rect {f : ℂ → ℂ} {U : Set ℂ} {z w : ℂ}
    (hU : IsOpen U) (hRU : Complex.Rectangle z w ⊆ U) (hf : AnalyticOnNhd ℂ f U)
    (hnz : ∃ z₀ ∈ Complex.Rectangle z w, f z₀ ≠ 0) :
    ∃ (Z : Finset ℂ) (q : ℂ → ℂ),
      (∀ s ∈ Z, s ∈ U ∧ f s = 0 ∧ 0 < analyticOrderNatAt f s) ∧
      (∀ s ∈ Complex.Rectangle z w, f s = 0 → s ∈ Z) ∧
      ContinuousOn (logDeriv q) (Complex.Rectangle z w) ∧
      ∀ s ∈ Complex.Rectangle z w, s ∉ Z →
        logDeriv f s =
          (∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / (s - ρ)) + logDeriv q s := by
  classical
  have hR_comp : IsCompact (Complex.Rectangle z w) := isCompact_uIcc.reProdIm isCompact_uIcc
  obtain ⟨δ, hδ, hWcl_sub⟩ := hR_comp.exists_cthickening_subset_open hU hRU
  set δ' : ℝ := δ / 2
  have hδ' : 0 < δ' := half_pos hδ
  set V : Set ℂ := Metric.thickening δ' (Complex.Rectangle z w)
  set K : Set ℂ := Metric.cthickening δ' (Complex.Rectangle z w)
  set W : Set ℂ := Metric.thickening δ (Complex.Rectangle z w)
  have hRV : Complex.Rectangle z w ⊆ V := Metric.self_subset_thickening hδ' _
  have hVK : V ⊆ K := Metric.thickening_subset_cthickening δ' _
  have hKW : K ⊆ W := Metric.cthickening_subset_thickening' hδ (by dsimp [δ']; linarith) _
  have hWU : W ⊆ U := (Metric.thickening_subset_cthickening δ _).trans hWcl_sub
  have hW_conn : IsPreconnected W := ((Complex.convex_rectangle z w).thickening δ).isPreconnected
  have hfW : AnalyticOnNhd ℂ f W := hf.mono hWU
  obtain ⟨z₀, hz₀R, hfz₀⟩ := hnz
  have hz₀W : z₀ ∈ W := hKW (hVK (hRV hz₀R))
  have hord_z₀ : analyticOrderAt f z₀ = 0 := (hfW z₀ hz₀W).analyticOrderAt_eq_zero.mpr hfz₀
  have hne_top : ∀ x ∈ W, analyticOrderAt f x ≠ ⊤ := fun x hx ↦
    hfW.analyticOrderAt_ne_top_of_isPreconnected hW_conn hz₀W hx (by simp [hord_z₀])
  have hfin_supp : (Function.support (MeromorphicOn.divisor f W) ∩ K).Finite := by
    have hKδ : IsCompact (Metric.cthickening δ (Complex.Rectangle z w)) := hR_comp.cthickening
    have h1 := (hf.mono hWcl_sub).meromorphicOn.divisor_support_finite_of_subset hKδ
      (Metric.thickening_subset_cthickening δ _)
    exact h1.subset Set.inter_subset_left
  let Z : Finset ℂ := hfin_supp.toFinset
  have hZ_iff : ∀ x : ℂ, x ∈ Z ↔ x ∈ K ∧ f x = 0 := by
    intro x
    rw [Set.Finite.mem_toFinset, Set.mem_inter_iff, Function.mem_support]
    constructor
    · rintro ⟨hdiv, hxK⟩
      have hxW : x ∈ W := hKW hxK
      rw [hfW.meromorphicOn.divisor_apply hxW, (hfW x hxW).meromorphicOrderAt_eq] at hdiv
      have hord_ne0 : analyticOrderAt f x ≠ 0 := fun h0 ↦ hdiv (by simp [h0])
      exact ⟨hxK, by by_contra hnx; exact hord_ne0 ((hfW x hxW).analyticOrderAt_eq_zero.mpr hnx)⟩
    · rintro ⟨hxK, hfx⟩
      have hxW : x ∈ W := hKW hxK
      refine ⟨?_, hxK⟩
      rw [hfW.meromorphicOn.divisor_apply hxW, (hfW x hxW).meromorphicOrderAt_eq]
      have hpos : 0 < analyticOrderNatAt f x := by
        by_contra hle
        have h0 : analyticOrderAt f x = 0 := by
          rw [← ENat.natCast_toNat (hne_top x hxW)]
          exact_mod_cast Nat.eq_zero_of_not_pos hle
        exact ((hfW x hxW).analyticOrderAt_eq_zero.mp h0) hfx
      have hcast : (analyticOrderAt f x).map (Nat.cast : ℕ → ℤ) =
          ((analyticOrderNatAt f x : ℤ) : WithTop ℤ) := by
        rw [analyticOrderNatAt, ← ENat.natCast_toNat (hne_top x hxW)]
        simp
      rw [hcast, WithTop.untop₀_coe]
      exact_mod_cast hpos.ne'
  set m : ℂ → ℕ := fun ρ ↦ analyticOrderNatAt f ρ
  set P : ℂ → ℂ := fun u ↦ ∏ ρ ∈ Z, (u - ρ) ^ m ρ
  have hP_diff : Differentiable ℂ P :=
    Differentiable.fun_finsetProd fun ρ _ ↦ (differentiable_id.sub_const ρ).pow (m ρ)
  have hP_ne : ∀ u : ℂ, u ∉ Z → P u ≠ 0 := fun u hu ↦
    Finset.prod_ne_zero_iff.mpr fun ρ hρ ↦
      pow_ne_zero _ (sub_ne_zero.mpr fun h ↦ hu (by rw [h]; exact hρ))
  set q : ℂ → ℂ := toMeromorphicNFOn (fun u ↦ f u / P u) V
  have hqm : MeromorphicOn (fun u ↦ f u / P u) V := fun u hu ↦
    (hfW u (hKW (hVK hu))).meromorphicAt.div (hP_diff.analyticAt u).meromorphicAt
  have hqnf : MeromorphicNFOn q V := meromorphicNFOn_toMeromorphicNFOn _ V
  have hqord : ∀ u ∈ V, meromorphicOrderAt q u = 0 := by
    intro u hu
    have huW : u ∈ W := hKW (hVK hu)
    dsimp only [q]
    rw [meromorphicOrderAt_toMeromorphicNFOn hqm hu,
      fun_meromorphicOrderAt_div (hfW u huW).meromorphicAt (hP_diff.analyticAt u).meromorphicAt,
      meromorphicOrderAt_prod_sub_pow_local Z m u, (hfW u huW).meromorphicOrderAt_eq]
    have hcast : (analyticOrderAt f u).map (Nat.cast : ℕ → ℤ) =
        ((m u : ℤ) : WithTop ℤ) := by
      dsimp only [m]
      rw [analyticOrderNatAt, ← ENat.natCast_toNat (hne_top u huW)]
      simp
    rw [hcast]
    by_cases huZ : u ∈ Z
    · simp [huZ]
    · have hfu : f u ≠ 0 := fun h0 ↦ huZ ((hZ_iff u).mpr ⟨hVK hu, h0⟩)
      have hm0 : m u = 0 := by
        dsimp only [m, analyticOrderNatAt]
        rw [(hfW u huW).analyticOrderAt_eq_zero.mpr hfu, ENat.toNat_zero]
      simp [huZ, hm0]
  have hq_an : AnalyticOnNhd ℂ q V := fun u hu ↦
    (hqnf hu).meromorphicOrderAt_nonneg_iff_analyticAt.mp (by rw [hqord u hu])
  have hq_ne : ∀ u ∈ V, q u ≠ 0 := fun u hu ↦
    (hqnf hu).meromorphicOrderAt_eq_zero_iff.mp (hqord u hu)
  have hprod : ∀ u ∈ V, f u = P u * q u := by
    intro u hu
    have huW : u ∈ W := hKW (hVK hu)
    have hge : f =ᶠ[𝓝[≠] u] fun x ↦ P x * q x := by
      have hPne : ∀ᶠ x in 𝓝[≠] u, P x ≠ 0 := by
        have hopen_compl : IsOpen (((Z : Set ℂ) \ {u})ᶜ) :=
          (Z.finite_toSet.subset Set.sdiff_subset).isClosed.isOpen_compl
        filter_upwards [nhdsWithin_le_nhds (hopen_compl.mem_nhds (by simp)),
          self_mem_nhdsWithin] with x hx hne
        exact hP_ne x fun hxZ ↦ hx ⟨hxZ, hne⟩
      filter_upwards [hqm.toMeromorphicNFOn_eq_self_on_nhdsNE hu, hPne] with x hqx hPx
      have hqx' : q x = f x / P x := hqx
      rw [hqx', mul_div_cancel₀ _ hPx]
    exact (((hfW u huW).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
      ((hP_diff.analyticAt u).mul (hq_an u hu)).continuousAt).mp hge).eq_of_nhds
  have hq_ld_cont : ContinuousOn (logDeriv q) (Complex.Rectangle z w) := by
    intro u hu
    have huV : u ∈ V := hRV hu
    exact ((hq_an u huV).deriv.continuousAt.div (hq_an u huV).continuousAt
      (hq_ne u huV)).continuousWithinAt
  refine ⟨Z, q, ?_, ?_, hq_ld_cont, ?_⟩
  · intro s hsZ
    obtain ⟨hsK, hfs⟩ := (hZ_iff s).mp hsZ
    have hsW : s ∈ W := hKW hsK
    have hpos : 0 < analyticOrderNatAt f s := by
      by_contra hle
      have h0 : analyticOrderAt f s = 0 := by
        rw [← ENat.natCast_toNat (hne_top s hsW)]
        exact_mod_cast Nat.eq_zero_of_not_pos hle
      exact ((hfW s hsW).analyticOrderAt_eq_zero.mp h0) hfs
    exact ⟨hWU hsW, hfs, hpos⟩
  · intro s hsR hfs
    exact (hZ_iff s).mpr ⟨hVK (hRV hsR), hfs⟩
  · intro s hsR hsZ
    have hsV : s ∈ V := hRV hsR
    have hV_open : IsOpen V := Metric.isOpen_thickening
    have hev : f =ᶠ[𝓝 s] fun u ↦ P u * q u :=
      Filter.eventually_of_mem (hV_open.mem_nhds hsV) fun u hu ↦ hprod u hu
    have hld_eq : logDeriv f s = logDeriv (fun u ↦ P u * q u) s := by
      rw [logDeriv_apply, logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds]
    rw [hld_eq, show (fun u ↦ P u * q u) = P * q from rfl,
      logDeriv_mul s (hP_ne s hsZ) (hq_ne s hsV) (hP_diff s) (hq_an s hsV).differentiableAt,
      prod_sub_pow_logDeriv m fun ρ hρ hEq ↦ hsZ (by rw [hEq]; exact hρ)]

private lemma natCast_div_sub_re_im (m : ℕ) (x y : ℝ) (ρ : ℂ) :
    (((m : ℂ) / (((x : ℂ) + (y : ℂ) * I) - ρ)).re =
      (m : ℝ) * ((x - ρ.re) / ((x - ρ.re) ^ 2 + (y - ρ.im) ^ 2))) ∧
    (((m : ℂ) / (((x : ℂ) + (y : ℂ) * I) - ρ)).im =
      (m : ℝ) * (-(y - ρ.im) / ((x - ρ.re) ^ 2 + (y - ρ.im) ^ 2))) := by
  set z : ℂ := ((x : ℂ) + (y : ℂ) * I) - ρ
  have hz_re : z.re = x - ρ.re := by simp [z]
  have hz_im : z.im = y - ρ.im := by simp [z]
  have hns : Complex.normSq z = (x - ρ.re) ^ 2 + (y - ρ.im) ^ 2 := by
    rw [Complex.normSq_apply, hz_re, hz_im, sq, sq]
  constructor
  · rw [div_eq_mul_inv, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
      zero_mul, sub_zero, Complex.inv_re, hz_re, hns]
  · rw [div_eq_mul_inv, Complex.mul_im, Complex.natCast_re, Complex.natCast_im,
      zero_mul, add_zero, Complex.inv_im, hz_im, hns]

private lemma mem_rectangle_ofReal_add_I {σ₁ σ₂ T₁ T₂ x y : ℝ}
    (hσ : σ₁ ≤ σ₂) (hT : T₁ ≤ T₂) (hx : x ∈ Set.Icc σ₁ σ₂) (hy : y ∈ Set.Icc T₁ T₂) :
    (x : ℂ) + (y : ℂ) * I ∈
      Complex.Rectangle ((σ₁ : ℂ) + (T₁ : ℂ) * I) ((σ₂ : ℂ) + (T₂ : ℂ) * I) := by
  rw [Complex.Rectangle, Complex.mem_reProdIm]
  have hre₁ : ((σ₁ : ℂ) + (T₁ : ℂ) * I).re = σ₁ := by simp
  have hre₂ : ((σ₂ : ℂ) + (T₂ : ℂ) * I).re = σ₂ := by simp
  have him₁ : ((σ₁ : ℂ) + (T₁ : ℂ) * I).im = T₁ := by simp
  have him₂ : ((σ₂ : ℂ) + (T₂ : ℂ) * I).im = T₂ := by simp
  have hrex : ((x : ℂ) + (y : ℂ) * I).re = x := by simp
  have himy : ((x : ℂ) + (y : ℂ) * I).im = y := by simp
  rw [hre₁, hre₂, him₁, him₂, hrex, himy, Set.uIcc_of_le hσ, Set.uIcc_of_le hT]
  exact ⟨hx, hy⟩

/-- Two-dimensional product integrability of both `Re (logDeriv f)` and `Im (logDeriv f)` on any
closed rectangle inside an open analytic domain where `f` is not identically zero. -/
theorem integrable_re_im_logDeriv_rect {f : ℂ → ℂ} {U : Set ℂ} {σ₁ σ₂ T₁ T₂ : ℝ}
    (hσ : σ₁ ≤ σ₂) (hT : T₁ ≤ T₂) (hU : IsOpen U)
    (hRU : Complex.Rectangle ((σ₁ : ℂ) + (T₁ : ℂ) * I) ((σ₂ : ℂ) + (T₂ : ℂ) * I) ⊆ U)
    (hf : AnalyticOnNhd ℂ f U)
    (hnz : ∃ z₀ ∈ Complex.Rectangle ((σ₁ : ℂ) + (T₁ : ℂ) * I) ((σ₂ : ℂ) + (T₂ : ℂ) * I),
      f z₀ ≠ 0) :
    Integrable
        (fun p : ℝ × ℝ ↦ (logDeriv f ((p.1 : ℂ) + (p.2 : ℂ) * I)).re)
        ((volume.restrict (Set.Ioc σ₁ σ₂)).prod (volume.restrict (Set.Ioc T₁ T₂))) ∧
      Integrable
        (fun p : ℝ × ℝ ↦ (logDeriv f ((p.1 : ℂ) + (p.2 : ℂ) * I)).im)
        ((volume.restrict (Set.Ioc σ₁ σ₂)).prod (volume.restrict (Set.Ioc T₁ T₂))) := by
  classical
  obtain ⟨Z, q, _, hZ_all, hq_cont, hdecomp⟩ :=
    exists_logDeriv_decomp_rect hU hRU hf hnz
  set μ₁ := volume.restrict (Set.Ioc σ₁ σ₂)
  set μ₂ := volume.restrict (Set.Ioc T₁ T₂)
  let emb : ℝ × ℝ → ℂ := fun p ↦ (p.1 : ℂ) + (p.2 : ℂ) * I
  have hemb_inj : Function.Injective emb := fun p₁ p₂ h ↦ by
    ext
    · simpa [emb] using congrArg Complex.re h
    · simpa [emb] using congrArg Complex.im h
  have hemb_cont : Continuous emb := by fun_prop
  have hmem_rect : ∀ p ∈ Set.Icc σ₁ σ₂ ×ˢ Set.Icc T₁ T₂,
      emb p ∈ Complex.Rectangle ((σ₁ : ℂ) + (T₁ : ℂ) * I) ((σ₂ : ℂ) + (T₂ : ℂ) * I) :=
    fun p hp ↦ mem_rectangle_ofReal_add_I hσ hT hp.1 hp.2
  have hE_fin : (emb ⁻¹' (Z : Set ℂ)).Finite := Z.finite_toSet.preimage hemb_inj.injOn
  have hE_null_vol : (volume.prod volume) (emb ⁻¹' (Z : Set ℂ)) = 0 :=
    hE_fin.countable.measure_zero _
  have hprod_eq : μ₁.prod μ₂ =
      (volume.prod volume).restrict (Set.Ioc σ₁ σ₂ ×ˢ Set.Ioc T₁ T₂) :=
    Measure.prod_restrict _ _
  have hE_ae : ∀ᵐ p : ℝ × ℝ ∂(μ₁.prod μ₂), emb p ∉ Z := by
    rw [hprod_eq]
    filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr hE_null_vol)] with p hp hZ
    exact hp hZ
  have hbox_ae : ∀ᵐ p : ℝ × ℝ ∂(μ₁.prod μ₂),
      p ∈ Set.Ioc σ₁ σ₂ ×ˢ Set.Ioc T₁ T₂ := by
    rw [hprod_eq]
    exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
  have hcont_off : ContinuousOn (fun p : ℝ × ℝ ↦ logDeriv f (emb p))
      ((Set.Icc σ₁ σ₂ ×ˢ Set.Icc T₁ T₂) \ (emb ⁻¹' (Z : Set ℂ))) := by
    intro p ⟨hp_box, hp_notZ⟩
    have hsR := hmem_rect p hp_box
    have hfu : f (emb p) ≠ 0 := fun h0 ↦ hp_notZ (hZ_all (emb p) hsR h0)
    have han := hf (emb p) (hRU hsR)
    have hld_at : ContinuousAt (logDeriv f) (emb p) :=
      han.deriv.continuousAt.div han.continuousAt hfu
    exact (ContinuousAt.comp hld_at hemb_cont.continuousAt).continuousWithinAt
  have haesm_c : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ logDeriv f (emb p)) (μ₁.prod μ₂) := by
    rw [hprod_eq]
    have hsub : (Set.Ioc σ₁ σ₂ ×ˢ Set.Ioc T₁ T₂) \ (emb ⁻¹' (Z : Set ℂ)) ⊆
        (Set.Icc σ₁ σ₂ ×ˢ Set.Icc T₁ T₂) \ (emb ⁻¹' (Z : Set ℂ)) :=
      fun p hp ↦ ⟨⟨Set.Ioc_subset_Icc_self hp.1.1, Set.Ioc_subset_Icc_self hp.1.2⟩, hp.2⟩
    have hmeas_diff : MeasurableSet
        ((Set.Ioc σ₁ σ₂ ×ˢ Set.Ioc T₁ T₂) \ (emb ⁻¹' (Z : Set ℂ))) :=
      (measurableSet_Ioc.prod measurableSet_Ioc).diff hE_fin.measurableSet
    have haesm_on :=
      (hcont_off.mono hsub).aestronglyMeasurable (μ := volume.prod volume) hmeas_diff
    have hset_ae :
        (((Set.Ioc σ₁ σ₂ ×ˢ Set.Ioc T₁ T₂) \ (emb ⁻¹' (Z : Set ℂ)) : Set (ℝ × ℝ)))
          =ᵐ[volume.prod volume] (Set.Ioc σ₁ σ₂ ×ˢ Set.Ioc T₁ T₂) := by
      filter_upwards [compl_mem_ae_iff.mpr hE_null_vol] with p hp
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hp⟩⟩
    rw [Measure.restrict_congr_set hset_ae.symm]
    exact haesm_on
  obtain ⟨M, hM⟩ := (isCompact_uIcc.reProdIm isCompact_uIcc).exists_bound_of_continuousOn hq_cont
  set M₀ : ℝ := max M 0
  have hM₀_nn : 0 ≤ M₀ := le_max_right M 0
  have hre_int : Integrable (fun p : ℝ × ℝ ↦ (logDeriv f (emb p)).re) (μ₁.prod μ₂) := by
    refine ⟨Complex.continuous_re.comp_aestronglyMeasurable haesm_c, ?_⟩
    change (∫⁻ p : ℝ × ℝ, ‖(logDeriv f (emb p)).re‖ₑ ∂(μ₁.prod μ₂)) < ⊤
    simp_rw [← ofReal_norm, Real.norm_eq_abs]
    let domRe : ℝ × ℝ → ℝ := fun p ↦ M₀ +
      ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ) *
        (|p.1 - ρ.re| / ((p.1 - ρ.re) ^ 2 + (p.2 - ρ.im) ^ 2))
    have hae_le : ∀ᵐ p : ℝ × ℝ ∂(μ₁.prod μ₂),
        ENNReal.ofReal |(logDeriv f (emb p)).re| ≤ ENNReal.ofReal (domRe p) := by
      filter_upwards [hbox_ae, hE_ae] with p hp_box hpZ
      refine ENNReal.ofReal_le_ofReal ?_
      have hsR := hmem_rect p ⟨Set.Ioc_subset_Icc_self hp_box.1, Set.Ioc_subset_Icc_self hp_box.2⟩
      rw [hdecomp (emb p) hsR hpZ, Complex.add_re]
      have hq_le : |(logDeriv q (emb p)).re| ≤ M₀ :=
        (Complex.abs_re_le_norm _).trans ((hM (emb p) hsR).trans (le_max_left M 0))
      have hsum_re : (∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / (emb p - ρ)).re =
          ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ) *
            ((p.1 - ρ.re) / ((p.1 - ρ.re) ^ 2 + (p.2 - ρ.im) ^ 2)) := by
        rw [← Complex.reCLM_apply, map_sum]
        exact Finset.sum_congr rfl fun ρ _ ↦
          (natCast_div_sub_re_im (analyticOrderNatAt f ρ) p.1 p.2 ρ).1
      rw [hsum_re]
      have hsum_abs : |∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ) *
            ((p.1 - ρ.re) / ((p.1 - ρ.re) ^ 2 + (p.2 - ρ.im) ^ 2))| ≤
          ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ) *
            (|p.1 - ρ.re| / ((p.1 - ρ.re) ^ 2 + (p.2 - ρ.im) ^ 2)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ρ _ ↦ ?_)
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_div,
          abs_of_nonneg (add_nonneg (sq_nonneg (p.1 - ρ.re)) (sq_nonneg (p.2 - ρ.im)))]
      exact (abs_add_le _ _).trans (by dsimp only [domRe]; linarith)
    refine lt_of_le_of_lt (lintegral_mono_ae hae_le) ?_
    have hsplit_ofReal : ∀ p : ℝ × ℝ, ENNReal.ofReal (domRe p) =
        ENNReal.ofReal M₀ + ∑ ρ ∈ Z, ENNReal.ofReal (analyticOrderNatAt f ρ : ℝ) *
          ENNReal.ofReal (|p.1 - ρ.re| / ((p.1 - ρ.re) ^ 2 + (p.2 - ρ.im) ^ 2)) := by
      intro p
      dsimp only [domRe]
      rw [ENNReal.ofReal_add hM₀_nn (Finset.sum_nonneg fun _ _ ↦ by positivity),
        ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
      congr 1
      exact Finset.sum_congr rfl fun ρ _ ↦ ENNReal.ofReal_mul (Nat.cast_nonneg _)
    simp_rw [hsplit_ofReal]
    have hmeas_k : ∀ ρ : ℂ, Measurable fun p : ℝ × ℝ ↦
        ENNReal.ofReal (|p.1 - ρ.re| / ((p.1 - ρ.re) ^ 2 + (p.2 - ρ.im) ^ 2)) :=
      fun ρ ↦ ENNReal.measurable_ofReal.comp
        ((continuous_abs.measurable.comp (measurable_fst.sub measurable_const)).div
          (((measurable_fst.sub measurable_const).pow_const 2).add
            ((measurable_snd.sub measurable_const).pow_const 2)))
    rw [lintegral_add_left measurable_const, lintegral_const,
      lintegral_finsetSum _ fun ρ _ ↦ Measurable.const_mul (hmeas_k ρ) _]
    refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
    · refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
      rw [← Set.univ_prod_univ, Measure.prod_prod]
      exact ENNReal.mul_lt_top (by simp [μ₁, Real.volume_Ioc]) (by simp [μ₂, Real.volume_Ioc])
    · rw [ENNReal.sum_lt_top]
      intro ρ _
      rw [lintegral_const_mul _ (hmeas_k ρ)]
      refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
      rw [lintegral_prod _ (hmeas_k ρ).aemeasurable]
      calc ∫⁻ x, (∫⁻ y, ENNReal.ofReal
              (|x - ρ.re| / ((x - ρ.re) ^ 2 + (y - ρ.im) ^ 2)) ∂μ₂) ∂μ₁
          ≤ ∫⁻ _, ENNReal.ofReal Real.pi ∂μ₁ :=
            lintegral_mono fun x ↦ lintegral_poisson_Ioc_le_pi (x - ρ.re) ρ.im hT
        _ = ENNReal.ofReal Real.pi * μ₁ Set.univ := lintegral_const _
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp [μ₁, Real.volume_Ioc])
  have him_int : Integrable (fun p : ℝ × ℝ ↦ (logDeriv f (emb p)).im) (μ₁.prod μ₂) := by
    refine ⟨Complex.continuous_im.comp_aestronglyMeasurable haesm_c, ?_⟩
    change (∫⁻ p : ℝ × ℝ, ‖(logDeriv f (emb p)).im‖ₑ ∂(μ₁.prod μ₂)) < ⊤
    simp_rw [← ofReal_norm, Real.norm_eq_abs]
    let domIm : ℝ × ℝ → ℝ := fun p ↦ M₀ +
      ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ) *
        (|p.2 - ρ.im| / ((p.1 - ρ.re) ^ 2 + (p.2 - ρ.im) ^ 2))
    have hae_le : ∀ᵐ p : ℝ × ℝ ∂(μ₁.prod μ₂),
        ENNReal.ofReal |(logDeriv f (emb p)).im| ≤ ENNReal.ofReal (domIm p) := by
      filter_upwards [hbox_ae, hE_ae] with p hp_box hpZ
      refine ENNReal.ofReal_le_ofReal ?_
      have hsR := hmem_rect p ⟨Set.Ioc_subset_Icc_self hp_box.1, Set.Ioc_subset_Icc_self hp_box.2⟩
      rw [hdecomp (emb p) hsR hpZ, Complex.add_im]
      have hq_le : |(logDeriv q (emb p)).im| ≤ M₀ :=
        (Complex.abs_im_le_norm _).trans ((hM (emb p) hsR).trans (le_max_left M 0))
      have hsum_im : (∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / (emb p - ρ)).im =
          ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ) *
            (-(p.2 - ρ.im) / ((p.1 - ρ.re) ^ 2 + (p.2 - ρ.im) ^ 2)) := by
        rw [← Complex.imCLM_apply, map_sum]
        exact Finset.sum_congr rfl fun ρ _ ↦
          (natCast_div_sub_re_im (analyticOrderNatAt f ρ) p.1 p.2 ρ).2
      rw [hsum_im]
      have hsum_abs : |∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ) *
            (-(p.2 - ρ.im) / ((p.1 - ρ.re) ^ 2 + (p.2 - ρ.im) ^ 2))| ≤
          ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ) *
            (|p.2 - ρ.im| / ((p.1 - ρ.re) ^ 2 + (p.2 - ρ.im) ^ 2)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ρ _ ↦ ?_)
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_div, abs_neg,
          abs_of_nonneg (add_nonneg (sq_nonneg (p.1 - ρ.re)) (sq_nonneg (p.2 - ρ.im)))]
      exact (abs_add_le _ _).trans (by dsimp only [domIm]; linarith)
    refine lt_of_le_of_lt (lintegral_mono_ae hae_le) ?_
    have hsplit_ofReal : ∀ p : ℝ × ℝ, ENNReal.ofReal (domIm p) =
        ENNReal.ofReal M₀ + ∑ ρ ∈ Z, ENNReal.ofReal (analyticOrderNatAt f ρ : ℝ) *
          ENNReal.ofReal (|p.2 - ρ.im| / ((p.1 - ρ.re) ^ 2 + (p.2 - ρ.im) ^ 2)) := by
      intro p
      dsimp only [domIm]
      rw [ENNReal.ofReal_add hM₀_nn (Finset.sum_nonneg fun _ _ ↦ by positivity),
        ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
      congr 1
      exact Finset.sum_congr rfl fun ρ _ ↦ ENNReal.ofReal_mul (Nat.cast_nonneg _)
    simp_rw [hsplit_ofReal]
    have hmeas_k : ∀ ρ : ℂ, Measurable fun p : ℝ × ℝ ↦
        ENNReal.ofReal (|p.2 - ρ.im| / ((p.1 - ρ.re) ^ 2 + (p.2 - ρ.im) ^ 2)) :=
      fun ρ ↦ ENNReal.measurable_ofReal.comp
        ((continuous_abs.measurable.comp (measurable_snd.sub measurable_const)).div
          (((measurable_fst.sub measurable_const).pow_const 2).add
            ((measurable_snd.sub measurable_const).pow_const 2)))
    rw [lintegral_add_left measurable_const, lintegral_const,
      lintegral_finsetSum _ fun ρ _ ↦ Measurable.const_mul (hmeas_k ρ) _]
    refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
    · refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
      rw [← Set.univ_prod_univ, Measure.prod_prod]
      exact ENNReal.mul_lt_top (by simp [μ₁, Real.volume_Ioc]) (by simp [μ₂, Real.volume_Ioc])
    · rw [ENNReal.sum_lt_top]
      intro ρ _
      rw [lintegral_const_mul _ (hmeas_k ρ)]
      refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
      rw [lintegral_prod_symm _ (hmeas_k ρ).aemeasurable]
      have hinner : ∀ y : ℝ,
          (∫⁻ x, ENNReal.ofReal (|y - ρ.im| / ((x - ρ.re) ^ 2 + (y - ρ.im) ^ 2)) ∂μ₁) ≤
            ENNReal.ofReal Real.pi := by
        intro y
        have heq : ∀ x : ℝ, |y - ρ.im| / ((x - ρ.re) ^ 2 + (y - ρ.im) ^ 2) =
            |y - ρ.im| / ((y - ρ.im) ^ 2 + (x - ρ.re) ^ 2) := fun x ↦ by ring_nf
        simp_rw [heq]
        exact lintegral_poisson_Ioc_le_pi (y - ρ.im) ρ.re hσ
      calc ∫⁻ y, (∫⁻ x, ENNReal.ofReal
              (|y - ρ.im| / ((x - ρ.re) ^ 2 + (y - ρ.im) ^ 2)) ∂μ₁) ∂μ₂
          ≤ ∫⁻ _, ENNReal.ofReal Real.pi ∂μ₂ := lintegral_mono hinner
        _ = ENNReal.ofReal Real.pi * μ₂ Set.univ := lintegral_const _
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp [μ₂, Real.volume_Ioc])
  exact ⟨hre_int, him_int⟩

/-! ### 2. Real Derivatives of `log ‖f‖` and Littlewood's Rectangle Formula -/

/-- Horizontal real derivative `∂_σ (log ‖f (σ + t * I)‖) = Re (logDeriv f (σ + t * I))`. -/
theorem hasDerivAt_log_norm_horiz {f : ℂ → ℂ} {σ t : ℝ}
    (hf : DifferentiableAt ℂ f ((σ : ℂ) + (t : ℂ) * I))
    (hf0 : f ((σ : ℂ) + (t : ℂ) * I) ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ Real.log ‖f ((x : ℂ) + (t : ℂ) * I)‖)
      (logDeriv f ((σ : ℂ) + (t : ℂ) * I)).re σ := by
  let g : ℝ → ℂ := fun x ↦ f ((x : ℂ) + (t : ℂ) * I)
  have hg : HasDerivAt g (deriv f ((σ : ℂ) + (t : ℂ) * I)) σ := by
    have hshift : HasDerivAt (fun z : ℂ ↦ f (z + (t : ℂ) * I))
        (deriv f ((σ : ℂ) + (t : ℂ) * I)) (σ : ℂ) :=
      (hf.hasDerivAt.comp (σ : ℂ)
        ((hasDerivAt_id (σ : ℂ)).add_const ((t : ℂ) * I))).congr_deriv (mul_one _)
    exact hshift.comp_ofReal
  have hu := Complex.reCLM.hasFDerivAt.comp_hasDerivAt σ hg
  have hv := Complex.imCLM.hasFDerivAt.comp_hasDerivAt σ hg
  have hr : HasDerivAt (fun x ↦ (g x).re ^ 2 + (g x).im ^ 2)
      (2 * (g σ).re * (deriv f ((σ : ℂ) + (t : ℂ) * I)).re +
        2 * (g σ).im * (deriv f ((σ : ℂ) + (t : ℂ) * I)).im) σ := by
    refine ((hu.pow 2).add (hv.pow 2)).congr_deriv ?_
    simp only [Complex.reCLM_apply, Complex.imCLM_apply, Function.comp_apply]
    ring
  have hr_pos : 0 < (g σ).re ^ 2 + (g σ).im ^ 2 := by
    have hns : Complex.normSq (g σ) = (g σ).re ^ 2 + (g σ).im ^ 2 := by
      simp [Complex.normSq_apply, sq]
    rw [← hns]
    exact Complex.normSq_pos.mpr hf0
  have hfun : (fun x : ℝ ↦ Real.log ‖g x‖) =
      fun x : ℝ ↦ (1 / 2 : ℝ) * Real.log ((g x).re ^ 2 + (g x).im ^ 2) := by
    ext x
    have hsq : ‖g x‖ ^ 2 = (g x).re ^ 2 + (g x).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
    rw [← hsq, Real.log_pow, Nat.cast_ofNat]
    ring
  rw [show (fun x : ℝ ↦ Real.log ‖f ((x : ℂ) + (t : ℂ) * I)‖) =
      fun x : ℝ ↦ Real.log ‖g x‖ from rfl, hfun]
  refine ((hr.log hr_pos.ne').const_mul (1 / 2 : ℝ)).congr_deriv ?_
  dsimp [g]
  rw [logDeriv_apply, Complex.div_re, Complex.normSq_apply, ← sq, ← sq]
  field_simp [hr_pos.ne']

/-- Vertical real derivative `∂_t (log ‖f (σ + t * I)‖) = -Im (logDeriv f (σ + t * I))`. -/
theorem hasDerivAt_log_norm_vert {f : ℂ → ℂ} {σ t : ℝ}
    (hf : DifferentiableAt ℂ f ((σ : ℂ) + (t : ℂ) * I))
    (hf0 : f ((σ : ℂ) + (t : ℂ) * I) ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ Real.log ‖f ((σ : ℂ) + (y : ℂ) * I)‖)
      (-(logDeriv f ((σ : ℂ) + (t : ℂ) * I)).im) t := by
  let h : ℂ → ℂ := fun z ↦ f ((σ : ℂ) + z * I)
  have hh_deriv : HasDerivAt h (deriv f ((σ : ℂ) + (t : ℂ) * I) * I) (t : ℂ) := by
    have hline : HasDerivAt (fun z : ℂ ↦ (σ : ℂ) + z * I) I (t : ℂ) := by
      simpa using ((hasDerivAt_id (t : ℂ)).mul_const I).const_add (σ : ℂ)
    exact hf.hasDerivAt.comp (t : ℂ) hline
  have h0 : h ((t : ℂ) + ((0 : ℝ) : ℂ) * I) ≠ 0 := by simpa [h] using hf0
  have hd := hasDerivAt_log_norm_horiz (f := h) (σ := t) (t := 0)
    (by simpa using hh_deriv.differentiableAt) h0
  simp only [ofReal_zero, zero_mul, add_zero] at hd
  refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by simp [h])).congr_deriv ?_
  rw [logDeriv_apply, hh_deriv.deriv, show h (t : ℂ) = f ((σ : ℂ) + (t : ℂ) * I) by simp [h],
    mul_div_right_comm, ← logDeriv_apply, Complex.mul_re, Complex.I_re, Complex.I_im]
  ring

private lemma continuousOn_logDeriv_path {f : ℂ → ℂ} {U : Set ℂ} {g : ℝ → ℂ} {s : Set ℝ}
    (hf : AnalyticOnNhd ℂ f U) (hg : Continuous g) (hgU : ∀ x ∈ s, g x ∈ U)
    (hnz : ∀ x ∈ s, f (g x) ≠ 0) :
    ContinuousOn (fun x : ℝ ↦ logDeriv f (g x)) s := by
  intro x hx
  have han : AnalyticAt ℂ f (g x) := hf (g x) (hgU x hx)
  have hld : ContinuousAt (logDeriv f) (g x) :=
    han.deriv.continuousAt.div han.continuousAt (hnz x hx)
  exact (ContinuousAt.comp hld hg.continuousAt).continuousWithinAt

/-- **Littlewood's integrated rectangle formula.** Let `f` be analytic on an open set `U`
containing `[σ₁, σ₂] × [T₁, T₂]` (`σ₁ < σ₂`, `T₁ < T₂`) and nonvanishing on the bottom, top, and
right edges (`Im = T₁`, `Im = T₂`, and `Re = σ₂`). Let `S` be any finite set containing all zeros
of `f` in `U`. Then `t ↦ Real.log ‖f (σ₁ + t * I)‖` is interval-integrable on `T₁..T₂`, and
`2 * π * ∑ z ∈ S with z.re ∈ Ioo σ₁ σ₂ ∧ z.im ∈ Ioo T₁ T₂, ord_z(f) * (z.re - σ₁)` equals the
vertical `log ‖f‖` integral difference plus `(σ₂ - σ₁)` times the right-edge real logarithmic
derivative integral and the integrated top/bottom imaginary logarithmic derivative integrals. -/
theorem littlewood_rectangle_zero_sum {f : ℂ → ℂ} {U : Set ℂ} {S : Finset ℂ}
    {σ₁ σ₂ T₁ T₂ : ℝ} (hσ : σ₁ < σ₂) (hT : T₁ < T₂) (hU : IsOpen U)
    (hRU : Complex.Rectangle ((σ₁ : ℂ) + (T₁ : ℂ) * I) ((σ₂ : ℂ) + (T₂ : ℂ) * I) ⊆ U)
    (hf : AnalyticOnNhd ℂ f U) (hzeros : ∀ x ∈ U, f x = 0 → x ∈ S)
    (hbot : ∀ σ ∈ Set.Icc σ₁ σ₂, f ((σ : ℂ) + (T₁ : ℂ) * I) ≠ 0)
    (htop : ∀ σ ∈ Set.Icc σ₁ σ₂, f ((σ : ℂ) + (T₂ : ℂ) * I) ≠ 0)
    (hright : ∀ t ∈ Set.Icc T₁ T₂, f ((σ₂ : ℂ) + (t : ℂ) * I) ≠ 0) :
    IntervalIntegrable (fun t : ℝ ↦ Real.log ‖f ((σ₁ : ℂ) + (t : ℂ) * I)‖) volume T₁ T₂ ∧
      2 * Real.pi *
          (∑ z ∈ S with z.re ∈ Set.Ioo σ₁ σ₂ ∧ z.im ∈ Set.Ioo T₁ T₂,
            (analyticOrderNatAt f z : ℝ) * (z.re - σ₁)) =
        (∫ t in T₁..T₂, Real.log ‖f ((σ₁ : ℂ) + (t : ℂ) * I)‖) -
          (∫ t in T₁..T₂, Real.log ‖f ((σ₂ : ℂ) + (t : ℂ) * I)‖) +
          (σ₂ - σ₁) * (∫ t in T₁..T₂, (logDeriv f ((σ₂ : ℂ) + (t : ℂ) * I)).re) +
          (∫ σ' in σ₁..σ₂, ∫ x in σ'..σ₂,
            (logDeriv f ((x : ℂ) + (T₁ : ℂ) * I)).im) -
          (∫ σ' in σ₁..σ₂, ∫ x in σ'..σ₂,
            (logDeriv f ((x : ℂ) + (T₂ : ℂ) * I)).im) := by
  classical
  have hnz_w : ∃ z₀ ∈ Complex.Rectangle ((σ₁ : ℂ) + (T₁ : ℂ) * I) ((σ₂ : ℂ) + (T₂ : ℂ) * I),
      f z₀ ≠ 0 :=
    ⟨(σ₂ : ℂ) + (T₂ : ℂ) * I,
      mem_rectangle_ofReal_add_I hσ.le hT.le ⟨hσ.le, le_rfl⟩ ⟨hT.le, le_rfl⟩,
      htop σ₂ ⟨hσ.le, le_rfl⟩⟩
  have hprod_int := (integrable_re_im_logDeriv_rect hσ.le hT.le hU hRU hf hnz_w).1
  set μ₁ := volume.restrict (Set.Ioc σ₁ σ₂)
  set μ₂ := volume.restrict (Set.Ioc T₁ T₂)
  have hSim_null : volume ((S.image Complex.im : Finset ℝ) : Set ℝ) = 0 :=
    (S.image Complex.im).finite_toSet.countable.measure_zero volume
  have havoid_t : ∀ᵐ t : ℝ ∂volume, t ∉ (S.image Complex.im : Finset ℝ) := by
    filter_upwards [compl_mem_ae_iff.mpr hSim_null] with t ht hmem
    exact ht hmem
  have hftc_t : ∀ᵐ t : ℝ ∂μ₂,
      (∫ σ' in σ₁..σ₂, (logDeriv f ((σ' : ℂ) + (t : ℂ) * I)).re) =
        Real.log ‖f ((σ₂ : ℂ) + (t : ℂ) * I)‖ - Real.log ‖f ((σ₁ : ℂ) + (t : ℂ) * I)‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae havoid_t] with t ht htS
    have ht_icc : t ∈ Set.Icc T₁ T₂ := Set.Ioc_subset_Icc_self ht
    have hnz_line : ∀ x ∈ Set.Icc σ₁ σ₂, f ((x : ℂ) + (t : ℂ) * I) ≠ 0 := by
      intro x hx h0
      exact htS (Finset.mem_image.mpr
        ⟨_, hzeros _ (hRU (mem_rectangle_ofReal_add_I hσ.le hT.le hx ht_icc)) h0, by simp⟩)
    have hcont_line : ContinuousOn (fun x : ℝ ↦ (logDeriv f ((x : ℂ) + (t : ℂ) * I)).re)
        (Set.uIcc σ₁ σ₂) := by
      rw [Set.uIcc_of_le hσ.le]
      exact Complex.continuous_re.comp_continuousOn
        (continuousOn_logDeriv_path hf (by fun_prop)
          (fun x hx ↦ hRU (mem_rectangle_ofReal_add_I hσ.le hT.le hx ht_icc)) hnz_line)
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx ↦ by
        rw [Set.uIcc_of_le hσ.le] at hx
        exact hasDerivAt_log_norm_horiz
          (hf _ (hRU (mem_rectangle_ofReal_add_I hσ.le hT.le hx ht_icc))).differentiableAt
          (hnz_line x hx))
      hcont_line.intervalIntegrable
  have hlog_right_cont : ContinuousOn (fun t : ℝ ↦ Real.log ‖f ((σ₂ : ℂ) + (t : ℂ) * I)‖)
      (Set.uIcc T₁ T₂) := by
    rw [Set.uIcc_of_le hT.le]
    intro t ht
    have htU : (σ₂ : ℂ) + (t : ℂ) * I ∈ U :=
      hRU (mem_rectangle_ofReal_add_I hσ.le hT.le ⟨hσ.le, le_rfl⟩ ht)
    have hline_c : Continuous fun y : ℝ ↦ (σ₂ : ℂ) + (y : ℂ) * I := by fun_prop
    have hcont_f : ContinuousAt (fun y : ℝ ↦ ‖f ((σ₂ : ℂ) + (y : ℂ) * I)‖) t :=
      (ContinuousAt.comp (g := f) (f := fun y : ℝ ↦ (σ₂ : ℂ) + (y : ℂ) * I)
        (hf _ htU).continuousAt hline_c.continuousAt).norm
    exact (ContinuousAt.comp (g := Real.log)
      (f := fun y : ℝ ↦ ‖f ((σ₂ : ℂ) + (y : ℂ) * I)‖)
      (Real.continuousAt_log (norm_ne_zero_iff.mpr (hright t ht))) hcont_f).continuousWithinAt
  have hlog_right_int : IntervalIntegrable
      (fun t : ℝ ↦ Real.log ‖f ((σ₂ : ℂ) + (t : ℂ) * I)‖) volume T₁ T₂ :=
    hlog_right_cont.intervalIntegrable
  have hslice_int : Integrable
      (fun t : ℝ ↦ ∫ σ' in σ₁..σ₂, (logDeriv f ((σ' : ℂ) + (t : ℂ) * I)).re) μ₂ := by
    have h1 := hprod_int.integral_prod_right
    simpa only [μ₁, intervalIntegral.integral_of_le hσ.le] using h1
  have hdiff_int : IntervalIntegrable
      (fun t : ℝ ↦ Real.log ‖f ((σ₂ : ℂ) + (t : ℂ) * I)‖ -
        Real.log ‖f ((σ₁ : ℂ) + (t : ℂ) * I)‖) volume T₁ T₂ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr (hslice_int.congr hftc_t)
  have hlog_left_int : IntervalIntegrable
      (fun t : ℝ ↦ Real.log ‖f ((σ₁ : ℂ) + (t : ℂ) * I)‖) volume T₁ T₂ := by
    have hsub := hlog_right_int.sub hdiff_int
    exact hsub.congr fun t _ ↦ by ring
  refine ⟨hlog_left_int, ?_⟩
  have hfub_re :
      (∫ σ' in σ₁..σ₂, ∫ t in T₁..T₂, (logDeriv f ((σ' : ℂ) + (t : ℂ) * I)).re) =
        (∫ t in T₁..T₂, Real.log ‖f ((σ₂ : ℂ) + (t : ℂ) * I)‖) -
          (∫ t in T₁..T₂, Real.log ‖f ((σ₁ : ℂ) + (t : ℂ) * I)‖) := by
    rw [intervalIntegral.integral_of_le hσ.le]
    simp_rw [intervalIntegral.integral_of_le hT.le]
    change (∫ σ', (∫ t, (logDeriv f ((σ' : ℂ) + (t : ℂ) * I)).re ∂μ₂) ∂μ₁) = _
    rw [MeasureTheory.integral_integral_swap hprod_int]
    have h1 : (∫ t, (∫ σ', (logDeriv f ((σ' : ℂ) + (t : ℂ) * I)).re ∂μ₁) ∂μ₂) =
        ∫ t, (Real.log ‖f ((σ₂ : ℂ) + (t : ℂ) * I)‖ -
          Real.log ‖f ((σ₁ : ℂ) + (t : ℂ) * I)‖) ∂μ₂ := by
      refine integral_congr_ae ?_
      filter_upwards [hftc_t] with t ht
      rwa [← intervalIntegral.integral_of_le hσ.le]
    dsimp only [μ₂] at h1
    rw [h1, ← intervalIntegral.integral_of_le hT.le,
      intervalIntegral.integral_sub hlog_right_int hlog_left_int]
    simp_rw [intervalIntegral.integral_of_le hT.le]
  have hright_ld_cont : ContinuousOn
      (fun t : ℝ ↦ logDeriv f ((σ₂ : ℂ) + (t : ℂ) * I)) (Set.uIcc T₁ T₂) := by
    rw [Set.uIcc_of_le hT.le]
    exact continuousOn_logDeriv_path hf (by fun_prop)
      (fun t ht ↦ hRU (mem_rectangle_ofReal_add_I hσ.le hT.le ⟨hσ.le, le_rfl⟩ ht)) hright
  have hbot_cont : ContinuousOn
      (fun x : ℝ ↦ logDeriv f ((x : ℂ) + (T₁ : ℂ) * I)) (Set.Icc σ₁ σ₂) :=
    continuousOn_logDeriv_path hf (by fun_prop)
      (fun x hx ↦ hRU (mem_rectangle_ofReal_add_I hσ.le hT.le hx ⟨le_rfl, hT.le⟩)) hbot
  have htop_cont : ContinuousOn
      (fun x : ℝ ↦ logDeriv f ((x : ℂ) + (T₂ : ℂ) * I)) (Set.Icc σ₁ σ₂) :=
    continuousOn_logDeriv_path hf (by fun_prop)
      (fun x hx ↦ hRU (mem_rectangle_ofReal_add_I hσ.le hT.le hx ⟨hT.le, le_rfl⟩)) htop
  have hSre_null : volume ((S.image Complex.re : Finset ℝ) : Set ℝ) = 0 :=
    (S.image Complex.re).finite_toSet.countable.measure_zero volume
  have havoid_σ : ∀ᵐ σ' : ℝ ∂volume, σ' ∉ (S.image Complex.re : Finset ℝ) ∧ σ' ≠ σ₂ := by
    filter_upwards [compl_mem_ae_iff.mpr hSre_null,
      compl_mem_ae_iff.mpr (measure_singleton σ₂)] with σ' h1 h2
    exact ⟨fun hm ↦ h1 hm, fun heq ↦ h2 heq⟩
  let S_in := S.filter fun z ↦ z.re ∈ Set.Ioo σ₁ σ₂ ∧ z.im ∈ Set.Ioo T₁ T₂
  have harg_ae : ∀ᵐ σ' : ℝ ∂μ₁,
      2 * Real.pi *
          (∑ z ∈ S_in, if σ' < z.re then (analyticOrderNatAt f z : ℝ) else 0) =
        (∫ x in σ'..σ₂, (logDeriv f ((x : ℂ) + (T₁ : ℂ) * I)).im) -
          (∫ x in σ'..σ₂, (logDeriv f ((x : ℂ) + (T₂ : ℂ) * I)).im) +
          (∫ t in T₁..T₂, (logDeriv f ((σ₂ : ℂ) + (t : ℂ) * I)).re) -
          (∫ t in T₁..T₂, (logDeriv f ((σ' : ℂ) + (t : ℂ) * I)).re) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae havoid_σ]
      with σ' hσ' ⟨hσ'S, hσ'ne⟩
    have hσ'_lt : σ' < σ₂ := lt_of_le_of_ne hσ'.2 hσ'ne
    set z' : ℂ := (σ' : ℂ) + (T₁ : ℂ) * I
    set w' : ℂ := (σ₂ : ℂ) + (T₂ : ℂ) * I
    have hz'_re : z'.re = σ' := by simp [z']
    have hz'_im : z'.im = T₁ := by simp [z']
    have hw'_re : w'.re = σ₂ := by simp [w']
    have hw'_im : w'.im = T₂ := by simp [w']
    have hsub_rect : Complex.Rectangle z' w' ⊆
        Complex.Rectangle ((σ₁ : ℂ) + (T₁ : ℂ) * I) ((σ₂ : ℂ) + (T₂ : ℂ) * I) := by
      intro s hs
      rw [Complex.Rectangle, Complex.mem_reProdIm, hz'_re, hw'_re, hz'_im, hw'_im,
        Set.uIcc_of_le hσ'_lt.le, Set.uIcc_of_le hT.le] at hs
      rw [← Complex.re_add_im s]
      exact mem_rectangle_ofReal_add_I hσ.le hT.le ⟨hσ'.1.le.trans hs.1.1, hs.1.2⟩ hs.2
    have hfr_nz : ∀ x ∈ frontier (Complex.Rectangle z' w'), f x ≠ 0 := by
      intro x hx hfx
      rw [Complex.frontier_rectangle, hz'_re, hw'_re, hz'_im, hw'_im,
        Set.uIcc_of_le hσ'_lt.le, Set.uIcc_of_le hT.le, Set.mem_union,
        Complex.mem_reProdIm, Complex.mem_reProdIm] at hx
      rcases hx with ⟨hre_x, him_x⟩ | ⟨hre_x, him_x⟩
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at him_x
        have hre_all : x.re ∈ Set.Icc σ₁ σ₂ := ⟨hσ'.1.le.trans hre_x.1, hre_x.2⟩
        have hx_eq : (x.re : ℂ) + (x.im : ℂ) * I = x := Complex.re_add_im x
        rcases him_x with h1 | h2
        · exact hbot x.re hre_all (by rw [← h1, hx_eq]; exact hfx)
        · exact htop x.re hre_all (by rw [← h2, hx_eq]; exact hfx)
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hre_x
        rcases hre_x with h1 | h2
        · have hxS : x ∈ S := hzeros x (hRU (hsub_rect
            ((Complex.isClosed_rectangle z' w').frontier_subset (by
              rw [Complex.frontier_rectangle, hz'_re, hw'_re, hz'_im, hw'_im,
                Set.uIcc_of_le hσ'_lt.le, Set.uIcc_of_le hT.le]
              exact Or.inr ⟨by simp [h1], him_x⟩)))) hfx
          exact hσ'S (Finset.mem_image.mpr ⟨x, hxS, h1⟩)
        · have hx_eq : (x.re : ℂ) + (x.im : ℂ) * I = x := Complex.re_add_im x
          exact hright x.im him_x (by rw [← h2, hx_eq]; exact hfx)
    have harg := TauCeti.Contour.argumentPrinciple_rectBoundary_of_analyticOnNhd
      (f := f) (S := S) (U := U)
      (hz'_re.trans_le (hσ'_lt.le.trans_eq hw'_re.symm))
      (hz'_im.trans_le (hT.le.trans_eq hw'_im.symm))
      hU (hsub_rect.trans hRU) hf hzeros hfr_nz
    have hcont_fr : ContinuousOn (logDeriv f) (frontier (Complex.Rectangle z' w')) := by
      intro x hx
      have hxU := hRU (hsub_rect ((Complex.isClosed_rectangle z' w').frontier_subset hx))
      have han := hf x hxU
      exact (han.deriv.continuousAt.div han.continuousAt (hfr_nz x hx)).continuousWithinAt
    have hrect_split := Complex.integral_rectBoundary hcont_fr
    rw [hz'_re, hw'_re, hz'_im, hw'_im] at hrect_split
    rw [hrect_split] at harg
    have him_eq := congrArg Complex.im harg
    have hsub_icc : Set.uIcc σ' σ₂ ⊆ Set.Icc σ₁ σ₂ := by
      rw [Set.uIcc_of_le hσ'_lt.le]
      exact Set.Icc_subset_Icc_left hσ'.1.le
    have hint_bot : IntervalIntegrable
        (fun x : ℝ ↦ logDeriv f ((x : ℂ) + (T₁ : ℂ) * I)) volume σ' σ₂ :=
      (hbot_cont.mono hsub_icc).intervalIntegrable
    have hint_top : IntervalIntegrable
        (fun x : ℝ ↦ logDeriv f ((x : ℂ) + (T₂ : ℂ) * I)) volume σ' σ₂ :=
      (htop_cont.mono hsub_icc).intervalIntegrable
    have hint_right : IntervalIntegrable
        (fun t : ℝ ↦ logDeriv f ((σ₂ : ℂ) + (t : ℂ) * I)) volume T₁ T₂ :=
      hright_ld_cont.intervalIntegrable
    have hint_left : IntervalIntegrable
        (fun t : ℝ ↦ logDeriv f ((σ' : ℂ) + (t : ℂ) * I)) volume T₁ T₂ := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hT.le]
      exact continuousOn_logDeriv_path hf (by fun_prop)
        (fun t ht ↦ hRU (mem_rectangle_ofReal_add_I hσ.le hT.le ⟨hσ'.1.le, hσ'.2⟩ ht))
        (fun t ht h0 ↦ hσ'S (Finset.mem_image.mpr
          ⟨_, hzeros _ (hRU (mem_rectangle_ofReal_add_I hσ.le hT.le ⟨hσ'.1.le, hσ'.2⟩ ht)) h0,
            by simp⟩))
    have him_bot : (∫ x in σ'..σ₂, logDeriv f ((x : ℂ) + (T₁ : ℂ) * I)).im =
        ∫ x in σ'..σ₂, (logDeriv f ((x : ℂ) + (T₁ : ℂ) * I)).im :=
      (Complex.imCLM.intervalIntegral_comp_comm hint_bot).symm
    have him_top : (∫ x in σ'..σ₂, logDeriv f ((x : ℂ) + (T₂ : ℂ) * I)).im =
        ∫ x in σ'..σ₂, (logDeriv f ((x : ℂ) + (T₂ : ℂ) * I)).im :=
      (Complex.imCLM.intervalIntegral_comp_comm hint_top).symm
    have him_right : (I • ∫ t in T₁..T₂, logDeriv f ((σ₂ : ℂ) + (t : ℂ) * I)).im =
        ∫ t in T₁..T₂, (logDeriv f ((σ₂ : ℂ) + (t : ℂ) * I)).re := by
      rw [smul_eq_mul, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add]
      exact (Complex.reCLM.intervalIntegral_comp_comm hint_right).symm
    have him_left : (I • ∫ t in T₁..T₂, logDeriv f ((σ' : ℂ) + (t : ℂ) * I)).im =
        ∫ t in T₁..T₂, (logDeriv f ((σ' : ℂ) + (t : ℂ) * I)).re := by
      rw [smul_eq_mul, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add]
      exact (Complex.reCLM.intervalIntegral_comp_comm hint_left).symm
    simp only [Complex.add_im, Complex.sub_im] at him_eq
    rw [him_bot, him_top, him_right, him_left] at him_eq
    have hrhs_im :
        (2 * (Real.pi : ℂ) * I *
            ∑ z ∈ S with z ∈ Complex.Rectangle z' w', (analyticOrderNatAt f z : ℂ)).im =
          2 * Real.pi *
            ∑ z ∈ S_in, if σ' < z.re then (analyticOrderNatAt f z : ℝ) else 0 := by
      have hcast_sum :
          (∑ z ∈ S with z ∈ Complex.Rectangle z' w', (analyticOrderNatAt f z : ℂ)) =
            (((∑ z ∈ S with z ∈ Complex.Rectangle z' w',
              (analyticOrderNatAt f z : ℝ)) : ℝ) : ℂ) := by
        push_cast
        rfl
      rw [hcast_sum]
      have him_mul : (2 * (Real.pi : ℂ) * I *
          (((∑ z ∈ S with z ∈ Complex.Rectangle z' w',
            (analyticOrderNatAt f z : ℝ)) : ℝ) : ℂ)).im =
          2 * Real.pi *
            ∑ z ∈ S with z ∈ Complex.Rectangle z' w', (analyticOrderNatAt f z : ℝ) := by
        simp [mul_assoc]
      rw [him_mul]
      congr 1
      rw [Finset.sum_filter]
      dsimp only [S_in]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      by_cases hfz : f z = 0
      · by_cases hzR : z ∈ Complex.Rectangle z' w'
        · have hz_not_fr : z ∉ frontier (Complex.Rectangle z' w') :=
            fun hfr ↦ hfr_nz z hfr hfz
          have hz_ioo := Complex.mem_Ioo_reProdIm_of_mem_rectangle
            (hz'_re.trans_le (hσ'_lt.le.trans_eq hw'_re.symm))
            (hz'_im.trans_le (hT.le.trans_eq hw'_im.symm)) hzR hz_not_fr
          rw [Complex.mem_reProdIm, hz'_re, hw'_re, hz'_im, hw'_im] at hz_ioo
          have hmem_in : z.re ∈ Set.Ioo σ₁ σ₂ ∧ z.im ∈ Set.Ioo T₁ T₂ :=
            ⟨⟨hσ'.1.trans hz_ioo.1.1, hz_ioo.1.2⟩, hz_ioo.2⟩
          simp only [hzR, hmem_in, hz_ioo.1.1, and_self, ↓reduceIte]
        · have hnot : ¬((z.re ∈ Set.Ioo σ₁ σ₂ ∧ z.im ∈ Set.Ioo T₁ T₂) ∧ σ' < z.re) := by
            rintro ⟨⟨hre_all, him_all⟩, hgt⟩
            apply hzR
            rw [Complex.Rectangle, Complex.mem_reProdIm, hz'_re, hw'_re, hz'_im, hw'_im,
              Set.uIcc_of_le hσ'_lt.le, Set.uIcc_of_le hT.le]
            exact ⟨⟨hgt.le, hre_all.2.le⟩, ⟨him_all.1.le, him_all.2.le⟩⟩
          simp only [hzR, ↓reduceIte]
          by_cases hmem_in : z.re ∈ Set.Ioo σ₁ σ₂ ∧ z.im ∈ Set.Ioo T₁ T₂
          · have hnot_gt : ¬(σ' < z.re) := fun hgt ↦ hnot ⟨hmem_in, hgt⟩
            simp only [hmem_in, hnot_gt, and_self, ↓reduceIte]
          · simp only [hmem_in, ↓reduceIte]
      · by_cases hzR : z ∈ Complex.Rectangle z' w'
        · have hzU : z ∈ U := hRU (hsub_rect hzR)
          have hord0 : analyticOrderNatAt f z = 0 := by
            rw [analyticOrderNatAt, (hf z hzU).analyticOrderAt_eq_zero.mpr hfz, ENat.toNat_zero]
          simp only [hord0, Nat.cast_zero, ite_self]
        · simp only [hzR, ↓reduceIte]
          by_cases hmem_in : z.re ∈ Set.Ioo σ₁ σ₂ ∧ z.im ∈ Set.Ioo T₁ T₂
          · have hzU : z ∈ U := hRU (by
              rw [← Complex.re_add_im z]
              exact mem_rectangle_ofReal_add_I hσ.le hT.le
                (Set.Ioo_subset_Icc_self hmem_in.1) (Set.Ioo_subset_Icc_self hmem_in.2))
            have hord0 : analyticOrderNatAt f z = 0 := by
              rw [analyticOrderNatAt, (hf z hzU).analyticOrderAt_eq_zero.mpr hfz, ENat.toNat_zero]
            simp only [hord0, Nat.cast_zero, ite_self]
          · simp only [hmem_in, ↓reduceIte]
    rw [hrhs_im] at him_eq
    linarith
  have hint_lhs :
      (∫ σ' in σ₁..σ₂, 2 * Real.pi *
          ∑ z ∈ S_in, if σ' < z.re then (analyticOrderNatAt f z : ℝ) else 0) =
        2 * Real.pi *
          ∑ z ∈ S_in, (analyticOrderNatAt f z : ℝ) * (z.re - σ₁) := by
    rw [intervalIntegral.integral_const_mul]
    congr 1
    have hstep_anti : ∀ z : ℂ,
        Antitone (fun σ' : ℝ ↦ if σ' < z.re then (analyticOrderNatAt f z : ℝ) else 0) := by
      intro z a b hab
      dsimp only
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd (hab.trans_lt h1) h2
      · exact Nat.cast_nonneg _
      · exact le_rfl
    rw [intervalIntegral.integral_finsetSum fun z _ ↦ (hstep_anti z).intervalIntegrable]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    have hz_re_ioo : z.re ∈ Set.Ioo σ₁ σ₂ := (Finset.mem_filter.mp hz).2.1
    have hsplit_int := intervalIntegral.integral_add_adjacent_intervals
      (a := σ₁) (b := z.re) (c := σ₂) (μ := volume)
      (hstep_anti z).intervalIntegrable
      (hstep_anti z).intervalIntegrable
    rw [← hsplit_int]
    have hleft_val :
        (∫ σ' in σ₁..z.re, if σ' < z.re then (analyticOrderNatAt f z : ℝ) else 0) =
          (analyticOrderNatAt f z : ℝ) * (z.re - σ₁) := by
      rw [intervalIntegral.integral_of_le hz_re_ioo.1.le]
      have hae1 : ∀ᵐ σ' : ℝ ∂volume.restrict (Set.Ioc σ₁ z.re),
          (if σ' < z.re then (analyticOrderNatAt f z : ℝ) else 0) =
            (analyticOrderNatAt f z : ℝ) := by
        have hpt : ({z.re} : Set ℝ)ᶜ ∈ ae volume := compl_mem_ae_iff.mpr (measure_singleton _)
        filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hpt] with σ' h1 hne
        have hlt : σ' < z.re := lt_of_le_of_ne h1.2 hne
        simp [hlt]
      rw [integral_congr_ae hae1, setIntegral_const, Measure.real, Real.volume_Ioc, smul_eq_mul,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hz_re_ioo.1.le), mul_comm]
    have hright_val :
        (∫ σ' in z.re..σ₂, if σ' < z.re then (analyticOrderNatAt f z : ℝ) else 0) = 0 := by
      rw [intervalIntegral.integral_of_le hz_re_ioo.2.le]
      have hae2 : ∀ᵐ σ' : ℝ ∂volume.restrict (Set.Ioc z.re σ₂),
          (if σ' < z.re then (analyticOrderNatAt f z : ℝ) else 0) = 0 := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with σ' h1
        have hge : ¬(σ' < z.re) := not_lt.mpr h1.1.le
        simp [hge]
      rw [integral_congr_ae hae2, integral_zero]
    rw [hleft_val, hright_val, add_zero]
  have hprim_bot_int : IntervalIntegrable
      (fun σ' : ℝ ↦ ∫ x in σ'..σ₂, (logDeriv f ((x : ℂ) + (T₁ : ℂ) * I)).im) volume σ₁ σ₂ := by
    have hc_im : ContinuousOn (fun x : ℝ ↦ (logDeriv f ((x : ℂ) + (T₁ : ℂ) * I)).im)
        (Set.uIcc σ₁ σ₂) := by
      rw [Set.uIcc_of_le hσ.le]
      exact Complex.continuous_im.comp_continuousOn hbot_cont
    exact (intervalIntegral.continuousOn_primitive_interval_left
      (hc_im.integrableOn_compact isCompact_uIcc (μ := volume))).intervalIntegrable
  have hprim_top_int : IntervalIntegrable
      (fun σ' : ℝ ↦ ∫ x in σ'..σ₂, (logDeriv f ((x : ℂ) + (T₂ : ℂ) * I)).im) volume σ₁ σ₂ := by
    have hc_im : ContinuousOn (fun x : ℝ ↦ (logDeriv f ((x : ℂ) + (T₂ : ℂ) * I)).im)
        (Set.uIcc σ₁ σ₂) := by
      rw [Set.uIcc_of_le hσ.le]
      exact Complex.continuous_im.comp_continuousOn htop_cont
    exact (intervalIntegral.continuousOn_primitive_interval_left
      (hc_im.integrableOn_compact isCompact_uIcc (μ := volume))).intervalIntegrable
  have hslice_σ_int : IntervalIntegrable
      (fun σ' : ℝ ↦ ∫ t in T₁..T₂, (logDeriv f ((σ' : ℂ) + (t : ℂ) * I)).re)
      volume σ₁ σ₂ := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hσ.le]
    have h1 : IntegrableOn
        (fun σ' : ℝ ↦ ∫ t, (logDeriv f ((σ' : ℂ) + (t : ℂ) * I)).re ∂μ₂)
        (Set.Ioc σ₁ σ₂) volume := hprod_int.integral_prod_left
    simpa only [μ₂, intervalIntegral.integral_of_le hT.le] using h1
  have hint_eq :
      (∫ σ' in σ₁..σ₂, 2 * Real.pi *
          ∑ z ∈ S_in, if σ' < z.re then (analyticOrderNatAt f z : ℝ) else 0) =
        ∫ σ' in σ₁..σ₂,
          ((∫ x in σ'..σ₂, (logDeriv f ((x : ℂ) + (T₁ : ℂ) * I)).im) -
            (∫ x in σ'..σ₂, (logDeriv f ((x : ℂ) + (T₂ : ℂ) * I)).im) +
            (∫ t in T₁..T₂, (logDeriv f ((σ₂ : ℂ) + (t : ℂ) * I)).re) -
            (∫ t in T₁..T₂, (logDeriv f ((σ' : ℂ) + (t : ℂ) * I)).re)) := by
    rw [intervalIntegral.integral_of_le hσ.le, intervalIntegral.integral_of_le hσ.le]
    exact integral_congr_ae harg_ae
  rw [hint_lhs] at hint_eq
  rw [intervalIntegral.integral_sub
      ((hprim_bot_int.sub hprim_top_int).add intervalIntegrable_const) hslice_σ_int,
    intervalIntegral.integral_add (hprim_bot_int.sub hprim_top_int) intervalIntegrable_const,
    intervalIntegral.integral_sub hprim_bot_int hprim_top_int,
    intervalIntegral.integral_const, smul_eq_mul, hfub_re] at hint_eq
  dsimp only [S_in] at hint_eq
  linarith

end PaperLib.LSeries

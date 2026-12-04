/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.Compact

/-!
# Critical-Order Sector Phragmén–Lindelöf Principles

This module develops Phragmén–Lindelöf maximum principles for holomorphic maps valued in a complex
normed space `E`, moving from a subcritical half-strip estimate to a critical-order sector theorem
near the origin and its zero-type polynomial corollary.

## Main results

* `PaperLib.Complex.norm_le_of_halfStrip_phragmenLindelof`: subcritical half-strip estimate on
  `[0, ∞) × [a, b]` for growth rate `c < π / (b - a)`.
* `PaperLib.Complex.norm_le_of_sector_critical_phragmenLindelof`: critical-order sector bound near
  `0` with order `ρ = π / (2 β)` and positive-ray exponential type `a ≥ 0`.
* `PaperLib.Complex.norm_le_of_sector_zero_type_phragmenLindelof`: zero-type polynomial bound
  `M / r ^ N`.

## References

* E. Phragmén and E. Lindelöf, *Sur une extension d'un principe classique de l'analyse et sur
  quelques propriétés des fonctions monogènes dans le voisinage d'un point singulier*,
  Acta Math. **31** (1908), 381–406.
* R. P. Boas, *Entire Functions*, Academic Press, New York, 1954.
-/

public section

namespace PaperLib.Complex

open scoped ComplexOrder

/-! ### Private helpers for the half-strip Phragmén–Lindelöf principle -/

private lemma halfStrip_decay_eventually {c α δ B C M L₀ : ℝ}
    (hc₀ : 0 ≤ c) (hcα : c < α) (hδ : 0 < δ) (hM : 0 < M) :
    ∃ L : ℝ, L₀ < L ∧
      max C 0 * Real.exp (B * Real.exp (c * L) - δ * Real.exp (α * L)) ≤ M := by
  have ht1 : Filter.Tendsto (fun L : ℝ ↦ B * Real.exp ((c - α) * L) - δ)
      Filter.atTop (nhds (-δ)) := by
    have h1 := Filter.Tendsto.const_mul_atTop_of_neg (sub_neg.mpr hcα) Filter.tendsto_id
    simpa using ((Real.tendsto_exp_atBot.comp h1).const_mul B).sub_const δ
  have ht2 := Real.tendsto_exp_atTop.comp
    (Filter.Tendsto.const_mul_atTop (lt_of_le_of_lt hc₀ hcα) Filter.tendsto_id)
  have ht4 : Filter.Tendsto
      (fun L : ℝ ↦ max C 0 * Real.exp (B * Real.exp (c * L) - δ * Real.exp (α * L)))
      Filter.atTop (nhds 0) := by
    refine (by simpa using (Real.tendsto_exp_atBot.comp
      (ht2.atTop_mul_neg (neg_lt_zero.mpr hδ) ht1)).const_mul (max C 0) :
      Filter.Tendsto (fun L : ℝ ↦ max C 0 *
        Real.exp (Real.exp (α * L) * (B * Real.exp ((c - α) * L) - δ)))
        Filter.atTop (nhds 0)).congr fun L ↦ ?_
    congr 2
    rw [mul_sub, ← mul_assoc, mul_comm (Real.exp (α * L)) B, mul_assoc, ← Real.exp_add]; ring_nf
  exact ((Filter.eventually_gt_atTop L₀).and
    ((ht4.eventually (gt_mem_nhds hM)).mono fun _ h ↦ h.le)).exists

private lemma halfStrip_cos_lower_bound {a b α v : ℝ}
    (hab : a < b) (hα0 : 0 < α) (hα : α < Real.pi / (b - a)) (hv : v ∈ Set.Icc a b) :
    0 < Real.cos (α * (b - a) / 2) ∧
      Real.cos (α * (b - a) / 2) ≤ Real.cos (α * (v - (a + b) / 2)) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hθ_pos : 0 < α * (b - a) / 2 := by positivity
  have hθ_lt : α * (b - a) / 2 < Real.pi / 2 := by linarith [(lt_div_iff₀ hba).mp hα]
  have habs_α : |α * (v - (a + b) / 2)| ≤ α * (b - a) / 2 := by
    rw [abs_mul, abs_of_pos hα0]
    have hv' : |v - (a + b) / 2| ≤ (b - a) / 2 :=
      abs_le.mpr ⟨by linarith [hv.1], by linarith [hv.2]⟩
    calc α * |v - (a + b) / 2| ≤ α * ((b - a) / 2) := mul_le_mul_of_nonneg_left hv' hα0.le
      _ = α * (b - a) / 2 := by ring
  refine ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ_lt⟩, ?_⟩
  rw [← Real.cos_abs (α * (v - (a + b) / 2))]
  exact Real.strictAntiOn_cos.antitoneOn
    ⟨abs_nonneg _, le_trans habs_α (by linarith [Real.pi_pos])⟩
    ⟨hθ_pos.le, by linarith [Real.pi_pos]⟩ habs_α

private lemma norm_damp_factor_eq (ε α m : ℝ) (w : ℂ) :
    ‖Complex.exp (-(ε : ℂ) * Complex.exp ((α : ℂ) * (w - (m : ℂ) * Complex.I)))‖ =
      Real.exp (-ε * Real.exp (α * w.re) * Real.cos (α * (w.im - m))) := by
  rw [Complex.norm_exp]; congr 1
  simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.exp_re, Complex.sub_re, Complex.sub_im, Complex.I_re,
    Complex.I_im, mul_zero, mul_one, Complex.mul_im, mul_sub]
  ring_nf

private lemma halfStrip_damped_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {a b C B c M α ε : ℝ} (hab : a < b) (hc₀ : 0 ≤ c) (hcα : c < α)
    (hα : α < Real.pi / (b - a)) (hM0 : 0 ≤ M) (hε : 0 < ε)
    {H : ℂ → E}
    (hcont : ContinuousOn H (Set.Ici (0 : ℝ) ×ℂ Set.Icc a b))
    (hdiff : DifferentiableOn ℂ H (Set.Ioi (0 : ℝ) ×ℂ Set.Ioo a b))
    (hgrowth : ∀ s ∈ Set.Ioi (0 : ℝ) ×ℂ Set.Ioo a b,
      ‖H s‖ ≤ C * Real.exp (B * Real.exp (c * s.re)))
    (hleft : ∀ v ∈ Set.Icc a b, ‖H ((v : ℂ) * Complex.I)‖ ≤ M)
    (hbot : ∀ u : ℝ, 0 ≤ u → ‖H ((u : ℂ) + (a : ℂ) * Complex.I)‖ ≤ M)
    (htop : ∀ u : ℝ, 0 ≤ u → ‖H ((u : ℂ) + (b : ℂ) * Complex.I)‖ ≤ M)
    {s : ℂ} (hs : s ∈ Set.Ici (0 : ℝ) ×ℂ Set.Icc a b) :
    ‖Complex.exp
        (-(ε : ℂ) * Complex.exp ((α : ℂ) * (s - (((a + b) / 2 : ℝ) : ℂ) * Complex.I))) •
      H s‖ ≤ M + ε := by
  set m : ℝ := (a + b) / 2
  have hα0 : 0 < α := lt_of_le_of_lt hc₀ hcα
  have hcos_pos := (halfStrip_cos_lower_bound hab hα0 hα ⟨le_rfl, hab.le⟩).1
  obtain ⟨L, hL_gt, hL_bound⟩ := halfStrip_decay_eventually hc₀ hcα
    (mul_pos hε hcos_pos) (by linarith : 0 < M + ε) (B := B) (C := C) (L₀ := max s.re 0)
  have hL0 : 0 < L := lt_of_le_of_lt (le_max_right _ _) hL_gt
  set damp : ℂ → ℂ := fun w ↦
    Complex.exp (-(ε : ℂ) * Complex.exp ((α : ℂ) * (w - (m : ℂ) * Complex.I)))
  set Hε : ℂ → E := fun w ↦ damp w • H w
  have hdamp_diff : Differentiable ℂ damp := fun _ ↦ by fun_prop
  have hdamp_le_one : ∀ w : ℂ, w.im ∈ Set.Icc a b → ‖damp w‖ ≤ 1 := fun w hw ↦ by
    rw [norm_damp_factor_eq]
    have hcos := halfStrip_cos_lower_bound hab hα0 hα hw
    have hcos_nn : 0 ≤ Real.cos (α * (w.im - m)) := le_trans hcos.1.le hcos.2
    have hprod : 0 ≤ ε * Real.exp (α * w.re) * Real.cos (α * (w.im - m)) := by positivity
    exact Real.exp_le_one_iff.mpr (by linarith)
  set U : Set ℂ := Set.Ioo (0 : ℝ) L ×ℂ Set.Ioo a b
  have hclU : closure U = Set.Icc (0 : ℝ) L ×ℂ Set.Icc a b := by
    rw [Complex.closure_reProdIm, closure_Ioo hL0.ne, closure_Ioo hab.ne]
  have hfrU : frontier U =
      Set.Icc (0 : ℝ) L ×ℂ ({a, b} : Set ℝ) ∪ ({0, L} : Set ℝ) ×ℂ Set.Icc a b := by
    rw [Complex.frontier_reProdIm, closure_Ioo hL0.ne, closure_Ioo hab.ne,
      frontier_Ioo hab, frontier_Ioo hL0]
  have hdiffCont : DiffContOnCl ℂ Hε U :=
    ⟨hdamp_diff.differentiableOn.smul (hdiff.mono fun _ hw ↦ ⟨hw.1.1, hw.2⟩),
      hdamp_diff.continuous.continuousOn.smul
        (hcont.mono (by rw [hclU]; exact fun _ hw ↦ ⟨hw.1.1, hw.2⟩))⟩
  have hfr_bound : ∀ w ∈ frontier U, ‖Hε w‖ ≤ M + ε := by
    intro w hw; rw [hfrU] at hw
    have hw_im : w.im ∈ Set.Icc a b := by
      rcases hw with ⟨_, h2 | h2⟩ | ⟨_, h2⟩
      · have : w.im = a := h2; exact ⟨by linarith, by linarith⟩
      · have : w.im = b := h2; exact ⟨by linarith, by linarith⟩
      · exact h2
    have hleH : ‖Hε w‖ ≤ ‖H w‖ := by
      simpa only [Hε, norm_smul, one_mul] using
        mul_le_mul_of_nonneg_right (hdamp_le_one w hw_im) (norm_nonneg (H w))
    have hdecomp : w = (w.re : ℂ) + (w.im : ℂ) * Complex.I := (Complex.re_add_im w).symm
    rcases hw with ⟨hre, him | him⟩ | ⟨hre | hre, him⟩
    · have hwa : w.im = a := him
      have hb := hbot w.re hre.1; rw [← hwa, ← hdecomp] at hb; linarith
    · have hwb : w.im = b := him
      have ht := htop w.re hre.1; rw [← hwb, ← hdecomp] at ht; linarith
    · have hw0 : w.re = 0 := hre
      have hw_eq : w = (w.im : ℂ) * Complex.I := by conv_lhs => rw [hdecomp, hw0]; simp
      have hl := hleft w.im him; rw [← hw_eq] at hl; linarith
    · have hwL : w.re = L := hre
      by_cases hwa : w.im = a
      · have hb := hbot w.re (by linarith); rw [← hwa, ← hdecomp] at hb; linarith
      · by_cases hwb : w.im = b
        · have ht := htop w.re (by linarith); rw [← hwb, ← hdecomp] at ht; linarith
        · have hw_in : w ∈ Set.Ioi (0 : ℝ) ×ℂ Set.Ioo a b :=
            ⟨by change (0 : ℝ) < w.re; linarith,
              lt_of_le_of_ne him.1 (Ne.symm hwa), lt_of_le_of_ne him.2 hwb⟩
          have hdamp_le : ‖damp w‖ ≤
              Real.exp (-(ε * Real.cos (α * (b - a) / 2)) * Real.exp (α * L)) := by
            rw [norm_damp_factor_eq, hwL]
            have h1 := mul_le_mul_of_nonneg_left
              (halfStrip_cos_lower_bound hab hα0 hα him).2
              (show 0 ≤ ε * Real.exp (α * L) by positivity)
            exact Real.exp_le_exp.mpr (by linarith)
          have hH_le : ‖H w‖ ≤ max C 0 * Real.exp (B * Real.exp (c * L)) := by
            have h1 := hgrowth w hw_in; rw [hwL] at h1
            exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.exp_pos _).le)
          calc ‖Hε w‖ = ‖damp w‖ * ‖H w‖ := norm_smul _ _
            _ ≤ Real.exp (-(ε * Real.cos (α * (b - a) / 2)) * Real.exp (α * L)) *
                  (max C 0 * Real.exp (B * Real.exp (c * L))) :=
                mul_le_mul hdamp_le hH_le (norm_nonneg _) (Real.exp_pos _).le
            _ = max C 0 * Real.exp (B * Real.exp (c * L) -
                  (ε * Real.cos (α * (b - a) / 2)) * Real.exp (α * L)) := by
                rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
            _ ≤ M + ε := hL_bound
  exact Complex.norm_le_of_forall_mem_frontier_norm_le
    ((Metric.isBounded_Ioo 0 L).reProdIm (Metric.isBounded_Ioo a b)) hdiffCont hfr_bound
    (by rw [hclU]; exact ⟨⟨hs.1, (lt_of_le_of_lt (le_max_left _ _) hL_gt).le⟩, hs.2⟩)

/-- Half-strip Phragmén–Lindelöf maximum principle: if `H : ℂ → E` is continuous on the
closed half-strip `[0, ∞) × [a, b]`, holomorphic on `(0, ∞) × (a, b)`, satisfies the
subcritical double-exponential growth bound `‖H s‖ ≤ C * exp (B * exp (c * s.re))` with
`0 ≤ c < π / (b - a)`, and is bounded by `M` on the three boundary rays of the half-strip,
then `‖H s‖ ≤ M` throughout `[0, ∞) × [a, b]`. -/
theorem norm_le_of_halfStrip_phragmenLindelof
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {a b C B c M : ℝ} (hab : a < b) (hc₀ : 0 ≤ c) (hc : c < Real.pi / (b - a))
    {H : ℂ → E}
    (hcont : ContinuousOn H (Set.Ici (0 : ℝ) ×ℂ Set.Icc a b))
    (hdiff : DifferentiableOn ℂ H (Set.Ioi (0 : ℝ) ×ℂ Set.Ioo a b))
    (hgrowth : ∀ s ∈ Set.Ioi (0 : ℝ) ×ℂ Set.Ioo a b,
      ‖H s‖ ≤ C * Real.exp (B * Real.exp (c * s.re)))
    (hleft : ∀ v ∈ Set.Icc a b, ‖H ((v : ℂ) * Complex.I)‖ ≤ M)
    (hbot : ∀ u : ℝ, 0 ≤ u → ‖H ((u : ℂ) + (a : ℂ) * Complex.I)‖ ≤ M)
    (htop : ∀ u : ℝ, 0 ≤ u → ‖H ((u : ℂ) + (b : ℂ) * Complex.I)‖ ≤ M)
    {s : ℂ} (hs : s ∈ Set.Ici (0 : ℝ) ×ℂ Set.Icc a b) :
    ‖H s‖ ≤ M := by
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hleft a ⟨le_rfl, hab.le⟩)
  let α : ℝ := (c + Real.pi / (b - a)) / 2
  set f : ℝ → ℝ := fun ε ↦
    ‖Complex.exp
        (-(ε : ℂ) * Complex.exp ((α : ℂ) * (s - (((a + b) / 2 : ℝ) : ℂ) * Complex.I))) •
      H s‖
  have hf_le : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), f ε ≤ M + ε := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact halfStrip_damped_bound hab hc₀ (by dsimp [α]; linarith) (by dsimp [α]; linarith)
      hM0 hε hcont hdiff hgrowth hleft hbot htop hs
  have hf_tendsto : Filter.Tendsto f (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds ‖H s‖) := by
    have hcont_f : Continuous f := by fun_prop
    rw [← show f 0 = ‖H s‖ by simp [f]]
    exact (hcont_f.tendsto 0).mono_left nhdsWithin_le_nhds
  have hM_tendsto :
      Filter.Tendsto (fun ε : ℝ ↦ M + ε) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds M) := by
    have hcont_M : Continuous (fun ε : ℝ ↦ M + ε) := continuous_const.add continuous_id
    simpa using (hcont_M.tendsto 0).mono_left nhdsWithin_le_nhds
  exact le_of_tendsto_of_tendsto hf_tendsto hM_tendsto hf_le

/-! ### Private helpers for the exponential sector parametrization -/

private noncomputable def sectorMap (r₀ ρ : ℝ) (s : ℂ) : ℂ := (r₀ : ℂ) * Complex.exp (-s / (ρ : ℂ))

private lemma sectorMap_polar (r₀ ρ : ℝ) (s : ℂ) :
    sectorMap r₀ ρ s = ((r₀ * Real.exp (-s.re / ρ) : ℝ) : ℂ) *
      Complex.exp (((-s.im / ρ : ℝ) : ℂ) * Complex.I) := by
  have hsplit : -s / (ρ : ℂ) = ((-s.re / ρ : ℝ) : ℂ) + ((-s.im / ρ : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [Complex.div_ofReal_re, Complex.div_ofReal_im]
  simp only [sectorMap, hsplit, Complex.exp_add, Complex.ofReal_mul, Complex.ofReal_exp, mul_assoc]

private lemma div_sectorMap_rpow {r₀ ρ : ℝ} (hr₀ : 0 < r₀) (hρ : 0 < ρ) (a u : ℝ) :
    a / (r₀ * Real.exp (-u / ρ)) ^ ρ = a * r₀ ^ (-ρ) * Real.exp u := by
  have hrpow : (r₀ * Real.exp (-u / ρ)) ^ ρ = r₀ ^ ρ * Real.exp (-u) := by
    rw [Real.mul_rpow hr₀.le (Real.exp_pos _).le, ← Real.exp_mul]; congr 2; field_simp [hρ.ne']
  rw [hrpow, div_eq_mul_inv, mul_inv, Real.rpow_neg hr₀.le, ← Real.exp_neg, neg_neg]; ring

private lemma sector_exponent_eq {r₀ ρ : ℝ} (hr₀ : 0 < r₀) (hρ : 0 < ρ) (a u v : ℝ) :
    -a * r₀ ^ (-ρ) * Real.exp u * Real.cos v =
      -(a * Real.cos v / (r₀ * Real.exp (-u / ρ)) ^ ρ) := by
  rw [show -a * r₀ ^ (-ρ) * Real.exp u * Real.cos v =
      -(a * r₀ ^ (-ρ) * Real.exp u) * Real.cos v by ring,
    ← div_sectorMap_rpow hr₀ hρ a u]; ring

private lemma sector_radius_mem_Ioc {r₀ ρ u : ℝ} (hr₀ : 0 < r₀) (hρ : 0 < ρ) (hu : 0 ≤ u) :
    r₀ * Real.exp (-u / ρ) ∈ Set.Ioc 0 r₀ :=
  ⟨by positivity, by
    have := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu) hρ.le)
    nlinarith⟩

private lemma sector_angle_mem_Ioo {β v : ℝ} (hβ_pos : 0 < β)
    (hv : v ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    -v / (Real.pi / (2 * β)) ∈ Set.Ioo (-β) β := by
  set ρ : ℝ := Real.pi / (2 * β)
  have hρ : 0 < ρ := div_pos Real.pi_pos (by positivity)
  have hpi : (Real.pi / 2) / ρ = β := by simp only [ρ]; field_simp [hβ_pos.ne', Real.pi_ne_zero]
  have h1 : v / ρ < β := by rw [← hpi]; exact div_lt_div_of_pos_right hv.2 hρ
  have h2 : -β < v / ρ := by
    rw [show -β = -(Real.pi / 2) / ρ by rw [neg_div, hpi]]
    exact div_lt_div_of_pos_right hv.1 hρ
  rw [neg_div]; exact ⟨by linarith, by linarith⟩

private lemma sectorMap_preimage {r₀ β r θ : ℝ} (hr₀ : 0 < r₀) (hβ_pos : 0 < β)
    (hr : r ∈ Set.Ioc 0 r₀) (hθ : θ ∈ Set.Icc (-β) β) :
    let ρ : ℝ := Real.pi / (2 * β)
    let s : ℂ := ((ρ * Real.log (r₀ / r) : ℝ) : ℂ) + ((-ρ * θ : ℝ) : ℂ) * Complex.I
    s ∈ Set.Ici (0 : ℝ) ×ℂ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) ∧
      sectorMap r₀ ρ s = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∧
      r₀ * Real.exp (-s.re / ρ) = r ∧ s.im = -ρ * θ := by
  intro ρ s
  have hρ : 0 < ρ := div_pos Real.pi_pos (by positivity)
  have hs_re : s.re = ρ * Real.log (r₀ / r) := by simp [s]
  have hs_im : s.im = -ρ * θ := by simp [s]
  have hρβ : ρ * β = Real.pi / 2 := by simp only [ρ]; field_simp [hβ_pos.ne']
  have hr_eq : r₀ * Real.exp (-s.re / ρ) = r := by
    rw [hs_re, show -(ρ * Real.log (r₀ / r)) / ρ = -Real.log (r₀ / r) by field_simp [hρ.ne'],
      Real.exp_neg, Real.exp_log (div_pos hr₀ hr.1)]
    field_simp [hr₀.ne', hr.1.ne']
  refine ⟨⟨?_, ?_⟩, ?_, hr_eq, hs_im⟩
  · change 0 ≤ s.re; rw [hs_re]
    exact mul_nonneg hρ.le (Real.log_nonneg ((one_le_div hr.1).mpr hr.2))
  · change s.im ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2); rw [hs_im]
    exact ⟨by nlinarith [hθ.2], by nlinarith [hθ.1]⟩
  · rw [sectorMap_polar, hr_eq, hs_im, show -(-ρ * θ) / ρ = θ by field_simp [hρ.ne']]

private noncomputable def sectorWeighted {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (F : ℂ → E) (r₀ β a : ℝ) (N : ℕ) (s : ℂ) : E :=
  let ρ : ℝ := Real.pi / (2 * β)
  (sectorMap r₀ ρ s ^ N * Complex.exp (-((a * r₀ ^ (-ρ) : ℝ) : ℂ) * Complex.exp s)) •
    F (sectorMap r₀ ρ s)

private lemma differentiable_sectorWeighted {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : ℂ → E} {r₀ β a : ℝ} {N : ℕ} (hr₀ : 0 < r₀)
    (hF : DifferentiableOn ℂ F ({0}ᶜ : Set ℂ)) :
    Differentiable ℂ (sectorWeighted F r₀ β a N) := by
  set ρ : ℝ := Real.pi / (2 * β)
  have hsm : Differentiable ℂ (sectorMap r₀ ρ) := by unfold sectorMap; fun_prop
  have hne : ∀ s, sectorMap r₀ ρ s ≠ 0 := fun s ↦ by
    simp only [sectorMap, ne_eq, mul_eq_zero, Complex.ofReal_eq_zero, Complex.exp_ne_zero, or_false]
    exact hr₀.ne'
  exact ((hsm.pow N).mul (Complex.differentiable_exp.comp
    (differentiable_const _ |>.mul Complex.differentiable_exp))).smul fun s ↦
      (hF.differentiableAt (isOpen_ne.mem_nhds (hne s))).comp s (hsm s)

private lemma norm_sectorWeighted {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : ℂ → E} {r₀ β a : ℝ} {N : ℕ} (hr₀ : 0 < r₀) (s : ℂ) :
    let ρ : ℝ := Real.pi / (2 * β)
    ‖sectorWeighted F r₀ β a N s‖ = (r₀ * Real.exp (-s.re / ρ)) ^ N *
      Real.exp (-a * r₀ ^ (-ρ) * Real.exp s.re * Real.cos s.im) * ‖F (sectorMap r₀ ρ s)‖ := by
  dsimp only [sectorWeighted]
  have hnorm_sm : ‖sectorMap r₀ (Real.pi / (2 * β)) s‖ =
      r₀ * Real.exp (-s.re / (Real.pi / (2 * β))) := by
    rw [sectorMap_polar, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      Complex.norm_exp_ofReal_mul_I, mul_one]
  simp only [norm_smul, norm_mul, norm_pow, hnorm_sm, Complex.norm_exp, neg_mul, Complex.neg_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_re]
  congr 2; ring_nf

private lemma exists_bound_sectorWeighted_left {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {F : ℂ → E} {r₀ β a : ℝ} {N : ℕ} (hr₀ : 0 < r₀)
    (hF : DifferentiableOn ℂ F ({0}ᶜ : Set ℂ)) :
    ∃ M₀ : ℝ, ∀ v ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2),
      ‖sectorWeighted F r₀ β a N ((v : ℂ) * Complex.I)‖ ≤ M₀ := by
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.image ((differentiable_sectorWeighted hr₀ hF (a := a)
    (N := N) (β := β)).continuous.norm.comp
      (Complex.continuous_ofReal.mul continuous_const))).bddAbove
  exact ⟨M₀, fun v hv ↦ hM₀ ⟨v, hv, rfl⟩⟩

private lemma norm_sectorWeighted_edges {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : ℂ → E} {r₀ β K a : ℝ} {N : ℕ} (hr₀ : 0 < r₀) (hβ_pos : 0 < β)
    (hbdry : ∀ r ∈ Set.Ioc 0 r₀,
      ‖F ((r : ℂ) * Complex.exp ((β : ℂ) * Complex.I))‖ ≤ K / r ^ N ∧
      ‖F ((r : ℂ) * Complex.exp (-(β : ℂ) * Complex.I))‖ ≤ K / r ^ N)
    {u : ℝ} (hu : 0 ≤ u) :
    ‖sectorWeighted F r₀ β a N ((u : ℂ) + ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I)‖ ≤ K ∧
      ‖sectorWeighted F r₀ β a N ((u : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I)‖ ≤ K := by
  set ρ : ℝ := Real.pi / (2 * β)
  have hρ : 0 < ρ := div_pos Real.pi_pos (by positivity)
  set r : ℝ := r₀ * Real.exp (-u / ρ)
  have hr : r ∈ Set.Ioc 0 r₀ := sector_radius_mem_Ioc hr₀ hρ hu
  have hrN : 0 < r ^ N := pow_pos hr.1 N
  constructor
  · rw [norm_sectorWeighted hr₀, sectorMap_polar,
      show ((u : ℂ) + ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I).re = u by simp,
      show ((u : ℂ) + ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I).im = -(Real.pi / 2) by simp,
      Real.cos_neg, Real.cos_pi_div_two, mul_zero, Real.exp_zero, mul_one,
      show -(-(Real.pi / 2)) / ρ = β by simp only [ρ]; field_simp [hβ_pos.ne', Real.pi_ne_zero]]
    exact (mul_le_mul_of_nonneg_left (hbdry r hr).1 hrN.le).trans_eq (mul_div_cancel₀ K hrN.ne')
  · rw [norm_sectorWeighted hr₀, sectorMap_polar,
      show ((u : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I).re = u by simp,
      show ((u : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I).im = Real.pi / 2 by simp,
      Real.cos_pi_div_two, mul_zero, Real.exp_zero, mul_one,
      show -(Real.pi / 2) / ρ = -β by simp only [ρ]; field_simp [hβ_pos.ne', Real.pi_ne_zero],
      Complex.ofReal_neg]
    exact (mul_le_mul_of_nonneg_left (hbdry r hr).2 hrN.le).trans_eq (mul_div_cancel₀ K hrN.ne')

/-! ### Critical-order sector Phragmén–Lindelöf principle -/

/-- Critical-order sector Phragmén–Lindelöf principle: if `F : ℂ → E` is holomorphic on
`ℂ \ {0}`, has polynomial bound `K / r ^ N` on the boundary rays `arg z = ±β`, satisfies
the critical-order exponential bound `C₀ * exp (c₀ / r ^ (π / (2 β)))` in the open sector,
and has exponential type `≤ a` (`a ≥ 0`) along the positive real ray, then throughout the
closed sector `0 < r ≤ r₀`, `θ ∈ [-β, β]`, `F` satisfies the Phragmén–Lindelöf indicator
bound `(M / r ^ N) * exp (a * cos (π / (2 β) * θ) / r ^ (π / (2 β)))` for some `M > 0`. -/
theorem norm_le_of_sector_critical_phragmenLindelof
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : ℂ → E} {r₀ β K C₀ c₀ a C_ray : ℝ} {N : ℕ}
    (hr₀ : 0 < r₀) (hβ_pos : 0 < β) (hβ_le : β ≤ Real.pi)
    (ha : 0 ≤ a)
    (hF : DifferentiableOn ℂ F ({0}ᶜ : Set ℂ))
    (hbdry : ∀ r ∈ Set.Ioc 0 r₀,
      ‖F ((r : ℂ) * Complex.exp ((β : ℂ) * Complex.I))‖ ≤ K / r ^ N ∧
      ‖F ((r : ℂ) * Complex.exp (-(β : ℂ) * Complex.I))‖ ≤ K / r ^ N)
    (hsec : ∀ r ∈ Set.Ioo 0 r₀, ∀ θ ∈ Set.Ioo (-β) β,
      ‖F ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤
        C₀ * Real.exp (c₀ / r ^ (Real.pi / (2 * β))))
    (hray : ∀ r ∈ Set.Ioc 0 r₀,
      ‖F (r : ℂ)‖ ≤ C_ray * Real.exp (a / r ^ (Real.pi / (2 * β)))) :
    ∃ M > (0 : ℝ), ∀ r ∈ Set.Ioc 0 r₀, ∀ θ ∈ Set.Icc (-β) β,
      ‖F ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤
        (M / r ^ N) * Real.exp (a * Real.cos (Real.pi / (2 * β) * θ) /
          r ^ (Real.pi / (2 * β))) := by
  set ρ : ℝ := Real.pi / (2 * β)
  have hρ : 0 < ρ := div_pos Real.pi_pos (by positivity)
  set H : ℂ → E := sectorWeighted F r₀ β a N
  have hH_diff : Differentiable ℂ H := differentiable_sectorWeighted hr₀ hF
  obtain ⟨M₀, hM₀⟩ := exists_bound_sectorWeighted_left (F := F) (a := a) (N := N) (β := β) hr₀ hF
  set M : ℝ := max (max M₀ (max (r₀ ^ N * max C_ray 0) (max K 0))) 1
  have hM₀_le : M₀ ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hMray_le : r₀ ^ N * max C_ray 0 ≤ M :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)
  have hMK_le : K ≤ M := le_trans (le_max_left K 0)
    (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _))
  have hray_edge : ∀ u : ℝ, 0 ≤ u → ‖H ((u : ℂ) + (0 : ℂ) * Complex.I)‖ ≤ M := fun u hu ↦ by
    rw [norm_sectorWeighted hr₀]
    have hre : ((u : ℂ) + (0 : ℂ) * Complex.I).re = u := by simp
    have him : ((u : ℂ) + (0 : ℂ) * Complex.I).im = 0 := by simp
    rw [hre, him, Real.cos_zero, mul_one, sectorMap_polar, hre, him]
    simp only [neg_zero, zero_div, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
    set r : ℝ := r₀ * Real.exp (-u / ρ)
    have hr : r ∈ Set.Ioc 0 r₀ := sector_radius_mem_Ioc hr₀ hρ hu
    rw [show -a * r₀ ^ (-ρ) * Real.exp u = -(a / r ^ ρ) by
      rw [div_sectorMap_rpow hr₀ hρ a u]; ring]
    have h1 : Real.exp (-(a / r ^ ρ)) * ‖F (r : ℂ)‖ ≤ max C_ray 0 :=
      (mul_le_mul_of_nonneg_left (hray r hr) (Real.exp_pos _).le).trans
        (by rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
            exact le_max_left _ _)
    calc r ^ N * Real.exp (-(a / r ^ ρ)) * ‖F (r : ℂ)‖
        = r ^ N * (Real.exp (-(a / r ^ ρ)) * ‖F (r : ℂ)‖) := mul_assoc _ _ _
      _ ≤ r₀ ^ N * max C_ray 0 := mul_le_mul (pow_le_pow_left₀ hr.1.le hr.2 N) h1
            (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) (pow_nonneg hr₀.le N)
      _ ≤ M := hMray_le
  have hgrowth_all : ∀ s ∈ Set.Ioi (0 : ℝ) ×ℂ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2),
      ‖H s‖ ≤ (r₀ ^ N * max C₀ 0) * Real.exp ((c₀ * r₀ ^ (-ρ)) * Real.exp (1 * s.re)) := by
    intro s hs; rw [norm_sectorWeighted hr₀]
    set r : ℝ := r₀ * Real.exp (-s.re / ρ)
    have hr : r ∈ Set.Ioo 0 r₀ := ⟨by positivity, by
      have := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos hs.1) hρ); nlinarith⟩
    have hexp_le : Real.exp (-a * r₀ ^ (-ρ) * Real.exp s.re * Real.cos s.im) ≤ 1 := by
      have hcos := Real.cos_nonneg_of_mem_Icc ⟨hs.2.1.le, hs.2.2.le⟩
      have hpos : 0 ≤ a * r₀ ^ (-ρ) * Real.exp s.re * Real.cos s.im := by positivity
      exact Real.exp_le_one_iff.mpr (by linarith)
    have hF_le : ‖F (sectorMap r₀ ρ s)‖ ≤
        max C₀ 0 * Real.exp ((c₀ * r₀ ^ (-ρ)) * Real.exp (1 * s.re)) := by
      rw [sectorMap_polar, one_mul]
      have h1 := hsec r hr (-s.im / ρ) (sector_angle_mem_Ioo hβ_pos hs.2)
      rw [div_sectorMap_rpow hr₀ hρ c₀ s.re] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left C₀ 0) (Real.exp_pos _).le)
    calc r ^ N * Real.exp (-a * r₀ ^ (-ρ) * Real.exp s.re * Real.cos s.im) *
          ‖F (sectorMap r₀ ρ s)‖
        ≤ r₀ ^ N * (max C₀ 0 * Real.exp ((c₀ * r₀ ^ (-ρ)) * Real.exp (1 * s.re))) := by
          have hmul1 : r ^ N * Real.exp (-a * r₀ ^ (-ρ) * Real.exp s.re * Real.cos s.im) ≤
              r₀ ^ N := (mul_le_mul_of_nonneg_left hexp_le (pow_nonneg hr.1.le N)).trans
            (by rw [mul_one]; exact pow_le_pow_left₀ hr.1.le hr.2.le N)
          exact mul_le_mul hmul1 hF_le (norm_nonneg _) (pow_nonneg hr₀.le N)
      _ = (r₀ ^ N * max C₀ 0) * Real.exp ((c₀ * r₀ ^ (-ρ)) * Real.exp (1 * s.re)) := by ring
  have hH_le_M : ∀ s ∈ Set.Ici (0 : ℝ) ×ℂ Set.Icc (-(Real.pi / 2)) (Real.pi / 2), ‖H s‖ ≤ M := by
    intro s hs
    by_cases him : 0 ≤ s.im
    · exact norm_le_of_halfStrip_phragmenLindelof (by positivity) zero_le_one
        (by rw [show Real.pi / (Real.pi / 2 - 0) = 2 by field_simp [Real.pi_ne_zero]; ring]
            norm_num)
        hH_diff.continuous.continuousOn hH_diff.differentiableOn
        (fun w hw ↦ hgrowth_all w ⟨hw.1, by linarith [Real.pi_pos, hw.2.1], hw.2.2⟩)
        (fun v hv ↦ (hM₀ v ⟨by linarith [Real.pi_pos, hv.1], hv.2⟩).trans hM₀_le)
        (fun u hu ↦ by simpa using hray_edge u hu)
        (fun u hu ↦ (norm_sectorWeighted_edges hr₀ hβ_pos hbdry hu).2.trans hMK_le)
        ⟨hs.1, him, hs.2.2⟩
    · exact norm_le_of_halfStrip_phragmenLindelof (by linarith [Real.pi_pos]) zero_le_one
        (by rw [show Real.pi / (0 - -(Real.pi / 2)) = 2 by field_simp [Real.pi_ne_zero]; ring]
            norm_num)
        hH_diff.continuous.continuousOn hH_diff.differentiableOn
        (fun w hw ↦ hgrowth_all w ⟨hw.1, hw.2.1, by linarith [Real.pi_pos, hw.2.2]⟩)
        (fun v hv ↦ (hM₀ v ⟨hv.1, by linarith [Real.pi_pos, hv.2]⟩).trans hM₀_le)
        (fun u hu ↦ (norm_sectorWeighted_edges hr₀ hβ_pos hbdry hu).1.trans hMK_le)
        (fun u hu ↦ by simpa using hray_edge u hu) ⟨hs.1, hs.2.1, le_of_not_ge him⟩
  refine ⟨M, lt_of_lt_of_le one_pos (le_max_right _ _), fun r hr θ hθ ↦ ?_⟩
  obtain ⟨hs_mem, hz_eq, hr_eq, hs_im⟩ := sectorMap_preimage hr₀ hβ_pos hr hθ
  set s : ℂ := ((ρ * Real.log (r₀ / r) : ℝ) : ℂ) + ((-ρ * θ : ℝ) : ℂ) * Complex.I
  have hs_bound : ‖H s‖ ≤ M := hH_le_M s hs_mem
  rw [norm_sectorWeighted hr₀ s, hz_eq, sector_exponent_eq hr₀ hρ a s.re s.im, hr_eq, hs_im,
    show -(Real.pi / (2 * β)) * θ = -(ρ * θ) by simp only [ρ]; ring, Real.cos_neg] at hs_bound
  calc ‖F ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖
      ≤ M / (r ^ N * Real.exp (-(a * Real.cos (ρ * θ) / r ^ ρ))) :=
        (le_div_iff₀' (mul_pos (pow_pos hr.1 N) (Real.exp_pos _))).mpr hs_bound
    _ = (M / r ^ N) * Real.exp (a * Real.cos (ρ * θ) / r ^ ρ) := by
        rw [div_mul_eq_div_div, div_eq_mul_inv, Real.exp_neg, inv_inv]

/-! ### Zero-type sector Phragmén–Lindelöf corollary -/

/-- Zero-type sector Phragmén–Lindelöf principle: under the critical-order hypotheses of
`PaperLib.Complex.norm_le_of_sector_critical_phragmenLindelof`, if the exponential type along the
positive real ray is zero (every `ε > 0` admits a constant `C_ε > 0`), then `F` obeys a
pure polynomial bound `M / r ^ N` across the entire closed sector. -/
theorem norm_le_of_sector_zero_type_phragmenLindelof
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : ℂ → E} {r₀ β K C₀ c₀ : ℝ} {N : ℕ}
    (hr₀ : 0 < r₀) (hβ_pos : 0 < β) (hβ_le : β ≤ Real.pi)
    (hF : DifferentiableOn ℂ F ({0}ᶜ : Set ℂ))
    (hbdry : ∀ r ∈ Set.Ioc 0 r₀,
      ‖F ((r : ℂ) * Complex.exp ((β : ℂ) * Complex.I))‖ ≤ K / r ^ N ∧
      ‖F ((r : ℂ) * Complex.exp (-(β : ℂ) * Complex.I))‖ ≤ K / r ^ N)
    (hsec : ∀ r ∈ Set.Ioo 0 r₀, ∀ θ ∈ Set.Ioo (-β) β,
      ‖F ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤
        C₀ * Real.exp (c₀ / r ^ (Real.pi / (2 * β))))
    (hzero : ∀ ε > (0 : ℝ), ∃ C_ε > (0 : ℝ), ∀ r ∈ Set.Ioc 0 r₀,
      ‖F (r : ℂ)‖ ≤ C_ε * Real.exp (ε / r ^ (Real.pi / (2 * β)))) :
    ∃ M > (0 : ℝ), ∀ r ∈ Set.Ioc 0 r₀, ∀ θ ∈ Set.Icc (-β) β,
      ‖F ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤ M / r ^ N := by
  set ρ : ℝ := Real.pi / (2 * β)
  have hρ : 0 < ρ := div_pos Real.pi_pos (by positivity)
  set G : ℂ → E := sectorWeighted F r₀ β 0 N
  obtain ⟨M₀, hM₀⟩ := exists_bound_sectorWeighted_left (F := F) (a := 0) (N := N) (β := β) hr₀ hF
  set M : ℝ := max (max M₀ K) 1
  have hM₀_le : M₀ ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hMK_le : K ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have hG_le_M : ∀ s ∈ Set.Ici (0 : ℝ) ×ℂ Set.Icc (-(Real.pi / 2)) (Real.pi / 2), ‖G s‖ ≤ M := by
    intro s hs
    set f : ℝ → ℝ := fun δ ↦ ‖sectorWeighted F r₀ β δ N s‖
    have hf_le : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0), f δ ≤ M := by
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      obtain ⟨_, _, hray_ε⟩ := hzero (δ / 2) (half_pos hδ)
      obtain ⟨M_δ, hM_δ_pos, hcrit⟩ := norm_le_of_sector_critical_phragmenLindelof
        hr₀ hβ_pos hβ_le (half_pos hδ).le hF hbdry hsec hray_ε
      have hGδ_diff : Differentiable ℂ (sectorWeighted F r₀ β δ N) :=
        differentiable_sectorWeighted hr₀ hF
      refine norm_le_of_halfStrip_phragmenLindelof (by linarith [Real.pi_pos]) le_rfl
        (by rw [show Real.pi / (Real.pi / 2 - -(Real.pi / 2)) = 1 by
              field_simp [Real.pi_ne_zero]; ring]
            norm_num)
        hGδ_diff.continuous.continuousOn hGδ_diff.differentiableOn
        (C := M_δ) (B := 0) (c := 0) ?_ ?_
        (fun u hu ↦ (norm_sectorWeighted_edges hr₀ hβ_pos hbdry hu).1.trans hMK_le)
        (fun u hu ↦ (norm_sectorWeighted_edges hr₀ hβ_pos hbdry hu).2.trans hMK_le) hs
      · intro w hw
        rw [norm_sectorWeighted hr₀ w, zero_mul, Real.exp_zero, mul_one,
          sector_exponent_eq hr₀ hρ δ w.re w.im, sectorMap_polar]
        set r : ℝ := r₀ * Real.exp (-w.re / ρ)
        have hr : r ∈ Set.Ioc 0 r₀ := sector_radius_mem_Ioc hr₀ hρ hw.1.le
        have hθ := sector_angle_mem_Ioo hβ_pos hw.2
        have hF_le := hcrit r hr (-w.im / ρ) ⟨hθ.1.le, hθ.2.le⟩
        rw [show Real.cos (ρ * (-w.im / ρ)) = Real.cos w.im by
          rw [show ρ * (-w.im / ρ) = -w.im by field_simp [hρ.ne'], Real.cos_neg]] at hF_le
        have hrN : 0 < r ^ N := pow_pos hr.1 N
        have hle_exp : Real.exp (-(δ * Real.cos w.im / r ^ ρ)) *
            Real.exp (δ / 2 * Real.cos w.im / r ^ ρ) ≤ 1 := by
          rw [← Real.exp_add, Real.exp_le_one_iff]
          have hcos := Real.cos_nonneg_of_mem_Icc ⟨hw.2.1.le, hw.2.2.le⟩
          have hδ0 : 0 < δ := hδ
          have hr0 : 0 < r := hr.1
          have hnn : 0 ≤ (δ / 2) * Real.cos w.im / r ^ ρ := by positivity
          linarith [show -(δ * Real.cos w.im / r ^ ρ) + δ / 2 * Real.cos w.im / r ^ ρ =
            -((δ / 2) * Real.cos w.im / r ^ ρ) by ring]
        calc r ^ N * Real.exp (-(δ * Real.cos w.im / r ^ ρ)) *
              ‖F ((r : ℂ) * Complex.exp (((-w.im / ρ : ℝ) : ℂ) * Complex.I))‖
            ≤ r ^ N * Real.exp (-(δ * Real.cos w.im / r ^ ρ)) *
                ((M_δ / r ^ N) * Real.exp (δ / 2 * Real.cos w.im / r ^ ρ)) :=
              mul_le_mul_of_nonneg_left hF_le (mul_nonneg hrN.le (Real.exp_pos _).le)
          _ = M_δ * (Real.exp (-(δ * Real.cos w.im / r ^ ρ)) *
                Real.exp (δ / 2 * Real.cos w.im / r ^ ρ)) := by field_simp [hrN.ne']
          _ ≤ M_δ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hle_exp hM_δ_pos.le
      · intro v hv
        rw [norm_sectorWeighted hr₀]
        have hre : ((v : ℂ) * Complex.I).re = 0 := by simp
        have him : ((v : ℂ) * Complex.I).im = v := by simp
        rw [hre, him, Real.exp_zero, mul_one]
        have hexp_le : Real.exp (-δ * r₀ ^ (-ρ) * Real.cos v) ≤ 1 := by
          have hcos := Real.cos_nonneg_of_mem_Icc hv
          have hδ0 : 0 < δ := hδ
          have hpos : 0 ≤ δ * r₀ ^ (-ρ) * Real.cos v := by positivity
          exact Real.exp_le_one_iff.mpr (by linarith)
        have hGv : ‖G ((v : ℂ) * Complex.I)‖ =
            (r₀ * Real.exp (-0 / ρ)) ^ N * ‖F (sectorMap r₀ ρ ((v : ℂ) * Complex.I))‖ := by
          rw [norm_sectorWeighted hr₀, hre]
          simp only [neg_zero, zero_mul, Real.exp_zero, mul_one]; rfl
        have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le
          (show 0 ≤ (r₀ * Real.exp (-0 / ρ)) ^ N by positivity))
          (norm_nonneg (F (sectorMap r₀ ρ ((v : ℂ) * Complex.I))))
        rw [mul_one, ← hGv] at h1
        exact h1.trans ((hM₀ v hv).trans hM₀_le)
    have hf_tendsto : Filter.Tendsto f (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds ‖G s‖) := by
      have hcont_f : Continuous f := by unfold f sectorWeighted; fun_prop
      exact (hcont_f.tendsto 0).mono_left nhdsWithin_le_nhds
    exact le_of_tendsto hf_tendsto hf_le
  refine ⟨M, lt_of_lt_of_le one_pos (le_max_right _ _), fun r hr θ hθ ↦ ?_⟩
  obtain ⟨hs_mem, hz_eq, hr_eq, _⟩ := sectorMap_preimage hr₀ hβ_pos hr hθ
  set s : ℂ := ((ρ * Real.log (r₀ / r) : ℝ) : ℂ) + ((-ρ * θ : ℝ) : ℂ) * Complex.I
  have hs_bound : ‖G s‖ ≤ M := hG_le_M s hs_mem
  rw [norm_sectorWeighted hr₀ s, hr_eq, hz_eq] at hs_bound
  simp only [neg_zero, zero_mul, Real.exp_zero, mul_one] at hs_bound
  exact (le_div_iff₀' (pow_pos hr.1 N)).mpr hs_bound

/-! ### Sharpness witness -/

/-- Sharpness witness for `PaperLib.Complex.norm_le_of_sector_critical_phragmenLindelof`: the
holomorphic function `z ↦ exp (z⁻¹)` on `ℂ \ {0}` attains the critical exponential bound
with `β = π / 2`, `a = 1`, `N = 0`, `M = 1` identically across the right half-plane, and
admits no uniform (`a = 0`) bound along the positive real ray `(0, 1]`. -/
private theorem exp_inv_sector_critical_witness :
    DifferentiableOn ℂ (fun z : ℂ ↦ Complex.exp z⁻¹) ({0}ᶜ : Set ℂ) ∧
    (∀ r ∈ Set.Ioc (0 : ℝ) 1, ∀ θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2),
      ‖Complex.exp ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹‖ =
        ((1 : ℝ) / r ^ (0 : ℕ)) *
          Real.exp (1 * Real.cos (Real.pi / (2 * (Real.pi / 2)) * θ) /
            r ^ (Real.pi / (2 * (Real.pi / 2))))) ∧
    (¬ ∃ M : ℝ, ∀ r ∈ Set.Ioc (0 : ℝ) 1, ‖Complex.exp (r : ℂ)⁻¹‖ ≤ M) := by
  refine ⟨fun z hz ↦ (Complex.differentiable_exp.differentiableAt.comp z
      (differentiableAt_inv hz)).differentiableWithinAt, ?_, ?_⟩
  · intro r _ θ _
    have hρ : Real.pi / (2 * (Real.pi / 2)) = 1 := by field_simp [Real.pi_ne_zero]
    rw [hρ, one_mul, one_mul, pow_zero, div_one, one_mul, Real.rpow_one, mul_inv,
      ← Complex.exp_neg, Complex.norm_exp]
    congr 1
    rw [show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by simp, ← Complex.ofReal_inv,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.exp_ofReal_mul_I_re, Real.cos_neg, inv_mul_eq_div]
  · rintro ⟨M, hM⟩
    set t : ℝ := max M 1 + 1
    have h1 := hM t⁻¹ ⟨inv_pos.mpr (by positivity),
      inv_le_one_of_one_le₀ (by linarith [le_max_right M 1])⟩
    rw [← Complex.ofReal_inv, inv_inv, Complex.norm_exp_ofReal] at h1
    linarith [Real.add_one_le_exp t, le_max_left M 1]

end PaperLib.Complex

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.RelaxationOscillation.PlanarFlow

import PaperLib.Analysis.ODE.RelaxationOscillation.Geometry
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Pontryagin–Rodygin Delayed Entry-Exit Transitions Along an Invariant Axis

Quantitative slow-time trajectory bounds, exit-height asymptotics, bidirectional
$O(\varepsilon^{2/3})$
Hausdorff proximity, and exact logarithmic divergence cancellation under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) for planar Pontryagin–Rodygin entry-exit transitions
along the invariant vertical boundary $\{u = 0\}$ of a slow-fast Kolmogorov system
$$u'(s) = \frac{u\,\varphi(u, v)}{\varepsilon}, \qquad v'(s) = g(u, v).$$

## Main definitions

* `PaperLib.Dynamics.entryExitPotential`: the Pontryagin–Rodygin potential
  $G_0(v) = \int_{v_0}^v \frac{\varphi(0, \xi)}{g(0, \xi)}\,\mathrm{d}\xi$.

## Main results

* `PaperLib.Dynamics.entryExitPotential_neg_on_Ioo`: strict unimodal monotonicity, negativity on
  $(v_0, v_1)$, and boundary coercivity of `entryExitPotential`.
* `PaperLib.Dynamics.exists_entryExit_transition`: full quantitative entry-exit transition from
  $(\delta_u, v_{\mathrm{in}})$ to $(\delta_u, v_{\mathrm{out}})$ with $O(\varepsilon^{2/3})$ exit
  accuracy, $\int u(s)\,\mathrm{d}s \le C_u \varepsilon$, bidirectional $O(\varepsilon^{2/3})$
  proximity to the singular cornered segment, and $O(1)$ integrated divergence.

## References

* L. S. Pontryagin and L. V. Rodygin, "Approximate solution of a system of ordinary differential
  equations involving a small parameter in the derivatives", *Dokl. Akad. Nauk SSSR* 131 (1960),
  255–258.
* P. De Maesschalck and S. Schecter, "The entry–exit function and geometric singular perturbation
  theory", *J. Differential Equations* 260 (2016), 6697–6715.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff NNReal

open ODE PaperLib.ODE

namespace PaperLib.Dynamics

/-! ## 1. Elementary Calculus and Exponential Decay Helpers -/

private lemma drift_le {ψ ψ' : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn ψ (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b, HasDerivAt ψ (ψ' t) t ∧ ψ' t ≤ M) :
    ψ b ≤ ψ a + M * (b - a) := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope ψ ψ' hlt hcont fun t ht ↦ (hderiv t ht).1
    have h1 := (div_le_iff₀ (sub_pos.mpr hlt)).mp (hslope.symm ▸ (hderiv c hc).2)
    linarith

private lemma drift_ge {ψ ψ' : ℝ → ℝ} {a b m : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn ψ (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b, HasDerivAt ψ (ψ' t) t ∧ m ≤ ψ' t) :
    ψ a + m * (b - a) ≤ ψ b := by
  have h := drift_le (ψ := fun s ↦ -ψ s) (ψ' := fun s ↦ -ψ' s) (M := -m) hab hcont.neg
    fun t ht ↦ ⟨(hderiv t ht).1.neg, by linarith [(hderiv t ht).2]⟩
  linarith

private lemma exp_neg_le_four_div_sq {x : ℝ} (hx : 0 < x) :
    Real.exp (-x) ≤ 4 / x ^ 2 := by
  have h1 : x / 2 ≤ Real.exp (x / 2) := by linarith [Real.add_one_le_exp (x / 2)]
  have hsq : (x / 2) ^ 2 ≤ Real.exp x := by
    have h2 : (x / 2) ^ 2 ≤ Real.exp (x / 2) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    have hexp2 : Real.exp (x / 2) ^ 2 = Real.exp x := by
      rw [← Real.exp_nat_mul, show (2 : ℕ) * (x / 2) = x by push_cast; ring]
    rwa [hexp2] at h2
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos x) (div_pos (by norm_num) (sq_pos_of_pos hx))]
  refine le_trans ?_ hsq
  field_simp [hx.ne']
  norm_num

private lemma exp_neg_rpow_inv_three_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    Real.exp (-(ε ^ (-(1 : ℝ) / 3))) ≤ 27 * ε ^ ((2 : ℝ) / 3) := by
  set y : ℝ := ε ^ (-(1 : ℝ) / 3)
  have _hy : 0 < y := Real.rpow_pos_of_pos hε _
  have h1 : y / 3 ≤ Real.exp (y / 3) := by linarith [Real.add_one_le_exp (y / 3)]
  have hcube : (y / 3) ^ 3 ≤ Real.exp y := by
    have h2 : (y / 3) ^ 3 ≤ Real.exp (y / 3) ^ 3 := pow_le_pow_left₀ (by positivity) h1 3
    have hexp3 : Real.exp (y / 3) ^ 3 = Real.exp y := by
      rw [← Real.exp_nat_mul, show (3 : ℕ) * (y / 3) = y by push_cast; ring]
    rwa [hexp3] at h2
  have hy3 : y ^ 3 = ε⁻¹ := by
    dsimp [y]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le,
      show -(1 : ℝ) / 3 * (3 : ℕ) = -1 by push_cast; norm_num, Real.rpow_neg_one]
  have hexp_le : Real.exp (-y) ≤ 27 * ε := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos y) (by positivity)]
    refine le_trans ?_ hcube
    rw [div_pow, hy3]
    field_simp [hε.ne']
    norm_num
  have hε_le_rpow : ε ≤ ε ^ ((2 : ℝ) / 3) := by
    conv_lhs => rw [← Real.rpow_one ε]
    exact Real.rpow_le_rpow_of_exponent_ge hε hε1 (by norm_num)
  linarith

private lemma eventually_lt_right_of_hasDerivAt_neg {u : ℝ → ℝ} {a c d : ℝ}
    (hd : HasDerivAt u d a) (h0 : u a = c) (hd_neg : d < 0) : ∀ᶠ t in 𝓝[>] a, u t < c := by
  have hsl := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
    (nhdsWithin_mono a fun _ hx ↦ ne_of_gt (Set.mem_Ioi.mp hx)) (Iio_mem_nhds hd_neg)
  filter_upwards [hsl, self_mem_nhdsWithin] with t ht hgt
  change slope u a t < 0 at ht
  rw [slope_def_field, h0] at ht
  linarith [(div_neg_iff.mp ht).resolve_left (fun h ↦ (not_lt.mpr h.2.le) (sub_pos.mpr hgt))]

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
  · set tStar := sInf Bad
    have hmem : tStar ∈ Bad := hcl.csInf_mem hne hbdd
    have hgt : t_a < tStar := hmem.1.1.lt_of_ne' fun e ↦ hmem.2 (e ▸ hle_a t_a ⟨hta, le_rfl⟩)
    refine ⟨tStar, ⟨hta.trans hgt, hmem.1.2⟩, fun t ht ↦ ?_, fun _ ↦ hmem.2⟩
    rcases le_or_gt t t_a with h1 | h1
    · exact hle_a t ⟨ht.1, h1⟩
    · by_contra hn
      exact absurd (csInf_le hbdd ⟨⟨h1.le, ht.2.le.trans hmem.1.2⟩, hn⟩) (not_le.mpr ht.2)
  · refine ⟨T, ⟨haT, le_rfl⟩, fun t ht ↦ ?_, fun hlt ↦ absurd hlt (lt_irrefl T)⟩
    rcases le_or_gt t t_a with h1 | h1
    · exact hle_a t ⟨ht.1, h1⟩
    · by_contra hn
      exact hne ⟨t, ⟨h1.le, ht.2.le⟩, hn⟩

private lemma integral_exp_decay_le {δ c ε a b : ℝ} (hδ : 0 ≤ δ) (hc : 0 < c) (hε : 0 < ε)
    (hab : a ≤ b) {u : ℝ → ℝ} (hu_cont : ContinuousOn u (Icc a b))
    (hu_le : ∀ s ∈ Icc a b, u s ≤ δ * Real.exp (-(c / ε) * (s - a))) :
    ∫ s in a..b, u s ≤ (δ / c) * ε := by
  have hexp_cont : Continuous (fun s : ℝ ↦ δ * Real.exp (-(c / ε) * (s - a))) := by fun_prop
  have hmono := intervalIntegral.integral_mono_on (μ := volume) hab
    (hu_cont.intervalIntegrable_of_Icc hab) (hexp_cont.intervalIntegrable a b) hu_le
  let F : ℝ → ℝ := fun s ↦ -(δ * ε / c) * Real.exp (-(c / ε) * (s - a))
  have hF_deriv : ∀ s ∈ uIcc a b,
      HasDerivAt F (δ * Real.exp (-(c / ε) * (s - a))) s := fun s _ ↦ by
    have hd1 : HasDerivAt (fun r : ℝ ↦ -(c / ε) * (r - a)) (-(c / ε)) s := by
      simpa using ((hasDerivAt_id s).sub_const a).const_mul (-(c / ε))
    exact ((hd1.exp).const_mul (-(δ * ε / c))).congr_deriv (by field_simp [hc.ne', hε.ne'])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
    (hexp_cont.intervalIntegrable a b)] at hmono
  have hexp_pos : 0 ≤ (δ * ε / c) * Real.exp (-(c / ε) * (b - a)) := by positivity
  dsimp only [F] at hmono
  rw [show -(δ * ε / c) * Real.exp (-(c / ε) * (a - a)) = -(δ * ε / c) by simp] at hmono
  linarith [show δ * ε / c = (δ / c) * ε by ring]

private lemma integral_exp_grow_le {δ c ε a b : ℝ} (hδ : 0 ≤ δ) (hc : 0 < c) (hε : 0 < ε)
    (hab : a ≤ b) {u : ℝ → ℝ} (hu_cont : ContinuousOn u (Icc a b))
    (hu_le : ∀ s ∈ Icc a b, u s ≤ δ * Real.exp (-(c / ε) * (b - s))) :
    ∫ s in a..b, u s ≤ (δ / c) * ε := by
  have hexp_cont : Continuous (fun s : ℝ ↦ δ * Real.exp (-(c / ε) * (b - s))) := by fun_prop
  have hmono := intervalIntegral.integral_mono_on (μ := volume) hab
    (hu_cont.intervalIntegrable_of_Icc hab) (hexp_cont.intervalIntegrable a b) hu_le
  let F : ℝ → ℝ := fun s ↦ (δ * ε / c) * Real.exp (-(c / ε) * (b - s))
  have hF_deriv : ∀ s ∈ uIcc a b,
      HasDerivAt F (δ * Real.exp (-(c / ε) * (b - s))) s := fun s _ ↦ by
    have hd1 : HasDerivAt (fun r : ℝ ↦ -(c / ε) * (b - r)) (c / ε) s :=
      (((hasDerivAt_const s b).sub (hasDerivAt_id s)).const_mul (-(c / ε))).congr_deriv (by ring)
    exact ((hd1.exp).const_mul (δ * ε / c)).congr_deriv (by field_simp [hc.ne', hε.ne'])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
    (hexp_cont.intervalIntegrable a b)] at hmono
  have hexp_pos : 0 ≤ (δ * ε / c) * Real.exp (-(c / ε) * (b - a)) := by positivity
  dsimp only [F] at hmono
  rw [show (δ * ε / c) * Real.exp (-(c / ε) * (b - b)) = δ * ε / c by simp] at hmono
  linarith [show δ * ε / c = (δ / c) * ε by ring]

/-! ## 2. Pontryagin–Rodygin Entry-Exit Potential -/

/-- The Pontryagin–Rodygin entry-exit potential
$G_0(v) = \int_{v_0}^v \frac{\varphi(0, \xi)}{g(0, \xi)}\,\mathrm{d}\xi$ along $\{u = 0\}$. -/
@[expose] noncomputable def entryExitPotential (φ g : ℝ × ℝ → ℝ) (v₀ v : ℝ) : ℝ :=
  ∫ s in v₀..v, φ (0, s) / g (0, s)

/-- Defining equality for `PaperLib.Dynamics.entryExitPotential`. -/
theorem entryExitPotential_def (φ g : ℝ × ℝ → ℝ) (v₀ v : ℝ) :
    entryExitPotential φ g v₀ v = ∫ s in v₀..v, φ (0, s) / g (0, s) := rfl

private lemma exists_global_ext_entryExitPotential {φ g : ℝ × ℝ → ℝ} {v_min v₀ v_max : ℝ}
    (hv₀ : v₀ ∈ Icc v_min v_max)
    (hφ_cont : ContinuousOn (fun v ↦ φ (0, v)) (Icc v_min v_max))
    (hg_cont : ContinuousOn (fun v ↦ g (0, v)) (Icc v_min v_max))
    (hg_neg : ∀ v ∈ Icc v_min v_max, g (0, v) < 0) :
    ∃ G_ext r_ext : ℝ → ℝ,
      Continuous r_ext ∧
      (∀ v : ℝ, HasDerivAt G_ext (r_ext v) v) ∧
      (∀ v ∈ Icc v_min v_max, r_ext v = φ (0, v) / g (0, v)) ∧
      (∀ v ∈ Icc v_min v_max, entryExitPotential φ g v₀ v = G_ext v) := by
  have hle : v_min ≤ v_max := hv₀.1.trans hv₀.2
  let r : ℝ → ℝ := fun s ↦ φ (0, s) / g (0, s)
  have hr_cont : ContinuousOn r (Icc v_min v_max) :=
    hφ_cont.div hg_cont fun s hs ↦ (hg_neg s hs).ne
  let clamp : ℝ → ℝ := fun s ↦ max v_min (min s v_max)
  have hclamp_mem : ∀ s, clamp s ∈ Icc v_min v_max :=
    fun s ↦ ⟨le_max_left _ _, max_le hle (min_le_right _ _)⟩
  have hclamp_eq : ∀ s ∈ Icc v_min v_max, clamp s = s :=
    fun s hs ↦ by simp [clamp, min_eq_left hs.2, max_eq_right hs.1]
  let r_ext : ℝ → ℝ := fun s ↦ r (clamp s)
  have hr_ext_cont : Continuous r_ext :=
    hr_cont.comp_continuous (continuous_const.max (continuous_id.min continuous_const)) hclamp_mem
  let G_ext : ℝ → ℝ := fun v ↦ ∫ s in v₀..v, r_ext s
  have hG_deriv : ∀ v : ℝ, HasDerivAt G_ext (r_ext v) v := fun v ↦
    intervalIntegral.integral_hasDerivAt_right (hr_ext_cont.intervalIntegrable v₀ v)
      (hr_ext_cont.stronglyMeasurableAtFilter _ _) hr_ext_cont.continuousAt
  refine ⟨G_ext, r_ext, hr_ext_cont, hG_deriv,
    fun v hv ↦ by dsimp only [r_ext, r]; rw [hclamp_eq v hv],
    fun v hv ↦ intervalIntegral.integral_congr fun s hs ↦ ?_⟩
  have hs_mem : s ∈ Icc v_min v_max := uIcc_subset_Icc hv₀ hv hs
  dsimp only [r, r_ext]
  rw [hclamp_eq s hs_mem]

private lemma hasDerivAt_entryExitPotential_on {φ g : ℝ × ℝ → ℝ} {v_min v₀ v_max : ℝ}
    (hv₀ : v₀ ∈ Icc v_min v_max)
    (hφ_cont : ContinuousOn (fun v ↦ φ (0, v)) (Icc v_min v_max))
    (hg_cont : ContinuousOn (fun v ↦ g (0, v)) (Icc v_min v_max))
    (hg_neg : ∀ v ∈ Icc v_min v_max, g (0, v) < 0) :
    ContinuousOn (entryExitPotential φ g v₀) (Icc v_min v_max) ∧
    ∀ v ∈ Ioo v_min v_max,
      HasDerivAt (entryExitPotential φ g v₀) (φ (0, v) / g (0, v)) v := by
  obtain ⟨G_ext, r_ext, _, hG_deriv, hr_eq, hG_eq⟩ :=
    exists_global_ext_entryExitPotential hv₀ hφ_cont hg_cont hg_neg
  refine ⟨(Continuous.continuousOn (continuous_iff_continuousAt.mpr
    fun v ↦ (hG_deriv v).continuousAt)).congr hG_eq, fun v hv ↦ ?_⟩
  have hev : entryExitPotential φ g v₀ =ᶠ[𝓝 v] G_ext :=
    Filter.eventually_of_mem (Icc_mem_nhds hv.1 hv.2) hG_eq
  have hd := (hG_deriv v).congr_of_eventuallyEq hev
  rwa [hr_eq v (Ioo_subset_Icc_self hv)] at hd

/-- Sign profile, strict unimodal monotonicity, and boundary coercivity of
`PaperLib.Dynamics.entryExitPotential`. -/
theorem entryExitPotential_neg_on_Ioo {φ g : ℝ × ℝ → ℝ} {v_min v₀ v_c v₁ v_max : ℝ}
    (hv_min : v_min < v₀) (hv₀_c : v₀ < v_c) (hv_c₁ : v_c < v₁) (hv₁_max : v₁ < v_max)
    (hφ_cont : ContinuousOn (fun v ↦ φ (0, v)) (Icc v_min v_max))
    (hg_cont : ContinuousOn (fun v ↦ g (0, v)) (Icc v_min v_max))
    (hg_neg : ∀ v ∈ Icc v_min v_max, g (0, v) < 0)
    (hφ_pos : ∀ v ∈ Set.Ico v_min v_c, 0 < φ (0, v))
    (hφ_neg : ∀ v ∈ Set.Ioc v_c v_max, φ (0, v) < 0)
    (hbal : entryExitPotential φ g v₀ v₁ = 0) :
    StrictAntiOn (entryExitPotential φ g v₀) (Icc v_min v_c) ∧
    StrictMonoOn (entryExitPotential φ g v₀) (Icc v_c v_max) ∧
    (∀ v ∈ Ioo v₀ v₁, entryExitPotential φ g v₀ v < 0) ∧
    ∃ κ > 0,
      (∀ η ∈ Ioo 0 ((v₁ - v₀) / 4), ∀ v ∈ Icc (v₀ + η) (v₁ - η),
        entryExitPotential φ g v₀ v ≤ -κ * η) ∧
      (∀ v ∈ Icc v_min ((v₀ + v_c) / 2),
        κ * |v - v₀| ≤ |entryExitPotential φ g v₀ v|) := by
  have hv₀_mem : v₀ ∈ Icc v_min v_max := ⟨hv_min.le, (hv₀_c.trans (hv_c₁.trans hv₁_max)).le⟩
  obtain ⟨hG_cont, hG_deriv⟩ := hasDerivAt_entryExitPotential_on hv₀_mem hφ_cont hg_cont hg_neg
  have hG₀_v0 : entryExitPotential φ g v₀ v₀ = 0 := by simp [entryExitPotential_def]
  have hanti : StrictAntiOn (entryExitPotential φ g v₀) (Icc v_min v_c) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc v_min v_c)
      (hG_cont.mono (Icc_subset_Icc_right (hv_c₁.trans hv₁_max).le)) fun v hv ↦ ?_
    rw [interior_Icc] at hv
    rw [(hG_deriv v ⟨hv.1, hv.2.trans (hv_c₁.trans hv₁_max)⟩).deriv]
    exact div_neg_of_pos_of_neg (hφ_pos v ⟨hv.1.le, hv.2⟩)
      (hg_neg v ⟨hv.1.le, (hv.2.trans (hv_c₁.trans hv₁_max)).le⟩)
  have hmono : StrictMonoOn (entryExitPotential φ g v₀) (Icc v_c v_max) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc v_c v_max)
      (hG_cont.mono (Icc_subset_Icc_left (hv_min.trans hv₀_c).le)) fun v hv ↦ ?_
    rw [interior_Icc] at hv
    rw [(hG_deriv v ⟨(hv_min.trans hv₀_c).trans hv.1, hv.2⟩).deriv]
    exact div_pos_of_neg_of_neg (hφ_neg v ⟨hv.1, hv.2.le⟩)
      (hg_neg v ⟨((hv_min.trans hv₀_c).trans hv.1).le, hv.2.le⟩)
  have hneg_Ioo : ∀ v ∈ Ioo v₀ v₁, entryExitPotential φ g v₀ v < 0 := fun v hv ↦ by
    rcases le_or_gt v v_c with hvc | hvc
    · have := hanti ⟨hv_min.le, hv₀_c.le⟩ ⟨hv_min.le.trans hv.1.le, hvc⟩ hv.1
      rwa [hG₀_v0] at this
    · have := hmono ⟨hvc.le, (hv.2.trans hv₁_max).le⟩ ⟨hv_c₁.le, hv₁_max.le⟩ hv.2
      rwa [hbal] at this
  let v_lo : ℝ := (v₀ + v_c) / 2
  have hv_lo_def : v_lo = (v₀ + v_c) / 2 := rfl
  let v_hi : ℝ := (v_c + v₁) / 2
  have hv_hi_def : v_hi = (v_c + v₁) / 2 := rfl
  let r : ℝ → ℝ := fun s ↦ φ (0, s) / g (0, s)
  have hr_cont : ContinuousOn r (Icc v_min v_max) :=
    hφ_cont.div hg_cont fun s hs ↦ (hg_neg s hs).ne
  have hsub_lo : Icc v_min v_lo ⊆ Icc v_min v_max :=
    fun s hs ↦ ⟨hs.1, by linarith only [hs.2, hv_lo_def, hv₀_c, hv_c₁, hv₁_max]⟩
  obtain ⟨v_l, hv_l, hmin_l⟩ := isCompact_Icc.exists_isMinOn
    (⟨v_min, left_mem_Icc.mpr (by linarith only [hv_min, hv₀_c, hv_lo_def])⟩ :
      (Icc v_min v_lo).Nonempty)
    (hr_cont.mono hsub_lo).neg
  simp only [IsMinOn, IsMinFilter, Filter.eventually_principal, Pi.neg_apply] at hmin_l
  set c_lo := -r v_l
  have hc_lo_pos : 0 < c_lo := neg_pos.mpr (div_neg_of_pos_of_neg
    (hφ_pos v_l ⟨hv_l.1, by linarith only [hv_l.2, hv_lo_def, hv₀_c]⟩)
    (hg_neg v_l (hsub_lo hv_l)))
  have hr_le_lo : ∀ s ∈ Icc v_min v_lo, r s ≤ -c_lo := fun s hs ↦ by
    have := hmin_l s hs; dsimp [c_lo]; linarith only [this]
  have hsub_hi : Icc v_hi v_max ⊆ Icc v_min v_max :=
    fun s hs ↦ ⟨by linarith only [hs.1, hv_hi_def, hv_min, hv₀_c, hv_c₁], hs.2⟩
  obtain ⟨v_h, hv_h, hmin_h⟩ := isCompact_Icc.exists_isMinOn
    (⟨v_hi, left_mem_Icc.mpr (by linarith only [hv_c₁, hv₁_max, hv_hi_def])⟩ :
      (Icc v_hi v_max).Nonempty)
    (hr_cont.mono hsub_hi)
  set c_hi := r v_h
  have hc_hi_pos : 0 < c_hi := div_pos_of_neg_of_neg
    (hφ_neg v_h ⟨by linarith only [hv_h.1, hv_hi_def, hv_c₁], hv_h.2⟩)
    (hg_neg v_h (hsub_hi hv_h))
  have hr_ge_hi : ∀ s ∈ Icc v_hi v_max, c_hi ≤ r s := fun s hs ↦ hmin_h hs
  have hsub_mid : Icc v_lo v_hi ⊆ Icc v_min v_max :=
    fun s hs ↦ ⟨by linarith only [hs.1, hv_lo_def, hv_min, hv₀_c],
      by linarith only [hs.2, hv_hi_def, hv_c₁, hv₁_max]⟩
  obtain ⟨v_m, hv_m, hmax_m⟩ := isCompact_Icc.exists_isMaxOn
    (⟨v_lo, left_mem_Icc.mpr (by linarith only [hv₀_c, hv_c₁, hv_lo_def, hv_hi_def])⟩ :
      (Icc v_lo v_hi).Nonempty)
    (hG_cont.mono hsub_mid)
  set μ₀ := -entryExitPotential φ g v₀ v_m
  have hμ₀_pos : 0 < μ₀ := neg_pos.mpr (hneg_Ioo v_m
    ⟨by linarith only [hv_m.1, hv_lo_def, hv₀_c], by linarith only [hv_m.2, hv_hi_def, hv_c₁]⟩)
  have hG_mid : ∀ s ∈ Icc v_lo v_hi, entryExitPotential φ g v₀ s ≤ -μ₀ := fun s hs ↦ by
    have : entryExitPotential φ g v₀ s ≤ entryExitPotential φ g v₀ v_m := hmax_m hs
    dsimp [μ₀]; linarith only [this]
  set κ := min c_lo (min c_hi (4 * μ₀ / (v₁ - v₀)))
  have hκ_pos : 0 < κ := lt_min hc_lo_pos (lt_min hc_hi_pos (div_pos (by positivity) (by linarith)))
  have hκ_le : κ ≤ c_lo ∧ κ ≤ c_hi ∧ κ ≤ 4 * μ₀ / (v₁ - v₀) :=
    ⟨min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
     (min_le_right _ _).trans (min_le_right _ _)⟩
  have hlo_le : ∀ v ∈ Icc v₀ v_lo, entryExitPotential φ g v₀ v ≤ -c_lo * (v - v₀) := fun v hv ↦ by
    have hm := drift_le (M := -c_lo) hv.1
      (hG_cont.mono fun s hs ↦ ⟨hv_min.le.trans hs.1, by linarith [hs.2, hv.2, hv_lo_def]⟩)
      fun s hs ↦ ⟨hG_deriv s ⟨lt_of_le_of_lt hv_min.le hs.1,
          by linarith [hs.2, hv.2, hv_lo_def]⟩,
        hr_le_lo s ⟨hv_min.le.trans hs.1.le, hs.2.le.trans hv.2⟩⟩
    rw [hG₀_v0, zero_add] at hm
    exact hm
  have hlo_ge : ∀ v ∈ Icc v_min v₀, c_lo * (v₀ - v) ≤ entryExitPotential φ g v₀ v := fun v hv ↦ by
    have hm := drift_le (M := -c_lo) hv.2
      (hG_cont.mono fun s hs ↦ ⟨hv.1.trans hs.1, by linarith [hs.2]⟩)
      fun s hs ↦ ⟨hG_deriv s ⟨lt_of_le_of_lt hv.1 hs.1, by linarith [hs.2]⟩,
        hr_le_lo s ⟨hv.1.trans hs.1.le, by linarith [hs.2, hv_lo_def]⟩⟩
    rw [hG₀_v0] at hm
    linarith
  refine ⟨hanti, hmono, hneg_Ioo, κ, hκ_pos, fun η hη v hv ↦ ?_, fun v hv ↦ ?_⟩
  · rcases le_or_gt v v_lo with hv1 | hv1
    · have h1 := hlo_le v ⟨by linarith [hv.1, hη.1], hv1⟩
      nlinarith [hκ_le.1, hv.1, hη.1]
    · rcases le_or_gt v_hi v with hv2 | hv2
      · have hm := drift_ge (m := c_hi) (show v ≤ v₁ by linarith [hv.2, hη.1])
          (hG_cont.mono fun s hs ↦ ⟨by linarith [hs.1, hv2, hv_hi_def],
            hs.2.trans hv₁_max.le⟩)
          fun s hs ↦ ⟨hG_deriv s ⟨by linarith [hs.1, hv2, hv_hi_def],
              lt_of_lt_of_le hs.2 hv₁_max.le⟩,
            hr_ge_hi s ⟨hv2.trans hs.1.le, hs.2.le.trans hv₁_max.le⟩⟩
        rw [hbal] at hm
        nlinarith [hκ_le.2.1, hv.2, hη.1]
      · have hm := hG_mid v ⟨hv1.le, hv2.le⟩
        have h2 : κ * η ≤ (4 * μ₀ / (v₁ - v₀)) * ((v₁ - v₀) / 4) :=
          mul_le_mul hκ_le.2.2 hη.2.le hη.1.le
            (div_nonneg (by positivity) (sub_pos.mpr (hv₀_c.trans hv_c₁)).le)
        have h3 : (4 * μ₀ / (v₁ - v₀)) * ((v₁ - v₀) / 4) = μ₀ := by
          field_simp [(sub_pos.mpr (hv₀_c.trans hv_c₁)).ne']
        linarith
  · rcases le_total v v₀ with hle | hge
    · have h1 := hlo_ge v ⟨hv.1, hle⟩
      have hnn : 0 ≤ c_lo * (v₀ - v) := mul_nonneg hc_lo_pos.le (sub_nonneg.mpr hle)
      rw [abs_of_nonpos (sub_nonpos.mpr hle), abs_of_nonneg (hnn.trans h1)]
      nlinarith [hκ_le.1]
    · have h1 := hlo_le v ⟨hge, hv.2⟩
      have hnp : -c_lo * (v - v₀) ≤ 0 := by nlinarith [hc_lo_pos, sub_nonneg.mpr hge]
      rw [abs_of_nonneg (sub_nonneg.mpr hge), abs_of_nonpos (h1.trans hnp)]
      nlinarith [hκ_le.1]

/-! ## 3. Quantitative Pontryagin–Rodygin Entry-Exit Transition -/

private lemma compact_pos_bounds {α : Type*} [TopologicalSpace α] {K : Set α}
    (hK : IsCompact K) (hKne : K.Nonempty) {ψ : α → ℝ} (hcont : ContinuousOn ψ K)
    (hpos : ∀ p ∈ K, 0 < ψ p) :
    ∃ m M, 0 < m ∧ m ≤ M ∧ ∀ p ∈ K, m ≤ ψ p ∧ ψ p ≤ M := by
  obtain ⟨p₁, hp₁, hmin⟩ := hK.exists_isMinOn hKne hcont
  obtain ⟨p₂, hp₂, hmax⟩ := hK.exists_isMaxOn hKne hcont
  exact ⟨ψ p₁, ψ p₂, hpos p₁ hp₁, hmin hp₂, fun p hp ↦ ⟨hmin hp, hmax hp⟩⟩

private lemma compact_abs_bound {α : Type*} [TopologicalSpace α] {K : Set α}
    (hK : IsCompact K) {ψ : α → ℝ} (hcont : ContinuousOn ψ K) :
    ∃ M > 0, ∀ p ∈ K, |ψ p| ≤ M := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun _ hp ↦ hp.elim⟩
  · obtain ⟨p₀, _, hp₀⟩ := hK.exists_isMaxOn hne hcont.abs
    exact ⟨max |ψ p₀| 1, lt_of_lt_of_le one_pos (le_max_right _ _),
      fun p hp ↦ (hp₀ hp).trans (le_max_left _ _)⟩

private lemma fderiv_apply_contOn {R : Set (ℝ × ℝ)} (hR : IsOpen R) {F : ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ 1 F R) (w : ℝ × ℝ) :
    ContinuousOn (fun p ↦ fderiv ℝ F p w) R :=
  ContinuousOn.clm_apply
    (fun p hp ↦ ((hF.contDiffAt (hR.mem_nhds hp)).fderiv_right (m := 0)
      (by simp)).continuousAt.continuousWithinAt)
    continuousOn_const

private lemma planarDiv_kolmogorov_eq {R U_ext : Set (ℝ × ℝ)} {φ g : ℝ × ℝ → ℝ}
    {Vtilde : ℝ × ℝ → ℝ × ℝ} {ε : ℝ} (hR : IsOpen R) (hU : IsOpen U_ext) (hU_sub : U_ext ⊆ R)
    (hφ : ContDiffOn ℝ 1 φ R) (hg : ContDiffOn ℝ 1 g R)
    (hV_eq : ∀ p ∈ U_ext, Vtilde p = (p.1 * φ p / ε, g p)) {p : ℝ × ℝ} (hp : p ∈ U_ext) :
    planarDiv Vtilde p =
      φ p / ε + p.1 * (fderiv ℝ φ p (1, 0)) / ε + fderiv ℝ g p (0, 1) := by
  let V_ε : ℝ × ℝ → ℝ × ℝ := fun q ↦ (q.1 * φ q / ε, g q)
  have hev : Vtilde =ᶠ[𝓝 p] V_ε := Filter.eventually_of_mem (hU.mem_nhds hp) hV_eq
  have hpR : p ∈ R := hU_sub hp
  have hφ_d : DifferentiableAt ℝ φ p :=
    (hφ.contDiffAt (hR.mem_nhds hpR)).differentiableAt (by simp)
  have hg_d : DifferentiableAt ℝ g p :=
    (hg.contDiffAt (hR.mem_nhds hpR)).differentiableAt (by simp)
  have hV_d : DifferentiableAt ℝ V_ε p :=
    (((differentiableAt_fst.mul hφ_d).mul_const ε⁻¹).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q ↦ by simp [div_eq_mul_inv])).prodMk hg_d
  have h1 : (fderiv ℝ V_ε p (1, 0)).1 = (φ p + p.1 * fderiv ℝ φ p (1, 0)) / ε := by
    have hc : HasDerivAt (fun u : ℝ ↦ (u, p.2)) (1, 0) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    have hdL : HasDerivAt (fun u : ℝ ↦ u * φ (u, p.2) / ε) (fderiv ℝ V_ε p (1, 0)).1 p.1 := by
      simpa [Function.comp_def, V_ε] using
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp p hV_d.hasFDerivAt).comp_hasDerivAt
          p.1 hc
    have hdφ : HasDerivAt (fun u : ℝ ↦ φ (u, p.2)) (fderiv ℝ φ p (1, 0)) p.1 :=
      hφ_d.hasFDerivAt.comp_hasDerivAt p.1 hc
    have hdR : HasDerivAt (fun u : ℝ ↦ u * φ (u, p.2) / ε)
        ((1 * φ p + p.1 * fderiv ℝ φ p (1, 0)) / ε) p.1 :=
      ((hasDerivAt_id p.1).mul hdφ).div_const ε
    rw [one_mul] at hdR
    exact hdL.unique hdR
  have h2 : (fderiv ℝ V_ε p (0, 1)).2 = fderiv ℝ g p (0, 1) := by
    have hc : HasDerivAt (fun v : ℝ ↦ (p.1, v)) (0, 1) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    have hdL : HasDerivAt (fun v : ℝ ↦ g (p.1, v)) (fderiv ℝ V_ε p (0, 1)).2 p.2 := by
      simpa [Function.comp_def, V_ε] using
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp p hV_d.hasFDerivAt).comp_hasDerivAt
          p.2 hc
    have hdR : HasDerivAt (fun v : ℝ ↦ g (p.1, v)) (fderiv ℝ g p (0, 1)) p.2 :=
      hg_d.hasFDerivAt.comp_hasDerivAt p.2 hc
    exact hdL.unique hdR
  rw [planarDiv_def, hev.fderiv_eq, h1, h2]
  ring

private lemma u_exp_integral_identity {ε δ_u T : ℝ} {φ g : ℝ × ℝ → ℝ} {U_ext : Set (ℝ × ℝ)}
    {Vtilde : ℝ × ℝ → ℝ × ℝ} {L : ℝ≥0} (hLip : LipschitzWith L Vtilde)
    (hT : 0 ≤ T) (hφ_cont : ContinuousOn φ U_ext)
    (hV_eq : ∀ p ∈ U_ext, Vtilde p = (p.1 * φ p / ε, g p)) {v_in : ℝ}
    (hmem : ∀ s ∈ Icc 0 T, globalSolution Vtilde hLip (δ_u, v_in) s ∈ U_ext) :
    (∀ s ∈ Icc 0 T,
      (globalSolution Vtilde hLip (δ_u, v_in) s).1 =
        δ_u * Real.exp (∫ r in (0 : ℝ)..s, φ (globalSolution Vtilde hLip (δ_u, v_in) r) / ε)) ∧
    (∀ a ∈ Icc 0 T, ∀ b ∈ Icc 0 T,
      (globalSolution Vtilde hLip (δ_u, v_in) b).1 =
        (globalSolution Vtilde hLip (δ_u, v_in) a).1 *
          Real.exp (∫ r in a..b, φ (globalSolution Vtilde hLip (δ_u, v_in) r) / ε)) := by
  let z := globalSolution Vtilde hLip (δ_u, v_in)
  have hz_cont : Continuous z := continuous_globalSolution_apply Vtilde hLip (δ_u, v_in)
  let clamp : ℝ → ℝ := fun r ↦ max 0 (min r T)
  have hclamp_mem : ∀ r, clamp r ∈ Icc 0 T :=
    fun r ↦ ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩
  have hclamp_eq : ∀ r ∈ Icc 0 T, clamp r = r :=
    fun r hr ↦ by simp [clamp, min_eq_left hr.2, max_eq_right hr.1]
  let f_ext : ℝ → ℝ := fun r ↦ φ (z (clamp r)) / ε
  have hf_ext_cont : Continuous f_ext :=
    (hφ_cont.comp_continuous (hz_cont.comp
      (continuous_const.max (continuous_id.min continuous_const)))
      fun r ↦ hmem (clamp r) (hclamp_mem r)).div_const ε
  let I_ext : ℝ → ℝ := fun s ↦ ∫ r in (0 : ℝ)..s, f_ext r
  have hI_deriv : ∀ s : ℝ, HasDerivAt I_ext (f_ext s) s := fun s ↦
    intervalIntegral.integral_hasDerivAt_right (hf_ext_cont.intervalIntegrable 0 s)
      (hf_ext_cont.stronglyMeasurableAtFilter _ _) hf_ext_cont.continuousAt
  have hI_cont : Continuous I_ext :=
    continuous_iff_continuousAt.mpr fun s ↦ (hI_deriv s).continuousAt
  let H : ℝ → ℝ := fun s ↦ (z s).1 * Real.exp (-I_ext s)
  have hH_cont : Continuous H :=
    (continuous_fst.comp hz_cont).mul (Real.continuous_exp.comp hI_cont.neg)
  have hH_d0 : ∀ s ∈ Ioo 0 T, HasDerivAt H 0 s := fun s hs ↦ by
    have hs_Icc := Ioo_subset_Icc_self hs
    have hdu : HasDerivAt (fun r ↦ (z r).1) ((z s).1 * φ (z s) / ε) s := by
      have hd := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s
        (hasDerivAt_globalSolution Vtilde hLip (δ_u, v_in) s)
      rwa [hV_eq (z s) (hmem s hs_Icc)] at hd
    have hde : HasDerivAt (fun r ↦ Real.exp (-I_ext r)) (Real.exp (-I_ext s) * (-f_ext s)) s :=
      (hI_deriv s).neg.exp
    have hf_eq : f_ext s = φ (z s) / ε := by dsimp [f_ext]; rw [hclamp_eq s hs_Icc]
    exact (hdu.mul hde).congr_deriv (by rw [hf_eq]; ring)
  have hH_eq : ∀ s ∈ Icc 0 T, H s = δ_u := fun s hs ↦ by
    have hle := drift_le (M := 0) hs.1 hH_cont.continuousOn
      fun t ht ↦ ⟨hH_d0 t ⟨ht.1, ht.2.trans_le hs.2⟩, le_rfl⟩
    have hge := drift_ge (m := 0) hs.1 hH_cont.continuousOn
      fun t ht ↦ ⟨hH_d0 t ⟨ht.1, ht.2.trans_le hs.2⟩, le_rfl⟩
    have hH0 : H 0 = δ_u := by simp [H, I_ext, z, globalSolution_zero]
    linarith
  have hI_eq : ∀ a ∈ Icc 0 T, ∀ b ∈ Icc 0 T,
      (∫ r in a..b, f_ext r) = ∫ r in a..b, φ (z r) / ε := fun a ha b hb ↦ by
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    have hr_mem : r ∈ Icc 0 T := uIcc_subset_Icc ha hb hr
    dsimp only [f_ext]
    rw [hclamp_eq r hr_mem]
  have hmain : ∀ s ∈ Icc 0 T, (z s).1 = δ_u * Real.exp (I_ext s) := fun s hs ↦ by
    calc (z s).1 = H s * Real.exp (I_ext s) := by
          dsimp [H]
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ = δ_u * Real.exp (I_ext s) := by rw [hH_eq s hs]
  refine ⟨fun s hs ↦ by rw [hmain s hs]; dsimp [I_ext]; rw [hI_eq 0 ⟨le_rfl, hT⟩ s hs],
    fun a ha b hb ↦ ?_⟩
  rw [hmain b hb, hmain a ha, mul_assoc, ← Real.exp_add]
  congr 2
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (hf_ext_cont.intervalIntegrable (μ := volume) 0 a)
    (hf_ext_cont.intervalIntegrable (μ := volume) a b)
  dsimp only [I_ext]
  rw [← hI_eq a ha b hb, ← hadj]

private lemma entryExit_log_balance {ε δ_u v_min v₀ v_max M_g L_R T : ℝ}
    {φ g : ℝ × ℝ → ℝ} {U_ext : Set (ℝ × ℝ)} {Vtilde : ℝ × ℝ → ℝ × ℝ} {L : ℝ≥0}
    (hLip : LipschitzWith L Vtilde) (hδ_u : 0 < δ_u) (hε : 0 < ε) (hT : 0 ≤ T)
    (hv₀_mem : v₀ ∈ Icc v_min v_max)
    (hφ_cont : ContinuousOn φ U_ext) (hg_cont : ContinuousOn g U_ext)
    (hB_U : Icc 0 δ_u ×ˢ Icc v_min v_max ⊆ U_ext)
    (hg_bds : ∀ p ∈ Icc 0 δ_u ×ˢ Icc v_min v_max, -M_g ≤ g p ∧ g p < 0)
    (hQ_lip : ∀ p ∈ Icc 0 δ_u ×ˢ Icc v_min v_max,
      |φ p / g p - φ (0, p.2) / g (0, p.2)| ≤ L_R * p.1)
    (hV_eq : ∀ p ∈ U_ext, Vtilde p = (p.1 * φ p / ε, g p)) {v_in : ℝ}
    (hmem : ∀ s ∈ Icc 0 T, globalSolution Vtilde hLip (δ_u, v_in) s ∈
      Icc 0 δ_u ×ˢ Icc v_min v_max) :
    ∀ s ∈ Icc 0 T,
      |ε * Real.log ((globalSolution Vtilde hLip (δ_u, v_in) s).1 / δ_u) -
        (entryExitPotential φ g v₀ (globalSolution Vtilde hLip (δ_u, v_in) s).2 -
          entryExitPotential φ g v₀ v_in)| ≤
        M_g * L_R * ∫ r in (0 : ℝ)..s, (globalSolution Vtilde hLip (δ_u, v_in) r).1 := by
  let z := globalSolution Vtilde hLip (δ_u, v_in)
  have hz_cont : Continuous z := continuous_globalSolution_apply Vtilde hLip (δ_u, v_in)
  have hmem_U : ∀ s ∈ Icc 0 T, z s ∈ U_ext := fun s hs ↦ hB_U (hmem s hs)
  obtain ⟨hu_id, _⟩ := u_exp_integral_identity hLip hT hφ_cont hV_eq hmem_U
  have hφ0_cont : ContinuousOn (fun v ↦ φ (0, v)) (Icc v_min v_max) :=
    (hφ_cont.comp (continuousOn_const.prodMk continuousOn_id)
      fun v hv ↦ hB_U ⟨⟨le_rfl, hδ_u.le⟩, hv⟩)
  have hg0_cont : ContinuousOn (fun v ↦ g (0, v)) (Icc v_min v_max) :=
    (hg_cont.comp (continuousOn_const.prodMk continuousOn_id)
      fun v hv ↦ hB_U ⟨⟨le_rfl, hδ_u.le⟩, hv⟩)
  obtain ⟨G_ext, r_ext, hr_ext_cont, hG_deriv, hr_eq, hG_eq⟩ :=
    exists_global_ext_entryExitPotential hv₀_mem hφ0_cont hg0_cont
      fun v hv ↦ (hg_bds (0, v) ⟨⟨le_rfl, hδ_u.le⟩, hv⟩).2
  have hφz_cont : ContinuousOn (fun r ↦ φ (z r)) (Icc 0 T) :=
    hφ_cont.comp hz_cont.continuousOn hmem_U
  have hgz_cont : ContinuousOn (fun r ↦ g (z r)) (Icc 0 T) :=
    hg_cont.comp hz_cont.continuousOn hmem_U
  intro s hs
  have hφ_int : IntervalIntegrable (fun r ↦ φ (z r)) volume 0 s :=
    (hφz_cont.mono (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1
  have hlog_eq : ε * Real.log ((z s).1 / δ_u) = ∫ r in (0 : ℝ)..s, φ (z r) := by
    have hdiv : (z s).1 / δ_u = Real.exp (∫ r in (0 : ℝ)..s, φ (z r) / ε) := by
      rw [hu_id s hs, mul_div_cancel_left₀ _ hδ_u.ne']
    rw [hdiv, Real.log_exp]
    calc ε * ∫ r in (0 : ℝ)..s, φ (z r) / ε
        = ε * ((∫ r in (0 : ℝ)..s, φ (z r)) / ε) := by rw [intervalIntegral.integral_div]
      _ = ∫ r in (0 : ℝ)..s, φ (z r) := mul_div_cancel₀ _ hε.ne'
  have hG_diff : entryExitPotential φ g v₀ (z s).2 - entryExitPotential φ g v₀ v_in =
      ∫ r in (0 : ℝ)..s, (φ (0, (z r).2) / g (0, (z r).2)) * g (z r) := by
    have h0_mem := hmem 0 ⟨le_rfl, hT⟩
    have hz02 : (z 0).2 = v_in := by simp [z, globalSolution_zero]
    rw [hG_eq (z s).2 (hmem s hs).2, hG_eq v_in (hz02 ▸ h0_mem.2), ← hz02]
    have hd_comp : ∀ r ∈ uIcc 0 s,
        HasDerivAt (fun t ↦ G_ext (z t).2) (r_ext (z r).2 * (Vtilde (z r)).2) r := fun r _ ↦
      (hG_deriv (z r).2).comp r
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt r
          (hasDerivAt_globalSolution Vtilde hLip (δ_u, v_in) r))
    have hint_comp : IntervalIntegrable (fun r ↦ r_ext (z r).2 * (Vtilde (z r)).2) volume 0 s :=
      ((hr_ext_cont.comp (continuous_snd.comp hz_cont)).mul
        (continuous_snd.comp (hLip.continuous.comp hz_cont))).intervalIntegrable 0 s
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hd_comp hint_comp]
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le hs.1] at hr
    have hzr := hmem r ⟨hr.1, hr.2.trans hs.2⟩
    rw [hr_eq (z r).2 hzr.2, hV_eq (z r) (hB_U hzr)]
  rw [hlog_eq, hG_diff]
  let E : ℝ → ℝ := fun r ↦ φ (z r) - (φ (0, (z r).2) / g (0, (z r).2)) * g (z r)
  have hg_int : IntervalIntegrable (fun r ↦ (φ (0, (z r).2) / g (0, (z r).2)) * g (z r))
      volume 0 s := by
    have hr0_cont : ContinuousOn (fun r ↦ φ (0, (z r).2) / g (0, (z r).2)) (Icc 0 s) :=
      (hφ0_cont.div hg0_cont fun v hv ↦ (hg_bds (0, v) ⟨⟨le_rfl, hδ_u.le⟩, hv⟩).2.ne).comp
        (continuous_snd.comp hz_cont).continuousOn
        fun r (hr : r ∈ Icc 0 s) ↦ (hmem r ⟨hr.1, hr.2.trans hs.2⟩).2
    exact (hr0_cont.mul (hgz_cont.mono (Icc_subset_Icc_right hs.2))).intervalIntegrable_of_Icc hs.1
  rw [← intervalIntegral.integral_sub hφ_int hg_int]
  let W : ℝ → ℝ := fun r ↦ M_g * L_R * (z r).1
  have hW_int : IntervalIntegrable W volume 0 s :=
    (continuous_const.mul (continuous_fst.comp hz_cont)).intervalIntegrable 0 s
  have hE_abs : ∀ r ∈ Icc 0 s, |E r| ≤ W r := fun r hr ↦ by
    have hzr := hmem r ⟨hr.1, hr.2.trans hs.2⟩
    have hzr_bds := hg_bds (z r) hzr
    have hg_ne : g (z r) ≠ 0 := hzr_bds.2.ne
    have hE_eq : E r = g (z r) * (φ (z r) / g (z r) - φ (0, (z r).2) / g (0, (z r).2)) := by
      dsimp [E]; field_simp [hg_ne]
    have hg_abs : |g (z r)| ≤ M_g := abs_le.mpr ⟨hzr_bds.1, by linarith [hzr_bds.1, hzr_bds.2]⟩
    rw [hE_eq, abs_mul]
    calc |g (z r)| * |φ (z r) / g (z r) - φ (0, (z r).2) / g (0, (z r).2)|
        ≤ M_g * (L_R * (z r).1) :=
          mul_le_mul hg_abs (hQ_lip (z r) hzr) (abs_nonneg _)
            (le_trans (abs_nonneg _) hg_abs)
      _ = W r := by dsimp [W]; ring
  have hhi := intervalIntegral.integral_mono_on (μ := volume) hs.1
    (hφ_int.sub hg_int) hW_int fun r hr ↦ (abs_le.mp (hE_abs r hr)).2
  have hW_neg_int : IntervalIntegrable (fun r ↦ -W r) volume 0 s := hW_int.neg
  have hlo := intervalIntegral.integral_mono_on (μ := volume) hs.1
    hW_neg_int (hφ_int.sub hg_int) fun r hr ↦ (abs_le.mp (hE_abs r hr)).1
  rw [intervalIntegral.integral_neg] at hlo
  have hmul : ∫ r in (0 : ℝ)..s, W r = M_g * L_R * ∫ r in (0 : ℝ)..s, (z r).1 := by
    dsimp [W]
    exact intervalIntegral.integral_const_mul (M_g * L_R) _
  rw [hmul] at hhi hlo
  exact abs_le.mpr ⟨hlo, hhi⟩

private lemma entryExit_hausdorff_on {δ_u v₀ v₁ C_in C_out C_1 C_H ε τ_out : ℝ}
    {z : ℝ → ℝ × ℝ} (hε_pos : 0 < ε) (hτ_pos : 0 < τ_out)
    (hC_H_pos : 0 < C_H) (hC1_le_CH : C_1 ≤ C_H) (h27_le_CH : 27 * δ_u ≤ C_H)
    (hC1_gt : C_in < C_1 ∧ C_out < C_1)
    (hη_mem : C_1 * ε ^ ((2 : ℝ) / 3) ∈ Ioo 0 ((v₁ - v₀) / 4))
    (hz_cont : Continuous z) (hz01 : (z 0).1 = δ_u) (hu_end : (z τ_out).1 = δ_u)
    (hv_in : |(z 0).2 - v₁| ≤ C_in * ε ^ ((2 : ℝ) / 3))
    (hv_out : |(z τ_out).2 - v₀| ≤ C_out * ε ^ ((2 : ℝ) / 3))
    (hu_pos : ∀ s ∈ Icc 0 τ_out, 0 < (z s).1)
    (hu_le : ∀ s ∈ Icc 0 τ_out, (z s).1 ≤ δ_u)
    (hv_anti : StrictAntiOn (fun s ↦ (z s).2) (Icc 0 τ_out))
    (hu_mid_small : ∀ s ∈ Icc 0 τ_out,
      (z s).2 ∈ Icc (v₀ + C_1 * ε ^ ((2 : ℝ) / 3)) (v₁ - C_1 * ε ^ ((2 : ℝ) / 3)) →
      (z s).1 ≤ 27 * δ_u * ε ^ ((2 : ℝ) / 3)) :
    let Γ_ee : Set (ℝ × ℝ) := ({0} ×ˢ Icc v₀ v₁) ∪ (Icc 0 δ_u ×ˢ {v₁}) ∪ (Icc 0 δ_u ×ˢ {v₀})
    (∀ s ∈ Icc 0 τ_out, ∃ q ∈ Γ_ee, dist (z s) q ≤ C_H * ε ^ ((2 : ℝ) / 3)) ∧
    (∀ q ∈ Γ_ee, ∃ s ∈ Icc 0 τ_out, dist (z s) q ≤ C_H * ε ^ ((2 : ℝ) / 3)) := by
  intro Γ_ee
  set η_ε := C_1 * ε ^ ((2 : ℝ) / 3)
  have hε23_pos : 0 < ε ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hε_pos _
  have hCH_ge1 : η_ε ≤ C_H * ε ^ ((2 : ℝ) / 3) := mul_le_mul_of_nonneg_right hC1_le_CH hε23_pos.le
  have hCH_ge2 : 27 * δ_u * ε ^ ((2 : ℝ) / 3) ≤ C_H * ε ^ ((2 : ℝ) / 3) :=
    mul_le_mul_of_nonneg_right h27_le_CH hε23_pos.le
  have hCH_nn : 0 ≤ C_H * ε ^ ((2 : ℝ) / 3) := mul_nonneg hC_H_pos.le hε23_pos.le
  have hv0_hi : (z 0).2 ≤ v₁ + η_ε := by
    dsimp [η_ε]; nlinarith only [(abs_le.mp hv_in).2, hC1_gt.1, hε23_pos]
  have hv0_gt : v₁ - η_ε < (z 0).2 := by
    dsimp [η_ε]; nlinarith only [(abs_le.mp hv_in).1, hC1_gt.1, hε23_pos]
  have hv_end_lo : v₀ - η_ε ≤ (z τ_out).2 := by
    dsimp [η_ε]; nlinarith only [(abs_le.mp hv_out).1, hC1_gt.2, hε23_pos]
  have hv_end_lt : (z τ_out).2 < v₀ + η_ε := by
    dsimp [η_ε]; nlinarith only [(abs_le.mp hv_out).2, hC1_gt.2, hε23_pos]
  refine ⟨fun s hs ↦ ?_, ?_⟩
  · have hu_Icc : (z s).1 ∈ Icc 0 δ_u := ⟨(hu_pos s hs).le, hu_le s hs⟩
    have hvs_hi : (z s).2 ≤ v₁ + η_ε :=
      (hv_anti.antitoneOn ⟨le_rfl, hτ_pos.le⟩ hs hs.1).trans hv0_hi
    have hvs_lo : v₀ - η_ε ≤ (z s).2 :=
      hv_end_lo.trans (hv_anti.antitoneOn hs ⟨hτ_pos.le, le_rfl⟩ hs.2)
    rcases lt_or_ge (v₁ - η_ε) (z s).2 with htop | htop
    · refine ⟨((z s).1, v₁), Or.inl (Or.inr ⟨hu_Icc, rfl⟩), ?_⟩
      rw [Prod.dist_eq, dist_self, Real.dist_eq]
      exact max_le hCH_nn ((abs_le.mpr ⟨by linarith only [htop],
        by linarith only [hvs_hi]⟩).trans hCH_ge1)
    · rcases lt_or_ge (z s).2 (v₀ + η_ε) with hbot | hbot
      · refine ⟨((z s).1, v₀), Or.inr ⟨hu_Icc, rfl⟩, ?_⟩
        rw [Prod.dist_eq, dist_self, Real.dist_eq]
        exact max_le hCH_nn ((abs_le.mpr ⟨by linarith only [hvs_lo],
          by linarith only [hbot]⟩).trans hCH_ge1)
      · refine ⟨(0, (z s).2), Or.inl (Or.inl ⟨rfl,
          ⟨by linarith only [hbot, hη_mem.1], by linarith only [htop, hη_mem.1]⟩⟩), ?_⟩
        rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, abs_of_pos (hu_pos s hs)]
        exact max_le ((hu_mid_small s hs ⟨hbot, htop⟩).trans hCH_ge2) hCH_nn
  · have hlo_lt_hi : v₀ + η_ε < v₁ - η_ε := by linarith only [hη_mem.1, hη_mem.2]
    obtain ⟨s_hi, hs_hi, hvs_hi⟩ := intermediate_value_Icc' hτ_pos.le
      hz_cont.snd.continuousOn ⟨(hv_end_lt.trans hlo_lt_hi).le, hv0_gt.le⟩
    obtain ⟨s_lo, hs_lo, hvs_lo⟩ := intermediate_value_Icc' hτ_pos.le
      hz_cont.snd.continuousOn ⟨hv_end_lt.le, (hlo_lt_hi.trans hv0_gt).le⟩
    dsimp only at hvs_hi hvs_lo
    have hu_shi : (z s_hi).1 ≤ 27 * δ_u * ε ^ ((2 : ℝ) / 3) :=
      hu_mid_small s_hi hs_hi ⟨by linarith only [hvs_hi, hlo_lt_hi], hvs_hi.le⟩
    have hu_slo : (z s_lo).1 ≤ 27 * δ_u * ε ^ ((2 : ℝ) / 3) :=
      hu_mid_small s_lo hs_lo ⟨hvs_lo.ge, by linarith only [hvs_lo, hlo_lt_hi]⟩
    rintro ⟨u, v⟩ ((⟨hu0, hv_Icc⟩ | ⟨hu_Icc, hv1_eq⟩) | ⟨hu_Icc, hv0_eq⟩)
    · dsimp only [mem_singleton_iff] at hu0 hv_Icc; rw [hu0]
      rcases lt_or_ge v (v₀ + η_ε) with h1 | h1
      · refine ⟨s_lo, hs_lo, ?_⟩
        rw [Prod.dist_eq, Real.dist_eq, sub_zero, abs_of_pos (hu_pos s_lo hs_lo), Real.dist_eq]
        exact max_le (hu_slo.trans hCH_ge2)
          ((abs_le.mpr ⟨by linarith only [hvs_lo, h1, hη_mem.1],
            by linarith only [hvs_lo, hv_Icc.1, hη_mem.1]⟩).trans hCH_ge1)
      · rcases lt_or_ge (v₁ - η_ε) v with h2 | h2
        · refine ⟨s_hi, hs_hi, ?_⟩
          rw [Prod.dist_eq, Real.dist_eq, sub_zero, abs_of_pos (hu_pos s_hi hs_hi), Real.dist_eq]
          exact max_le (hu_shi.trans hCH_ge2)
            ((abs_le.mpr ⟨by linarith only [hvs_hi, hv_Icc.2, hη_mem.1],
              by linarith only [hvs_hi, h2, hη_mem.1]⟩).trans hCH_ge1)
        · obtain ⟨s, hs, hvs⟩ := intermediate_value_Icc' hτ_pos.le hz_cont.snd.continuousOn
            ⟨(hv_end_lt.trans_le h1).le, (h2.trans_lt hv0_gt).le⟩
          dsimp only at hvs
          refine ⟨s, hs, ?_⟩
          rw [Prod.dist_eq, hvs, dist_self, Real.dist_eq, sub_zero, abs_of_pos (hu_pos s hs)]
          exact max_le ((hu_mid_small s hs (hvs ▸ ⟨h1, h2⟩)).trans hCH_ge2) hCH_nn
    · dsimp only [mem_singleton_iff] at hu_Icc hv1_eq; rw [hv1_eq]
      rcases le_or_gt (z s_hi).1 u with h1 | h1
      · obtain ⟨s, hs, hus⟩ := intermediate_value_Icc' hs_hi.1
          hz_cont.fst.continuousOn ⟨h1, hz01 ▸ hu_Icc.2⟩
        dsimp only at hus
        have hs0 : s ∈ Icc 0 τ_out := ⟨hs.1, hs.2.trans hs_hi.2⟩
        have hvs_lo' : v₁ - η_ε ≤ (z s).2 := hvs_hi ▸ hv_anti.antitoneOn hs0 hs_hi hs.2
        have hvs_hi' : (z s).2 ≤ v₁ + η_ε :=
          (hv_anti.antitoneOn ⟨le_rfl, hτ_pos.le⟩ hs0 hs.1).trans hv0_hi
        refine ⟨s, hs0, ?_⟩
        rw [Prod.dist_eq, hus, dist_self, Real.dist_eq]
        exact max_le hCH_nn ((abs_le.mpr ⟨by linarith only [hvs_lo'],
          by linarith only [hvs_hi']⟩).trans hCH_ge1)
      · refine ⟨s_hi, hs_hi, ?_⟩
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, hvs_hi]
        exact max_le ((abs_le.mpr ⟨by linarith only [hu_Icc.1, hu_pos s_hi hs_hi, h1, hu_shi],
            by linarith only [hu_Icc.1, hu_shi]⟩).trans hCH_ge2)
          ((by
            rw [show v₁ - η_ε - v₁ = -η_ε by ring, abs_neg, abs_of_pos hη_mem.1] :
              |v₁ - η_ε - v₁| ≤ η_ε).trans hCH_ge1)
    · dsimp only [mem_singleton_iff] at hu_Icc hv0_eq; rw [hv0_eq]
      rcases le_or_gt (z s_lo).1 u with h1 | h1
      · obtain ⟨s, hs, hus⟩ := intermediate_value_Icc hs_lo.2
          hz_cont.fst.continuousOn ⟨h1, hu_end ▸ hu_Icc.2⟩
        dsimp only at hus
        have hs0 : s ∈ Icc 0 τ_out := ⟨hs_lo.1.trans hs.1, hs.2⟩
        have hvs_hi' : (z s).2 ≤ v₀ + η_ε := hvs_lo ▸ hv_anti.antitoneOn hs_lo hs0 hs.1
        have hvs_lo' : v₀ - η_ε ≤ (z s).2 :=
          hv_end_lo.trans (hv_anti.antitoneOn hs0 ⟨hτ_pos.le, le_rfl⟩ hs.2)
        refine ⟨s, hs0, ?_⟩
        rw [Prod.dist_eq, hus, dist_self, Real.dist_eq]
        exact max_le hCH_nn ((abs_le.mpr ⟨by linarith only [hvs_lo'],
          by linarith only [hvs_hi']⟩).trans hCH_ge1)
      · refine ⟨s_lo, hs_lo, ?_⟩
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, hvs_lo]
        exact max_le ((abs_le.mpr ⟨by linarith only [hu_Icc.1, hu_pos s_lo hs_lo, h1, hu_slo],
            by linarith only [hu_Icc.1, hu_slo]⟩).trans hCH_ge2)
          ((by
            rw [show v₀ + η_ε - v₀ = η_ε by ring, abs_of_pos hη_mem.1] :
              |v₀ + η_ε - v₀| ≤ η_ε).trans hCH_ge1)

private lemma entryExit_div_cancel {φ g : ℝ × ℝ → ℝ} {R B U_ext : Set (ℝ × ℝ)}
    {Vtilde : ℝ × ℝ → ℝ × ℝ} {δ_u ε τ_out τ_max C_u M_φu M_gv : ℝ}
    {z : ℝ → ℝ × ℝ} (hδ_u : 0 < δ_u) (hε_pos : 0 < ε) (hτ_pos : 0 < τ_out)
    (hτ_le_max : τ_out ≤ τ_max) (hM_φu : 0 < M_φu) (hM_gv : 0 < M_gv)
    (hR_open : IsOpen R) (hU_open : IsOpen U_ext) (hB_U : B ⊆ U_ext) (hU_R : U_ext ⊆ R)
    (hφ_c1 : ContDiffOn ℝ 1 φ R) (hg_c1 : ContDiffOn ℝ 1 g R)
    (hV_eq : ∀ p ∈ U_ext, Vtilde p = (p.1 * φ p / ε, g p)) (hV_c2 : ContDiff ℝ 2 Vtilde)
    (hz_cont : Continuous z) (hmem_B : ∀ s ∈ Icc 0 τ_out, z s ∈ B)
    (hu_pos : ∀ s ∈ Icc 0 τ_out, 0 < (z s).1)
    (hu_end_exp : (z τ_out).1 = δ_u * Real.exp (∫ r in (0 : ℝ)..τ_out, φ (z r) / ε))
    (hu_end_eq : (z τ_out).1 = δ_u)
    (hint_total : ∫ r in (0 : ℝ)..τ_out, (z r).1 ≤ C_u * ε)
    (hφu_bd : ∀ p ∈ B, |fderiv ℝ φ p (1, 0)| ≤ M_φu)
    (hgv_bd : ∀ p ∈ B, |fderiv ℝ g p (0, 1)| ≤ M_gv) :
    ∫ s in (0 : ℝ)..τ_out, planarDiv Vtilde (z s) ≤ M_φu * C_u + M_gv * τ_max := by
  have hdiv_cont : Continuous (planarDiv Vtilde) :=
    (continuous_fst.comp ((hV_c2.continuous_fderiv (by simp)).clm_apply continuous_const)).add
      (continuous_snd.comp ((hV_c2.continuous_fderiv (by simp)).clm_apply continuous_const))
  have hφ_cancel : ∫ s in (0 : ℝ)..τ_out, φ (z s) / ε = 0 := by
    rw [hu_end_eq] at hu_end_exp
    have hexp1 : Real.exp (∫ r in (0 : ℝ)..τ_out, φ (z r) / ε) = 1 :=
      mul_left_cancel₀ hδ_u.ne' (by linarith only [hu_end_exp])
    simpa using congrArg Real.log hexp1
  have hφz_int : IntervalIntegrable (fun r ↦ φ (z r) / ε) volume 0 τ_out :=
    (((hφ_c1.continuousOn.mono hU_R).comp hz_cont.continuousOn
      fun r hr ↦ hB_U (hmem_B r hr)).div_const ε).intervalIntegrable_of_Icc hτ_pos.le
  let F_rem : ℝ → ℝ := fun s ↦ (M_φu / ε) * (z s).1 + M_gv
  have hrem_int : IntervalIntegrable F_rem volume 0 τ_out :=
    ((continuous_const.mul hz_cont.fst).add continuous_const).intervalIntegrable 0 τ_out
  have hdiv_le_pt : ∀ s ∈ Icc 0 τ_out,
      planarDiv Vtilde (z s) ≤ φ (z s) / ε + F_rem s := fun s hs ↦ by
    have hBs := hmem_B s hs
    rw [planarDiv_kolmogorov_eq hR_open hU_open hU_R hφ_c1 hg_c1 hV_eq (hB_U hBs)]
    have h1 : (z s).1 * (fderiv ℝ φ (z s) (1, 0)) / ε ≤ (M_φu / ε) * (z s).1 := by
      have hp := mul_le_mul_of_nonneg_left (abs_le.mp (hφu_bd (z s) hBs)).2 (hu_pos s hs).le
      have hp2 := div_le_div_of_nonneg_right hp hε_pos.le
      linarith only [hp2, show (z s).1 * M_φu / ε = (M_φu / ε) * (z s).1 by ring]
    have h2 : fderiv ℝ g (z s) (0, 1) ≤ M_gv := (abs_le.mp (hgv_bd (z s) hBs)).2
    dsimp [F_rem]
    linarith only [h1, h2]
  have hmono_div := intervalIntegral.integral_mono_on (μ := volume) hτ_pos.le
    ((hdiv_cont.comp hz_cont).intervalIntegrable 0 τ_out)
    (hφz_int.add hrem_int) hdiv_le_pt
  rw [intervalIntegral.integral_add hφz_int hrem_int, hφ_cancel, zero_add] at hmono_div
  have hrem_val : ∫ s in (0 : ℝ)..τ_out, F_rem s ≤ M_φu * C_u + M_gv * τ_max := by
    have h1 : IntervalIntegrable (fun s ↦ (M_φu / ε) * (z s).1) volume 0 τ_out :=
      (continuous_const.mul hz_cont.fst).intervalIntegrable 0 τ_out
    rw [show F_rem = fun s ↦ (M_φu / ε) * (z s).1 + M_gv from rfl,
      intervalIntegral.integral_add h1 intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul]
    have hu_bd : (M_φu / ε) * ∫ s in (0 : ℝ)..τ_out, (z s).1 ≤ M_φu * C_u := by
      calc (M_φu / ε) * ∫ s in (0 : ℝ)..τ_out, (z s).1
          ≤ (M_φu / ε) * (C_u * ε) :=
            mul_le_mul_of_nonneg_left hint_total (div_pos hM_φu hε_pos).le
        _ = M_φu * C_u := by field_simp [hε_pos.ne']
    have hgv_bd' : τ_out * M_gv ≤ M_gv * τ_max := by nlinarith only [hM_gv, hτ_le_max]
    linarith only [hu_bd, hgv_bd']
  exact hmono_div.trans hrem_val

/-- **Quantitative Pontryagin–Rodygin entry-exit transition and divergence cancellation**:
starting at $(\delta_u, v_{\mathrm{in}})$ with $|v_{\mathrm{in}} - v_1| \le C_{\mathrm{in}}
\varepsilon^{2/3}$,
the slow-time trajectory exits $(0, \delta_u) \times (v_{\min}, v_{\max})$ at $(\delta_u,
v_{\mathrm{out}})$
with $|v_{\mathrm{out}} - v_0| \le C_{\mathrm{out}} \varepsilon^{2/3}$, $\int u(s)\,\mathrm{d}s \le
C_u \varepsilon$,
bidirectional $O(\varepsilon^{2/3})$ proximity to the singular cornered segment, and $O(1)$
integrated divergence. -/
theorem exists_entryExit_transition {φ g : ℝ × ℝ → ℝ} {R : Set (ℝ × ℝ)}
    {δ_u v_min v₀ v_c v₁ v_max C_in : ℝ}
    (hδ_u : 0 < δ_u) (hv_min : v_min < v₀) (hv₀_c : v₀ < v_c)
    (hv_c₁ : v_c < v₁) (hv₁_max : v₁ < v_max)
    (hR_open : IsOpen R) (hB_sub : Icc 0 δ_u ×ˢ Icc v_min v_max ⊆ R)
    (hφ_c1 : ContDiffOn ℝ 1 φ R) (hg_c1 : ContDiffOn ℝ 1 g R)
    (hg_neg : ∀ p ∈ Icc 0 δ_u ×ˢ Icc v_min v_max, g p < 0)
    (hφ0_pos : ∀ v ∈ Set.Ico v_min v_c, 0 < φ (0, v))
    (hφ0_neg : ∀ v ∈ Set.Ioc v_c v_max, φ (0, v) < 0)
    (hbal : entryExitPotential φ g v₀ v₁ = 0)
    (hφ_hi : ∀ p ∈ Icc 0 δ_u ×ˢ Icc ((v_c + v₁) / 2) v_max, φ p < 0)
    (hφ_lo : ∀ p ∈ Icc 0 δ_u ×ˢ Icc v_min ((v₀ + v_c) / 2), 0 < φ p)
    (hC_in : 0 < C_in) :
    ∃ (ε_ee τ_min τ_max C_out C_u C_H C_div : ℝ),
      0 < ε_ee ∧ 0 < τ_min ∧ τ_min ≤ τ_max ∧ 0 < C_out ∧ 0 < C_u ∧ 0 < C_H ∧ 0 < C_div ∧
      ∀ ε ∈ Ioo 0 ε_ee,
        ∀ {Vtilde : ℝ × ℝ → ℝ × ℝ} {L : ℝ≥0} (hLip : LipschitzWith L Vtilde)
          {U_ext : Set (ℝ × ℝ)},
          IsOpen U_ext → Icc 0 δ_u ×ˢ Icc v_min v_max ⊆ U_ext → U_ext ⊆ R →
          (∀ p ∈ U_ext, Vtilde p = (p.1 * φ p / ε, g p)) →
          ∀ {v_in : ℝ}, |v_in - v₁| ≤ C_in * ε ^ ((2 : ℝ) / 3) →
            let z := globalSolution Vtilde hLip (δ_u, v_in)
            let Γ_ee : Set (ℝ × ℝ) :=
              ({0} ×ˢ Icc v₀ v₁) ∪ (Icc 0 δ_u ×ˢ {v₁}) ∪ (Icc 0 δ_u ×ˢ {v₀})
            ∃ τ_out ∈ Icc τ_min τ_max,
              (z τ_out).1 = δ_u ∧
              |(z τ_out).2 - v₀| ≤ C_out * ε ^ ((2 : ℝ) / 3) ∧
              (∀ s ∈ Ioo 0 τ_out, (z s).1 ∈ Ioo 0 δ_u ∧ (z s).2 ∈ Ioo v_min v_max) ∧
              (∀ s ∈ Icc 0 τ_out, 0 < (z s).1 ∧ (z s).1 ≤ δ_u ∧ (z s).2 ∈ Icc v_min v_max) ∧
              StrictAntiOn (fun s ↦ (z s).2) (Icc 0 τ_out) ∧
              ∫ s in (0 : ℝ)..τ_out, (z s).1 ≤ C_u * ε ∧
              (∀ s ∈ Icc 0 τ_out, ∃ q ∈ Γ_ee, dist (z s) q ≤ C_H * ε ^ ((2 : ℝ) / 3)) ∧
              (∀ q ∈ Γ_ee, ∃ s ∈ Icc 0 τ_out, dist (z s) q ≤ C_H * ε ^ ((2 : ℝ) / 3)) ∧
              (ContDiff ℝ 2 Vtilde →
                ∫ s in (0 : ℝ)..τ_out, planarDiv Vtilde (z s) ≤ C_div) := by
  set v_lo := (v₀ + v_c) / 2
  set v_hi := (v_c + v₁) / 2
  set B := Icc 0 δ_u ×ˢ Icc v_min v_max
  have hB_cpt : IsCompact B := isCompact_Icc.prod isCompact_Icc
  have hv_order : v_min < v_lo ∧ v_lo < v_c ∧ v_c < v_hi ∧ v_hi < v₁ ∧ v₁ < v_max :=
    ⟨by dsimp [v_lo]; linarith, by dsimp [v_lo]; linarith, by dsimp [v_hi]; linarith,
     by dsimp [v_hi]; linarith, hv₁_max⟩
  have hB_ne : B.Nonempty :=
    ⟨(0, v₀), ⟨le_rfl, hδ_u.le⟩, hv_min.le, (hv₀_c.trans (hv_c₁.trans hv₁_max)).le⟩
  obtain ⟨m_g, M_g, hm_g, hMg_ge, hg_bds_neg⟩ := compact_pos_bounds hB_cpt hB_ne
    (hg_c1.continuousOn.mono hB_sub).neg fun p hp ↦ neg_pos.mpr (hg_neg p hp)
  simp only [Pi.neg_apply] at hg_bds_neg
  have hMg_pos : 0 < M_g := lt_of_lt_of_le hm_g hMg_ge
  have hg_bds : ∀ p ∈ B, -M_g ≤ g p ∧ g p ≤ -m_g := fun p hp ↦
    ⟨by linarith [(hg_bds_neg p hp).2], by linarith [(hg_bds_neg p hp).1]⟩
  obtain ⟨c_in, _, hc_in, _, hφ_hi_bds⟩ := compact_pos_bounds
    (isCompact_Icc.prod isCompact_Icc) (⟨(0, v_hi), ⟨le_rfl, hδ_u.le⟩, le_rfl,
      (hv_order.2.2.2.1.trans hv₁_max).le⟩ : (Icc 0 δ_u ×ˢ Icc v_hi v_max).Nonempty)
    (hφ_c1.continuousOn.mono ((Set.prod_mono Subset.rfl
      (Icc_subset_Icc_left (by dsimp [v_hi]; linarith))).trans hB_sub)).neg
    fun p hp ↦ neg_pos.mpr (hφ_hi p hp)
  simp only [Pi.neg_apply] at hφ_hi_bds
  have hφ_le_cin : ∀ p ∈ Icc 0 δ_u ×ˢ Icc v_hi v_max, φ p ≤ -c_in := fun p hp ↦
    by linarith [(hφ_hi_bds p hp).1]
  obtain ⟨c_out, _, hc_out, _, hφ_lo_bds⟩ := compact_pos_bounds
    (isCompact_Icc.prod isCompact_Icc) (⟨(0, v_min), ⟨le_rfl, hδ_u.le⟩, le_rfl, hv_order.1.le⟩ :
      (Icc 0 δ_u ×ˢ Icc v_min v_lo).Nonempty)
    (hφ_c1.continuousOn.mono ((Set.prod_mono Subset.rfl
      (Icc_subset_Icc_right (by dsimp [v_lo]; linarith))).trans hB_sub))
    fun p hp ↦ hφ_lo p hp
  have hφ_ge_cout : ∀ p ∈ Icc 0 δ_u ×ˢ Icc v_min v_lo, c_out ≤ φ p := fun p hp ↦ (hφ_lo_bds p hp).1
  let R' : Set (ℝ × ℝ) := {p ∈ R | g p < 0}
  have hR'_open : IsOpen R' := hg_c1.continuousOn.isOpen_inter_preimage hR_open isOpen_Iio
  have hB_R' : B ⊆ R' := fun p hp ↦ ⟨hB_sub hp, hg_neg p hp⟩
  let Q : ℝ × ℝ → ℝ := fun p ↦ φ p / g p
  have hQ_c1 : ContDiffOn ℝ 1 Q R' :=
    (hφ_c1.mono fun _ (hp : _ ∈ R') ↦ hp.1).div
      (hg_c1.mono fun _ (hp : _ ∈ R') ↦ hp.1) fun _ hp ↦ hp.2.ne
  obtain ⟨L_R, hL_R, hQu_bd⟩ := compact_abs_bound hB_cpt
    ((fderiv_apply_contOn hR'_open hQ_c1 (1, 0)).mono hB_R')
  have hQ_lip : ∀ p ∈ B, |φ p / g p - φ (0, p.2) / g (0, p.2)| ≤ L_R * p.1 := fun p hp ↦ by
    have hd_u : ∀ u ∈ Ioo 0 p.1, HasDerivAt (fun t ↦ Q (t, p.2)) (fderiv ℝ Q (u, p.2) (1, 0)) u :=
      fun u hu ↦ by
        simpa [Function.comp_def] using
          ((hQ_c1.contDiffAt (x := (u, p.2)) (hR'_open.mem_nhds
            (hB_R' ⟨⟨hu.1.le, hu.2.le.trans hp.1.2⟩, hp.2⟩))).differentiableAt
              (by simp)).hasFDerivAt.comp_hasDerivAt u
                ((hasDerivAt_id' u).prodMk (hasDerivAt_const u p.2))
    have hc_u : ContinuousOn (fun t ↦ Q (t, p.2)) (Icc 0 p.1) :=
      (hQ_c1.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
        fun u (hu : u ∈ Icc 0 p.1) ↦ hB_R' ⟨⟨hu.1, hu.2.trans hp.1.2⟩, hp.2⟩)
    have hhi := drift_le (M := L_R) hp.1.1 hc_u fun u hu ↦
      ⟨hd_u u hu, (abs_le.mp (hQu_bd (u, p.2) ⟨⟨hu.1.le, hu.2.le.trans hp.1.2⟩, hp.2⟩)).2⟩
    have hlo := drift_ge (m := -L_R) hp.1.1 hc_u fun u hu ↦
      ⟨hd_u u hu, (abs_le.mp (hQu_bd (u, p.2) ⟨⟨hu.1.le, hu.2.le.trans hp.1.2⟩, hp.2⟩)).1⟩
    simp only [Q, sub_zero] at hhi hlo
    exact abs_le.mpr ⟨by linarith only [hlo], by linarith only [hhi]⟩
  obtain ⟨M_φu, hM_φu, hφu_bd⟩ := compact_abs_bound hB_cpt
    ((fderiv_apply_contOn hR_open hφ_c1 (1, 0)).mono hB_sub)
  obtain ⟨M_gv, hM_gv, hgv_bd⟩ := compact_abs_bound hB_cpt
    ((fderiv_apply_contOn hR_open hg_c1 (0, 1)).mono hB_sub)
  have hφ0_cont : ContinuousOn (fun v ↦ φ (0, v)) (Icc v_min v_max) :=
    (hφ_c1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
      fun v hv ↦ hB_sub ⟨⟨le_rfl, hδ_u.le⟩, hv⟩)
  have hg0_cont : ContinuousOn (fun v ↦ g (0, v)) (Icc v_min v_max) :=
    (hg_c1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
      fun v hv ↦ hB_sub ⟨⟨le_rfl, hδ_u.le⟩, hv⟩)
  have hg0_neg : ∀ v ∈ Icc v_min v_max, g (0, v) < 0 :=
    fun v hv ↦ hg_neg (0, v) ⟨⟨le_rfl, hδ_u.le⟩, hv⟩
  obtain ⟨hanti0, _, _, κ, hκ_pos, hG_coerc_in, hG_coerc_lo⟩ :=
    entryExitPotential_neg_on_Ioo hv_min hv₀_c hv_c₁ hv₁_max hφ0_cont hg0_cont hg0_neg
      hφ0_pos hφ0_neg hbal
  have hv₀_mem : v₀ ∈ Icc v_min v_max := ⟨hv_min.le, (hv₀_c.trans (hv_c₁.trans hv₁_max)).le⟩
  obtain ⟨hG₀_cont, hG₀_deriv⟩ := hasDerivAt_entryExitPotential_on hv₀_mem hφ0_cont hg0_cont hg0_neg
  obtain ⟨M_G', hM_G', hr0_bd⟩ := compact_abs_bound isCompact_Icc
    (hφ0_cont.div hg0_cont fun v hv ↦ (hg0_neg v hv).ne)
  simp only [Pi.div_apply] at hr0_bd
  have hG₀_v1 : ∀ v ∈ Icc v_min v_max, |entryExitPotential φ g v₀ v| ≤ M_G' * |v - v₁| :=
    fun v hv ↦ by
      have hv₁_mem : v₁ ∈ Icc v_min v_max := ⟨(hv_min.trans (hv₀_c.trans hv_c₁)).le, hv₁_max.le⟩
      rcases le_total v v₁ with hle | hge
      · have hsub : Icc v v₁ ⊆ Icc v_min v_max := fun s hs ↦ ⟨hv.1.trans hs.1, hs.2.trans hv₁_mem.2⟩
        have hhi := drift_le (M := M_G') hle (hG₀_cont.mono hsub) fun s hs ↦
          ⟨hG₀_deriv s ⟨lt_of_le_of_lt hv.1 hs.1, lt_of_lt_of_le hs.2 hv₁_mem.2⟩,
           (abs_le.mp (hr0_bd s (hsub (Ioo_subset_Icc_self hs)))).2⟩
        have hlo := drift_ge (m := -M_G') hle (hG₀_cont.mono hsub) fun s hs ↦
          ⟨hG₀_deriv s ⟨lt_of_le_of_lt hv.1 hs.1, lt_of_lt_of_le hs.2 hv₁_mem.2⟩,
           (abs_le.mp (hr0_bd s (hsub (Ioo_subset_Icc_self hs)))).1⟩
        rw [hbal] at hhi hlo
        rw [abs_of_nonpos (sub_nonpos.mpr hle)]
        exact abs_le.mpr ⟨by linarith only [hhi], by linarith only [hlo]⟩
      · have hsub : Icc v₁ v ⊆ Icc v_min v_max := fun s hs ↦ ⟨hv₁_mem.1.trans hs.1, hs.2.trans hv.2⟩
        have hhi := drift_le (M := M_G') hge (hG₀_cont.mono hsub) fun s hs ↦
          ⟨hG₀_deriv s ⟨lt_of_le_of_lt hv₁_mem.1 hs.1, lt_of_lt_of_le hs.2 hv.2⟩,
           (abs_le.mp (hr0_bd s (hsub (Ioo_subset_Icc_self hs)))).2⟩
        have hlo := drift_ge (m := -M_G') hge (hG₀_cont.mono hsub) fun s hs ↦
          ⟨hG₀_deriv s ⟨lt_of_le_of_lt hv₁_mem.1 hs.1, lt_of_lt_of_le hs.2 hv.2⟩,
           (abs_le.mp (hr0_bd s (hsub (Ioo_subset_Icc_self hs)))).1⟩
        rw [hbal, zero_add] at hhi hlo
        rw [abs_of_nonneg (sub_nonneg.mpr hge)]
        exact abs_le.mpr ⟨by linarith only [hlo], hhi⟩
  set η₀ := min ((v_c - v₀) / 4) (min ((v₁ - v_c) / 4) ((v₁ - v₀) / 8))
  have hη₀_pos : 0 < η₀ :=
    lt_min (by linarith only [hv₀_c]) (lt_min (by linarith only [hv_c₁])
      (by linarith only [hv₀_c, hv_c₁]))
  set μ₀ := κ * η₀
  have hμ₀_pos : 0 < μ₀ := mul_pos hκ_pos hη₀_pos
  have hG₀_mid : ∀ v ∈ Icc v_lo v_hi, entryExitPotential φ g v₀ v ≤ -μ₀ := fun v hv ↦ by
    have hη₀_mem : η₀ ∈ Ioo 0 ((v₁ - v₀) / 4) :=
      ⟨hη₀_pos, lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _))
        (by linarith only [hv₀_c, hv_c₁])⟩
    have h1 : η₀ ≤ (v_c - v₀) / 4 := min_le_left _ _
    have h2 : η₀ ≤ (v₁ - v_c) / 4 := (min_le_right _ _).trans (min_le_left _ _)
    have hv_mem : v ∈ Icc (v₀ + η₀) (v₁ - η₀) := by
      dsimp only [v_lo, v_hi] at hv
      exact ⟨by linarith only [hv.1, h1, hv₀_c], by linarith only [hv.2, h2, hv_c₁]⟩
    simpa [μ₀] using hG_coerc_in η₀ hη₀_mem v hv_mem
  set τ_min := (v_hi - v_lo) / M_g
  set τ_max := (v_max - v_min) / m_g
  have hτ_min_pos : 0 < τ_min := div_pos (by dsimp [v_lo, v_hi]; linarith) hMg_pos
  have hτ_min_le_max : τ_min ≤ τ_max := by
    have h1 : v_hi - v_lo ≤ v_max - v_min := by dsimp [v_lo, v_hi]; linarith
    exact div_le_div₀ (sub_nonneg.mpr (hv_min.trans (hv₀_c.trans (hv_c₁.trans hv₁_max))).le)
      h1 hm_g hMg_ge
  have hτ_max_pos : 0 < τ_max := lt_of_lt_of_le hτ_min_pos hτ_min_le_max
  set C_mid := δ_u / c_in + τ_max + 1
  have hC_mid_pos : 0 < C_mid := by positivity
  set C_u := C_mid + δ_u / c_out
  have hC_u_pos : 0 < C_u := by positivity
  set C_G := M_G' * C_in + M_g * L_R * C_u
  have hC_G_pos : 0 < C_G := by positivity
  set C_out := C_G / κ
  have hC_out_pos : 0 < C_out := div_pos hC_G_pos hκ_pos
  set C_1 := max (max C_in C_out) ((C_G + 1) / κ) + 1
  have hC_1_pos : 0 < C_1 := by
    have : 0 ≤ max (max C_in C_out) ((C_G + 1) / κ) :=
      le_trans hC_in.le ((le_max_left _ _).trans (le_max_left _ _))
    linarith
  set C_H := max C_1 (27 * δ_u)
  have hC_H_pos : 0 < C_H := lt_of_lt_of_le hC_1_pos (le_max_left _ _)
  set C_div := M_φu * C_u + M_gv * τ_max
  have hC_div_pos : 0 < C_div := by positivity
  set gap_vin := min ((v_max - v₁) / 2) ((v₁ - v_hi) / 2)
  have hgap_vin : 0 < gap_vin := lt_min (by linarith) (by dsimp [v_hi]; linarith)
  set gap_v0 := min (v₀ - v_min) (v_lo - v₀)
  have hgap_v0 : 0 < gap_v0 := lt_min (by linarith) (by dsimp [v_lo]; linarith)
  set r_23 := min (min (gap_vin / C_in) (μ₀ / (4 * (M_G' * C_in))))
    (min (κ * gap_v0 / (2 * C_G)) (min ((v₁ - v₀) / (8 * C_1)) (1 / 54)))
  have hr23_pos : 0 < r_23 := by
    dsimp [r_23]; simp only [lt_min_iff]
    exact ⟨⟨by positivity, by positivity⟩,
      ⟨by positivity, ⟨div_pos (by linarith) (by positivity), by norm_num⟩⟩⟩
  set ε_ee := min (min 1 (r_23 ^ ((3 : ℝ) / 2)))
    (min (μ₀ / (4 * (M_g * L_R * C_mid))) (min (μ₀ ^ 2 / (64 * δ_u)) δ_u))
  have hε_ee_pos : 0 < ε_ee := by
    dsimp [ε_ee]; simp only [lt_min_iff]
    exact ⟨⟨one_pos, Real.rpow_pos_of_pos hr23_pos _⟩,
      ⟨by positivity, ⟨by positivity, hδ_u⟩⟩⟩
  refine ⟨ε_ee, τ_min, τ_max, C_out, C_u, C_H, C_div,
    hε_ee_pos, hτ_min_pos, hτ_min_le_max, hC_out_pos, hC_u_pos, hC_H_pos, hC_div_pos, ?_⟩
  intro ε hε Vtilde L hLip U_ext hU_open hB_U hU_R hV_eq v_in hv_in z Γ_ee
  have hε_pos : 0 < ε := hε.1
  have hε_lt := hε.2; dsimp only [ε_ee] at hε_lt; simp only [lt_min_iff] at hε_lt
  have hε1 : ε ≤ 1 := hε_lt.1.1.le
  have hr : ε ^ ((2 : ℝ) / 3) ≤ r_23 :=
    (Real.rpow_le_rpow hε_pos.le hε_lt.1.2.le (by norm_num)).trans_eq
      (by rw [← Real.rpow_mul hr23_pos.le]; norm_num)
  dsimp only [r_23] at hr; simp only [le_min_iff] at hr
  have hvin_gap : C_in * ε ^ ((2 : ℝ) / 3) ≤ gap_vin :=
    (mul_le_mul_of_nonneg_left hr.1.1 hC_in.le).trans_eq (mul_div_cancel₀ _ hC_in.ne')
  have hvin_hi : v_hi < v_in ∧ v_in < v_max := by
    have h1 := abs_le.mp hv_in
    have hg1 : gap_vin ≤ (v_max - v₁) / 2 := min_le_left _ _
    have hg2 : gap_vin ≤ (v₁ - v_hi) / 2 := min_le_right _ _
    exact ⟨by linarith only [h1.1, hvin_gap, hg2, hv_order.2.2.2.1],
      by linarith only [h1.2, hvin_gap, hg1, hv₁_max]⟩
  have hG_vin_le : |entryExitPotential φ g v₀ v_in| ≤ μ₀ / 4 := by
    have hvin_B : v_in ∈ Icc v_min v_max :=
      ⟨by linarith only [hv_order.1, hv_order.2.1, hv_order.2.2.1, hvin_hi.1], hvin_hi.2.le⟩
    have h1 := (hG₀_v1 v_in hvin_B).trans (mul_le_mul_of_nonneg_left hv_in hM_G'.le)
    have h2 : M_G' * (C_in * ε ^ ((2 : ℝ) / 3)) ≤ μ₀ / 4 := by
      have hp : 0 < M_G' * C_in := mul_pos hM_G' hC_in
      calc M_G' * (C_in * ε ^ ((2 : ℝ) / 3))
          = (M_G' * C_in) * ε ^ ((2 : ℝ) / 3) := by ring
        _ ≤ (M_G' * C_in) * (μ₀ / (4 * (M_G' * C_in))) := mul_le_mul_of_nonneg_left hr.1.2 hp.le
        _ = μ₀ / 4 := by field_simp [hp.ne']
    exact h1.trans h2
  -- Step 1: First exit from `U_ee = Ioo 0 δ_u ×ˢ Ioo v_min v_max`
  let U_ee : Set (ℝ × ℝ) := Ioo 0 δ_u ×ˢ Ioo v_min v_max
  have hU_ee_open : IsOpen U_ee := isOpen_Ioo.prod isOpen_Ioo
  have hz_cont : Continuous z := continuous_globalSolution_apply Vtilde hLip (δ_u, v_in)
  have hz01 : (z 0).1 = δ_u := by simp [z, globalSolution_zero]
  have hz02 : (z 0).2 = v_in := by simp [z, globalSolution_zero]
  have h0_B : (δ_u, v_in) ∈ B :=
    ⟨⟨hδ_u.le, le_rfl⟩, by linarith only [hv_order.1, hv_order.2.1, hv_order.2.2.1, hvin_hi.1],
      hvin_hi.2.le⟩
  have hdu0 : HasDerivAt (fun s ↦ (z s).1) (δ_u * φ (δ_u, v_in) / ε) 0 := by
    have hd := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_globalSolution Vtilde hLip (δ_u, v_in) 0)
    simpa [Function.comp_def, z, globalSolution_zero, hV_eq (δ_u, v_in) (hB_U h0_B)] using hd
  have hdu0_neg : δ_u * φ (δ_u, v_in) / ε < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hδ_u
      (hφ_hi (δ_u, v_in) ⟨⟨hδ_u.le, le_rfl⟩, hvin_hi.1.le, hvin_hi.2.le⟩)) hε_pos
  have hright0 : ∀ᶠ s in 𝓝[>] 0, z s ∈ U_ee := by
    have hu_pos : ∀ᶠ s in 𝓝[>] 0, 0 < (z s).1 :=
      nhdsWithin_le_nhds (hz_cont.fst.continuousAt (Ioi_mem_nhds (hz01 ▸ hδ_u)))
    have hu_lt : ∀ᶠ s in 𝓝[>] 0, (z s).1 < δ_u :=
      eventually_lt_right_of_hasDerivAt_neg hdu0 hz01 hdu0_neg
    have hv_mem : ∀ᶠ s in 𝓝[>] 0, (z s).2 ∈ Ioo v_min v_max :=
      nhdsWithin_le_nhds (hz_cont.snd.continuousAt (isOpen_Ioo.mem_nhds
        ⟨hz02 ▸ by linarith only [hv_order.1, hv_order.2.1, hv_order.2.2.1, hvin_hi.1],
         hz02 ▸ hvin_hi.2⟩))
    filter_upwards [hu_pos, hu_lt, hv_mem] with s h1 h2 h3 using ⟨⟨h1, h2⟩, h3⟩
  set T_hor := τ_max + 1
  have hT_hor_pos : 0 < T_hor := by dsimp [T_hor]; linarith only [hτ_max_pos]
  obtain ⟨τ_out, hτ_Ioc, hin_U, hexit_U⟩ :=
    first_exit_from_open hT_hor_pos hU_ee_open hz_cont hright0
  have hτ_pos : 0 < τ_out := hτ_Ioc.1
  have hmem_B : ∀ s ∈ Icc 0 τ_out, z s ∈ B := fun s hs ↦ by
    rcases hs.1.eq_or_lt with rfl | hgt
    · simpa [z, globalSolution_zero] using h0_B
    · rcases hs.2.eq_or_lt with heq | hlt
      · rw [heq]
        have hcl : IsClosed B := isClosed_Icc.prod isClosed_Icc
        refine hcl.mem_of_tendsto
          (hz_cont.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio τ_out))) ?_
        filter_upwards [Ioo_mem_nhdsLT hτ_pos] with r hr
        exact ⟨Ioo_subset_Icc_self (hin_U r hr).1, Ioo_subset_Icc_self (hin_U r hr).2⟩
      · exact ⟨Ioo_subset_Icc_self (hin_U s ⟨hgt, hlt⟩).1,
          Ioo_subset_Icc_self (hin_U s ⟨hgt, hlt⟩).2⟩
  have hdv_on : ∀ s ∈ Icc 0 τ_out, HasDerivAt (fun r ↦ (z r).2) (g (z s)) s := fun s hs ↦ by
    have hd := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_globalSolution Vtilde hLip (δ_u, v_in) s)
    simpa [Function.comp_def, z, hV_eq (z s) (hB_U (hmem_B s hs))] using hd
  have hv_anti : StrictAntiOn (fun s ↦ (z s).2) (Icc 0 τ_out) :=
    strictAntiOn_of_deriv_neg (convex_Icc 0 τ_out) hz_cont.snd.continuousOn
      fun s hs ↦ by
        rw [interior_Icc] at hs
        rw [(hdv_on s (Ioo_subset_Icc_self hs)).deriv]
        exact lt_of_le_of_lt (hg_bds (z s) (hmem_B s (Ioo_subset_Icc_self hs))).2
          (neg_lt_zero.mpr hm_g)
  have hτ_le_max : τ_out ≤ τ_max := by
    have hdrop := drift_le (M := -m_g) hτ_pos.le hz_cont.snd.continuousOn
      fun s hs ↦ ⟨hdv_on s (Ioo_subset_Icc_self hs),
        (hg_bds (z s) (hmem_B s (Ioo_subset_Icc_self hs))).2⟩
    have hzv_ge : v_min ≤ (z τ_out).2 := (hmem_B τ_out ⟨hτ_pos.le, le_rfl⟩).2.1
    rw [hz02, sub_zero] at hdrop
    dsimp [τ_max]
    rw [le_div_iff₀ hm_g]
    linarith only [hdrop, hzv_ge, hvin_hi.2]
  have hz_exit : z τ_out ∉ U_ee := hexit_U (by dsimp [T_hor]; linarith only [hτ_le_max])
  have hφ_cont_U : ContinuousOn φ U_ext := hφ_c1.continuousOn.mono hU_R
  have hg_cont_U : ContinuousOn g U_ext := hg_c1.continuousOn.mono hU_R
  obtain ⟨hu_id, hu_ratio⟩ := u_exp_integral_identity hLip hτ_pos.le hφ_cont_U hV_eq
    fun s hs ↦ hB_U (hmem_B s hs)
  have hu_pos_all : ∀ s ∈ Icc 0 τ_out, 0 < (z s).1 := fun s hs ↦ by
    rw [hu_id s hs]; exact mul_pos hδ_u (Real.exp_pos _)
  have hlog_bal := entryExit_log_balance hLip hδ_u hε_pos hτ_pos.le hv₀_mem
    hφ_cont_U hg_cont_U hB_U (fun p hp ↦ ⟨(hg_bds p hp).1, hg_neg p hp⟩) hQ_lip hV_eq hmem_B
  -- Step 2: Intermediate crossing times `t_hi` (`v = v_hi`) and `t_lo` (`v = v_lo`)
  have hφz_int : ∀ a ∈ Icc 0 τ_out, ∀ b ∈ Icc 0 τ_out,
      IntervalIntegrable (fun r ↦ φ (z r) / ε) volume a b := fun a ha b hb ↦ by
    have hc : ContinuousOn (fun r ↦ φ (z r) / ε) (Icc 0 τ_out) :=
      (hφ_cont_U.comp hz_cont.continuousOn fun r hr ↦ hB_U (hmem_B r hr)).div_const ε
    exact (hc.mono (uIcc_subset_Icc ha hb)).intervalIntegrable
  have hu_decay_hi : ∀ s ∈ Icc 0 τ_out, (∀ r ∈ Icc 0 s, v_hi ≤ (z r).2) →
      (z s).1 ≤ δ_u * Real.exp (-(c_in / ε) * (s - 0)) := fun s hs hv_ge ↦ by
    rw [hu_id s hs, sub_zero]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hδ_u.le
    have hmono := intervalIntegral.integral_mono_on (μ := volume) hs.1
      (hφz_int 0 ⟨le_rfl, hτ_pos.le⟩ s hs) intervalIntegrable_const fun r hr ↦ by
        have hφ_le := hφ_le_cin (z r) ⟨(hmem_B r ⟨hr.1, hr.2.trans hs.2⟩).1,
          hv_ge r hr, (hmem_B r ⟨hr.1, hr.2.trans hs.2⟩).2.2⟩
        exact div_le_div_of_nonneg_right hφ_le hε_pos.le
    simpa [intervalIntegral.integral_const, smul_eq_mul, div_eq_mul_inv, mul_comm, mul_left_comm]
      using hmono
  have hv_end_lt_hi : (z τ_out).2 < v_hi := by
    by_contra! hge
    have hall : ∀ r ∈ Icc 0 τ_out, v_hi ≤ (z r).2 := fun r hr ↦
      hge.trans (hv_anti.antitoneOn hr ⟨hτ_pos.le, le_rfl⟩ hr.2)
    have hu_lt : (z τ_out).1 < δ_u := by
      have hexp_lt : Real.exp (-(c_in / ε) * (τ_out - 0)) < 1 :=
        Real.exp_lt_one_iff.mpr (by
          rw [sub_zero]
          exact mul_neg_of_neg_of_pos (neg_neg_of_pos (div_pos hc_in hε_pos)) hτ_pos)
      calc (z τ_out).1 ≤ δ_u * Real.exp (-(c_in / ε) * (τ_out - 0)) :=
            hu_decay_hi τ_out ⟨hτ_pos.le, le_rfl⟩ hall
        _ < δ_u * 1 := mul_lt_mul_of_pos_left hexp_lt hδ_u
        _ = δ_u := mul_one δ_u
    have hv_lt : (z τ_out).2 < v_max :=
      lt_trans (hv_anti ⟨le_rfl, hτ_pos.le⟩ ⟨hτ_pos.le, le_rfl⟩ hτ_pos)
        (by dsimp only; linarith only [hz02, hvin_hi.2])
    exact hz_exit ⟨⟨hu_pos_all τ_out ⟨hτ_pos.le, le_rfl⟩, hu_lt⟩,
      ⟨by linarith only [hge, hv_order.1, hv_order.2.1, hv_order.2.2.1], hv_lt⟩⟩
  obtain ⟨t_hi, ht_hi_Icc, ht_hi_eq⟩ := intermediate_value_Icc' hτ_pos.le
    hz_cont.snd.continuousOn ⟨hv_end_lt_hi.le, by linarith only [hz02, hvin_hi.1]⟩
  dsimp only at ht_hi_eq
  have hint_0_hi : ∫ r in (0 : ℝ)..t_hi, (z r).1 ≤ (δ_u / c_in) * ε :=
    integral_exp_decay_le hδ_u.le hc_in hε_pos ht_hi_Icc.1 hz_cont.fst.continuousOn fun s hs ↦
      hu_decay_hi s ⟨hs.1, hs.2.trans ht_hi_Icc.2⟩ fun r hr ↦
        ht_hi_eq ▸ hv_anti.antitoneOn ⟨hr.1, (hr.2.trans hs.2).trans ht_hi_Icc.2⟩ ht_hi_Icc
          (hr.2.trans hs.2)
  -- Phase B bootstrap on any `[t_hi, T_b] ⊆ [t_hi, τ_out]` where `v ≥ v_lo`
  have hphaseB : ∀ T_b ∈ Icc t_hi τ_out, (∀ r ∈ Icc t_hi T_b, v_lo ≤ (z r).2) →
      (∀ s ∈ Icc t_hi T_b, (z s).1 < ε / 2) ∧
      ∫ r in t_hi..T_b, (z r).1 ≤ (τ_max + 1) * ε := fun T_b hTb hv_ge_lo ↦ by
    let J : ℝ → ℝ := fun s ↦ ∫ r in t_hi..s, (z r).1
    have hJ_deriv : ∀ s : ℝ, HasDerivAt J (z s).1 s := fun s ↦
      intervalIntegral.integral_hasDerivAt_right (hz_cont.fst.intervalIntegrable t_hi s)
        (hz_cont.fst.stronglyMeasurableAtFilter _ _) hz_cont.fst.continuousAt
    let h_boot : ℝ → ℝ := fun s ↦ ε * (s - t_hi + 1) - J s
    have hh_deriv : ∀ s : ℝ, HasDerivAt h_boot (ε - (z s).1) s := fun s ↦
      (((((hasDerivAt_id s).sub_const t_hi).add_const 1).const_mul ε).congr_deriv
        (by ring)).sub (hJ_deriv s)
    have hu_small_of_J : ∀ s ∈ Icc t_hi T_b, J s ≤ (τ_max + 1) * ε → (z s).1 < ε / 2 :=
      fun s hs hJs ↦ by
        have hs0 : s ∈ Icc 0 τ_out := ⟨ht_hi_Icc.1.trans hs.1, hs.2.trans hTb.2⟩
        have hint_0_s : ∫ r in (0 : ℝ)..s, (z r).1 ≤ C_mid * ε := by
          have hadj := intervalIntegral.integral_add_adjacent_intervals
            (hz_cont.fst.intervalIntegrable (μ := volume) 0 t_hi)
            (hz_cont.fst.intervalIntegrable (μ := volume) t_hi s)
          dsimp [J] at hJs; rw [← hadj]; dsimp [C_mid]
          linarith only [hint_0_hi, hJs]
        have herr : M_g * L_R * ∫ r in (0 : ℝ)..s, (z r).1 ≤ μ₀ / 4 := by
          have hp : 0 < M_g * L_R * C_mid := by positivity
          calc M_g * L_R * ∫ r in (0 : ℝ)..s, (z r).1
              ≤ M_g * L_R * (C_mid * ε) :=
                mul_le_mul_of_nonneg_left hint_0_s (mul_nonneg hMg_pos.le hL_R.le)
            _ = (M_g * L_R * C_mid) * ε := by ring
            _ ≤ (M_g * L_R * C_mid) * (μ₀ / (4 * (M_g * L_R * C_mid))) :=
                mul_le_mul_of_nonneg_left hε_lt.2.1.le hp.le
            _ = μ₀ / 4 := by field_simp [hp.ne']
        have hvs_mid : (z s).2 ∈ Icc v_lo v_hi :=
          ⟨hv_ge_lo s hs, ht_hi_eq ▸ hv_anti.antitoneOn ht_hi_Icc hs0 hs.1⟩
        have hbal_s := (abs_le.mp (hlog_bal s hs0)).2
        have hlog_le : ε * Real.log ((z s).1 / δ_u) ≤ -(μ₀ / 2) := by
          have hGm := hG₀_mid (z s).2 hvs_mid
          have hGvin := (abs_le.mp hG_vin_le).1
          linarith only [hbal_s, herr, hGm, hGvin]
        have hlog_div : Real.log ((z s).1 / δ_u) ≤ -(μ₀ / (2 * ε)) := by
          have h1 := (le_div_iff₀' hε_pos).mpr hlog_le
          rwa [show -(μ₀ / 2) / ε = -(μ₀ / (2 * ε)) by ring] at h1
        have hu_exp : (z s).1 ≤ δ_u * Real.exp (-(μ₀ / (2 * ε))) := by
          have hpos_div : 0 < (z s).1 / δ_u := div_pos (hu_pos_all s hs0) hδ_u
          have h1 := Real.exp_le_exp.mpr hlog_div
          rw [Real.exp_log hpos_div, div_le_iff₀ hδ_u] at h1
          rwa [mul_comm] at h1
        have hexp_sq := exp_neg_le_four_div_sq (div_pos hμ₀_pos (mul_pos two_pos hε_pos))
        have hsq_eq : 4 / (μ₀ / (2 * ε)) ^ 2 = (16 / μ₀ ^ 2) * ε ^ 2 := by
          field_simp [hμ₀_pos.ne', hε_pos.ne']; ring
        rw [hsq_eq] at hexp_sq
        have hε_quad : δ_u * ((16 / μ₀ ^ 2) * ε ^ 2) < ε / 2 := by
          have hmul64 : 64 * δ_u * ε < μ₀ ^ 2 := by
            have := (lt_div_iff₀ (by positivity : 0 < 64 * δ_u)).mp hε_lt.2.2.1
            linarith only [this]
          have hdiv64 : δ_u * (16 / μ₀ ^ 2) * ε < 1 / 4 := by
            rw [show δ_u * (16 / μ₀ ^ 2) * ε = (16 * δ_u * ε) / μ₀ ^ 2 by ring,
              div_lt_iff₀ (sq_pos_of_pos hμ₀_pos)]
            linarith only [hmul64]
          have hprod := mul_lt_mul_of_pos_right hdiv64 hε_pos
          linarith only [hprod,
            show δ_u * (16 / μ₀ ^ 2) * ε * ε = δ_u * ((16 / μ₀ ^ 2) * ε ^ 2) by ring, hε_pos]
        exact (hu_exp.trans (mul_le_mul_of_nonneg_left hexp_sq hδ_u.le)).trans_lt hε_quad
    have hh_pos : ∀ s ∈ Icc t_hi T_b, 0 < h_boot s :=
      stay_pos_of_strict_inward hTb.1
        (fun s _ ↦ (hh_deriv s).continuousAt.continuousWithinAt)
        (fun s _ ↦ (hh_deriv s).hasDerivWithinAt)
        (by simp [h_boot, J, hε_pos])
        fun s hs h0 ↦ by
          have hs_Icc := Ioc_subset_Icc_self hs
          have hJs_eq : J s = ε * (s - t_hi + 1) := by dsimp [h_boot] at h0; linarith only [h0]
          have hJs_le : J s ≤ (τ_max + 1) * ε := by
            rw [hJs_eq]
            have hle_t : s - t_hi + 1 ≤ τ_max + 1 := by
              linarith only [ht_hi_Icc.1, hs.2, hTb.2, hτ_le_max]
            exact (mul_le_mul_of_nonneg_left hle_t hε_pos.le).trans_eq (mul_comm _ _)
          have hus := hu_small_of_J s hs_Icc hJs_le
          linarith only [hus, hε_pos]
    have hJ_le_all : ∀ s ∈ Icc t_hi T_b, J s ≤ (τ_max + 1) * ε := fun s hs ↦ by
      have hp := hh_pos s hs; dsimp [h_boot] at hp
      have hle_t : s - t_hi + 1 ≤ τ_max + 1 := by
        linarith only [ht_hi_Icc.1, hs.2, hTb.2, hτ_le_max]
      have h1 := (mul_le_mul_of_nonneg_left hle_t hε_pos.le).trans_eq (mul_comm _ _)
      linarith only [hp, h1]
    exact ⟨fun s hs ↦ hu_small_of_J s hs (hJ_le_all s hs), hJ_le_all T_b ⟨hTb.1, le_rfl⟩⟩
  have hv_end_lt_lo : (z τ_out).2 < v_lo := by
    by_contra! hge
    have hall : ∀ r ∈ Icc t_hi τ_out, v_lo ≤ (z r).2 := fun r hr ↦
      hge.trans (hv_anti.antitoneOn ⟨ht_hi_Icc.1.trans hr.1, hr.2⟩ ⟨hτ_pos.le, le_rfl⟩ hr.2)
    have hu_lt : (z τ_out).1 < δ_u :=
      lt_trans ((hphaseB τ_out ⟨ht_hi_Icc.2, le_rfl⟩ hall).1 τ_out ⟨ht_hi_Icc.2, le_rfl⟩)
        (by linarith only [hε_lt.2.2.2, hε_pos])
    have hv_lt : (z τ_out).2 < v_max :=
      lt_trans (hv_anti ⟨le_rfl, hτ_pos.le⟩ ⟨hτ_pos.le, le_rfl⟩ hτ_pos)
        (by dsimp only; linarith only [hz02, hvin_hi.2])
    exact hz_exit ⟨⟨hu_pos_all τ_out ⟨hτ_pos.le, le_rfl⟩, hu_lt⟩,
      ⟨lt_of_lt_of_le hv_order.1 hge, hv_lt⟩⟩
  obtain ⟨t_lo, ht_lo_Icc, ht_lo_eq⟩ := intermediate_value_Icc' ht_hi_Icc.2
    hz_cont.snd.continuousOn
    ⟨hv_end_lt_lo.le, by linarith only [ht_hi_eq, hv_order.2.1, hv_order.2.2.1]⟩
  dsimp only at ht_lo_eq
  have ht_hi_lt_lo : t_hi < t_lo := ht_lo_Icc.1.lt_of_ne' fun e ↦ by
    rw [e, ht_hi_eq] at ht_lo_eq; linarith only [ht_lo_eq, hv_order.2.1, hv_order.2.2.1]
  have hτ_ge_min : τ_min ≤ τ_out := by
    have hdrop := drift_ge (m := -M_g) ht_hi_lt_lo.le
      hz_cont.snd.continuousOn
      fun s hs ↦ ⟨hdv_on s ⟨ht_hi_Icc.1.trans hs.1.le, hs.2.le.trans ht_lo_Icc.2⟩,
        (hg_bds (z s) (hmem_B s ⟨ht_hi_Icc.1.trans hs.1.le, hs.2.le.trans ht_lo_Icc.2⟩)).1⟩
    rw [ht_hi_eq, ht_lo_eq] at hdrop
    have hlen : (v_hi - v_lo) / M_g ≤ t_lo - t_hi :=
      (div_le_iff₀' hMg_pos).mpr (by linarith only [hdrop])
    dsimp [τ_min]
    linarith only [hlen, ht_hi_Icc.1, ht_lo_Icc.2]
  have hint_hi_lo : ∫ r in t_hi..t_lo, (z r).1 ≤ (τ_max + 1) * ε :=
    (hphaseB t_lo ht_lo_Icc fun r hr ↦ ht_lo_eq ▸ hv_anti.antitoneOn
      ⟨ht_hi_Icc.1.trans hr.1, hr.2.trans ht_lo_Icc.2⟩
      ⟨ht_hi_Icc.1.trans ht_lo_Icc.1, ht_lo_Icc.2⟩ hr.2).2
  -- Phase C exponential growth backward from `τ_out`
  have hint_lo_end : ∫ r in t_lo..τ_out, (z r).1 ≤ (δ_u / c_out) * ε := by
    refine integral_exp_grow_le hδ_u.le hc_out hε_pos ht_lo_Icc.2
      hz_cont.fst.continuousOn fun s hs ↦ ?_
    have hs0 : s ∈ Icc 0 τ_out := ⟨(ht_hi_Icc.1.trans ht_lo_Icc.1).trans hs.1, hs.2⟩
    have hrat := hu_ratio s hs0 τ_out ⟨hτ_pos.le, le_rfl⟩
    have hexp_ge : Real.exp ((c_out / ε) * (τ_out - s)) ≤
        Real.exp (∫ r in s..τ_out, φ (z r) / ε) := by
      refine Real.exp_le_exp.mpr ?_
      have hmono := intervalIntegral.integral_mono_on (μ := volume) hs.2
        intervalIntegrable_const (hφz_int s hs0 τ_out ⟨hτ_pos.le, le_rfl⟩) fun r hr ↦ by
          have hr0 : r ∈ Icc 0 τ_out := ⟨hs0.1.trans hr.1, hr.2⟩
          have hv_le : (z r).2 ≤ v_lo := ht_lo_eq ▸ hv_anti.antitoneOn
            ⟨ht_hi_Icc.1.trans ht_lo_Icc.1, ht_lo_Icc.2⟩ hr0 (hs.1.trans hr.1)
          exact div_le_div_of_nonneg_right
            (hφ_ge_cout (z r) ⟨(hmem_B r hr0).1, (hmem_B r hr0).2.1, hv_le⟩) hε_pos.le
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm (τ_out - s)] at hmono
      exact hmono
    have hu_end_le : (z τ_out).1 ≤ δ_u := (hmem_B τ_out ⟨hτ_pos.le, le_rfl⟩).1.2
    have hprod : (z s).1 * Real.exp ((c_out / ε) * (τ_out - s)) ≤ δ_u :=
      (mul_le_mul_of_nonneg_left hexp_ge (hu_pos_all s hs0).le).trans (hrat ▸ hu_end_le)
    calc (z s).1 = ((z s).1 * Real.exp ((c_out / ε) * (τ_out - s))) *
            Real.exp (-(c_out / ε) * (τ_out - s)) := by
          rw [mul_assoc, ← Real.exp_add,
            show (c_out / ε) * (τ_out - s) + -(c_out / ε) * (τ_out - s) = 0 by ring,
            Real.exp_zero, mul_one]
      _ ≤ δ_u * Real.exp (-(c_out / ε) * (τ_out - s)) :=
          mul_le_mul_of_nonneg_right hprod (Real.exp_pos _).le
  have hint_total : ∫ r in (0 : ℝ)..τ_out, (z r).1 ≤ C_u * ε := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hz_cont.fst.intervalIntegrable (μ := volume) 0 t_hi)
      (hz_cont.fst.intervalIntegrable (μ := volume) t_hi t_lo)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hz_cont.fst.intervalIntegrable (μ := volume) 0 t_lo)
      (hz_cont.fst.intervalIntegrable (μ := volume) t_lo τ_out)
    rw [← h2, ← h1]; dsimp [C_u, C_mid]
    linarith only [hint_0_hi, hint_hi_lo, hint_lo_end]
  -- Bound on `|ε * log(u(s)/δ_u) - G₀(v(s))| ≤ C_G * ε^(2/3)` for all `s ∈ [0, τ_out]`
  have hlog_G0_bd : ∀ s ∈ Icc 0 τ_out,
      |ε * Real.log ((z s).1 / δ_u) - entryExitPotential φ g v₀ (z s).2| ≤
        C_G * ε ^ ((2 : ℝ) / 3) := fun s hs ↦ by
    have hint_s : ∫ r in (0 : ℝ)..s, (z r).1 ≤ C_u * ε := by
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hz_cont.fst.intervalIntegrable (μ := volume) 0 s)
        (hz_cont.fst.intervalIntegrable (μ := volume) s τ_out)
      have hnonneg : 0 ≤ ∫ r in s..τ_out, (z r).1 :=
        intervalIntegral.integral_nonneg hs.2 fun r hr ↦
          (hu_pos_all r ⟨hs.1.trans hr.1, hr.2⟩).le
      linarith only [hadj, hnonneg, hint_total]
    have hε_le_rpow : ε ≤ ε ^ ((2 : ℝ) / 3) := by
      conv_lhs => rw [← Real.rpow_one ε]
      exact Real.rpow_le_rpow_of_exponent_ge hε_pos hε1 (by norm_num)
    have h1 := hlog_bal s hs
    have h2 : |entryExitPotential φ g v₀ v_in| ≤ M_G' * C_in * ε ^ ((2 : ℝ) / 3) := by
      have hvin_B : v_in ∈ Icc v_min v_max :=
        ⟨by linarith only [hv_order.1, hv_order.2.1, hv_order.2.2.1, hvin_hi.1], hvin_hi.2.le⟩
      exact (hG₀_v1 v_in hvin_B).trans
        ((mul_le_mul_of_nonneg_left hv_in hM_G'.le).trans_eq (by ring))
    have h3 : M_g * L_R * ∫ r in (0 : ℝ)..s, (z r).1 ≤ M_g * L_R * C_u * ε ^ ((2 : ℝ) / 3) := by
      calc M_g * L_R * ∫ r in (0 : ℝ)..s, (z r).1
          ≤ M_g * L_R * (C_u * ε) :=
            mul_le_mul_of_nonneg_left hint_s (mul_nonneg hMg_pos.le hL_R.le)
        _ ≤ M_g * L_R * (C_u * ε ^ ((2 : ℝ) / 3)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hε_le_rpow hC_u_pos.le)
              (mul_nonneg hMg_pos.le hL_R.le)
        _ = M_g * L_R * C_u * ε ^ ((2 : ℝ) / 3) := by ring
    have htri : |ε * Real.log ((z s).1 / δ_u) - entryExitPotential φ g v₀ (z s).2| ≤
        |ε * Real.log ((z s).1 / δ_u) -
          (entryExitPotential φ g v₀ (z s).2 - entryExitPotential φ g v₀ v_in)| +
          |entryExitPotential φ g v₀ v_in| := by
      simpa [sub_eq_add_neg, add_assoc] using abs_add_le
        (ε * Real.log ((z s).1 / δ_u) -
          (entryExitPotential φ g v₀ (z s).2 - entryExitPotential φ g v₀ v_in))
        (-entryExitPotential φ g v₀ v_in)
    dsimp [C_G]
    linarith only [htri, h1, h2, h3]
  have hCG_lt : C_G * ε ^ ((2 : ℝ) / 3) < κ * gap_v0 := by
    have hle : C_G * ε ^ ((2 : ℝ) / 3) ≤ κ * gap_v0 / 2 := by
      calc C_G * ε ^ ((2 : ℝ) / 3)
          ≤ C_G * (κ * gap_v0 / (2 * C_G)) := mul_le_mul_of_nonneg_left hr.2.1 hC_G_pos.le
        _ = κ * gap_v0 / 2 := by field_simp [hC_G_pos.ne']
    have hpos : 0 < κ * gap_v0 := mul_pos hκ_pos hgap_v0
    linarith only [hle, hpos]
  -- Step 3: Exit occurs at `u(τ_out) = δ_u` with `|v(τ_out) - v₀| ≤ C_out * ε^(2/3)`
  have hv_end_gt_min : v_min < (z τ_out).2 := by
    have hge : v_min ≤ (z τ_out).2 := (hmem_B τ_out ⟨hτ_pos.le, le_rfl⟩).2.1
    refine hge.lt_of_ne' fun heq ↦ ?_
    have hcoerc := hG_coerc_lo v_min ⟨le_rfl, hv_order.1.le⟩
    have hG_pos : 0 ≤ entryExitPotential φ g v₀ v_min := by
      have h0 : entryExitPotential φ g v₀ v₀ = 0 := by simp [entryExitPotential_def]
      exact h0 ▸ (hanti0 ⟨le_rfl, (hv_min.trans hv₀_c).le⟩ ⟨hv_min.le, hv₀_c.le⟩ hv_min).le
    rw [abs_of_neg (sub_neg.mpr hv_min), abs_of_nonneg hG_pos, neg_sub] at hcoerc
    have hbd_end := (abs_le.mp (hlog_G0_bd τ_out ⟨hτ_pos.le, le_rfl⟩)).1
    rw [heq] at hbd_end
    have hgap1 : κ * gap_v0 ≤ κ * (v₀ - v_min) :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) hκ_pos.le
    have hlog_pos : 0 < ε * Real.log ((z τ_out).1 / δ_u) := by
      linarith only [hcoerc, hbd_end, hgap1, hCG_lt]
    have hdiv_le : (z τ_out).1 / δ_u ≤ 1 :=
      (div_le_one hδ_u).mpr (hmem_B τ_out ⟨hτ_pos.le, le_rfl⟩).1.2
    have hlog_np : Real.log ((z τ_out).1 / δ_u) ≤ 0 :=
      Real.log_nonpos (div_nonneg (hu_pos_all τ_out ⟨hτ_pos.le, le_rfl⟩).le hδ_u.le) hdiv_le
    have hprod_np : ε * Real.log ((z τ_out).1 / δ_u) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hε_pos.le hlog_np
    linarith only [hlog_pos, hprod_np]
  have hu_end_eq : (z τ_out).1 = δ_u := by
    have hle : (z τ_out).1 ≤ δ_u := (hmem_B τ_out ⟨hτ_pos.le, le_rfl⟩).1.2
    refine hle.eq_of_not_lt fun hlt ↦ hz_exit ⟨⟨hu_pos_all τ_out ⟨hτ_pos.le, le_rfl⟩, hlt⟩,
      ⟨hv_end_gt_min, hv_end_lt_lo.trans (by
        linarith only [hv_order.2.1, hv_order.2.2.1, hv_order.2.2.2.1, hv₁_max])⟩⟩
  have hv_out_bd : |(z τ_out).2 - v₀| ≤ C_out * ε ^ ((2 : ℝ) / 3) := by
    have hlog0 : Real.log ((z τ_out).1 / δ_u) = 0 := by
      rw [hu_end_eq, div_self hδ_u.ne', Real.log_one]
    have hbd := hlog_G0_bd τ_out ⟨hτ_pos.le, le_rfl⟩
    rw [hlog0, mul_zero, zero_sub, abs_neg] at hbd
    have hcoerc := hG_coerc_lo (z τ_out).2 ⟨hv_end_gt_min.le, hv_end_lt_lo.le⟩
    dsimp [C_out]
    rw [div_mul_eq_mul_div, le_div_iff₀ hκ_pos, mul_comm _ κ]
    exact hcoerc.trans hbd
  -- Step 4: Bidirectional `O(ε^(2/3))` Hausdorff proximity to `Γ_ee`
  set η_ε := C_1 * ε ^ ((2 : ℝ) / 3)
  have hε23_pos : 0 < ε ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hε_pos _
  have hη_ε_mem : η_ε ∈ Ioo 0 ((v₁ - v₀) / 4) := by
    refine ⟨mul_pos hC_1_pos hε23_pos, ?_⟩
    have hle : C_1 * ε ^ ((2 : ℝ) / 3) ≤ (v₁ - v₀) / 8 := by
      calc C_1 * ε ^ ((2 : ℝ) / 3) ≤ C_1 * ((v₁ - v₀) / (8 * C_1)) :=
            mul_le_mul_of_nonneg_left hr.2.2.1 hC_1_pos.le
        _ = (v₁ - v₀) / 8 := by field_simp [hC_1_pos.ne']
    dsimp [η_ε]; linarith only [hle, hv₀_c, hv_c₁]
  have hC1_gt : C_in < C_1 ∧ C_out < C_1 ∧ (C_G + 1) / κ < C_1 :=
    ⟨lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) (by dsimp [C_1]; linarith only),
     lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) (by dsimp [C_1]; linarith only),
     lt_of_le_of_lt (le_max_right _ _) (by dsimp [C_1]; linarith only)⟩
  have hu_mid_small : ∀ s ∈ Icc 0 τ_out, (z s).2 ∈ Icc (v₀ + η_ε) (v₁ - η_ε) →
      (z s).1 ≤ 27 * δ_u * ε ^ ((2 : ℝ) / 3) := fun s hs hvs ↦ by
    have hG_le := hG_coerc_in η_ε hη_ε_mem (z s).2 hvs
    have hκC1 : C_G + 1 < κ * C_1 := (div_lt_iff₀' hκ_pos).mp hC1_gt.2.2
    have hbd := (abs_le.mp (hlog_G0_bd s hs)).2
    have hlog_le : ε * Real.log ((z s).1 / δ_u) ≤ -ε ^ ((2 : ℝ) / 3) := by
      dsimp [η_ε] at hG_le
      have hmul := mul_lt_mul_of_pos_right hκC1 hε23_pos
      linarith only [hG_le, hbd, hmul, show (C_G + 1) * ε ^ ((2 : ℝ) / 3) =
        C_G * ε ^ ((2 : ℝ) / 3) + ε ^ ((2 : ℝ) / 3) by ring,
        show -κ * (C_1 * ε ^ ((2 : ℝ) / 3)) = -(κ * C_1 * ε ^ ((2 : ℝ) / 3)) by ring]
    have hrpow_div : -ε ^ ((2 : ℝ) / 3) / ε = -(ε ^ (-(1 : ℝ) / 3)) := by
      rw [neg_div, show ε ^ ((2 : ℝ) / 3) / ε = ε ^ ((2 : ℝ) / 3) * ε ^ (-(1 : ℝ)) by
        rw [Real.rpow_neg_one, div_eq_mul_inv], ← Real.rpow_add hε_pos]; norm_num
    have hlog_div : Real.log ((z s).1 / δ_u) ≤ -(ε ^ (-(1 : ℝ) / 3)) := by
      have h1 := (le_div_iff₀' hε_pos).mpr hlog_le
      rwa [hrpow_div] at h1
    have hpos_div : 0 < (z s).1 / δ_u := div_pos (hu_pos_all s hs) hδ_u
    have hu_exp : (z s).1 ≤ δ_u * Real.exp (-(ε ^ (-(1 : ℝ) / 3))) := by
      have h1 := Real.exp_le_exp.mpr hlog_div
      rw [Real.exp_log hpos_div, div_le_iff₀ hδ_u] at h1
      rwa [mul_comm] at h1
    calc (z s).1 ≤ δ_u * (27 * ε ^ ((2 : ℝ) / 3)) :=
          hu_exp.trans (mul_le_mul_of_nonneg_left (exp_neg_rpow_inv_three_le hε_pos hε1) hδ_u.le)
      _ = 27 * δ_u * ε ^ ((2 : ℝ) / 3) := by ring
  obtain ⟨hfwd_H, hbwd_H⟩ := entryExit_hausdorff_on hε_pos hτ_pos hC_H_pos
    (le_max_left _ _) (le_max_right _ _) ⟨hC1_gt.1, hC1_gt.2.1⟩
    hη_ε_mem hz_cont hz01 hu_end_eq (hz02 ▸ hv_in) hv_out_bd
    hu_pos_all (fun s hs ↦ (hmem_B s hs).1.2) hv_anti hu_mid_small
  -- Step 5: Exact logarithmic cancellation for `∫ planarDiv Vtilde`
  exact ⟨τ_out, ⟨hτ_ge_min, hτ_le_max⟩, hu_end_eq, hv_out_bd, hin_U,
    fun s hs ↦ ⟨hu_pos_all s hs, (hmem_B s hs).1.2, (hmem_B s hs).2⟩,
    hv_anti, hint_total, hfwd_H, hbwd_H, fun hV_c2 ↦
      entryExit_div_cancel hδ_u hε_pos hτ_pos hτ_le_max hM_φu hM_gv hR_open hU_open hB_U hU_R
        hφ_c1 hg_c1 hV_eq hV_c2 hz_cont hmem_B hu_pos_all (hu_id τ_out ⟨hτ_pos.le, le_rfl⟩)
        hu_end_eq hint_total hφu_bd hgv_bd⟩

end PaperLib.Dynamics

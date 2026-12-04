/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.RelaxationOscillation.ChannelFlow
public import PaperLib.Analysis.ODE.RelaxationOscillation.PlanarFlow

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Normally Hyperbolic Slow-Manifold Tubes and Rational Trapping Channels

Geometric regularity, planar slow-fast divergence identities, nullcline derivative relations,
fold-adjacent slope coercivity, and rational trapping-channel traversal up to a generic quadratic
fold under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) for planar
two-timescale systems
$$u'(s) = \frac{f(u, v)}{\varepsilon}, \qquad v'(s) = g(u, v)$$
with critical nullcline $v = q(u)$.

## Main results

* `PaperLib.Dynamics.isCompact_nullclineTube`: compactness of closed vertical nullcline tubes.
* `PaperLib.Dynamics.planarDiv_slowFast_open`: planar divergence formula $\partial_u f / \varepsilon
  + \partial_v g$ on an open neighborhood where $\widetilde{V} = (f/\varepsilon, g)$.
* `PaperLib.Dynamics.fu_lip_and_nullcline_on_tube`: vertical Lipschitz bound on $\partial_u f$ and
  the nullcline identity $\partial_u f(u, q(u)) = -\partial_v f(u, q(u)) q'(u)$.
* `PaperLib.Dynamics.right_fold_slope_bounds`: linear coercivity $c_1(u - u_f) \le -q'(u) \le
  C_1(u - u_f)$ on $[u_f, u_{\mathrm{land}} + \delta_0/2]$.
* `PaperLib.Dynamics.rightChannel_trapping_to_fold`: invariant rational trapping channel up to the
  upper fold $u = u_f$.
-/

public section

open Filter Metric Set Topology
open scoped ContDiff NNReal

open ODE PaperLib.ODE

namespace PaperLib.Dynamics

/-! ## 1. Internal Calculus, Compactness, and Exit-Time Helpers -/

private lemma drift_le {ψ ψ' : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn ψ (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b, HasDerivAt ψ (ψ' t) t ∧ ψ' t ≤ M) :
    ψ b ≤ ψ a + M * (b - a) := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope ψ ψ' hlt hcont fun t ht ↦ (hderiv t ht).1
    have h1 := (div_le_iff₀ (sub_pos.mpr hlt)).mp (hslope.symm ▸ (hderiv c hc).2)
    linarith only [h1]

private lemma drift_ge {ψ ψ' : ℝ → ℝ} {a b m : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn ψ (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b, HasDerivAt ψ (ψ' t) t ∧ m ≤ ψ' t) :
    ψ a + m * (b - a) ≤ ψ b := by
  have h := drift_le (ψ := fun s ↦ -ψ s) (ψ' := fun s ↦ -ψ' s) (M := -m) hab hcont.neg
    fun t ht ↦ ⟨(hderiv t ht).1.neg, by linarith only [(hderiv t ht).2]⟩
  linarith only [h]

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

/-- **Compactness of closed vertical nullcline tubes**: if $q$ is continuous on $[a, b]$, then
$\{(u, v) \in \mathbb{R}^2 : u \in [a, b] \text{ and } |v - q(u)| \le \delta\}$ is compact. -/
theorem isCompact_nullclineTube {a b δ : ℝ} {q : ℝ → ℝ} (hq : ContinuousOn q (Icc a b)) :
    IsCompact {p : ℝ × ℝ | p.1 ∈ Icc a b ∧ |p.2 - q p.1| ≤ δ} := by
  let S : Set (ℝ × ℝ) := Icc a b ×ˢ Icc (-max δ 0) (max δ 0)
  let Φ : ℝ × ℝ → ℝ × ℝ := fun w ↦ (w.1, q w.1 + w.2)
  have hΦ_cont : ContinuousOn Φ S :=
    continuousOn_fst.prodMk ((hq.comp continuousOn_fst fun _ (hw : _ ∈ S) ↦ hw.1).add
      continuousOn_snd)
  rcases lt_or_ge δ 0 with hneg | hnn
  · suffices {p : ℝ × ℝ | p.1 ∈ Icc a b ∧ |p.2 - q p.1| ≤ δ} = ∅ from this ▸ isCompact_empty
    ext p; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    intro _; linarith only [abs_nonneg (p.2 - q p.1), hneg]
  · have heq : {p : ℝ × ℝ | p.1 ∈ Icc a b ∧ |p.2 - q p.1| ≤ δ} = Φ '' S := by
      ext ⟨u, v⟩; constructor
      · rintro ⟨hu, hv⟩
        refine ⟨(u, v - q u), ⟨hu, ?_⟩, by simp [Φ]⟩
        rw [max_eq_left hnn]; exact abs_le.mp hv
      · rintro ⟨⟨u', w'⟩, ⟨hu', hw'⟩, hEq⟩
        rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        rw [max_eq_left hnn] at hw'
        exact ⟨hu', by simpa using abs_le.mpr hw'⟩
    rw [heq]
    exact (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn hΦ_cont

private lemma fderiv_apply_contOn {R : Set (ℝ × ℝ)} (hR : IsOpen R) {F : ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ 1 F R) (w : ℝ × ℝ) :
    ContinuousOn (fun p ↦ fderiv ℝ F p w) R :=
  ContinuousOn.clm_apply
    (fun p hp ↦ ((hF.contDiffAt (hR.mem_nhds hp)).fderiv_right (m := 0)
      (by simp)).continuousAt.continuousWithinAt)
    continuousOn_const

/-- **Planar divergence of locally slow-fast vector fields**: on an open subset $U_{\mathrm{ext}}
\subseteq R$ where $\widetilde{V} = (f/\varepsilon, g)$ with $f, g \in C^1(R)$, the planar
divergence equals $\partial_u f(p)/\varepsilon + \partial_v g(p)$. -/
theorem planarDiv_slowFast_open {R U_ext : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    {Vtilde : ℝ × ℝ → ℝ × ℝ} {ε : ℝ} (hR : IsOpen R) (hU : IsOpen U_ext) (hU_sub : U_ext ⊆ R)
    (hf : ContDiffOn ℝ 1 f R) (hg : ContDiffOn ℝ 1 g R)
    (hV_eq : ∀ p ∈ U_ext, Vtilde p = (f p / ε, g p)) {p : ℝ × ℝ} (hp : p ∈ U_ext) :
    planarDiv Vtilde p = fderiv ℝ f p (1, 0) / ε + fderiv ℝ g p (0, 1) := by
  let V_ε : ℝ × ℝ → ℝ × ℝ := fun q ↦ (f q / ε, g q)
  have hev : Vtilde =ᶠ[𝓝 p] V_ε := Filter.eventually_of_mem (hU.mem_nhds hp) hV_eq
  have hpR : p ∈ R := hU_sub hp
  have hf_d : DifferentiableAt ℝ f p :=
    (hf.contDiffAt (hR.mem_nhds hpR)).differentiableAt (by simp)
  have hg_d : DifferentiableAt ℝ g p :=
    (hg.contDiffAt (hR.mem_nhds hpR)).differentiableAt (by simp)
  have hV_d : DifferentiableAt ℝ V_ε p :=
    ((hf_d.mul_const ε⁻¹).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q ↦ by simp [div_eq_mul_inv])).prodMk hg_d
  have h1 : (fderiv ℝ V_ε p (1, 0)).1 = fderiv ℝ f p (1, 0) / ε := by
    have hc : HasDerivAt (fun u : ℝ ↦ (u, p.2)) (1, 0) p.1 :=
      (hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2)
    have hdL : HasDerivAt (fun u : ℝ ↦ f (u, p.2) / ε) (fderiv ℝ V_ε p (1, 0)).1 p.1 := by
      simpa [Function.comp_def, V_ε] using
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp p hV_d.hasFDerivAt).comp_hasDerivAt
          p.1 hc
    have hdR : HasDerivAt (fun u : ℝ ↦ f (u, p.2) / ε) (fderiv ℝ f p (1, 0) / ε) p.1 := by
      have hdf : HasDerivAt (fun u : ℝ ↦ f (u, p.2)) (fderiv ℝ f p (1, 0)) p.1 := by
        simpa [Function.comp_def] using hf_d.hasFDerivAt.comp_hasDerivAt p.1 hc
      exact hdf.div_const ε
    exact hdL.unique hdR
  have h2 : (fderiv ℝ V_ε p (0, 1)).2 = fderiv ℝ g p (0, 1) := by
    have hc : HasDerivAt (fun v : ℝ ↦ (p.1, v)) (0, 1) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2)
    have hdL : HasDerivAt (fun v : ℝ ↦ g (p.1, v)) (fderiv ℝ V_ε p (0, 1)).2 p.2 := by
      simpa [Function.comp_def, V_ε] using
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp p hV_d.hasFDerivAt).comp_hasDerivAt
          p.2 hc
    have hdR : HasDerivAt (fun v : ℝ ↦ g (p.1, v)) (fderiv ℝ g p (0, 1)) p.2 := by
      simpa [Function.comp_def] using hg_d.hasFDerivAt.comp_hasDerivAt p.2 hc
    exact hdL.unique hdR
  rw [planarDiv_def, hev.fderiv_eq, h1, h2]

private lemma sol_derivs_open {ε : ℝ} {f g : ℝ × ℝ → ℝ} {U_ext : Set (ℝ × ℝ)}
    {Vtilde : ℝ × ℝ → ℝ × ℝ} {L : ℝ≥0} (hLip : LipschitzWith L Vtilde)
    (hV_eq : ∀ p ∈ U_ext, Vtilde p = (f p / ε, g p)) {p₀ : ℝ × ℝ} {s : ℝ}
    (hmem : globalSolution Vtilde hLip p₀ s ∈ U_ext) :
    HasDerivAt (fun r ↦ (globalSolution Vtilde hLip p₀ r).1)
      (f (globalSolution Vtilde hLip p₀ s) / ε) s ∧
    HasDerivAt (fun r ↦ (globalSolution Vtilde hLip p₀ r).2)
      (g (globalSolution Vtilde hLip p₀ s)) s := by
  have hV := hV_eq _ hmem
  have hd := hasDerivAt_globalSolution Vtilde hLip p₀ s
  exact ⟨by simpa [Function.comp_def, hV] using
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hd,
    by simpa [Function.comp_def, hV] using
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hd⟩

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
          u tStar ≤ c := fun hc hlt ↦
        le_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio tStar)))
          (by filter_upwards [Ioo_mem_nhdsLT htStar_Ioc.1] with s hs using (hlt s hs).le)
      have hge : ∀ {u : ℝ → ℝ} {c : ℝ}, ContinuousAt u tStar → (∀ s ∈ Ioo 0 tStar, c < u s) →
          c ≤ u tStar := fun hc hgt ↦
        ge_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio tStar)))
          (by filter_upwards [Ioo_mem_nhdsLT htStar_Ioc.1] with s hs using (hgt s hs).le)
      have hx1 := hge hz.fst.continuousAt fun s hs ↦ (hin s hs).1.1
      have hx2 := hle hz.fst.continuousAt fun s hs ↦ (hin s hs).1.2
      exact ⟨⟨hx1, hx2⟩,
        hle ((hψ₁ (z tStar) ⟨hx1, hx2⟩).comp hz.continuousAt) fun s hs ↦ (hin s hs).2.1,
        hge ((hψ₂ (z tStar) ⟨hx1, hx2⟩).comp hz.continuousAt) fun s hs ↦ (hin s hs).2.2⟩
    · exact ⟨Ioo_subset_Icc_self (hin t ⟨hgt, hlt⟩).1, (hin t ⟨hgt, hlt⟩).2.1.le,
        (hin t ⟨hgt, hlt⟩).2.2.le⟩

private lemma q_c3_interior_derivs {q : ℝ → ℝ} {a b : ℝ} (hq : ContDiffOn ℝ 3 q (Icc a b)) :
    (∀ u ∈ Ioo a b, DifferentiableAt ℝ q u) ∧
    ContDiffOn ℝ 2 (deriv q) (Ioo a b) ∧
    (∀ u ∈ Ioo a b, DifferentiableAt ℝ (deriv q) u) ∧
    (∀ u ∈ Ioo a b, iteratedDeriv 2 q u = deriv (deriv q) u) := by
  have hq_I : ContDiffOn ℝ 3 q (Ioo a b) := hq.mono Ioo_subset_Icc_self
  have hdiff_q : ∀ u ∈ Ioo a b, DifferentiableAt ℝ q u := fun u hu ↦
    (hq_I.contDiffAt (isOpen_Ioo.mem_nhds hu)).differentiableAt (by norm_num)
  have hfd_c2 : ContDiffOn ℝ 2 (fun u ↦ fderiv ℝ q u 1) (Ioo a b) :=
    ContDiffOn.clm_apply
      (fun u hu ↦ ((hq_I.contDiffAt (isOpen_Ioo.mem_nhds hu)).fderiv_right (m := 2)
        (by norm_num)).contDiffWithinAt)
      contDiffOn_const
  have hfd_eq : ∀ u ∈ Ioo a b, fderiv ℝ q u 1 = deriv q u := fun u hu ↦ by
    rw [(hdiff_q u hu).hasDerivAt.hasFDerivAt.fderiv]; simp
  have hdq_c2 : ContDiffOn ℝ 2 (deriv q) (Ioo a b) :=
    hfd_c2.congr fun u hu ↦ (hfd_eq u hu).symm
  have hdiff_dq : ∀ u ∈ Ioo a b, DifferentiableAt ℝ (deriv q) u := fun u hu ↦
    (hdq_c2.contDiffAt (isOpen_Ioo.mem_nhds hu)).differentiableAt (by norm_num)
  exact ⟨hdiff_q, hdq_c2, hdiff_dq, fun u _ ↦ by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ', iteratedDeriv_one]⟩

private lemma f_above_of_tube {f : ℝ × ℝ → ℝ} {q : ℝ → ℝ} {R : Set (ℝ × ℝ)}
    {a b δ₀ m_Y M_Y : ℝ} (hR : IsOpen R) (hf_c1 : ContDiffOn ℝ 1 f R)
    (hN₀_sub : {p : ℝ × ℝ | p.1 ∈ Icc a b ∧ |p.2 - q p.1| ≤ δ₀} ⊆ R)
    (hf_null : ∀ u ∈ Icc a b, f (u, q u) = 0)
    (hfy : ∀ p ∈ {p : ℝ × ℝ | p.1 ∈ Icc a b ∧ |p.2 - q p.1| ≤ δ₀},
      -M_Y ≤ fderiv ℝ f p (0, 1) ∧ fderiv ℝ f p (0, 1) ≤ -m_Y) :
    ∀ u ∈ Icc a b, ∀ v, q u ≤ v → v - q u ≤ δ₀ →
      -M_Y * (v - q u) ≤ f (u, v) ∧ f (u, v) ≤ -m_Y * (v - q u) := by
  have hd_v : ∀ u ∈ Icc a b, ∀ w, |w - q u| ≤ δ₀ →
      HasDerivAt (fun t ↦ f (u, t)) (fderiv ℝ f (u, w) (0, 1)) w := fun u hu w hw ↦ by
    have hdiff : DifferentiableAt ℝ f (u, w) :=
      (hf_c1.contDiffAt (x := (u, w)) (hR.mem_nhds (hN₀_sub ⟨hu, hw⟩))).differentiableAt (by simp)
    simpa [Function.comp_def] using
      hdiff.hasFDerivAt.comp_hasDerivAt w ((hasDerivAt_const w u).prodMk (hasDerivAt_id' w))
  intro u hu v hge hle
  have hmem : ∀ w ∈ Icc (q u) v, |w - q u| ≤ δ₀ := fun w hw ↦ by
    rw [abs_of_nonneg (sub_nonneg.mpr hw.1)]; linarith only [hw.2, hle]
  have hc : ContinuousOn (fun t ↦ f (u, t)) (Icc (q u) v) :=
    fun w hw ↦ (hd_v u hu w (hmem w hw)).continuousAt.continuousWithinAt
  have hhi := drift_le (M := -m_Y) hge hc fun w hw ↦
    ⟨hd_v u hu w (hmem w (Ioo_subset_Icc_self hw)),
     (hfy (u, w) ⟨hu, hmem w (Ioo_subset_Icc_self hw)⟩).2⟩
  have hlo := drift_ge (m := -M_Y) hge hc fun w hw ↦
    ⟨hd_v u hu w (hmem w (Ioo_subset_Icc_self hw)),
     (hfy (u, w) ⟨hu, hmem w (Ioo_subset_Icc_self hw)⟩).1⟩
  rw [hf_null u hu, zero_add] at hhi hlo
  exact ⟨hlo, hhi⟩

/-! ## 2. Nullcline Derivative Relations and Fold Slope Coercivity -/

/-- **Horizontal derivative Lipschitz bound and nullcline slope identity**: on the compact tube
$N_0 = \{(u, v) \in [a, b] \times \mathbb{R} : |v - q(u)| \le \delta_0\}$, $\partial_u f$ is
vertically Lipschitz relative to $v = q(u)$, and $\partial_u f(u, q(u)) = -\partial_v f(u, q(u))
q'(u)$ at differentiable interior points. -/
theorem fu_lip_and_nullcline_on_tube {f : ℝ × ℝ → ℝ} {q : ℝ → ℝ} {R : Set (ℝ × ℝ)}
    {a b δ₀ : ℝ} (hδ₀ : 0 ≤ δ₀) (hR : IsOpen R) (hf_c2 : ContDiffOn ℝ 2 f R)
    (hq_cont : ContinuousOn q (Icc a b))
    (hN₀_sub : {p : ℝ × ℝ | p.1 ∈ Icc a b ∧ |p.2 - q p.1| ≤ δ₀} ⊆ R)
    (hf_null : ∀ u ∈ Icc a b, f (u, q u) = 0) :
    (∃ L_Fu > 0, ∀ u ∈ Icc a b, ∀ v, |v - q u| ≤ δ₀ →
      |fderiv ℝ f (u, v) (1, 0) - fderiv ℝ f (u, q u) (1, 0)| ≤ L_Fu * |v - q u|) ∧
    (∀ u ∈ Ioo a b, DifferentiableAt ℝ q u →
      fderiv ℝ f (u, q u) (1, 0) = -fderiv ℝ f (u, q u) (0, 1) * deriv q u) := by
  have hf_c1 : ContDiffOn ℝ 1 f R := hf_c2.of_le (by norm_num)
  have hfu_c1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ fderiv ℝ f p (1, 0)) R :=
    ContDiffOn.clm_apply
      (fun p hp ↦ ((hf_c2.contDiffAt (hR.mem_nhds hp)).fderiv_right (m := 1)
        (by norm_num)).contDiffWithinAt)
      contDiffOn_const
  obtain ⟨L_Fu, hL_pos, hbd⟩ := compact_abs_bound (isCompact_nullclineTube hq_cont)
    ((fderiv_apply_contOn hR hfu_c1 (0, 1)).mono hN₀_sub)
  refine ⟨⟨L_Fu, hL_pos, fun u hu v hv ↦ ?_⟩, fun u hu hq_diff ↦ ?_⟩
  · have hd_v : ∀ w, |w - q u| ≤ δ₀ →
        HasDerivAt (fun t ↦ fderiv ℝ f (u, t) (1, 0))
          (fderiv ℝ (fun p ↦ fderiv ℝ f p (1, 0)) (u, w) (0, 1)) w := fun w hw ↦ by
      have hd : DifferentiableAt ℝ (fun p ↦ fderiv ℝ f p (1, 0)) (u, w) :=
        (hfu_c1.contDiffAt (x := (u, w))
          (hR.mem_nhds (hN₀_sub ⟨hu, hw⟩))).differentiableAt (by simp)
      simpa [Function.comp_def] using
        hd.hasFDerivAt.comp_hasDerivAt w ((hasDerivAt_const w u).prodMk (hasDerivAt_id' w))
    rcases le_total (q u) v with hge | hle
    · have hmem : ∀ w ∈ Icc (q u) v, |w - q u| ≤ δ₀ := fun w hw ↦ by
        rw [abs_of_nonneg (sub_nonneg.mpr hw.1)]
        rw [abs_of_nonneg (sub_nonneg.mpr hge)] at hv
        linarith only [hw.2, hv]
      have hc : ContinuousOn (fun t ↦ fderiv ℝ f (u, t) (1, 0)) (Icc (q u) v) :=
        fun w hw ↦ (hd_v w (hmem w hw)).continuousAt.continuousWithinAt
      have hhi := drift_le (M := L_Fu) hge hc fun w hw ↦
        ⟨hd_v w (hmem w (Ioo_subset_Icc_self hw)),
         (abs_le.mp (hbd (u, w) ⟨hu, hmem w (Ioo_subset_Icc_self hw)⟩)).2⟩
      have hlo := drift_ge (m := -L_Fu) hge hc fun w hw ↦
        ⟨hd_v w (hmem w (Ioo_subset_Icc_self hw)),
         (abs_le.mp (hbd (u, w) ⟨hu, hmem w (Ioo_subset_Icc_self hw)⟩)).1⟩
      rw [abs_of_nonneg (sub_nonneg.mpr hge)]
      exact abs_le.mpr ⟨by linarith only [hlo], by linarith only [hhi]⟩
    · have hmem : ∀ w ∈ Icc v (q u), |w - q u| ≤ δ₀ := fun w hw ↦ by
        rw [abs_of_nonpos (sub_nonpos.mpr hw.2)]
        rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hv
        linarith only [hw.1, hv]
      have hc : ContinuousOn (fun t ↦ fderiv ℝ f (u, t) (1, 0)) (Icc v (q u)) :=
        fun w hw ↦ (hd_v w (hmem w hw)).continuousAt.continuousWithinAt
      have hhi := drift_le (M := L_Fu) hle hc fun w hw ↦
        ⟨hd_v w (hmem w (Ioo_subset_Icc_self hw)),
         (abs_le.mp (hbd (u, w) ⟨hu, hmem w (Ioo_subset_Icc_self hw)⟩)).2⟩
      have hlo := drift_ge (m := -L_Fu) hle hc fun w hw ↦
        ⟨hd_v w (hmem w (Ioo_subset_Icc_self hw)),
         (abs_le.mp (hbd (u, w) ⟨hu, hmem w (Ioo_subset_Icc_self hw)⟩)).1⟩
      rw [abs_of_nonpos (sub_nonpos.mpr hle)]
      exact abs_le.mpr ⟨by linarith only [hhi], by linarith only [hlo]⟩
  · have hp_R : (u, q u) ∈ R := hN₀_sub ⟨Ioo_subset_Icc_self hu, by simp [hδ₀]⟩
    have hf_d : DifferentiableAt ℝ f (u, q u) :=
      (hf_c1.contDiffAt (hR.mem_nhds hp_R)).differentiableAt (by simp)
    have hcurve : HasDerivAt (fun s ↦ (s, q s)) (1, deriv q u) u :=
      (hasDerivAt_id' u).prodMk hq_diff.hasDerivAt
    have hd1 : HasDerivAt (fun s ↦ f (s, q s)) (fderiv ℝ f (u, q u) (1, deriv q u)) u := by
      simpa [Function.comp_def] using hf_d.hasFDerivAt.comp_hasDerivAt u hcurve
    have hd0 : HasDerivAt (fun s ↦ f (s, q s)) 0 u :=
      (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Icc_mem_nhds hu.1 hu.2) hf_null)
    have hzero : fderiv ℝ f (u, q u) (1, deriv q u) = 0 := hd1.unique hd0
    have hdecomp : ((1 : ℝ), deriv q u) = ((1 : ℝ), (0 : ℝ)) + deriv q u • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hdecomp, map_add, map_smul, smul_eq_mul] at hzero
    linarith only [hzero]

/-- **Linear slope coercivity near a generic quadratic fold**: if $q \in C^3([u_f - \delta_0,
u_{\mathrm{land}} + \delta_0])$ satisfies $q'(u_f) = 0$, $q''(u_f) < 0$, and $q' < 0$ on
$(u_f, u_{\mathrm{land}} + \delta_0]$, then $c_1(u - u_f) \le -q'(u) \le C_1(u - u_f)$ holds on
$[u_f, u_{\mathrm{land}} + \delta_0/2]$ for some $0 < c_1 \le C_1$. -/
theorem right_fold_slope_bounds {q : ℝ → ℝ} {u_f u_land δ₀ : ℝ}
    (hu_f_land : u_f < u_land) (hδ₀ : 0 < δ₀)
    (hq_c3 : ContDiffOn ℝ 3 q (Icc (u_f - δ₀) (u_land + δ₀)))
    (hq'_uf : deriv q u_f = 0) (hq''_uf : iteratedDeriv 2 q u_f < 0)
    (hq'_neg : ∀ u ∈ Ioc u_f (u_land + δ₀), deriv q u < 0) :
    ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ c₁ ≤ C₁ ∧
      ∀ u ∈ Icc u_f (u_land + δ₀ / 2),
        c₁ * (u - u_f) ≤ -deriv q u ∧ -deriv q u ≤ C₁ * (u - u_f) := by
  obtain ⟨_, hdq_c2, hdiff_dq, hiter2⟩ := q_c3_interior_derivs hq_c3
  have huf_Ioo : u_f ∈ Ioo (u_f - δ₀) (u_land + δ₀) :=
    ⟨by linarith only [hδ₀], by linarith only [hu_f_land, hδ₀]⟩
  have hddq_neg : deriv (deriv q) u_f < 0 := hiter2 u_f huf_Ioo ▸ hq''_uf
  let dq_quot : ℝ → ℝ := fun u ↦ if u = u_f then -deriv (deriv q) u_f else -deriv q u / (u - u_f)
  have hsub_Ioo : Icc u_f (u_land + δ₀ / 2) ⊆ Ioo (u_f - δ₀) (u_land + δ₀) :=
    fun u hu ↦ ⟨by linarith only [hu.1, hδ₀], by linarith only [hu.2, hδ₀]⟩
  have hdq_cont : ContinuousOn dq_quot (Icc u_f (u_land + δ₀ / 2)) := fun u hu ↦ by
    by_cases huf : u = u_f
    · subst huf
      have hslope := Metric.tendsto_nhdsWithin_nhds.mp
        (hasDerivAt_iff_tendsto_slope.mp (hdiff_dq u huf_Ioo).hasDerivAt.neg)
      rw [ContinuousWithinAt, show dq_quot u = -deriv (deriv q) u by simp [dq_quot],
        Metric.tendsto_nhdsWithin_nhds]
      intro ε hε; obtain ⟨r, hr_pos, hr⟩ := hslope ε hε
      refine ⟨r, hr_pos, fun t _ hdist ↦ ?_⟩
      by_cases ht : t = u
      · subst ht; simp [dq_quot, hε]
      · have heq : dq_quot t = slope (fun s ↦ -deriv q s) u t := by
          simp only [dq_quot, ht, ↓reduceIte, slope_def_field, hq'_uf, neg_zero, sub_zero]
        rw [heq]; exact hr ht hdist
    · have hc : ContinuousAt (fun t ↦ -deriv q t / (t - u_f)) u :=
        ((hdq_c2.continuousOn.continuousAt (isOpen_Ioo.mem_nhds (hsub_Ioo hu))).neg).div
          (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr huf)
      exact (hc.congr (Filter.eventually_of_mem (isOpen_ne.mem_nhds huf) fun t ht ↦ by
        dsimp only [dq_quot]
        exact (ite_eq_right_iff.mpr fun h' ↦ absurd h' ht).symm)).continuousWithinAt
  obtain ⟨c₁, C₁, hc₁, hC₁, hbds⟩ := compact_pos_bounds isCompact_Icc
    ⟨u_f, ⟨le_rfl, by linarith only [hu_f_land, hδ₀]⟩⟩ hdq_cont fun u hu ↦ by
      by_cases huf : u = u_f
      · simp only [dq_quot, huf, ↓reduceIte]; exact neg_pos.mpr hddq_neg
      · simp only [dq_quot, huf, ↓reduceIte]
        have hgt : u_f < u := lt_of_le_of_ne hu.1 (Ne.symm huf)
        exact div_pos (neg_pos.mpr (hq'_neg u ⟨hgt, by linarith only [hu.2, hδ₀]⟩))
          (sub_pos.mpr hgt)
  refine ⟨c₁, C₁, hc₁, hC₁, fun u hu ↦ ?_⟩
  by_cases huf : u = u_f
  · subst huf; simp [hq'_uf]
  · have hpos : 0 < u - u_f := sub_pos.mpr (lt_of_le_of_ne hu.1 (Ne.symm huf))
    have hb := hbds u hu; simp only [dq_quot, huf, ↓reduceIte] at hb
    exact ⟨(le_div_iff₀ hpos).mp hb.1, (div_le_iff₀ hpos).mp hb.2⟩

/-! ## 3. Right-Branch Rational Trapping Channel -/

private lemma right_channel_inward_pos {m_Y M_G c₁ A ε u_f ut dq fval gval : ℝ}
    (hm_y : 0 < m_Y) (hMg : 0 < M_G) (hc₁ : 0 < c₁) (hA : 0 < A)
    (hA_lin : 4 * M_G / (c₁ * m_Y) < A) (hA_quad : Real.sqrt (8 * M_G / m_Y) < A)
    (hε : 0 < ε) (hut : u_f ≤ ut)
    (hfe_ge : m_Y * A / (ut - u_f + ε ^ ((1 : ℝ) / 3)) ≤ -fval / ε)
    (hdq : c₁ * (ut - u_f) ≤ -dq) (hg_le : gval ≤ M_G) :
    0 < (-A * ε / (ut - u_f + ε ^ ((1 : ℝ) / 3)) ^ 2 + dq) * (fval / ε) - gval := by
  set D := ut - u_f + ε ^ ((1 : ℝ) / 3)
  have h13 : 0 < ε ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hε _
  have hD : 0 < D := by dsimp [D]; linarith only [hut, h13]
  have hrewrite : (-A * ε / D ^ 2 + dq) * (fval / ε) =
      (A * ε / D ^ 2 - dq) * (-fval / ε) := by ring
  rw [hrewrite]
  have hprod : (A * ε / D ^ 2 + c₁ * (ut - u_f)) * (m_Y * A / D) ≤
      (A * ε / D ^ 2 - dq) * (-fval / ε) :=
    mul_le_mul (by linarith only [hdq]) hfe_ge (by positivity)
      (by linarith [show 0 ≤ A * ε / D ^ 2 by positivity,
        mul_nonneg hc₁.le (sub_nonneg.mpr hut)])
  have hsplit : (A * ε / D ^ 2 + c₁ * (ut - u_f)) * (m_Y * A / D) =
      m_Y * A ^ 2 * (ε / D ^ 3) + c₁ * m_Y * A * ((ut - u_f) / D) := by field_simp [hD.ne']
  rcases le_total (ε ^ ((1 : ℝ) / 3)) (ut - u_f) with hA' | hB'
  · have hfrac : (1 : ℝ) / 2 ≤ (ut - u_f) / D := by
      rw [div_le_div_iff₀ two_pos hD]; dsimp [D]; linarith only [hA']
    have hA1 : 4 * M_G < c₁ * m_Y * A := by
      linarith [(div_lt_iff₀ (mul_pos hc₁ hm_y)).mp hA_lin]
    have hlin : 2 * M_G < c₁ * m_Y * A * ((ut - u_f) / D) := by
      nlinarith [mul_pos (mul_pos hc₁ hm_y) hA]
    have hq_nn : 0 ≤ m_Y * A ^ 2 * (ε / D ^ 3) := by positivity
    linarith only [hprod, hsplit, hlin, hq_nn, hg_le, hMg]
  · have hD3 : D ^ 3 ≤ 8 * ε :=
      (pow_le_pow_left₀ hD.le (by dsimp [D]; linarith only [hB'] :
        D ≤ 2 * ε ^ ((1 : ℝ) / 3)) 3).trans_eq (by
          rw [mul_pow, ← Real.rpow_natCast (ε ^ ((1 : ℝ) / 3)) 3, ← Real.rpow_mul hε.le]
          norm_num)
    have hfrac : (1 : ℝ) / 8 ≤ ε / D ^ 3 := by
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 8) (pow_pos hD 3)]; linarith only [hD3]
    have hA2 : 8 * M_G / m_Y < A ^ 2 := by
      have hsq := Real.mul_self_sqrt (div_nonneg (by positivity : 0 ≤ 8 * M_G) hm_y.le)
      linarith [mul_self_lt_mul_self (Real.sqrt_nonneg _) hA_quad, show A * A = A ^ 2 by ring]
    have h1 : 8 * M_G < m_Y * A ^ 2 := by
      rw [mul_comm m_Y (A ^ 2)]; exact (div_lt_iff₀ hm_y).mp hA2
    have hquad : M_G < m_Y * A ^ 2 * (ε / D ^ 3) := by
      nlinarith [mul_pos hm_y (sq_pos_of_pos hA)]
    have hl_nn : 0 ≤ c₁ * m_Y * A * ((ut - u_f) / D) :=
      mul_nonneg (by positivity) (div_nonneg (sub_nonneg.mpr hut) hD.le)
    linarith only [hprod, hsplit, hquad, hl_nn, hg_le]

/-- **Right-branch rational trapping channel up to the fold**: any trajectory starting in
$0 \le y_s - q(u_s) < A \varepsilon / (u_s - u_f + \varepsilon^{1/3})$ with $u_s \in [u_f,
u_{\mathrm{land}} + \delta_0/2]$ moves monotonically leftward and upward inside the rational
channel until hitting $u = u_f$ in bounded slow time. -/
theorem rightChannel_trapping_to_fold {f g : ℝ × ℝ → ℝ} {q : ℝ → ℝ} {R U_ext : Set (ℝ × ℝ)}
    {u_f u_land δ₀ m_Y M_Y m_G M_G c₁ C₁ ε u_s y_s : ℝ}
    {Vtilde : ℝ × ℝ → ℝ × ℝ} {L : ℝ≥0} (hLip : LipschitzWith L Vtilde)
    (hδ₀ : 0 < δ₀) (hm_y : 0 < m_Y) (hm_g : 0 < m_G) (hMg_ge : m_G ≤ M_G) (hc₁ : 0 < c₁)
    (hR_open : IsOpen R) (hf_c1 : ContDiffOn ℝ 1 f R)
    (hN₀_U : {p : ℝ × ℝ | p.1 ∈ Icc (u_f - δ₀) (u_land + δ₀) ∧ |p.2 - q p.1| ≤ δ₀} ⊆ U_ext)
    (hU_R : U_ext ⊆ R)
    (hV_eq : ∀ p ∈ U_ext, Vtilde p = (f p / ε, g p))
    (hq_diff : ∀ u ∈ Ioo (u_f - δ₀) (u_land + δ₀), DifferentiableAt ℝ q u)
    (hf_null : ∀ u ∈ Icc (u_f - δ₀) (u_land + δ₀), f (u, q u) = 0)
    (hfy : ∀ p ∈ {p : ℝ × ℝ | p.1 ∈ Icc (u_f - δ₀) (u_land + δ₀) ∧ |p.2 - q p.1| ≤ δ₀},
      -M_Y ≤ fderiv ℝ f p (0, 1) ∧ fderiv ℝ f p (0, 1) ≤ -m_Y)
    (hgb : ∀ p ∈ {p : ℝ × ℝ | p.1 ∈ Icc (u_f - δ₀) (u_land + δ₀) ∧ |p.2 - q p.1| ≤ δ₀},
      m_G ≤ g p ∧ g p ≤ M_G)
    (hdq : ∀ u ∈ Icc u_f (u_land + δ₀ / 2),
      c₁ * (u - u_f) ≤ -deriv q u ∧ -deriv q u ≤ C₁ * (u - u_f))
    (hε : 0 < ε)
    (hε_rad : max (4 * M_G / (c₁ * m_Y) + 1) (Real.sqrt (8 * M_G / m_Y) + 1) *
      ε ^ ((2 : ℝ) / 3) ≤ δ₀ / 2)
    (hu_s : u_s ∈ Icc u_f (u_land + δ₀ / 2)) (hw0_nn : 0 ≤ y_s - q u_s)
    (hw0_lt : y_s - q u_s <
      max (4 * M_G / (c₁ * m_Y) + 1) (Real.sqrt (8 * M_G / m_Y) + 1) * ε /
        (u_s - u_f + ε ^ ((1 : ℝ) / 3))) :
    let A := max (4 * M_G / (c₁ * m_Y) + 1) (Real.sqrt (8 * M_G / m_Y) + 1)
    let z := globalSolution Vtilde hLip (u_s, y_s)
    ∃ t_M ≥ 0, t_M ≤ (q u_f - q u_s + A * ε ^ ((2 : ℝ) / 3)) / m_G ∧ (z t_M).1 = u_f ∧
      (∀ t ∈ Icc 0 t_M,
        (z t).1 ∈ Icc u_f u_s ∧ 0 ≤ (z t).2 - q (z t).1 ∧
        (z t).2 - q (z t).1 < A * ε / ((z t).1 - u_f + ε ^ ((1 : ℝ) / 3))) ∧
      (∀ t ∈ Ioc 0 t_M, 0 < (z t).2 - q (z t).1) ∧
      StrictAntiOn (fun t ↦ (z t).1) (Icc 0 t_M) ∧
      StrictMonoOn (fun t ↦ (z t).2) (Icc 0 t_M) := by
  intro A z
  have hMg : 0 < M_G := lt_of_lt_of_le hm_g hMg_ge
  have hA : 0 < A := lt_of_lt_of_le (add_pos (by positivity) one_pos) (le_max_left _ _)
  have hA_lin : 4 * M_G / (c₁ * m_Y) < A := lt_of_lt_of_le (lt_add_one _) (le_max_left _ _)
  have hA_quad : Real.sqrt (8 * M_G / m_Y) < A := lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
  have hN₀_R := hN₀_U.trans hU_R
  have hf_above := f_above_of_tube hR_open hf_c1 hN₀_R hf_null hfy
  have hr_eq : ∀ u, A * ε / (u - u_f + ε ^ ((1 : ℝ) / 3)) = channelRadius A ε (-u_f) (-u) :=
    fun u ↦ by rw [channelRadius_apply, show -u_f - -u = u - u_f by ring]
  have hsub_Ioo : Icc (u_f - δ₀ / 2) (u_land + δ₀ / 2) ⊆ Ioo (u_f - δ₀) (u_land + δ₀) :=
    fun u hu ↦ ⟨by linarith only [hu.1, hδ₀], by linarith only [hu.2, hδ₀]⟩
  have hq_anti : AntitoneOn q (Icc u_f (u_land + δ₀ / 2)) :=
    antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun u hu ↦
        (hq_diff u (hsub_Ioo ⟨by linarith only [hu.1, hδ₀], hu.2⟩)).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hq_diff u (hsub_Ioo ⟨by linarith only [(interior_subset hu).1, hδ₀],
        (interior_subset hu).2⟩)).differentiableWithinAt)
      (fun u hu ↦ by
        rw [interior_Icc] at hu
        nlinarith [(hdq u (Ioo_subset_Icc_self hu)).1, hu.1])
  rcases hu_s.1.eq_or_lt with huf_eq | hus_gt
  · subst huf_eq
    refine ⟨0, le_rfl, div_nonneg (by simp only [sub_self, zero_add]; positivity) hm_g.le,
      by simp [z, globalSolution_zero], fun t ht ↦ ?_,
      fun t ht ↦ by linarith only [ht.1, ht.2],
      fun a ha b hb hab ↦ by linarith only [ha.1, ha.2, hb.1, hb.2, hab],
      fun a ha b hb hab ↦ by linarith only [ha.1, ha.2, hb.1, hb.2, hab]⟩
    obtain rfl : t = 0 := le_antisymm ht.2 ht.1
    simpa only [z, globalSolution_zero] using ⟨⟨le_rfl, le_rfl⟩, hw0_nn, hw0_lt⟩
  · set T_max : ℝ := (q u_f - q u_s + A * ε ^ ((2 : ℝ) / 3)) / m_G + 1
    have hT_pos : 0 < T_max := by
      have hq_ge : q u_s ≤ q u_f := hq_anti ⟨le_rfl, hu_s.1.trans hu_s.2⟩ hu_s hus_gt.le
      have := mul_pos hA (Real.rpow_pos_of_pos hε ((2 : ℝ) / 3))
      linarith [div_nonneg (by linarith : 0 ≤ q u_f - q u_s + A * ε ^ ((2 : ℝ) / 3)) hm_g.le]
    have hz_cont : Continuous z := continuous_globalSolution_apply Vtilde hLip (u_s, y_s)
    have h0x : (z 0).1 ∈ Ioo u_f (u_land + 3 * δ₀ / 4) := by
      simp only [z, globalSolution_zero]
      exact ⟨hus_gt, by linarith only [hu_s.2, hδ₀]⟩
    have hsub_ext : Icc u_f (u_land + 3 * δ₀ / 4) ⊆ Ioo (u_f - δ₀) (u_land + δ₀) :=
      fun u hu ↦ ⟨by linarith only [hu.1, hδ₀], by linarith only [hu.2, hδ₀]⟩
    have hw0_rad_le : y_s - q u_s < δ₀ := by
      have h1 := channelRadius_le hA hε (show -u_s ≤ -u_f by linarith only [hus_gt])
      rw [← hr_eq u_s] at h1
      linarith only [hw0_lt, h1, hε_rad, hδ₀]
    obtain ⟨tStar, htStar_Ioc, _, hbox_on, htStar_exit⟩ := box_exit_on_Icc
      (ψ₁ := fun p : ℝ × ℝ ↦ |p.2 - q p.1|) (ψ₂ := fun _ ↦ (1 : ℝ)) (r := δ₀) hT_pos hz_cont
      (fun p hp ↦ (continuousAt_snd.sub
        ((hq_diff p.1 (hsub_ext hp)).continuousAt.comp continuousAt_fst)).abs)
      (fun _ _ ↦ continuousAt_const) (Ioo_subset_Icc_self h0x)
      (by simp only [z, globalSolution_zero]; rwa [abs_of_nonneg hw0_nn])
      one_pos (nhdsWithin_le_nhds (hz_cont.fst.continuousAt (isOpen_Ioo.mem_nhds h0x)))
    have hN₀_on : ∀ t ∈ Icc 0 tStar,
        z t ∈ {p : ℝ × ℝ | p.1 ∈ Icc (u_f - δ₀) (u_land + δ₀) ∧ |p.2 - q p.1| ≤ δ₀} :=
      fun t ht ↦ ⟨Ioo_subset_Icc_self (hsub_ext (hbox_on t ht).1), (hbox_on t ht).2.1⟩
    have hdx_on : ∀ t ∈ Icc 0 tStar, HasDerivAt (fun s ↦ (z s).1) (f (z t) / ε) t :=
      fun t ht ↦ (sol_derivs_open hLip hV_eq (hN₀_U (hN₀_on t ht))).1
    have hdy_on : ∀ t ∈ Icc 0 tStar, HasDerivAt (fun s ↦ (z s).2) (g (z t)) t :=
      fun t ht ↦ (sol_derivs_open hLip hV_eq (hN₀_U (hN₀_on t ht))).2
    let w : ℝ → ℝ := fun t ↦ (z t).2 - q (z t).1
    let w' : ℝ → ℝ := fun t ↦ g (z t) - deriv q (z t).1 * (f (z t) / ε)
    have hw_deriv : ∀ t ∈ Icc 0 tStar, HasDerivAt w (w' t) t := fun t ht ↦
      (hdy_on t ht).sub
        ((hq_diff (z t).1 (hsub_ext (hbox_on t ht).1)).hasDerivAt.comp t (hdx_on t ht))
    have hw_pos : ∀ t ∈ Ioc 0 tStar, 0 < w t :=
      stay_above_barrier_of_strict_inward htStar_Ioc.1.le
        (fun t ht ↦ (hw_deriv t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hw_deriv t (Ioc_subset_Icc_self ht)).hasDerivWithinAt)
        (by simpa [w, z, globalSolution_zero] using hw0_nn)
        (fun h0 ↦ by
          have hg0 := (hgb (z 0) (hN₀_on 0 ⟨le_rfl, htStar_Ioc.1.le⟩)).1
          have hf0 : f (z 0) = 0 := by
            have hy : (z 0).2 = q (z 0).1 := by dsimp [w] at h0; linarith only [h0]
            rw [show z 0 = ((z 0).1, q (z 0).1) from Prod.ext rfl hy]
            exact hf_null (z 0).1 (hN₀_on 0 ⟨le_rfl, htStar_Ioc.1.le⟩).1
          exact eventually_gt_right_of_hasDerivAt_pos (hw_deriv 0 ⟨le_rfl, htStar_Ioc.1.le⟩) h0
            (by dsimp [w']; rw [hf0, zero_div, mul_zero, sub_zero]; linarith only [hm_g, hg0]))
        fun t ht hwt ↦ by
          have htI := Ioc_subset_Icc_self ht
          have hf0 : f (z t) = 0 := by
            have hy : (z t).2 = q (z t).1 := by dsimp [w] at hwt; linarith only [hwt]
            rw [show z t = ((z t).1, q (z t).1) from Prod.ext rfl hy]
            exact hf_null (z t).1 (hN₀_on t htI).1
          have hgt := (hgb (z t) (hN₀_on t htI)).1
          dsimp [w']; rw [hf0, zero_div, mul_zero, sub_zero]; linarith only [hm_g, hgt]
    have hu_le_us : ∀ t ∈ Icc 0 tStar, (z t).1 ≤ u_s := fun t ht ↦ by
      have hle := drift_le (M := 0) ht.1 hz_cont.fst.continuousOn fun s hs ↦ by
        have hsI : s ∈ Icc 0 tStar := ⟨hs.1.le, hs.2.le.trans ht.2⟩
        have hws : 0 ≤ w s := (hw_pos s ⟨hs.1, hs.2.le.trans ht.2⟩).le
        have hf_np := (hf_above (z s).1 (hN₀_on s hsI).1 (z s).2
          (by dsimp [w] at hws; linarith only [hws])
          (by linarith only [(abs_le.mp (hbox_on s hsI).2.1).2])).2
        exact ⟨hdx_on s hsI,
          div_nonpos_of_nonpos_of_nonneg (by nlinarith only [hm_y, hws, hf_np]) hε.le⟩
      simpa [z, globalSolution_zero] using hle
    let hh : ℝ → ℝ := fun t ↦ channelRadius A ε (-u_f) (-(z t).1) - w t
    let hh' : ℝ → ℝ := fun t ↦
      (-A * ε / ((z t).1 - u_f + ε ^ ((1 : ℝ) / 3)) ^ 2 + deriv q (z t).1) *
        (f (z t) / ε) - g (z t)
    have hh_deriv : ∀ t ∈ Icc 0 tStar, HasDerivAt hh (hh' t) t := fun t ht ↦ by
      have hd_ch : HasDerivAt (fun s ↦ channelRadius A ε (-u_f) (-(z s).1))
          ((-A * ε / ((z t).1 - u_f + ε ^ ((1 : ℝ) / 3)) ^ 2) * (f (z t) / ε)) t := by
        have h1 := (hasDerivAt_channelRadius (A := A) hε
          (show -(z t).1 ≤ -u_f by linarith only [(hbox_on t ht).1.1])).comp t (hdx_on t ht).neg
        exact h1.congr_deriv (by
          rw [show -u_f - -(z t).1 = (z t).1 - u_f by ring]; ring)
      exact (hd_ch.sub (hw_deriv t ht)).congr_deriv (by dsimp [hh', w']; ring)
    have hh_pos : ∀ t ∈ Icc 0 tStar, 0 < hh t :=
      stay_pos_of_strict_inward htStar_Ioc.1.le
        (fun t ht ↦ (hh_deriv t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hh_deriv t (Ioc_subset_Icc_self ht)).hasDerivWithinAt)
        (by dsimp only [hh, w, z]; rw [globalSolution_zero, ← hr_eq u_s]; exact sub_pos.mpr hw0_lt)
        fun t ht hht ↦ by
          have htI := Ioc_subset_Icc_self ht
          set ut := (z t).1; set vt := (z t).2; set den := ut - u_f + ε ^ ((1 : ℝ) / 3)
          have hut_Icc : ut ∈ Icc u_f (u_land + δ₀ / 2) :=
            ⟨(hbox_on t htI).1.1, (hu_le_us t htI).trans hu_s.2⟩
          have hden : 0 < den := by
            dsimp [den]; linarith [Real.rpow_pos_of_pos hε ((1 : ℝ) / 3), hut_Icc.1]
          have hwt_eq : vt - q ut = A * ε / den := by
            have h1 : vt - q ut = channelRadius A ε (-u_f) (-ut) := by
              dsimp [hh, w] at hht; linarith only [hht]
            rwa [← hr_eq ut] at h1
          have hrad_le : vt - q ut ≤ δ₀ := by
            have h1 := channelRadius_le hA hε (show -ut ≤ -u_f by linarith only [hut_Icc.1])
            rw [← hr_eq ut, ← hwt_eq] at h1
            linarith only [h1, hε_rad, hδ₀]
          have hf_le := (hf_above ut (hN₀_on t htI).1 vt
            (by have : 0 ≤ vt - q ut := by rw [hwt_eq]; positivity
                linarith only [this]) hrad_le).2
          rw [hwt_eq] at hf_le
          dsimp only [ut, vt] at hf_le
          have hfe_ge : m_Y * A / den ≤ -f (z t) / ε := by
            rw [div_le_div_iff₀ hden hε]
            have h2 := (div_le_iff₀ hden).mp
              (by linarith only [hf_le,
                show m_Y * (A * ε / den) = m_Y * A * ε / den by ring] :
                m_Y * A * ε / den ≤ -f (z t))
            linarith only [h2]
          exact right_channel_inward_pos hm_y hMg hc₁ hA hA_lin hA_quad hε hut_Icc.1
            hfe_ge (hdq ut hut_Icc).1 (hgb (z t) (hN₀_on t htI)).2
    have hx_anti : StrictAntiOn (fun t ↦ (z t).1) (Icc 0 tStar) :=
      strictAntiOn_of_deriv_neg (convex_Icc 0 tStar) hz_cont.fst.continuousOn fun t ht ↦ by
        rw [interior_Icc] at ht; have htI := Ioo_subset_Icc_self ht
        rw [(hdx_on t htI).deriv]
        have hwt := hw_pos t ⟨ht.1, ht.2.le⟩
        have hf_le := (hf_above (z t).1 (hN₀_on t htI).1 (z t).2
          (by dsimp [w] at hwt; linarith only [hwt])
          (by linarith only [(abs_le.mp (hbox_on t htI).2.1).2])).2
        exact div_neg_of_neg_of_pos (by nlinarith only [hm_y, hwt, hf_le]) hε
    have hy_mono : StrictMonoOn (fun t ↦ (z t).2) (Icc 0 tStar) :=
      strictMonoOn_of_deriv_pos (convex_Icc 0 tStar) hz_cont.snd.continuousOn fun t ht ↦ by
        rw [interior_Icc] at ht; have htI := Ioo_subset_Icc_self ht
        rw [(hdy_on t htI).deriv]
        exact lt_of_lt_of_le hm_g (hgb (z t) (hN₀_on t htI)).1
    have htM : tStar ∈ Icc 0 tStar := ⟨htStar_Ioc.1.le, le_rfl⟩
    have hy_rise : y_s + m_G * tStar ≤ (z tStar).2 := by
      have hge := drift_ge (m := m_G) htStar_Ioc.1.le hz_cont.snd.continuousOn fun t ht ↦
        ⟨hdy_on t (Ioo_subset_Icc_self ht), (hgb (z t) (hN₀_on t (Ioo_subset_Icc_self ht))).1⟩
      simpa [z, globalSolution_zero] using hge
    have htStar_le : tStar ≤ (q u_f - q u_s + A * ε ^ ((2 : ℝ) / 3)) / m_G := by
      have hut_Icc : (z tStar).1 ∈ Icc u_f (u_land + δ₀ / 2) :=
        ⟨(hbox_on tStar htM).1.1, (hu_le_us tStar htM).trans hu_s.2⟩
      have hq_le := hq_anti ⟨le_rfl, hu_s.1.trans hu_s.2⟩ hut_Icc hut_Icc.1
      have hrad := channelRadius_le hA hε (show -(z tStar).1 ≤ -u_f by linarith only [hut_Icc.1])
      have hht := hh_pos tStar htM
      rw [le_div_iff₀ hm_g]; dsimp [hh, w] at hht
      linarith only [hy_rise, hw0_nn, hq_le, hrad, hht]
    have hxtStar_eq : (z tStar).1 = u_f := by
      have hwt := hw_pos tStar ⟨htStar_Ioc.1, le_rfl⟩
      have hht := hh_pos tStar htM
      have hrad := channelRadius_le hA hε
        (show -(z tStar).1 ≤ -u_f by linarith only [(hbox_on tStar htM).1.1])
      have habs : |(z tStar).2 - q (z tStar).1| < δ₀ := by
        rw [abs_of_pos hwt]; dsimp [hh, w] at hht
        linarith only [hht, hrad, hε_rad, hδ₀]
      refine le_antisymm ?_ (hbox_on tStar htM).1.1
      by_contra! hgt
      exact htStar_exit (by dsimp [T_max]; linarith only [htStar_le])
        ⟨⟨hgt, by linarith only [hu_le_us tStar htM, hu_s.2, hδ₀]⟩, habs, one_pos⟩
    refine ⟨tStar, htStar_Ioc.1.le, htStar_le, hxtStar_eq, fun t ht ↦ ?_, hw_pos, hx_anti, hy_mono⟩
    have hw_nn : 0 ≤ w t := ht.1.eq_or_lt.elim
      (fun e ↦ by rw [← e]; simpa [w, z, globalSolution_zero] using hw0_nn)
      (fun hlt ↦ (hw_pos t ⟨hlt, ht.2⟩).le)
    have hht := hh_pos t ht
    dsimp only [hh, w] at hht
    rw [← hr_eq (z t).1] at hht
    exact ⟨⟨(hbox_on t ht).1.1, hu_le_us t ht⟩, hw_nn, sub_pos.mp hht⟩

end PaperLib.Dynamics

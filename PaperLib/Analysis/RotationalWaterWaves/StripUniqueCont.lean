module

public import PaperLib.Analysis.RotationalWaterWaves.StripFlux

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Unique Continuation and Non-Vanishing Leading Amplitude on the Unit Strip

Proves that any nontrivial Dubreil–Jacotin solitary height solution $h \not\equiv H(\cdot; s)$ in
the supercritical regime $I(s) < 1$ cannot decay faster than $e^{-\lambda_1 q}$ as $q \to +\infty$,
using the strict subsolution and growing supersolution barrier profiles from `PrincipalEigenmode`,
the exact difference elliptic PDE from `StripPositivity`, the interior minimum principle and bottom
Hopf lemma from `StripElliptic`, and the nonnegative top Robin nonlinear flux from `StripFlux`.

## Main declarations

- `WaterWave.not_super_lam_decay_of_ne_laminar`: if $h \not\equiv H(\cdot; s)$ satisfies
  $|h(q, p) - H(p; s)| \le C e^{-\lambda' q}$ for some $\lambda' > \lambda_1$, then `False`.
-/

@[expose] public section

namespace WaterWave

open Filter MeasureTheory Set Topology

section BarrierHelpers

/-- If $f, g \in C^1([0, 1])$ satisfy $f(0) = g(0) = 0$, $f > 0$ on $(0, 1]$, and $f'(0) > 0$,
then $t g \le f$ on $[0, 1]$ for some $t > 0$. -/
private lemma exists_pos_mul_le_of_pos_Ioc_deriv_zero {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc (0 : ℝ) 1)) (hg : ContDiffOn ℝ 1 g (Icc (0 : ℝ) 1))
    (hf0 : f 0 = 0) (hg0 : g 0 = 0) (hf_pos : ∀ p ∈ Ioc (0 : ℝ) 1, 0 < f p)
    (hf'0 : 0 < derivWithin f (Icc (0 : ℝ) 1) 0) :
    ∃ t > 0, ∀ p ∈ Icc (0 : ℝ) 1, t * g p ≤ f p := by
  have hgc : ContinuousOn g (Icc (0 : ℝ) 1) := hg.continuousOn
  have hg'c : ContinuousOn (derivWithin g (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) :=
    hg.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  obtain ⟨Mg0, hMg0⟩ := isCompact_Icc.exists_bound_of_continuousOn hgc
  obtain ⟨Mg1, hMg1⟩ := isCompact_Icc.exists_bound_of_continuousOn hg'c
  let M0 : ℝ := max 1 Mg0
  let M1 : ℝ := max 1 Mg1
  have hM0_pos : 0 < M0 := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hM1_pos : 0 < M1 := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hg_lin : ∀ p ∈ Icc (0 : ℝ) 1, g p ≤ M1 * p := by
    intro p hp
    rcases eq_or_lt_of_le hp.1 with rfl | hp_pos
    · rw [hg0, mul_zero]
    · have hsub : Icc (0 : ℝ) p ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hp.2
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g (derivWithin g (Icc (0 : ℝ) 1))
        hp_pos (hgc.mono hsub) fun τ hτ ↦ by
          have hd :=
            (hg.differentiableOn one_ne_zero τ (hsub (Ioo_subset_Icc_self hτ))).hasDerivWithinAt
          exact hd.hasDerivAt (Icc_mem_nhds hτ.1 (hτ.2.trans_le hp.2))
      rw [hg0, sub_zero, sub_zero, eq_div_iff hp_pos.ne'] at hslope
      have hbd : derivWithin g (Icc (0 : ℝ) 1) ξ ≤ M1 :=
        (le_abs_self _).trans ((hMg1 ξ (hsub (Ioo_subset_Icc_self hξ))).trans (le_max_right _ _))
      have hmul := mul_le_mul_of_nonneg_right hbd hp_pos.le
      linarith
  have hdf0 : HasDerivWithinAt f (derivWithin f (Icc (0 : ℝ) 1) 0) (Icc (0 : ℝ) 1) 0 :=
    (hf.differentiableOn one_ne_zero 0 (left_mem_Icc.mpr zero_le_one)).hasDerivWithinAt
  have hslope_tend := hasDerivWithinAt_iff_tendsto_slope.mp hdf0
  rw [Metric.tendsto_nhdsWithin_nhds] at hslope_tend
  obtain ⟨r, hr_pos, hr⟩ := hslope_tend (derivWithin f (Icc (0 : ℝ) 1) 0 / 2) (by linarith)
  let δ : ℝ := min (r / 2) 1
  have hδ_pos : 0 < δ := lt_min (by positivity) zero_lt_one
  have hδ_le1 : δ ≤ 1 := min_le_right _ _
  have hf_near : ∀ p ∈ Ioc (0 : ℝ) δ,
      (derivWithin f (Icc (0 : ℝ) 1) 0 / 2) * p ≤ f p := by
    intro p hp
    have hp_mem : p ∈ Icc (0 : ℝ) 1 \ {0} := ⟨⟨hp.1.le, hp.2.trans hδ_le1⟩, hp.1.ne'⟩
    have hdist : dist p 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hp.1]
      linarith [hp.2, min_le_left (r / 2) 1]
    have h1 := hr hp_mem hdist
    rw [slope_def_field, hf0, sub_zero, sub_zero, Real.dist_eq, abs_lt] at h1
    have h2 : derivWithin f (Icc (0 : ℝ) 1) 0 / 2 < f p / p := by linarith [h1.1]
    exact ((lt_div_iff₀ hp.1).mp h2).le
  obtain ⟨pmin, hpmin_mem, hpmin⟩ := isCompact_Icc.exists_isMinOn
    ⟨δ, left_mem_Icc.mpr hδ_le1⟩ (hf.continuousOn.mono (Icc_subset_Icc_left hδ_pos.le))
  let m : ℝ := f pmin
  have hm_pos : 0 < m := hf_pos pmin ⟨hδ_pos.trans_le hpmin_mem.1, hpmin_mem.2⟩
  let t : ℝ := min (derivWithin f (Icc (0 : ℝ) 1) 0 / (2 * M1)) (m / M0)
  have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
  refine ⟨t, ht_pos, fun p hp ↦ ?_⟩
  rcases eq_or_lt_of_le hp.1 with rfl | hp_pos
  · rw [hf0, hg0, mul_zero]
  · by_cases hle : p ≤ δ
    · have ht1 : t ≤ derivWithin f (Icc (0 : ℝ) 1) 0 / (2 * M1) := min_le_left _ _
      have h1 : t * g p ≤ t * (M1 * p) := mul_le_mul_of_nonneg_left (hg_lin p hp) ht_pos.le
      have h2 : t * (M1 * p) ≤ (derivWithin f (Icc (0 : ℝ) 1) 0 / (2 * M1)) * (M1 * p) :=
        mul_le_mul_of_nonneg_right ht1 (by positivity)
      have h3 : (derivWithin f (Icc (0 : ℝ) 1) 0 / (2 * M1)) * (M1 * p) =
          (derivWithin f (Icc (0 : ℝ) 1) 0 / 2) * p := by field_simp [hM1_pos.ne']
      linarith [hf_near p ⟨hp_pos, hle⟩]
    · push Not at hle
      have ht2 : t ≤ m / M0 := min_le_right _ _
      have hgp : g p ≤ M0 := (le_abs_self _).trans ((hMg0 p hp).trans (le_max_right _ _))
      have h1 : t * g p ≤ t * M0 := mul_le_mul_of_nonneg_left hgp ht_pos.le
      have h2 : t * M0 ≤ (m / M0) * M0 := mul_le_mul_of_nonneg_right ht2 hM0_pos.le
      rw [div_mul_cancel₀ _ hM0_pos.ne'] at h2
      exact (h1.trans h2).trans (hpmin ⟨hle.le, hp.2⟩)

/-- $C^2(\overline{S})$ regularity and exact $2$-jet of $(q, p) \mapsto \psi(p) e^{c q}$. -/
private lemma exp_mul_profile_jet {ψ : ℝ → ℝ}
    (hψ : ContDiffOn ℝ 2 ψ (Icc (0 : ℝ) 1)) (c : ℝ) :
    let E : ℝ → ℝ → ℝ := fun q p ↦ ψ p * Real.exp (c * q)
    ContDiffOn ℝ 2 (Function.uncurry E) closedUnitStrip ∧
    ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1,
      stripDerivQ E q p = c * ψ p * Real.exp (c * q) ∧
      stripDerivP E q p = derivWithin ψ (Icc (0 : ℝ) 1) p * Real.exp (c * q) ∧
      stripDerivQQ E q p = c ^ 2 * ψ p * Real.exp (c * q) ∧
      stripDerivQP E q p = c * derivWithin ψ (Icc (0 : ℝ) 1) p * Real.exp (c * q) ∧
      stripDerivPP E q p =
        derivWithin (derivWithin ψ (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) p * Real.exp (c * q) := by
  intro E
  have h1 : ContDiffOn ℝ 2 (fun z : ℝ × ℝ ↦ ψ z.2) closedUnitStrip :=
    hψ.comp contDiffOn_snd fun _ hz ↦ hz.2
  have h2 : ContDiffOn ℝ 2 (fun z : ℝ × ℝ ↦ Real.exp (c * z.1)) closedUnitStrip :=
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst)).contDiffOn
  have hcd : ContDiffOn ℝ 2 (Function.uncurry E) closedUnitStrip := h1.mul h2
  have hψ1 : ContDiffOn ℝ 1 ψ (Icc (0 : ℝ) 1) := hψ.of_le one_le_two
  have hψ'1 : ContDiffOn ℝ 1 (derivWithin ψ (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) :=
    (contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc zero_lt_one)).mp hψ |>.2.2
  have hd_exp : ∀ q : ℝ, HasDerivAt (fun q' ↦ Real.exp (c * q')) (c * Real.exp (c * q)) q :=
    fun q ↦ by
      refine ((Real.hasDerivAt_exp (c * q)).scomp q
        ((hasDerivAt_id' q).const_mul c)).congr_deriv ?_
      rw [smul_eq_mul]; ring
  have hEq : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1,
      stripDerivQ E q p = c * ψ p * Real.exp (c * q) :=
    fun q p _ ↦ by
      rw [stripDerivQ_apply, ((hd_exp q).const_mul (ψ p)).deriv]; ring
  have hEp : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1,
      stripDerivP E q p = derivWithin ψ (Icc (0 : ℝ) 1) p * Real.exp (c * q) := fun q p hp ↦ by
    have hd :=
      ((hψ1.differentiableOn one_ne_zero p hp).hasDerivWithinAt).mul_const (Real.exp (c * q))
    rw [stripDerivP_apply, hd.derivWithin (uniqueDiffOn_Icc zero_lt_one p hp)]
  refine ⟨hcd, fun q p hp ↦ ⟨hEq q p hp, hEp q p hp, ?_, ?_, ?_⟩⟩
  · have hfun : (fun q' ↦ stripDerivQ E q' p) = fun q' ↦ (c * ψ p) * Real.exp (c * q') :=
      funext fun q' ↦ hEq q' p hp
    rw [stripDerivQQ_apply, hfun, ((hd_exp q).const_mul (c * ψ p)).deriv]; ring
  · have hfun : (fun q' ↦ stripDerivP E q' p) =
        fun q' ↦ derivWithin ψ (Icc (0 : ℝ) 1) p * Real.exp (c * q') :=
      funext fun q' ↦ hEp q' p hp
    rw [stripDerivQP_apply, hfun,
      ((hd_exp q).const_mul (derivWithin ψ (Icc (0 : ℝ) 1) p)).deriv]; ring
  · have hcongr : EqOn (fun p' ↦ stripDerivP E q p')
        (fun p' ↦ derivWithin ψ (Icc (0 : ℝ) 1) p' * Real.exp (c * q)) (Icc (0 : ℝ) 1) :=
      fun p' hp' ↦ hEp q p' hp'
    have hd :=
      ((hψ'1.differentiableOn one_ne_zero p hp).hasDerivWithinAt).mul_const (Real.exp (c * q))
    rw [stripDerivPP_apply, derivWithin_congr hcongr (hcongr hp),
      hd.derivWithin (uniqueDiffOn_Icc zero_lt_one p hp)]

/-- Uniform far-field convergence of the Dubreil–Jacotin difference coefficients to the laminar
linearized coefficients as $q \to +\infty$. -/
private lemma tendsto_djDiffCoeffs_atTop {γ : ℝ} {ω : ℝ → ℝ}
    (hω : IsStripHolderVorticity γ ω)
    {r s : ℝ} (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s)
    (hdisp : laminarDispersionIntegral (vorticityPrimitive ω) s < 1)
    (hbern : laminarBernoulli (vorticityPrimitive ω) s = r)
    {h : ℝ → ℝ → ℝ} (hh : IsDubreilJacotinHeightSolution γ ω r h)
    (htop_lim : Tendsto (fun q ↦ h q 1) atTop (𝓝 (laminarDepth (vorticityPrimitive ω) s))) :
    ∀ ε > 0, ∃ Q : ℝ, ∀ q ≥ Q, ∀ p ∈ Icc (0 : ℝ) 1,
      |djDiffA12 h q p| ≤ ε ∧
      |djDiffA22 h q p - (laminarDerivProfile (vorticityPrimitive ω) s p ^ 2)⁻¹| ≤ ε ∧
      |djDiffB1 ω s h q p| ≤ ε ∧
      |djDiffB2 ω s h q p + 3 * ω p| ≤ ε := by
  set Ω := vorticityPrimitive ω
  have hΩ := continuousOn_vorticityPrimitive_Icc hω.continuousOn
  have hHp_cont := continuousOn_laminarDerivProfile hΩ hs
  obtain ⟨δ, hδ_pos, hδ_le⟩ := hh.exists_pos_le_stripDerivP
  obtain ⟨B, _, hB_nn, _, hbdd, _⟩ := hh.memStripC2Holder.exists_common_bounds
  obtain ⟨Mω, hMω, hbω⟩ := hω.exists_abs_le
  obtain ⟨pmin, hpmin_mem, hpmin⟩ := isCompact_Icc.exists_isMinOn
    ⟨0, left_mem_Icc.mpr zero_le_one⟩ hHp_cont
  obtain ⟨pmax, hpmax_mem, hpmax⟩ := isCompact_Icc.exists_isMaxOn
    ⟨0, left_mem_Icc.mpr zero_le_one⟩ hHp_cont
  let mH : ℝ := laminarDerivProfile Ω s pmin
  let MH : ℝ := laminarDerivProfile Ω s pmax
  have hmH_pos : 0 < mH := laminarDerivProfile_pos (hs.radicand_pos hpmin_mem)
  have hMH_pos : 0 < MH := laminarDerivProfile_pos (hs.radicand_pos hpmax_mem)
  let K : ℝ := max (1 / δ) (max ((B * MH ^ 2 + MH + B) / (δ ^ 2 * mH ^ 2))
    (max (Mω * MH ^ 3 / δ ^ 2) (Mω * (2 * B + MH) / δ ^ 2)))
  have hK_pos : 0 < K := lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / δ) (le_max_left _ _)
  intro ε hε
  obtain ⟨Q, hQ⟩ := tendsto_stripJet_laminar_atTop hω hs hdisp hbern hh htop_lim (ε / K)
    (div_pos hε hK_pos)
  refine ⟨Q, fun q hq p hp ↦ ?_⟩
  have hcl := hQ q hq p hp
  have hhp_ge : δ ≤ stripDerivP h q p := hδ_le (q, p) ⟨mem_univ _, hp⟩
  have hhp_pos : 0 < stripDerivP h q p := hδ_pos.trans_le hhp_ge
  have hHp_pos : 0 < laminarDerivProfile Ω s p := laminarDerivProfile_pos (hs.radicand_pos hp)
  have hHp_ge : mH ≤ laminarDerivProfile Ω s p := hpmin hp
  have hHp_le : laminarDerivProfile Ω s p ≤ MH := hpmax hp
  have hhq_B : |stripDerivQ h q p| ≤ B := (hbdd (q, p) ⟨mem_univ _, hp⟩).2.1
  have hhp_B : |stripDerivP h q p| ≤ B := (hbdd (q, p) ⟨mem_univ _, hp⟩).2.2.1
  have hhp_leB : stripDerivP h q p ≤ B := (le_abs_self _).trans hhp_B
  have hω_le : |ω p| ≤ Mω := hbω p hp
  have hK1 : 1 / δ ≤ K := le_max_left _ _
  have hK2 : (B * MH ^ 2 + MH + B) / (δ ^ 2 * mH ^ 2) ≤ K :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hK3 : Mω * MH ^ 3 / δ ^ 2 ≤ K :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hK4 : Mω * (2 * B + MH) / δ ^ 2 ≤ K :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hhq_e : |stripDerivQ h q p| ≤ ε / K := hcl.2.1
  have hhp_e : |stripDerivP h q p - laminarDerivProfile Ω s p| ≤ ε / K := hcl.2.2.1
  have hdenδ : δ ^ 2 ≤ stripDerivP h q p ^ 2 :=
    pow_le_pow_left₀ hδ_pos.le hhp_ge 2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [djDiffA12_apply, abs_neg, abs_div, abs_of_pos hhp_pos]
    have h1 : |stripDerivQ h q p| / stripDerivP h q p ≤ (ε / K) / δ :=
      div_le_div₀ (by positivity) hhq_e hδ_pos hhp_ge
    have h2 : (ε / K) / δ = (1 / δ) * (ε / K) := by ring
    have h3 : (1 / δ) * (ε / K) ≤ K * (ε / K) :=
      mul_le_mul_of_nonneg_right hK1 (by positivity)
    rw [mul_div_cancel₀ _ hK_pos.ne'] at h3
    linarith only [h1, h2, h3]
  · rw [djDiffA22_apply]
    have hid : (1 + stripDerivQ h q p ^ 2) / stripDerivP h q p ^ 2 -
        (laminarDerivProfile Ω s p ^ 2)⁻¹ =
        (stripDerivQ h q p ^ 2 * laminarDerivProfile Ω s p ^ 2 +
          (laminarDerivProfile Ω s p - stripDerivP h q p) *
            (laminarDerivProfile Ω s p + stripDerivP h q p)) /
          (stripDerivP h q p ^ 2 * laminarDerivProfile Ω s p ^ 2) := by
      field_simp [hhp_pos.ne', hHp_pos.ne']; ring
    rw [hid, abs_div, abs_of_pos (by positivity :
      0 < stripDerivP h q p ^ 2 * laminarDerivProfile Ω s p ^ 2)]
    have hnum : |stripDerivQ h q p ^ 2 * laminarDerivProfile Ω s p ^ 2 +
        (laminarDerivProfile Ω s p - stripDerivP h q p) *
          (laminarDerivProfile Ω s p + stripDerivP h q p)| ≤
        (B * MH ^ 2 + MH + B) * (ε / K) := by
      have htri := abs_add_le (stripDerivQ h q p ^ 2 * laminarDerivProfile Ω s p ^ 2)
        ((laminarDerivProfile Ω s p - stripDerivP h q p) *
          (laminarDerivProfile Ω s p + stripDerivP h q p))
      have ht1 : |stripDerivQ h q p ^ 2 * laminarDerivProfile Ω s p ^ 2| ≤
          B * MH ^ 2 * (ε / K) := by
        rw [abs_mul, abs_pow, abs_of_pos (sq_pos_of_pos hHp_pos), sq]
        have ha : |stripDerivQ h q p| * |stripDerivQ h q p| ≤ B * (ε / K) :=
          mul_le_mul hhq_B hhq_e (abs_nonneg _) hB_nn
        have hb : laminarDerivProfile Ω s p ^ 2 ≤ MH ^ 2 :=
          pow_le_pow_left₀ hHp_pos.le hHp_le 2
        have hc := mul_le_mul ha hb (sq_nonneg _) (by positivity)
        linarith only [hc]
      have ht2 : |(laminarDerivProfile Ω s p - stripDerivP h q p) *
          (laminarDerivProfile Ω s p + stripDerivP h q p)| ≤ (MH + B) * (ε / K) := by
        have hpos_sum : 0 < laminarDerivProfile Ω s p + stripDerivP h q p :=
          add_pos hHp_pos hhp_pos
        rw [abs_mul, abs_sub_comm, abs_of_pos hpos_sum]
        have hc := mul_le_mul hhp_e (add_le_add hHp_le hhp_leB) hpos_sum.le (by positivity)
        linarith only [hc]
      linarith only [htri, ht1, ht2]
    have hden : δ ^ 2 * mH ^ 2 ≤ stripDerivP h q p ^ 2 * laminarDerivProfile Ω s p ^ 2 :=
      mul_le_mul hdenδ (pow_le_pow_left₀ hmH_pos.le hHp_ge 2) (sq_nonneg mH) (sq_nonneg _)
    have h1 := div_le_div₀ (by positivity) hnum (by positivity : 0 < δ ^ 2 * mH ^ 2) hden
    have h2 : (B * MH ^ 2 + MH + B) * (ε / K) / (δ ^ 2 * mH ^ 2) =
        ((B * MH ^ 2 + MH + B) / (δ ^ 2 * mH ^ 2)) * (ε / K) := by ring
    have h3 : ((B * MH ^ 2 + MH + B) / (δ ^ 2 * mH ^ 2)) * (ε / K) ≤ K * (ε / K) :=
      mul_le_mul_of_nonneg_right hK2 (by positivity)
    rw [mul_div_cancel₀ _ hK_pos.ne'] at h3
    linarith only [h1, h2, h3]
  · rw [djDiffB1_apply, abs_mul, abs_div, abs_mul, abs_of_pos (sq_pos_of_pos hhp_pos),
      abs_of_pos (pow_pos hHp_pos 3)]
    have hnum : |ω p| * laminarDerivProfile Ω s p ^ 3 ≤ Mω * MH ^ 3 :=
      mul_le_mul hω_le (pow_le_pow_left₀ hHp_pos.le hHp_le 3) (pow_nonneg hHp_pos.le 3) hMω
    have h1 : |stripDerivQ h q p| / stripDerivP h q p ^ 2 ≤ (ε / K) / δ ^ 2 :=
      div_le_div₀ (by positivity) hhq_e (sq_pos_of_pos hδ_pos) hdenδ
    have h2 := mul_le_mul h1 hnum (by positivity) (by positivity)
    have h3 : (ε / K) / δ ^ 2 * (Mω * MH ^ 3) = (Mω * MH ^ 3 / δ ^ 2) * (ε / K) := by ring
    have h4 : (Mω * MH ^ 3 / δ ^ 2) * (ε / K) ≤ K * (ε / K) :=
      mul_le_mul_of_nonneg_right hK3 (by positivity)
    rw [mul_div_cancel₀ _ hK_pos.ne'] at h4
    linarith only [h2, h3, h4]
  · rw [djDiffB2_apply]
    have hid : -(ω p * (1 + (stripDerivP h q p + laminarDerivProfile Ω s p) *
          laminarDerivProfile Ω s p / stripDerivP h q p ^ 2)) + 3 * ω p =
        ω p * ((stripDerivP h q p - laminarDerivProfile Ω s p) *
          (2 * stripDerivP h q p + laminarDerivProfile Ω s p)) / stripDerivP h q p ^ 2 := by
      field_simp [hhp_pos.ne']; ring
    have hpos_2 : 0 < 2 * stripDerivP h q p + laminarDerivProfile Ω s p := by
      linarith only [hhp_pos, hHp_pos]
    rw [hid, abs_div, abs_mul, abs_mul, abs_of_pos (sq_pos_of_pos hhp_pos), abs_of_pos hpos_2]
    have hnum : |ω p| * (|stripDerivP h q p - laminarDerivProfile Ω s p| *
        (2 * stripDerivP h q p + laminarDerivProfile Ω s p)) ≤
        Mω * ((ε / K) * (2 * B + MH)) :=
      mul_le_mul hω_le
        (mul_le_mul hhp_e (by linarith only [hhp_leB, hHp_le]) hpos_2.le (by positivity))
        (by positivity) hMω
    have h1 := div_le_div₀ (by positivity) hnum (sq_pos_of_pos hδ_pos) hdenδ
    have h2 : Mω * ((ε / K) * (2 * B + MH)) / δ ^ 2 =
        (Mω * (2 * B + MH) / δ ^ 2) * (ε / K) := by ring
    have h3 : (Mω * (2 * B + MH) / δ ^ 2) * (ε / K) ≤ K * (ε / K) :=
      mul_le_mul_of_nonneg_right hK4 (by positivity)
    rw [mul_div_cancel₀ _ hK_pos.ne'] at h3
    linarith only [h1, h2, h3]

/-- Compactness lower bound: if $u \in C^1(\overline{S})$ satisfies $u(\cdot, 0) = 0$,
$u > 0$ on $[Q, R] \times (0, 1]$, and $u_p(\cdot, 0) > 0$ on $[Q, R]$, and $g \in C^1([0, 1])$
vanishes at $0$, then $\eta g(p) e^{-\tilde\lambda q} \le u(q, p)$ on $[Q, R] \times [0, 1]$ for
some $\eta > 0$. -/
private lemma exists_pos_mul_le_on_rect {u : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    {Q R lamTilde : ℝ}
    (hu : ContDiffOn ℝ 1 (Function.uncurry u) closedUnitStrip)
    (hg : ContDiffOn ℝ 1 g (Icc (0 : ℝ) 1))
    (hu0 : ∀ q : ℝ, u q 0 = 0) (hg0 : g 0 = 0)
    (hu_pos : ∀ q ∈ Icc Q R, ∀ p ∈ Ioc (0 : ℝ) 1, 0 < u q p)
    (hup_pos : ∀ q ∈ Icc Q R, 0 < stripDerivP u q 0) :
    ∃ η > 0, ∀ q ∈ Icc Q R, ∀ p ∈ Icc (0 : ℝ) 1,
      η * g p * Real.exp (-lamTilde * q) ≤ u q p := by
  by_contra hno
  push Not at hno
  have hchoice : ∀ n : ℕ, ∃ z : ℝ × ℝ, z ∈ Icc Q R ×ˢ Icc (0 : ℝ) 1 ∧
      u z.1 z.2 < (1 / ((n : ℝ) + 1)) * g z.2 * Real.exp (-lamTilde * z.1) := by
    intro n
    obtain ⟨q, hq, p, hp, hlt⟩ := hno (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨(q, p), ⟨hq, hp⟩, hlt⟩
  choose z hz_mem hz_lt using hchoice
  obtain ⟨zLim, hzLim_mem, σ, hσ_mono, hz_tend⟩ :=
    (isCompact_Icc.prod isCompact_Icc).tendsto_subseq hz_mem
  have hq_tend : Tendsto (fun k ↦ (z (σ k)).1) atTop (𝓝 zLim.1) :=
    continuous_fst.continuousAt.tendsto.comp hz_tend
  have hp_tend : Tendsto (fun k ↦ (z (σ k)).2) atTop (𝓝 zLim.2) :=
    continuous_snd.continuousAt.tendsto.comp hz_tend
  obtain ⟨Mg0, hMg0⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.continuousOn
  obtain ⟨Mg1, hMg1⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl)
  let M0 : ℝ := max 1 Mg0
  let M1 : ℝ := max 1 Mg1
  have hM0_pos : 0 < M0 := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hM1_pos : 0 < M1 := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let Me : ℝ := max (Real.exp (-lamTilde * Q)) (Real.exp (-lamTilde * R))
  have hMe_pos : 0 < Me := lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _)
  have hexp_le : ∀ q ∈ Icc Q R, Real.exp (-lamTilde * q) ≤ Me := fun q hq ↦ by
    by_cases hlt : 0 ≤ lamTilde
    · exact (Real.exp_le_exp.mpr (by nlinarith [hq.1])).trans (le_max_left _ _)
    · exact (Real.exp_le_exp.mpr (by nlinarith [hq.2])).trans (le_max_right _ _)
  have hinv_tend :
      Tendsto (fun k : ℕ ↦ 1 / (((σ k : ℕ) : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat).comp hσ_mono.tendsto_atTop
  rcases eq_or_lt_of_le hzLim_mem.2.1 with hp_zero | hp_pos
  · -- Case p_∞ = 0: divide by p_{σ k} > 0 and apply MVT
    have hp_pos_seq : ∀ k : ℕ, 0 < (z (σ k)).2 := fun k ↦ by
      rcases eq_or_lt_of_le (hz_mem (σ k)).2.1 with h0 | hpos
      · have hlt := hz_lt (σ k)
        rw [← h0, hu0, hg0, mul_zero, zero_mul] at hlt
        exact (lt_irrefl 0 hlt).elim
      · exact hpos
    have hmvt : ∀ k : ℕ, ∃ ξ ∈ Ioo (0 : ℝ) (z (σ k)).2,
        stripDerivP u (z (σ k)).1 ξ < (1 / (((σ k : ℕ) : ℝ) + 1)) * M1 * Me := by
      intro k
      set qk := (z (σ k)).1
      set pk := (z (σ k)).2
      have hpk_pos : 0 < pk := hp_pos_seq k
      have hpk_le1 : pk ≤ 1 := (hz_mem (σ k)).2.2
      have hsub : Icc (0 : ℝ) pk ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hpk_le1
      have hslice_u := contDiffOn_slice_p_of_contDiffOn_one hu qk
      obtain ⟨ξ, hξ, hslope_u⟩ := exists_hasDerivAt_eq_slope (fun p ↦ u qk p)
        (fun p ↦ stripDerivP u qk p) hpk_pos (hslice_u.continuousOn.mono hsub) fun τ hτ ↦
          (hasDerivWithinAt_p_of_contDiffOn_one hu (hsub (Ioo_subset_Icc_self hτ))
            (q := qk)).hasDerivAt (Icc_mem_nhds hτ.1 (hτ.2.trans_le hpk_le1))
      rw [hu0, sub_zero, sub_zero, eq_div_iff hpk_pos.ne'] at hslope_u
      obtain ⟨ζ, hζ, hslope_g⟩ := exists_hasDerivAt_eq_slope g
        (derivWithin g (Icc (0 : ℝ) 1)) hpk_pos (hg.continuousOn.mono hsub) fun τ hτ ↦
          ((hg.differentiableOn one_ne_zero τ
            (hsub (Ioo_subset_Icc_self hτ))).hasDerivWithinAt).hasDerivAt
            (Icc_mem_nhds hτ.1 (hτ.2.trans_le hpk_le1))
      rw [hg0, sub_zero, sub_zero, eq_div_iff hpk_pos.ne'] at hslope_g
      have hgp_le : g pk ≤ M1 * pk := by
        have h1 : derivWithin g (Icc (0 : ℝ) 1) ζ ≤ M1 :=
          (le_abs_self _).trans
            ((hMg1 ζ (hsub (Ioo_subset_Icc_self hζ))).trans (le_max_right _ _))
        have h2 := mul_le_mul_of_nonneg_right h1 hpk_pos.le
        linarith
      have hrhs : (1 / (((σ k : ℕ) : ℝ) + 1)) * g pk * Real.exp (-lamTilde * qk) ≤
          (1 / (((σ k : ℕ) : ℝ) + 1)) * M1 * Me * pk := by
        have h1 : g pk * Real.exp (-lamTilde * qk) ≤ M1 * pk * Me := by
          have ha : g pk * Real.exp (-lamTilde * qk) ≤ (M1 * pk) * Real.exp (-lamTilde * qk) :=
            mul_le_mul_of_nonneg_right hgp_le (Real.exp_pos _).le
          have hb : (M1 * pk) * Real.exp (-lamTilde * qk) ≤ (M1 * pk) * Me :=
            mul_le_mul_of_nonneg_left (hexp_le qk (hz_mem (σ k)).1) (by positivity)
          linarith
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity :
          (0 : ℝ) ≤ 1 / (((σ k : ℕ) : ℝ) + 1))
        linarith
      have hlt_k : stripDerivP u qk ξ * pk < (1 / (((σ k : ℕ) : ℝ) + 1)) * M1 * Me * pk := by
        have h0 := hz_lt (σ k)
        change u qk pk < (1 / (((σ k : ℕ) : ℝ) + 1)) * g pk * Real.exp (-lamTilde * qk) at h0
        linarith
      exact ⟨ξ, hξ, (mul_lt_mul_iff_left₀ hpk_pos).mp hlt_k⟩
    choose ξ hξ_mem hξ_lt using hmvt
    have hξ_tend : Tendsto ξ atTop (𝓝 (0 : ℝ)) :=
      squeeze_zero (fun k ↦ (hξ_mem k).1.le) (fun k ↦ (hξ_mem k).2.le)
        (by simpa [← hp_zero] using hp_tend)
    have hpair_tend : Tendsto (fun k ↦ ((z (σ k)).1, ξ k)) atTop (𝓝 (zLim.1, (0 : ℝ))) :=
      hq_tend.prodMk_nhds hξ_tend
    have hpair_within : Tendsto (fun k ↦ ((z (σ k)).1, ξ k)) atTop
        (𝓝[closedUnitStrip] (zLim.1, (0 : ℝ))) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpair_tend
        (Eventually.of_forall fun k ↦
          ⟨mem_univ _, ⟨(hξ_mem k).1.le, (hξ_mem k).2.le.trans (hz_mem (σ k)).2.2⟩⟩)
    have hup_tend : Tendsto (fun k ↦ stripDerivP u (z (σ k)).1 (ξ k)) atTop
        (𝓝 (stripDerivP u zLim.1 0)) :=
      ((continuousOn_stripDerivP_of_contDiffOn_one hu) (zLim.1, 0)
        ⟨mem_univ _, left_mem_Icc.mpr zero_le_one⟩).tendsto.comp hpair_within
    have hrhs_tend : Tendsto (fun k : ℕ ↦ (1 / (((σ k : ℕ) : ℝ) + 1)) * M1 * Me)
        atTop (𝓝 (0 : ℝ)) := by
      simpa using (hinv_tend.mul_const M1).mul_const Me
    have hle0 : stripDerivP u zLim.1 0 ≤ 0 :=
      le_of_tendsto_of_tendsto hup_tend hrhs_tend (Eventually.of_forall fun k ↦ (hξ_lt k).le)
    linarith [hup_pos zLim.1 hzLim_mem.1]
  · -- Case p_∞ > 0: direct continuity contradiction
    have hz_within : Tendsto (fun k ↦ z (σ k)) atTop (𝓝[closedUnitStrip] zLim) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hz_tend
        (Eventually.of_forall fun k ↦ ⟨mem_univ _, (hz_mem (σ k)).2⟩)
    have hu_tend : Tendsto (fun k ↦ u (z (σ k)).1 (z (σ k)).2) atTop (𝓝 (u zLim.1 zLim.2)) :=
      (hu.continuousOn zLim ⟨mem_univ _, hzLim_mem.2⟩).tendsto.comp hz_within
    have hrhs_tend : Tendsto (fun k : ℕ ↦ (1 / (((σ k : ℕ) : ℝ) + 1)) * M0 * Me)
        atTop (𝓝 (0 : ℝ)) := by
      simpa using (hinv_tend.mul_const M0).mul_const Me
    have hle0 : u zLim.1 zLim.2 ≤ 0 := le_of_tendsto_of_tendsto hu_tend hrhs_tend
      (Eventually.of_forall fun k ↦ by
        have h1 := (hz_lt (σ k)).le
        have hgp : g (z (σ k)).2 ≤ M0 :=
          (le_abs_self _).trans ((hMg0 _ (hz_mem (σ k)).2).trans (le_max_right _ _))
        have h2 : g (z (σ k)).2 * Real.exp (-lamTilde * (z (σ k)).1) ≤ M0 * Me :=
          (mul_le_mul_of_nonneg_right hgp (Real.exp_pos _).le).trans
            (mul_le_mul_of_nonneg_left (hexp_le _ (hz_mem (σ k)).1) hM0_pos.le)
        have h3 := mul_le_mul_of_nonneg_left h2 (by positivity :
          (0 : ℝ) ≤ 1 / (((σ k : ℕ) : ℝ) + 1))
        linarith)
    linarith [hu_pos zLim.1 hzLim_mem.1 zLim.2 ⟨hp_pos, hzLim_mem.2.2⟩]

end BarrierHelpers

section UniqueContinuation

/-- Step 8: **Unique continuation / non-vanishing leading amplitude**: a nontrivial
Dubreil–Jacotin height solution $h \not\equiv H(\cdot; s)$ converging to the supercritical laminar
flow as $q \to +\infty$ cannot decay at any exponential rate $\lambda' > \lambda_1$. -/
theorem not_super_lam_decay_of_ne_laminar {γ : ℝ} {ω : ℝ → ℝ}
    (hω : IsStripHolderVorticity γ ω)
    {r s lam : ℝ} {φ : ℝ → ℝ}
    (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s)
    (hdisp : laminarDispersionIntegral (vorticityPrimitive ω) s < 1)
    (hbern : laminarBernoulli (vorticityPrimitive ω) s = r)
    (hpe : IsPrincipalDispersionEigenpair (vorticityPrimitive ω) s lam φ)
    {h : ℝ → ℝ → ℝ} (hh : IsDubreilJacotinHeightSolution γ ω r h)
    (htop_lim : Tendsto (fun q ↦ h q 1) atTop (𝓝 (laminarDepth (vorticityPrimitive ω) s)))
    (hne : ∃ q : ℝ, ∃ p ∈ Icc (0 : ℝ) 1,
      h q p ≠ laminarHeightProfile (vorticityPrimitive ω) s p)
    {lam' C_rem q_rem : ℝ} (hlam' : lam < lam') (hC_rem : 0 ≤ C_rem)
    (hdec : ∀ q ≥ q_rem, ∀ p ∈ Icc (0 : ℝ) 1,
      |h q p - laminarHeightProfile (vorticityPrimitive ω) s p| ≤ C_rem * Real.exp (-lam' * q)) :
    False := by
  set Ω := vorticityPrimitive ω
  have hΩ := continuousOn_vorticityPrimitive_Icc hω.continuousOn
  have hw_le := laminarHeightProfile_le_of_isDubreilJacotinHeightSolution hω hs hdisp hbern hh
  have hw_pos := laminarHeightProfile_lt_of_ne hω hs hbern hh hw_le hne
  let w : ℝ → ℝ → ℝ := fun q p ↦ h q p - laminarStripHeight Ω s q p
  have hcd_h := hh.memStripC2Holder.contDiffOn
  have hcd_w : ContDiffOn ℝ 2 (Function.uncurry w) closedUnitStrip :=
    hcd_h.sub (memStripC2Holder_laminarStripHeight hω hs).contDiffOn
  have hw0 : ∀ q : ℝ, w q 0 = 0 := fun q ↦ by
    dsimp only [w]
    rw [hh.bot_zero q, laminarStripHeight_apply, laminarHeightProfile_zero, sub_self]
  obtain ⟨lamTilde, δsub, φTilde, hlam_lt_T, hT_lt_lam', hδsub_pos, hφT_cd2, hφT0, hφT_pos,
      hφT'0, hφT_robin, hφT_ode⟩ :=
    exists_subsolution_profile_of_lt hω.continuousOn hs hpe hlam'
  obtain ⟨β, δsup, φSup, hβ_pos, hδsup_pos, hφS_cd2, hφS0, hφS_pos, hφS'0, hφS_robin,
      hφS_ode⟩ :=
    exists_supersolution_profile hω.continuousOn hs hdisp
  have hlamTilde_pos : 0 < lamTilde := hpe.lam_pos.trans hlam_lt_T
  let Esub : ℝ → ℝ → ℝ := fun q p ↦ φTilde p * Real.exp (-lamTilde * q)
  let Esup : ℝ → ℝ → ℝ := fun q p ↦ φSup p * Real.exp (β * q)
  obtain ⟨hEsub_cd2, hEsub_jet⟩ := exp_mul_profile_jet hφT_cd2 (-lamTilde)
  obtain ⟨hEsup_cd2, hEsup_jet⟩ := exp_mul_profile_jet hφS_cd2 β
  -- Uniform C² bounds for φTilde and φSup on [0, 1]
  have hφT_d1c : ContinuousOn (derivWithin φTilde (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) :=
    (hφT_cd2.of_le one_le_two).continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  have hφT_d2c :
      ContinuousOn (derivWithin (derivWithin φTilde (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1))
        (Icc (0 : ℝ) 1) :=
    ((contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc zero_lt_one)).mp
      hφT_cd2).2.2.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  have hφS_d1c : ContinuousOn (derivWithin φSup (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) :=
    (hφS_cd2.of_le one_le_two).continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  have hφS_d2c : ContinuousOn (derivWithin (derivWithin φSup (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1))
      (Icc (0 : ℝ) 1) :=
    ((contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc zero_lt_one)).mp
      hφS_cd2).2.2.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  obtain ⟨MT0, hMT0⟩ := isCompact_Icc.exists_bound_of_continuousOn hφT_cd2.continuousOn
  obtain ⟨MT1, hMT1⟩ := isCompact_Icc.exists_bound_of_continuousOn hφT_d1c
  obtain ⟨MT2, hMT2⟩ := isCompact_Icc.exists_bound_of_continuousOn hφT_d2c
  obtain ⟨MS0, hMS0⟩ := isCompact_Icc.exists_bound_of_continuousOn hφS_cd2.continuousOn
  obtain ⟨MS1, hMS1⟩ := isCompact_Icc.exists_bound_of_continuousOn hφS_d1c
  obtain ⟨MS2, hMS2⟩ := isCompact_Icc.exists_bound_of_continuousOn hφS_d2c
  let Mbar : ℝ := max 1 (max (max MT0 (max MT1 MT2)) (max MS0 (max MS1 MS2)))
  have hMbar_pos : 0 < Mbar := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let ε_c : ℝ := min δsub δsup / (2 * Mbar * (1 + 3 * (lamTilde + β) + 1))
  have hεc_pos : 0 < ε_c := div_pos (lt_min hδsub_pos hδsup_pos) (by positivity)
  obtain ⟨Q_c, hQ_c⟩ := tendsto_djDiffCoeffs_atTop hω hs hdisp hbern hh htop_lim ε_c hεc_pos
  let Q : ℝ := max (max 0 q_rem) Q_c
  have hQ_ge_Qc : Q_c ≤ Q := le_max_right _ _
  have hQ_ge_qrem : q_rem ≤ Q := (le_max_right 0 q_rem).trans (le_max_left _ _)
  -- Strict barrier differential inequalities for L_h on [Q, ∞) × (0, 1)
  have hL_Esub : ∀ q ≥ Q, ∀ p ∈ Ioo (0 : ℝ) 1,
      0 < stripEllipticOp djDiffA11 (djDiffA12 h) (djDiffA22 h)
        (djDiffB1 ω s h) (djDiffB2 ω s h) Esub q p := by
    intro q hq p hp
    have hpI := Ioo_subset_Icc_self hp
    have hcf := hQ_c q (hQ_ge_Qc.trans hq) p hpI
    have hj := hEsub_jet q p hpI
    rw [stripEllipticOp_apply, djDiffA11_apply, hj.1, hj.2.1, hj.2.2.1, hj.2.2.2.1, hj.2.2.2.2]
    set ψ0 := φTilde p
    set ψ1 := derivWithin φTilde (Icc (0 : ℝ) 1) p
    set ψ2 := derivWithin (derivWithin φTilde (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) p
    set Hp := laminarDerivProfile Ω s p
    have hmain :
        δsub ≤ (Hp ^ 2)⁻¹ * ψ2 - 3 * ω p * ψ1 + lamTilde ^ 2 * ψ0 := hφT_ode p hpI
    have hfac : 1 * ((-lamTilde) ^ 2 * ψ0 * Real.exp (-lamTilde * q)) +
        2 * djDiffA12 h q p * (-lamTilde * ψ1 * Real.exp (-lamTilde * q)) +
        djDiffA22 h q p * (ψ2 * Real.exp (-lamTilde * q)) +
        djDiffB1 ω s h q p * (-lamTilde * ψ0 * Real.exp (-lamTilde * q)) +
        djDiffB2 ω s h q p * (ψ1 * Real.exp (-lamTilde * q)) =
        Real.exp (-lamTilde * q) * (((Hp ^ 2)⁻¹ * ψ2 - 3 * ω p * ψ1 + lamTilde ^ 2 * ψ0) +
          ((djDiffA22 h q p - (Hp ^ 2)⁻¹) * ψ2 + 2 * djDiffA12 h q p * (-lamTilde * ψ1) +
            djDiffB1 ω s h q p * (-lamTilde * ψ0) + (djDiffB2 ω s h q p + 3 * ω p) * ψ1)) := by
      ring
    rw [hfac]
    refine mul_pos (Real.exp_pos _) ?_
    have hψ0_b : |ψ0| ≤ Mbar :=
      (hMT0 p hpI).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
    have hψ1_b : |ψ1| ≤ Mbar :=
      (hMT1 p hpI).trans (((le_max_left _ _).trans (le_max_right _ _)).trans
        ((le_max_left _ _).trans (le_max_right _ _)))
    have hψ2_b : |ψ2| ≤ Mbar :=
      (hMT2 p hpI).trans (((le_max_right _ _).trans (le_max_right _ _)).trans
        ((le_max_left _ _).trans (le_max_right _ _)))
    have ht1 : |(djDiffA22 h q p - (Hp ^ 2)⁻¹) * ψ2| ≤ ε_c * Mbar := by
      rw [abs_mul]; exact mul_le_mul hcf.2.1 hψ2_b (abs_nonneg _) hεc_pos.le
    have ht2 : |2 * djDiffA12 h q p * (-lamTilde * ψ1)| ≤ 2 * lamTilde * ε_c * Mbar := by
      rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos two_pos, abs_of_pos hlamTilde_pos]
      have h1 := mul_le_mul hcf.1 hψ1_b (abs_nonneg _) hεc_pos.le
      nlinarith only [h1, hlamTilde_pos]
    have ht3 : |djDiffB1 ω s h q p * (-lamTilde * ψ0)| ≤ lamTilde * ε_c * Mbar := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos hlamTilde_pos]
      have h1 := mul_le_mul hcf.2.2.1 hψ0_b (abs_nonneg _) hεc_pos.le
      nlinarith only [h1, hlamTilde_pos]
    have ht4 : |(djDiffB2 ω s h q p + 3 * ω p) * ψ1| ≤ ε_c * Mbar := by
      rw [abs_mul]; exact mul_le_mul hcf.2.2.2 hψ1_b (abs_nonneg _) hεc_pos.le
    have hpert :
        |((djDiffA22 h q p - (Hp ^ 2)⁻¹) * ψ2 + 2 * djDiffA12 h q p * (-lamTilde * ψ1) +
        djDiffB1 ω s h q p * (-lamTilde * ψ0) + (djDiffB2 ω s h q p + 3 * ω p) * ψ1)| ≤
        δsub / 2 := by
      have ha := abs_add_le
        ((djDiffA22 h q p - (Hp ^ 2)⁻¹) * ψ2 + 2 * djDiffA12 h q p * (-lamTilde * ψ1) +
          djDiffB1 ω s h q p * (-lamTilde * ψ0))
        ((djDiffB2 ω s h q p + 3 * ω p) * ψ1)
      have hb := abs_add_le
        ((djDiffA22 h q p - (Hp ^ 2)⁻¹) * ψ2 + 2 * djDiffA12 h q p * (-lamTilde * ψ1))
        (djDiffB1 ω s h q p * (-lamTilde * ψ0))
      have hc := abs_add_le ((djDiffA22 h q p - (Hp ^ 2)⁻¹) * ψ2)
        (2 * djDiffA12 h q p * (-lamTilde * ψ1))
      have hsum_le : (1 + 3 * lamTilde + 1) * (ε_c * Mbar) ≤
          (1 + 3 * (lamTilde + β) + 1) * (ε_c * Mbar) :=
        mul_le_mul_of_nonneg_right (by linarith only [hβ_pos]) (by positivity)
      have hcancel : (1 + 3 * (lamTilde + β) + 1) * (ε_c * Mbar) = min δsub δsup / 2 := by
        dsimp only [ε_c]
        have hden : 1 + 3 * (lamTilde + β) + 1 ≠ 0 := by positivity
        field_simp [hMbar_pos.ne', hden]
      have hmin_le : min δsub δsup ≤ δsub := min_le_left δsub δsup
      linarith only [ha, hb, hc, ht1, ht2, ht3, ht4, hsum_le, hcancel, hmin_le]
    linarith only [hmain, hδsub_pos, (abs_le.mp hpert).1]
  have hL_Esup : ∀ q ≥ Q, ∀ p ∈ Ioo (0 : ℝ) 1,
      stripEllipticOp djDiffA11 (djDiffA12 h) (djDiffA22 h)
        (djDiffB1 ω s h) (djDiffB2 ω s h) Esup q p < 0 := by
    intro q hq p hp
    have hpI := Ioo_subset_Icc_self hp
    have hcf := hQ_c q (hQ_ge_Qc.trans hq) p hpI
    have hj := hEsup_jet q p hpI
    rw [stripEllipticOp_apply, djDiffA11_apply, hj.1, hj.2.1, hj.2.2.1, hj.2.2.2.1, hj.2.2.2.2]
    set ψ0 := φSup p
    set ψ1 := derivWithin φSup (Icc (0 : ℝ) 1) p
    set ψ2 := derivWithin (derivWithin φSup (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) p
    set Hp := laminarDerivProfile Ω s p
    have hmain : (Hp ^ 2)⁻¹ * ψ2 - 3 * ω p * ψ1 + β ^ 2 * ψ0 ≤ -δsup := hφS_ode p hpI
    have hfac : 1 * (β ^ 2 * ψ0 * Real.exp (β * q)) +
        2 * djDiffA12 h q p * (β * ψ1 * Real.exp (β * q)) +
        djDiffA22 h q p * (ψ2 * Real.exp (β * q)) +
        djDiffB1 ω s h q p * (β * ψ0 * Real.exp (β * q)) +
        djDiffB2 ω s h q p * (ψ1 * Real.exp (β * q)) =
        Real.exp (β * q) * (((Hp ^ 2)⁻¹ * ψ2 - 3 * ω p * ψ1 + β ^ 2 * ψ0) +
          ((djDiffA22 h q p - (Hp ^ 2)⁻¹) * ψ2 + 2 * djDiffA12 h q p * (β * ψ1) +
            djDiffB1 ω s h q p * (β * ψ0) + (djDiffB2 ω s h q p + 3 * ω p) * ψ1)) := by
      ring
    rw [hfac]
    refine mul_neg_of_pos_of_neg (Real.exp_pos _) ?_
    have hψ0_b : |ψ0| ≤ Mbar :=
      (hMS0 p hpI).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    have hψ1_b : |ψ1| ≤ Mbar :=
      (hMS1 p hpI).trans (((le_max_left _ _).trans (le_max_right _ _)).trans
        ((le_max_right _ _).trans (le_max_right _ _)))
    have hψ2_b : |ψ2| ≤ Mbar :=
      (hMS2 p hpI).trans (((le_max_right _ _).trans (le_max_right _ _)).trans
        ((le_max_right _ _).trans (le_max_right _ _)))
    have ht1 : |(djDiffA22 h q p - (Hp ^ 2)⁻¹) * ψ2| ≤ ε_c * Mbar := by
      rw [abs_mul]; exact mul_le_mul hcf.2.1 hψ2_b (abs_nonneg _) hεc_pos.le
    have ht2 : |2 * djDiffA12 h q p * (β * ψ1)| ≤ 2 * β * ε_c * Mbar := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos hβ_pos]
      have h1 := mul_le_mul hcf.1 hψ1_b (abs_nonneg _) hεc_pos.le
      nlinarith only [h1, hβ_pos]
    have ht3 : |djDiffB1 ω s h q p * (β * ψ0)| ≤ β * ε_c * Mbar := by
      rw [abs_mul, abs_mul, abs_of_pos hβ_pos]
      have h1 := mul_le_mul hcf.2.2.1 hψ0_b (abs_nonneg _) hεc_pos.le
      nlinarith only [h1, hβ_pos]
    have ht4 : |(djDiffB2 ω s h q p + 3 * ω p) * ψ1| ≤ ε_c * Mbar := by
      rw [abs_mul]; exact mul_le_mul hcf.2.2.2 hψ1_b (abs_nonneg _) hεc_pos.le
    have hpert : |((djDiffA22 h q p - (Hp ^ 2)⁻¹) * ψ2 + 2 * djDiffA12 h q p * (β * ψ1) +
        djDiffB1 ω s h q p * (β * ψ0) + (djDiffB2 ω s h q p + 3 * ω p) * ψ1)| ≤
        δsup / 2 := by
      have ha := abs_add_le
        ((djDiffA22 h q p - (Hp ^ 2)⁻¹) * ψ2 + 2 * djDiffA12 h q p * (β * ψ1) +
          djDiffB1 ω s h q p * (β * ψ0))
        ((djDiffB2 ω s h q p + 3 * ω p) * ψ1)
      have hb := abs_add_le
        ((djDiffA22 h q p - (Hp ^ 2)⁻¹) * ψ2 + 2 * djDiffA12 h q p * (β * ψ1))
        (djDiffB1 ω s h q p * (β * ψ0))
      have hc := abs_add_le ((djDiffA22 h q p - (Hp ^ 2)⁻¹) * ψ2)
        (2 * djDiffA12 h q p * (β * ψ1))
      have hsum_le : (1 + 3 * β + 1) * (ε_c * Mbar) ≤
          (1 + 3 * (lamTilde + β) + 1) * (ε_c * Mbar) :=
        mul_le_mul_of_nonneg_right (by linarith only [hlamTilde_pos]) (by positivity)
      have hcancel : (1 + 3 * (lamTilde + β) + 1) * (ε_c * Mbar) = min δsub δsup / 2 := by
        dsimp only [ε_c]
        have hden : 1 + 3 * (lamTilde + β) + 1 ≠ 0 := by positivity
        field_simp [hMbar_pos.ne', hden]
      have hmin_le : min δsub δsup ≤ δsup := min_le_right δsub δsup
      linarith only [ha, hb, hc, ht1, ht2, ht3, ht4, hsum_le, hcancel, hmin_le]
    linarith only [hmain, hδsup_pos, (abs_le.mp hpert).2]
  -- Initial comparison at q = Q and profile comparison c_s * φTilde ≤ φSup on [0, 1]
  have hQ_slice_w : ContDiffOn ℝ 1 (fun p ↦ w Q p) (Icc (0 : ℝ) 1) :=
    contDiffOn_slice_p_of_contDiffOn_one (hcd_w.of_le one_le_two) Q
  have hQ_slice_E : ContDiffOn ℝ 1 (fun p ↦ Esub Q p) (Icc (0 : ℝ) 1) :=
    contDiffOn_slice_p_of_contDiffOn_one (hEsub_cd2.of_le one_le_two) Q
  obtain ⟨t₀, ht₀_pos, ht₀_le⟩ :=
    exists_pos_mul_le_of_pos_Ioc_deriv_zero hQ_slice_w hQ_slice_E
      (hw0 Q) (by dsimp only [Esub]; rw [hφT0, zero_mul])
      (fun p hp ↦ by
        dsimp only [w]; rw [laminarStripHeight_apply]; linarith only [(hw_pos Q).1 p hp])
      (by
        have hp0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
        rw [← stripDerivP_apply, (stripJet_sub_laminar hω hs hcd_h hp0).2.1]
        linarith only [(hw_pos Q).2])
  obtain ⟨c_s, hcs_pos, hcs_le⟩ := exists_pos_mul_le_of_pos_Ioc_deriv_zero
    (hφS_cd2.of_le one_le_two) (hφT_cd2.of_le one_le_two) hφS0 hφT0 hφS_pos hφS'0
  obtain ⟨ell_lam, Λ_ell, β_ell, hell_pos, _, _, hell, htr_b, hb_ell⟩ :=
    djDiff_elliptic_bounds hω hs hh
  have hφT_nn : ∀ p ∈ Icc (0 : ℝ) 1, 0 ≤ φTilde p := fun p hp ↦ by
    rcases eq_or_lt_of_le hp.1 with rfl | hp_pos
    · rw [hφT0]
    · exact (hφT_pos p ⟨hp_pos, hp.2⟩).le
  have hφS_nn : ∀ p ∈ Icc (0 : ℝ) 1, 0 ≤ φSup p := fun p hp ↦ by
    rcases eq_or_lt_of_le hp.1 with rfl | hp_pos
    · rw [hφS0]
    · exact (hφS_pos p ⟨hp_pos, hp.2⟩).le
  -- Sliding method for every ε > 0: t₀ * Esub ≤ w + ε * Esup on [Q, ∞) × [0, 1]
  have hslide : ∀ ε > 0, ∀ q ≥ Q, ∀ p ∈ Icc (0 : ℝ) 1,
      t₀ * Esub q p ≤ w q p + ε * Esup q p := by
    intro ε hε
    let u : ℝ → ℝ → ℝ → ℝ := fun t q p ↦ w q p + ε * Esup q p - t * Esub q p
    have hu_cd2 : ∀ t : ℝ,
        ContDiffOn ℝ 2 (Function.uncurry (u t)) closedUnitStrip := fun t ↦
      (hcd_w.add (contDiffOn_const.mul hEsup_cd2)).sub (contDiffOn_const.mul hEsub_cd2)
    have hu0 : ∀ t q : ℝ, u t q 0 = 0 := fun t q ↦ by
      dsimp only [u, Esup, Esub]; rw [hw0 q, hφS0, hφT0]; ring
    have hu_L : ∀ t ≥ 0, ∀ q ≥ Q, ∀ p ∈ Ioo (0 : ℝ) 1,
        stripEllipticOp djDiffA11 (djDiffA12 h) (djDiffA22 h)
          (djDiffB1 ω s h) (djDiffB2 ω s h) (u t) q p < 0 := by
      intro t ht q hq p hp
      have hcd_wS : ContDiffOn ℝ 2 (Function.uncurry (fun q' p' ↦ w q' p' + ε * Esup q' p'))
          closedUnitStrip := hcd_w.add (contDiffOn_const.mul hEsup_cd2)
      have h1 := stripEllipticOp_add_smul (a₁₁ := djDiffA11) (a₁₂ := djDiffA12 h)
        (a₂₂ := djDiffA22 h) (b₁ := djDiffB1 ω s h) (b₂ := djDiffB2 ω s h)
        ε hcd_w hEsup_cd2 (q := q) hp
      have h2 := stripEllipticOp_add_smul (a₁₁ := djDiffA11) (a₁₂ := djDiffA12 h)
        (a₂₂ := djDiffA22 h) (b₁ := djDiffB1 ω s h) (b₂ := djDiffB2 ω s h)
        (-t) hcd_wS hEsub_cd2 (q := q) hp
      have hfun : (fun q' p' ↦ (w q' p' + ε * Esup q' p') + -t * Esub q' p') = u t := by
        ext q' p'; dsimp only [u]; ring
      rw [hfun] at h2
      rw [h2, h1, stripEllipticOp_djDiff_eq_zero hω hs hh hp, zero_add]
      have hsup := hL_Esup q hq p hp
      have hsub := hL_Esub q hq p hp
      nlinarith only [hε, ht, hsup, hsub]
    have hu_robin : ∀ t ≥ 0, ∀ q : ℝ,
        0 < stripDerivP (u t) q 1 / laminarDerivProfile Ω s 1 ^ 3 - u t q 1 := by
      intro t ht q
      have hp1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
      have hHp1_pos : 0 < laminarDerivProfile Ω s 1 :=
        laminarDerivProfile_pos (hs.radicand_pos hp1)
      have hdp : stripDerivP (u t) q 1 = stripDerivP w q 1 + ε * stripDerivP Esup q 1 -
          t * stripDerivP Esub q 1 := by
        have hd1 := (hasDerivWithinAt_p_of_contDiffOn_one (hcd_w.of_le one_le_two) hp1
          (q := q)).fun_add
          ((hasDerivWithinAt_p_of_contDiffOn_one (hEsup_cd2.of_le one_le_two) hp1
            (q := q)).const_mul ε)
        have hd2 := hd1.fun_sub
          ((hasDerivWithinAt_p_of_contDiffOn_one (hEsub_cd2.of_le one_le_two) hp1
            (q := q)).const_mul t)
        rw [stripDerivP_apply, hd2.derivWithin (uniqueDiffOn_Icc zero_lt_one 1 hp1)]
      rw [hdp]
      have hw_r : stripDerivP w q 1 / laminarDerivProfile Ω s 1 ^ 3 - w q 1 =
          djFlux2 Ω s h q 1 := by
        rw [(stripJet_sub_laminar hω hs hcd_h hp1).2.1]
        have h1 := djDivB_eq (Ω := Ω) (s := s) (h := h) (q := q) (p := 1)
          (hh.stripDerivP_ne_zero hp1) hHp1_pos.ne'
        have h2 := djDivB_top_eq hs hbern hh q
        dsimp only [w]; rw [laminarStripHeight_apply]; linarith only [h1, h2]
      have hw_r_nn : 0 ≤ stripDerivP w q 1 / laminarDerivProfile Ω s 1 ^ 3 - w q 1 := by
        rw [hw_r]; exact djFlux2_nonneg (hh.stripDerivP_pos hp1) hHp1_pos
      have hS_r : 0 < stripDerivP Esup q 1 / laminarDerivProfile Ω s 1 ^ 3 - Esup q 1 := by
        rw [(hEsup_jet q 1 hp1).2.1]
        dsimp only [Esup]
        have hfac : derivWithin φSup (Icc (0 : ℝ) 1) 1 * Real.exp (β * q) /
            laminarDerivProfile Ω s 1 ^ 3 - φSup 1 * Real.exp (β * q) =
            Real.exp (β * q) * (derivWithin φSup (Icc (0 : ℝ) 1) 1 /
              laminarDerivProfile Ω s 1 ^ 3 - φSup 1) := by ring
        rw [hfac]; exact mul_pos (Real.exp_pos _) (by linarith only [hφS_robin])
      have hT_r : stripDerivP Esub q 1 / laminarDerivProfile Ω s 1 ^ 3 - Esub q 1 < 0 := by
        rw [(hEsub_jet q 1 hp1).2.1]
        dsimp only [Esub]
        have hfac : derivWithin φTilde (Icc (0 : ℝ) 1) 1 * Real.exp (-lamTilde * q) /
            laminarDerivProfile Ω s 1 ^ 3 - φTilde 1 * Real.exp (-lamTilde * q) =
            Real.exp (-lamTilde * q) * (derivWithin φTilde (Icc (0 : ℝ) 1) 1 /
              laminarDerivProfile Ω s 1 ^ 3 - φTilde 1) := by ring
        rw [hfac]; exact mul_neg_of_pos_of_neg (Real.exp_pos _) (by linarith only [hφT_robin])
      have hlin : (stripDerivP w q 1 + ε * stripDerivP Esup q 1 - t * stripDerivP Esub q 1) /
          laminarDerivProfile Ω s 1 ^ 3 - u t q 1 =
          (stripDerivP w q 1 / laminarDerivProfile Ω s 1 ^ 3 - w q 1) +
            ε * (stripDerivP Esup q 1 / laminarDerivProfile Ω s 1 ^ 3 - Esup q 1) -
            t * (stripDerivP Esub q 1 / laminarDerivProfile Ω s 1 ^ 3 - Esub q 1) := by
        dsimp only [u]; ring
      rw [hlin]; nlinarith only [hw_r_nn, hε, hS_r, ht, hT_r]
    let S : Set ℝ := {t ∈ Icc 0 t₀ | ∀ q ≥ Q, ∀ p ∈ Icc (0 : ℝ) 1, 0 ≤ u t q p}
    have h0_mem : (0 : ℝ) ∈ S := ⟨⟨le_rfl, ht₀_pos.le⟩, fun q _ p hp ↦ by
      dsimp only [u, w, Esup]; rw [laminarStripHeight_apply, zero_mul, sub_zero]
      have h1 : 0 ≤ h q p - laminarHeightProfile Ω s p := sub_nonneg.mpr (hw_le q p hp)
      have h2 : 0 ≤ ε * (φSup p * Real.exp (β * q)) :=
        mul_nonneg hε.le (mul_nonneg (hφS_nn p hp) (Real.exp_pos _).le)
      linarith only [h1, h2]⟩
    have hS_bdd : BddAbove S := ⟨t₀, fun _ ht ↦ ht.1.2⟩
    let tstar : ℝ := sSup S
    have htstar_nn : 0 ≤ tstar := le_csSup hS_bdd h0_mem
    have htstar_le : tstar ≤ t₀ := csSup_le ⟨0, h0_mem⟩ fun _ ht ↦ ht.1.2
    have htstar_mem : tstar ∈ S := by
      refine ⟨⟨htstar_nn, htstar_le⟩, fun q hq p hp ↦ ?_⟩
      by_contra hneg
      push Not at hneg
      have hE_pos : 0 < Esub q p := by
        by_contra hE0
        push Not at hE0
        have hE_nn : 0 ≤ Esub q p := mul_nonneg (hφT_nn p hp) (Real.exp_pos _).le
        have hE_eq : Esub q p = 0 := le_antisymm hE0 hE_nn
        have h0 := h0_mem.2 q hq p hp
        dsimp only [u] at hneg h0; rw [hE_eq] at hneg h0; linarith only [hneg, h0]
      obtain ⟨t, ht_S, ht_gt⟩ := exists_lt_of_lt_csSup ⟨0, h0_mem⟩
        (show tstar - (-u tstar q p) / (2 * Esub q p) < tstar by
          have : 0 < (-u tstar q p) / (2 * Esub q p) :=
            div_pos (neg_pos.mpr hneg) (by positivity)
          linarith only [this])
      have hts := ht_S.2 q hq p hp
      have hdiff : u t q p - u tstar q p = (tstar - t) * Esub q p := by dsimp only [u]; ring
      have h1 : (tstar - t) * Esub q p < (-u tstar q p) / 2 := by
        have ha : tstar - t < (-u tstar q p) / (2 * Esub q p) := by linarith only [ht_gt]
        have hb := mul_lt_mul_of_pos_right ha hE_pos
        have hcancel : (-u tstar q p) / (2 * Esub q p) * Esub q p = (-u tstar q p) / 2 := by
          field_simp [hE_pos.ne']
        linarith only [hb, hcancel]
      linarith only [hts, hdiff, h1, hneg]
    have htstar_eq : tstar = t₀ := by
      by_contra hne_t
      have htstar_lt : tstar < t₀ := lt_of_le_of_ne htstar_le hne_t
      -- Choose R ≥ Q + 1 so ε * Esup ≥ (t₀ + 1) * Esub on [R, ∞) × [0, 1]
      let R : ℝ := max (Q + 1) (Real.log ((t₀ + 1) / (ε * c_s)) / (lamTilde + β) + 1)
      have hR_gt : Q < R := lt_of_lt_of_le (by linarith only []) (le_max_left _ _)
      have htail : ∀ t ≤ t₀, ∀ q ≥ R, ∀ p ∈ Icc (0 : ℝ) 1,
          (t₀ + 1 - t) * Esub q p ≤ u t q p := by
        intro t ht q hq p hp
        have hq_log : Real.log ((t₀ + 1) / (ε * c_s)) ≤ (lamTilde + β) * q := by
          have h1 : Real.log ((t₀ + 1) / (ε * c_s)) / (lamTilde + β) ≤ q :=
            (le_trans (by linarith only []) (le_max_right (Q + 1) _)).trans hq
          have h2 := (div_le_iff₀ (add_pos hlamTilde_pos hβ_pos)).mp h1
          linarith only [h2]
        have hexp_ge : (t₀ + 1) / (ε * c_s) ≤ Real.exp ((lamTilde + β) * q) := by
          rw [← Real.exp_log (by positivity : (0 : ℝ) < (t₀ + 1) / (ε * c_s))]
          exact Real.exp_le_exp.mpr hq_log
        have hmul_ec : t₀ + 1 ≤ ε * c_s * Real.exp ((lamTilde + β) * q) := by
          have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < ε * c_s)).mp hexp_ge
          linarith only [h1]
        have hmul_neg : (t₀ + 1) * Real.exp (-lamTilde * q) ≤ ε * c_s * Real.exp (β * q) := by
          have h1 := mul_le_mul_of_nonneg_right hmul_ec (Real.exp_pos (-lamTilde * q)).le
          have h2 : Real.exp ((lamTilde + β) * q) * Real.exp (-lamTilde * q) =
              Real.exp (β * q) := by rw [← Real.exp_add]; congr 1; ring
          have h3 : ε * c_s * Real.exp ((lamTilde + β) * q) * Real.exp (-lamTilde * q) =
              ε * c_s * Real.exp (β * q) := by rw [mul_assoc, h2]
          linarith only [h1, h3]
        have hdom : (t₀ + 1) * Esub q p ≤ ε * Esup q p := by
          dsimp only [Esub, Esup]
          have h1 := mul_le_mul_of_nonneg_right hmul_neg (hφT_nn p hp)
          have h2 := mul_le_mul_of_nonneg_left (hcs_le p hp)
            (mul_nonneg hε.le (Real.exp_pos (β * q)).le)
          linarith only [h1, h2]
        have hw_nn : 0 ≤ w q p := by
          dsimp only [w]; rw [laminarStripHeight_apply]; exact sub_nonneg.mpr (hw_le q p hp)
        dsimp only [u]; linarith only [hdom, hw_nn]
      -- Strict positivity of u tstar on [Q, ∞) × (0, 1]
      have hu_pos : ∀ q ≥ Q, ∀ p ∈ Ioc (0 : ℝ) 1, 0 < u tstar q p := by
        intro q hq p hp
        rcases eq_or_lt_of_le hq with rfl | hq_gt
        · have h1 := ht₀_le p (Ioc_subset_Icc_self hp)
          have hE_nn : 0 ≤ Esub Q p :=
            mul_nonneg (hφT_nn p (Ioc_subset_Icc_self hp)) (Real.exp_pos _).le
          have hS_pos : 0 < ε * Esup Q p :=
            mul_pos hε (mul_pos (hφS_pos p hp) (Real.exp_pos _))
          dsimp only [u]; nlinarith only [h1, hE_nn, hS_pos, htstar_le]
        · rcases eq_or_lt_of_le hp.2 with rfl | hp_lt1
          · -- Top boundary p = 1: Robin sign contradiction
            by_contra hle0
            have h0 : u tstar q 1 = 0 :=
              le_antisymm (not_lt.mp hle0) (htstar_mem.2 q hq 1 (right_mem_Icc.mpr zero_le_one))
            have hdp_nonpos : stripDerivP (u tstar) q 1 ≤ 0 := by
              have hd := hasDerivWithinAt_p_of_contDiffOn_one
                ((hu_cd2 tstar).of_le one_le_two) (right_mem_Icc.mpr zero_le_one) (q := q)
              have htend := hasDerivWithinAt_iff_tendsto_slope.mp hd
              have hne_bot : (𝓝[Icc (0 : ℝ) 1 \ {1}] (1 : ℝ)).NeBot := by
                rw [nhdsWithin_neBot]
                intro s hs
                obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhds_iff.mp hs
                refine ⟨1 - min (r / 2) (1 / 2), hr ?_, ?_, ?_⟩
                · rw [Metric.mem_ball, Real.dist_eq]
                  have h1 : min (r / 2) (1 / 2) > 0 := lt_min (by positivity) (by norm_num)
                  rw [show 1 - min (r / 2) (1 / 2) - 1 = -min (r / 2) (1 / 2) by ring, abs_neg,
                    abs_of_pos h1]
                  linarith only [hr_pos, min_le_left (r / 2) (1 / 2)]
                · have h1 : (0 : ℝ) < min (r / 2) (1 / 2) := lt_min (by positivity) (by norm_num)
                  exact ⟨by linarith only [min_le_right (r / 2) (1 / 2)], by linarith only [h1]⟩
                · intro heq
                  have h1 : 0 < min (r / 2) (1 / 2) := lt_min (by positivity) (by norm_num)
                  linarith only [h1, Set.mem_singleton_iff.mp heq]
              exact le_of_tendsto htend (eventually_nhdsWithin_of_forall fun p' hp' ↦ by
                rw [slope_def_field, h0, sub_zero]
                exact div_nonpos_of_nonneg_of_nonpos (htstar_mem.2 q hq p' hp'.1)
                  (sub_nonpos.mpr hp'.1.2))
            have hrob := hu_robin tstar htstar_nn q
            rw [h0, sub_zero] at hrob
            have hHp1_pos := pow_pos
              (laminarDerivProfile_pos (hs.radicand_pos (right_mem_Icc.mpr zero_le_one))) 3
            have hdp_pos : 0 < stripDerivP (u tstar) q 1 :=
              (div_pos_iff_of_pos_right hHp1_pos).mp hrob
            linarith only [hdp_nonpos, hdp_pos]
          · -- Interior (q, p) ∈ (Q, ∞) × (0, 1): strict supersolution cannot have local min
            by_contra hle0
            have h0 : u tstar q p = 0 :=
              le_antisymm (not_lt.mp hle0) (htstar_mem.2 q hq p (Ioc_subset_Icc_self hp))
            have hmin : IsLocalMin (Function.uncurry (u tstar)) (q, p) := by
              rw [IsLocalMin, IsMinFilter, Filter.Eventually]
              have hopen : IsOpen (Ioi Q ×ˢ Ioo (0 : ℝ) 1) := isOpen_Ioi.prod isOpen_Ioo
              exact Filter.mem_of_superset (hopen.mem_nhds ⟨hq_gt, ⟨hp.1, hp_lt1⟩⟩)
                fun z hz ↦ by
                  change u tstar q p ≤ u tstar z.1 z.2
                  rw [h0]; exact htstar_mem.2 z.1 hz.1.le z.2 (Ioo_subset_Icc_self hz.2)
            exact strip_not_interior_min_of_elliptic_lt_zero ⟨hp.1, hp_lt1⟩ hell_pos
              (hu_cd2 tstar) (hell q p (Ioc_subset_Icc_self hp))
              (hu_L tstar htstar_nn q hq p ⟨hp.1, hp_lt1⟩) hmin
      -- Strict bottom normal derivative on [Q, R]
      have hup_pos : ∀ q ∈ Icc Q R, 0 < stripDerivP (u tstar) q 0 := by
        intro q hq
        rcases eq_or_lt_of_le hq.1 with rfl | hq_gt
        · -- At q = Q: u tstar Q p ≥ ε * Esup Q p, compare slopes at p = 0
          have hd_u := hasDerivWithinAt_p_of_contDiffOn_one
            ((hu_cd2 tstar).of_le one_le_two) (left_mem_Icc.mpr zero_le_one) (q := Q)
          have hd_S := (hasDerivWithinAt_p_of_contDiffOn_one
            (hEsup_cd2.of_le one_le_two) (left_mem_Icc.mpr zero_le_one) (q := Q)).const_mul ε
          have hne_bot : (𝓝[Icc (0 : ℝ) 1 \ {0}] (0 : ℝ)).NeBot := by
            rw [nhdsWithin_neBot]
            intro s hs
            obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhds_iff.mp hs
            have hm_pos : 0 < min (r / 2) (1 / 2) := lt_min (by positivity) (by norm_num)
            refine ⟨min (r / 2) (1 / 2), hr ?_, ⟨hm_pos.le,
              (min_le_right _ _).trans (by norm_num)⟩, hm_pos.ne'⟩
            rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hm_pos]
            linarith only [hr_pos, min_le_left (r / 2) (1 / 2)]
          have hge := le_of_tendsto_of_tendsto (hasDerivWithinAt_iff_tendsto_slope.mp hd_S)
            (hasDerivWithinAt_iff_tendsto_slope.mp hd_u)
            (eventually_nhdsWithin_of_forall fun p' hp' ↦ by
              have hp'_pos : 0 < p' := lt_of_le_of_ne hp'.1.1 (Ne.symm hp'.2)
              rw [slope_def_field, slope_def_field, hu0, sub_zero, sub_zero,
                show ε * Esup Q 0 = 0 by dsimp only [Esup]; rw [hφS0, zero_mul, mul_zero],
                sub_zero]
              refine div_le_div_of_nonneg_right ?_ hp'_pos.le
              have h1 := ht₀_le p' hp'.1
              have hE_nn : 0 ≤ Esub Q p' := mul_nonneg (hφT_nn p' hp'.1) (Real.exp_pos _).le
              dsimp only [u]; nlinarith only [h1, hE_nn, htstar_le])
          rw [(hEsup_jet Q 0 (left_mem_Icc.mpr zero_le_one)).2.1] at hge
          have hS'_pos : 0 < ε * (derivWithin φSup (Icc (0 : ℝ) 1) 0 * Real.exp (β * Q)) :=
            mul_pos hε (mul_pos hφS'0 (Real.exp_pos _))
          linarith only [hge, hS'_pos]
        · -- At q ∈ (Q, R]: Hopf lemma at bottom boundary on (Q, R + 1)
          exact strip_hopf_bot (q₁ := Q) (q₂ := R + 1) (q₀ := q)
            ⟨hq_gt, by linarith only [hq.2]⟩ hell_pos (hu_cd2 tstar)
            (fun q' _ p' hp' ↦ hell q' p' (Ioo_subset_Icc_self hp'))
            (fun q' _ p' hp' ↦ (htr_b q' p' (Ioo_subset_Icc_self hp')).2.2)
            (fun q' _ p' hp' ↦ hb_ell q' p' (Ioo_subset_Icc_self hp'))
            (fun q' hq' p' hp' ↦ (hu_L tstar htstar_nn q' hq'.1.le p' hp').le)
            (fun q' hq' p' hp' ↦ hu_pos q' hq'.1.le p' (Ioo_subset_Ioc_self hp'))
            (hu0 tstar q)
      -- Compactness lower bound on [Q, R] × [0, 1] contradicts maximality of tstar
      obtain ⟨η, hη_pos, hη_le⟩ :=
        exists_pos_mul_le_on_rect (lamTilde := lamTilde) ((hu_cd2 tstar).of_le one_le_two)
          (hφT_cd2.of_le one_le_two) (hu0 tstar) hφT0
          (fun q hq p hp ↦ hu_pos q hq.1 p hp) hup_pos
      let η' : ℝ := min η (t₀ - tstar)
      have hη'_pos : 0 < η' := lt_min hη_pos (sub_pos.mpr htstar_lt)
      have hmem' : tstar + η' ∈ S := by
        refine ⟨⟨by linarith only [htstar_nn, hη'_pos],
          by linarith only [min_le_right η (t₀ - tstar)]⟩, fun q hq p hp ↦ ?_⟩
        by_cases hqR : q ≤ R
        · have h1 := hη_le q ⟨hq, hqR⟩ p hp
          have h2 : η' * Esub q p ≤ η * Esub q p :=
            mul_le_mul_of_nonneg_right (min_le_left _ _)
              (mul_nonneg (hφT_nn p hp) (Real.exp_pos _).le)
          have hdiff : u (tstar + η') q p = u tstar q p - η' * Esub q p := by
            dsimp only [u]; ring
          have h1' : η * Esub q p ≤ u tstar q p := by dsimp only [Esub]; linarith only [h1]
          linarith only [h1', h2, hdiff]
        · push Not at hqR
          have h1 := htail (tstar + η')
            (by linarith only [min_le_right η (t₀ - tstar)]) q hqR.le p hp
          have h2 : 0 ≤ (t₀ + 1 - (tstar + η')) * Esub q p :=
            mul_nonneg (by linarith only [min_le_right η (t₀ - tstar)])
              (mul_nonneg (hφT_nn p hp) (Real.exp_pos _).le)
          linarith only [h1, h2]
      have hle_s := le_csSup hS_bdd hmem'
      linarith only [hle_s, hη'_pos]
    intro q hq p hp
    have h1 := htstar_mem.2 q hq p hp
    rw [htstar_eq] at h1
    dsimp only [u] at h1; linarith only [h1]
  -- Let ε → 0⁺ at p = 1: t₀ * φTilde 1 * e^{-lamTilde q} ≤ w q 1 ≤ C_rem * e^{-lam' q}
  have hlower : ∀ q ≥ Q, t₀ * φTilde 1 * Real.exp (-lamTilde * q) ≤ w q 1 := fun q hq ↦
    le_of_forall_pos_le_add fun δ hδ ↦ by
      have hp1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
      have hS1_pos : 0 < Esup q 1 := mul_pos (hφS_pos 1 (right_mem_Ioc.mpr zero_lt_one))
        (Real.exp_pos _)
      have h1 := hslide (δ / Esup q 1) (div_pos hδ hS1_pos) q hq 1 hp1
      rw [div_mul_cancel₀ _ hS1_pos.ne'] at h1
      dsimp only [Esub] at h1; linarith only [h1]
  have hφT1_pos : 0 < φTilde 1 := hφT_pos 1 (right_mem_Ioc.mpr zero_lt_one)
  let q_big : ℝ := max Q (Real.log ((C_rem + 1) / (t₀ * φTilde 1)) / (lam' - lamTilde) + 1)
  have hq_ge_Q : Q ≤ q_big := le_max_left _ _
  have hq_ge_qrem : q_rem ≤ q_big := hQ_ge_qrem.trans hq_ge_Q
  have hlo := hlower q_big hq_ge_Q
  have hhi := (le_abs_self _).trans (hdec q_big hq_ge_qrem 1 (right_mem_Icc.mpr zero_le_one))
  have hw_eq : w q_big 1 = h q_big 1 - laminarHeightProfile Ω s 1 := by
    dsimp only [w]; rw [laminarStripHeight_apply]
  have hlog : Real.log ((C_rem + 1) / (t₀ * φTilde 1)) < (lam' - lamTilde) * q_big := by
    have h1 : Real.log ((C_rem + 1) / (t₀ * φTilde 1)) / (lam' - lamTilde) < q_big :=
      lt_of_lt_of_le (by linarith only []) (le_max_right Q _)
    have h2 := (div_lt_iff₀ (sub_pos.mpr hT_lt_lam')).mp h1
    linarith only [h2]
  have hexp_gt : (C_rem + 1) / (t₀ * φTilde 1) < Real.exp ((lam' - lamTilde) * q_big) := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < (C_rem + 1) / (t₀ * φTilde 1))]
    exact Real.exp_lt_exp.mpr hlog
  have hmul_gt : C_rem + 1 < t₀ * φTilde 1 * Real.exp ((lam' - lamTilde) * q_big) := by
    have h1 := (div_lt_iff₀ (mul_pos ht₀_pos hφT1_pos)).mp hexp_gt
    linarith only [h1]
  have hmul_neg := mul_lt_mul_of_pos_right hmul_gt (Real.exp_pos (-lam' * q_big))
  have hexp_comb : Real.exp ((lam' - lamTilde) * q_big) * Real.exp (-lam' * q_big) =
      Real.exp (-lamTilde * q_big) := by rw [← Real.exp_add]; congr 1; ring
  have hcontra : C_rem * Real.exp (-lam' * q_big) <
      t₀ * φTilde 1 * Real.exp (-lamTilde * q_big) := by
    have h1 : t₀ * φTilde 1 * Real.exp ((lam' - lamTilde) * q_big) * Real.exp (-lam' * q_big) =
        t₀ * φTilde 1 * Real.exp (-lamTilde * q_big) := by rw [mul_assoc, hexp_comb]
    nlinarith only [hmul_neg, h1, Real.exp_pos (-lam' * q_big)]
  linarith only [hlo, hhi, hw_eq, hcontra]

end UniqueContinuation

end WaterWave

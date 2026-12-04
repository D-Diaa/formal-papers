module

public import PaperLib.Analysis.RotationalWaterWaves.SolitaryProfile
public import PaperLib.Analysis.RotationalWaterWaves.StripRemainder
public import PaperLib.Analysis.RotationalWaterWaves.StripUniqueCont

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Proof of Hur's Exponential Far-Field Decay and Asymptotics Theorem

This module completes Steps 7 and 9 of the pure-proof under standard Lean axioms of
`WaterWave.hur_solitary_strip_asymptotics`:

1. `remainder_H2_qq_qp_decay`: applies the divergence-form strip Caccioppoli inequality
   (`WaterWave.caccioppoli_divergence_strip`) to the remainder
   $f(q, p) = h(q, p) - H(p; s) - a \varphi_1(p) e^{-\lambda_1 q}$, upgrading its unit-box $H^1$
   decay at rate $\sigma \in (\lambda_1, 2 \lambda_1)$ to unit-box $(f_{qq}, f_{qp})$ $L^2$ decay.
2. `remainder_H2_box_decay`: uses the linearized vertical PDE identity (`WaterWave.djSecondP_eq`
   and `WaterWave.stripJet_eigenmodeStrip`) to include $f_{pp}$ and establish full unit-box $H^2$
   exponential decay of $f$ at rate $\sigma$.
3. `WaterWave.hur_solitary_strip_asymptotics_proof`: upgrades the unit-box $H^2$ remainder bound to
   uniform $C^1(\overline{S})$ decay at rate $\lambda_1' \in (\lambda_1, \sigma)$ via
   `WaterWave.sup_exp_of_H1_exp_and_lipschitz`, packages `WaterWave.IsSolitaryAsymptoticExpansion`,
   and proves $a \ne 0$ whenever $h \not\equiv H(\cdot; s)$ via
   `WaterWave.not_super_lam_decay_of_ne_laminar`.

## Main declarations

- `WaterWave.hur_solitary_strip_asymptotics_proof`: complete proof under standard Lean axioms of
  `WaterWave.hur_solitary_strip_asymptotics`.
-/

@[expose] public section

namespace WaterWave

open Filter MeasureTheory Set intervalIntegral
open scoped Topology

section RemainderBootstrap

private lemma stripJet_rem {γ : ℝ} {ω : ℝ → ℝ} (hω : IsStripHolderVorticity γ ω)
    {r s lam : ℝ} {φ : ℝ → ℝ} (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s)
    (hpe : IsPrincipalDispersionEigenpair (vorticityPrimitive ω) s lam φ)
    {h : ℝ → ℝ → ℝ} (hh : IsDubreilJacotinHeightSolution γ ω r h) (a : ℝ) :
    let Ω := vorticityPrimitive ω
    let e := eigenmodeStrip lam a φ
    let rem : ℝ → ℝ → ℝ := fun q p ↦ h q p - laminarHeightProfile Ω s p - e q p
    ContDiffOn ℝ 2 (Function.uncurry rem) closedUnitStrip ∧
    ∀ {q p : ℝ}, p ∈ Icc (0 : ℝ) 1 →
      stripDerivQ rem q p = stripDerivQ h q p - stripDerivQ e q p ∧
      stripDerivP rem q p =
        (stripDerivP h q p - laminarDerivProfile Ω s p) - stripDerivP e q p ∧
      stripDerivQQ rem q p = stripDerivQQ h q p - stripDerivQQ e q p ∧
      stripDerivQP rem q p = stripDerivQP h q p - stripDerivQP e q p ∧
      stripDerivPP rem q p =
        (stripDerivPP h q p - ω p * laminarDerivProfile Ω s p ^ 3) - stripDerivPP e q p := by
  intro Ω e rem
  let w : ℝ → ℝ → ℝ := fun q p ↦ h q p - laminarStripHeight Ω s q p
  have hcd_h := hh.memStripC2Holder.contDiffOn
  have hcd_w : ContDiffOn ℝ 2 (Function.uncurry w) closedUnitStrip :=
    hcd_h.sub (memStripC2Holder_laminarStripHeight hω hs).contDiffOn
  have hcd_e : ContDiffOn ℝ 2 (Function.uncurry e) closedUnitStrip :=
    contDiffOn_two_eigenmodeStrip hω.continuousOn hs hpe a
  have hrem_eq : rem = fun q p ↦ w q p - e q p := by
    ext q p; dsimp only [rem, w]; rw [laminarStripHeight_apply]
  have hcd_rem : ContDiffOn ℝ 2 (Function.uncurry rem) closedUnitStrip := by
    rw [hrem_eq]; exact hcd_w.sub hcd_e
  refine ⟨hcd_rem, fun {q p} hp ↦ ?_⟩
  have hq_all : ∀ q' : ℝ, stripDerivQ rem q' p = stripDerivQ w q' p - stripDerivQ e q' p := by
    intro q'
    have hd : HasDerivAt (fun x ↦ rem x p) (stripDerivQ w q' p - stripDerivQ e q' p) q' := by
      have h1 := (hasDerivAt_q_of_contDiffOn_one (hcd_w.of_le one_le_two) hp (q := q')).fun_sub
        (hasDerivAt_q_of_contDiffOn_one (hcd_e.of_le one_le_two) hp (q := q'))
      rw [hrem_eq]; exact h1
    rw [stripDerivQ_apply, hd.deriv]
  have hp_all : ∀ q' : ℝ, ∀ p' ∈ Icc (0 : ℝ) 1,
      stripDerivP rem q' p' = stripDerivP w q' p' - stripDerivP e q' p' := by
    intro q' p' hp'
    have hd : HasDerivWithinAt (fun τ ↦ rem q' τ)
        (stripDerivP w q' p' - stripDerivP e q' p') (Icc (0 : ℝ) 1) p' := by
      have h1 := (hasDerivWithinAt_p_of_contDiffOn_one (hcd_w.of_le one_le_two) hp'
        (q := q')).fun_sub
        (hasDerivWithinAt_p_of_contDiffOn_one (hcd_e.of_le one_le_two) hp' (q := q'))
      rw [hrem_eq]; exact h1
    rw [stripDerivP_apply, hd.derivWithin (uniqueDiffOn_Icc zero_lt_one p' hp')]
  have hqq : stripDerivQQ rem q p = stripDerivQQ w q p - stripDerivQQ e q p := by
    have hd : HasDerivAt (fun x ↦ stripDerivQ rem x p)
        (stripDerivQQ w q p - stripDerivQQ e q p) q := by
      have h1 := (hasDerivAt_q_of_contDiffOn_one (contDiffOn_stripDerivQ_of_contDiffOn_two hcd_w)
        hp (q := q)).fun_sub
        (hasDerivAt_q_of_contDiffOn_one (contDiffOn_stripDerivQ_of_contDiffOn_two hcd_e) hp
          (q := q))
      exact h1.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ hq_all x)
    rw [stripDerivQQ_apply, hd.deriv]
  have hqp : stripDerivQP rem q p = stripDerivQP w q p - stripDerivQP e q p := by
    have hd : HasDerivAt (fun x ↦ stripDerivP rem x p)
        (stripDerivQP w q p - stripDerivQP e q p) q := by
      have h1 := (hasDerivAt_q_of_contDiffOn_one (contDiffOn_stripDerivP_of_contDiffOn_two hcd_w)
        hp (q := q)).fun_sub
        (hasDerivAt_q_of_contDiffOn_one (contDiffOn_stripDerivP_of_contDiffOn_two hcd_e) hp
          (q := q))
      exact h1.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ hp_all x p hp)
    rw [stripDerivQP_apply, hd.deriv]
  have hpp : stripDerivPP rem q p = stripDerivPP w q p - stripDerivPP e q p := by
    have hd : HasDerivWithinAt (fun τ ↦ stripDerivP rem q τ)
        (stripDerivPP w q p - stripDerivPP e q p) (Icc (0 : ℝ) 1) p := by
      have h1 := (hasDerivWithinAt_p_of_contDiffOn_one
        (contDiffOn_stripDerivP_of_contDiffOn_two hcd_w) hp (q := q)).fun_sub
        (hasDerivWithinAt_p_of_contDiffOn_one
          (contDiffOn_stripDerivP_of_contDiffOn_two hcd_e) hp (q := q))
      exact h1.congr (fun τ hτ ↦ hp_all q τ hτ) (hp_all q p hp)
    rw [stripDerivPP_apply, hd.derivWithin (uniqueDiffOn_Icc zero_lt_one p hp)]
  have hjw := stripJet_sub_laminar hω hs hcd_h (q := q) hp
  exact ⟨by rw [hq_all q, hjw.1], by rw [hp_all q p hp, hjw.2.1], by rw [hqq, hjw.2.2.1],
    by rw [hqp, hjw.2.2.2.1], by rw [hpp, hjw.2.2.2.2]⟩

private lemma continuousOn_stripJet_two {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 (Function.uncurry f) closedUnitStrip) :
    ContinuousOn (Function.uncurry (stripDerivQ f)) closedUnitStrip ∧
    ContinuousOn (Function.uncurry (stripDerivP f)) closedUnitStrip ∧
    ContinuousOn (Function.uncurry (stripDerivQQ f)) closedUnitStrip ∧
    ContinuousOn (Function.uncurry (stripDerivQP f)) closedUnitStrip ∧
    ContinuousOn (Function.uncurry (stripDerivPP f)) closedUnitStrip :=
  ⟨continuousOn_stripDerivQ_of_contDiffOn_one (hf.of_le one_le_two),
    continuousOn_stripDerivP_of_contDiffOn_one (hf.of_le one_le_two),
    continuousOn_stripDerivQ_of_contDiffOn_one (contDiffOn_stripDerivQ_of_contDiffOn_two hf),
    continuousOn_stripDerivQ_of_contDiffOn_one (contDiffOn_stripDerivP_of_contDiffOn_two hf),
    continuousOn_stripDerivP_of_contDiffOn_one (contDiffOn_stripDerivP_of_contDiffOn_two hf)⟩

private lemma intervalIntegrable_slice_p {F : ℝ → ℝ → ℝ} {g : ℝ × ℝ → ℝ}
    (hg : ContinuousOn g closedUnitStrip) (hge : ∀ q p, g (q, p) = F q p) (q : ℝ) :
    IntervalIntegrable (fun p ↦ F q p) volume 0 1 :=
  ((hg.comp ((continuousOn_const (c := q)).prodMk continuousOn_id)
    fun _ hp ↦ ⟨mem_univ _, hp⟩).congr fun p _ ↦ (hge q p).symm).intervalIntegrable_of_Icc
    zero_le_one

private lemma remainder_H2_qq_qp_decay {γ : ℝ} {ω : ℝ → ℝ}
    (hω : IsStripHolderVorticity γ ω)
    {r s lam : ℝ} {φ : ℝ → ℝ} (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s)
    (hdisp : laminarDispersionIntegral (vorticityPrimitive ω) s < 1)
    (hbern : laminarBernoulli (vorticityPrimitive ω) s = r)
    (hpe : IsPrincipalDispersionEigenpair (vorticityPrimitive ω) s lam φ)
    {h : ℝ → ℝ → ℝ} (hh : IsDubreilJacotinHeightSolution γ ω r h)
    {a σ C₁ Q₁ μ Cμ Qμ : ℝ} (hσ_pos : 0 < σ) (hμ_pos : 0 < μ)
    (h2σ_le_4μ : 2 * σ ≤ 4 * μ)
    (hC₁_pos : 0 < C₁) (hQ₁_nn : 0 ≤ Q₁) (hCμ_pos : 0 < Cμ)
    (hH1_rem : ∀ q₀ ≥ Q₁,
      let Ω := vorticityPrimitive ω
      let rem : ℝ → ℝ → ℝ := fun q p ↦
        h q p - laminarHeightProfile Ω s p - eigenmodeStrip lam a φ q p
      (∫ q in q₀..(q₀ + 1), ∫ p in (0 : ℝ)..1,
        (rem q p ^ 2 + stripDerivQ rem q p ^ 2 + stripDerivP rem q p ^ 2)) ≤
        C₁ * Real.exp (-2 * σ * q₀))
    (hC1_μ : ∀ q ≥ Qμ, ∀ p ∈ Icc (0 : ℝ) 1,
      |h q p - laminarHeightProfile (vorticityPrimitive ω) s p| ≤ Cμ * Real.exp (-μ * q) ∧
      |stripDerivQ h q p| ≤ Cμ * Real.exp (-μ * q) ∧
      |stripDerivP h q p - laminarDerivProfile (vorticityPrimitive ω) s p| ≤
        Cμ * Real.exp (-μ * q))
    (hH2_μ : ∀ q₀ ≥ Qμ,
      (∫ q in q₀..(q₀ + 1), ∫ p in (0 : ℝ)..1,
        (stripDerivQQ h q p ^ 2 + stripDerivQP h q p ^ 2 +
          (stripDerivPP h q p -
            ω p * laminarDerivProfile (vorticityPrimitive ω) s p ^ 3) ^ 2)) ≤
        Cμ * Real.exp (-2 * μ * q₀)) :
    ∃ C₂ Q₂ : ℝ, 0 < C₂ ∧ max (Q₁ + 1) (Qμ + 1) ≤ Q₂ ∧
      let Ω := vorticityPrimitive ω
      let rem : ℝ → ℝ → ℝ := fun q p ↦
        h q p - laminarHeightProfile Ω s p - eigenmodeStrip lam a φ q p
      ∀ q₀ ≥ Q₂,
        (∫ q in q₀..(q₀ + 1), ∫ p in (0 : ℝ)..1,
          (stripDerivQQ rem q p ^ 2 + stripDerivQP rem q p ^ 2)) ≤
          C₂ * Real.exp (-2 * σ * q₀) := by
  set Ω := vorticityPrimitive ω
  have hΩ := continuousOn_vorticityPrimitive_Icc hω.continuousOn
  have hHp_cont := continuousOn_laminarDerivProfile hΩ hs
  let e : ℝ → ℝ → ℝ := eigenmodeStrip lam a φ
  let rem : ℝ → ℝ → ℝ := fun q p ↦ h q p - laminarHeightProfile Ω s p - e q p
  obtain ⟨hcd_rem, hjet_rem⟩ := stripJet_rem hω hs hpe hh a
  have hcd_h := hh.memStripC2Holder.contDiffOn
  have hcd_e := contDiffOn_two_eigenmodeStrip hω.continuousOn hs hpe a
  obtain ⟨C₀, hC₀_pos, hcacc⟩ := caccioppoli_divergence_strip hΩ hs hdisp
  obtain ⟨C_F, hCF_pos, hCF⟩ := exists_djFlux_quad_bounds hω hs hh
  obtain ⟨hcF1, hcF2, hcF1q, hcF2q, _, _, hcAq, hcBp⟩ := continuousOn_djFluxes hω hs hh
  have hHp_s : ContinuousOn (fun z : ℝ × ℝ ↦ laminarDerivProfile Ω s z.2) closedUnitStrip :=
    hHp_cont.comp (continuousOn_snd (s := closedUnitStrip)) fun _ hz ↦ hz.2
  obtain ⟨hc_remq, hc_remp, hc_remqq, hc_remqp, _⟩ := continuousOn_stripJet_two hcd_rem
  obtain ⟨_, _, hc_wqq, hc_wqp, hc_hpp⟩ := continuousOn_stripJet_two hcd_h
  have hc_wpp : ContinuousOn (fun z : ℝ × ℝ ↦ stripDerivPP h z.1 z.2 -
      ω z.2 * laminarDerivProfile Ω s z.2 ^ 3) closedUnitStrip :=
    hc_hpp.sub
      ((hω.continuousOn.comp (continuousOn_snd (s := closedUnitStrip)) fun _ hz ↦ hz.2).mul
        (hHp_s.pow 3))
  obtain ⟨_, _, hc_eqq, _, _⟩ := continuousOn_stripJet_two hcd_e
  let Aq_rem : ℝ → ℝ → ℝ := fun q p ↦
    djDivAQ h q p - stripDerivQQ e q p / laminarDerivProfile Ω s p
  let Bp_rem : ℝ → ℝ → ℝ := fun q p ↦
    djDivBP ω h q p + lam ^ 2 * e q p / laminarDerivProfile Ω s p
  have hcAq_rem : ContinuousOn (Function.uncurry Aq_rem) closedUnitStrip :=
    hcAq.sub (hc_eqq.div hHp_s fun _ hz ↦ (laminarDerivProfile_pos (hs.radicand_pos hz.2)).ne')
  have hcBp_rem : ContinuousOn (Function.uncurry Bp_rem) closedUnitStrip :=
    hcBp.add ((continuousOn_const.mul hcd_e.continuousOn).div hHp_s fun _ hz ↦
      (laminarDerivProfile_pos (hs.radicand_pos hz.2)).ne')
  have hslice_int := @intervalIntegrable_slice_p
  let Q₂ : ℝ := max (Q₁ + 1) (Qμ + 1)
  have hQ₂_nn : 0 ≤ Q₂ := le_trans (by linarith) (le_max_left _ _)
  let C_G : ℝ := 48 * C_F ^ 2 * Cμ ^ 3 * Real.exp (4 * μ)
  let C₂ : ℝ := C₀ * (3 * C₁ * Real.exp (2 * σ) + C_G)
  refine ⟨C₂, Q₂, by positivity, le_rfl, fun q₀ hq₀ ↦ ?_⟩
  have hq₀_nn : 0 ≤ q₀ := hQ₂_nn.trans hq₀
  have hc_est := hcacc rem (djFlux1 Ω s h) (djFlux2 Ω s h) (djFlux1Q Ω s h) (djFlux2Q Ω s h)
    Aq_rem Bp_rem hcd_rem hcF1 hcF2 hcF1q hcF2q hcAq_rem hcBp_rem
    (fun q p hp ↦ hasDerivAt_djFlux1_q hs hh hp)
    (fun q p hp ↦ hasDerivAt_djFlux2_q hs hh hp)
    (fun q p hp ↦ by
      have hHp_ne : laminarDerivProfile Ω s p ≠ 0 :=
        (laminarDerivProfile_pos (hs.radicand_pos hp)).ne'
      have hfun : (fun q' ↦ stripDerivQ rem q' p / laminarDerivProfile Ω s p -
          djFlux1 Ω s h q' p) =
          fun q' ↦ djDivA h q' p - stripDerivQ e q' p / laminarDerivProfile Ω s p := by
        ext q'
        rw [(hjet_rem hp).1, sub_div, sub_right_comm,
          djDivA_eq (hh.stripDerivP_ne_zero hp) hHp_ne]
      rw [hfun]
      have hd_eq : HasDerivAt (fun q' ↦ stripDerivQ e q' p / laminarDerivProfile Ω s p)
          (stripDerivQQ e q p / laminarDerivProfile Ω s p) q :=
        (hasDerivAt_q_of_contDiffOn_one (contDiffOn_stripDerivQ_of_contDiffOn_two hcd_e) hp
          (q := q)).div_const _
      exact (hasDerivAt_djDivA_q hh hp).fun_sub hd_eq)
    (fun q p hp ↦ by
      have hcongr : EqOn (fun p' ↦ stripDerivP rem q p' / laminarDerivProfile Ω s p' ^ 3 -
          djFlux2 Ω s h q p')
          (fun p' ↦ djDivB Ω s h q p' - (a * Real.exp (-lam * q)) *
            (derivWithin φ (Icc (0 : ℝ) 1) p' / laminarDerivProfile Ω s p' ^ 3))
          (Icc (0 : ℝ) 1) := by
        intro p' hp'; dsimp only
        have hHp_ne : laminarDerivProfile Ω s p' ≠ 0 :=
          (laminarDerivProfile_pos (hs.radicand_pos hp')).ne'
        rw [(hjet_rem hp').2.1, sub_div, sub_right_comm,
          djDivB_eq (hh.stripDerivP_ne_zero hp') hHp_ne,
          (stripJet_eigenmodeStrip hω.continuousOn hs hpe a hp').2.1]
        ring
      have hd_ep : HasDerivWithinAt (fun p' ↦ (a * Real.exp (-lam * q)) *
            (derivWithin φ (Icc (0 : ℝ) 1) p' / laminarDerivProfile Ω s p' ^ 3))
          (-(lam ^ 2 * e q p / laminarDerivProfile Ω s p)) (Icc (0 : ℝ) 1) p := by
        refine ((hpe.robin.2.2.2.2 p hp).const_mul (a * Real.exp (-lam * q))).congr_deriv ?_
        dsimp only [e]; rw [eigenmodeStrip_apply]; ring
      have hd_sub := (hasDerivWithinAt_djDivB_p hω hs hh hp (q := q)).fun_sub hd_ep
      exact (hd_sub.congr_deriv (by dsimp only [Bp_rem]; ring)).congr hcongr (hcongr hp))
    (fun q p hp ↦ by
      have heqq := (stripJet_eigenmodeStrip hω.continuousOn hs hpe a (q := q) hp).2.2.1
      have hzero := djDivAQ_add_djDivBP_eq_zero hω hh (q := q) hp
      have he_eq : stripDerivQQ e q p = lam ^ 2 * e q p := by
        rw [heqq]; dsimp only [e]; rw [eigenmodeStrip_apply]; ring
      dsimp only [Aq_rem, Bp_rem]; rw [he_eq]; linarith)
    (fun q ↦ by
      have hp1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
      have hHp1_ne : laminarDerivProfile Ω s 1 ≠ 0 :=
        (laminarDerivProfile_pos (hs.radicand_pos hp1)).ne'
      rw [(hjet_rem hp1).2.1, sub_div, sub_right_comm,
        djDivB_eq (hh.stripDerivP_ne_zero hp1) hHp1_ne, djDivB_top_eq hs hbern hh q,
        (stripJet_eigenmodeStrip hω.continuousOn hs hpe a hp1).2.1, hpe.robin.2.2.2.1]
      dsimp only [rem, e, Ω]; rw [eigenmodeStrip_apply]
      dsimp only [Ω] at hHp1_ne
      field_simp [hHp1_ne])
    (fun q ↦ by
      dsimp only [rem, e]
      rw [hh.bot_zero q, laminarHeightProfile_zero, eigenmodeStrip_apply, hpe.robin.2.2.1]
      ring)
    q₀
  set aI := q₀ - 1
  set bI := q₀ + 2
  have hab : aI ≤ bI := by dsimp only [aI, bI]; linarith
  have hsubR : Icc aI bI ×ˢ Icc (0 : ℝ) 1 ⊆ closedUnitStrip :=
    fun _ hz ↦ ⟨mem_univ _, hz.2⟩
  have hχ2_c :
      ContinuousOn (fun z : ℝ × ℝ ↦ stripCutoff (z.1 - q₀) ^ 2) closedUnitStrip :=
    ((continuous_stripCutoff.comp (continuous_id.sub continuous_const)).pow 2).comp_continuousOn
      continuousOn_fst
  -- Drop cutoff on [q₀, q₀ + 1]
  have hbox_le_cut : (∫ q in q₀..(q₀ + 1), ∫ p in (0 : ℝ)..1,
        (stripDerivQQ rem q p ^ 2 + stripDerivQP rem q p ^ 2)) ≤
      ∫ q in aI..bI, ∫ p in (0 : ℝ)..1,
        stripCutoff (q - q₀) ^ 2 * (stripDerivQQ rem q p ^ 2 + stripDerivQP rem q p ^ 2) := by
    have hcF := continuousOn_intervalIntegral_p_of_eq
      (F := fun q p ↦ stripCutoff (q - q₀) ^ 2 *
        (stripDerivQQ rem q p ^ 2 + stripDerivQP rem q p ^ 2))
      ((hχ2_c.mul ((hc_remqq.pow 2).add (hc_remqp.pow 2))).mono hsubR)
      (fun _ _ ↦ by
        simp only [Pi.mul_apply, Pi.add_apply, Pi.pow_apply, Function.uncurry_apply_pair]; rfl)
    have hnn : ∀ t₁ t₂ : ℝ, t₁ ≤ t₂ →
        0 ≤ ∫ q in t₁..t₂, ∫ p in (0 : ℝ)..1,
          stripCutoff (q - q₀) ^ 2 * (stripDerivQQ rem q p ^ 2 + stripDerivQP rem q p ^ 2) :=
      fun t₁ t₂ ht ↦ intervalIntegral.integral_nonneg ht fun _ _ ↦
        intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ by positivity
    have hadj1 := intervalIntegral.integral_add_adjacent_intervals
      ((hcF.mono (Icc_subset_Icc_right (by dsimp only [bI]; linarith : q₀ ≤ bI)))
        |>.intervalIntegrable_of_Icc (μ := volume) (by dsimp only [aI]; linarith))
      ((hcF.mono (Icc_subset_Icc (by dsimp only [aI]; linarith) (by dsimp only [bI]; linarith)))
        |>.intervalIntegrable_of_Icc (μ := volume) (by linarith : q₀ ≤ q₀ + 1))
    have hadj2 := intervalIntegral.integral_add_adjacent_intervals
      ((hcF.mono (Icc_subset_Icc_right (by dsimp only [bI]; linarith : q₀ + 1 ≤ bI)))
        |>.intervalIntegrable_of_Icc (μ := volume) (by dsimp only [aI]; linarith))
      ((hcF.mono (Icc_subset_Icc_left (by dsimp only [aI]; linarith : aI ≤ q₀ + 1)))
        |>.intervalIntegrable_of_Icc (μ := volume) (by dsimp only [bI]; linarith))
    have hmid : (∫ q in q₀..(q₀ + 1), ∫ p in (0 : ℝ)..1,
          stripCutoff (q - q₀) ^ 2 * (stripDerivQQ rem q p ^ 2 + stripDerivQP rem q p ^ 2)) =
        ∫ q in q₀..(q₀ + 1), ∫ p in (0 : ℝ)..1,
          (stripDerivQQ rem q p ^ 2 + stripDerivQP rem q p ^ 2) :=
      intervalIntegral.integral_congr fun q hq ↦ by
        rw [uIcc_of_le (by linarith : q₀ ≤ q₀ + 1)] at hq
        have hχ1 : stripCutoff (q - q₀) = 1 :=
          stripCutoff_eq_one ⟨by linarith [hq.1], by linarith [hq.2]⟩
        simp_rw [hχ1, one_pow, one_mul]
    linarith only [hadj1, hadj2, hmid, hnn aI q₀ (by dsimp only [aI]; linarith),
      hnn (q₀ + 1) bI (by dsimp only [bI]; linarith)]
  -- Bound ∬_{[aI, bI]} rem_q^2 via 3 unit boxes of hH1_rem
  have hremq_bd : (∫ q in aI..bI, ∫ p in (0 : ℝ)..1, stripDerivQ rem q p ^ 2) ≤
      3 * C₁ * Real.exp (2 * σ) * Real.exp (-2 * σ * q₀) := by
    have hbox_q : ∀ t ≥ Q₁,
        (∫ q in t..(t + 1), ∫ p in (0 : ℝ)..1, stripDerivQ rem q p ^ 2) ≤
        C₁ * Real.exp (-2 * σ * t) := fun t ht ↦ by
      have hsubT : Icc t (t + 1) ×ˢ Icc (0 : ℝ) 1 ⊆ closedUnitStrip :=
        fun _ hz ↦ ⟨mem_univ _, hz.2⟩
      have hcl := hc_remq.pow 2
      have hcr := ((hcd_rem.continuousOn.pow 2).add (hc_remq.pow 2)).add (hc_remp.pow 2)
      have hel : ∀ q p,
          (Function.uncurry (stripDerivQ rem) ^ 2) (q, p) = stripDerivQ rem q p ^ 2 :=
        fun _ _ ↦ by simp only [Pi.pow_apply, Function.uncurry_apply_pair]
      have her : ∀ q p,
          ((Function.uncurry rem ^ 2 + Function.uncurry (stripDerivQ rem) ^ 2) +
            Function.uncurry (stripDerivP rem) ^ 2) (q, p) =
          rem q p ^ 2 + stripDerivQ rem q p ^ 2 + stripDerivP rem q p ^ 2 :=
        fun _ _ ↦ by simp only [Pi.add_apply, Pi.pow_apply, Function.uncurry_apply_pair]
      have hle := intervalIntegral.integral_mono_on (by linarith : t ≤ t + 1)
        ((continuousOn_intervalIntegral_p_of_eq (hcl.mono hsubT) hel).intervalIntegrable_of_Icc
          (μ := volume) (by linarith))
        ((continuousOn_intervalIntegral_p_of_eq (hcr.mono hsubT) her).intervalIntegrable_of_Icc
          (μ := volume) (by linarith))
        fun q _ ↦ intervalIntegral.integral_mono_on zero_le_one
          (hslice_int hcl hel q) (hslice_int hcr her q) fun p _ ↦ by
            nlinarith only [sq_nonneg (rem q p), sq_nonneg (stripDerivP rem q p)]
      exact hle.trans (hH1_rem t ht)
    have hci := continuousOn_intervalIntegral_p_of_eq (F := fun q p ↦ stripDerivQ rem q p ^ 2)
      ((hc_remq.pow 2).mono hsubR) (fun _ _ ↦ rfl)
    have hadj1 := intervalIntegral.integral_add_adjacent_intervals
      ((hci.mono (Icc_subset_Icc_right (by dsimp only [bI]; linarith : q₀ ≤ bI)))
        |>.intervalIntegrable_of_Icc (μ := volume) (by dsimp only [aI]; linarith))
      ((hci.mono (Icc_subset_Icc (by dsimp only [aI]; linarith) (by dsimp only [bI]; linarith)))
        |>.intervalIntegrable_of_Icc (μ := volume) (by linarith : q₀ ≤ q₀ + 1))
    have hadj2 := intervalIntegral.integral_add_adjacent_intervals
      ((hci.mono (Icc_subset_Icc_right (by dsimp only [bI]; linarith : q₀ + 1 ≤ bI)))
        |>.intervalIntegrable_of_Icc (μ := volume) (by dsimp only [aI]; linarith))
      ((hci.mono (Icc_subset_Icc_left (by dsimp only [aI]; linarith : aI ≤ q₀ + 1)))
        |>.intervalIntegrable_of_Icc (μ := volume) (by dsimp only [bI]; linarith))
    have hq1_le : Q₁ ≤ q₀ - 1 := by linarith [le_max_left (Q₁ + 1) (Qμ + 1)]
    have hb1 := hbox_q (q₀ - 1) hq1_le
    have hb2 := hbox_q q₀ (by linarith)
    have hb3 := hbox_q (q₀ + 1) (by linarith)
    rw [sub_add_cancel] at hb1; rw [show q₀ + 1 + 1 = q₀ + 2 by ring] at hb3
    have he1 : Real.exp (-2 * σ * (q₀ - 1)) = Real.exp (2 * σ) * Real.exp (-2 * σ * q₀) := by
      rw [← Real.exp_add]; congr 1; ring
    have he2 : Real.exp (-2 * σ * q₀) ≤ Real.exp (2 * σ) * Real.exp (-2 * σ * q₀) := by
      have h1 : 1 ≤ Real.exp (2 * σ) := Real.one_le_exp (by positivity)
      nlinarith only [h1, Real.exp_pos (-2 * σ * q₀)]
    have he3 :
        Real.exp (-2 * σ * (q₀ + 1)) ≤ Real.exp (2 * σ) * Real.exp (-2 * σ * q₀) := by
      have h1 : Real.exp (-2 * σ * (q₀ + 1)) ≤ Real.exp (-2 * σ * q₀) :=
        Real.exp_le_exp.mpr (by linarith only [hσ_pos])
      linarith only [h1, he2]
    dsimp only [aI, bI] at hadj1 hadj2 ⊢
    nlinarith only [hadj1, hadj2, hb1, hb2, hb3, he1, he2, he3, hC₁_pos]
  -- Bound ∬_{[aI, bI]} χ^2 (G₁q^2 + G₂q^2) ≤ C_G e^{-2 σ q₀}
  have hflux_bd : (∫ q in aI..bI, ∫ p in (0 : ℝ)..1,
        stripCutoff (q - q₀) ^ 2 * (djFlux1Q Ω s h q p ^ 2 + djFlux2Q Ω s h q p ^ 2)) ≤
      C_G * Real.exp (-2 * σ * q₀) := by
    let K : ℝ := 16 * C_F ^ 2 * Cμ ^ 2 * Real.exp (-2 * μ * aI)
    have hK_nn : 0 ≤ K := by positivity
    have hc1 := hχ2_c.mul ((hcF1q.pow 2).add (hcF2q.pow 2))
    have hc2 := (hc_wqq.pow 2).add (hc_wqp.pow 2)
    have he1 : ∀ q p, ((fun z : ℝ × ℝ ↦ stripCutoff (z.1 - q₀) ^ 2) *
        (Function.uncurry (djFlux1Q (vorticityPrimitive ω) s h) ^ 2 +
          Function.uncurry (djFlux2Q (vorticityPrimitive ω) s h) ^ 2)) (q, p) =
        stripCutoff (q - q₀) ^ 2 * (djFlux1Q Ω s h q p ^ 2 + djFlux2Q Ω s h q p ^ 2) :=
      fun _ _ ↦ by
        simp only [Pi.mul_apply, Pi.add_apply, Pi.pow_apply, Function.uncurry_apply_pair]; rfl
    have he2 : ∀ q p, (Function.uncurry (stripDerivQ (stripDerivQ h)) ^ 2 +
        Function.uncurry (stripDerivQ (stripDerivP h)) ^ 2) (q, p) =
        stripDerivQQ h q p ^ 2 + stripDerivQP h q p ^ 2 :=
      fun _ _ ↦ by simp only [Pi.add_apply, Pi.pow_apply, Function.uncurry_apply_pair]; rfl
    have hc1_i := continuousOn_intervalIntegral_p_of_eq (hc1.mono hsubR) he1
    have hc2_i := continuousOn_intervalIntegral_p_of_eq (hc2.mono hsubR) he2
    have hpt_int : (∫ q in aI..bI, ∫ p in (0 : ℝ)..1,
          stripCutoff (q - q₀) ^ 2 * (djFlux1Q Ω s h q p ^ 2 + djFlux2Q Ω s h q p ^ 2)) ≤
        K * (∫ q in aI..bI, ∫ p in (0 : ℝ)..1,
          (stripDerivQQ h q p ^ 2 + stripDerivQP h q p ^ 2)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hab
        (hc1_i.intervalIntegrable_of_Icc (μ := volume) hab)
        ((hc2_i.const_mul K).intervalIntegrable_of_Icc (μ := volume) hab) fun q hq ↦ ?_
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on zero_le_one
        (hslice_int hc1 he1 q) ((hslice_int hc2 he2 q).const_mul K) fun p hp ↦ ?_
      have hq_ge_Qμ : Qμ ≤ q := by
        have h1 : Qμ + 1 ≤ Q₂ := le_max_right _ _
        dsimp only [aI] at hq; linarith [hq.1]
      have hc1q := hC1_μ q hq_ge_Qμ p hp
      have hfb := hCF q p hp
      have hexp_q : Real.exp (-μ * q) ≤ Real.exp (-μ * aI) :=
        Real.exp_le_exp.mpr (by nlinarith only [hq.1, hμ_pos])
      have hsum1 : |stripDerivQ h q p| + |stripDerivP h q p - laminarDerivProfile Ω s p| ≤
          2 * Cμ * Real.exp (-μ * aI) := by
        nlinarith only [hc1q.2.1, hc1q.2.2, hexp_q, hCμ_pos]
      have h1 : |djFlux1Q Ω s h q p| ≤
          (2 * C_F * Cμ * Real.exp (-μ * aI)) * (|stripDerivQQ h q p| + |stripDerivQP h q p|) :=
        hfb.2.2.1.trans (mul_le_mul_of_nonneg_right
          (by nlinarith only [hCF_pos, hsum1]) (by positivity))
      have h2 : |djFlux2Q Ω s h q p| ≤
          (2 * C_F * Cμ * Real.exp (-μ * aI)) * (|stripDerivQQ h q p| + |stripDerivQP h q p|) :=
        hfb.2.2.2.1.trans (mul_le_mul_of_nonneg_right
          (by nlinarith only [hCF_pos, hsum1]) (by positivity))
      have h1s : djFlux1Q Ω s h q p ^ 2 ≤
          (2 * C_F * Cμ * Real.exp (-μ * aI)) ^ 2 *
            (|stripDerivQQ h q p| + |stripDerivQP h q p|) ^ 2 := by
        rw [← sq_abs, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      have h2s : djFlux2Q Ω s h q p ^ 2 ≤
          (2 * C_F * Cμ * Real.exp (-μ * aI)) ^ 2 *
            (|stripDerivQQ h q p| + |stripDerivQP h q p|) ^ 2 := by
        rw [← sq_abs, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
      have hK_eq : 4 * (2 * C_F * Cμ * Real.exp (-μ * aI)) ^ 2 = K := by
        dsimp only [K]
        rw [mul_pow, mul_pow, mul_pow, ← Real.exp_nat_mul,
          show ((2 : ℕ) : ℝ) * (-μ * aI) = -2 * μ * aI by push_cast; ring]
        ring
      have hab2 : (|stripDerivQQ h q p| + |stripDerivQP h q p|) ^ 2 ≤
          2 * (stripDerivQQ h q p ^ 2 + stripDerivQP h q p ^ 2) := by
        nlinarith only [sq_nonneg (|stripDerivQQ h q p| - |stripDerivQP h q p|),
          sq_abs (stripDerivQQ h q p), sq_abs (stripDerivQP h q p)]
      have hsum_sq : djFlux1Q Ω s h q p ^ 2 + djFlux2Q Ω s h q p ^ 2 ≤
          K * (stripDerivQQ h q p ^ 2 + stripDerivQP h q p ^ 2) := by
        have hmul :=
          mul_le_mul_of_nonneg_left hab2 (sq_nonneg (2 * C_F * Cμ * Real.exp (-μ * aI)))
        calc djFlux1Q Ω s h q p ^ 2 + djFlux2Q Ω s h q p ^ 2
            ≤ 2 * ((2 * C_F * Cμ * Real.exp (-μ * aI)) ^ 2 *
                (|stripDerivQQ h q p| + |stripDerivQP h q p|) ^ 2) := by linarith only [h1s, h2s]
          _ ≤ 2 * ((2 * C_F * Cμ * Real.exp (-μ * aI)) ^ 2 *
                (2 * (stripDerivQQ h q p ^ 2 + stripDerivQP h q p ^ 2))) := by
                linarith only [hmul]
          _ = 4 * (2 * C_F * Cμ * Real.exp (-μ * aI)) ^ 2 *
                (stripDerivQQ h q p ^ 2 + stripDerivQP h q p ^ 2) := by ring
          _ = K * (stripDerivQQ h q p ^ 2 + stripDerivQP h q p ^ 2) := by rw [hK_eq]
      have hχ_le1 : stripCutoff (q - q₀) ^ 2 ≤ 1 := by
        have hm := stripCutoff_mem_Icc (q - q₀)
        nlinarith only [hm.1, hm.2]
      have hmul_χ := mul_le_mul_of_nonneg_right hχ_le1
        (show 0 ≤ djFlux1Q Ω s h q p ^ 2 + djFlux2Q Ω s h q p ^ 2 by positivity)
      linarith only [hmul_χ, hsum_sq]
    have hbox_h2 : ∀ t ≥ Qμ, (∫ q in t..(t + 1), ∫ p in (0 : ℝ)..1,
          (stripDerivQQ h q p ^ 2 + stripDerivQP h q p ^ 2)) ≤ Cμ * Real.exp (-2 * μ * t) := by
      intro t ht
      have hsubT : Icc t (t + 1) ×ˢ Icc (0 : ℝ) 1 ⊆ closedUnitStrip :=
        fun _ hz ↦ ⟨mem_univ _, hz.2⟩
      have hcr := hc2.add (hc_wpp.pow 2)
      have her : ∀ q p,
          ((Function.uncurry (stripDerivQ (stripDerivQ h)) ^ 2 +
            Function.uncurry (stripDerivQ (stripDerivP h)) ^ 2) +
            (fun z : ℝ × ℝ ↦ stripDerivPP h z.1 z.2 -
              ω z.2 * laminarDerivProfile Ω s z.2 ^ 3) ^ 2) (q, p) =
          stripDerivQQ h q p ^ 2 + stripDerivQP h q p ^ 2 +
            (stripDerivPP h q p - ω p * laminarDerivProfile Ω s p ^ 3) ^ 2 :=
        fun _ _ ↦ by simp only [Pi.add_apply, Pi.pow_apply, Function.uncurry_apply_pair]; rfl
      have hle := intervalIntegral.integral_mono_on (by linarith : t ≤ t + 1)
        ((continuousOn_intervalIntegral_p_of_eq (hc2.mono hsubT) he2).intervalIntegrable_of_Icc
          (μ := volume) (by linarith))
        ((continuousOn_intervalIntegral_p_of_eq (hcr.mono hsubT) her).intervalIntegrable_of_Icc
          (μ := volume) (by linarith))
        fun q _ ↦ intervalIntegral.integral_mono_on zero_le_one
          (hslice_int hc2 he2 q) (hslice_int hcr her q) fun p _ ↦ by
            nlinarith only [sq_nonneg (stripDerivPP h q p - ω p * laminarDerivProfile Ω s p ^ 3)]
      exact hle.trans (hH2_μ t ht)
    have hadj1 := intervalIntegral.integral_add_adjacent_intervals
      ((hc2_i.mono (Icc_subset_Icc_right (by dsimp only [bI]; linarith : q₀ ≤ bI)))
        |>.intervalIntegrable_of_Icc (μ := volume) (by dsimp only [aI]; linarith))
      ((hc2_i.mono (Icc_subset_Icc (by dsimp only [aI]; linarith) (by dsimp only [bI]; linarith)))
        |>.intervalIntegrable_of_Icc (μ := volume) (by linarith : q₀ ≤ q₀ + 1))
    have hadj2 := intervalIntegral.integral_add_adjacent_intervals
      ((hc2_i.mono (Icc_subset_Icc_right (by dsimp only [bI]; linarith : q₀ + 1 ≤ bI)))
        |>.intervalIntegrable_of_Icc (μ := volume) (by dsimp only [aI]; linarith))
      ((hc2_i.mono (Icc_subset_Icc_left (by dsimp only [aI]; linarith : aI ≤ q₀ + 1)))
        |>.intervalIntegrable_of_Icc (μ := volume) (by dsimp only [bI]; linarith))
    have hqμ_le : Qμ ≤ q₀ - 1 := by linarith [le_max_right (Q₁ + 1) (Qμ + 1)]
    have hb1 := hbox_h2 (q₀ - 1) hqμ_le
    have hb2 := hbox_h2 q₀ (by linarith)
    have hb3 := hbox_h2 (q₀ + 1) (by linarith)
    rw [sub_add_cancel] at hb1; rw [show q₀ + 1 + 1 = q₀ + 2 by ring] at hb3
    have he1_m :
        Real.exp (-2 * μ * (q₀ - 1)) = Real.exp (2 * μ) * Real.exp (-2 * μ * q₀) := by
      rw [← Real.exp_add]; congr 1; ring
    have he2_m : Real.exp (-2 * μ * q₀) ≤ Real.exp (2 * μ) * Real.exp (-2 * μ * q₀) := by
      have h1 : 1 ≤ Real.exp (2 * μ) := Real.one_le_exp (by positivity)
      nlinarith only [h1, Real.exp_pos (-2 * μ * q₀)]
    have he3_m :
        Real.exp (-2 * μ * (q₀ + 1)) ≤ Real.exp (2 * μ) * Real.exp (-2 * μ * q₀) := by
      have h1 : Real.exp (-2 * μ * (q₀ + 1)) ≤ Real.exp (-2 * μ * q₀) :=
        Real.exp_le_exp.mpr (by linarith only [hμ_pos])
      linarith only [h1, he2_m]
    have hsum3 : (∫ q in aI..bI, ∫ p in (0 : ℝ)..1,
          (stripDerivQQ h q p ^ 2 + stripDerivQP h q p ^ 2)) ≤
        3 * Cμ * Real.exp (2 * μ) * Real.exp (-2 * μ * q₀) := by
      dsimp only [aI, bI] at hadj1 hadj2 ⊢
      nlinarith only [hadj1, hadj2, hb1, hb2, hb3, he1_m, he2_m, he3_m, hCμ_pos]
    have hmul_K := mul_le_mul_of_nonneg_left hsum3 hK_nn
    have hcomb : K * (3 * Cμ * Real.exp (2 * μ) * Real.exp (-2 * μ * q₀)) =
        C_G * Real.exp (-4 * μ * q₀) := by
      dsimp only [K, C_G, aI]
      have h1 : Real.exp (-2 * μ * (q₀ - 1)) * (Real.exp (2 * μ) * Real.exp (-2 * μ * q₀)) =
          Real.exp (4 * μ) * Real.exp (-4 * μ * q₀) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      calc 16 * C_F ^ 2 * Cμ ^ 2 * Real.exp (-2 * μ * (q₀ - 1)) *
            (3 * Cμ * Real.exp (2 * μ) * Real.exp (-2 * μ * q₀))
          = 48 * C_F ^ 2 * Cμ ^ 3 *
            (Real.exp (-2 * μ * (q₀ - 1)) *
              (Real.exp (2 * μ) * Real.exp (-2 * μ * q₀))) := by
              ring
        _ = 48 * C_F ^ 2 * Cμ ^ 3 * (Real.exp (4 * μ) * Real.exp (-4 * μ * q₀)) := by rw [h1]
        _ = 48 * C_F ^ 2 * Cμ ^ 3 * Real.exp (4 * μ) * Real.exp (-4 * μ * q₀) := by ring
    have hexp_4μ : Real.exp (-4 * μ * q₀) ≤ Real.exp (-2 * σ * q₀) :=
      Real.exp_le_exp.mpr (by nlinarith only [h2σ_le_4μ, hq₀_nn])
    have hCG_nn : 0 ≤ C_G := by positivity
    nlinarith only [hpt_int, hmul_K, hcomb, hexp_4μ, hCG_nn]
  have h1 := mul_le_mul_of_nonneg_left hremq_bd hC₀_pos.le
  have h2 := mul_le_mul_of_nonneg_left hflux_bd hC₀_pos.le
  have hC2_eq : C₀ * (3 * C₁ * Real.exp (2 * σ) * Real.exp (-2 * σ * q₀)) +
      C₀ * (C_G * Real.exp (-2 * σ * q₀)) = C₂ * Real.exp (-2 * σ * q₀) := by
    dsimp only [C₂]; ring
  linarith only [hbox_le_cut, hc_est, h1, h2, hC2_eq]

private lemma remainder_H2_box_decay {γ : ℝ} {ω : ℝ → ℝ}
    (hω : IsStripHolderVorticity γ ω)
    {r s lam : ℝ} {φ : ℝ → ℝ} (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s)
    (hdisp : laminarDispersionIntegral (vorticityPrimitive ω) s < 1)
    (hbern : laminarBernoulli (vorticityPrimitive ω) s = r)
    (hpe : IsPrincipalDispersionEigenpair (vorticityPrimitive ω) s lam φ)
    {h : ℝ → ℝ → ℝ} (hh : IsDubreilJacotinHeightSolution γ ω r h)
    (htop_lim : Tendsto (fun q ↦ h q 1) atTop (𝓝 (laminarDepth (vorticityPrimitive ω) s)))
    {a σ C₁ Q₁ : ℝ} (hlam_lt_σ : lam < σ) (hσ_lt_2lam : σ < 2 * lam)
    (hC₁_pos : 0 < C₁) (hQ₁_nn : 0 ≤ Q₁)
    (hH1_rem : ∀ q₀ ≥ Q₁,
      let Ω := vorticityPrimitive ω
      let rem : ℝ → ℝ → ℝ := fun q p ↦
        h q p - laminarHeightProfile Ω s p - eigenmodeStrip lam a φ q p
      (∫ q in q₀..(q₀ + 1), ∫ p in (0 : ℝ)..1,
        (rem q p ^ 2 + stripDerivQ rem q p ^ 2 + stripDerivP rem q p ^ 2)) ≤
        C₁ * Real.exp (-2 * σ * q₀)) :
    ∃ C₃ Q₃ : ℝ, 0 < C₃ ∧ Q₁ ≤ Q₃ ∧ 0 ≤ Q₃ ∧
      let Ω := vorticityPrimitive ω
      let rem : ℝ → ℝ → ℝ := fun q p ↦
        h q p - laminarHeightProfile Ω s p - eigenmodeStrip lam a φ q p
      ∀ q₀ ≥ Q₃,
        (∫ q in q₀..(q₀ + 1), ∫ p in (0 : ℝ)..1,
          (stripDerivQQ rem q p ^ 2 + stripDerivQP rem q p ^ 2 + stripDerivPP rem q p ^ 2)) ≤
          C₃ * Real.exp (-2 * σ * q₀) := by
  set Ω := vorticityPrimitive ω
  have hΩ := continuousOn_vorticityPrimitive_Icc hω.continuousOn
  have hHp_cont := continuousOn_laminarDerivProfile hΩ hs
  have hlam_pos : 0 < lam := hpe.lam_pos
  have hσ_pos : 0 < σ := hlam_pos.trans hlam_lt_σ
  let μ : ℝ := (σ / 2 + lam) / 2
  have hμ_pos : 0 < μ := by dsimp only [μ]; linarith
  have hμ_lt_lam : μ < lam := by dsimp only [μ]; linarith
  have h2σ_le_4μ : 2 * σ ≤ 4 * μ := by dsimp only [μ]; linarith
  obtain ⟨Cμ, Qμ, hCμ_pos, _, hC1_μ, hH2_μ⟩ :=
    exists_sub_lam_exp_decay hω hs hdisp hbern hpe hh htop_lim hμ_pos hμ_lt_lam
  obtain ⟨C₂, Q₂, hC₂_pos, hQ2_ge, hH2_qq_qp⟩ :=
    remainder_H2_qq_qp_decay hω hs hdisp hbern hpe hh hσ_pos hμ_pos h2σ_le_4μ
      hC₁_pos hQ₁_nn hCμ_pos hH1_rem hC1_μ hH2_μ
  obtain ⟨C_F, hCF_pos, hCF⟩ := exists_djFlux_quad_bounds hω hs hh
  let e : ℝ → ℝ → ℝ := eigenmodeStrip lam a φ
  let rem : ℝ → ℝ → ℝ := fun q p ↦ h q p - laminarHeightProfile Ω s p - e q p
  obtain ⟨hcd_rem, hjet_rem⟩ := stripJet_rem hω hs hpe hh a
  have hcd_h := hh.memStripC2Holder.contDiffOn
  obtain ⟨hc_remq, hc_remp, hc_remqq, hc_remqp, hc_rempp⟩ := continuousOn_stripJet_two hcd_rem
  obtain ⟨_, _, hc_wqq, hc_wqp, hc_hpp⟩ := continuousOn_stripJet_two hcd_h
  have hc_wpp : ContinuousOn (fun z : ℝ × ℝ ↦ stripDerivPP h z.1 z.2 -
      ω z.2 * laminarDerivProfile Ω s z.2 ^ 3) closedUnitStrip :=
    hc_hpp.sub
      ((hω.continuousOn.comp (continuousOn_snd (s := closedUnitStrip)) fun _ hz ↦ hz.2).mul
        ((hHp_cont.comp (continuousOn_snd (s := closedUnitStrip)) fun _ hz ↦ hz.2).pow 3))
  obtain ⟨MH0, hMH0⟩ := isCompact_Icc.exists_bound_of_continuousOn hHp_cont
  obtain ⟨Mω0, hMω0⟩ := isCompact_Icc.exists_bound_of_continuousOn hω.continuousOn
  let MH : ℝ := max MH0 1
  let Mω : ℝ := max Mω0 1
  have hMH_pos : 0 < MH := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hMω_pos : 0 < Mω := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let K_lin : ℝ := 3 * MH ^ 4 + 27 * Mω ^ 2 * MH ^ 4 + 1
  let K_q1 : ℝ := 48 * C_F ^ 2 * Cμ ^ 2
  let K_q0 : ℝ := 24 * C_F ^ 2 * Cμ ^ 4
  let C₃ : ℝ := K_lin * (C₁ + C₂) + K_q1 * Cμ + K_q0
  have hQ₁_le_Q2 : Q₁ ≤ Q₂ :=
    (by linarith : Q₁ ≤ Q₁ + 1).trans ((le_max_left _ _).trans hQ2_ge)
  have hQμ_le_Q2 : Qμ ≤ Q₂ :=
    (by linarith : Qμ ≤ Qμ + 1).trans ((le_max_right _ _).trans hQ2_ge)
  have hQ₂_nn : 0 ≤ Q₂ := hQ₁_nn.trans hQ₁_le_Q2
  have hslice_int := @intervalIntegrable_slice_p
  refine ⟨C₃, Q₂, by positivity, hQ₁_le_Q2, hQ₂_nn, fun q₀ hq₀ ↦ ?_⟩
  have hq₀_nn : 0 ≤ q₀ := hQ₂_nn.trans hq₀
  have hsubQ : Icc q₀ (q₀ + 1) ×ˢ Icc (0 : ℝ) 1 ⊆ closedUnitStrip :=
    fun _ hz ↦ ⟨mem_univ _, hz.2⟩
  have hcL := ((hc_remqq.pow 2).add (hc_remqp.pow 2)).add (hc_rempp.pow 2)
  have hcA := ((hcd_rem.continuousOn.pow 2).add (hc_remq.pow 2)).add (hc_remp.pow 2)
  have hcB := (hc_remqq.pow 2).add (hc_remqp.pow 2)
  have hcW := ((hc_wqq.pow 2).add (hc_wqp.pow 2)).add (hc_wpp.pow 2)
  have heL : ∀ q p,
      ((Function.uncurry (stripDerivQ (stripDerivQ rem)) ^ 2 +
        Function.uncurry (stripDerivQ (stripDerivP rem)) ^ 2) +
        Function.uncurry (stripDerivP (stripDerivP rem)) ^ 2) (q, p) =
      stripDerivQQ rem q p ^ 2 + stripDerivQP rem q p ^ 2 + stripDerivPP rem q p ^ 2 :=
    fun _ _ ↦ by simp only [Pi.add_apply, Pi.pow_apply, Function.uncurry_apply_pair]; rfl
  have heA : ∀ q p,
      ((Function.uncurry rem ^ 2 + Function.uncurry (stripDerivQ rem) ^ 2) +
        Function.uncurry (stripDerivP rem) ^ 2) (q, p) =
      rem q p ^ 2 + stripDerivQ rem q p ^ 2 + stripDerivP rem q p ^ 2 :=
    fun _ _ ↦ by simp only [Pi.add_apply, Pi.pow_apply, Function.uncurry_apply_pair]
  have heB : ∀ q p,
      (Function.uncurry (stripDerivQ (stripDerivQ rem)) ^ 2 +
        Function.uncurry (stripDerivQ (stripDerivP rem)) ^ 2) (q, p) =
      stripDerivQQ rem q p ^ 2 + stripDerivQP rem q p ^ 2 :=
    fun _ _ ↦ by simp only [Pi.add_apply, Pi.pow_apply, Function.uncurry_apply_pair]; rfl
  have heW : ∀ q p,
      ((Function.uncurry (stripDerivQ (stripDerivQ h)) ^ 2 +
        Function.uncurry (stripDerivQ (stripDerivP h)) ^ 2) +
        (fun z : ℝ × ℝ ↦ stripDerivPP h z.1 z.2 -
          ω z.2 * laminarDerivProfile Ω s z.2 ^ 3) ^ 2) (q, p) =
      stripDerivQQ h q p ^ 2 + stripDerivQP h q p ^ 2 +
        (stripDerivPP h q p - ω p * laminarDerivProfile Ω s p ^ 3) ^ 2 :=
    fun _ _ ↦ by simp only [Pi.add_apply, Pi.pow_apply, Function.uncurry_apply_pair]; rfl
  have hcL_i := continuousOn_intervalIntegral_p_of_eq (hcL.mono hsubQ) heL
  have hcA_i := continuousOn_intervalIntegral_p_of_eq (hcA.mono hsubQ) heA
  have hcB_i := continuousOn_intervalIntegral_p_of_eq (hcB.mono hsubQ) heB
  have hcW_i := continuousOn_intervalIntegral_p_of_eq (hcW.mono hsubQ) heW
  let K_w : ℝ := K_q1 * Real.exp (-2 * μ * q₀)
  let K_c : ℝ := K_q0 * Real.exp (-4 * μ * q₀)
  have hmono := intervalIntegral.integral_mono_on (by linarith : q₀ ≤ q₀ + 1)
    (hcL_i.intervalIntegrable_of_Icc (μ := volume) (by linarith))
    ((((hcA_i.const_mul K_lin).intervalIntegrable_of_Icc (μ := volume) (by linarith)).add
      ((hcB_i.const_mul K_lin).intervalIntegrable_of_Icc (μ := volume) (by linarith))).add
      (((hcW_i.const_mul K_w).intervalIntegrable_of_Icc (μ := volume) (by linarith)).add
        (intervalIntegrable_const (c := K_c))))
    fun q hq ↦ by
      have hconst1 : K_c = ∫ _ in (0 : ℝ)..1, K_c := by
        rw [intervalIntegral.integral_const, sub_zero, one_smul]
      rw [hconst1, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add
          ((hslice_int hcA heA q).const_mul K_lin)
          ((hslice_int hcB heB q).const_mul K_lin),
        ← intervalIntegral.integral_add
          ((hslice_int hcW heW q).const_mul K_w)
          (intervalIntegrable_const (c := K_c)),
        ← intervalIntegral.integral_add
          (((hslice_int hcA heA q).const_mul K_lin).add ((hslice_int hcB heB q).const_mul K_lin))
          (((hslice_int hcW heW q).const_mul K_w).add (intervalIntegrable_const (c := K_c)))]
      refine intervalIntegral.integral_mono_on zero_le_one (hslice_int hcL heL q)
        ((((hslice_int hcA heA q).const_mul K_lin).add ((hslice_int hcB heB q).const_mul K_lin)).add
          (((hslice_int hcW heW q).const_mul K_w).add (intervalIntegrable_const (c := K_c))))
        fun p hp ↦ ?_
      have hjr := hjet_rem (q := q) hp
      have hje := stripJet_eigenmodeStrip hω.continuousOn hs hpe a (q := q) hp
      have hsec := djSecondP_eq hω hh (s := s) (q := q) hp
      have hrempp_eq : stripDerivPP rem q p =
          3 * ω p * laminarDerivProfile Ω s p ^ 2 * stripDerivP rem q p -
            laminarDerivProfile Ω s p ^ 2 * stripDerivQQ rem q p +
            djQuadRem ω s h q p := by
        have hepp_lin : stripDerivPP e q p =
            3 * ω p * laminarDerivProfile Ω s p ^ 2 * stripDerivP e q p -
              laminarDerivProfile Ω s p ^ 2 * stripDerivQQ e q p := by
          rw [hje.2.2.2.2, hje.2.1, hje.2.2.1]; ring
        rw [hjr.2.2.2.2, hjr.2.1, hjr.2.2.1, hepp_lin]; linarith only [hsec]
      have hHp_le : |laminarDerivProfile Ω s p| ≤ MH :=
        (hMH0 p hp).trans (le_max_left _ _)
      have hω_le : |ω p| ≤ Mω := (hMω0 p hp).trans (le_max_left _ _)
      have hHp4 : laminarDerivProfile Ω s p ^ 4 ≤ MH ^ 4 := by
        have h1 : |laminarDerivProfile Ω s p| ^ 4 ≤ MH ^ 4 :=
          pow_le_pow_left₀ (abs_nonneg _) hHp_le 4
        have h2 : |laminarDerivProfile Ω s p| ^ 4 = laminarDerivProfile Ω s p ^ 4 := by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
        linarith only [h1, h2]
      have hω2 : ω p ^ 2 ≤ Mω ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hω_le 2
      have hrempp_sq : stripDerivPP rem q p ^ 2 ≤
          27 * Mω ^ 2 * MH ^ 4 * stripDerivP rem q p ^ 2 +
            3 * MH ^ 4 * stripDerivQQ rem q p ^ 2 + 3 * djQuadRem ω s h q p ^ 2 := by
        have h3sq : ∀ x y z : ℝ, (x + y + z) ^ 2 ≤ 3 * x ^ 2 + 3 * y ^ 2 + 3 * z ^ 2 :=
          fun x y z ↦ by
            nlinarith only [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)]
        have htri := h3sq (3 * ω p * laminarDerivProfile Ω s p ^ 2 * stripDerivP rem q p)
          (-(laminarDerivProfile Ω s p ^ 2 * stripDerivQQ rem q p)) (djQuadRem ω s h q p)
        rw [show 3 * ω p * laminarDerivProfile Ω s p ^ 2 * stripDerivP rem q p +
            -(laminarDerivProfile Ω s p ^ 2 * stripDerivQQ rem q p) + djQuadRem ω s h q p =
            stripDerivPP rem q p by linarith only [hrempp_eq]] at htri
        have ht1 : 3 * (3 * ω p * laminarDerivProfile Ω s p ^ 2 * stripDerivP rem q p) ^ 2 ≤
            27 * Mω ^ 2 * MH ^ 4 * stripDerivP rem q p ^ 2 := by
          have heq : 3 * (3 * ω p * laminarDerivProfile Ω s p ^ 2 * stripDerivP rem q p) ^ 2 =
              27 * (ω p ^ 2 * laminarDerivProfile Ω s p ^ 4) * stripDerivP rem q p ^ 2 := by ring
          have hprod : ω p ^ 2 * laminarDerivProfile Ω s p ^ 4 ≤ Mω ^ 2 * MH ^ 4 :=
            mul_le_mul hω2 hHp4 (by positivity) (by positivity)
          rw [heq]; nlinarith only [hprod, sq_nonneg (stripDerivP rem q p)]
        have ht2 : 3 * (-(laminarDerivProfile Ω s p ^ 2 * stripDerivQQ rem q p)) ^ 2 ≤
            3 * MH ^ 4 * stripDerivQQ rem q p ^ 2 := by
          have heq : 3 * (-(laminarDerivProfile Ω s p ^ 2 * stripDerivQQ rem q p)) ^ 2 =
              3 * laminarDerivProfile Ω s p ^ 4 * stripDerivQQ rem q p ^ 2 := by ring
          rw [heq]; nlinarith only [hHp4, sq_nonneg (stripDerivQQ rem q p)]
        linarith only [htri, ht1, ht2]
      have hQ_sq : 3 * djQuadRem ω s h q p ^ 2 ≤
          K_w * (stripDerivQQ h q p ^ 2 + stripDerivQP h q p ^ 2) + K_c := by
        have hq_ge : Qμ ≤ q := hQμ_le_Q2.trans (hq₀.trans hq.1)
        have hc1q := hC1_μ q hq_ge p hp
        have hfb := hCF q p hp
        have hexp_q : Real.exp (-μ * q) ≤ Real.exp (-μ * q₀) :=
          Real.exp_le_exp.mpr (by nlinarith only [hq.1, hμ_pos])
        have hsum1 : |stripDerivQ h q p| + |stripDerivP h q p - laminarDerivProfile Ω s p| ≤
            2 * Cμ * Real.exp (-μ * q₀) := by
          nlinarith only [hc1q.2.1, hc1q.2.2, hexp_q, hCμ_pos]
        have hsq1 : stripDerivQ h q p ^ 2 +
            (stripDerivP h q p - laminarDerivProfile Ω s p) ^ 2 ≤
            2 * Cμ ^ 2 * Real.exp (-2 * μ * q₀) := by
          have ha : stripDerivQ h q p ^ 2 ≤ (Cμ * Real.exp (-μ * q₀)) ^ 2 := by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _)
              (hc1q.2.1.trans (mul_le_mul_of_nonneg_left hexp_q hCμ_pos.le)) 2
          have hb : (stripDerivP h q p - laminarDerivProfile Ω s p) ^ 2 ≤
              (Cμ * Real.exp (-μ * q₀)) ^ 2 := by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _)
              (hc1q.2.2.trans (mul_le_mul_of_nonneg_left hexp_q hCμ_pos.le)) 2
          have hc : (Cμ * Real.exp (-μ * q₀)) ^ 2 = Cμ ^ 2 * Real.exp (-2 * μ * q₀) := by
            rw [mul_pow, ← Real.exp_nat_mul,
              show ((2 : ℕ) : ℝ) * (-μ * q₀) = -2 * μ * q₀ by push_cast; ring]
          linarith only [ha, hb, hc]
        have hqr : |djQuadRem ω s h q p| ≤
            C_F * (2 * Cμ * Real.exp (-μ * q₀) * (|stripDerivQQ h q p| + |stripDerivQP h q p|) +
              2 * Cμ ^ 2 * Real.exp (-2 * μ * q₀)) := by
          have hm1 : (|stripDerivQ h q p| + |stripDerivP h q p - laminarDerivProfile Ω s p|) *
              (|stripDerivQQ h q p| + |stripDerivQP h q p|) ≤
              2 * Cμ * Real.exp (-μ * q₀) * (|stripDerivQQ h q p| + |stripDerivQP h q p|) :=
            mul_le_mul_of_nonneg_right hsum1 (by positivity)
          exact hfb.2.2.2.2.trans (mul_le_mul_of_nonneg_left (by linarith only [hm1, hsq1])
            hCF_pos.le)
        have hqr2 : djQuadRem ω s h q p ^ 2 ≤
            2 * C_F ^ 2 * ((2 * Cμ * Real.exp (-μ * q₀) *
                (|stripDerivQQ h q p| + |stripDerivQP h q p|)) ^ 2 +
              (2 * Cμ ^ 2 * Real.exp (-2 * μ * q₀)) ^ 2) := by
          have hs1 : djQuadRem ω s h q p ^ 2 ≤
              (C_F * (2 * Cμ * Real.exp (-μ * q₀) *
                  (|stripDerivQQ h q p| + |stripDerivQP h q p|) +
                2 * Cμ ^ 2 * Real.exp (-2 * μ * q₀))) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hqr 2
          rw [mul_pow] at hs1
          have h2ab : ∀ u v : ℝ, (u + v) ^ 2 ≤ 2 * (u ^ 2 + v ^ 2) := fun u v ↦ by
            nlinarith only [sq_nonneg (u - v)]
          have hm := mul_le_mul_of_nonneg_left
            (h2ab (2 * Cμ * Real.exp (-μ * q₀) * (|stripDerivQQ h q p| + |stripDerivQP h q p|))
              (2 * Cμ ^ 2 * Real.exp (-2 * μ * q₀))) (sq_nonneg C_F)
          linarith only [hs1, hm]
        have hab2 : (|stripDerivQQ h q p| + |stripDerivQP h q p|) ^ 2 ≤
            2 * (stripDerivQQ h q p ^ 2 + stripDerivQP h q p ^ 2) := by
          nlinarith only [sq_nonneg (|stripDerivQQ h q p| - |stripDerivQP h q p|),
            sq_abs (stripDerivQQ h q p), sq_abs (stripDerivQP h q p)]
        have ht1_eq : 3 * (2 * C_F ^ 2 * (2 * Cμ * Real.exp (-μ * q₀)) ^ 2 * 2) = K_w := by
          dsimp only [K_w, K_q1]
          rw [mul_pow, mul_pow, ← Real.exp_nat_mul,
            show ((2 : ℕ) : ℝ) * (-μ * q₀) = -2 * μ * q₀ by push_cast; ring]
          ring
        have ht2_eq : 3 * (2 * C_F ^ 2 * (2 * Cμ ^ 2 * Real.exp (-2 * μ * q₀)) ^ 2) = K_c := by
          dsimp only [K_c, K_q0]
          rw [mul_pow, mul_pow, ← Real.exp_nat_mul,
            show ((2 : ℕ) : ℝ) * (-2 * μ * q₀) = -4 * μ * q₀ by push_cast; ring]
          ring
        rw [mul_pow] at hqr2
        have hmul := mul_le_mul_of_nonneg_left hab2
          (show 0 ≤ 3 * (2 * C_F ^ 2 * (2 * Cμ * Real.exp (-μ * q₀)) ^ 2) by positivity)
        calc 3 * djQuadRem ω s h q p ^ 2
            ≤ 3 * (2 * C_F ^ 2 * ((2 * Cμ * Real.exp (-μ * q₀)) ^ 2 *
                (|stripDerivQQ h q p| + |stripDerivQP h q p|) ^ 2 +
                (2 * Cμ ^ 2 * Real.exp (-2 * μ * q₀)) ^ 2)) := by linarith only [hqr2]
          _ = 3 * (2 * C_F ^ 2 * (2 * Cμ * Real.exp (-μ * q₀)) ^ 2) *
                (|stripDerivQQ h q p| + |stripDerivQP h q p|) ^ 2 +
              3 * (2 * C_F ^ 2 * (2 * Cμ ^ 2 * Real.exp (-2 * μ * q₀)) ^ 2) := by ring
          _ ≤ 3 * (2 * C_F ^ 2 * (2 * Cμ * Real.exp (-μ * q₀)) ^ 2) *
                (2 * (stripDerivQQ h q p ^ 2 + stripDerivQP h q p ^ 2)) + K_c := by
                linarith only [hmul, ht2_eq]
          _ = 3 * (2 * C_F ^ 2 * (2 * Cμ * Real.exp (-μ * q₀)) ^ 2 * 2) *
                (stripDerivQQ h q p ^ 2 + stripDerivQP h q p ^ 2) + K_c := by ring
          _ = K_w * (stripDerivQQ h q p ^ 2 + stripDerivQP h q p ^ 2) + K_c := by rw [ht1_eq]
      have hlin_bd : stripDerivQQ rem q p ^ 2 + stripDerivQP rem q p ^ 2 +
            (27 * Mω ^ 2 * MH ^ 4 * stripDerivP rem q p ^ 2 +
              3 * MH ^ 4 * stripDerivQQ rem q p ^ 2) ≤
          K_lin * (rem q p ^ 2 + stripDerivQ rem q p ^ 2 + stripDerivP rem q p ^ 2) +
            K_lin * (stripDerivQQ rem q p ^ 2 + stripDerivQP rem q p ^ 2) := by
        have hdiff : K_lin * (rem q p ^ 2 + stripDerivQ rem q p ^ 2 + stripDerivP rem q p ^ 2) +
              K_lin * (stripDerivQQ rem q p ^ 2 + stripDerivQP rem q p ^ 2) -
              (stripDerivQQ rem q p ^ 2 + stripDerivQP rem q p ^ 2 +
                (27 * Mω ^ 2 * MH ^ 4 * stripDerivP rem q p ^ 2 +
                  3 * MH ^ 4 * stripDerivQQ rem q p ^ 2)) =
            K_lin * (rem q p ^ 2 + stripDerivQ rem q p ^ 2) +
              (3 * MH ^ 4 + 1) * stripDerivP rem q p ^ 2 +
              (27 * Mω ^ 2 * MH ^ 4) * stripDerivQQ rem q p ^ 2 +
              (3 * MH ^ 4 + 27 * Mω ^ 2 * MH ^ 4) * stripDerivQP rem q p ^ 2 := by
          dsimp only [K_lin]; ring
        have hnn : 0 ≤ K_lin * (rem q p ^ 2 + stripDerivQ rem q p ^ 2) +
            (3 * MH ^ 4 + 1) * stripDerivP rem q p ^ 2 +
            (27 * Mω ^ 2 * MH ^ 4) * stripDerivQQ rem q p ^ 2 +
            (3 * MH ^ 4 + 27 * Mω ^ 2 * MH ^ 4) * stripDerivQP rem q p ^ 2 := by
          dsimp only [K_lin]; positivity
        linarith only [hdiff, hnn]
      have hkw_nn : 0 ≤ K_w := by positivity
      have hwpp_nn : 0 ≤ K_w * (stripDerivPP h q p - ω p * laminarDerivProfile Ω s p ^ 3) ^ 2 :=
        mul_nonneg hkw_nn (sq_nonneg _)
      linarith only [hrempp_sq, hQ_sq, hlin_bd, hwpp_nn]
  rw [intervalIntegral.integral_add
    (((hcA_i.const_mul K_lin).intervalIntegrable_of_Icc (μ := volume) (by linarith)).add
      ((hcB_i.const_mul K_lin).intervalIntegrable_of_Icc (μ := volume) (by linarith)))
    (((hcW_i.const_mul K_w).intervalIntegrable_of_Icc (μ := volume) (by linarith)).add
      (intervalIntegrable_const (c := K_c))),
    intervalIntegral.integral_add
      ((hcA_i.const_mul K_lin).intervalIntegrable_of_Icc (μ := volume) (by linarith))
      ((hcB_i.const_mul K_lin).intervalIntegrable_of_Icc (μ := volume) (by linarith)),
    intervalIntegral.integral_add
      ((hcW_i.const_mul K_w).intervalIntegrable_of_Icc (μ := volume) (by linarith))
      (intervalIntegrable_const (c := K_c)),
    intervalIntegral.integral_const_mul K_lin,
    intervalIntegral.integral_const_mul K_lin,
    intervalIntegral.integral_const_mul K_w,
    intervalIntegral.integral_const, show q₀ + 1 - q₀ = 1 by ring, one_smul] at hmono
  have h1 := hH1_rem q₀ (hQ₁_le_Q2.trans hq₀)
  have h2 := hH2_qq_qp q₀ hq₀
  have h3 := hH2_μ q₀ (hQμ_le_Q2.trans hq₀)
  have hexp_4μ : Real.exp (-4 * μ * q₀) ≤ Real.exp (-2 * σ * q₀) :=
    Real.exp_le_exp.mpr (by nlinarith only [h2σ_le_4μ, hq₀_nn])
  have hKw_bd :
      K_w * (Cμ * Real.exp (-2 * μ * q₀)) ≤ K_q1 * Cμ * Real.exp (-2 * σ * q₀) := by
    have heq :
        K_w * (Cμ * Real.exp (-2 * μ * q₀)) = K_q1 * Cμ * Real.exp (-4 * μ * q₀) := by
      dsimp only [K_w]
      calc K_q1 * Real.exp (-2 * μ * q₀) * (Cμ * Real.exp (-2 * μ * q₀))
          = K_q1 * Cμ * (Real.exp (-2 * μ * q₀) * Real.exp (-2 * μ * q₀)) := by ring
        _ = K_q1 * Cμ * Real.exp (-4 * μ * q₀) := by
          rw [← Real.exp_add, show -2 * μ * q₀ + -2 * μ * q₀ = -4 * μ * q₀ by ring]
    rw [heq]; exact mul_le_mul_of_nonneg_left hexp_4μ (by positivity)
  have hKc_bd : K_c ≤ K_q0 * Real.exp (-2 * σ * q₀) :=
    mul_le_mul_of_nonneg_left hexp_4μ (by positivity)
  have hKlin_nn : 0 ≤ K_lin := by positivity
  have hKw_nn : 0 ≤ K_w := by positivity
  have hm1 := mul_le_mul_of_nonneg_left h1 hKlin_nn
  have hm2 := mul_le_mul_of_nonneg_left h2 hKlin_nn
  have hm3 := mul_le_mul_of_nonneg_left h3 hKw_nn
  have hC3_eq :
      K_lin * (C₁ * Real.exp (-2 * σ * q₀)) + K_lin * (C₂ * Real.exp (-2 * σ * q₀)) +
        (K_q1 * Cμ * Real.exp (-2 * σ * q₀) + K_q0 * Real.exp (-2 * σ * q₀)) =
      C₃ * Real.exp (-2 * σ * q₀) := by dsimp only [C₃]; ring
  linarith only [hmono, hm1, hm2, hm3, hKw_bd, hKc_bd, hC3_eq]

private lemma eigenmode_jet_bounds {γ : ℝ} {ω : ℝ → ℝ}
    (hω : IsStripHolderVorticity γ ω) {s lam : ℝ} {φ : ℝ → ℝ}
    (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s)
    (hpe : IsPrincipalDispersionEigenpair (vorticityPrimitive ω) s lam φ) (a : ℝ) :
    ∃ Me : ℝ, 0 ≤ Me ∧ ∀ q ≥ (0 : ℝ), ∀ p ∈ Icc (0 : ℝ) 1,
      |stripDerivQ (eigenmodeStrip lam a φ) q p| ≤ Me ∧
      |stripDerivP (eigenmodeStrip lam a φ) q p| ≤ Me ∧
      |stripDerivQQ (eigenmodeStrip lam a φ) q p| ≤ Me ∧
      |stripDerivQP (eigenmodeStrip lam a φ) q p| ≤ Me ∧
      |stripDerivPP (eigenmodeStrip lam a φ) q p| ≤ Me := by
  set Ω := vorticityPrimitive ω
  have hΩ := continuousOn_vorticityPrimitive_Icc hω.continuousOn
  have hlam_pos : 0 < lam := hpe.lam_pos
  obtain ⟨Mφ0, hMφ0⟩ := isCompact_Icc.exists_bound_of_continuousOn hpe.robin.continuousOn_phi
  obtain ⟨Mφ1, hMφ1⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn hpe.robin.continuousOn_derivWithin
  obtain ⟨MH0, hMH0⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (continuousOn_laminarDerivProfile hΩ hs)
  obtain ⟨Mω0, hMω0⟩ := isCompact_Icc.exists_bound_of_continuousOn hω.continuousOn
  let Mφ : ℝ := max (max Mφ0 Mφ1) 1
  let MH : ℝ := max MH0 1
  let Mω : ℝ := max Mω0 1
  have hMφ_pos : 0 < Mφ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hMH_pos : 0 < MH := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hMω_pos : 0 < Mω := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let Me : ℝ := |a| * (1 + lam + lam ^ 2) * (1 + 3 * Mω * MH ^ 2 + MH ^ 2) * Mφ
  have h1_ge : 1 ≤ 1 + 3 * Mω * MH ^ 2 + MH ^ 2 := by
    have hnn : 0 ≤ 3 * Mω * MH ^ 2 + MH ^ 2 := by positivity
    linarith only [hnn]
  have hfac1 : |a| * lam * Mφ ≤ Me := by
    have h2 : lam ≤ 1 + lam + lam ^ 2 := by nlinarith only [sq_nonneg lam]
    have h12 : lam ≤ (1 + lam + lam ^ 2) * (1 + 3 * Mω * MH ^ 2 + MH ^ 2) := by
      simpa only [mul_one] using mul_le_mul h2 h1_ge zero_le_one (by positivity)
    have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h12 (abs_nonneg a))
      hMφ_pos.le
    dsimp only [Me]; linarith only [h3]
  have hfac2 : |a| * Mφ ≤ Me := by
    have h2 : 1 ≤ 1 + lam + lam ^ 2 := by nlinarith only [hlam_pos, sq_nonneg lam]
    have h12 : 1 ≤ (1 + lam + lam ^ 2) * (1 + 3 * Mω * MH ^ 2 + MH ^ 2) := by
      simpa only [mul_one] using mul_le_mul h2 h1_ge zero_le_one (by positivity)
    have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h12 (abs_nonneg a))
      hMφ_pos.le
    dsimp only [Me]; linarith only [h3]
  have hfac3 : |a| * lam ^ 2 * Mφ ≤ Me := by
    have h2 : lam ^ 2 ≤ 1 + lam + lam ^ 2 := by linarith only [hlam_pos]
    have h12 : lam ^ 2 ≤ (1 + lam + lam ^ 2) * (1 + 3 * Mω * MH ^ 2 + MH ^ 2) := by
      simpa only [mul_one] using mul_le_mul h2 h1_ge zero_le_one (by positivity)
    have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h12 (abs_nonneg a))
      hMφ_pos.le
    dsimp only [Me]; linarith only [h3]
  have hfac4 : |a| * ((3 * Mω * MH ^ 2 + lam ^ 2 * MH ^ 2) * Mφ) ≤ Me := by
    have hid : (1 + lam + lam ^ 2) * (1 + 3 * Mω * MH ^ 2 + MH ^ 2) -
        (3 * Mω * MH ^ 2 + lam ^ 2 * MH ^ 2) =
        1 + MH ^ 2 + (lam + lam ^ 2) * (1 + 3 * Mω * MH ^ 2) + lam * MH ^ 2 := by ring
    have hnn : 0 ≤ 1 + MH ^ 2 + (lam + lam ^ 2) * (1 + 3 * Mω * MH ^ 2) + lam * MH ^ 2 := by
      positivity
    have h1 : 3 * Mω * MH ^ 2 + lam ^ 2 * MH ^ 2 ≤
        (1 + lam + lam ^ 2) * (1 + 3 * Mω * MH ^ 2 + MH ^ 2) := by linarith only [hid, hnn]
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hMφ_pos.le) (abs_nonneg a)
    dsimp only [Me]; linarith only [h2]
  refine ⟨Me, by positivity, fun q hq_nn p hp ↦ ?_⟩
  have hexp1 : Real.exp (-lam * q) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith only [hlam_pos, hq_nn])
  have hexp_nn : 0 ≤ Real.exp (-lam * q) := (Real.exp_pos _).le
  have hφ_le : |φ p| ≤ Mφ := (hMφ0 p hp).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hφ'_le : |derivWithin φ (Icc (0 : ℝ) 1) p| ≤ Mφ :=
    (hMφ1 p hp).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hHp_le : |laminarDerivProfile Ω s p| ≤ MH := (hMH0 p hp).trans (le_max_left _ _)
  have hω_le : |ω p| ≤ Mω := (hMω0 p hp).trans (le_max_left _ _)
  have hHp2 : laminarDerivProfile Ω s p ^ 2 ≤ MH ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hHp_le 2
  have hje := stripJet_eigenmodeStrip hω.continuousOn hs hpe a (q := q) hp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hje.1, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos hlam_pos, abs_of_nonneg hexp_nn]
    have h1 : lam * |a| * |φ p| ≤ |a| * lam * Mφ := by
      rw [mul_comm lam |a|]; exact mul_le_mul_of_nonneg_left hφ_le (by positivity)
    exact (mul_le_mul h1 hexp1 hexp_nn (by positivity)).trans (by rw [mul_one]; exact hfac1)
  · rw [hje.2.1, abs_mul, abs_mul, abs_of_nonneg hexp_nn]
    have h1 : |a| * |derivWithin φ (Icc (0 : ℝ) 1) p| ≤ |a| * Mφ :=
      mul_le_mul_of_nonneg_left hφ'_le (abs_nonneg a)
    exact (mul_le_mul h1 hexp1 hexp_nn (by positivity)).trans (by rw [mul_one]; exact hfac2)
  · rw [hje.2.2.1, abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg lam),
      abs_of_nonneg hexp_nn]
    have h1 : lam ^ 2 * |a| * |φ p| ≤ |a| * lam ^ 2 * Mφ := by
      rw [mul_comm (lam ^ 2) |a|]; exact mul_le_mul_of_nonneg_left hφ_le (by positivity)
    exact (mul_le_mul h1 hexp1 hexp_nn (by positivity)).trans (by rw [mul_one]; exact hfac3)
  · rw [hje.2.2.2.1, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos hlam_pos,
      abs_of_nonneg hexp_nn]
    have h1 : lam * |a| * |derivWithin φ (Icc (0 : ℝ) 1) p| ≤ |a| * lam * Mφ := by
      rw [mul_comm lam |a|]; exact mul_le_mul_of_nonneg_left hφ'_le (by positivity)
    exact (mul_le_mul h1 hexp1 hexp_nn (by positivity)).trans (by rw [mul_one]; exact hfac1)
  · rw [hje.2.2.2.2, abs_mul, abs_mul, abs_of_nonneg hexp_nn]
    have htri : |3 * ω p * laminarDerivProfile Ω s p ^ 2 * derivWithin φ (Icc (0 : ℝ) 1) p -
        lam ^ 2 * laminarDerivProfile Ω s p ^ 2 * φ p| ≤
        (3 * Mω * MH ^ 2 + lam ^ 2 * MH ^ 2) * Mφ := by
      have ht := abs_sub
        (3 * ω p * laminarDerivProfile Ω s p ^ 2 * derivWithin φ (Icc (0 : ℝ) 1) p)
        (lam ^ 2 * laminarDerivProfile Ω s p ^ 2 * φ p)
      have ha1 :
          |3 * ω p * laminarDerivProfile Ω s p ^ 2 * derivWithin φ (Icc (0 : ℝ) 1) p| ≤
          3 * Mω * MH ^ 2 * Mφ := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
          abs_of_nonneg (sq_nonneg (laminarDerivProfile Ω s p))]
        have h1 : 3 * |ω p| * laminarDerivProfile Ω s p ^ 2 ≤ 3 * Mω * MH ^ 2 := by
          have := mul_le_mul hω_le hHp2 (sq_nonneg _) hMω_pos.le; linarith only [this]
        exact mul_le_mul h1 hφ'_le (abs_nonneg _) (by positivity)
      have ha2 :
          |lam ^ 2 * laminarDerivProfile Ω s p ^ 2 * φ p| ≤ lam ^ 2 * MH ^ 2 * Mφ := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg lam), abs_of_nonneg (sq_nonneg _)]
        have h1 : lam ^ 2 * laminarDerivProfile Ω s p ^ 2 ≤ lam ^ 2 * MH ^ 2 :=
          mul_le_mul_of_nonneg_left hHp2 (sq_nonneg lam)
        exact mul_le_mul h1 hφ_le (abs_nonneg _) (by positivity)
      linarith only [ht, ha1, ha2]
    have h2 := mul_le_mul_of_nonneg_left htri (abs_nonneg a)
    exact (mul_le_mul h2 hexp1 hexp_nn (by positivity)).trans (by rw [mul_one]; exact hfac4)

/-- Complete proof under standard Lean axioms of `WaterWave.hur_solitary_strip_asymptotics`. -/
theorem hur_solitary_strip_asymptotics_proof {γ : ℝ} {ω : ℝ → ℝ}
    (hω : IsStripHolderVorticity γ ω) {r s : ℝ}
    (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s)
    (hdisp : laminarDispersionIntegral (vorticityPrimitive ω) s < 1)
    (hbern : laminarBernoulli (vorticityPrimitive ω) s = r)
    {h : ℝ → ℝ → ℝ} (hh : IsDubreilJacotinHeightSolution γ ω r h)
    (htop_lim : Tendsto (fun q ↦ h q 1) atTop (𝓝 (laminarDepth (vorticityPrimitive ω) s))) :
    ∃ (lam : ℝ) (φ : ℝ → ℝ) (a lam' : ℝ) (rem : ℝ → ℝ → ℝ),
      IsSolitaryAsymptoticExpansion (vorticityPrimitive ω) s h lam φ a lam' rem ∧
      ((∃ q : ℝ, ∃ p ∈ Icc (0 : ℝ) 1,
        h q p ≠ laminarHeightProfile (vorticityPrimitive ω) s p) → a ≠ 0) := by
  set Ω := vorticityPrimitive ω
  have hΩ := continuousOn_vorticityPrimitive_Icc hω.continuousOn
  obtain ⟨lam, φ, hpe, hφ1⟩ := exists_isPrincipalDispersionEigenpair hΩ hs hdisp
  have hlam_pos : 0 < lam := hpe.lam_pos
  obtain ⟨a, σ, C₁, Q₁, hlam_lt_σ, hσ_lt_2lam, hC₁_pos, hQ₁_nn, hH1_rem⟩ :=
    exists_principal_mode_H1_remainder hω hs hdisp hbern hpe hh htop_lim
  have hσ_pos : 0 < σ := hlam_pos.trans hlam_lt_σ
  obtain ⟨C₃, Q₃, hC₃_pos, hQ₁_le_Q₃, hQ₃_nn, hH2_rem⟩ :=
    remainder_H2_box_decay hω hs hdisp hbern hpe hh htop_lim hlam_lt_σ hσ_lt_2lam
      hC₁_pos hQ₁_nn hH1_rem
  let e : ℝ → ℝ → ℝ := eigenmodeStrip lam a φ
  let rem : ℝ → ℝ → ℝ := fun q p ↦ h q p - laminarHeightProfile Ω s p - e q p
  obtain ⟨hcd_rem, hjet_rem⟩ := stripJet_rem hω hs hpe hh a
  have hcd_h := hh.memStripC2Holder.contDiffOn
  -- Uniform 2-jet bound for rem on [Q₃, ∞) × [0, 1]
  obtain ⟨Bh, _, hBh_nn, _, hBh, _⟩ := hh.memStripC2Holder.exists_common_bounds
  obtain ⟨BH, _, hBH_nn, _, hBH, _⟩ :=
    (memStripC2Holder_laminarStripHeight hω hs).exists_common_bounds
  obtain ⟨Me, hMe_nn, he_jet_bd0⟩ := eigenmode_jet_bounds hω hs hpe a
  let L : ℝ := Bh + BH + Me + 1
  have hL_pos : 0 < L := by positivity
  have he_jet_bd : ∀ q ≥ Q₃, ∀ p ∈ Icc (0 : ℝ) 1,
      |stripDerivQ e q p| ≤ Me ∧ |stripDerivP e q p| ≤ Me ∧
      |stripDerivQQ e q p| ≤ Me ∧ |stripDerivQP e q p| ≤ Me ∧
      |stripDerivPP e q p| ≤ Me :=
    fun q hq p hp ↦ he_jet_bd0 q (hQ₃_nn.trans hq) p hp
  have hlip_rem : ∀ q₁ q₂ p₁ p₂ : ℝ,
      Q₃ ≤ q₁ → Q₃ ≤ q₂ → p₁ ∈ Icc (0 : ℝ) 1 → p₂ ∈ Icc (0 : ℝ) 1 →
      |rem q₁ p₁ - rem q₂ p₂| ≤ L * (|q₁ - q₂| + |p₁ - p₂|) :=
    lipschitz_on_tail_of_contDiffOn_one (hcd_rem.of_le one_le_two)
      (fun q hq p hp ↦ by
        rw [(hjet_rem hp).1]
        have h1 := (hBh (q, p) ⟨mem_univ _, hp⟩).2.1
        have h2 := (he_jet_bd q hq p hp).1
        exact (abs_sub _ _).trans (by dsimp only [L]; linarith))
      (fun q hq p hp ↦ by
        rw [(hjet_rem hp).2.1]
        have h1 := (hBh (q, p) ⟨mem_univ _, hp⟩).2.2.1
        have h2 := (hBH (q, p) ⟨mem_univ _, hp⟩).2.2.1
        rw [stripDerivP_laminarStripHeight hΩ hs q hp] at h2
        have h3 := (he_jet_bd q hq p hp).2.1
        have ht1 := abs_sub (stripDerivP h q p - laminarDerivProfile Ω s p) (stripDerivP e q p)
        have ht2 := abs_sub (stripDerivP h q p) (laminarDerivProfile Ω s p)
        dsimp only [L]; linarith only [ht1, ht2, h1, h2, h3])
  have hlip_remq : ∀ q₁ q₂ p₁ p₂ : ℝ,
      Q₃ ≤ q₁ → Q₃ ≤ q₂ → p₁ ∈ Icc (0 : ℝ) 1 → p₂ ∈ Icc (0 : ℝ) 1 →
      |stripDerivQ rem q₁ p₁ - stripDerivQ rem q₂ p₂| ≤
        L * (|q₁ - q₂| + |p₁ - p₂|) :=
    lipschitz_on_tail_of_contDiffOn_one (contDiffOn_stripDerivQ_of_contDiffOn_two hcd_rem)
      (fun q hq p hp ↦ by
        change |stripDerivQQ rem q p| ≤ L
        rw [(hjet_rem hp).2.2.1]
        have h1 := (hBh (q, p) ⟨mem_univ _, hp⟩).2.2.2.1
        have h2 := (he_jet_bd q hq p hp).2.2.1
        exact (abs_sub _ _).trans (by dsimp only [L]; linarith))
      (fun q hq p hp ↦ by
        rw [stripDerivP_apply, derivWithin_stripDerivQ_eq_stripDerivQP hcd_rem hp,
          (hjet_rem hp).2.2.2.1]
        have h1 := (hBh (q, p) ⟨mem_univ _, hp⟩).2.2.2.2.1
        have h2 := (he_jet_bd q hq p hp).2.2.2.1
        exact (abs_sub _ _).trans (by dsimp only [L]; linarith))
  have hlip_remp : ∀ q₁ q₂ p₁ p₂ : ℝ,
      Q₃ ≤ q₁ → Q₃ ≤ q₂ → p₁ ∈ Icc (0 : ℝ) 1 → p₂ ∈ Icc (0 : ℝ) 1 →
      |stripDerivP rem q₁ p₁ - stripDerivP rem q₂ p₂| ≤
        L * (|q₁ - q₂| + |p₁ - p₂|) :=
    lipschitz_on_tail_of_contDiffOn_one (contDiffOn_stripDerivP_of_contDiffOn_two hcd_rem)
      (fun q hq p hp ↦ by
        change |stripDerivQP rem q p| ≤ L
        rw [(hjet_rem hp).2.2.2.1]
        have h1 := (hBh (q, p) ⟨mem_univ _, hp⟩).2.2.2.2.1
        have h2 := (he_jet_bd q hq p hp).2.2.2.1
        exact (abs_sub _ _).trans (by dsimp only [L]; linarith))
      (fun q hq p hp ↦ by
        change |stripDerivPP rem q p| ≤ L
        rw [(hjet_rem hp).2.2.2.2]
        have h1 := (hBh (q, p) ⟨mem_univ _, hp⟩).2.2.2.2.2
        have h2 := (hBH (q, p) ⟨mem_univ _, hp⟩).2.2.2.2.2
        rw [stripDerivPP_laminarStripHeight hω.continuousOn hs q hp] at h2
        have h3 := (he_jet_bd q hq p hp).2.2.2.2
        have ht1 :=
          abs_sub (stripDerivPP h q p - ω p * laminarDerivProfile Ω s p ^ 3) (stripDerivPP e q p)
        have ht2 := abs_sub (stripDerivPP h q p) (ω p * laminarDerivProfile Ω s p ^ 3)
        dsimp only [L]; linarith only [ht1, ht2, h1, h2, h3])
  let C_E : ℝ := C₁ + C₃
  have hCE_pos : 0 < C_E := by positivity
  obtain ⟨hc_remq, hc_remp, hc_remqq, hc_remqp, hc_rempp⟩ := continuousOn_stripJet_two hcd_rem
  have hslice_int := @intervalIntegrable_slice_p
  have hbox_le_CE : ∀ (F : ℝ → ℝ → ℝ) (g : ℝ × ℝ → ℝ),
      ContinuousOn g closedUnitStrip → (∀ q p, g (q, p) = F q p) →
      (∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1,
        F q p ≤ (rem q p ^ 2 + stripDerivQ rem q p ^ 2 + stripDerivP rem q p ^ 2) +
          (stripDerivQQ rem q p ^ 2 + stripDerivQP rem q p ^ 2 + stripDerivPP rem q p ^ 2)) →
      ∀ aI ≥ Q₃, (∫ q in aI..(aI + 1), ∫ p in (0 : ℝ)..1, F q p) ≤
        C_E * Real.exp (-2 * σ * aI) := by
    intro F g hg hge hpt aI haI
    have hsubA : Icc aI (aI + 1) ×ˢ Icc (0 : ℝ) 1 ⊆ closedUnitStrip :=
      fun _ hz ↦ ⟨mem_univ _, hz.2⟩
    have hc2 := ((hcd_rem.continuousOn.pow 2).add (hc_remq.pow 2)).add (hc_remp.pow 2)
    have hc3 := ((hc_remqq.pow 2).add (hc_remqp.pow 2)).add (hc_rempp.pow 2)
    have he2 : ∀ q p,
        ((Function.uncurry rem ^ 2 + Function.uncurry (stripDerivQ rem) ^ 2) +
          Function.uncurry (stripDerivP rem) ^ 2) (q, p) =
        rem q p ^ 2 + stripDerivQ rem q p ^ 2 + stripDerivP rem q p ^ 2 :=
      fun _ _ ↦ by simp only [Pi.add_apply, Pi.pow_apply, Function.uncurry_apply_pair]
    have he3 : ∀ q p,
        ((Function.uncurry (stripDerivQ (stripDerivQ rem)) ^ 2 +
          Function.uncurry (stripDerivQ (stripDerivP rem)) ^ 2) +
          Function.uncurry (stripDerivP (stripDerivP rem)) ^ 2) (q, p) =
        stripDerivQQ rem q p ^ 2 + stripDerivQP rem q p ^ 2 + stripDerivPP rem q p ^ 2 :=
      fun _ _ ↦ by simp only [Pi.add_apply, Pi.pow_apply, Function.uncurry_apply_pair]; rfl
    have hc1_i := continuousOn_intervalIntegral_p_of_eq (F := F) (hg.mono hsubA) hge
    have hc2_i := continuousOn_intervalIntegral_p_of_eq (hc2.mono hsubA) he2
    have hc3_i := continuousOn_intervalIntegral_p_of_eq (hc3.mono hsubA) he3
    have hmono := intervalIntegral.integral_mono_on (by linarith : aI ≤ aI + 1)
      (hc1_i.intervalIntegrable_of_Icc (μ := volume) (by linarith))
      ((hc2_i.intervalIntegrable_of_Icc (μ := volume) (by linarith)).add
        (hc3_i.intervalIntegrable_of_Icc (μ := volume) (by linarith))) fun q _ ↦ by
      rw [← intervalIntegral.integral_add (hslice_int hc2 he2 q) (hslice_int hc3 he3 q)]
      refine intervalIntegral.integral_mono_on zero_le_one
        (hslice_int hg hge q)
        ((hslice_int hc2 he2 q).add (hslice_int hc3 he3 q)) fun p hp ↦ hpt q p hp
    rw [intervalIntegral.integral_add
      (hc2_i.intervalIntegrable_of_Icc (μ := volume) (by linarith))
      (hc3_i.intervalIntegrable_of_Icc (μ := volume) (by linarith))] at hmono
    have h1 := hH1_rem aI (hQ₁_le_Q₃.trans haI)
    have h2 := hH2_rem aI haI
    dsimp only [C_E]; linarith
  have hH1_0 : ∀ aI ≥ Q₃, (∫ q in aI..(aI + 1), ∫ p in (0 : ℝ)..1,
        (rem q p ^ 2 + stripDerivQ rem q p ^ 2 + stripDerivP rem q p ^ 2)) ≤
      C_E * Real.exp (-2 * σ * aI) := fun aI haI ↦
    (hH1_rem aI (hQ₁_le_Q₃.trans haI)).trans
      (mul_le_mul_of_nonneg_right (by dsimp only [C_E]; linarith) (Real.exp_pos _).le)
  have hH1_q : ∀ aI ≥ Q₃, (∫ q in aI..(aI + 1), ∫ p in (0 : ℝ)..1,
        (stripDerivQ rem q p ^ 2 + stripDerivQ (stripDerivQ rem) q p ^ 2 +
          stripDerivP (stripDerivQ rem) q p ^ 2)) ≤
      C_E * Real.exp (-2 * σ * aI) := fun aI haI ↦ by
    have hcongr : (∫ q in aI..(aI + 1), ∫ p in (0 : ℝ)..1,
          (stripDerivQ rem q p ^ 2 + stripDerivQ (stripDerivQ rem) q p ^ 2 +
            stripDerivP (stripDerivQ rem) q p ^ 2)) =
        ∫ q in aI..(aI + 1), ∫ p in (0 : ℝ)..1,
          (stripDerivQ rem q p ^ 2 + stripDerivQQ rem q p ^ 2 + stripDerivQP rem q p ^ 2) :=
      intervalIntegral.integral_congr fun q _ ↦ intervalIntegral.integral_congr fun p hp ↦ by
        rw [uIcc_of_le zero_le_one] at hp
        rw [stripDerivP_apply, derivWithin_stripDerivQ_eq_stripDerivQP hcd_rem hp]; rfl
    rw [hcongr]
    exact hbox_le_CE
      (fun q p ↦ stripDerivQ rem q p ^ 2 + stripDerivQQ rem q p ^ 2 + stripDerivQP rem q p ^ 2) _
      (((hc_remq.pow 2).add (hc_remqq.pow 2)).add (hc_remqp.pow 2))
      (fun _ _ ↦ by simp only [Pi.add_apply, Pi.pow_apply, Function.uncurry_apply_pair]; rfl)
      (fun q p _ ↦ by
        nlinarith only [sq_nonneg (rem q p), sq_nonneg (stripDerivP rem q p),
          sq_nonneg (stripDerivPP rem q p)]) aI haI
  have hH1_p : ∀ aI ≥ Q₃, (∫ q in aI..(aI + 1), ∫ p in (0 : ℝ)..1,
        (stripDerivP rem q p ^ 2 + stripDerivQ (stripDerivP rem) q p ^ 2 +
          stripDerivP (stripDerivP rem) q p ^ 2)) ≤
      C_E * Real.exp (-2 * σ * aI) := fun aI haI ↦
    hbox_le_CE
      (fun q p ↦ stripDerivP rem q p ^ 2 + stripDerivQP rem q p ^ 2 + stripDerivPP rem q p ^ 2) _
      (((hc_remp.pow 2).add (hc_remqp.pow 2)).add (hc_rempp.pow 2))
      (fun _ _ ↦ by simp only [Pi.add_apply, Pi.pow_apply, Function.uncurry_apply_pair]; rfl)
      (fun q p _ ↦ by
        nlinarith only [sq_nonneg (rem q p), sq_nonneg (stripDerivQ rem q p),
          sq_nonneg (stripDerivQQ rem q p)]) aI haI
  -- Choose Sobolev-Lipschitz rate lam' ∈ (lam, σ)
  let m : ℕ := Nat.ceil (lam / (σ - lam)) + 1
  have hm_ge1 : 1 ≤ m := by omega
  let lam' : ℝ := ((m : ℝ) / ((m : ℝ) + 1)) * σ
  have hlam_lt_lam' : lam < lam' := by
    have hm_gt : lam / (σ - lam) < (m : ℝ) :=
      lt_of_le_of_lt (Nat.le_ceil _) (by dsimp only [m]; push_cast; linarith)
    have hmul := (div_lt_iff₀ (sub_pos.mpr hlam_lt_σ)).mp hm_gt
    dsimp only [lam']
    rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
    linarith only [hmul]
  obtain ⟨K0, hK0_pos, hK0⟩ := sup_exp_of_H1_exp_and_lipschitz (hcd_rem.of_le one_le_two)
    hQ₃_nn hL_pos hσ_pos hCE_pos hlip_rem hH1_0 hm_ge1
  obtain ⟨K1, hK1_pos, hK1⟩ := sup_exp_of_H1_exp_and_lipschitz
    (contDiffOn_stripDerivQ_of_contDiffOn_two hcd_rem) hQ₃_nn hL_pos hσ_pos hCE_pos hlip_remq
    hH1_q hm_ge1
  obtain ⟨K2, hK2_pos, hK2⟩ := sup_exp_of_H1_exp_and_lipschitz
    (contDiffOn_stripDerivP_of_contDiffOn_two hcd_rem) hQ₃_nn hL_pos hσ_pos hCE_pos hlip_remp
    hH1_p hm_ge1
  let C_rem : ℝ := max K0 (max K1 K2)
  have hCrem_nn : 0 ≤ C_rem := le_trans hK0_pos.le (le_max_left _ _)
  have hrem_bd : ∀ q ≥ Q₃, ∀ p ∈ Icc (0 : ℝ) 1,
      |rem q p| ≤ C_rem * Real.exp (-lam' * q) ∧
      |stripDerivQ rem q p| ≤ C_rem * Real.exp (-lam' * q) ∧
      |stripDerivP rem q p| ≤ C_rem * Real.exp (-lam' * q) := fun q hq p hp ↦
    ⟨(hK0 q hq p hp).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le),
     (hK1 q hq p hp).trans (mul_le_mul_of_nonneg_right
       ((le_max_left _ _).trans (le_max_right _ _)) (Real.exp_pos _).le),
     (hK2 q hq p hp).trans (mul_le_mul_of_nonneg_right
       ((le_max_right _ _).trans (le_max_right _ _)) (Real.exp_pos _).le)⟩
  refine ⟨lam, φ, a, lam', rem, ⟨hpe, hφ1, hlam_lt_lam', fun q p _ ↦ ?_,
    C_rem, Q₃, hCrem_nn, hrem_bd⟩, fun hne ha ↦ ?_⟩
  · dsimp only [rem, e]; rw [eigenmodeStrip_apply]; ring
  · refine not_super_lam_decay_of_ne_laminar hω hs hdisp hbern hpe hh htop_lim hne (q_rem := Q₃)
      hlam_lt_lam' hCrem_nn fun q hq p hp ↦ ?_
    have h1 := (hrem_bd q hq p hp).1
    have hreq : rem q p = h q p - laminarHeightProfile Ω s p := by
      dsimp only [rem, e]; rw [eigenmodeStrip_apply, ha]; ring
    rwa [hreq] at h1

end RemainderBootstrap

end WaterWave

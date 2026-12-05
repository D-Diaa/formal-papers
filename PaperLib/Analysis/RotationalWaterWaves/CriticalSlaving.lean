module

public import PaperLib.Analysis.RotationalWaterWaves.CriticalEnergy

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Divergence-Form Dubreil--Jacotin PDE and Master Transverse Slaving

This module derives the exact divergence-form rewriting and exact relative flow-force identity of
the Dubreil--Jacotin height problem around a near-critical laminar flow, defines the weighted-$L^2$
center-transverse decomposition `(A, v)` and center momentum `P`, and proves the exponentially
weighted master transverse slaving inequality used in the proof of
`WaterWave.grovesWahlen_critical_centerManifold`.

## Main declarations

- `WaterWave.centerAmp`, `WaterWave.transversePart`, `WaterWave.centerMomentum`: weighted center
  amplitude, transverse component, and center momentum projection on the unit strip.
- `WaterWave.djQuadFlux`, `WaterWave.bernoulli_flux_sub_eq`: nonlinear vertical flux remainder in
  the exact divergence-form Dubreil--Jacotin PDE.
- `WaterWave.div_form_of_heightSolution`, `WaterWave.relative_flowForce_eq`: exact divergence-form
  PDE and exact slicewise relative flow-force identity.
- `WaterWave.hasDerivAt_centerAmp`, `WaterWave.hasDerivAt_centerMomentum`,
  `WaterWave.master_slaving_inequality`: horizontal evolution of `(A, P)` and the master weighted
  transverse slaving estimate.
-/

@[expose] public section
noncomputable section

namespace WaterWave

open Filter MeasureTheory Set intervalIntegral
open scoped Topology Interval

/-! ### Center-transverse decomposition, exact divergence PDE, and master slaving estimate -/

section DivergencePDEAndSlaving

/-- Weighted $L^2$ center amplitude $A(q) = m_0(s)^{-1} \int_0^1 \frac{u(q, p)\psi_s(p)}{H_p(p; s)}
\,dp$ of a strip perturbation $u$. -/
def centerAmp (Ω : ℝ → ℝ) (s : ℝ) (u : ℝ → ℝ → ℝ) (q : ℝ) : ℝ :=
  (criticalModeNorm Ω s)⁻¹ *
    ∫ p in (0 : ℝ)..1, u q p * criticalMode Ω s p / laminarDerivProfile Ω s p

/-- Definitional function formula for `centerAmp`. -/
lemma centerAmp_def (Ω : ℝ → ℝ) (s : ℝ) (u : ℝ → ℝ → ℝ) :
    centerAmp Ω s u = fun q ↦
      (criticalModeNorm Ω s)⁻¹ *
        ∫ p in (0 : ℝ)..1, u q p * criticalMode Ω s p / laminarDerivProfile Ω s p := rfl

/-- Pointwise evaluation of `centerAmp`. -/
@[simp, grind =] lemma centerAmp_apply (Ω : ℝ → ℝ) (s : ℝ) (u : ℝ → ℝ → ℝ) (q : ℝ) :
    centerAmp Ω s u q =
      (criticalModeNorm Ω s)⁻¹ *
        ∫ p in (0 : ℝ)..1, u q p * criticalMode Ω s p / laminarDerivProfile Ω s p := rfl

/-- Transverse (weighted-$L^2$-orthogonal) component $v(q, p) = u(q, p) - A(q)\psi_s(p)$ of a
strip perturbation $u$. -/
def transversePart (Ω : ℝ → ℝ) (s : ℝ) (u : ℝ → ℝ → ℝ) (q p : ℝ) : ℝ :=
  u q p - centerAmp Ω s u q * criticalMode Ω s p

/-- Definitional function formula for `transversePart`. -/
lemma transversePart_def (Ω : ℝ → ℝ) (s : ℝ) (u : ℝ → ℝ → ℝ) :
    transversePart Ω s u = fun q p ↦ u q p - centerAmp Ω s u q * criticalMode Ω s p := rfl

/-- Pointwise evaluation of `transversePart`. -/
@[simp, grind =] lemma transversePart_apply (Ω : ℝ → ℝ) (s : ℝ) (u : ℝ → ℝ → ℝ) (q p : ℝ) :
    transversePart Ω s u q p = u q p - centerAmp Ω s u q * criticalMode Ω s p := rfl

/-- Center momentum $P(q) = \int_0^1 \psi_s(p) \Psi(q, p)\,dp$ associated with a horizontal
divergence flux $\Psi$. -/
def centerMomentum (Ω : ℝ → ℝ) (s : ℝ) (ψFlux : ℝ → ℝ → ℝ) (q : ℝ) : ℝ :=
  ∫ p in (0 : ℝ)..1, criticalMode Ω s p * ψFlux q p

/-- Definitional function formula for `centerMomentum`. -/
lemma centerMomentum_def (Ω : ℝ → ℝ) (s : ℝ) (ψFlux : ℝ → ℝ → ℝ) :
    centerMomentum Ω s ψFlux = fun q ↦ ∫ p in (0 : ℝ)..1, criticalMode Ω s p * ψFlux q p := rfl

/-- Pointwise evaluation of `centerMomentum`. -/
@[simp, grind =] lemma centerMomentum_apply (Ω : ℝ → ℝ) (s : ℝ) (ψFlux : ℝ → ℝ → ℝ) (q : ℝ) :
    centerMomentum Ω s ψFlux q = ∫ p in (0 : ℝ)..1, criticalMode Ω s p * ψFlux q p := rfl

/-- Nonlinear vertical flux remainder $Q_s(p, w_p, w_q) = \frac{w_p^2(3 H_p + 2 w_p)}{2 h_p^2 H_p^3}
+ \frac{w_q^2}{2 h_p^2}$ in the exact divergence-form Dubreil–Jacotin equation. -/
def djQuadFlux (Ω : ℝ → ℝ) (s p wq wp : ℝ) : ℝ :=
  wp ^ 2 * (3 * laminarDerivProfile Ω s p + 2 * wp) /
      (2 * (laminarDerivProfile Ω s p + wp) ^ 2 * (laminarDerivProfile Ω s p) ^ 3) +
    wq ^ 2 / (2 * (laminarDerivProfile Ω s p + wp) ^ 2)

/-- Definitional function formula for `djQuadFlux`. -/
lemma djQuadFlux_def (Ω : ℝ → ℝ) (s : ℝ) :
    djQuadFlux Ω s = fun p wq wp ↦
      wp ^ 2 * (3 * laminarDerivProfile Ω s p + 2 * wp) /
          (2 * (laminarDerivProfile Ω s p + wp) ^ 2 * (laminarDerivProfile Ω s p) ^ 3) +
        wq ^ 2 / (2 * (laminarDerivProfile Ω s p + wp) ^ 2) := rfl

/-- Pointwise evaluation of `djQuadFlux`. -/
@[simp, grind =] lemma djQuadFlux_apply (Ω : ℝ → ℝ) (s p wq wp : ℝ) :
    djQuadFlux Ω s p wq wp =
      wp ^ 2 * (3 * laminarDerivProfile Ω s p + 2 * wp) /
          (2 * (laminarDerivProfile Ω s p + wp) ^ 2 * (laminarDerivProfile Ω s p) ^ 3) +
        wq ^ 2 / (2 * (laminarDerivProfile Ω s p + wp) ^ 2) := rfl

/-- Algebraic identity rewriting $\frac{1}{2 H_p^2} - \frac{1 + w_q^2}{2 (H_p + w_p)^2}$ as
$\frac{w_p}{H_p^3} - Q_s(p, w_q, w_p)$. -/
theorem bernoulli_flux_sub_eq {Ω : ℝ → ℝ} {s p wq wp : ℝ}
    (hHp : laminarDerivProfile Ω s p ≠ 0) (hhp : laminarDerivProfile Ω s p + wp ≠ 0) :
    1 / (2 * (laminarDerivProfile Ω s p) ^ 2) -
        (1 + wq ^ 2) / (2 * (laminarDerivProfile Ω s p + wp) ^ 2) =
      wp / (laminarDerivProfile Ω s p) ^ 3 - djQuadFlux Ω s p wq wp := by
  rw [djQuadFlux_apply]
  field_simp [hHp, hhp]; ring

/-- Private helper: transfer `ContinuousOn` on `closedUnitStrip` to `Function.uncurry F`. -/
private lemma uncurry_eq_of_eq {F : ℝ → ℝ → ℝ} {G : ℝ × ℝ → ℝ}
    (h : ∀ q p, F q p = G (q, p)) (hG : ContinuousOn G closedUnitStrip) :
    ContinuousOn (Function.uncurry F) closedUnitStrip :=
  hG.congr fun ⟨q, p⟩ _ ↦ h q p

/-- Private helper: differentiate an interval integral over $[0, 1]$ of a jointly $C^1$ strip
function. -/
private lemma hasDerivAt_strip_integral {F Fq : ℝ → ℝ → ℝ}
    (hF : ContinuousOn (Function.uncurry F) closedUnitStrip)
    (hFq : ContinuousOn (Function.uncurry Fq) closedUnitStrip)
    (hd : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1, HasDerivAt (fun x ↦ F x p) (Fq q p) q) (q₀ : ℝ) :
    HasDerivAt (fun x ↦ ∫ p in (0 : ℝ)..1, F x p) (∫ p in (0 : ℝ)..1, Fq q₀ p) q₀ := by
  have hsub : Icc (q₀ - 1) (q₀ + 1) ×ˢ Icc (0 : ℝ) 1 ⊆ closedUnitStrip :=
    fun z hz ↦ ⟨mem_univ z.1, hz.2⟩
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn (hFq.mono hsub)
  have hslice : ∀ {G : ℝ → ℝ → ℝ}, ContinuousOn (Function.uncurry G) closedUnitStrip →
      ∀ x : ℝ, ContinuousOn (G x) (Icc (0 : ℝ) 1) := fun hG x ↦
    hG.comp (continuousOn_const.prodMk continuousOn_id) fun _ hp ↦ ⟨mem_univ x, hp⟩
  have hIoc_sub : Ι (0 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 := by
    rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := F) (F' := Fq) (bound := fun _ ↦ C) (Icc_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall fun x ↦
      ((hslice hF x).mono hIoc_sub).aestronglyMeasurable measurableSet_uIoc)
    ((hslice hF q₀).intervalIntegrable_of_Icc zero_le_one)
    (((hslice hFq q₀).mono hIoc_sub).aestronglyMeasurable measurableSet_uIoc)
    (Eventually.of_forall fun p hp x hx ↦ hC (x, p) ⟨hx, hIoc_sub hp⟩) intervalIntegrable_const
    (Eventually.of_forall fun p hp x _ ↦ hd x p (hIoc_sub hp))).2

/-- Continuity on $\mathbb{R}$ of a vertical integral $\int_0^1 F(q, p)\,dp$ for jointly
continuous $F$ on $\overline{S}$. -/
theorem continuous_strip_integral {F : ℝ → ℝ → ℝ}
    (hF : ContinuousOn (Function.uncurry F) closedUnitStrip) :
    Continuous (fun q ↦ ∫ p in (0 : ℝ)..1, F q p) := by
  rw [continuous_iff_continuousAt]; intro q₀
  have hsub : Icc (q₀ - 1) (q₀ + 1) ×ˢ Icc (0 : ℝ) 1 ⊆ closedUnitStrip :=
    fun z hz ↦ ⟨mem_univ z.1, hz.2⟩
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn (hF.mono hsub)
  have hIoc_sub : Ι (0 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 := by
    rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self
  have hslice : ∀ x : ℝ, ContinuousOn (F x) (Icc (0 : ℝ) 1) := fun x ↦
    hF.comp (continuousOn_const.prodMk continuousOn_id) fun _ hp ↦ ⟨mem_univ x, hp⟩
  refine intervalIntegral.continuousAt_of_dominated_interval (μ := volume)
    (F := F) (bound := fun _ ↦ C)
    (Eventually.of_forall fun x ↦
      ((hslice x).mono hIoc_sub).aestronglyMeasurable measurableSet_uIoc)
    ?_ intervalIntegrable_const (Eventually.of_forall fun p hp ↦ ?_)
  · filter_upwards [Icc_mem_nhds (by linarith : q₀ - 1 < q₀) (by linarith : q₀ < q₀ + 1)] with x hx
    exact Eventually.of_forall fun p hp ↦ hC (x, p) ⟨hx, hIoc_sub hp⟩
  · have hcp : ContinuousOn (fun x : ℝ ↦ F x p) (Icc (q₀ - 1) (q₀ + 1)) :=
      (hF.mono hsub).comp (continuousOn_id.prodMk continuousOn_const)
        fun x hx ↦ ⟨hx, hIoc_sub hp⟩
    exact hcp.continuousAt (Icc_mem_nhds (by linarith) (by linarith))

/-- Exact divergence-form Dubreil–Jacotin PDE and top Bernoulli boundary condition for
$w(q, p) = h(q, p) - H(p; s)$, $\Psi(q, p) = \frac{h_q}{h_p}$, and
$\Phi(q, p) = \frac{w_p}{H_p^3} - Q_s(p, w_q, w_p)$. -/
theorem div_form_of_heightSolution {γ : ℝ} {ω : ℝ → ℝ}
    (hω : ContinuousOn ω (Icc (0 : ℝ) 1)) {s : ℝ}
    (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s) {h : ℝ → ℝ → ℝ}
    (hh : IsDubreilJacotinHeightSolution γ ω (laminarBernoulli (vorticityPrimitive ω) s) h) :
    let Ω := vorticityPrimitive ω
    let w : ℝ → ℝ → ℝ := fun q p ↦ h q p - laminarHeightProfile Ω s p
    let Ψ : ℝ → ℝ → ℝ := fun q p ↦ stripDerivQ h q p / stripDerivP h q p
    let Φ : ℝ → ℝ → ℝ := fun q p ↦
      (stripDerivP h q p - laminarDerivProfile Ω s p) / (laminarDerivProfile Ω s p) ^ 3 -
        djQuadFlux Ω s p (stripDerivQ h q p) (stripDerivP h q p - laminarDerivProfile Ω s p)
    (∀ q : ℝ, w q 0 = 0) ∧
    (∀ q : ℝ, Φ q 1 = w q 1) ∧
    (∃ D : ℝ → ℝ → ℝ, ContinuousOn (Function.uncurry D) closedUnitStrip ∧
      (∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1, HasDerivAt (fun x ↦ Ψ x p) (D q p) q) ∧
      (∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (Φ q) (-D q p) (Icc (0 : ℝ) 1) p)) := by
  intro Ω w Ψ Φ
  have hΩ := continuousOn_vorticityPrimitive_Icc hω
  have hcd := hh.memStripC2Holder.contDiffOn
  have hQ1 := contDiffOn_stripDerivQ_of_contDiffOn_two hcd
  have hP1 := contDiffOn_stripDerivP_of_contDiffOn_two hcd
  have hHp_ne : ∀ p ∈ Icc (0 : ℝ) 1, laminarDerivProfile Ω s p ≠ 0 :=
    fun _ hp ↦ (laminarDerivProfile_pos (hs.radicand_pos hp)).ne'
  have hΦ_eq : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1,
      Φ q p = s ^ 2 / 2 - Ω p - (1 + (stripDerivQ h q p) ^ 2) / (2 * (stripDerivP h q p) ^ 2) := by
    intro q p hp
    have h1 := bernoulli_flux_sub_eq (Ω := Ω) (s := s) (p := p)
      (wq := stripDerivQ h q p) (wp := stripDerivP h q p - laminarDerivProfile Ω s p)
      (hHp_ne p hp) (by simpa only [add_sub_cancel] using hh.stripDerivP_ne_zero (q := q) hp)
    have h2 := interior_bernoulli_laminarDerivProfile (hs.radicand_pos hp)
    dsimp only [Φ]; rw [add_sub_cancel] at h1; linarith
  refine ⟨fun q ↦ by simp only [w, hh.bot_zero q, laminarHeightProfile_zero, sub_self],
    fun q ↦ ?_, ?_⟩
  · have hp1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
    rw [hΦ_eq q 1 hp1]
    have htop := hh.top_bernoulli q
    rw [laminarBernoulli_apply, laminarDepth_apply] at htop
    dsimp only [w]; linarith
  · let D : ℝ → ℝ → ℝ := fun q p ↦
      (stripDerivQQ h q p * stripDerivP h q p - stripDerivQ h q p * stripDerivQP h q p) /
        (stripDerivP h q p) ^ 2
    have hD_cont : ContinuousOn (Function.uncurry D) closedUnitStrip := by
      have hcQ := hQ1.continuousOn; have hcP := hP1.continuousOn
      have hcQQ := continuousOn_stripDerivQ_of_contDiffOn_one hQ1
      have hcQP := continuousOn_stripDerivQ_of_contDiffOn_one hP1
      exact ((hcQQ.mul hcP).sub (hcQ.mul hcQP)).div (hcP.pow 2) fun z hz ↦
        pow_ne_zero 2 (hh.stripDerivP_ne_zero (mem_closedUnitStrip_iff.mp hz))
    refine ⟨D, hD_cont, fun q p hp ↦ ?_, fun q p hp ↦ ?_⟩
    · have hdQ : HasDerivAt (fun x ↦ stripDerivQ h x p) (stripDerivQQ h q p) q := by
        have hd := hasDerivAt_stripDerivQ_of_contDiffOn_one hQ1 (q := q) hp
        rwa [← stripDerivQ_eq_fderivWithin_of_contDiffOn_one hQ1 hp] at hd
      have hdP : HasDerivAt (fun x ↦ stripDerivP h x p) (stripDerivQP h q p) q := by
        have hd := hasDerivAt_stripDerivQ_of_contDiffOn_one hP1 (q := q) hp
        rwa [← stripDerivQ_eq_fderivWithin_of_contDiffOn_one hP1 hp] at hd
      exact hdQ.div hdP (hh.stripDerivP_ne_zero (q := q) hp)
    · have hdQ : HasDerivWithinAt (fun p' ↦ stripDerivQ h q p')
          (stripDerivQP h q p) (Icc 0 1) p := by
        have hd := hasDerivWithinAt_stripDerivP_of_contDiffOn_one hQ1 (q := q) hp
        rwa [← stripDerivP_eq_fderivWithin_of_contDiffOn_one hQ1 hp, stripDerivP_apply,
          derivWithin_stripDerivQ_eq_stripDerivQP hcd hp] at hd
      have hdP : HasDerivWithinAt (fun p' ↦ stripDerivP h q p')
          (stripDerivPP h q p) (Icc 0 1) p := by
        have hd := hasDerivWithinAt_stripDerivP_of_contDiffOn_one hP1 (q := q) hp
        rwa [← stripDerivP_eq_fderivWithin_of_contDiffOn_one hP1 hp] at hd
      have hp_ne := hh.stripDerivP_ne_zero (q := q) hp
      have h2p2_ne : 2 * (stripDerivP h q p) ^ 2 ≠ 0 :=
        mul_ne_zero two_ne_zero (pow_ne_zero 2 hp_ne)
      have hd_num : HasDerivWithinAt (fun p' ↦ 1 + (stripDerivQ h q p') ^ 2)
          (2 * stripDerivQ h q p * stripDerivQP h q p) (Icc 0 1) p :=
        ((hdQ.pow 2).const_add 1).congr_deriv (by ring)
      have hd_den : HasDerivWithinAt (fun p' ↦ 2 * (stripDerivP h q p') ^ 2)
          (4 * stripDerivP h q p * stripDerivPP h q p) (Icc 0 1) p :=
        ((hdP.pow 2).const_mul 2).congr_deriv (by ring)
      have hd_alt := ((hasDerivWithinAt_vorticityPrimitive_Icc hω hp).const_sub (s ^ 2 / 2)).sub
        (hd_num.div hd_den h2p2_ne)
      have hcongr : EqOn (Φ q)
          (fun p' ↦ s ^ 2 / 2 - Ω p' -
            (1 + (stripDerivQ h q p') ^ 2) / (2 * (stripDerivP h q p') ^ 2)) (Icc 0 1) :=
        fun p' hp' ↦ hΦ_eq q p' hp'
      have hpde := hh.pde_closed hω (q := q) hp; rw [dubreilJacotinOp_apply] at hpde
      refine (hd_alt.congr_deriv ?_).congr hcongr (hcongr hp)
      dsimp only [D]
      have hqq : stripDerivQQ h q p =
          -((1 + (stripDerivQ h q p) ^ 2) / (stripDerivP h q p) ^ 2 * stripDerivPP h q p) +
            2 * (stripDerivQ h q p / stripDerivP h q p) * stripDerivQP h q p +
            ω p * stripDerivP h q p := by linarith
      rw [hqq]; field_simp [hp_ne]; ring

/-- Exact relative flow-force identity at every horizontal slice $q \in \mathbb{R}$:
$2(\mathcal{S}(h) - \sigma(s; R(s))) = \int_0^1 \frac{w_p^2}{H_p^3}\,dp - w(q, 1)^2 -
\int_0^1 \frac{w_p^3}{h_p H_p^3}\,dp - \int_0^1 \frac{w_q^2}{h_p}\,dp$. -/
theorem relative_flowForce_eq {γ : ℝ} {ω : ℝ → ℝ} (hω : ContinuousOn ω (Icc (0 : ℝ) 1)) {s : ℝ}
    (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s) {h : ℝ → ℝ → ℝ}
    (hh : IsDubreilJacotinHeightSolution γ ω (laminarBernoulli (vorticityPrimitive ω) s) h)
    (q : ℝ) :
    let Ω := vorticityPrimitive ω
    let w : ℝ → ℝ → ℝ := fun q' p ↦ h q' p - laminarHeightProfile Ω s p
    let wp : ℝ → ℝ → ℝ := fun q' p ↦ stripDerivP h q' p - laminarDerivProfile Ω s p
    2 * (waveFlowForce ω (laminarBernoulli Ω s) h -
        laminarAuxSigma Ω (laminarBernoulli Ω s) s) =
      (∫ p in (0 : ℝ)..1, wp q p ^ 2 / (laminarDerivProfile Ω s p) ^ 3) - w q 1 ^ 2 -
        (∫ p in (0 : ℝ)..1, wp q p ^ 3 / (stripDerivP h q p * (laminarDerivProfile Ω s p) ^ 3)) -
        (∫ p in (0 : ℝ)..1, (stripDerivQ h q p) ^ 2 / stripDerivP h q p) := by
  intro Ω w wp
  have hΩ := continuousOn_vorticityPrimitive_Icc hω
  have hcHp := continuousOn_laminarDerivProfile hΩ hs
  have hcH := continuousOn_laminarHeightProfile hΩ hs
  obtain ⟨hch, hcQ, hcP⟩ := hh.continuousOn_slice_jet q
  have hHp_ne : ∀ p ∈ Icc (0 : ℝ) 1, laminarDerivProfile Ω s p ≠ 0 :=
    fun _ hp ↦ (laminarDerivProfile_pos (hs.radicand_pos hp)).ne'
  rw [← hh.hodographFlowForce_eq_waveFlowForce hω q, hodographFlowForce_apply,
    laminarAuxSigma_apply]
  have hint_ff : IntervalIntegrable
      (fun p ↦ hodographFlowForceIntegrand Ω (laminarBernoulli Ω s)
        (h q p) (stripDerivQ h q p) (stripDerivP h q p) p) volume 0 1 :=
    (((((((continuousOn_const.sub (hcQ.pow 2)).div (continuousOn_const.mul (hcP.pow 2))
      fun _ hp ↦ mul_ne_zero two_ne_zero (pow_ne_zero 2 (hh.stripDerivP_ne_zero hp))).sub
      hch).sub hΩ).add continuousOn_const).add continuousOn_const).mul
      hcP).intervalIntegrable_of_Icc zero_le_one
  have hint_sig : IntervalIntegrable
      (laminarAuxSigmaIntegrand Ω (laminarBernoulli Ω s) s) volume 0 1 :=
    ((((((continuousOn_const.div (continuousOn_const.mul (hcHp.pow 2))
      fun _ hp ↦ mul_ne_zero two_ne_zero (pow_ne_zero 2 (hHp_ne _ hp))).sub
      hcH).sub hΩ).add continuousOn_const).add continuousOn_const).mul
      hcHp).intervalIntegrable_of_Icc zero_le_one
  rw [← integral_sub hint_ff hint_sig]
  have hcwp : ContinuousOn (wp q) (Icc (0 : ℝ) 1) := hcP.sub hcHp
  have hint_1 : IntervalIntegrable
      (fun p ↦ wp q p ^ 2 / (laminarDerivProfile Ω s p) ^ 3) volume 0 1 :=
    ((hcwp.pow 2).div (hcHp.pow 3) fun _ hp ↦ pow_ne_zero 3 (hHp_ne _ hp)).intervalIntegrable_of_Icc
      zero_le_one
  have hint_2 : IntervalIntegrable
      (fun p ↦ wp q p ^ 3 / (stripDerivP h q p * (laminarDerivProfile Ω s p) ^ 3)) volume 0 1 :=
    ((hcwp.pow 3).div (hcP.mul (hcHp.pow 3)) fun _ hp ↦
      mul_ne_zero (hh.stripDerivP_ne_zero hp)
        (pow_ne_zero 3 (hHp_ne _ hp))).intervalIntegrable_of_Icc zero_le_one
  have hint_3 : IntervalIntegrable
      (fun p ↦ (stripDerivQ h q p) ^ 2 / stripDerivP h q p) volume 0 1 :=
    ((hcQ.pow 2).div hcP fun _ hp ↦ hh.stripDerivP_ne_zero hp).intervalIntegrable_of_Icc zero_le_one
  have hint_4 : IntervalIntegrable
      (fun p ↦ (laminarHeightProfile Ω s 1 - h q p) * stripDerivP h q p -
        (laminarHeightProfile Ω s 1 - laminarHeightProfile Ω s p) *
          laminarDerivProfile Ω s p) volume 0 1 :=
    (((continuousOn_const.sub hch).mul hcP).sub
      ((continuousOn_const.sub hcH).mul hcHp)).intervalIntegrable_of_Icc zero_le_one
  have hcongr : EqOn
      (fun p ↦ hodographFlowForceIntegrand Ω (laminarBernoulli Ω s)
        (h q p) (stripDerivQ h q p) (stripDerivP h q p) p -
        laminarAuxSigmaIntegrand Ω (laminarBernoulli Ω s) s p)
      (fun p ↦ (1 / 2 : ℝ) * (wp q p ^ 2 / (laminarDerivProfile Ω s p) ^ 3) -
        (1 / 2 : ℝ) * (wp q p ^ 3 / (stripDerivP h q p * (laminarDerivProfile Ω s p) ^ 3)) -
        (1 / 2 : ℝ) * ((stripDerivQ h q p) ^ 2 / stripDerivP h q p) +
        ((laminarHeightProfile Ω s 1 - h q p) * stripDerivP h q p -
          (laminarHeightProfile Ω s 1 - laminarHeightProfile Ω s p) *
            laminarDerivProfile Ω s p)) (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]; intro p hp; dsimp only
    rw [hodographFlowForceIntegrand_apply, laminarAuxSigmaIntegrand_apply,
      laminarBernoulli_apply, laminarDepth_apply]
    have hbern := interior_bernoulli_laminarDerivProfile (hs.radicand_pos hp)
    have hHp_ne' := hHp_ne p hp; have hhp_ne' := hh.stripDerivP_ne_zero (q := q) hp
    dsimp only [wp]
    have hsub : s ^ 2 / 2 - Ω p = 1 / (2 * (laminarDerivProfile Ω s p) ^ 2) := hbern.symm
    have hrew1 : (1 - (stripDerivQ h q p) ^ 2) / (2 * (stripDerivP h q p) ^ 2) - h q p - Ω p +
        Ω 1 + (s ^ 2 / 2 - Ω 1 + laminarHeightProfile Ω s 1) =
        (1 - (stripDerivQ h q p) ^ 2) / (2 * (stripDerivP h q p) ^ 2) +
          1 / (2 * (laminarDerivProfile Ω s p) ^ 2) + (laminarHeightProfile Ω s 1 - h q p) := by
      linarith
    have hrew2 : 1 / (2 * (laminarDerivProfile Ω s p) ^ 2) - laminarHeightProfile Ω s p - Ω p +
        Ω 1 + (s ^ 2 / 2 - Ω 1 + laminarHeightProfile Ω s 1) =
        1 / (laminarDerivProfile Ω s p) ^ 2 +
          (laminarHeightProfile Ω s 1 - laminarHeightProfile Ω s p) := by
      have : 1 / (2 * (laminarDerivProfile Ω s p) ^ 2) +
          1 / (2 * (laminarDerivProfile Ω s p) ^ 2) = 1 / (laminarDerivProfile Ω s p) ^ 2 := by
        field_simp [hHp_ne']; ring
      linarith
    rw [hrew1, hrew2]; field_simp [hHp_ne', hhp_ne']; ring
  have hint_top : (∫ p in (0 : ℝ)..1,
      ((laminarHeightProfile Ω s 1 - h q p) * stripDerivP h q p -
        (laminarHeightProfile Ω s 1 - laminarHeightProfile Ω s p) *
          laminarDerivProfile Ω s p)) = -(1 / 2 : ℝ) * w q 1 ^ 2 := by
    have hcd1 := hh.memStripC2Holder.contDiffOn.of_le one_le_two
    have hd1 : ∀ p ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun p' ↦ laminarHeightProfile Ω s 1 * h q p' - h q p' ^ 2 / 2)
          ((laminarHeightProfile Ω s 1 - h q p) * stripDerivP h q p) (Icc (0 : ℝ) 1) p := by
      intro p hp
      have hdh : HasDerivWithinAt (fun p' ↦ h q p') (stripDerivP h q p) (Icc (0 : ℝ) 1) p := by
        have hd := hasDerivWithinAt_stripDerivP_of_contDiffOn_one hcd1 (q := q) hp
        rwa [← stripDerivP_eq_fderivWithin_of_contDiffOn_one hcd1 hp] at hd
      exact ((hdh.const_mul _).sub ((hdh.pow 2).div_const 2)).congr_deriv (by ring)
    have hd2 : ∀ p ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun p' ↦ laminarHeightProfile Ω s 1 * laminarHeightProfile Ω s p' -
            laminarHeightProfile Ω s p' ^ 2 / 2)
          ((laminarHeightProfile Ω s 1 - laminarHeightProfile Ω s p) *
            laminarDerivProfile Ω s p) (Icc (0 : ℝ) 1) p := fun p hp ↦ by
      have hdH := hasDerivWithinAt_laminarHeightProfile hΩ hs hp
      exact ((hdH.const_mul _).sub ((hdH.pow 2).div_const 2)).congr_deriv (by ring)
    have hftc := integral_eq_sub_of_hasDerivWithinAt_Icc zero_le_one
      (fun p hp ↦ (hd1 p hp).sub (hd2 p hp))
      (((continuousOn_const.sub hch).mul hcP).sub ((continuousOn_const.sub hcH).mul hcHp))
    rw [hftc]; dsimp only [w, Pi.sub_apply]
    rw [hh.bot_zero q, laminarHeightProfile_zero]; ring
  rw [integral_congr hcongr,
    integral_add (((hint_1.const_mul _).sub (hint_2.const_mul _)).sub (hint_3.const_mul _)) hint_4,
    integral_sub ((hint_1.const_mul _).sub (hint_2.const_mul _)) (hint_3.const_mul _),
    integral_sub (hint_1.const_mul _) (hint_2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hint_top]
  ring

/-- Derivative of `centerAmp Ω s d` along $q$ for any $C^1(\overline{S})$ strip function $d$. -/
theorem hasDerivAt_centerAmp {Ω : ℝ → ℝ} (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1)) {s : ℝ}
    (hs : IsAdmissibleLaminarSpeed Ω s) {d : ℝ → ℝ → ℝ}
    (hd : ContDiffOn ℝ 1 (Function.uncurry d) closedUnitStrip) (q : ℝ) :
    HasDerivAt (centerAmp Ω s d) (centerAmp Ω s (stripDerivQ d) q) q := by
  have hcHp := continuousOn_laminarDerivProfile hΩ hs
  have hcψ := continuousOn_criticalMode hΩ hs
  have hHp_ne : ∀ z ∈ closedUnitStrip, laminarDerivProfile Ω s z.2 ≠ 0 :=
    fun z hz ↦ (laminarDerivProfile_pos (hs.radicand_pos (mem_closedUnitStrip_iff.mp hz))).ne'
  have hc_wt : ContinuousOn (fun z : ℝ × ℝ ↦ criticalMode Ω s z.2 / laminarDerivProfile Ω s z.2)
      closedUnitStrip :=
    (hcψ.comp continuousOn_snd fun _ hz ↦ mem_closedUnitStrip_iff.mp hz).div
      (hcHp.comp continuousOn_snd fun _ hz ↦ mem_closedUnitStrip_iff.mp hz) hHp_ne
  have hF : ContinuousOn (Function.uncurry fun x p ↦
      d x p * criticalMode Ω s p / laminarDerivProfile Ω s p) closedUnitStrip :=
    uncurry_eq_of_eq (fun _ _ ↦ by dsimp only [Function.uncurry, Pi.mul_apply]; ring)
      (hd.continuousOn.mul hc_wt)
  have hFq : ContinuousOn (Function.uncurry fun x p ↦
      stripDerivQ d x p * criticalMode Ω s p / laminarDerivProfile Ω s p) closedUnitStrip :=
    uncurry_eq_of_eq (fun _ _ ↦ by dsimp only [Function.uncurry, Pi.mul_apply]; ring)
      ((continuousOn_stripDerivQ_of_contDiffOn_one hd).mul hc_wt)
  have hd_int := hasDerivAt_strip_integral hF hFq (fun q' p hp ↦ by
    have hdq : HasDerivAt (fun x ↦ d x p) (stripDerivQ d q' p) q' := by
      have h1 := hasDerivAt_stripDerivQ_of_contDiffOn_one hd (q := q') hp
      rwa [← stripDerivQ_eq_fderivWithin_of_contDiffOn_one hd hp] at h1
    exact ((hdq.mul_const _).div_const _)) q
  rw [centerAmp_def, centerAmp_apply]
  exact hd_int.const_mul _

/-- Exact horizontal evolution of `centerMomentum` for any divergence-form perturbation
$\partial_q \Psi_d + \partial_p (\frac{d_p}{H_p^3} + R_2) = 0$ with $d(q, 0) = 0$ and
$(\frac{d_p}{H_p^3} + R_2)|_{p=1} = d(q, 1)$. -/
theorem hasDerivAt_centerMomentum {Ω : ℝ → ℝ} (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1)) {s : ℝ}
    (hs : IsAdmissibleLaminarSpeed Ω s) {d ψFlux R₂ D : ℝ → ℝ → ℝ}
    (hd : ContDiffOn ℝ 1 (Function.uncurry d) closedUnitStrip)
    (hψ_cont : ContinuousOn (Function.uncurry ψFlux) closedUnitStrip)
    (hR₂_cont : ContinuousOn (Function.uncurry R₂) closedUnitStrip)
    (hD_cont : ContinuousOn (Function.uncurry D) closedUnitStrip)
    (hbot : ∀ q : ℝ, d q 0 = 0)
    (htop : ∀ q : ℝ, stripDerivP d q 1 / (laminarDerivProfile Ω s 1) ^ 3 + R₂ q 1 = d q 1)
    (hdψ : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1, HasDerivAt (fun x ↦ ψFlux x p) (D q p) q)
    (hdΦ : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun p' ↦ stripDerivP d q p' / (laminarDerivProfile Ω s p') ^ 3 + R₂ q p')
        (-D q p) (Icc (0 : ℝ) 1) p) (q : ℝ) :
    HasDerivAt (centerMomentum Ω s ψFlux)
      (criticalExcess Ω s * d q 1 +
        ∫ p in (0 : ℝ)..1,
          (laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s * R₂ q p) q := by
  have hcHp := continuousOn_laminarDerivProfile hΩ hs
  have hcψ := continuousOn_criticalMode hΩ hs
  have hIpos := laminarDispersionIntegral_pos hΩ hs
  have hHp_ne : ∀ p ∈ Icc (0 : ℝ) 1, laminarDerivProfile Ω s p ≠ 0 :=
    fun _ hp ↦ (laminarDerivProfile_pos (hs.radicand_pos hp)).ne'
  have hcψ_strip : ContinuousOn (fun z : ℝ × ℝ ↦ criticalMode Ω s z.2) closedUnitStrip :=
    hcψ.comp continuousOn_snd fun _ hz ↦ mem_closedUnitStrip_iff.mp hz
  have hd_mom := hasDerivAt_strip_integral
    (F := fun x p ↦ criticalMode Ω s p * ψFlux x p)
    (Fq := fun x p ↦ criticalMode Ω s p * D x p)
    (uncurry_eq_of_eq (fun _ _ ↦ rfl) (hcψ_strip.mul hψ_cont))
    (uncurry_eq_of_eq (fun _ _ ↦ rfl) (hcψ_strip.mul hD_cont))
    (fun q' p hp ↦ (hdψ q' p hp).const_mul (criticalMode Ω s p)) q
  rw [centerMomentum_def]
  refine hd_mom.congr_deriv ?_
  let Φ : ℝ → ℝ := fun p ↦ stripDerivP d q p / (laminarDerivProfile Ω s p) ^ 3 + R₂ q p
  have hΦ_cont : ContinuousOn Φ (Icc (0 : ℝ) 1) :=
    (((continuousOn_stripDerivP_of_contDiffOn_one hd).comp
      (continuousOn_const.prodMk continuousOn_id) fun _ hp ↦ ⟨mem_univ q, hp⟩).div
      (hcHp.pow 3) fun _ hp ↦ pow_ne_zero 3 (hHp_ne _ hp)).add
      (hR₂_cont.comp (continuousOn_const.prodMk continuousOn_id) fun _ hp ↦ ⟨mem_univ q, hp⟩)
  have hD_slice : ContinuousOn (D q) (Icc (0 : ℝ) 1) :=
    hD_cont.comp (continuousOn_const.prodMk continuousOn_id) fun _ hp ↦ ⟨mem_univ q, hp⟩
  have hprod_deriv : ∀ p ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun p' ↦ criticalMode Ω s p' * Φ p')
        ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s * Φ p -
          criticalMode Ω s p * D q p) (Icc (0 : ℝ) 1) p := fun p hp ↦
    ((hasDerivWithinAt_criticalMode hΩ hs hp).mul (hdΦ q p hp)).congr_deriv (by ring)
  have hftc := integral_eq_sub_of_hasDerivWithinAt_Icc zero_le_one hprod_deriv
    ((((hcHp.pow 3).div_const _).mul hΦ_cont).sub (hcψ.mul hD_slice))
  rw [criticalMode_one hΩ hs, criticalMode_zero, one_mul, zero_mul, sub_zero] at hftc
  have hΦ1 : Φ 1 = d q 1 := htop q
  have hint_a : IntervalIntegrable
      (fun p ↦ (laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s * Φ p)
      volume 0 1 :=
    (((hcHp.pow 3).div_const _).mul hΦ_cont).intervalIntegrable_of_Icc zero_le_one
  have hint_b : IntervalIntegrable (fun p ↦ criticalMode Ω s p * D q p) volume 0 1 :=
    (hcψ.mul hD_slice).intervalIntegrable_of_Icc zero_le_one
  rw [integral_sub hint_a hint_b, hΦ1] at hftc
  have hdp_cont : ContinuousOn (stripDerivP d q) (Icc (0 : ℝ) 1) :=
    (continuousOn_stripDerivP_of_contDiffOn_one hd).comp
      (continuousOn_const.prodMk continuousOn_id) fun _ hp ↦ ⟨mem_univ q, hp⟩
  have hR₂_slice : ContinuousOn (R₂ q) (Icc (0 : ℝ) 1) :=
    hR₂_cont.comp (continuousOn_const.prodMk continuousOn_id) fun _ hp ↦ ⟨mem_univ q, hp⟩
  have hcongr : EqOn (fun p ↦ (laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s * Φ p)
      (fun p ↦ (laminarDispersionIntegral Ω s)⁻¹ * stripDerivP d q p +
        (laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s * R₂ q p)
      (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]; intro p hp; dsimp only [Φ]
    have h1 : laminarDerivProfile Ω s p ≠ 0 := hHp_ne p hp
    have h2 : laminarDispersionIntegral Ω s ≠ 0 := hIpos.ne'
    field_simp
  have hint_dp : (∫ p in (0 : ℝ)..1, stripDerivP d q p) = d q 1 := by
    have h1 := integral_eq_sub_of_hasDerivWithinAt_Icc zero_le_one (fun p hp ↦ by
      have h := hasDerivWithinAt_stripDerivP_of_contDiffOn_one hd (q := q) hp
      rwa [← stripDerivP_eq_fderivWithin_of_contDiffOn_one hd hp] at h) hdp_cont
    rw [hbot q, sub_zero] at h1; exact h1
  have hint_R2 : IntervalIntegrable
      (fun p ↦ (laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s * R₂ q p)
      volume 0 1 :=
    (((hcHp.pow 3).div_const _).mul hR₂_slice).intervalIntegrable_of_Icc zero_le_one
  rw [integral_congr hcongr,
    integral_add ((hdp_cont.intervalIntegrable_of_Icc zero_le_one).const_mul _) hint_R2,
    intervalIntegral.integral_const_mul, hint_dp] at hftc
  rw [criticalExcess_apply]; linarith

/-- Private Cauchy--Schwarz helper: $u(1)^2 \le I(s) \int_0^1 \frac{u'(p)^2}{H_p(p; s)^3}\,dp$
for any $u$ on $[0, 1]$ with $u(0) = 0$ and continuous derivative $u'$ on $[0, 1]$. -/
private lemma sq_eval_one_le_dispersion_mul {Ω : ℝ → ℝ} (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1))
    {s : ℝ} (hs : IsAdmissibleLaminarSpeed Ω s) {u u' : ℝ → ℝ}
    (hu' : ContinuousOn u' (Icc (0 : ℝ) 1))
    (hd : ∀ p ∈ Icc (0 : ℝ) 1, HasDerivWithinAt u (u' p) (Icc (0 : ℝ) 1) p) (hu0 : u 0 = 0) :
    u 1 ^ 2 ≤ laminarDispersionIntegral Ω s *
      ∫ p in (0 : ℝ)..1, u' p ^ 2 / (laminarDerivProfile Ω s p) ^ 3 := by
  have hcHp := continuousOn_laminarDerivProfile hΩ hs
  have hIpos := laminarDispersionIntegral_pos hΩ hs
  have hHp_pos : ∀ p ∈ Icc (0 : ℝ) 1, 0 < laminarDerivProfile Ω s p :=
    fun _ hp ↦ laminarDerivProfile_pos (hs.radicand_pos hp)
  have hHp_ne : ∀ p ∈ Icc (0 : ℝ) 1, laminarDerivProfile Ω s p ≠ 0 :=
    fun p hp ↦ (hHp_pos p hp).ne'
  have hu1 : u 1 = ∫ p in (0 : ℝ)..1, u' p := by
    rw [integral_eq_sub_of_hasDerivWithinAt_Icc zero_le_one hd hu', hu0, sub_zero]
  set I := laminarDispersionIntegral Ω s
  set E := ∫ p in (0 : ℝ)..1, u' p ^ 2 / (laminarDerivProfile Ω s p) ^ 3
  have hnn : 0 ≤ ∫ p in (0 : ℝ)..1, (laminarDerivProfile Ω s p) ^ 3 *
      (I * (u' p / (laminarDerivProfile Ω s p) ^ 3) - u 1) ^ 2 :=
    integral_nonneg zero_le_one fun p hp ↦
      mul_nonneg (pow_nonneg (hHp_pos p hp).le 3) (sq_nonneg _)
  have hiE : IntervalIntegrable (fun p ↦ u' p ^ 2 / (laminarDerivProfile Ω s p) ^ 3) volume 0 1 :=
    ((hu'.pow 2).div (hcHp.pow 3) fun p hp ↦
      pow_ne_zero 3 (hHp_ne p hp)).intervalIntegrable_of_Icc zero_le_one
  have hiU : IntervalIntegrable u' volume 0 1 := hu'.intervalIntegrable_of_Icc zero_le_one
  have hiH : IntervalIntegrable (fun p ↦ (laminarDerivProfile Ω s p) ^ 3) volume 0 1 :=
    (hcHp.pow 3).intervalIntegrable_of_Icc zero_le_one
  have hcongr : EqOn (fun p ↦ (laminarDerivProfile Ω s p) ^ 3 *
        (I * (u' p / (laminarDerivProfile Ω s p) ^ 3) - u 1) ^ 2)
      (fun p ↦ I ^ 2 * (u' p ^ 2 / (laminarDerivProfile Ω s p) ^ 3) -
        2 * I * u 1 * u' p + u 1 ^ 2 * (laminarDerivProfile Ω s p) ^ 3) (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]; intro p hp; dsimp only
    have h1 : laminarDerivProfile Ω s p ≠ 0 := hHp_ne p hp
    field_simp; ring
  rw [integral_congr hcongr,
    integral_add ((hiE.const_mul _).sub (hiU.const_mul _)) (hiH.const_mul _),
    integral_sub (hiE.const_mul _) (hiU.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, ← hu1, ← laminarDispersionIntegral_apply] at hnn
  have hfac : 0 ≤ I * E - u 1 ^ 2 :=
    nonneg_of_mul_nonneg_right (by linarith : 0 ≤ I * (I * E - u 1 ^ 2)) hIpos
  linarith

/-- Private helper: slicewise energy identity and flux decomposition for `master_slaving_inequality`
at a single slice $q \in \mathbb{R}$. -/
private lemma slaving_slice_identities {Ω : ℝ → ℝ} (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1)) {s : ℝ}
    (hs : IsAdmissibleLaminarSpeed Ω s) {d R₁ R₂ D : ℝ → ℝ → ℝ}
    (hd1 : ContDiffOn ℝ 1 (Function.uncurry d) closedUnitStrip)
    (hR₁_cont : ContinuousOn (Function.uncurry R₁) closedUnitStrip)
    (hR₂_cont : ContinuousOn (Function.uncurry R₂) closedUnitStrip)
    (hD_cont : ContinuousOn (Function.uncurry D) closedUnitStrip)
    (hbot : ∀ q : ℝ, d q 0 = 0)
    (htop : ∀ q : ℝ, stripDerivP d q 1 / (laminarDerivProfile Ω s 1) ^ 3 + R₂ q 1 = d q 1)
    (hdΦ : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun p' ↦ stripDerivP d q p' / (laminarDerivProfile Ω s p') ^ 3 + R₂ q p')
        (-D q p) (Icc (0 : ℝ) 1) p) (q : ℝ) :
    let A := centerAmp Ω s d
    let v := transversePart Ω s d
    let vq : ℝ → ℝ → ℝ := fun q' p ↦ stripDerivQ d q' p -
      centerAmp Ω s (stripDerivQ d) q' * criticalMode Ω s p
    let vp : ℝ → ℝ → ℝ := fun q' p ↦ stripDerivP d q' p -
      A q' * ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s)
    let Ψ : ℝ → ℝ → ℝ := fun q' p ↦ stripDerivQ d q' p / laminarDerivProfile Ω s p + R₁ q' p
    ((∫ p in (0 : ℝ)..1, v q p * criticalMode Ω s p / laminarDerivProfile Ω s p) = 0) ∧
    ((∫ p in (0 : ℝ)..1, vq q p ^ 2 / laminarDerivProfile Ω s p) +
        ((∫ p in (0 : ℝ)..1, vp q p ^ 2 / (laminarDerivProfile Ω s p) ^ 3) - v q 1 ^ 2) =
      (∫ p in (0 : ℝ)..1, (vq q p * Ψ q p + v q p * D q p)) -
        criticalExcess Ω s * A q * v q 1 -
        (∫ p in (0 : ℝ)..1, (vq q p * R₁ q p + vp q p * R₂ q p))) ∧
    ((∫ p in (0 : ℝ)..1, v q p * Ψ q p) =
      (∫ p in (0 : ℝ)..1, v q p * vq q p / laminarDerivProfile Ω s p) +
        (∫ p in (0 : ℝ)..1, v q p * R₁ q p)) := by
  intro A v vq vp Ψ
  have hcHp := continuousOn_laminarDerivProfile hΩ hs
  have hcψ := continuousOn_criticalMode hΩ hs
  have hIpos := laminarDispersionIntegral_pos hΩ hs
  have hHp_pos : ∀ p ∈ Icc (0 : ℝ) 1, 0 < laminarDerivProfile Ω s p :=
    fun _ hp ↦ laminarDerivProfile_pos (hs.radicand_pos hp)
  have hHp_ne : ∀ p ∈ Icc (0 : ℝ) 1, laminarDerivProfile Ω s p ≠ 0 :=
    fun p hp ↦ (hHp_pos p hp).ne'
  have hm0_pos : 0 < criticalModeNorm Ω s := by
    rw [criticalModeNorm_apply]
    exact integral_pos zero_lt_one ((hcψ.pow 2).div hcHp hHp_ne)
      (fun p hp ↦ div_nonneg (sq_nonneg _) (hHp_pos p (Ioc_subset_Icc_self hp)).le)
      ⟨1, right_mem_Icc.mpr zero_le_one, by
        rw [criticalMode_one hΩ hs, one_pow]
        exact div_pos zero_lt_one (hHp_pos 1 (right_mem_Icc.mpr zero_le_one))⟩
  have hd_s : ContinuousOn (d q) (Icc (0 : ℝ) 1) :=
    hd1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun _ hp ↦ ⟨mem_univ q, hp⟩
  have hq_s : ContinuousOn (stripDerivQ d q) (Icc (0 : ℝ) 1) :=
    (continuousOn_stripDerivQ_of_contDiffOn_one hd1).comp
      (continuousOn_const.prodMk continuousOn_id) fun _ hp ↦ ⟨mem_univ q, hp⟩
  have hp_s : ContinuousOn (stripDerivP d q) (Icc (0 : ℝ) 1) :=
    (continuousOn_stripDerivP_of_contDiffOn_one hd1).comp
      (continuousOn_const.prodMk continuousOn_id) fun _ hp ↦ ⟨mem_univ q, hp⟩
  have hR₁_s : ContinuousOn (R₁ q) (Icc (0 : ℝ) 1) :=
    hR₁_cont.comp (continuousOn_const.prodMk continuousOn_id) fun _ hp ↦ ⟨mem_univ q, hp⟩
  have hR₂_s : ContinuousOn (R₂ q) (Icc (0 : ℝ) 1) :=
    hR₂_cont.comp (continuousOn_const.prodMk continuousOn_id) fun _ hp ↦ ⟨mem_univ q, hp⟩
  have hD_s : ContinuousOn (D q) (Icc (0 : ℝ) 1) :=
    hD_cont.comp (continuousOn_const.prodMk continuousOn_id) fun _ hp ↦ ⟨mem_univ q, hp⟩
  have hv_s : ContinuousOn (v q) (Icc (0 : ℝ) 1) := hd_s.sub (continuousOn_const.mul hcψ)
  have hvq_s : ContinuousOn (vq q) (Icc (0 : ℝ) 1) := hq_s.sub (continuousOn_const.mul hcψ)
  have hvp_s : ContinuousOn (vp q) (Icc (0 : ℝ) 1) :=
    hp_s.sub (continuousOn_const.mul ((hcHp.pow 3).div_const _))
  have hΨ_s : ContinuousOn (Ψ q) (Icc (0 : ℝ) 1) := (hq_s.div hcHp hHp_ne).add hR₁_s
  let Φ : ℝ → ℝ := fun p ↦ stripDerivP d q p / (laminarDerivProfile Ω s p) ^ 3 + R₂ q p
  have hΦ_s : ContinuousOn Φ (Icc (0 : ℝ) 1) :=
    (hp_s.div (hcHp.pow 3) fun _ hp ↦ pow_ne_zero 3 (hHp_ne _ hp)).add hR₂_s
  have horth_v : (∫ p in (0 : ℝ)..1,
      v q p * criticalMode Ω s p / laminarDerivProfile Ω s p) = 0 := by
    have hi1 : IntervalIntegrable
        (fun p ↦ d q p * criticalMode Ω s p / laminarDerivProfile Ω s p) volume 0 1 :=
      ((hd_s.mul hcψ).div hcHp hHp_ne).intervalIntegrable_of_Icc zero_le_one
    have hi2 : IntervalIntegrable
        (fun p ↦ (criticalMode Ω s p) ^ 2 / laminarDerivProfile Ω s p) volume 0 1 :=
      ((hcψ.pow 2).div hcHp hHp_ne).intervalIntegrable_of_Icc zero_le_one
    have hcongr : EqOn (fun p ↦ v q p * criticalMode Ω s p / laminarDerivProfile Ω s p)
        (fun p ↦ d q p * criticalMode Ω s p / laminarDerivProfile Ω s p -
          A q * ((criticalMode Ω s p) ^ 2 / laminarDerivProfile Ω s p)) (uIcc (0 : ℝ) 1) := by
      rw [uIcc_of_le zero_le_one]; intro p _; simp only [v, transversePart_apply]; ring
    rw [integral_congr hcongr, integral_sub hi1 (hi2.const_mul _),
      intervalIntegral.integral_const_mul, ← criticalModeNorm_apply,
      show A q = (criticalModeNorm Ω s)⁻¹ *
        ∫ p in (0 : ℝ)..1, d q p * criticalMode Ω s p / laminarDerivProfile Ω s p from rfl]
    field_simp [hm0_pos.ne']; ring
  have horth_vq : (∫ p in (0 : ℝ)..1,
      vq q p * criticalMode Ω s p / laminarDerivProfile Ω s p) = 0 := by
    have hi1 : IntervalIntegrable
        (fun p ↦ stripDerivQ d q p * criticalMode Ω s p / laminarDerivProfile Ω s p) volume 0 1 :=
      ((hq_s.mul hcψ).div hcHp hHp_ne).intervalIntegrable_of_Icc zero_le_one
    have hi2 : IntervalIntegrable
        (fun p ↦ (criticalMode Ω s p) ^ 2 / laminarDerivProfile Ω s p) volume 0 1 :=
      ((hcψ.pow 2).div hcHp hHp_ne).intervalIntegrable_of_Icc zero_le_one
    have hcongr : EqOn (fun p ↦ vq q p * criticalMode Ω s p / laminarDerivProfile Ω s p)
        (fun p ↦ stripDerivQ d q p * criticalMode Ω s p / laminarDerivProfile Ω s p -
          centerAmp Ω s (stripDerivQ d) q *
            ((criticalMode Ω s p) ^ 2 / laminarDerivProfile Ω s p)) (uIcc (0 : ℝ) 1) := by
      rw [uIcc_of_le zero_le_one]; intro p _; dsimp only [vq]; ring
    rw [integral_congr hcongr, integral_sub hi1 (hi2.const_mul _),
      intervalIntegral.integral_const_mul, ← criticalModeNorm_apply, centerAmp_apply]
    field_simp [hm0_pos.ne']; ring
  have hdvp : ∀ p ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (v q) (vp q p) (Icc (0 : ℝ) 1) p := by
    intro p hp
    have hdd : HasDerivWithinAt (d q) (stripDerivP d q p) (Icc (0 : ℝ) 1) p := by
      have h1 := hasDerivWithinAt_stripDerivP_of_contDiffOn_one hd1 (q := q) hp
      rwa [← stripDerivP_eq_fderivWithin_of_contDiffOn_one hd1 hp] at h1
    exact (hdd.sub ((hasDerivWithinAt_criticalMode hΩ hs hp).const_mul (A q))).congr
      (fun _ _ ↦ rfl) rfl
  have hv0 : v q 0 = 0 := by
    simp only [v, transversePart_apply, hbot q, criticalMode_zero, mul_zero, sub_zero]
  have hpart_p : (∫ p in (0 : ℝ)..1, v q p * D q p) =
      (∫ p in (0 : ℝ)..1, vp q p * Φ p) - v q 1 * (A q + v q 1) := by
    have hftc := integral_eq_sub_of_hasDerivWithinAt_Icc zero_le_one (fun p hp ↦
      ((hdvp p hp).mul (hdΦ q p hp)).congr_deriv (by ring :
        vp q p * Φ p + v q p * -D q p = vp q p * Φ p - v q p * D q p))
      ((hvp_s.mul hΦ_s).sub (hv_s.mul hD_s))
    have hi_a : IntervalIntegrable (fun p ↦ vp q p * Φ p) volume 0 1 :=
      (hvp_s.mul hΦ_s).intervalIntegrable_of_Icc zero_le_one
    have hi_b : IntervalIntegrable (fun p ↦ v q p * D q p) volume 0 1 :=
      (hv_s.mul hD_s).intervalIntegrable_of_Icc zero_le_one
    rw [integral_sub hi_a hi_b] at hftc
    dsimp only [Pi.mul_apply] at hftc
    have hΦ1 : Φ 1 = A q + v q 1 := by
      dsimp only [Φ, v]; rw [htop q, transversePart_apply, criticalMode_one hΩ hs, mul_one]; ring
    rw [hv0, zero_mul, sub_zero, show stripDerivP d q 1 / (laminarDerivProfile Ω s 1) ^ 3 +
      R₂ q 1 = Φ 1 from rfl, hΦ1] at hftc
    linarith
  have hvp_int : (∫ p in (0 : ℝ)..1, vp q p) = v q 1 := by
    rw [integral_eq_sub_of_hasDerivWithinAt_Icc zero_le_one hdvp hvp_s, hv0, sub_zero]
  have hpart_Φ : (∫ p in (0 : ℝ)..1, vp q p * Φ p) =
      (∫ p in (0 : ℝ)..1, vp q p ^ 2 / (laminarDerivProfile Ω s p) ^ 3) +
        (laminarDispersionIntegral Ω s)⁻¹ * A q * v q 1 +
        (∫ p in (0 : ℝ)..1, vp q p * R₂ q p) := by
    have hi1 : IntervalIntegrable
        (fun p ↦ vp q p ^ 2 / (laminarDerivProfile Ω s p) ^ 3) volume 0 1 :=
      ((hvp_s.pow 2).div (hcHp.pow 3) fun _ hp ↦
        pow_ne_zero 3 (hHp_ne _ hp)).intervalIntegrable_of_Icc zero_le_one
    have hi2 : IntervalIntegrable (fun p ↦ vp q p * R₂ q p) volume 0 1 :=
      (hvp_s.mul hR₂_s).intervalIntegrable_of_Icc zero_le_one
    have hcongr : EqOn (fun p ↦ vp q p * Φ p)
        (fun p ↦ vp q p ^ 2 / (laminarDerivProfile Ω s p) ^ 3 +
          ((laminarDispersionIntegral Ω s)⁻¹ * A q) * vp q p + vp q p * R₂ q p)
        (uIcc (0 : ℝ) 1) := by
      rw [uIcc_of_le zero_le_one]; intro p hp; dsimp only [Φ, vp]
      have h1 : laminarDerivProfile Ω s p ≠ 0 := hHp_ne p hp
      have h2 : laminarDispersionIntegral Ω s ≠ 0 := hIpos.ne'
      field_simp; ring
    rw [integral_congr hcongr,
      integral_add (hi1.add ((hvp_s.intervalIntegrable_of_Icc zero_le_one).const_mul _)) hi2,
      integral_add hi1 ((hvp_s.intervalIntegrable_of_Icc zero_le_one).const_mul _),
      intervalIntegral.integral_const_mul, hvp_int]
  have hpart_Ψ : (∫ p in (0 : ℝ)..1, vq q p * Ψ q p) =
      (∫ p in (0 : ℝ)..1, vq q p ^ 2 / laminarDerivProfile Ω s p) +
        (∫ p in (0 : ℝ)..1, vq q p * R₁ q p) := by
    have hi1 : IntervalIntegrable
        (fun p ↦ vq q p ^ 2 / laminarDerivProfile Ω s p) volume 0 1 :=
      ((hvq_s.pow 2).div hcHp hHp_ne).intervalIntegrable_of_Icc zero_le_one
    have hi2 : IntervalIntegrable
        (fun p ↦ vq q p * criticalMode Ω s p / laminarDerivProfile Ω s p) volume 0 1 :=
      ((hvq_s.mul hcψ).div hcHp hHp_ne).intervalIntegrable_of_Icc zero_le_one
    have hi3 : IntervalIntegrable (fun p ↦ vq q p * R₁ q p) volume 0 1 :=
      (hvq_s.mul hR₁_s).intervalIntegrable_of_Icc zero_le_one
    have hcongr : EqOn (fun p ↦ vq q p * Ψ q p)
        (fun p ↦ vq q p ^ 2 / laminarDerivProfile Ω s p +
          centerAmp Ω s (stripDerivQ d) q *
            (vq q p * criticalMode Ω s p / laminarDerivProfile Ω s p) +
          vq q p * R₁ q p) (uIcc (0 : ℝ) 1) := by
      rw [uIcc_of_le zero_le_one]; intro p hp; dsimp only [Ψ, vq]
      have h1 : laminarDerivProfile Ω s p ≠ 0 := hHp_ne p hp
      field_simp; ring
    rw [integral_congr hcongr, integral_add (hi1.add (hi2.const_mul _)) hi3,
      integral_add hi1 (hi2.const_mul _), intervalIntegral.integral_const_mul, horth_vq,
      mul_zero, add_zero]
  have hF_eq : (∫ p in (0 : ℝ)..1, v q p * Ψ q p) =
      (∫ p in (0 : ℝ)..1, v q p * vq q p / laminarDerivProfile Ω s p) +
        (∫ p in (0 : ℝ)..1, v q p * R₁ q p) := by
    have hi1 : IntervalIntegrable
        (fun p ↦ v q p * vq q p / laminarDerivProfile Ω s p) volume 0 1 :=
      ((hv_s.mul hvq_s).div hcHp hHp_ne).intervalIntegrable_of_Icc zero_le_one
    have hi2 : IntervalIntegrable
        (fun p ↦ v q p * criticalMode Ω s p / laminarDerivProfile Ω s p) volume 0 1 :=
      ((hv_s.mul hcψ).div hcHp hHp_ne).intervalIntegrable_of_Icc zero_le_one
    have hi3 : IntervalIntegrable (fun p ↦ v q p * R₁ q p) volume 0 1 :=
      (hv_s.mul hR₁_s).intervalIntegrable_of_Icc zero_le_one
    have hcongr : EqOn (fun p ↦ v q p * Ψ q p)
        (fun p ↦ v q p * vq q p / laminarDerivProfile Ω s p +
          centerAmp Ω s (stripDerivQ d) q *
            (v q p * criticalMode Ω s p / laminarDerivProfile Ω s p) +
          v q p * R₁ q p) (uIcc (0 : ℝ) 1) := by
      rw [uIcc_of_le zero_le_one]; intro p hp; dsimp only [Ψ, vq]
      have h1 : laminarDerivProfile Ω s p ≠ 0 := hHp_ne p hp
      field_simp; ring
    rw [integral_congr hcongr, integral_add (hi1.add (hi2.const_mul _)) hi3,
      integral_add hi1 (hi2.const_mul _), intervalIntegral.integral_const_mul, horth_v,
      mul_zero, add_zero]
  have hF'_split : (∫ p in (0 : ℝ)..1, (vq q p * Ψ q p + v q p * D q p)) =
      (∫ p in (0 : ℝ)..1, vq q p * Ψ q p) + (∫ p in (0 : ℝ)..1, v q p * D q p) :=
    integral_add ((hvq_s.mul hΨ_s).intervalIntegrable_of_Icc zero_le_one)
      ((hv_s.mul hD_s).intervalIntegrable_of_Icc zero_le_one)
  have hR_split : (∫ p in (0 : ℝ)..1, (vq q p * R₁ q p + vp q p * R₂ q p)) =
      (∫ p in (0 : ℝ)..1, vq q p * R₁ q p) + (∫ p in (0 : ℝ)..1, vp q p * R₂ q p) :=
    integral_add ((hvq_s.mul hR₁_s).intervalIntegrable_of_Icc zero_le_one)
      ((hvp_s.mul hR₂_s).intervalIntegrable_of_Icc zero_le_one)
  refine ⟨horth_v, ?_, hF_eq⟩
  rw [hF'_split, hpart_Ψ, hpart_p, hpart_Φ, hR_split, criticalExcess_apply]; ring

/-- Private helper: slicewise spectral-gap and Young-inequality bounds for
`master_slaving_inequality` at a single slice $q \in \mathbb{R}$. -/
private lemma slaving_pointwise_bounds {Ω : ℝ → ℝ} (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1)) {s : ℝ}
    (hs : IsAdmissibleLaminarSpeed Ω s) {mH MH cg ν : ℝ} (hmH : 0 < mH) (hcg : 0 < cg) (hν : 0 < ν)
    (hI_le : laminarDispersionIntegral Ω s ≤ 1)
    (hHp_b : ∀ p ∈ Icc (0 : ℝ) 1, mH ≤ laminarDerivProfile Ω s p ∧ laminarDerivProfile Ω s p ≤ MH)
    (hcg1 : cg * (laminarDispersionIntegral Ω s *
      ∫ p in (0 : ℝ)..1, (laminarDerivProfile Ω s p)⁻¹) ≤ 1 / 2)
    (hcg2 : cg * (1 + (∫ p in (0 : ℝ)..1, (laminarDerivProfile Ω s p)⁻¹) /
      criticalModeNorm Ω s) ≤ 1 / 2)
    (hν_small : 8 * ν ^ 2 ≤ cg) {d R₁ R₂ D : ℝ → ℝ → ℝ}
    (hd1 : ContDiffOn ℝ 1 (Function.uncurry d) closedUnitStrip)
    (hR₁_cont : ContinuousOn (Function.uncurry R₁) closedUnitStrip)
    (hR₂_cont : ContinuousOn (Function.uncurry R₂) closedUnitStrip)
    (hD_cont : ContinuousOn (Function.uncurry D) closedUnitStrip)
    (hbot : ∀ q : ℝ, d q 0 = 0)
    (htop : ∀ q : ℝ, stripDerivP d q 1 / (laminarDerivProfile Ω s 1) ^ 3 + R₂ q 1 = d q 1)
    (hdΦ : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun p' ↦ stripDerivP d q p' / (laminarDerivProfile Ω s p') ^ 3 + R₂ q p')
        (-D q p) (Icc (0 : ℝ) 1) p) (q : ℝ) :
    let A := centerAmp Ω s d
    let v := transversePart Ω s d
    let vq : ℝ → ℝ → ℝ := fun q' p ↦ stripDerivQ d q' p -
      centerAmp Ω s (stripDerivQ d) q' * criticalMode Ω s p
    let vp : ℝ → ℝ → ℝ := fun q' p ↦ stripDerivP d q' p -
      A q' * ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s)
    let Ψ : ℝ → ℝ → ℝ := fun q' p ↦ stripDerivQ d q' p / laminarDerivProfile Ω s p + R₁ q' p
    let Iv := ∫ p in (0 : ℝ)..1, v q p ^ 2 / laminarDerivProfile Ω s p
    let Ivq := ∫ p in (0 : ℝ)..1, vq q p ^ 2 / laminarDerivProfile Ω s p
    let Ivp := ∫ p in (0 : ℝ)..1, vp q p ^ 2 / (laminarDerivProfile Ω s p) ^ 3
    let IR1 := ∫ p in (0 : ℝ)..1, R₁ q p ^ 2
    let IR2 := ∫ p in (0 : ℝ)..1, R₂ q p ^ 2
    ((3 / 4 : ℝ) * Ivq + cg * Iv + (3 * cg / 4) * Ivp ≤
      (∫ p in (0 : ℝ)..1, (vq q p * Ψ q p + v q p * D q p)) +
        (2 / cg) * criticalExcess Ω s ^ 2 * A q ^ 2 +
        MH * IR1 + (2 * MH ^ 3 / cg) * IR2) ∧
    (2 * ν * |∫ p in (0 : ℝ)..1, v q p * Ψ q p| ≤
      (1 / 4 : ℝ) * Ivq + (3 * cg / 4) * Iv + (MH / 2) * IR1) := by
  intro A v vq vp Ψ Iv Ivq Ivp IR1 IR2
  have hcHp := continuousOn_laminarDerivProfile hΩ hs
  have hcψ := continuousOn_criticalMode hΩ hs
  have hHp_pos : ∀ p ∈ Icc (0 : ℝ) 1, 0 < laminarDerivProfile Ω s p :=
    fun p hp ↦ hmH.trans_le (hHp_b p hp).1
  have hHp_ne : ∀ p ∈ Icc (0 : ℝ) 1, laminarDerivProfile Ω s p ≠ 0 :=
    fun p hp ↦ (hHp_pos p hp).ne'
  obtain ⟨horth_v, hslice_id, hF_eq⟩ :=
    slaving_slice_identities hΩ hs hd1 hR₁_cont hR₂_cont hD_cont hbot htop hdΦ q
  have hd_s : ContinuousOn (d q) (Icc (0 : ℝ) 1) :=
    hd1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun _ hp ↦ ⟨mem_univ q, hp⟩
  have hq_s : ContinuousOn (stripDerivQ d q) (Icc (0 : ℝ) 1) :=
    (continuousOn_stripDerivQ_of_contDiffOn_one hd1).comp
      (continuousOn_const.prodMk continuousOn_id) fun _ hp ↦ ⟨mem_univ q, hp⟩
  have hp_s : ContinuousOn (stripDerivP d q) (Icc (0 : ℝ) 1) :=
    (continuousOn_stripDerivP_of_contDiffOn_one hd1).comp
      (continuousOn_const.prodMk continuousOn_id) fun _ hp ↦ ⟨mem_univ q, hp⟩
  have hv_s : ContinuousOn (v q) (Icc (0 : ℝ) 1) := hd_s.sub (continuousOn_const.mul hcψ)
  have hvq_s : ContinuousOn (vq q) (Icc (0 : ℝ) 1) := hq_s.sub (continuousOn_const.mul hcψ)
  have hvp_s : ContinuousOn (vp q) (Icc (0 : ℝ) 1) :=
    hp_s.sub (continuousOn_const.mul ((hcHp.pow 3).div_const _))
  have hR₁_s : ContinuousOn (R₁ q) (Icc (0 : ℝ) 1) :=
    hR₁_cont.comp (continuousOn_const.prodMk continuousOn_id) fun _ hp ↦ ⟨mem_univ q, hp⟩
  have hR₂_s : ContinuousOn (R₂ q) (Icc (0 : ℝ) 1) :=
    hR₂_cont.comp (continuousOn_const.prodMk continuousOn_id) fun _ hp ↦ ⟨mem_univ q, hp⟩
  have hdvp : ∀ p ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (v q) (vp q p) (Icc (0 : ℝ) 1) p := by
    intro p hp
    have hdd : HasDerivWithinAt (d q) (stripDerivP d q p) (Icc (0 : ℝ) 1) p := by
      have h1 := hasDerivWithinAt_stripDerivP_of_contDiffOn_one hd1 (q := q) hp
      rwa [← stripDerivP_eq_fderivWithin_of_contDiffOn_one hd1 hp] at h1
    exact (hdd.sub ((hasDerivWithinAt_criticalMode hΩ hs hp).const_mul (A q))).congr
      (fun _ _ ↦ rfl) rfl
  have hv0 : v q 0 = 0 := by
    simp only [v, transversePart_apply, hbot q, criticalMode_zero, mul_zero, sub_zero]
  obtain ⟨hgap1, hgap2⟩ := critical_spectral_gap hΩ hs hI_le hv_s hvp_s hdvp hv0 horth_v
  set Qv := Ivp - v q 1 ^ 2
  have hQv_nn : 0 ≤ Qv := by
    have hcs := sq_eval_one_le_dispersion_mul hΩ hs hvp_s hdvp hv0
    have hIvp_nn : 0 ≤ Ivp := integral_nonneg zero_le_one fun p hp ↦
      div_nonneg (sq_nonneg _) (pow_nonneg (hHp_pos p hp).le 3)
    have h2 : laminarDispersionIntegral Ω s * Ivp ≤ Ivp := mul_le_of_le_one_left hIvp_nn hI_le
    dsimp only [Qv]; linarith
  have hv1_sq : v q 1 ^ 2 ≤ Ivp := by dsimp only [Qv] at hQv_nn; linarith
  have hcg_gap : cg * (Iv + Ivp) ≤ Qv := by
    have h1 : cg * Iv ≤ (1 / 2 : ℝ) * Qv := by
      calc cg * Iv ≤ cg * (laminarDispersionIntegral Ω s *
            (∫ p in (0 : ℝ)..1, (laminarDerivProfile Ω s p)⁻¹) * Qv) :=
            mul_le_mul_of_nonneg_left hgap1 hcg.le
        _ = (cg * (laminarDispersionIntegral Ω s *
            ∫ p in (0 : ℝ)..1, (laminarDerivProfile Ω s p)⁻¹)) * Qv := by ring
        _ ≤ (1 / 2 : ℝ) * Qv := mul_le_mul_of_nonneg_right hcg1 hQv_nn
    have h2 : cg * Ivp ≤ (1 / 2 : ℝ) * Qv := by
      calc cg * Ivp ≤ cg * ((1 + (∫ p in (0 : ℝ)..1, (laminarDerivProfile Ω s p)⁻¹) /
            criticalModeNorm Ω s) * Qv) := mul_le_mul_of_nonneg_left hgap2 hcg.le
        _ = (cg * (1 + (∫ p in (0 : ℝ)..1, (laminarDerivProfile Ω s p)⁻¹) /
            criticalModeNorm Ω s)) * Qv := by ring
        _ ≤ (1 / 2 : ℝ) * Qv := mul_le_mul_of_nonneg_right hcg2 hQv_nn
    linarith
  have hi_v2 : IntervalIntegrable (fun p ↦ v q p ^ 2 / laminarDerivProfile Ω s p) volume 0 1 :=
    ((hv_s.pow 2).div hcHp hHp_ne).intervalIntegrable_of_Icc zero_le_one
  have hi_vq2 : IntervalIntegrable (fun p ↦ vq q p ^ 2 / laminarDerivProfile Ω s p) volume 0 1 :=
    ((hvq_s.pow 2).div hcHp hHp_ne).intervalIntegrable_of_Icc zero_le_one
  have hi_vp2 : IntervalIntegrable
      (fun p ↦ vp q p ^ 2 / (laminarDerivProfile Ω s p) ^ 3) volume 0 1 :=
    ((hvp_s.pow 2).div (hcHp.pow 3) fun _ hp ↦
      pow_ne_zero 3 (hHp_ne _ hp)).intervalIntegrable_of_Icc zero_le_one
  have hi_R1 : IntervalIntegrable (fun p ↦ R₁ q p ^ 2) volume 0 1 :=
    (hR₁_s.pow 2).intervalIntegrable_of_Icc zero_le_one
  have hi_R2 : IntervalIntegrable (fun p ↦ R₂ q p ^ 2) volume 0 1 :=
    (hR₂_s.pow 2).intervalIntegrable_of_Icc zero_le_one
  constructor
  · have hμ_term : |criticalExcess Ω s * A q * v q 1| ≤
        (cg / 8) * Ivp + (2 / cg) * criticalExcess Ω s ^ 2 * A q ^ 2 := by
      have hsq : 0 ≤ (cg * |v q 1| - 4 * |criticalExcess Ω s * A q|) ^ 2 := sq_nonneg _
      have hexp : (cg * |v q 1| - 4 * |criticalExcess Ω s * A q|) ^ 2 =
          cg ^ 2 * v q 1 ^ 2 - 8 * cg * |criticalExcess Ω s * A q * v q 1| +
            16 * (criticalExcess Ω s ^ 2 * A q ^ 2) := by
        rw [abs_mul (criticalExcess Ω s * A q) (v q 1),
          mul_comm |criticalExcess Ω s * A q| |v q 1|]
        calc (cg * |v q 1| - 4 * |criticalExcess Ω s * A q|) ^ 2
            = cg ^ 2 * |v q 1| ^ 2 - 8 * cg * (|v q 1| * |criticalExcess Ω s * A q|) +
                16 * |criticalExcess Ω s * A q| ^ 2 := by ring
          _ = _ := by rw [sq_abs, sq_abs]; ring
      have hdiv : |criticalExcess Ω s * A q * v q 1| ≤
          (cg ^ 2 * v q 1 ^ 2 + 16 * (criticalExcess Ω s ^ 2 * A q ^ 2)) / (8 * cg) :=
        (le_div_iff₀ (show 0 < 8 * cg by positivity)).mpr (by linarith)
      have hrew : (cg ^ 2 * v q 1 ^ 2 + 16 * (criticalExcess Ω s ^ 2 * A q ^ 2)) / (8 * cg) =
          (cg / 8) * v q 1 ^ 2 + (2 / cg) * criticalExcess Ω s ^ 2 * A q ^ 2 := by
        field_simp [hcg.ne']; ring
      linarith [mul_le_mul_of_nonneg_left hv1_sq (show 0 ≤ cg / 8 by positivity)]
    have hR_term : |∫ p in (0 : ℝ)..1, (vq q p * R₁ q p + vp q p * R₂ q p)| ≤
        (1 / 4 : ℝ) * Ivq + (cg / 8) * Ivp + MH * IR1 + (2 * MH ^ 3 / cg) * IR2 := by
      calc |∫ p in (0 : ℝ)..1, (vq q p * R₁ q p + vp q p * R₂ q p)|
          ≤ ∫ p in (0 : ℝ)..1, |vq q p * R₁ q p + vp q p * R₂ q p| :=
            intervalIntegral.abs_integral_le_integral_abs zero_le_one
        _ ≤ ∫ p in (0 : ℝ)..1, ((1 / 4 : ℝ) * (vq q p ^ 2 / laminarDerivProfile Ω s p) +
              (cg / 8) * (vp q p ^ 2 / (laminarDerivProfile Ω s p) ^ 3) +
              MH * R₁ q p ^ 2 + (2 * MH ^ 3 / cg) * R₂ q p ^ 2) := by
            refine integral_mono_on zero_le_one
              (((hvq_s.mul hR₁_s).add (hvp_s.mul hR₂_s)).abs.intervalIntegrable_of_Icc zero_le_one)
              ((((hi_vq2.const_mul _).add (hi_vp2.const_mul _)).add (hi_R1.const_mul _)).add
                (hi_R2.const_mul _)) fun p hp ↦ ?_
            have hHp := hHp_pos p hp; have hHp_le := (hHp_b p hp).2
            have h1 : |vq q p * R₁ q p| ≤
                (1 / 4 : ℝ) * (vq q p ^ 2 / laminarDerivProfile Ω s p) + MH * R₁ q p ^ 2 := by
              set Hp := laminarDerivProfile Ω s p
              have hsq : 0 ≤ (|vq q p| - 2 * Hp * |R₁ q p|) ^ 2 := sq_nonneg _
              have hexp : (|vq q p| - 2 * Hp * |R₁ q p|) ^ 2 =
                  vq q p ^ 2 - 4 * Hp * (|vq q p| * |R₁ q p|) + 4 * Hp ^ 2 * R₁ q p ^ 2 := by
                rw [← sq_abs (vq q p), ← sq_abs (R₁ q p)]; ring
              have hmul : |vq q p * R₁ q p| * (4 * Hp) ≤
                  vq q p ^ 2 + 4 * Hp ^ 2 * R₁ q p ^ 2 := by
                rw [abs_mul]; linarith
              have hdiv : |vq q p * R₁ q p| ≤
                  (vq q p ^ 2 + 4 * Hp ^ 2 * R₁ q p ^ 2) / (4 * Hp) :=
                (le_div_iff₀ (show 0 < 4 * Hp by positivity)).mpr hmul
              have hrew : (vq q p ^ 2 + 4 * Hp ^ 2 * R₁ q p ^ 2) / (4 * Hp) =
                  (1 / 4 : ℝ) * (vq q p ^ 2 / Hp) + Hp * R₁ q p ^ 2 := by
                have hne : Hp ≠ 0 := hHp.ne'; field_simp
              have hR_le : Hp * R₁ q p ^ 2 ≤ MH * R₁ q p ^ 2 :=
                mul_le_mul_of_nonneg_right hHp_le (sq_nonneg _)
              linarith
            have h2 : |vp q p * R₂ q p| ≤
                (cg / 8) * (vp q p ^ 2 / (laminarDerivProfile Ω s p) ^ 3) +
                  (2 * MH ^ 3 / cg) * R₂ q p ^ 2 := by
              set H3 := (laminarDerivProfile Ω s p) ^ 3
              have hH3_pos : 0 < H3 := pow_pos hHp 3
              have hsq : 0 ≤ (cg * |vp q p| - 4 * H3 * |R₂ q p|) ^ 2 := sq_nonneg _
              have hexp : (cg * |vp q p| - 4 * H3 * |R₂ q p|) ^ 2 =
                  cg ^ 2 * vp q p ^ 2 - 8 * cg * H3 * (|vp q p| * |R₂ q p|) +
                    16 * H3 ^ 2 * R₂ q p ^ 2 := by
                rw [← sq_abs (vp q p), ← sq_abs (R₂ q p)]; ring
              have hmul : |vp q p * R₂ q p| * (8 * cg * H3) ≤
                  cg ^ 2 * vp q p ^ 2 + 16 * H3 ^ 2 * R₂ q p ^ 2 := by
                rw [abs_mul]; linarith
              have hdiv : |vp q p * R₂ q p| ≤
                  (cg ^ 2 * vp q p ^ 2 + 16 * H3 ^ 2 * R₂ q p ^ 2) / (8 * cg * H3) :=
                (le_div_iff₀ (show 0 < 8 * cg * H3 by positivity)).mpr hmul
              have hrew : (cg ^ 2 * vp q p ^ 2 + 16 * H3 ^ 2 * R₂ q p ^ 2) / (8 * cg * H3) =
                  (cg / 8) * (vp q p ^ 2 / H3) + (2 * H3 / cg) * R₂ q p ^ 2 := by
                have h1 : cg ≠ 0 := hcg.ne'; have h2 : H3 ≠ 0 := hH3_pos.ne'
                field_simp; ring
              have hH3_le : H3 ≤ MH ^ 3 := pow_le_pow_left₀ hHp.le hHp_le 3
              have hR_le : (2 * H3 / cg) * R₂ q p ^ 2 ≤ (2 * MH ^ 3 / cg) * R₂ q p ^ 2 :=
                mul_le_mul_of_nonneg_right
                  (div_le_div_of_nonneg_right (by linarith) hcg.le) (sq_nonneg _)
              linarith
            exact (abs_add_le _ _).trans (by linarith)
        _ = (1 / 4 : ℝ) * Ivq + (cg / 8) * Ivp + MH * IR1 + (2 * MH ^ 3 / cg) * IR2 := by
            rw [integral_add
                (((hi_vq2.const_mul _).add (hi_vp2.const_mul _)).add (hi_R1.const_mul _))
                (hi_R2.const_mul _),
              integral_add ((hi_vq2.const_mul _).add (hi_vp2.const_mul _)) (hi_R1.const_mul _),
              integral_add (hi_vq2.const_mul _) (hi_vp2.const_mul _),
              intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
              intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have habs1 := neg_le_abs (criticalExcess Ω s * A q * v q 1)
    have habs2 := neg_le_abs (∫ p in (0 : ℝ)..1, (vq q p * R₁ q p + vp q p * R₂ q p))
    dsimp only [Qv, Ivq, Ivp] at hcg_gap hslice_id hμ_term hR_term ⊢
    linarith
  · have hF1 : 2 * ν * |∫ p in (0 : ℝ)..1, v q p * vq q p / laminarDerivProfile Ω s p| ≤
        (1 / 4 : ℝ) * Ivq + (cg / 2) * Iv := by
      calc 2 * ν * |∫ p in (0 : ℝ)..1, v q p * vq q p / laminarDerivProfile Ω s p|
          ≤ 2 * ν * ∫ p in (0 : ℝ)..1, |v q p * vq q p / laminarDerivProfile Ω s p| :=
            mul_le_mul_of_nonneg_left (intervalIntegral.abs_integral_le_integral_abs zero_le_one)
              (by positivity)
        _ = ∫ p in (0 : ℝ)..1, 2 * ν * |v q p * vq q p / laminarDerivProfile Ω s p| :=
            (intervalIntegral.integral_const_mul _ _).symm
        _ ≤ ∫ p in (0 : ℝ)..1, ((1 / 4 : ℝ) * (vq q p ^ 2 / laminarDerivProfile Ω s p) +
              (cg / 2) * (v q p ^ 2 / laminarDerivProfile Ω s p)) := by
            have hi_lhs : IntervalIntegrable
                (fun p ↦ 2 * ν * |v q p * vq q p / laminarDerivProfile Ω s p|) volume 0 1 :=
              ((((hv_s.mul hvq_s).div hcHp hHp_ne).abs).intervalIntegrable_of_Icc
                zero_le_one).const_mul (2 * ν)
            refine integral_mono_on zero_le_one hi_lhs
              ((hi_vq2.const_mul _).add (hi_v2.const_mul _)) fun p hp ↦ ?_
            have hHp := hHp_pos p hp
            set Hp := laminarDerivProfile Ω s p
            have hsq : 0 ≤ (|vq q p| - 4 * ν * |v q p|) ^ 2 := sq_nonneg _
            have hexp : (|vq q p| - 4 * ν * |v q p|) ^ 2 =
                vq q p ^ 2 - 8 * ν * (|v q p| * |vq q p|) + 16 * ν ^ 2 * v q p ^ 2 := by
              rw [← sq_abs (vq q p), ← sq_abs (v q p)]; ring
            have hmul : (2 * ν * |v q p * vq q p / Hp|) * (4 * Hp) ≤
                vq q p ^ 2 + 16 * ν ^ 2 * v q p ^ 2 := by
              rw [abs_div, abs_of_pos hHp, abs_mul]
              have hne : Hp ≠ 0 := hHp.ne'
              have hrew : 2 * ν * (|v q p| * |vq q p| / Hp) * (4 * Hp) =
                  8 * ν * (|v q p| * |vq q p|) := by field_simp; ring
              linarith
            have hdiv : 2 * ν * |v q p * vq q p / Hp| ≤
                (vq q p ^ 2 + 16 * ν ^ 2 * v q p ^ 2) / (4 * Hp) :=
              (le_div_iff₀ (show 0 < 4 * Hp by positivity)).mpr hmul
            have hrew : (vq q p ^ 2 + 16 * ν ^ 2 * v q p ^ 2) / (4 * Hp) =
                (1 / 4 : ℝ) * (vq q p ^ 2 / Hp) + 4 * ν ^ 2 * (v q p ^ 2 / Hp) := by
              have hne : Hp ≠ 0 := hHp.ne'; field_simp; ring
            have hv_le : 4 * ν ^ 2 * (v q p ^ 2 / Hp) ≤ (cg / 2) * (v q p ^ 2 / Hp) :=
              mul_le_mul_of_nonneg_right (by linarith) (div_nonneg (sq_nonneg _) hHp.le)
            linarith
        _ = (1 / 4 : ℝ) * Ivq + (cg / 2) * Iv := by
            rw [integral_add (hi_vq2.const_mul _) (hi_v2.const_mul _),
              intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hF2 : 2 * ν * |∫ p in (0 : ℝ)..1, v q p * R₁ q p| ≤ (cg / 4) * Iv + (MH / 2) * IR1 := by
      calc 2 * ν * |∫ p in (0 : ℝ)..1, v q p * R₁ q p|
          ≤ 2 * ν * ∫ p in (0 : ℝ)..1, |v q p * R₁ q p| :=
            mul_le_mul_of_nonneg_left (intervalIntegral.abs_integral_le_integral_abs zero_le_one)
              (by positivity)
        _ = ∫ p in (0 : ℝ)..1, 2 * ν * |v q p * R₁ q p| :=
            (intervalIntegral.integral_const_mul _ _).symm
        _ ≤ ∫ p in (0 : ℝ)..1, ((cg / 4) * (v q p ^ 2 / laminarDerivProfile Ω s p) +
              (MH / 2) * R₁ q p ^ 2) := by
            refine integral_mono_on zero_le_one
              (((hv_s.mul hR₁_s).abs.intervalIntegrable_of_Icc zero_le_one).const_mul _)
              ((hi_v2.const_mul _).add (hi_R1.const_mul _)) fun p hp ↦ ?_
            have hHp := hHp_pos p hp; have hHp_le := (hHp_b p hp).2
            set Hp := laminarDerivProfile Ω s p
            have hsq : 0 ≤ (cg * |v q p| - 4 * ν * Hp * |R₁ q p|) ^ 2 := sq_nonneg _
            have hexp : (cg * |v q p| - 4 * ν * Hp * |R₁ q p|) ^ 2 =
                cg ^ 2 * v q p ^ 2 - 8 * ν * cg * Hp * (|v q p| * |R₁ q p|) +
                  16 * ν ^ 2 * Hp ^ 2 * R₁ q p ^ 2 := by
              rw [← sq_abs (v q p), ← sq_abs (R₁ q p)]; ring
            have hmul : (2 * ν * |v q p * R₁ q p|) * (4 * cg * Hp) ≤
                cg ^ 2 * v q p ^ 2 + 16 * ν ^ 2 * Hp ^ 2 * R₁ q p ^ 2 := by
              rw [abs_mul]; linarith
            have hdiv : 2 * ν * |v q p * R₁ q p| ≤
                (cg ^ 2 * v q p ^ 2 + 16 * ν ^ 2 * Hp ^ 2 * R₁ q p ^ 2) / (4 * cg * Hp) :=
              (le_div_iff₀ (show 0 < 4 * cg * Hp by positivity)).mpr hmul
            have hrew : (cg ^ 2 * v q p ^ 2 + 16 * ν ^ 2 * Hp ^ 2 * R₁ q p ^ 2) / (4 * cg * Hp) =
                (cg / 4) * (v q p ^ 2 / Hp) + (4 * ν ^ 2 / cg) * Hp * R₁ q p ^ 2 := by
              have h1 : cg ≠ 0 := hcg.ne'; have h2 : Hp ≠ 0 := hHp.ne'
              field_simp; ring
            have h4ν : 4 * ν ^ 2 / cg ≤ 1 / 2 := (div_le_iff₀ hcg).mpr (by linarith)
            have hR_le : (4 * ν ^ 2 / cg) * Hp * R₁ q p ^ 2 ≤ (MH / 2) * R₁ q p ^ 2 := by
              have h1 : (4 * ν ^ 2 / cg) * Hp ≤ (1 / 2 : ℝ) * MH :=
                mul_le_mul h4ν hHp_le hHp.le (by norm_num)
              have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (R₁ q p))
              linarith
            linarith
        _ = (cg / 4) * Iv + (MH / 2) * IR1 := by
            rw [integral_add (hi_v2.const_mul _) (hi_R1.const_mul _),
              intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [hF_eq]
    have htri := abs_add_le (∫ p in (0 : ℝ)..1, v q p * vq q p / laminarDerivProfile Ω s p)
      (∫ p in (0 : ℝ)..1, v q p * R₁ q p)
    have hmul := mul_le_mul_of_nonneg_left htri (by positivity : (0 : ℝ) ≤ 2 * ν)
    linarith

/-- **Master transverse slaving inequality** for any bounded divergence-form strip perturbation
$\partial_q (\frac{d_q}{H_p} + R_1) + \partial_p (\frac{d_p}{H_p^3} + R_2) = 0$ with $d(q, 0) = 0$
and $(\frac{d_p}{H_p^3} + R_2)|_{p=1} = d(q, 1)$: the exponentially-weighted $H^1$ norm of the
transverse component $v = d - A \psi_s$ is controlled uniformly by $\mu^2 \int e^{-2\nu|q-q_0|}
A(q)^2\,dq$ and $\iint e^{-2\nu|q-q_0|} (R_1^2 + R_2^2)\,dp\,dq$. -/
theorem master_slaving_inequality {Ω : ℝ → ℝ} (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1)) {s : ℝ}
    (hs : IsAdmissibleLaminarSpeed Ω s)
    {mH MH cg ν : ℝ} (hmH : 0 < mH) (hMH : mH ≤ MH) (hcg : 0 < cg) (hν : 0 < ν)
    (hI_le : laminarDispersionIntegral Ω s ≤ 1)
    (hHp_b : ∀ p ∈ Icc (0 : ℝ) 1, mH ≤ laminarDerivProfile Ω s p ∧ laminarDerivProfile Ω s p ≤ MH)
    (hcg1 : cg * (laminarDispersionIntegral Ω s *
      ∫ p in (0 : ℝ)..1, (laminarDerivProfile Ω s p)⁻¹) ≤ 1 / 2)
    (hcg2 : cg * (1 + (∫ p in (0 : ℝ)..1, (laminarDerivProfile Ω s p)⁻¹) /
      criticalModeNorm Ω s) ≤ 1 / 2)
    (hν_small : 8 * ν ^ 2 ≤ cg)
    {d R₁ R₂ D : ℝ → ℝ → ℝ}
    (hd : ContDiffOn ℝ 2 (Function.uncurry d) closedUnitStrip)
    (hR₁_cont : ContinuousOn (Function.uncurry R₁) closedUnitStrip)
    (hR₂_cont : ContinuousOn (Function.uncurry R₂) closedUnitStrip)
    (hD_cont : ContinuousOn (Function.uncurry D) closedUnitStrip)
    (hd_bdd : ∃ M : ℝ, ∀ z ∈ closedUnitStrip,
      |d z.1 z.2| ≤ M ∧ |stripDerivQ d z.1 z.2| ≤ M ∧ |stripDerivP d z.1 z.2| ≤ M ∧
      |R₁ z.1 z.2| ≤ M ∧ |R₂ z.1 z.2| ≤ M)
    (hD_bdd : ∃ M : ℝ, ∀ z ∈ closedUnitStrip, |D z.1 z.2| ≤ M)
    (hbot : ∀ q : ℝ, d q 0 = 0)
    (htop : ∀ q : ℝ, stripDerivP d q 1 / (laminarDerivProfile Ω s 1) ^ 3 + R₂ q 1 = d q 1)
    (hdΨ : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun x ↦ stripDerivQ d x p / laminarDerivProfile Ω s p + R₁ x p) (D q p) q)
    (hdΦ : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun p' ↦ stripDerivP d q p' / (laminarDerivProfile Ω s p') ^ 3 + R₂ q p')
        (-D q p) (Icc (0 : ℝ) 1) p) (q₀ : ℝ) :
    let A := centerAmp Ω s d
    let v := transversePart Ω s d
    let vq : ℝ → ℝ → ℝ := fun q p ↦ stripDerivQ d q p - centerAmp Ω s (stripDerivQ d) q *
      criticalMode Ω s p
    let vp : ℝ → ℝ → ℝ := fun q p ↦ stripDerivP d q p -
      A q * ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s)
    (∫ q : ℝ, expWeight ν (q - q₀) *
      ∫ p in (0 : ℝ)..1, (v q p ^ 2 / laminarDerivProfile Ω s p +
        vq q p ^ 2 / laminarDerivProfile Ω s p +
        vp q p ^ 2 / (laminarDerivProfile Ω s p) ^ 3)) ≤
      (8 / cg ^ 2 + 8 / cg) * (criticalExcess Ω s ^ 2 * (∫ q : ℝ, expWeight ν (q - q₀) * A q ^ 2) +
        (MH + MH ^ 3) * ∫ q : ℝ, expWeight ν (q - q₀) *
          ∫ p in (0 : ℝ)..1, (R₁ q p ^ 2 + R₂ q p ^ 2)) := by
  intro A v vq vp
  have hIpos := laminarDispersionIntegral_pos hΩ hs
  have hcHp := continuousOn_laminarDerivProfile hΩ hs
  have hcψ := continuousOn_criticalMode hΩ hs
  have hHp_pos : ∀ p ∈ Icc (0 : ℝ) 1, 0 < laminarDerivProfile Ω s p :=
    fun p hp ↦ hmH.trans_le (hHp_b p hp).1
  have hHp_ne : ∀ p ∈ Icc (0 : ℝ) 1, laminarDerivProfile Ω s p ≠ 0 :=
    fun p hp ↦ (hHp_pos p hp).ne'
  have hd1 := hd.of_le one_le_two
  have hcQ := continuousOn_stripDerivQ_of_contDiffOn_one hd1
  have hcP := continuousOn_stripDerivP_of_contDiffOn_one hd1
  let Ψ : ℝ → ℝ → ℝ := fun q p ↦ stripDerivQ d q p / laminarDerivProfile Ω s p + R₁ q p
  have hcHp_s : ContinuousOn (fun z : ℝ × ℝ ↦ laminarDerivProfile Ω s z.2) closedUnitStrip :=
    hcHp.comp continuousOn_snd fun _ hz ↦ mem_closedUnitStrip_iff.mp hz
  have hcψ_s : ContinuousOn (fun z : ℝ × ℝ ↦ criticalMode Ω s z.2) closedUnitStrip :=
    hcψ.comp continuousOn_snd fun _ hz ↦ mem_closedUnitStrip_iff.mp hz
  have hΨ_cont : ContinuousOn (Function.uncurry Ψ) closedUnitStrip :=
    uncurry_eq_of_eq (fun _ _ ↦ rfl)
      ((hcQ.div hcHp_s fun _ hz ↦ hHp_ne _ (mem_closedUnitStrip_iff.mp hz)).add hR₁_cont)
  have hA_deriv : ∀ q : ℝ, HasDerivAt A (centerAmp Ω s (stripDerivQ d) q) q :=
    hasDerivAt_centerAmp hΩ hs hd1
  have hA_cont : Continuous A := continuous_iff_continuousAt.mpr fun q ↦ (hA_deriv q).continuousAt
  have hA'_cont : Continuous (centerAmp Ω s (stripDerivQ d)) := by
    rw [centerAmp_def]
    exact continuous_const.mul (continuous_strip_integral (uncurry_eq_of_eq (fun _ _ ↦ rfl)
      ((hcQ.mul hcψ_s).div hcHp_s fun _ hz ↦ hHp_ne _ (mem_closedUnitStrip_iff.mp hz))))
  have hv_cont : ContinuousOn (Function.uncurry v) closedUnitStrip :=
    uncurry_eq_of_eq (fun _ _ ↦ rfl)
      (hd1.continuousOn.sub ((hA_cont.comp continuous_fst).continuousOn.mul hcψ_s))
  have hvq_cont : ContinuousOn (Function.uncurry vq) closedUnitStrip :=
    uncurry_eq_of_eq (fun _ _ ↦ rfl)
      (hcQ.sub ((hA'_cont.comp continuous_fst).continuousOn.mul hcψ_s))
  have hvp_cont : ContinuousOn (Function.uncurry vp) closedUnitStrip :=
    uncurry_eq_of_eq (fun _ _ ↦ rfl)
      (hcP.sub ((hA_cont.comp continuous_fst).continuousOn.mul ((hcHp_s.pow 3).div_const _)))
  have hm0_pos : 0 < criticalModeNorm Ω s := by
    rw [criticalModeNorm_apply]
    exact integral_pos zero_lt_one ((hcψ.pow 2).div hcHp hHp_ne)
      (fun p hp ↦ div_nonneg (sq_nonneg _) (hHp_pos p (Ioc_subset_Icc_self hp)).le)
      ⟨1, right_mem_Icc.mpr zero_le_one, by
        rw [criticalMode_one hΩ hs, one_pow]
        exact div_pos zero_lt_one (hHp_pos 1 (right_mem_Icc.mpr zero_le_one))⟩
  let F : ℝ → ℝ := fun q ↦ ∫ p in (0 : ℝ)..1, v q p * Ψ q p
  let F' : ℝ → ℝ := fun q ↦ ∫ p in (0 : ℝ)..1, (vq q p * Ψ q p + v q p * D q p)
  have hdF : ∀ q : ℝ, HasDerivAt F (F' q) q := fun q ↦ by
    refine hasDerivAt_strip_integral
      (F := fun x p ↦ v x p * Ψ x p)
      (Fq := fun x p ↦ vq x p * Ψ x p + v x p * D x p)
      (uncurry_eq_of_eq (fun _ _ ↦ rfl) (hv_cont.mul hΨ_cont))
      (uncurry_eq_of_eq (fun _ _ ↦ rfl) ((hvq_cont.mul hΨ_cont).add (hv_cont.mul hD_cont)))
      (fun q' p hp ↦ ?_) q
    have hdv : HasDerivAt (fun x ↦ v x p) (vq q' p) q' := by
      have hdd : HasDerivAt (fun x ↦ d x p) (stripDerivQ d q' p) q' := by
        have h1 := hasDerivAt_stripDerivQ_of_contDiffOn_one hd1 (q := q') hp
        rwa [← stripDerivQ_eq_fderivWithin_of_contDiffOn_one hd1 hp] at h1
      exact (hdd.sub ((hA_deriv q').mul_const (criticalMode Ω s p))).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    exact hdv.mul (hdΨ q' p hp)
  let E : ℝ → ℝ := fun q ↦ ∫ p in (0 : ℝ)..1,
    (v q p ^ 2 / laminarDerivProfile Ω s p +
      vq q p ^ 2 / laminarDerivProfile Ω s p +
      vp q p ^ 2 / (laminarDerivProfile Ω s p) ^ 3)
  let Rsq : ℝ → ℝ := fun q ↦ ∫ p in (0 : ℝ)..1, (R₁ q p ^ 2 + R₂ q p ^ 2)
  let Iv : ℝ → ℝ := fun q ↦ ∫ p in (0 : ℝ)..1, v q p ^ 2 / laminarDerivProfile Ω s p
  let Ivq : ℝ → ℝ := fun q ↦ ∫ p in (0 : ℝ)..1, vq q p ^ 2 / laminarDerivProfile Ω s p
  let Ivp : ℝ → ℝ := fun q ↦ ∫ p in (0 : ℝ)..1, vp q p ^ 2 / (laminarDerivProfile Ω s p) ^ 3
  let IR1 : ℝ → ℝ := fun q ↦ ∫ p in (0 : ℝ)..1, R₁ q p ^ 2
  let IR2 : ℝ → ℝ := fun q ↦ ∫ p in (0 : ℝ)..1, R₂ q p ^ 2
  have hMH_pos : 0 < MH := hmH.trans_le hMH
  have hcg_le_half : cg ≤ 1 / 2 := by
    have hinv_nn : 0 ≤ ∫ p in (0 : ℝ)..1, (laminarDerivProfile Ω s p)⁻¹ :=
      integral_nonneg zero_le_one fun p hp ↦ inv_nonneg.mpr (hHp_pos p hp).le
    have h1 : (1 : ℝ) ≤ 1 + (∫ p in (0 : ℝ)..1, (laminarDerivProfile Ω s p)⁻¹) /
        criticalModeNorm Ω s := by linarith [div_nonneg hinv_nn hm0_pos.le]
    nlinarith
  have hE_eq : ∀ q : ℝ, E q = Iv q + Ivq q + Ivp q := fun q ↦ by
    have hv_s : ContinuousOn (v q) (Icc (0 : ℝ) 1) :=
      hv_cont.comp (continuousOn_const.prodMk continuousOn_id) fun _ hp ↦ ⟨mem_univ q, hp⟩
    have hvq_s : ContinuousOn (vq q) (Icc (0 : ℝ) 1) :=
      hvq_cont.comp (continuousOn_const.prodMk continuousOn_id) fun _ hp ↦ ⟨mem_univ q, hp⟩
    have hvp_s : ContinuousOn (vp q) (Icc (0 : ℝ) 1) :=
      hvp_cont.comp (continuousOn_const.prodMk continuousOn_id) fun _ hp ↦ ⟨mem_univ q, hp⟩
    have hi_v : IntervalIntegrable (fun p ↦ v q p ^ 2 / laminarDerivProfile Ω s p) volume 0 1 :=
      ((hv_s.pow 2).div hcHp hHp_ne).intervalIntegrable_of_Icc zero_le_one
    have hi_vq : IntervalIntegrable (fun p ↦ vq q p ^ 2 / laminarDerivProfile Ω s p) volume 0 1 :=
      ((hvq_s.pow 2).div hcHp hHp_ne).intervalIntegrable_of_Icc zero_le_one
    have hi_vp : IntervalIntegrable
        (fun p ↦ vp q p ^ 2 / (laminarDerivProfile Ω s p) ^ 3) volume 0 1 :=
      ((hvp_s.pow 2).div (hcHp.pow 3) fun _ hp ↦
        pow_ne_zero 3 (hHp_ne _ hp)).intervalIntegrable_of_Icc zero_le_one
    dsimp only [E, Iv, Ivq, Ivp]
    rw [integral_add (hi_v.add hi_vq) hi_vp, integral_add hi_v hi_vq]
  have hRsq_eq : ∀ q : ℝ, Rsq q = IR1 q + IR2 q := fun q ↦ by
    have hR₁_s : ContinuousOn (R₁ q) (Icc (0 : ℝ) 1) :=
      hR₁_cont.comp (continuousOn_const.prodMk continuousOn_id) fun _ hp ↦ ⟨mem_univ q, hp⟩
    have hR₂_s : ContinuousOn (R₂ q) (Icc (0 : ℝ) 1) :=
      hR₂_cont.comp (continuousOn_const.prodMk continuousOn_id) fun _ hp ↦ ⟨mem_univ q, hp⟩
    exact integral_add ((hR₁_s.pow 2).intervalIntegrable_of_Icc zero_le_one)
      ((hR₂_s.pow 2).intervalIntegrable_of_Icc zero_le_one)
  have hpt : ∀ q : ℝ,
      ((3 / 4 : ℝ) * Ivq q + cg * Iv q + (3 * cg / 4) * Ivp q ≤
        F' q + (2 / cg) * criticalExcess Ω s ^ 2 * A q ^ 2 +
          MH * IR1 q + (2 * MH ^ 3 / cg) * IR2 q) ∧
      (2 * ν * |F q| ≤ (1 / 4 : ℝ) * Ivq q + (3 * cg / 4) * Iv q + (MH / 2) * IR1 q) :=
    fun q ↦ slaving_pointwise_bounds hΩ hs hmH hcg hν hI_le hHp_b hcg1 hcg2 hν_small
      hd1 hR₁_cont hR₂_cont hD_cont hbot htop hdΦ q
  -- Continuity and uniform boundedness of all slicewise integrals
  have hIv_cont : Continuous Iv := continuous_strip_integral (uncurry_eq_of_eq (fun _ _ ↦ rfl)
    ((hv_cont.pow 2).div hcHp_s fun _ hz ↦ hHp_ne _ (mem_closedUnitStrip_iff.mp hz)))
  have hIvq_cont : Continuous Ivq := continuous_strip_integral (uncurry_eq_of_eq (fun _ _ ↦ rfl)
    ((hvq_cont.pow 2).div hcHp_s fun _ hz ↦ hHp_ne _ (mem_closedUnitStrip_iff.mp hz)))
  have hIvp_cont : Continuous Ivp := continuous_strip_integral (uncurry_eq_of_eq (fun _ _ ↦ rfl)
    ((hvp_cont.pow 2).div (hcHp_s.pow 3) fun _ hz ↦
      pow_ne_zero 3 (hHp_ne _ (mem_closedUnitStrip_iff.mp hz))))
  have hIR1_cont : Continuous IR1 :=
    continuous_strip_integral (uncurry_eq_of_eq (fun _ _ ↦ rfl) (hR₁_cont.pow 2))
  have hIR2_cont : Continuous IR2 :=
    continuous_strip_integral (uncurry_eq_of_eq (fun _ _ ↦ rfl) (hR₂_cont.pow 2))
  have hF_cont : Continuous F :=
    continuous_strip_integral (uncurry_eq_of_eq (fun _ _ ↦ rfl) (hv_cont.mul hΨ_cont))
  have hF'_cont : Continuous F' := continuous_strip_integral
    (uncurry_eq_of_eq (fun _ _ ↦ rfl) ((hvq_cont.mul hΨ_cont).add (hv_cont.mul hD_cont)))
  obtain ⟨M₀, hM₀⟩ := hd_bdd
  obtain ⟨MD₀, hMD₀⟩ := hD_bdd
  set M := max M₀ 0
  set MD := max MD₀ 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hMD_nn : 0 ≤ MD := le_max_right _ _
  have hbdd_int : ∀ {G : ℝ → ℝ → ℝ} {C : ℝ},
      ContinuousOn (Function.uncurry G) closedUnitStrip → 0 ≤ C →
      (∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1, |G q p| ≤ C) →
      ∃ B : ℝ, ∀ q : ℝ, |∫ p in (0 : ℝ)..1, G q p| ≤ B := fun {G} {C} hGc _ hGb ↦ by
    refine ⟨C, fun q ↦ ?_⟩
    have hGs : ContinuousOn (G q) (Icc (0 : ℝ) 1) :=
      hGc.comp (continuousOn_const.prodMk continuousOn_id) fun _ hp ↦ ⟨mem_univ q, hp⟩
    calc |∫ p in (0 : ℝ)..1, G q p|
        ≤ ∫ p in (0 : ℝ)..1, |G q p| := intervalIntegral.abs_integral_le_integral_abs zero_le_one
      _ ≤ ∫ _ in (0 : ℝ)..1, C := integral_mono_on zero_le_one
          (hGs.abs.intervalIntegrable_of_Icc zero_le_one) intervalIntegrable_const (hGb q)
      _ = C := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
  have hA_le : ∀ q : ℝ, |A q| ≤ (criticalModeNorm Ω s)⁻¹ * (M / mH) := fun q ↦ by
    rw [show A q = (criticalModeNorm Ω s)⁻¹ *
      ∫ p in (0 : ℝ)..1, d q p * criticalMode Ω s p / laminarDerivProfile Ω s p from rfl,
      abs_mul, abs_of_pos (inv_pos.mpr hm0_pos)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hm0_pos.le)
    have hds : ContinuousOn (d q) (Icc (0 : ℝ) 1) :=
      hd1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun _ hp ↦ ⟨mem_univ q, hp⟩
    calc |∫ p in (0 : ℝ)..1, d q p * criticalMode Ω s p / laminarDerivProfile Ω s p|
        ≤ ∫ p in (0 : ℝ)..1, |d q p * criticalMode Ω s p / laminarDerivProfile Ω s p| :=
          intervalIntegral.abs_integral_le_integral_abs zero_le_one
      _ ≤ ∫ _ in (0 : ℝ)..1, M / mH := integral_mono_on zero_le_one
          (((hds.mul hcψ).div hcHp hHp_ne).abs.intervalIntegrable_of_Icc zero_le_one)
          intervalIntegrable_const fun p hp ↦ by
            have hψ := criticalMode_mem_Icc hΩ hs hp
            rw [abs_div, abs_mul, abs_of_nonneg hψ.1, abs_of_pos (hHp_pos p hp)]
            have h1 : |d q p| * criticalMode Ω s p ≤ M * 1 :=
              mul_le_mul ((hM₀ (q, p) ⟨mem_univ _, hp⟩).1.trans (le_max_left _ _)) hψ.2 hψ.1 hM_nn
            rw [mul_one] at h1
            exact div_le_div₀ hM_nn h1 hmH (hHp_b p hp).1
      _ = M / mH := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
  have hA'_le : ∀ q : ℝ, |centerAmp Ω s (stripDerivQ d) q| ≤
      (criticalModeNorm Ω s)⁻¹ * (M / mH) := fun q ↦ by
    rw [centerAmp_apply, abs_mul, abs_of_pos (inv_pos.mpr hm0_pos)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hm0_pos.le)
    have hqs : ContinuousOn (stripDerivQ d q) (Icc (0 : ℝ) 1) :=
      hcQ.comp (continuousOn_const.prodMk continuousOn_id) fun _ hp ↦ ⟨mem_univ q, hp⟩
    calc |∫ p in (0 : ℝ)..1, stripDerivQ d q p * criticalMode Ω s p / laminarDerivProfile Ω s p|
        ≤ ∫ p in (0 : ℝ)..1, |stripDerivQ d q p * criticalMode Ω s p / laminarDerivProfile Ω s p| :=
          intervalIntegral.abs_integral_le_integral_abs zero_le_one
      _ ≤ ∫ _ in (0 : ℝ)..1, M / mH := integral_mono_on zero_le_one
          (((hqs.mul hcψ).div hcHp hHp_ne).abs.intervalIntegrable_of_Icc zero_le_one)
          intervalIntegrable_const fun p hp ↦ by
            have hψ := criticalMode_mem_Icc hΩ hs hp
            rw [abs_div, abs_mul, abs_of_nonneg hψ.1, abs_of_pos (hHp_pos p hp)]
            have h1 : |stripDerivQ d q p| * criticalMode Ω s p ≤ M * 1 :=
              mul_le_mul ((hM₀ (q, p) ⟨mem_univ _, hp⟩).2.1.trans (le_max_left _ _))
                hψ.2 hψ.1 hM_nn
            rw [mul_one] at h1
            exact div_le_div₀ hM_nn h1 hmH (hHp_b p hp).1
      _ = M / mH := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
  set MA := (criticalModeNorm Ω s)⁻¹ * (M / mH)
  have hMA_nn : 0 ≤ MA := by positivity
  have hv_le : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1, |v q p| ≤ M + MA := fun q p hp ↦ by
    have hψ := criticalMode_mem_Icc hΩ hs hp
    calc |v q p| = |d q p - A q * criticalMode Ω s p| := rfl
      _ ≤ |d q p| + |A q * criticalMode Ω s p| := abs_sub _ _
      _ = |d q p| + |A q| * criticalMode Ω s p := by rw [abs_mul, abs_of_nonneg hψ.1]
      _ ≤ M + MA * 1 := add_le_add ((hM₀ (q, p) ⟨mem_univ _, hp⟩).1.trans (le_max_left _ _))
          (mul_le_mul (hA_le q) hψ.2 hψ.1 hMA_nn)
      _ = M + MA := by ring
  have hvq_le : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1, |vq q p| ≤ M + MA := fun q p hp ↦ by
    have hψ := criticalMode_mem_Icc hΩ hs hp
    calc |vq q p| =
          |stripDerivQ d q p - centerAmp Ω s (stripDerivQ d) q * criticalMode Ω s p| := rfl
      _ ≤ |stripDerivQ d q p| + |centerAmp Ω s (stripDerivQ d) q * criticalMode Ω s p| :=
          abs_sub _ _
      _ = |stripDerivQ d q p| + |centerAmp Ω s (stripDerivQ d) q| * criticalMode Ω s p := by
          rw [abs_mul, abs_of_nonneg hψ.1]
      _ ≤ M + MA * 1 := add_le_add ((hM₀ (q, p) ⟨mem_univ _, hp⟩).2.1.trans (le_max_left _ _))
          (mul_le_mul (hA'_le q) hψ.2 hψ.1 hMA_nn)
      _ = M + MA := by ring
  have hvp_le : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1,
      |vp q p| ≤ M + MA * (MH ^ 3 / laminarDispersionIntegral Ω s) := fun q p hp ↦ by
    have hHp := hHp_pos p hp
    have hH3 : (laminarDerivProfile Ω s p) ^ 3 ≤ MH ^ 3 := pow_le_pow_left₀ hHp.le (hHp_b p hp).2 3
    calc |vp q p| = |stripDerivP d q p - A q * ((laminarDerivProfile Ω s p) ^ 3 /
            laminarDispersionIntegral Ω s)| := rfl
      _ ≤ |stripDerivP d q p| + |A q * ((laminarDerivProfile Ω s p) ^ 3 /
            laminarDispersionIntegral Ω s)| := abs_sub _ _
      _ = |stripDerivP d q p| + |A q| * ((laminarDerivProfile Ω s p) ^ 3 /
            laminarDispersionIntegral Ω s) := by
          rw [abs_mul, abs_of_pos (div_pos (pow_pos hHp 3) hIpos)]
      _ ≤ M + MA * (MH ^ 3 / laminarDispersionIntegral Ω s) :=
          add_le_add ((hM₀ (q, p) ⟨mem_univ _, hp⟩).2.2.1.trans (le_max_left _ _))
            (mul_le_mul (hA_le q) (div_le_div_of_nonneg_right hH3 hIpos.le)
              (div_nonneg (pow_nonneg hHp.le 3) hIpos.le) hMA_nn)
  have hΨ_le : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1, |Ψ q p| ≤ M / mH + M := fun q p hp ↦ by
    have hHp := hHp_pos p hp
    calc |Ψ q p| ≤ |stripDerivQ d q p / laminarDerivProfile Ω s p| + |R₁ q p| := abs_add_le _ _
      _ = |stripDerivQ d q p| / laminarDerivProfile Ω s p + |R₁ q p| := by
          rw [abs_div, abs_of_pos hHp]
      _ ≤ M / mH + M := add_le_add
          (div_le_div₀ hM_nn ((hM₀ (q, p) ⟨mem_univ _, hp⟩).2.1.trans (le_max_left _ _)) hmH
            (hHp_b p hp).1)
          ((hM₀ (q, p) ⟨mem_univ _, hp⟩).2.2.2.1.trans (le_max_left _ _))
  have hIv_bdd : ∃ B : ℝ, ∀ q : ℝ, |Iv q| ≤ B :=
    hbdd_int (uncurry_eq_of_eq (fun _ _ ↦ rfl)
        ((hv_cont.pow 2).div hcHp_s fun _ hz ↦ hHp_ne _ (mem_closedUnitStrip_iff.mp hz)))
      (by positivity : 0 ≤ (M + MA) ^ 2 / mH) fun q p hp ↦ by
        rw [abs_div, abs_pow, abs_of_pos (hHp_pos p hp)]
        exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (abs_nonneg _) (hv_le q p hp) 2)
          hmH (hHp_b p hp).1
  have hIvq_bdd : ∃ B : ℝ, ∀ q : ℝ, |Ivq q| ≤ B :=
    hbdd_int (uncurry_eq_of_eq (fun _ _ ↦ rfl)
        ((hvq_cont.pow 2).div hcHp_s fun _ hz ↦ hHp_ne _ (mem_closedUnitStrip_iff.mp hz)))
      (by positivity : 0 ≤ (M + MA) ^ 2 / mH) fun q p hp ↦ by
        rw [abs_div, abs_pow, abs_of_pos (hHp_pos p hp)]
        exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (abs_nonneg _) (hvq_le q p hp) 2)
          hmH (hHp_b p hp).1
  have hIvp_bdd : ∃ B : ℝ, ∀ q : ℝ, |Ivp q| ≤ B :=
    hbdd_int (uncurry_eq_of_eq (fun _ _ ↦ rfl)
        ((hvp_cont.pow 2).div (hcHp_s.pow 3) fun _ hz ↦
          pow_ne_zero 3 (hHp_ne _ (mem_closedUnitStrip_iff.mp hz))))
      (by positivity : 0 ≤ (M + MA * (MH ^ 3 / laminarDispersionIntegral Ω s)) ^ 2 / mH ^ 3)
      fun q p hp ↦ by
        rw [abs_div, abs_pow, abs_of_pos (pow_pos (hHp_pos p hp) 3)]
        exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (abs_nonneg _) (hvp_le q p hp) 2)
          (pow_pos hmH 3) (pow_le_pow_left₀ hmH.le (hHp_b p hp).1 3)
  have hIR1_bdd : ∃ B : ℝ, ∀ q : ℝ, |IR1 q| ≤ B :=
    hbdd_int (uncurry_eq_of_eq (fun _ _ ↦ rfl) (hR₁_cont.pow 2)) (sq_nonneg M) fun q p hp ↦ by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _)
        ((hM₀ (q, p) ⟨mem_univ _, hp⟩).2.2.2.1.trans (le_max_left _ _)) 2
  have hIR2_bdd : ∃ B : ℝ, ∀ q : ℝ, |IR2 q| ≤ B :=
    hbdd_int (uncurry_eq_of_eq (fun _ _ ↦ rfl) (hR₂_cont.pow 2)) (sq_nonneg M) fun q p hp ↦ by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _)
        ((hM₀ (q, p) ⟨mem_univ _, hp⟩).2.2.2.2.trans (le_max_left _ _)) 2
  have hF_bdd : ∃ B : ℝ, ∀ q : ℝ, |F q| ≤ B :=
    hbdd_int (uncurry_eq_of_eq (fun _ _ ↦ rfl) (hv_cont.mul hΨ_cont))
      (by positivity : 0 ≤ (M + MA) * (M / mH + M)) fun q p hp ↦ by
        rw [abs_mul]
        exact mul_le_mul (hv_le q p hp) (hΨ_le q p hp) (abs_nonneg _) (by positivity)
  have hF'_bdd : ∃ B : ℝ, ∀ q : ℝ, |F' q| ≤ B :=
    hbdd_int (uncurry_eq_of_eq (fun _ _ ↦ rfl) ((hvq_cont.mul hΨ_cont).add (hv_cont.mul hD_cont)))
      (by positivity : 0 ≤ (M + MA) * (M / mH + M) + (M + MA) * MD) fun q p hp ↦ by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul]
          exact mul_le_mul (hvq_le q p hp) (hΨ_le q p hp) (abs_nonneg _) (by positivity)
        · rw [abs_mul]
          exact mul_le_mul (hv_le q p hp) ((hMD₀ (q, p) ⟨mem_univ _, hp⟩).trans (le_max_left _ _))
            (abs_nonneg _) (by positivity)
  have hA2_bdd : ∃ B : ℝ, ∀ q : ℝ, |A q ^ 2| ≤ B :=
    ⟨MA ^ 2, fun q ↦ by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hA_le q) 2⟩
  have hInt_Iv := integrable_expWeight_shift_mul hν q₀ hIv_cont hIv_bdd
  have hInt_Ivq := integrable_expWeight_shift_mul hν q₀ hIvq_cont hIvq_bdd
  have hInt_Ivp := integrable_expWeight_shift_mul hν q₀ hIvp_cont hIvp_bdd
  have hInt_IR1 := integrable_expWeight_shift_mul hν q₀ hIR1_cont hIR1_bdd
  have hInt_IR2 := integrable_expWeight_shift_mul hν q₀ hIR2_cont hIR2_bdd
  have hInt_F' := integrable_expWeight_shift_mul hν q₀ hF'_cont hF'_bdd
  have hInt_Fabs := integrable_expWeight_shift_mul hν q₀ hF_cont.abs
    (hF_bdd.imp fun B hB q ↦ by simpa only [abs_abs] using hB q)
  have hInt_A2 : Integrable (fun q ↦ expWeight ν (q - q₀) * A q ^ 2) :=
    integrable_expWeight_shift_mul hν q₀ (show Continuous (fun q ↦ A q ^ 2) from hA_cont.pow 2)
      hA2_bdd
  set WIv := ∫ q : ℝ, expWeight ν (q - q₀) * Iv q
  set WIvq := ∫ q : ℝ, expWeight ν (q - q₀) * Ivq q
  set WIvp := ∫ q : ℝ, expWeight ν (q - q₀) * Ivp q
  set WIR1 := ∫ q : ℝ, expWeight ν (q - q₀) * IR1 q
  set WIR2 := ∫ q : ℝ, expWeight ν (q - q₀) * IR2 q
  set WA2 := ∫ q : ℝ, expWeight ν (q - q₀) * A q ^ 2
  have hW1 : (3 / 4 : ℝ) * WIvq + cg * WIv + (3 * cg / 4) * WIvp ≤
      (∫ q : ℝ, expWeight ν (q - q₀) * F' q) +
        (2 / cg) * criticalExcess Ω s ^ 2 * WA2 +
        MH * WIR1 + (2 * MH ^ 3 / cg) * WIR2 := by
    have hL1 : Integrable (fun q ↦ (3 / 4 : ℝ) * (expWeight ν (q - q₀) * Ivq q) +
        cg * (expWeight ν (q - q₀) * Iv q)) :=
      (hInt_Ivq.const_mul (3 / 4 : ℝ)).add (hInt_Iv.const_mul cg)
    have hL2 : Integrable (fun q ↦ ((3 / 4 : ℝ) * (expWeight ν (q - q₀) * Ivq q) +
        cg * (expWeight ν (q - q₀) * Iv q)) + (3 * cg / 4) * (expWeight ν (q - q₀) * Ivp q)) :=
      hL1.add (hInt_Ivp.const_mul (3 * cg / 4))
    have hR1 : Integrable (fun q ↦ expWeight ν (q - q₀) * F' q +
        (2 / cg) * criticalExcess Ω s ^ 2 * (expWeight ν (q - q₀) * A q ^ 2)) :=
      hInt_F'.add (hInt_A2.const_mul ((2 / cg) * criticalExcess Ω s ^ 2))
    have hR2 : Integrable (fun q ↦ (expWeight ν (q - q₀) * F' q +
        (2 / cg) * criticalExcess Ω s ^ 2 * (expWeight ν (q - q₀) * A q ^ 2)) +
        MH * (expWeight ν (q - q₀) * IR1 q)) :=
      hR1.add (hInt_IR1.const_mul MH)
    have hR3 : Integrable (fun q ↦ ((expWeight ν (q - q₀) * F' q +
        (2 / cg) * criticalExcess Ω s ^ 2 * (expWeight ν (q - q₀) * A q ^ 2)) +
        MH * (expWeight ν (q - q₀) * IR1 q)) +
        (2 * MH ^ 3 / cg) * (expWeight ν (q - q₀) * IR2 q)) :=
      hR2.add (hInt_IR2.const_mul (2 * MH ^ 3 / cg))
    have hmono := integral_mono hL2 hR3 fun q ↦ by
      have hw := expWeight_nonneg ν (q - q₀)
      have h1 := mul_le_mul_of_nonneg_left (hpt q).1 hw
      linarith
    rw [integral_add hL1 (hInt_Ivp.const_mul _),
      integral_add (hInt_Ivq.const_mul _) (hInt_Iv.const_mul _),
      integral_add hR2 (hInt_IR2.const_mul _),
      integral_add hR1 (hInt_IR1.const_mul _),
      integral_add hInt_F' (hInt_A2.const_mul _),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hmono
    exact hmono
  have hW2 : 2 * ν * (∫ q : ℝ, expWeight ν (q - q₀) * |F q|) ≤
      (1 / 4 : ℝ) * WIvq + (3 * cg / 4) * WIv + (MH / 2) * WIR1 := by
    have hR1 : Integrable (fun q ↦ (1 / 4 : ℝ) * (expWeight ν (q - q₀) * Ivq q) +
        (3 * cg / 4) * (expWeight ν (q - q₀) * Iv q)) :=
      (hInt_Ivq.const_mul (1 / 4 : ℝ)).add (hInt_Iv.const_mul (3 * cg / 4))
    have hR2 : Integrable (fun q ↦ ((1 / 4 : ℝ) * (expWeight ν (q - q₀) * Ivq q) +
        (3 * cg / 4) * (expWeight ν (q - q₀) * Iv q)) +
        (MH / 2) * (expWeight ν (q - q₀) * IR1 q)) :=
      hR1.add (hInt_IR1.const_mul (MH / 2))
    have hmono := integral_mono (hInt_Fabs.const_mul (2 * ν)) hR2 fun q ↦ by
      have hw := expWeight_nonneg ν (q - q₀)
      have h1 := mul_le_mul_of_nonneg_left (hpt q).2 hw
      linarith
    rw [MeasureTheory.integral_const_mul,
      integral_add hR1 (hInt_IR1.const_mul _),
      integral_add (hInt_Ivq.const_mul _) (hInt_Iv.const_mul _),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul] at hmono
    exact hmono
  have hibp : (∫ q : ℝ, expWeight ν (q - q₀) * F' q) ≤
      2 * ν * ∫ q : ℝ, expWeight ν (q - q₀) * |F q| :=
    (le_abs_self _).trans (abs_integral_expWeight_mul_deriv_le hν q₀ hF_cont hF'_cont
      hF_bdd hF'_bdd hdF)
  have hWIvq_nn : 0 ≤ WIvq := integral_nonneg fun q ↦
    mul_nonneg (expWeight_nonneg _ _) (integral_nonneg zero_le_one fun p hp ↦
      div_nonneg (sq_nonneg _) (hHp_pos p hp).le)
  have hWIvp_nn : 0 ≤ WIvp := integral_nonneg fun q ↦
    mul_nonneg (expWeight_nonneg _ _) (integral_nonneg zero_le_one fun p hp ↦
      div_nonneg (sq_nonneg _) (pow_nonneg (hHp_pos p hp).le 3))
  have hWIR1_nn : 0 ≤ WIR1 := integral_nonneg fun q ↦
    mul_nonneg (expWeight_nonneg _ _) (integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _)
  have hWIR2_nn : 0 ≤ WIR2 := integral_nonneg fun q ↦
    mul_nonneg (expWeight_nonneg _ _) (integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _)
  have hWA2_nn : 0 ≤ WA2 := integral_nonneg fun q ↦
    mul_nonneg (expWeight_nonneg _ _) (sq_nonneg _)
  have hWE : (∫ q : ℝ, expWeight ν (q - q₀) * E q) = WIv + WIvq + WIvp := by
    have h12 : Integrable (fun q ↦ expWeight ν (q - q₀) * Iv q + expWeight ν (q - q₀) * Ivq q) :=
      hInt_Iv.add hInt_Ivq
    have heq : (fun q ↦ expWeight ν (q - q₀) * E q) =
        fun q ↦ (expWeight ν (q - q₀) * Iv q + expWeight ν (q - q₀) * Ivq q) +
          expWeight ν (q - q₀) * Ivp q := by ext q; rw [hE_eq q]; ring
    rw [heq, integral_add h12 hInt_Ivp, integral_add hInt_Iv hInt_Ivq]
  have hWR : (∫ q : ℝ, expWeight ν (q - q₀) * Rsq q) = WIR1 + WIR2 := by
    have heq : (fun q ↦ expWeight ν (q - q₀) * Rsq q) =
        fun q ↦ expWeight ν (q - q₀) * IR1 q + expWeight ν (q - q₀) * IR2 q := by
      ext q; rw [hRsq_eq q]; ring
    rw [heq, integral_add hInt_IR1 hInt_IR2]
  have hcomb : (cg / 4) * (WIv + WIvq + WIvp) ≤
      (2 / cg) * criticalExcess Ω s ^ 2 * WA2 +
        (3 / 2 : ℝ) * MH * WIR1 + (2 * MH ^ 3 / cg) * WIR2 := by
    have h1 : (cg / 4) * (WIv + WIvq + WIvp) ≤
        (1 / 2 : ℝ) * WIvq + (cg / 4) * WIv + (3 * cg / 4) * WIvp := by
      nlinarith [hcg_le_half, hWIvq_nn, hWIvp_nn]
    linarith
  have hmul4 : WIv + WIvq + WIvp ≤
      (8 / cg ^ 2) * criticalExcess Ω s ^ 2 * WA2 +
        (6 / cg) * MH * WIR1 + (8 / cg ^ 2) * MH ^ 3 * WIR2 := by
    have h4 := mul_le_mul_of_nonneg_left hcomb (show 0 ≤ 4 / cg by positivity)
    have hl : 4 / cg * (cg / 4 * (WIv + WIvq + WIvp)) = WIv + WIvq + WIvp := by
      field_simp [hcg.ne']
    have hr : 4 / cg * ((2 / cg) * criticalExcess Ω s ^ 2 * WA2 +
        (3 / 2 : ℝ) * MH * WIR1 + (2 * MH ^ 3 / cg) * WIR2) =
        (8 / cg ^ 2) * criticalExcess Ω s ^ 2 * WA2 +
          (6 / cg) * MH * WIR1 + (8 / cg ^ 2) * MH ^ 3 * WIR2 := by
      field_simp [hcg.ne']; ring
    linarith
  have hgoal_rew : (∫ q : ℝ, expWeight ν (q - q₀) *
      ∫ p in (0 : ℝ)..1, (v q p ^ 2 / laminarDerivProfile Ω s p +
        vq q p ^ 2 / laminarDerivProfile Ω s p +
        vp q p ^ 2 / (laminarDerivProfile Ω s p) ^ 3)) = WIv + WIvq + WIvp := hWE
  rw [hgoal_rew, show (∫ q : ℝ, expWeight ν (q - q₀) *
      ∫ p in (0 : ℝ)..1, (R₁ q p ^ 2 + R₂ q p ^ 2)) = WIR1 + WIR2 from hWR]
  have h1 : (8 / cg ^ 2) * criticalExcess Ω s ^ 2 * WA2 ≤
      (8 / cg ^ 2 + 8 / cg) * (criticalExcess Ω s ^ 2 * WA2) := by
    have : 0 ≤ (8 / cg) * (criticalExcess Ω s ^ 2 * WA2) := by positivity
    linarith
  have h2 : (6 / cg) * MH * WIR1 + (8 / cg ^ 2) * MH ^ 3 * WIR2 ≤
      (8 / cg ^ 2 + 8 / cg) * ((MH + MH ^ 3) * (WIR1 + WIR2)) := by
    have hexp : (8 / cg ^ 2 + 8 / cg) * ((MH + MH ^ 3) * (WIR1 + WIR2)) -
        ((6 / cg) * MH * WIR1 + (8 / cg ^ 2) * MH ^ 3 * WIR2) =
        (8 / cg ^ 2 + 2 / cg) * MH * WIR1 + (8 / cg) * MH ^ 3 * WIR2 +
          (8 / cg ^ 2 + 8 / cg) * MH * WIR2 + (8 / cg ^ 2 + 8 / cg) * MH ^ 3 * WIR1 := by ring
    have hnn : 0 ≤ (8 / cg ^ 2 + 2 / cg) * MH * WIR1 + (8 / cg) * MH ^ 3 * WIR2 +
        (8 / cg ^ 2 + 8 / cg) * MH * WIR2 + (8 / cg ^ 2 + 8 / cg) * MH ^ 3 * WIR1 := by positivity
    linarith
  linarith

end DivergencePDEAndSlaving

end WaterWave
end

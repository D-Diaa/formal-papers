module

public import PaperLib.Analysis.RotationalWaterWaves.SolitaryProfile
public import PaperLib.Meta.Megatheorem
import PaperLib.Analysis.RotationalWaterWaves.MovingPlane

import PaperLib.Analysis.RotationalWaterWaves.HurAsymptoticsProof
import PaperLib.Analysis.RotationalWaterWaves.GwSolitaryMain
import PaperLib.Analysis.RotationalWaterWaves.CriticalUniqueness
import Mathlib.MeasureTheory.Group.Integral

/-!
# Supercritical Solitary Water-Wave Megatheorems and Unconditional Corollaries

This pillar leaf module declares the four canonical peer-reviewed partial-differential-equation
megatheorems governing supercritical steady two-dimensional rotational gravity water waves in
Dubreil–Jacotin strip coordinates $\overline{S} = \mathbb{R} \times [0, 1]$ and derives their
unconditional `@[megatheorem_corollary]` analytical consequences on top of the foundations under
standard Lean axioms in `PaperLib.Analysis.RotationalWaterWaves.SolitaryProfile`:

1. **Hur's supercritical Kondratiev strip asymptotic expansion and unique continuation at
   infinity** (`WaterWave.hur_solitary_strip_asymptotics`; V. M. Hur, *Math. Res. Lett.* 15 (2008),
   491–509; *Arch. Ration. Mech. Anal.* 188 (2008), 213–244; V. Kozlov, E. Lokharu, and
   M. H. Wheeler, *Arch. Ration. Mech. Anal.* 241 (2021), 535–552).
2. **Hur's infinite-strip moving-plane symmetry and crest monotonicity theorem**
   (`WaterWave.hur_moving_plane_symmetry`; V. M. Hur, *Math. Res. Lett.* 15 (2008), 491–509,
   extending W. Craig and P. Sternberg, *Comm. Partial Differential Equations* 13 (1988), 603–633).
3. **Groves–Wahlén small-amplitude supercritical solitary-wave existence**
   (`WaterWave.grovesWahlen_smallAmplitude_solitary`; M. D. Groves and E. Wahlén, *Physica D* 237
   (2008), 1530–1538).
4. **Groves–Wahlén critical spatial center-manifold classification on the supercritical flow-force
   Hamiltonian level** (`WaterWave.grovesWahlen_critical_centerManifold`; M. D. Groves and
   E. Wahlén, *Physica D* 237 (2008), 1530–1538).

Base-case (under standard Lean axioms) witnesses and hypothesis-sharpness obstructions for all four
pillars live in the
unmarked module (proved under standard Lean axioms)
`PaperLib.Analysis.RotationalWaterWaves.SolitaryProfile`.

## Main declarations

- `WaterWave.hur_solitary_strip_asymptotics`: canonical Kondratiev strip asymptotic expansion and
  unique continuation megatheorem.
- `WaterWave.hur_moving_plane_symmetry`: canonical infinite-strip moving-plane symmetry and
  positive-elevation megatheorem.
- `WaterWave.grovesWahlen_smallAmplitude_solitary`: canonical near-critical small-amplitude
  solitary-wave existence megatheorem.
- `WaterWave.grovesWahlen_critical_centerManifold`: canonical supercritical flow-force
  center-manifold decay and shift-uniqueness megatheorem.
- `WaterWave.waveFlowForce_eq_laminarAuxSigma_of_surface_tendsto`,
  `WaterWave.waveFlowForce_eq_supercritical_of_conjugate_triple`,
  `WaterWave.waveFlowForce_lt_subcritical_of_conjugate_triple`,
  `WaterWave.tendstoLaminarInStripAtInfty_of_surface_tendsto`: supercritical flow-force
  evaluation, conjugate-gap inequality, and two-sided surface-to-strip decay upgrade.
- `WaterWave.exists_flowForceFlux_lower_bound_of_surface_tendsto`: Lokharu's quantitative
  linear-exponential lower bound $\Phi^{(s)}(q, p) \ge A p e^{-2 \lambda_1 q}$.
- `WaterWave.existsUnique_crest_of_surface_tendsto`,
  `WaterWave.gt_laminarHeightProfile_of_surface_tendsto`,
  `WaterWave.surface_sSup_and_sInf_of_surface_tendsto`,
  `WaterWave.exists_pos_amp_expansion_of_surface_tendsto`: crest uniqueness, strict positive
  elevation, sharp surface extrema, and strictly positive leading exponential amplitude $a > 0$.
- `WaterWave.tendstoLaminarInStripAtInfty_of_smallAmplitude_flowForce`,
  `WaterWave.exists_solitary_and_shift_eq_near_critical`: near-critical single-wave decay and
  combined existence/shift-classification on the supercritical flow-force level.
-/

@[expose] public section

namespace WaterWave

open Filter Set
open scoped Topology

/-! ### Canonical PDE megatheorem pillars for supercritical rotational solitary waves -/

section CanonicalPillars

/-- **Hur supercritical Kondratiev strip asymptotic expansion and unique continuation at infinity**
(V. M. Hur, *Math. Res. Lett.* 15 (2008), 491–509; *Arch. Ration. Mech. Anal.* 188 (2008),
213–244; V. Kozlov, E. Lokharu, and M. H. Wheeler, *Arch. Ration. Mech. Anal.* 241 (2021),
535–552): every classical $C^{2,\gamma}(\overline{S})$ Dubreil–Jacotin solution for a
$\gamma$-Hölder vorticity $\omega$ and supercritical laminar speed $s$ ($I(s) < 1$, $R(s) = r$)
whose free surface approaches the laminar depth $d(s)$ as $q \to +\infty$ admits a principal
solitary asymptotic expansion $h(q, p) = H(p; s) + a \varphi_1(p) e^{-\lambda_1 q} + f(q, p)$
with $a \ne 0$ whenever $h \not\equiv H(\cdot; s)$ on $\overline{S}$. -/
theorem hur_solitary_strip_asymptotics {γ : ℝ} {ω : ℝ → ℝ}
    (hω : IsStripHolderVorticity γ ω) {r s : ℝ}
    (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s)
    (hdisp : laminarDispersionIntegral (vorticityPrimitive ω) s < 1)
    (hbern : laminarBernoulli (vorticityPrimitive ω) s = r)
    {h : ℝ → ℝ → ℝ} (hh : IsDubreilJacotinHeightSolution γ ω r h)
    (htop_lim : Tendsto (fun q ↦ h q 1) atTop (𝓝 (laminarDepth (vorticityPrimitive ω) s))) :
    ∃ (lam : ℝ) (φ : ℝ → ℝ) (a lam' : ℝ) (rem : ℝ → ℝ → ℝ),
      IsSolitaryAsymptoticExpansion (vorticityPrimitive ω) s h lam φ a lam' rem ∧
      ((∃ q : ℝ, ∃ p ∈ Icc (0 : ℝ) 1,
        h q p ≠ laminarHeightProfile (vorticityPrimitive ω) s p) → a ≠ 0) :=
  hur_solitary_strip_asymptotics_proof hω hs hdisp hbern hh htop_lim

/-- **Hur infinite-strip moving-plane symmetry and positive-elevation theorem** (V. M. Hur,
*Math. Res. Lett.* 15 (2008), 491–509, extending W. Craig and P. Sternberg, *Comm. Partial
Differential Equations* 13 (1988), 603–633): every non-laminar classical
$C^{2,\gamma}(\overline{S})$ Dubreil–Jacotin solution for a $\gamma$-Hölder vorticity $\omega$
and supercritical speed $s$ ($I(s) < 1$, $R(s) = r$) converging uniformly in $C^1(\overline{S})$
to $H(\cdot; s)$ as $|q| \to \infty$ is a symmetric monotone solitary wave of elevation centered at
some crest coordinate $q_0 \in \mathbb{R}$. -/
theorem hur_moving_plane_symmetry {γ : ℝ} {ω : ℝ → ℝ}
    (hω : IsStripHolderVorticity γ ω) {r s : ℝ}
    (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s)
    (hdisp : laminarDispersionIntegral (vorticityPrimitive ω) s < 1)
    (hbern : laminarBernoulli (vorticityPrimitive ω) s = r)
    {h : ℝ → ℝ → ℝ} (hh : IsDubreilJacotinHeightSolution γ ω r h)
    (hnonlam : ∃ q : ℝ, ∃ p ∈ Icc (0 : ℝ) 1,
      h q p ≠ laminarHeightProfile (vorticityPrimitive ω) s p)
    (htend : TendstoLaminarInStripAtInfty (vorticityPrimitive ω) s h) :
    ∃ q₀ : ℝ, IsSymmetricMonotoneSolitaryOnStrip (vorticityPrimitive ω) s h q₀ :=
  hur_moving_plane_symmetry_proof hω hs hdisp hbern hh hnonlam htend

/-- **Groves–Wahlén small-amplitude supercritical solitary-wave existence** (M. D. Groves and
E. Wahlén, *Physica D* 237 (2008), 1530–1538): for any $\gamma \in (0, 1)$, $\omega \in
C^1([0, 1])$, and admissible critical laminar speed $s_c$ ($I(s_c) = 1$), arbitrarily small
$C^1(\overline{S})$-neighborhoods of $H(\cdot; s)$ contain symmetric monotone supercritical
solitary-wave solutions centered at $q_0 = 0$ for all supercritical speeds $s \in
(s_c, s_c + \delta_s)$. -/
theorem grovesWahlen_smallAmplitude_solitary {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    {ω : ℝ → ℝ} (hω : ContDiffOn ℝ 1 ω (Icc (0 : ℝ) 1)) {s_c : ℝ}
    (hsc : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s_c)
    (hcrit : laminarDispersionIntegral (vorticityPrimitive ω) s_c = 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ_s : ℝ, 0 < δ_s ∧ ∀ s ∈ Ioo s_c (s_c + δ_s),
      ∃ h : ℝ → ℝ → ℝ,
        IsDubreilJacotinHeightSolution γ ω (laminarBernoulli (vorticityPrimitive ω) s) h ∧
        (∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1,
          |h q p - laminarHeightProfile (vorticityPrimitive ω) s p| +
            |stripDerivQ h q p| +
            |stripDerivP h q p - laminarDerivProfile (vorticityPrimitive ω) s p| < ε) ∧
        TendstoLaminarInStripAtInfty (vorticityPrimitive ω) s h ∧
        IsSymmetricMonotoneSolitaryOnStrip (vorticityPrimitive ω) s h 0 :=
  grovesWahlen_smallAmplitude_solitary_proof hγ₀ hγ₁ hω hsc hcrit hε

/-- **Groves–Wahlén critical spatial center-manifold classification on the supercritical
flow-force Hamiltonian level** (M. D. Groves and E. Wahlén, *Physica D* 237 (2008), 1530–1538):
near an admissible critical speed $s_c$ ($I(s_c) = 1$) for $\omega \in C^1([0, 1])$, without
assuming decay at infinity a priori, every non-laminar small-amplitude classical solution on
$\overline{S}$ with wave flow force $\mathcal{S}(h) = \sigma(s; R(s))$ converges uniformly in
$C^1(\overline{S})$ to $H(\cdot; s)$ at infinity, and any two such solutions coincide up to a
horizontal translation on $\overline{S}$. -/
theorem grovesWahlen_critical_centerManifold {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    {ω : ℝ → ℝ} (hω : ContDiffOn ℝ 1 ω (Icc (0 : ℝ) 1)) {s_c : ℝ}
    (hsc : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s_c)
    (hcrit : laminarDispersionIntegral (vorticityPrimitive ω) s_c = 1) :
    ∃ δ_s ε₀ : ℝ, 0 < δ_s ∧ 0 < ε₀ ∧
      ∀ s ∈ Ioo s_c (s_c + δ_s), ∀ h₁ h₂ : ℝ → ℝ → ℝ,
        IsDubreilJacotinHeightSolution γ ω (laminarBernoulli (vorticityPrimitive ω) s) h₁ →
        IsDubreilJacotinHeightSolution γ ω (laminarBernoulli (vorticityPrimitive ω) s) h₂ →
        waveFlowForce ω (laminarBernoulli (vorticityPrimitive ω) s) h₁ =
          laminarAuxSigma (vorticityPrimitive ω) (laminarBernoulli (vorticityPrimitive ω) s) s →
        waveFlowForce ω (laminarBernoulli (vorticityPrimitive ω) s) h₂ =
          laminarAuxSigma (vorticityPrimitive ω) (laminarBernoulli (vorticityPrimitive ω) s) s →
        (∃ q : ℝ, ∃ p ∈ Icc (0 : ℝ) 1,
          h₁ q p ≠ laminarHeightProfile (vorticityPrimitive ω) s p) →
        (∃ q : ℝ, ∃ p ∈ Icc (0 : ℝ) 1,
          h₂ q p ≠ laminarHeightProfile (vorticityPrimitive ω) s p) →
        (∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1,
          |h₁ q p - laminarHeightProfile (vorticityPrimitive ω) s p| +
            |stripDerivQ h₁ q p| +
            |stripDerivP h₁ q p - laminarDerivProfile (vorticityPrimitive ω) s p| < ε₀) →
        (∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1,
          |h₂ q p - laminarHeightProfile (vorticityPrimitive ω) s p| +
            |stripDerivQ h₂ q p| +
            |stripDerivP h₂ q p - laminarDerivProfile (vorticityPrimitive ω) s p| < ε₀) →
        TendstoLaminarInStripAtInfty (vorticityPrimitive ω) s h₁ ∧
          TendstoLaminarInStripAtInfty (vorticityPrimitive ω) s h₂ ∧
          ∃ q₀ : ℝ, ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1, h₂ q p = horizShift q₀ h₁ q p := by
  have _ : (0 : ℝ) < 1 := hγ₀.trans hγ₁
  have hΩ : ContinuousOn (vorticityPrimitive ω) (Icc (0 : ℝ) 1) :=
    continuousOn_vorticityPrimitive_Icc hω.continuousOn
  obtain ⟨δ₁, mH, MH, m0Min, _, _, _, cg, _, hmH, hMH, hm0Min, _, _, _, hcg, hunif, hμ_small⟩ :=
    exists_nearCritical_uniform_bounds hΩ hsc hcrit
  obtain ⟨μ_orb, ε_orb, C_orb, hμorb_pos, _, hεorb_pos, _, hCorb_pos, horb⟩ :=
    critical_orbit_classification hmH hMH hm0Min hcg
  let B_A : ℝ := 4 / mH ^ 5
  have hBA : 0 < B_A := by positivity
  obtain ⟨μ_u, ε_u, hμu_pos, _, hεu_pos, _, huniq⟩ :=
    critical_crest_aligned_uniqueness hmH hMH hm0Min hcg hBA hCorb_pos
  obtain ⟨δ, hδ_mem, hμ_lt⟩ := hμ_small (min μ_orb μ_u) (lt_min hμorb_pos hμu_pos)
  refine ⟨δ, min ε_orb ε_u, hδ_mem.1, lt_min hεorb_pos hεu_pos, ?_⟩
  intro s hs h₁ h₂ hh₁ hh₂ hS₁ hS₂ hnon₁ hnon₂ hsmall₁ hsmall₂
  have hs_Icc : s ∈ Icc s_c (s_c + δ₁) :=
    ⟨hs.1.le, hs.2.le.trans (by linarith only [hδ_mem.2])⟩
  obtain ⟨hadm, hI_lo, hI_hi, hHp_b, hm0_lo, _, _, _, hcg1, hcg2⟩ := hunif s hs_Icc
  obtain ⟨hμ_pos, hμ_lt_min⟩ := hμ_lt s hs
  have hμ_orb : criticalExcess (vorticityPrimitive ω) s ≤ μ_orb :=
    hμ_lt_min.le.trans (min_le_left _ _)
  have hμ_u : criticalExcess (vorticityPrimitive ω) s ≤ μ_u :=
    hμ_lt_min.le.trans (min_le_right _ _)
  have hε_pos : 0 < min ε_orb ε_u := lt_min hεorb_pos hεu_pos
  obtain ⟨_, ⟨q₁, hP₁q, hcr₁⟩, hdec₁, hb₁⟩ :=
    horb hω.continuousOn hadm hI_lo hI_hi hHp_b hm0_lo hcg1 hcg2
      hμ_pos hμ_orb hε_pos (min_le_left _ _) hh₁ hS₁ hnon₁ hsmall₁
  obtain ⟨_, ⟨q₂, hP₂q, hcr₂⟩, hdec₂, hb₂⟩ :=
    horb hω.continuousOn hadm hI_lo hI_hi hHp_b hm0_lo hcg1 hcg2
      hμ_pos hμ_orb hε_pos (min_le_left _ _) hh₂ hS₂ hnon₂ hsmall₂
  have hβ_lo : mH ^ 5 ≤ criticalCubicCoeff (vorticityPrimitive ω) s :=
    (criticalCubicCoeff_bounds hΩ hadm hmH hI_lo hI_hi hHp_b).1
  have hA_scale :
      (4 / criticalCubicCoeff (vorticityPrimitive ω) s) *
        criticalExcess (vorticityPrimitive ω) s ≤
        B_A * criticalExcess (vorticityPrimitive ω) s :=
    mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 4) (pow_pos hmH 5) hβ_lo)
      hμ_pos.le
  have hsmall₁' : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1,
      |horizShift q₁ h₁ q p - laminarHeightProfile (vorticityPrimitive ω) s p| +
        |stripDerivQ (horizShift q₁ h₁) q p| +
        |stripDerivP (horizShift q₁ h₁) q p -
          laminarDerivProfile (vorticityPrimitive ω) s p| < min ε_orb ε_u := fun q p hp ↦ by
    simp only [horizShift_apply, stripDerivQ_horizShift, stripDerivP_horizShift]
    exact hsmall₁ (q + q₁) p hp
  have hsmall₂' : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1,
      |horizShift q₂ h₂ q p - laminarHeightProfile (vorticityPrimitive ω) s p| +
        |stripDerivQ (horizShift q₂ h₂) q p| +
        |stripDerivP (horizShift q₂ h₂) q p -
          laminarDerivProfile (vorticityPrimitive ω) s p| < min ε_orb ε_u := fun q p hp ↦ by
    simp only [horizShift_apply, stripDerivQ_horizShift, stripDerivP_horizShift]
    exact hsmall₂ (q + q₂) p hp
  have hS₁' : waveFlowForce ω (laminarBernoulli (vorticityPrimitive ω) s) (horizShift q₁ h₁) =
      laminarAuxSigma (vorticityPrimitive ω) (laminarBernoulli (vorticityPrimitive ω) s) s := by
    rw [hh₁.waveFlowForce_horizShift hω.continuousOn q₁]; exact hS₁
  have hS₂' : waveFlowForce ω (laminarBernoulli (vorticityPrimitive ω) s) (horizShift q₂ h₂) =
      laminarAuxSigma (vorticityPrimitive ω) (laminarBernoulli (vorticityPrimitive ω) s) s := by
    rw [hh₂.waveFlowForce_horizShift hω.continuousOn q₂]; exact hS₂
  have hEv₁_loc : ∀ q₀ : ℝ,
      (MeasureTheory.integral MeasureTheory.volume fun q : ℝ ↦
        expWeight (cg / 4) (q - q₀) *
          waveTransverseEnergy (vorticityPrimitive ω) s (horizShift q₁ h₁) q) ≤
        C_orb * criticalExcess (vorticityPrimitive ω) s ^ 4 := fun q₀ ↦ by
    have heq : (MeasureTheory.integral MeasureTheory.volume fun q : ℝ ↦
          expWeight (cg / 4) (q - q₀) *
            waveTransverseEnergy (vorticityPrimitive ω) s (horizShift q₁ h₁) q) =
        MeasureTheory.integral MeasureTheory.volume fun q : ℝ ↦
          expWeight (cg / 4) (q - (q₀ + q₁)) *
            waveTransverseEnergy (vorticityPrimitive ω) s h₁ q := by
      calc (MeasureTheory.integral MeasureTheory.volume fun q : ℝ ↦
            expWeight (cg / 4) (q - q₀) *
              waveTransverseEnergy (vorticityPrimitive ω) s (horizShift q₁ h₁) q)
          = MeasureTheory.integral MeasureTheory.volume fun q : ℝ ↦
              expWeight (cg / 4) ((q + q₁) - (q₀ + q₁)) *
                waveTransverseEnergy (vorticityPrimitive ω) s h₁ (q + q₁) := by
            congr 1; ext q
            rw [waveTransverseEnergy_horizShift, show q - q₀ = (q + q₁) - (q₀ + q₁) by ring]
        _ = MeasureTheory.integral MeasureTheory.volume fun q : ℝ ↦
              expWeight (cg / 4) (q - (q₀ + q₁)) *
                waveTransverseEnergy (vorticityPrimitive ω) s h₁ q :=
            MeasureTheory.integral_add_right_eq_self
              (fun t ↦ expWeight (cg / 4) (t - (q₀ + q₁)) *
                waveTransverseEnergy (vorticityPrimitive ω) s h₁ t) q₁
    rw [heq]; exact (hb₁ (q₀ + q₁)).2.2
  have hEv₂_loc : ∀ q₀ : ℝ,
      (MeasureTheory.integral MeasureTheory.volume fun q : ℝ ↦
        expWeight (cg / 4) (q - q₀) *
          waveTransverseEnergy (vorticityPrimitive ω) s (horizShift q₂ h₂) q) ≤
        C_orb * criticalExcess (vorticityPrimitive ω) s ^ 4 := fun q₀ ↦ by
    have heq : (MeasureTheory.integral MeasureTheory.volume fun q : ℝ ↦
          expWeight (cg / 4) (q - q₀) *
            waveTransverseEnergy (vorticityPrimitive ω) s (horizShift q₂ h₂) q) =
        MeasureTheory.integral MeasureTheory.volume fun q : ℝ ↦
          expWeight (cg / 4) (q - (q₀ + q₂)) *
            waveTransverseEnergy (vorticityPrimitive ω) s h₂ q := by
      calc (MeasureTheory.integral MeasureTheory.volume fun q : ℝ ↦
            expWeight (cg / 4) (q - q₀) *
              waveTransverseEnergy (vorticityPrimitive ω) s (horizShift q₂ h₂) q)
          = MeasureTheory.integral MeasureTheory.volume fun q : ℝ ↦
              expWeight (cg / 4) ((q + q₂) - (q₀ + q₂)) *
                waveTransverseEnergy (vorticityPrimitive ω) s h₂ (q + q₂) := by
            congr 1; ext q
            rw [waveTransverseEnergy_horizShift, show q - q₀ = (q + q₂) - (q₀ + q₂) by ring]
        _ = MeasureTheory.integral MeasureTheory.volume fun q : ℝ ↦
              expWeight (cg / 4) (q - (q₀ + q₂)) *
                waveTransverseEnergy (vorticityPrimitive ω) s h₂ q :=
            MeasureTheory.integral_add_right_eq_self
              (fun t ↦ expWeight (cg / 4) (t - (q₀ + q₂)) *
                waveTransverseEnergy (vorticityPrimitive ω) s h₂ t) q₂
    rw [heq]; exact (hb₂ (q₀ + q₂)).2.2
  have heq := huniq hω.continuousOn hadm hI_lo hI_hi hHp_b hm0_lo hcg1 hcg2
    hμ_pos hμ_u hε_pos (min_le_right _ _)
    (hh₁.horizShift q₁) (hh₂.horizShift q₂) hS₁' hS₂' hsmall₁' hsmall₂'
    (by rw [waveMomentum_horizShift, zero_add]; exact hP₁q)
    (by rw [waveMomentum_horizShift, zero_add]; exact hP₂q)
    (by rw [waveAmp_horizShift, zero_add]; exact hcr₁)
    (by rw [waveAmp_horizShift, zero_add]; exact hcr₂)
    (fun q ↦ by rw [waveAmp_horizShift]; exact (hb₁ (q + q₁)).1.trans hA_scale)
    (fun q ↦ by rw [waveAmp_horizShift]; exact (hb₂ (q + q₂)).1.trans hA_scale)
    (fun q ↦ by rw [waveMomentum_horizShift]; exact (hb₁ (q + q₁)).2.1)
    (fun q ↦ by rw [waveMomentum_horizShift]; exact (hb₂ (q + q₂)).2.1)
    hEv₁_loc hEv₂_loc
  refine ⟨hdec₁, hdec₂, q₁ - q₂, fun q p hp ↦ ?_⟩
  have hq := heq (q - q₂) p hp
  simp only [horizShift_apply] at hq ⊢
  have h1 : q - q₂ + q₂ = q := by ring
  have h2 : q - q₂ + q₁ = q + (q₁ - q₂) := by ring
  rw [h1, h2] at hq
  exact hq

end CanonicalPillars

/-! ### Unconditional `@[megatheorem_corollary]` consequences -/

section Corollaries

/-- Supercritical flow-force identity $\mathcal{S}(h) = \sigma(s; r)$ from one-sided free-surface
convergence $h(q, 1) \to d(s)$ as $q \to +\infty$. -/
theorem waveFlowForce_eq_laminarAuxSigma_of_surface_tendsto {γ : ℝ} {ω : ℝ → ℝ}
    (hω : IsStripHolderVorticity γ ω) {r s : ℝ}
    (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s)
    (hdisp : laminarDispersionIntegral (vorticityPrimitive ω) s < 1)
    (hbern : laminarBernoulli (vorticityPrimitive ω) s = r)
    {h : ℝ → ℝ → ℝ} (hh : IsDubreilJacotinHeightSolution γ ω r h)
    (htop_lim : Tendsto (fun q ↦ h q 1) atTop (𝓝 (laminarDepth (vorticityPrimitive ω) s))) :
    waveFlowForce ω r h = laminarAuxSigma (vorticityPrimitive ω) r s := by
  obtain ⟨_, _, _, _, _, hexp, _⟩ := hur_solitary_strip_asymptotics hω hs hdisp hbern hh htop_lim
  have hΩ := continuousOn_vorticityPrimitive_Icc hω.continuousOn
  exact waveFlowForce_eq_laminarAuxSigma_of_c1_tendsto_atTop hω.continuousOn hs hh
    (hexp.tendsto_laminar_atTop hΩ hs (hh.memStripC2Holder.contDiffOn.of_le one_le_two))

/-- Specialization of `waveFlowForce_eq_laminarAuxSigma_of_surface_tendsto` to a conjugate laminar
triple $(s_-, s_c, s_+)$, yielding $\mathcal{S}(h) = \sigma(s_+; r)$. -/
theorem waveFlowForce_eq_supercritical_of_conjugate_triple {γ : ℝ} {ω : ℝ → ℝ}
    (hω : IsStripHolderVorticity γ ω) {r sMinus sCrit sPlus : ℝ}
    (hc : IsConjugateLaminarTriple (vorticityPrimitive ω) r sMinus sCrit sPlus)
    {h : ℝ → ℝ → ℝ} (hh : IsDubreilJacotinHeightSolution γ ω r h)
    (htop_lim : Tendsto (fun q ↦ h q 1) atTop (𝓝 (laminarDepth (vorticityPrimitive ω) sPlus))) :
    waveFlowForce ω r h = laminarAuxSigma (vorticityPrimitive ω) r sPlus :=
  waveFlowForce_eq_laminarAuxSigma_of_surface_tendsto hω hc.admissible_sPlus
    (hc.dispersion_sPlus_lt_one (continuousOn_vorticityPrimitive_Icc hω.continuousOn))
    hc.2.2.2.2.2 hh htop_lim

/-- Strict supercritical-vs-subcritical flow-force gap $\mathcal{S}(h) < \sigma(s_-; r)$ for any
classical Dubreil–Jacotin solution asymptotic to the supercritical stream $s_+$ of a conjugate
laminar triple $(s_-, s_c, s_+)$. -/
theorem waveFlowForce_lt_subcritical_of_conjugate_triple {γ : ℝ} {ω : ℝ → ℝ}
    (hω : IsStripHolderVorticity γ ω) {r sMinus sCrit sPlus : ℝ}
    (hc : IsConjugateLaminarTriple (vorticityPrimitive ω) r sMinus sCrit sPlus)
    {h : ℝ → ℝ → ℝ} (hh : IsDubreilJacotinHeightSolution γ ω r h)
    (htop_lim : Tendsto (fun q ↦ h q 1) atTop (𝓝 (laminarDepth (vorticityPrimitive ω) sPlus))) :
    waveFlowForce ω r h < laminarAuxSigma (vorticityPrimitive ω) r sMinus := by
  rw [waveFlowForce_eq_supercritical_of_conjugate_triple hω hc hh htop_lim]
  exact hc.laminarAuxSigma_sPlus_lt_sMinus (continuousOn_vorticityPrimitive_Icc hω.continuousOn)

/-- Two-sided surface-to-strip decay upgrade: free-surface convergence $h(q, 1) \to d(s)$ as
$q \to \pm\infty$ upgrades to uniform $C^1(\overline{S})$ convergence
`TendstoLaminarInStripAtInfty`. -/
theorem tendstoLaminarInStripAtInfty_of_surface_tendsto {γ : ℝ} {ω : ℝ → ℝ}
    (hω : IsStripHolderVorticity γ ω) {r s : ℝ}
    (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s)
    (hdisp : laminarDispersionIntegral (vorticityPrimitive ω) s < 1)
    (hbern : laminarBernoulli (vorticityPrimitive ω) s = r)
    {h : ℝ → ℝ → ℝ} (hh : IsDubreilJacotinHeightSolution γ ω r h)
    (htop_pos : Tendsto (fun q ↦ h q 1) atTop (𝓝 (laminarDepth (vorticityPrimitive ω) s)))
    (htop_neg : Tendsto (fun q ↦ h q 1) atBot (𝓝 (laminarDepth (vorticityPrimitive ω) s))) :
    TendstoLaminarInStripAtInfty (vorticityPrimitive ω) s h := by
  have hΩ := continuousOn_vorticityPrimitive_Icc hω.continuousOn
  have hh_c1 := hh.memStripC2Holder.contDiffOn.of_le one_le_two
  obtain ⟨_, _, _, _, _, hexp_pos, _⟩ :=
    hur_solitary_strip_asymptotics hω hs hdisp hbern hh htop_pos
  have hh_ref := hh.horizReflect
  obtain ⟨_, _, _, _, _, hexp_neg, _⟩ :=
    hur_solitary_strip_asymptotics hω hs hdisp hbern hh_ref (htop_neg.comp tendsto_neg_atTop_atBot)
  intro ε hε
  obtain ⟨Q₁, hQ₁⟩ := hexp_pos.tendsto_laminar_atTop hΩ hs hh_c1 ε hε
  obtain ⟨Q₂, hQ₂⟩ :=
    hexp_neg.tendsto_laminar_atTop hΩ hs
      (hh_ref.memStripC2Holder.contDiffOn.of_le one_le_two) ε hε
  refine ⟨max (max Q₁ Q₂) 0, fun q hq p hp ↦ ?_⟩
  have hQ₁_le : Q₁ ≤ |q| := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hq
  have hQ₂_le : Q₂ ≤ |q| := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hq
  rcases le_or_gt 0 q with hq_nn | hq_lt
  · rw [abs_of_nonneg hq_nn] at hQ₁_le; exact hQ₁ q hQ₁_le p hp
  · rw [abs_of_neg hq_lt] at hQ₂_le
    obtain ⟨b1, b2, b3⟩ := hQ₂ (-q) hQ₂_le p hp
    simpa only [horizReflect_apply, stripDerivQ_horizReflect, stripDerivP_horizReflect,
      neg_neg, abs_neg] using And.intro b1 (And.intro b2 b3)

/-- Quantitative Lokharu linear-exponential lower bound
$\Phi^{(s)}(q, p) \ge A p e^{-2 \lambda_1 q}$ on `flowForceFlux` for any non-laminar supercritical
classical solution satisfying $h(q, 1) \to d(s)$ as $q \to +\infty$. -/
theorem exists_flowForceFlux_lower_bound_of_surface_tendsto {γ : ℝ} {ω : ℝ → ℝ}
    (hω : IsStripHolderVorticity γ ω) {r s : ℝ}
    (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s)
    (hdisp : laminarDispersionIntegral (vorticityPrimitive ω) s < 1)
    (hbern : laminarBernoulli (vorticityPrimitive ω) s = r)
    {h : ℝ → ℝ → ℝ} (hh : IsDubreilJacotinHeightSolution γ ω r h)
    (hnonlam : ∃ q : ℝ, ∃ p ∈ Icc (0 : ℝ) 1,
      h q p ≠ laminarHeightProfile (vorticityPrimitive ω) s p)
    (htop_lim : Tendsto (fun q ↦ h q 1) atTop (𝓝 (laminarDepth (vorticityPrimitive ω) s))) :
    ∃ (lam : ℝ) (φ : ℝ → ℝ) (a lam' : ℝ) (rem : ℝ → ℝ → ℝ) (A qStar : ℝ),
      IsSolitaryAsymptoticExpansion (vorticityPrimitive ω) s h lam φ a lam' rem ∧
      a ≠ 0 ∧ 0 < A ∧ ∀ q ≥ qStar, ∀ p ∈ Icc (0 : ℝ) 1,
        A * p * Real.exp (-2 * lam * q) ≤
          flowForceFlux (vorticityPrimitive ω) (stripDerivQ h)
            (fun q' p' ↦ stripDerivP h q' p' - laminarDerivProfile (vorticityPrimitive ω) s p')
            (stripDerivP h) s q p := by
  obtain ⟨lam, φ, a, lam', rem, hexp, hamp_imp⟩ :=
    hur_solitary_strip_asymptotics hω hs hdisp hbern hh htop_lim
  have hamp : a ≠ 0 := hamp_imp hnonlam
  obtain ⟨A, qStar, hA, hflux⟩ := hexp.exists_flowForceFlux_lower_bound hω.continuousOn hs hh hamp
  exact ⟨lam, φ, a, lam', rem, A, qStar, hexp, hamp, hA, hflux⟩

/-- Existence of a unique symmetry crest coordinate $q_0 \in \mathbb{R}$ making a non-laminar
supercritical classical solution with two-sided free-surface decay $h(q, 1) \to d(s)$ a symmetric
monotone solitary wave of elevation. -/
theorem existsUnique_crest_of_surface_tendsto {γ : ℝ} {ω : ℝ → ℝ}
    (hω : IsStripHolderVorticity γ ω) {r s : ℝ}
    (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s)
    (hdisp : laminarDispersionIntegral (vorticityPrimitive ω) s < 1)
    (hbern : laminarBernoulli (vorticityPrimitive ω) s = r)
    {h : ℝ → ℝ → ℝ} (hh : IsDubreilJacotinHeightSolution γ ω r h)
    (hnonlam : ∃ q : ℝ, ∃ p ∈ Icc (0 : ℝ) 1,
      h q p ≠ laminarHeightProfile (vorticityPrimitive ω) s p)
    (htop_pos : Tendsto (fun q ↦ h q 1) atTop (𝓝 (laminarDepth (vorticityPrimitive ω) s)))
    (htop_neg : Tendsto (fun q ↦ h q 1) atBot (𝓝 (laminarDepth (vorticityPrimitive ω) s))) :
    ∃! q₀ : ℝ, IsSymmetricMonotoneSolitaryOnStrip (vorticityPrimitive ω) s h q₀ := by
  have hstrip := tendstoLaminarInStripAtInfty_of_surface_tendsto hω hs hdisp hbern hh
    htop_pos htop_neg
  obtain ⟨q₀, hsym⟩ := hur_moving_plane_symmetry hω hs hdisp hbern hh hnonlam hstrip
  have hh_c1 := hh.memStripC2Holder.contDiffOn.of_le one_le_two
  exact ⟨q₀, hsym, fun q₁ hsym₁ ↦ (hsym.crest_unique hsym₁ hh_c1).symm⟩

/-- Strict positive elevation $h(q, p) > H(p; s)$ across $\mathbb{R} \times (0, 1]$ for every
non-laminar supercritical classical solution with two-sided free-surface decay
$h(q, 1) \to d(s)$. -/
theorem gt_laminarHeightProfile_of_surface_tendsto {γ : ℝ} {ω : ℝ → ℝ}
    (hω : IsStripHolderVorticity γ ω) {r s : ℝ}
    (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s)
    (hdisp : laminarDispersionIntegral (vorticityPrimitive ω) s < 1)
    (hbern : laminarBernoulli (vorticityPrimitive ω) s = r)
    {h : ℝ → ℝ → ℝ} (hh : IsDubreilJacotinHeightSolution γ ω r h)
    (hnonlam : ∃ q : ℝ, ∃ p ∈ Icc (0 : ℝ) 1,
      h q p ≠ laminarHeightProfile (vorticityPrimitive ω) s p)
    (htop_pos : Tendsto (fun q ↦ h q 1) atTop (𝓝 (laminarDepth (vorticityPrimitive ω) s)))
    (htop_neg : Tendsto (fun q ↦ h q 1) atBot (𝓝 (laminarDepth (vorticityPrimitive ω) s)))
    (q : ℝ) {p : ℝ} (hp : p ∈ Ioc (0 : ℝ) 1) :
    laminarHeightProfile (vorticityPrimitive ω) s p < h q p := by
  obtain ⟨_, hsym, _⟩ :=
    existsUnique_crest_of_surface_tendsto hω hs hdisp hbern hh hnonlam htop_pos htop_neg
  exact hsym.2.1 q p hp

/-- Sharp free-surface extrema $\sup_{q \in \mathbb{R}} h(q, 1) = h(q_0, 1)$ and
$\inf_{q \in \mathbb{R}} h(q, 1) = d(s)$ at the unique crest $q_0$ of a non-laminar supercritical
classical solution with two-sided free-surface decay. -/
theorem surface_sSup_and_sInf_of_surface_tendsto {γ : ℝ} {ω : ℝ → ℝ}
    (hω : IsStripHolderVorticity γ ω) {r s : ℝ}
    (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s)
    (hdisp : laminarDispersionIntegral (vorticityPrimitive ω) s < 1)
    (hbern : laminarBernoulli (vorticityPrimitive ω) s = r)
    {h : ℝ → ℝ → ℝ} (hh : IsDubreilJacotinHeightSolution γ ω r h)
    (hnonlam : ∃ q : ℝ, ∃ p ∈ Icc (0 : ℝ) 1,
      h q p ≠ laminarHeightProfile (vorticityPrimitive ω) s p)
    (htop_pos : Tendsto (fun q ↦ h q 1) atTop (𝓝 (laminarDepth (vorticityPrimitive ω) s)))
    (htop_neg : Tendsto (fun q ↦ h q 1) atBot (𝓝 (laminarDepth (vorticityPrimitive ω) s))) :
    ∃ q₀ : ℝ, IsSymmetricMonotoneSolitaryOnStrip (vorticityPrimitive ω) s h q₀ ∧
      sSup (range fun q ↦ h q 1) = h q₀ 1 ∧
      sInf (range fun q ↦ h q 1) = laminarDepth (vorticityPrimitive ω) s := by
  obtain ⟨q₀, hsym, _⟩ :=
    existsUnique_crest_of_surface_tendsto hω hs hdisp hbern hh hnonlam htop_pos htop_neg
  exact ⟨q₀, hsym, hsym.surface_sSup_eq (hh.memStripC2Holder.contDiffOn.of_le one_le_two),
    hsym.surface_sInf_eq htop_pos⟩

/-- Existence of a solitary asymptotic expansion with strictly positive leading exponential
amplitude $0 < a$ for any non-laminar supercritical classical solution with two-sided free-surface
decay $h(q, 1) \to d(s)$. -/
theorem exists_pos_amp_expansion_of_surface_tendsto {γ : ℝ} {ω : ℝ → ℝ}
    (hω : IsStripHolderVorticity γ ω) {r s : ℝ}
    (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s)
    (hdisp : laminarDispersionIntegral (vorticityPrimitive ω) s < 1)
    (hbern : laminarBernoulli (vorticityPrimitive ω) s = r)
    {h : ℝ → ℝ → ℝ} (hh : IsDubreilJacotinHeightSolution γ ω r h)
    (hnonlam : ∃ q : ℝ, ∃ p ∈ Icc (0 : ℝ) 1,
      h q p ≠ laminarHeightProfile (vorticityPrimitive ω) s p)
    (htop_pos : Tendsto (fun q ↦ h q 1) atTop (𝓝 (laminarDepth (vorticityPrimitive ω) s)))
    (htop_neg : Tendsto (fun q ↦ h q 1) atBot (𝓝 (laminarDepth (vorticityPrimitive ω) s))) :
    ∃ (lam : ℝ) (φ : ℝ → ℝ) (a lam' : ℝ) (rem : ℝ → ℝ → ℝ),
      IsSolitaryAsymptoticExpansion (vorticityPrimitive ω) s h lam φ a lam' rem ∧ 0 < a := by
  obtain ⟨_, hsym, _⟩ :=
    existsUnique_crest_of_surface_tendsto hω hs hdisp hbern hh hnonlam htop_pos htop_neg
  obtain ⟨lam, φ, a, lam', rem, hexp, hamp_imp⟩ :=
    hur_solitary_strip_asymptotics hω hs hdisp hbern hh htop_pos
  refine ⟨lam, φ, a, lam', rem, hexp,
    hexp.amp_pos_of_surface_ge (Eventually.of_forall fun q ↦ ?_) (hamp_imp hnonlam)⟩
  simpa only [laminarHeightProfile_one] using (hsym.2.1 q 1 ⟨zero_lt_one, le_rfl⟩).le

/-- Single-wave center-manifold solitary decay: near a critical speed $s_c$ ($I(s_c) = 1$), every
non-laminar small-amplitude classical solution on $\overline{S}$ with supercritical flow force
$\mathcal{S}(h) = \sigma(s; R(s))$ converges uniformly in $C^1(\overline{S})$ to $H(\cdot; s)$ at
infinity. -/
theorem tendstoLaminarInStripAtInfty_of_smallAmplitude_flowForce {γ : ℝ} (hγ₀ : 0 < γ)
    (hγ₁ : γ < 1) {ω : ℝ → ℝ} (hω : ContDiffOn ℝ 1 ω (Icc (0 : ℝ) 1)) {s_c : ℝ}
    (hsc : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s_c)
    (hcrit : laminarDispersionIntegral (vorticityPrimitive ω) s_c = 1) :
    ∃ δ_s ε₀ : ℝ, 0 < δ_s ∧ 0 < ε₀ ∧ ∀ s ∈ Ioo s_c (s_c + δ_s), ∀ h : ℝ → ℝ → ℝ,
      IsDubreilJacotinHeightSolution γ ω (laminarBernoulli (vorticityPrimitive ω) s) h →
      waveFlowForce ω (laminarBernoulli (vorticityPrimitive ω) s) h =
        laminarAuxSigma (vorticityPrimitive ω) (laminarBernoulli (vorticityPrimitive ω) s) s →
      (∃ q : ℝ, ∃ p ∈ Icc (0 : ℝ) 1,
        h q p ≠ laminarHeightProfile (vorticityPrimitive ω) s p) →
      (∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1,
        |h q p - laminarHeightProfile (vorticityPrimitive ω) s p| +
          |stripDerivQ h q p| +
          |stripDerivP h q p - laminarDerivProfile (vorticityPrimitive ω) s p| < ε₀) →
      TendstoLaminarInStripAtInfty (vorticityPrimitive ω) s h := by
  obtain ⟨δ_s, ε₀, hδ, hε, hcm⟩ := grovesWahlen_critical_centerManifold hγ₀ hγ₁ hω hsc hcrit
  exact ⟨δ_s, ε₀, hδ, hε, fun s hs h hh hS hnon hsmall ↦
    (hcm s hs h h hh hh hS hS hnon hnon hsmall hsmall).1⟩

/-- Combined near-critical small-amplitude solitary-wave existence, supercritical flow-force
identity $\mathcal{S}(h_*) = \sigma(s; R(s))$, and horizontal-translation classification of all
small-amplitude non-laminar solutions on the supercritical flow-force Hamiltonian level. -/
theorem exists_solitary_and_shift_eq_near_critical {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    {ω : ℝ → ℝ} (hω : ContDiffOn ℝ 1 ω (Icc (0 : ℝ) 1)) {s_c : ℝ}
    (hsc : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s_c)
    (hcrit : laminarDispersionIntegral (vorticityPrimitive ω) s_c = 1) :
    ∃ δ_s ε₀ : ℝ, 0 < δ_s ∧ 0 < ε₀ ∧ ∀ s ∈ Ioo s_c (s_c + δ_s),
      ∃ hStar : ℝ → ℝ → ℝ,
        IsDubreilJacotinHeightSolution γ ω (laminarBernoulli (vorticityPrimitive ω) s) hStar ∧
        (∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1,
          |hStar q p - laminarHeightProfile (vorticityPrimitive ω) s p| +
            |stripDerivQ hStar q p| +
            |stripDerivP hStar q p - laminarDerivProfile (vorticityPrimitive ω) s p| < ε₀) ∧
        TendstoLaminarInStripAtInfty (vorticityPrimitive ω) s hStar ∧
        IsSymmetricMonotoneSolitaryOnStrip (vorticityPrimitive ω) s hStar 0 ∧
        waveFlowForce ω (laminarBernoulli (vorticityPrimitive ω) s) hStar =
          laminarAuxSigma (vorticityPrimitive ω) (laminarBernoulli (vorticityPrimitive ω) s) s ∧
        ∀ h : ℝ → ℝ → ℝ,
          IsDubreilJacotinHeightSolution γ ω (laminarBernoulli (vorticityPrimitive ω) s) h →
          waveFlowForce ω (laminarBernoulli (vorticityPrimitive ω) s) h =
            laminarAuxSigma (vorticityPrimitive ω) (laminarBernoulli (vorticityPrimitive ω) s) s →
          (∃ q : ℝ, ∃ p ∈ Icc (0 : ℝ) 1,
            h q p ≠ laminarHeightProfile (vorticityPrimitive ω) s p) →
          (∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1,
            |h q p - laminarHeightProfile (vorticityPrimitive ω) s p| +
              |stripDerivQ h q p| +
              |stripDerivP h q p - laminarDerivProfile (vorticityPrimitive ω) s p| < ε₀) →
          TendstoLaminarInStripAtInfty (vorticityPrimitive ω) s h ∧
            ∃ q₀ : ℝ, ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1, h q p = horizShift q₀ hStar q p := by
  obtain ⟨δ₂, ε₀, hδ₂, hε₀, huniq⟩ := grovesWahlen_critical_centerManifold hγ₀ hγ₁ hω hsc hcrit
  obtain ⟨δ₁, hδ₁, hex⟩ := grovesWahlen_smallAmplitude_solitary hγ₀ hγ₁ hω hsc hcrit hε₀
  refine ⟨min δ₁ δ₂, ε₀, lt_min hδ₁ hδ₂, hε₀, fun s hs ↦ ?_⟩
  obtain ⟨hStar, hhStar, hsmallStar, htendStar, hsymStar⟩ :=
    hex s ⟨hs.1, hs.2.trans_le (add_le_add_right (min_le_left _ _) _)⟩
  have hs_adm : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s := hsc.of_le hs.1.le
  have hS_star : waveFlowForce ω (laminarBernoulli (vorticityPrimitive ω) s) hStar =
      laminarAuxSigma (vorticityPrimitive ω) (laminarBernoulli (vorticityPrimitive ω) s) s :=
    waveFlowForce_eq_laminarAuxSigma_of_c1_tendsto_atTop hω.continuousOn hs_adm hhStar
      fun ε hε ↦ let ⟨Q, hQ⟩ := htendStar ε hε; ⟨Q, fun q hq ↦ hQ q (le_trans hq (le_abs_self q))⟩
  have hnon_star : ∃ q : ℝ, ∃ p ∈ Icc (0 : ℝ) 1,
      hStar q p ≠ laminarHeightProfile (vorticityPrimitive ω) s p :=
    ⟨0, 1, right_mem_Icc.mpr zero_le_one, (hsymStar.2.1 0 1 ⟨zero_lt_one, le_rfl⟩).ne'⟩
  refine ⟨hStar, hhStar, hsmallStar, htendStar, hsymStar, hS_star, fun h hh hS hnon hsmall ↦ ?_⟩
  obtain ⟨_, htend_h, q₀, hshift⟩ := huniq s
    ⟨hs.1, hs.2.trans_le (add_le_add_right (min_le_right _ _) _)⟩
    hStar h hhStar hh hS_star hS hnon_star hnon hsmallStar hsmall
  exact ⟨htend_h, q₀, hshift⟩

end Corollaries

end WaterWave

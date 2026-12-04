module

public import PaperLib.Analysis.PassiveScalarTransport.Stampacchia

import PaperLib.Analysis.PDE.PassiveScalarTransport.AnomalousDissipation

/-!
# The Drivas–Elgindi–Iyer–Jeong Anomalous Dissipation Theorem and Corollaries

Universal passive-scalar anomalous dissipation on the $d$-dimensional unit flat torus
$\mathbb{T}^d = (\mathbb{R}/\mathbb{Z})^d$ (`UnitAddTorus (Fin d)`) for $d \ge 2$ and spatial
Hölder exponents $\alpha \in [0, 1)$, following Drivas, Elgindi, Iyer, and Jeong (2022), proved
unconditionally under standard Lean axioms together with mean-zero, arbitrary-horizon, and
time-reversed vanishing-viscosity weak-$L^2$ transport corollaries.

## Main declarations

- `UnitAddTorus.drivas_elgindi_iyer_jeong_anomalousDissipation`: Drivas–Elgindi–Iyer–Jeong
  universal anomalous dissipation on $[0, T / 2]$ for every almost everywhere non-constant
  $\theta_0 \in H^2(\mathbb{T}^d)$ ($d \ge 2$, $\alpha \in [0, 1)$, $T > 0$) via an admissible
  half-interval velocity `uStar` and its time-reversed extension `timeReversedVelocity T uStar` on
  $[0, T]$.
- `UnitAddTorus.exists_anomalousDissipation_of_memH2_of_isMeanZero`: mean-zero specialization for
  $\theta_0 \in H^2(\mathbb{T}^d)$ satisfying `IsMeanZero θ₀` and `¬ (θ₀ =ᵐ[volume] 0)`.
- `UnitAddTorus.exists_arbitraryHorizon_anomalousDissipation_of_memH2`: arbitrary-horizon anomalous
  dissipation on $[0, T_0]$ ($T_0 > 0$) by instantiating the theorem at horizon $T = 2 T_0$.
- `UnitAddTorus.exists_timeReversed_vanishingViscosity_weakL2_limit_of_memH2`: existence of a
  strictly decreasing vanishing-viscosity sequence $\kappa_n \to 0^+$ and a
  weak-$L^2((0, T] \times \mathbb{T}^d)$ limit $\theta$ solving the weak transport equation for
  `timeReversedVelocity T uStar` with quantitative second-half $L^2$ energy depletion
  $\int_{T/2}^T \|\theta(t)\|_{L^2}^2 \, dt \le \frac{T}{2} (\|\theta_0\|_{L^2}^2 - 2 c)$.
-/

public section

open MeasureTheory Filter
open scoped NNReal Topology

namespace UnitAddTorus

/-- **Drivas–Elgindi–Iyer–Jeong universal anomalous dissipation theorem**
(Drivas–Elgindi–Iyer–Jeong 2022, *Arch. Ration. Mech. Anal.* **243**(3), 1151–1180, Theorems 1 and
3 and Remark 3.1; `\label{thm:pst-deij-anomalous-dissipation}`): in spatial dimension $d \ge 2$,
for every Hölder exponent $\alpha \in [0, 1)$, horizon $T > 0$, and initial datum
$\theta_0 \in H^2(\mathbb{T}^d)$ that is not almost everywhere equal to any real constant, there
exist an admissible half-interval velocity field `uStar` on $[0, T / 2)$ of spatial Hölder exponent
$\alpha$, a family `θFam` of weak energy advection-diffusion solutions on
$[0, T] \times \mathbb{T}^d$ for `timeReversedVelocity T uStar` with initial datum `θ₀`, and a
constant $c > 0$ such that `θFam` exhibits anomalous dissipation on $[0, T / 2]$ with constant
`c`. -/
theorem drivas_elgindi_iyer_jeong_anomalousDissipation {d : ℕ} (hd : 2 ≤ d)
    {α : ℝ≥0} (hα : α < 1) {T : ℝ} (hT : 0 < T) {θ₀ : UnitAddTorus (Fin d) → ℝ}
    (hθ₀ : MemH2 θ₀) (hnonconst : ∀ b : ℝ, ¬ (θ₀ =ᵐ[volume] fun _ ↦ b)) :
    ∃ (uStar : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ)
      (θFam : ℝ → ℝ → UnitAddTorus (Fin d) → ℝ) (c : ℝ),
      IsAdmissibleHalfTimeVelocity T α uStar ∧
      (∀ κ > 0, IsWeakEnergyAdvectionDiffusionSolution T κ
        (timeReversedVelocity T uStar) θ₀ (θFam κ)) ∧
      HasAnomalousDissipation (T / 2) c θFam := by
  obtain ⟨uStar, c, θFam, huStar, hsol, hano⟩ :=
    PaperLib.PassiveScalarTransport.drivas_elgindi_iyer_jeong_anomalousDissipation
      hd hα hT hθ₀.1 hnonconst
  exact ⟨uStar, θFam, c, huStar, hsol, hano⟩

/-- Mean-zero specialization of Drivas–Elgindi–Iyer–Jeong anomalous dissipation
(`\label{cor:pst-deij-corollaries}`(1)): for $d \ge 2$, $\alpha \in [0, 1)$, $T > 0$, and every
mean-zero $\theta_0 \in H^2(\mathbb{T}^d)$ that is not almost everywhere zero, there exist an
admissible half-interval velocity `uStar`, weak energy advection-diffusion solutions `θFam` for
`timeReversedVelocity T uStar`, and $c > 0$ exhibiting anomalous dissipation on $[0, T / 2]$. -/
theorem exists_anomalousDissipation_of_memH2_of_isMeanZero {d : ℕ} (hd : 2 ≤ d)
    {α : ℝ≥0} (hα : α < 1) {T : ℝ} (hT : 0 < T) {θ₀ : UnitAddTorus (Fin d) → ℝ}
    (hθ₀ : MemH2 θ₀) (hmean : IsMeanZero θ₀) (hne : ¬ (θ₀ =ᵐ[volume] 0)) :
    ∃ (uStar : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ)
      (θFam : ℝ → ℝ → UnitAddTorus (Fin d) → ℝ) (c : ℝ),
      IsAdmissibleHalfTimeVelocity T α uStar ∧
      (∀ κ > 0, IsWeakEnergyAdvectionDiffusionSolution T κ
        (timeReversedVelocity T uStar) θ₀ (θFam κ)) ∧
      HasAnomalousDissipation (T / 2) c θFam :=
  drivas_elgindi_iyer_jeong_anomalousDissipation hd hα hT hθ₀
    (not_ae_eq_const_of_isMeanZero_of_not_ae_zero hmean hne)

/-- Arbitrary-horizon anomalous dissipation (`\label{cor:pst-deij-corollaries}`(2)): for $d \ge 2$,
$\alpha \in [0, 1)$, $T_0 > 0$, and every almost-everywhere non-constant
$\theta_0 \in H^2(\mathbb{T}^d)$, applying Drivas–Elgindi–Iyer–Jeong at horizon $2 T_0 > 0$ yields
an admissible velocity `uStar` on $[0, T_0)$, weak energy advection-diffusion solutions `θFam` on
$[0, 2 T_0] \times \mathbb{T}^d$ for `timeReversedVelocity (2 * T₀) uStar`, and $c > 0$ such that
`HasAnomalousDissipation T₀ c θFam`. -/
theorem exists_arbitraryHorizon_anomalousDissipation_of_memH2 {d : ℕ} (hd : 2 ≤ d)
    {α : ℝ≥0} (hα : α < 1) {T₀ : ℝ} (hT₀ : 0 < T₀) {θ₀ : UnitAddTorus (Fin d) → ℝ}
    (hθ₀ : MemH2 θ₀) (hnonconst : ∀ b : ℝ, ¬ (θ₀ =ᵐ[volume] fun _ ↦ b)) :
    ∃ (uStar : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ)
      (θFam : ℝ → ℝ → UnitAddTorus (Fin d) → ℝ) (c : ℝ),
      IsAdmissibleHalfTimeVelocity (2 * T₀) α uStar ∧
      (∀ κ > 0, IsWeakEnergyAdvectionDiffusionSolution (2 * T₀) κ
        (timeReversedVelocity (2 * T₀) uStar) θ₀ (θFam κ)) ∧
      HasAnomalousDissipation T₀ c θFam := by
  obtain ⟨uStar, θFam, c, huStar, hsol, hano⟩ :=
    drivas_elgindi_iyer_jeong_anomalousDissipation hd hα (mul_pos two_pos hT₀) hθ₀ hnonconst
  rw [mul_div_cancel_left₀ T₀ two_ne_zero] at hano
  exact ⟨uStar, θFam, c, huStar, hsol, hano⟩

/-- Time-reversed vanishing-viscosity weak-$L^2$ transport limit and quantitative second-half energy
depletion (`\label{cor:pst-deij-corollaries}`(3)): for $d \ge 2$, $\alpha \in [0, 1)$, $T > 0$, and
every mean-zero $\theta_0 \in H^2(\mathbb{T}^d)$ that is not almost everywhere zero, there exist an
admissible half-interval velocity `uStar`, weak energy advection-diffusion solutions `θFam` for
`timeReversedVelocity T uStar` exhibiting anomalous dissipation on $[0, T / 2]$ with constant
$c \in (0, \|\theta_0\|_{L^2}^2 / 2]$, a strictly decreasing sequence $\kappa_n \to 0^+$, and a
weak-$L^2((0, T] \times \mathbb{T}^d)$ limit $\theta$ solving the weak transport equation with
initial datum $\theta_0$ and satisfying
$\int_{T/2}^T \|\theta(t)\|_{L^2}^2 \, dt \le \frac{T}{2} (\|\theta_0\|_{L^2}^2 - 2 c)$. -/
theorem exists_timeReversed_vanishingViscosity_weakL2_limit_of_memH2 {d : ℕ} (hd : 2 ≤ d)
    {α : ℝ≥0} (hα : α < 1) {T : ℝ} (hT : 0 < T) {θ₀ : UnitAddTorus (Fin d) → ℝ}
    (hθ₀ : MemH2 θ₀) (hmean : IsMeanZero θ₀) (hne : ¬ (θ₀ =ᵐ[volume] 0)) :
    ∃ (uStar : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ)
      (θFam : ℝ → ℝ → UnitAddTorus (Fin d) → ℝ) (c : ℝ)
      (κSeq : ℕ → ℝ) (θ : ℝ → UnitAddTorus (Fin d) → ℝ),
      IsAdmissibleHalfTimeVelocity T α uStar ∧
      IsAdmissibleSingularVelocity (T / 2) T α (timeReversedVelocity T uStar) ∧
      (∀ κ > 0, IsWeakEnergyAdvectionDiffusionSolution T κ
        (timeReversedVelocity T uStar) θ₀ (θFam κ)) ∧
      HasAnomalousDissipation (T / 2) c θFam ∧
      2 * c ≤ l2NormSq θ₀ ∧
      (∀ n : ℕ, 0 < κSeq n) ∧
      StrictAnti κSeq ∧
      Tendsto κSeq atTop (nhds 0) ∧
      MemLp (Function.uncurry θ) 2 ((volume.restrict (Set.Ioc 0 T)).prod volume) ∧
      (∀ w : ℝ → UnitAddTorus (Fin d) → ℝ,
        MemLp (Function.uncurry w) 2 ((volume.restrict (Set.Ioc 0 T)).prod volume) →
        Tendsto (fun n : ℕ ↦
          ∫ p, θFam (κSeq n) p.1 p.2 * w p.1 p.2 ∂((volume.restrict (Set.Ioc 0 T)).prod volume))
          atTop
          (nhds (∫ p, θ p.1 p.2 * w p.1 p.2 ∂((volume.restrict (Set.Ioc 0 T)).prod volume)))) ∧
      IsWeakTransportSolution T (timeReversedVelocity T uStar) θ₀ θ ∧
      (∫ t in (T / 2)..T, ∫ x : UnitAddTorus (Fin d), (θ t x) ^ 2) ≤
        (T / 2) * (l2NormSq θ₀ - 2 * c) := by
  obtain ⟨uStar, θFam, c, huStar, hsol, hano⟩ :=
    exists_anomalousDissipation_of_memH2_of_isMeanZero hd hα hT hθ₀ hmean hne
  have huRev : IsAdmissibleSingularVelocity (T / 2) T α (timeReversedVelocity T uStar) :=
    isAdmissibleSingularVelocity_timeReversedVelocity huStar
  have hθ₀_lp : MemLp θ₀ 2 volume := hθ₀.1
  obtain ⟨κSeq, θ, hκ_pos, hκ_anti, hκ_lim, hθ_lp, hweak, htr⟩ :=
    PaperLib.UnitAddTorus.exists_weakL2_vanishingViscosity_limit hT
      (isAdmissibleSingularVelocity_iff.mp huRev).2.2.2 huRev.ae_smooth_and_divergenceFree
      hθ₀_lp hsol
  obtain ⟨h2c, hdepl⟩ :=
    PaperLib.UnitAddTorus.integral_l2_le_of_hasAnomalousDissipation hT (by positivity) (by linarith)
      (isAdmissibleSingularVelocity_iff.mp huRev).2.2.2 huRev.ae_smooth_and_divergenceFree
      hθ₀_lp hsol hano
  have hθ_depl : (∫ t in (T / 2)..T, ∫ x : UnitAddTorus (Fin d), (θ t x) ^ 2) ≤
      (T / 2) * (l2NormSq θ₀ - 2 * c) := by
    rw [show (T / 2) * (l2NormSq θ₀ - 2 * c) = (T - T / 2) * (l2NormSq θ₀ - 2 * c) by ring]
    exact subinterval_l2_le_of_weakL2_tendsto (by positivity) (by linarith) le_rfl
      hθ_lp (fun n ↦ (hsol (κSeq n) (hκ_pos n)).memLp_two_spacetime) hweak
      (fun n ↦ hdepl (κSeq n) (hκ_pos n))
  exact ⟨uStar, θFam, c, κSeq, θ, huStar, huRev, hsol, hano, h2c, hκ_pos, hκ_anti, hκ_lim,
    hθ_lp, hweak, htr, hθ_depl⟩

end UnitAddTorus

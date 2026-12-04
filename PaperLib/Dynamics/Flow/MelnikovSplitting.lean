module

public import PaperLib.Analysis.PlanarHamiltonian.HomoclinicOrbit
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import PaperLib.Dynamics.Flow.IsochronousAveraging.Bifurcation
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Planar Melnikov Integrals, Transversal Splitting, and Duffing Homoclinic Witness

Planar symplectic wedge products and gradients, improper time-shifted Melnikov integrals,
Hamiltonian energy Melnikov integrals along planar separatrices, the Melnikov simple-zero
transversal splitting theorem via dominated convergence, Hadamard divided slopes, and the
implicit function theorem, and an explicit forced-damped Duffing homoclinic Melnikov witness.

## Main declarations

- `Dynamics.sympWedge`, `Dynamics.sympWedge_def`, `Dynamics.sympWedge_apply`,
  `Dynamics.sympGrad`, `Dynamics.sympGrad_def`, `Dynamics.sympGrad_apply`,
  `Dynamics.sympWedge_sympGrad`: planar symplectic wedge product and Hamiltonian gradient.
- `Dynamics.melnikovFunction`, `Dynamics.melnikovFunction_def`, `Dynamics.melnikovFunction_apply`,
  `Dynamics.hamiltonianMelnikovIntegral`, `Dynamics.hamiltonianMelnikovIntegral_def`,
  `Dynamics.hamiltonianMelnikovIntegral_apply`,
  `Dynamics.melnikovFunction_sympGrad_eq_hamiltonianMelnikovIntegral`,
  `Dynamics.melnikovFunction_planarHamiltonian_eq`: improper Melnikov integrals and planar
  separatrix energy correspondence.
- `Dynamics.melnikov_transversalZero_split`, `Dynamics.duffingHomoclinic_melnikov_witness`:
  transversal separatrix splitting at simple Melnikov zeros and explicit Duffing homoclinic
  Melnikov formula.
-/

public section

namespace Dynamics

open Filter MeasureTheory Set
open scoped Topology

section MelnikovSplitting

/-- **Planar Symplectic Wedge Product.** Skew-symmetric pairing $u \wedge v = u_1 v_2 - u_2 v_1$
on $\mathbb{R}^2$. -/
noncomputable def sympWedge (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1

/-- Unfolded definition of `Dynamics.sympWedge`. -/
theorem sympWedge_def : sympWedge = fun u v : ℝ × ℝ ↦ u.1 * v.2 - u.2 * v.1 := by rfl

/-- Pointwise evaluation of `Dynamics.sympWedge`. -/
@[simp, grind =]
theorem sympWedge_apply (u v : ℝ × ℝ) : sympWedge u v = u.1 * v.2 - u.2 * v.1 := by rfl

/-- **Planar Symplectic Gradient.** Hamiltonian vector field
$X_H(z) = (\partial_y H(z), -\partial_x H(z))$ on $\mathbb{R}^2$. -/
noncomputable def sympGrad (H : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (fderiv ℝ H z (0, 1), -fderiv ℝ H z (1, 0))

/-- Unfolded definition of `Dynamics.sympGrad`. -/
theorem sympGrad_def (H : ℝ × ℝ → ℝ) :
    sympGrad H = fun z : ℝ × ℝ ↦ (fderiv ℝ H z (0, 1), -fderiv ℝ H z (1, 0)) := by rfl

/-- Pointwise evaluation of `Dynamics.sympGrad`. -/
@[simp, grind =]
theorem sympGrad_apply (H : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    sympGrad H z = (fderiv ℝ H z (0, 1), -fderiv ℝ H z (1, 0)) := by rfl

/-- **Symplectic Wedge-Gradient Pairing.** For any $H : \mathbb{R}^2 \to \mathbb{R}$ and
$z, v \in \mathbb{R}^2$, `sympWedge (sympGrad H z) v = fderiv ℝ H z v`. -/
theorem sympWedge_sympGrad (H : ℝ × ℝ → ℝ) (z v : ℝ × ℝ) :
    sympWedge (sympGrad H z) v = fderiv ℝ H z v := by
  have hv : v = v.1 • ((1 : ℝ), 0) + v.2 • ((0 : ℝ), 1) := by ext <;> simp
  rw [sympWedge_apply, sympGrad_apply]; conv_rhs => rw [hv]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring

/-- **Planar Melnikov Function.** Improper time-shifted integral
$M(t_0) = \int_{\mathbb{R}} f(q_0(t)) \wedge g(q_0(t), t + t_0)\,dt$ along `q₀`. -/
noncomputable def melnikovFunction (f : ℝ × ℝ → ℝ × ℝ) (g : (ℝ × ℝ) × ℝ → ℝ × ℝ)
    (q₀ : ℝ → ℝ × ℝ) (t₀ : ℝ) : ℝ :=
  ∫ t : ℝ, sympWedge (f (q₀ t)) (g (q₀ t, t + t₀))

/-- Unfolded definition of `Dynamics.melnikovFunction`. -/
theorem melnikovFunction_def (f : ℝ × ℝ → ℝ × ℝ) (g : (ℝ × ℝ) × ℝ → ℝ × ℝ)
    (q₀ : ℝ → ℝ × ℝ) :
    melnikovFunction f g q₀ = fun t₀ : ℝ ↦
      ∫ t : ℝ, sympWedge (f (q₀ t)) (g (q₀ t, t + t₀)) := by rfl

/-- Pointwise evaluation of `Dynamics.melnikovFunction`. -/
@[simp, grind =]
theorem melnikovFunction_apply (f : ℝ × ℝ → ℝ × ℝ) (g : (ℝ × ℝ) × ℝ → ℝ × ℝ)
    (q₀ : ℝ → ℝ × ℝ) (t₀ : ℝ) :
    melnikovFunction f g q₀ t₀ = ∫ t : ℝ, sympWedge (f (q₀ t)) (g (q₀ t, t + t₀)) := by rfl

/-- **Hamiltonian Energy Melnikov Integral.** Time-shifted integral
$\int_{\mathbb{R}} DH(q_0(t))\,g(q_0(t), t + t_0)\,dt$. -/
noncomputable def hamiltonianMelnikovIntegral (H : ℝ × ℝ → ℝ) (g : (ℝ × ℝ) × ℝ → ℝ × ℝ)
    (q₀ : ℝ → ℝ × ℝ) (t₀ : ℝ) : ℝ :=
  ∫ t : ℝ, fderiv ℝ H (q₀ t) (g (q₀ t, t + t₀))

/-- Unfolded definition of `Dynamics.hamiltonianMelnikovIntegral`. -/
theorem hamiltonianMelnikovIntegral_def (H : ℝ × ℝ → ℝ) (g : (ℝ × ℝ) × ℝ → ℝ × ℝ)
    (q₀ : ℝ → ℝ × ℝ) :
    hamiltonianMelnikovIntegral H g q₀ = fun t₀ : ℝ ↦
      ∫ t : ℝ, fderiv ℝ H (q₀ t) (g (q₀ t, t + t₀)) := by rfl

/-- Pointwise evaluation of `Dynamics.hamiltonianMelnikovIntegral`. -/
@[simp, grind =]
theorem hamiltonianMelnikovIntegral_apply (H : ℝ × ℝ → ℝ) (g : (ℝ × ℝ) × ℝ → ℝ × ℝ)
    (q₀ : ℝ → ℝ × ℝ) (t₀ : ℝ) :
    hamiltonianMelnikovIntegral H g q₀ t₀ =
      ∫ t : ℝ, fderiv ℝ H (q₀ t) (g (q₀ t, t + t₀)) := by rfl

/-- Equivalence between `melnikovFunction (sympGrad H)` and `hamiltonianMelnikovIntegral H`. -/
theorem melnikovFunction_sympGrad_eq_hamiltonianMelnikovIntegral (H : ℝ × ℝ → ℝ)
    (g : (ℝ × ℝ) × ℝ → ℝ × ℝ) (q₀ : ℝ → ℝ × ℝ) (t₀ : ℝ) :
    melnikovFunction (sympGrad H) g q₀ t₀ = hamiltonianMelnikovIntegral H g q₀ t₀ := by
  simp only [melnikovFunction_apply, hamiltonianMelnikovIntegral_apply, sympWedge_sympGrad]

/-- **Planar Hamiltonian Separatrix Link.** For `H(x, y) = (1 / 2) * ODE.planarEnergyE μ ε q x y`
(`0 < q`), `sympGrad H (x, y) = (y, ODE.planarForceQ μ ε q x)`, `ODE.IsPlanarSystemSol` matches
`HasDerivAt (x, y) (sympGrad H (x, y))`, and `ODE.homoclinicSol μ q` (`0 < μ, 0 < q < 1`)
generates a zero-energy homoclinic orbit whose Melnikov integral simplifies to
`y * g₂ - Q(x) * g₁`. -/
theorem melnikovFunction_planarHamiltonian_eq {μ ε q : ℝ} (hq : 0 < q) :
    let H : ℝ × ℝ → ℝ := fun z ↦ (1 / 2) * ODE.planarEnergyE μ ε q z.1 z.2
    (∀ z : ℝ × ℝ,
      HasFDerivAt H
        ((-ODE.planarForceQ μ ε q z.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          z.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) z ∧
      sympGrad H z = (z.2, ODE.planarForceQ μ ε q z.1)) ∧
    (∀ x y : ℝ → ℝ, ODE.IsPlanarSystemSol μ ε q x y ↔
      ∀ t : ℝ, HasDerivAt (fun s ↦ (x s, y s)) (sympGrad H (x t, y t)) t) ∧
    (0 < μ → ε = 1 → q < 1 →
      let q₀ : ℝ → ℝ × ℝ := fun t ↦ (ODE.homoclinicSol μ q t, deriv (ODE.homoclinicSol μ q) t)
      (∀ t : ℝ, HasDerivAt q₀ (sympGrad H (q₀ t)) t ∧ H (q₀ t) = 0) ∧
      ∀ (g : (ℝ × ℝ) × ℝ → ℝ × ℝ) (t₀ : ℝ),
        melnikovFunction (sympGrad H) g q₀ t₀ =
          ∫ t : ℝ, (q₀ t).2 * (g (q₀ t, t + t₀)).2 -
            ODE.planarForceQ μ 1 q (q₀ t).1 * (g (q₀ t, t + t₀)).1) := by
  dsimp only
  have hH : ∀ (ε' : ℝ) (z : ℝ × ℝ),
      HasFDerivAt (fun w ↦ (1 / 2 : ℝ) * ODE.planarEnergyE μ ε' q w.1 w.2)
        ((-ODE.planarForceQ μ ε' q z.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          z.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) z := fun ε' z ↦ by
    have h1 := ((ODE.hasDerivAt_planarPotentialU μ ε' hq z.1).comp_hasFDerivAt z
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt)
    have h2 := ((hasDerivAt_pow 2 z.2).comp_hasFDerivAt z
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt)
    refine (((h2.add h1).const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by simp [ODE.planarEnergyE_apply])).congr_fderiv ?_
    ext <;> simp
  have hsymp : ∀ (ε' : ℝ) (z : ℝ × ℝ),
      sympGrad (fun w ↦ (1 / 2 : ℝ) * ODE.planarEnergyE μ ε' q w.1 w.2) z =
        (z.2, ODE.planarForceQ μ ε' q z.1) := fun ε' z ↦ by
    rw [sympGrad_apply, (hH ε' z).fderiv]; ext <;> simp
  refine ⟨fun z ↦ ⟨hH ε z, hsymp ε z⟩, fun x y ↦ ?_, fun hμ hε hq1 ↦ ?_⟩
  · simp_rw [hsymp ε, ODE.isPlanarSystemSol_iff]
    refine ⟨fun h t ↦ (h t).1.prodMk (h t).2, fun h t ↦ ⟨?_, ?_⟩⟩
    · simpa [Function.comp_def] using
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (h t)
    · simpa [Function.comp_def] using
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (h t)
  · subst hε
    have hsol := ODE.isAngularODESol_homoclinicSol hμ hq hq1
    refine ⟨fun t ↦ ⟨((hsol t).1.prodMk (hsol t).2).congr_deriv (by rw [hsymp 1]), ?_⟩,
      fun g t₀ ↦ ?_⟩
    · rw [ODE.planarEnergyE_homoclinicSol hμ hq hq1, mul_zero]
    · simp_rw [melnikovFunction_apply, sympWedge_apply, hsymp 1]

/-- **Melnikov Simple-Zero Transversal Splitting Theorem.** If perturbed unstable and stable
manifolds $q^u(t_0, \varepsilon, t)$ ($t \le 0$) and $q^s(t_0, \varepsilon, t)$ ($t \ge 0$)
satisfy $\dot q = X_H(q) + \varepsilon g(q, t + t_0)$ with common asymptotic energy
$h_\infty(\varepsilon)$ at $\mp\infty$, agree with $q_0$ at $\varepsilon = 0$, are $C^2$ at
$t = 0$ where $H$ is $C^2$ on a subset $U_0$, and satisfy dominated convergence bounds in
$\varepsilon$, then:
1. $d/d\varepsilon|_{\varepsilon = 0}(H(q^u(t_0, \varepsilon, 0)) -
   H(q^s(t_0, \varepsilon, 0))) = M(t_0)$ for every $t_0 \in W$.
2. At any simple zero $M(t_0^*) = 0$, $M'(t_0^*) \neq 0$, Hadamard divided slope and the
   implicit function theorem yield a unique local $C^1$ branch $\tau_0(\varepsilon)$ around
   $\tau_0(0) = t_0^*$ with $H(q^u(\tau_0(\varepsilon), \varepsilon, 0)) =
   H(q^s(\tau_0(\varepsilon), \varepsilon, 0))$, while $H(q^u) \neq H(q^s)$ whenever
   $M(t_0) \neq 0$. -/
theorem melnikov_transversalZero_split {H : ℝ × ℝ → ℝ} {g : (ℝ × ℝ) × ℝ → ℝ × ℝ}
    {q₀ : ℝ → ℝ × ℝ} {qU qS : ℝ → ℝ → ℝ → ℝ × ℝ} {hLim : ℝ → ℝ}
    {U₀ : Set (ℝ × ℝ)} {W : Set ℝ} {t₀Star δ M' : ℝ}
    (hW : IsOpen W) (ht₀Star : t₀Star ∈ W) (hδ : 0 < δ)
    (hH_diff : ∀ z : ℝ × ℝ, DifferentiableAt ℝ H z)
    (hH_c2 : ContDiffOn ℝ 2 H U₀)
    (hqU_mem : ∀ t₀ ∈ W, ∀ ε ∈ Ioo (-δ) δ, qU t₀ ε 0 ∈ U₀)
    (hqS_mem : ∀ t₀ ∈ W, ∀ ε ∈ Ioo (-δ) δ, qS t₀ ε 0 ∈ U₀)
    (hqU_c2 : ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ qU p.1 p.2 0) (W ×ˢ Ioo (-δ) δ))
    (hqS_c2 : ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ qS p.1 p.2 0) (W ×ˢ Ioo (-δ) δ))
    (hqU_zero : ∀ t₀ ∈ W, ∀ t ≤ 0, qU t₀ 0 t = q₀ t)
    (hqS_zero : ∀ t₀ ∈ W, ∀ t ≥ 0, qS t₀ 0 t = q₀ t)
    (hqU_ode : ∀ t₀ ∈ W, ∀ ε ∈ Ioo (-δ) δ, ∀ t ≤ 0,
      HasDerivAt (qU t₀ ε) (sympGrad H (qU t₀ ε t) + ε • g (qU t₀ ε t, t + t₀)) t)
    (hqS_ode : ∀ t₀ ∈ W, ∀ ε ∈ Ioo (-δ) δ, ∀ t ≥ 0,
      HasDerivAt (qS t₀ ε) (sympGrad H (qS t₀ ε t) + ε • g (qS t₀ ε t, t + t₀)) t)
    (hqU_lim : ∀ t₀ ∈ W, ∀ ε ∈ Ioo (-δ) δ, Tendsto (fun t ↦ H (qU t₀ ε t)) atBot (𝓝 (hLim ε)))
    (hqS_lim : ∀ t₀ ∈ W, ∀ ε ∈ Ioo (-δ) δ, Tendsto (fun t ↦ H (qS t₀ ε t)) atTop (𝓝 (hLim ε)))
    (hmeas_U : ∀ t₀ ∈ W, ∀ ε ∈ Ioo (-δ) δ,
      AEStronglyMeasurable (fun t ↦ sympWedge (sympGrad H (qU t₀ ε t)) (g (qU t₀ ε t, t + t₀)))
        (volume.restrict (Iic 0)))
    (hmeas_S : ∀ t₀ ∈ W, ∀ ε ∈ Ioo (-δ) δ,
      AEStronglyMeasurable (fun t ↦ sympWedge (sympGrad H (qS t₀ ε t)) (g (qS t₀ ε t, t + t₀)))
        (volume.restrict (Ioi 0)))
    (htend_U : ∀ t₀ ∈ W, ∀ t ≤ 0,
      Tendsto (fun ε ↦ sympWedge (sympGrad H (qU t₀ ε t)) (g (qU t₀ ε t, t + t₀)))
        (𝓝 0) (𝓝 (sympWedge (sympGrad H (q₀ t)) (g (q₀ t, t + t₀)))))
    (htend_S : ∀ t₀ ∈ W, ∀ t > 0,
      Tendsto (fun ε ↦ sympWedge (sympGrad H (qS t₀ ε t)) (g (qS t₀ ε t, t + t₀)))
        (𝓝 0) (𝓝 (sympWedge (sympGrad H (q₀ t)) (g (q₀ t, t + t₀)))))
    (hbound : ∀ t₀ ∈ W, ∃ B : ℝ → ℝ, Integrable B ∧ ∀ ε ∈ Ioo (-δ) δ,
      (∀ t ≤ 0, |sympWedge (sympGrad H (qU t₀ ε t)) (g (qU t₀ ε t, t + t₀))| ≤ B t) ∧
      (∀ t > 0, |sympWedge (sympGrad H (qS t₀ ε t)) (g (qS t₀ ε t, t + t₀))| ≤ B t))
    (hM_zero : melnikovFunction (sympGrad H) g q₀ t₀Star = 0)
    (hM_deriv : HasDerivAt (melnikovFunction (sympGrad H) g q₀) M' t₀Star)
    (hM_ne : M' ≠ 0) :
    (∀ t₀ ∈ W, HasDerivAt (fun ε ↦ H (qU t₀ ε 0) - H (qS t₀ ε 0))
      (melnikovFunction (sympGrad H) g q₀ t₀) 0) ∧
    (∃ (O W' : Set ℝ) (τ₀ : ℝ → ℝ),
      IsOpen O ∧ (0 : ℝ) ∈ O ∧ O ⊆ Ioo (-δ) δ ∧
      IsOpen W' ∧ t₀Star ∈ W' ∧ W' ⊆ W ∧
      ContDiffOn ℝ 1 τ₀ O ∧ τ₀ 0 = t₀Star ∧ (∀ ε ∈ O, τ₀ ε ∈ W') ∧
      (∀ ε ∈ O, ε ≠ 0 → H (qU (τ₀ ε) ε 0) = H (qS (τ₀ ε) ε 0)) ∧
      (∀ ε ∈ O, ε ≠ 0 → ∀ t₀ ∈ W', H (qU t₀ ε 0) = H (qS t₀ ε 0) ↔ t₀ = τ₀ ε) ∧
      (∀ t₀ ∈ W, melnikovFunction (sympGrad H) g q₀ t₀ ≠ 0 →
        ∀ᶠ ε in 𝓝[≠] 0, H (qU t₀ ε 0) ≠ H (qS t₀ ε 0))) := by
  let ΔH : ℝ × ℝ → ℝ := fun p ↦ H (qU p.1 p.2 0) - H (qS p.1 p.2 0)
  have hΔH_c2 : ContDiffOn ℝ 2 ΔH (W ×ˢ Ioo (-δ) δ) :=
    (hH_c2.comp hqU_c2 fun p hp ↦ hqU_mem p.1 hp.1 p.2 hp.2).sub
      (hH_c2.comp hqS_c2 fun p hp ↦ hqS_mem p.1 hp.1 p.2 hp.2)
  have hΔH_zero : ∀ t₀ ∈ W, ΔH (t₀, 0) = 0 := fun t₀ ht₀ ↦ by
    dsimp [ΔH]; rw [hqU_zero t₀ ht₀ 0 le_rfl, hqS_zero t₀ ht₀ 0 le_rfl, sub_self]
  have hΔH_deriv : ∀ t₀ ∈ W, HasDerivAt (fun ε ↦ ΔH (t₀, ε))
      (melnikovFunction (sympGrad H) g q₀ t₀) 0 := fun t₀ ht₀ ↦ by
    obtain ⟨B, hB_int, hB_le⟩ := hbound t₀ ht₀
    let ΦU : ℝ → ℝ → ℝ := fun ε t ↦ sympWedge (sympGrad H (qU t₀ ε t)) (g (qU t₀ ε t, t + t₀))
    let ΦS : ℝ → ℝ → ℝ := fun ε t ↦ sympWedge (sympGrad H (qS t₀ ε t)) (g (qS t₀ ε t, t + t₀))
    let Φ₀ : ℝ → ℝ := fun t ↦ sympWedge (sympGrad H (q₀ t)) (g (q₀ t, t + t₀))
    have h0_mem : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ, hδ⟩
    have hΦU_int : ∀ ε ∈ Ioo (-δ) δ, IntegrableOn (ΦU ε) (Iic 0) volume := fun ε hε ↦
      hB_int.integrableOn.mono' (hmeas_U t₀ ht₀ ε hε)
        (ae_restrict_of_forall_mem measurableSet_Iic fun t ht ↦ by
          dsimp [ΦU]; exact (hB_le ε hε).1 t ht)
    have hΦS_int : ∀ ε ∈ Ioo (-δ) δ, IntegrableOn (ΦS ε) (Ioi 0) volume := fun ε hε ↦
      hB_int.integrableOn.mono' (hmeas_S t₀ ht₀ ε hε)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
          dsimp [ΦS]; exact (hB_le ε hε).2 t ht)
    have hdiff_eq : ∀ ε ∈ Ioo (-δ) δ,
        ΔH (t₀, ε) = ε * ((∫ t in Iic 0, ΦU ε t) + ∫ t in Ioi 0, ΦS ε t) := fun ε hε ↦ by
      have hU_der : ∀ t ∈ Iic (0 : ℝ), HasDerivAt (fun s ↦ H (qU t₀ ε s)) (ε * ΦU ε t) t :=
        fun t ht ↦ ((hH_diff (qU t₀ ε t)).hasFDerivAt.comp_hasDerivAt t
          (hqU_ode t₀ ht₀ ε hε t ht)).congr_deriv (by
            rw [map_add, map_smul, smul_eq_mul, ← sympWedge_sympGrad, ← sympWedge_sympGrad]
            dsimp [ΦU]; rw [sympWedge_apply]; ring)
      have hS_der : ∀ t ∈ Ici (0 : ℝ), HasDerivAt (fun s ↦ H (qS t₀ ε s)) (ε * ΦS ε t) t :=
        fun t ht ↦ ((hH_diff (qS t₀ ε t)).hasFDerivAt.comp_hasDerivAt t
          (hqS_ode t₀ ht₀ ε hε t ht)).congr_deriv (by
            rw [map_add, map_smul, smul_eq_mul, ← sympWedge_sympGrad, ← sympWedge_sympGrad]
            dsimp [ΦS]; rw [sympWedge_apply]; ring)
      have hIU := integral_Iic_of_hasDerivAt_of_tendsto' hU_der
        ((hΦU_int ε hε).const_mul ε) (hqU_lim t₀ ht₀ ε hε)
      have hIS := integral_Ioi_of_hasDerivAt_of_tendsto' hS_der
        ((hΦS_int ε hε).const_mul ε) (hqS_lim t₀ ht₀ ε hε)
      rw [integral_const_mul] at hIU hIS; dsimp [ΔH]; linarith
    have hΦ₀_intU : IntegrableOn Φ₀ (Iic 0) :=
      (hΦU_int 0 h0_mem).congr_fun (fun t ht ↦ by simp [ΦU, Φ₀, hqU_zero t₀ ht₀ t ht])
        measurableSet_Iic
    have hΦ₀_intS : IntegrableOn Φ₀ (Ioi 0) :=
      (hΦS_int 0 h0_mem).congr_fun
        (fun t ht ↦ by simp [ΦS, Φ₀, hqS_zero t₀ ht₀ t (le_of_lt ht)]) measurableSet_Ioi
    have hlimU : Tendsto (fun ε ↦ ∫ t in Iic 0, ΦU ε t) (𝓝[≠] 0)
        (𝓝 (∫ t in Iic 0, Φ₀ t)) :=
      tendsto_integral_filter_of_dominated_convergence B
        (Filter.eventually_of_mem (nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds h0_mem))
          fun ε hε ↦ hmeas_U t₀ ht₀ ε hε)
        (Filter.eventually_of_mem (nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds h0_mem))
          fun ε hε ↦ ae_restrict_of_forall_mem measurableSet_Iic fun t ht ↦ by
            dsimp [ΦU]; exact (hB_le ε hε).1 t ht)
        hB_int.integrableOn
        (ae_restrict_of_forall_mem measurableSet_Iic fun t ht ↦
          (htend_U t₀ ht₀ t ht).mono_left nhdsWithin_le_nhds)
    have hlimS : Tendsto (fun ε ↦ ∫ t in Ioi 0, ΦS ε t) (𝓝[≠] 0)
        (𝓝 (∫ t in Ioi 0, Φ₀ t)) :=
      tendsto_integral_filter_of_dominated_convergence B
        (Filter.eventually_of_mem (nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds h0_mem))
          fun ε hε ↦ hmeas_S t₀ ht₀ ε hε)
        (Filter.eventually_of_mem (nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds h0_mem))
          fun ε hε ↦ ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
            dsimp [ΦS]; exact (hB_le ε hε).2 t ht)
        hB_int.integrableOn
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
          (htend_S t₀ ht₀ t ht).mono_left nhdsWithin_le_nhds)
    rw [hasDerivAt_iff_tendsto_slope]
    have hsl : (slope (fun ε ↦ ΔH (t₀, ε)) 0) =ᶠ[𝓝[≠] 0]
        fun ε ↦ (∫ t in Iic 0, ΦU ε t) + ∫ t in Ioi 0, ΦS ε t := by
      filter_upwards [inter_mem (nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds h0_mem))
        self_mem_nhdsWithin] with ε ⟨hε, hε0⟩
      rw [slope_def_field, sub_zero, hΔH_zero t₀ ht₀, sub_zero, hdiff_eq ε hε,
        mul_div_cancel_left₀ _ hε0]
    refine Tendsto.congr' hsl.symm ?_
    simpa only [melnikovFunction_apply,
      intervalIntegral.integral_Iic_add_Ioi hΦ₀_intU hΦ₀_intS] using hlimU.add hlimS
  let G_swap : ℝ × ℝ → ℝ := fun q ↦ PaperLib.Dynamics.hadamardDividedSlope ΔH (q.2, q.1)
  let S_G : Set (ℝ × ℝ) := Ioo (-δ) δ ×ˢ W
  have hS_G_open : IsOpen S_G := isOpen_Ioo.prod hW
  have h0_S : ((0 : ℝ), t₀Star) ∈ S_G := ⟨⟨neg_lt_zero.mpr hδ, hδ⟩, ht₀Star⟩
  have hG_swap_c1 : ContDiffOn ℝ 1 G_swap S_G :=
    (PaperLib.Dynamics.contDiffOn_one_hadamardDividedSlope hW hδ hΔH_c2).comp
      (contDiff_snd.prodMk contDiff_fst).contDiffOn fun q hq ↦ ⟨hq.2, hq.1⟩
  have hG_slice : ∀ t₀ ∈ W, G_swap (0, t₀) = melnikovFunction (sympGrad H) g q₀ t₀ :=
    fun t₀ ht₀ ↦ by
      dsimp [G_swap]
      rw [PaperLib.Dynamics.hadamardDividedSlope_zero_right, (hΔH_deriv t₀ ht₀).hasFDerivAt.fderiv]
      simp
  have hG_swap_inv :
      (fderiv ℝ G_swap (0, t₀Star) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
    have hG_diff := (hG_swap_c1.contDiffAt (hS_G_open.mem_nhds h0_S)).differentiableAt (by simp)
    have hslice : HasFDerivAt (fun t₀' : ℝ ↦ G_swap (0, t₀'))
        (fderiv ℝ G_swap (0, t₀Star) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ) t₀Star :=
      hG_diff.hasFDerivAt.comp t₀Star ((hasFDerivAt_const (0 : ℝ) t₀Star).prodMk (hasFDerivAt_id _))
    have hev_M : (fun t₀' : ℝ ↦ G_swap (0, t₀')) =ᶠ[𝓝 t₀Star]
        melnikovFunction (sympGrad H) g q₀ := by
      filter_upwards [hW.mem_nhds ht₀Star] with t₀' ht₀'; exact hG_slice t₀' ht₀'
    have hM_fderiv : HasFDerivAt (melnikovFunction (sympGrad H) g q₀)
        (M' • ContinuousLinearMap.id ℝ ℝ) t₀Star :=
      hM_deriv.hasFDerivAt.congr_fderiv (by ext; simp)
    rw [(hslice.congr_of_eventuallyEq hev_M.symm).unique hM_fderiv]
    exact ⟨ContinuousLinearEquiv.equivOfInverse (M' • ContinuousLinearMap.id ℝ ℝ)
      (M'⁻¹ • ContinuousLinearMap.id ℝ ℝ)
      (fun x ↦ by simp [← mul_assoc, inv_mul_cancel₀ hM_ne])
      (fun x ↦ by simp [← mul_assoc, mul_inv_cancel₀ hM_ne]), rfl⟩
  have hG_at : ContDiffAt ℝ (1 : WithTop ℕ∞) G_swap (0, t₀Star) :=
    hG_swap_c1.contDiffAt (hS_G_open.mem_nhds h0_S)
  let τ₀ : ℝ → ℝ := hG_at.implicitFunction (by simp) hG_swap_inv
  obtain ⟨O_τ, hO_τ_open, h0_O_τ, hτ_c1⟩ :=
    ContDiffOn.exists_isOpen_contDiffOn_implicitFunction hG_swap_c1 hS_G_open h0_S
      (by simp) hG_swap_inv
  have hτ_base : τ₀ 0 = t₀Star := hG_at.implicitFunction_apply_self (by simp) hG_swap_inv
  have hev_iff := hG_at.eventually_apply_eq_iff_implicitFunction (by simp) hG_swap_inv
  rw [nhds_prod_eq] at hev_iff
  obtain ⟨E_G, hE_G, W_t, hW_t, hiff_sub⟩ := Filter.mem_prod_iff.mp hev_iff
  obtain ⟨W', hW'_sub, hW'_open, ht₀_W'⟩ :=
    _root_.mem_nhds_iff.mp (Filter.inter_mem (hW.mem_nhds ht₀Star) hW_t)
  have hG_base : G_swap (0, t₀Star) = 0 := (hG_slice t₀Star ht₀Star).trans hM_zero
  have hτ_cont : ContinuousAt τ₀ 0 := (hτ_c1.contDiffAt (hO_τ_open.mem_nhds h0_O_τ)).continuousAt
  obtain ⟨O, hO_sub, hO_open, h0_O⟩ := _root_.mem_nhds_iff.mp (Filter.inter_mem
    (Filter.inter_mem (Filter.inter_mem (hO_τ_open.mem_nhds h0_O_τ)
      (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hδ, hδ⟩))
      (hτ_cont.eventually (hW'_open.mem_nhds (hτ_base.symm ▸ ht₀_W')))) hE_G)
  refine ⟨hΔH_deriv, O, W', τ₀, hO_open, h0_O, fun ε hε ↦ (hO_sub hε).1.1.2,
    hW'_open, ht₀_W', fun t₀ ht₀ ↦ (hW'_sub ht₀).1,
    hτ_c1.mono fun ε hε ↦ (hO_sub hε).1.1.1, hτ_base, fun ε hε ↦ (hO_sub hε).1.2,
    fun ε hε hε0 ↦ ?_, fun ε hε hε0 t₀ ht₀ ↦ ?_, fun t₀ ht₀ hMne ↦ ?_⟩
  · have hiff : G_swap (ε, τ₀ ε) = G_swap (0, t₀Star) ↔ τ₀ ε = τ₀ ε :=
      @hiff_sub (ε, τ₀ ε) ⟨(hO_sub hε).2, (hW'_sub (hO_sub hε).1.2).2⟩
    have hsm := PaperLib.Dynamics.smul_hadamardDividedSlope_eq hW hδ (hΔH_c2.of_le (by decide))
      hΔH_zero (hW'_sub (hO_sub hε).1.2).1 (hO_sub hε).1.1.2
    change ε * G_swap (ε, τ₀ ε) = ΔH (τ₀ ε, ε) at hsm
    rw [(hiff.mpr rfl).trans hG_base, mul_zero] at hsm
    exact sub_eq_zero.mp hsm.symm
  · have hiff : G_swap (ε, t₀) = G_swap (0, t₀Star) ↔ τ₀ ε = t₀ :=
      @hiff_sub (ε, t₀) ⟨(hO_sub hε).2, (hW'_sub ht₀).2⟩
    have hsm := PaperLib.Dynamics.smul_hadamardDividedSlope_eq hW hδ (hΔH_c2.of_le (by decide))
      hΔH_zero (hW'_sub ht₀).1 (hO_sub hε).1.1.2
    change ε * G_swap (ε, t₀) = ΔH (t₀, ε) at hsm
    rw [← sub_eq_zero, show H (qU t₀ ε 0) - H (qS t₀ ε 0) = ΔH (t₀, ε) from rfl,
      ← hsm, mul_eq_zero, or_iff_right hε0, ← hG_base, hiff, eq_comm]
  · have hsl := (hasDerivAt_iff_tendsto_slope.mp (hΔH_deriv t₀ ht₀)).eventually_ne hMne
    filter_upwards [hsl, self_mem_nhdsWithin] with ε hε _ heq; apply hε
    rw [slope_def_field, sub_zero, hΔH_zero t₀ ht₀, sub_zero,
      show ΔH (t₀, ε) = H (qU t₀ ε 0) - H (qS t₀ ε 0) from rfl, sub_eq_zero.mpr heq, zero_div]

private lemma abs_tanh_le_one (t : ℝ) : |Real.tanh t| ≤ 1 :=
  abs_le.mpr <| by
    have h := Real.one_sub_tanh_sq t
    have hpos : 0 ≤ 1 / Real.cosh t ^ 2 := by positivity
    constructor <;> nlinarith [sq_nonneg (Real.tanh t)]

private lemma inv_cosh_le_two_exp_neg (t : ℝ) :
    (Real.cosh t)⁻¹ ≤ 2 * Real.exp (-t) := by
  have hc : Real.exp t / 2 ≤ Real.cosh t := by
    rw [Real.cosh_eq]; linarith [Real.exp_pos (-t)]
  rw [inv_eq_one_div, div_le_iff₀ (Real.cosh_pos t), Real.exp_neg, mul_assoc, inv_mul_eq_div,
    mul_div_assoc', le_div_iff₀ (Real.exp_pos t)]
  linarith

private lemma integrable_inv_cosh_mul {φ : ℝ → ℝ} (hφc : Continuous φ)
    (hφb : ∀ t, |φ t| ≤ 1) : Integrable (fun t ↦ (Real.cosh t)⁻¹ * φ t) := by
  have hm : AEStronglyMeasurable (fun t ↦ (Real.cosh t)⁻¹ * φ t) volume :=
    ((Real.continuous_cosh.inv₀ fun t ↦ (Real.cosh_pos t).ne').mul hφc).aestronglyMeasurable
  have hiic : IntegrableOn (fun t ↦ (Real.cosh t)⁻¹ * φ t) (Iic 0) :=
    ((integrableOn_exp_Iic 0).const_mul 2).mono' hm.restrict
      (ae_restrict_of_forall_mem measurableSet_Iic fun t _ ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr (Real.cosh_pos t))]
        calc (Real.cosh t)⁻¹ * |φ t| ≤ (Real.cosh t)⁻¹ * 1 :=
              mul_le_mul_of_nonneg_left (hφb t) (inv_pos.mpr (Real.cosh_pos t)).le
          _ = (Real.cosh (-t))⁻¹ * 1 := by rw [Real.cosh_neg]
          _ ≤ 2 * Real.exp (- -t) := by simpa using inv_cosh_le_two_exp_neg (-t)
          _ = 2 * Real.exp t := by simp)
  have hioi : IntegrableOn (fun t ↦ (Real.cosh t)⁻¹ * φ t) (Ioi 0) :=
    ((integrableOn_exp_neg_Ioi 0).const_mul 2).mono' hm.restrict
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr (Real.cosh_pos t))]
        calc (Real.cosh t)⁻¹ * |φ t| ≤ (Real.cosh t)⁻¹ * 1 :=
              mul_le_mul_of_nonneg_left (hφb t) (inv_pos.mpr (Real.cosh_pos t)).le
          _ ≤ 2 * Real.exp (-t) := by simpa using inv_cosh_le_two_exp_neg t)
  exact integrableOn_univ.mp (by rw [← Iic_union_Ioi]; exact hiic.union hioi)

private lemma integral_odd_eq_zero {h : ℝ → ℝ} (hi : Integrable h)
    (hodd : ∀ t, h (-t) = -h t) : ∫ t : ℝ, h t = 0 := by
  have h1 : ∫ t in Iic (0 : ℝ), h t = -∫ t in Ioi (0 : ℝ), h t := by
    have h2 : (fun t ↦ h t) = fun t ↦ -h (-t) := funext fun t ↦ by rw [hodd, neg_neg]
    conv_lhs => rw [h2, integral_neg, integral_comp_neg_Iic (c := (0 : ℝ)) h]
    simp
  rw [← intervalIntegral.integral_Iic_add_Ioi hi.integrableOn hi.integrableOn, h1, neg_add_cancel]

private lemma duffing_integral_inv_cosh_cos_pos :
    0 < ∫ t : ℝ, (Real.cosh t)⁻¹ * Real.cos t := by
  let f : ℝ → ℝ := fun t ↦ (Real.cosh t)⁻¹ * Real.cos t
  have hf_int : Integrable f := integrable_inv_cosh_mul Real.continuous_cos Real.abs_cos_le_one
  have hev : ∫ t : ℝ, f t = 2 * ∫ t in Ioi (0 : ℝ), f t := by
    have h1 : ∫ t in Iic (0 : ℝ), f t = ∫ t in Ioi (0 : ℝ), f t := by
      have h2 : (fun t ↦ f t) = fun t ↦ f (-t) :=
        funext fun t ↦ by simp [f, Real.cosh_neg, Real.cos_neg]
      conv_lhs => rw [h2, integral_comp_neg_Iic (c := (0 : ℝ)) f]
      simp
    rw [← intervalIntegral.integral_Iic_add_Ioi hf_int.integrableOn hf_int.integrableOn, h1]
    ring
  rw [hev]
  have hpi : 3.14 < Real.pi := Real.pi_gt_d2
  have hsplit : (∫ t in Ioi (0 : ℝ), f t) =
      (∫ t in Ioc (0 : ℝ) (Real.pi / 2), f t) + ∫ t in Ioi (Real.pi / 2), f t := by
    rw [← setIntegral_union (Ioc_disjoint_Ioi_same) measurableSet_Ioi
      hf_int.integrableOn hf_int.integrableOn, Ioc_union_Ioi_eq_Ioi (by positivity)]
  have hIoc1 : (7 / 22 : ℝ) ≤ ∫ t in Ioc (0 : ℝ) (1 / 2), f t := by
    have hlb : ∀ t ∈ Ioc (0 : ℝ) (1 / 2), (7 / 11 : ℝ) ≤ f t := fun t ht ↦ by
      have hexp : Real.exp t ≤ 7 / 4 := by
        have hb := Real.exp_bound' ht.1.le (by linarith [ht.2]) (n := 2) (by decide)
        norm_num [Finset.sum_range_succ, Nat.factorial] at hb
        have hsq : t ^ 2 ≤ (1 / 2) ^ 2 := by nlinarith [ht.1, ht.2]
        linarith [ht.2]
      have hch : Real.cosh t ≤ 11 / 8 := by
        rw [Real.cosh_eq]
        have h1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.1.le)
        linarith
      have hcos : 7 / 8 ≤ Real.cos t := by
        have hsq : t ^ 2 / 2 ≤ 1 / 8 := by nlinarith [ht.1, ht.2]
        linarith [Real.one_sub_sq_div_two_le_cos (x := t)]
      have hinv : (8 / 11 : ℝ) ≤ (Real.cosh t)⁻¹ := by
        have := inv_anti₀ (Real.cosh_pos t) hch; norm_num at this; exact this
      dsimp [f]; nlinarith [inv_pos.mpr (Real.cosh_pos t)]
    have hle' := setIntegral_mono_on (integrableOn_const (C := (7 / 11 : ℝ)) (by simp))
      hf_int.integrableOn measurableSet_Ioc hlb
    norm_num at hle'; linarith
  have hIoc2 : (2 / 15 : ℝ) ≤ ∫ t in Ioc (1 / 2 : ℝ) 1, f t := by
    have hlb : ∀ t ∈ Ioc (1 / 2 : ℝ) 1, (4 / 15 : ℝ) ≤ f t := fun t ht ↦ by
      have hexp : Real.exp t ≤ 11 / 4 := by
        have hb := Real.exp_bound' (by linarith [ht.1]) ht.2 (n := 2) (by decide)
        norm_num [Finset.sum_range_succ, Nat.factorial] at hb
        have hsq : t ^ 2 ≤ 1 ^ 2 := by nlinarith [ht.1, ht.2]
        linarith [ht.2]
      have hch : Real.cosh t ≤ 15 / 8 := by
        rw [Real.cosh_eq]
        have h1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by linarith [ht.1]))
        linarith
      have hcos : 1 / 2 ≤ Real.cos t := by
        have hsq : t ^ 2 / 2 ≤ 1 / 2 := by nlinarith [ht.1, ht.2]
        linarith [Real.one_sub_sq_div_two_le_cos (x := t)]
      have hinv : (8 / 15 : ℝ) ≤ (Real.cosh t)⁻¹ := by
        have := inv_anti₀ (Real.cosh_pos t) hch; norm_num at this; exact this
      dsimp [f]; nlinarith [inv_pos.mpr (Real.cosh_pos t)]
    have hle' := setIntegral_mono_on (integrableOn_const (C := (4 / 15 : ℝ)) (by simp))
      hf_int.integrableOn measurableSet_Ioc hlb
    norm_num at hle'; linarith
  have hIoc_pi : (149 / 330 : ℝ) ≤ ∫ t in Ioc (0 : ℝ) (Real.pi / 2), f t := by
    have h01 : (∫ t in Ioc (0 : ℝ) 1, f t) =
        (∫ t in Ioc (0 : ℝ) (1 / 2), f t) + ∫ t in Ioc (1 / 2 : ℝ) 1, f t := by
      rw [← setIntegral_union (Ioc_disjoint_Ioc_of_le (by rfl)) measurableSet_Ioc
        hf_int.integrableOn hf_int.integrableOn, Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num)]
    have hsub : ∫ t in Ioc (0 : ℝ) 1, f t ≤ ∫ t in Ioc (0 : ℝ) (Real.pi / 2), f t :=
      setIntegral_mono_set hf_int.integrableOn
        (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ mul_nonneg
          (inv_pos.mpr (Real.cosh_pos t)).le
          (Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩))
        (Eventually.of_forall (Ioc_subset_Ioc_right (by linarith)))
    linarith
  have htail : |∫ t in Ioi (Real.pi / 2), f t| ≤ 10 / 23 := by
    have hle1 : ‖∫ t in Ioi (Real.pi / 2), f t‖ ≤ ∫ t in Ioi (Real.pi / 2), 2 * Real.exp (-t) :=
      (norm_integral_le_integral_norm _).trans <| setIntegral_mono_on
        hf_int.norm.integrableOn ((integrableOn_exp_neg_Ioi _).const_mul 2) measurableSet_Ioi
        fun t _ ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr (Real.cosh_pos t))]
          calc (Real.cosh t)⁻¹ * |Real.cos t| ≤ (Real.cosh t)⁻¹ * 1 :=
                mul_le_mul_of_nonneg_left (Real.abs_cos_le_one t)
                  (inv_pos.mpr (Real.cosh_pos t)).le
            _ ≤ 2 * Real.exp (-t) := by simpa using inv_cosh_le_two_exp_neg t
    rw [integral_const_mul, integral_exp_neg_Ioi] at hle1
    have hsum : (46 / 10 : ℝ) ≤ Real.exp (Real.pi / 2) := by
      have hs := Real.sum_le_exp_of_nonneg (x := (157 / 100 : ℝ)) (by norm_num) 5
      norm_num [Finset.sum_range_succ, Nat.factorial] at hs
      exact le_trans (by norm_num) (hs.trans (Real.exp_le_exp.mpr (by linarith)))
    have hexp : 2 * Real.exp (-(Real.pi / 2)) ≤ 10 / 23 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      nlinarith
    exact hle1.trans hexp
  linarith [neg_abs_le (∫ t in Ioi (Real.pi / 2), f t)]

/-- **Duffing Homoclinic Orbit and Melnikov Splitting Witness.** For the unforced Duffing system
$\dot x = y$, $\dot y = x - x^3$ (`ODE.IsPlanarSystemSol (-1) (-1) 3`), the explicit separatrix
$q_0(t) = (\sqrt{2}\,\mathrm{sech}\,t, -\sqrt{2}\,\tanh t\,\mathrm{sech}\,t)$ has zero energy,
converges to $(0, 0)$ as $t \to \pm\infty$, and under forcing-damping
$g((x, y), s) = (0, \gamma\cos s - \delta y)$ yields the exact Melnikov integral
$M(t_0) = \gamma A_{\mathrm{duff}}\sin t_0 - \frac{4}{3}\delta$ with $A_{\mathrm{duff}} > 0$
and a simple zero whenever $|(4/3)\delta| < |\gamma A_{\mathrm{duff}}|$. -/
theorem duffingHomoclinic_melnikov_witness (γ δ : ℝ) :
    let H : ℝ × ℝ → ℝ := fun z ↦ (1 / 2) * ODE.planarEnergyE (-1) (-1) 3 z.1 z.2
    let q₀ : ℝ → ℝ × ℝ := fun t ↦
      (Real.sqrt 2 * (Real.cosh t)⁻¹, -Real.sqrt 2 * Real.tanh t * (Real.cosh t)⁻¹)
    let g : (ℝ × ℝ) × ℝ → ℝ × ℝ := fun (z, s) ↦ (0, γ * Real.cos s - δ * z.2)
    let A_duff : ℝ := Real.sqrt 2 * ∫ t : ℝ, (Real.cosh t)⁻¹ * Real.cos t
    ODE.IsPlanarSystemSol (-1) (-1) 3 (fun t ↦ (q₀ t).1) (fun t ↦ (q₀ t).2) ∧
      (∀ t : ℝ, H (q₀ t) = 0) ∧
      Tendsto q₀ atBot (𝓝 (0, 0)) ∧ Tendsto q₀ atTop (𝓝 (0, 0)) ∧
      0 < A_duff ∧
      (∀ t₀ : ℝ, melnikovFunction (sympGrad H) g q₀ t₀ =
        γ * A_duff * Real.sin t₀ - (4 / 3) * δ) ∧
      (γ ≠ 0 → |(4 / 3) * δ| < |γ * A_duff| →
        let t₀Star := Real.arcsin (((4 / 3) * δ) / (γ * A_duff))
        melnikovFunction (sympGrad H) g q₀ t₀Star = 0 ∧
        HasDerivAt (melnikovFunction (sympGrad H) g q₀) (γ * A_duff * Real.cos t₀Star) t₀Star ∧
        γ * A_duff * Real.cos t₀Star ≠ 0) := by
  dsimp only
  let H : ℝ × ℝ → ℝ := fun z ↦ (1 / 2) * ODE.planarEnergyE (-1) (-1) 3 z.1 z.2
  let q₀ : ℝ → ℝ × ℝ := fun t ↦
    (Real.sqrt 2 * (Real.cosh t)⁻¹, -Real.sqrt 2 * Real.tanh t * (Real.cosh t)⁻¹)
  let g : (ℝ × ℝ) × ℝ → ℝ × ℝ := fun (z, s) ↦ (0, γ * Real.cos s - δ * z.2)
  let A_duff : ℝ := Real.sqrt 2 * ∫ t : ℝ, (Real.cosh t)⁻¹ * Real.cos t
  have hx_der : ∀ t : ℝ, HasDerivAt (fun s ↦ (q₀ s).1) (q₀ t).2 t := fun t ↦
    ((Real.hasDerivAt_inv_cosh t).const_mul (Real.sqrt 2)).congr_deriv (by dsimp [q₀]; ring)
  have hy_der : ∀ t : ℝ,
      HasDerivAt (fun s ↦ (q₀ s).2) (ODE.planarForceQ (-1) (-1) 3 (q₀ t).1) t := fun t ↦ by
    have h1 := ((Real.hasDerivAt_tanh t).const_mul (-Real.sqrt 2)).mul
      (Real.hasDerivAt_inv_cosh t)
    refine h1.congr_deriv ?_
    have hc0 : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
    have hsq : Real.tanh t ^ 2 = 1 - 1 / Real.cosh t ^ 2 := by linarith [Real.one_sub_tanh_sq t]
    have hx_nonneg : 0 ≤ (q₀ t).1 := mul_nonneg (Real.sqrt_nonneg 2)
      (inv_pos.mpr (Real.cosh_pos t)).le
    have hforce : ODE.planarForceQ (-1) (-1) 3 (q₀ t).1 = (q₀ t).1 - (q₀ t).1 ^ 3 := by
      rw [ODE.planarForceQ_apply, ODE.signedPow_of_nonneg (by norm_num) hx_nonneg,
        show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      ring
    rw [hforce]; dsimp [q₀]
    have hr2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hr3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
      calc Real.sqrt 2 ^ 3 = Real.sqrt 2 ^ 2 * Real.sqrt 2 := by ring
        _ = 2 * Real.sqrt 2 := by rw [hr2]
    calc -Real.sqrt 2 * (1 / Real.cosh t ^ 2) * (Real.cosh t)⁻¹ +
          -Real.sqrt 2 * Real.tanh t * (-Real.tanh t * (Real.cosh t)⁻¹)
        = Real.sqrt 2 * (Real.cosh t)⁻¹ * (Real.tanh t ^ 2 - 1 / Real.cosh t ^ 2) := by ring
      _ = Real.sqrt 2 * (Real.cosh t)⁻¹ * (1 - 2 * (Real.cosh t)⁻¹ ^ 2) := by
          rw [hsq]; field_simp [hc0]; ring
      _ = Real.sqrt 2 * (Real.cosh t)⁻¹ - (Real.sqrt 2 * (Real.cosh t)⁻¹) ^ 3 := by
          rw [mul_pow, hr3]; ring
  have hsol : ODE.IsPlanarSystemSol (-1) (-1) 3 (fun t ↦ (q₀ t).1) (fun t ↦ (q₀ t).2) :=
    (ODE.isPlanarSystemSol_iff _ _ _ _ _).mpr fun t ↦ ⟨hx_der t, hy_der t⟩
  have hE0 : ∀ t : ℝ, H (q₀ t) = 0 := fun t ↦ by
    have hsq : Real.tanh t ^ 2 = 1 - (Real.cosh t)⁻¹ ^ 2 := by
      rw [inv_pow, ← one_div]; linarith [Real.one_sub_tanh_sq t]
    dsimp [H, q₀]
    rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg 2) (inv_pos.mpr (Real.cosh_pos t)).le),
      show (3 + 1 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hr2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hr4 : Real.sqrt 2 ^ 4 = 4 := by
      calc Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 := by ring
        _ = 4 := by rw [hr2]; norm_num
    simp_rw [mul_pow, neg_sq]; rw [hr2, hr4, hsq]; ring
  have hbot_inv : Tendsto (fun t : ℝ ↦ (Real.cosh t)⁻¹) atBot (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_cosh_atBot
  have htop_inv : Tendsto (fun t : ℝ ↦ (Real.cosh t)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_cosh_atTop
  have hbot : Tendsto q₀ atBot (𝓝 (0, 0)) := by
    simpa [q₀, nhds_prod_eq] using (tendsto_const_nhds (x := Real.sqrt 2) |>.mul hbot_inv).prodMk
      ((tendsto_const_nhds (x := -Real.sqrt 2) |>.mul Real.tendsto_tanh_atBot).mul hbot_inv)
  have htop : Tendsto q₀ atTop (𝓝 (0, 0)) := by
    simpa [q₀, nhds_prod_eq] using (tendsto_const_nhds (x := Real.sqrt 2) |>.mul htop_inv).prodMk
      ((tendsto_const_nhds (x := -Real.sqrt 2) |>.mul Real.tendsto_tanh_atTop).mul htop_inv)
  have hApos : 0 < A_duff := mul_pos (Real.sqrt_pos.mpr (by norm_num))
    duffing_integral_inv_cosh_cos_pos
  have hsymp : ∀ z : ℝ × ℝ, sympGrad H z = (z.2, ODE.planarForceQ (-1) (-1) 3 z.1) :=
    fun z ↦ (melnikovFunction_planarHamiltonian_eq (μ := -1) (ε := -1) (q := 3)
      (by norm_num)).1 z |>.2
  have h_ycos_int : Integrable (fun t ↦ (q₀ t).2 * Real.cos t) :=
    ((integrable_inv_cosh_mul (Real.continuous_tanh.mul Real.continuous_cos) fun t ↦ by
      change |Real.tanh t * Real.cos t| ≤ 1
      rw [abs_mul]; exact (mul_le_mul (abs_tanh_le_one t) (Real.abs_cos_le_one t)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)).const_mul (-Real.sqrt 2)).congr
      (Eventually.of_forall fun t ↦ by dsimp [q₀]; ring)
  have h_ysin_int : Integrable (fun t ↦ (q₀ t).2 * Real.sin t) :=
    ((integrable_inv_cosh_mul (Real.continuous_tanh.mul Real.continuous_sin) fun t ↦ by
      change |Real.tanh t * Real.sin t| ≤ 1
      rw [abs_mul]; exact (mul_le_mul (abs_tanh_le_one t) (Real.abs_sin_le_one t)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)).const_mul (-Real.sqrt 2)).congr
      (Eventually.of_forall fun t ↦ by dsimp [q₀]; ring)
  have h_xcos_int : Integrable (fun t ↦ (q₀ t).1 * Real.cos t) :=
    ((integrable_inv_cosh_mul Real.continuous_cos Real.abs_cos_le_one).const_mul
      (Real.sqrt 2)).congr (Eventually.of_forall fun t ↦ by dsimp [q₀]; ring)
  have h_ysq_int : Integrable (fun t ↦ (q₀ t).2 ^ 2) :=
    ((integrable_inv_cosh_mul
      ((Real.continuous_tanh.pow 2).mul (Real.continuous_cosh.inv₀ fun t ↦ (Real.cosh_pos t).ne'))
      fun t ↦ by
        change |Real.tanh t ^ 2 * (Real.cosh t)⁻¹| ≤ 1
        rw [abs_mul, abs_pow, abs_of_pos (inv_pos.mpr (Real.cosh_pos t))]
        have hinv1 : (Real.cosh t)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_cosh t)
        exact (mul_le_mul (pow_le_one₀ (abs_nonneg _) (abs_tanh_le_one t)) hinv1
          (by positivity) zero_le_one).trans_eq (one_mul 1))
      |>.const_mul 2).congr (Eventually.of_forall fun t ↦ by
        have hr2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        dsimp [q₀]
        rw [show (-Real.sqrt 2 * Real.tanh t * (Real.cosh t)⁻¹) ^ 2 =
          2 * ((Real.cosh t)⁻¹ * (Real.tanh t ^ 2 * (Real.cosh t)⁻¹)) by
          rw [mul_pow, mul_pow, neg_sq, hr2]; ring])
  have h_ycos_zero : ∫ t : ℝ, (q₀ t).2 * Real.cos t = 0 :=
    integral_odd_eq_zero h_ycos_int fun t ↦ by
      dsimp [q₀]; rw [Real.tanh_neg, Real.cosh_neg, Real.cos_neg]; ring
  have h_ibp : ∫ t : ℝ, (q₀ t).2 * Real.sin t + (q₀ t).1 * Real.cos t = 0 := by
    have hlim_bot : Tendsto (fun t ↦ (q₀ t).1 * Real.sin t) atBot (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr <| tendsto_of_tendsto_of_tendsto_of_le_of_le'
        tendsto_const_nhds (by
          simpa using (tendsto_const_nhds (x := Real.sqrt 2)).mul hbot_inv)
        (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Eventually.of_forall fun t ↦ by
          rw [Real.norm_eq_abs, abs_mul, show (q₀ t).1 = Real.sqrt 2 * (Real.cosh t)⁻¹ from rfl,
            abs_mul, abs_of_pos (Real.sqrt_pos.mpr (by norm_num)),
            abs_of_pos (inv_pos.mpr (Real.cosh_pos t))]
          exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one t))
    have hlim_top : Tendsto (fun t ↦ (q₀ t).1 * Real.sin t) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr <| tendsto_of_tendsto_of_tendsto_of_le_of_le'
        tendsto_const_nhds (by
          simpa using (tendsto_const_nhds (x := Real.sqrt 2)).mul htop_inv)
        (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Eventually.of_forall fun t ↦ by
          rw [Real.norm_eq_abs, abs_mul, show (q₀ t).1 = Real.sqrt 2 * (Real.cosh t)⁻¹ from rfl,
            abs_mul, abs_of_pos (Real.sqrt_pos.mpr (by norm_num)),
            abs_of_pos (inv_pos.mpr (Real.cosh_pos t))]
          exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one t))
    simpa using integral_of_hasDerivAt_of_tendsto
      (f' := fun t ↦ (q₀ t).2 * Real.sin t + (q₀ t).1 * Real.cos t)
      (fun t ↦ ((hx_der t).mul (Real.hasDerivAt_sin t)).congr_deriv (by ring))
      (h_ysin_int.add h_xcos_int) hlim_bot hlim_top
  have h_ysin_eq : ∫ t : ℝ, -(q₀ t).2 * Real.sin t = A_duff := by
    have hadd := integral_add h_ysin_int h_xcos_int
    rw [h_ibp] at hadd
    have hneg : ∫ t : ℝ, -(q₀ t).2 * Real.sin t = -∫ t : ℝ, (q₀ t).2 * Real.sin t := by
      simp_rw [neg_mul, integral_neg]
    have hx_eq : ∫ t : ℝ, (q₀ t).1 * Real.cos t = A_duff := by
      calc ∫ t : ℝ, (q₀ t).1 * Real.cos t
          = ∫ t : ℝ, Real.sqrt 2 * ((Real.cosh t)⁻¹ * Real.cos t) := by
              congr 1; ext t; dsimp [q₀]; ring
        _ = A_duff := by rw [integral_const_mul]
    linarith
  have h_ysq_eq : ∫ t : ℝ, (q₀ t).2 ^ 2 = 4 / 3 := by
    have hd : ∀ t : ℝ, HasDerivAt (fun s ↦ (2 / 3 : ℝ) * Real.tanh s ^ 3) ((q₀ t).2 ^ 2) t :=
      fun t ↦ by
        have h1 := ((Real.hasDerivAt_tanh t).pow 3).const_mul (2 / 3 : ℝ)
        refine h1.congr_deriv ?_
        have hr2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        dsimp [q₀]; rw [mul_pow, mul_pow, show (-Real.sqrt 2) ^ 2 = 2 by rw [neg_sq, hr2]]; ring
    have ht1 : Tendsto (fun t ↦ (2 / 3 : ℝ) * Real.tanh t ^ 3) atBot (𝓝 (-2 / 3)) := by
      simpa [show (2 / 3 : ℝ) * (-1) ^ 3 = -2 / 3 by norm_num] using
        (tendsto_const_nhds (x := (2 / 3 : ℝ))).mul (Real.tendsto_tanh_atBot.pow 3)
    have ht2 : Tendsto (fun t ↦ (2 / 3 : ℝ) * Real.tanh t ^ 3) atTop (𝓝 (2 / 3)) := by
      simpa using (tendsto_const_nhds (x := (2 / 3 : ℝ))).mul (Real.tendsto_tanh_atTop.pow 3)
    have hi := integral_of_hasDerivAt_of_tendsto hd h_ysq_int ht1 ht2
    linarith
  have hM_eq : ∀ t₀ : ℝ,
      melnikovFunction (sympGrad H) g q₀ t₀ = γ * A_duff * Real.sin t₀ - (4 / 3) * δ :=
    fun t₀ ↦ by
      let f₁ : ℝ → ℝ := fun t ↦ (γ * Real.cos t₀) * ((q₀ t).2 * Real.cos t)
      let f₂ : ℝ → ℝ := fun t ↦ (γ * Real.sin t₀) * (-(q₀ t).2 * Real.sin t)
      let f₃ : ℝ → ℝ := fun t ↦ δ * (q₀ t).2 ^ 2
      have hf₁ : Integrable f₁ := h_ycos_int.const_mul _
      have hf₂ : Integrable f₂ :=
        (h_ysin_int.neg.congr (Eventually.of_forall fun t ↦ (neg_mul _ _).symm)).const_mul _
      have hf₃ : Integrable f₃ := h_ysq_int.const_mul _
      have hint_eq : (fun t : ℝ ↦ sympWedge (sympGrad H (q₀ t)) (g (q₀ t, t + t₀))) =
          fun t ↦ f₁ t + f₂ t - f₃ t := by
        ext t; rw [sympWedge_apply, hsymp]
        change (q₀ t).2 * (γ * Real.cos (t + t₀) - δ * (q₀ t).2) -
          ODE.planarForceQ (-1) (-1) 3 (q₀ t).1 * 0 = f₁ t + f₂ t - f₃ t
        dsimp [f₁, f₂, f₃]; rw [Real.cos_add]; ring
      have hsub := (integral_sub (hf₁.add hf₂) hf₃).trans
        (congrArg (· - ∫ t, f₃ t) (integral_add hf₁ hf₂))
      rw [melnikovFunction_apply, hint_eq]; refine hsub.trans ?_
      simp only [f₁, f₂, f₃, integral_const_mul, h_ycos_zero, h_ysin_eq, h_ysq_eq]; ring
  refine ⟨hsol, hE0, hbot, htop, hApos, hM_eq, fun hγ hlt ↦ ?_⟩
  set r := ((4 / 3) * δ) / (γ * A_duff)
  have hga_ne : γ * A_duff ≠ 0 := mul_ne_zero hγ hApos.ne'
  have hr_abs : |r| < 1 := by
    dsimp [r]; rw [abs_div, div_lt_one (abs_pos.mpr hga_ne)]; exact hlt
  have hsin : Real.sin (Real.arcsin r) = r := Real.sin_arcsin
    (le_of_lt (abs_lt.mp hr_abs).1) (le_of_lt (abs_lt.mp hr_abs).2)
  have hM0 : melnikovFunction (sympGrad H) g q₀ (Real.arcsin r) = 0 := by
    rw [hM_eq, hsin]; dsimp [r]; field_simp [hga_ne]; ring
  have hMd : HasDerivAt (melnikovFunction (sympGrad H) g q₀)
      (γ * A_duff * Real.cos (Real.arcsin r)) (Real.arcsin r) :=
    ((Real.hasDerivAt_sin (Real.arcsin r)).const_mul (γ * A_duff)).sub_const ((4 / 3) * δ)
      |>.congr_of_eventuallyEq (Eventually.of_forall fun t₀ ↦ hM_eq t₀)
  have hcos_pos : 0 < Real.cos (Real.arcsin r) := by
    rw [Real.cos_arcsin]; exact Real.sqrt_pos.mpr (by nlinarith [sq_abs r, abs_nonneg r])
  exact ⟨hM0, hMd, mul_ne_zero hga_ne hcos_pos.ne'⟩

end MelnikovSplitting

end Dynamics

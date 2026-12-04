/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.HomogeneousBoltzmann.Defs
public import PaperLib.Meta.Megatheorem

import PaperLib.Analysis.PDE.HomogeneousBoltzmann.Basic
import PaperLib.Analysis.PDE.HomogeneousBoltzmann.CutoffUniqueness
import PaperLib.Analysis.PDE.HomogeneousBoltzmann.Maxwellian
import PaperLib.Analysis.PDE.HomogeneousBoltzmann.Povzner

/-!
# Spatially Homogeneous 3D Boltzmann Equation: Well-Posedness & Moment Propagation Pillars

Well-posedness `megatheorem` declarations, `@[megatheorem_corollary]` consequences, unconditional
uniform Povzner moment propagation, and base-case / hypothesis-sharpness results proved under
standard Lean axioms for the spatially homogeneous Boltzmann equation on $\mathbb{R}^3$
(`PaperLib.Analysis.PDE.HomogeneousBoltzmann.VelSpace3`) with cutoff and non-cutoff hard-potential
collision kernels ($\gamma \in (0, 1]$):

1. **Prescribed increasing kinetic energy for general cutoff hard potentials**
   (`luWennberg_cutoff_exists_increasing_kineticEnergy`, `\label{thm:hb-lu-wennberg-cutoff}`):
   Lu–Wennberg (2002, *Nonlinear Anal. Real World Appl.* 3(2), 243–258, Theorem 1,
   `doi:10.1016/s1468-1218(01)00026-8`) and Wennberg (1999, *J. Statist. Phys.* 95(1–2), 469–477)
   existence of nonnegative weak solutions in $C([0, \infty); L^1_2(\mathbb{R}^3))$ realizing any
   continuous nondecreasing kinetic energy profile $E(t)$ on $[0, \infty)$ with $E(0) = E(f_0)$
   whenever $\int f_0 > 0$, for any cutoff hard-potential kernel $(\gamma, b)$
   ($\gamma \in (0, 1]$).
2. **Cutoff hard-potential global well-posedness and hard-sphere specialization**
   (`mischlerWennberg_cutoff_wellPosed`, `\label{thm:hb-mischler-wennberg}`,
   `hardSphere_wellPosed`, `\label{cor:hb-hardsphere-wellposed}`,
   `luWennberg_exists_increasing_kineticEnergy`, `\label{thm:hb-lu-wennberg}`, and
   `exists_hardSphere_nonUnique_without_energyConservation`,
   `\label{cor:hb-hardsphere-nonunique}`): both `luWennberg_exists_increasing_kineticEnergy` and
   `mischlerWennberg_cutoff_wellPosed` are proved as `@[megatheorem_corollary]` consequences of
   `luWennberg_cutoff_exists_increasing_kineticEnergy` together with our unconditional
   standard-axioms global uniqueness theorem `mischlerWennberg_cutoff_unique` (from
   `PaperLib.Analysis.PDE.HomogeneousBoltzmann.CutoffUniqueness`) and zero-mass base case
   `cutoff_wellPosed_of_ae_zero`.
3. **Non-cutoff hard-potential weak existence** (`villani_nonCutoff_weakSolution_exists`,
   `\label{thm:hb-villani-noncutoff}`): Villani (1998, Section 4, Theorem 1; 2002, Chapter 2,
   Theorem 9(ii)) and Lu–Mouhot (2012, Theorem 1.2 and Corollary 1.4) global existence of
   conservative weak solutions in $L^\infty([0, \infty); L^1_q(\mathbb{R}^3))$ ($q \ge 2$) for
   moderate first-order grazing singularities $\theta b(\cos\theta)\sin\theta \in L^1(0, \pi)$.
4. **Uniform Povzner moment propagation** (`povzner_uniform_moment_propagation`,
   `\label{thm:hb-povzner-uniform}`, proved unconditionally under standard Lean axioms, and
   `exists_nonCutoff_family_with_uniform_moment_bound`, `\label{cor:hb-noncutoff-family}`):
   Povzner (1962), Elmroth (1983), Desvillettes (1993), Mischler–Wennberg (1999), Villani (2002),
   and Lu–Mouhot (2012) global-in-time $L^1_p$ ($p > 2$) moment bound uniform across any
   $(\gamma_0, c_0, \kappa_0)$-coercive hard-potential kernel class.
5. **Base cases, non-degenerate witnesses, and hypothesis sharpness (standard Lean axioms)**:
   - `cutoff_wellPosed_of_ae_zero` (unmarked, standard axioms): unconditional existence and
     uniqueness on $f_0 =_{\mathrm{a.e.}} 0$ for every cutoff hard-potential kernel.
   - `exists_stationary_cutoff_increasing_energy_gaussianMaxwellian` (unmarked, standard axioms):
     unconditional base case for `luWennberg_cutoff_exists_increasing_kineticEnergy` on
     `gaussianMaxwellian` with constant energy profile for every cutoff hard-potential kernel.
   - `exists_stationary_conservativeNonCutoffSol_gaussianMaxwellian` (unmarked, standard axioms):
     unconditional global conservative non-cutoff solution for `gaussianMaxwellian`.
   - `not_exists_increasing_cutoff_energy_of_ae_zero` and
     `not_exists_increasing_hardSphere_energy_of_ae_zero` (unmarked, standard axioms): refute
     `luWennberg_cutoff_exists_increasing_kineticEnergy` and
     `luWennberg_exists_increasing_kineticEnergy` when the positive-mass hypothesis
     $0 < \int f_0$ is omitted, paired with an unconditional Gaussian Maxwellian witness `example`.
   - `not_exists_conservativeNonCutoffSol_below_l1_two` (unmarked, standard axioms): refutes
     existence of conservative cutoff or non-cutoff solutions when $q \ge 2$ is weakened to
     $q = 11/9 < 3/2$.

## References

* L. Arkeryd, *On the Boltzmann equation*, Arch. Ration. Mech. Anal. 45 (1972), 1–16,
  `doi:10.1007/bf00253392`.
* L. Arkeryd, *On the Boltzmann equation part II: The full initial value problem*,
  Arch. Ration. Mech. Anal. 45 (1972), `doi:10.1007/bf00253393`.
* C. Cercignani, *The Boltzmann Equation and Its Applications*, Springer, 1988,
  `doi:10.1007/978-1-4612-1039-9`.
* C. Cercignani, R. Illner, and M. Pulvirenti, *The Mathematical Theory of Dilute Gases*,
  Springer, 1994, `doi:10.1007/978-1-4419-8524-8`.
* L. Desvillettes, *Some applications of the method of moments for the homogeneous Boltzmann and
  Kac equations*, Arch. Ration. Mech. Anal. 123 (1993), `doi:10.1007/bf00375586`.
* T. Elmroth, *Global boundedness of moments of solutions of the Boltzmann equation for forces of
  infinite range*, Arch. Ration. Mech. Anal. 82 (1983), `doi:10.1007/bf00251722`.
* X. Lu and C. Mouhot, *On measure solutions of the Boltzmann equation, part I: Moment production
  and stability estimates*, J. Differential Equations 252 (2012), no. 4, 3305–3363,
  `doi:10.1016/j.jde.2011.10.021`.
* X. Lu and B. Wennberg, *Solutions with increasing energy for the spatially homogeneous Boltzmann
  equation*, Nonlinear Anal. Real World Appl. 3 (2002), no. 2, 243–258, Theorem 1,
  `doi:10.1016/s1468-1218(01)00026-8`.
* S. Mischler and B. Wennberg, *On the spatially homogeneous Boltzmann equation*,
  Ann. Inst. H. Poincaré C Anal. Non Linéaire 16 (1999), no. 4, 467–501,
  `doi:10.1016/s0294-1449(99)80025-0`.
* C. Villani, *On a new class of weak solutions to the spatially homogeneous Boltzmann and Landau
  equations*, Arch. Ration. Mech. Anal. 143 (1998), 273–307, `doi:10.1007/s002050050106`.
* C. Villani, *A review of mathematical topics in collisional kinetic theory*, Handbook of
  Mathematical Fluid Dynamics, Vol. I, Elsevier, 2002, `doi:10.1016/s1874-5792(02)80004-0`.
* B. Wennberg, *An example of nonuniqueness for solutions to the homogeneous Boltzmann equation*,
  J. Statist. Phys. 95 (1999), no. 1–2, 469–477.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology

namespace PaperLib.Analysis.PDE.HomogeneousBoltzmann

/-! ### 1. Cutoff hard-potential well-posedness and energy-violation non-uniqueness -/

/-- **Lu–Wennberg (2002, Theorem 1); Wennberg (1999)**: For any cutoff hard-potential collision
kernel $(\gamma, b)$ ($\gamma \in (0, 1]$), any initial datum $0 \le f_0 \in L^1_2(\mathbb{R}^3)$
with strictly positive mass $\int_{\mathbb{R}^3} f_0(v)\,dv > 0$, and any continuous nondecreasing
energy profile $E \colon \mathbb{R} \to \mathbb{R}$ on $[0, \infty)$ satisfying
$E(0) = \int_{\mathbb{R}^3} \|v\|^2 f_0(v)\,dv$, there exists a nonnegative weak solution
$f \in C([0, \infty); L^1_2(\mathbb{R}^3))$ of the spatially homogeneous 3D Boltzmann equation with
kernel $B_{\gamma, b}$ and initial datum $f_0$ whose kinetic energy satisfies $E(f(t)) = E(t)$ for
all $t \ge 0$.

Refs: X. Lu and B. Wennberg, *Solutions with increasing energy for the spatially homogeneous
Boltzmann equation*, Nonlinear Anal. Real World Appl. 3 (2002), no. 2, 243–258, Theorem 1,
`doi:10.1016/s1468-1218(01)00026-8`; B. Wennberg, *An example of nonuniqueness for solutions to the
homogeneous Boltzmann equation*, J. Statist. Phys. 95 (1999), no. 1–2, 469–477. -/
megatheorem luWennberg_cutoff_exists_increasing_kineticEnergy {γ : ℝ} {b : ℝ → ℝ}
    (hb : IsCutoffHardPotentialKernel γ b) {f₀ : VelSpace3 → ℝ}
    (hf₀_nn : 0 ≤ᵐ[volume] f₀) (hf₀_mom : MemWeightedVelL1 2 f₀)
    (hf₀_mass : 0 < ∫ v, f₀ v) {E : ℝ → ℝ}
    (hE_cont : ContinuousOn E (Ici 0)) (hE_mono : MonotoneOn E (Ici 0))
    (hE0 : E 0 = velKineticEnergy f₀) :
    ∃ f : ℝ → VelSpace3 → ℝ,
      (∀ t ≥ (0 : ℝ), 0 ≤ᵐ[volume] f t) ∧
        IsContWeightedVelL1 2 f ∧
        IsWeakHomogBoltzmannSol (sigmaFactorizedKernel γ b) f₀ f ∧
        ∀ t ≥ (0 : ℝ), velKineticEnergy (f t) = E t

private lemma cutoff_wellPosed_of_ae_zero_aux (γ : ℝ) (b : ℝ → ℝ) {f₀ : VelSpace3 → ℝ}
    (hf₀_zero : f₀ =ᵐ[volume] 0) :
    ∃ f : ℝ → VelSpace3 → ℝ, IsEnergyPreservingCutoffSol γ b f₀ f ∧
      ∀ g : ℝ → VelSpace3 → ℝ, IsEnergyPreservingCutoffSol γ b f₀ g →
        ∀ t ≥ (0 : ℝ), g t =ᵐ[volume] f t := by
  have hf₀_sq : Integrable (fun v ↦ ‖v‖ ^ 2 * f₀ v) :=
    (integrable_zero VelSpace3 ℝ volume).congr
      (hf₀_zero.symm.mono fun v hv ↦ by dsimp only [Pi.zero_apply] at hv ⊢; rw [← hv, mul_zero])
  have hf₀_E : velKineticEnergy f₀ = 0 := by
    rw [velKineticEnergy_def]
    exact (integral_congr_ae (hf₀_zero.mono fun v hv ↦ by
      dsimp only [Pi.zero_apply] at hv ⊢; rw [hv, mul_zero])).trans (integral_zero VelSpace3 ℝ)
  refine ⟨fun _ ↦ 0, ?_, ?_⟩
  · refine ⟨fun _ _ ↦ Filter.Eventually.of_forall fun _ ↦ le_rfl,
      ⟨fun _ _ ↦ memWeightedVelL1_zero 2, fun t₀ _ ↦ ?_⟩, ?_,
      ⟨hf₀_sq, fun _ _ ↦ ⟨by simp, by simp [velKineticEnergy_zero, hf₀_E]⟩⟩⟩
    · refine tendsto_const_nhds.congr fun _ ↦ ?_
      change 0 = weightedVelL1Norm 2 (fun v ↦ (0 : ℝ) - 0)
      have hz : (fun _ : VelSpace3 ↦ (0 : ℝ) - 0) = 0 := funext fun _ ↦ sub_self 0
      rw [hz, weightedVelL1Norm_zero]
    · intro ψ _ t _
      refine ⟨fun _ _ ↦ by simp, by simp, by simp, ?_⟩
      have h0 : ∫ v, ψ 0 v * f₀ v = 0 :=
        (integral_congr_ae (hf₀_zero.mono fun v hv ↦ by
          dsimp only [Pi.zero_apply] at hv ⊢; rw [hv, mul_zero])).trans (integral_zero VelSpace3 ℝ)
      simp [h0]
  · intro g hg t ht
    exact ae_eq_zero_of_isWeakHomogBoltzmannSol_zero hf₀_zero hg.1
      (fun τ hτ ↦ (hg.2.1.1 τ hτ).integrable zero_le_two) hg.2.2.1 t ht

/-- **Arkeryd (1972); Mischler–Wennberg (1999)**: Global existence and uniqueness of nonnegative
kinetic-energy-preserving weak solutions in $C([0, \infty); L^1_2(\mathbb{R}^3))$ for the
spatially homogeneous 3D Boltzmann equation with any cutoff hard-potential kernel $(\gamma, b)$
($\gamma \in (0, 1]$) and initial datum $0 \le f_0 \in L^1_2(\mathbb{R}^3)$. -/
@[megatheorem_corollary]
theorem mischlerWennberg_cutoff_wellPosed {γ : ℝ} {b : ℝ → ℝ}
    (hb : IsCutoffHardPotentialKernel γ b) {f₀ : VelSpace3 → ℝ}
    (hf₀_nn : 0 ≤ᵐ[volume] f₀) (hf₀_mom : MemWeightedVelL1 2 f₀) :
    ∃ f : ℝ → VelSpace3 → ℝ, IsEnergyPreservingCutoffSol γ b f₀ f ∧
      ∀ g : ℝ → VelSpace3 → ℝ, IsEnergyPreservingCutoffSol γ b f₀ g →
        ∀ t ≥ (0 : ℝ), g t =ᵐ[volume] f t := by
  have hmass_nn : 0 ≤ ∫ v, f₀ v := integral_nonneg_of_ae hf₀_nn
  by_cases hmass0 : ∫ v, f₀ v = 0
  · exact cutoff_wellPosed_of_ae_zero_aux γ b
      ((integral_eq_zero_iff_of_nonneg_ae hf₀_nn (hf₀_mom.integrable zero_le_two)).mp hmass0)
  · have hmass_pos : 0 < ∫ v, f₀ v := lt_of_le_of_ne hmass_nn (Ne.symm hmass0)
    obtain ⟨f, hf_nn, hf_cont, hf_sol, hf_E⟩ :=
      luWennberg_cutoff_exists_increasing_kineticEnergy hb hf₀_nn hf₀_mom hmass_pos
        (E := fun _ ↦ velKineticEnergy f₀) continuousOn_const
        (fun _ _ _ _ _ ↦ le_rfl) rfl
    have hf : IsEnergyPreservingCutoffSol γ b f₀ f :=
      ⟨hf_nn, hf_cont, hf_sol,
        ⟨hf₀_mom.integrable_mul_norm_sq le_rfl, fun t ht ↦
          ⟨(hf_cont.1 t ht).integrable_mul_norm_sq le_rfl, hf_E t ht⟩⟩⟩
    exact ⟨f, hf, fun g hg ↦ mischlerWennberg_cutoff_unique hb hf₀_nn hf₀_mom hf hg⟩

/-- **Hard-sphere global existence and uniqueness**: for every $0 \le f_0 \in L^1_2(\mathbb{R}^3)$,
there exists an energy-preserving weak solution $f \in C([0, \infty); L^1_2(\mathbb{R}^3))$ of the
spatially homogeneous hard-sphere Boltzmann equation, unique up to almost-everywhere equality on
$\mathbb{R}^3$ at every $t \ge 0$. -/
@[megatheorem_corollary]
theorem hardSphere_wellPosed {f₀ : VelSpace3 → ℝ}
    (hf₀_nn : 0 ≤ᵐ[volume] f₀) (hf₀_mom : MemWeightedVelL1 2 f₀) :
    ∃ f : ℝ → VelSpace3 → ℝ, IsEnergyPreservingHardSphereSol f₀ f ∧
      ∀ g : ℝ → VelSpace3 → ℝ, IsEnergyPreservingHardSphereSol f₀ g →
        ∀ t ≥ (0 : ℝ), g t =ᵐ[volume] f t := by
  obtain ⟨f, hf, huniq⟩ :=
    mischlerWennberg_cutoff_wellPosed isCutoffHardPotentialKernel_hardSphere hf₀_nn hf₀_mom
  exact ⟨f, (isEnergyPreservingCutoffSol_hardSphere_iff f₀ f).mp hf,
    fun g hg ↦ huniq g ((isEnergyPreservingCutoffSol_hardSphere_iff f₀ g).mpr hg)⟩

/-- **Wennberg (1999); Lu–Wennberg (2002)**: For any $0 \le f_0 \in L^1_2(\mathbb{R}^3)$ with
strictly positive mass $\int_{\mathbb{R}^3} f_0(v)\,dv > 0$ and any continuous nondecreasing
energy profile $E \colon \mathbb{R} \to \mathbb{R}$ on $[0, \infty)$ satisfying
$E(0) = \int_{\mathbb{R}^3} \|v\|^2 f_0(v)\,dv$, there exists a nonnegative weak solution
$f \in C([0, \infty); L^1_2(\mathbb{R}^3))$ of the spatially homogeneous hard-sphere Boltzmann
equation with initial datum $f_0$ whose kinetic energy satisfies $E(f(t)) = E(t)$ for all
$t \ge 0$.

Refs: B. Wennberg, *An example of nonuniqueness for solutions to the homogeneous Boltzmann
equation*, J. Statist. Phys. 95 (1999), no. 1–2, 469–477; X. Lu and B. Wennberg, *Solutions with
increasing energy for the spatially homogeneous Boltzmann equation*, Nonlinear Anal. Real World
Appl. 3 (2002), no. 2, 243–258, Theorem 1. -/
@[megatheorem_corollary]
theorem luWennberg_exists_increasing_kineticEnergy {f₀ : VelSpace3 → ℝ}
    (hf₀_nn : 0 ≤ᵐ[volume] f₀) (hf₀_mom : MemWeightedVelL1 2 f₀)
    (hf₀_mass : 0 < ∫ v, f₀ v) {E : ℝ → ℝ}
    (hE_cont : ContinuousOn E (Ici 0)) (hE_mono : MonotoneOn E (Ici 0))
    (hE0 : E 0 = velKineticEnergy f₀) :
    ∃ f : ℝ → VelSpace3 → ℝ,
      (∀ t ≥ (0 : ℝ), 0 ≤ᵐ[volume] f t) ∧
        IsContWeightedVelL1 2 f ∧
        IsWeakHomogBoltzmannSol hardSphereKernel3D f₀ f ∧
        ∀ t ≥ (0 : ℝ), velKineticEnergy (f t) = E t := by
  obtain ⟨f, hf_nn, hf_cont, hf_sol, hf_E⟩ :=
    luWennberg_cutoff_exists_increasing_kineticEnergy isCutoffHardPotentialKernel_hardSphere
      hf₀_nn hf₀_mom hf₀_mass hE_cont hE_mono hE0
  refine ⟨f, hf_nn, hf_cont, ?_, hf_E⟩
  simpa only [isWeakHomogBoltzmannSol_iff, sigmaWeakCollisionForm_hardSphere_eq] using hf_sol

/-- **Non-uniqueness of hard-sphere weak solutions without kinetic-energy conservation**: for every
$0 \le f_0 \in L^1_2(\mathbb{R}^3)$ with $\int_{\mathbb{R}^3} f_0(v)\,dv > 0$, there exist two
nonnegative weak solutions $f, g \in C([0, \infty); L^1_2(\mathbb{R}^3))$ with initial datum $f_0$
such that $f$ preserves kinetic energy, $g$ violates kinetic-energy conservation, and $f(t)$ and
$g(t)$ disagree on a set of positive measure at every strictly positive time $t > 0$. -/
@[megatheorem_corollary]
theorem exists_hardSphere_nonUnique_without_energyConservation {f₀ : VelSpace3 → ℝ}
    (hf₀_nn : 0 ≤ᵐ[volume] f₀) (hf₀_mom : MemWeightedVelL1 2 f₀)
    (hf₀_mass : 0 < ∫ v, f₀ v) :
    ∃ f g : ℝ → VelSpace3 → ℝ,
      IsEnergyPreservingHardSphereSol f₀ f ∧
        (∀ t ≥ (0 : ℝ), 0 ≤ᵐ[volume] g t) ∧
        IsContWeightedVelL1 2 g ∧
        IsWeakHomogBoltzmannSol hardSphereKernel3D f₀ g ∧
        ¬ PreservesVelKineticEnergy f₀ g ∧
        ∀ t > (0 : ℝ), ¬ (f t =ᵐ[volume] g t) := by
  obtain ⟨f, hf, _⟩ := hardSphere_wellPosed hf₀_nn hf₀_mom
  let E : ℝ → ℝ := fun t ↦ velKineticEnergy f₀ + t
  have hE_cont : ContinuousOn E (Ici 0) :=
    (continuous_const.add continuous_id).continuousOn
  have hE_mono : MonotoneOn E (Ici 0) :=
    fun _ _ _ _ hab ↦ by dsimp only [E]; linarith
  have hE0 : E 0 = velKineticEnergy f₀ := add_zero _
  obtain ⟨g, hg_nn, hg_cont, hg_sol, hg_E⟩ :=
    luWennberg_exists_increasing_kineticEnergy hf₀_nn hf₀_mom hf₀_mass hE_cont hE_mono hE0
  refine ⟨f, g, hf, hg_nn, hg_cont, hg_sol, ?_, ?_⟩
  · intro hg_pres
    have h1 := (hg_pres.2 1 zero_le_one).2
    have h2 := hg_E 1 zero_le_one
    dsimp only [E] at h2
    linarith
  · intro t ht h_ae
    have hf_E : velKineticEnergy (f t) = velKineticEnergy f₀ := (hf.2.2.2.2 t ht.le).2
    have hg_Et : velKineticEnergy (g t) = velKineticEnergy f₀ + t := hg_E t ht.le
    have h_eq : velKineticEnergy (f t) = velKineticEnergy (g t) := by
      rw [velKineticEnergy_def, velKineticEnergy_def]
      exact integral_congr_ae (h_ae.mono fun v hv ↦ by dsimp only; rw [hv])
    linarith

/-! ### 2. Non-cutoff weak existence and uniform Povzner moment propagation -/

/-- **Villani (1998, 2002); Lu–Mouhot (2012)**: Global existence of a conservative weak solution
$f \in L^\infty([0, \infty); L^1_q(\mathbb{R}^3))$ ($q \ge 2$) preserving kinetic energy and having
nonincreasing Boltzmann entropy for any non-cutoff hard-potential kernel $(\gamma, b)$ with
moderate first-order grazing singularity $\theta b(\cos\theta)\sin\theta \in L^1(0, \pi)$ and
initial datum $0 \le f_0 \in L^1_q(\mathbb{R}^3)$ with finite Boltzmann entropy. -/
megatheorem villani_nonCutoff_weakSolution_exists {γ : ℝ} {b : ℝ → ℝ}
    (hb : IsNonCutoffHardPotentialKernel γ b) {q : ℝ} (hq : 2 ≤ q)
    {f₀ : VelSpace3 → ℝ} (hf₀_nn : 0 ≤ᵐ[volume] f₀)
    (hf₀_mom : MemWeightedVelL1 q f₀) (hf₀_ent : HasFiniteVelEntropy f₀) :
    ∃ f : ℝ → VelSpace3 → ℝ, IsConservativeNonCutoffSol γ b q f₀ f

/-- **Uniform Povzner moment propagation** (Povzner 1962; Elmroth 1983; Desvillettes 1993;
Mischler–Wennberg 1999; Villani 2002; Lu–Mouhot 2012): For fixed parameters
$0 < \gamma_0 \le 1$, $c_0 > 0$, $\kappa_0 > 0$, and $p > 2$, and any nonnegative initial datum
$f_0 \in L^1_p(\mathbb{R}^3)$, there exists a constant $C_p \ge 0$ independent of $(\gamma, b)$,
$f$, and $t \ge 0$ such that every nonnegative kinetic-energy-preserving weak solution
$f \in L^\infty([0, \infty); L^1_2(\mathbb{R}^3))$ with a $(\gamma_0, c_0, \kappa_0)$-uniformly
coercive hard-potential kernel $(\gamma, b)$ satisfies $f(t) \in L^1_p(\mathbb{R}^3)$ and
$\|f(t)\|_{L^1_p} \le C_p$ for all $t \ge 0$. -/
theorem povzner_uniform_moment_propagation {γ₀ c₀ κ₀ p : ℝ}
    (hγ₀ : 0 < γ₀) (hγ₀1 : γ₀ ≤ 1) (hc₀ : 0 < c₀) (hκ₀ : 0 < κ₀) (hp : 2 < p)
    {f₀ : VelSpace3 → ℝ} (hf₀_nn : 0 ≤ᵐ[volume] f₀) (hf₀_mom : MemWeightedVelL1 p f₀) :
    ∃ Cp ≥ (0 : ℝ), ∀ (γ : ℝ) (b : ℝ → ℝ), IsUniformCoerciveKernel γ₀ c₀ κ₀ γ b →
      ∀ f : ℝ → VelSpace3 → ℝ,
        (∀ t ≥ (0 : ℝ), 0 ≤ᵐ[volume] f t) →
        IsLInftyWeightedVelL1 2 f →
        IsWeakHomogBoltzmannSol (sigmaFactorizedKernel γ b) f₀ f →
        PreservesVelKineticEnergy f₀ f →
        ∀ t ≥ (0 : ℝ), MemWeightedVelL1 p (f t) ∧ weightedVelL1Norm p (f t) ≤ Cp :=
  povzner_uniform_moment_bound hγ₀ hγ₀1 hc₀ hκ₀ hp hf₀_nn hf₀_mom

/-- **Uniform moment-bounded non-cutoff solution families**: for any family
$\{(\gamma_i, b_i)\}_{i \in \iota}$ in the $(\gamma_0, c_0, \kappa_0)$-uniformly coercive
hard-potential class, any $p > 2$, and any initial datum $0 \le f_0 \in L^1_p(\mathbb{R}^3)$ with
finite Boltzmann entropy, there exist conservative non-cutoff weak solutions
$f_i \in L^\infty([0, \infty); L^1_p(\mathbb{R}^3))$ and a uniform constant $C_p \ge 0$ such that
$\|f_i(t)\|_{L^1_p} \le C_p$ for every $i \in \iota$ and $t \ge 0$. -/
@[megatheorem_corollary]
theorem exists_nonCutoff_family_with_uniform_moment_bound {ι : Type*}
    {γ₀ c₀ κ₀ p : ℝ} (hγ₀ : 0 < γ₀) (hγ₀1 : γ₀ ≤ 1) (hc₀ : 0 < c₀) (hκ₀ : 0 < κ₀)
    (hp : 2 < p) {γ : ι → ℝ} {b : ι → ℝ → ℝ}
    (hb : ∀ i, IsUniformCoerciveKernel γ₀ c₀ κ₀ (γ i) (b i))
    {f₀ : VelSpace3 → ℝ} (hf₀_nn : 0 ≤ᵐ[volume] f₀)
    (hf₀_mom : MemWeightedVelL1 p f₀) (hf₀_ent : HasFiniteVelEntropy f₀) :
    ∃ (f : ι → ℝ → VelSpace3 → ℝ) (Cp : ℝ), 0 ≤ Cp ∧
      (∀ i, IsConservativeNonCutoffSol (γ i) (b i) p f₀ (f i)) ∧
      ∀ i, ∀ t ≥ (0 : ℝ), weightedVelL1Norm p (f i t) ≤ Cp := by
  have hex : ∀ i, ∃ g : ℝ → VelSpace3 → ℝ, IsConservativeNonCutoffSol (γ i) (b i) p f₀ g :=
    fun i ↦ villani_nonCutoff_weakSolution_exists (hb i).1 hp.le hf₀_nn hf₀_mom hf₀_ent
  choose f hf using hex
  obtain ⟨Cp, hCp0, hCp⟩ :=
    povzner_uniform_moment_propagation hγ₀ hγ₀1 hc₀ hκ₀ hp hf₀_nn hf₀_mom
  refine ⟨f, Cp, hCp0, hf, fun i t ht ↦ ?_⟩
  exact (hCp (γ i) (b i) (hb i) (f i) (hf i).1 ((hf i).2.1.of_le hp.le)
    (hf i).2.2.1 (hf i).2.2.2.1 t ht).2

/-! ### 3. Unmarked base cases and hypothesis-sharpness counterexamples (standard axioms) -/

/-- **Base case for `mischlerWennberg_cutoff_wellPosed` (standard axioms)**: when $f_0 = 0$ almost
everywhere on $\mathbb{R}^3$, global existence and uniqueness of the energy-preserving cutoff
solution hold unconditionally under standard Lean axioms for every kernel $(\gamma, b)$. -/
theorem cutoff_wellPosed_of_ae_zero (γ : ℝ) (b : ℝ → ℝ) {f₀ : VelSpace3 → ℝ}
    (hf₀_zero : f₀ =ᵐ[volume] 0) :
    ∃ f : ℝ → VelSpace3 → ℝ, IsEnergyPreservingCutoffSol γ b f₀ f ∧
      ∀ g : ℝ → VelSpace3 → ℝ, IsEnergyPreservingCutoffSol γ b f₀ g →
        ∀ t ≥ (0 : ℝ), g t =ᵐ[volume] f t :=
  cutoff_wellPosed_of_ae_zero_aux γ b hf₀_zero

/-- **Base case for `luWennberg_cutoff_exists_increasing_kineticEnergy` (standard axioms)**: for
every cutoff hard-potential kernel $(\gamma, b)$, the stationary Gaussian Maxwellian
$f(t, v) = \exp(-\|v\|^2)$ realizes the constant energy profile $E(t) \equiv E(M)$ with strictly
positive mass and kinetic energy, proved unconditionally under standard Lean axioms. -/
theorem exists_stationary_cutoff_increasing_energy_gaussianMaxwellian {γ : ℝ} {b : ℝ → ℝ}
    (hb : IsCutoffHardPotentialKernel γ b) :
    ∃ f : ℝ → VelSpace3 → ℝ,
      (∀ t ≥ (0 : ℝ), 0 ≤ᵐ[volume] f t) ∧
        IsContWeightedVelL1 2 f ∧
        IsWeakHomogBoltzmannSol (sigmaFactorizedKernel γ b) gaussianMaxwellian f ∧
        (∀ t ≥ (0 : ℝ), velKineticEnergy (f t) = velKineticEnergy gaussianMaxwellian) ∧
        0 < ∫ v, f 0 v ∧ 0 < velKineticEnergy (f 0) :=
  have hM := isEnergyPreservingCutoffSol_gaussianMaxwellian hb
  ⟨fun _ ↦ gaussianMaxwellian, hM.1, hM.2.1, hM.2.2.1, fun _ _ ↦ rfl,
    integral_gaussianMaxwellian_pos, velKineticEnergy_gaussianMaxwellian_pos⟩

/-- **Nontrivial base case for `villani_nonCutoff_weakSolution_exists` (standard axioms)**: for
every non-cutoff hard-potential kernel $(\gamma, b)$ and every $q \ge 2$, the stationary Maxwellian
$f(t, v) = \exp(-\|v\|^2)$ is a conservative non-cutoff weak solution in
$L^\infty([0, \infty); L^1_q(\mathbb{R}^3))$ with strictly positive mass and kinetic energy, proved
unconditionally under standard Lean axioms. -/
theorem exists_stationary_conservativeNonCutoffSol_gaussianMaxwellian {γ : ℝ} {b : ℝ → ℝ}
    (hb : IsNonCutoffHardPotentialKernel γ b) (q : ℝ) :
    ∃ f : ℝ → VelSpace3 → ℝ,
      IsConservativeNonCutoffSol γ b q gaussianMaxwellian f ∧
        0 < ∫ v, f 0 v ∧ 0 < velKineticEnergy (f 0) :=
  ⟨fun _ ↦ gaussianMaxwellian,
    isConservativeNonCutoffSol_gaussianMaxwellian hb q,
    integral_gaussianMaxwellian_pos,
    velKineticEnergy_gaussianMaxwellian_pos⟩

/-- **Sharpness counterexample for `luWennberg_cutoff_exists_increasing_kineticEnergy`**: for every
cutoff kernel $(\gamma, b)$, when the positive-mass hypothesis $0 < \int f_0$ is omitted
($f_0 = 0$), the continuous strictly increasing profile $E(t) = t$ satisfies $E(0) = E(f_0) = 0$,
yet no nonnegative weak solution $f \in C([0, \infty); L^1_2(\mathbb{R}^3))$ can realize
$E(f(t)) = E(t)$ for all $t \ge 0$. -/
theorem not_exists_increasing_cutoff_energy_of_ae_zero (γ : ℝ) (b : ℝ → ℝ) :
    ∃ (f₀ : VelSpace3 → ℝ) (E : ℝ → ℝ),
      0 ≤ᵐ[volume] f₀ ∧ MemWeightedVelL1 2 f₀ ∧
        ContinuousOn E (Ici 0) ∧ MonotoneOn E (Ici 0) ∧ E 0 = velKineticEnergy f₀ ∧
        ¬ ∃ f : ℝ → VelSpace3 → ℝ,
          (∀ t ≥ (0 : ℝ), 0 ≤ᵐ[volume] f t) ∧
            IsContWeightedVelL1 2 f ∧
            IsWeakHomogBoltzmannSol (sigmaFactorizedKernel γ b) f₀ f ∧
            ∀ t ≥ (0 : ℝ), velKineticEnergy (f t) = E t := by
  refine ⟨0, id, Filter.Eventually.of_forall fun _ ↦ le_rfl, memWeightedVelL1_zero 2,
    continuousOn_id, monotoneOn_id, velKineticEnergy_zero.symm, ?_⟩
  rintro ⟨f, hf_nn, hf_cont, hf_sol, hf_E⟩
  have hf1_zero : f 1 =ᵐ[volume] 0 :=
    ae_eq_zero_of_isWeakHomogBoltzmannSol_zero (Filter.Eventually.of_forall fun _ ↦ rfl)
      hf_nn (fun t ht ↦ (hf_cont.1 t ht).integrable zero_le_two) hf_sol 1 zero_le_one
  have hE1 : velKineticEnergy (f 1) = 0 := by
    rw [velKineticEnergy_def]
    exact (integral_congr_ae (hf1_zero.mono fun v hv ↦ by
      dsimp only [Pi.zero_apply] at hv ⊢; rw [hv, mul_zero])).trans (integral_zero VelSpace3 ℝ)
  have hE1' : velKineticEnergy (f 1) = 1 := hf_E 1 zero_le_one
  linarith

/-- **Sharpness counterexample for `luWennberg_exists_increasing_kineticEnergy`**: when
the positive-mass hypothesis $0 < \int f_0$ is omitted ($f_0 = 0$), the continuous strictly
increasing profile $E(t) = t$ satisfies $E(0) = E(f_0) = 0$, yet no nonnegative weak solution
$f \in C([0, \infty); L^1_2(\mathbb{R}^3))$ can realize $E(f(t)) = E(t)$ for all $t \ge 0$. -/
theorem not_exists_increasing_hardSphere_energy_of_ae_zero :
    ∃ (f₀ : VelSpace3 → ℝ) (E : ℝ → ℝ),
      0 ≤ᵐ[volume] f₀ ∧ MemWeightedVelL1 2 f₀ ∧
        ContinuousOn E (Ici 0) ∧ MonotoneOn E (Ici 0) ∧ E 0 = velKineticEnergy f₀ ∧
        ¬ ∃ f : ℝ → VelSpace3 → ℝ,
          (∀ t ≥ (0 : ℝ), 0 ≤ᵐ[volume] f t) ∧
            IsContWeightedVelL1 2 f ∧
            IsWeakHomogBoltzmannSol hardSphereKernel3D f₀ f ∧
            ∀ t ≥ (0 : ℝ), velKineticEnergy (f t) = E t := by
  refine ⟨0, id, Filter.Eventually.of_forall fun _ ↦ le_rfl, memWeightedVelL1_zero 2,
    continuousOn_id, monotoneOn_id, velKineticEnergy_zero.symm, ?_⟩
  rintro ⟨f, hf_nn, hf_cont, hf_sol, hf_E⟩
  have hf1_zero : f 1 =ᵐ[volume] 0 :=
    ae_eq_zero_of_isWeakHomogBoltzmannSol_zero (Filter.Eventually.of_forall fun _ ↦ rfl)
      hf_nn (fun t ht ↦ (hf_cont.1 t ht).integrable zero_le_two) hf_sol 1 zero_le_one
  have hE1 : velKineticEnergy (f 1) = 0 := by
    rw [velKineticEnergy_def]
    exact (integral_congr_ae (hf1_zero.mono fun v hv ↦ by
      dsimp only [Pi.zero_apply] at hv ⊢; rw [hv, mul_zero])).trans (integral_zero VelSpace3 ℝ)
  have hE1' : velKineticEnergy (f 1) = 1 := hf_E 1 zero_le_one
  linarith

/-- **Sharpness counterexample for $q \ge 2$ in `mischlerWennberg_cutoff_wellPosed` and
`villani_nonCutoff_weakSolution_exists`**: at moment exponent $q = 11/9 \in (1, 3/2) < 2$, there
exists a strictly positive initial profile $f_0 \in L^1_{11/9}(\mathbb{R}^3)$ with finite Boltzmann
entropy for which no conservative weak solution exists for any kernel $(\gamma, b)$. -/
theorem not_exists_conservativeNonCutoffSol_below_l1_two (γ : ℝ) (b : ℝ → ℝ) :
    ∃ f₀ : VelSpace3 → ℝ,
      (0 ≤ᵐ[volume] f₀) ∧ MemWeightedVelL1 (11 / 9) f₀ ∧ HasFiniteVelEntropy f₀ ∧
        ¬ ∃ f : ℝ → VelSpace3 → ℝ, IsConservativeNonCutoffSol γ b (11 / 9) f₀ f := by
  refine ⟨invNineFourthsVelProfile,
    Filter.Eventually.of_forall fun v ↦ (invNineFourthsVelProfile_pos v).le,
    memWeightedVelL1_invNineFourthsVelProfile (by norm_num),
    hasFiniteVelEntropy_invNineFourthsVelProfile, ?_⟩
  rintro ⟨f, hf⟩
  exact not_integrable_norm_sq_mul_invNineFourthsVelProfile hf.2.2.2.1.1

/-- Unconditional non-degenerate joint-hypothesis witness for
`luWennberg_cutoff_exists_increasing_kineticEnergy` under standard Lean axioms: for every cutoff
hard-potential kernel $(\gamma, b)$ and the Gaussian Maxwellian $f_0(v) = \exp(-\|v\|^2)$, both
$E_0(t) \equiv E(f_0)$ (realized unconditionally by the stationary solution $f(t) \equiv M$) and
the strictly increasing profile $E_1(t) = E(f_0) + t$ (with $E_1(0) < E_1(1)$ and
$\int f_0 > 0$, $E(f_0) > 0$) satisfy all hypotheses. -/
example {γ : ℝ} {b : ℝ → ℝ} (hb : IsCutoffHardPotentialKernel γ b) :
    ∃ (f₀ : VelSpace3 → ℝ) (E₀ E₁ : ℝ → ℝ),
      0 ≤ᵐ[volume] f₀ ∧ MemWeightedVelL1 2 f₀ ∧ 0 < ∫ v, f₀ v ∧
        0 < velKineticEnergy f₀ ∧
        ContinuousOn E₀ (Ici 0) ∧ MonotoneOn E₀ (Ici 0) ∧ E₀ 0 = velKineticEnergy f₀ ∧
        ContinuousOn E₁ (Ici 0) ∧ MonotoneOn E₁ (Ici 0) ∧ E₁ 0 = velKineticEnergy f₀ ∧
        E₁ 0 < E₁ 1 ∧
        ∃ f : ℝ → VelSpace3 → ℝ,
          (∀ t ≥ (0 : ℝ), 0 ≤ᵐ[volume] f t) ∧
            IsContWeightedVelL1 2 f ∧
            IsWeakHomogBoltzmannSol (sigmaFactorizedKernel γ b) f₀ f ∧
            ∀ t ≥ (0 : ℝ), velKineticEnergy (f t) = E₀ t := by
  let E₀ : ℝ → ℝ := fun _ ↦ velKineticEnergy gaussianMaxwellian
  let E₁ : ℝ → ℝ := fun t ↦ velKineticEnergy gaussianMaxwellian + t
  have hM := isEnergyPreservingCutoffSol_gaussianMaxwellian hb
  refine ⟨gaussianMaxwellian, E₀, E₁,
    Filter.Eventually.of_forall gaussianMaxwellian_nonneg,
    memWeightedVelL1_gaussianMaxwellian 2,
    integral_gaussianMaxwellian_pos,
    velKineticEnergy_gaussianMaxwellian_pos,
    continuousOn_const, fun _ _ _ _ _ ↦ le_rfl, rfl,
    (continuous_const.add continuous_id).continuousOn,
    fun _ _ _ _ hab ↦ by dsimp only [E₁]; linarith, add_zero _,
    by dsimp only [E₁]; linarith,
    fun _ ↦ gaussianMaxwellian, hM.1, hM.2.1, hM.2.2.1, fun _ _ ↦ rfl⟩

end PaperLib.Analysis.PDE.HomogeneousBoltzmann

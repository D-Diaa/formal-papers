module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.BoundaryChart
public import PaperLib.Analysis.PDE.NeumannFokkerPlanck.Basic
public import PaperLib.Meta.Megatheorem

import PaperLib.Analysis.Sobolev.LipschitzGaussGreen.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Neumann Fokker–Planck Well-Posedness, Convergence, and Characteristic Transport

This module establishes the global well-posedness, interior $C^1$ positivity, $L^1$ asymptotic
convergence to equilibrium, and deterministic characteristic-flow pushforward law for the Neumann
Fokker–Planck equation on connected bounded Lipschitz domains $\Omega \subseteq \mathbb{R}^d$,
alongside stationary equilibrium base cases, continuous-representative velocity transfer, and a
disconnected-domain sharpness counterexample proved under standard Lean axioms:

1. **Base cases, pointwise transfer, and connectedness sharpness** (under standard Lean axioms):
   - `PaperLib.FokkerPlanck.isWeakNeumannFokkerPlanckSolution_const_equilibrium`: any $C^1$ strictly
     positive probability density $\rho_\infty$ with bounded value and gradient on a bounded open
     set $\Omega$ is a stationary weak Neumann Fokker–Planck solution with initial condition
     $\rho_0 = \rho_\infty$.
   - `PaperLib.FokkerPlanck.exists_weakNeumannFokkerPlanckSolution_ball_fin_two` and
     `PaperLib.FokkerPlanck.exists_regular_weakNeumannFokkerPlanckSolution_ball_fin_two`: concrete
     stationary weak solution on the planar unit ball $B(0, 1) \subset \mathbb{R}^2$, verifying
     joint inhabitation of all domain, density, $C^1$ positivity, $L^1$ convergence, and
     characteristic-flow hypotheses of the megatheorem.
   - `PaperLib.FokkerPlanck.eqOn_and_fpVelocity_eq_of_ae_eq_of_continuousOn`: on any open set
     $\Omega \subseteq \mathbb{R}^d$, two spatially continuous densities that agree almost
     everywhere on $\Omega$ agree pointwise throughout $\Omega$ and share the exact same pointwise
     Fokker–Planck transport velocity on $\Omega$.
   - `PaperLib.FokkerPlanck.exists_weakNeumannFokkerPlanckSolution_disconnected_not_tendsto`:
     sharpness of the connectedness assumption `IsConnected Ω`: on the disconnected union of two
     disjoint planar unit balls $B((-2, 0), 1) \cup B((2, 0), 1) \subset \mathbb{R}^2$ (which
     satisfies `MeasureTheory.IsBoundedLipschitzDomain` and all regularity/positivity hypotheses),
     an initial density supported on one connected component yields a stationary weak Neumann
     Fokker–Planck solution whose $L^1$ distance to the uniform equilibrium $\rho_\infty$ remains
     identically equal to $1$, refuting $L^1$ convergence to $\rho_\infty$.
2. **Canonical missing-pillar megatheorem**:
   `PaperLib.FokkerPlanck.neumannFokkerPlanck_wellPosedness_and_convergence`, combining global
   parabolic existence and uniqueness in the Lions variational framework, interior $C^1$ parabolic
   regularity and strict positivity for $t > 0$ (Ladyzhenskaya–Solonnikov–Ural'tseva; Moser), $L^1$
   convergence to the Gibbs equilibrium $\rho_\infty$ (Ambrosio–Gigli–Savaré), and deterministic
   characteristic-flow pushforward for Lipschitz transport velocity fields.
3. **Standard `@[megatheorem_corollary]` interfaces**:
   - `PaperLib.FokkerPlanck.existsUnique_weakNeumannFokkerPlanckSolution`: existence and
     a.e.-uniqueness of the weak Neumann Fokker–Planck solution.
   - `PaperLib.FokkerPlanck.tendsto_l1_weakNeumannFokkerPlanckSolution`: $L^1(\Omega)$ convergence
     $\int_\Omega |\rho(t, x) - \rho_\infty(x)|\,\mathrm{d}x \to 0$ as $t \to \infty$ for every
     weak solution.
   - `PaperLib.FokkerPlanck.iIndepFun_and_hasLaw_transportFlow_of_weakNeumannFokkerPlanck`:
     propagation of independence and marginal law along any smooth/Lipschitz characteristic flow
     $\Phi_t$ driven by the Fokker–Planck transport velocity of the canonical $C^1$ positive weak
     solution.
   - `PaperLib.FokkerPlanck.map_and_iIndepFun_transportFlow_of_continuousOn_weakNeumannFokkerPlanck`
     transfers measure pushforward and iid propagation to any spatially continuous weak solution
     $\rho'$ via `eqOn_and_fpVelocity_eq_of_ae_eq_of_continuousOn`.

## Main results

* `PaperLib.FokkerPlanck.isWeakNeumannFokkerPlanckSolution_const_equilibrium`,
  `PaperLib.FokkerPlanck.exists_weakNeumannFokkerPlanckSolution_ball_fin_two`,
  `PaperLib.FokkerPlanck.exists_regular_weakNeumannFokkerPlanckSolution_ball_fin_two`: stationary
  equilibrium base cases and full non-degenerate witness proved under standard Lean axioms.
* `PaperLib.FokkerPlanck.eqOn_and_fpVelocity_eq_of_ae_eq_of_continuousOn`: pointwise uniqueness and
  transport-velocity agreement for continuous representatives proved under standard Lean axioms.
* `PaperLib.FokkerPlanck.exists_weakNeumannFokkerPlanckSolution_disconnected_not_tendsto`:
  sharpness counterexample proved under standard Lean axioms showing `IsConnected Ω` cannot be
  omitted.
* `PaperLib.FokkerPlanck.neumannFokkerPlanck_wellPosedness_and_convergence`: canonical megatheorem
  for Neumann Fokker–Planck well-posedness, $C^1$ strict positivity for $t > 0$, $L^1$ convergence,
  and characteristic transport.
* `PaperLib.FokkerPlanck.existsUnique_weakNeumannFokkerPlanckSolution`,
  `PaperLib.FokkerPlanck.tendsto_l1_weakNeumannFokkerPlanckSolution`,
  `PaperLib.FokkerPlanck.iIndepFun_and_hasLaw_transportFlow_of_weakNeumannFokkerPlanck`,
  `PaperLib.FokkerPlanck.map_and_iIndepFun_transportFlow_of_continuousOn_weakNeumannFokkerPlanck`:
  `@[megatheorem_corollary]` interfaces.

## References

* J.-L. Lions, *Équations différentielles opérationnelles et problèmes aux limites*,
  Grundlehren der mathematischen Wissenschaften 111, Springer, Berlin (1961), Ch. IV.
* J. Moser, *A Harnack inequality for parabolic differential equations*,
  Comm. Pure Appl. Math. **17** (1964), 101–134, DOI `10.1002/cpa.3160170106`.
* O. A. Ladyzhenskaya, V. A. Solonnikov, and N. N. Ural'tseva,
  *Linear and Quasilinear Equations of Parabolic Type*, Translations of Mathematical Monographs 23,
  AMS, Providence, RI (1968), Ch. II Lemma 3.3 & Ch. IV §9.
* L. Ambrosio, N. Gigli, and G. Savaré, *Gradient Flows in Metric Spaces and in the Space of
  Probability Measures*, 2nd ed., Birkhäuser, Basel (2008), Ch. 8 & Ch. 11,
  DOI `10.1007/978-3-7643-8722-8`.
* A. Iollo and T. Taddei, *Point-set registration in bounded domains via the Fokker–Planck
  equation*, C. R. Math. Acad. Sci. Paris **363**(G8) (2025), 809–824, DOI `10.5802/crmath.753`,
  Proposition 2.1.

* `\label{prop:nfp-wp-stationary-equilibrium}` —
  `PaperLib.FokkerPlanck.isWeakNeumannFokkerPlanckSolution_const_equilibrium`,
  `PaperLib.FokkerPlanck.exists_weakNeumannFokkerPlanckSolution_ball_fin_two`,
  `PaperLib.FokkerPlanck.exists_regular_weakNeumannFokkerPlanckSolution_ball_fin_two`.
* `\label{prop:nfp-wp-continuous-velocity-transfer}` —
  `PaperLib.FokkerPlanck.eqOn_and_fpVelocity_eq_of_ae_eq_of_continuousOn`.
* `\label{prop:nfp-wp-disconnected-counterexample}` —
  `PaperLib.FokkerPlanck.exists_weakNeumannFokkerPlanckSolution_disconnected_not_tendsto`.
* `\label{thm:nfp-wp-well-posedness-convergence}` —
  `PaperLib.FokkerPlanck.neumannFokkerPlanck_wellPosedness_and_convergence`.
* `\label{cor:nfp-wp-well-posedness-projections}` —
  `PaperLib.FokkerPlanck.existsUnique_weakNeumannFokkerPlanckSolution`,
  `PaperLib.FokkerPlanck.tendsto_l1_weakNeumannFokkerPlanckSolution`,
  `PaperLib.FokkerPlanck.iIndepFun_and_hasLaw_transportFlow_of_weakNeumannFokkerPlanck`,
  `PaperLib.FokkerPlanck.map_and_iIndepFun_transportFlow_of_continuousOn_weakNeumannFokkerPlanck`.
-/

public section

noncomputable section

open Filter FokkerPlanck MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace Topology

namespace PaperLib.FokkerPlanck

/-! ### 1. Base Cases and Connectedness Sharpness Under Standard Lean Axioms -/

section BaseCaseAndSharpness

private lemma volumeReal_pos_of_isOpen_nonempty_isBounded {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hopen : IsOpen Ω) (hne : Ω.Nonempty) (hbdd : Bornology.IsBounded Ω) :
    0 < volume.real Ω :=
  ENNReal.toReal_pos (hopen.measure_pos volume hne).ne' hbdd.measure_lt_top.ne

/-- **Stationary equilibrium base case (under standard Lean axioms)**: on any bounded open set
$\Omega \subseteq \mathbb{R}^d$, if $\rho_\infty$ is a probability density on $\Omega$ that is
strictly positive, $C^1$ on $\Omega$, and has bounded value and gradient on $\Omega$, then the
time-independent curve $\rho(t) \equiv \rho_\infty$ is a weak Neumann Fokker–Planck solution for
initial density $\rho_0 = \rho_\infty$. -/
theorem isWeakNeumannFokkerPlanckSolution_const_equilibrium {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hbdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ρinf : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρinf : IsProbDensityOn (Ω : Set _) ρinf)
    (hpos : ∀ x ∈ (Ω : Set _), 0 < ρinf x)
    (hc1 : ContDiffOn ℝ 1 ρinf (Ω : Set _))
    (hval_bdd : ∃ C : ℝ, ∀ x ∈ (Ω : Set _), ‖ρinf x‖ ≤ C)
    (hgrad_bdd : ∃ M : ℝ, ∀ x ∈ (Ω : Set _), ‖gradient ρinf x‖ ≤ M) :
    IsWeakNeumannFokkerPlanckSolution Ω ρinf ρinf (fun _ ↦ ρinf) := by
  have hfinΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤ := hbdd.measure_lt_top
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨by simpa [Measure.restrict_apply_univ] using hfinΩ⟩
  obtain ⟨hmeas, _, _, _⟩ := isProbDensityOn_iff.mp hρinf
  obtain ⟨C, hC⟩ := hval_bdd
  obtain ⟨M, hM⟩ := hgrad_bdd
  have hρ_memLp : MemLp ρinf 2 (volume.restrict (Ω : Set _)) := by
    refine MemLp.of_bound hmeas.aestronglyMeasurable C ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    exact hC x hx
  have hgrad_cont : ContinuousOn (gradient ρinf) (Ω : Set _) := by
    have hfderiv_cont : ContinuousOn (fderiv ℝ ρinf) (Ω : Set _) :=
      hc1.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp_continuousOn
      hfderiv_cont
  have hgrad_memLp : MemLp (gradient ρinf) 2 (volume.restrict (Ω : Set _)) := by
    refine MemLp.of_bound
      (hgrad_cont.aestronglyMeasurable Ω.isOpen.measurableSet) M ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    exact hM x hx
  obtain ⟨w₀, hw₀_val, hw₀_grad⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn hc1 hρ_memLp hgrad_memLp
  refine isWeakNeumannFokkerPlanckSolution_iff.mpr
    ⟨fun _ _ ↦ hρinf, ?_, Filter.EventuallyEq.rfl, fun a b _ _ ↦ ?_⟩
  · refine ⟨ContinuousMap.const _ (wassersteinOfDensity hbdd hρinf), fun _ ↦ ?_⟩
    exact coe_wassersteinOfDensity hbdd hρinf
  · refine ⟨fun _ ↦ w₀, ?_, fun _ _ ↦ hw₀_val, fun φ _ ↦ ?_⟩
    · have : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
        ⟨by simp [Real.volume_Ioo]⟩
      exact memLp_const (TauCeti.W1p.gradient w₀)
    · rw [sub_self]
      have hzero_int : ∀ _ : ℝ, ∫ x in (Ω : Set _),
          ⟪gradient φ x, ρinf x • logGrad ρinf x -
            (TauCeti.W1p.gradient w₀ :
              EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x⟫_ℝ = 0 := by
        intro _
        have hae : (fun x ↦ ⟪gradient φ x, ρinf x • logGrad ρinf x -
            (TauCeti.W1p.gradient w₀ :
              EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x⟫_ℝ) =ᵐ[
            volume.restrict (Ω : Set _)] fun _ ↦ (0 : ℝ) := by
          filter_upwards [hw₀_grad, ae_restrict_mem Ω.isOpen.measurableSet] with x hgx hx
          have hdiff : DifferentiableAt ℝ ρinf x :=
            (hc1.differentiableOn one_ne_zero).differentiableAt (Ω.isOpen.mem_nhds hx)
          have hpos_x : 0 < ρinf x := hpos x hx
          have hlg : ρinf x • logGrad ρinf x = gradient ρinf x := by
            rw [logGrad_eq_inv_smul_gradient hdiff hpos_x, smul_smul,
              mul_inv_cancel₀ hpos_x.ne', one_smul]
          rw [hgx, hlg, sub_self, inner_zero_right]
        rw [integral_congr_ae hae, setIntegral_const, smul_zero]
      have hfun0 : (fun t : ℝ ↦ ∫ x in (Ω : Set _),
          ⟪gradient φ x, ρinf x • logGrad ρinf x -
            (TauCeti.W1p.gradient w₀ :
              EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x⟫_ℝ) = fun _ ↦ 0 :=
        funext hzero_int
      rw [hfun0, intervalIntegral.integral_const, smul_zero]

private lemma isProbDensityOn_indicator_div_volume {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hopen : IsOpen Ω) (hne : Ω.Nonempty) (hbdd : Bornology.IsBounded Ω) :
    IsProbDensityOn Ω (Ω.indicator (fun _ ↦ (volume.real Ω)⁻¹)) := by
  have hpos_vol : 0 < volume.real Ω :=
    volumeReal_pos_of_isOpen_nonempty_isBounded hopen hne hbdd
  refine isProbDensityOn_iff.mpr
    ⟨measurable_const.indicator hopen.measurableSet, fun x hx ↦ ?_, fun x hx ↦ ?_, ?_⟩
  · rw [Set.indicator_of_mem hx]
    exact inv_nonneg.mpr hpos_vol.le
  · exact Set.indicator_of_notMem hx _
  · rw [setIntegral_indicator hopen.measurableSet, Set.inter_self, setIntegral_const,
      smul_eq_mul, mul_inv_cancel₀ hpos_vol.ne']

/-- **Concrete stationary witness on the planar unit ball (proved under standard Lean axioms)**: on
the connected bounded Lipschitz domain $B(0, 1) \subset \mathbb{R}^2$, the uniform probability
density $\rho_\infty = \pi^{-1} \mathbf{1}_{B(0, 1)}$ satisfies every hypothesis of the
well-posedness megatheorem and defines a stationary weak Neumann Fokker–Planck solution. -/
theorem exists_weakNeumannFokkerPlanckSolution_ball_fin_two :
    let B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨B, isOpen_ball⟩
    let ρinf : EuclideanSpace ℝ (Fin 2) → ℝ := B.indicator (fun _ ↦ (volume.real B)⁻¹)
    MeasureTheory.IsBoundedLipschitzDomain B ∧
      IsConnected B ∧
      IsProbDensityOn B ρinf ∧
      (∃ c > 0, ∀ x ∈ B, c ≤ ρinf x) ∧
      DifferentiableOn ℝ ρinf B ∧
      (∃ L : ℝ≥0, LipschitzOnWith L (gradient ρinf) B) ∧
      IsWeakNeumannFokkerPlanckSolution Ω ρinf ρinf (fun _ ↦ ρinf) := by
  intro B Ω ρinf
  have hlipB : MeasureTheory.IsBoundedLipschitzDomain B :=
    MeasureTheory.isBoundedLipschitzDomain_ball_fin_two
  have hconnB : IsConnected B :=
    (convex_ball (0 : EuclideanSpace ℝ (Fin 2)) 1).isConnected (nonempty_ball.mpr one_pos)
  have hbddB : Bornology.IsBounded B := isBounded_ball
  have hpos_vol : 0 < volume.real B :=
    volumeReal_pos_of_isOpen_nonempty_isBounded isOpen_ball (nonempty_ball.mpr one_pos) hbddB
  have hρinf : IsProbDensityOn B ρinf :=
    isProbDensityOn_indicator_div_volume isOpen_ball (nonempty_ball.mpr one_pos) hbddB
  have hpos : ∀ x ∈ B, (volume.real B)⁻¹ ≤ ρinf x := fun x hx ↦ by
    dsimp only [ρinf]
    rw [Set.indicator_of_mem hx]
  have hc1 : ContDiffOn ℝ 1 ρinf B :=
    contDiffOn_const.congr fun x hx ↦ Set.indicator_of_mem hx _
  have hdiff : DifferentiableOn ℝ ρinf B := hc1.differentiableOn one_ne_zero
  have hgrad_zero : ∀ x ∈ B, gradient ρinf x = 0 := fun x hx ↦ by
    have heq : ρinf =ᶠ[𝓝 x] fun _ ↦ (volume.real B)⁻¹ :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) fun y hy ↦ Set.indicator_of_mem hy _
    rw [Filter.EventuallyEq.gradient_eq heq, gradient_fun_const]
  have hlip_grad : LipschitzOnWith 0 (gradient ρinf) B :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
      simp [hgrad_zero x hx, hgrad_zero y hy]
  have hsol : IsWeakNeumannFokkerPlanckSolution Ω ρinf ρinf (fun _ ↦ ρinf) :=
    isWeakNeumannFokkerPlanckSolution_const_equilibrium Ω hbddB hρinf
      (fun x hx ↦ (inv_pos.mpr hpos_vol).trans_le (hpos x hx)) hc1
      ⟨(volume.real B)⁻¹, fun x (hx : x ∈ B) ↦ by
        dsimp only [ρinf]
        rw [Set.indicator_of_mem hx, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos_vol)]⟩
      ⟨0, fun x hx ↦ by simp [hgrad_zero x hx]⟩
  exact ⟨hlipB, hconnB, hρinf, ⟨(volume.real B)⁻¹, inv_pos.mpr hpos_vol, hpos⟩,
    hdiff, ⟨0, hlip_grad⟩, hsol⟩

/-- **Full intended-domain stationary witness (proved under standard Lean axioms)**: on the planar
open unit ball $B(0, 1) \subset \mathbb{R}^2$, the uniform density
$\rho_\infty = |B(0, 1)|^{-1} \mathbf{1}_{B(0, 1)}$, the stationary curve
$\rho(t) \equiv \rho_\infty$, and the identity flow $\Phi(t, x) = x$ jointly satisfy every
hypothesis of `neumannFokkerPlanck_wellPosedness_and_convergence` together with the weak-solution
condition, $C^1$ strict positivity for $t > 0$, $L^1$ convergence, and all characteristic-flow
hypotheses and measure-pushforward identities. -/
theorem exists_regular_weakNeumannFokkerPlanckSolution_ball_fin_two :
    let B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨B, isOpen_ball⟩
    let ρinf : EuclideanSpace ℝ (Fin 2) → ℝ := B.indicator (fun _ ↦ (volume.real B)⁻¹)
    let ρ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ ρinf
    let Φ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ x ↦ x
    MeasureTheory.IsBoundedLipschitzDomain B ∧
      IsConnected B ∧
      IsProbDensityOn B ρinf ∧
      (∃ c > 0, ∀ x ∈ B, c ≤ ρinf x) ∧
      DifferentiableOn ℝ ρinf B ∧
      (∃ L : ℝ≥0, LipschitzOnWith L (gradient ρinf) B) ∧
      IsWeakNeumannFokkerPlanckSolution Ω ρinf ρinf ρ ∧
      (∀ t > 0, ContDiffOn ℝ 1 (ρ t) B ∧ ∀ x ∈ B, 0 < ρ t x) ∧
      Filter.Tendsto (fun t ↦ ∫ x in B, |ρ t x - ρinf x|) Filter.atTop (nhds 0) ∧
      Φ 0 = id ∧
      (∀ t ≥ 0, Set.MapsTo (Φ t) B B) ∧
      Measurable (Function.uncurry Φ) ∧
      (∀ ξ ∈ B, ContinuousOn (fun t ↦ Φ t ξ) (Set.Ici 0)) ∧
      (∀ ξ ∈ B, ∀ t > 0,
        HasDerivAt (fun τ ↦ Φ τ ξ) (fpVelocity (Real.log ∘ ρinf) ρ t (Φ t ξ)) t) ∧
      (∀ T > 0, ∃ K : ℝ≥0, ∀ t ∈ Set.Ioo 0 T,
        LipschitzOnWith K (fpVelocity (Real.log ∘ ρinf) ρ t) B) ∧
      (∀ T > 0, ∃ M : ℝ, ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ B,
        ‖fpVelocity (Real.log ∘ ρinf) ρ t x‖ ≤ M) ∧
      (∀ t ≥ 0, (probMeasureOfDensity B ρinf).map (Φ t) = probMeasureOfDensity B (ρ t)) := by
  intro B Ω ρinf ρ Φ
  obtain ⟨hlipB, hconnB, hρinf, ⟨c, hc, hpos⟩, hdiff, hlip_grad, hsol⟩ :=
    exists_weakNeumannFokkerPlanckSolution_ball_fin_two
  have hc1 : ContDiffOn ℝ 1 ρinf B :=
    contDiffOn_const.congr fun x hx ↦ Set.indicator_of_mem hx _
  have hvel0 : ∀ t x, fpVelocity (Real.log ∘ ρinf) ρ t x = 0 := fun t x ↦ by
    rw [fpVelocity_apply]
    simp only [ρ, Function.comp_apply, sub_self]
    exact gradient_fun_const x 0
  refine ⟨hlipB, hconnB, hρinf, ⟨c, hc, hpos⟩, hdiff, hlip_grad, hsol,
    fun _ _ ↦ ⟨hc1, fun x hx ↦ hc.trans_le (hpos x hx)⟩, ?_, rfl, fun _ _ _ hx ↦ hx,
    measurable_snd, fun ξ _ ↦ continuousOn_const, fun ξ _ t _ ↦ ?_,
    fun _ _ ↦ ⟨0, fun t _ ↦ LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ by
      rw [hvel0 t x, hvel0 t y]; simp⟩,
    fun _ _ ↦ ⟨0, fun t _ x _ ↦ by rw [hvel0 t x]; simp⟩,
    fun _ _ ↦ Measure.map_id⟩
  · have hzero : (fun t : ℝ ↦ ∫ x in B, |ρ t x - ρinf x|) = fun _ ↦ 0 := by
      funext _; simp [ρ]
    rw [hzero]
    exact tendsto_const_nhds
  · rw [hvel0]
    exact hasDerivAt_const t ξ

/-- On an open set $\Omega \subseteq \mathbb{R}^d$, two functions that are continuous on $\Omega$
and agree almost everywhere on $\Omega$ agree pointwise at every $x \in \Omega$, and therefore
induce the exact same pointwise Fokker–Planck transport velocity at every $x \in \Omega$. -/
theorem eqOn_and_fpVelocity_eq_of_ae_eq_of_continuousOn
    {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {Sinf : EuclideanSpace ℝ (Fin d) → ℝ}
    {ρ₁ ρ₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {t : ℝ}
    (hcont₁ : ContinuousOn (ρ₁ t) (Ω : Set _))
    (hcont₂ : ContinuousOn (ρ₂ t) (Ω : Set _))
    (hae : ρ₁ t =ᵐ[volume.restrict (Ω : Set _)] ρ₂ t) :
    Set.EqOn (ρ₁ t) (ρ₂ t) (Ω : Set _) ∧
      ∀ x ∈ (Ω : Set _), fpVelocity Sinf ρ₁ t x = fpVelocity Sinf ρ₂ t x := by
  have heqOn : Set.EqOn (ρ₁ t) (ρ₂ t) (Ω : Set _) := by
    intro x hx
    by_contra hne
    let U : Set (EuclideanSpace ℝ (Fin d)) := (Ω : Set _) ∩ {y | ρ₁ t y ≠ ρ₂ t y}
    have hopen : IsOpen U := by
      have hpre := (hcont₁.sub hcont₂).isOpen_inter_preimage Ω.isOpen (isOpen_ne (x := (0 : ℝ)))
      simpa [U, sub_ne_zero] using hpre
    have hpos : 0 < volume U := hopen.measure_pos volume ⟨x, hx, hne⟩
    have hsubΩ : U ⊆ (Ω : Set _) := Set.inter_subset_left
    have hle : volume.restrict (Ω : Set _) U ≤
        volume.restrict (Ω : Set _) {y | ρ₁ t y ≠ ρ₂ t y} :=
      measure_mono Set.inter_subset_right
    rw [MeasureTheory.ae_iff.mp hae, nonpos_iff_eq_zero,
      Measure.restrict_apply hopen.measurableSet, Set.inter_eq_left.mpr hsubΩ] at hle
    exact hpos.ne' hle
  refine ⟨heqOn, fun x hx ↦ ?_⟩
  rw [fpVelocity_apply, fpVelocity_apply]
  have hev : (fun y ↦ Sinf y - Real.log (ρ₁ t y)) =ᶠ[𝓝 x]
      (fun y ↦ Sinf y - Real.log (ρ₂ t y)) := by
    filter_upwards [Ω.isOpen.mem_nhds hx] with y hy
    rw [heqOn hy]
  exact Filter.EventuallyEq.gradient_eq hev

private lemma dist_twoBallCenters :
    dist (WithLp.toLp 2 ![-2, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2))
      (WithLp.toLp 2 ![(2 : ℝ), 0]) = 4 := by
  rw [dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 4),
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  norm_num

private lemma sep_closedBall_twoBallCenters :
    ∀ x ∈ Metric.closedBall (WithLp.toLp 2 ![-2, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2)) 1,
      ∀ y ∈ Metric.closedBall (WithLp.toLp 2 ![(2 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) 1,
        (2 : ℝ) ≤ dist x y := by
  intro x hx y hy
  have h1 : dist x (WithLp.toLp 2 ![-2, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2)) ≤ 1 :=
    Metric.mem_closedBall.1 hx
  have h2 : dist y (WithLp.toLp 2 ![(2 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ≤ 1 :=
    Metric.mem_closedBall.1 hy
  have htri1 := dist_triangle (WithLp.toLp 2 ![-2, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2)) x
    (WithLp.toLp 2 ![(2 : ℝ), 0])
  have htri2 := dist_triangle x y (WithLp.toLp 2 ![(2 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))
  rw [dist_comm (WithLp.toLp 2 ![-2, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2)) x] at htri1
  linarith [dist_twoBallCenters]

private lemma boundaryGraphChart_matchesCylinder_union_of_sep {d : ℕ}
    {U V : Set (EuclideanSpace ℝ (Fin d))} {r₀ rU M MU δ : ℝ}
    (hd : 0 < d) (hM : 0 < M)
    (hr₀_le : r₀ ≤ rU) (hvert_le : (2 * M + 2) * r₀ ≤ (2 * MU + 2) * rU)
    (hstep : (2 * M + 3) * r₀ ≤ δ)
    (hdist : ∀ x ∈ closure U, ∀ y ∈ closure V, δ ≤ dist x y)
    (hfr_eq : frontier (U ∪ V) = frontier U ∪ frontier V)
    {C : MeasureTheory.BoundaryGraphChart d}
    (hcenter : C.center ∈ frontier U)
    (hmatch : C.MatchesCylinder rU MU U) :
    C.MatchesCylinder r₀ M (U ∪ V) := by
  have hsub_cyl : MeasureTheory.boundaryCylinder d r₀ M ⊆
      MeasureTheory.boundaryCylinder d rU MU := fun y hy ↦ by
    rcases MeasureTheory.mem_boundaryCylinder.mp hy with ⟨ht, hv⟩
    exact MeasureTheory.mem_boundaryCylinder.mpr
      ⟨ht.trans_le hr₀_le, hv.trans_le hvert_le⟩
  have hcyl_not_clV : ∀ y ∈ MeasureTheory.boundaryCylinder d r₀ M,
      C.fromCoord y ∉ closure V := fun y hy hmem ↦ by
    rcases MeasureTheory.mem_boundaryCylinder.mp hy with ⟨hy_t, hy_v⟩
    have hsq : ‖y‖ ^ 2 = ‖MeasureTheory.tangentialCoord y‖ ^ 2 +
        (MeasureTheory.verticalCoord y) ^ 2 := by
      simpa [MeasureTheory.euclideanSplitJoin_tangentialCoord_verticalCoord] using
        MeasureTheory.norm_sq_euclideanSplitJoin hd (MeasureTheory.tangentialCoord y)
          (MeasureTheory.verticalCoord y)
    have hr₀_pos : 0 < r₀ := lt_of_le_of_lt (norm_nonneg _) hy_t
    have h1 : ‖MeasureTheory.tangentialCoord y‖ ^ 2 < r₀ ^ 2 :=
      sq_lt_sq' (by linarith [norm_nonneg (MeasureTheory.tangentialCoord y)]) hy_t
    have h2 : (MeasureTheory.verticalCoord y) ^ 2 < ((2 * M + 2) * r₀) ^ 2 := by
      rw [← sq_abs]
      exact sq_lt_sq' (by linarith [abs_nonneg (MeasureTheory.verticalCoord y)]) hy_v
    have hrhs_pos : 0 < (2 * M + 3) * r₀ := by positivity
    have hnorm_y : ‖y‖ < (2 * M + 3) * r₀ := by
      rw [← sq_lt_sq₀ (norm_nonneg y) hrhs_pos.le]
      nlinarith [sq_nonneg M, sq_nonneg r₀]
    have hdist_eq : dist C.center (C.fromCoord y) = ‖y‖ := by
      rw [dist_comm, MeasureTheory.BoundaryGraphChart.fromCoord_apply, dist_eq_norm,
        add_sub_cancel_left, C.rotation.symm.norm_map]
    have hsep_pt := hdist C.center hcenter.1 (C.fromCoord y) hmem
    linarith
  rcases MeasureTheory.BoundaryGraphChart.matchesCylinder_iff.mp hmatch with ⟨h1, h2⟩
  refine MeasureTheory.BoundaryGraphChart.matchesCylinder_iff.mpr ⟨?_, ?_⟩
  · ext y
    simp only [mem_inter_iff, C.mem_image_toCoord, mem_union, mem_ofPred_eq]
    constructor
    · rintro ⟨hU | hV, hy⟩
      · have hmem : y ∈ C.toCoord '' U ∩ MeasureTheory.boundaryCylinder d rU MU :=
          ⟨C.mem_image_toCoord.mpr hU, hsub_cyl hy⟩
        rw [h1, mem_ofPred_eq] at hmem
        exact ⟨hy, hmem.2⟩
      · exact False.elim (hcyl_not_clV y hy (subset_closure hV))
    · rintro ⟨hy, hlt⟩
      have hmem : y ∈ {w | w ∈ MeasureTheory.boundaryCylinder d rU MU ∧
          C.profile (MeasureTheory.tangentialCoord w) < MeasureTheory.verticalCoord w} :=
        ⟨hsub_cyl hy, hlt⟩
      rw [← h1, mem_inter_iff, C.mem_image_toCoord] at hmem
      exact ⟨Or.inl hmem.1, hy⟩
  · ext y
    simp only [hfr_eq, mem_inter_iff, C.mem_image_toCoord, mem_union, mem_ofPred_eq]
    constructor
    · rintro ⟨hU | hV, hy⟩
      · have hmem : y ∈ C.toCoord '' frontier U ∩ MeasureTheory.boundaryCylinder d rU MU :=
          ⟨C.mem_image_toCoord.mpr hU, hsub_cyl hy⟩
        rw [h2, mem_ofPred_eq] at hmem
        exact ⟨hy, hmem.2⟩
      · exact False.elim (hcyl_not_clV y hy hV.1)
    · rintro ⟨hy, heq⟩
      have hmem : y ∈ {w | w ∈ MeasureTheory.boundaryCylinder d rU MU ∧
          MeasureTheory.verticalCoord w = C.profile (MeasureTheory.tangentialCoord w)} :=
        ⟨hsub_cyl hy, heq⟩
      rw [← h2, mem_inter_iff, C.mem_image_toCoord] at hmem
      exact ⟨Or.inl hmem.1, hy⟩

private lemma isBoundedLipschitzDomain_union_of_sep {d : ℕ}
    {U V : Set (EuclideanSpace ℝ (Fin d))}
    (hU : MeasureTheory.IsBoundedLipschitzDomain U)
    (hV : MeasureTheory.IsBoundedLipschitzDomain V)
    (hsep : ∃ δ > 0, ∀ x ∈ closure U, ∀ y ∈ closure V, δ ≤ dist x y) :
    MeasureTheory.IsBoundedLipschitzDomain (U ∪ V) := by
  obtain ⟨hUbdd, rU, MU, hUL⟩ := MeasureTheory.isBoundedLipschitzDomain_iff.mp hU
  obtain ⟨hVbdd, rV, MV, hVL⟩ := MeasureTheory.isBoundedLipschitzDomain_iff.mp hV
  obtain ⟨hd, hrU, hMU, hUopen, hUcharts⟩ := MeasureTheory.hasLipschitzBoundary_iff.mp hUL
  obtain ⟨_, hrV, _, hVopen, hVcharts⟩ := MeasureTheory.hasLipschitzBoundary_iff.mp hVL
  obtain ⟨δ, hδ, hdist⟩ := hsep
  set M : ℝ := max MU MV
  have hM : 0 < M := lt_of_lt_of_le hMU (le_max_left _ _)
  have hden1 : 0 < 2 * M + 2 := by linarith
  have hden2 : 0 < 2 * M + 3 := by linarith
  set r₀ : ℝ := min (min rU rV)
    (min (min ((2 * MU + 2) * rU / (2 * M + 2)) ((2 * MV + 2) * rV / (2 * M + 2)))
      (δ / (2 * M + 3)))
  have hr₀ : 0 < r₀ := by
    refine lt_min (lt_min hrU hrV) (lt_min (lt_min ?_ ?_) (div_pos hδ hden2))
    · exact div_pos (by positivity) hden1
    · exact div_pos (by positivity) hden1
  have hr₀_le_U : r₀ ≤ rU := (min_le_left _ _).trans (min_le_left _ _)
  have hr₀_le_V : r₀ ≤ rV := (min_le_left _ _).trans (min_le_right _ _)
  have hvert_U : (2 * M + 2) * r₀ ≤ (2 * MU + 2) * rU := by
    have hle : r₀ ≤ (2 * MU + 2) * rU / (2 * M + 2) :=
      ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
    calc (2 * M + 2) * r₀ ≤ (2 * M + 2) * ((2 * MU + 2) * rU / (2 * M + 2)) :=
          mul_le_mul_of_nonneg_left hle hden1.le
      _ = (2 * MU + 2) * rU := mul_div_cancel₀ _ hden1.ne'
  have hvert_V : (2 * M + 2) * r₀ ≤ (2 * MV + 2) * rV := by
    have hle : r₀ ≤ (2 * MV + 2) * rV / (2 * M + 2) :=
      ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
    calc (2 * M + 2) * r₀ ≤ (2 * M + 2) * ((2 * MV + 2) * rV / (2 * M + 2)) :=
          mul_le_mul_of_nonneg_left hle hden1.le
      _ = (2 * MV + 2) * rV := mul_div_cancel₀ _ hden1.ne'
  have hstep : (2 * M + 3) * r₀ ≤ δ := by
    have hle : r₀ ≤ δ / (2 * M + 3) := (min_le_right _ _).trans (min_le_right _ _)
    calc (2 * M + 3) * r₀ ≤ (2 * M + 3) * (δ / (2 * M + 3)) :=
          mul_le_mul_of_nonneg_left hle hden2.le
      _ = δ := mul_div_cancel₀ _ hden2.ne'
  have hdisj_cl : Disjoint (closure U) (closure V) := Set.disjoint_left.2 fun x hxU hxV ↦ by
    have := hdist x hxU x hxV
    rw [dist_self] at this
    linarith
  have hfr_eq : frontier (U ∪ V) = frontier U ∪ frontier V := by
    refine Set.Subset.antisymm ?_ ?_
    · exact (frontier_union_subset U V).trans
        (Set.union_subset_union Set.inter_subset_left Set.inter_subset_right)
    · rintro z (hzU | hzV)
      · refine ⟨closure_mono subset_union_left hzU.1, fun hz_int ↦ ?_⟩
        rw [(hUopen.union hVopen).interior_eq] at hz_int
        rcases hz_int with hz_in_U | hz_in_V
        · exact hzU.2 (hUopen.interior_eq.symm ▸ hz_in_U)
        · exact Set.disjoint_left.1 hdisj_cl hzU.1 (subset_closure hz_in_V)
      · refine ⟨closure_mono subset_union_right hzV.1, fun hz_int ↦ ?_⟩
        rw [(hUopen.union hVopen).interior_eq] at hz_int
        rcases hz_int with hz_in_U | hz_in_V
        · exact Set.disjoint_left.1 hdisj_cl (subset_closure hz_in_U) hzV.1
        · exact hzV.2 (hVopen.interior_eq.symm ▸ hz_in_V)
  refine MeasureTheory.isBoundedLipschitzDomain_iff.mpr ⟨hUbdd.union hVbdd, r₀, M, ?_⟩
  refine MeasureTheory.hasLipschitzBoundary_iff.mpr
    ⟨hd, hr₀, hM, hUopen.union hVopen, fun z hz ↦ ?_⟩
  rw [hfr_eq] at hz
  rcases hz with hzU | hzV
  · obtain ⟨C, hcenter, hprof0, hproflip, hmatch⟩ := hUcharts z hzU
    refine ⟨C, hcenter, hprof0, fun a b ↦ (hproflip a b).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)),
      boundaryGraphChart_matchesCylinder_union_of_sep hd hM hr₀_le_U hvert_U hstep hdist hfr_eq
        (hcenter.symm ▸ hzU) hmatch⟩
  · obtain ⟨C, hcenter, hprof0, hproflip, hmatch⟩ := hVcharts z hzV
    have hdist' : ∀ x ∈ closure V, ∀ y ∈ closure U, δ ≤ dist x y := fun x hx y hy ↦ by
      rw [dist_comm]; exact hdist y hy x hx
    have hfr_eq' : frontier (V ∪ U) = frontier V ∪ frontier U := by
      rw [union_comm, hfr_eq, union_comm]
    have hmatch' := boundaryGraphChart_matchesCylinder_union_of_sep hd hM hr₀_le_V hvert_V hstep
      hdist' hfr_eq' (hcenter.symm ▸ hzV) hmatch
    rw [union_comm] at hmatch'
    exact ⟨C, hcenter, hprof0, fun a b ↦ (hproflip a b).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)), hmatch'⟩

/-- **Connectedness sharpness counterexample (proved under standard Lean axioms)**: on the
disconnected bounded Lipschitz domain $\Omega = B((-2, 0), 1) \cup B((2, 0), 1) \subset
\mathbb{R}^2$, all domain-regularity, positivity, and gradient-Lipschitz hypotheses of the Neumann
Fokker–Planck well-posedness theorem hold for the uniform equilibrium
$\rho_\infty = (2\pi)^{-1} \mathbf{1}_\Omega$ and the component-supported initial density
$\rho_0 = \pi^{-1} \mathbf{1}_{B((-2, 0), 1)}$, yet the stationary trajectory
$\rho(t) \equiv \rho_0$ is a weak Neumann Fokker–Planck solution whose $L^1(\Omega)$ distance to
$\rho_\infty$ is identically $1$ and therefore does not converge to $0$. -/
theorem exists_weakNeumannFokkerPlanckSolution_disconnected_not_tendsto :
    let c₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-2, (0 : ℝ)]
    let c₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(2 : ℝ), 0]
    let B₁ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball c₁ 1
    let B₂ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball c₂ 1
    let S : Set (EuclideanSpace ℝ (Fin 2)) := B₁ ∪ B₂
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨S, isOpen_ball.union isOpen_ball⟩
    let ρ₀ : EuclideanSpace ℝ (Fin 2) → ℝ := B₁.indicator (fun _ ↦ (volume.real B₁)⁻¹)
    let ρinf : EuclideanSpace ℝ (Fin 2) → ℝ := S.indicator (fun _ ↦ (volume.real S)⁻¹)
    MeasureTheory.IsBoundedLipschitzDomain S ∧
      ¬ IsConnected S ∧
      IsProbDensityOn S ρ₀ ∧
      IsProbDensityOn S ρinf ∧
      (∃ c > 0, ∀ x ∈ S, c ≤ ρinf x) ∧
      DifferentiableOn ℝ ρinf S ∧
      (∃ L : ℝ≥0, LipschitzOnWith L (gradient ρinf) S) ∧
      IsWeakNeumannFokkerPlanckSolution Ω ρ₀ ρinf (fun _ ↦ ρ₀) ∧
      ¬ Tendsto (fun t : ℝ ↦ ∫ x in S, |(fun _ ↦ ρ₀) t x - ρinf x|) atTop (nhds 0) := by
  intro c₁ c₂ B₁ B₂ S Ω ρ₀ ρinf
  have hB₁_lip : MeasureTheory.IsBoundedLipschitzDomain B₁ :=
    MeasureTheory.isBoundedLipschitzDomain_ball (by decide) c₁ one_pos
  have hB₂_lip : MeasureTheory.IsBoundedLipschitzDomain B₂ :=
    MeasureTheory.isBoundedLipschitzDomain_ball (by decide) c₂ one_pos
  have hsep : ∃ δ > 0, ∀ x ∈ closure B₁, ∀ y ∈ closure B₂, δ ≤ dist x y := by
    refine ⟨2, two_pos, fun x hx y hy ↦ ?_⟩
    rw [closure_ball _ one_ne_zero] at hx hy
    exact sep_closedBall_twoBallCenters x hx y hy
  have hS_lip : MeasureTheory.IsBoundedLipschitzDomain S :=
    isBoundedLipschitzDomain_union_of_sep hB₁_lip hB₂_lip hsep
  have hdisj : Disjoint B₁ B₂ := Set.disjoint_left.2 fun x hx₁ hx₂ ↦ by
    have := sep_closedBall_twoBallCenters x (ball_subset_closedBall hx₁)
      x (ball_subset_closedBall hx₂)
    rw [dist_self] at this
    linarith
  have hnot_conn : ¬ IsConnected S := by
    intro hconn
    have hpre := hconn.2
    have hsub : S ⊆ B₁ ∪ B₂ := Subset.rfl
    have hne1 : (S ∩ B₁).Nonempty :=
      ⟨c₁, Or.inl (mem_ball_self one_pos), mem_ball_self one_pos⟩
    have hne2 : (S ∩ B₂).Nonempty :=
      ⟨c₂, Or.inr (mem_ball_self one_pos), mem_ball_self one_pos⟩
    obtain ⟨x, _, hx1, hx2⟩ := hpre B₁ B₂ isOpen_ball isOpen_ball hsub hne1 hne2
    exact Set.disjoint_left.1 hdisj hx1 hx2
  have hbddS : Bornology.IsBounded S := isBounded_ball.union isBounded_ball
  have hB₁_fin : volume B₁ < ⊤ := isBounded_ball.measure_lt_top
  have hB₂_fin : volume B₂ < ⊤ := isBounded_ball.measure_lt_top
  have hvolB₁_eq : volume B₁ = volume B₂ := by
    change volume (Metric.ball c₁ 1) = volume (Metric.ball c₂ 1)
    rw [EuclideanSpace.volume_ball_fin_two, EuclideanSpace.volume_ball_fin_two]
  have hvolB₁_pos : 0 < volume.real B₁ :=
    volumeReal_pos_of_isOpen_nonempty_isBounded isOpen_ball (nonempty_ball.mpr one_pos)
      isBounded_ball
  have hreal_eq : volume.real B₁ = volume.real B₂ := by
    rw [Measure.real_def, Measure.real_def, hvolB₁_eq]
  have hvolS_eq : volume.real S = 2 * volume.real B₁ := by
    have hadd : volume.real (B₁ ∪ B₂) = volume.real B₁ + volume.real B₂ := by
      rw [Measure.real_def, Measure.real_def, Measure.real_def,
        measure_union hdisj isOpen_ball.measurableSet,
        ENNReal.toReal_add hB₁_fin.ne hB₂_fin.ne]
    change volume.real (B₁ ∪ B₂) = _
    linarith
  have hvolS_pos : 0 < volume.real S := by linarith
  have hρ₀ : IsProbDensityOn S ρ₀ := by
    obtain ⟨hmeas1, hnn1, hzero1, _⟩ := isProbDensityOn_iff.mp
      (isProbDensityOn_indicator_div_volume (Ω := B₁) isOpen_ball
        (nonempty_ball.mpr one_pos) isBounded_ball)
    refine isProbDensityOn_iff.mpr ⟨hmeas1, fun x _ ↦ ?_, fun x hx ↦ ?_, ?_⟩
    · dsimp only [ρ₀]
      by_cases hx1 : x ∈ B₁
      · exact hnn1 x hx1
      · rw [hzero1 x hx1]
    · exact hzero1 x (fun hx1 ↦ hx (Or.inl hx1))
    · change ∫ x in B₁ ∪ B₂, B₁.indicator (fun _ ↦ (volume.real B₁)⁻¹) x = 1
      rw [setIntegral_indicator isOpen_ball.measurableSet,
        Set.inter_eq_right.mpr subset_union_left, setIntegral_const, smul_eq_mul,
        mul_inv_cancel₀ hvolB₁_pos.ne']
  have hρinf : IsProbDensityOn S ρinf :=
    isProbDensityOn_indicator_div_volume Ω.isOpen
      ⟨c₁, Or.inl (mem_ball_self one_pos)⟩ hbddS
  have hpos_inf : ∀ x ∈ S, (volume.real S)⁻¹ ≤ ρinf x := fun x hx ↦ by
    dsimp only [ρinf]
    rw [Set.indicator_of_mem hx]
  have hc1_inf : ContDiffOn ℝ 1 ρinf S :=
    contDiffOn_const.congr fun x hx ↦ Set.indicator_of_mem hx _
  have hdiff_inf : DifferentiableOn ℝ ρinf S := hc1_inf.differentiableOn one_ne_zero
  have hgrad_inf_zero : ∀ x ∈ S, gradient ρinf x = 0 := fun x hx ↦ by
    have heq : ρinf =ᶠ[𝓝 x] fun _ ↦ (volume.real S)⁻¹ :=
      Filter.eventually_of_mem (Ω.isOpen.mem_nhds hx) fun y hy ↦ Set.indicator_of_mem hy _
    rw [Filter.EventuallyEq.gradient_eq heq, gradient_fun_const]
  have hlogGrad_inf_zero : ∀ x ∈ S, logGrad ρinf x = 0 := fun x hx ↦ by
    have hdiff_x : DifferentiableAt ℝ ρinf x :=
      hdiff_inf.differentiableAt (Ω.isOpen.mem_nhds hx)
    have hpos_x : 0 < ρinf x := (inv_pos.mpr hvolS_pos).trans_le (hpos_inf x hx)
    rw [logGrad_eq_inv_smul_gradient hdiff_x hpos_x, hgrad_inf_zero x hx, smul_zero]
  have hlip_inf : LipschitzOnWith 0 (gradient ρinf) S :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
      simp [hgrad_inf_zero x hx, hgrad_inf_zero y hy]
  have hsol : IsWeakNeumannFokkerPlanckSolution Ω ρ₀ ρinf (fun _ ↦ ρ₀) := by
    have : IsFiniteMeasure (volume.restrict S) :=
      ⟨by simpa [Measure.restrict_apply_univ] using hbddS.measure_lt_top⟩
    have hc1_ρ₀ : ContDiffOn ℝ 1 ρ₀ S := by
      intro x hx
      rcases hx with hx1 | hx2
      · have heq : ρ₀ =ᶠ[𝓝 x] fun _ ↦ (volume.real B₁)⁻¹ :=
          Filter.eventually_of_mem (isOpen_ball.mem_nhds hx1) fun y hy ↦ Set.indicator_of_mem hy _
        exact (contDiffAt_const.congr_of_eventuallyEq heq).contDiffWithinAt
      · have heq : ρ₀ =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
          Filter.eventually_of_mem (isOpen_ball.mem_nhds hx2) fun y hy ↦
            Set.indicator_of_notMem (Set.disjoint_right.1 hdisj hy) _
        exact (contDiffAt_const.congr_of_eventuallyEq heq).contDiffWithinAt
    have hgrad_ρ₀_zero : ∀ x ∈ S, gradient ρ₀ x = 0 := fun x hx ↦ by
      rcases hx with hx1 | hx2
      · have heq : ρ₀ =ᶠ[𝓝 x] fun _ ↦ (volume.real B₁)⁻¹ :=
          Filter.eventually_of_mem (isOpen_ball.mem_nhds hx1) fun y hy ↦ Set.indicator_of_mem hy _
        rw [Filter.EventuallyEq.gradient_eq heq, gradient_fun_const]
      · have heq : ρ₀ =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
          Filter.eventually_of_mem (isOpen_ball.mem_nhds hx2) fun y hy ↦
            Set.indicator_of_notMem (Set.disjoint_right.1 hdisj hy) _
        rw [Filter.EventuallyEq.gradient_eq heq, gradient_fun_const]
    have hρ₀_meas : Measurable ρ₀ := (isProbDensityOn_iff.mp hρ₀).1
    have hρ₀_memLp : MemLp ρ₀ 2 (volume.restrict S) := by
      refine MemLp.of_bound hρ₀_meas.aestronglyMeasurable (volume.real B₁)⁻¹ ?_
      filter_upwards with x
      dsimp only [ρ₀]
      by_cases hx1 : x ∈ B₁
      · rw [Set.indicator_of_mem hx1, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hvolB₁_pos)]
      · rw [Set.indicator_of_notMem hx1, norm_zero]
        exact inv_nonneg.mpr hvolB₁_pos.le
    have hgrad_ρ₀_memLp : MemLp (gradient ρ₀) 2 (volume.restrict S) := by
      have hae0 : gradient ρ₀ =ᵐ[volume.restrict S] 0 := by
        filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
        exact hgrad_ρ₀_zero x hx
      exact (memLp_const (0 : EuclideanSpace ℝ (Fin 2))).ae_eq hae0.symm
    obtain ⟨w₀, hw₀_val, hw₀_grad⟩ :=
      TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn (Omega := Ω)
        hc1_ρ₀ hρ₀_memLp hgrad_ρ₀_memLp
    refine isWeakNeumannFokkerPlanckSolution_iff.mpr
      ⟨fun _ _ ↦ hρ₀,
        ⟨ContinuousMap.const _ (wassersteinOfDensity hbddS hρ₀),
          fun _ ↦ coe_wassersteinOfDensity hbddS hρ₀⟩,
        Filter.EventuallyEq.rfl, fun a b _ _ ↦ ?_⟩
    refine ⟨fun _ ↦ w₀, ?_, fun _ _ ↦ hw₀_val, fun φ _ ↦ ?_⟩
    · have : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
        ⟨by simp [Real.volume_Ioo]⟩
      exact memLp_const (TauCeti.W1p.gradient w₀)
    · rw [sub_self]
      have hzero_int : ∀ _ : ℝ, ∫ x in S,
          ⟪gradient φ x, ρ₀ x • logGrad ρinf x -
            (TauCeti.W1p.gradient w₀ :
              EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x⟫_ℝ = 0 := by
        intro _
        have hae : (fun x ↦ ⟪gradient φ x, ρ₀ x • logGrad ρinf x -
            (TauCeti.W1p.gradient w₀ :
              EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x⟫_ℝ) =ᵐ[
            volume.restrict S] fun _ ↦ (0 : ℝ) := by
          filter_upwards [hw₀_grad, ae_restrict_mem Ω.isOpen.measurableSet] with x hgx hx
          rw [hgx, hlogGrad_inf_zero x hx, hgrad_ρ₀_zero x hx, smul_zero,
            sub_self, inner_zero_right]
        rw [integral_congr_ae hae, setIntegral_const, smul_zero]
      have hfun0 : (fun t : ℝ ↦ ∫ x in S,
          ⟪gradient φ x, ρ₀ x • logGrad ρinf x -
            (TauCeti.W1p.gradient w₀ :
              EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x⟫_ℝ) = fun _ ↦ 0 :=
        funext hzero_int
      change 0 = ∫ t in a..b, ∫ x in S,
        ⟪gradient φ x, ρ₀ x • logGrad ρinf x -
          (TauCeti.W1p.gradient w₀ :
            EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x⟫_ℝ
      rw [hfun0, intervalIntegral.integral_const, smul_zero]
  have hcongr_B₁ : ∀ x ∈ B₁, |ρ₀ x - ρinf x| = (2 * volume.real B₁)⁻¹ := fun x hx1 ↦ by
    have hxS : x ∈ S := Or.inl hx1
    dsimp only [ρ₀, ρinf]
    rw [Set.indicator_of_mem hx1, Set.indicator_of_mem hxS, hvolS_eq]
    have hval : (volume.real B₁)⁻¹ - (2 * volume.real B₁)⁻¹ = (2 * volume.real B₁)⁻¹ := by
      field_simp [hvolB₁_pos.ne']; ring
    rw [hval, abs_of_pos (by positivity)]
  have hcongr_B₂ : ∀ x ∈ B₂, |ρ₀ x - ρinf x| = (2 * volume.real B₁)⁻¹ := fun x hx2 ↦ by
    have hxS : x ∈ S := Or.inr hx2
    have hnot1 : x ∉ B₁ := Set.disjoint_right.1 hdisj hx2
    dsimp only [ρ₀, ρinf]
    rw [Set.indicator_of_notMem hnot1, Set.indicator_of_mem hxS, hvolS_eq, zero_sub, abs_neg,
      abs_of_pos (by positivity)]
  have hl1_eq_one : ∫ x in S, |ρ₀ x - ρinf x| = 1 := by
    have hint1 : IntegrableOn (fun x ↦ |ρ₀ x - ρinf x|) B₁ volume := by
      have hae : (fun x ↦ |ρ₀ x - ρinf x|) =ᵐ[volume.restrict B₁]
          fun _ ↦ (2 * volume.real B₁)⁻¹ := by
        filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx1
        exact hcongr_B₁ x hx1
      exact (integrableOn_const (hs := hB₁_fin.ne)).congr_fun_ae hae.symm
    have hint2 : IntegrableOn (fun x ↦ |ρ₀ x - ρinf x|) B₂ volume := by
      have hae : (fun x ↦ |ρ₀ x - ρinf x|) =ᵐ[volume.restrict B₂]
          fun _ ↦ (2 * volume.real B₁)⁻¹ := by
        filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx2
        exact hcongr_B₂ x hx2
      exact (integrableOn_const (hs := hB₂_fin.ne)).congr_fun_ae hae.symm
    change ∫ x in B₁ ∪ B₂, |ρ₀ x - ρinf x| = 1
    rw [setIntegral_union hdisj isOpen_ball.measurableSet hint1 hint2]
    have hI1 : ∫ x in B₁, |ρ₀ x - ρinf x| = 1 / 2 := by
      rw [setIntegral_congr_fun isOpen_ball.measurableSet hcongr_B₁, setIntegral_const,
        smul_eq_mul]
      change volume.real B₁ * (2 * volume.real B₁)⁻¹ = 1 / 2
      field_simp [hvolB₁_pos.ne']
    have hI2 : ∫ x in B₂, |ρ₀ x - ρinf x| = 1 / 2 := by
      rw [setIntegral_congr_fun isOpen_ball.measurableSet hcongr_B₂, setIntegral_const,
        smul_eq_mul]
      change volume.real B₂ * (2 * volume.real B₁)⁻¹ = 1 / 2
      rw [← hreal_eq]
      field_simp [hvolB₁_pos.ne']
    linarith
  have hnot_tendsto :
      ¬ Tendsto (fun t : ℝ ↦ ∫ x in S, |(fun _ ↦ ρ₀) t x - ρinf x|) atTop (nhds 0) := by
    simp_rw [hl1_eq_one]
    intro htend
    have h01 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds htend
    exact one_ne_zero h01
  exact ⟨hS_lip, hnot_conn, hρ₀, hρinf,
    ⟨(volume.real S)⁻¹, inv_pos.mpr hvolS_pos, hpos_inf⟩,
    hdiff_inf, ⟨0, hlip_inf⟩, hsol, hnot_tendsto⟩

end BaseCaseAndSharpness

/-! ### 2. Canonical Megatheorem: Neumann Fokker–Planck Well-Posedness and Convergence -/

/-- **Neumann Fokker–Planck Global Well-Posedness, Interior $C^1$ Positivity, $L^1$ Convergence,
and Characteristic Transport Theorem** (Lions 1961, *Équations différentielles opérationnelles et
problèmes aux limites*, Ch. IV; Moser 1964, *Comm. Pure Appl. Math.* 17, 101–134;
Ladyzhenskaya–Solonnikov–Ural'tseva 1968, *Linear and Quasilinear Equations of Parabolic Type*,
Ch. II Lemma 3.3 & Ch. IV §9; Ambrosio–Gigli–Savaré 2008, *Gradient Flows in Metric Spaces and in
the Space of Probability Measures*, Ch. 8 & 11; Iollo–Taddei 2025, "Point-set registration in
bounded domains via the Fokker–Planck equation", *C. R. Math. Acad. Sci. Paris* **363**(G8),
809–824, DOI `10.5802/crmath.753`, Proposition 2.1):
on a connected bounded Lipschitz domain $\Omega \subseteq \mathbb{R}^d$, given an initial
probability density $\rho_0$ on $\Omega$ and a target probability density $\rho_\infty$ on $\Omega$
that is uniformly bounded below by a positive constant, differentiable on $\Omega$, and has
Lipschitz-continuous gradient on $\Omega$:
1. there exists a weak Neumann Fokker–Planck solution $\rho$ with initial data $\rho_0$ and
   equilibrium $\rho_\infty$;
2. for every $t > 0$, $\rho(t, \cdot)$ is of class $C^1$ and strictly positive throughout
   $\Omega$ (pinning the representative $\rho(t)$ pointwise everywhere on $\Omega$ for all $t > 0$);
3. every weak Neumann Fokker–Planck solution $\rho'$ agrees with $\rho$ almost everywhere on
   $\Omega$ at every $t \ge 0$ (and hence pointwise on $\Omega$ for all $t > 0$ whenever $\rho'(t)$
   is spatially continuous on $\Omega$);
4. $\int_\Omega |\rho(t, x) - \rho_\infty(x)|\,\mathrm{d}x \to 0$ as $t \to \infty$;
5. for any measurable global characteristic flow $\Phi : \mathbb{R} \times \mathbb{R}^d \to
   \mathbb{R}^d$ preserving $\Omega$, starting at $\Phi(0) = \mathrm{id}$, continuous in time on
   $[0, \infty)$, and solving $\partial_t \Phi(t, \xi) = v(t, \Phi(t, \xi))$ on $(0, \infty)$ for
   a transport velocity $v(t, x) = \nabla(\log \rho_\infty - \log \rho(t, \cdot))(x)$ that is
   spatially uniformly Lipschitz and bounded on $\Omega$ over $(0, T)$ for every $T > 0$, the
   pushforward of $\rho_0\,\mathrm{Leb}\llcorner\Omega$ under $\Phi(t)$ equals
   $\rho(t)\,\mathrm{Leb}\llcorner\Omega$ for all $t \ge 0$.

Base cases and full joint-hypothesis witnesses (proved under standard Lean axioms) are established
in `isWeakNeumannFokkerPlanckSolution_const_equilibrium`,
`exists_weakNeumannFokkerPlanckSolution_ball_fin_two`, and
`exists_regular_weakNeumannFokkerPlanckSolution_ball_fin_two`; pointwise uniqueness and velocity
transfer for continuous representatives are established in
`eqOn_and_fpVelocity_eq_of_ae_eq_of_continuousOn`; sharpness of connectedness (`IsConnected Ω`) is
established in `exists_weakNeumannFokkerPlanckSolution_disconnected_not_tendsto`. -/
megatheorem neumannFokkerPlanck_wellPosedness_and_convergence
    {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ρ₀ ρinf : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ₀ : IsProbDensityOn (Ω : Set _) ρ₀)
    (hρinf : IsProbDensityOn (Ω : Set _) ρinf)
    (hpos : ∃ c > 0, ∀ x ∈ (Ω : Set _), c ≤ ρinf x)
    (hdiff : DifferentiableOn ℝ ρinf (Ω : Set _))
    (hlip : ∃ L : ℝ≥0, LipschitzOnWith L (gradient ρinf) (Ω : Set _)) :
    ∃ ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
      IsWeakNeumannFokkerPlanckSolution Ω ρ₀ ρinf ρ ∧
      (∀ t > 0, ContDiffOn ℝ 1 (ρ t) (Ω : Set _) ∧ ∀ x ∈ (Ω : Set _), 0 < ρ t x) ∧
      (∀ ρ', IsWeakNeumannFokkerPlanckSolution Ω ρ₀ ρinf ρ' →
        ∀ t ≥ 0, ρ' t =ᵐ[volume.restrict (Ω : Set _)] ρ t) ∧
      Filter.Tendsto (fun t ↦ ∫ x in (Ω : Set _), |ρ t x - ρinf x|) Filter.atTop (nhds 0) ∧
      (∀ Φ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
        Φ 0 = id →
        (∀ t ≥ 0, Set.MapsTo (Φ t) (Ω : Set _) (Ω : Set _)) →
        Measurable (Function.uncurry Φ) →
        (∀ ξ ∈ (Ω : Set _), ContinuousOn (fun t ↦ Φ t ξ) (Set.Ici 0)) →
        (∀ ξ ∈ (Ω : Set _), ∀ t > 0,
          HasDerivAt (fun τ ↦ Φ τ ξ) (fpVelocity (Real.log ∘ ρinf) ρ t (Φ t ξ)) t) →
        (∀ T > 0, ∃ K : ℝ≥0, ∀ t ∈ Set.Ioo 0 T,
          LipschitzOnWith K (fpVelocity (Real.log ∘ ρinf) ρ t) (Ω : Set _)) →
        (∀ T > 0, ∃ M : ℝ, ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ (Ω : Set _),
          ‖fpVelocity (Real.log ∘ ρinf) ρ t x‖ ≤ M) →
        ∀ t ≥ 0,
          (probMeasureOfDensity (Ω : Set _) ρ₀).map (Φ t) =
            probMeasureOfDensity (Ω : Set _) (ρ t))

/-! ### 3. Standard Corollaries -/

section Corollaries

/-- Existence and a.e.-uniqueness of the weak Neumann Fokker–Planck solution on a connected bounded
Lipschitz domain. -/
@[megatheorem_corollary]
theorem existsUnique_weakNeumannFokkerPlanckSolution
    {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ρ₀ ρinf : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ₀ : IsProbDensityOn (Ω : Set _) ρ₀)
    (hρinf : IsProbDensityOn (Ω : Set _) ρinf)
    (hpos : ∃ c > 0, ∀ x ∈ (Ω : Set _), c ≤ ρinf x)
    (hdiff : DifferentiableOn ℝ ρinf (Ω : Set _))
    (hlip : ∃ L : ℝ≥0, LipschitzOnWith L (gradient ρinf) (Ω : Set _)) :
    ∃ ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
      IsWeakNeumannFokkerPlanckSolution Ω ρ₀ ρinf ρ ∧
      ∀ ρ', IsWeakNeumannFokkerPlanckSolution Ω ρ₀ ρinf ρ' →
        ∀ t ≥ 0, ρ' t =ᵐ[volume.restrict (Ω : Set _)] ρ t := by
  obtain ⟨ρ, hsol, -, huniq, -, -⟩ :=
    neumannFokkerPlanck_wellPosedness_and_convergence hΩ hconn hρ₀ hρinf hpos hdiff hlip
  exact ⟨ρ, hsol, huniq⟩

/-- Every weak Neumann Fokker–Planck solution on a connected bounded Lipschitz domain converges in
$L^1(\Omega)$ to the target equilibrium density $\rho_\infty$ as $t \to \infty$. -/
@[megatheorem_corollary]
theorem tendsto_l1_weakNeumannFokkerPlanckSolution
    {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ρ₀ ρinf : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ₀ : IsProbDensityOn (Ω : Set _) ρ₀)
    (hρinf : IsProbDensityOn (Ω : Set _) ρinf)
    (hpos : ∃ c > 0, ∀ x ∈ (Ω : Set _), c ≤ ρinf x)
    (hdiff : DifferentiableOn ℝ ρinf (Ω : Set _))
    (hlip : ∃ L : ℝ≥0, LipschitzOnWith L (gradient ρinf) (Ω : Set _))
    {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : IsWeakNeumannFokkerPlanckSolution Ω ρ₀ ρinf ρ) :
    Filter.Tendsto (fun t ↦ ∫ x in (Ω : Set _), |ρ t x - ρinf x|) Filter.atTop (nhds 0) := by
  obtain ⟨ρ₁, _, -, huniq, htend, -⟩ :=
    neumannFokkerPlanck_wellPosedness_and_convergence hΩ hconn hρ₀ hρinf hpos hdiff hlip
  refine htend.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
  refine integral_congr_ae ?_
  filter_upwards [huniq ρ hsol t ht] with x hx
  rw [hx]

/-- Propagation of iid samples along the deterministic Fokker–Planck transport flow: for any
connected bounded Lipschitz domain $\Omega$ and regular positive equilibrium $\rho_\infty$, the
unique $C^1$ strictly positive canonical weak Neumann Fokker–Planck solution $\rho$ has the
property that whenever $X_i \sim \rho_0\,\mathrm{Leb}\llcorner\Omega$ are independent and
identically distributed and $\Phi$ is a regular characteristic flow of $\rho$, at every time
$t \ge 0$ the transported particles $\Phi(t, X_i)$ remain independent and identically distributed
with law $\rho(t)\,\mathrm{Leb}\llcorner\Omega$. -/
@[megatheorem_corollary]
theorem iIndepFun_and_hasLaw_transportFlow_of_weakNeumannFokkerPlanck
    {d : ℕ} {ι Ωp : Type*} [MeasurableSpace Ωp]
    {P : Measure Ωp}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ρ₀ ρinf : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ₀ : IsProbDensityOn (Ω : Set _) ρ₀)
    (hρinf : IsProbDensityOn (Ω : Set _) ρinf)
    (hpos : ∃ c > 0, ∀ x ∈ (Ω : Set _), c ≤ ρinf x)
    (hdiff : DifferentiableOn ℝ ρinf (Ω : Set _))
    (hlip : ∃ L : ℝ≥0, LipschitzOnWith L (gradient ρinf) (Ω : Set _))
    {X : ι → Ωp → EuclideanSpace ℝ (Fin d)}
    (hind : ProbabilityTheory.iIndepFun X P)
    (hlaw : ∀ i, ProbabilityTheory.HasLaw (X i) (probMeasureOfDensity (Ω : Set _) ρ₀) P) :
    ∃ ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
      IsWeakNeumannFokkerPlanckSolution Ω ρ₀ ρinf ρ ∧
      (∀ t > 0, ContDiffOn ℝ 1 (ρ t) (Ω : Set _) ∧ ∀ x ∈ (Ω : Set _), 0 < ρ t x) ∧
      ∀ Φ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
        Φ 0 = id →
        (∀ t ≥ 0, Set.MapsTo (Φ t) (Ω : Set _) (Ω : Set _)) →
        Measurable (Function.uncurry Φ) →
        (∀ ξ ∈ (Ω : Set _), ContinuousOn (fun t ↦ Φ t ξ) (Set.Ici 0)) →
        (∀ ξ ∈ (Ω : Set _), ∀ t > 0,
          HasDerivAt (fun τ ↦ Φ τ ξ) (fpVelocity (Real.log ∘ ρinf) ρ t (Φ t ξ)) t) →
        (∀ T > 0, ∃ K : ℝ≥0, ∀ t ∈ Set.Ioo 0 T,
          LipschitzOnWith K (fpVelocity (Real.log ∘ ρinf) ρ t) (Ω : Set _)) →
        (∀ T > 0, ∃ M : ℝ, ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ (Ω : Set _),
          ‖fpVelocity (Real.log ∘ ρinf) ρ t x‖ ≤ M) →
        ∀ t ≥ 0,
          ProbabilityTheory.iIndepFun (fun i ω ↦ Φ t (X i ω)) P ∧
            ∀ i, ProbabilityTheory.HasLaw (fun ω ↦ Φ t (X i ω))
              (probMeasureOfDensity (Ω : Set _) (ρ t)) P := by
  obtain ⟨ρ, hsol, hreg, -, -, hpush⟩ :=
    neumannFokkerPlanck_wellPosedness_and_convergence hΩ hconn hρ₀ hρinf hpos hdiff hlip
  refine ⟨ρ, hsol, hreg, fun Φ hΦ0 hΦmaps hΦmeas hΦcont hΦode hΦlip hΦbdd t ht ↦ ?_⟩
  have hΦt_meas : Measurable (Φ t) := hΦmeas.comp (measurable_const.prodMk measurable_id)
  have hmap : (probMeasureOfDensity (Ω : Set _) ρ₀).map (Φ t) =
      probMeasureOfDensity (Ω : Set _) (ρ t) :=
    hpush Φ hΦ0 hΦmaps hΦmeas hΦcont hΦode hΦlip hΦbdd t ht
  exact iIndepFun_and_hasLaw_of_map_eq hind hlaw hΦt_meas hmap

/-- **Characteristic-flow pushforward and iid propagation for any spatially continuous weak
solution**: if $\rho'$ is any weak Neumann Fokker–Planck solution on $\Omega$ such that
$\rho'(t, \cdot)$ is continuous on $\Omega$ for every $t > 0$, then $\rho'$ agrees pointwise with
the canonical $C^1$ positive solution on $(0, \infty) \times \Omega$, inherits the exact same
pointwise Fokker–Planck transport velocity on $\Omega$, and every regular characteristic flow
$\Phi$ driven by `fpVelocity (Real.log ∘ ρinf) ρ'` pushes $\mu_{\rho_0}$ forward to
$\mu_{\rho'(t)}$ and propagates independent identically distributed samples. -/
@[megatheorem_corollary]
theorem map_and_iIndepFun_transportFlow_of_continuousOn_weakNeumannFokkerPlanck
    {d : ℕ} {ι Ωp : Type*} [MeasurableSpace Ωp]
    {P : Measure Ωp}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ρ₀ ρinf : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ₀ : IsProbDensityOn (Ω : Set _) ρ₀)
    (hρinf : IsProbDensityOn (Ω : Set _) ρinf)
    (hpos : ∃ c > 0, ∀ x ∈ (Ω : Set _), c ≤ ρinf x)
    (hdiff : DifferentiableOn ℝ ρinf (Ω : Set _))
    (hlip : ∃ L : ℝ≥0, LipschitzOnWith L (gradient ρinf) (Ω : Set _))
    {ρ' : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : IsWeakNeumannFokkerPlanckSolution Ω ρ₀ ρinf ρ')
    (hcont : ∀ t > 0, ContinuousOn (ρ' t) (Ω : Set _))
    {Φ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hΦ0 : Φ 0 = id)
    (hΦmaps : ∀ t ≥ 0, Set.MapsTo (Φ t) (Ω : Set _) (Ω : Set _))
    (hΦmeas : Measurable (Function.uncurry Φ))
    (hΦcont : ∀ ξ ∈ (Ω : Set _), ContinuousOn (fun t ↦ Φ t ξ) (Set.Ici 0))
    (hΦode : ∀ ξ ∈ (Ω : Set _), ∀ t > 0,
      HasDerivAt (fun τ ↦ Φ τ ξ) (fpVelocity (Real.log ∘ ρinf) ρ' t (Φ t ξ)) t)
    (hΦlip : ∀ T > 0, ∃ K : ℝ≥0, ∀ t ∈ Set.Ioo 0 T,
      LipschitzOnWith K (fpVelocity (Real.log ∘ ρinf) ρ' t) (Ω : Set _))
    (hΦbdd : ∀ T > 0, ∃ M : ℝ, ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ (Ω : Set _),
      ‖fpVelocity (Real.log ∘ ρinf) ρ' t x‖ ≤ M)
    {X : ι → Ωp → EuclideanSpace ℝ (Fin d)}
    (hind : ProbabilityTheory.iIndepFun X P)
    (hlaw : ∀ i, ProbabilityTheory.HasLaw (X i) (probMeasureOfDensity (Ω : Set _) ρ₀) P)
    {t : ℝ} (ht : 0 ≤ t) :
    (probMeasureOfDensity (Ω : Set _) ρ₀).map (Φ t) =
        probMeasureOfDensity (Ω : Set _) (ρ' t) ∧
      ProbabilityTheory.iIndepFun (fun i ω ↦ Φ t (X i ω)) P ∧
      ∀ i, ProbabilityTheory.HasLaw (fun ω ↦ Φ t (X i ω))
        (probMeasureOfDensity (Ω : Set _) (ρ' t)) P := by
  obtain ⟨ρ, _, hreg, huniq, -, hpush⟩ :=
    neumannFokkerPlanck_wellPosedness_and_convergence hΩ hconn hρ₀ hρinf hpos hdiff hlip
  have hvel : ∀ s > 0, ∀ x ∈ (Ω : Set _),
      fpVelocity (Real.log ∘ ρinf) ρ' s x = fpVelocity (Real.log ∘ ρinf) ρ s x := fun s hs ↦
    (eqOn_and_fpVelocity_eq_of_ae_eq_of_continuousOn
      (hcont s hs) (hreg s hs).1.continuousOn (huniq ρ' hsol s hs.le)).2
  have hΦode' : ∀ ξ ∈ (Ω : Set _), ∀ s > 0,
      HasDerivAt (fun τ ↦ Φ τ ξ) (fpVelocity (Real.log ∘ ρinf) ρ s (Φ s ξ)) s := fun ξ hξ s hs ↦ by
    rw [← hvel s hs (Φ s ξ) (hΦmaps s hs.le hξ)]
    exact hΦode ξ hξ s hs
  have hΦlip' : ∀ T > 0, ∃ K : ℝ≥0, ∀ s ∈ Set.Ioo 0 T,
      LipschitzOnWith K (fpVelocity (Real.log ∘ ρinf) ρ s) (Ω : Set _) := fun T hT ↦ by
    obtain ⟨K, hK⟩ := hΦlip T hT
    refine ⟨K, fun s hs ↦ LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
    rw [← hvel s hs.1 x hx, ← hvel s hs.1 y hy]
    exact (hK s hs).dist_le_mul x hx y hy
  have hΦbdd' : ∀ T > 0, ∃ M : ℝ, ∀ s ∈ Set.Ioo 0 T, ∀ x ∈ (Ω : Set _),
      ‖fpVelocity (Real.log ∘ ρinf) ρ s x‖ ≤ M := fun T hT ↦ by
    obtain ⟨M, hM⟩ := hΦbdd T hT
    refine ⟨M, fun s hs x hx ↦ ?_⟩
    rw [← hvel s hs.1 x hx]
    exact hM s hs x hx
  have hmap_ρ : (probMeasureOfDensity (Ω : Set _) ρ₀).map (Φ t) =
      probMeasureOfDensity (Ω : Set _) (ρ t) :=
    hpush Φ hΦ0 hΦmaps hΦmeas hΦcont hΦode' hΦlip' hΦbdd' t ht
  have hmeas_eq : probMeasureOfDensity (Ω : Set _) (ρ t) =
      probMeasureOfDensity (Ω : Set _) (ρ' t) := by
    rw [probMeasureOfDensity_def, probMeasureOfDensity_def]
    exact withDensity_congr_ae ((huniq ρ' hsol t ht).symm.mono fun x hx ↦
      congrArg ENNReal.ofReal hx)
  have hmap : (probMeasureOfDensity (Ω : Set _) ρ₀).map (Φ t) =
      probMeasureOfDensity (Ω : Set _) (ρ' t) := hmap_ρ.trans hmeas_eq
  have hΦt_meas : Measurable (Φ t) := hΦmeas.comp (measurable_const.prodMk measurable_id)
  exact ⟨hmap, iIndepFun_and_hasLaw_of_map_eq hind hlaw hΦt_meas hmap⟩

end Corollaries

end PaperLib.FokkerPlanck

end

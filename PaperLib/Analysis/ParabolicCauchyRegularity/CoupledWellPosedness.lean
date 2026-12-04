module

public import PaperLib.Analysis.ParabolicCauchyRegularity.DivergenceSystem

import PaperLib.Analysis.ParabolicCauchyRegularity.WeightedGradientGronwall
import PaperLib.Analysis.ParabolicCauchyRegularity.CoupledContinuation

/-!
# Coupled Parabolic–ODE Cauchy Well-Posedness and Interior Moment–Gradient Regularity

Proved (under standard Lean axioms) well-posedness theorem, proved interior
conservation/moment/weighted-gradient
regularity theorem, and direct corollaries under standard Lean axioms for coupled nonlocal
divergence-form
parabolic–ODE Cauchy problems $\partial_t u = \mathrm{div}_v(A(y(t), v) \nabla_v u)$,
$\dot{y} = B(u, y)$ on $\mathbb{R}^d \times U$ ($U \subseteq \mathbb{R}^m$): local regular
existence, uniqueness on common and overlapping horizons, $\mathrm{O}(d)$ rotational-symmetry
preservation, finite-horizon continuation from precompact trajectories, $L^1$ mass conservation,
$L^2$ energy dissipation, weighted moment propagation and tempered-weight differentiation, and
weighted $L^2$-gradient Grönwall bounds on compact parameter subsets.

## Main declarations

- `TauCeti.PDE.coupled_parabolicODE_cauchy_wellPosedness`: theorem under standard Lean axioms
  establishing local
  regular existence, uniqueness, $\mathrm{O}(d)$ symmetry preservation, and precompact continuation.
- `TauCeti.PDE.parabolic_interior_moment_and_gradient_regularity`: theorem in Lean with standard
  axioms establishing
  $L^1$ mass conservation, $L^2$ energy dissipation, weighted $\mathcal{L}_\gamma$ moment
  propagation and tempered-weight differentiation, and weighted $L^2$-gradient Grönwall bounds.
- `TauCeti.PDE.exists_local_regular_parabolicODE_solution`,
  `TauCeti.PDE.regular_parabolicODE_solution_unique`,
  `TauCeti.PDE.regular_parabolicODE_solution_unique_on_min`,
  `TauCeti.PDE.regular_parabolicODE_solution_rotational_symmetry`,
  `TauCeti.PDE.exists_regular_parabolicODE_continuation_of_precompact`: direct (Lean with standard
  axioms) eliminators
  of `coupled_parabolicODE_cauchy_wellPosedness`.
- `TauCeti.PDE.regular_parabolicODE_mass_conservation`,
  `TauCeti.PDE.regular_parabolicODE_l2_eLpNorm_le`, `TauCeti.PDE.regular_parabolicODE_l2_norm_le`,
  `TauCeti.PDE.regular_parabolicODE_memWeightedSpaceL`,
  `TauCeti.PDE.regular_parabolicODE_tendsto_weightedSpaceLENorm_zero`,
  `TauCeti.PDE.regular_parabolicODE_tendsto_weightedSpaceLNorm_zero`,
  `TauCeti.PDE.regular_parabolicODE_moment_continuousOn`,
  `TauCeti.PDE.regular_parabolicODE_moment_hasDerivAt_weak`,
  `TauCeti.PDE.regular_parabolicODE_moment_hasDerivAt_div`,
  `TauCeti.PDE.regular_parabolicODE_moment_integrable`,
  `TauCeti.PDE.regular_parabolicODE_memLp_weighted_gradient`,
  `TauCeti.PDE.regular_parabolicODE_weighted_gradient_gronwall`,
  `TauCeti.PDE.regular_parabolicODE_weighted_gradient_gronwall_of_norm_rpow`,
  `TauCeti.PDE.regular_parabolicODE_h1_gradient_gronwall`: direct corollaries in Lean with standard
  axioms and
  equivalences derived from `parabolic_interior_moment_and_gradient_regularity`.
-/

@[expose] public section

namespace TauCeti.PDE

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Topology

/-! ### 1. Coupled Parabolic–ODE Well-Posedness and Interior Regularity Theorems -/

/-- **Coupled nonlocal divergence-form parabolic–ODE Cauchy well-posedness**: for every admissible
coupled parabolic–ODE system `(U, A, B)` on $\mathbb{R}^d \times \mathbb{R}^m$ and admissible
Cauchy initial data `(u₀, y₀)`:
(a) there exists a local regular coupled solution on `[0, T_loc)` for some `T_loc > 0`;
(b) any two regular solutions on a common horizon `[0, T)` agree identically in `y` on `[0, T)` and
almost everywhere in `u(t)` for every `t ∈ (0, T)`;
(c) if `(U, A, B)` is $\mathrm{O}(d)$-equivariant and `u₀` is $\mathrm{O}(d)$-invariant, then
every regular solution `u(t)` admits an $\mathrm{O}(d)$-invariant a.e. representative on `[0, T)`;
(d) every regular solution on `[0, T)` with a precompact trajectory in `U` extends to a regular
solution on `[0, T')` for some `T' > T`. -/
theorem coupled_parabolicODE_cauchy_wellPosedness {d m : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {B : (EuclideanSpace ℝ (Fin d) → ℝ) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {y₀ : EuclideanSpace ℝ (Fin m)}
    (hsys : IsAdmissibleParabolicODESystem U A B)
    (hinit : IsAdmissibleParabolicODEInitialData U u₀ y₀) :
    (∃ T_loc > 0, ∃ u y, IsRegularParabolicODESolutionOn U A B u₀ y₀ T_loc u y) ∧
    (∀ T > 0, ∀ u₁ y₁ u₂ y₂,
      IsRegularParabolicODESolutionOn U A B u₀ y₀ T u₁ y₁ →
      IsRegularParabolicODESolutionOn U A B u₀ y₀ T u₂ y₂ →
      (∀ t ∈ Set.Ico 0 T, y₁ t = y₂ t) ∧
        ∀ t ∈ Set.Ioo 0 T, u₁ t =ᵐ[volume] u₂ t) ∧
    (IsRotationallySymmetricParabolicODE U A B → IsRotationallyInvariantProfile u₀ →
      ∀ T u y, IsRegularParabolicODESolutionOn U A B u₀ y₀ T u y →
        ∀ t ∈ Set.Ico 0 T,
          ∃ w : EuclideanSpace ℝ (Fin d) → ℝ,
            IsRotationallyInvariantProfile w ∧ u t =ᵐ[volume] w) ∧
    (∀ T u y, IsRegularParabolicODESolutionOn U A B u₀ y₀ T u y →
      HasPrecompactParabolicODETrajectoryOn U T u y →
      ∃ T' > T, ∃ u' y',
        IsRegularParabolicODESolutionOn U A B u₀ y₀ T' u' y' ∧
        (∀ t ∈ Set.Ico 0 T, y' t = y t) ∧
        ∀ t ∈ Set.Ioo 0 T, u' t =ᵐ[volume] u t) :=
  coupled_parabolicODE_cauchy_wellPosedness_proof hsys hinit

/-- **Parabolic interior conservation, tempered moment testing, and weighted gradient
propagation**: for every admissible coupled parabolic–ODE system `(U, A, B)`, admissible initial
data `(u₀, y₀)`, and regular solution `(u, y)` on `[0, T)`:
(a) $L^1$ mass is conserved and the $L^2$ `eLpNorm` is nonincreasing on `[0, T)`;
(b) for every $\gamma \ge 0$ with `MemWeightedSpaceL γ u₀`, `u(t)` lies in `MemWeightedSpaceL γ`
on `[0, T)` with right-hand trace convergence at $0^+$, and every tempered moment weight `χ` of
order `γ` gives a moment continuous on `[0, T)` and differentiable on `(0, T)` with integrable
weak and divergence-form derivatives;
(c) for every $\gamma \ge 0$ with $\langle \cdot \rangle^{\gamma/2} \nabla_v u_0 \in L^2$, the
weighted gradient stays in $L^2$ on `[0, T)` and obeys an exponential Grönwall bound on every
compact parameter subset $K \subseteq U$. -/
theorem parabolic_interior_moment_and_gradient_regularity {d m : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {B : (EuclideanSpace ℝ (Fin d) → ℝ) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {y₀ : EuclideanSpace ℝ (Fin m)}
    {T : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin m)}
    (hsys : IsAdmissibleParabolicODESystem U A B)
    (hinit : IsAdmissibleParabolicODEInitialData U u₀ y₀)
    (hsol : IsRegularParabolicODESolutionOn U A B u₀ y₀ T u y) :
    (∀ t ∈ Set.Ico 0 T,
      (∫ v, u t v = ∫ v, u₀ v) ∧ eLpNorm (u t) 2 volume ≤ eLpNorm u₀ 2 volume) ∧
    (∀ γ : ℝ, 0 ≤ γ → MemWeightedSpaceL γ u₀ →
      (∀ t ∈ Set.Ico 0 T, MemWeightedSpaceL γ (u t)) ∧
      Filter.Tendsto (fun t ↦ weightedSpaceLENorm γ (u t - u₀)) (nhdsWithin 0 (Set.Ioi 0))
        (nhds 0) ∧
      ∀ χ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ, IsTemperedMomentWeightOn A y T γ χ →
        ContinuousOn (fun t ↦ ∫ v, χ t v * u t v) (Set.Ico 0 T) ∧
        ∀ t ∈ Set.Ioo 0 T,
          Integrable (fun v ↦ deriv (fun s ↦ χ s v) t * u t v) volume ∧
          Integrable (fun v ↦ inner ℝ (gradient (χ t) v)
            ((A (y t) v).toEuclideanLin (wholeSpaceWeakGradient (u t) v))) volume ∧
          Integrable (fun v ↦ pointwiseDiv
            (fun w ↦ (A (y t) w).toEuclideanLin (gradient (χ t) w)) v * u t v) volume ∧
          HasDerivAt (fun s ↦ ∫ v, χ s v * u s v)
            ((∫ v, deriv (fun s ↦ χ s v) t * u t v) -
              ∫ v, inner ℝ (gradient (χ t) v)
                ((A (y t) v).toEuclideanLin (wholeSpaceWeakGradient (u t) v))) t ∧
          HasDerivAt (fun s ↦ ∫ v, χ s v * u s v)
            ((∫ v, deriv (fun s ↦ χ s v) t * u t v) +
              ∫ v, pointwiseDiv (fun w ↦ (A (y t) w).toEuclideanLin (gradient (χ t) w)) v *
                u t v) t) ∧
    (∀ γ : ℝ, 0 ≤ γ →
      MemLp (fun v ↦ japaneseBracket v ^ (γ / 2) • wholeSpaceWeakGradient u₀ v) 2 volume →
      (∀ t ∈ Set.Ico 0 T,
        MemLp (fun v ↦ japaneseBracket v ^ (γ / 2) • wholeSpaceWeakGradient (u t) v) 2
          volume) ∧
      ∀ K ⊆ U, IsCompact K → ∃ C_K ≥ 0, ∀ t ∈ Set.Ico 0 T,
        (∀ s ∈ Set.Icc 0 t, y s ∈ K) →
        ∫ v, japaneseBracket v ^ γ * ‖wholeSpaceWeakGradient (u t) v‖ ^ 2 ≤
          Real.exp (C_K * t) *
            ∫ v, japaneseBracket v ^ γ * ‖wholeSpaceWeakGradient u₀ v‖ ^ 2) :=
  parabolic_interior_moment_and_gradient_regularity_proof hsys hinit hsol

/-! ### 2. Direct Corollaries of Coupled Cauchy Well-Posedness -/

section WellPosednessCorollaries

variable {d m : ℕ} {U : Set (EuclideanSpace ℝ (Fin m))}
  {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {B : (EuclideanSpace ℝ (Fin d) → ℝ) →
    EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
  {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {y₀ : EuclideanSpace ℝ (Fin m)}
  {T T₁ T₂ : ℝ} {u u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
  {y y₁ y₂ : ℝ → EuclideanSpace ℝ (Fin m)}

/-- Local regular existence for an admissible coupled parabolic–ODE Cauchy problem. -/
theorem exists_local_regular_parabolicODE_solution
    (hsys : IsAdmissibleParabolicODESystem U A B)
    (hinit : IsAdmissibleParabolicODEInitialData U u₀ y₀) :
    ∃ T_loc > 0, ∃ u y, IsRegularParabolicODESolutionOn U A B u₀ y₀ T_loc u y :=
  (coupled_parabolicODE_cauchy_wellPosedness hsys hinit).1

/-- Uniqueness of regular coupled parabolic–ODE solutions on a common horizon `[0, T)`. -/
theorem regular_parabolicODE_solution_unique
    (hsys : IsAdmissibleParabolicODESystem U A B)
    (hinit : IsAdmissibleParabolicODEInitialData U u₀ y₀)
    (hsol₁ : IsRegularParabolicODESolutionOn U A B u₀ y₀ T u₁ y₁)
    (hsol₂ : IsRegularParabolicODESolutionOn U A B u₀ y₀ T u₂ y₂) :
    (∀ t ∈ Set.Ico 0 T, y₁ t = y₂ t) ∧
      ∀ t ∈ Set.Ioo 0 T, u₁ t =ᵐ[volume] u₂ t :=
  (coupled_parabolicODE_cauchy_wellPosedness hsys hinit).2.1 T hsol₁.1 u₁ y₁ u₂ y₂
    hsol₁ hsol₂

/-- Uniqueness of regular coupled parabolic–ODE solutions on the overlap `[0, min T₁ T₂)` of
two existence horizons `[0, T₁)` and `[0, T₂)`. -/
theorem regular_parabolicODE_solution_unique_on_min
    (hsys : IsAdmissibleParabolicODESystem U A B)
    (hinit : IsAdmissibleParabolicODEInitialData U u₀ y₀)
    (hsol₁ : IsRegularParabolicODESolutionOn U A B u₀ y₀ T₁ u₁ y₁)
    (hsol₂ : IsRegularParabolicODESolutionOn U A B u₀ y₀ T₂ u₂ y₂) :
    (∀ t ∈ Set.Ico 0 (min T₁ T₂), y₁ t = y₂ t) ∧
      ∀ t ∈ Set.Ioo 0 (min T₁ T₂), u₁ t =ᵐ[volume] u₂ t := by
  have hmin : 0 < min T₁ T₂ := lt_min hsol₁.1 hsol₂.1
  exact regular_parabolicODE_solution_unique hsys hinit
    (hsol₁.mono hmin (min_le_left T₁ T₂)) (hsol₂.mono hmin (min_le_right T₁ T₂))

/-- Preservation of $\mathrm{O}(d)$ rotational symmetry along every regular coupled parabolic–ODE
solution. -/
theorem regular_parabolicODE_solution_rotational_symmetry
    (hsys : IsAdmissibleParabolicODESystem U A B)
    (hinit : IsAdmissibleParabolicODEInitialData U u₀ y₀)
    (hsym : IsRotationallySymmetricParabolicODE U A B)
    (hu₀_sym : IsRotationallyInvariantProfile u₀)
    (hsol : IsRegularParabolicODESolutionOn U A B u₀ y₀ T u y)
    {t : ℝ} (ht : t ∈ Set.Ico 0 T) :
    ∃ w : EuclideanSpace ℝ (Fin d) → ℝ,
      IsRotationallyInvariantProfile w ∧ u t =ᵐ[volume] w :=
  (coupled_parabolicODE_cauchy_wellPosedness hsys hinit).2.2.1 hsym hu₀_sym T u y hsol t ht

/-- Finite-horizon continuation of a regular coupled parabolic–ODE solution whose trajectory is
precompact in `U` on `[0, T)`. -/
theorem exists_regular_parabolicODE_continuation_of_precompact
    (hsys : IsAdmissibleParabolicODESystem U A B)
    (hinit : IsAdmissibleParabolicODEInitialData U u₀ y₀)
    (hsol : IsRegularParabolicODESolutionOn U A B u₀ y₀ T u y)
    (hpre : HasPrecompactParabolicODETrajectoryOn U T u y) :
    ∃ T' > T, ∃ u' y',
      IsRegularParabolicODESolutionOn U A B u₀ y₀ T' u' y' ∧
      (∀ t ∈ Set.Ico 0 T, y' t = y t) ∧
      ∀ t ∈ Set.Ioo 0 T, u' t =ᵐ[volume] u t :=
  (coupled_parabolicODE_cauchy_wellPosedness hsys hinit).2.2.2 T u y hsol hpre

end WellPosednessCorollaries

/-! ### 3. Direct Corollaries of Interior Conservation, Moment Testing, and Weighted Gradients -/

section InteriorRegularityCorollaries

variable {d m : ℕ} {U K : Set (EuclideanSpace ℝ (Fin m))}
  {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {B : (EuclideanSpace ℝ (Fin d) → ℝ) →
    EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
  {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {y₀ : EuclideanSpace ℝ (Fin m)}
  {T γ : ℝ} {u χ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
  {y : ℝ → EuclideanSpace ℝ (Fin m)}

/-- $L^1$ mass conservation along a regular coupled parabolic–ODE solution on `[0, T)`. -/
theorem regular_parabolicODE_mass_conservation
    (hsys : IsAdmissibleParabolicODESystem U A B)
    (hinit : IsAdmissibleParabolicODEInitialData U u₀ y₀)
    (hsol : IsRegularParabolicODESolutionOn U A B u₀ y₀ T u y)
    {t : ℝ} (ht : t ∈ Set.Ico 0 T) :
    ∫ v, u t v = ∫ v, u₀ v :=
  ((parabolic_interior_moment_and_gradient_regularity hsys hinit hsol).1 t ht).1

/-- Extended $L^2$ energy dissipation (`eLpNorm`) along a regular coupled parabolic–ODE solution
on `[0, T)`. -/
theorem regular_parabolicODE_l2_eLpNorm_le
    (hsys : IsAdmissibleParabolicODESystem U A B)
    (hinit : IsAdmissibleParabolicODEInitialData U u₀ y₀)
    (hsol : IsRegularParabolicODESolutionOn U A B u₀ y₀ T u y)
    {t : ℝ} (ht : t ∈ Set.Ico 0 T) :
    eLpNorm (u t) 2 volume ≤ eLpNorm u₀ 2 volume :=
  ((parabolic_interior_moment_and_gradient_regularity hsys hinit hsol).1 t ht).2

/-- Real $L^2$ energy dissipation along a regular coupled parabolic–ODE solution on `[0, T)`. -/
theorem regular_parabolicODE_l2_norm_le
    (hsys : IsAdmissibleParabolicODESystem U A B)
    (hinit : IsAdmissibleParabolicODEInitialData U u₀ y₀)
    (hsol : IsRegularParabolicODESolutionOn U A B u₀ y₀ T u y)
    {t : ℝ} (ht : t ∈ Set.Ico 0 T) :
    (eLpNorm (u t) 2 volume).toReal ≤ (eLpNorm u₀ 2 volume).toReal :=
  ENNReal.toReal_mono hinit.1.2.memLp_two.eLpNorm_lt_top.ne
    (regular_parabolicODE_l2_eLpNorm_le hsys hinit hsol ht)

/-- Propagation of weighted moment membership `MemWeightedSpaceL γ` on `[0, T)`. -/
theorem regular_parabolicODE_memWeightedSpaceL
    (hsys : IsAdmissibleParabolicODESystem U A B)
    (hinit : IsAdmissibleParabolicODEInitialData U u₀ y₀)
    (hsol : IsRegularParabolicODESolutionOn U A B u₀ y₀ T u y)
    (hγ : 0 ≤ γ) (hu₀ : MemWeightedSpaceL γ u₀) {t : ℝ} (ht : t ∈ Set.Ico 0 T) :
    MemWeightedSpaceL γ (u t) :=
  ((parabolic_interior_moment_and_gradient_regularity hsys hinit hsol).2.1 γ hγ hu₀).1 t ht

/-- Right-hand trace continuity at $t = 0^+$ in the extended seminorm `weightedSpaceLENorm γ`. -/
theorem regular_parabolicODE_tendsto_weightedSpaceLENorm_zero
    (hsys : IsAdmissibleParabolicODESystem U A B)
    (hinit : IsAdmissibleParabolicODEInitialData U u₀ y₀)
    (hsol : IsRegularParabolicODESolutionOn U A B u₀ y₀ T u y)
    (hγ : 0 ≤ γ) (hu₀ : MemWeightedSpaceL γ u₀) :
    Tendsto (fun t ↦ weightedSpaceLENorm γ (u t - u₀)) (𝓝[>] 0) (𝓝 0) :=
  ((parabolic_interior_moment_and_gradient_regularity hsys hinit hsol).2.1 γ hγ hu₀).2.1

/-- Right-hand trace continuity at $t = 0^+$ in the real seminorm `weightedSpaceLNorm γ`. -/
theorem regular_parabolicODE_tendsto_weightedSpaceLNorm_zero
    (hsys : IsAdmissibleParabolicODESystem U A B)
    (hinit : IsAdmissibleParabolicODEInitialData U u₀ y₀)
    (hsol : IsRegularParabolicODESolutionOn U A B u₀ y₀ T u y)
    (hγ : 0 ≤ γ) (hu₀ : MemWeightedSpaceL γ u₀) :
    Tendsto (fun t ↦ weightedSpaceLNorm γ (u t - u₀)) (𝓝[>] 0) (𝓝 0) :=
  (tendsto_weightedSpaceLNorm_nhds_zero_iff (Filter.mem_of_superset (Ioo_mem_nhdsGT hsol.1)
    fun _ ht ↦ (regular_parabolicODE_memWeightedSpaceL hsys hinit hsol hγ hu₀
      ⟨ht.1.le, ht.2⟩).sub hu₀)).mpr
    (regular_parabolicODE_tendsto_weightedSpaceLENorm_zero hsys hinit hsol hγ hu₀)

/-- Continuity on `[0, T)` of the tested moment `t ↦ ∫ v, χ t v * u t v` for a tempered moment
weight `χ` of order `γ`. -/
theorem regular_parabolicODE_moment_continuousOn
    (hsys : IsAdmissibleParabolicODESystem U A B)
    (hinit : IsAdmissibleParabolicODEInitialData U u₀ y₀)
    (hsol : IsRegularParabolicODESolutionOn U A B u₀ y₀ T u y)
    (hu₀ : MemWeightedSpaceL γ u₀) (hχ : IsTemperedMomentWeightOn A y T γ χ) :
    ContinuousOn (fun t ↦ ∫ v, χ t v * u t v) (Set.Ico 0 T) :=
  (((parabolic_interior_moment_and_gradient_regularity hsys hinit hsol).2.1 γ hχ.1 hu₀).2.2 χ
    hχ).1

/-- Weak-form moment differentiation at `t ∈ (0, T)` for a tempered moment weight `χ`. -/
theorem regular_parabolicODE_moment_hasDerivAt_weak
    (hsys : IsAdmissibleParabolicODESystem U A B)
    (hinit : IsAdmissibleParabolicODEInitialData U u₀ y₀)
    (hsol : IsRegularParabolicODESolutionOn U A B u₀ y₀ T u y)
    (hu₀ : MemWeightedSpaceL γ u₀) (hχ : IsTemperedMomentWeightOn A y T γ χ)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    HasDerivAt (fun s ↦ ∫ v, χ s v * u s v)
      ((∫ v, deriv (fun s ↦ χ s v) t * u t v) -
        ∫ v, inner ℝ (gradient (χ t) v)
          ((A (y t) v).toEuclideanLin (wholeSpaceWeakGradient (u t) v))) t :=
  ((((parabolic_interior_moment_and_gradient_regularity hsys hinit hsol).2.1 γ hχ.1 hu₀).2.2 χ
    hχ).2 t ht).2.2.2.1

/-- Divergence-form moment differentiation at `t ∈ (0, T)` for a tempered moment weight `χ`. -/
theorem regular_parabolicODE_moment_hasDerivAt_div
    (hsys : IsAdmissibleParabolicODESystem U A B)
    (hinit : IsAdmissibleParabolicODEInitialData U u₀ y₀)
    (hsol : IsRegularParabolicODESolutionOn U A B u₀ y₀ T u y)
    (hu₀ : MemWeightedSpaceL γ u₀) (hχ : IsTemperedMomentWeightOn A y T γ χ)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    HasDerivAt (fun s ↦ ∫ v, χ s v * u s v)
      ((∫ v, deriv (fun s ↦ χ s v) t * u t v) +
        ∫ v, pointwiseDiv (fun w ↦ (A (y t) w).toEuclideanLin (gradient (χ t) w)) v * u t v) t :=
  ((((parabolic_interior_moment_and_gradient_regularity hsys hinit hsol).2.1 γ hχ.1 hu₀).2.2 χ
    hχ).2 t ht).2.2.2.2

/-- Integrability of the three moment-derivative integrands at `t ∈ (0, T)` for a tempered moment
weight `χ`. -/
theorem regular_parabolicODE_moment_integrable
    (hsys : IsAdmissibleParabolicODESystem U A B)
    (hinit : IsAdmissibleParabolicODEInitialData U u₀ y₀)
    (hsol : IsRegularParabolicODESolutionOn U A B u₀ y₀ T u y)
    (hu₀ : MemWeightedSpaceL γ u₀) (hχ : IsTemperedMomentWeightOn A y T γ χ)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    Integrable (fun v ↦ deriv (fun s ↦ χ s v) t * u t v) volume ∧
    Integrable (fun v ↦ inner ℝ (gradient (χ t) v)
      ((A (y t) v).toEuclideanLin (wholeSpaceWeakGradient (u t) v))) volume ∧
    Integrable (fun v ↦ pointwiseDiv
      (fun w ↦ (A (y t) w).toEuclideanLin (gradient (χ t) w)) v * u t v) volume := by
  have h :=
    (((parabolic_interior_moment_and_gradient_regularity hsys hinit hsol).2.1 γ hχ.1 hu₀).2.2 χ
      hχ).2 t ht
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- Propagation of Japanese-bracket weighted $L^2$-gradient regularity on `[0, T)`. -/
theorem regular_parabolicODE_memLp_weighted_gradient
    (hsys : IsAdmissibleParabolicODESystem U A B)
    (hinit : IsAdmissibleParabolicODEInitialData U u₀ y₀)
    (hsol : IsRegularParabolicODESolutionOn U A B u₀ y₀ T u y)
    (hγ : 0 ≤ γ)
    (hgrad₀ : MemLp (fun v ↦ japaneseBracket v ^ (γ / 2) • wholeSpaceWeakGradient u₀ v)
      2 volume)
    {t : ℝ} (ht : t ∈ Set.Ico 0 T) :
    MemLp (fun v ↦ japaneseBracket v ^ (γ / 2) • wholeSpaceWeakGradient (u t) v) 2 volume :=
  ((parabolic_interior_moment_and_gradient_regularity hsys hinit hsol).2.2 γ hγ hgrad₀).1 t ht

/-- Exponential Grönwall bound for the Japanese-bracket weighted $L^2$-gradient on compact
subsets $K \subseteq U$. -/
theorem regular_parabolicODE_weighted_gradient_gronwall
    (hsys : IsAdmissibleParabolicODESystem U A B)
    (hinit : IsAdmissibleParabolicODEInitialData U u₀ y₀)
    (hsol : IsRegularParabolicODESolutionOn U A B u₀ y₀ T u y)
    (hγ : 0 ≤ γ)
    (hgrad₀ : MemLp (fun v ↦ japaneseBracket v ^ (γ / 2) • wholeSpaceWeakGradient u₀ v)
      2 volume)
    (hKU : K ⊆ U) (hK : IsCompact K) :
    ∃ C_K ≥ 0, ∀ t ∈ Set.Ico 0 T, (∀ s ∈ Set.Icc 0 t, y s ∈ K) →
      ∫ v, japaneseBracket v ^ γ * ‖wholeSpaceWeakGradient (u t) v‖ ^ 2 ≤
        Real.exp (C_K * t) *
          ∫ v, japaneseBracket v ^ γ * ‖wholeSpaceWeakGradient u₀ v‖ ^ 2 :=
  ((parabolic_interior_moment_and_gradient_regularity hsys hinit hsol).2.2 γ hγ hgrad₀).2
    K hKU hK

/-- Exponential Grönwall bound for the Japanese-bracket weighted $L^2$-gradient under the
equivalent homogeneous-weight hypothesis $\|\cdot\|^{\gamma/2} \nabla_v u_0 \in L^2$. -/
theorem regular_parabolicODE_weighted_gradient_gronwall_of_norm_rpow
    (hsys : IsAdmissibleParabolicODESystem U A B)
    (hinit : IsAdmissibleParabolicODEInitialData U u₀ y₀)
    (hsol : IsRegularParabolicODESolutionOn U A B u₀ y₀ T u y)
    (hγ : 0 ≤ γ)
    (hgrad₀ : MemLp (fun v ↦ ‖v‖ ^ (γ / 2) • wholeSpaceWeakGradient u₀ v) 2 volume)
    (hKU : K ⊆ U) (hK : IsCompact K) :
    ∃ C_K ≥ 0, ∀ t ∈ Set.Ico 0 T, (∀ s ∈ Set.Icc 0 t, y s ∈ K) →
      ∫ v, japaneseBracket v ^ γ * ‖wholeSpaceWeakGradient (u t) v‖ ^ 2 ≤
        Real.exp (C_K * t) *
          ∫ v, japaneseBracket v ^ γ * ‖wholeSpaceWeakGradient u₀ v‖ ^ 2 :=
  regular_parabolicODE_weighted_gradient_gronwall hsys hinit hsol hγ
    ((memLp_japaneseBracket_rpow_smul_iff hγ).mpr
      ⟨hinit.1.2.memLp_wholeSpaceWeakGradient, hgrad₀⟩)
    hKU hK

/-- Unweighted $H^1$ gradient Grönwall bound ($\gamma = 0$) on compact parameter subsets
$K \subseteq U$. -/
theorem regular_parabolicODE_h1_gradient_gronwall
    (hsys : IsAdmissibleParabolicODESystem U A B)
    (hinit : IsAdmissibleParabolicODEInitialData U u₀ y₀)
    (hsol : IsRegularParabolicODESolutionOn U A B u₀ y₀ T u y)
    (hKU : K ⊆ U) (hK : IsCompact K) :
    ∃ C_K ≥ 0, ∀ t ∈ Set.Ico 0 T, (∀ s ∈ Set.Icc 0 t, y s ∈ K) →
      ∫ v, ‖wholeSpaceWeakGradient (u t) v‖ ^ 2 ≤
        Real.exp (C_K * t) * ∫ v, ‖wholeSpaceWeakGradient u₀ v‖ ^ 2 := by
  simpa [Real.rpow_zero] using regular_parabolicODE_weighted_gradient_gronwall hsys hinit hsol
    le_rfl (by simpa [Real.rpow_zero] using hinit.1.2.memLp_wholeSpaceWeakGradient) hKU hK

end InteriorRegularityCorollaries

end TauCeti.PDE

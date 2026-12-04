/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.CenterManifoldReduction.Evolutionary
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Finiteness.Defs

import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Evolutionary Homological Iteration, Extended Tangent Dimension, and Trajectory Tracking

Algebraic and analytic machinery accompanying infinite-dimensional parabolic slow-manifold
reduction: extended state-parameter embeddings, equilibrium-locus coverage, extended tangent-space
dimension counting, the evolutionary homological operator and nonlinear remainder, exact residual
cancellation, adjoint solvability, bordered uniqueness on dissipative slow systems, unique bordered
solvability on sectorial slow systems, locally uniform asymptotic order-$k$ lifting, uniform
parameter-evaluation bounds, and combined emergence-plus-Grönwall finite-horizon trajectory
tracking. All results are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `PaperLib.Dynamics.extendedChartMap`,
  `PaperLib.Dynamics.admissibleEquilSet_subset_image_extendedChartMap`,
  `PaperLib.Dynamics.finrank_range_fderiv_extendedChartMap`: extended state-parameter embedding,
  equilibrium coverage, and extended tangent-space dimension.
* `PaperLib.Dynamics.evolutionaryHomologicalOp`,
  `PaperLib.Dynamics.SolvesEvolutionaryHomologicalEq`,
  `PaperLib.Dynamics.evolutionaryHomologicalRemainder`,
  `PaperLib.Dynamics.evolutionaryTangencyResidual_add_decomposition`,
  `PaperLib.Dynamics.evolutionaryTangencyResidual_add_eq_remainder`,
  `PaperLib.Dynamics.SolvesEvolutionaryHomologicalEq.reducedField_eq_of_adjoint`,
  `PaperLib.Dynamics.IsDissipativeSlowSystem.solvesHomologicalEq_reducedField_eq`,
  `PaperLib.Dynamics.solvesEvolutionaryHomologicalEq_reducedField_eq`,
  `PaperLib.Dynamics.solvesEvolutionaryHomologicalEq_chartMap_eq`,
  `PaperLib.Dynamics.IsSectorialSlowSystem.existsUnique_homological_solution`,
  `PaperLib.Dynamics.IsSectorialSlowSystem.homological_solution_snd_eq`,
  `PaperLib.Dynamics.isBigO_evolutionaryTangencyResidual_add`,
  `PaperLib.Dynamics.isAsymptoticSlowChartApprox_add`: evolutionary homological operator, bordered
  uniqueness and solvability, and asymptotic order-$k$ lifting.
* `PaperLib.Dynamics.norm_param_sub_le_of_norm_le_one`,
  `PaperLib.Dynamics.norm_param_sub_le_of_norm_eq_one`,
  `PaperLib.Dynamics.norm_reduced_approx_trajectory_sub_le`,
  `PaperLib.Dynamics.norm_trajectory_approx_reduced_le`: uniform parameter-evaluation bounds and
  Grönwall-plus-emergence finite-horizon trajectory tracking.

## References

* J. Carr (1981), *Applications of Centre Manifold Theory*, Applied Mathematical Sciences **35**,
  Springer-Verlag, New York, ISBN `978-0-387-90577-8`, DOI `10.1007/978-1-4612-5929-9`.
* J. Carr and R. G. Muncaster (1983), "The application of centre manifolds to amplitude expansions.
  I. Ordinary differential equations", *J. Differential Equations* **50**, no. 2, 260–279,
  DOI `10.1016/0022-0396(83)90077-3`.
* J. Carr and R. G. Muncaster (1983), "The application of centre manifolds to amplitude expansions.
  II. Infinite dimensional problems", *J. Differential Equations* **50**, no. 2, 280–288,
  DOI `10.1016/0022-0396(83)90078-5`.
* A. Vanderbauwhede and G. Iooss (1992), "Center manifold theory in infinite dimensions", in
  *Dynamics Reported*, Springer-Verlag, Berlin, pp. 125–163, DOI `10.1007/978-3-642-61243-5_4`.
* M. Haragus and G. Iooss (2010), *Local Bifurcations, Center Manifolds, and Normal Forms in
  Infinite-Dimensional Dynamical Systems*, Springer-Verlag, London, ISBN `978-0-85729-111-0`,
  DOI `10.1007/978-0-85729-112-7`.
* J. Guckenheimer and P. Holmes (1983), *Nonlinear Oscillations, Dynamical Systems, and Bifurcations
  of Vector Fields*, Springer-Verlag, New York, ISBN `978-1-4612-1140-2`,
  DOI `10.1007/978-1-4612-1140-2`.
-/

public section

namespace PaperLib.Dynamics

open _root_.Dynamics
open Set Filter
open scoped Topology

/-! ### Extended chart map, equilibrium coverage, and extended tangent-space dimension -/

section ExtendedChartAndDimension

/-- Extended state-parameter embedding $\hat\Phi(u, p) = (\Phi(u, p), p) \in V \times P$. -/
@[expose]
def extendedChartMap {U P V : Type*} (Φ : U × P → V) (up : U × P) : V × P :=
  (Φ up, up.2)

/-- Definitional expansion of `PaperLib.Dynamics.extendedChartMap`. -/
lemma extendedChartMap_def {U P V : Type*} (Φ : U × P → V) :
    extendedChartMap Φ = fun up ↦ (Φ up, up.2) := rfl

/-- Pointwise evaluation of `PaperLib.Dynamics.extendedChartMap` on pairs `(u, p)`. -/
@[simp, grind =]
lemma extendedChartMap_apply {U P V : Type*} (Φ : U × P → V) (u : U) (p : P) :
    extendedChartMap Φ (u, p) = (Φ (u, p), p) := rfl

/-- First coordinate of `PaperLib.Dynamics.extendedChartMap`. -/
@[simp, grind =]
lemma extendedChartMap_fst {U P V : Type*} (Φ : U × P → V) (up : U × P) :
    (extendedChartMap Φ up).1 = Φ up := rfl

/-- Second coordinate of `PaperLib.Dynamics.extendedChartMap`. -/
@[simp, grind =]
lemma extendedChartMap_snd {U P V : Type*} (Φ : U × P → V) (up : U × P) :
    (extendedChartMap Φ up).2 = up.2 := rfl

/-- For any invariant evolutionary slow-manifold chart $(\Phi, g)$ on $\Omega(U_{\mathrm{adm}}, r)$
with positive parameter radius $r(u) > 0$ on $U_{\mathrm{adm}}$, the embedded slow manifold
$\hat\Phi(\Omega(U_{\mathrm{adm}}, r)) \subseteq V \times P$ contains the entire admissible
equilibrium locus $\mathbb{E}_0(U_{\mathrm{adm}})$. -/
theorem admissibleEquilSet_subset_image_extendedChartMap
    {U P V W B : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [SeminormedAddCommGroup P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [Zero B]
    {Uadm : Set U} {j : V →L[ℝ] W} {F : V × P → W} {Bop : V × P → B}
    {πV : V →L[ℝ] U} {ιV : U →L[ℝ] V} {r : U → ℝ} {Φ : U × P → V} {g : U × P → U}
    (hr : ∀ u ∈ Uadm, 0 < r u)
    (hC : IsInvariantEvolutionaryChartOn j F Bop πV ιV (parameterSliceSet Uadm r) Φ g) :
    admissibleEquilSet Uadm ιV ⊆ extendedChartMap Φ '' parameterSliceSet Uadm r := by
  intro vp hvp
  rcases (mem_admissibleEquilSet_iff Uadm ιV vp).mp hvp with ⟨u, hu, hu1, hu2⟩
  have hmem : (u, (0 : P)) ∈ parameterSliceSet Uadm r := zero_mem_parameterSliceSet hu (hr u hu)
  refine ⟨(u, 0), hmem, Prod.ext ?_ hu2.symm⟩
  rw [extendedChartMap_fst, hC.chartMap_zero hmem, hu1]

/-- **Extended Slow-Manifold Tangent-Space Dimension**: if $U$ and $P$ are finite-dimensional over
$\mathbb{R}$ and $\Phi$ is $C^1$ on an open set $\Omega \subseteq U \times P$ satisfying the gauge
identity $\Pi_V(\Phi(u, p)) = u$ on $\Omega$, then at every $(u, p) \in \Omega$ the tangent space
$\mathrm{im}(D\hat\Phi(u, p)) \le V \times P$ has dimension
$\mathrm{finrank}_{\mathbb{R}} U + \mathrm{finrank}_{\mathbb{R}} P$. -/
theorem finrank_range_fderiv_extendedChartMap
    {U P V : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [Module.Finite ℝ U]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [Module.Finite ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {πV : V →L[ℝ] U} {Φ : U × P → V} {Ω : Set (U × P)}
    (hΩ_open : IsOpen Ω) (hΦ : ContDiffOn ℝ (1 : ℕ) Φ Ω)
    (hgauge : ∀ u p, (u, p) ∈ Ω → πV (Φ (u, p)) = u)
    {up : U × P} (hmem : up ∈ Ω) :
    Module.finrank ℝ (LinearMap.range (fderiv ℝ (extendedChartMap Φ) up).toLinearMap) =
      Module.finrank ℝ U + Module.finrank ℝ P := by
  have hd : DifferentiableAt ℝ Φ up :=
    (hΦ.differentiableOn one_ne_zero).differentiableAt (hΩ_open.mem_nhds hmem)
  have hd_ext : DifferentiableAt ℝ (extendedChartMap Φ) up := by
    rw [extendedChartMap_def]
    exact hd.prodMk differentiableAt_snd
  let ret : V × P →L[ℝ] U × P := πV.prodMap (ContinuousLinearMap.id ℝ P)
  have hcomp : HasFDerivAt (ret ∘ extendedChartMap Φ)
      (ret.comp (fderiv ℝ (extendedChartMap Φ) up)) up :=
    ret.hasFDerivAt.comp up hd_ext.hasFDerivAt
  have heq : ret ∘ extendedChartMap Φ =ᶠ[𝓝 up] id := by
    filter_upwards [hΩ_open.mem_nhds hmem] with q hq
    exact Prod.ext (hgauge q.1 q.2 hq) rfl
  have hid : ret.comp (fderiv ℝ (extendedChartMap Φ) up) = ContinuousLinearMap.id ℝ (U × P) :=
    hcomp.unique ((hasFDerivAt_id up).congr_of_eventuallyEq heq)
  have hinj : Function.Injective (fderiv ℝ (extendedChartMap Φ) up).toLinearMap := by
    intro q₁ q₂ hq
    have h1 := DFunLike.congr_fun hid q₁
    have h2 := DFunLike.congr_fun hid q₂
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
    rw [← h1, ← h2]
    exact congr_arg ret hq
  rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_prod]

end ExtendedChartAndDimension

/-! ### Evolutionary homological operator, bordered solvability, and order lifting -/

section EvolutionaryHomologicalIteration

section HomologicalDefsAndAlgebra

variable {U P V W B : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The evolutionary homological operator
$\mathcal{H}_E(\Phi', g')(u, p) = j(\iota_V(g'(u, p))) - L_u(\Phi'(u, p)) \in W$ governing each
residual-driven subgrid correction step over $\mathbb{E}_0(U_{\mathrm{adm}})$. -/
@[expose]
def evolutionaryHomologicalOp (j : V →L[ℝ] W) (ιV : U →L[ℝ] V) (L : U → V →L[ℝ] W)
    (Φ' : U × P → V) (g' : U × P → U) (up : U × P) : W :=
  j (ιV (g' up)) - L up.1 (Φ' up)

/-- Definitional expansion of `PaperLib.Dynamics.evolutionaryHomologicalOp`. -/
lemma evolutionaryHomologicalOp_def (j : V →L[ℝ] W) (ιV : U →L[ℝ] V) (L : U → V →L[ℝ] W)
    (Φ' : U × P → V) (g' : U × P → U) :
    evolutionaryHomologicalOp j ιV L Φ' g' = fun up ↦ j (ιV (g' up)) - L up.1 (Φ' up) := rfl

/-- Pointwise evaluation of `PaperLib.Dynamics.evolutionaryHomologicalOp` on pairs `(u, p)`. -/
@[simp, grind =]
lemma evolutionaryHomologicalOp_apply (j : V →L[ℝ] W) (ιV : U →L[ℝ] V) (L : U → V →L[ℝ] W)
    (Φ' : U × P → V) (g' : U × P → U) (u : U) (p : P) :
    evolutionaryHomologicalOp j ιV L Φ' g' (u, p) = j (ιV (g' (u, p))) - L u (Φ' (u, p)) := rfl

/-- Pointwise evolutionary and boundary homological update predicate at $(u, p)$:
$\Pi_V(\Phi'(u, p)) = 0$, $D_v\mathcal{B}(\iota_V(u), 0)[\Phi'(u, p)] = r_{\mathrm{bc}}(u, p)$,
and $j(\iota_V(g'(u, p))) - L_u(\Phi'(u, p)) = r_{\mathrm{evol}}(u, p)$. -/
@[expose]
noncomputable def SolvesEvolutionaryHomologicalEq [Zero P]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    (j : V →L[ℝ] W) (Bop : V × P → B) (πV : V →L[ℝ] U) (ιV : U →L[ℝ] V) (L : U → V →L[ℝ] W)
    (Φ' : U × P → V) (g' : U × P → U) (rEvol : U × P → W) (rBc : U × P → B)
    (up : U × P) : Prop :=
  πV (Φ' up) = 0 ∧
    fderiv ℝ (fun v ↦ Bop (v, 0)) (ιV up.1) (Φ' up) = rBc up ∧
    evolutionaryHomologicalOp j ιV L Φ' g' up = rEvol up

/-- Definitional expansion of `PaperLib.Dynamics.SolvesEvolutionaryHomologicalEq`. -/
lemma solvesEvolutionaryHomologicalEq_def [Zero P]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    (j : V →L[ℝ] W) (Bop : V × P → B) (πV : V →L[ℝ] U) (ιV : U →L[ℝ] V) (L : U → V →L[ℝ] W)
    (Φ' : U × P → V) (g' : U × P → U) (rEvol : U × P → W) (rBc : U × P → B) (up : U × P) :
    SolvesEvolutionaryHomologicalEq j Bop πV ιV L Φ' g' rEvol rBc up =
      (πV (Φ' up) = 0 ∧
        fderiv ℝ (fun v ↦ Bop (v, 0)) (ιV up.1) (Φ' up) = rBc up ∧
        evolutionaryHomologicalOp j ιV L Φ' g' up = rEvol up) := rfl

/-- Equivalence characterization of `PaperLib.Dynamics.SolvesEvolutionaryHomologicalEq`. -/
@[grind =]
lemma solvesEvolutionaryHomologicalEq_iff [Zero P]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    (j : V →L[ℝ] W) (Bop : V × P → B) (πV : V →L[ℝ] U) (ιV : U →L[ℝ] V) (L : U → V →L[ℝ] W)
    (Φ' : U × P → V) (g' : U × P → U) (rEvol : U × P → W) (rBc : U × P → B) (up : U × P) :
    SolvesEvolutionaryHomologicalEq j Bop πV ιV L Φ' g' rEvol rBc up ↔
      πV (Φ' up) = 0 ∧
        fderiv ℝ (fun v ↦ Bop (v, 0)) (ιV up.1) (Φ' up) = rBc up ∧
        evolutionaryHomologicalOp j ιV L Φ' g' up = rEvol up := Iff.rfl

section SolvesAccessors

variable [Zero P] [NormedAddCommGroup B] [NormedSpace ℝ B]
  {j : V →L[ℝ] W} {Bop : V × P → B} {πV : V →L[ℝ] U} {ιV : U →L[ℝ] V} {L : U → V →L[ℝ] W}
  {Φ' : U × P → V} {g' : U × P → U} {rEvol : U × P → W} {rBc : U × P → B} {up : U × P}

/-- A homological solution satisfies the amplitude-gauge condition $\Pi_V(\Phi'(u, p)) = 0$. -/
lemma SolvesEvolutionaryHomologicalEq.ampGauge_eq_zero
    (h : SolvesEvolutionaryHomologicalEq j Bop πV ιV L Φ' g' rEvol rBc up) :
    πV (Φ' up) = 0 := h.1

/-- A homological solution satisfies the linearized boundary equation at $(u, p)$. -/
lemma SolvesEvolutionaryHomologicalEq.fderiv_boundaryOp_eq
    (h : SolvesEvolutionaryHomologicalEq j Bop πV ιV L Φ' g' rEvol rBc up) :
    fderiv ℝ (fun v ↦ Bop (v, 0)) (ιV up.1) (Φ' up) = rBc up := h.2.1

/-- A homological solution satisfies the linearized evolutionary equation at $(u, p)$. -/
lemma SolvesEvolutionaryHomologicalEq.homologicalOp_eq
    (h : SolvesEvolutionaryHomologicalEq j Bop πV ιV L Φ' g' rEvol rBc up) :
    evolutionaryHomologicalOp j ιV L Φ' g' up = rEvol up := h.2.2

end SolvesAccessors

/-- The nonlinear evolutionary homological remainder left over after adding a correction
$(\Phi', g')$ to an approximate chart $(\Phi, g)$:
$\mathcal{E}_E((\Phi, g), (\Phi', g'))(u, p) =
(\mathcal{F}(\Phi + \Phi', p) - \mathcal{F}(\Phi, p) - L_u(\Phi')) -
j(D_u\Phi(u, p)[g'] - \iota_V(g')) - j(D_u\Phi'(u, p)[g + g'])$. -/
@[expose]
noncomputable def evolutionaryHomologicalRemainder
    (j : V →L[ℝ] W) (F : V × P → W) (ιV : U →L[ℝ] V) (L : U → V →L[ℝ] W)
    (Φ : U × P → V) (g : U × P → U) (Φ' : U × P → V) (g' : U × P → U) (up : U × P) : W :=
  (F (Φ up + Φ' up, up.2) - F (Φ up, up.2) - L up.1 (Φ' up)) -
    j (fderiv ℝ (fun u' ↦ Φ (u', up.2)) up.1 (g' up) - ιV (g' up)) -
    j (fderiv ℝ (fun u' ↦ Φ' (u', up.2)) up.1 (g up + g' up))

/-- Definitional expansion of `PaperLib.Dynamics.evolutionaryHomologicalRemainder`. -/
lemma evolutionaryHomologicalRemainder_def
    (j : V →L[ℝ] W) (F : V × P → W) (ιV : U →L[ℝ] V) (L : U → V →L[ℝ] W)
    (Φ : U × P → V) (g : U × P → U) (Φ' : U × P → V) (g' : U × P → U) :
    evolutionaryHomologicalRemainder j F ιV L Φ g Φ' g' = fun up ↦
      (F (Φ up + Φ' up, up.2) - F (Φ up, up.2) - L up.1 (Φ' up)) -
        j (fderiv ℝ (fun u' ↦ Φ (u', up.2)) up.1 (g' up) - ιV (g' up)) -
        j (fderiv ℝ (fun u' ↦ Φ' (u', up.2)) up.1 (g up + g' up)) := rfl

/-- Pointwise evaluation of `PaperLib.Dynamics.evolutionaryHomologicalRemainder` on `(u, p)`. -/
@[simp, grind =]
lemma evolutionaryHomologicalRemainder_apply
    (j : V →L[ℝ] W) (F : V × P → W) (ιV : U →L[ℝ] V) (L : U → V →L[ℝ] W)
    (Φ : U × P → V) (g : U × P → U) (Φ' : U × P → V) (g' : U × P → U) (u : U) (p : P) :
    evolutionaryHomologicalRemainder j F ιV L Φ g Φ' g' (u, p) =
      (F (Φ (u, p) + Φ' (u, p), p) - F (Φ (u, p), p) - L u (Φ' (u, p))) -
        j (fderiv ℝ (fun u' ↦ Φ (u', p)) u (g' (u, p)) - ιV (g' (u, p))) -
        j (fderiv ℝ (fun u' ↦ Φ' (u', p)) u (g (u, p) + g' (u, p))) := rfl

/-- **Exact Algebraic Decomposition of the Evolutionary Tangency Residual**: whenever
$u' \mapsto \Phi(u', p)$ and $u' \mapsto \Phi'(u', p)$ are Fréchet differentiable at $u$,
$\mathcal{R}_{\mathrm{evol}}(\Phi + \Phi', g + g')(u, p) =
(\mathcal{R}_{\mathrm{evol}}(\Phi, g)(u, p) - \mathcal{H}_E(\Phi', g')(u, p)) +
\mathcal{E}_E((\Phi, g), (\Phi', g'))(u, p)$. -/
theorem evolutionaryTangencyResidual_add_decomposition
    {j : V →L[ℝ] W} {F : V × P → W} {ιV : U →L[ℝ] V} {L : U → V →L[ℝ] W}
    {Φ Φ' : U × P → V} {g g' : U × P → U} {u : U} {p : P}
    (hdΦ : DifferentiableAt ℝ (fun u' ↦ Φ (u', p)) u)
    (hdΦ' : DifferentiableAt ℝ (fun u' ↦ Φ' (u', p)) u) :
    evolutionaryTangencyResidual j F (Φ + Φ') (g + g') (u, p) =
      (evolutionaryTangencyResidual j F Φ g (u, p) -
          evolutionaryHomologicalOp j ιV L Φ' g' (u, p)) +
        evolutionaryHomologicalRemainder j F ιV L Φ g Φ' g' (u, p) := by
  have hfderiv :
      fderiv ℝ (fun u' ↦ Φ (u', p) + Φ' (u', p)) u =
        fderiv ℝ (fun u' ↦ Φ (u', p)) u + fderiv ℝ (fun u' ↦ Φ' (u', p)) u :=
    fderiv_add hdΦ hdΦ'
  simp only [evolutionaryTangencyResidual_apply, Pi.add_apply, hfderiv, add_apply, map_add, map_sub,
    evolutionaryHomologicalOp_apply, evolutionaryHomologicalRemainder_apply]
  abel

/-- **Evolutionary Homological Residual Cancellation**: if $(\Phi', g')$ solves the evolutionary
homological equation driven by $r_{\mathrm{evol}} = \mathcal{R}_{\mathrm{evol}}(\Phi, g)$ at
$(u, p)$, then the leading evolutionary residual cancels identically, leaving only
$\mathcal{E}_E((\Phi, g), (\Phi', g'))(u, p)$. -/
theorem evolutionaryTangencyResidual_add_eq_remainder [Zero P]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {j : V →L[ℝ] W} {F : V × P → W} {Bop : V × P → B} {πV : V →L[ℝ] U}
    {ιV : U →L[ℝ] V} {L : U → V →L[ℝ] W}
    {Φ Φ' : U × P → V} {g g' : U × P → U} {rBc : U × P → B} {u : U} {p : P}
    (hdΦ : DifferentiableAt ℝ (fun u' ↦ Φ (u', p)) u)
    (hdΦ' : DifferentiableAt ℝ (fun u' ↦ Φ' (u', p)) u)
    (hsol : SolvesEvolutionaryHomologicalEq j Bop πV ιV L Φ' g'
      (evolutionaryTangencyResidual j F Φ g) rBc (u, p)) :
    evolutionaryTangencyResidual j F (Φ + Φ') (g + g') (u, p) =
      evolutionaryHomologicalRemainder j F ιV L Φ g Φ' g' (u, p) := by
  rw [evolutionaryTangencyResidual_add_decomposition (ιV := ιV) (L := L) hdΦ hdΦ',
    hsol.homologicalOp_eq, sub_self, zero_add]

end HomologicalDefsAndAlgebra

section BorderedSolvabilityAndLifting

variable {U P V W B : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  {Uadm : Set U} {j : V →L[ℝ] W} {F : V × P → W} {Bop : V × P → B}
  {πV : V →L[ℝ] U} {πW : W →L[ℝ] U} {ιV : U →L[ℝ] V} {L : U → V →L[ℝ] W} {ν : U → ℝ}

/-- **Evolutionary Adjoint Solvability Formula**: if $\Psi \colon W \to_{\mathbb{R}} U$ satisfies
$\Psi(j(\iota_V(\delta u))) = \delta u$ and annihilates $L_u$ on
$\ker(D_v\mathcal{B}(\iota_V(u), 0))$, then every homogeneous-boundary homological solution at
$(u, p)$ satisfies $g'(u, p) = \Psi(r_{\mathrm{evol}}(u, p))$. -/
theorem SolvesEvolutionaryHomologicalEq.reducedField_eq_of_adjoint [Zero P]
    {Φ' : U × P → V} {g' : U × P → U} {rEvol : U × P → W} {rBc : U × P → B} {u : U} {p : P}
    (hsol : SolvesEvolutionaryHomologicalEq j Bop πV ιV L Φ' g' rEvol rBc (u, p))
    (hbc0 : rBc (u, p) = 0) (Ψ : W →ₗ[ℝ] U)
    (hnorm : ∀ du : U, Ψ (j (ιV du)) = du)
    (hker : ∀ w : V,
      fderiv ℝ (fun v ↦ Bop (v, 0)) (ιV u) w = 0 → Ψ (L u w) = 0) :
    g' (u, p) = Ψ (rEvol (u, p)) := by
  have heq := congr_arg Ψ hsol.homologicalOp_eq
  have hw_bc : fderiv ℝ (fun v ↦ Bop (v, 0)) (ιV u) (Φ' (u, p)) = 0 := by
    rw [hsol.fderiv_boundaryOp_eq, hbc0]
  rw [evolutionaryHomologicalOp_apply, map_sub, hnorm, hker _ hw_bc, sub_zero] at heq
  exact heq

/-- On a dissipative evolutionary slow system at $u \in U_{\mathrm{adm}}$, any homogeneous
($r_{\mathrm{bc}}(u, p) = 0$) solution of `PaperLib.Dynamics.SolvesEvolutionaryHomologicalEq` has
slow update $g'(u, p) = \Pi_W(r_{\mathrm{evol}}(u, p))$ independently of $\Pi_V$. -/
theorem IsDissipativeSlowSystem.solvesHomologicalEq_reducedField_eq [Zero P]
    (hE : IsDissipativeSlowSystem Uadm j F Bop πV πW ιV L ν)
    {Φ' : U × P → V} {g' : U × P → U} {rEvol : U × P → W} {rBc : U × P → B}
    {u : U} {p : P} (hu : u ∈ Uadm)
    (hsol : SolvesEvolutionaryHomologicalEq j Bop πV ιV L Φ' g' rEvol rBc (u, p))
    (hbc0 : rBc (u, p) = 0) :
    g' (u, p) = πW (rEvol (u, p)) :=
  hsol.reducedField_eq_of_adjoint hbc0 πW.toLinearMap
    (fun du ↦ isAmplitudeSplitting_iff.mp hE.isAmplitudeSplitting_spectralProj du)
    (fun _ hw ↦ hE.spectralProj_linearizedOp_eq_zero hu hw)

/-- **Bordered Uniqueness of Slow Vector-Field Corrections**: on a dissipative evolutionary slow
system at $u \in U_{\mathrm{adm}}$, the slow vector-field correction $g'(u, p)$ solving
`PaperLib.Dynamics.SolvesEvolutionaryHomologicalEq` is uniquely determined. -/
theorem solvesEvolutionaryHomologicalEq_reducedField_eq [Zero P]
    (hE : IsDissipativeSlowSystem Uadm j F Bop πV πW ιV L ν)
    {Φ'₁ Φ'₂ : U × P → V} {g'₁ g'₂ : U × P → U}
    {rEvol : U × P → W} {rBc : U × P → B} {u : U} {p : P} (hu : u ∈ Uadm)
    (h₁ : SolvesEvolutionaryHomologicalEq j Bop πV ιV L Φ'₁ g'₁ rEvol rBc (u, p))
    (h₂ : SolvesEvolutionaryHomologicalEq j Bop πV ιV L Φ'₂ g'₂ rEvol rBc (u, p)) :
    g'₁ (u, p) = g'₂ (u, p) := by
  let diffChart : V := Φ'₁ (u, p) - Φ'₂ (u, p)
  let diffField : U := g'₁ (u, p) - g'₂ (u, p)
  have hdiff_bc : fderiv ℝ (fun v ↦ Bop (v, 0)) (ιV u) diffChart = 0 := by
    rw [map_sub, h₁.fderiv_boundaryOp_eq, h₂.fderiv_boundaryOp_eq, sub_self]
  have hrel : j (ιV diffField) - L u diffChart = 0 := by
    have hcalc : j (ιV diffField) - L u diffChart =
        evolutionaryHomologicalOp j ιV L Φ'₁ g'₁ (u, p) -
          evolutionaryHomologicalOp j ιV L Φ'₂ g'₂ (u, p) := by
      simp only [diffField, diffChart, evolutionaryHomologicalOp_apply, map_sub]
      abel
    rw [hcalc, h₁.homologicalOp_eq, h₂.homologicalOp_eq, sub_self]
  have hproj_rel := congr_arg πW hrel
  have hspec : πW (j (ιV diffField)) = diffField :=
    isAmplitudeSplitting_iff.mp hE.isAmplitudeSplitting_spectralProj diffField
  rw [map_sub, hspec, hE.spectralProj_linearizedOp_eq_zero hu hdiff_bc, sub_zero,
    map_zero] at hproj_rel
  exact sub_eq_zero.mp hproj_rel

/-- **Bordered Uniqueness of Subgrid Domain Corrections**: on a dissipative evolutionary slow
system at $u \in U_{\mathrm{adm}}$, the subgrid domain correction $\Phi'(u, p)$ solving
`PaperLib.Dynamics.SolvesEvolutionaryHomologicalEq` is uniquely determined for arbitrary amplitude
gauge $\Pi_V$ and spectral projection $\Pi_W$. -/
theorem solvesEvolutionaryHomologicalEq_chartMap_eq [Zero P]
    (hE : IsDissipativeSlowSystem Uadm j F Bop πV πW ιV L ν)
    {Φ'₁ Φ'₂ : U × P → V} {g'₁ g'₂ : U × P → U}
    {rEvol : U × P → W} {rBc : U × P → B} {u : U} {p : P} (hu : u ∈ Uadm)
    (h₁ : SolvesEvolutionaryHomologicalEq j Bop πV ιV L Φ'₁ g'₁ rEvol rBc (u, p))
    (h₂ : SolvesEvolutionaryHomologicalEq j Bop πV ιV L Φ'₂ g'₂ rEvol rBc (u, p)) :
    Φ'₁ (u, p) = Φ'₂ (u, p) := by
  have hg_eq := solvesEvolutionaryHomologicalEq_reducedField_eq hE hu h₁ h₂
  let diffChart : V := Φ'₁ (u, p) - Φ'₂ (u, p)
  have hdiff_gauge : πV diffChart = 0 := by
    rw [map_sub, h₁.ampGauge_eq_zero, h₂.ampGauge_eq_zero, sub_self]
  have hdiff_bc : fderiv ℝ (fun v ↦ Bop (v, 0)) (ιV u) diffChart = 0 := by
    rw [map_sub, h₁.fderiv_boundaryOp_eq, h₂.fderiv_boundaryOp_eq, sub_self]
  have hL_zero : L u diffChart = 0 := by
    have hcalc : -L u diffChart =
        evolutionaryHomologicalOp j ιV L Φ'₁ g'₁ (u, p) -
          evolutionaryHomologicalOp j ιV L Φ'₂ g'₂ (u, p) := by
      simp only [diffChart, evolutionaryHomologicalOp_apply, hg_eq, map_sub]
      abel
    exact neg_eq_zero.mp (hcalc.trans (by rw [h₁.homologicalOp_eq, h₂.homologicalOp_eq, sub_self]))
  exact sub_eq_zero.mp (hE.eq_zero_of_ampGauge_eq_zero hu hdiff_gauge hdiff_bc hL_zero)

private lemma exists_homological_solution_with_proj [Zero P]
    (hS : IsSectorialSlowSystem Uadm j F Bop πV πW ιV L ν)
    {u : U} (hu : u ∈ Uadm) (rW : W) (rB : B) :
    ∃ w : V, πV w = 0 ∧ fderiv ℝ (fun v ↦ Bop (v, 0)) (ιV u) w = rB ∧
      j (ιV (πW rW)) - L u w = rW := by
  have hE := hS.isDissipative
  have hspec : πW (j (ιV (πW rW))) = πW rW :=
    isAmplitudeSplitting_iff.mp hE.isAmplitudeSplitting_spectralProj (πW rW)
  have hzW : πW (rW - j (ιV (πW rW))) = 0 := by rw [map_sub, hspec, sub_self]
  obtain ⟨w₀, _, hw₀_res, hw₀_bc⟩ := hS.bordered_surjective hu le_rfl hzW rB
  rw [zero_smul, zero_sub] at hw₀_res
  refine ⟨w₀ - ιV (πV w₀), ?_, ?_, ?_⟩
  · rw [map_sub, isAmplitudeSplitting_iff.mp hE.isAmplitudeSplitting_ampGauge (πV w₀), sub_self]
  · rw [map_sub, hw₀_bc, hE.fderiv_boundaryOp_equilEmbed_eq_zero hu (πV w₀), sub_zero]
  · rw [map_sub, hE.linearizedOp_equilEmbed_eq_zero hu (πV w₀), sub_zero]
    have hcalc : j (ιV (πW rW)) - L u w₀ = j (ιV (πW rW)) + -L u w₀ := by abel
    rw [hcalc, hw₀_res]
    abel

/-- **Unique Bordered Solvability of the Evolutionary Homological System**: on any sectorial
evolutionary slow system at $u \in U_{\mathrm{adm}}$, for arbitrary evolutionary right-hand side
$r_W \in W$ and boundary right-hand side $r_B \in B$ there exists a unique pair $(w, \delta u) \in
V \times U$ satisfying $\Pi_V(w) = 0$, $D_v\mathcal{B}(\iota_V(u), 0)[w] = r_B$, and
$j(\iota_V(\delta u)) - L_u(w) = r_W$. -/
theorem IsSectorialSlowSystem.existsUnique_homological_solution [Zero P]
    (hS : IsSectorialSlowSystem Uadm j F Bop πV πW ιV L ν)
    {u : U} (hu : u ∈ Uadm) (rW : W) (rB : B) :
    ∃! wd : V × U, πV wd.1 = 0 ∧ fderiv ℝ (fun v ↦ Bop (v, 0)) (ιV u) wd.1 = rB ∧
      j (ιV wd.2) - L u wd.1 = rW := by
  obtain ⟨w, hw_gauge, hw_bc, hw_hom⟩ := exists_homological_solution_with_proj hS hu rW rB
  refine ⟨(w, πW rW), ⟨hw_gauge, hw_bc, hw_hom⟩, fun wd' hwd' ↦ ?_⟩
  have hsol : SolvesEvolutionaryHomologicalEq j Bop πV ιV L
      (fun _ : U × P ↦ w) (fun _ : U × P ↦ πW rW) (fun _ : U × P ↦ rW) (fun _ : U × P ↦ rB)
      (u, 0) := ⟨hw_gauge, hw_bc, hw_hom⟩
  have hsol' : SolvesEvolutionaryHomologicalEq j Bop πV ιV L
      (fun _ : U × P ↦ wd'.1) (fun _ : U × P ↦ wd'.2) (fun _ : U × P ↦ rW) (fun _ : U × P ↦ rB)
      (u, 0) := hwd'
  exact Prod.ext
    (solvesEvolutionaryHomologicalEq_chartMap_eq hS.isDissipative hu hsol' hsol)
    (solvesEvolutionaryHomologicalEq_reducedField_eq hS.isDissipative hu hsol' hsol)

/-- On any sectorial evolutionary slow system at $u \in U_{\mathrm{adm}}$, the slow component of the
unique bordered homological solution is given explicitly by $\delta u = \Pi_W(r_W)$ for arbitrary
boundary right-hand side $r_B \in B$. -/
theorem IsSectorialSlowSystem.homological_solution_snd_eq [Zero P]
    (hS : IsSectorialSlowSystem Uadm j F Bop πV πW ιV L ν)
    {u : U} (hu : u ∈ Uadm) {rW : W} {rB : B} {w : V} {du : U}
    (h_gauge : πV w = 0) (h_bc : fderiv ℝ (fun v ↦ Bop (v, 0)) (ιV u) w = rB)
    (h_hom : j (ιV du) - L u w = rW) : du = πW rW := by
  obtain ⟨w₁, hw₁_gauge, hw₁_bc, hw₁_hom⟩ := exists_homological_solution_with_proj hS hu rW rB
  have hsol : SolvesEvolutionaryHomologicalEq j Bop πV ιV L
      (fun _ : U × P ↦ w) (fun _ : U × P ↦ du) (fun _ : U × P ↦ rW) (fun _ : U × P ↦ rB) (u, 0) :=
    ⟨h_gauge, h_bc, h_hom⟩
  have hsol₁ : SolvesEvolutionaryHomologicalEq j Bop πV ιV L
      (fun _ : U × P ↦ w₁) (fun _ : U × P ↦ πW rW) (fun _ : U × P ↦ rW) (fun _ : U × P ↦ rB)
      (u, 0) := ⟨hw₁_gauge, hw₁_bc, hw₁_hom⟩
  exact solvesEvolutionaryHomologicalEq_reducedField_eq hS.isDissipative hu hsol hsol₁

/-- **Asymptotic Order Lifting for the Evolutionary Tangency Residual**: if $(\Phi', g')$ solves the
evolutionary homological equation eventually along a filter $l$ on $U \times P$ and the three
components of `PaperLib.Dynamics.evolutionaryHomologicalRemainder` are $O(\|p\|^k)$ along $l$,
then $(u, p) \mapsto \mathcal{R}_{\mathrm{evol}}(\Phi + \Phi', g + g')(u, p)$ is $O(\|p\|^k)$
along $l$. -/
theorem isBigO_evolutionaryTangencyResidual_add [Norm P] [Zero P]
    {Φ Φ' : U × P → V} {g g' : U × P → U} {rBc : U × P → B}
    {l : Filter (U × P)} {k : ℕ}
    (hdΦ : ∀ᶠ up in l, DifferentiableAt ℝ (fun u' ↦ Φ (u', up.2)) up.1)
    (hdΦ' : ∀ᶠ up in l, DifferentiableAt ℝ (fun u' ↦ Φ' (u', up.2)) up.1)
    (hsol : ∀ᶠ up in l,
      SolvesEvolutionaryHomologicalEq j Bop πV ιV L Φ' g'
        (evolutionaryTangencyResidual j F Φ g) rBc up)
    (hO₁ : Asymptotics.IsBigO l
      (fun up ↦ F (Φ up + Φ' up, up.2) - F (Φ up, up.2) - L up.1 (Φ' up))
      (fun up ↦ ‖up.2‖ ^ k))
    (hO₂ : Asymptotics.IsBigO l
      (fun up ↦ j (fderiv ℝ (fun u' ↦ Φ (u', up.2)) up.1 (g' up) - ιV (g' up)))
      (fun up ↦ ‖up.2‖ ^ k))
    (hO₃ : Asymptotics.IsBigO l
      (fun up ↦ j (fderiv ℝ (fun u' ↦ Φ' (u', up.2)) up.1 (g up + g' up)))
      (fun up ↦ ‖up.2‖ ^ k)) :
    Asymptotics.IsBigO l
      (fun up ↦ evolutionaryTangencyResidual j F (Φ + Φ') (g + g') up)
      (fun up ↦ ‖up.2‖ ^ k) := by
  have hrem : Asymptotics.IsBigO l
      (fun up ↦ evolutionaryHomologicalRemainder j F ιV L Φ g Φ' g' up) (fun up ↦ ‖up.2‖ ^ k) :=
    (hO₁.sub hO₂).sub hO₃
  refine hrem.congr' ?_ EventuallyEq.rfl
  filter_upwards [hdΦ, hdΦ', hsol] with ⟨u, p⟩ hpΦ hpΦ' hpsol
  exact (evolutionaryTangencyResidual_add_eq_remainder hpΦ hpΦ' hpsol).symm

/-- **Locally Uniform Asymptotic Slow-Chart Order-$k$ Lifting**: adding a $C^1$ homological
correction $(\Phi', g')$ anchored at $(0, 0)$ when $p = 0$ to a $C^1$ approximate slow-manifold
chart $(\Phi, g)$ on an open domain $\Omega \subseteq U \times P$ containing
$U_{\mathrm{adm}} \times \{0\}$, whose nonlinear remainder and updated boundary residual are
$O(\|p\|^k)$ as $(u', p') \to (u, 0)$ and locally $u$-Lipschitz of order $O(\|p\|^{k-1})$,
produces an order-$k$ residual-accurate chart $(\Phi + \Phi', g + g')$ satisfying
`Dynamics.IsAsymptoticSlowChartApprox`. -/
theorem isAsymptoticSlowChartApprox_add [NormedAddCommGroup P] [NormedSpace ℝ P]
    {Φ Φ' : U × P → V} {g g' : U × P → U} {rBc : U × P → B}
    {Ω : Set (U × P)} {k : ℕ}
    (hΩ_open : IsOpen Ω)
    (hΩ_zero : ∀ u ∈ Uadm, (u, (0 : P)) ∈ Ω)
    (hΦ_cd : ContDiffOn ℝ (1 : ℕ) Φ Ω)
    (hg_cd : ContDiffOn ℝ (1 : ℕ) g Ω)
    (hΦ'_cd : ContDiffOn ℝ (1 : ℕ) Φ' Ω)
    (hg'_cd : ContDiffOn ℝ (1 : ℕ) g' Ω)
    (hgaugeΦ : ∀ u p, (u, p) ∈ Ω → πV (Φ (u, p)) = u)
    (hgaugeΦ' : ∀ u p, (u, p) ∈ Ω → πV (Φ' (u, p)) = 0)
    (hanchorΦ : ∀ u ∈ Uadm, Φ (u, 0) = ιV u ∧ g (u, 0) = 0)
    (hanchorΦ' : ∀ u ∈ Uadm, Φ' (u, 0) = 0 ∧ g' (u, 0) = 0)
    (hsol : ∀ u ∈ Uadm, ∀ᶠ up : U × P in 𝓝 (u, (0 : P)),
      SolvesEvolutionaryHomologicalEq j Bop πV ιV L Φ' g'
        (evolutionaryTangencyResidual j F Φ g) rBc up)
    (hrem : ∀ u ∈ Uadm,
      Asymptotics.IsBigO (𝓝 (u, (0 : P)))
        (fun up ↦ evolutionaryHomologicalRemainder j F ιV L Φ g Φ' g' up)
        (fun up ↦ ‖up.2‖ ^ k))
    (hbc : ∀ u ∈ Uadm,
      Asymptotics.IsBigO (𝓝 (u, (0 : P)))
        (fun up ↦ evolutionaryBoundaryResidual Bop (Φ + Φ') up)
        (fun up ↦ ‖up.2‖ ^ k))
    (hrem_lip : ∀ u ∈ Uadm,
      Asymptotics.IsBigO (𝓝 ((u, u), (0 : P)))
        (fun up : (U × U) × P ↦
          evolutionaryHomologicalRemainder j F ιV L Φ g Φ' g' (up.1.1, up.2) -
            evolutionaryHomologicalRemainder j F ιV L Φ g Φ' g' (up.1.2, up.2))
        (fun up : (U × U) × P ↦ ‖up.2‖ ^ (k - 1) * ‖up.1.1 - up.1.2‖))
    (hbc_lip : ∀ u ∈ Uadm,
      Asymptotics.IsBigO (𝓝 ((u, u), (0 : P)))
        (fun up : (U × U) × P ↦
          evolutionaryBoundaryResidual Bop (Φ + Φ') (up.1.1, up.2) -
            evolutionaryBoundaryResidual Bop (Φ + Φ') (up.1.2, up.2))
        (fun up : (U × U) × P ↦ ‖up.2‖ ^ (k - 1) * ‖up.1.1 - up.1.2‖)) :
    IsAsymptoticSlowChartApprox Uadm j F Bop πV ιV (Φ + Φ') (g + g') Ω k := by
  have heq_rem : ∀ u ∈ Uadm, ∀ᶠ up : U × P in 𝓝 (u, (0 : P)),
      evolutionaryTangencyResidual j F (Φ + Φ') (g + g') up =
        evolutionaryHomologicalRemainder j F ιV L Φ g Φ' g' up := fun u hu ↦ by
    filter_upwards [hΩ_open.mem_nhds (hΩ_zero u hu), hsol u hu] with ⟨u', p'⟩ hup hpsol
    have hdΦ : DifferentiableAt ℝ (fun w ↦ Φ (w, p')) u' :=
      ((hΦ_cd.differentiableOn one_ne_zero).differentiableAt (hΩ_open.mem_nhds hup)).comp u'
        (differentiableAt_id.prodMk (differentiableAt_const p'))
    have hdΦ' : DifferentiableAt ℝ (fun w ↦ Φ' (w, p')) u' :=
      ((hΦ'_cd.differentiableOn one_ne_zero).differentiableAt (hΩ_open.mem_nhds hup)).comp u'
        (differentiableAt_id.prodMk (differentiableAt_const p'))
    exact evolutionaryTangencyResidual_add_eq_remainder hdΦ hdΦ' hpsol
  refine isAsymptoticSlowChartApprox_iff.mpr
    ⟨hΦ_cd.add hΦ'_cd, hg_cd.add hg'_cd, fun u p hup ↦ ?_, fun u hu ↦ ?_, fun u hu ↦ ?_, hbc,
      fun u hu ↦ ?_, hbc_lip⟩
  · rw [Pi.add_apply, map_add, hgaugeΦ u p hup, hgaugeΦ' u p hup, add_zero]
  · rw [Pi.add_apply, Pi.add_apply, (hanchorΦ u hu).1, (hanchorΦ u hu).2,
      (hanchorΦ' u hu).1, (hanchorΦ' u hu).2, add_zero, add_zero]
    exact ⟨rfl, rfl⟩
  · exact (hrem u hu).congr' ((heq_rem u hu).mono fun _ h ↦ h.symm) EventuallyEq.rfl
  · have ht1 : Tendsto (fun up : (U × U) × P ↦ (up.1.1, up.2))
        (𝓝 ((u, u), (0 : P))) (𝓝 (u, (0 : P))) :=
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd).continuousAt
    have ht2 : Tendsto (fun up : (U × U) × P ↦ (up.1.2, up.2))
        (𝓝 ((u, u), (0 : P))) (𝓝 (u, (0 : P))) :=
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd).continuousAt
    refine (hrem_lip u hu).congr' ?_ EventuallyEq.rfl
    filter_upwards [ht1.eventually (heq_rem u hu), ht2.eventually (heq_rem u hu)] with up hp1 hp2
    rw [hp1, hp2]

end BorderedSolvabilityAndLifting

end EvolutionaryHomologicalIteration

/-! ### Parameter evaluation bounds and finite-horizon trajectory tracking -/

section ParameterEvaluationAndTracking

/-- **Unit-Ball Parameter Evaluation Bound**: if a uniform order-$k$ bound
$\|F_{\mathrm{app}}(u, q) - F(u, q)\| \le C \|q\|^k$ holds for all $u \in K$ and $\|q\| < \rho$
with $C \ge 0$, then evaluating at any parameter $p$ with $\|p\| \le 1$ and $\|p\| < \rho$ gives
$\|F_{\mathrm{app}}(u, p) - F(u, p)\| \le C$ for all $u \in K$. -/
theorem norm_param_sub_le_of_norm_le_one
    {U P V : Type*} [SeminormedAddCommGroup P] [Norm V] [AddGroup V]
    {F Fapp : U × P → V} {K : Set U} {ρ C : ℝ} {k : ℕ} {p : P}
    (hC : 0 ≤ C) (hp_le : ‖p‖ ≤ 1) (hp_lt : ‖p‖ < ρ)
    (hunif : ∀ u ∈ K, ∀ q : P, ‖q‖ < ρ → ‖Fapp (u, q) - F (u, q)‖ ≤ C * ‖q‖ ^ k)
    {u : U} (hu : u ∈ K) :
    ‖Fapp (u, p) - F (u, p)‖ ≤ C := by
  have hpow : ‖p‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg p) hp_le
  exact (hunif u hu p hp_lt).trans (mul_le_of_le_one_right hC hpow)

/-- **Unit-Sphere Parameter Evaluation Bound**: if a uniform order-$k$ bound
$\|F_{\mathrm{app}}(u, q) - F(u, q)\| \le C \|q\|^k$ holds for all $u \in K$ and $\|q\| < \rho$
with $\rho > 1$, then evaluating at any unit-norm parameter $p$ ($\|p\| = 1$) gives
$\|F_{\mathrm{app}}(u, p) - F(u, p)\| \le C$ for all $u \in K$. -/
theorem norm_param_sub_le_of_norm_eq_one
    {U P V : Type*} [Norm P] [Norm V] [AddGroup V]
    {F Fapp : U × P → V} {K : Set U} {ρ C : ℝ} {k : ℕ} {p : P}
    (hp : ‖p‖ = 1) (hρ : 1 < ρ)
    (hunif : ∀ u ∈ K, ∀ q : P, ‖q‖ < ρ → ‖Fapp (u, q) - F (u, q)‖ ≤ C * ‖q‖ ^ k)
    {u : U} (hu : u ∈ K) :
    ‖Fapp (u, p) - F (u, p)‖ ≤ C := by
  have h := hunif u hu p (by rwa [hp])
  rwa [hp, one_pow, mul_one] at h

/-- **Finite-Horizon Trajectory Divergence Between Approximate and Exact Reduced Models**: if
$u_{\mathrm{red}}$ and $\tilde u$ solve $\dot u_{\mathrm{red}} = g(u_{\mathrm{red}}, p)$ and
$\dot{\tilde u} = \tilde g(\tilde u, p)$ on $[t_0, T)$ within $K \subseteq U$ where
$\|g(u_1, p) - g(u_2, p)\| \le L_g \|u_1 - u_2\|$ and
$\|\tilde g(u, p) - g(u, p)\| \le \varepsilon_g$, then Grönwall's inequality gives
$\|\tilde u(t) - u_{\mathrm{red}}(t)\| \le \mathrm{gronwallBound}(\|\tilde u(t_0) -
u_{\mathrm{red}}(t_0)\|, L_g, \varepsilon_g, t - t_0)$ on $[t_0, T]$. -/
theorem norm_reduced_approx_trajectory_sub_le
    {U P : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {g gapp : U × P → U} {uRed uApprox : ℝ → U} {p : P} {K : Set U} {t₀ T Lg εg : ℝ}
    (huRed_cont : ContinuousOn uRed (Icc t₀ T))
    (huApp_cont : ContinuousOn uApprox (Icc t₀ T))
    (huRed_mem : ∀ t ∈ Ico t₀ T, uRed t ∈ K)
    (huApp_mem : ∀ t ∈ Ico t₀ T, uApprox t ∈ K)
    (huRed_deriv : ∀ t ∈ Ico t₀ T, HasDerivWithinAt uRed (g (uRed t, p)) (Ici t) t)
    (huApp_deriv : ∀ t ∈ Ico t₀ T, HasDerivWithinAt uApprox (gapp (uApprox t, p)) (Ici t) t)
    (hLip : ∀ u₁ ∈ K, ∀ u₂ ∈ K, ‖g (u₁, p) - g (u₂, p)‖ ≤ Lg * ‖u₁ - u₂‖)
    (herr : ∀ u ∈ K, ‖gapp (u, p) - g (u, p)‖ ≤ εg) :
    ∀ t ∈ Icc t₀ T,
      ‖uApprox t - uRed t‖ ≤ gronwallBound ‖uApprox t₀ - uRed t₀‖ Lg εg (t - t₀) := by
  refine norm_le_gronwallBound_of_norm_deriv_right_le
    (f := fun t ↦ uApprox t - uRed t)
    (f' := fun t ↦ gapp (uApprox t, p) - g (uRed t, p))
    (huApp_cont.sub huRed_cont)
    (fun t ht ↦ (huApp_deriv t ht).sub (huRed_deriv t ht))
    le_rfl (fun t ht ↦ ?_)
  have hsplit : gapp (uApprox t, p) - g (uRed t, p) =
      (gapp (uApprox t, p) - g (uApprox t, p)) + (g (uApprox t, p) - g (uRed t, p)) := by abel
  have htri : ‖gapp (uApprox t, p) - g (uRed t, p)‖ ≤
      ‖gapp (uApprox t, p) - g (uApprox t, p)‖ + ‖g (uApprox t, p) - g (uRed t, p)‖ := by
    rw [hsplit]
    exact norm_add_le _ _
  linarith [herr (uApprox t) (huApp_mem t ht),
    hLip (uApprox t) (huApp_mem t ht) (uRed t) (huRed_mem t ht)]

/-- **Combined Exponential-Emergence and Residual-Discretization Trajectory Tracking Theorem**: if
$v(t)$ satisfies $\|v(t) - \Phi(u_{\mathrm{red}}(t), p)\| \le K_{\mathrm{em}} e^{-\mu(t - t_0)}$,
$u \mapsto \Phi(u, p)$ is $L_\Phi$-Lipschitz on $K$ ($L_\Phi \ge 0$),
$\|\tilde\Phi(u, p) - \Phi(u, p)\| \le \varepsilon_\Phi$ on $K$, and $\tilde u(t)$ solves
$\dot{\tilde u} = \tilde g(\tilde u, p)$ on $K$ with vector-field error $\varepsilon_g$, then
$\|v(t) - \tilde\Phi(\tilde u(t), p)\| \le K_{\mathrm{em}} e^{-\mu(t - t_0)} +
L_\Phi \cdot \mathrm{gronwallBound}(\|\tilde u(t_0) - u_{\mathrm{red}}(t_0)\|, L_g, \varepsilon_g,
t - t_0) + \varepsilon_\Phi$ on $[t_0, T]$. -/
theorem norm_trajectory_approx_reduced_le
    {U P V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V]
    {Φ Φapp : U × P → V} {g gapp : U × P → U}
    {v : ℝ → V} {uRed uApprox : ℝ → U} {p : P} {K : Set U}
    {t₀ T Kem μ LΦ Lg εΦ εg : ℝ}
    (hem : ∀ t ∈ Icc t₀ T, ‖v t - Φ (uRed t, p)‖ ≤ Kem * Real.exp (-μ * (t - t₀)))
    (huRed_cont : ContinuousOn uRed (Icc t₀ T))
    (huApp_cont : ContinuousOn uApprox (Icc t₀ T))
    (huRed_mem : ∀ t ∈ Icc t₀ T, uRed t ∈ K)
    (huApp_mem : ∀ t ∈ Icc t₀ T, uApprox t ∈ K)
    (huRed_deriv : ∀ t ∈ Ico t₀ T, HasDerivWithinAt uRed (g (uRed t, p)) (Ici t) t)
    (huApp_deriv : ∀ t ∈ Ico t₀ T, HasDerivWithinAt uApprox (gapp (uApprox t, p)) (Ici t) t)
    (hLΦ : 0 ≤ LΦ)
    (hLipΦ : ∀ u₁ ∈ K, ∀ u₂ ∈ K, ‖Φ (u₁, p) - Φ (u₂, p)‖ ≤ LΦ * ‖u₁ - u₂‖)
    (hLipg : ∀ u₁ ∈ K, ∀ u₂ ∈ K, ‖g (u₁, p) - g (u₂, p)‖ ≤ Lg * ‖u₁ - u₂‖)
    (herrΦ : ∀ u ∈ K, ‖Φapp (u, p) - Φ (u, p)‖ ≤ εΦ)
    (herrg : ∀ u ∈ K, ‖gapp (u, p) - g (u, p)‖ ≤ εg) :
    ∀ t ∈ Icc t₀ T,
      ‖v t - Φapp (uApprox t, p)‖ ≤
        Kem * Real.exp (-μ * (t - t₀)) +
          LΦ * gronwallBound ‖uApprox t₀ - uRed t₀‖ Lg εg (t - t₀) + εΦ := by
  have hu_bound := norm_reduced_approx_trajectory_sub_le huRed_cont huApp_cont
    (fun t ht ↦ huRed_mem t ⟨ht.1, ht.2.le⟩) (fun t ht ↦ huApp_mem t ⟨ht.1, ht.2.le⟩)
    huRed_deriv huApp_deriv hLipg herrg
  intro t ht
  have hdecomp : v t - Φapp (uApprox t, p) =
      (v t - Φ (uRed t, p)) + (Φ (uRed t, p) - Φ (uApprox t, p)) -
        (Φapp (uApprox t, p) - Φ (uApprox t, p)) := by abel
  have htri1 := norm_sub_le
    ((v t - Φ (uRed t, p)) + (Φ (uRed t, p) - Φ (uApprox t, p)))
    (Φapp (uApprox t, p) - Φ (uApprox t, p))
  have htri2 := norm_add_le (v t - Φ (uRed t, p)) (Φ (uRed t, p) - Φ (uApprox t, p))
  have h2 : ‖Φ (uRed t, p) - Φ (uApprox t, p)‖ ≤
      LΦ * gronwallBound ‖uApprox t₀ - uRed t₀‖ Lg εg (t - t₀) := by
    have hlip := hLipΦ (uRed t) (huRed_mem t ht) (uApprox t) (huApp_mem t ht)
    rw [norm_sub_rev (uRed t) (uApprox t)] at hlip
    exact hlip.trans (mul_le_mul_of_nonneg_left (hu_bound t ht) hLΦ)
  rw [hdecomp]
  linarith [hem t ht, herrΦ (uApprox t) (huApp_mem t ht)]

end ParameterEvaluationAndTracking

end PaperLib.Dynamics

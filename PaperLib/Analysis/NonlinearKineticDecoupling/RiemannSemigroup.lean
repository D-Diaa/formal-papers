module

public import PaperLib.Analysis.PDE.HeatKernel.AdvectionDiffusion
public import PaperLib.Analysis.NonlinearKineticDecoupling.CounterPropViscosity
public import PaperLib.Analysis.NonlinearKineticDecoupling.ShockEntropy
public import PaperLib.Meta.Megatheorem

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-! # Glimm–Bressan–Bianchini Standard Riemann Semigroup and 1D Kružkov TVD
Formalizes Glimm–Bressan–Bianchini Standard Riemann Semigroups (`IsStandardRiemannSemigroupOn`,
`IsAdmissibleSRSOn`, `SatisfiesGlimmBressanSRS`) for one-dimensional $n \times n$ strictly
hyperbolic systems of conservation laws $\partial_t u + \partial_x F(u) = 0$ in bounded variation,
their (under standard Lean axioms) structural consequences (uniform $\mathrm{BV}$ stability,
finite-speed cone
contraction, domain of dependence, vanishing-viscosity uniqueness, and short-time local Riemann
wave-fan coincidence), unconditional (under standard Lean axioms) base-case witnesses and
hypothesis-sharpness
counterexamples, the canonical `megatheorem glimmBressan_standardRiemannSemigroup` pillar, its
`@[megatheorem_corollary]` consequences, and the one-dimensional Kružkov total-variation-diminishing
($\mathrm{TVD}$) theorem (`kruzkov_distributionalTV_le`).

## Main declarations
- Standard Riemann Semigroup predicates and reductions under standard Lean axioms:
  `IsStandardRiemannSemigroupOn`, `IsStandardRiemannSemigroupOn.distributionalTV_flow_le`,
  `IsStandardRiemannSemigroupOn.eLpNorm_flow_sub_self_le`, `IsAdmissibleSRSOn`,
  `IsAdmissibleSRSOn.integral_norm_flow_sub_cone_le`, `IsAdmissibleSRSOn.ae_eq_on_cone`,
  `SatisfiesGlimmBressanSRS`, `SatisfiesGlimmBressanSRS.flow_ae_eq_of_srs`,
  `SatisfiesGlimmBressanSRS.exists_ae_eq_riemannWaveFan_of_piecewiseConstant`.
- One-dimensional Euclidean profile embeddings: `euclid1Equiv`, `euclid1Profile`.
- Base-case (under standard Lean axioms) witnesses: `counterPropSRSDomain`,
  `ae_eq_counterPropFlow_of_viscousSolutionOn`, `isStandardRiemannSemigroupOn_counterProp`,
  `isAdmissibleSRSOn_counterProp`, `satisfiesGlimmBressanSRS_counterProp`,
  `exists_satisfiesGlimmBressanSRS_counterProp`, `isAdmissibleSRSOn_zeroFlux`,
  `counterProp_step_riemannFan_witness`.
- Sharpness (under standard Lean axioms) and non-tautology counterexamples: `jordanFlux`,
  `not_isStrictlyHyperbolicOn_jordanFlux`, `cubicFlux`, `cubicFluxEigval`,
  `isStrictlyHyperbolicOn_cubicFlux`, `not_hasLaxDichotomyOn_cubicFlux`,
  `not_isAdmissibleSRSOn_counterProp_of_speedBound_lt_one`,
  `exists_not_isStandardRiemannSemigroupOn`, `exists_not_isAdmissibleSRSOn`,
  `exists_not_satisfiesGlimmBressanSRS`.
- Canonical `megatheorem` and `@[megatheorem_corollary]` consequences:
  `glimmBressan_standardRiemannSemigroup`, `glimmBressan_uniform_bv_bound`,
  `glimmBressan_l1_lipschitz_stability`, `glimmBressan_cone_finite_propagation`,
  `glimmBressan_ae_eq_on_cone`, `glimmBressan_semigroup_uniqueness`,
  `glimmBressan_vanishing_viscosity_convergence`, `glimmBressan_piecewiseConstant_riemannWaveFan`,
  `kruzkov_distributionalTV_le`. -/
@[expose] public section
open Filter MeasureTheory
open scoped RealInnerProductSpace ENNReal ContDiff Topology
namespace MeasureTheory
/-! ### Section 1: Standard Riemann Semigroup Predicates and standard Lean axioms Theory -/
section StandardRiemannSemigroupDefs
variable {n : ℕ}
/-- Validity predicate for a Glimm–Bressan Standard Riemann Semigroup ($\mathrm{SRS}$) anchored at
a reference state $\bar{u} \in \Omega$ for an $n \times n$ conservation law
$\partial_t u + \partial_x F(u) = 0$ on $\Omega \subseteq \mathbb{R}^n$: inner/outer $\mathrm{BV}$
domain sandwich (`rIn < rOut`), semigroup and spatial-shift equivariance laws, uniform space-time
$L^1$-Lipschitz stability with constant $L \ge 1$, and distributional weak conservation with Lax
convex entropy dissipation on $(0, \infty) \times \mathbb{R}$. -/
def IsStandardRiemannSemigroupOn (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (uBar : EuclideanSpace ℝ (Fin n))
    (dom : Set (ℝ → EuclideanSpace ℝ (Fin n))) (rIn rOut L : ℝ)
    (flow : ℝ → (ℝ → EuclideanSpace ℝ (Fin n)) → (ℝ → EuclideanSpace ℝ (Fin n))) : Prop :=
  uBar ∈ Ω ∧
    0 < rIn ∧
    rIn < rOut ∧
    1 ≤ L ∧
    (∀ u, IsIntegrableStatePerturbation Ω uBar u →
      distributionalTV u ≤ ENNReal.ofReal rIn → u ∈ dom) ∧
    (∀ u ∈ dom, IsIntegrableStatePerturbation Ω uBar u ∧
      distributionalTV u ≤ ENNReal.ofReal rOut) ∧
    (∀ t ≥ 0, ∀ u ∈ dom, flow t u ∈ dom) ∧
    (∀ u ∈ dom, flow 0 u = u) ∧
    (∀ t ≥ 0, ∀ s ≥ 0, ∀ u ∈ dom, flow (t + s) u = flow t (flow s u)) ∧
    (∀ (h : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin n)), u ∈ dom ↔ spatialShift h u ∈ dom) ∧
    (∀ t ≥ 0, ∀ (h : ℝ), ∀ u ∈ dom, flow t (spatialShift h u) = spatialShift h (flow t u)) ∧
    (∀ u ∈ dom, ∀ w ∈ dom, ∀ t ≥ 0, ∀ s ≥ 0,
      eLpNorm (fun x ↦ flow t u x - flow s w x) 1 volume ≤
        ENNReal.ofReal L *
          (eLpNorm (fun x ↦ u x - w x) 1 volume + ENNReal.ofReal |t - s|)) ∧
    ∀ u₀ ∈ dom,
      IsWeakConservationSolutionOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) F
        (fun p ↦ flow p.1 u₀ p.2) ∧
      ∀ η q : EuclideanSpace ℝ (Fin n) → ℝ,
        IsLaxConvexEntropyPairOn Ω F η q →
        SatisfiesLaxEntropyIneqOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) η q
          (fun p ↦ flow p.1 u₀ p.2)

/-- Admissible Glimm–Bressan Standard Riemann Semigroup anchored at $\bar{u} \in \Omega$: combines
`IsStandardRiemannSemigroupOn` with sequential $L^1$-closedness of $\mathcal{D}$ among integrable
perturbations of $\bar{u}$ and localized finite-speed characteristic-cone $L^1$ Lipschitz stability
at propagation speed `speedBound ≥ 0`. -/
def IsAdmissibleSRSOn (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (uBar : EuclideanSpace ℝ (Fin n))
    (dom : Set (ℝ → EuclideanSpace ℝ (Fin n))) (rIn rOut L speedBound : ℝ)
    (flow : ℝ → (ℝ → EuclideanSpace ℝ (Fin n)) → (ℝ → EuclideanSpace ℝ (Fin n))) : Prop :=
  IsStandardRiemannSemigroupOn Ω F uBar dom rIn rOut L flow ∧
    (∀ (useq : ℕ → ℝ → EuclideanSpace ℝ (Fin n)) (u : ℝ → EuclideanSpace ℝ (Fin n)),
      (∀ k : ℕ, useq k ∈ dom) → IsIntegrableStatePerturbation Ω uBar u →
      Tendsto (fun k ↦ eLpNorm (fun x ↦ useq k x - u x) 1 volume) atTop (𝓝 0) →
      u ∈ dom) ∧
    0 ≤ speedBound ∧
    ∀ u ∈ dom, ∀ w ∈ dom, ∀ (x₀ R₀ t : ℝ), 0 ≤ t → 0 < R₀ - speedBound * t →
      eLpNorm (fun x ↦ flow t u x - flow t w x) 1
        (volume.restrict (Metric.closedBall x₀ (R₀ - speedBound * t))) ≤
        ENNReal.ofReal L *
          eLpNorm (fun x ↦ u x - w x) 1 (volume.restrict (Metric.closedBall x₀ R₀))

/-- Full Glimm–Bressan–Bianchini Standard Riemann Semigroup characterization around
$\bar{u} \in \Omega$: combines `IsAdmissibleSRSOn` with Bianchini–Bressan parabolic
vanishing-viscosity approximation (staying uniformly inside a compact subset $S \subseteq \Omega$
with uniform $\mathrm{BV}$ control) and uniqueness among such compactly contained viscous families,
plus a canonical self-similar Lax Riemann wave-fan solver $W(u_-, u_+)(\xi)$ agreeing locally with
`flow` for short positive times. -/
def SatisfiesGlimmBressanSRS (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (uBar : EuclideanSpace ℝ (Fin n))
    (dom : Set (ℝ → EuclideanSpace ℝ (Fin n))) (rIn rOut L speedBound : ℝ)
    (flow : ℝ → (ℝ → EuclideanSpace ℝ (Fin n)) → (ℝ → EuclideanSpace ℝ (Fin n))) : Prop :=
  IsAdmissibleSRSOn Ω F uBar dom rIn rOut L speedBound flow ∧
    (∀ u₀ ∈ dom,
      ∃ uVis : ℝ → ℝ → ℝ → EuclideanSpace ℝ (Fin n),
        (∀ ε ∈ Set.Ioo (0 : ℝ) 1, IsViscousConservationSolutionOn F ε u₀ (uVis ε)) ∧
        (∃ S : Set (EuclideanSpace ℝ (Fin n)), IsCompact S ∧ S ⊆ Ω ∧
          ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ t > 0, ∀ x : ℝ, uVis ε t x ∈ S) ∧
        (∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ t ≥ 0,
          distributionalTV (uVis ε t) ≤ ENNReal.ofReal C) ∧
        ∀ (K : Set ℝ), IsCompact K → ∀ t ≥ 0,
          Tendsto (fun ε ↦ eLpNorm (fun x ↦ uVis ε t x - flow t u₀ x) 1 (volume.restrict K))
            (𝓝[>] 0) (𝓝 0)) ∧
    (∀ u₀ ∈ dom,
      ∀ (uVis : ℝ → ℝ → ℝ → EuclideanSpace ℝ (Fin n))
        (v : ℝ → ℝ → EuclideanSpace ℝ (Fin n)),
        (∀ ε ∈ Set.Ioo (0 : ℝ) 1, IsViscousConservationSolutionOn F ε u₀ (uVis ε)) →
        (∃ S : Set (EuclideanSpace ℝ (Fin n)), IsCompact S ∧ S ⊆ Ω ∧
          ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ t > 0, ∀ x : ℝ, uVis ε t x ∈ S) →
        (∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ t ≥ 0,
          distributionalTV (uVis ε t) ≤ ENNReal.ofReal C) →
        (∀ (K : Set ℝ), IsCompact K → ∀ t ≥ 0,
          Tendsto (fun ε ↦ eLpNorm (fun x ↦ uVis ε t x - v t x) 1 (volume.restrict K))
            (𝓝[>] 0) (𝓝 0)) →
        ∀ t ≥ 0, v t =ᵐ[volume] flow t u₀) ∧
    ∃ W : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n),
      ∀ (uMinus uPlus : EuclideanSpace ℝ (Fin n)) (x₀ R₀ : ℝ), 0 < R₀ → ∀ u₀ ∈ dom,
        (∀ᵐ x ∂volume.restrict (Metric.closedBall x₀ R₀),
          u₀ x = if x < x₀ then uMinus else uPlus) →
        (∃ M : ℝ, 0 < M ∧ (∀ ξ < -M, W uMinus uPlus ξ = uMinus) ∧
          ∀ ξ : ℝ, M < ξ → W uMinus uPlus ξ = uPlus) ∧
        IsWeakConservationSolutionOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) F
          (fun p ↦ W uMinus uPlus (p.2 / p.1)) ∧
        (∀ η q : EuclideanSpace ℝ (Fin n) → ℝ,
          IsLaxConvexEntropyPairOn Ω F η q →
          SatisfiesLaxEntropyIneqOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) η q
            (fun p ↦ W uMinus uPlus (p.2 / p.1))) ∧
        ∃ tMax : ℝ, 0 < tMax ∧ ∀ t ∈ Set.Ioo 0 tMax,
          ∀ᵐ x ∂volume.restrict (Metric.closedBall x₀ (R₀ / 2)),
            flow t u₀ x = W uMinus uPlus ((x - x₀) / t)
section SRSAPI
variable {Ω : Set (EuclideanSpace ℝ (Fin n))}
  {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {uBar : EuclideanSpace ℝ (Fin n)}
  {dom : Set (ℝ → EuclideanSpace ℝ (Fin n))} {rIn rOut L speedBound : ℝ}
  {flow : ℝ → (ℝ → EuclideanSpace ℝ (Fin n)) → (ℝ → EuclideanSpace ℝ (Fin n))}
/-- Unfolding equivalence for `IsStandardRiemannSemigroupOn`. -/
@[grind =]
lemma isStandardRiemannSemigroupOn_iff :
    IsStandardRiemannSemigroupOn Ω F uBar dom rIn rOut L flow ↔
      uBar ∈ Ω ∧ 0 < rIn ∧ rIn < rOut ∧ 1 ≤ L ∧
        (∀ u, IsIntegrableStatePerturbation Ω uBar u →
          distributionalTV u ≤ ENNReal.ofReal rIn → u ∈ dom) ∧
        (∀ u ∈ dom, IsIntegrableStatePerturbation Ω uBar u ∧
          distributionalTV u ≤ ENNReal.ofReal rOut) ∧
        (∀ t ≥ 0, ∀ u ∈ dom, flow t u ∈ dom) ∧
        (∀ u ∈ dom, flow 0 u = u) ∧
        (∀ t ≥ 0, ∀ s ≥ 0, ∀ u ∈ dom, flow (t + s) u = flow t (flow s u)) ∧
        (∀ (h : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin n)), u ∈ dom ↔ spatialShift h u ∈ dom) ∧
        (∀ t ≥ 0, ∀ (h : ℝ), ∀ u ∈ dom,
          flow t (spatialShift h u) = spatialShift h (flow t u)) ∧
        (∀ u ∈ dom, ∀ w ∈ dom, ∀ t ≥ 0, ∀ s ≥ 0,
          eLpNorm (fun x ↦ flow t u x - flow s w x) 1 volume ≤
            ENNReal.ofReal L *
              (eLpNorm (fun x ↦ u x - w x) 1 volume + ENNReal.ofReal |t - s|)) ∧
        ∀ u₀ ∈ dom,
          IsWeakConservationSolutionOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) F
            (fun p ↦ flow p.1 u₀ p.2) ∧
          ∀ η q : EuclideanSpace ℝ (Fin n) → ℝ,
            IsLaxConvexEntropyPairOn Ω F η q →
            SatisfiesLaxEntropyIneqOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) η q
              (fun p ↦ flow p.1 u₀ p.2) := Iff.rfl

section SRSProj
variable (h : IsStandardRiemannSemigroupOn Ω F uBar dom rIn rOut L flow)
include h
/-- The reference state `uBar` belongs to the state domain `Ω`. -/
lemma IsStandardRiemannSemigroupOn.refState_mem : uBar ∈ Ω := h.1

/-- The inner total-variation radius `rIn` is strictly positive. -/
lemma IsStandardRiemannSemigroupOn.rIn_pos : 0 < rIn := h.2.1

/-- The inner total-variation radius `rIn` is strictly smaller than the outer radius `rOut`. -/
lemma IsStandardRiemannSemigroupOn.rIn_lt_rOut : rIn < rOut := h.2.2.1

/-- The space-time $L^1$ Lipschitz constant `L` is at least `1`. -/
lemma IsStandardRiemannSemigroupOn.one_le_lipschitzConst : 1 ≤ L := h.2.2.2.1

/-- Every integrable state perturbation of `uBar` with total variation at most `rIn` lies in
`dom`. -/
lemma IsStandardRiemannSemigroupOn.mem_domain_of_distributionalTV_le
    {u : ℝ → EuclideanSpace ℝ (Fin n)} (hu : IsIntegrableStatePerturbation Ω uBar u)
    (htv : distributionalTV u ≤ ENNReal.ofReal rIn) : u ∈ dom :=
  h.2.2.2.2.1 u hu htv

/-- Every profile in `dom` is an integrable state perturbation of `uBar` valued in `Ω`. -/
lemma IsStandardRiemannSemigroupOn.isIntegrableStatePerturbation
    {u : ℝ → EuclideanSpace ℝ (Fin n)} (hu : u ∈ dom) :
    IsIntegrableStatePerturbation Ω uBar u :=
  (h.2.2.2.2.2.1 u hu).1

/-- Every profile in `dom` has distributional total variation at most `rOut`. -/
lemma IsStandardRiemannSemigroupOn.distributionalTV_le_rOut
    {u : ℝ → EuclideanSpace ℝ (Fin n)} (hu : u ∈ dom) :
    distributionalTV u ≤ ENNReal.ofReal rOut :=
  (h.2.2.2.2.2.1 u hu).2

/-- Positive invariance of `dom` under the semigroup flow for `t ≥ 0`. -/
lemma IsStandardRiemannSemigroupOn.flow_mem_domain {t : ℝ} (ht : 0 ≤ t)
    {u : ℝ → EuclideanSpace ℝ (Fin n)} (hu : u ∈ dom) : flow t u ∈ dom :=
  h.2.2.2.2.2.2.1 t ht u hu

/-- Initial-time identity `flow 0 u = u` for `u ∈ dom`. -/
lemma IsStandardRiemannSemigroupOn.flow_zero {u : ℝ → EuclideanSpace ℝ (Fin n)} (hu : u ∈ dom) :
    flow 0 u = u := h.2.2.2.2.2.2.2.1 u hu

/-- Semigroup composition law `flow (t + s) u = flow t (flow s u)` for `t, s ≥ 0` and `u ∈ dom`. -/
lemma IsStandardRiemannSemigroupOn.flow_add {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s)
    {u : ℝ → EuclideanSpace ℝ (Fin n)} (hu : u ∈ dom) :
    flow (t + s) u = flow t (flow s u) := h.2.2.2.2.2.2.2.2.1 t ht s hs u hu

/-- Translation invariance of `dom` under `spatialShift a`. -/
lemma IsStandardRiemannSemigroupOn.mem_domain_spatialShift_iff (a : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin n)) : u ∈ dom ↔ spatialShift a u ∈ dom :=
  h.2.2.2.2.2.2.2.2.2.1 a u

/-- Spatial-shift equivariance `flow t (spatialShift a u) = spatialShift a (flow t u)` for
`t ≥ 0` and `u ∈ dom`. -/
lemma IsStandardRiemannSemigroupOn.flow_spatialShift {t : ℝ} (ht : 0 ≤ t) (a : ℝ)
    {u : ℝ → EuclideanSpace ℝ (Fin n)} (hu : u ∈ dom) :
    flow t (spatialShift a u) = spatialShift a (flow t u) :=
  h.2.2.2.2.2.2.2.2.2.2.1 t ht a u hu

/-- Space-time $L^1(\mathbb{R})$ Lipschitz stability of `flow` on `dom` with constant `L`. -/
lemma IsStandardRiemannSemigroupOn.eLpNorm_flow_sub_le
    {u w : ℝ → EuclideanSpace ℝ (Fin n)} (hu : u ∈ dom) (hw : w ∈ dom)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    eLpNorm (fun x ↦ flow t u x - flow s w x) 1 volume ≤
      ENNReal.ofReal L * (eLpNorm (fun x ↦ u x - w x) 1 volume + ENNReal.ofReal |t - s|) :=
  h.2.2.2.2.2.2.2.2.2.2.2.1 u hu w hw t ht s hs

/-- Every trajectory `flow · u₀` (`u₀ ∈ dom`) is a weak conservation solution on
$(0, \infty) \times \mathbb{R}$. -/
lemma IsStandardRiemannSemigroupOn.isWeakConservationSolutionOn_flow
    {u₀ : ℝ → EuclideanSpace ℝ (Fin n)} (hu₀ : u₀ ∈ dom) :
    IsWeakConservationSolutionOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) F
      (fun p ↦ flow p.1 u₀ p.2) := (h.2.2.2.2.2.2.2.2.2.2.2.2 u₀ hu₀).1

/-- Every trajectory `flow · u₀` (`u₀ ∈ dom`) satisfies the Lax entropy inequality on
$(0, \infty) \times \mathbb{R}$ for every convex entropy pair `(η, q)` on `(Ω, F)`. -/
lemma IsStandardRiemannSemigroupOn.satisfiesLaxEntropyIneqOn_flow
    {u₀ : ℝ → EuclideanSpace ℝ (Fin n)} (hu₀ : u₀ ∈ dom)
    {η q : EuclideanSpace ℝ (Fin n) → ℝ} (hηq : IsLaxConvexEntropyPairOn Ω F η q) :
    SatisfiesLaxEntropyIneqOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) η q
      (fun p ↦ flow p.1 u₀ p.2) := (h.2.2.2.2.2.2.2.2.2.2.2.2 u₀ hu₀).2 η q hηq

/-- **Under standard Lean axioms, uniform $\mathrm{BV}$ bound**: every trajectory of a Standard
Riemann Semigroup
satisfies $\mathrm{TV}(S(t) u_0) \le L\,\mathrm{TV}(u_0)$ for all $u_0 \in \mathcal{D}$ and
$t \ge 0$, deduced via difference-quotient total-variation duality and spatial shift equivariance.
-/
theorem IsStandardRiemannSemigroupOn.distributionalTV_flow_le
    {u₀ : ℝ → EuclideanSpace ℝ (Fin n)} (hu₀ : u₀ ∈ dom) {t : ℝ} (ht : 0 ≤ t) :
    distributionalTV (flow t u₀) ≤ ENNReal.ofReal L * distributionalTV u₀ := by
  have hflow_loc : LocallyIntegrable (flow t u₀) volume :=
    (h.isIntegrableStatePerturbation (h.flow_mem_domain ht hu₀)).locallyIntegrable
  have hu₀_loc : LocallyIntegrable u₀ volume :=
    (h.isIntegrableStatePerturbation hu₀).locallyIntegrable
  rw [distributionalTV_eq_sSup hflow_loc, distributionalTV_eq_sSup hu₀_loc, ENNReal.mul_sSup]
  refine sSup_le ?_; rintro _ ⟨a, ha : 0 < a, rfl⟩
  have hlip := h.eLpNorm_flow_sub_le ((h.mem_domain_spatialShift_iff a u₀).mp hu₀) hu₀ ht ht
  rw [sub_self, abs_zero, ENNReal.ofReal_zero, add_zero, h.flow_spatialShift ht a hu₀] at hlip
  calc (ENNReal.ofReal a)⁻¹ *
        eLpNorm (fun x ↦ spatialShift a (flow t u₀) x - flow t u₀ x) 1 volume
      ≤ (ENNReal.ofReal a)⁻¹ * (ENNReal.ofReal L *
          eLpNorm (fun x ↦ spatialShift a u₀ x - u₀ x) 1 volume) := by gcongr
    _ = ENNReal.ofReal L * ((ENNReal.ofReal a)⁻¹ *
          eLpNorm (fun x ↦ spatialShift a u₀ x - u₀ x) 1 volume) := by ac_rfl
    _ ≤ ⨆ x ∈ (fun r ↦ (ENNReal.ofReal r)⁻¹ *
          eLpNorm (fun x ↦ spatialShift r u₀ x - u₀ x) 1 volume) '' Set.Ioi 0,
          ENNReal.ofReal L * x :=
        le_biSup (fun x ↦ ENNReal.ofReal L * x) ⟨a, ha, rfl⟩

/-- Uniform $\mathrm{BV}$ bound along Standard Riemann Semigroup trajectories starting in the inner
$\mathrm{BV}$ ball $\mathrm{TV}(u_0) \le \delta_1$. -/
theorem IsStandardRiemannSemigroupOn.distributionalTV_flow_le_of_le_rIn
    {u₀ : ℝ → EuclideanSpace ℝ (Fin n)} (hu₀ : IsIntegrableStatePerturbation Ω uBar u₀)
    (htv₀ : distributionalTV u₀ ≤ ENNReal.ofReal rIn) {t : ℝ} (ht : 0 ≤ t) :
    distributionalTV (flow t u₀) ≤ ENNReal.ofReal L * distributionalTV u₀ :=
  h.distributionalTV_flow_le (h.mem_domain_of_distributionalTV_le hu₀ htv₀) ht

/-- Purely spatial $L^1(\mathbb{R})$ Lipschitz stability of a Standard Riemann Semigroup at equal
time $t \ge 0$. -/
theorem IsStandardRiemannSemigroupOn.eLpNorm_flow_sub_spatial_le
    {u w : ℝ → EuclideanSpace ℝ (Fin n)} (hu : u ∈ dom) (hw : w ∈ dom) {t : ℝ} (ht : 0 ≤ t) :
    eLpNorm (fun x ↦ flow t u x - flow t w x) 1 volume ≤
      ENNReal.ofReal L * eLpNorm (fun x ↦ u x - w x) 1 volume := by
  simpa using h.eLpNorm_flow_sub_le hu hw ht ht

/-- Linear-in-time $L^1(\mathbb{R})$ displacement bound
$\lVert S(t) u_0 - u_0 \rVert_{L^1(\mathbb{R})} \le L t$ for $u_0 \in \mathcal{D}$ and $t \ge 0$. -/
theorem IsStandardRiemannSemigroupOn.eLpNorm_flow_sub_self_le
    {u₀ : ℝ → EuclideanSpace ℝ (Fin n)} (hu₀ : u₀ ∈ dom) {t : ℝ} (ht : 0 ≤ t) :
    eLpNorm (fun x ↦ flow t u₀ x - u₀ x) 1 volume ≤ ENNReal.ofReal (L * t) := by
  simpa [h.flow_zero hu₀, abs_of_nonneg ht,
    ENNReal.ofReal_mul (zero_le_one.trans h.one_le_lipschitzConst)] using
    h.eLpNorm_flow_sub_le hu₀ hu₀ ht le_rfl

end SRSProj

/-- Unfolding equivalence for `IsAdmissibleSRSOn`. -/
@[grind =]
lemma isAdmissibleSRSOn_iff :
    IsAdmissibleSRSOn Ω F uBar dom rIn rOut L speedBound flow ↔
      IsStandardRiemannSemigroupOn Ω F uBar dom rIn rOut L flow ∧
        (∀ (useq : ℕ → ℝ → EuclideanSpace ℝ (Fin n)) (u : ℝ → EuclideanSpace ℝ (Fin n)),
          (∀ k : ℕ, useq k ∈ dom) → IsIntegrableStatePerturbation Ω uBar u →
          Tendsto (fun k ↦ eLpNorm (fun x ↦ useq k x - u x) 1 volume) atTop (𝓝 0) →
          u ∈ dom) ∧
        0 ≤ speedBound ∧
        ∀ u ∈ dom, ∀ w ∈ dom, ∀ (x₀ R₀ t : ℝ), 0 ≤ t → 0 < R₀ - speedBound * t →
          eLpNorm (fun x ↦ flow t u x - flow t w x) 1
            (volume.restrict (Metric.closedBall x₀ (R₀ - speedBound * t))) ≤
            ENNReal.ofReal L *
              eLpNorm (fun x ↦ u x - w x) 1 (volume.restrict (Metric.closedBall x₀ R₀)) := Iff.rfl

section AdmissibleProj
variable (h : IsAdmissibleSRSOn Ω F uBar dom rIn rOut L speedBound flow)
include h

/-- Underlying `IsStandardRiemannSemigroupOn` structure of an admissible SRS. -/
lemma IsAdmissibleSRSOn.isStandardRiemannSemigroupOn :
    IsStandardRiemannSemigroupOn Ω F uBar dom rIn rOut L flow := h.1

/-- Sequential $L^1(\mathbb{R})$-closedness of `dom` among integrable perturbations of `uBar`. -/
lemma IsAdmissibleSRSOn.closed_domain
    {useq : ℕ → ℝ → EuclideanSpace ℝ (Fin n)} {u : ℝ → EuclideanSpace ℝ (Fin n)}
    (hseq : ∀ k : ℕ, useq k ∈ dom) (hu : IsIntegrableStatePerturbation Ω uBar u)
    (htend : Tendsto (fun k ↦ eLpNorm (fun x ↦ useq k x - u x) 1 volume) atTop (𝓝 0)) :
    u ∈ dom := h.2.1 useq u hseq hu htend

/-- Nonnegativity of the characteristic propagation speed bound `speedBound`. -/
lemma IsAdmissibleSRSOn.speedBound_nonneg : 0 ≤ speedBound := h.2.2.1

/-- Localized finite-speed characteristic-cone $L^1$ Lipschitz stability on
$\overline{B}(x_0, R_0 - \lambda_* t)$. -/
lemma IsAdmissibleSRSOn.eLpNorm_flow_sub_cone_le
    {u w : ℝ → EuclideanSpace ℝ (Fin n)} (hu : u ∈ dom) (hw : w ∈ dom)
    (x₀ R₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) (hcone : 0 < R₀ - speedBound * t) :
    eLpNorm (fun x ↦ flow t u x - flow t w x) 1
      (volume.restrict (Metric.closedBall x₀ (R₀ - speedBound * t))) ≤
      ENNReal.ofReal L *
        eLpNorm (fun x ↦ u x - w x) 1 (volume.restrict (Metric.closedBall x₀ R₀)) :=
  h.2.2.2 u hu w hw x₀ R₀ t ht hcone

/-- Cone monotonicity: the localized $L^1$ cone bound holds for any speed horizon
$M \ge \lambda_*$. -/
theorem IsAdmissibleSRSOn.eLpNorm_flow_sub_cone_le_of_le
    {M : ℝ} (hM : speedBound ≤ M) {u w : ℝ → EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ dom) (hw : w ∈ dom) (x₀ R₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) (hcone : 0 < R₀ - M * t) :
    eLpNorm (fun x ↦ flow t u x - flow t w x) 1
      (volume.restrict (Metric.closedBall x₀ (R₀ - M * t))) ≤
      ENNReal.ofReal L *
        eLpNorm (fun x ↦ u x - w x) 1 (volume.restrict (Metric.closedBall x₀ R₀)) := by
  have hle : R₀ - M * t ≤ R₀ - speedBound * t := by nlinarith
  exact (eLpNorm_mono_measure _ (Measure.restrict_mono (Metric.closedBall_subset_closedBall hle)
    le_rfl)).trans (h.eLpNorm_flow_sub_cone_le hu hw x₀ R₀ ht (hcone.trans_le hle))

/-- **Under standard Lean axioms, localized cone $L^1$ Bochner-integral bound**: on the shrinking
characteristic cone $\overline{B}(x_0, R_0 - \lambda_* t)$,
$\int_{\overline{B}(x_0, R_0 - \lambda_* t)} \lVert S(t) u_0 - S(t) w_0 \rVert \le
L \int_{\overline{B}(x_0, R_0)} \lVert u_0 - w_0 \rVert$. -/
theorem IsAdmissibleSRSOn.integral_norm_flow_sub_cone_le
    {u₀ w₀ : ℝ → EuclideanSpace ℝ (Fin n)} (hu₀ : u₀ ∈ dom) (hw₀ : w₀ ∈ dom)
    (x₀ R₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) (hcone : 0 < R₀ - speedBound * t) :
    ∫ x in Metric.closedBall x₀ (R₀ - speedBound * t), ‖flow t u₀ x - flow t w₀ x‖ ≤
      L * ∫ x in Metric.closedBall x₀ R₀, ‖u₀ x - w₀ x‖ := by
  have hSR := h.isStandardRiemannSemigroupOn
  have hi_t : IntegrableOn (fun x ↦ flow t u₀ x - flow t w₀ x)
      (Metric.closedBall x₀ (R₀ - speedBound * t)) volume :=
    (((hSR.isIntegrableStatePerturbation (hSR.flow_mem_domain ht hu₀)).locallyIntegrable.sub
      (hSR.isIntegrableStatePerturbation (hSR.flow_mem_domain ht hw₀)).locallyIntegrable)
        |>.integrableOn_isCompact (isCompact_closedBall _ _))
  have hi_0 : IntegrableOn (fun x ↦ u₀ x - w₀ x) (Metric.closedBall x₀ R₀) volume :=
    (((hSR.isIntegrableStatePerturbation hu₀).locallyIntegrable.sub
      (hSR.isIntegrableStatePerturbation hw₀).locallyIntegrable)
        |>.integrableOn_isCompact (isCompact_closedBall _ _))
  have hcone_le := h.eLpNorm_flow_sub_cone_le hu₀ hw₀ x₀ R₀ ht hcone
  rw [eLpNorm_one_eq_lintegral_eNorm hi_t.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hi_t,
    eLpNorm_one_eq_lintegral_eNorm hi_0.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hi_0,
    ← ENNReal.ofReal_mul (zero_le_one.trans hSR.one_le_lipschitzConst)] at hcone_le
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (zero_le_one.trans hSR.one_le_lipschitzConst)
    (integral_nonneg fun _ ↦ norm_nonneg _))).mp hcone_le

/-- **Under standard Lean axioms, finite speed of propagation (domain of dependence)**: if $u_0,
w_0 \in \mathcal{D}$
agree almost everywhere on $\overline{B}(x_0, R_0)$, then $S(t) u_0$ and $S(t) w_0$ agree almost
everywhere on $\overline{B}(x_0, R_0 - \lambda_* t)$ whenever $0 < R_0 - \lambda_* t$. -/
theorem IsAdmissibleSRSOn.ae_eq_on_cone
    {u₀ w₀ : ℝ → EuclideanSpace ℝ (Fin n)} (hu₀ : u₀ ∈ dom) (hw₀ : w₀ ∈ dom)
    (x₀ R₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) (hcone : 0 < R₀ - speedBound * t)
    (hae : ∀ᵐ x ∂volume.restrict (Metric.closedBall x₀ R₀), u₀ x = w₀ x) :
    ∀ᵐ x ∂volume.restrict (Metric.closedBall x₀ (R₀ - speedBound * t)),
      flow t u₀ x = flow t w₀ x := by
  have h0_rhs : eLpNorm (fun x ↦ u₀ x - w₀ x) 1 (volume.restrict (Metric.closedBall x₀ R₀)) = 0 :=
    (eLpNorm_eq_zero_iff one_ne_zero).mpr (hae.mono fun _ hx ↦ sub_eq_zero.mpr hx)
  have h0_lhs : eLpNorm (fun x ↦ flow t u₀ x - flow t w₀ x) 1
      (volume.restrict (Metric.closedBall x₀ (R₀ - speedBound * t))) = 0 :=
    le_antisymm ((h.eLpNorm_flow_sub_cone_le hu₀ hw₀ x₀ R₀ ht hcone).trans_eq
      (by rw [h0_rhs, mul_zero])) zero_le
  exact ((eLpNorm_eq_zero_iff one_ne_zero).mp h0_lhs).mono fun _ hx ↦ sub_eq_zero.mp hx

end AdmissibleProj

/-- Unfolding equivalence for `SatisfiesGlimmBressanSRS`. -/
@[grind =]
lemma satisfiesGlimmBressanSRS_iff :
    SatisfiesGlimmBressanSRS Ω F uBar dom rIn rOut L speedBound flow ↔
      IsAdmissibleSRSOn Ω F uBar dom rIn rOut L speedBound flow ∧
        (∀ u₀ ∈ dom,
          ∃ uVis : ℝ → ℝ → ℝ → EuclideanSpace ℝ (Fin n),
            (∀ ε ∈ Set.Ioo (0 : ℝ) 1, IsViscousConservationSolutionOn F ε u₀ (uVis ε)) ∧
            (∃ S : Set (EuclideanSpace ℝ (Fin n)), IsCompact S ∧ S ⊆ Ω ∧
              ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ t > 0, ∀ x : ℝ, uVis ε t x ∈ S) ∧
            (∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ t ≥ 0,
              distributionalTV (uVis ε t) ≤ ENNReal.ofReal C) ∧
            ∀ (K : Set ℝ), IsCompact K → ∀ t ≥ 0,
              Tendsto (fun ε ↦ eLpNorm (fun x ↦ uVis ε t x - flow t u₀ x) 1 (volume.restrict K))
                (𝓝[>] 0) (𝓝 0)) ∧
        (∀ u₀ ∈ dom,
          ∀ (uVis : ℝ → ℝ → ℝ → EuclideanSpace ℝ (Fin n))
            (v : ℝ → ℝ → EuclideanSpace ℝ (Fin n)),
            (∀ ε ∈ Set.Ioo (0 : ℝ) 1, IsViscousConservationSolutionOn F ε u₀ (uVis ε)) →
            (∃ S : Set (EuclideanSpace ℝ (Fin n)), IsCompact S ∧ S ⊆ Ω ∧
              ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ t > 0, ∀ x : ℝ, uVis ε t x ∈ S) →
            (∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ t ≥ 0,
              distributionalTV (uVis ε t) ≤ ENNReal.ofReal C) →
            (∀ (K : Set ℝ), IsCompact K → ∀ t ≥ 0,
              Tendsto (fun ε ↦ eLpNorm (fun x ↦ uVis ε t x - v t x) 1 (volume.restrict K))
                (𝓝[>] 0) (𝓝 0)) →
            ∀ t ≥ 0, v t =ᵐ[volume] flow t u₀) ∧
        ∃ W : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n),
          ∀ (uMinus uPlus : EuclideanSpace ℝ (Fin n)) (x₀ R₀ : ℝ), 0 < R₀ → ∀ u₀ ∈ dom,
            (∀ᵐ x ∂volume.restrict (Metric.closedBall x₀ R₀),
              u₀ x = if x < x₀ then uMinus else uPlus) →
            (∃ M : ℝ, 0 < M ∧ (∀ ξ < -M, W uMinus uPlus ξ = uMinus) ∧
              ∀ ξ : ℝ, M < ξ → W uMinus uPlus ξ = uPlus) ∧
            IsWeakConservationSolutionOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) F
              (fun p ↦ W uMinus uPlus (p.2 / p.1)) ∧
            (∀ η q : EuclideanSpace ℝ (Fin n) → ℝ,
              IsLaxConvexEntropyPairOn Ω F η q →
              SatisfiesLaxEntropyIneqOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) η q
                (fun p ↦ W uMinus uPlus (p.2 / p.1))) ∧
            ∃ tMax : ℝ, 0 < tMax ∧ ∀ t ∈ Set.Ioo 0 tMax,
              ∀ᵐ x ∂volume.restrict (Metric.closedBall x₀ (R₀ / 2)),
                flow t u₀ x = W uMinus uPlus ((x - x₀) / t) := Iff.rfl

section GBSRSProj
variable (h : SatisfiesGlimmBressanSRS Ω F uBar dom rIn rOut L speedBound flow)
include h

/-- Underlying `IsAdmissibleSRSOn` structure of a Glimm–Bressan–Bianchini SRS. -/
lemma SatisfiesGlimmBressanSRS.isAdmissibleSRSOn :
    IsAdmissibleSRSOn Ω F uBar dom rIn rOut L speedBound flow := h.1

/-- Underlying `IsStandardRiemannSemigroupOn` structure of a Glimm–Bressan–Bianchini SRS. -/
lemma SatisfiesGlimmBressanSRS.isStandardRiemannSemigroupOn :
    IsStandardRiemannSemigroupOn Ω F uBar dom rIn rOut L flow := h.1.1

/-- Existence of uniformly $\mathrm{BV}$-bounded parabolic vanishing-viscosity approximations
converging in $L^1_{\mathrm{loc}}(\mathbb{R})$ to `flow · u₀` for every `u₀ ∈ dom`. -/
lemma SatisfiesGlimmBressanSRS.exists_viscousApprox {u₀ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hu₀ : u₀ ∈ dom) :
    ∃ uVis : ℝ → ℝ → ℝ → EuclideanSpace ℝ (Fin n),
      (∀ ε ∈ Set.Ioo (0 : ℝ) 1, IsViscousConservationSolutionOn F ε u₀ (uVis ε)) ∧
      (∃ S : Set (EuclideanSpace ℝ (Fin n)), IsCompact S ∧ S ⊆ Ω ∧
        ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ t > 0, ∀ x : ℝ, uVis ε t x ∈ S) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ t ≥ 0,
        distributionalTV (uVis ε t) ≤ ENNReal.ofReal C) ∧
      ∀ (K : Set ℝ), IsCompact K → ∀ t ≥ 0,
        Tendsto (fun ε ↦ eLpNorm (fun x ↦ uVis ε t x - flow t u₀ x) 1 (volume.restrict K))
          (𝓝[>] 0) (𝓝 0) := h.2.1 u₀ hu₀

/-- Uniqueness of vanishing-viscosity limits: any strong $L^1_{\mathrm{loc}}(\mathbb{R})$ limit of
uniformly $\mathrm{BV}$-bounded viscous solutions from `u₀ ∈ dom` coincides a.e. with `flow t u₀`.
-/
lemma SatisfiesGlimmBressanSRS.unique_of_viscous_limit {u₀ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hu₀ : u₀ ∈ dom) (uVis : ℝ → ℝ → ℝ → EuclideanSpace ℝ (Fin n))
    (v : ℝ → ℝ → EuclideanSpace ℝ (Fin n))
    (hsol : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, IsViscousConservationSolutionOn F ε u₀ (uVis ε))
    (hS : ∃ S : Set (EuclideanSpace ℝ (Fin n)), IsCompact S ∧ S ⊆ Ω ∧
      ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ t > 0, ∀ x : ℝ, uVis ε t x ∈ S)
    (htv : ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ t ≥ 0,
      distributionalTV (uVis ε t) ≤ ENNReal.ofReal C)
    (htend : ∀ (K : Set ℝ), IsCompact K → ∀ t ≥ 0,
      Tendsto (fun ε ↦ eLpNorm (fun x ↦ uVis ε t x - v t x) 1 (volume.restrict K))
        (𝓝[>] 0) (𝓝 0)) :
    ∀ t ≥ 0, v t =ᵐ[volume] flow t u₀ := h.2.2.1 u₀ hu₀ uVis v hsol hS htv htend

/-- Existence of a canonical self-similar Lax Riemann wave-fan solver agreeing locally with `flow`
for short positive times on locally jump-discontinuous data in `dom`. -/
lemma SatisfiesGlimmBressanSRS.exists_riemannWaveFan :
    ∃ W : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n),
      ∀ (uMinus uPlus : EuclideanSpace ℝ (Fin n)) (x₀ R₀ : ℝ), 0 < R₀ → ∀ u₀ ∈ dom,
        (∀ᵐ x ∂volume.restrict (Metric.closedBall x₀ R₀),
          u₀ x = if x < x₀ then uMinus else uPlus) →
        (∃ M : ℝ, 0 < M ∧ (∀ ξ < -M, W uMinus uPlus ξ = uMinus) ∧
          ∀ ξ : ℝ, M < ξ → W uMinus uPlus ξ = uPlus) ∧
        IsWeakConservationSolutionOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) F
          (fun p ↦ W uMinus uPlus (p.2 / p.1)) ∧
        (∀ η q : EuclideanSpace ℝ (Fin n) → ℝ,
          IsLaxConvexEntropyPairOn Ω F η q →
          SatisfiesLaxEntropyIneqOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) η q
            (fun p ↦ W uMinus uPlus (p.2 / p.1))) ∧
        ∃ tMax : ℝ, 0 < tMax ∧ ∀ t ∈ Set.Ioo 0 tMax,
          ∀ᵐ x ∂volume.restrict (Metric.closedBall x₀ (R₀ / 2)),
            flow t u₀ x = W uMinus uPlus ((x - x₀) / t) := h.2.2.2

/-- **standard Lean axioms Standard Riemann Semigroup uniqueness**: any two flows satisfying
`SatisfiesGlimmBressanSRS` for the same $(\Omega, F, \bar{u})$ coincide spatially almost
everywhere at every time $t \ge 0$ on the intersection of their domains. -/
theorem SatisfiesGlimmBressanSRS.flow_ae_eq_of_srs
    {dom' : Set (ℝ → EuclideanSpace ℝ (Fin n))} {rIn' rOut' L' speedBound' : ℝ}
    {flow' : ℝ → (ℝ → EuclideanSpace ℝ (Fin n)) → (ℝ → EuclideanSpace ℝ (Fin n))}
    (h' : SatisfiesGlimmBressanSRS Ω F uBar dom' rIn' rOut' L' speedBound' flow')
    {u₀ : ℝ → EuclideanSpace ℝ (Fin n)} (hu₀ : u₀ ∈ dom ∩ dom') {t : ℝ} (ht : 0 ≤ t) :
    flow t u₀ =ᵐ[volume] flow' t u₀ := by
  obtain ⟨uVis, hsol, hS, htv, htend⟩ := h.exists_viscousApprox hu₀.1
  exact h'.unique_of_viscous_limit hu₀.2 uVis (fun s ↦ flow s u₀) hsol hS htv htend t ht

/-- **Short-time local Riemann wave-fan coincidence** (under standard Lean axioms) on
finitely-jumped
piecewise-constant initial profiles in $\mathcal{D}$. -/
theorem SatisfiesGlimmBressanSRS.exists_ae_eq_riemannWaveFan_of_piecewiseConstant :
    ∃ W : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n),
      ∀ {jumps : Finset ℝ} {u₀ : ℝ → EuclideanSpace ℝ (Fin n)},
        u₀ ∈ dom → IsPiecewiseConstantWithFiniteJumps jumps u₀ → ∀ x₀ : ℝ,
          ∃ (uMinus uPlus : EuclideanSpace ℝ (Fin n)), ∃ R₀ > 0, ∃ tMax > 0,
            ∀ t ∈ Set.Ioo 0 tMax, ∀ᵐ x ∂volume.restrict (Metric.closedBall x₀ (R₀ / 2)),
              flow t u₀ x = W uMinus uPlus ((x - x₀) / t) := by
  obtain ⟨W, hW⟩ := h.exists_riemannWaveFan
  refine ⟨W, fun {jumps u₀} hu₀ hpc x₀ ↦ ?_⟩
  obtain ⟨uMinus, uPlus, R₀, hR₀, hstep⟩ := hpc.exists_ae_eq_localJump x₀
  obtain ⟨_, _, _, tMax, htMax, hloc⟩ := hW uMinus uPlus x₀ R₀ hR₀ u₀ hu₀ hstep
  exact ⟨uMinus, uPlus, R₀, hR₀, tMax, htMax, hloc⟩

end GBSRSProj
end SRSAPI

/-- One-dimensional spatial profile $x \mapsto w(x e_0) e_0$ embedding a scalar field on
`EuclideanSpace ℝ (Fin 1)` into vector profiles $\mathbb{R} \to \mathbb{R}^1$ for
`distributionalTV`. -/
noncomputable def euclid1Profile (w : EuclideanSpace ℝ (Fin 1) → ℝ) (x : ℝ) :
    EuclideanSpace ℝ (Fin 1) :=
  euclid1Equiv (w (euclid1Equiv x))

/-- Definitional equation for `euclid1Profile`. -/
lemma euclid1Profile_def :
    euclid1Profile = fun w x ↦ euclid1Equiv (w (euclid1Equiv x)) := rfl

/-- Pointwise evaluation formula for `euclid1Profile`. -/
@[simp, grind =]
lemma euclid1Profile_apply (w : EuclideanSpace ℝ (Fin 1) → ℝ) (x : ℝ) :
    euclid1Profile w x = euclid1Equiv (w (euclid1Equiv x)) := rfl

end StandardRiemannSemigroupDefs

/-! ### Section 2: Base-Case (under standard Lean axioms) Witnesses -/

section StandardAxiomsBaseCaseWitnesses

/-- Invariant bounded-variation domain $\mathcal{D} = \{u \in L^1(\mathbb{R}; \mathbb{R}^2) \mid
\mathrm{TV}(u_0 e_0) + \mathrm{TV}(u_1 e_1) \le 1\}$ for the $2 \times 2$ counter-propagating
Standard Riemann Semigroup. -/
def counterPropSRSDomain : Set (ℝ → EuclideanSpace ℝ (Fin 2)) :=
  {u | Integrable u volume ∧
    distributionalTV (counterPropCoord 0 u) + distributionalTV (counterPropCoord 1 u) ≤
      ENNReal.ofReal 1}

/-- Definitional equation for `counterPropSRSDomain`. -/
lemma counterPropSRSDomain_def :
    counterPropSRSDomain = {u | Integrable u volume ∧
      distributionalTV (counterPropCoord 0 u) + distributionalTV (counterPropCoord 1 u) ≤
        ENNReal.ofReal 1} := rfl

/-- Membership characterization of `counterPropSRSDomain`. -/
@[simp, grind =]
lemma mem_counterPropSRSDomain_iff {u : ℝ → EuclideanSpace ℝ (Fin 2)} :
    u ∈ counterPropSRSDomain ↔
      Integrable u volume ∧
        distributionalTV (counterPropCoord 0 u) + distributionalTV (counterPropCoord 1 u) ≤
          ENNReal.ofReal 1 := Iff.rfl

private lemma distributionalTV_zero_eq {n : ℕ} :
    distributionalTV (0 : ℝ → EuclideanSpace ℝ (Fin n)) = 0 :=
  le_antisymm (sSup_le fun _ ⟨_, _, h⟩ ↦ by subst h; simp) zero_le

private lemma distributionalTV_const_eq_zero {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) :
    distributionalTV (fun _ : ℝ ↦ c) = 0 := by
  refine le_antisymm (sSup_le ?_) zero_le
  rintro _ ⟨φ, hφ, rfl⟩
  let ψ : ℝ → ℝ := fun x ↦ inner ℝ c (φ x)
  have hψ_cd : ContDiff ℝ 1 ψ := (innerSL ℝ c).contDiff.comp hφ.contDiff
  have hψ_cs : HasCompactSupport ψ :=
    HasCompactSupport.comp_left hφ.hasCompactSupport (inner_zero_right c)
  have hψ_deriv : ∀ x : ℝ, deriv ψ x = inner ℝ c (deriv φ x) := fun x ↦
    ((innerSL ℝ c).hasFDerivAt.comp_hasDerivAt x
      (hφ.contDiff.differentiable one_ne_zero x).hasDerivAt).deriv
  have h0 : ∫ x : ℝ, inner ℝ c (deriv φ x) = 0 := by
    simp_rw [← hψ_deriv]
    exact integral_deriv_eq_zero_of_hasCompactSupport hψ_cd hψ_cs
  simp [h0]

private lemma distributionalTV_sub_const {n : ℕ} (v : ℝ → EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n)) (hv : LocallyIntegrable v volume) :
    distributionalTV (fun x ↦ v x - c) = distributionalTV v := by
  have hle : ∀ (u : ℝ → EuclideanSpace ℝ (Fin n)) (d : EuclideanSpace ℝ (Fin n)),
      LocallyIntegrable u volume → distributionalTV (fun x ↦ u x + d) ≤ distributionalTV u :=
    fun u d hu ↦ (distributionalTV_add_le hu (locallyIntegrable_const d)).trans_eq
      (by rw [distributionalTV_const_eq_zero d, add_zero])
  refine le_antisymm ?_ ?_
  · simpa [sub_eq_add_neg] using hle v (-c) hv
  · have h2 := hle (fun x ↦ v x - c) c (hv.sub (locallyIntegrable_const c))
    simpa [sub_add_cancel] using h2

/-- The zero profile belongs to `counterPropSRSDomain`. -/
theorem zero_mem_counterPropSRSDomain :
    (0 : ℝ → EuclideanSpace ℝ (Fin 2)) ∈ counterPropSRSDomain := by
  refine ⟨integrable_zero _ _ _, ?_⟩
  rw [counterPropCoord_zero, counterPropCoord_zero, distributionalTV_zero_eq, add_zero]
  exact zero_le

/-- The compactly supported step profile `counterPropStepProfile` belongs to
`counterPropSRSDomain`. -/
theorem counterPropStepProfile_mem_counterPropSRSDomain :
    counterPropStepProfile ∈ counterPropSRSDomain := by
  have hc0 : counterPropCoord 0 counterPropStepProfile = counterPropStepProfile := by
    ext x i; fin_cases i <;> simp
  have hc1 : counterPropCoord 1 counterPropStepProfile = 0 := by
    ext x i; fin_cases i <;> simp
  refine ⟨integrable_counterPropStepProfile, ?_⟩
  rw [hc0, hc1, distributionalTV_zero_eq, add_zero]
  exact distributionalTV_counterPropStepProfile_le

private lemma distributionalTV_le_one_of_mem_counterPropSRSDomain
    {u : ℝ → EuclideanSpace ℝ (Fin 2)} (hu : u ∈ counterPropSRSDomain) :
    distributionalTV u ≤ ENNReal.ofReal 1 := by
  rw [show u = fun x ↦ counterPropCoord 0 u x + counterPropCoord 1 u x from
    funext fun x ↦ (counterPropCoord_add_eq u x).symm]
  exact (distributionalTV_add_le (integrable_counterPropCoord 0 hu.1).locallyIntegrable
    (integrable_counterPropCoord 1 hu.1).locallyIntegrable).trans hu.2

private lemma memLp_top_of_mem_counterPropSRSDomain {u : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ counterPropSRSDomain) : MemLp u ∞ volume :=
  memLp_top_of_bound hu.1.aestronglyMeasurable 1
    (ae_norm_le_of_distributionalTV_le zero_le_one hu.1
      (distributionalTV_le_one_of_mem_counterPropSRSDomain hu))

private lemma tendsto_ofReal_integral_inner_deriv {n : ℕ}
    {useq : ℕ → ℝ → EuclideanSpace ℝ (Fin n)} {u : ℝ → EuclideanSpace ℝ (Fin n)}
    {uBar : EuclideanSpace ℝ (Fin n)}
    (hseq : ∀ k : ℕ, Integrable (fun x ↦ useq k x - uBar) volume)
    (hu : Integrable (fun x ↦ u x - uBar) volume)
    (htend : Tendsto (fun k ↦ eLpNorm (fun x ↦ useq k x - u x) 1 volume) atTop (𝓝 0))
    {φ : ℝ → EuclideanSpace ℝ (Fin n)} (hφ : IsAdmissibleTVTest φ) :
    Tendsto (fun k ↦ ENNReal.ofReal (∫ x, inner ℝ (useq k x) (deriv φ x)))
      atTop (𝓝 (ENNReal.ofReal (∫ x, inner ℝ (u x) (deriv φ x)))) := by
  obtain ⟨C, hC⟩ :=
    hφ.hasCompactSupport.deriv.exists_bound_of_continuous (hφ.contDiff.continuous_deriv le_rfl)
  have hconst0 : ∫ x : ℝ, inner ℝ uBar (deriv φ x) = 0 := by
    let ψ : ℝ → ℝ := fun x ↦ inner ℝ uBar (φ x)
    have hψ_cd : ContDiff ℝ 1 ψ := (innerSL ℝ uBar).contDiff.comp hφ.contDiff
    have hψ_cs : HasCompactSupport ψ :=
      HasCompactSupport.comp_left hφ.hasCompactSupport (inner_zero_right uBar)
    have hψ_deriv : ∀ x : ℝ, deriv ψ x = inner ℝ uBar (deriv φ x) := fun x ↦
      ((innerSL ℝ uBar).hasFDerivAt.comp_hasDerivAt x
        (hφ.contDiff.differentiable one_ne_zero x).hasDerivAt).deriv
    simp_rw [← hψ_deriv]
    exact integral_deriv_eq_zero_of_hasCompactSupport hψ_cd hψ_cs
  have hbnd : ∀ (v : ℝ → EuclideanSpace ℝ (Fin n)) (x : ℝ),
      |inner ℝ (v x) (deriv φ x)| ≤ max C 0 * ‖v x‖ := fun v x ↦
    (abs_real_inner_le_norm _ _).trans
      (mul_comm ‖v x‖ _ ▸ mul_le_mul_of_nonneg_left ((hC x).trans (le_max_left _ _))
        (norm_nonneg _))
  have hint : ∀ v : ℝ → EuclideanSpace ℝ (Fin n), Integrable v volume →
      Integrable (fun x ↦ inner ℝ (v x) (deriv φ x)) volume := fun v hv ↦
    Integrable.mono' (hv.norm.const_mul (max C 0)) (continuous_inner.comp_aestronglyMeasurable
      (hv.aestronglyMeasurable.prodMk (hφ.contDiff.continuous_deriv le_rfl).aestronglyMeasurable))
      (Eventually.of_forall fun x ↦ Real.norm_eq_abs _ ▸ hbnd v x)
  have hint_c : Integrable (fun x ↦ inner ℝ uBar (deriv φ x)) volume :=
    (continuous_const.inner (hφ.contDiff.continuous_deriv le_rfl)).integrable_of_hasCompactSupport
      (HasCompactSupport.comp_left hφ.hasCompactSupport.deriv (inner_zero_right uBar))
  have hshift_eq : ∀ (v : ℝ → EuclideanSpace ℝ (Fin n)),
      Integrable (fun x ↦ v x - uBar) volume →
      ∫ x, inner ℝ (v x) (deriv φ x) = ∫ x, inner ℝ (v x - uBar) (deriv φ x) := fun v hv ↦ by
    have hadd : (fun x ↦ inner ℝ (v x) (deriv φ x)) =
        fun x ↦ inner ℝ (v x - uBar) (deriv φ x) + inner ℝ uBar (deriv φ x) :=
      funext fun x ↦ by rw [← inner_add_left, sub_add_cancel]
    rw [hadd, integral_add (hint _ hv) hint_c, hconst0, add_zero]
  simp_rw [hshift_eq (useq _) (hseq _), hshift_eq u hu]
  have hdiff : ∀ k : ℕ,
      ENNReal.ofReal |(∫ x, inner ℝ (useq k x - uBar) (deriv φ x)) -
        ∫ x, inner ℝ (u x - uBar) (deriv φ x)| ≤
        ENNReal.ofReal (max C 0) * eLpNorm (fun x ↦ useq k x - u x) 1 volume := fun k ↦ by
    have hsub_eq : (fun x ↦ (useq k x - uBar) - (u x - uBar)) = fun x ↦ useq k x - u x :=
      funext fun x ↦ sub_sub_sub_cancel_right _ _ _
    have hsub : Integrable (fun x ↦ useq k x - u x) volume := hsub_eq ▸ (hseq k).sub hu
    rw [← integral_sub (hint _ (hseq k)) (hint _ hu)]
    simp_rw [← inner_sub_left, sub_sub_sub_cancel_right]
    refine (ENNReal.ofReal_le_ofReal (abs_integral_le_integral_abs.trans (integral_mono_ae
      (hint _ hsub).abs (hsub.norm.const_mul _) (Eventually.of_forall (hbnd _))))).trans_eq ?_
    rw [integral_const_mul, ENNReal.ofReal_mul (le_max_right C 0),
      ofReal_integral_norm_eq_lintegral_eNorm hsub,
      eLpNorm_one_eq_lintegral_eNorm hsub.aestronglyMeasurable]
  have ht0 := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using ENNReal.Tendsto.const_mul htend (Or.inr ENNReal.ofReal_ne_top))
    (fun _ ↦ zero_le) hdiff
  exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp (Metric.tendsto_nhds.mpr fun ε hε ↦
    (ht0.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε))).mono fun k hk ↦ by
      rwa [Real.dist_eq, ← ENNReal.ofReal_lt_ofReal_iff hε])

private def counterPropSpeeds (i : Fin 2) : ℝ := if i = 0 then -1 else 1

private lemma counterPropFlux_eq_diagAdvectionFlux :
    counterPropFlux = PaperLib.Analysis.PDE.diagAdvectionFlux counterPropSpeeds := by
  ext u i
  fin_cases i <;> simp [counterPropSpeeds]

private lemma counterPropFlow_eq_diagAdvectionFlow (t : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin 2)) :
    counterPropFlow t u = PaperLib.Analysis.PDE.diagAdvectionFlow counterPropSpeeds t u := by
  ext x i
  fin_cases i <;> simp [counterPropSpeeds, sub_neg_eq_add]

private lemma counterPropCoord_eq_diagAdvectionCoord (i : Fin 2)
    (u : ℝ → EuclideanSpace ℝ (Fin 2)) :
    counterPropCoord i u = PaperLib.Analysis.PDE.diagAdvectionCoord i u := by
  ext x j
  simp

/-- **Under standard Lean axioms, vanishing-viscosity uniqueness** for the $2 \times 2$
counter-propagating system:
any family of classical parabolic viscosity solutions of `counterPropFlux` with uniformly bounded
spatial total variation and strong $L^1_{\mathrm{loc}}(\mathbb{R})$ limit $v$ at time $t \ge 0$
agrees almost everywhere with `counterPropFlow t u₀`. -/
theorem ae_eq_counterPropFlow_of_viscousSolutionOn {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    {u₀ : ℝ → EuclideanSpace ℝ (Fin 2)} (hu₀_int : Integrable u₀ volume)
    (hu₀_tv : distributionalTV u₀ ≤ ENNReal.ofReal D)
    {u : ℝ → ℝ → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hu_sol : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      IsViscousConservationSolutionOn counterPropFlux ε u₀ (u ε))
    (hu_tv : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ t > 0, distributionalTV (u ε t) ≤ ENNReal.ofReal C)
    {t : ℝ} (ht : 0 ≤ t) {v : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hv : ∀ K : Set ℝ, IsCompact K →
      Tendsto (fun ε ↦ eLpNorm (fun x ↦ u ε t x - v x) 1 (volume.restrict K)) (𝓝[>] 0) (𝓝 0)) :
    v =ᵐ[volume] counterPropFlow t u₀ := by
  have hK_zero : ∀ N : ℕ, (fun x ↦ v x - counterPropFlow t u₀ x) =ᵐ[volume.restrict
      (Set.Icc (-(N : ℝ)) N)] 0 := fun N ↦ by
    let K := Set.Icc (-(N : ℝ)) N
    have hsum : Tendsto (fun ε ↦ eLpNorm (fun x ↦ u ε t x - v x) 1 (volume.restrict K) +
        eLpNorm (fun x ↦
          PaperLib.Analysis.PDE.diagAdvectionViscousApprox counterPropSpeeds ε u₀ t x -
            counterPropFlow t u₀ x) 1 (volume.restrict K)) (𝓝[>] 0) (𝓝 0) := by
      simp_rw [counterPropFlow_eq_diagAdvectionFlow]
      simpa only [add_zero] using (hv K isCompact_Icc).add
        (PaperLib.Analysis.PDE.tendsto_eLpNorm_diagAdvectionViscousApprox_sub_flow
          counterPropSpeeds hu₀_int ht K)
    have hlim : Tendsto (fun _ : ℝ ↦ eLpNorm (fun x ↦ v x - counterPropFlow t u₀ x)
        1 (volume.restrict K)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
        (Eventually.of_forall fun _ ↦ bot_le) ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
      have hueq : u ε t =ᵐ[volume.restrict K]
          PaperLib.Analysis.PDE.diagAdvectionViscousApprox counterPropSpeeds ε u₀ t := by
        rcases eq_or_lt_of_le ht with rfl | ht'
        · exact ae_restrict_of_ae ((hu_sol ε hε).ae_eq_zero.trans
            (PaperLib.Analysis.PDE.diagAdvectionViscousApprox_zero_right
              counterPropSpeeds ε u₀).eventuallyEq.symm)
        · have hvisc : IsViscousConservationSolutionOn counterPropFlux ε u₀
              (PaperLib.Analysis.PDE.diagAdvectionViscousApprox counterPropSpeeds ε u₀) := by
            rw [counterPropFlux_eq_diagAdvectionFlux]
            exact PaperLib.Analysis.PDE.isViscousConservationSolutionOn_diagAdvectionViscousApprox
              counterPropSpeeds hε.1 hu₀_int
          refine Eventually.of_forall fun x ↦ eq_of_viscousSolutionOn_counterPropFlux
            hu₀_int.locallyIntegrable (hu_sol ε hε) hvisc
            hC (hu_tv ε hε) (by positivity : 0 ≤ 2 * D) (fun s _ ↦ ?_) t ht' x
          refine (PaperLib.Analysis.PDE.distributionalTV_diagAdvectionViscousApprox_le
            counterPropSpeeds ε s hu₀_int).trans ?_
          rw [Nat.cast_ofNat, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
          exact mul_le_mul_right hu₀_tv 2
      have htri : (fun x ↦ v x - counterPropFlow t u₀ x) =ᵐ[volume.restrict K]
          (fun x ↦ -(u ε t x - v x)) +
            fun x ↦ PaperLib.Analysis.PDE.diagAdvectionViscousApprox
              counterPropSpeeds ε u₀ t x - counterPropFlow t u₀ x :=
        hueq.mono fun x hx ↦ by simp [hx]
      rw [eLpNorm_congr_ae htri]
      refine (eLpNorm_add_le (p := 1) le_rfl).trans ?_
      rw [show (fun x ↦ -(u ε t x - v x)) = -(fun x ↦ u ε t x - v x) from rfl, eLpNorm_neg]
    exact (eLpNorm_eq_zero_iff (p := 1) one_ne_zero).mp
      (tendsto_nhds_unique tendsto_const_nhds hlim)
  have huniv : (⋃ N : ℕ, Set.Icc (-(N : ℝ)) N) = Set.univ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_Icc, Set.mem_univ, iff_true]
    obtain ⟨N, hN⟩ := exists_nat_ge |x|
    exact ⟨N, neg_le_of_neg_le ((neg_le_abs x).trans hN), (le_abs_self x).trans hN⟩
  have hae : ∀ᵐ x ∂volume, v x - counterPropFlow t u₀ x = 0 := by
    rw [← Measure.restrict_univ (μ := volume), ← huniv, ae_restrict_iUnion_eq,
      Filter.eventually_iSup]
    exact hK_zero
  exact hae.mono fun _ hx ↦ sub_eq_zero.mp hx

/-- **Base case (under standard Lean axioms) (Standard Riemann Semigroup)**: `counterPropFlow` on
`counterPropSRSDomain` with radii $(1 / 2, 1)$ and Lipschitz constant $2$ unconditionally satisfies
`IsStandardRiemannSemigroupOn` for `counterPropFlux` around $\bar{u} = 0$. -/
theorem isStandardRiemannSemigroupOn_counterProp :
    IsStandardRiemannSemigroupOn Set.univ counterPropFlux 0
      counterPropSRSDomain (1 / 2) 1 2 counterPropFlow := by
  refine ⟨trivial, by norm_num, by norm_num, by norm_num, fun u hu htv ↦ ?_, fun u hu ↦ ?_,
    fun t _ u hu ↦ ?_, fun u _ ↦ counterPropFlow_zero u,
    fun t _ s _ u _ ↦ counterPropFlow_add t s u, fun h u ↦ ?_,
    fun t _ h u _ ↦ counterPropFlow_spatialShift t h u, fun u hu w hw t _ s _ ↦ ?_,
    fun u₀ hu₀ ↦ ⟨isWeakConservationSolutionOn_counterPropFlow
        (memLp_top_of_mem_counterPropSRSDomain hu₀),
      fun _ _ hηq ↦ satisfiesLaxEntropyIneqOn_counterPropFlow
        (memLp_top_of_mem_counterPropSRSDomain hu₀) hηq⟩⟩
  · refine ⟨by simpa using hu.integrable_sub,
      (add_le_add (distributionalTV_coord_le 0 u) (distributionalTV_coord_le 1 u)).trans
        ((add_le_add htv htv).trans_eq ?_)⟩
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  · exact ⟨⟨hu.1.locallyIntegrable, Eventually.of_forall fun _ ↦ trivial, by simpa using hu.1⟩,
      distributionalTV_le_one_of_mem_counterPropSRSDomain hu⟩
  · exact ⟨(integrable_counterPropFlow_iff t u).mpr hu.1,
      (distributionalTV_counterPropCoord_sum_counterPropFlow t u).trans_le hu.2⟩
  · rw [mem_counterPropSRSDomain_iff, mem_counterPropSRSDomain_iff,
      counterPropCoord_spatialShift, counterPropCoord_spatialShift,
      distributionalTV_spatialShift, distributionalTV_spatialShift]
    exact and_congr_left fun _ ↦ (integrable_spatialShift_iff h u).symm
  · simpa [ENNReal.ofReal_ofNat] using eLpNorm_counterPropFlow_sub_le_of_distributionalTV_le
      hu.1.locallyIntegrable hw.1.locallyIntegrable
      (distributionalTV_le_one_of_mem_counterPropSRSDomain hw) t s

/-- **Base case (under standard Lean axioms) (Admissible SRS)**: `counterPropFlow` on
`counterPropSRSDomain`
unconditionally satisfies `IsAdmissibleSRSOn` with propagation speed bound $\lambda_* = 1$. -/
theorem isAdmissibleSRSOn_counterProp :
    IsAdmissibleSRSOn Set.univ counterPropFlux 0
      counterPropSRSDomain (1 / 2) 1 2 1 counterPropFlow := by
  refine ⟨isStandardRiemannSemigroupOn_counterProp, fun useq u hseq hu htend ↦ ?_, zero_le_one,
    fun u hu w hw x₀ R₀ t ht _ ↦ ?_⟩
  · have hu_int : Integrable u volume := by simpa using hu.integrable_sub
    have hc_tend : ∀ i : Fin 2, Tendsto
        (fun k ↦ eLpNorm (fun x ↦ counterPropCoord i (useq k) x - counterPropCoord i u x) 1 volume)
        atTop (𝓝 0) := fun i ↦
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend (fun _ ↦ zero_le) fun k ↦
        eLpNorm_mono_ae
          ((integrable_counterPropCoord i (hseq k).1).sub
            (integrable_counterPropCoord i hu_int)).aestronglyMeasurable
          (Eventually.of_forall fun x ↦ by
            have hsub : counterPropCoord i (useq k) x - counterPropCoord i u x =
                counterPropCoord i (useq k - u) x :=
              (sub_smul (useq k x i) (u x i) (EuclideanSpace.single i (1 : ℝ))).symm
            rw [hsub, norm_counterPropCoord]
            exact PiLp.norm_apply_le (useq k x - u x) i)
    have hne : ∀ c : ℝ → EuclideanSpace ℝ (Fin 2),
        ((fun φ : ℝ → EuclideanSpace ℝ (Fin 2) ↦
          ENNReal.ofReal (∫ x, inner ℝ (c x) (deriv φ x))) ''
            {φ | IsAdmissibleTVTest φ}).Nonempty :=
      fun _ ↦ Set.Nonempty.image _ ⟨0, contDiff_const, HasCompactSupport.zero, by simp⟩
    refine ⟨hu_int, ?_⟩
    rw [distributionalTV_apply, distributionalTV_apply, ENNReal.sSup_add (hne _)]
    refine iSup_le fun _ ↦ iSup_le fun ⟨φ₀, hφ₀, h0⟩ ↦ ?_; subst h0
    rw [ENNReal.add_sSup (hne _)]
    refine iSup_le fun _ ↦ iSup_le fun ⟨φ₁, hφ₁, h1⟩ ↦ ?_; subst h1
    refine le_of_tendsto ((tendsto_ofReal_integral_inner_deriv (uBar := 0)
        (fun k ↦ by simpa using integrable_counterPropCoord 0 (hseq k).1)
        (by simpa using integrable_counterPropCoord 0 hu_int) (hc_tend 0) hφ₀).add
      (tendsto_ofReal_integral_inner_deriv (uBar := 0)
        (fun k ↦ by simpa using integrable_counterPropCoord 1 (hseq k).1)
        (by simpa using integrable_counterPropCoord 1 hu_int) (hc_tend 1) hφ₁))
      (Eventually.of_forall fun k ↦ (add_le_add
        (by rw [distributionalTV_apply]; exact le_sSup ⟨φ₀, hφ₀, rfl⟩)
        (by rw [distributionalTV_apply]; exact le_sSup ⟨φ₁, hφ₁, rfl⟩)).trans (hseq k).2)
  · simpa [one_mul, abs_of_nonneg ht, ENNReal.ofReal_ofNat] using
      eLpNorm_counterPropFlow_sub_cone_le x₀ R₀ t hu.1.aestronglyMeasurable
        hw.1.aestronglyMeasurable

/-- **Base case (under standard Lean axioms) (Full Glimm–Bressan–Bianchini SRS)**: the $2 \times 2$
counter-propagating strictly hyperbolic system `counterPropFlux` unconditionally satisfies the full
`SatisfiesGlimmBressanSRS` conclusion around $\bar{u} = 0$, including parabolic
vanishing-viscosity approximation, vanishing-viscosity uniqueness, and the two-wave self-similar
Riemann wave-fan solver. -/
theorem satisfiesGlimmBressanSRS_counterProp :
    SatisfiesGlimmBressanSRS Set.univ counterPropFlux 0
      counterPropSRSDomain (1 / 2) 1 2 1 counterPropFlow := by
  refine ⟨isAdmissibleSRSOn_counterProp, fun u₀ hu₀ ↦ ?_,
    fun u₀ hu₀ uVis v hsol _ ⟨C, hC, htv⟩ htend t ht ↦ ?_,
    ⟨counterPropRiemannFan, fun uMinus uPlus _ R₀ hR₀ _ _ hstep ↦ ?_⟩⟩
  · have hvisc : ∀ {ε : ℝ}, 0 < ε →
        IsViscousConservationSolutionOn counterPropFlux ε u₀
          (PaperLib.Analysis.PDE.diagAdvectionViscousApprox counterPropSpeeds ε u₀) :=
      fun {ε} hε ↦ by
        rw [counterPropFlux_eq_diagAdvectionFlux]
        exact PaperLib.Analysis.PDE.isViscousConservationSolutionOn_diagAdvectionViscousApprox
          counterPropSpeeds hε hu₀.1
    have htv_bd : ∀ ε t : ℝ,
        distributionalTV
            (PaperLib.Analysis.PDE.diagAdvectionViscousApprox counterPropSpeeds ε u₀ t) ≤
          ENNReal.ofReal 1 := fun ε t ↦ by
      have hsum := PaperLib.Analysis.PDE.distributionalTV_diagAdvectionViscousApprox_le_sum_coord
        counterPropSpeeds ε t hu₀.1
      rw [Fin.sum_univ_two, ← counterPropCoord_eq_diagAdvectionCoord 0 u₀,
        ← counterPropCoord_eq_diagAdvectionCoord 1 u₀] at hsum
      exact hsum.trans hu₀.2
    refine ⟨fun ε ↦ PaperLib.Analysis.PDE.diagAdvectionViscousApprox counterPropSpeeds ε u₀,
      fun ε hε ↦ hvisc hε.1,
      ⟨Metric.closedBall 0 1, isCompact_closedBall 0 1, Set.subset_univ _, fun ε hε t ht x ↦ ?_⟩,
      ⟨1, zero_le_one, fun ε _ t _ ↦ htv_bd ε t⟩,
      fun K _ _ ht ↦ by
        simp_rw [counterPropFlow_eq_diagAdvectionFlow]
        exact PaperLib.Analysis.PDE.tendsto_eLpNorm_diagAdvectionViscousApprox_sub_flow
          counterPropSpeeds hu₀.1 ht K⟩
    have hcont : Continuous
        (PaperLib.Analysis.PDE.diagAdvectionViscousApprox counterPropSpeeds ε u₀ t) :=
      ((hvisc hε.1).contDiff_slice ht).continuous
    have hae : ∀ᵐ y ∂volume,
        ‖PaperLib.Analysis.PDE.diagAdvectionViscousApprox counterPropSpeeds ε u₀ t y‖ ≤ 1 :=
      ae_norm_le_of_distributionalTV_le zero_le_one
        (PaperLib.Analysis.PDE.integrable_diagAdvectionViscousApprox counterPropSpeeds ε t hu₀.1)
        (htv_bd ε t)
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hlt
    have hpos : 0 < volume {y : ℝ |
        (1 : ℝ) < ‖PaperLib.Analysis.PDE.diagAdvectionViscousApprox
          counterPropSpeeds ε u₀ t y‖} :=
      (isOpen_lt continuous_const hcont.norm).measure_pos volume ⟨x, not_le.mp hlt⟩
    have hzero : volume {y : ℝ |
        (1 : ℝ) < ‖PaperLib.Analysis.PDE.diagAdvectionViscousApprox
          counterPropSpeeds ε u₀ t y‖} = 0 := by
      simpa [ae_iff, not_le] using hae
    exact hpos.ne' hzero
  · exact ae_eq_counterPropFlow_of_viscousSolutionOn hC zero_le_one hu₀.1
      (distributionalTV_le_one_of_mem_counterPropSRSDomain hu₀) hsol
      (fun ε hε s hs ↦ htv ε hε s hs.le) ht (fun K hK ↦ htend K hK t ht)
  · exact ⟨⟨1, zero_lt_one,
        fun _ hξ ↦ counterPropRiemannFan_of_lt_neg_one uMinus uPlus hξ,
        fun _ hξ ↦ counterPropRiemannFan_of_gt_one uMinus uPlus hξ⟩,
      isWeakConservationSolutionOn_counterPropRiemannFan uMinus uPlus,
      fun _ _ hηq ↦ satisfiesLaxEntropyIneqOn_counterPropRiemannFan uMinus uPlus hηq,
      R₀ / 2, half_pos hR₀,
      fun _ ht ↦ counterPropFlow_ae_eq_riemannFan_of_localJump uMinus uPlus hstep ht⟩

/-- **Under standard Lean axioms, nontrivial base-case existence witness**: there exists a
strictly hyperbolic
$2 \times 2$ system with Lax dichotomy and a non-stationary Glimm–Bressan Standard Riemann
Semigroup (`counterPropFlow 1 counterPropStepProfile ≠ counterPropStepProfile`). -/
theorem exists_satisfiesGlimmBressanSRS_counterProp :
    IsStrictlyHyperbolicOn Set.univ counterPropFlux
        counterPropEigval counterPropEigvec counterPropEigvec ∧
      HasLaxDichotomyOn Set.univ counterPropEigval counterPropEigvec ∧
      SatisfiesGlimmBressanSRS Set.univ counterPropFlux 0
        counterPropSRSDomain (1 / 2) 1 2 1 counterPropFlow ∧
      counterPropStepProfile ∈ counterPropSRSDomain ∧
      counterPropFlow 1 counterPropStepProfile ≠ counterPropStepProfile :=
  ⟨isStrictlyHyperbolicOn_counterProp, hasLaxDichotomyOn_counterProp,
    satisfiesGlimmBressanSRS_counterProp, counterPropStepProfile_mem_counterPropSRSDomain,
    counterPropFlow_one_counterPropStepProfile_ne⟩

/-- **Base case (under standard Lean axioms) (stationary equilibrium flow in arbitrary dimension)**:
for any dimension
$n \in \mathbb{N}$ and equilibrium state $\bar{u} \in \mathbb{R}^n$, the zero-flux conservation
law $\partial_t u = 0$ admits the stationary admissible Standard Riemann Semigroup
$S(t) u = u$ on $\{u \mid u - \bar{u} \in L^1,\; \mathrm{TV}(u) \le 1\}$ with Lipschitz constant
$L = 1$ and characteristic speed bound $\lambda_* = 0$. -/
theorem isAdmissibleSRSOn_zeroFlux {n : ℕ} (uBar : EuclideanSpace ℝ (Fin n)) :
    IsAdmissibleSRSOn Set.univ (0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) uBar
      {u | IsIntegrableStatePerturbation Set.univ uBar u ∧ distributionalTV u ≤ ENNReal.ofReal 1}
      (1 / 2) 1 1 0 (fun _ u ↦ u) := by
  let D := Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ)
  have hmem_bd : ∀ {u : ℝ → EuclideanSpace ℝ (Fin n)},
      IsIntegrableStatePerturbation Set.univ uBar u → distributionalTV u ≤ ENNReal.ofReal 1 →
      ∀ᵐ x ∂volume, ‖u x‖ ≤ 1 + ‖uBar‖ := fun {u} hu htv ↦ by
    have hsub_tv : distributionalTV (fun x ↦ u x - uBar) ≤ ENNReal.ofReal 1 := by
      rwa [distributionalTV_sub_const u uBar hu.locallyIntegrable]
    filter_upwards [ae_norm_le_of_distributionalTV_le zero_le_one hu.integrable_sub hsub_tv]
      with x hx
    have htri := norm_add_le (u x - uBar) uBar
    rw [sub_add_cancel] at htri; linarith
  have hqmp0 : QuasiMeasurePreserving (fun p : ℝ × ℝ ↦ p.2) volume volume := by
    simpa using quasiMeasurePreserving_characteristicShear 0
  refine ⟨⟨trivial, by norm_num, by norm_num, le_rfl,
      fun u hu htv ↦ ⟨hu, htv.trans (ENNReal.ofReal_le_ofReal (by norm_num))⟩,
      fun u hu ↦ hu, fun _ _ _ hu ↦ hu, fun _ _ ↦ rfl, fun _ _ _ _ _ _ ↦ rfl, fun h u ↦ ?_,
      fun _ _ _ _ _ ↦ rfl, fun u _ w _ t _ s _ ↦ ?_, fun u₀ hu₀ ↦ ⟨?_, fun η q hηq ↦ ?_⟩⟩,
    fun useq u hseq hu htend ↦ ?_, le_rfl, fun u _ w _ x₀ R₀ t _ _ ↦ by simp⟩
  · constructor <;> intro ⟨hp, htv⟩
    · refine ⟨⟨(locallyIntegrable_spatialShift_iff h u).mpr hp.locallyIntegrable,
          Eventually.of_forall fun _ ↦ trivial, ?_⟩,
        (distributionalTV_spatialShift h u).trans_le htv⟩
      exact (integrable_spatialShift_iff h (fun x ↦ u x - uBar)).mpr hp.integrable_sub
    · refine ⟨⟨(locallyIntegrable_spatialShift_iff h u).mp hp.locallyIntegrable,
          Eventually.of_forall fun _ ↦ trivial, ?_⟩,
        (distributionalTV_spatialShift h u).symm.trans_le htv⟩
      exact (integrable_spatialShift_iff h (fun x ↦ u x - uBar)).mp hp.integrable_sub
  · simp only [ENNReal.ofReal_one, one_mul]; exact le_self_add
  · have hbd := hmem_bd hu₀.1 hu₀.2
    have hloc : LocallyIntegrableOn (fun p : ℝ × ℝ ↦ u₀ p.2) D volume :=
      (memLp_top_of_bound (hu₀.1.locallyIntegrable.aestronglyMeasurable.comp_quasiMeasurePreserving
        hqmp0) (1 + ‖uBar‖) (hqmp0.tendsto_ae.eventually hbd)).locallyIntegrable le_top
        |>.locallyIntegrableOn D
    refine ⟨hloc, (locallyIntegrable_const 0).locallyIntegrableOn D, fun φ hφ ↦ ?_⟩
    simpa using integral_traveling_weak_zero 0 hφ hu₀.1.locallyIntegrable.aestronglyMeasurable hbd
  · have hbd := hmem_bd hu₀.1 hu₀.2
    have hη_cont : Continuous η := (contDiffOn_univ.mp hηq.contDiffOn_entropy).continuous
    obtain ⟨M, hM⟩ := IsCompact.exists_bound_of_continuousOn
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 + ‖uBar‖)) hη_cont.continuousOn
    have hg_asm : AEStronglyMeasurable (fun x ↦ η (u₀ x)) volume :=
      hη_cont.comp_aestronglyMeasurable hu₀.1.locallyIntegrable.aestronglyMeasurable
    have hg_bd : ∀ᵐ x ∂volume, ‖η (u₀ x)‖ ≤ M :=
      hbd.mono fun x hx ↦ hM _ (by rwa [Metric.mem_closedBall, dist_zero_right])
    have hq_const : ∀ v : EuclideanSpace ℝ (Fin n), q v = q 0 := fun v ↦ by
      have hfd : ∀ w : EuclideanSpace ℝ (Fin n), fderiv ℝ q w = 0 := fun w ↦ by
        ext z
        rw [hηq.isSystemEntropyPairOn.fderiv_entropyFlux_eq (Set.mem_univ w) z,
          show (0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) = fun _ ↦ 0 from rfl,
          fderiv_const_apply]
        simp
      exact is_const_of_fderiv_eq_zero
        (fun w ↦ hηq.isSystemEntropyPairOn.differentiableAt_entropyFlux (Set.mem_univ w)) hfd v 0
    have hloc_η : LocallyIntegrableOn (η ∘ fun p : ℝ × ℝ ↦ u₀ p.2) D volume :=
      (memLp_top_of_bound (hg_asm.comp_quasiMeasurePreserving hqmp0) M
        (hqmp0.tendsto_ae.eventually hg_bd)).locallyIntegrable le_top |>.locallyIntegrableOn D
    have hloc_q : LocallyIntegrableOn (q ∘ fun p : ℝ × ℝ ↦ u₀ p.2) D volume := by
      have heq : (q ∘ fun p : ℝ × ℝ ↦ u₀ p.2) = fun _ ↦ q 0 := funext fun p ↦ hq_const (u₀ p.2)
      exact heq ▸ (locallyIntegrable_const (q 0)).locallyIntegrableOn D
    refine ⟨hloc_η, hloc_q, fun φ hφ ↦ ?_⟩
    have hφs := hφ.isSmoothCompactTestOn
    have h1 : IntegrableOn (fun p : ℝ × ℝ ↦ η (u₀ p.2) * deriv (fun t ↦ φ (t, p.2)) p.1) D
        volume :=
      ((integrable_deriv_t_smoothCompactTest hφs).smul_of_top_left
        (memLp_top_of_bound (hg_asm.comp_quasiMeasurePreserving hqmp0) M
          (hqmp0.tendsto_ae.eventually hg_bd))).integrableOn.congr_fun
        (fun _ _ ↦ by simp [mul_comm]) (measurableSet_Ioi.prod MeasurableSet.univ)
    have h2 : IntegrableOn (fun p : ℝ × ℝ ↦ q (u₀ p.2) * deriv (fun x ↦ φ (p.1, x)) p.2) D
        volume := by
      simp_rw [hq_const]
      exact ((integrable_deriv_x_smoothCompactTest hφs).const_mul _).integrableOn
    rw [integral_add h1 h2]
    have hi1 : ∫ p in D, η (u₀ p.2) * deriv (fun t ↦ φ (t, p.2)) p.1 = 0 := by
      have htr := integral_traveling_weak_zero 0 hφs hg_asm hg_bd
      simpa [mul_comm] using htr
    have hi2 : ∫ p in D, q (u₀ p.2) * deriv (fun x ↦ φ (p.1, x)) p.2 = 0 := by
      simp_rw [hq_const]
      rw [integral_const_mul, integral_deriv_x_smoothCompactTest_eq_zero hφs, mul_zero]
    rw [hi1, hi2, add_zero]
  · refine ⟨hu, sSup_le ?_⟩
    rintro _ ⟨φ, hφ, rfl⟩
    refine le_of_tendsto (tendsto_ofReal_integral_inner_deriv
        (fun k ↦ (hseq k).1.integrable_sub) hu.integrable_sub htend hφ)
      (Eventually.of_forall fun k ↦ (by rw [distributionalTV_apply]; exact le_sSup ⟨φ, hφ, rfl⟩
        : ENNReal.ofReal (∫ x, inner ℝ (useq k x) (deriv φ x)) ≤ distributionalTV (useq k)).trans
        (hseq k).2)

/-- **Base case (under standard Lean axioms) (explicit step Riemann-fan witness)**: evolving
`counterPropStepProfile`
under `counterPropFlow` for any $t \in (0, 1 / 4)$ coincides almost everywhere on
$\overline{B}(0, 1 / 4)$ with the self-similar two-wave Riemann fan separating $0$ and
$\frac{1}{2} e_0$. -/
theorem counterProp_step_riemannFan_witness {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (1 / 4)) :
    ∀ᵐ x ∂volume.restrict (Metric.closedBall (0 : ℝ) (1 / 4)),
      counterPropFlow t counterPropStepProfile x =
        counterPropRiemannFan 0 ((2⁻¹ : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
          (x / t) := by
  have hstep : ∀ᵐ x ∂volume.restrict (Metric.closedBall (0 : ℝ) (1 / 2)),
      counterPropStepProfile x =
        if x < 0 then 0 else (2⁻¹ : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
    rw [ae_restrict_iff' measurableSet_closedBall]
    have hne : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hne] with x hx hball
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hball
    by_cases hlt : x < 0
    · ext i; fin_cases i <;> simp [hlt, not_lt.mpr hlt.le]
    · have hpos : 0 < x := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hx)
      ext i; fin_cases i <;> simp [hlt, hpos, show x ≤ 1 by linarith]
  have h4 : (1 / 2 : ℝ) / 2 = 1 / 4 := by norm_num
  have hloc := counterPropFlow_ae_eq_riemannFan_of_localJump
    0 ((2⁻¹ : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) hstep
    (h4.symm ▸ ht : t ∈ Set.Ioo (0 : ℝ) ((1 / 2 : ℝ) / 2))
  rw [h4] at hloc
  simpa [sub_zero] using hloc

end StandardAxiomsBaseCaseWitnesses

/-! ### Section 3: Hypothesis (under standard Lean axioms)-Sharpness and Non-Tautology
Counterexamples -/

section StandardAxiomsSharpnessCounterexamples

/-- Nilpotent $2 \times 2$ Jordan-block linear flux $F(u_0, u_1) = (u_1, 0)$ (non-diagonalizable,
weakly hyperbolic, failing strict hyperbolicity). -/
noncomputable def jordanFlux (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  u 1 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)

/-- Definitional equation for `jordanFlux`. -/
lemma jordanFlux_def :
    jordanFlux = fun u ↦ u 1 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := rfl

/-- Zeroth coordinate of the nilpotent Jordan flux `jordanFlux`. -/
@[simp, grind =]
lemma jordanFlux_apply_zero (u : EuclideanSpace ℝ (Fin 2)) : jordanFlux u 0 = u 1 := by
  simp [jordanFlux]

/-- First coordinate of the nilpotent Jordan flux `jordanFlux`. -/
@[simp, grind =]
lemma jordanFlux_apply_one (u : EuclideanSpace ℝ (Fin 2)) : jordanFlux u 1 = 0 := by
  simp [jordanFlux]

private lemma hasFDerivAt_jordanFlux (u : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt jordanFlux
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) u :=
  (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.smul_const _

/-- **Sharpness (under standard Lean axioms) counterexample (failure of strict hyperbolicity)**: the
nilpotent Jordan
flux $F(u_0, u_1) = (u_1, 0)$ fails `IsStrictlyHyperbolicOn` on every nonempty domain $\Omega$
for every candidate eigenframe $(\lambda, r, l)$. -/
theorem not_isStrictlyHyperbolicOn_jordanFlux {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : Ω.Nonempty) (eigval : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
    (rightEigvec leftEigvec : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    ¬ IsStrictlyHyperbolicOn Ω jordanFlux eigval rightEigvec leftEigvec := by
  intro h
  obtain ⟨u, hu⟩ := hΩ
  have hev0 : ∀ i : Fin 2, eigval i u = 0 := fun i ↦ by
    have heig := h.fderiv_flux_rightEigvec hu i
    rw [(hasFDerivAt_jordanFlux u).fderiv] at heig
    have h0 : rightEigvec i u 1 = eigval i u * rightEigvec i u 0 := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heig
    have h1 : eigval i u = 0 ∨ rightEigvec i u 1 = 0 := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heig
    by_contra hne
    have hr1 : rightEigvec i u 1 = 0 := h1.resolve_left hne
    rw [hr1] at h0
    have hr0 : rightEigvec i u 0 = 0 := (mul_eq_zero.mp h0.symm).resolve_left hne
    have hzero : rightEigvec i u = 0 := by ext k; fin_cases k <;> assumption
    exact h.rightEigvec_ne_zero hu i hzero
  have hlt := h.strictMono_eigval hu (show (0 : Fin 2) < 1 by decide)
  dsimp only at hlt; rw [hev0 0, hev0 1] at hlt
  exact lt_irrefl 0 hlt

/-- One-dimensional cubic flux $F(u) = \frac{1}{3} u_0^3 e_0$, which is strictly hyperbolic on
$\mathbb{R}$ yet fails the Lax genuine-nonlinearity / linear-degeneracy dichotomy at the inflection
point $u = 0$. -/
noncomputable def cubicFlux (u : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  ((u 0) ^ 3 / 3) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)

/-- Definitional equation for `cubicFlux`. -/
lemma cubicFlux_def :
    cubicFlux = fun u ↦ ((u 0) ^ 3 / 3) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := rfl

/-- Zeroth coordinate of the scalar cubic flux `cubicFlux`. -/
@[simp, grind =]
lemma cubicFlux_apply_zero (u : EuclideanSpace ℝ (Fin 1)) : cubicFlux u 0 = (u 0) ^ 3 / 3 := by
  simp [cubicFlux]

/-- Characteristic wave speed $\lambda_0(u) = u_0^2$ of `cubicFlux`. -/
def cubicFluxEigval (_ : Fin 1) (u : EuclideanSpace ℝ (Fin 1)) : ℝ := (u 0) ^ 2

/-- Pointwise evaluation formula for `cubicFluxEigval`. -/
@[simp, grind =]
lemma cubicFluxEigval_apply (i : Fin 1) (u : EuclideanSpace ℝ (Fin 1)) :
    cubicFluxEigval i u = (u 0) ^ 2 := rfl

private lemma hasFDerivAt_cubicFlux (u : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt cubicFlux
      (((u 0) ^ 2 • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).smulRight
        (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) u := by
  have hp := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt (x := u)
  have hpow : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 1) ↦ (v 0) ^ 3 / 3)
      ((u 0) ^ 2 • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) u := by
    simp_rw [div_eq_mul_inv]
    exact ((hp.pow 3).mul_const ((3 : ℝ)⁻¹)).congr_fderiv (by ext v; simp; ring)
  exact hpow.smul_const (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))

private lemma hasFDerivAt_cubicFluxEigval (u : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (cubicFluxEigval 0)
      ((2 * u 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) u := by
  have hp := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt (x := u)
  exact (hp.pow 2).congr_fderiv (by ext v; simp)

/-- The scalar cubic conservation law `cubicFlux` is strictly hyperbolic on $\mathbb{R}$. -/
theorem isStrictlyHyperbolicOn_cubicFlux :
    IsStrictlyHyperbolicOn Set.univ cubicFlux cubicFluxEigval
      (fun _ _ ↦ EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
      (fun _ _ ↦ EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) := by
  have hp := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff (n := (3 : ℕ∞))
  have hp2 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff (n := (2 : ℕ∞))
  refine ⟨isOpen_univ, (((hp.pow 3).div_const 3).smul contDiff_const).contDiffOn,
    fun _ ↦ (hp2.pow 2).contDiffOn, fun _ ↦ contDiffOn_const, fun _ ↦ contDiffOn_const,
    fun _ _ i j hij ↦ by fin_cases i; fin_cases j; exact (lt_irrefl _ hij).elim,
    fun u _ i ↦ by
      fin_cases i; rw [(hasFDerivAt_cubicFlux u).fderiv]; ext k; fin_cases k; simp,
    fun u _ i w ↦ by
      fin_cases i; rw [(hasFDerivAt_cubicFlux u).fderiv]
      simp [EuclideanSpace.inner_single_left],
    fun _ _ _ ↦ by simp,
    fun _ _ i j ↦ by fin_cases i; fin_cases j; simp⟩

/-- **Sharpness (under standard Lean axioms) counterexample (failure of Lax dichotomy)**: although
`cubicFlux` is strictly hyperbolic on $\mathbb{R}$, its eigenvalue $\lambda_0(u) = u_0^2$ fails
`HasLaxDichotomyOn` on every domain $\Omega$ containing $0$ and $e_0$ for every normalized
eigenvector field $r$. -/
theorem not_hasLaxDichotomyOn_cubicFlux {Ω : Set (EuclideanSpace ℝ (Fin 1))}
    (h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ Ω)
    (h1 : EuclideanSpace.single (0 : Fin 1) (1 : ℝ) ∈ Ω)
    (rightEigvec : Fin 1 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
    (hnorm : ‖rightEigvec 0 (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))‖ = 1) :
    ¬ HasLaxDichotomyOn Ω cubicFluxEigval rightEigvec := by
  intro h
  have hval : ∀ u : EuclideanSpace ℝ (Fin 1),
      charNonlinearityFactor cubicFluxEigval rightEigvec 0 u =
        2 * u 0 * rightEigvec 0 u 0 := fun u ↦ by
    rw [charNonlinearityFactor_apply, (hasFDerivAt_cubicFluxEigval u).fderiv]; simp [mul_assoc]
  rcases h 0 with hgnl | hld
  · exact hgnl 0 h0 (by rw [hval 0]; simp)
  · have hzero := hld (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) h1
    rw [hval] at hzero; simp only [PiLp.single_apply, ite_true, mul_one] at hzero
    have hr0 : rightEigvec 0 (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = 0 := by linarith
    have hr : rightEigvec 0 (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) = 0 := by
      ext k; fin_cases k; exact hr0
    simp [hr] at hnorm

/-- **Sharpness (under standard Lean axioms) counterexample (characteristic speed bound)**: although
`counterPropFlow` satisfies `IsAdmissibleSRSOn` at speed $\lambda_* = 1$
(`isAdmissibleSRSOn_counterProp`), localized cone contraction fails for every $M < 1$. -/
theorem not_isAdmissibleSRSOn_counterProp_of_speedBound_lt_one {rIn rOut L M : ℝ} (hM : M < 1) :
    ¬ IsAdmissibleSRSOn Set.univ counterPropFlux 0 counterPropSRSDomain
        rIn rOut L M counterPropFlow := fun h ↦ by
  have hM0 : 0 ≤ M := h.speedBound_nonneg
  have hcone : 0 < (1 : ℝ) - M * (1 / 2) := by linarith
  have hae0 : ∀ᵐ x ∂volume.restrict (Metric.closedBall (-1 : ℝ) 1),
      counterPropStepProfile x = (0 : ℝ → EuclideanSpace ℝ (Fin 2)) x := by
    rw [ae_restrict_iff' measurableSet_closedBall]
    refine Eventually.of_forall fun x hx ↦ ?_
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hx
    have hx0 : ¬ 0 < x := by linarith [hx.2]
    ext i; fin_cases i <;> simp [hx0]
  have hae_t := h.ae_eq_on_cone counterPropStepProfile_mem_counterPropSRSDomain
    zero_mem_counterPropSRSDomain (-1) 1 (by norm_num : (0 : ℝ) ≤ 1 / 2) hcone hae0
  have hsub : Set.Ioo (-(1 / 2) : ℝ) (-M / 2) ⊆ Metric.closedBall (-1 : ℝ) (1 - M * (1 / 2)) := by
    intro x hx
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]; constructor <;> linarith [hx.1, hx.2]
  have hae_Ioo : ∀ᵐ x ∂volume.restrict (Set.Ioo (-(1 / 2) : ℝ) (-M / 2)),
      counterPropFlow (1 / 2) counterPropStepProfile x =
        counterPropFlow (1 / 2) (0 : ℝ → EuclideanSpace ℝ (Fin 2)) x :=
    ae_mono (Measure.restrict_mono hsub le_rfl) hae_t
  have hne : ∀ x ∈ Set.Ioo (-(1 / 2) : ℝ) (-M / 2),
      counterPropFlow (1 / 2) counterPropStepProfile x ≠
        counterPropFlow (1 / 2) (0 : ℝ → EuclideanSpace ℝ (Fin 2)) x := fun x hx heq ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq; simp at h0
    linarith [h0 (by linarith [hx.1]), hx.2]
  have hmeas0 : volume (Set.Ioo (-(1 / 2) : ℝ) (-M / 2)) = 0 := by
    rw [ae_restrict_iff' measurableSet_Ioo] at hae_Ioo
    refine measure_mono_null (fun x hx ↦ ?_) hae_Ioo; exact fun hfn ↦ hne x hx (hfn hx)
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hmeas0; linarith

/-- Non-tautology witness refuting `IsStandardRiemannSemigroupOn` in dimension $2$. -/
theorem exists_not_isStandardRiemannSemigroupOn :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin 2)))
      (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (uBar : EuclideanSpace ℝ (Fin 2))
      (dom : Set (ℝ → EuclideanSpace ℝ (Fin 2))) (rIn rOut L : ℝ)
      (flow : ℝ → (ℝ → EuclideanSpace ℝ (Fin 2)) → (ℝ → EuclideanSpace ℝ (Fin 2))),
      ¬ IsStandardRiemannSemigroupOn Ω F uBar dom rIn rOut L flow :=
  ⟨Set.univ, counterPropFlux, 0, ∅, 0, 1, 1, fun _ u ↦ u, fun h ↦ lt_irrefl 0 h.rIn_pos⟩

/-- Non-tautology witness refuting `IsAdmissibleSRSOn` in dimension $2$. -/
theorem exists_not_isAdmissibleSRSOn :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin 2)))
      (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (uBar : EuclideanSpace ℝ (Fin 2))
      (dom : Set (ℝ → EuclideanSpace ℝ (Fin 2))) (rIn rOut L speedBound : ℝ)
      (flow : ℝ → (ℝ → EuclideanSpace ℝ (Fin 2)) → (ℝ → EuclideanSpace ℝ (Fin 2))),
      ¬ IsAdmissibleSRSOn Ω F uBar dom rIn rOut L speedBound flow :=
  ⟨Set.univ, counterPropFlux, 0, ∅, 0, 1, 1, 0, fun _ u ↦ u,
    fun h ↦ lt_irrefl 0 h.isStandardRiemannSemigroupOn.rIn_pos⟩

/-- Non-tautology witness refuting `SatisfiesGlimmBressanSRS` in dimension $2$. -/
theorem exists_not_satisfiesGlimmBressanSRS :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin 2)))
      (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (uBar : EuclideanSpace ℝ (Fin 2))
      (dom : Set (ℝ → EuclideanSpace ℝ (Fin 2))) (rIn rOut L speedBound : ℝ)
      (flow : ℝ → (ℝ → EuclideanSpace ℝ (Fin 2)) → (ℝ → EuclideanSpace ℝ (Fin 2))),
      ¬ SatisfiesGlimmBressanSRS Ω F uBar dom rIn rOut L speedBound flow :=
  ⟨Set.univ, counterPropFlux, 0, ∅, 0, 1, 1, 0, fun _ u ↦ u,
    fun h ↦ lt_irrefl 0 h.isStandardRiemannSemigroupOn.rIn_pos⟩

private lemma locallyIntegrable_euclid1Profile {w : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hw : LocallyIntegrable w volume) : LocallyIntegrable (euclid1Profile w) volume := fun x ↦ by
  obtain ⟨U, hU, hi⟩ := (locallyIntegrableOn_univ.mp (locallyIntegrableOn_comp_homeomorph
    euclid1Equiv.toHomeomorph euclid1Equiv.measurePreserving isOpen_univ isOpen_univ
    (fun _ _ ↦ trivial) (locallyIntegrableOn_univ.mpr hw))) x
  exact ⟨U, hU, euclid1Equiv.toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp hi⟩

private lemma eLpNorm_spatialShift_euclid1Profile_sub {w : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hw : LocallyIntegrable w volume) (h : ℝ) :
    eLpNorm (fun x ↦ spatialShift h (euclid1Profile w) x - euclid1Profile w x) 1 volume =
      eLpNorm (fun v ↦ spatialShift (euclid1Equiv h) w v - w v) 1 volume := by
  have hpw := locallyIntegrable_euclid1Profile hw
  have hsh_p : LocallyIntegrable (spatialShift h (euclid1Profile w)) volume :=
    locallyIntegrableOn_univ.mp (locallyIntegrableOn_comp_homeomorph (Homeomorph.subRight h)
      (measurePreserving_sub_right volume h) isOpen_univ isOpen_univ (fun _ _ ↦ trivial)
      (locallyIntegrableOn_univ.mpr hpw))
  have hsh_w : LocallyIntegrable (spatialShift (euclid1Equiv h) w) volume :=
    locallyIntegrableOn_univ.mp (locallyIntegrableOn_comp_homeomorph
      (Homeomorph.subRight (euclid1Equiv h)) (measurePreserving_sub_right volume (euclid1Equiv h))
      isOpen_univ isOpen_univ (fun _ _ ↦ trivial) (locallyIntegrableOn_univ.mpr hw))
  have haesm_w : AEStronglyMeasurable (fun v ↦ spatialShift (euclid1Equiv h) w v - w v) volume :=
    hsh_w.aestronglyMeasurable.sub hw.aestronglyMeasurable
  rw [← eLpNorm_comp_measurePreserving haesm_w euclid1Equiv.measurePreserving]
  refine eLpNorm_congr_norm_ae (hsh_p.aestronglyMeasurable.sub hpw.aestronglyMeasurable)
    (haesm_w.comp_measurePreserving euclid1Equiv.measurePreserving)
    (Eventually.of_forall fun x ↦ ?_)
  dsimp only [Function.comp_apply]; simp only [spatialShift_apply, euclid1Profile_apply]
  rw [map_sub euclid1Equiv x h, ← map_sub euclid1Equiv, LinearIsometryEquiv.norm_map]
end StandardAxiomsSharpnessCounterexamples

/-! ### Section 4: One-Dimensional Kružkov TVD Inequality -/
section GlimmBressanMegatheorem

section GlimmBressanCorollaries
variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
  {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {eigval : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
  {rightEigvec leftEigvec : Fin n → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {uBar : EuclideanSpace ℝ (Fin n)}

end GlimmBressanCorollaries

/-- **One-dimensional Kružkov total-variation-diminishing ($\mathrm{TVD}$) inequality**: for every
$C^1$ scalar flux $F : \mathbb{R} \to \mathbb{R}^1$ and $L^\infty(\mathbb{R})$ initial datum $u_0$,
any Kružkov entropy solution $u$ satisfies $\mathrm{TV}(u(t)) \le \mathrm{TV}(u_0)$ for all
$t \ge 0$. -/
theorem kruzkov_distributionalTV_le {F : ℝ → EuclideanSpace ℝ (Fin 1)} (hF : ContDiff ℝ 1 F)
    {u₀ : EuclideanSpace ℝ (Fin 1) → ℝ} {u : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
    (hu₀ : MemLp u₀ ∞ volume) (hu : IsKruzkovEntropySolution F u₀ u) {t : ℝ} (ht : 0 ≤ t) :
    distributionalTV (euclid1Profile (u t)) ≤ distributionalTV (euclid1Profile u₀) := by
  have hloc₀ : LocallyIntegrable u₀ volume := hu₀.locallyIntegrable le_top
  rw [distributionalTV_eq_sSup (locallyIntegrable_euclid1Profile (hu.locallyIntegrable ht)),
    distributionalTV_eq_sSup (locallyIntegrable_euclid1Profile hloc₀)]
  refine sSup_le fun y ⟨h, hh, hy⟩ ↦ hy ▸ le_trans ?_ (le_sSup ⟨h, hh, rfl⟩)
  dsimp only
  rw [eLpNorm_spatialShift_euclid1Profile_sub (hu.locallyIntegrable ht) h,
    eLpNorm_spatialShift_euclid1Profile_sub hloc₀ h]
  exact mul_le_mul_of_nonneg_left
    (kruzkov_eLpNorm_spatialShift_sub_le le_rfl hF hu₀ hu (euclid1Equiv h) ht) zero_le

end GlimmBressanMegatheorem

end MeasureTheory

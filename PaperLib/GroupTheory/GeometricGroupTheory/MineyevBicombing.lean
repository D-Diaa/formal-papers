module

public import PaperLib.GroupTheory.GeometricGroupTheory.GraphBicombing
import PaperLib.GroupTheory.GeometricGroupTheory.HyperbolicStraightening.StraightenedBicombing

/-!
# Mineyev's Globally Stable Bicombing Theorem, Models, and Sharpness

This module proves Mineyev's rational straightening theorem
(`SimpleGraph.mineyev_exists_isGloballyStableBicombing`) on locally finite connected
quasi-transitive Gromov hyperbolic simple graphs via the finitary rational Markov straightening
construction in `PaperLib.GroupTheory.GeometricGroupTheory.HyperbolicStraightening.*`, derives
its cocompact group-action corollary (`SimpleGraph.exists_isGloballyStableBicombing_of_action`),
and proves base-case witnesses (finite connected graphs via `geodesicAvgBicombing`, combinatorial
trees via `geodesicAvgBicombing` with $0$-hyperbolicity) and hypothesis-sharpness counterexamples
(dropping `[Fact X.Connected]` on `⊥ : SimpleGraph (Fin 2)` and more generally on any disconnected
graph) under standard Lean axioms.

## Main declarations

- `SimpleGraph.mineyev_exists_isGloballyStableBicombing`,
  `SimpleGraph.exists_isGloballyStableBicombing_of_action`:
  Mineyev's globally stable rational bicombing theorem and its cocompact group-action corollary.
- `SimpleGraph.exists_isGloballyStableBicombing_of_finite`,
  `SimpleGraph.IsTree.exists_isGloballyStableBicombing`,
  `SimpleGraph.not_exists_isGloballyStableBicombing_of_not_preconnected`,
  `SimpleGraph.not_exists_isGloballyStableBicombing_bot_fin_two`:
  base-case theorems and connectedness-sharpness counterexamples proved under standard Lean axioms.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Mineyev's Globally Stable Bicombing Theorem and Corollaries -/

section MineyevTheorem

universe u

/-- **Mineyev's Globally Stable Rational Bicombing Theorem** (Mineyev 2001, *Straightening and
bounded cohomology of hyperbolic groups*, *Geom. Funct. Anal.* 11, 807–839, Theorem 10): every
locally finite, connected, Gromov hyperbolic simple graph `X` on `V : Type u` whose automorphism
group acts quasi-transitively (`X.IsQuasiTransitive`) supports a globally stable rational
bicombing (`X.IsGloballyStableBicombing`). -/
theorem mineyev_exists_isGloballyStableBicombing {V : Type u} (X : SimpleGraph V)
    [X.LocallyFinite] [Fact X.Connected] [Metric.IsGromovHyperbolic X.WithGraphDist]
    (hqt : X.IsQuasiTransitive) :
    ∃ q : V → V → X.RatOneChain, X.IsGloballyStableBicombing q :=
  exists_isGloballyStableBicombing_of_isGromovHyperbolic X hqt

/-- **Cocompact Group-Action Form of Mineyev's Theorem**: every locally finite connected Gromov
hyperbolic simple graph `X` admitting a quasi-transitive (cocompact) action `G ↷ X` supports a
globally stable rational bicombing. -/
theorem exists_isGloballyStableBicombing_of_action {V : Type u} (X : SimpleGraph V)
    [X.LocallyFinite] [Fact X.Connected] [Metric.IsGromovHyperbolic X.WithGraphDist]
    {G : Type*} [Group G] [MulAction G V] (hact : X.IsQuasiTransitiveAction G) :
    ∃ q : V → V → X.RatOneChain, X.IsGloballyStableBicombing q :=
  mineyev_exists_isGloballyStableBicombing X hact.isQuasiTransitive

end MineyevTheorem

/-! ### 2. Base Cases and Hypothesis-Sharpness Counterexamples -/

section BaseAndSharpness

/-- **Unconditional Base Case 1 (Finite Connected Graphs)**: every finite connected simple graph
`X : SimpleGraph V` (`[Finite V]`, `[Fact X.Connected]`) unconditionally admits a globally stable
rational bicombing (`X.geodesicAvgBicombing`, the uniform rational average over all shortest walks
between each vertex pair, which is `Aut(X)`-equivariant, antisymmetric, and has bounded defect). -/
theorem exists_isGloballyStableBicombing_of_finite {V : Type*} (X : SimpleGraph V)
    [Finite V] [hconn : Fact X.Connected] :
    ∃ q : V → V → X.RatOneChain, X.IsGloballyStableBicombing q :=
  ⟨X.geodesicAvgBicombing, hconn.out.isGloballyStableBicombing_geodesicAvgBicombing_of_finite⟩

/-- **Unconditional Base Case 2 (Combinatorial Trees)**: every combinatorial tree `hT : X.IsTree`
unconditionally admits a globally stable rational bicombing (`X.geodesicAvgBicombing`, assigning
the unique geodesic path chain between any two vertices, with defect `0` and quasigeodesic
constants `(1, 1)`). -/
theorem IsTree.exists_isGloballyStableBicombing {V : Type*} {X : SimpleGraph V}
    (hT : X.IsTree) :
    ∃ q : V → V → X.RatOneChain,
      X.IsGloballyStableBicombing q ∧
        X.HasBoundedDefectWith 0 q ∧
        X.IsQuasigeodesicBicombingWith 1 1 q :=
  ⟨X.geodesicAvgBicombing, hT.isGloballyStableBicombing_geodesicAvgBicombing⟩

/-- **Disconnectedness Obstruction**: if `X : SimpleGraph V` is not preconnected, then `X`
admits no rational bicombing (`X.IsRatBicombing`), and in particular no globally stable rational
bicombing (`X.IsGloballyStableBicombing`). -/
theorem not_exists_isGloballyStableBicombing_of_not_preconnected {V : Type*} {X : SimpleGraph V}
    (hnot : ¬ X.Preconnected) :
    ¬ ∃ q : V → V → X.RatOneChain, X.IsGloballyStableBicombing q := by
  classical
  rintro ⟨q, hq⟩
  apply hnot
  intro x y
  let sumC : (V →₀ ℚ) →+ ℚ :=
    Finsupp.liftAddHom fun z : V ↦
      { toFun := fun r ↦ if X.Reachable x z then r else 0
        map_zero' := by simp
        map_add' := fun r₁ r₂ ↦ by
          by_cases hxz : X.Reachable x z
          · simp [hxz]
          · simp [hxz] }
  have hsingle : ∀ (z : V) (r : ℚ),
      sumC (Finsupp.single z r) = if X.Reachable x z then r else 0 := fun z r ↦ by
    simp [sumC]
  have hbd_zero : ∀ a : X.RatOneChain, sumC (RatOneChain.boundary a) = 0 := fun a ↦ by
    rw [RatOneChain.boundary_eq_sum_orientedSupport, map_sum]
    refine Finset.sum_eq_zero fun d _ ↦ ?_
    have hterm : a.posCoeff d • (Finsupp.single d.snd (1 : ℚ) - Finsupp.single d.fst 1) =
        Finsupp.single d.snd (a.posCoeff d) - Finsupp.single d.fst (a.posCoeff d) := by
      simp [smul_sub, Finsupp.smul_single]
    rw [hterm, map_sub, hsingle, hsingle]
    have hiff : X.Reachable x d.snd ↔ X.Reachable x d.fst :=
      ⟨fun h ↦ h.trans d.adj.symm.reachable, fun h ↦ h.trans d.adj.reachable⟩
    by_cases hc : X.Reachable x d.fst
    · simp [hc, hiff]
    · simp [hc, hiff]
  have hqxy := congrArg sumC (hq.1.1 x y)
  rw [hbd_zero, map_sub, hsingle, hsingle] at hqxy
  by_contra hy
  simp [hy] at hqxy

/-- **Hypothesis-Sharpness Counterexample (Dropping `[Fact X.Connected]`)**: on the two-vertex
edgeless graph `⊥ : SimpleGraph (Fin 2)` (which is finite, locally finite, quasi-transitive, and
Gromov hyperbolic under `WithGraphDist`, since `SimpleGraph.dist` defaults to `0` off connected
components), no globally stable rational bicombing exists. -/
theorem not_exists_isGloballyStableBicombing_bot_fin_two :
    ¬ ∃ q : Fin 2 → Fin 2 → (⊥ : SimpleGraph (Fin 2)).RatOneChain,
      (⊥ : SimpleGraph (Fin 2)).IsGloballyStableBicombing q := by
  refine not_exists_isGloballyStableBicombing_of_not_preconnected fun hpre ↦ ?_
  obtain ⟨p⟩ := hpre (0 : Fin 2) (1 : Fin 2)
  cases p with
  | cons hadj _ => exact hadj

end BaseAndSharpness

end SimpleGraph

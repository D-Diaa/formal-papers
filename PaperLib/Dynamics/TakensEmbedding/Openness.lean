/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.TakensEmbedding.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import TauCeti.Geometry.Diffeomorphism.Topology
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Topology

import PaperLib.Geometry.Manifold.ImmersionOpenness
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Comp
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Differential
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Evaluation
import TauCeti.Geometry.Manifold.Immersion.Differential

/-!
# Continuity, Openness, and Monotonicity of Delay-Coordinate Embeddings

This module establishes foundational Whitney-topology continuity, openness, and delay-length
monotonicity properties for delay-coordinate maps on manifolds, proved unconditionally under
standard Lean axioms and accompanying.

Given a $C^k$ manifold $M$ modelled without boundary on a locally compact real normed space $E$
and a window length $m \in \mathbb{N}$, the delay-coordinate construction
$(\varphi, g) \mapsto \Phi_{m, \varphi, g}$ is continuous in the weak Whitney $C^k$ topology, both
jointly on $C^k(M, M) \times C^k(M, V)$ (and on $\mathrm{Diff}^k(M) \times C^k(M, \mathbb{R})$ when
$M$ is compact) and in $g$ for fixed $\varphi$. Pulling back Hirsch's openness theorems for
immersions and smooth embeddings yields openness of the delay-coordinate immersion and
smooth-embedding loci for $k \ge 1$ on compact manifolds, together with compact-set openness of
pair separation and differential injectivity for fixed $\varphi$. Finally, appending additional
delay coordinates preserves both $C^k$ immersions and $C^k$ smooth embeddings without compactness
or finite-dimensionality assumptions on $M$.

## Main declarations

* `Dynamics.continuous_delayCoordinateContMDiffMap_contMDiffMap`: joint weak Whitney continuity of
  `delayCoordinateContMDiffMap` on `C^k⟮I, M; I, M⟯ × C^k⟮I, M; 𝓘(𝕜, V), V⟯`.
* `Dynamics.continuous_delayCoordinateContMDiffMap`: joint weak Whitney continuity of
  `(φ, g) ↦ delayCoordinateContMDiffMap m φ.toContMDiffMap g` on
  `(M ≃ₘ^k⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) × C^k⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯`.
* `Dynamics.continuous_delayCoordinateContMDiffMap_of_fixed`: weak Whitney continuity in the
  observable `g` for fixed `φ`.
* `Dynamics.isOpen_setOf_isSmoothEmbedding_delayCoordinateMap`,
  `Dynamics.isOpen_setOf_isSmoothEmbedding_delayCoordinateMap_fixed`: openness of the $C^k$
  delay-coordinate smooth-embedding locus ($k \ge 1$, $M$ compact).
* `Dynamics.isOpen_setOf_isImmersion_delayCoordinateMap`,
  `Dynamics.isOpen_setOf_isImmersion_delayCoordinateMap_fixed`: openness of the $C^k$
  delay-coordinate immersion locus ($k \ge 1$, $M$ compact).
* `Dynamics.isOpen_setOf_injective_on_compact_delayCoordinateMap`: openness in $g$ of separation
  of all pairs in a compact subset $K \subseteq M \times M$ for fixed $\varphi$.
* `Dynamics.isOpen_setOf_mfderiv_injective_on_compact_delayCoordinateMap`: openness in $g$ of
  injectivity of the manifold differential along a compact subset $K \subseteq M$ for fixed
  $\varphi$ ($k \ge 1$, $E$ finite-dimensional).
* `Dynamics.isImmersion_delayCoordinateMap_of_le`,
  `Dynamics.isSmoothEmbedding_delayCoordinateMap_of_le`: monotonicity of delay-coordinate
  immersions and smooth embeddings in the window length $m \le n$.
-/

public section

open Filter Function Set Topology
open scoped ContDiff Manifold TauCeti.ManifoldWeakWhitney TauCeti.DiffeomorphWeakWhitney

namespace Dynamics

section Continuity

private def contMDiffMapIterate {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {k : ℕ∞ω} :
    ℕ → C^k⟮I, M; I, M⟯ → C^k⟮I, M; I, M⟯
  | 0, _ => ContMDiffMap.id
  | i + 1, φ => (contMDiffMapIterate i φ).comp φ

private theorem coe_contMDiffMapIterate {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {k : ℕ∞ω}
    (φ : C^k⟮I, M; I, M⟯) :
    ∀ i : ℕ, ⇑(contMDiffMapIterate i φ) = (⇑φ)^[i]
  | 0 => rfl
  | i + 1 => by
    change ⇑(contMDiffMapIterate i φ) ∘ ⇑φ = (⇑φ)^[i + 1]
    rw [coe_contMDiffMapIterate φ i, Function.iterate_succ]

private theorem continuous_contMDiffMapIterate {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [LocallyCompactSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {k : ℕ∞ω} [IsManifold I k M] :
    ∀ i : ℕ, Continuous (contMDiffMapIterate (I := I) (M := M) (k := k) i)
  | 0 => continuous_const
  | i + 1 =>
    ContMDiffMap.continuous_comp_manifoldWeakWhitney.comp
      ((continuous_contMDiffMapIterate i).prodMk continuous_id)

private theorem continuous_manifoldWeakWhitney_pi {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    {P : Type*} [TopologicalSpace P] {k : ℕ∞ω} [IsManifold I k M] {m : ℕ}
    (F : P → C^k⟮I, M; 𝓘(𝕜, Fin m → V), Fin m → V⟯)
    (G : Fin m → P → C^k⟮I, M; 𝓘(𝕜, V), V⟯)
    (hFG : ∀ p x i, F p x i = G i p x) (hG : ∀ i, Continuous (G i)) :
    Continuous F := by
  rw [ContMDiffMap.continuous_manifoldWeakWhitney_iff_compact_chartIteratedFDeriv]
  intro x r hr K
  have hcoord (p : P) (z : (extChartAt I x).target) (i : Fin m) :
      (ContinuousLinearMap.proj (R := 𝕜) i).compContinuousMultilinearMap
          (ContMDiffMap.chartIteratedFDeriv (F p) x r hr z) =
        ContMDiffMap.chartIteratedFDeriv (G i p) x r hr z := by
    rw [ContMDiffMap.chartIteratedFDeriv_self_target_apply,
      ContMDiffMap.chartIteratedFDeriv_self_target_apply]
    have hcd : ContDiffWithinAt 𝕜 k ((F p) ∘ (extChartAt I x).symm)
        (extChartAt I x).target z :=
      ((F p).contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm x)).contDiffOn z z.2
    have hfun : (ContinuousLinearMap.proj (R := 𝕜) i : (Fin m → V) →L[𝕜] V) ∘
        ((F p) ∘ (extChartAt I x).symm) = (G i p) ∘ (extChartAt I x).symm := by
      ext w
      exact hFG p ((extChartAt I x).symm w) i
    rw [← hfun]
    exact ((ContinuousLinearMap.proj (R := 𝕜) i).iteratedFDerivWithin_comp_left
      hcd (uniqueDiffOn_extChartAt_target x) z.2 hr).symm
  have hpi (p : P) (z : (extChartAt I x).target) :
      ContMDiffMap.chartIteratedFDeriv (F p) x r hr z =
        ContinuousMultilinearMap.piₗᵢ 𝕜 (fun _ : Fin r ↦ E) (E' := fun _ : Fin m ↦ V)
          (fun i : Fin m ↦ ContMDiffMap.chartIteratedFDeriv (G i p) x r hr z) := by
    ext v i
    have hi := congr_arg (fun L ↦ L v) (hcoord p z i)
    exact hi
  have hG_cont : ∀ i : Fin m, Continuous
      (fun p ↦ (ContMDiffMap.chartIteratedFDeriv (G i p) x r hr).restrict (K : Set _)) :=
    fun i ↦ ContMDiffMap.continuous_manifoldWeakWhitney_iff_compact_chartIteratedFDeriv.mp
      (hG i) x r hr K
  rw [continuous_iff_continuousAt]
  intro p₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hev : ∀ᶠ p in 𝓝 p₀, ∀ i : Fin m,
      dist ((ContMDiffMap.chartIteratedFDeriv (G i p) x r hr).restrict (K : Set _))
        ((ContMDiffMap.chartIteratedFDeriv (G i p₀) x r hr).restrict (K : Set _)) < ε / 2 := by
    refine Filter.eventually_all.mpr fun i ↦ ?_
    exact Metric.tendsto_nhds.mp ((hG_cont i).continuousAt) (ε / 2) (half_pos hε)
  filter_upwards [hev] with p hp
  have hle : dist ((ContMDiffMap.chartIteratedFDeriv (F p) x r hr).restrict (K : Set _))
      ((ContMDiffMap.chartIteratedFDeriv (F p₀) x r hr).restrict (K : Set _)) ≤ ε / 2 := by
    refine (ContinuousMap.dist_le (by positivity : (0 : ℝ) ≤ ε / 2)).mpr fun z ↦ ?_
    simp only [ContinuousMap.restrict_apply]
    rw [hpi p z.1, hpi p₀ z.1,
      (ContinuousMultilinearMap.piₗᵢ (𝕜 := 𝕜) (E := fun _ : Fin r ↦ E)
        (E' := fun _ : Fin m ↦ V)).isometry.dist_eq]
    refine (dist_pi_le_iff (by positivity : (0 : ℝ) ≤ ε / 2)).mpr fun i ↦ ?_
    exact (ContinuousMap.dist_apply_le_dist z).trans (hp i).le
  exact lt_of_le_of_lt hle (half_lt_self hε)

/-- Joint weak Whitney continuity of the bundled $C^k$ delay-coordinate map on
`C^k⟮I, M; I, M⟯ × C^k⟮I, M; 𝓘(𝕜, V), V⟯`, for any manifold modelled on a locally compact space. -/
theorem continuous_delayCoordinateContMDiffMap_contMDiffMap
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [LocallyCompactSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    {k : ℕ∞ω} [IsManifold I k M] (m : ℕ) :
    Continuous (fun p : C^k⟮I, M; I, M⟯ × C^k⟮I, M; 𝓘(𝕜, V), V⟯ ↦
      delayCoordinateContMDiffMap m p.1 p.2) := by
  refine continuous_manifoldWeakWhitney_pi
    (fun p : C^k⟮I, M; I, M⟯ × C^k⟮I, M; 𝓘(𝕜, V), V⟯ ↦ delayCoordinateContMDiffMap m p.1 p.2)
    (fun i p ↦ p.2.comp (contMDiffMapIterate i.1 p.1))
    (fun p x i ↦ ?_) (fun i ↦ ?_)
  · simp only [delayCoordinateContMDiffMap_apply, delayCoordinateMap_apply,
      ContMDiffMap.comp_apply, coe_contMDiffMapIterate]
  · exact ContMDiffMap.continuous_comp_manifoldWeakWhitney.comp
      (continuous_snd.prodMk ((continuous_contMDiffMapIterate i.1).comp continuous_fst))

/-- Joint weak Whitney continuity of the bundled $C^k$ delay-coordinate map on
`(M ≃ₘ^k⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) × C^k⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯`. -/
theorem continuous_delayCoordinateContMDiffMap
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [LocallyCompactSpace E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] {k : ℕ∞ω}
    [IsManifold 𝓘(ℝ, E) k M] [CompactSpace M] (m : ℕ) :
    Continuous (fun p : (M ≃ₘ^k⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) × C^k⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ ↦
      delayCoordinateContMDiffMap m p.1.toContMDiffMap p.2) :=
  (continuous_delayCoordinateContMDiffMap_contMDiffMap m).comp
    (Diffeomorph.continuous_toContMDiffMap.prodMap continuous_id)

/-- Weak Whitney continuity of the bundled $C^k$ delay-coordinate map in the observable `g` for a
fixed $C^k$ diffeomorphism `φ`. -/
theorem continuous_delayCoordinateContMDiffMap_of_fixed
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [LocallyCompactSpace E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] {k : ℕ∞ω}
    [IsManifold 𝓘(ℝ, E) k M] (m : ℕ) (φ : M ≃ₘ^k⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) :
    Continuous (fun g : C^k⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ ↦
      delayCoordinateContMDiffMap m φ.toContMDiffMap g) :=
  (continuous_delayCoordinateContMDiffMap_contMDiffMap m).comp
    (continuous_const.prodMk continuous_id)

end Continuity

section Openness

/-- Openness in the product weak Whitney $C^k$ topology ($k \ge 1$) of the locus of pairs
`(φ, g)` whose $m$-step delay-coordinate map is a $C^k$ smooth embedding of a compact manifold. -/
theorem isOpen_setOf_isSmoothEmbedding_delayCoordinateMap
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [LocallyCompactSpace E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] {k : ℕ∞ω}
    [IsManifold 𝓘(ℝ, E) k M] [CompactSpace M] (hk : 1 ≤ k) (m : ℕ) :
    IsOpen {p : (M ≃ₘ^k⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) × C^k⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ |
      Manifold.IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, Fin m → ℝ) k (delayCoordinateMap m p.1 p.2)} :=
  (ContMDiffMap.isOpen_setOf_isSmoothEmbedding
    (I := 𝓘(ℝ, E)) (J := 𝓘(ℝ, Fin m → ℝ)) (M := M) (N := Fin m → ℝ) hk).preimage
    (continuous_delayCoordinateContMDiffMap m)

/-- Openness in the weak Whitney $C^k$ topology ($k \ge 1$) of the locus of observables `g` whose
$m$-step delay-coordinate map for a fixed diffeomorphism `φ` is a $C^k$ smooth embedding. -/
theorem isOpen_setOf_isSmoothEmbedding_delayCoordinateMap_fixed
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [LocallyCompactSpace E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] {k : ℕ∞ω}
    [IsManifold 𝓘(ℝ, E) k M] [CompactSpace M] (hk : 1 ≤ k) (m : ℕ)
    (φ : M ≃ₘ^k⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) :
    IsOpen {g : C^k⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ |
      Manifold.IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, Fin m → ℝ) k (delayCoordinateMap m φ g)} :=
  (ContMDiffMap.isOpen_setOf_isSmoothEmbedding
    (I := 𝓘(ℝ, E)) (J := 𝓘(ℝ, Fin m → ℝ)) (M := M) (N := Fin m → ℝ) hk).preimage
    (continuous_delayCoordinateContMDiffMap_of_fixed m φ)

/-- Openness in the product weak Whitney $C^k$ topology ($k \ge 1$) of the locus of pairs
`(φ, g)` whose $m$-step delay-coordinate map is a $C^k$ immersion of a compact manifold. -/
theorem isOpen_setOf_isImmersion_delayCoordinateMap
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [LocallyCompactSpace E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] {k : ℕ∞ω}
    [IsManifold 𝓘(ℝ, E) k M] [CompactSpace M] (hk : 1 ≤ k) (m : ℕ) :
    IsOpen {p : (M ≃ₘ^k⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) × C^k⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ |
      Manifold.IsImmersion 𝓘(ℝ, E) 𝓘(ℝ, Fin m → ℝ) k (delayCoordinateMap m p.1 p.2)} :=
  (ContMDiffMap.isOpen_setOf_isImmersion
    (I := 𝓘(ℝ, E)) (J := 𝓘(ℝ, Fin m → ℝ)) (M := M) (N := Fin m → ℝ) hk).preimage
    (continuous_delayCoordinateContMDiffMap m)

/-- Openness in the weak Whitney $C^k$ topology ($k \ge 1$) of the locus of observables `g` whose
$m$-step delay-coordinate map for a fixed diffeomorphism `φ` is a $C^k$ immersion. -/
theorem isOpen_setOf_isImmersion_delayCoordinateMap_fixed
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [LocallyCompactSpace E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] {k : ℕ∞ω}
    [IsManifold 𝓘(ℝ, E) k M] [CompactSpace M] (hk : 1 ≤ k) (m : ℕ)
    (φ : M ≃ₘ^k⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) :
    IsOpen {g : C^k⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ |
      Manifold.IsImmersion 𝓘(ℝ, E) 𝓘(ℝ, Fin m → ℝ) k (delayCoordinateMap m φ g)} :=
  (ContMDiffMap.isOpen_setOf_isImmersion
    (I := 𝓘(ℝ, E)) (J := 𝓘(ℝ, Fin m → ℝ)) (M := M) (N := Fin m → ℝ) hk).preimage
    (continuous_delayCoordinateContMDiffMap_of_fixed m φ)

/-- Openness in the weak Whitney $C^k$ topology of the locus of observables `g` whose $m$-step
delay-coordinate map for a fixed diffeomorphism `φ` separates every pair in a compact set
`K ⊆ M × M`. -/
theorem isOpen_setOf_injective_on_compact_delayCoordinateMap
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [LocallyCompactSpace E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] {k : ℕ∞ω}
    [IsManifold 𝓘(ℝ, E) k M] (m : ℕ) (φ : M ≃ₘ^k⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M)
    {K : Set (M × M)} (hK : IsCompact K) :
    IsOpen {g : C^k⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ |
      ∀ q ∈ K, delayCoordinateMap m φ g q.1 ≠ delayCoordinateMap m φ g q.2} := by
  let evalPair : C^k⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ × (M × M) → (Fin m → ℝ) × (Fin m → ℝ) :=
    fun p ↦ (delayCoordinateContMDiffMap m φ.toContMDiffMap p.1 p.2.1,
      delayCoordinateContMDiffMap m φ.toContMDiffMap p.1 p.2.2)
  have hdelay : Continuous (fun g : C^k⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ ↦
      delayCoordinateContMDiffMap m φ.toContMDiffMap g) :=
    continuous_delayCoordinateContMDiffMap_of_fixed m φ
  have heval : Continuous evalPair :=
    (ContMDiffMap.continuous_eval_manifoldWeakWhitney.comp
      ((hdelay.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd))).prodMk
      (ContMDiffMap.continuous_eval_manifoldWeakWhitney.comp
        ((hdelay.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd)))
  have hopen : IsOpen (evalPair ⁻¹' (Set.diagonal (Fin m → ℝ))ᶜ) :=
    isClosed_diagonal.isOpen_compl.preimage heval
  rw [isOpen_iff_eventually]
  intro g₀ hg₀
  refine hK.eventually_forall_of_forall_eventually fun q hq ↦ ?_
  have hmem : (g₀, q) ∈ evalPair ⁻¹' (Set.diagonal (Fin m → ℝ))ᶜ := hg₀ q hq
  exact hopen.mem_nhds hmem

private theorem isOpen_setOf_mfderiv_injective_on_compact
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] {k : ℕ∞ω}
    [IsManifold 𝓘(ℝ, E) k M] (hk : 1 ≤ k) {K : Set M} (hK : IsCompact K) :
    IsOpen {f : C^k⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), F⟯ |
      ∀ x ∈ K, Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x)} := by
  rw [isOpen_iff_eventually]
  intro f₀ hf₀
  have hopen_inj : IsOpen {L : E →L[ℝ] F | Injective L} :=
    ContinuousLinearMap.isOpen_injective
  have hloc : ∀ x ∈ K, ∃ O : Set M, IsOpen O ∧ x ∈ O ∧
      ∀ᶠ f : C^k⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), F⟯ in 𝓝 f₀, ∀ z ∈ O,
        Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f z) := by
    intro x hxK
    set ψ := extChartAt 𝓘(ℝ, E) x
    set w₀ := ψ x
    have hw₀ : w₀ ∈ ψ.target := mem_extChartAt_target x
    have hV_mem : {L : E →L[ℝ] F | Injective L} ∈
        𝓝 (fderivWithin ℝ (extChartAt 𝓘(ℝ, F) (0 : F) ∘ f₀ ∘ ψ.symm) ψ.target w₀) := by
      refine hopen_inj.mem_nhds ?_
      change Injective (fderivWithin ℝ (extChartAt 𝓘(ℝ, F) (0 : F) ∘ f₀ ∘ ψ.symm) ψ.target w₀)
      rw [fderivWithin_of_mem_nhds ((isOpen_extChartAt_target x).mem_nhds hw₀)]
      exact (ContMDiffMap.injective_fderiv_extChartAt_iff f₀ hk
        (mem_extChartAt_source x) (by simp)).mpr (hf₀ x hxK)
    have ht : ∀ᶠ p : C^k⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), F⟯ × E in 𝓝 f₀ ×ˢ 𝓝 w₀,
        Injective (fderivWithin ℝ (extChartAt 𝓘(ℝ, F) (0 : F) ∘ p.1 ∘ ψ.symm) ψ.target p.2) := by
      have heq : 𝓝[ψ.target] w₀ = 𝓝 w₀ := (isOpen_extChartAt_target x).nhdsWithin_eq hw₀
      rw [← heq]
      exact (TauCeti.tendsto_fderivWithin_extChartAt (J := 𝓘(ℝ, F)) (y := (0 : F))
        hk hw₀ (by simp)).eventually hV_mem
    rw [← nhds_prod_eq] at ht
    obtain ⟨U, hU, W, hW, hUW⟩ := mem_nhds_prod_iff.mp ht
    obtain ⟨W', hW'sub, hW'open, hw₀W'⟩ := _root_.mem_nhds_iff.mp hW
    let O : Set M := ψ.source ∩ ψ ⁻¹' (ψ.target ∩ W')
    have hO_open : IsOpen O :=
      (continuousOn_extChartAt x).isOpen_inter_preimage (isOpen_extChartAt_source x)
        ((isOpen_extChartAt_target x).inter hW'open)
    have hO_mem : x ∈ O := ⟨mem_extChartAt_source x, hw₀, hw₀W'⟩
    refine ⟨O, hO_open, hO_mem, Filter.eventually_of_mem hU fun f hfU z hzO ↦ ?_⟩
    have hp : Injective
        (fderivWithin ℝ (extChartAt 𝓘(ℝ, F) (0 : F) ∘ f ∘ ψ.symm) ψ.target (ψ z)) :=
      hUW (mk_mem_prod hfU (hW'sub hzO.2.2))
    rw [fderivWithin_of_mem_nhds ((isOpen_extChartAt_target x).mem_nhds hzO.2.1)] at hp
    exact (ContMDiffMap.injective_fderiv_extChartAt_iff f hk hzO.1 (by simp)).mp hp
  have hcov : ∀ x : M, ∃ O : Set M, IsOpen O ∧ (x ∈ K → x ∈ O) ∧
      (x ∈ K → ∀ᶠ f : C^k⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), F⟯ in 𝓝 f₀, ∀ z ∈ O,
        Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f z)) := by
    intro x
    by_cases hx : x ∈ K
    · obtain ⟨O, hO, hxO, hev⟩ := hloc x hx
      exact ⟨O, hO, fun _ ↦ hxO, fun _ ↦ hev⟩
    · exact ⟨∅, isOpen_empty, fun h ↦ absurd h hx, fun h ↦ absurd h hx⟩
  choose O hO_open hO_mem hO_ev using hcov
  obtain ⟨t, htK, ht_fin, ht⟩ := hK.elim_finite_subcover_image (fun x _ ↦ hO_open x)
    fun x hx ↦ mem_iUnion₂.mpr ⟨x, hx, hO_mem x hx⟩
  have hU : ∀ᶠ f : C^k⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), F⟯ in 𝓝 f₀, ∀ x ∈ t, ∀ z ∈ O x,
      Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f z) :=
    ht_fin.eventually_all.mpr fun x hx ↦ hO_ev x (htK hx)
  filter_upwards [hU] with f hf z hzK
  obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.mp (ht hzK)
  exact hf x hx z hzx

/-- Openness in the weak Whitney $C^k$ topology ($k \ge 1$) of the locus of observables `g` whose
$m$-step delay-coordinate map for a fixed diffeomorphism `φ` has injective manifold differential
at every point of a compact subset `K ⊆ M`. -/
theorem isOpen_setOf_mfderiv_injective_on_compact_delayCoordinateMap
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] {k : ℕ∞ω}
    [IsManifold 𝓘(ℝ, E) k M] (hk : 1 ≤ k) (m : ℕ) (φ : M ≃ₘ^k⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M)
    {K : Set M} (hK : IsCompact K) :
    IsOpen {g : C^k⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ |
      ∀ x ∈ K, Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin m → ℝ)
        (delayCoordinateMap m φ g) x)} :=
  (isOpen_setOf_mfderiv_injective_on_compact (E := E) (F := Fin m → ℝ) (M := M) hk hK).preimage
    (continuous_delayCoordinateContMDiffMap_of_fixed m φ)

end Openness

section Monotonicity

private def delayTruncateCLM {m n : ℕ} (hmn : m ≤ n) : (Fin n → ℝ) →L[ℝ] (Fin m → ℝ) :=
  ContinuousLinearMap.pi fun i : Fin m ↦ ContinuousLinearMap.proj (R := ℝ) (Fin.castLE hmn i)

private theorem delayTruncateCLM_comp_delayCoordinateMap {M : Type*} {m n : ℕ} (hmn : m ≤ n)
    (φ : M → M) (g : M → ℝ) :
    ⇑(delayTruncateCLM hmn) ∘ delayCoordinateMap n φ g = delayCoordinateMap m φ g := by
  ext x i
  simp [delayTruncateCLM]

/-- Monotonicity of delay-coordinate immersions in the window length: if the $m$-step
delay-coordinate map is a $C^k$ immersion ($k \ge 1$) and $m \le n$, then the $n$-step
delay-coordinate map is also a $C^k$ immersion. -/
theorem isImmersion_delayCoordinateMap_of_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] {k : ℕ∞ω}
    [IsManifold 𝓘(ℝ, E) k M] (hk : 1 ≤ k) {m n : ℕ} (hmn : m ≤ n)
    {φ : M → M} {g : M → ℝ}
    (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) k φ) (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) k g)
    (himm : Manifold.IsImmersion 𝓘(ℝ, E) 𝓘(ℝ, Fin m → ℝ) k (delayCoordinateMap m φ g)) :
    Manifold.IsImmersion 𝓘(ℝ, E) 𝓘(ℝ, Fin n → ℝ) k (delayCoordinateMap n φ g) := by
  have hk0 : k ≠ 0 := by rintro rfl; simp at hk
  refine (contMDiff_delayCoordinateMap hφ hg).isImmersion_of_isImmersion_comp hk
    (g := delayTruncateCLM hmn)
    (fun x ↦ (delayTruncateCLM hmn).contDiff.contMDiff.mdifferentiableAt hk0) ?_
  rwa [delayTruncateCLM_comp_delayCoordinateMap hmn φ g]

/-- Monotonicity of delay-coordinate smooth embeddings in the window length: if the $m$-step
delay-coordinate map is a $C^k$ smooth embedding ($k \ge 1$) and $m \le n$, then the $n$-step
delay-coordinate map is also a $C^k$ smooth embedding. -/
theorem isSmoothEmbedding_delayCoordinateMap_of_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] {k : ℕ∞ω}
    [IsManifold 𝓘(ℝ, E) k M] (hk : 1 ≤ k) {m n : ℕ} (hmn : m ≤ n)
    {φ : M → M} {g : M → ℝ}
    (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) k φ) (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) k g)
    (hemb : Manifold.IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, Fin m → ℝ) k (delayCoordinateMap m φ g)) :
    Manifold.IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, Fin n → ℝ) k (delayCoordinateMap n φ g) := by
  refine ⟨isImmersion_delayCoordinateMap_of_le hk hmn hφ hg hemb.isImmersion, ?_⟩
  refine Topology.IsEmbedding.of_comp (g := delayTruncateCLM hmn)
    (contMDiff_delayCoordinateMap hφ hg).continuous (delayTruncateCLM hmn).continuous ?_
  rw [delayTruncateCLM_comp_delayCoordinateMap hmn φ g]
  exact hemb.isEmbedding

end Monotonicity

end Dynamics

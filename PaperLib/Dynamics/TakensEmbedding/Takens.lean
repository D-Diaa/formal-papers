/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.TakensEmbedding.Basic
public import TauCeti.Geometry.Diffeomorphism.Topology
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic

import PaperLib.Dynamics.TakensEmbedding.EmbeddingDensity
import PaperLib.Dynamics.TakensEmbedding.ImmersionDensity
import PaperLib.Dynamics.TakensEmbedding.Openness
import PaperLib.Dynamics.TakensEmbedding.PeriodicPerturbation

/-!
# Takens' Delay-Coordinate Embedding Theorem and Standard Corollaries

Unconditional proof under standard Lean axioms of Floris Takens' delay-coordinate embedding theorem
on compact Hausdorff boundaryless smooth manifolds, together with its standard consequences for
openness, density, Euclidean targets, and existence of bundled $C^2$ smooth embeddings.

Given a compact Hausdorff $C^\infty$ manifold $M$ modelled without boundary on a
$d$-dimensional real normed space $E$ ($d = \dim_{\mathbb{R}} E$), Takens (1981) proved that for
every delay-window length $n \ge 2d + 1$, the locus of pairs
$(\varphi, g) \in \mathrm{Diff}^2(M) \times C^2(M, \mathbb{R})$ whose $n$-step delay-coordinate map
$\Phi_{n, \varphi, g} \colon M \to \mathbb{R}^n$ is a $C^2$ smooth embedding is open and dense in
the product Whitney $C^2$ topology.

## Main declarations

* `Dynamics.takens_delayCoordinateMap_isOpen_and_dense`: openness and density of the $C^2$
  delay-coordinate smooth-embedding locus in
  `(M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) × C^2⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯` whenever
  `2 * Module.finrank ℝ E + 1 ≤ n`.
* `Dynamics.isOpen_takens_delayCoordinateMap`: openness projection.
* `Dynamics.dense_takens_delayCoordinateMap`: density projection.
* `Dynamics.takens_euclideanDelayCoordinateMap_isOpen_and_dense`: openness and density for
  `Dynamics.euclideanDelayCoordinateMap` into `EuclideanSpace ℝ (Fin n)`.
* `Dynamics.exists_takens_delayCoordinateMap_isSmoothEmbedding`: existence of $(\varphi, g)$ whose
  $n$-step delay-coordinate map is a $C^2$ smooth embedding.
* `Dynamics.exists_takens_smoothEmbedding`, `Dynamics.exists_takens_euclideanSmoothEmbedding`:
  existence of bundled `TauCeti.SmoothEmbedding` witnesses into `Fin n → ℝ` and
  `EuclideanSpace ℝ (Fin n)`.
-/

public section

open Set Topology
open scoped Manifold ContDiff TauCeti.ManifoldWeakWhitney TauCeti.DiffeomorphWeakWhitney

namespace Dynamics

section TakensTheorem

/-- **Takens' Delay-Coordinate Embedding Theorem** (Floris Takens, *Detecting strange attractors in
turbulence*, in *Dynamical Systems and Turbulence, Warwick 1980*, Lecture Notes in Mathematics,
vol. 898, Springer, 1981, pp. 366–381; see also L. Noakes, *Int. J. Bifurcation Chaos* 1(4), 1991,
867–872, and J. P. Huke, *Embedding nonlinear dynamical systems: a guide to Takens' theorem*,
2006): for any compact Hausdorff boundaryless $C^\infty$ manifold $M$ modelled on a
finite-dimensional real normed space $E$ and any delay length
$n \ge 2 \dim_{\mathbb{R}} E + 1$, the set of pairs
$(\varphi, g) \in \mathrm{Diff}^2(M) \times C^2(M, \mathbb{R})$ for which the $n$-step
delay-coordinate map is a $C^2$ smooth embedding into $\mathbb{R}^n$ is open and dense in the
product Whitney $C^2$ topology. -/
theorem takens_delayCoordinateMap_isOpen_and_dense
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [CompactSpace M] [T2Space M] {n : ℕ} (hn : 2 * Module.finrank ℝ E + 1 ≤ n) :
    IsOpen {p : (M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) × C^2⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ |
        Manifold.IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, Fin n → ℝ) 2
          (delayCoordinateMap n p.1 p.2)} ∧
      Dense {p : (M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) × C^2⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ |
        Manifold.IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, Fin n → ℝ) 2
          (delayCoordinateMap n p.1 p.2)} := by
  have : IsManifold 𝓘(ℝ, E) 2 M := IsManifold.of_le (show (2 : ℕ∞ω) ≤ ∞ by decide)
  refine ⟨isOpen_setOf_isSmoothEmbedding_delayCoordinateMap (E := E) (M := M) (by decide) n, ?_⟩
  rw [dense_iff_inter_open]
  intro W hW ⟨⟨φ₀, g₀⟩, hW₀⟩
  obtain ⟨U_φ, U_g, hU_φ, hU_g, hφ₀, hg₀, hsub⟩ := isOpen_prod_iff.mp hW φ₀ g₀ hW₀
  obtain ⟨φ, hφ_mem, hφ_el4⟩ := (dense_iff_inter_open.mp
    (dense_hasElementaryPeriodicPoints (E := E) (M := M) (4 * Module.finrank ℝ E)))
    U_φ hU_φ ⟨φ₀, hφ₀⟩
  have hφ_el2 : HasElementaryPeriodicPoints (2 * Module.finrank ℝ E) φ :=
    hφ_el4.mono (by omega)
  obtain ⟨g₁, hg₁_mem, hg₁_imm⟩ := (dense_iff_inter_open.mp
    (dense_setOf_isImmersion_delayCoordinateMap_of_hasElementaryPeriodicPoints hφ_el2))
    U_g hU_g ⟨g₀, hg₀⟩
  obtain ⟨g, hg_mem, hg_emb⟩ :=
    exists_isSmoothEmbedding_delayCoordinateMap_near_of_isImmersion hφ_el4 hg₁_imm hU_g hg₁_mem
  refine ⟨(φ, g), hsub ⟨hφ_mem, hg_mem⟩, ?_⟩
  exact isSmoothEmbedding_delayCoordinateMap_of_le (by decide) hn φ.contMDiff g.contMDiff hg_emb

end TakensTheorem

section Corollaries

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M] {n : ℕ}

/-- Openness projection of `Dynamics.takens_delayCoordinateMap_isOpen_and_dense` in the product
Whitney $C^2$ topology when $n \ge 2 \dim_{\mathbb{R}} E + 1$. (Openness of the delay-coordinate
smooth-embedding locus holds for arbitrary $n \in \mathbb{N}$ without the dimension bound.) -/
theorem isOpen_takens_delayCoordinateMap (hn : 2 * Module.finrank ℝ E + 1 ≤ n) :
    IsOpen {p : (M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) × C^2⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ |
      Manifold.IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, Fin n → ℝ) 2
        (delayCoordinateMap n p.1 p.2)} :=
  (takens_delayCoordinateMap_isOpen_and_dense hn).1

/-- Density in the product Whitney $C^2$ topology of the Takens delay-coordinate embedding locus
when $n \ge 2 \dim_{\mathbb{R}} E + 1$. -/
theorem dense_takens_delayCoordinateMap (hn : 2 * Module.finrank ℝ E + 1 ≤ n) :
    Dense {p : (M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) × C^2⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ |
      Manifold.IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, Fin n → ℝ) 2
        (delayCoordinateMap n p.1 p.2)} :=
  (takens_delayCoordinateMap_isOpen_and_dense hn).2

/-- Euclidean-target Takens genericity: for $n \ge 2 \dim_{\mathbb{R}} E + 1$, the locus of pairs
$(\varphi, g) \in \mathrm{Diff}^2(M) \times C^2(M, \mathbb{R})$ whose Euclidean delay-coordinate map
into `EuclideanSpace ℝ (Fin n)` is a $C^2$ smooth embedding is open and dense in the product
Whitney $C^2$ topology. -/
theorem takens_euclideanDelayCoordinateMap_isOpen_and_dense
    (hn : 2 * Module.finrank ℝ E + 1 ≤ n) :
    IsOpen {p : (M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) × C^2⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ |
        Manifold.IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 2
          (euclideanDelayCoordinateMap n p.1 p.2)} ∧
      Dense {p : (M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) × C^2⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ |
        Manifold.IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 2
          (euclideanDelayCoordinateMap n p.1 p.2)} := by
  have heq : {p : (M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) × C^2⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ |
        Manifold.IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 2
          (euclideanDelayCoordinateMap n p.1 p.2)} =
      {p : (M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) × C^2⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ |
        Manifold.IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, Fin n → ℝ) 2
          (delayCoordinateMap n p.1 p.2)} := by
    ext p
    exact isSmoothEmbedding_euclideanDelayCoordinateMap_iff (by norm_num)
  rw [heq]
  exact takens_delayCoordinateMap_isOpen_and_dense hn

/-- Existence of a $C^2$ diffeomorphism $\varphi$ and a $C^2$ scalar observable $g$ whose $n$-step
delay-coordinate map embeds $M$ smoothly into $\mathbb{R}^n$ whenever
$n \ge 2 \dim_{\mathbb{R}} E + 1$. -/
theorem exists_takens_delayCoordinateMap_isSmoothEmbedding
    (hn : 2 * Module.finrank ℝ E + 1 ≤ n) :
    ∃ (φ : M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) (g : C^2⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯),
      Manifold.IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, Fin n → ℝ) 2
        (delayCoordinateMap n φ g) := by
  have hne : Nonempty ((M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) × C^2⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :=
    ⟨(Diffeomorph.refl 𝓘(ℝ, E) M 2, ContMDiffMap.const 0)⟩
  obtain ⟨⟨φ, g⟩, hp⟩ := (dense_takens_delayCoordinateMap (M := M) hn).nonempty
  exact ⟨φ, g, hp⟩

/-- Existence of a bundled $C^2$ smooth embedding of a compact Hausdorff boundaryless manifold $M$
into $\mathbb{R}^n$ (`Fin n → ℝ`) realized by a delay-coordinate map whenever
$n \ge 2 \dim_{\mathbb{R}} E + 1$. -/
theorem exists_takens_smoothEmbedding (hn : 2 * Module.finrank ℝ E + 1 ≤ n) :
    Nonempty (TauCeti.SmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, Fin n → ℝ) 2 M (Fin n → ℝ)) := by
  obtain ⟨φ, g, hemb⟩ := exists_takens_delayCoordinateMap_isSmoothEmbedding (M := M) hn
  exact ⟨TauCeti.SmoothEmbedding.ofIsSmoothEmbedding (delayCoordinateMap n φ g) hemb⟩

/-- Existence of a bundled $C^2$ smooth embedding of a compact Hausdorff boundaryless manifold $M$
into `EuclideanSpace ℝ (Fin n)` realized by a Euclidean delay-coordinate map whenever
$n \ge 2 \dim_{\mathbb{R}} E + 1$. -/
theorem exists_takens_euclideanSmoothEmbedding (hn : 2 * Module.finrank ℝ E + 1 ≤ n) :
    Nonempty (TauCeti.SmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 2 M
      (EuclideanSpace ℝ (Fin n))) := by
  obtain ⟨φ, g, hemb⟩ := exists_takens_delayCoordinateMap_isSmoothEmbedding (M := M) hn
  have hemb_euc : Manifold.IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 2
      (euclideanDelayCoordinateMap n φ g) :=
    (isSmoothEmbedding_euclideanDelayCoordinateMap_iff (by norm_num)).mpr hemb
  exact ⟨TauCeti.SmoothEmbedding.ofIsSmoothEmbedding (euclideanDelayCoordinateMap n φ g) hemb_euc⟩

end Corollaries

end Dynamics

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.ContMDiffMap
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import TauCeti.Geometry.Diffeomorphism.Topology
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Order.Interval.Set.Infinite
import TauCeti.Geometry.Manifold.ContMDiff.Prod
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph

/-!
# Delay-Coordinate Maps, Zero-Dimensional Genericity, and Dimension Sharpness

Foundational definitions and unconditional properties under standard Lean axioms for
delay-coordinate observation maps on dynamical systems, accompanying.

Given an evolution map $\varphi \colon M \to M$, an observable $g \colon M \to V$, and a window
length $n \in \mathbb{N}$, the delay-coordinate map sends $x \in M$ to the $n$-tuple
$(g(x), g(\varphi(x)), \dots, g(\varphi^{n-1}(x)))$. Alongside basic algebraic, topological, and
smooth-manifold regularity properties, this module establishes two unconditional results under
standard Lean axioms:
- **Zero-dimensional Takens genericity**: on any compact Hausdorff smooth manifold modelled on a
  zero-dimensional real normed space, the Takens locus of $C^2$ delay-coordinate embeddings for
  $n \ge 1$ is open and dense in the product Whitney $C^2$ topology.
- **Dimension-bound sharpness counterexamples**: for $n = 0$ on any nontrivial space, no delay
  map is injective; and on the unit circle $S^1 \subset \mathbb{R}^2$ ($d = 1$) with $n = 1 < 3$,
  no $C^2$ observable produces a $C^2$ delay-coordinate embedding for any map $\varphi$, so the
  embedding locus in $\mathrm{Diff}^2(S^1) \times C^2(S^1, \mathbb{R})$ is empty and not dense.

## Main declarations

* `Dynamics.delayCoordinateMap`: the $n$-step delay-coordinate map
  $x \mapsto (i \mapsto g(\varphi^i(x)))$.
* `Dynamics.euclideanDelayCoordinateMap`: the $n$-step Euclidean delay-coordinate map into
  `EuclideanSpace ℝ (Fin n)`.
* `Dynamics.delayCoordinateContMDiffMap`, `Dynamics.euclideanDelayCoordinateContMDiffMap`: bundled
  $C^k$ delay-coordinate maps.
* `Dynamics.isSmoothEmbedding_euclideanDelayCoordinateMap_iff`: equivalence between
  `Manifold.IsSmoothEmbedding` for product and Euclidean targets.
* `Dynamics.takens_delayCoordinateMap_isOpen_and_dense_of_finrank_zero`: unconditional openness and
  density of the Takens embedding locus in dimension $0$ for $n \ge 1$, proved under standard
  Lean axioms.
* `Dynamics.not_isSmoothEmbedding_delayCoordinateMap_zero`: non-embeddability for $n = 0$ on any
  nontrivial domain.
* `Dynamics.not_isSmoothEmbedding_delayCoordinateMap_one_sphere`,
  `Dynamics.not_dense_takens_delayCoordinateMap_one_sphere`: total failure of $1$-step delay
  embeddings on the unit circle $S^1 \subset \mathbb{R}^2$, proved under standard Lean axioms.
-/

@[expose] public section

open Function Set Filter Topology
open scoped Manifold ContDiff TauCeti.ManifoldWeakWhitney TauCeti.DiffeomorphWeakWhitney

namespace Dynamics

section General

variable {M V : Type*}

/-- The $n$-step delay-coordinate map associated to a self-map $\varphi \colon M \to M$ and an
observable $g \colon M \to V$, sending $x \in M$ to $i \mapsto g(\varphi^i(x))$ for
$i \in \mathrm{Fin}\, n$. -/
def delayCoordinateMap (n : ℕ) (φ : M → M) (g : M → V) (x : M) : Fin n → V :=
  fun i ↦ g (φ^[i.1] x)

theorem delayCoordinateMap_def (n : ℕ) (φ : M → M) (g : M → V) :
    delayCoordinateMap n φ g = fun x i ↦ g (φ^[i.1] x) :=
  rfl

@[simp, grind =]
theorem delayCoordinateMap_apply (n : ℕ) (φ : M → M) (g : M → V) (x : M) (i : Fin n) :
    delayCoordinateMap n φ g x i = g (φ^[i.1] x) :=
  rfl

@[simp]
theorem delayCoordinateMap_zero (φ : M → M) (g : M → V) (x : M) :
    delayCoordinateMap 0 φ g x = Fin.elim0 := by
  ext i
  exact i.elim0

@[simp]
theorem delayCoordinateMap_succ_zero (n : ℕ) (φ : M → M) (g : M → V) (x : M) :
    delayCoordinateMap (n + 1) φ g x 0 = g x :=
  rfl

/-- Shift recurrence: advancing the state along $\varphi$ shifts the delay-coordinate window by one
index. -/
theorem delayCoordinateMap_map_castSucc (n : ℕ) (φ : M → M) (g : M → V) (x : M) (i : Fin n) :
    delayCoordinateMap (n + 1) φ g (φ x) i.castSucc = delayCoordinateMap (n + 1) φ g x i.succ := by
  simp only [delayCoordinateMap_apply, Fin.val_castSucc, Fin.val_succ, iterate_succ_apply]

/-- The $n$-step Euclidean delay-coordinate map into $\mathbb{R}^n$ equipped with its $L^2$
Euclidean norm structure, obtained by transporting `delayCoordinateMap` across
`EuclideanSpace.equiv`. -/
noncomputable def euclideanDelayCoordinateMap (n : ℕ) (φ : M → M) (g : M → ℝ) (x : M) :
    EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm (delayCoordinateMap n φ g x)

theorem euclideanDelayCoordinateMap_def (n : ℕ) (φ : M → M) (g : M → ℝ) :
    euclideanDelayCoordinateMap n φ g =
      fun x ↦ (EuclideanSpace.equiv (Fin n) ℝ).symm (delayCoordinateMap n φ g x) :=
  rfl

@[simp, grind =]
theorem euclideanDelayCoordinateMap_apply (n : ℕ) (φ : M → M) (g : M → ℝ) (x : M) (i : Fin n) :
    euclideanDelayCoordinateMap n φ g x i = g (φ^[i.1] x) :=
  rfl

@[simp]
theorem equiv_comp_euclideanDelayCoordinateMap (n : ℕ) (φ : M → M) (g : M → ℝ) :
    ⇑(EuclideanSpace.equiv (Fin n) ℝ) ∘ euclideanDelayCoordinateMap n φ g =
      delayCoordinateMap n φ g := by
  ext x i
  simp [euclideanDelayCoordinateMap_def]

@[simp]
theorem equiv_symm_comp_delayCoordinateMap (n : ℕ) (φ : M → M) (g : M → ℝ) :
    ⇑(EuclideanSpace.equiv (Fin n) ℝ).symm ∘ delayCoordinateMap n φ g =
      euclideanDelayCoordinateMap n φ g :=
  rfl

theorem injective_euclideanDelayCoordinateMap_iff {n : ℕ} {φ : M → M} {g : M → ℝ} :
    Injective (euclideanDelayCoordinateMap n φ g) ↔ Injective (delayCoordinateMap n φ g) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm.injective.of_comp_iff (delayCoordinateMap n φ g)

/-- On any nontrivial domain, the $0$-step delay-coordinate map is not injective. -/
theorem not_injective_delayCoordinateMap_zero [Nontrivial M] (φ : M → M) (g : M → V) :
    ¬ Injective (delayCoordinateMap 0 φ g) := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne M
  intro hinj
  exact hxy (hinj (Subsingleton.elim _ _))

end General

section TopologyAndSmoothness

variable {M V : Type*} [TopologicalSpace M]

theorem continuous_delayCoordinateMap [TopologicalSpace V] {n : ℕ} {φ : M → M} {g : M → V}
    (hφ : Continuous φ) (hg : Continuous g) :
    Continuous (delayCoordinateMap n φ g) :=
  continuous_pi fun i ↦ hg.comp (hφ.iterate i.1)

theorem continuous_euclideanDelayCoordinateMap {n : ℕ} {φ : M → M} {g : M → ℝ}
    (hφ : Continuous φ) (hg : Continuous g) :
    Continuous (euclideanDelayCoordinateMap n φ g) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp (continuous_delayCoordinateMap hφ hg)

/-- On any nontrivial topological space, the $0$-step delay-coordinate map is not a topological
embedding. -/
theorem not_isEmbedding_delayCoordinateMap_zero [Nontrivial M] [TopologicalSpace V]
    (φ : M → M) (g : M → V) :
    ¬ IsEmbedding (delayCoordinateMap 0 φ g) :=
  fun hemb ↦ not_injective_delayCoordinateMap_zero φ g hemb.injective

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  [ChartedSpace H M]

/-- On any nontrivial charted space, the $0$-step delay-coordinate map is not a smooth embedding. -/
theorem not_isSmoothEmbedding_delayCoordinateMap_zero [Nontrivial M]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] (k : ℕ∞ω) (φ : M → M) (g : M → V) :
    ¬ Manifold.IsSmoothEmbedding I 𝓘(𝕜, Fin 0 → V) k (delayCoordinateMap 0 φ g) :=
  fun hemb ↦ not_isEmbedding_delayCoordinateMap_zero φ g hemb.isEmbedding

private theorem contMDiff_iterate {k : ℕ∞ω} {φ : M → M} (hφ : ContMDiff I I k φ) :
    ∀ m : ℕ, ContMDiff I I k (φ^[m])
  | 0 => contMDiff_id
  | m + 1 => (contMDiff_iterate hφ m).comp hφ

theorem contMDiff_delayCoordinateMap [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    {k : ℕ∞ω} {n : ℕ} {φ : M → M} {g : M → V}
    (hφ : ContMDiff I I k φ) (hg : ContMDiff I 𝓘(𝕜, V) k g) :
    ContMDiff I 𝓘(𝕜, Fin n → V) k (delayCoordinateMap n φ g) :=
  contMDiff_pi_module_iff.mpr fun i ↦ hg.comp (contMDiff_iterate hφ i.1)

/-- Bundled $C^k$ delay-coordinate map associated to bundled $C^k$ dynamics and observable. -/
def delayCoordinateContMDiffMap [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    (n : ℕ) {k : ℕ∞ω} (φ : C^k⟮I, M; I, M⟯) (g : C^k⟮I, M; 𝓘(𝕜, V), V⟯) :
    C^k⟮I, M; 𝓘(𝕜, Fin n → V), Fin n → V⟯ :=
  ⟨delayCoordinateMap n φ g, contMDiff_delayCoordinateMap φ.contMDiff g.contMDiff⟩

@[simp]
theorem coe_delayCoordinateContMDiffMap [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    (n : ℕ) {k : ℕ∞ω} (φ : C^k⟮I, M; I, M⟯) (g : C^k⟮I, M; 𝓘(𝕜, V), V⟯) :
    ⇑(delayCoordinateContMDiffMap n φ g) = delayCoordinateMap n φ g :=
  rfl

@[simp]
theorem delayCoordinateContMDiffMap_apply [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    (n : ℕ) {k : ℕ∞ω} (φ : C^k⟮I, M; I, M⟯) (g : C^k⟮I, M; 𝓘(𝕜, V), V⟯) (x : M) :
    delayCoordinateContMDiffMap n φ g x = delayCoordinateMap n φ g x :=
  rfl

end TopologyAndSmoothness

section RealSmoothness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

theorem contMDiff_euclideanDelayCoordinateMap {k : ℕ∞ω} {n : ℕ} {φ : M → M} {g : M → ℝ}
    (hφ : ContMDiff I I k φ) (hg : ContMDiff I 𝓘(ℝ, ℝ) k g) :
    ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) k (euclideanDelayCoordinateMap n φ g) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm.contDiff.contMDiff.comp
    (contMDiff_delayCoordinateMap hφ hg)

/-- Bundled $C^k$ Euclidean delay-coordinate map. -/
noncomputable def euclideanDelayCoordinateContMDiffMap
    (n : ℕ) {k : ℕ∞ω} (φ : C^k⟮I, M; I, M⟯) (g : C^k⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) :
    C^k⟮I, M; 𝓘(ℝ, EuclideanSpace ℝ (Fin n)), EuclideanSpace ℝ (Fin n)⟯ :=
  ⟨euclideanDelayCoordinateMap n φ g,
    contMDiff_euclideanDelayCoordinateMap φ.contMDiff g.contMDiff⟩

@[simp]
theorem coe_euclideanDelayCoordinateContMDiffMap
    (n : ℕ) {k : ℕ∞ω} (φ : C^k⟮I, M; I, M⟯) (g : C^k⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) :
    ⇑(euclideanDelayCoordinateContMDiffMap n φ g) = euclideanDelayCoordinateMap n φ g :=
  rfl

@[simp]
theorem euclideanDelayCoordinateContMDiffMap_apply
    (n : ℕ) {k : ℕ∞ω} (φ : C^k⟮I, M; I, M⟯) (g : C^k⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) (x : M) :
    euclideanDelayCoordinateContMDiffMap n φ g x = euclideanDelayCoordinateMap n φ g x :=
  rfl

/-- Equivalence between `Manifold.IsSmoothEmbedding` for `delayCoordinateMap` into `Fin n → ℝ` and
`euclideanDelayCoordinateMap` into `EuclideanSpace ℝ (Fin n)`. -/
theorem isSmoothEmbedding_euclideanDelayCoordinateMap_iff [I.Boundaryless] {k : ℕ∞ω}
    [IsManifold I k M] (hk : 1 ≤ k) {n : ℕ} {φ : M → M} {g : M → ℝ} :
    Manifold.IsSmoothEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) k
        (euclideanDelayCoordinateMap n φ g) ↔
      Manifold.IsSmoothEmbedding I 𝓘(ℝ, Fin n → ℝ) k (delayCoordinateMap n φ g) := by
  let e : (Fin n → ℝ) ≃ₘ^k⟮𝓘(ℝ, Fin n → ℝ), 𝓘(ℝ, EuclideanSpace ℝ (Fin n))⟯
      EuclideanSpace ℝ (Fin n) :=
    { toEquiv := (EuclideanSpace.equiv (Fin n) ℝ).symm.toLinearEquiv.toEquiv
      contMDiff_toFun := (EuclideanSpace.equiv (Fin n) ℝ).symm.contDiff.contMDiff
      contMDiff_invFun := (EuclideanSpace.equiv (Fin n) ℝ).contDiff.contMDiff }
  have he_symm : ⇑e.symm = ⇑(EuclideanSpace.equiv (Fin n) ℝ) := rfl
  constructor
  · intro h
    have h' : Manifold.IsSmoothEmbedding I 𝓘(ℝ, Fin n → ℝ) k
        (⇑e.symm ∘ euclideanDelayCoordinateMap n φ g) :=
      Diffeomorph.isSmoothEmbedding_comp (K := 𝓘(ℝ, Fin n → ℝ)) e.symm hk h
    rwa [he_symm, equiv_comp_euclideanDelayCoordinateMap] at h'
  · intro h
    exact Diffeomorph.isSmoothEmbedding_comp (K := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) e hk h

end RealSmoothness

/-! ### Unconditional base case: zero-dimensional compact manifolds -/

section ZeroDim

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M]

omit [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] in
private theorem discreteTopology_of_finrank_zero (hdim : Module.finrank ℝ E = 0) :
    DiscreteTopology M := by
  have : Subsingleton E := Module.finrank_zero_iff.mp hdim
  have : DiscreteTopology E := Subsingleton.discreteTopology
  exact ChartedSpace.discreteTopology E M

private theorem isSmoothEmbedding_iff_injective_of_finrank_zero
    (hdim : Module.finrank ℝ E = 0) {n : ℕ} {f : M → Fin n → ℝ} :
    Manifold.IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, Fin n → ℝ) 2 f ↔ Injective f := by
  have : Subsingleton E := Module.finrank_zero_iff.mp hdim
  have hdisc : DiscreteTopology M := discreteTopology_of_finrank_zero hdim
  refine ⟨fun h ↦ h.isEmbedding.injective, fun hinj ↦ ?_⟩
  have hf_smooth : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Fin n → ℝ) 2 f := contMDiff_of_discreteTopology
  have himm : Manifold.IsImmersion 𝓘(ℝ, E) 𝓘(ℝ, Fin n → ℝ) 2 f := by
    refine hf_smooth.isImmersion_of_injective_mfderiv (by norm_num) fun x u v _ ↦ ?_
    exact (tangentSpaceCastModel 𝓘(ℝ, E) x).injective (Subsingleton.elim _ _)
  exact ⟨himm, (continuous_of_discreteTopology.isClosedEmbedding hinj).isEmbedding⟩

omit [FiniteDimensional ℝ E] in
private theorem continuous_iterate_eval_of_discrete [DiscreteTopology M] (x : M) :
    ∀ i : ℕ, Continuous (fun φ : M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M ↦ (φ : M → M)^[i] x)
  | 0 => continuous_const
  | i + 1 => by
    rw [continuous_iff_continuousAt]
    intro φ₀
    let y₀ := (φ₀ : M → M)^[i] x
    have hopen : IsOpen {φ : M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M | (φ : M → M)^[i] x = y₀} :=
      (isOpen_discrete {y₀}).preimage (continuous_iterate_eval_of_discrete x i)
    have hev : (fun φ : M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M ↦ (φ : M → M)^[i + 1] x) =ᶠ[𝓝 φ₀]
        fun φ ↦ φ y₀ := by
      filter_upwards [hopen.mem_nhds rfl] with φ (hφ : (φ : M → M)^[i] x = y₀)
      simp only [iterate_succ_apply', hφ]
    exact ((Diffeomorph.continuous_eval_const y₀).continuousAt).congr_of_eventuallyEq hev

/-- **Zero-Dimensional Takens Genericity** (proved unconditionally under standard Lean axioms):
on any compact smooth manifold $M$ modelled on a $0$-dimensional real normed space $E$,
for every delay length $n \ge 1$ (matching $n \ge 2 \cdot 0 + 1$), the locus of pairs
$(\varphi, g) \in \mathrm{Diff}^2(M) \times C^2(M, \mathbb{R})$ for which `delayCoordinateMap` is a
$C^2$ smooth embedding is open and dense in the product Whitney $C^2$ topology. -/
theorem takens_delayCoordinateMap_isOpen_and_dense_of_finrank_zero
    (hdim : Module.finrank ℝ E = 0) {n : ℕ} (hn : 1 ≤ n) :
    IsOpen {p : (M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) × C^2⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ |
        Manifold.IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, Fin n → ℝ) 2
          (delayCoordinateMap n p.1 p.2)} ∧
      Dense {p : (M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) × C^2⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ |
        Manifold.IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, Fin n → ℝ) 2
          (delayCoordinateMap n p.1 p.2)} := by
  classical
  have : Subsingleton E := Module.finrank_zero_iff.mp hdim
  have hdisc : DiscreteTopology M := discreteTopology_of_finrank_zero hdim
  have hfin : Finite M := finite_of_compact_of_discrete
  cases nonempty_fintype M
  set S : Set ((M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) × C^2⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :=
    {p | Manifold.IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, Fin n → ℝ) 2
      (delayCoordinateMap n p.1 p.2)}
  have hS_eq : S = {p | Injective (delayCoordinateMap n p.1 p.2)} := by
    ext p
    exact isSmoothEmbedding_iff_injective_of_finrank_zero hdim
  have hcoord_cont : ∀ (x : M) (i : Fin n),
      Continuous (fun p : (M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) × C^2⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ ↦
        delayCoordinateMap n p.1 p.2 x i) := by
    intro x i
    rw [continuous_iff_continuousAt]
    intro p₀
    let y₀ := (p₀.1 : M → M)^[i.1] x
    have hiter : Continuous (fun p : (M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) × C^2⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ ↦
        (p.1 : M → M)^[i.1] x) :=
      (continuous_iterate_eval_of_discrete x i.1).comp continuous_fst
    have hopen : IsOpen {p : (M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) × C^2⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ |
        (p.1 : M → M)^[i.1] x = y₀} :=
      (isOpen_discrete {y₀}).preimage hiter
    have hev : (fun p : (M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) × C^2⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ ↦
        delayCoordinateMap n p.1 p.2 x i) =ᶠ[𝓝 p₀]
        ((fun f : C^2⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ ↦ f y₀) ∘ Prod.snd) := by
      filter_upwards [hopen.mem_nhds rfl] with p (hp : (p.1 : M → M)^[i.1] x = y₀)
      simp only [delayCoordinateMap_apply, hp, Function.comp_apply]
    exact (((ContMDiffMap.continuous_eval_const_manifoldWeakWhitney y₀).comp
      continuous_snd).continuousAt).congr_of_eventuallyEq hev
  have heval_cont : ∀ x : M,
      Continuous (fun p : (M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) × C^2⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ ↦
        delayCoordinateMap n p.1 p.2 x) :=
    fun x ↦ continuous_pi fun i ↦ hcoord_cont x i
  constructor
  · rw [hS_eq]
    have hinj_eq : {p : (M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) × C^2⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ |
        Injective (delayCoordinateMap n p.1 p.2)} =
        ⋂ q : M × M, {p | q.1 ≠ q.2 →
          delayCoordinateMap n p.1 p.2 q.1 ≠ delayCoordinateMap n p.1 p.2 q.2} := by
      ext p
      simp only [Set.mem_ofPred_eq, mem_iInter, Prod.forall, Injective]
      constructor
      · intro hp x y hxy hval
        exact hxy (hp hval)
      · intro hp x y hval
        by_contra hxy
        exact hp x y hxy hval
    rw [hinj_eq]
    refine isOpen_iInter_of_finite fun q ↦ ?_
    by_cases hq : q.1 = q.2
    · simp [hq]
    · simp only [hq, Ne, not_false_eq_true, forall_true_left]
      exact isOpen_ne_fun (heval_cont q.1) (heval_cont q.2)
  · rw [dense_iff_closure_eq, eq_univ_iff_forall]
    rintro ⟨φ, g⟩
    rw [mem_closure_iff_nhds]
    intro U hU
    obtain ⟨U₁, U₂, hU₁, hφU₁, hU₂, hgU₂, hprod⟩ := mem_nhds_prod_iff'.mp hU
    let σ : M ≃ Fin (Fintype.card M) := Fintype.equivFin M
    let hfun : M → ℝ := fun x ↦ (σ x : ℝ)
    have hh_inj : Injective hfun := fun x y hxy ↦ σ.injective (Fin.ext (Nat.cast_injective hxy))
    have hh_smooth : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 hfun := contMDiff_of_discreteTopology
    let G : C^2⟮𝓘(ℝ, ℝ).prod 𝓘(ℝ, E), ℝ × M; 𝓘(ℝ, ℝ), ℝ⟯ :=
      ⟨fun z ↦ g z.2 + z.1 * hfun z.2,
        (g.contMDiff.comp contMDiff_snd).add (contMDiff_fst.mul (hh_smooth.comp contMDiff_snd))⟩
    let fam : ℝ → C^2⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := ContMDiffMap.manifoldWeakWhitneyCurry G
    have hfam_apply : ∀ (t : ℝ) (x : M), fam t x = g x + t * hfun x :=
      fun t x ↦ ContMDiffMap.manifoldWeakWhitneyCurry_apply G t x
    have hfam_zero : fam 0 = g := by
      ext x
      simp [hfam_apply]
    have hfam_cont : Continuous fam := (ContMDiffMap.manifoldWeakWhitneyCurry G).continuous
    have hev_nhds : ∀ᶠ t : ℝ in 𝓝 0, fam t ∈ U₂ :=
      hfam_cont.continuousAt.preimage_mem_nhds (hfam_zero.symm ▸ hU₂.mem_nhds hgU₂)
    let bad : Finset ℝ := insert 0 (Finset.univ.image fun q : M × M ↦
      -(g q.1 - g q.2) / (hfun q.1 - hfun q.2))
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hev_nhds
    have hIoo_sub : Set.Ioo (0 : ℝ) δ ⊆ Metric.ball (0 : ℝ) δ := fun t ht ↦ by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]
      exact ht.2
    have hnot_sub : ¬ Set.Ioo (0 : ℝ) δ ⊆ (bad : Set ℝ) := by
      intro hsub
      exact ((Set.Ioo_infinite hδ).mono hsub) bad.finite_toSet
    obtain ⟨t, ht_Ioo, ht_not_bad⟩ := Set.not_subset.mp hnot_sub
    refine ⟨(φ, fam t), hprod ⟨hφU₁, hball (hIoo_sub ht_Ioo)⟩, ?_⟩
    rw [hS_eq, Set.mem_ofPred_eq]
    intro x y hxy_eq
    by_contra hxy_ne
    have h0 : fam t x = fam t y := by
      simpa only [delayCoordinateMap_apply, iterate_zero_apply] using congr_fun hxy_eq ⟨0, hn⟩
    rw [hfam_apply, hfam_apply] at h0
    have hdiff_ne : hfun x - hfun y ≠ 0 := sub_ne_zero.mpr (hh_inj.ne hxy_ne)
    have ht_eq : t = -(g x - g y) / (hfun x - hfun y) := by
      apply eq_div_of_mul_eq hdiff_ne
      linarith
    apply ht_not_bad
    rw [Finset.mem_coe, Finset.mem_insert]
    right
    exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_univ _, ht_eq.symm⟩

end ZeroDim

/-! ### Dimension-bound sharpness counterexample on the unit circle -/

section CircleSharpness

private theorem unitVec_mem_sphere :
    WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two]

/-- **Dimension-Bound Sharpness on the Circle** (proved under standard Lean axioms):
on the $1$-dimensional unit circle $S^1 \subset \mathbb{R}^2$, for $n = 1 < 2 \cdot 1 + 1 = 3$, no
self-map $\varphi \colon S^1 \to S^1$ and no $C^2$ observable $g \in C^2(S^1, \mathbb{R})$ yield a
$C^2$ smooth delay-coordinate embedding into $\mathbb{R}^1$. -/
theorem not_isSmoothEmbedding_delayCoordinateMap_one_sphere
    (φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (g : C^2⟮𝓡 1, Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1; 𝓘(ℝ, ℝ), ℝ⟯) :
    ¬ Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Fin 1 → ℝ) 2 (delayCoordinateMap 1 φ g) := by
  intro hemb
  let x_base : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨_, unitVec_mem_sphere⟩
  obtain ⟨x₀, _, hx₀_max⟩ := isCompact_univ.exists_isMaxOn ⟨x_base, mem_univ _⟩
    g.contMDiff.continuous.continuousOn
  have hinj : Injective (mfderiv (𝓡 1) 𝓘(ℝ, Fin 1 → ℝ) (delayCoordinateMap 1 φ g) x₀) :=
    hemb.isImmersion.mfderiv_injective (by norm_num) x₀
  let ev₀ : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have hev_comp : ⇑ev₀ ∘ delayCoordinateMap 1 φ g = ⇑g := by
    ext x
    simp [ev₀]
  have hmdiff : MDifferentiableAt (𝓡 1) 𝓘(ℝ, Fin 1 → ℝ) (delayCoordinateMap 1 φ g) x₀ :=
    hemb.contMDiff.mdifferentiableAt (by norm_num)
  have hcomp_deriv : ∀ v, mfderiv (𝓡 1) 𝓘(ℝ, ℝ) (⇑g) x₀ v =
      ev₀ (mfderiv (𝓡 1) 𝓘(ℝ, Fin 1 → ℝ) (delayCoordinateMap 1 φ g) x₀ v) := by
    intro v
    have h1 : HasMFDerivAt (𝓡 1) 𝓘(ℝ, ℝ) (⇑ev₀ ∘ delayCoordinateMap 1 φ g) x₀
        (ev₀.comp (mfderiv (𝓡 1) 𝓘(ℝ, Fin 1 → ℝ) (delayCoordinateMap 1 φ g) x₀)) :=
      ev₀.hasMFDerivAt.comp x₀ hmdiff.hasMFDerivAt
    have h2 : HasMFDerivAt (𝓡 1) 𝓘(ℝ, ℝ) (⇑g) x₀
        (ev₀.comp (mfderiv (𝓡 1) 𝓘(ℝ, Fin 1 → ℝ) (delayCoordinateMap 1 φ g) x₀)) := by
      convert! h1
    exact congr_fun (congr_arg DFunLike.coe h2.mfderiv) v
  have hinj_g : Injective (mfderiv (𝓡 1) 𝓘(ℝ, ℝ) (⇑g) x₀) := by
    have hev_inj : Injective ev₀ := fun u v huv ↦ by
      ext i
      fin_cases i
      exact huv
    intro u v huv
    apply hinj
    apply hev_inj
    rw [← hcomp_deriv u, ← hcomp_deriv v, huv]
  have hloc_max : IsLocalMax (writtenInExtChartAt (𝓡 1) 𝓘(ℝ, ℝ) x₀ g)
      (extChartAt (𝓡 1) x₀ x₀) := by
    filter_upwards [extChartAt_target_mem_nhds x₀] with u _
    simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_model_space_eq_id,
      PartialEquiv.refl_coe, id_eq, extChartAt_to_inv]
    exact hx₀_max (mem_univ _)
  have hfderiv_zero : fderiv ℝ (writtenInExtChartAt (𝓡 1) 𝓘(ℝ, ℝ) x₀ g)
      (extChartAt (𝓡 1) x₀ x₀) = 0 :=
    hloc_max.fderiv_eq_zero
  have hmfderiv_zero : mfderiv (𝓡 1) 𝓘(ℝ, ℝ) (⇑g) x₀ = 0 := by
    rw [(g.contMDiff.mdifferentiableAt (by norm_num)).mfderiv_abuse,
      (𝓡 1).range_eq_univ, fderivWithin_univ]
    exact hfderiv_zero
  let v₁ : TangentSpace (𝓡 1) x₀ :=
    (tangentSpaceCastModel (𝓡 1) x₀).symm (WithLp.toLp 2 (![1] : Fin 1 → ℝ))
  have hv₁_ne : v₁ ≠ 0 := by
    intro hv0
    have h1 : WithLp.toLp 2 (![1] : Fin 1 → ℝ) = 0 := by
      simpa [v₁] using congr_arg (tangentSpaceCastModel (𝓡 1) x₀) hv0
    have h2 : ((WithLp.toLp 2 (![1] : Fin 1 → ℝ) : EuclideanSpace ℝ (Fin 1)) 0) = 0 := by
      rw [h1]
      rfl
    norm_num at h2
  apply hv₁_ne
  apply hinj_g
  rw [hmfderiv_zero]
  simp

/-- **Failure of Takens Density on the Circle for $n = 1$** (proved under standard Lean axioms):
in $\mathrm{Diff}^2(S^1) \times C^2(S^1, \mathbb{R})$ equipped with the product Whitney $C^2$
topology, the $1$-step delay-coordinate smooth-embedding locus is not dense. -/
theorem not_dense_takens_delayCoordinateMap_one_sphere :
    ¬ Dense {p : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₘ^2⟮𝓡 1, 𝓡 1⟯
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ×
        C^2⟮𝓡 1, Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1; 𝓘(ℝ, ℝ), ℝ⟯ |
      Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Fin 1 → ℝ) 2
        (delayCoordinateMap 1 p.1 p.2)} := by
  intro hdense
  have hemp : {p : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₘ^2⟮𝓡 1, 𝓡 1⟯
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ×
        C^2⟮𝓡 1, Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1; 𝓘(ℝ, ℝ), ℝ⟯ |
      Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Fin 1 → ℝ) 2
        (delayCoordinateMap 1 p.1 p.2)} = ∅ := by
    ext p
    simp [not_isSmoothEmbedding_delayCoordinateMap_one_sphere p.1 p.2]
  rw [hemp] at hdense
  let p₀ : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₘ^2⟮𝓡 1, 𝓡 1⟯
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ×
      C^2⟮𝓡 1, Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1; 𝓘(ℝ, ℝ), ℝ⟯ :=
    (Diffeomorph.refl (𝓡 1) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) 2,
      ContMDiffMap.const 0)
  have hp₀ : p₀ ∈ closure (∅ : Set _) := hdense p₀
  simp at hp₀

end CircleSharpness

end Dynamics

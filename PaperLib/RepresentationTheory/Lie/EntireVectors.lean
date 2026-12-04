/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic

import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Orbit Maps and Continuous, Analytic, Entire, and Strongly Entire Vectors

This module develops the functional-analytic representation theory of topological groups and
real Lie algebras on topological and locally convex $\mathbb{C}$-vector spaces, proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* Group representation orbit maps ($\pi_v(g) = \pi(g)v$), continuous vectors $C^0(\pi)$,
  $G$-invariance of $C^0(\pi)$, strongly continuous representations, and continuous representative
  (matrix-coefficient) functions $\pi_{v, \varphi}(g) = \varphi(\pi(g)v)$.
* Continuous real Lie algebra representations ($\varrho : \mathfrak{g} \to \mathrm{End}_L(V)$),
  iterated operator powers $\varrho(\xi)^k$, and ordered word operators
  $\varrho(b_{\alpha_{k-1}}) \cdots \varrho(b_{\alpha_0})$.
* One-variable ray Taylor majorants, analytic vectors $C^\omega(\varrho)$, and entire vectors
  $\underline{\mathcal{E}}(\varrho)$, together with $\underline{\mathcal{E}}(\varrho) \subseteq
  C^\omega(\varrho)$ and submodule closure.
* Multi-index word majorants, strongly entire vectors $\mathcal{E}(\varrho)$, the sharp
  change-of-basis estimate, basis-independence of $\mathcal{E}(\varrho)$, and the inclusion
  $\mathcal{E}(\varrho) \subseteq \underline{\mathcal{E}}(\varrho)$.

## Main definitions

* `LieRepresentation.orbitMap`, `LieRepresentation.repMatrixCoeff`: orbit maps and scalar
  representative functions of a representation $\pi : G \to \mathrm{GL}(V)$.
* `LieRepresentation.IsContinuousVector`, `LieRepresentation.IsStronglyContinuousRep`,
  `LieRepresentation.continuousVectorSubmodule`: continuous vectors $C^0(\pi)$ and strong
  continuity of $\pi$.
* `LieRepresentation.ContLieRep`, `LieRepresentation.ContLieRep.zero`,
  `LieRepresentation.ContLieRep.iterApply`, `LieRepresentation.ContLieRep.wordApply`: continuous
  real Lie algebra representations, iterated operator powers, and ordered word operators.
* `LieRepresentation.HasRayMajorant`, `LieRepresentation.IsAnalyticVectorForSeminorms`,
  `LieRepresentation.IsEntireVectorForSeminorms`, `LieRepresentation.entireVectorSubmodule`:
  ray Taylor majorants, analytic vectors $C^\omega(\varrho)$, and entire vectors
  $\underline{\mathcal{E}}(\varrho)$.
* `LieRepresentation.rawWordSum`, `LieRepresentation.wordMajorantTerm`,
  `LieRepresentation.IsStronglyEntireForBasis`, `LieRepresentation.stronglyEntireSeminormVal`,
  `LieRepresentation.stronglyEntireSubmodule`: multi-index word majorants and strongly entire
  vectors $\mathcal{E}(\varrho)$.

## Main results

* `LieRepresentation.IsContinuousVector.apply_group`,
  `LieRepresentation.IsContinuousVector.continuous_repMatrixCoeff`: $G$-invariance of $C^0(\pi)$
  and continuity of representative functions for continuous vectors.
* `LieRepresentation.IsEntireVectorForSeminorms.isAnalyticVector`: every entire vector is analytic
  ($\underline{\mathcal{E}}(\varrho) \subseteq C^\omega(\varrho)$).
* `LieRepresentation.rawWordSum_change_of_basis_le`,
  `LieRepresentation.wordMajorantTerm_change_of_basis_le`: sharp $(M n)^k$ change-of-basis
  estimates for word sums and factorial-weighted majorants.
* `LieRepresentation.IsStronglyEntireForBasis.of_linearCombination`,
  `LieRepresentation.IsStronglyEntireForBasis.isEntireVector`: basis-independence of strongly
  entire vectors and the inclusion
  $\mathcal{E}(\varrho) \subseteq \underline{\mathcal{E}}(\varrho)$.

## References

* [N. Bourbaki, *Topological Vector Spaces. Chapters 1–5*][bourbaki1987] (1987), Springer-Verlag,
  Berlin, Chapters I–II, doi:10.1007/978-3-642-61715-7, ISBN 3-540-13627-4, MR910295.
* [N. Bourbaki, *Lie Groups and Lie Algebras. Chapters 1–3*][bourbaki1975] (1998),
  Springer-Verlag, Berlin, Chapter I, ISBN 3-540-64242-0, MR1728312.
* [W. Rudin, *Functional Analysis*][rudin1991] (1991), 2nd ed., McGraw-Hill, New York,
  ISBN 0-07-054236-8, Zbl 0867.46001.

## Tags

Lie representation, orbit map, continuous vector, analytic vector, entire vector, strongly entire
vector
-/

public section

open Filter Set Topology

namespace LieRepresentation

/-! ### 1. Group representations, orbit maps, continuous vectors, and representative functions -/

section GroupRepresentations

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]

/-- Orbit map $\pi_v : G \to V$, $g \mapsto \pi(g)v$, of a vector $v \in V$ under a representation
$\pi : G \to \mathrm{GL}(V)$ by invertible continuous $\mathbb{C}$-linear operators. -/
@[expose] def orbitMap (π : G →* (V →L[ℂ] V)ˣ) (v : V) (g : G) : V :=
  (π g : V →L[ℂ] V) v

/-- Definitional formula for `LieRepresentation.orbitMap`. -/
theorem orbitMap_def (π : G →* (V →L[ℂ] V)ˣ) (v : V) (g : G) :
    orbitMap π v g = (π g : V →L[ℂ] V) v :=
  rfl

/-- Evaluating the orbit map at the identity element `1` returns `v`. -/
@[simp]
theorem orbitMap_one (π : G →* (V →L[ℂ] V)ˣ) (v : V) :
    orbitMap π v 1 = v := by
  simp [orbitMap]

/-- Equivariance of the orbit map under group multiplication. -/
theorem orbitMap_mul (π : G →* (V →L[ℂ] V)ˣ) (v : V) (g h : G) :
    orbitMap π v (g * h) = (π g : V →L[ℂ] V) (orbitMap π v h) := by
  simp [orbitMap, map_mul, Units.val_mul]

/-- The orbit map of the zero vector is identically zero. -/
@[simp]
theorem orbitMap_zero (π : G →* (V →L[ℂ] V)ˣ) (g : G) :
    orbitMap π 0 g = 0 := by
  simp [orbitMap]

/-- Additivity of the orbit map in the vector argument. -/
theorem orbitMap_add (π : G →* (V →L[ℂ] V)ˣ) (u v : V) (g : G) :
    orbitMap π (u + v) g = orbitMap π u g + orbitMap π v g := by
  simp [orbitMap]

/-- Complex scalar homogeneity of the orbit map in the vector argument. -/
theorem orbitMap_smul (π : G →* (V →L[ℂ] V)ˣ) (c : ℂ) (v : V) (g : G) :
    orbitMap π (c • v) g = c • orbitMap π v g := by
  simp [orbitMap]

/-- Representative (matrix coefficient) function $\pi_{v, \varphi} : G \to \mathbb{C}$,
$g \mapsto \varphi(\pi(g)v)$, attached to $v \in V$ and $\varphi \in V'$. -/
@[expose] def repMatrixCoeff (π : G →* (V →L[ℂ] V)ˣ) (v : V) (φ : StrongDual ℂ V) (g : G) : ℂ :=
  φ (orbitMap π v g)

/-- Definitional formula for `LieRepresentation.repMatrixCoeff`. -/
theorem repMatrixCoeff_def (π : G →* (V →L[ℂ] V)ˣ) (v : V) (φ : StrongDual ℂ V) (g : G) :
    repMatrixCoeff π v φ g = φ (orbitMap π v g) :=
  rfl

/-- Evaluating a representative function at the identity element `1` gives `φ v`. -/
@[simp]
theorem repMatrixCoeff_one (π : G →* (V →L[ℂ] V)ˣ) (v : V) (φ : StrongDual ℂ V) :
    repMatrixCoeff π v φ 1 = φ v := by
  simp [repMatrixCoeff]

variable [TopologicalSpace G]

/-- A vector $v \in V$ is a continuous vector for $\pi$ if its orbit map $\pi_v : G \to V$ is
continuous. -/
@[expose] def IsContinuousVector (π : G →* (V →L[ℂ] V)ˣ) (v : V) : Prop :=
  Continuous (orbitMap π v)

/-- Definitional formula for `LieRepresentation.IsContinuousVector`. -/
theorem isContinuousVector_def (π : G →* (V →L[ℂ] V)ˣ) (v : V) :
    IsContinuousVector π v = Continuous (orbitMap π v) :=
  rfl

/-- A representation $\pi : G \to \mathrm{GL}(V)$ is strongly continuous if every vector $v \in V$
has a continuous orbit map. -/
@[expose] def IsStronglyContinuousRep (π : G →* (V →L[ℂ] V)ˣ) : Prop :=
  ∀ v : V, IsContinuousVector π v

/-- Definitional formula for `LieRepresentation.IsStronglyContinuousRep`. -/
theorem isStronglyContinuousRep_def (π : G →* (V →L[ℂ] V)ˣ) :
    IsStronglyContinuousRep π = ∀ v : V, IsContinuousVector π v :=
  rfl

/-- The zero vector is always a continuous vector. -/
theorem isContinuousVector_zero (π : G →* (V →L[ℂ] V)ˣ) :
    IsContinuousVector π 0 := by
  have heq : orbitMap π (0 : V) = fun _ : G ↦ (0 : V) := by
    ext g
    exact orbitMap_zero π g
  rw [IsContinuousVector, heq]
  exact continuous_const

/-- Sums of continuous vectors are continuous vectors when addition on `V` is continuous. -/
theorem IsContinuousVector.add [ContinuousAdd V] {π : G →* (V →L[ℂ] V)ˣ} {u v : V}
    (hu : IsContinuousVector π u) (hv : IsContinuousVector π v) :
    IsContinuousVector π (u + v) := by
  have heq : orbitMap π (u + v) = fun g ↦ orbitMap π u g + orbitMap π v g := by
    ext g
    exact orbitMap_add π u v g
  rw [IsContinuousVector, heq]
  exact Continuous.add hu hv

/-- Scalar multiples of a continuous vector are continuous vectors. -/
theorem IsContinuousVector.smul [ContinuousConstSMul ℂ V] {π : G →* (V →L[ℂ] V)ˣ}
    (c : ℂ) {v : V} (hv : IsContinuousVector π v) :
    IsContinuousVector π (c • v) := by
  have heq : orbitMap π (c • v) = fun g ↦ c • orbitMap π v g := by
    ext g
    exact orbitMap_smul π c v g
  rw [IsContinuousVector, heq]
  exact hv.const_smul c

/-- $G$-invariance of continuous vectors: if $G$ has continuous multiplication and $v$ is a
continuous vector for $\pi$, then $\pi(h)v$ is also a continuous vector for every $h \in G$. -/
theorem IsContinuousVector.apply_group [ContinuousMul G] {π : G →* (V →L[ℂ] V)ˣ}
    {v : V} (hv : IsContinuousVector π v) (h : G) :
    IsContinuousVector π ((π h : V →L[ℂ] V) v) := by
  have heq : orbitMap π ((π h : V →L[ℂ] V) v) = fun g : G ↦ orbitMap π v (g * h) := by
    ext g
    exact (orbitMap_mul π v g h).symm
  rw [IsContinuousVector, heq]
  exact hv.comp (continuous_id.mul continuous_const)

/-- Every representative function $\pi_{v, \varphi}$ of a continuous vector $v$ is continuous on
$G$. -/
theorem IsContinuousVector.continuous_repMatrixCoeff {π : G →* (V →L[ℂ] V)ˣ}
    {v : V} (hv : IsContinuousVector π v) (φ : StrongDual ℂ V) :
    Continuous (repMatrixCoeff π v φ) :=
  φ.continuous.comp hv

/-- The $\mathbb{C}$-submodule $C^0(\pi) \subseteq V$ of continuous vectors of $\pi$. -/
@[expose] def continuousVectorSubmodule [ContinuousAdd V] [ContinuousConstSMul ℂ V]
    (π : G →* (V →L[ℂ] V)ˣ) : Submodule ℂ V where
  carrier := {v : V | IsContinuousVector π v}
  zero_mem' := isContinuousVector_zero π
  add_mem' hu hv := hu.add hv
  smul_mem' c _ hv := hv.smul c

/-- Membership characterization for `LieRepresentation.continuousVectorSubmodule`. -/
@[simp]
theorem mem_continuousVectorSubmodule_iff [ContinuousAdd V] [ContinuousConstSMul ℂ V]
    {π : G →* (V →L[ℂ] V)ˣ} {v : V} :
    v ∈ continuousVectorSubmodule π ↔ IsContinuousVector π v :=
  Iff.rfl

end GroupRepresentations

/-! ### 2. Continuous Lie algebra representations, analytic vectors, and entire vectors -/

/-- A continuous representation $\varrho : \mathfrak{g} \to \mathrm{End}_L(V)$ of a real Lie
algebra $\mathfrak{g}$ by continuous $\mathbb{C}$-linear endomorphisms of a topological vector
space $V$. -/
structure ContLieRep (𝔤 V : Type*) [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] where
  /-- Continuous $\mathbb{C}$-linear operator $\varrho(\xi)$ for $\xi \in \mathfrak{g}$. -/
  applyOp : 𝔤 → (V →L[ℂ] V)
  /-- Additivity of $\varrho$ on $\mathfrak{g}$. -/
  map_add' : ∀ (ξ η : 𝔤) (v : V), applyOp (ξ + η) v = applyOp ξ v + applyOp η v
  /-- $\mathbb{R}$-linearity of $\varrho$ in the Lie algebra argument. -/
  map_smul' : ∀ (r : ℝ) (ξ : 𝔤) (v : V), applyOp (r • ξ) v = (r : ℂ) • applyOp ξ v
  /-- Lie bracket compatibility $\varrho([\xi, \eta]) = [\varrho(\xi), \varrho(\eta)]$. -/
  map_lie' : ∀ (ξ η : 𝔤) (v : V),
    applyOp ⁅ξ, η⁆ v = applyOp ξ (applyOp η v) - applyOp η (applyOp ξ v)

namespace ContLieRep

section BasicOps

variable {𝔤 V : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]

/-- Trivial (zero) continuous Lie algebra representation on $V$. -/
@[expose] def zero : ContLieRep 𝔤 V where
  applyOp _ := 0
  map_add' _ _ _ := by simp
  map_smul' _ _ _ := by simp
  map_lie' _ _ _ := by simp

/-- The zero representation maps every Lie algebra element to the zero operator. -/
@[simp]
theorem zero_applyOp (ξ : 𝔤) : (zero : ContLieRep 𝔤 V).applyOp ξ = 0 :=
  rfl

/-- Every continuous Lie algebra representation maps `0 : 𝔤` to the zero operator. -/
@[simp]
theorem applyOp_zero (ρ : ContLieRep 𝔤 V) (v : V) :
    ρ.applyOp 0 v = 0 := by
  simpa using ρ.map_smul' 0 0 v

/-- Linearity of `ρ.applyOp` over finite $\mathbb{R}$-linear combinations. -/
theorem applyOp_sum_smul (ρ : ContLieRep 𝔤 V) {ι : Type*} (s : Finset ι)
    (a : ι → ℝ) (b : ι → 𝔤) (v : V) :
    ρ.applyOp (∑ l ∈ s, a l • b l) v = ∑ l ∈ s, (a l : ℂ) • ρ.applyOp (b l) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert l₀ s hl₀ ih =>
    rw [Finset.sum_insert hl₀, Finset.sum_insert hl₀, ρ.map_add', ρ.map_smul', ih]

/-- Iterated operator power $\varrho(\xi)^k \in \mathrm{End}_L(V)$ for $\xi \in \mathfrak{g}$ and
$k \in \mathbb{N}$. -/
@[expose] def iterApply (ρ : ContLieRep 𝔤 V) (ξ : 𝔤) : ℕ → (V →L[ℂ] V)
  | 0 => ContinuousLinearMap.id ℂ V
  | k + 1 => (ρ.applyOp ξ).comp (ρ.iterApply ξ k)

/-- Zero-th iterated operator power acts as the identity. -/
@[simp]
theorem iterApply_zero (ρ : ContLieRep 𝔤 V) (ξ : 𝔤) (v : V) :
    ρ.iterApply ξ 0 v = v :=
  rfl

/-- Successor recurrence for iterated operator powers. -/
@[simp]
theorem iterApply_succ (ρ : ContLieRep 𝔤 V) (ξ : 𝔤) (k : ℕ) (v : V) :
    ρ.iterApply ξ (k + 1) v = ρ.applyOp ξ (ρ.iterApply ξ k v) :=
  rfl

/-- Ordered word operator $\varrho(\alpha) = \varrho(b_{\alpha_{k-1}}) \cdots \varrho(b_{\alpha_0})$
associated to a family $b : \mathrm{Fin}\,n \to \mathfrak{g}$ and multi-index
$\alpha : \mathrm{Fin}\,k \to \mathrm{Fin}\,n$, where $b_{\alpha_0}$ acts innermost on $v$. -/
@[expose] def wordApply (ρ : ContLieRep 𝔤 V) {n : ℕ} (b : Fin n → 𝔤) :
    ∀ {k : ℕ}, (Fin k → Fin n) → (V →L[ℂ] V)
  | 0, _ => ContinuousLinearMap.id ℂ V
  | _ + 1, α => (ρ.wordApply b (Fin.tail α)).comp (ρ.applyOp (b (α 0)))

/-- Empty word operator acts as the identity. -/
@[simp]
theorem wordApply_zero (ρ : ContLieRep 𝔤 V) {n : ℕ} (b : Fin n → 𝔤)
    (α : Fin 0 → Fin n) (v : V) :
    ρ.wordApply b α v = v :=
  rfl

/-- Successor recurrence peeling off the innermost letter `b (α 0)` of a word operator. -/
@[simp]
theorem wordApply_succ (ρ : ContLieRep 𝔤 V) {n k : ℕ} (b : Fin n → 𝔤)
    (α : Fin (k + 1) → Fin n) (v : V) :
    ρ.wordApply b α v = ρ.wordApply b (Fin.tail α) (ρ.applyOp (b (α 0)) v) :=
  rfl

end BasicOps

end ContLieRep

section AnalyticAndEntireVectors

variable {𝔤 V : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]

/-- Absolute convergence of the one-variable Taylor majorant
$\sum_{k=0}^\infty \frac{1}{k!} p(\varrho(\xi)^k v)$ along $\xi \in \mathfrak{g}$ for a seminorm
$p$ on $V$. -/
@[expose] def HasRayMajorant (ρ : ContLieRep 𝔤 V) (p : Seminorm ℂ V) (ξ : 𝔤) (v : V) : Prop :=
  Summable fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) * p (ρ.iterApply ξ k v)

/-- Definitional formula for `LieRepresentation.HasRayMajorant`. -/
theorem hasRayMajorant_def (ρ : ContLieRep 𝔤 V) (p : Seminorm ℂ V) (ξ : 𝔤) (v : V) :
    HasRayMajorant ρ p ξ v =
      Summable (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) * p (ρ.iterApply ξ k v)) :=
  rfl

/-- The zero vector has a convergent ray Taylor majorant along every direction. -/
theorem hasRayMajorant_zero_vec (ρ : ContLieRep 𝔤 V) (p : Seminorm ℂ V) (ξ : 𝔤) :
    HasRayMajorant ρ p ξ 0 := by
  simp [HasRayMajorant]

/-- Ray Taylor majorant convergence is closed under vector addition. -/
theorem HasRayMajorant.add (ρ : ContLieRep 𝔤 V) (p : Seminorm ℂ V) (ξ : 𝔤) {u v : V}
    (hu : HasRayMajorant ρ p ξ u) (hv : HasRayMajorant ρ p ξ v) :
    HasRayMajorant ρ p ξ (u + v) := by
  refine Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (apply_nonneg p _))
    (fun k ↦ ?_) (Summable.add hu hv)
  rw [map_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left (map_add_le_add p _ _) (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- Ray Taylor majorant convergence is closed under complex scalar multiplication. -/
theorem HasRayMajorant.smul (ρ : ContLieRep 𝔤 V) (p : Seminorm ℂ V) (ξ : 𝔤) (c : ℂ) {v : V}
    (hv : HasRayMajorant ρ p ξ v) :
    HasRayMajorant ρ p ξ (c • v) := by
  have heq : (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) * p (ρ.iterApply ξ k (c • v))) =
      fun k : ℕ ↦ ‖c‖ * (((k.factorial : ℝ)⁻¹) * p (ρ.iterApply ξ k v)) := by
    ext k
    rw [ContinuousLinearMap.map_smul, map_smul_eq_mul p]
    ring
  rw [HasRayMajorant, heq]
  exact hv.mul_left ‖c‖

/-- Analytic vector predicate $v \in C^\omega(\varrho)$ with respect to a family $P$ of seminorms on
$V$ (typically all continuous seminorms $\mathrm{cs}(V)$): there exists a zero neighborhood
$U \subseteq \mathfrak{g}$ on which all one-variable Taylor majorants converge. -/
@[expose] def IsAnalyticVectorForSeminorms [TopologicalSpace 𝔤] (ρ : ContLieRep 𝔤 V)
    (P : Set (Seminorm ℂ V)) (v : V) : Prop :=
  ∃ U ∈ 𝓝 (0 : 𝔤), ∀ ξ ∈ U, ∀ p ∈ P, HasRayMajorant ρ p ξ v

/-- Definitional formula for `LieRepresentation.IsAnalyticVectorForSeminorms`. -/
theorem isAnalyticVectorForSeminorms_def [TopologicalSpace 𝔤] (ρ : ContLieRep 𝔤 V)
    (P : Set (Seminorm ℂ V)) (v : V) :
    IsAnalyticVectorForSeminorms ρ P v =
      ∃ U ∈ 𝓝 (0 : 𝔤), ∀ ξ ∈ U, ∀ p ∈ P, HasRayMajorant ρ p ξ v :=
  rfl

/-- Entire vector predicate $v \in \underline{\mathcal{E}}(\varrho)$ with respect to a family $P$ of
seminorms on $V$: the one-variable Taylor majorant converges for **every** $\xi \in \mathfrak{g}$
and every $p \in P$. -/
@[expose] def IsEntireVectorForSeminorms (ρ : ContLieRep 𝔤 V)
    (P : Set (Seminorm ℂ V)) (v : V) : Prop :=
  ∀ (ξ : 𝔤), ∀ p ∈ P, HasRayMajorant ρ p ξ v

/-- Definitional formula for `LieRepresentation.IsEntireVectorForSeminorms`. -/
theorem isEntireVectorForSeminorms_def (ρ : ContLieRep 𝔤 V)
    (P : Set (Seminorm ℂ V)) (v : V) :
    IsEntireVectorForSeminorms ρ P v = ∀ (ξ : 𝔤), ∀ p ∈ P, HasRayMajorant ρ p ξ v :=
  rfl

/-- Every entire vector is an analytic vector ($\underline{\mathcal{E}}(\varrho) \subseteq
C^\omega(\varrho)$). -/
theorem IsEntireVectorForSeminorms.isAnalyticVector [TopologicalSpace 𝔤]
    {ρ : ContLieRep 𝔤 V} {P : Set (Seminorm ℂ V)} {v : V}
    (hv : IsEntireVectorForSeminorms ρ P v) :
    IsAnalyticVectorForSeminorms ρ P v :=
  ⟨Set.univ, univ_mem, fun ξ _ p hp ↦ hv ξ p hp⟩

/-- The $\mathbb{C}$-submodule $\underline{\mathcal{E}}(\varrho) \subseteq V$ of entire vectors. -/
@[expose] def entireVectorSubmodule (ρ : ContLieRep 𝔤 V) (P : Set (Seminorm ℂ V)) :
    Submodule ℂ V where
  carrier := {v : V | IsEntireVectorForSeminorms ρ P v}
  zero_mem' ξ p _ := hasRayMajorant_zero_vec ρ p ξ
  add_mem' hu hv ξ p hp := (hu ξ p hp).add ρ p ξ (hv ξ p hp)
  smul_mem' c _ hv ξ p hp := (hv ξ p hp).smul ρ p ξ c

/-- Membership characterization for `LieRepresentation.entireVectorSubmodule`. -/
@[simp]
theorem mem_entireVectorSubmodule_iff {ρ : ContLieRep 𝔤 V} {P : Set (Seminorm ℂ V)} {v : V} :
    v ∈ entireVectorSubmodule ρ P ↔ IsEntireVectorForSeminorms ρ P v :=
  Iff.rfl

/-! ### 3. Strongly entire vectors, seminorms, and basis-independence -/

/-- Unweighted multi-index word sum $\sum_{\alpha \in (\mathrm{Fin}\,n)^k} p(\varrho(\alpha) v)$. -/
@[expose] def rawWordSum (ρ : ContLieRep 𝔤 V) {n : ℕ} (b : Fin n → 𝔤) (p : Seminorm ℂ V)
    (k : ℕ) (v : V) : ℝ :=
  ∑ α : Fin k → Fin n, p (ρ.wordApply b α v)

/-- Definitional formula for `LieRepresentation.rawWordSum`. -/
theorem rawWordSum_def (ρ : ContLieRep 𝔤 V) {n : ℕ} (b : Fin n → 𝔤) (p : Seminorm ℂ V)
    (k : ℕ) (v : V) :
    rawWordSum ρ b p k v = ∑ α : Fin k → Fin n, p (ρ.wordApply b α v) :=
  rfl

/-- The unweighted word sum of the zero vector vanishes at every degree. -/
@[simp]
theorem rawWordSum_zero_vec (ρ : ContLieRep 𝔤 V) {n : ℕ} (b : Fin n → 𝔤) (p : Seminorm ℂ V)
    (k : ℕ) :
    rawWordSum ρ b p k 0 = 0 := by
  simp [rawWordSum]

/-- Degree-$k$ strongly-entire / Lie-Taylor majorant coefficient
$\frac{1}{k!} \sum_{\alpha \in (\mathrm{Fin}\,n)^k} p(\varrho(\alpha) v)$. -/
@[expose] noncomputable def wordMajorantTerm (ρ : ContLieRep 𝔤 V) {n : ℕ} (b : Fin n → 𝔤)
    (p : Seminorm ℂ V) (v : V) (k : ℕ) : ℝ :=
  ((k.factorial : ℝ)⁻¹) * rawWordSum ρ b p k v

/-- Definitional formula for `LieRepresentation.wordMajorantTerm`. -/
theorem wordMajorantTerm_def (ρ : ContLieRep 𝔤 V) {n : ℕ} (b : Fin n → 𝔤) (p : Seminorm ℂ V)
    (v : V) (k : ℕ) :
    wordMajorantTerm ρ b p v k = ((k.factorial : ℝ)⁻¹) * rawWordSum ρ b p k v :=
  rfl

/-- Nonnegativity of the unweighted word sum `rawWordSum`. -/
theorem rawWordSum_nonneg (ρ : ContLieRep 𝔤 V) {n : ℕ} (b : Fin n → 𝔤) (p : Seminorm ℂ V)
    (k : ℕ) (v : V) :
    0 ≤ rawWordSum ρ b p k v :=
  Finset.sum_nonneg fun _ _ ↦ apply_nonneg p _

/-- Nonnegativity of the factorial-weighted majorant coefficient `wordMajorantTerm`. -/
theorem wordMajorantTerm_nonneg (ρ : ContLieRep 𝔤 V) {n : ℕ} (b : Fin n → 𝔤) (p : Seminorm ℂ V)
    (v : V) (k : ℕ) :
    0 ≤ wordMajorantTerm ρ b p v k :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (rawWordSum_nonneg ρ b p k v)

/-- Degree-`0` unweighted word sum equals `p v`. -/
@[simp]
theorem rawWordSum_zero_deg (ρ : ContLieRep 𝔤 V) {n : ℕ} (b : Fin n → 𝔤) (p : Seminorm ℂ V)
    (v : V) :
    rawWordSum ρ b p 0 v = p v := by
  simp [rawWordSum]

/-- Successor recurrence splitting `rawWordSum` of degree `k + 1` over the innermost letter. -/
theorem rawWordSum_succ (ρ : ContLieRep 𝔤 V) {n : ℕ} (b : Fin n → 𝔤) (p : Seminorm ℂ V)
    (k : ℕ) (v : V) :
    rawWordSum ρ b p (k + 1) v =
      ∑ j : Fin n, rawWordSum ρ b p k (ρ.applyOp (b j) v) := by
  dsimp [rawWordSum]
  let e : Fin n × (Fin k → Fin n) ≃ (Fin (k + 1) → Fin n) :=
    { toFun := fun pair ↦ Fin.cons pair.1 pair.2
      invFun := fun α ↦ (α 0, Fin.tail α)
      left_inv := fun ⟨_, _⟩ ↦ by simp
      right_inv := fun α ↦ Fin.cons_self_tail α }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
  simp [e]

private lemma rawWordSum_add_le (ρ : ContLieRep 𝔤 V) {n : ℕ} (b : Fin n → 𝔤) (p : Seminorm ℂ V)
    (k : ℕ) (u v : V) :
    rawWordSum ρ b p k (u + v) ≤ rawWordSum ρ b p k u + rawWordSum ρ b p k v := by
  dsimp [rawWordSum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun α _ ↦ ?_
  rw [map_add]
  exact map_add_le_add p _ _

private lemma rawWordSum_smul (ρ : ContLieRep 𝔤 V) {n : ℕ} (b : Fin n → 𝔤) (p : Seminorm ℂ V)
    (k : ℕ) (c : ℂ) (v : V) :
    rawWordSum ρ b p k (c • v) = ‖c‖ * rawWordSum ρ b p k v := by
  dsimp only [rawWordSum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [ContinuousLinearMap.map_smul, map_smul_eq_mul p]

private lemma rawWordSum_applyOp_linearCombination_le (ρ : ContLieRep 𝔤 V) {n : ℕ}
    (b b' : Fin n → 𝔤) (A : Fin n → ℝ) {M : ℝ}
    (hξ : ∀ l : Fin n, |A l| ≤ M) (ξ : 𝔤) (hξ_eq : ξ = ∑ l : Fin n, A l • b l)
    (p : Seminorm ℂ V) (k : ℕ) (v : V) :
    rawWordSum ρ b' p k (ρ.applyOp ξ v) ≤
      ∑ l : Fin n, M * rawWordSum ρ b' p k (ρ.applyOp (b l) v) := by
  have hvec : ρ.applyOp ξ v = ∑ l : Fin n, (A l : ℂ) • ρ.applyOp (b l) v := by
    rw [hξ_eq, ρ.applyOp_sum_smul]
  dsimp [rawWordSum]
  rw [hvec]
  have hterm : ∀ α : Fin k → Fin n,
      p (ρ.wordApply b' α (∑ l : Fin n, (A l : ℂ) • ρ.applyOp (b l) v)) ≤
        ∑ l : Fin n, M * p (ρ.wordApply b' α (ρ.applyOp (b l) v)) := by
    intro α
    rw [map_sum]
    refine (Finset.map_sum_le_sum p Finset.univ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
    rw [ContinuousLinearMap.map_smul, map_smul_eq_mul p, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hξ l) (apply_nonneg p _)
  refine (Finset.sum_le_sum fun α _ ↦ hterm α).trans ?_
  rw [Finset.sum_comm]
  refine le_of_eq (Finset.sum_congr rfl fun l _ ↦ (Finset.mul_sum _ _ _).symm)

/-- **Sharp linear-combination / change-of-basis bound** for multi-index word sums: if
$b'_j = \sum_{\ell=1}^n A_{j, \ell} b_\ell$ with $|A_{j, \ell}| \le M$ ($M \ge 0$), then for every
$k \in \mathbb{N}$ and $v \in V$:
$$\sum_{\alpha \in (\mathrm{Fin}\,n)^k} p(\varrho_{b'}(\alpha) v) \le
  (M n)^k \sum_{\alpha \in (\mathrm{Fin}\,n)^k} p(\varrho_b(\alpha) v).$$ -/
theorem rawWordSum_change_of_basis_le (ρ : ContLieRep 𝔤 V) {n : ℕ}
    (b b' : Fin n → 𝔤) (A : Fin n → Fin n → ℝ) {M : ℝ}
    (hM : 0 ≤ M) (hb' : ∀ j : Fin n, b' j = ∑ l : Fin n, A j l • b l)
    (hA : ∀ j l : Fin n, |A j l| ≤ M) (p : Seminorm ℂ V) :
    ∀ (k : ℕ) (v : V),
      rawWordSum ρ b' p k v ≤ (M * (n : ℝ)) ^ k * rawWordSum ρ b p k v
  | 0, v => by simp
  | k + 1, v => by
    rw [rawWordSum_succ ρ b' p k v, rawWordSum_succ ρ b p k v]
    -- Step 1: Bound each `b' j` summand by expanding in `b` and applying the inductive hypothesis.
    have hstep : ∀ j : Fin n,
        rawWordSum ρ b' p k (ρ.applyOp (b' j) v) ≤
          M * ((M * (n : ℝ)) ^ k * ∑ l : Fin n, rawWordSum ρ b p k (ρ.applyOp (b l) v)) := by
      intro j
      have htri := rawWordSum_applyOp_linearCombination_le ρ b b' (A j) (hA j) (b' j) (hb' j)
        p k v
      have hih :
          (∑ l : Fin n, M * rawWordSum ρ b' p k (ρ.applyOp (b l) v)) ≤
            ∑ l : Fin n, M * ((M * (n : ℝ)) ^ k * rawWordSum ρ b p k (ρ.applyOp (b l) v)) :=
        Finset.sum_le_sum fun l _ ↦
          mul_le_mul_of_nonneg_left
            (rawWordSum_change_of_basis_le ρ b b' A hM hb' hA p k (ρ.applyOp (b l) v)) hM
      refine htri.trans (hih.trans (le_of_eq ?_))
      simp_rw [← Finset.mul_sum]
    -- Step 2: Sum over `j : Fin n` to collect the factor `M * n`.
    refine (Finset.sum_le_sum fun j _ ↦ hstep j).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring

/-- Change-of-basis bound for factorial-weighted degree-$k$ majorant coefficients:
$c_k^{b'}(v) \le (M n)^k c_k^b(v)$. -/
theorem wordMajorantTerm_change_of_basis_le (ρ : ContLieRep 𝔤 V) {n : ℕ}
    (b b' : Fin n → 𝔤) (A : Fin n → Fin n → ℝ) {M : ℝ}
    (hM : 0 ≤ M) (hb' : ∀ j : Fin n, b' j = ∑ l : Fin n, A j l • b l)
    (hA : ∀ j l : Fin n, |A j l| ≤ M) (p : Seminorm ℂ V) (v : V) (k : ℕ) :
    wordMajorantTerm ρ b' p v k ≤ (M * (n : ℝ)) ^ k * wordMajorantTerm ρ b p v k := by
  dsimp [wordMajorantTerm]
  have hraw := rawWordSum_change_of_basis_le ρ b b' A hM hb' hA p k v
  calc
    (k.factorial : ℝ)⁻¹ * rawWordSum ρ b' p k v
        ≤ (k.factorial : ℝ)⁻¹ * ((M * (n : ℝ)) ^ k * rawWordSum ρ b p k v) :=
      mul_le_mul_of_nonneg_left hraw (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = (M * (n : ℝ)) ^ k * ((k.factorial : ℝ)⁻¹ * rawWordSum ρ b p k v) := by ring

/-- A vector $v \in V$ is **strongly entire** ($v \in \mathcal{E}(\varrho)$) relative to a spanning
tuple $b : \mathrm{Fin}\,n \to \mathfrak{g}$ and seminorm family $P$ if for all $c \ge 0$ and
$p \in P$, the series $\sum_{k=0}^\infty \frac{c^k}{k!} \sum_{\alpha \in (\mathrm{Fin}\,n)^k}
p(\varrho(\alpha) v)$ converges. -/
@[expose] def IsStronglyEntireForBasis (ρ : ContLieRep 𝔤 V) {n : ℕ} (b : Fin n → 𝔤)
    (P : Set (Seminorm ℂ V)) (v : V) : Prop :=
  ∀ c : ℝ, 0 ≤ c → ∀ p ∈ P, Summable fun k : ℕ ↦ c ^ k * wordMajorantTerm ρ b p v k

/-- Definitional formula for `LieRepresentation.IsStronglyEntireForBasis`. -/
theorem isStronglyEntireForBasis_def (ρ : ContLieRep 𝔤 V) {n : ℕ} (b : Fin n → 𝔤)
    (P : Set (Seminorm ℂ V)) (v : V) :
    IsStronglyEntireForBasis ρ b P v =
      ∀ c : ℝ, 0 ≤ c → ∀ p ∈ P, Summable fun k : ℕ ↦ c ^ k * wordMajorantTerm ρ b p v k :=
  rfl

/-- Strongly-entire seminorm value
$q_{c, p}(v) = \sum_{k=0}^\infty c^k \cdot \mathrm{wordMajorantTerm}\,\rho\,b\,p\,v\,k$. -/
@[expose] noncomputable def stronglyEntireSeminormVal (ρ : ContLieRep 𝔤 V) {n : ℕ} (b : Fin n → 𝔤)
    (p : Seminorm ℂ V) (c : ℝ) (v : V) : ℝ :=
  ∑' k : ℕ, c ^ k * wordMajorantTerm ρ b p v k

/-- Definitional formula for `LieRepresentation.stronglyEntireSeminormVal`. -/
theorem stronglyEntireSeminormVal_def (ρ : ContLieRep 𝔤 V) {n : ℕ} (b : Fin n → 𝔤)
    (p : Seminorm ℂ V) (c : ℝ) (v : V) :
    stronglyEntireSeminormVal ρ b p c v =
      ∑' k : ℕ, c ^ k * wordMajorantTerm ρ b p v k :=
  rfl

/-- **Basis-independence of strongly entire vectors**: if every element of $b'$ is an
$\mathbb{R}$-linear combination of $b$, then every vector strongly entire with respect to $b$ is
strongly entire with respect to $b'$. -/
theorem IsStronglyEntireForBasis.of_linearCombination
    {ρ : ContLieRep 𝔤 V} {n : ℕ} {b b' : Fin n → 𝔤} {P : Set (Seminorm ℂ V)} {v : V}
    (hv : IsStronglyEntireForBasis ρ b P v)
    (A : Fin n → Fin n → ℝ) (hb' : ∀ j : Fin n, b' j = ∑ l : Fin n, A j l • b l) :
    IsStronglyEntireForBasis ρ b' P v := by
  intro c hc p hp
  let M : ℝ := ∑ pair : Fin n × Fin n, |A pair.1 pair.2|
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hA : ∀ j l : Fin n, |A j l| ≤ M := fun j l ↦
    Finset.single_le_sum (f := fun pair : Fin n × Fin n ↦ |A pair.1 pair.2|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (j, l))
  have hc' : 0 ≤ c * (M * (n : ℝ)) :=
    mul_nonneg hc (mul_nonneg hM (Nat.cast_nonneg n))
  refine Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (pow_nonneg hc k) (wordMajorantTerm_nonneg ρ b' p v k))
    (fun k ↦ ?_) (hv (c * (M * (n : ℝ))) hc' p hp)
  have hterm := wordMajorantTerm_change_of_basis_le ρ b b' A hM hb' hA p v k
  calc
    c ^ k * wordMajorantTerm ρ b' p v k
        ≤ c ^ k * ((M * (n : ℝ)) ^ k * wordMajorantTerm ρ b p v k) :=
      mul_le_mul_of_nonneg_left hterm (pow_nonneg hc k)
    _ = (c * (M * (n : ℝ))) ^ k * wordMajorantTerm ρ b p v k := by
      rw [← mul_assoc, ← mul_pow]

private lemma iterApply_applyOp_comm (ρ : ContLieRep 𝔤 V) (ξ : 𝔤) (u : V) :
    ∀ q : ℕ, ρ.iterApply ξ q (ρ.applyOp ξ u) = ρ.applyOp ξ (ρ.iterApply ξ q u)
  | 0 => rfl
  | q + 1 => by
    calc
      ρ.iterApply ξ (q + 1) (ρ.applyOp ξ u)
          = ρ.applyOp ξ (ρ.iterApply ξ q (ρ.applyOp ξ u)) := rfl
      _ = ρ.applyOp ξ (ρ.applyOp ξ (ρ.iterApply ξ q u)) := by
        rw [iterApply_applyOp_comm ρ ξ u q]
      _ = ρ.applyOp ξ (ρ.iterApply ξ (q + 1) u) := rfl

private lemma wordApply_const_eq_iterApply (ρ : ContLieRep 𝔤 V) {n : ℕ} (ξ : 𝔤) (j₀ : Fin n) :
    ∀ (m : ℕ) (w : V),
      ρ.wordApply (fun _ : Fin n ↦ ξ) (fun _ : Fin m ↦ j₀) w = ρ.iterApply ξ m w
  | 0, _ => rfl
  | m + 1, w => by
    calc
      ρ.wordApply (fun _ : Fin n ↦ ξ) (fun _ : Fin (m + 1) ↦ j₀) w
          = ρ.wordApply (fun _ : Fin n ↦ ξ) (fun _ : Fin m ↦ j₀) (ρ.applyOp ξ w) := rfl
      _ = ρ.iterApply ξ m (ρ.applyOp ξ w) := wordApply_const_eq_iterApply ρ ξ j₀ m (ρ.applyOp ξ w)
      _ = ρ.applyOp ξ (ρ.iterApply ξ m w) := iterApply_applyOp_comm ρ ξ w m
      _ = ρ.iterApply ξ (m + 1) w := rfl

/-- Every strongly entire vector for a spanning tuple $b$ of $\mathfrak{g}$ is an entire vector
($\mathcal{E}(\varrho) \subseteq \underline{\mathcal{E}}(\varrho)$). -/
theorem IsStronglyEntireForBasis.isEntireVector
    {ρ : ContLieRep 𝔤 V} {n : ℕ} {b : Fin n → 𝔤} {P : Set (Seminorm ℂ V)} {v : V}
    (hspan : ∀ ξ : 𝔤, ∃ a : Fin n → ℝ, ξ = ∑ j : Fin n, a j • b j)
    (hv : IsStronglyEntireForBasis ρ b P v) :
    IsEntireVectorForSeminorms ρ P v := by
  intro ξ p hp
  by_cases hn : n = 0
  · -- Step 1: In dimension `0`, every `ξ` is `0` and only `k = 0` contributes to the ray majorant.
    subst hn
    rcases hspan ξ with ⟨a, hξ⟩
    have hξ0 : ξ = 0 := by simpa using hξ
    subst hξ0
    have hzero_op : ∀ k : ℕ, 1 ≤ k → ρ.iterApply 0 k v = 0 := by
      intro k hk
      cases k with
      | zero => omega
      | succ m => simp [ContLieRep.iterApply]
    refine summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_
    have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (by simpa using hk)
    simp [hzero_op k hk1]
  · -- Step 2: For `n > 0`, apply basis-independence to the constant tuple `b' _ = ξ`.
    have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    let j₀ : Fin n := ⟨0, hn_pos⟩
    rcases hspan ξ with ⟨a, hξ⟩
    let b' : Fin n → 𝔤 := fun _ ↦ ξ
    let A : Fin n → Fin n → ℝ := fun _ l ↦ a l
    have hb' : ∀ j : Fin n, b' j = ∑ l : Fin n, A j l • b l := fun _ ↦ hξ
    have hv' : IsStronglyEntireForBasis ρ b' P v := hv.of_linearCombination A hb'
    have hsum1 := hv' 1 zero_le_one p hp
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (apply_nonneg p _))
      (fun k ↦ ?_) hsum1
    rw [one_pow, one_mul, wordMajorantTerm_def]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
    rw [← wordApply_const_eq_iterApply ρ ξ j₀ k v]
    exact Finset.single_le_sum (f := fun α : Fin k → Fin n ↦ p (ρ.wordApply b' α v))
      (fun _ _ ↦ apply_nonneg p _) (Finset.mem_univ (fun _ : Fin k ↦ j₀))

/-- The $\mathbb{C}$-submodule $\mathcal{E}(\varrho) \subseteq V$ of strongly entire vectors. -/
@[expose] def stronglyEntireSubmodule (ρ : ContLieRep 𝔤 V) {n : ℕ} (b : Fin n → 𝔤)
    (P : Set (Seminorm ℂ V)) : Submodule ℂ V where
  carrier := {v : V | IsStronglyEntireForBasis ρ b P v}
  zero_mem' c _ p _ := by
    have h0 : (fun k : ℕ ↦ c ^ k * wordMajorantTerm ρ b p 0 k) = fun _ ↦ (0 : ℝ) := by
      ext k
      simp [wordMajorantTerm, rawWordSum]
    rw [h0]
    exact summable_zero
  add_mem' {u v} hu hv c hc p hp := by
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (pow_nonneg hc k) (wordMajorantTerm_nonneg ρ b p (u + v) k))
      (fun k ↦ ?_) ((hu c hc p hp).add (hv c hc p hp))
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hc k)
    dsimp [wordMajorantTerm]
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (rawWordSum_add_le ρ b p k u v)
      (inv_nonneg.mpr (Nat.cast_nonneg _))
  smul_mem' z {v} hv c hc p hp := by
    have heq : (fun k : ℕ ↦ c ^ k * wordMajorantTerm ρ b p (z • v) k) =
        fun k : ℕ ↦ ‖z‖ * (c ^ k * wordMajorantTerm ρ b p v k) := by
      ext k
      dsimp only [wordMajorantTerm]
      rw [rawWordSum_smul]
      ring
    rw [heq]
    exact (hv c hc p hp).mul_left ‖z‖

/-- Membership characterization for `LieRepresentation.stronglyEntireSubmodule`. -/
@[simp]
theorem mem_stronglyEntireSubmodule_iff {ρ : ContLieRep 𝔤 V} {n : ℕ} {b : Fin n → 𝔤}
    {P : Set (Seminorm ℂ V)} {v : V} :
    v ∈ stronglyEntireSubmodule ρ b P ↔ IsStronglyEntireForBasis ρ b P v :=
  Iff.rfl

end AnalyticAndEntireVectors

end LieRepresentation

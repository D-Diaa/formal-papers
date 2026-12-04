/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_3_3P1.HaarInvariants
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_4_4.PettisIntegral
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_3_3P1.QuasiComplete
public import Mathlib.MeasureTheory.Group.Circle
public import Mathlib.Topology.ContinuousMap.Compact
public import TauCeti.RepresentationTheory.Compact.Invariants

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Compact Group Invariants in Quasi-Complete Locally Convex Spaces

This module re-exports the quasi-completeness and Haar averaging theory from
`PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_3_3P1.*` together with Pettis integration
from `PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_4_4.PettisIntegral`, and complements them
with:

- Mean-value hull inclusions, continuous seminorm bounds, weak-$*$ bidual factorizations, and
  probability Haar projector specializations for `haarAverageOp`.
- Direct bornological supremum-seminorm continuity and first-countable (Fréchet) specializations.
- Agreement on Banach spaces with Mathlib's Bochner integral and with `TauCeti`'s
  `ContRepresentation.haarAverageMap` for norm-continuous representations.
- Concrete examples on the non-normable complex Fréchet sequence space
  `ℕ → ℂ` with an equicontinuous parity action of `Circle` (verifying non-normability, explicit
  Haar projector formula under both equicontinuity and first-countable bornological criteria,
  closed invariants, kernel = difference span, and nontrivial norm isomorphism).
- A sharpness counterexample on an incomplete normed `Circle`-invariant subspace of `C(Circle, ℂ)`
  showing that quasi-completeness cannot be omitted from Pettis existence or Haar averaging.

## Main declarations

- `isCompact_closedAbsConvexHull_orbit`, `haarAverageLinear_mem_smul_closedAbsConvexHull`,
  `haarAverageOp_mem_smul_closedAbsConvexHull`, `haarAverageOp_mem_closedAbsConvexHull`,
  `seminorm_haarAverageOp_le_integral`, `seminorm_haarAverageOp_le_mul_iSup`:
  compact closed absolutely convex hull inclusions and continuous seminorm bounds for Haar averages.
- `haarAverageWeakDualOp`, `haarAverageWeakDualOp_def`, `haarAverageWeakDualOp_apply`,
  `haarAverageDualForm_continuous`: weak-$*$ bidual factorization and continuity of the dual
  Haar-average functional.
- `isIdempotentElem_haarAverageOp_of_isProbabilityMeasure`,
  `isProj_haarAverageOp_of_isProbabilityMeasure`: unnormalized idempotence and projection
  property for Haar probability measures.
- `continuous_haarAverageLinear_of_bornological_seminorm_sSup`, `haarAverageOpOfFirstCountable`,
  `haarAverageOpOfFirstCountable_def`, `haarAverageOpOfFirstCountable_apply`:
  supremum-seminorm and first-countable specializations.
- `haarAverageLinear_eq_bochnerIntegral`, `haarAverageOp_eq_bochnerIntegral`,
  `continuous_uncurry_of_continuous_toContRepresentation`, `haarAverageOp_eq_haarAverageMap`:
  Banach-space bridge to Mathlib's Bochner integral and `TauCeti`'s `haarAverageMap`.
- `not_isVonNBounded_nhds_zero_natSeq`, `circleParityAction`,
  `continuous_uncurry_circleParityAction`, `circleParityAverageOp`,
  `integral_circle_coe_haarProb`, `circleParityAverageOp_apply`,
  `circleParityAverageOp_eq_firstCountable`, `coinvariantNormEquiv_circleParity_eval`,
  `mem_invariantSubmodule_circleParityAction_iff`, `mem_ker_circleParityAverageOp_iff`,
  `differenceSpan_circleParityAction_eq_ker`, `nontrivial_circleParity_invariants_and_ker`:
  non-normable Fréchet space example on `ℕ → ℂ`.
- `circleShiftKernelFun`, `incompleteCircleSpan`, `circleShiftCMap`,
  `circleShiftCMap_mem_incompleteCircleSpan`, `continuous_circleShiftCMap`,
  `circleShiftSubmoduleAction`, `continuous_uncurry_circleShiftSubmoduleAction`,
  `exists_not_haarAverage_pt_incompleteCircleSpan`, `not_quasiCompleteSpace_incompleteCircleSpan`:
  sharpness counterexample for omitting `QuasiCompleteSpace`.
-/

public section

open Bornology Filter Function MeasureTheory PaperLib.MeasureTheory Set Topology
open scoped ComplexOrder Pointwise

section OrbitCompactness

/-- The closed $\mathbb{K}$-absolutely convex hull of any continuous $G$-orbit in a quasi-complete
locally convex space is compact. -/
theorem isCompact_closedAbsConvexHull_orbit {𝕜 G E : Type*} [RCLike 𝕜] [Group G]
    [TopologicalSpace G] [CompactSpace G] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
    [IsScalarTower ℝ 𝕜 E] [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul 𝕜 E]
    [LocallyConvexSpace ℝ E] [QuasiCompleteSpace 𝕜 E] (ρ : G →* (E ≃L[𝕜] E))
    (hρ : ∀ u, Continuous fun g ↦ ρ g u) (u : E) :
    IsCompact (closedAbsConvexHull 𝕜 (range fun g ↦ ρ g u)) :=
  (isCompact_range (hρ u)).closedAbsConvexHull_rclike

end OrbitCompactness

section HaarAverageBoundsAndWeakDual

variable (𝕜 : Type*) {G E : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [CompactSpace G]
  [MeasurableSpace G] [OpensMeasurableSpace G] (μ : Measure G) [IsFiniteMeasure μ]
  [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
  [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul 𝕜 E]
  [LocallyConvexSpace ℝ E] [T2Space E] [QuasiCompleteSpace 𝕜 E]
  (ρ : G →* (E ≃L[𝕜] E))

/-- The Haar average `haarAverageLinear` lies in $\mu(G)$ times the closed $\mathbb{K}$-absolutely
convex hull of the $G$-orbit of $u$. -/
theorem haarAverageLinear_mem_smul_closedAbsConvexHull (hρ : ∀ u, Continuous fun g ↦ ρ g u)
    (u : E) :
    haarAverageLinear 𝕜 μ ρ hρ u ∈ (μ.real univ) • closedAbsConvexHull 𝕜 (range fun g ↦ ρ g u) :=
  pettisIntegral_mem_smul_closedAbsConvexHull_of_compact μ (hρ u)

/-- The continuous Haar average `haarAverageOp` lies in $\mu(G)$ times the closed
$\mathbb{K}$-absolutely convex hull of the $G$-orbit of $u$. -/
theorem haarAverageOp_mem_smul_closedAbsConvexHull (hρ : ∀ u, Continuous fun g ↦ ρ g u)
    (hcond : Equicontinuous (fun g u ↦ ρ g u) ∨
      (BornologicalSpace 𝕜 E ∧ IsSeqEquicontinuous fun g u ↦ ρ g u)) (u : E) :
    haarAverageOp 𝕜 μ ρ hρ hcond u ∈ (μ.real univ) • closedAbsConvexHull 𝕜 (range fun g ↦ ρ g u) :=
  pettisIntegral_mem_smul_closedAbsConvexHull_of_compact μ (hρ u)

/-- Continuous seminorm integral inequality for `haarAverageOp`:
$p(\Phi_G(u)) \le \int_G p(\rho_G(g) u)\,\mathrm{d}\mu(g)$. -/
theorem seminorm_haarAverageOp_le_integral (hρ : ∀ u, Continuous fun g ↦ ρ g u)
    (hcond : Equicontinuous (fun g u ↦ ρ g u) ∨
      (BornologicalSpace 𝕜 E ∧ IsSeqEquicontinuous fun g u ↦ ρ g u))
    {p : Seminorm 𝕜 E} (hp : Continuous p) (u : E) :
    p (haarAverageOp 𝕜 μ ρ hρ hcond u) ≤ ∫ g, p (ρ g u) ∂μ :=
  seminorm_pettisIntegral_le_integral_of_continuous μ (hρ u) hp

/-- Continuous seminorm supremum bound for `haarAverageOp`:
$p(\Phi_G(u)) \le \mu(G) \sup_{g \in G} p(\rho_G(g) u)$. -/
theorem seminorm_haarAverageOp_le_mul_iSup (hρ : ∀ u, Continuous fun g ↦ ρ g u)
    (hcond : Equicontinuous (fun g u ↦ ρ g u) ∨
      (BornologicalSpace 𝕜 E ∧ IsSeqEquicontinuous fun g u ↦ ρ g u))
    {p : Seminorm 𝕜 E} (hp : Continuous p) (u : E) :
    p (haarAverageOp 𝕜 μ ρ hρ hcond u) ≤ μ.real univ * ⨆ g : G, p (ρ g u) :=
  seminorm_pettisIntegral_le_of_forall_le_of_continuous μ (hρ u) hp fun g ↦
    le_ciSup (bddAbove_seminorm_apply_of_continuous (T := fun h ↦ (ρ h : E →ₗ[𝕜] E)) hρ hp u) g

/-- Factorization of `haarAverageOp` through the weak-$*$ bidual embedding
`ContinuousLinearMap.canonicalDualMap 𝕜 E : E →L[𝕜] WeakDual 𝕜 (StrongDual 𝕜 E)`. -/
@[expose] noncomputable def haarAverageWeakDualOp (hρ : ∀ u, Continuous fun g ↦ ρ g u)
    (hcond : Equicontinuous (fun g u ↦ ρ g u) ∨
      (BornologicalSpace 𝕜 E ∧ IsSeqEquicontinuous fun g u ↦ ρ g u)) :
    E →L[𝕜] WeakDual 𝕜 (StrongDual 𝕜 E) :=
  (ContinuousLinearMap.canonicalDualMap 𝕜 E).comp (haarAverageOp 𝕜 μ ρ hρ hcond)

/-- Definitional unfolding of `haarAverageWeakDualOp`. -/
theorem haarAverageWeakDualOp_def (hρ : ∀ u, Continuous fun g ↦ ρ g u)
    (hcond : Equicontinuous (fun g u ↦ ρ g u) ∨
      (BornologicalSpace 𝕜 E ∧ IsSeqEquicontinuous fun g u ↦ ρ g u)) :
    haarAverageWeakDualOp 𝕜 μ ρ hρ hcond =
      (ContinuousLinearMap.canonicalDualMap 𝕜 E).comp (haarAverageOp 𝕜 μ ρ hρ hcond) :=
  rfl

/-- Evaluation of `haarAverageWeakDualOp` at a dual functional reproduces the Haar average dual
integral. -/
@[simp, grind =]
theorem haarAverageWeakDualOp_apply (hρ : ∀ u, Continuous fun g ↦ ρ g u)
    (hcond : Equicontinuous (fun g u ↦ ρ g u) ∨
      (BornologicalSpace 𝕜 E ∧ IsSeqEquicontinuous fun g u ↦ ρ g u))
    (u : E) (φ : StrongDual 𝕜 E) :
    haarAverageWeakDualOp 𝕜 μ ρ hρ hcond u φ = ∫ g, φ (ρ g u) ∂μ :=
  dual_haarAverageOp 𝕜 μ ρ hρ hcond u φ

/-- For every $u \in E$, the dual form $\varphi \mapsto \int_G \varphi(\rho_G(g) u)\,\mathrm{d}\mu$
is continuous on the strong dual $E'$. -/
theorem haarAverageDualForm_continuous (hρ : ∀ u, Continuous fun g ↦ ρ g u) (u : E) :
    Continuous (haarAverageDualForm 𝕜 μ ρ hρ u) := by
  have heq :
      (haarAverageDualForm 𝕜 μ ρ hρ u : StrongDual 𝕜 E → 𝕜) =
        fun φ : StrongDual 𝕜 E ↦ φ (haarAverageLinear 𝕜 μ ρ hρ u) := by
    ext φ
    exact (dual_haarAverageLinear 𝕜 μ ρ hρ u φ).symm
  rw [heq]
  exact continuous_eval_const (haarAverageLinear 𝕜 μ ρ hρ u)

end HaarAverageBoundsAndWeakDual

section ProbabilityHull

/-- For a probability measure, `haarAverageOp` maps every vector into the closed
$\mathbb{K}$-absolutely convex hull of its $G$-orbit. -/
theorem haarAverageOp_mem_closedAbsConvexHull (𝕜 : Type*) {G E : Type*} [RCLike 𝕜] [Group G]
    [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
    (μ : Measure G) [IsProbabilityMeasure μ] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
    [IsScalarTower ℝ 𝕜 E] [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul 𝕜 E]
    [LocallyConvexSpace ℝ E] [T2Space E] [QuasiCompleteSpace 𝕜 E] (ρ : G →* (E ≃L[𝕜] E))
    (hρ : ∀ u, Continuous fun g ↦ ρ g u)
    (hcond : Equicontinuous (fun g u ↦ ρ g u) ∨
      (BornologicalSpace 𝕜 E ∧ IsSeqEquicontinuous fun g u ↦ ρ g u)) (u : E) :
    haarAverageOp 𝕜 μ ρ hρ hcond u ∈ closedAbsConvexHull 𝕜 (range fun g ↦ ρ g u) :=
  pettisIntegral_mem_closedAbsConvexHull_of_compact μ (hρ u)

end ProbabilityHull

section ProbabilityHaarProjector

variable (𝕜 : Type*) {G E : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [CompactSpace G]
  [MeasurableSpace G] [OpensMeasurableSpace G] [MeasurableMul G]
  (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
  [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
  [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul 𝕜 E]
  [LocallyConvexSpace ℝ E] [T2Space E] [QuasiCompleteSpace 𝕜 E]
  (ρ : G →* (E ≃L[𝕜] E))

/-- For a Haar probability measure $\mu$, the Haar average operator $\Phi_G$ is idempotent. -/
theorem isIdempotentElem_haarAverageOp_of_isProbabilityMeasure
    (hρ : ∀ u, Continuous fun g ↦ ρ g u)
    (hcond : Equicontinuous (fun g u ↦ ρ g u) ∨
      (BornologicalSpace 𝕜 E ∧ IsSeqEquicontinuous fun g u ↦ ρ g u)) :
    IsIdempotentElem (haarAverageOp 𝕜 μ ρ hρ hcond) := by
  rw [← normalizedHaarAverageOp_eq_of_isProbabilityMeasure 𝕜 μ ρ hρ hcond]
  exact isIdempotentElem_normalizedHaarAverageOp 𝕜 μ ρ hρ hcond

/-- For a Haar probability measure $\mu$, $\Phi_G$ is a linear projection onto $H^0(G, E)$. -/
theorem isProj_haarAverageOp_of_isProbabilityMeasure (hρ : ∀ u, Continuous fun g ↦ ρ g u)
    (hcond : Equicontinuous (fun g u ↦ ρ g u) ∨
      (BornologicalSpace 𝕜 E ∧ IsSeqEquicontinuous fun g u ↦ ρ g u)) :
    LinearMap.IsProj (invariantSubmodule ρ) (haarAverageOp 𝕜 μ ρ hρ hcond : E →ₗ[𝕜] E) := by
  rw [← normalizedHaarAverageOp_eq_of_isProbabilityMeasure 𝕜 μ ρ hρ hcond]
  exact isProj_normalizedHaarAverageOp 𝕜 μ ρ hρ hcond

end ProbabilityHaarProjector

section BornologicalAndFrechetSpecializations

variable (𝕜 : Type*) {G E : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [CompactSpace G]
  [MeasurableSpace G] [OpensMeasurableSpace G] (μ : Measure G) [IsFiniteMeasure μ]
  [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
  [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul 𝕜 E]
  [LocallyConvexSpace ℝ E] [T2Space E] [QuasiCompleteSpace 𝕜 E]
  (ρ : G →* (E ≃L[𝕜] E))

/-- Continuity of `haarAverageLinear` when $E$ is bornological and
$\sup_{g \in G} p(\rho_G(g)(u_m - u_0)) \to 0$ for every continuous $\mathbb{K}$-seminorm $p$ and
every convergent sequence $u_m \to u_0$. -/
theorem continuous_haarAverageLinear_of_bornological_seminorm_sSup [BornologicalSpace 𝕜 E]
    (hρ : ∀ u, Continuous fun g ↦ ρ g u)
    (h_sup : ∀ (p : Seminorm 𝕜 E), Continuous p → ∀ (u₀ : E) (u : ℕ → E),
      Tendsto u atTop (𝓝 u₀) → Tendsto (fun m ↦ ⨆ g : G, p (ρ g (u m - u₀))) atTop (𝓝 0)) :
    Continuous (haarAverageLinear 𝕜 μ ρ hρ) :=
  continuous_haarAverageLinear_of_bornological 𝕜 μ ρ hρ
    ((isSeqEquicontinuous_iff_seminorm_sSup (T := fun g ↦ (ρ g : E →ₗ[𝕜] E)) hρ).mpr h_sup)

/-- Haar averaging operator on a first-countable (e.g., Fréchet) quasi-complete Hausdorff locally
convex space under sequential equicontinuity. -/
@[expose] noncomputable def haarAverageOpOfFirstCountable [FirstCountableTopology E]
    (hρ : ∀ u, Continuous fun g ↦ ρ g u) (h_seq : IsSeqEquicontinuous fun g u ↦ ρ g u) :
    E →L[𝕜] E :=
  haarAverageOp 𝕜 μ ρ hρ (Or.inr ⟨inferInstance, h_seq⟩)

/-- Definitional unfolding of `haarAverageOpOfFirstCountable`. -/
theorem haarAverageOpOfFirstCountable_def [FirstCountableTopology E]
    (hρ : ∀ u, Continuous fun g ↦ ρ g u) (h_seq : IsSeqEquicontinuous fun g u ↦ ρ g u) :
    haarAverageOpOfFirstCountable 𝕜 μ ρ hρ h_seq =
      haarAverageOp 𝕜 μ ρ hρ (Or.inr ⟨inferInstance, h_seq⟩) :=
  rfl

/-- Pointwise evaluation of `haarAverageOpOfFirstCountable`. -/
@[simp, grind =]
theorem haarAverageOpOfFirstCountable_apply [FirstCountableTopology E]
    (hρ : ∀ u, Continuous fun g ↦ ρ g u) (h_seq : IsSeqEquicontinuous fun g u ↦ ρ g u) (u : E) :
    haarAverageOpOfFirstCountable 𝕜 μ ρ hρ h_seq u = haarAverageLinear 𝕜 μ ρ hρ u :=
  rfl

end BornologicalAndFrechetSpecializations

section BanachAndTauCetiBridge

section BochnerHaar

variable (𝕜 : Type*) {G E : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [CompactSpace G]
  [MeasurableSpace G] [OpensMeasurableSpace G] (μ : Measure G) [IsFiniteMeasure μ]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
  [CompleteSpace E] (ρ : G →* (E ≃L[𝕜] E))

/-- On a Banach space over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, `haarAverageLinear`
evaluates to the Bochner integral $\int_G \rho_G(g) u\,\mathrm{d}\mu(g)$. -/
theorem haarAverageLinear_eq_bochnerIntegral (hρ : ∀ u, Continuous fun g ↦ ρ g u) (u : E) :
    haarAverageLinear 𝕜 μ ρ hρ u = ∫ g, ρ g u ∂μ :=
  pettisIntegral_eq_integral_of_continuous μ (hρ u)

/-- On a Banach space over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, `haarAverageOp`
evaluates to the Bochner integral $\int_G \rho_G(g) u\,\mathrm{d}\mu(g)$. -/
theorem haarAverageOp_eq_bochnerIntegral (hρ : ∀ u, Continuous fun g ↦ ρ g u)
    (hcond : Equicontinuous (fun g u ↦ ρ g u) ∨
      (BornologicalSpace 𝕜 E ∧ IsSeqEquicontinuous fun g u ↦ ρ g u)) (u : E) :
    haarAverageOp 𝕜 μ ρ hρ hcond u = ∫ g, ρ g u ∂μ :=
  pettisIntegral_eq_integral_of_continuous μ (hρ u)

end BochnerHaar

section TauCetiBridge

variable {𝕜 G E : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E]

/-- Norm-continuity of `toContRepresentation ρ : G → (E →L[𝕜] E)` implies joint continuity of
the action $(g, u) \mapsto \rho(g) u$ on $G \times E$. -/
theorem continuous_uncurry_of_continuous_toContRepresentation (ρ : G →* (E ≃L[𝕜] E))
    (hπ : Continuous (toContRepresentation ρ)) :
    Continuous fun p : G × E ↦ ρ p.1 p.2 :=
  (hπ.comp continuous_fst).clm_apply continuous_snd

/-- On a Banach space over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, the locally convex Haar
averaging operator `haarAverageOp` for normalized Haar measure coincides with `TauCeti`'s
Bochner-integral averaging operator `ContRepresentation.haarAverageMap` whenever
`toContRepresentation ρ` is norm-continuous. -/
theorem haarAverageOp_eq_haarAverageMap [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
    [BorelSpace G] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E]
    (ρ : G →* (E ≃L[𝕜] E)) (hπ : Continuous (toContRepresentation ρ))
    (hρ : ∀ u, Continuous fun g ↦ ρ g u)
    (hcond : Equicontinuous (fun g u ↦ ρ g u) ∨
      (BornologicalSpace 𝕜 E ∧ IsSeqEquicontinuous fun g u ↦ ρ g u)) :
    haarAverageOp 𝕜 (TauCeti.haarProb G) ρ hρ hcond =
      ContRepresentation.haarAverageMap (toContRepresentation ρ) hπ := by
  ext u
  rw [haarAverageOp_eq_bochnerIntegral, ContRepresentation.haarAverageMap_apply]
  rfl

end TauCetiBridge

end BanachAndTauCetiBridge

section ExamplesAndCounterexamples

section FrechetParityExample

/-- The complex sequence Fréchet space `ℕ → ℂ` has no von Neumann bounded neighborhood of `0`,
witnessing that it is genuinely non-normable. -/
theorem not_isVonNBounded_nhds_zero_natSeq :
    ¬ ∃ B ∈ 𝓝 (0 : ℕ → ℂ), IsVonNBounded ℂ B := by
  rintro ⟨B, hB_nhds, hB_bdd⟩
  rw [nhds_pi, Filter.mem_pi] at hB_nhds
  obtain ⟨I, hI_fin, t, ht_nhds, ht_sub⟩ := hB_nhds
  let N : ℕ := hI_fin.toFinset.sup id + 1
  have hN_not_mem : N ∉ I := fun hNI ↦
    Nat.not_succ_le_self (hI_fin.toFinset.sup id)
      (Finset.le_sup (f := id) (hI_fin.mem_toFinset.mpr hNI))
  let V : Set (ℕ → ℂ) := (fun u : ℕ → ℂ ↦ u N) ⁻¹' Metric.ball (0 : ℂ) 1
  have hV_nhds : V ∈ 𝓝 (0 : ℕ → ℂ) :=
    (continuous_apply N).continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds 0 one_pos)
  obtain ⟨r, hr_pos, hr⟩ := (hB_bdd hV_nhds).exists_pos
  let c : ℂ := ((r + 1 : ℝ) : ℂ)
  have hc_norm : r ≤ ‖c‖ := by
    dsimp only [c]
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  let u : ℕ → ℂ := fun n ↦ if n = N then ((r + 2 : ℝ) : ℂ) else 0
  have huB : u ∈ B := by
    apply ht_sub
    intro n hnI
    have hne : n ≠ N := fun heq ↦ hN_not_mem (heq ▸ hnI)
    simpa [u, hne] using mem_of_mem_nhds (ht_nhds n)
  obtain ⟨w, hwV, hcw⟩ := hr c hc_norm huB
  have hc_ne : c ≠ 0 := by
    dsimp only [c]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  have hwN : w N = c⁻¹ * u N := by
    have heq := congr_fun hcw N
    change c * w N = u N at heq
    rw [← heq, ← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul]
  have hnorm_lt : ‖w N‖ < 1 := by simpa [V, Metric.mem_ball, dist_zero_right] using hwV
  have hnorm_ge : 1 ≤ ‖w N‖ := by
    rw [hwN, norm_mul, norm_inv, ← div_eq_inv_mul,
      one_le_div (lt_of_lt_of_le hr_pos hc_norm)]
    dsimp only [c, u]
    simp only [↓reduceIte, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ r + 1),
      Real.norm_of_nonneg (by positivity : 0 ≤ r + 2)]
    linarith
  linarith

/-- Continuous `ℂ`-linear parity action of `Circle` on the Fréchet sequence space `ℕ → ℂ`,
fixing even coordinates and rotating odd coordinates by `(g : ℂ)`. -/
@[expose] noncomputable def circleParityAction : Circle →* ((ℕ → ℂ) ≃L[ℂ] (ℕ → ℂ)) where
  toFun g :=
    { toFun := fun u n ↦ (g : ℂ) ^ (n % 2) * u n
      map_add' := fun u v ↦ by ext n; simp [mul_add]
      map_smul' := fun c u ↦ by ext n; simp [smul_eq_mul]; ring
      invFun := fun u n ↦ ((g⁻¹ : Circle) : ℂ) ^ (n % 2) * u n
      left_inv := fun u ↦ by
        ext n
        dsimp only
        rw [← mul_assoc, ← mul_pow, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, one_pow,
          one_mul]
      right_inv := fun u ↦ by
        ext n
        dsimp only
        rw [← mul_assoc, ← mul_pow, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, one_pow,
          one_mul]
      continuous_toFun := continuous_pi fun n ↦ continuous_const.mul (continuous_apply n)
      continuous_invFun := continuous_pi fun n ↦ continuous_const.mul (continuous_apply n) }
  map_one' := by
    ext u n
    change ((1 : Circle) : ℂ) ^ (n % 2) * u n = u n
    simp
  map_mul' g₁ g₂ := by
    ext u n
    change ((g₁ * g₂ : Circle) : ℂ) ^ (n % 2) * u n =
      (g₁ : ℂ) ^ (n % 2) * ((g₂ : ℂ) ^ (n % 2) * u n)
    rw [Circle.coe_mul, mul_pow, mul_assoc]

/-- Evaluation of `circleParityAction`. -/
@[simp, grind =]
theorem circleParityAction_apply (g : Circle) (u : ℕ → ℂ) (n : ℕ) :
    circleParityAction g u n = (g : ℂ) ^ (n % 2) * u n :=
  rfl

/-- Joint continuity of `circleParityAction` on `Circle × (ℕ → ℂ)`. -/
theorem continuous_uncurry_circleParityAction :
    Continuous fun p : Circle × (ℕ → ℂ) ↦ circleParityAction p.1 p.2 :=
  continuous_pi fun n ↦
    ((continuous_subtype_val.comp continuous_fst).pow (n % 2)).mul
      ((continuous_apply n).comp continuous_snd)

/-- Continuous Haar averaging endomorphism of `circleParityAction` on `ℕ → ℂ`. -/
noncomputable def circleParityAverageOp : (ℕ → ℂ) →L[ℂ] (ℕ → ℂ) :=
  haarAverageOpOfContinuousUncurry ℂ (TauCeti.haarProb Circle) circleParityAction
    continuous_uncurry_circleParityAction

/-- The integral of the coordinate inclusion `Circle → ℂ` against normalized Haar measure vanishes
by left invariance at `-1 ∈ Circle`. -/
theorem integral_circle_coe_haarProb :
    ∫ g : Circle, (g : ℂ) ∂(TauCeti.haarProb Circle) = 0 := by
  let m1 : Circle := Circle.exp Real.pi
  have hm1 : (m1 : ℂ) = -1 := by rw [Circle.coe_exp, Complex.exp_pi_mul_I]
  have hshift :=
    integral_mul_left_eq_self (μ := TauCeti.haarProb Circle) (fun g : Circle ↦ (g : ℂ)) m1
  have hneg :
      (fun g : Circle ↦ ((m1 * g : Circle) : ℂ)) = fun g : Circle ↦ -(g : ℂ) := by
    ext g
    rw [Circle.coe_mul, hm1, neg_one_mul]
  rw [hneg, integral_neg] at hshift
  have h2 : (2 : ℂ) * ∫ g : Circle, (g : ℂ) ∂(TauCeti.haarProb Circle) = 0 := by
    linear_combination -hshift
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Explicit coordinate formula for `circleParityAverageOp`: it projects onto the even
coordinates. -/
theorem circleParityAverageOp_apply (u : ℕ → ℂ) (n : ℕ) :
    circleParityAverageOp u n = if Even n then u n else 0 := by
  let φ : StrongDual ℂ (ℕ → ℂ) := ContinuousLinearMap.proj n
  have hdual :
      φ (circleParityAverageOp u) =
        ∫ g : Circle, (g : ℂ) ^ (n % 2) * u n ∂(TauCeti.haarProb Circle) := by
    rw [circleParityAverageOp, haarAverageOpOfContinuousUncurry_def]
    exact dual_haarAverageOp ℂ (TauCeti.haarProb Circle) circleParityAction _ _ u φ
  have heval :
      circleParityAverageOp u n =
        (∫ g : Circle, (g : ℂ) ^ (n % 2) ∂(TauCeti.haarProb Circle)) * u n := by
    simpa [φ, integral_mul_const] using hdual
  rw [heval]
  rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
  · have hev : Even n := Nat.even_iff.mpr h0
    simp [h0, hev]
  · have hodd : ¬ Even n := by
      rw [Nat.even_iff, h1]
      exact one_ne_zero
    simp [h1, hodd, integral_circle_coe_haarProb]

/-- Characterization of the closed invariant subspace $H^0(\mathrm{Circle}, \mathbb{N} \to
\mathbb{C})$ for `circleParityAction`: vectors supported on even indices. -/
theorem mem_invariantSubmodule_circleParityAction_iff (u : ℕ → ℂ) :
    u ∈ invariantSubmodule circleParityAction ↔ ∀ n, Odd n → u n = 0 := by
  refine ⟨fun hu n hn ↦ ?_, fun hu g ↦ ?_⟩
  · have hpi := congr_fun (hu (Circle.exp Real.pi)) n
    have hmod : n % 2 = 1 := Nat.odd_iff.mp hn
    have hm1 : ((Circle.exp Real.pi : Circle) : ℂ) = -1 := by
      rw [Circle.coe_exp, Complex.exp_pi_mul_I]
    simp only [circleParityAction_apply, hmod, pow_one, hm1, neg_one_mul] at hpi
    have h2 : (2 : ℂ) * u n = 0 := by linear_combination -hpi
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  · ext n
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
    · simp [h0]
    · have hu0 : u n = 0 := hu n (Nat.odd_iff.mpr h1)
      simp [hu0]

/-- Characterization of $\ker(\Phi_{\mathrm{Circle}})$ for `circleParityAction`: vectors
supported on odd indices. -/
theorem mem_ker_circleParityAverageOp_iff (u : ℕ → ℂ) :
    u ∈ LinearMap.ker (circleParityAverageOp : (ℕ → ℂ) →ₗ[ℂ] (ℕ → ℂ)) ↔
      ∀ n, Even n → u n = 0 := by
  rw [LinearMap.mem_ker]
  refine ⟨fun h n hn ↦ ?_, fun h ↦ ?_⟩
  · have h0 := congr_fun h n
    change circleParityAverageOp u n = 0 at h0
    simpa [circleParityAverageOp_apply, hn] using h0
  · ext n
    change circleParityAverageOp u n = 0
    rw [circleParityAverageOp_apply]
    split_ifs with hn
    · exact h n hn
    · rfl

/-- For `circleParityAction`, the algebraic difference span already equals the kernel of
`circleParityAverageOp`. -/
theorem differenceSpan_circleParityAction_eq_ker :
    differenceSpan circleParityAction =
      LinearMap.ker (circleParityAverageOp : (ℕ → ℂ) →ₗ[ℂ] (ℕ → ℂ)) := by
  apply le_antisymm
  · rw [circleParityAverageOp, haarAverageOpOfContinuousUncurry_def,
      ker_haarAverageOp_eq_topologicalClosure]
    exact Submodule.le_topologicalClosure _
  · intro u hu
    have hu_even := (mem_ker_circleParityAverageOp_iff u).mp hu
    let v : ℕ → ℂ := ((2 : ℂ)⁻¹) • u
    let g : Circle := Circle.exp Real.pi
    have h_eq : v - circleParityAction g v = u := by
      ext n
      rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
      · have hu0 : u n = 0 := hu_even n (Nat.even_iff.mpr h0)
        simp [v, hu0]
      · have hg : (g : ℂ) = -1 := by rw [Circle.coe_exp, Complex.exp_pi_mul_I]
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, circleParityAction_apply, h1, pow_one,
          hg, v]
        ring
    rw [← h_eq]
    exact sub_map_mem_differenceSpan circleParityAction v g

/-- Non-degeneracy properties for `circleParityAction`: `circleParityAverageOp` is an idempotent
continuous projection with infinite linearly independent families in both $H^0$ and
$\ker(\Phi_{\mathrm{Circle}})$. -/
theorem nontrivial_circleParity_invariants_and_ker :
    IsIdempotentElem circleParityAverageOp ∧
      Nontrivial (invariantSubmodule circleParityAction) ∧
      Nontrivial (LinearMap.ker (circleParityAverageOp : (ℕ → ℂ) →ₗ[ℂ] (ℕ → ℂ))) ∧
      LinearIndependent ℂ (fun k : ℕ ↦
        (⟨Pi.single (2 * k) (1 : ℂ), (mem_invariantSubmodule_circleParityAction_iff _).mpr
          fun n hn ↦ by
            have hne : n ≠ 2 * k := fun h ↦ by
              subst h
              exact Nat.not_odd_iff_even.mpr (even_two_mul k) hn
            exact Pi.single_eq_of_ne hne 1⟩ : invariantSubmodule circleParityAction)) := by
  have hidem : IsIdempotentElem circleParityAverageOp := by
    rw [circleParityAverageOp, haarAverageOpOfContinuousUncurry_def]
    exact isIdempotentElem_haarAverageOp_of_isProbabilityMeasure ℂ (TauCeti.haarProb Circle)
      circleParityAction _ _
  have hev0 :
      Pi.single 0 (1 : ℂ) ∈ invariantSubmodule circleParityAction :=
    (mem_invariantSubmodule_circleParityAction_iff _).mpr fun n hn ↦ by
      have hne : n ≠ 0 := fun h ↦ by subst h; exact Nat.not_odd_zero hn
      exact Pi.single_eq_of_ne hne 1
  have hodd1 :
      Pi.single 1 (1 : ℂ) ∈ LinearMap.ker (circleParityAverageOp : (ℕ → ℂ) →ₗ[ℂ] (ℕ → ℂ)) :=
    (mem_ker_circleParityAverageOp_iff _).mpr fun n hn ↦ by
      have hne : n ≠ 1 := fun h ↦ by subst h; exact Nat.not_even_one hn
      exact Pi.single_eq_of_ne hne 1
  have hnt_inv : Nontrivial (invariantSubmodule circleParityAction) := by
    refine ⟨⟨Pi.single 0 (1 : ℂ), hev0⟩, 0, fun h ↦ ?_⟩
    have h0 := congr_fun (congrArg Subtype.val h) 0
    simp at h0
  have hnt_ker :
      Nontrivial (LinearMap.ker (circleParityAverageOp : (ℕ → ℂ) →ₗ[ℂ] (ℕ → ℂ))) := by
    refine ⟨⟨Pi.single 1 (1 : ℂ), hodd1⟩, 0, fun h ↦ ?_⟩
    have h1 := congr_fun (congrArg Subtype.val h) 1
    simp at h1
  have hli :
      LinearIndependent ℂ (fun k : ℕ ↦
        (⟨Pi.single (2 * k) (1 : ℂ), (mem_invariantSubmodule_circleParityAction_iff _).mpr
          fun n hn ↦ by
            have hne : n ≠ 2 * k := fun h ↦ by
              subst h
              exact Nat.not_odd_iff_even.mpr (even_two_mul k) hn
            exact Pi.single_eq_of_ne hne 1⟩ : invariantSubmodule circleParityAction)) := by
    refine LinearIndependent.of_comp (invariantSubmodule circleParityAction).subtype ?_
    refine linearIndependent_iff'.mpr fun s c hc i hi ↦ ?_
    have hval := congr_fun hc (2 * i)
    have hiff : ∀ k : ℕ, 2 * i = 2 * k ↔ k = i := fun k ↦ by omega
    simpa [Finset.sum_apply, Pi.single_apply, hiff, hi] using hval
  exact ⟨hidem, hnt_inv, hnt_ker, hli⟩

/-- On the non-normable Fréchet space `ℕ → ℂ`, `circleParityAverageOp` also agrees with the
bornological sequential construction `haarAverageOpOfFirstCountable`. -/
theorem circleParityAverageOp_eq_firstCountable :
    circleParityAverageOp =
      haarAverageOpOfFirstCountable ℂ (TauCeti.haarProb Circle) circleParityAction
        (fun _ ↦ continuous_uncurry_circleParityAction.comp
          (continuous_id.prodMk continuous_const))
        (equicontinuous_of_continuous_uncurry
          continuous_uncurry_circleParityAction).isSeqEquicontinuous := by
  ext u
  rfl

/-- Explicit evaluation of the norm isomorphism `coinvariantNormEquiv` on the non-normable Fréchet
space `ℕ → ℂ`: it sends the coset of any sequence `u` to its even-coordinate projection. -/
theorem coinvariantNormEquiv_circleParity_eval (u : ℕ → ℂ) (n : ℕ) :
    ((coinvariantNormEquiv ℂ (TauCeti.haarProb Circle) circleParityAction
      (fun _ ↦ continuous_uncurry_circleParityAction.comp
        (continuous_id.prodMk continuous_const))
      (Or.inl (equicontinuous_of_continuous_uncurry continuous_uncurry_circleParityAction))
      (Submodule.Quotient.mk u) : invariantSubmodule circleParityAction) : ℕ → ℂ) n =
      if Even n then u n else 0 := by
  rw [coinvariantNormEquiv_apply_mk, haarAverageToInvariant_apply]
  exact circleParityAverageOp_apply u n

end FrechetParityExample

section IncompleteQuasiCompleteSharpness

private lemma two_sub_circle_mul_ne_zero (g z : Circle) : (2 : ℂ) - (g : ℂ) * (z : ℂ) ≠ 0 := by
  intro h0
  have heq : (g : ℂ) * (z : ℂ) = 2 := (sub_eq_zero.mp h0).symm
  have hnorm : ‖(g : ℂ) * (z : ℂ)‖ = 1 := by
    rw [norm_mul, Circle.norm_coe, Circle.norm_coe, mul_one]
  rw [heq] at hnorm
  norm_num at hnorm

/-- The translated Cauchy-type kernel $z \mapsto (2 - g z)^{-1}$ in
$C(\mathrm{Circle}, \mathbb{C})$. -/
@[expose] noncomputable def circleShiftKernelFun (g : Circle) : C(Circle, ℂ) where
  toFun z := (2 - (g : ℂ) * (z : ℂ))⁻¹
  continuous_toFun :=
    (continuous_const.sub (continuous_const.mul continuous_subtype_val)).inv₀ fun z h0 ↦ by
      have heq : (g : ℂ) * (z : ℂ) = 2 := (sub_eq_zero.mp h0).symm
      have hnorm : ‖(g : ℂ) * (z : ℂ)‖ = 1 := by
        rw [norm_mul, Circle.norm_coe, mem_sphere_zero_iff_norm.mp z.2, mul_one]
      rw [heq] at hnorm
      norm_num at hnorm

/-- Evaluation of `circleShiftKernelFun`. -/
@[simp, grind =]
theorem circleShiftKernelFun_apply (g z : Circle) :
    circleShiftKernelFun g z = (2 - (g : ℂ) * (z : ℂ))⁻¹ :=
  rfl

/-- The `Circle`-invariant linear span of the translates of `circleShiftKernelFun 1` inside
$C(\mathrm{Circle}, \mathbb{C})$, equipped with the supremum norm (hence Hausdorff, locally
convex, and bornological, yet non-quasi-complete). -/
noncomputable def incompleteCircleSpan : Submodule ℂ C(Circle, ℂ) :=
  Submodule.span ℂ (Set.range circleShiftKernelFun)

/-- Isometric translation map on $C(\mathrm{Circle}, \mathbb{C})$ given by
$f \mapsto (z \mapsto f(g z))$. -/
@[expose] noncomputable def circleShiftCMap (g : Circle) (f : C(Circle, ℂ)) : C(Circle, ℂ) where
  toFun z := f (g * z)
  continuous_toFun := f.continuous.comp (continuous_const.mul continuous_id)

/-- Evaluation of `circleShiftCMap`. -/
@[simp, grind =]
theorem circleShiftCMap_apply (g : Circle) (f : C(Circle, ℂ)) (z : Circle) :
    circleShiftCMap g f z = f (g * z) :=
  rfl

/-- `circleShiftCMap g` leaves `incompleteCircleSpan` invariant. -/
theorem circleShiftCMap_mem_incompleteCircleSpan (g : Circle) {f : C(Circle, ℂ)}
    (hf : f ∈ incompleteCircleSpan) :
    circleShiftCMap g f ∈ incompleteCircleSpan := by
  refine Submodule.span_induction
    (p := fun u _ ↦ circleShiftCMap g u ∈ incompleteCircleSpan) ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨k, rfl⟩
    have heq : circleShiftCMap g (circleShiftKernelFun k) = circleShiftKernelFun (k * g) := by
      ext z
      simp [mul_assoc]
    rw [heq]
    exact Submodule.subset_span ⟨k * g, rfl⟩
  · convert incompleteCircleSpan.zero_mem
    ext z
    rfl
  · intro x y _ _ hx hy
    have hadd : circleShiftCMap g (x + y) = circleShiftCMap g x + circleShiftCMap g y := by
      ext z; rfl
    rw [hadd]
    exact incompleteCircleSpan.add_mem hx hy
  · intro c x _ hx
    have hsmul : circleShiftCMap g (c • x) = c • circleShiftCMap g x := by
      ext z; rfl
    rw [hsmul]
    exact incompleteCircleSpan.smul_mem c hx

/-- `circleShiftCMap g` is continuous on $C(\mathrm{Circle}, \mathbb{C})$. -/
theorem continuous_circleShiftCMap (g : Circle) : Continuous (circleShiftCMap g) := by
  let L : C(Circle, ℂ) →ₗ[ℂ] C(Circle, ℂ) :=
    { toFun := circleShiftCMap g
      map_add' := fun _ _ ↦ by ext z; rfl
      map_smul' := fun _ _ ↦ by ext z; rfl }
  refine (L.mkContinuous 1 fun f ↦ ?_).continuous
  rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg f)]
  exact fun z ↦ f.norm_coe_le_norm (g * z)

/-- Continuous linear translation action of `Circle` on `incompleteCircleSpan`. -/
@[expose] noncomputable def circleShiftSubmoduleAction :
    Circle →* (↥incompleteCircleSpan ≃L[ℂ] ↥incompleteCircleSpan) where
  toFun g :=
    { toFun := fun u ↦ ⟨circleShiftCMap g u.1, circleShiftCMap_mem_incompleteCircleSpan g u.2⟩
      map_add' := fun _ _ ↦ by ext z; rfl
      map_smul' := fun _ _ ↦ by ext z; rfl
      invFun := fun u ↦ ⟨circleShiftCMap g⁻¹ u.1, circleShiftCMap_mem_incompleteCircleSpan g⁻¹ u.2⟩
      left_inv := fun u ↦ by
        ext z
        simp [← mul_assoc]
      right_inv := fun u ↦ by
        ext z
        simp [← mul_assoc]
      continuous_toFun :=
        ((continuous_circleShiftCMap g).comp continuous_subtype_val).subtype_mk _
      continuous_invFun :=
        ((continuous_circleShiftCMap g⁻¹).comp continuous_subtype_val).subtype_mk _ }
  map_one' := by
    ext u z
    change circleShiftCMap 1 u.1 z = u.1 z
    simp
  map_mul' g₁ g₂ := by
    ext u z
    change circleShiftCMap (g₁ * g₂) u.1 z = circleShiftCMap g₁ (circleShiftCMap g₂ u.1) z
    simp [mul_comm g₁ g₂, mul_assoc]

/-- Evaluation of `circleShiftSubmoduleAction`. -/
@[simp, grind =]
theorem circleShiftSubmoduleAction_apply (g : Circle) (u : ↥incompleteCircleSpan) (z : Circle) :
    ((circleShiftSubmoduleAction g u : ↥incompleteCircleSpan) : C(Circle, ℂ)) z =
      (u : C(Circle, ℂ)) (g * z) :=
  rfl

/-- Joint continuity of `circleShiftSubmoduleAction` on `Circle × ↥incompleteCircleSpan`, showing
that both the uniform equicontinuity condition and the bornological sequential condition hold. -/
theorem continuous_uncurry_circleShiftSubmoduleAction :
    Continuous fun p : Circle × ↥incompleteCircleSpan ↦ circleShiftSubmoduleAction p.1 p.2 := by
  have h_ambient : Continuous fun p : Circle × C(Circle, ℂ) ↦ circleShiftCMap p.1 p.2 := by
    rw [Metric.continuous_iff]
    rintro ⟨g₀, f₀⟩ ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := f₀.uniform_continuity (ε / 2) (half_pos hε)
    refine ⟨min δ (ε / 2), lt_min hδ_pos (half_pos hε), ?_⟩
    rintro ⟨g, f⟩ hdist
    have hg_lt : dist g g₀ < δ :=
      ((le_max_left (dist g g₀) (dist f f₀)).trans_lt hdist).trans_le (min_le_left _ _)
    have hf_lt : dist f f₀ < ε / 2 :=
      ((le_max_right (dist g g₀) (dist f f₀)).trans_lt hdist).trans_le (min_le_right _ _)
    rw [dist_eq_norm, ContinuousMap.norm_lt_iff _ hε]
    intro x
    have hgx_dist : dist (g * x) (g₀ * x) = dist g g₀ := by
      change dist ((g * x : Circle) : ℂ) ((g₀ * x : Circle) : ℂ) = dist (g : ℂ) (g₀ : ℂ)
      rw [Complex.dist_eq, Complex.dist_eq, Circle.coe_mul, Circle.coe_mul, ← sub_mul, norm_mul,
        Circle.norm_coe, mul_one]
    have h1 : ‖f (g * x) - f₀ (g * x)‖ ≤ dist f f₀ := by
      simpa only [dist_eq_norm, ContinuousMap.sub_apply] using (f - f₀).norm_coe_le_norm (g * x)
    have h2 : ‖f₀ (g * x) - f₀ (g₀ * x)‖ < ε / 2 :=
      dist_eq_norm (f₀ (g * x)) (f₀ (g₀ * x)) ▸ hδ (hgx_dist.trans_lt hg_lt)
    calc ‖circleShiftCMap g f x - circleShiftCMap g₀ f₀ x‖
        = ‖(f (g * x) - f₀ (g * x)) + (f₀ (g * x) - f₀ (g₀ * x))‖ := by
            simp
      _ ≤ ‖f (g * x) - f₀ (g * x)‖ + ‖f₀ (g * x) - f₀ (g₀ * x)‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add (h1.trans_lt hf_lt) h2
      _ = ε := add_halves ε
  change Continuous fun p : Circle × ↥incompleteCircleSpan ↦
      (⟨circleShiftCMap p.1 p.2.1, circleShiftCMap_mem_incompleteCircleSpan p.1 p.2.2⟩ :
        ↥incompleteCircleSpan)
  refine Continuous.subtype_mk ?_ _
  exact h_ambient.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))

private lemma integral_circleShiftKernel_re_pos :
    0 < (∫ g : Circle, circleShiftKernelFun 1 g ∂(TauCeti.haarProb Circle)).re := by
  let μ := TauCeti.haarProb Circle
  let f : Circle → ℂ := fun g ↦ circleShiftKernelFun 1 g
  have hf_cont : Continuous f := (circleShiftKernelFun 1).continuous
  have hf_int : Integrable f μ :=
    hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hre : (∫ g : Circle, f g ∂μ).re = ∫ g : Circle, (f g).re ∂μ := by
    simpa using (Complex.reCLM.integral_comp_comm hf_int).symm
  rw [hre]
  have hle : ∀ g : Circle, (1 / 9 : ℝ) ≤ (f g).re := by
    intro g
    have hre_f : (f g).re = (2 - (g : ℂ).re) / Complex.normSq (2 - (g : ℂ)) := by
      change ((2 - ((1 : Circle) : ℂ) * (g : ℂ))⁻¹).re = _
      simp only [Circle.coe_one, one_mul, Complex.inv_re, Complex.sub_re, Complex.re_ofNat]
    have hgre : |(g : ℂ).re| ≤ 1 := by
      simpa only [Circle.norm_coe] using Complex.abs_re_le_norm (g : ℂ)
    have hnum : 1 ≤ 2 - (g : ℂ).re := by linarith [(abs_le.mp hgre).2]
    have hnsq_pos : 0 < Complex.normSq (2 - (g : ℂ)) := by
      have hne : (2 : ℂ) - (g : ℂ) ≠ 0 := by
        simpa only [Circle.coe_one, one_mul] using two_sub_circle_mul_ne_zero 1 g
      exact Complex.normSq_pos.mpr hne
    have hnorm_le : ‖(2 : ℂ) - (g : ℂ)‖ ≤ 3 := by
      calc ‖(2 : ℂ) - (g : ℂ)‖ ≤ ‖(2 : ℂ)‖ + ‖(g : ℂ)‖ := norm_sub_le _ _
        _ = 3 := by norm_num [Circle.norm_coe]
    have hnsq_le : Complex.normSq (2 - (g : ℂ)) ≤ 9 := by
      rw [Complex.normSq_eq_norm_sq]
      nlinarith [norm_nonneg ((2 : ℂ) - (g : ℂ))]
    rw [hre_f]
    exact div_le_div₀ (by linarith) hnum hnsq_pos hnsq_le
  have hre_int : Integrable (fun g : Circle ↦ (f g).re) μ :=
    (Complex.continuous_re.comp hf_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hmono : (1 / 9 : ℝ) ≤ ∫ g : Circle, (f g).re ∂μ := by
    calc (1 / 9 : ℝ)
        = ∫ _ : Circle, (1 / 9 : ℝ) ∂μ := by simp
      _ ≤ ∫ g : Circle, (f g).re ∂μ :=
          integral_mono (integrable_const _) hre_int hle
  linarith

private lemma circle_exp_inv_succ_inj :
    Injective fun k : ℕ ↦ (Circle.exp (((k + 1 : ℕ) : ℝ)⁻¹) : ℂ) := by
  intro k₁ k₂ h
  have hIcc : ∀ k : ℕ, (((k + 1 : ℕ) : ℝ)⁻¹) ∈ Icc (0 : ℝ) 1 := fun k ↦
    ⟨inv_nonneg.mpr (by positivity),
      inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))⟩
  have hlt : (1 : ℝ) - 0 < 2 * Real.pi := by linarith [Real.two_le_pi]
  have hinv_eq : (((k₁ + 1 : ℕ) : ℝ)⁻¹) = (((k₂ + 1 : ℕ) : ℝ)⁻¹) :=
    (Circle.exp_injOn_Icc hlt) (hIcc k₁) (hIcc k₂) (Subtype.ext h)
  exact Nat.succ_injective (Nat.cast_injective (inv_injective hinv_eq))

/-- **Sharpness counterexample for `QuasiCompleteSpace`**: `incompleteCircleSpan` is a Hausdorff,
locally convex, normed (hence bornological) `ℂ`-vector space equipped with a jointly continuous
`Circle`-action by linear topological automorphisms (satisfying both equicontinuity and sequential
equicontinuity), yet the Haar average dual integral of `circleShiftKernelFun 1` is not realized
by any vector in `incompleteCircleSpan`. -/
theorem exists_not_haarAverage_pt_incompleteCircleSpan :
    ∃ u₀ : ↥incompleteCircleSpan, ¬ ∃ v : ↥incompleteCircleSpan,
      ∀ φ : StrongDual ℂ ↥incompleteCircleSpan,
        φ v = ∫ g : Circle, φ (circleShiftSubmoduleAction g u₀) ∂(TauCeti.haarProb Circle) := by
  let u₀ : ↥incompleteCircleSpan :=
    ⟨circleShiftKernelFun 1, Submodule.subset_span ⟨1, rfl⟩⟩
  refine ⟨u₀, fun ⟨v, hv⟩ ↦ ?_⟩
  let μ := TauCeti.haarProb Circle
  let c : ℂ := ∫ g : Circle, circleShiftKernelFun 1 g ∂μ
  have hc_ne : c ≠ 0 := by
    intro h0
    have hre := integral_circleShiftKernel_re_pos
    change 0 < c.re at hre
    rw [h0, Complex.zero_re] at hre
    exact lt_irrefl 0 hre
  have hv_const : ∀ z : Circle, (v : C(Circle, ℂ)) z = c := by
    intro z
    let ev : StrongDual ℂ ↥incompleteCircleSpan :=
      LinearMap.mkContinuous
        { toFun := fun u ↦ (u : C(Circle, ℂ)) z
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
        1
        fun u ↦ by
          rw [one_mul]
          exact (u : C(Circle, ℂ)).norm_coe_le_norm z
    have hev := hv ev
    change (v : C(Circle, ℂ)) z =
        ∫ g : Circle, (circleShiftSubmoduleAction g u₀ : C(Circle, ℂ)) z ∂μ at hev
    have hkern :
        (fun g : Circle ↦ (circleShiftSubmoduleAction g u₀ : C(Circle, ℂ)) z) =
          fun g : Circle ↦ circleShiftKernelFun 1 (g * z) := by
      ext g
      rfl
    rw [hev, hkern]
    exact integral_mul_right_eq_self (μ := μ) (fun g : Circle ↦ circleShiftKernelFun 1 g) z
  obtain ⟨a, ha⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).mp v.2
  let s : Finset Circle := a.support
  have hsum : ∀ z : Circle, c = ∑ g ∈ s, a g * (2 - (g : ℂ) * (z : ℂ))⁻¹ := by
    intro z
    have hz := congrArg (fun f : C(Circle, ℂ) ↦ f z) ha.symm
    rw [hv_const z] at hz
    simpa [Finsupp.sum, s, smul_eq_mul] using hz
  classical
  let P : Polynomial ℂ :=
    Polynomial.C c * ∏ g ∈ s, (Polynomial.C 2 - Polynomial.C (g : ℂ) * Polynomial.X) -
      ∑ g ∈ s, Polynomial.C (a g) *
        ∏ h ∈ s.erase g, (Polynomial.C 2 - Polynomial.C (h : ℂ) * Polynomial.X)
  have hP_eval : ∀ z : Circle, P.eval (z : ℂ) = 0 := by
    intro z
    let D : ℂ := ∏ g ∈ s, (2 - (g : ℂ) * (z : ℂ))
    have hD_term :
        ∀ g ∈ s, D * (2 - (g : ℂ) * (z : ℂ))⁻¹ =
          ∏ h ∈ s.erase g, (2 - (h : ℂ) * (z : ℂ)) := by
      intro g hg
      have hne := two_sub_circle_mul_ne_zero g z
      have hfac : (2 - (g : ℂ) * (z : ℂ)) * ∏ h ∈ s.erase g, (2 - (h : ℂ) * (z : ℂ)) = D :=
        Finset.mul_prod_erase s (fun h : Circle ↦ 2 - (h : ℂ) * (z : ℂ)) hg
      rw [← hfac, mul_assoc, mul_comm (∏ h ∈ s.erase g, _) _, ← mul_assoc,
        mul_inv_cancel₀ hne, one_mul]
    have hmul :
        c * D = ∑ g ∈ s, a g * ∏ h ∈ s.erase g, (2 - (h : ℂ) * (z : ℂ)) := by
      calc c * D
          = (∑ g ∈ s, a g * (2 - (g : ℂ) * (z : ℂ))⁻¹) * D := by rw [← hsum z]
        _ = ∑ g ∈ s, a g * (D * (2 - (g : ℂ) * (z : ℂ))⁻¹) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun g _ ↦ by ring
        _ = ∑ g ∈ s, a g * ∏ h ∈ s.erase g, (2 - (h : ℂ) * (z : ℂ)) := by
            refine Finset.sum_congr rfl fun g hg ↦ by rw [hD_term g hg]
    dsimp only [P]
    rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X]
    exact sub_eq_zero.mpr hmul
  have hP_zero : P = 0 := by
    by_contra hP_ne
    let Z : Finset ℂ :=
      (Finset.range (P.natDegree + 1)).image fun k : ℕ ↦ (Circle.exp (((k + 1 : ℕ) : ℝ)⁻¹) : ℂ)
    have hZ_sub : Z.val ⊆ P.roots := by
      rw [Multiset.subset_iff]
      rintro w hw
      rcases Finset.mem_image.mp (Finset.mem_val.mp hw) with ⟨k, _, rfl⟩
      exact (Polynomial.mem_roots hP_ne).mpr (hP_eval _)
    have hle := Polynomial.card_le_degree_of_subset_roots hZ_sub
    have hcard : Z.card = P.natDegree + 1 := by
      rw [Finset.card_image_of_injective _ circle_exp_inv_succ_inj, Finset.card_range]
    omega
  have ha_zero : ∀ g₀ ∈ s, a g₀ = 0 := by
    intro g₀ hg₀
    let z₀ : ℂ := 2 * (g₀ : ℂ)⁻¹
    have hg₀_nz : (g₀ : ℂ) ≠ 0 := Circle.coe_ne_zero g₀
    have hprod_zero :
        ∏ g ∈ s, (2 - (g : ℂ) * z₀) = 0 := by
      refine Finset.prod_eq_zero hg₀ ?_
      dsimp only [z₀]
      rw [← mul_assoc, mul_comm (g₀ : ℂ) 2, mul_assoc, mul_inv_cancel₀ hg₀_nz, mul_one, sub_self]
    have hother_zero :
        ∀ g ∈ s, g ≠ g₀ → ∏ h ∈ s.erase g, (2 - (h : ℂ) * z₀) = 0 := by
      intro g hg hne
      refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne.symm, hg₀⟩) ?_
      dsimp only [z₀]
      rw [← mul_assoc, mul_comm (g₀ : ℂ) 2, mul_assoc, mul_inv_cancel₀ hg₀_nz, mul_one, sub_self]
    have hev0 := congrArg (Polynomial.evalRingHom z₀) hP_zero
    simp only [P, map_sub, map_mul, map_prod, map_sum, Polynomial.coe_evalRingHom,
      Polynomial.eval_C, Polynomial.eval_X, map_zero] at hev0
    rw [hprod_zero, mul_zero, zero_sub, neg_eq_zero,
      Finset.sum_eq_single g₀ (fun g hg hne ↦ by rw [hother_zero g hg hne, mul_zero])
        (fun habs ↦ absurd hg₀ habs)] at hev0
    have hprod_ne : ∏ h ∈ s.erase g₀, (2 - (h : ℂ) * z₀) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro h hh hzero
      have hne : h ≠ g₀ := (Finset.mem_erase.mp hh).1
      have hmul : (h : ℂ) * (2 * (g₀ : ℂ)⁻¹) = 2 := (sub_eq_zero.mp hzero).symm
      have h_eq : (h : ℂ) = (g₀ : ℂ) := by
        field_simp at hmul
        exact hmul
      exact hne (Subtype.ext h_eq)
    exact (mul_eq_zero.mp hev0).resolve_right hprod_ne
  have hc0 : c = 0 := by
    rw [hsum 1]
    exact Finset.sum_eq_zero fun g hg ↦ by rw [ha_zero g hg, zero_mul]
  exact hc_ne hc0

/-- `incompleteCircleSpan` fails to be quasi-complete over `ℂ` (via contrapositive of
`existsUnique_haarAverage_pt`). -/
theorem not_quasiCompleteSpace_incompleteCircleSpan :
    ¬ QuasiCompleteSpace ℂ ↥incompleteCircleSpan := by
  intro hqc
  obtain ⟨u₀, hu₀⟩ := exists_not_haarAverage_pt_incompleteCircleSpan
  have hρ :
      ∀ u : ↥incompleteCircleSpan,
        Continuous fun g : Circle ↦ circleShiftSubmoduleAction g u :=
    fun u ↦ continuous_uncurry_circleShiftSubmoduleAction.comp
      (continuous_id.prodMk continuous_const)
  obtain ⟨v, hv, -⟩ :=
    existsUnique_haarAverage_pt ℂ (TauCeti.haarProb Circle) circleShiftSubmoduleAction hρ u₀
  exact hu₀ ⟨v, hv⟩

end IncompleteQuasiCompleteSharpness

end ExamplesAndCounterexamples

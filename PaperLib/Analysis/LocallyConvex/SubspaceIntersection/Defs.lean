/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.Completion
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_1_5.StrictInductive
public import PaperLib.SetTheory.BanachBiorthogonalConsistency.Biorthogonal
public import Mathlib.SetTheory.Cardinal.Basic
public import TauCeti.Analysis.LocallyConvex.FinalTopology

import PaperLib.Analysis.LocallyConvex.InductiveSeminorms
import PaperLib.Topology.Algebra.Group.BirkhoffKakutani
import Mathlib.Analysis.Real.Cardinality
import Mathlib.SetTheory.Cardinal.Regular

/-!
# F-Spaces, LF-Spaces, Countable Subspace Intersection, and TVS Markushevich Bases

This module defines the foundational notions for countable intersection of closed linear subspaces
(property `(C₀)`) in topological vector spaces:

1. **F-spaces (`PaperLib.TVS.IsFSpace`)**: complete, Hausdorff, first-countable (hence metrizable
   by a right-invariant complete metric via Birkhoff–Kakutani) topological vector spaces over a
   nontrivially normed field `𝕜`, without local convexity assumptions, together with normed and
   Fréchet embeddings, closed-subspace and countable-product permanence, and concrete separation
   witnesses (`EuclideanSpace 𝕜 (Fin 2)` vs. `TauCeti.finiteSupportL2 𝕜` and `ℝ → ℂ`).
2. **Separable-step LF-spaces (`PaperLib.TVS.HasSeparableSteps`)**: Hausdorff countable locally
   convex inductive limits `E = ⋃ n, step n` of separable Fréchet spaces equipped with
   `TauCeti.finalLocallyConvexTopology`, bridged directly to `IsLFSpace` from
   `PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_1_5.StrictInductive`.
3. **Subspace intersection properties (`PaperLib.Submodule.HasSubspaceIntersectionCard` and
   `PaperLib.Submodule.HasCountableSubspaceIntersection`)**: the universe-polymorphic cardinal
   `(C_κ)` and countable `(C₀)` properties asserting that every intersection of closed linear
   subspaces reduces to a subcollection of bounded cardinality or countable size, together with
   monotonicity and indexed intersection characterizations `iff_iInter`.
4. **General TVS biorthogonal and Markushevich systems (`PaperLib.TVS.IsBiorthogonal` and
   `PaperLib.TVS.IsMarkushevichBasis`)**: topological vector space generalizations over arbitrary
   topological semirings without `[DecidableEq]` binders, bridged to
   `NormedSpace.IsMarkushevichBasis`.

## Main definitions

- `PaperLib.TVS.IsFSpace`: complete, Hausdorff, first-countable uniform topological vector spaces.
- `PaperLib.TVS.HasSeparableSteps`: Hausdorff countable locally convex inductive limits of
  separable Fréchet spaces.
- `PaperLib.Submodule.HasSubspaceIntersectionCard`: cardinal subspace intersection property
  `(C_κ)`.
- `PaperLib.Submodule.HasCountableSubspaceIntersection`: countable subspace intersection property
  `(C₀)`.
- `PaperLib.TVS.IsBiorthogonal`: continuous biorthogonal systems in topological modules.
- `PaperLib.TVS.IsMarkushevichBasis`: Markushevich bases (M-bases) in topological modules.

## Main results

- `PaperLib.TVS.isFSpace_iff`,
  `PaperLib.TVS.IsFSpace.exists_rightInvariant_complete_metricSpace`,
  `PaperLib.TVS.IsFSpace.of_rightInvariant_metricSpace`, `PaperLib.TVS.IsFSpace.of_normed`,
  `PaperLib.IsFrechetSpace.isFSpace`, `PaperLib.TVS.IsFSpace.submodule_of_isClosed`,
  `PaperLib.TVS.IsFSpace.prod`, `PaperLib.TVS.IsFSpace.pi`,
  `PaperLib.TVS.isFSpace_euclideanSpace_fin_two`,
  `PaperLib.TVS.not_isFSpace_finiteSupportL2`, `PaperLib.TVS.not_isFSpace_real_pi_complex`.
- `PaperLib.TVS.hasSeparableSteps_def`, `PaperLib.TVS.hasSeparableSteps_iff`,
  `PaperLib.TVS.HasSeparableSteps.t2Space`, `PaperLib.TVS.HasSeparableSteps.toIsLFSpace`,
  `PaperLib.TVS.HasSeparableSteps.of_finalLocallyConvexTopology`,
  `PaperLib.TVS.HasSeparableSteps.isTopologicalAddGroup`,
  `PaperLib.TVS.HasSeparableSteps.continuousSMul`,
  `PaperLib.TVS.HasSeparableSteps.locallyConvexSpace`,
  `PaperLib.TVS.HasSeparableSteps.polynormableSpace`.
- `PaperLib.Submodule.hasSubspaceIntersectionCard_def`,
  `PaperLib.Submodule.hasSubspaceIntersectionCard_iff`,
  `PaperLib.Submodule.hasCountableSubspaceIntersection_def`,
  `PaperLib.Submodule.hasCountableSubspaceIntersection_iff`,
  `PaperLib.Submodule.hasCountableSubspaceIntersection_iff_hasSubspaceIntersectionCard_aleph0`,
  `PaperLib.Submodule.HasSubspaceIntersectionCard.mono`,
  `PaperLib.Submodule.HasSubspaceIntersectionCard.iInter`,
  `PaperLib.Submodule.hasSubspaceIntersectionCard_iff_iInter`,
  `PaperLib.Submodule.HasCountableSubspaceIntersection.iInter`,
  `PaperLib.Submodule.hasCountableSubspaceIntersection_iff_iInter`.
- `PaperLib.TVS.isBiorthogonal_def`, `PaperLib.TVS.isBiorthogonal_iff`,
  `PaperLib.TVS.isMarkushevichBasis_def`, `PaperLib.TVS.isMarkushevichBasis_iff`,
  `PaperLib.TVS.isBiorthogonal_iff_normedSpace`,
  `PaperLib.TVS.isMarkushevichBasis_iff_normedSpace`.

## References

- I. Singer, *Bases in Banach Spaces I*, Springer, 1970, DOI:10.1007/978-3-642-51633-7.
- K. Yosida, *Functional Analysis*, Springer, 1965, DOI:10.1007/978-3-642-52814-9.
- R. Ovsepian and A. Pełczyński, "On the existence of a fundamental total and bounded biorthogonal
  sequence in every separable Banach space, and related constructions of uniformly bounded
  orthonormal systems in L²", *Studia Mathematica* 54 (1975), no. 2, 149–159,
  DOI:10.4064/sm-54-2-149-159.
- N. J. Kalton, "Basic sequences in F-spaces and their applications", *Proceedings of the Edinburgh
  Mathematical Society* 19 (1974), no. 2, 151–167, DOI:10.1017/s0013091500010282.
- W. Robertson, "Completions of Topological Vector Spaces", *Proceedings of the London Mathematical
  Society* (3) 8 (1958), no. 2, 242–257, DOI:10.1112/plms/s3-8.2.242.
- J. A. Marti, "On some types of completeness in topological vector spaces", *Pacific Journal of
  Mathematics* 35 (1970), no. 3, 707–715, DOI:10.2140/pjm.1970.35.707.
-/

public section

open Cardinal Filter Function Set Topology UniformSpace
open scoped Uniformity

universe w u v k

/-! ### F-spaces: complete metrizable topological vector spaces -/

namespace PaperLib.TVS

section FSpace

/-- An **F-space** over a nontrivially normed field `𝕜` is a complete, Hausdorff,
first-countable uniform topological vector space over `𝕜` (without assuming local convexity). -/
@[mk_iff]
class IsFSpace (𝕜 E : Type*) [NontriviallyNormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [UniformSpace E] : Prop where
  /-- The uniformity of `E` is compatible with its additive group structure. -/
  isUniformAddGroup : IsUniformAddGroup E
  /-- Scalar multiplication `𝕜 × E → E` is jointly continuous. -/
  continuousSMul : ContinuousSMul 𝕜 E
  /-- `E` is Hausdorff. -/
  t2Space : T2Space E
  /-- `E` is first-countable (equivalently metrizable). -/
  firstCountableTopology : FirstCountableTopology E
  /-- `E` is complete with respect to its uniformity. -/
  completeSpace : CompleteSpace E

namespace IsFSpace

/-- Every F-space over `𝕜` has jointly continuous scalar multiplication. -/
theorem toContinuousSMul {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] (h : IsFSpace 𝕜 E) : ContinuousSMul 𝕜 E :=
  h.continuousSMul

section Properties

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [u : UniformSpace E]

/-- **Birkhoff–Kakutani complete metrization of F-spaces**: every F-space `E` admits a complete
right-invariant metric generating its uniformity `u`. -/
theorem exists_rightInvariant_complete_metricSpace (h : IsFSpace 𝕜 E) :
    ∃ m : MetricSpace E,
      m.toUniformSpace = u ∧
        @CompleteSpace E m.toUniformSpace ∧
        ∀ x y g : E, @dist E m.toDist (x + g) (y + g) = @dist E m.toDist x y := by
  have := h.isUniformAddGroup
  have := h.t2Space
  have := h.firstCountableTopology
  have := h.completeSpace
  obtain ⟨m, hm_unif, hm_inv⟩ := TopologicalAddGroup.exists_rightInvariant_metricSpace (G := E)
  have hm_eq : m.toUniformSpace = u := hm_unif.trans IsUniformAddGroup.rightUniformSpace_eq
  refine ⟨m, hm_eq, ?_, hm_inv⟩
  rw [hm_eq]
  exact h.completeSpace

/-- A closed linear subspace of an F-space is an F-space. -/
theorem submodule_of_isClosed (h : IsFSpace 𝕜 E) {S : Submodule 𝕜 E}
    (hS : IsClosed (S : Set E)) : IsFSpace 𝕜 S := by
  have := h.isUniformAddGroup
  have := h.continuousSMul
  have := h.t2Space
  have := h.firstCountableTopology
  have := h.completeSpace
  have : IsUniformAddGroup S := IsUniformAddGroup.comap S.subtype.toAddMonoidHom
  have : FirstCountableTopology S := Topology.IsInducing.subtypeVal.firstCountableTopology
  have : CompleteSpace S := hS.completeSpace_coe
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩

end Properties

/-- Every complete metric additive commutative group with right-invariant distance and jointly
continuous scalar multiplication is an F-space. -/
theorem of_rightInvariant_metricSpace {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [MetricSpace E] [CompleteSpace E] [ContinuousSMul 𝕜 E]
    (hd : ∀ x y g : E, dist (x + g) (y + g) = dist x y) : IsFSpace 𝕜 E := by
  have hunif : IsUniformAddGroup E := by
    refine ⟨Metric.uniformContinuous_iff.mpr fun ε hε ↦ ⟨ε / 2, half_pos hε, fun {a b} hab ↦ ?_⟩⟩
    rw [Prod.dist_eq, max_lt_iff] at hab
    have h1 : dist (a.1 - a.2) (b.1 - a.2) = dist a.1 b.1 := by
      simpa [sub_eq_add_neg] using hd a.1 b.1 (-a.2)
    have h2 : dist (b.1 - a.2) (b.1 - b.2) = dist a.2 b.2 := by
      calc
        dist (b.1 - a.2) (b.1 - b.2) = dist ((-a.2) + b.1) ((-b.2) + b.1) := by
          simp only [sub_eq_add_neg, add_comm]
        _ = dist (-a.2) (-b.2) := hd (-a.2) (-b.2) b.1
        _ = dist ((-a.2) + (a.2 + b.2)) ((-b.2) + (a.2 + b.2)) :=
          (hd (-a.2) (-b.2) (a.2 + b.2)).symm
        _ = dist b.2 a.2 := by simp [add_left_comm]
        _ = dist a.2 b.2 := dist_comm _ _
    exact (dist_triangle _ _ _).trans_lt (by linarith [hab.1, hab.2])
  exact ⟨hunif, inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- Every Banach space over a nontrivially normed field is an F-space. -/
theorem of_normed {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [CompleteSpace E] : IsFSpace 𝕜 E :=
  of_rightInvariant_metricSpace fun x y g ↦ by simp only [dist_eq_norm, add_sub_add_right_eq_sub]

/-- The binary product of two F-spaces is an F-space. -/
theorem prod {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [UniformSpace E] [AddCommGroup F] [Module 𝕜 F] [UniformSpace F]
    (hE : IsFSpace 𝕜 E) (hF : IsFSpace 𝕜 F) : IsFSpace 𝕜 (E × F) :=
  let _ := hE.isUniformAddGroup; let _ := hE.continuousSMul; let _ := hE.t2Space
  let _ := hE.firstCountableTopology; let _ := hE.completeSpace
  let _ := hF.isUniformAddGroup; let _ := hF.continuousSMul; let _ := hF.t2Space
  let _ := hF.firstCountableTopology; let _ := hF.completeSpace
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- A countable product of F-spaces is an F-space. -/
theorem pi {𝕜 ι : Type*} [NontriviallyNormedField 𝕜] [Countable ι] {E : ι → Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module 𝕜 (E i)] [∀ i, UniformSpace (E i)]
    (hE : ∀ i, IsFSpace 𝕜 (E i)) : IsFSpace 𝕜 (∀ i, E i) :=
  let _ : ∀ i, IsUniformAddGroup (E i) := fun i ↦ (hE i).isUniformAddGroup
  let _ : ∀ i, ContinuousSMul 𝕜 (E i) := fun i ↦ (hE i).continuousSMul
  let _ : ∀ i, T2Space (E i) := fun i ↦ (hE i).t2Space
  let _ : ∀ i, FirstCountableTopology (E i) := fun i ↦ (hE i).firstCountableTopology
  let _ : ∀ i, CompleteSpace (E i) := fun i ↦ (hE i).completeSpace
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩

end IsFSpace

/-- Positive nontrivial witness: `EuclideanSpace 𝕜 (Fin 2)` is an F-space over `[RCLike 𝕜]`. -/
theorem isFSpace_euclideanSpace_fin_two (𝕜 : Type*) [RCLike 𝕜] :
    Nontrivial (EuclideanSpace 𝕜 (Fin 2)) ∧ IsFSpace 𝕜 (EuclideanSpace 𝕜 (Fin 2)) :=
  ⟨inferInstance, IsFSpace.of_normed⟩

/-- Negative nontrivial witness: `TauCeti.finiteSupportL2 𝕜` is nontrivial and not an F-space
because it is incomplete in the inherited `ℓ²` norm. -/
theorem not_isFSpace_finiteSupportL2 (𝕜 : Type*) [RCLike 𝕜] :
    Nontrivial (TauCeti.finiteSupportL2 𝕜) ∧ ¬ IsFSpace 𝕜 (TauCeti.finiteSupportL2 𝕜) :=
  ⟨(not_isFrechetSpace_finiteSupportL2 𝕜).1,
    fun h ↦ TauCeti.not_completeSpace_finiteSupportL2 𝕜 h.completeSpace⟩

/-- Negative nontrivial witness: the uncountable product `ℝ → ℂ` is nontrivial, complete,
Hausdorff, and locally convex, yet not an F-space because it is not first-countable. -/
theorem not_isFSpace_real_pi_complex :
    Nontrivial (ℝ → ℂ) ∧ ¬ IsFSpace ℂ (ℝ → ℂ) :=
  ⟨inferInstance, fun h ↦
    (TopologicalSpace.not_firstCountableTopology_pi (ι := ℝ) (H := ℂ)) h.firstCountableTopology⟩

end FSpace

end PaperLib.TVS

namespace PaperLib.IsFrechetSpace

/-- Every Fréchet space over a nontrivially normed field is an F-space. -/
theorem isFSpace {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [UniformSpace E] (h : _root_.IsFrechetSpace 𝕜 E) : PaperLib.TVS.IsFSpace 𝕜 E :=
  let _ := h.polynormableSpace
  ⟨h.isUniformAddGroup, inferInstance, h.t2Space, h.firstCountableTopology, h.completeSpace⟩

end PaperLib.IsFrechetSpace

/-! ### LF-spaces: countable locally convex inductive limits of Fréchet spaces -/

namespace PaperLib.TVS

section LFSpace

private lemma finalLocallyConvexTopology_compHom_congr {ι 𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] (step : ι → Submodule 𝕜 E) (t : ∀ i, TopologicalSpace (step i))
    (m₁ m₂ : Module ℝ E) (h₁ : @IsScalarTower ℝ 𝕜 E _ _ m₁.toSMul)
    (h₂ : @IsScalarTower ℝ 𝕜 E _ _ m₂.toSMul) (hm : m₁ = m₂) :
    (let _ : Module ℝ E := m₁
    let _ : IsScalarTower ℝ 𝕜 E := h₁
    @TauCeti.finalLocallyConvexTopology ι (fun i ↦ ↥(step i)) E
      _ _ t _ _ (fun i ↦ (step i).subtype.restrictScalars ℝ)) =
      (let _ : Module ℝ E := m₂
      let _ : IsScalarTower ℝ 𝕜 E := h₂
      @TauCeti.finalLocallyConvexTopology ι (fun i ↦ ↥(step i)) E
        _ _ t _ _ (fun i ↦ (step i).subtype.restrictScalars ℝ)) := by
  subst hm
  rfl

private lemma finalLocallyConvexTopology_compHom_eq {ι 𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] (mE : Module ℝ E) (hE : @IsScalarTower ℝ 𝕜 E _ _ mE.toSMul)
    (step : ι → Submodule 𝕜 E) (t : ∀ i, TopologicalSpace (step i)) :
    (let _ : Module ℝ E := Module.compHom E (algebraMap ℝ 𝕜)
    let _ : IsScalarTower ℝ 𝕜 E := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
    @TauCeti.finalLocallyConvexTopology ι (fun i ↦ ↥(step i)) E
      _ _ t _ _ (fun i ↦ (step i).subtype.restrictScalars ℝ)) =
      (let _ : Module ℝ E := mE
      let _ : IsScalarTower ℝ 𝕜 E := hE
      @TauCeti.finalLocallyConvexTopology ι (fun i ↦ ↥(step i)) E
        _ _ t _ _ (fun i ↦ (step i).subtype.restrictScalars ℝ)) := by
  have hmE : Module.compHom E (algebraMap ℝ 𝕜) = mE := by
    ext r x
    change (algebraMap ℝ 𝕜 r) • x = mE.smul r x
    rw [Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul]
    rfl
  let _ : SMul ℝ E := (Module.compHom E (algebraMap ℝ 𝕜)).toSMul
  exact finalLocallyConvexTopology_compHom_congr step t (Module.compHom E (algebraMap ℝ 𝕜)) mE
    (IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl) hE hmE

/-- An LF-space **has separable steps** (`PaperLib.TVS.HasSeparableSteps 𝕜 E`) if `E` is Hausdorff
and admits a countable Fréchet LF-filtration `(step, u)` realizing the final locally convex
topology of `E` in which every step `step n` is separable for `(u n).toTopologicalSpace`. -/
@[expose]
def HasSeparableSteps (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] : Prop :=
  let _ : Module ℝ E := Module.compHom E (algebraMap ℝ 𝕜)
  let _ : IsScalarTower ℝ 𝕜 E := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  T2Space E ∧
  ∃ (step : ℕ → Submodule 𝕜 E) (u : ∀ n, UniformSpace (step n)),
    Monotone step ∧ ⨆ n, step n = ⊤ ∧
    (∀ n, @_root_.IsFrechetSpace 𝕜 (step n) _ _ _ (u n)) ∧
    (∀ n, @TopologicalSpace.SeparableSpace (step n) (u n).toTopologicalSpace) ∧
    (∀ n (h : step n ≤ step (n + 1)),
      @Continuous (step n) (step (n + 1)) (u n).toTopologicalSpace
        (u (n + 1)).toTopologicalSpace (Submodule.inclusion h)) ∧
    ‹TopologicalSpace E› =
      @TauCeti.finalLocallyConvexTopology ℕ (fun n ↦ ↥(step n)) E
        _ _ (fun n ↦ (u n).toTopologicalSpace) _ _
        (fun n ↦ (step n).subtype.restrictScalars ℝ)

/-- Definitional unfolding of `PaperLib.TVS.HasSeparableSteps`. -/
theorem hasSeparableSteps_def (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] :
    HasSeparableSteps 𝕜 E =
      (let _ : Module ℝ E := Module.compHom E (algebraMap ℝ 𝕜)
      let _ : IsScalarTower ℝ 𝕜 E := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
      T2Space E ∧
      ∃ (step : ℕ → Submodule 𝕜 E) (u : ∀ n, UniformSpace (step n)),
        Monotone step ∧ ⨆ n, step n = ⊤ ∧
        (∀ n, @_root_.IsFrechetSpace 𝕜 (step n) _ _ _ (u n)) ∧
        (∀ n, @TopologicalSpace.SeparableSpace (step n) (u n).toTopologicalSpace) ∧
        (∀ n (h : step n ≤ step (n + 1)),
          @Continuous (step n) (step (n + 1)) (u n).toTopologicalSpace
            (u (n + 1)).toTopologicalSpace (Submodule.inclusion h)) ∧
        ‹TopologicalSpace E› =
          @TauCeti.finalLocallyConvexTopology ℕ (fun n ↦ ↥(step n)) E
            _ _ (fun n ↦ (u n).toTopologicalSpace) _ _
            (fun n ↦ (step n).subtype.restrictScalars ℝ)) :=
  rfl

/-- Characterization of `PaperLib.TVS.HasSeparableSteps`. -/
theorem hasSeparableSteps_iff (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] :
    HasSeparableSteps 𝕜 E ↔
      (let _ : Module ℝ E := Module.compHom E (algebraMap ℝ 𝕜)
      let _ : IsScalarTower ℝ 𝕜 E := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
      T2Space E ∧
      ∃ (step : ℕ → Submodule 𝕜 E) (u : ∀ n, UniformSpace (step n)),
        Monotone step ∧ ⨆ n, step n = ⊤ ∧
        (∀ n, @_root_.IsFrechetSpace 𝕜 (step n) _ _ _ (u n)) ∧
        (∀ n, @TopologicalSpace.SeparableSpace (step n) (u n).toTopologicalSpace) ∧
        (∀ n (h : step n ≤ step (n + 1)),
          @Continuous (step n) (step (n + 1)) (u n).toTopologicalSpace
            (u (n + 1)).toTopologicalSpace (Submodule.inclusion h)) ∧
        ‹TopologicalSpace E› =
          @TauCeti.finalLocallyConvexTopology ℕ (fun n ↦ ↥(step n)) E
            _ _ (fun n ↦ (u n).toTopologicalSpace) _ _
            (fun n ↦ (step n).subtype.restrictScalars ℝ)) :=
  Iff.rfl

namespace HasSeparableSteps

/-- Every space with `PaperLib.TVS.HasSeparableSteps` is Hausdorff. -/
theorem t2Space {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] (h : HasSeparableSteps 𝕜 E) : T2Space E :=
  h.1

/-- Every space with `PaperLib.TVS.HasSeparableSteps` is a canonical `IsLFSpace`. -/
theorem toIsLFSpace {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] (h : HasSeparableSteps 𝕜 E) :
    _root_.IsLFSpace 𝕜 E := by
  obtain ⟨ht2, step, u, hmono, hsup, hfrechet, -, hcont, htop⟩ := h
  refine ⟨ht2, step, hmono, u, hsup, hfrechet, fun k ↦ hcont k (hmono (Nat.le_succ k)), ?_⟩
  rw [htop]
  exact finalLocallyConvexTopology_compHom_eq ‹Module ℝ E› ‹IsScalarTower ℝ 𝕜 E› step
    (fun n ↦ (u n).toTopologicalSpace)

/-- Every space with `PaperLib.TVS.HasSeparableSteps` is a topological additive group. -/
theorem isTopologicalAddGroup {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [tE : TopologicalSpace E] (h : HasSeparableSteps 𝕜 E) : IsTopologicalAddGroup E := by
  obtain ⟨-, step, u, -, -, -, -, -, htop⟩ := h
  let _ : Module ℝ E := Module.compHom E (algebraMap ℝ 𝕜)
  let _ : IsScalarTower ℝ 𝕜 E := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let f : ∀ n : ℕ, ↥(step n) →ₗ[ℝ] E := fun n ↦ (step n).subtype.restrictScalars ℝ
  let _ : TopologicalSpace E :=
    @TauCeti.finalLocallyConvexTopology ℕ (fun n ↦ ↥(step n)) E
      _ _ (fun n ↦ (u n).toTopologicalSpace) _ _ f
  have hgrp : @IsTopologicalAddGroup E
      (@TauCeti.finalLocallyConvexTopology ℕ (fun n ↦ ↥(step n)) E
        _ _ (fun n ↦ (u n).toTopologicalSpace) _ _ f) _ := inferInstance
  change @IsTopologicalAddGroup E tE _
  rwa [htop]

/-- Every space with `PaperLib.TVS.HasSeparableSteps` over `𝕜` (`ℝ` or `ℂ`) has jointly continuous
scalar multiplication. -/
theorem continuousSMul {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] (h : HasSeparableSteps 𝕜 E) : ContinuousSMul 𝕜 E := by
  obtain ⟨-, step, u, -, -, hfrechet, -, -, htop⟩ := h
  let _ : Module ℝ E := Module.compHom E (algebraMap ℝ 𝕜)
  let _ : IsScalarTower ℝ 𝕜 E := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have hsmul : ∀ n, @ContinuousSMul 𝕜 (step n) _ _ (u n).toTopologicalSpace := fun n ↦ by
    let _ : UniformSpace (step n) := u n
    let _ : _root_.IsFrechetSpace 𝕜 (step n) := hfrechet n
    infer_instance
  change @ContinuousSMul 𝕜 E _ _ ‹TopologicalSpace E›
  rw [htop]
  exact @TauCeti.FinalLocallyConvexTopology.continuousSMul ℕ (fun n ↦ ↥(step n)) E 𝕜 _
    _ _ _ _ (fun n ↦ (u n).toTopologicalSpace) hsmul _ _ _ _ (fun n ↦ (step n).subtype)

/-- Every space with `PaperLib.TVS.HasSeparableSteps` is locally convex over `ℝ`. -/
theorem locallyConvexSpace {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [tE : TopologicalSpace E] (h : HasSeparableSteps 𝕜 E) :
    LocallyConvexSpace ℝ E := by
  obtain ⟨-, step, u, -, -, -, -, -, htop⟩ := h
  have hfin := finalLocallyConvexTopology_compHom_eq ‹Module ℝ E› ‹IsScalarTower ℝ 𝕜 E› step
    (fun n ↦ (u n).toTopologicalSpace)
  dsimp only at hfin
  have htop' : tE = @TauCeti.finalLocallyConvexTopology ℕ (fun n ↦ ↥(step n)) E
      _ _ (fun n ↦ (u n).toTopologicalSpace) _ _ (fun n ↦ (step n).subtype.restrictScalars ℝ) :=
    htop.trans hfin
  let _ : TopologicalSpace E :=
    @TauCeti.finalLocallyConvexTopology ℕ (fun n ↦ ↥(step n)) E
      _ _ (fun n ↦ (u n).toTopologicalSpace) _ _ (fun n ↦ (step n).subtype.restrictScalars ℝ)
  have hlc : @LocallyConvexSpace ℝ E _ _ _ _
      (@TauCeti.finalLocallyConvexTopology ℕ (fun n ↦ ↥(step n)) E
        _ _ (fun n ↦ (u n).toTopologicalSpace) _ _
        (fun n ↦ (step n).subtype.restrictScalars ℝ)) := inferInstance
  change @LocallyConvexSpace ℝ E _ _ _ _ tE
  rwa [htop']

/-- Every space with `PaperLib.TVS.HasSeparableSteps` is polynormable over `𝕜`. -/
theorem polynormableSpace {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] (h : HasSeparableSteps 𝕜 E) :
    PolynormableSpace 𝕜 E := by
  obtain ⟨-, step, u, -, -, hfrechet, -, -, htop⟩ := h
  have hfin := finalLocallyConvexTopology_compHom_eq ‹Module ℝ E› ‹IsScalarTower ℝ 𝕜 E› step
    (fun n ↦ (u n).toTopologicalSpace)
  dsimp only at hfin
  have htop' : ‹TopologicalSpace E› =
      @TauCeti.finalLocallyConvexTopology ℕ (fun n ↦ ↥(step n)) E
        _ _ (fun n ↦ (u n).toTopologicalSpace) _ _ (fun n ↦ (step n).subtype.restrictScalars ℝ) :=
    htop.trans hfin
  have hsmul : ∀ n, @ContinuousSMul 𝕜 (step n) _ _ (u n).toTopologicalSpace := fun n ↦ by
    let _ : UniformSpace (step n) := u n; let _ : _root_.IsFrechetSpace 𝕜 (step n) := hfrechet n
    infer_instance
  change @PolynormableSpace 𝕜 E _ _ _ ‹TopologicalSpace E›
  rw [htop']
  exact @TauCeti.FinalLocallyConvexTopology.polynormableSpace ℕ (fun n ↦ ↥(step n)) E 𝕜 _
    _ _ _ _ (fun n ↦ (u n).toTopologicalSpace) hsmul _ _ _ _ (fun n ↦ (step n).subtype)

/-- Construct `PaperLib.TVS.HasSeparableSteps 𝕜 E` from an explicit separable-step Fréchet
filtration using an ambient `[Module ℝ E] [IsScalarTower ℝ 𝕜 E]` scalar structure on a Hausdorff
space `E`. -/
theorem of_finalLocallyConvexTopology {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [ht2 : T2Space E]
    (step : ℕ → Submodule 𝕜 E) (u : ∀ n, UniformSpace (step n)) (hmono : Monotone step)
    (hsup : ⨆ n, step n = ⊤) (hfrechet : ∀ n, @_root_.IsFrechetSpace 𝕜 (step n) _ _ _ (u n))
    (hsep : ∀ n, @TopologicalSpace.SeparableSpace (step n) (u n).toTopologicalSpace)
    (hcont : ∀ n (h : step n ≤ step (n + 1)),
      @Continuous (step n) (step (n + 1)) (u n).toTopologicalSpace
        (u (n + 1)).toTopologicalSpace (Submodule.inclusion h))
    (htop : ‹TopologicalSpace E› =
      @TauCeti.finalLocallyConvexTopology ℕ (fun n ↦ ↥(step n)) E
        _ _ (fun n ↦ (u n).toTopologicalSpace) _ _
        (fun n ↦ (step n).subtype.restrictScalars ℝ)) :
    HasSeparableSteps 𝕜 E := by
  refine ⟨ht2, step, u, hmono, hsup, hfrechet, hsep, hcont, ?_⟩
  have hfin := finalLocallyConvexTopology_compHom_eq ‹Module ℝ E› ‹IsScalarTower ℝ 𝕜 E› step
    (fun n ↦ (u n).toTopologicalSpace)
  dsimp only at hfin
  rw [htop, hfin]

end HasSeparableSteps

end LFSpace

end PaperLib.TVS

/-! ### Subspace intersection properties `(C_κ)` and `(C₀)` -/

namespace PaperLib.Submodule

section CardDef

variable (𝕜 : Type w) (E : Type u) [Semiring 𝕜] [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E]

/-- A topological `𝕜`-module `E` has the **cardinal subspace intersection property `(C_κ)`**
(`PaperLib.Submodule.HasSubspaceIntersectionCard 𝕜 E κ`) if every family `S` of closed
`𝕜`-submodules of `E` admits a subfamily `S₀ ⊆ S` of cardinality at most `κ` (up to universe
lifting) with `sInf S₀ = sInf S`. -/
@[expose]
def HasSubspaceIntersectionCard (κ : Cardinal.{k}) : Prop :=
  ∀ S : Set (Submodule 𝕜 E), (∀ M ∈ S, IsClosed (M : Set E)) →
    ∃ S₀ ⊆ S, Cardinal.lift.{k} #S₀ ≤ Cardinal.lift.{u} κ ∧ sInf S₀ = sInf S

/-- Definitional unfolding of `PaperLib.Submodule.HasSubspaceIntersectionCard`. -/
theorem hasSubspaceIntersectionCard_def (κ : Cardinal.{k}) :
    HasSubspaceIntersectionCard 𝕜 E κ =
      ∀ S : Set (Submodule 𝕜 E), (∀ M ∈ S, IsClosed (M : Set E)) →
        ∃ S₀ ⊆ S, Cardinal.lift.{k} #S₀ ≤ Cardinal.lift.{u} κ ∧ sInf S₀ = sInf S :=
  rfl

/-- Characterization of `PaperLib.Submodule.HasSubspaceIntersectionCard`. -/
@[grind =]
theorem hasSubspaceIntersectionCard_iff {κ : Cardinal.{k}} :
    HasSubspaceIntersectionCard 𝕜 E κ ↔
      ∀ S : Set (Submodule 𝕜 E), (∀ M ∈ S, IsClosed (M : Set E)) →
        ∃ S₀ ⊆ S, Cardinal.lift.{k} #S₀ ≤ Cardinal.lift.{u} κ ∧ sInf S₀ = sInf S :=
  Iff.rfl

/-- A topological `𝕜`-module `E` has the **countable subspace intersection property `(C₀)`**
(`PaperLib.Submodule.HasCountableSubspaceIntersection 𝕜 E`) if every family `S` of closed
`𝕜`-submodules of `E` admits a countable subfamily `S₀ ⊆ S` with `sInf S₀ = sInf S`. -/
@[expose]
def HasCountableSubspaceIntersection : Prop :=
  ∀ S : Set (Submodule 𝕜 E), (∀ M ∈ S, IsClosed (M : Set E)) →
    ∃ S₀ ⊆ S, S₀.Countable ∧ sInf S₀ = sInf S

/-- Definitional unfolding of `PaperLib.Submodule.HasCountableSubspaceIntersection`. -/
theorem hasCountableSubspaceIntersection_def :
    HasCountableSubspaceIntersection 𝕜 E =
      ∀ S : Set (Submodule 𝕜 E), (∀ M ∈ S, IsClosed (M : Set E)) →
        ∃ S₀ ⊆ S, S₀.Countable ∧ sInf S₀ = sInf S :=
  rfl

/-- Characterization of `PaperLib.Submodule.HasCountableSubspaceIntersection`. -/
@[grind =]
theorem hasCountableSubspaceIntersection_iff :
    HasCountableSubspaceIntersection 𝕜 E ↔
      ∀ S : Set (Submodule 𝕜 E), (∀ M ∈ S, IsClosed (M : Set E)) →
        ∃ S₀ ⊆ S, S₀.Countable ∧ sInf S₀ = sInf S :=
  Iff.rfl

end CardDef

section CardLemmas

variable {𝕜 : Type w} {E : Type u} [Semiring 𝕜] [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E]

/-- Countable subspace intersection `(C₀)` coincides with `(C_{ℵ₀})` in any cardinal universe. -/
theorem hasCountableSubspaceIntersection_iff_hasSubspaceIntersectionCard_aleph0 :
    HasCountableSubspaceIntersection 𝕜 E ↔
      HasSubspaceIntersectionCard 𝕜 E (Cardinal.aleph0.{k}) := by
  simp only [hasCountableSubspaceIntersection_iff, hasSubspaceIntersectionCard_iff]
  refine forall₂_congr fun S _ ↦ exists_congr fun S₀ ↦ and_congr_right fun _ ↦
    and_congr_left fun _ ↦ ?_
  rw [← Cardinal.le_aleph0_iff_set_countable, ← Cardinal.lift_le.{k}]
  simp only [Cardinal.lift_aleph0]

/-- Upward monotonicity of `PaperLib.Submodule.HasSubspaceIntersectionCard` in the cardinal bound
`κ`. -/
theorem HasSubspaceIntersectionCard.mono {κ₁ κ₂ : Cardinal.{k}} (hκ : κ₁ ≤ κ₂)
    (hE : HasSubspaceIntersectionCard 𝕜 E κ₁) : HasSubspaceIntersectionCard 𝕜 E κ₂ := by
  intro S hS
  obtain ⟨S₀, hS₀_sub, hS₀_card, hS₀_inf⟩ := hE S hS
  exact ⟨S₀, hS₀_sub, hS₀_card.trans (Cardinal.lift_le.mpr hκ), hS₀_inf⟩

/-- Forward indexed-family projection from `HasSubspaceIntersectionCard 𝕜 E κ` into any
universe `Type v`. -/
theorem HasSubspaceIntersectionCard.iInter {κ : Cardinal.{k}}
    (hE : HasSubspaceIntersectionCard 𝕜 E κ) {I : Type v} (M : I → Submodule 𝕜 E)
    (hM : ∀ i, IsClosed (M i : Set E)) :
    ∃ I₀ : Set I, Cardinal.lift.{k} #I₀ ≤ Cardinal.lift.{v} κ ∧
      (⋂ i ∈ I₀, (M i : Set E)) = ⋂ i, (M i : Set E) := by
  classical
  let S : Set (Submodule 𝕜 E) := Set.range M
  have hS : ∀ N ∈ S, IsClosed (N : Set E) := by
    rintro _ ⟨i, rfl⟩
    exact hM i
  obtain ⟨S₀, hS₀_sub, hS₀_card, hS₀_inf⟩ := hE S hS
  have hpick : ∀ N : S₀, ∃ i : I, M i = N.1 := fun N ↦ hS₀_sub N.2
  choose f hf using hpick
  let I₀ : Set I := Set.range f
  have hcard : Cardinal.lift.{k} #I₀ ≤ Cardinal.lift.{v} κ := by
    have h1 : Cardinal.lift.{k} (Cardinal.lift.{u} #I₀) ≤
        Cardinal.lift.{k} (Cardinal.lift.{v} #S₀) :=
      Cardinal.lift_le.mpr Cardinal.mk_range_le_lift
    have h2 : Cardinal.lift.{v} (Cardinal.lift.{k} #S₀) ≤
        Cardinal.lift.{v} (Cardinal.lift.{u} κ) :=
      Cardinal.lift_le.mpr hS₀_card
    have h3 : Cardinal.lift.{u} (Cardinal.lift.{k} #I₀) ≤
        Cardinal.lift.{u} (Cardinal.lift.{v} κ) := by
      simp only [Cardinal.lift_lift] at h1 h2 ⊢
      exact h1.trans h2
    exact Cardinal.lift_le.mp h3
  refine ⟨I₀, hcard, Set.Subset.antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)⟩
  · have hx_sInf0 : x ∈ sInf S₀ := by
      rw [Submodule.mem_sInf]
      intro N hN
      have hi : M (f ⟨N, hN⟩) = N := hf ⟨N, hN⟩
      rw [← hi]
      exact Set.mem_iInter₂.mp hx (f ⟨N, hN⟩) (Set.mem_range_self _)
    have hx_sInf : x ∈ sInf S := hS₀_inf ▸ hx_sInf0
    rw [Submodule.mem_sInf] at hx_sInf
    exact Set.mem_iInter.mpr fun i ↦ hx_sInf (M i) ⟨i, rfl⟩
  · exact Set.mem_iInter₂.mpr fun i _ ↦ Set.mem_iInter.mp hx i

private lemma not_hasSubspaceIntersectionCard_iInter_of_lt_aleph0 {κ : Cardinal.{k}}
    (hκ : κ < Cardinal.aleph0) (hnot : ¬ HasSubspaceIntersectionCard 𝕜 E κ) :
    ∃ (I : Type (max v k)) (M : I → Submodule 𝕜 E), (∀ i, IsClosed (M i : Set E)) ∧
      ∀ I₀ : Set I, #I₀ ≤ Cardinal.lift.{v} κ →
        (⋂ i ∈ I₀, (M i : Set E)) ≠ ⋂ i, (M i : Set E) := by
  classical
  rw [hasSubspaceIntersectionCard_iff] at hnot
  push Not at hnot
  obtain ⟨S, hS_cl, hS_fail⟩ := hnot
  obtain ⟨n, rfl⟩ := Cardinal.lt_aleph0.mp hκ
  have hstep : ∀ (F : Finset (Submodule 𝕜 E)), (F : Set (Submodule 𝕜 E)) ⊆ S →
      ∃ F' : Finset (Submodule 𝕜 E), (F : Set (Submodule 𝕜 E)) ⊆ F' ∧
        (F' : Set (Submodule 𝕜 E)) ⊆ S ∧
        ∀ A : Finset (Submodule 𝕜 E), A ⊆ F → A.card ≤ n →
          ∃ M ∈ F', ¬ sInf (A : Set (Submodule 𝕜 E)) ≤ M := by
    intro F hFS
    let subs := (F.powerset.filter fun A ↦ A.card ≤ n)
    have hpick : ∀ A : subs, ∃ M ∈ S, ¬ sInf (A.1 : Set (Submodule 𝕜 E)) ≤ M := by
      rintro ⟨A, hA⟩
      have hA_sub : (A : Set (Submodule 𝕜 E)) ⊆ S :=
        (Finset.coe_subset.mpr (Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1)).trans hFS
      have hA_card : Cardinal.lift.{k} #(A : Set (Submodule 𝕜 E)) ≤
          Cardinal.lift.{u} (n : Cardinal.{k}) := by
        simp only [Finset.coe_sort_coe, Cardinal.mk_coe_finset, Cardinal.lift_natCast, Nat.cast_le]
        exact (Finset.mem_filter.mp hA).2
      have hne := hS_fail (A : Set (Submodule 𝕜 E)) hA_sub hA_card
      by_contra! hle
      exact hne (le_antisymm (le_sInf fun M hM ↦ hle M hM) (sInf_le_sInf hA_sub))
    choose g hgS hg_nle using hpick
    refine ⟨F ∪ subs.attach.image g, Finset.coe_subset.mpr Finset.subset_union_left, ?_, ?_⟩
    · rw [Finset.coe_union, Set.union_subset_iff]
      refine ⟨hFS, ?_⟩
      intro M hM
      rw [Finset.mem_coe, Finset.mem_image] at hM
      rcases hM with ⟨A, -, rfl⟩
      exact hgS A
    · intro A hAF hAn
      have hAs : A ∈ subs := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hAF, hAn⟩
      exact ⟨g ⟨A, hAs⟩, Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨⟨A, hAs⟩, Finset.mem_attach _ _, rfl⟩), hg_nle ⟨A, hAs⟩⟩
  let seq : ℕ → { F : Finset (Submodule 𝕜 E) // (F : Set (Submodule 𝕜 E)) ⊆ S } :=
    Nat.rec ⟨∅, by simp⟩ fun _ F ↦ ⟨(hstep F.1 F.2).choose, (hstep F.1 F.2).choose_spec.2.1⟩
  have hseq_mono : Monotone (fun m ↦ (seq m).1) := monotone_nat_of_le_succ fun m ↦
    Finset.coe_subset.mp (hstep (seq m).1 (seq m).2).choose_spec.1
  let C : Set (Submodule 𝕜 E) := ⋃ m : ℕ, ((seq m).1 : Set (Submodule 𝕜 E))
  have hC_sub : C ⊆ S := Set.iUnion_subset fun m ↦ (seq m).2
  have hC_cnt : C.Countable := Set.countable_iUnion fun m ↦ (seq m).1.countable_toSet
  have hC_ne : C.Nonempty :=
    let ⟨M, hM1, _⟩ := (hstep (seq 0).1 (seq 0).2).choose_spec.2.2 ∅ (Finset.empty_subset _)
      (Nat.zero_le n)
    ⟨M, Set.mem_iUnion.mpr ⟨1, hM1⟩⟩
  obtain ⟨f, hf_range⟩ := hC_cnt.exists_eq_range hC_ne
  refine ⟨ULift.{max v k, 0} ℕ, fun i ↦ f i.down,
    fun i ↦ hS_cl (f i.down) (hC_sub (hf_range ▸ ⟨i.down, rfl⟩)), fun I₀ hI₀ ↦ ?_⟩
  have hI₀_fin : I₀.Finite := Cardinal.lt_aleph0_iff_set_finite.mp (hI₀.trans_lt (by simp))
  let A₀ : Finset (Submodule 𝕜 E) := hI₀_fin.toFinset.image (fun i ↦ f i.down)
  have hA₀_sub : (A₀ : Set (Submodule 𝕜 E)) ⊆ C := by
    rintro M hM; rcases Finset.mem_image.mp (Finset.mem_coe.mp hM) with ⟨i, -, rfl⟩
    exact hf_range ▸ Set.mem_range_self i.down
  obtain ⟨j, hj⟩ : ∃ j : ℕ, A₀ ⊆ (seq j).1 := by
    choose idx hidx using (fun M (hM : M ∈ A₀) ↦ by simpa [C] using hA₀_sub hM :
      ∀ M ∈ A₀, ∃ j : ℕ, M ∈ (seq j).1)
    exact ⟨A₀.attach.sup (fun M ↦ idx M.1 M.2), fun M hM ↦
      hseq_mono (Finset.le_sup (f := fun M : A₀ ↦ idx M.1 M.2) (Finset.mem_attach _ ⟨M, hM⟩))
        (hidx M hM)⟩
  have hA₀_card : A₀.card ≤ n := by
    have h1 : (A₀.card : Cardinal.{max v k}) ≤ (hI₀_fin.toFinset.card : Cardinal.{max v k}) := by
      exact_mod_cast Finset.card_image_le
    have h2 : (hI₀_fin.toFinset.card : Cardinal.{max v k}) = #I₀ := by
      have hcard_eq : (hI₀_fin.toFinset.card : Cardinal.{max v k}) =
          #(hI₀_fin.toFinset : Set (ULift.{max v k, 0} ℕ)) :=
        (Cardinal.mk_coe_finset (s := hI₀_fin.toFinset)).symm
      rw [hcard_eq, hI₀_fin.coe_toFinset]
    have h3 : (A₀.card : Cardinal.{max v k}) ≤ (n : Cardinal.{max v k}) :=
      h1.trans (h2 ▸ by simpa using hI₀)
    exact_mod_cast h3
  obtain ⟨M, hM_succ, hM_nle⟩ := (hstep (seq j).1 (seq j).2).choose_spec.2.2 A₀ hj hA₀_card
  have hM_C : M ∈ C := Set.mem_iUnion.mpr ⟨j + 1, hM_succ⟩
  obtain ⟨m, hm⟩ := Set.mem_range.mp (hf_range ▸ hM_C)
  intro heq; apply hM_nle; intro x hxA
  have hxI₀ : x ∈ ⋂ i ∈ I₀, (f i.down : Set E) := Set.mem_iInter₂.mpr fun i hi ↦
    Submodule.mem_sInf.mp hxA (f i.down) (Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨i, hI₀_fin.mem_toFinset.mpr hi, rfl⟩))
  have hxI : x ∈ ⋂ i : ULift.{max v k, 0} ℕ, (f i.down : Set E) := heq ▸ hxI₀
  have hxm : x ∈ f m := Set.mem_iInter.mp hxI ⟨m⟩
  rwa [hm] at hxm

private lemma not_hasSubspaceIntersectionCard_iInter_of_aleph0_le {κ : Cardinal.{k}}
    (hκ : Cardinal.aleph0 ≤ κ) (hnot : ¬ HasSubspaceIntersectionCard 𝕜 E κ) :
    ∃ (I : Type (max v k)) (M : I → Submodule 𝕜 E), (∀ i, IsClosed (M i : Set E)) ∧
      ∀ I₀ : Set I, #I₀ ≤ Cardinal.lift.{v} κ →
        (⋂ i ∈ I₀, (M i : Set E)) ≠ ⋂ i, (M i : Set E) := by
  classical
  rw [hasSubspaceIntersectionCard_iff] at hnot
  push Not at hnot
  obtain ⟨S, hS_cl, hS_fail⟩ := hnot
  let θ : Ordinal.{k} := (Order.succ κ).ord
  let J : Type k := θ.ToType
  have hJ_card : #J = Order.succ κ := by rw [Cardinal.mk_toType, Cardinal.card_ord]
  have hlt_ord : ∀ α : J, #{ β : J // β < α } ≤ κ := fun α ↦
    Order.le_of_lt_succ
      ((Cardinal.mk_Iio_lt α (by rw [Ordinal.type_toType, hJ_card])).trans_eq hJ_card)
  have hA_card_le : ∀ (α : J) (g : { β : J // β < α } → Submodule 𝕜 E),
      Cardinal.lift.{k} #(Set.range g) ≤ Cardinal.lift.{u} κ := fun α g ↦ by
    have h1 : Cardinal.lift.{k} #(Set.range g) ≤ Cardinal.lift.{u} #{ β : J // β < α } :=
      Cardinal.mk_range_le_lift
    exact h1.trans (Cardinal.lift_le.mpr (hlt_ord α))
  have hex_next : ∀ (α : J) (g : { β : J // β < α } → Submodule 𝕜 E),
      Set.range g ⊆ S → ∃ M ∈ S, ¬ sInf (Set.range g) ≤ M := by
    intro α g hg_sub
    by_contra! hle
    exact hS_fail (Set.range g) hg_sub (hA_card_le α g)
      (le_antisymm (le_sInf fun M hM ↦ hle M hM) (sInf_le_sInf hg_sub))
  let step : ∀ α : J, (∀ β : J, β < α → Submodule 𝕜 E) → Submodule 𝕜 E := fun α ih ↦
    let g : { β : J // β < α } → Submodule 𝕜 E := fun p ↦ ih p.1 p.2
    if hA_sub : Set.range g ⊆ S then Classical.choose (hex_next α g hA_sub) else ⊥
  let f : J → Submodule 𝕜 E := WellFounded.fix wellFounded_lt step
  have hf_spec : ∀ α : J, (∀ β : J, β < α → f β ∈ S) →
      f α ∈ S ∧ ¬ sInf (Set.range fun p : { β : J // β < α } ↦ f p.1) ≤ f α := by
    intro α hprev
    have hfix : f α = step α (fun β _ ↦ f β) := WellFounded.fix_eq wellFounded_lt step α
    have hA_sub : (Set.range fun p : { β : J // β < α } ↦ f p.1) ⊆ S := by
      rintro _ ⟨p, rfl⟩
      exact hprev p.1 p.2
    have hstep_eq : step α (fun β _ ↦ f β) = Classical.choose (hex_next α _ hA_sub) := by
      simp only [step, hA_sub, dite_true]
    rw [hfix, hstep_eq]
    exact Classical.choose_spec (hex_next α _ hA_sub)
  have hf_mem : ∀ α : J, f α ∈ S := fun α ↦
    WellFounded.induction (wellFounded_lt (α := J)) α (C := fun α ↦ f α ∈ S)
      fun α ih ↦ (hf_spec α fun β hβα ↦ ih β hβα).1
  refine ⟨ULift.{v, k} J, fun i ↦ f i.down, fun i ↦ hS_cl (f i.down) (hf_mem i.down),
    fun I₀ hI₀ ↦ ?_⟩
  have hreg : (Order.succ κ).IsRegular := Cardinal.isRegular_succ hκ
  let tin : J → Ordinal.{k} := fun α ↦ Ordinal.typein ((· < ·) : J → J → Prop) α
  have hsup_lt : (⨆ i : I₀, tin i.1.down) < θ := by
    refine Ordinal.lift_iSup_lt_of_lt_cof (a := θ) ?_ fun i ↦
      (Ordinal.typein_lt_type ((· < ·) : J → J → Prop) i.1.down).trans_eq (Ordinal.type_toType θ)
    rw [← Ordinal.lift_cof, hreg.cof_ord]
    have h1 : Cardinal.lift.{k} #I₀ ≤ Cardinal.lift.{k} (Cardinal.lift.{v} κ) :=
      Cardinal.lift_le.mpr hI₀
    have h2 : Cardinal.lift.{k} (Cardinal.lift.{v} κ) <
        Cardinal.lift.{max v k} (Order.succ κ) := by
      simpa only [Cardinal.lift_lift, Cardinal.lift_lt] using Order.lt_succ κ
    exact h1.trans_lt h2
  have hlim : Order.IsSuccLimit θ := by
    rw [← Ordinal.one_lt_cof_iff, hreg.cof_ord]
    exact one_lt_aleph0.trans_le (hκ.trans (Order.le_succ κ))
  have hsucc_lt : Order.succ (⨆ i : I₀, tin i.1.down) <
      Ordinal.type ((· < ·) : J → J → Prop) := by
    rw [Ordinal.type_toType θ]
    exact hlim.succ_lt hsup_lt
  let γ : J := Ordinal.enum ((· < ·) : J → J → Prop)
    ⟨Order.succ (⨆ i : I₀, tin i.1.down), hsucc_lt⟩
  have hlt_γ : ∀ i ∈ I₀, i.down < γ := fun i hi ↦ by
    rw [← Ordinal.typein_lt_typein ((· < ·) : J → J → Prop),
      Ordinal.typein_enum ((· < ·) : J → J → Prop) hsucc_lt]
    have hle : tin i.down ≤ ⨆ j : I₀, tin j.1.down :=
      le_ciSup (Ordinal.bddAbove_of_small : BddAbove (Set.range fun j : I₀ ↦ tin j.1.down))
        (⟨i, hi⟩ : I₀)
    exact hle.trans_lt (Order.lt_succ _)
  intro heq; apply (hf_spec γ fun β _ ↦ hf_mem β).2; intro x hxA
  have hxI₀ : x ∈ ⋂ i ∈ I₀, (f i.down : Set E) := Set.mem_iInter₂.mpr fun i hi ↦
    Submodule.mem_sInf.mp hxA (f i.down) ⟨⟨i.down, hlt_γ i hi⟩, rfl⟩
  exact Set.mem_iInter.mp (heq ▸ hxI₀) ⟨γ⟩

/-- Arbitrary-universe indexed-intersection characterization of
`PaperLib.Submodule.HasSubspaceIntersectionCard`. -/
theorem hasSubspaceIntersectionCard_iff_iInter {κ : Cardinal.{k}} :
    HasSubspaceIntersectionCard 𝕜 E κ ↔
      ∀ (I : Type (max v k)) (M : I → Submodule 𝕜 E), (∀ i, IsClosed (M i : Set E)) →
        ∃ I₀ : Set I, #I₀ ≤ Cardinal.lift.{v} κ ∧
          (⋂ i ∈ I₀, (M i : Set E)) = ⋂ i, (M i : Set E) := by
  refine ⟨fun h I M hM ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨I₀, hI₀_card, hI₀_eq⟩ := h.iInter M hM
    refine ⟨I₀, ?_, hI₀_eq⟩
    have hcard : Cardinal.lift.{k} #I₀ ≤ Cardinal.lift.{k} (Cardinal.lift.{v} κ) := by
      simpa only [Cardinal.lift_lift] using hI₀_card
    exact Cardinal.lift_le.mp hcard
  · by_contra hnot
    rcases lt_or_ge κ Cardinal.aleph0 with hlt | hle
    · obtain ⟨I, M, hM_cl, hM_fail⟩ :=
        not_hasSubspaceIntersectionCard_iInter_of_lt_aleph0.{w, u, v, k} hlt hnot
      obtain ⟨I₀, hI₀_card, hI₀_eq⟩ := h I M hM_cl
      exact hM_fail I₀ hI₀_card hI₀_eq
    · obtain ⟨I, M, hM_cl, hM_fail⟩ :=
        not_hasSubspaceIntersectionCard_iInter_of_aleph0_le.{w, u, v, k} hle hnot
      obtain ⟨I₀, hI₀_card, hI₀_eq⟩ := h I M hM_cl
      exact hM_fail I₀ hI₀_card hI₀_eq

/-- Forward indexed-family projection from `HasCountableSubspaceIntersection 𝕜 E` into any
universe `Type v`. -/
theorem HasCountableSubspaceIntersection.iInter
    (hE : HasCountableSubspaceIntersection 𝕜 E) {I : Type v} (M : I → Submodule 𝕜 E)
    (hM : ∀ i, IsClosed (M i : Set E)) :
    ∃ I₀ : Set I, I₀.Countable ∧ (⋂ i ∈ I₀, (M i : Set E)) = ⋂ i, (M i : Set E) := by
  have hcard :=
    hasCountableSubspaceIntersection_iff_hasSubspaceIntersectionCard_aleph0.{w, u, 0}.mp hE
  obtain ⟨I₀, hI₀_card, hI₀_eq⟩ := hcard.iInter M hM
  refine ⟨I₀, Cardinal.le_aleph0_iff_set_countable.mp ?_, hI₀_eq⟩
  simpa using hI₀_card

/-- Arbitrary-universe indexed-intersection characterization of
`PaperLib.Submodule.HasCountableSubspaceIntersection`. -/
theorem hasCountableSubspaceIntersection_iff_iInter :
    HasCountableSubspaceIntersection 𝕜 E ↔
      ∀ (I : Type v) (M : I → Submodule 𝕜 E), (∀ i, IsClosed (M i : Set E)) →
        ∃ I₀ : Set I, I₀.Countable ∧ (⋂ i ∈ I₀, (M i : Set E)) = ⋂ i, (M i : Set E) := by
  rw [hasCountableSubspaceIntersection_iff_hasSubspaceIntersectionCard_aleph0.{w, u, 0}
      (𝕜 := 𝕜) (E := E),
    hasSubspaceIntersectionCard_iff_iInter.{w, u, v, 0}]
  simp only [Cardinal.lift_aleph0, Cardinal.le_aleph0_iff_set_countable]

end CardLemmas

end PaperLib.Submodule

/-! ### General TVS biorthogonal and Markushevich systems -/

namespace PaperLib.TVS

section BasicDefs

variable {𝕜 E ι κ : Type*} [Semiring 𝕜] [TopologicalSpace 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [TopologicalSpace E]

/-- A pair `(x, xStar)` of indexed vectors `x : ι → E` and continuous `𝕜`-linear functionals
`xStar : ι → E →L[𝕜] 𝕜` in a topological `𝕜`-module `E` is **biorthogonal** if
`xStar i (x i) = 1` for every `i` and `xStar i (x j) = 0` whenever `i ≠ j`. -/
@[expose]
def IsBiorthogonal (x : ι → E) (xStar : ι → E →L[𝕜] 𝕜) : Prop :=
  (∀ i, xStar i (x i) = 1) ∧ ∀ i j, i ≠ j → xStar i (x j) = 0

/-- Definitional unfolding of `PaperLib.TVS.IsBiorthogonal`. -/
theorem isBiorthogonal_def (x : ι → E) (xStar : ι → E →L[𝕜] 𝕜) :
    IsBiorthogonal x xStar =
      ((∀ i, xStar i (x i) = 1) ∧ ∀ i j, i ≠ j → xStar i (x j) = 0) :=
  rfl

/-- Characterization of `PaperLib.TVS.IsBiorthogonal`. -/
@[grind =]
theorem isBiorthogonal_iff {x : ι → E} {xStar : ι → E →L[𝕜] 𝕜} :
    IsBiorthogonal x xStar ↔
      (∀ i, xStar i (x i) = 1) ∧ ∀ i j, i ≠ j → xStar i (x j) = 0 :=
  Iff.rfl

/-- Diagonal evaluation `xStar i (x i) = 1` of a continuous biorthogonal system. -/
theorem IsBiorthogonal.apply_same {x : ι → E} {xStar : ι → E →L[𝕜] 𝕜}
    (h : IsBiorthogonal x xStar) (i : ι) : xStar i (x i) = 1 :=
  h.1 i

/-- Off-diagonal vanishing `xStar i (x j) = 0` (`i ≠ j`) of a continuous biorthogonal system. -/
theorem IsBiorthogonal.apply_ne {x : ι → E} {xStar : ι → E →L[𝕜] 𝕜}
    (h : IsBiorthogonal x xStar) {i j : ι} (hij : i ≠ j) : xStar i (x j) = 0 :=
  h.2 i j hij

/-- Forgetting continuity turns a `PaperLib.TVS.IsBiorthogonal` pair into a
`Module.IsBiorthogonal` pair. -/
theorem IsBiorthogonal.toModule {x : ι → E} {xStar : ι → E →L[𝕜] 𝕜}
    (h : IsBiorthogonal x xStar) : Module.IsBiorthogonal x (fun i ↦ (xStar i : E →ₗ[𝕜] 𝕜)) :=
  Module.isBiorthogonal_iff.mpr ⟨h.apply_same, fun _ _ hij ↦ h.apply_ne hij⟩

/-- Pulling back a `PaperLib.TVS.IsBiorthogonal` system along an injection preserves
biorthogonality. -/
theorem IsBiorthogonal.comp_injective {x : ι → E} {xStar : ι → E →L[𝕜] 𝕜}
    (h : IsBiorthogonal x xStar) {g : κ → ι} (hg : Function.Injective g) :
    IsBiorthogonal (x ∘ g) (xStar ∘ g) :=
  ⟨fun k ↦ h.apply_same (g k), fun _ _ hk ↦ h.apply_ne (hg.ne hk)⟩

/-- Restricting a `PaperLib.TVS.IsBiorthogonal` system to a subset `J : Set ι` yields a
`PaperLib.TVS.IsBiorthogonal` system indexed by `J`. -/
theorem IsBiorthogonal.subtype_restrict {x : ι → E} {xStar : ι → E →L[𝕜] 𝕜}
    (h : IsBiorthogonal x xStar) (J : Set ι) :
    IsBiorthogonal (fun i : J ↦ x i.1) (fun i : J ↦ xStar i.1) :=
  h.comp_injective Subtype.val_injective

/-- A **Markushevich basis** (M-basis) of a topological `𝕜`-module `E` is a continuous
biorthogonal system `(x, xStar)` whose primal linear span `Submodule.span 𝕜 (Set.range x)` is
dense in `E` and whose dual family `xStar` separates points
(`∀ v, (∀ i, xStar i v = 0) → v = 0`). -/
@[expose]
def IsMarkushevichBasis (x : ι → E) (xStar : ι → E →L[𝕜] 𝕜) : Prop :=
  IsBiorthogonal x xStar ∧
    Dense (Submodule.span 𝕜 (Set.range x) : Set E) ∧
    ∀ v : E, (∀ i, xStar i v = 0) → v = 0

/-- Definitional unfolding of `PaperLib.TVS.IsMarkushevichBasis`. -/
theorem isMarkushevichBasis_def (x : ι → E) (xStar : ι → E →L[𝕜] 𝕜) :
    IsMarkushevichBasis x xStar =
      (IsBiorthogonal x xStar ∧
        Dense (Submodule.span 𝕜 (Set.range x) : Set E) ∧
        ∀ v : E, (∀ i, xStar i v = 0) → v = 0) :=
  rfl

/-- Characterization of `PaperLib.TVS.IsMarkushevichBasis`. -/
@[grind =]
theorem isMarkushevichBasis_iff {x : ι → E} {xStar : ι → E →L[𝕜] 𝕜} :
    IsMarkushevichBasis x xStar ↔
      IsBiorthogonal x xStar ∧
        Dense (Submodule.span 𝕜 (Set.range x) : Set E) ∧
        ∀ v : E, (∀ i, xStar i v = 0) → v = 0 :=
  Iff.rfl

/-- Underlying biorthogonality of a TVS Markushevich basis. -/
theorem IsMarkushevichBasis.isBiorthogonal {x : ι → E} {xStar : ι → E →L[𝕜] 𝕜}
    (h : IsMarkushevichBasis x xStar) : IsBiorthogonal x xStar :=
  h.1

/-- Dense linear span of a TVS Markushevich basis. -/
theorem IsMarkushevichBasis.dense_span {x : ι → E} {xStar : ι → E →L[𝕜] 𝕜}
    (h : IsMarkushevichBasis x xStar) : Dense (Submodule.span 𝕜 (Set.range x) : Set E) :=
  h.2.1

/-- Point-separation (totality) of the dual family of a TVS Markushevich basis. -/
theorem IsMarkushevichBasis.eq_zero_of_forall_apply_eq_zero {x : ι → E} {xStar : ι → E →L[𝕜] 𝕜}
    (h : IsMarkushevichBasis x xStar) {v : E} (hv : ∀ i, xStar i v = 0) : v = 0 :=
  h.2.2 v hv

end BasicDefs

section NormedBridge

variable {𝕜 E ι : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- In a seminormed space, `PaperLib.TVS.IsBiorthogonal` coincides with
`NormedSpace.IsBiorthogonal`. -/
theorem isBiorthogonal_iff_normedSpace {x : ι → E} {xStar : ι → StrongDual 𝕜 E} :
    IsBiorthogonal x xStar ↔ NormedSpace.IsBiorthogonal x xStar := by
  rw [isBiorthogonal_iff, NormedSpace.isBiorthogonal_iff]

/-- In a seminormed space, `PaperLib.TVS.IsMarkushevichBasis` coincides with
`NormedSpace.IsMarkushevichBasis`. -/
theorem isMarkushevichBasis_iff_normedSpace {x : ι → E} {xStar : ι → StrongDual 𝕜 E} :
    IsMarkushevichBasis x xStar ↔ NormedSpace.IsMarkushevichBasis x xStar := by
  simp only [isMarkushevichBasis_iff, isBiorthogonal_iff_normedSpace,
    NormedSpace.isMarkushevichBasis_iff, NormedSpace.isFundamental_iff,
    NormedSpace.isTotalDual_iff, Submodule.dense_iff_topologicalClosure_eq_top]

end NormedBridge

end PaperLib.TVS

end

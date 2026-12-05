/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.Bornological
public import PaperLib.Analysis.LocallyConvex.MackeyTopology
public import Mathlib.Analysis.LocallyConvex.Polar

import Mathlib.Analysis.LocallyConvex.ContinuousOfBounded
import Mathlib.Analysis.LocallyConvex.WeakDual
import TauCeti.Analysis.LocallyConvex.Bipolar

/-!
# Bilinear Dualities, Absolute and Real Polars, and the General Bipolar Theorem

This module develops foundational duality theory for bilinear pairings
`B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜` over `𝕜` (`[RCLike 𝕜]` or general normed fields):

1. **Hausdorff weak topologies and compatible-topology bridges**: separating bilinear pairings
   induce Hausdorff weak topologies `WeakBilin B` and `WeakBilin B.flip`; both weak topologies
   and the original topology of a locally convex space are compatible with their canonical
   pairings (`LinearMap.IsCompatibleTopology`).
2. **Real vs. absolute polars, scaling, and closure invariance**: comparison between the real
   polar `{y | ∀ x ∈ s, re (B x y) ≤ 1}` and the absolute polar `B.polar s` (which coincide on
   balanced sets), scaling `B.polar (c • s) = c⁻¹ • B.polar s`, and invariance of polars under
   adjoining `0`, taking weak closures, taking closed absolutely convex hulls, or taking closures
   in any compatible locally convex topology.
3. **Algebraic dual polars and continuous dual characterization**: under the algebraic dual
   pairing `algDualPairing 𝕜 E : E →ₗ[𝕜] (E →ₗ[𝕜] 𝕜) →ₗ[𝕜] 𝕜`, a linear functional is continuous
   iff it belongs to the polar of some `0`-neighborhood; for any `0`-neighborhood basis, the
   continuous dual equals the union of the algebraic polars of the basis sets.
4. **General Bipolar Theorem for a Duality**: for any pairing `B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜` over
   `[RCLike 𝕜]` and any subset `s ⊆ E`, the bipolar `B.flip.polar (B.polar s)` equals the closed
   absolutely convex hull of `insert 0 s` in `WeakBilin B` and in every compatible locally convex
   topology `τ` on `E`, with the double-annihilator theorem for submodules as a corollary.
5. **General Duality Mackey Boundedness Invariance**: any two locally convex topologies compatible
   with `B` share the exact same von Neumann bounded subsets (namely the `σ(E, F)`-bounded sets).

## Main declarations

- `WeakBilin.t2Space_of_separatingLeft`, `WeakBilin.t2Space_flip_of_separatingRight`,
  `LinearMap.weakBilin_isCompatibleTopology`, `LinearMap.topDualPairing_flip_isCompatibleTopology`
- `LinearMap.realPolar`, `LinearMap.realPolar_def`, `LinearMap.mem_realPolar_iff`,
  `LinearMap.polar_subset_realPolar`, `LinearMap.realPolar_eq_polar_of_balanced`,
  `LinearMap.polar_insert_zero`, `LinearMap.polar_smul`,
  `LinearMap.polar_closure_weakBilin`, `LinearMap.polar_closedAbsConvexHull_weakBilin`,
  `LinearMap.polar_closure_of_isCompatibleTopology`
- `LinearMap.algDualPairing`, `LinearMap.algDualPairing_def`, `LinearMap.algDualPairing_apply`,
  `LinearMap.algDualPairing_separatingRight`,
  `LinearMap.continuous_iff_mem_algDual_polar_nhds_zero`,
  `LinearMap.range_toLinearMap_eq_iUnion_algDual_polar_of_hasBasis`,
  `LinearMap.range_toLinearMap_eq_iUnion_algDual_polar`
- `LinearMap.bipolar_eq_closedAbsConvexHull_weakBilin`,
  `LinearMap.bipolar_eq_closure_weakBilin_of_absConvex`,
  `LinearMap.bipolar_eq_closedAbsConvexHull_of_isCompatibleTopology`,
  `LinearMap.bipolar_eq_closure_of_isCompatibleTopology_of_absConvex`,
  `LinearMap.polarSubmodule_flip_polarSubmodule_eq_closure_weakBilin`,
  `LinearMap.polarSubmodule_flip_polarSubmodule_eq_closure_of_isCompatibleTopology`
- `LinearMap.isVonNBounded_weakBilin_iff_forall_bddAbove`,
  `LinearMap.IsCompatibleTopology.isVonNBounded_iff_weakBilin`,
  `LinearMap.IsCompatibleTopology.isVonNBounded_iff`
-/

@[expose] public section

open Bornology Filter Function Set Topology
open scoped ComplexOrder Pointwise

/-! ### Internal carrier copy and helper lemmas -/

private def DualityTopCopy {E : Type*} (_ : TopologicalSpace E) : Type _ := E

section DualityTopCopyInstances
variable {R₁ R₂ R E : Type*} (τ : TopologicalSpace E)
private instance [AddCommGroup E] : AddCommGroup (DualityTopCopy τ) :=
  inferInstanceAs (AddCommGroup E)

private instance [SMul R E] : SMul R (DualityTopCopy τ) := inferInstanceAs (SMul R E)

private instance [Semiring R] [AddCommGroup E] [Module R E] : Module R (DualityTopCopy τ) :=
  inferInstanceAs (Module R E)

private instance [SMul R₁ R₂] [SMul R₁ E] [SMul R₂ E] [IsScalarTower R₁ R₂ E] :
    IsScalarTower R₁ R₂ (DualityTopCopy τ) := inferInstanceAs (IsScalarTower R₁ R₂ E)

private instance : TopologicalSpace (DualityTopCopy τ) := τ
end DualityTopCopyInstances

private lemma balanced_linear_image {𝕜 E F : Type*} [SeminormedRing 𝕜]
    [AddCommMonoid E] [Module 𝕜 E] [AddCommMonoid F] [Module 𝕜 F]
    (f : E →ₗ[𝕜] F) {s : Set E} (hs : Balanced 𝕜 s) : Balanced 𝕜 (f '' s) := by
  rintro c hc _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  exact ⟨c • x, hs.smul_mem hc hx, f.map_smul c x⟩

private lemma balanced_linear_preimage {𝕜 E F : Type*} [SeminormedRing 𝕜]
    [AddCommMonoid E] [Module 𝕜 E] [AddCommMonoid F] [Module 𝕜 F]
    (f : E →ₗ[𝕜] F) {s : Set F} (hs : Balanced 𝕜 s) : Balanced 𝕜 (f ⁻¹' s) := by
  rintro c hc _ ⟨x, hx, rfl⟩
  change f (c • x) ∈ s
  rw [f.map_smul]
  exact hs.smul_mem hc hx

private lemma image_absConvexHull_toWeakBilin {𝕜 E F : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [AddCommMonoid F] [Module 𝕜 F]
    (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) (s : Set E) :
    toWeakBilin B '' absConvexHull 𝕜 s = absConvexHull 𝕜 (toWeakBilin B '' s) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    have hsub : absConvexHull 𝕜 s ⊆ toWeakBilin B ⁻¹' absConvexHull 𝕜 (toWeakBilin B '' s) :=
      absConvexHull_min (fun u hu ↦ subset_absConvexHull (mem_image_of_mem _ hu))
        ⟨balanced_linear_preimage (toWeakBilin B).toLinearMap (absConvex_absConvexHull (𝕜 := 𝕜)).1,
          (absConvex_absConvexHull (𝕜 := 𝕜)).2.linear_preimage (toWeakBilin B).toLinearMap⟩
    exact hsub hx
  · exact absConvexHull_min (image_mono subset_absConvexHull)
      ⟨balanced_linear_image (toWeakBilin B).toLinearMap (absConvex_absConvexHull (𝕜 := 𝕜)).1,
        (absConvex_absConvexHull (𝕜 := 𝕜)).2.linear_image (toWeakBilin B).toLinearMap⟩

/-! ### Section 1: Hausdorff weak topologies and compatible-topology bridges -/

section WeakHausdorff

variable {𝕜 E F : Type*} [CommRing 𝕜] [TopologicalSpace 𝕜] [T2Space 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [AddCommMonoid F] [Module 𝕜 F]

/-- If `B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜` is left-separating, then the weak topology `WeakBilin B` is
Hausdorff. -/
theorem WeakBilin.t2Space_of_separatingLeft {B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜} (hB : B.SeparatingLeft) :
    T2Space (WeakBilin B) := by
  have hinj : Injective B :=
    LinearMap.ker_eq_bot.mp (LinearMap.separatingLeft_iff_ker_eq_bot.mp hB)
  exact (WeakBilin.isEmbedding hinj).t2Space

end WeakHausdorff

section WeakHausdorffFlip

variable {𝕜 E F : Type*} [CommRing 𝕜] [TopologicalSpace 𝕜] [T2Space 𝕜]
  [AddCommMonoid E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]

/-- If `B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜` is right-separating, then the weak topology `WeakBilin B.flip` on
`F` is Hausdorff. -/
theorem WeakBilin.t2Space_flip_of_separatingRight {B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜}
    (hB : B.SeparatingRight) : T2Space (WeakBilin B.flip) :=
  WeakBilin.t2Space_of_separatingLeft (LinearMap.flip_separatingLeft.mpr hB)

end WeakHausdorffFlip

section CompatibleBridges

variable {𝕜 E F : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]

/-- The weak topology `σ(E, F; B)` is compatible with the bilinear pairing `B`. -/
theorem LinearMap.weakBilin_isCompatibleTopology [IsScalarTower ℝ 𝕜 E]
    [AddCommGroup F] [Module 𝕜 F] (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) :
    B.IsCompatibleTopology (WeakBilin.instTopologicalSpace B) := by
  refine ⟨WeakBilin.instIsTopologicalAddGroup B, WeakBilin.instContinuousSMul B,
    WeakBilin.locallyConvexSpace, fun φ ↦ ⟨fun hφ ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩⟩
  · let φc : StrongDual 𝕜 (WeakBilin B) := { toLinearMap := φ, cont := hφ }
    obtain ⟨y, hy⟩ := LinearMap.dualEmbedding_surjective B φc
    exact ⟨y, fun x ↦ (DFunLike.congr_fun hy (toWeakBilin B x)).symm⟩
  · exact (funext hy : (φ : E → 𝕜) = fun x ↦ B x y) ▸ WeakBilin.eval_continuous B y

/-- The given topology of a locally convex topological vector space `E` over `[RCLike 𝕜]` is
compatible with the canonical dual pairing `(topDualPairing 𝕜 E).flip`. -/
theorem LinearMap.topDualPairing_flip_isCompatibleTopology [tE : TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E] :
    (topDualPairing 𝕜 E).flip.IsCompatibleTopology tE :=
  ⟨inferInstance, inferInstance, inferInstance, fun φ ↦
    ⟨fun hφ ↦ ⟨⟨φ, hφ⟩, fun _ ↦ rfl⟩, fun ⟨ψ, hψ⟩ ↦ (funext hψ : (φ : E → 𝕜) = ψ) ▸ ψ.continuous⟩⟩

end CompatibleBridges

/-! ### Section 2: Real vs. absolute polars, scaling, and closure invariance -/

namespace LinearMap

section RealPolar

variable {𝕜 E F : Type*} [RCLike 𝕜] [AddCommMonoid E] [Module 𝕜 E]
  [AddCommMonoid F] [Module 𝕜 F]

/-- The real polar `{y ∈ F | ∀ x ∈ s, re (B x y) ≤ 1}` of `s ⊆ E` with respect to a bilinear
pairing `B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜`. -/
def realPolar (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) (s : Set E) : Set F :=
  {y : F | ∀ x ∈ s, RCLike.re (B x y) ≤ 1}

/-- Definitional unfolding of `LinearMap.realPolar`. -/
theorem realPolar_def (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) (s : Set E) :
    B.realPolar s = {y : F | ∀ x ∈ s, RCLike.re (B x y) ≤ 1} := rfl

/-- Membership characterization for `LinearMap.realPolar`. -/
@[simp, grind =]
theorem mem_realPolar_iff {B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜} {s : Set E} {y : F} :
    y ∈ B.realPolar s ↔ ∀ x ∈ s, RCLike.re (B x y) ≤ 1 := Iff.rfl

/-- Every absolute polar is contained in the corresponding real polar. -/
theorem polar_subset_realPolar (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) (s : Set E) :
    B.polar s ⊆ B.realPolar s := fun _ hy x hx ↦
  (RCLike.re_le_norm _).trans (hy x hx)

/-- On any `𝕜`-balanced (circled) subset `s ⊆ E`, the real polar and absolute polar coincide. -/
theorem realPolar_eq_polar_of_balanced (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) {s : Set E}
    (hs : Balanced 𝕜 s) : B.realPolar s = B.polar s := by
  refine Subset.antisymm (fun y hy x hx ↦ ?_) (B.polar_subset_realPolar s)
  obtain ⟨c, hc, hceq⟩ := RCLike.exists_norm_eq_mul_self (B x y)
  have hmem : c • x ∈ s := hs.smul_mem hc.le hx
  have hre := hy (c • x) hmem
  simpa only [map_smul, LinearMap.smul_apply, smul_eq_mul, ← hceq, RCLike.ofReal_re] using hre

end RealPolar

section PolarAlgebra

variable {𝕜 E F : Type*}

/-- Adjoining `0` to `s` does not change its polar `B.polar s`. -/
@[simp]
theorem polar_insert_zero [NormedCommRing 𝕜] [AddCommMonoid E] [Module 𝕜 E]
    [AddCommMonoid F] [Module 𝕜 F] (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) (s : Set E) :
    B.polar (insert 0 s) = B.polar s := by
  ext y
  simp [LinearMap.polar_mem_iff]

/-- Scaling `s` by a nonzero scalar `c : 𝕜` scales its polar by `c⁻¹`. -/
theorem polar_smul [NontriviallyNormedField 𝕜] [AddCommMonoid E] [Module 𝕜 E]
    [AddCommMonoid F] [Module 𝕜 F] (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) (s : Set E) {c : 𝕜} (hc : c ≠ 0) :
    B.polar (c • s) = c⁻¹ • B.polar s := by
  ext y
  rw [mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hc), inv_inv]
  constructor
  · intro hy x hx
    have h := hy (c • x) (smul_mem_smul_set hx)
    simpa only [map_smul, LinearMap.smul_apply, smul_eq_mul] using h
  · rintro hy _ ⟨x, hx, rfl⟩
    have h := hy x hx
    simpa only [map_smul, LinearMap.smul_apply, smul_eq_mul] using h

/-- Taking the closure in `WeakBilin B` does not change the polar `B.polar s`. -/
theorem polar_closure_weakBilin [NormedCommRing 𝕜] [AddCommMonoid E] [Module 𝕜 E]
    [AddCommMonoid F] [Module 𝕜 F] (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) (s : Set E) :
    B.polar (toWeakBilin B ⁻¹' closure (toWeakBilin B '' s)) = B.polar s := by
  have hsub0 : s ⊆ toWeakBilin B ⁻¹' closure (toWeakBilin B '' s) :=
    fun x hx ↦ @subset_closure (WeakBilin B) _ (toWeakBilin B '' s)
      (toWeakBilin B x) (mem_image_of_mem (toWeakBilin B) hx)
  refine Subset.antisymm (B.polar_antitone hsub0) ?_
  intro y hy x hx
  have hcont : Continuous (fun z : WeakBilin B ↦ ‖B ((toWeakBilin B).symm z) y‖) :=
    (WeakBilin.eval_continuous B y).norm
  have hsub : closure (toWeakBilin B '' s) ⊆
      {z : WeakBilin B | ‖B ((toWeakBilin B).symm z) y‖ ≤ 1} :=
    closure_minimal (by rintro _ ⟨u, hu, rfl⟩; exact hy u hu) (isClosed_le hcont continuous_const)
  exact hsub hx

/-- Taking the closed absolutely convex hull in `WeakBilin B` does not change the polar. -/
theorem polar_closedAbsConvexHull_weakBilin [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [AddCommGroup F] [Module 𝕜 F] (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) (s : Set E) :
    B.polar (toWeakBilin B ⁻¹' closedAbsConvexHull 𝕜 (toWeakBilin B '' s)) = B.polar s := by
  rw [closedAbsConvexHull_eq_closure_absConvexHull, ← image_absConvexHull_toWeakBilin,
    B.polar_closure_weakBilin, B.polar_absConvexHull]

/-- Taking the closure in any locally convex topology `τ` compatible with `B` does not change the
polar `B.polar s`. -/
theorem polar_closure_of_isCompatibleTopology [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [AddCommMonoid F] [Module 𝕜 F] {B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜}
    {τ : TopologicalSpace E} (hτ : B.IsCompatibleTopology τ) (s : Set E) :
    B.polar (@closure E τ s) = B.polar s := by
  refine Subset.antisymm (B.polar_antitone (@subset_closure E τ s)) fun y hy x hx ↦ ?_
  let f : DualityTopCopy τ → 𝕜 := fun z ↦ B z y
  have hf_cont : Continuous f := (hτ.continuous_iff (B.flip y)).mpr ⟨y, fun _ ↦ rfl⟩
  let s' : Set (DualityTopCopy τ) := s
  have hsub : closure s' ⊆ {z : DualityTopCopy τ | ‖f z‖ ≤ 1} :=
    closure_minimal hy (isClosed_le hf_cont.norm continuous_const)
  exact hsub (hx : (x : DualityTopCopy τ) ∈ closure s')

end PolarAlgebra

/-! ### Section 3: Algebraic dual pairing and continuous dual characterization -/

section AlgebraicDual

/-- The canonical algebraic dual pairing `E × (E →ₗ[𝕜] 𝕜) → 𝕜` given by `(x, φ) ↦ φ x`. -/
def algDualPairing (𝕜 E : Type*) [CommSemiring 𝕜] [AddCommMonoid E] [Module 𝕜 E] :
    E →ₗ[𝕜] (E →ₗ[𝕜] 𝕜) →ₗ[𝕜] 𝕜 :=
  (LinearMap.id (R := 𝕜) (M := E →ₗ[𝕜] 𝕜)).flip

/-- Definitional unfolding of `LinearMap.algDualPairing`. -/
theorem algDualPairing_def (𝕜 E : Type*) [CommSemiring 𝕜] [AddCommMonoid E] [Module 𝕜 E] :
    algDualPairing 𝕜 E = (LinearMap.id (R := 𝕜) (M := E →ₗ[𝕜] 𝕜)).flip := rfl

/-- Evaluation of `LinearMap.algDualPairing`. -/
@[simp, grind =]
theorem algDualPairing_apply {𝕜 E : Type*} [CommSemiring 𝕜] [AddCommMonoid E] [Module 𝕜 E]
    (x : E) (φ : E →ₗ[𝕜] 𝕜) : algDualPairing 𝕜 E x φ = φ x := rfl

/-- The algebraic dual pairing `E × E* → 𝕜` is right-separating. -/
theorem algDualPairing_separatingRight (𝕜 E : Type*) [CommRing 𝕜] [AddCommGroup E] [Module 𝕜 E] :
    (algDualPairing 𝕜 E).SeparatingRight := fun _ hφ ↦ LinearMap.ext fun x ↦ hφ x

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul 𝕜 E]

/-- A `𝕜`-linear functional on a topological vector space `E` is continuous if and only if it lies
in the algebraic polar of some `0`-neighborhood in `E`. -/
theorem continuous_iff_mem_algDual_polar_nhds_zero (φ : E →ₗ[𝕜] 𝕜) :
    Continuous φ ↔ ∃ U ∈ 𝓝 (0 : E), φ ∈ (algDualPairing 𝕜 E).polar U := by
  constructor
  · intro hφ
    refine ⟨φ ⁻¹' Metric.closedBall (0 : 𝕜) 1, ?_, fun x hx ↦ by simpa using hx⟩
    have h0 : φ 0 = 0 := φ.map_zero
    exact hφ.continuousAt.preimage_mem_nhds (h0.symm ▸ Metric.closedBall_mem_nhds 0 one_pos)
  · rintro ⟨U, hU, hφU⟩
    exact (φ.clmOfExistsBoundedImage ⟨U, hU,
      (NormedSpace.isVonNBounded_iff 𝕜).mpr (isBounded_iff_forall_norm_le.mpr
        ⟨1, forall_mem_image.mpr fun x hx ↦ hφU x hx⟩)⟩).continuous

/-- For any neighborhood basis `b` of `0` in `E`, the continuous dual `E'` (embedded into the
algebraic dual `E*`) equals the union of the algebraic polars `⋃ i, (b i)•`. -/
theorem range_toLinearMap_eq_iUnion_algDual_polar_of_hasBasis {ι : Type*} {p : ι → Prop}
    {b : ι → Set E} (hb : (𝓝 (0 : E)).HasBasis p b) :
    Set.range (ContinuousLinearMap.toLinearMap : StrongDual 𝕜 E → (E →ₗ[𝕜] 𝕜)) =
      ⋃ (i) (_ : p i), (algDualPairing 𝕜 E).polar (b i) := by
  ext φ
  simp only [mem_iUnion]
  constructor
  · rintro ⟨ψ, rfl⟩
    obtain ⟨U, hU, hψU⟩ :=
      (continuous_iff_mem_algDual_polar_nhds_zero ψ.toLinearMap).mp ψ.continuous
    obtain ⟨i, hi, hbi⟩ := hb.mem_iff.mp hU
    exact ⟨i, hi, (algDualPairing 𝕜 E).polar_antitone hbi hψU⟩
  · rintro ⟨i, hi, hφi⟩
    have hcont : Continuous φ :=
      (continuous_iff_mem_algDual_polar_nhds_zero φ).mpr ⟨b i, hb.mem_of_mem hi, hφi⟩
    exact ⟨⟨φ, hcont⟩, rfl⟩

/-- The continuous dual `E'` embedded in the algebraic dual `E*` is the union of the algebraic
polars of all `0`-neighborhoods in `E`. -/
theorem range_toLinearMap_eq_iUnion_algDual_polar :
    Set.range (ContinuousLinearMap.toLinearMap : StrongDual 𝕜 E → (E →ₗ[𝕜] 𝕜)) =
      ⋃ U ∈ 𝓝 (0 : E), (algDualPairing 𝕜 E).polar U :=
  range_toLinearMap_eq_iUnion_algDual_polar_of_hasBasis (𝓝 (0 : E)).basis_sets

end AlgebraicDual

/-! ### Section 4: General Bipolar Theorem for a Duality -/

section GeneralBipolar

variable {𝕜 E F : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [AddCommGroup F] [Module 𝕜 F]

/-- **General Bipolar Theorem (weak topology form)**: for any bilinear pairing
`B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜` over `[RCLike 𝕜]` and any subset `s ⊆ E`, the bipolar
`B.flip.polar (B.polar s)` equals the `σ(E, F; B)`-closed absolutely convex hull of
`insert 0 s`. -/
theorem bipolar_eq_closedAbsConvexHull_weakBilin (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) (s : Set E) :
    toWeakBilin B '' (B.flip.polar (B.polar s)) =
      closedAbsConvexHull 𝕜 (insert (0 : WeakBilin B) (toWeakBilin B '' s)) := by
  have hb := StrongDual.bipolar_eq_closedAbsConvexHull 𝕜 (toWeakBilin B '' s)
  rw [← hb]
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩ f hf
    obtain ⟨y, rfl⟩ := LinearMap.dualEmbedding_surjective B f
    have hy : y ∈ B.polar s := fun u hu ↦ hf (toWeakBilin B u) (mem_image_of_mem _ hu)
    exact hx y hy
  · intro hz
    refine ⟨(toWeakBilin B).symm z, fun y hy ↦ ?_, toWeakBilin_apply_symm B z⟩
    have hf : WeakBilin.eval B y ∈ StrongDual.polar 𝕜 (toWeakBilin B '' s) := by
      rintro _ ⟨u, hu, rfl⟩
      exact hy u hu
    exact hz (WeakBilin.eval B y) hf

/-- For a nonempty absolutely convex subset `s ⊆ E`, its bipolar with respect to `B` equals its
`σ(E, F; B)`-closure. -/
theorem bipolar_eq_closure_weakBilin_of_absConvex (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) {s : Set E}
    (hs : AbsConvex 𝕜 s) (hne : s.Nonempty) :
    toWeakBilin B '' (B.flip.polar (B.polar s)) = closure (toWeakBilin B '' s) := by
  rw [B.bipolar_eq_closedAbsConvexHull_weakBilin s]
  have hzero : (0 : WeakBilin B) ∈ toWeakBilin B '' s :=
    ⟨0, hs.1.zero_mem hne, map_zero (toWeakBilin B)⟩
  have hins : insert (0 : WeakBilin B) (toWeakBilin B '' s) = toWeakBilin B '' s :=
    insert_eq_of_mem hzero
  have habs : AbsConvex 𝕜 (toWeakBilin B '' s) :=
    ⟨balanced_linear_image (toWeakBilin B).toLinearMap hs.1,
      hs.2.linear_image (toWeakBilin B).toLinearMap⟩
  rw [hins, closedAbsConvexHull_eq_closure_absConvexHull, habs.absConvexHull_eq]

/-- **General Bipolar Theorem (compatible topology form)**: for any locally convex topology `τ`
on `E` compatible with `B`, the bipolar `B.flip.polar (B.polar s)` equals the `τ`-closed
absolutely convex hull of `insert 0 s`. -/
theorem bipolar_eq_closedAbsConvexHull_of_isCompatibleTopology {B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜}
    {τ : TopologicalSpace E} (hτ : B.IsCompatibleTopology τ) (s : Set E) :
    B.flip.polar (B.polar s) = @closedAbsConvexHull 𝕜 E _ _ _ _ τ (insert 0 s) := by
  have : IsTopologicalAddGroup (DualityTopCopy τ) := hτ.isTopologicalAddGroup
  have : ContinuousSMul 𝕜 (DualityTopCopy τ) := hτ.continuousSMul
  have hcl_eq : @closedAbsConvexHull 𝕜 E _ _ _ _ τ (insert 0 s) =
      @closure E τ (absConvexHull 𝕜 (insert 0 s)) :=
    closedAbsConvexHull_eq_closure_absConvexHull (𝕜 := 𝕜) (E := DualityTopCopy τ) (s := insert 0 s)
  have hconv : Convex ℝ (absConvexHull 𝕜 (insert 0 s)) :=
    (absConvex_absConvexHull (𝕜 := 𝕜) (s := insert 0 s)).2.lift ℝ
  have hclo : @closure E τ (absConvexHull 𝕜 (insert 0 s)) =
      @closure E (WeakBilin.instTopologicalSpace B) (absConvexHull 𝕜 (insert 0 s)) :=
    hτ.closure_eq_of_convex B.weakBilin_isCompatibleTopology hconv
  have hwb := B.bipolar_eq_closedAbsConvexHull_weakBilin s
  have hins_img : toWeakBilin B '' insert 0 s =
      insert (0 : WeakBilin B) (toWeakBilin B '' s) := by
    rw [image_insert_eq]; rfl
  have himg : toWeakBilin B '' (absConvexHull 𝕜 (insert 0 s)) =
      absConvexHull 𝕜 (insert (0 : WeakBilin B) (toWeakBilin B '' s)) := by
    rw [← hins_img, image_absConvexHull_toWeakBilin]
  rw [hcl_eq, hclo]
  have hwb' : B.flip.polar (B.polar s) =
      @closure E (WeakBilin.instTopologicalSpace B) (absConvexHull 𝕜 (insert 0 s)) := by
    rw [closedAbsConvexHull_eq_closure_absConvexHull, ← himg] at hwb
    have hwb1 : _root_.id '' B.flip.polar (B.polar s) =
        @closure E (WeakBilin.instTopologicalSpace B)
          (_root_.id '' absConvexHull 𝕜 (insert 0 s)) := hwb
    simpa only [image_id] using hwb1
  exact hwb'

/-- For a nonempty absolutely convex subset `s ⊆ E` and any locally convex topology `τ` compatible
with `B`, the bipolar `B.flip.polar (B.polar s)` equals `@closure E τ s`. -/
theorem bipolar_eq_closure_of_isCompatibleTopology_of_absConvex {B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜}
    {τ : TopologicalSpace E} (hτ : B.IsCompatibleTopology τ) {s : Set E}
    (hs : AbsConvex 𝕜 s) (hne : s.Nonempty) :
    B.flip.polar (B.polar s) = @closure E τ s := by
  have : IsTopologicalAddGroup (DualityTopCopy τ) := hτ.isTopologicalAddGroup
  have : ContinuousSMul 𝕜 (DualityTopCopy τ) := hτ.continuousSMul
  rw [bipolar_eq_closedAbsConvexHull_of_isCompatibleTopology hτ s,
    insert_eq_of_mem (hs.1.zero_mem hne)]
  let s' : Set (DualityTopCopy τ) := s
  have hs' : AbsConvex 𝕜 s' := hs
  change closedAbsConvexHull 𝕜 s' = closure s'
  rw [closedAbsConvexHull_eq_closure_absConvexHull, hs'.absConvexHull_eq]

/-- **Double annihilator theorem (weak topology form)**: for any submodule `V ≤ E`, the
preannihilator of its annihilator `(V⊥)⊥` equals the `σ(E, F; B)`-closure of `V`. -/
theorem polarSubmodule_flip_polarSubmodule_eq_closure_weakBilin (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜)
    (V : Submodule 𝕜 E) :
    toWeakBilin B '' (B.flip.polarSubmodule (B.polarSubmodule V) : Set E) =
      closure (toWeakBilin B '' (V : Set E)) := by
  have hV_abs : AbsConvex 𝕜 (V : Set E) :=
    ⟨fun c _ ↦ by rintro _ ⟨x, hx, rfl⟩; exact V.smul_mem c hx, V.convex⟩
  have hset : (B.flip.polarSubmodule (B.polarSubmodule V) : Set E) = B.flip.polar (B.polar V) := rfl
  rw [hset]
  exact B.bipolar_eq_closure_weakBilin_of_absConvex hV_abs ⟨0, V.zero_mem⟩

/-- **Double annihilator theorem (compatible topology form)**: for any submodule `V ≤ E` and any
locally convex topology `τ` compatible with `B`, `(V⊥)⊥ = @closure E τ V`. -/
theorem polarSubmodule_flip_polarSubmodule_eq_closure_of_isCompatibleTopology
    {B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜} {τ : TopologicalSpace E} (hτ : B.IsCompatibleTopology τ)
    (V : Submodule 𝕜 E) :
    (B.flip.polarSubmodule (B.polarSubmodule V) : Set E) = @closure E τ (V : Set E) := by
  have hV_abs : AbsConvex 𝕜 (V : Set E) :=
    ⟨fun c _ ↦ by rintro _ ⟨x, hx, rfl⟩; exact V.smul_mem c hx, V.convex⟩
  have hset : (B.flip.polarSubmodule (B.polarSubmodule V) : Set E) = B.flip.polar (B.polar V) := rfl
  rw [hset]
  exact bipolar_eq_closure_of_isCompatibleTopology_of_absConvex hτ hV_abs ⟨0, V.zero_mem⟩

end GeneralBipolar

/-! ### Section 5: Mackey Boundedness Invariance for General Dualities -/

section BoundednessInvariance

variable {𝕜 E F : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [AddCommGroup F] [Module 𝕜 F]

/-- A subset `S ⊆ E` is von Neumann bounded in `WeakBilin B` if and only if `{‖B x y‖ | x ∈ S}` is
bounded above for every `y : F`. -/
theorem isVonNBounded_weakBilin_iff_forall_bddAbove (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) (S : Set E) :
    IsVonNBounded 𝕜 (toWeakBilin B '' S) ↔ ∀ y : F, BddAbove ((fun x : E ↦ ‖B x y‖) '' S) := by
  have hw := B.weakBilin_withSeminorms
  rw [hw.isVonNBounded_iff_seminorm_bddAbove]
  exact forall_congr' fun y ↦ by rw [← image_comp]; rfl

variable [Module ℝ E] [IsScalarTower ℝ 𝕜 E]

/-- **Mackey Boundedness Theorem for a General Duality**: in any locally convex topology `τ`
compatible with `B`, von Neumann boundedness coincides with `σ(E, F; B)`-boundedness. -/
theorem IsCompatibleTopology.isVonNBounded_iff_weakBilin {B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜}
    {τ : TopologicalSpace E} (hτ : B.IsCompatibleTopology τ) (S : Set E) :
    @IsVonNBounded 𝕜 E _ _ _ τ S ↔ IsVonNBounded 𝕜 (toWeakBilin B '' S) := by
  have : IsTopologicalAddGroup (DualityTopCopy τ) := hτ.isTopologicalAddGroup
  have : ContinuousSMul 𝕜 (DualityTopCopy τ) := hτ.continuousSMul
  have : LocallyConvexSpace ℝ (DualityTopCopy τ) := hτ.locallyConvexSpace
  let S' : Set (DualityTopCopy τ) := S
  change IsVonNBounded 𝕜 S' ↔ IsVonNBounded 𝕜 (toWeakBilin B '' S)
  rw [Bornology.isVonNBounded_iff_forall_strongDual_isBounded (𝕜 := 𝕜) (E := DualityTopCopy τ),
    B.isVonNBounded_weakBilin_iff_forall_bddAbove]
  constructor
  · intro hS y
    let ψ : StrongDual 𝕜 (DualityTopCopy τ) :=
      { toLinearMap := B.flip y, cont := (hτ.continuous_iff (B.flip y)).mpr ⟨y, fun _ ↦ rfl⟩ }
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (hS ψ)
    exact ⟨C, forall_mem_image.mpr fun x hx ↦ hC (ψ x) (mem_image_of_mem ψ hx)⟩
  · intro hS ψ
    obtain ⟨y, hy⟩ := (hτ.continuous_iff ψ.toLinearMap).mp ψ.continuous
    obtain ⟨C, hC⟩ := hS y
    refine isBounded_iff_forall_norm_le.mpr ⟨C, forall_mem_image.mpr fun x hx ↦ ?_⟩
    have heq : ψ x = B x y := hy x
    rw [heq]
    exact hC (mem_image_of_mem (fun u : E ↦ ‖B u y‖) hx)

/-- Any two locally convex topologies compatible with the same bilinear pairing `B` have the exact
same von Neumann bounded subsets. -/
theorem IsCompatibleTopology.isVonNBounded_iff {B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜}
    {τ₁ τ₂ : TopologicalSpace E} (hτ₁ : B.IsCompatibleTopology τ₁)
    (hτ₂ : B.IsCompatibleTopology τ₂) (S : Set E) :
    @IsVonNBounded 𝕜 E _ _ _ τ₁ S ↔ @IsVonNBounded 𝕜 E _ _ _ τ₂ S :=
  (hτ₁.isVonNBounded_iff_weakBilin S).trans (hτ₂.isVonNBounded_iff_weakBilin S).symm

end BoundednessInvariance

end LinearMap

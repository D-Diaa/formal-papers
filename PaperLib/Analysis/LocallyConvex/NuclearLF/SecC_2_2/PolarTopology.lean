/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_2_2.DualityBipolar
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_2_2.Equicontinuous

import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import TauCeti.Analysis.LocallyConvex.Bipolar

/-!
# Polar Topologies of a Duality and the Equicontinuous Compactology Representation

This module constructs and analyzes **polar topologies** (`𝔖`-topologies of uniform convergence on
a bornology `𝔖`) associated with a bilinear duality `B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜` over `[RCLike 𝕜]`, and
proves the fundamental representation of every locally convex topology as the polar topology of its
equicontinuous compactology:

1. **Duality bornologies (`LinearMap.IsDualityBornology`)**: nonempty, upward-directed families of
   weakly bounded subsets closed (up to inclusion) under nonzero scalar multiples, instantiated for
   finite sets, Mackey disks, all weakly bounded sets, equicontinuous sets, the equicontinuous
   compactology, and the equicontinuous disk compactology.
2. **Polar seminorms & `PolarSpace`**: for any weakly bounded `A ⊆ E`, the polar seminorm
   `p_A(y) = sup_{x ∈ A} ‖B x y‖` (with `p_∅ = 0`), its unit ball identification with `B.polar A`,
   and the locally convex polar topology `B.polarTopology 𝔖 h𝔖` with `0`-neighborhood basis
   `{B.polar A | A ∈ 𝔖}`.
3. **Saturated hull invariance & Hausdorff criterion**: passing to the saturated hull of `𝔖`
   (subsets of weak closed absolutely convex hulls of members of `𝔖`) leaves the polar topology
   unchanged, and `PolarSpace B 𝔖 h𝔖` is Hausdorff if and only if `⋃₀ 𝔖` separates points of `F`.
4. **Weak, Mackey, and strong polar topologies**: exact identification of `σ(F, E)`, `τ(F, E)`, and
   `β(F, E)` as polar topologies, together with the order chain `β ≤ τ ≤ σ`.
5. **Equicontinuous compactology representation of locally convex topologies**: any locally convex
   topology on `E` coincides identically with the polar topology on `E` of the equicontinuous sets,
   the equicontinuous compactology, and the equicontinuous disk compactology of `StrongDual 𝕜 E`;
   in particular, filter/net convergence in `E` is equivalent to uniform convergence on every closed
   absolutely convex equicontinuous subset of `E'`.

## Main declarations

- `LinearMap.IsDualityBornology`, `LinearMap.isDualityBornology_def`,
  `LinearMap.isDualityBornology_iff`, `LinearMap.IsDualityBornology.nonempty`,
  `LinearMap.IsDualityBornology.directedOn`, `LinearMap.IsDualityBornology.isVonNBounded`,
  `LinearMap.IsDualityBornology.smul_subset`
- `LinearMap.finiteBornology`, `LinearMap.isDualityBornology_finiteBornology`,
  `LinearMap.mackeyBornology`, `LinearMap.isDualityBornology_mackeyBornology`,
  `LinearMap.weakBoundedBornology`, `LinearMap.isDualityBornology_weakBoundedBornology`,
  `StrongDual.equicontinuousBornology`,
  `StrongDual.isDualityBornology_equicontinuousBornology`,
  `StrongDual.isDualityBornology_equicontinuousCompactology`,
  `StrongDual.isDualityBornology_equicontinuousDiskCompactology`
- `LinearMap.bddAbove_image_norm_of_isVonNBounded_weakBilin`,
  `LinearMap.polarSeminorm`, `LinearMap.polarSeminorm_apply`,
  `LinearMap.norm_apply_le_polarSeminorm`, `LinearMap.polarSeminorm_le_iff`,
  `LinearMap.polarSeminorm_le_one_iff_mem_polar`, `LinearMap.polarSeminorm_eq_zero_iff`,
  `LinearMap.polarSeminorm_eq_mackeySeminorm`, `LinearMap.polarSeminorm_mono`,
  `LinearMap.polarSeminorm_smul`, `LinearMap.polarSeminorm_closedAbsConvexHull_weakBilin`
- `LinearMap.polarSeminormFamily`, `LinearMap.polarTopology`, `PolarSpace`, `toPolarSpace`,
  `PolarSpace.withSeminorms`, `PolarSpace.instLocallyConvexSpace`,
  `PolarSpace.hasBasis_nhds_zero_polar`, `PolarSpace.tendsto_iff_uniform`,
  `PolarSpace.t2Space_iff`
- `LinearMap.polarTopology_le_of_forall_subset`, `LinearMap.polarTopology_eq_of_cofinal`,
  `LinearMap.saturatedHull`, `LinearMap.isDualityBornology_saturatedHull`,
  `LinearMap.polarTopology_saturatedHull_eq`
- `LinearMap.polarTopology_finiteBornology_eq_weakBilin`,
  `LinearMap.polarTopology_mackeyBornology_eq_mackeyTopology`,
  `LinearMap.strongBilinTopology`, `LinearMap.strongBilinTopology_le_mackeyTopology`,
  `LinearMap.mackeyTopology_le_weakBilin_flip`
- `LocallyConvexSpace.topology_eq_polarTopology_equicontinuous`,
  `LocallyConvexSpace.topology_eq_polarTopology_equicontinuousCompactology`,
  `LocallyConvexSpace.topology_eq_polarTopology_equicontinuousDiskCompactology`,
  `LocallyConvexSpace.tendsto_iff_uniform_equicontinuous`,
  `LocallyConvexSpace.tendsto_iff_uniform_equicontinuousDisk`
-/

@[expose] public section
noncomputable section

open Bornology Filter Function Set Topology
open scoped ComplexOrder NNReal Pointwise

/-! ### Private helper for `RCLike` convex combinations -/

private lemma rclike_norm_eq_re_of_nonneg {𝕜 : Type*} [RCLike 𝕜] {a : 𝕜} (ha : 0 ≤ a) :
    ‖a‖ = RCLike.re a := by
  have him : RCLike.im a = 0 := (RCLike.nonneg_iff.mp ha).2
  have hre : 0 ≤ RCLike.re a := (RCLike.nonneg_iff.mp ha).1
  have ha_eq : a = (RCLike.re a : 𝕜) := by
    have h := (RCLike.re_add_im a).symm
    rw [him] at h
    simpa only [RCLike.ofReal_zero, zero_mul, add_zero] using h
  conv_lhs => rw [ha_eq]
  rw [RCLike.norm_ofReal, abs_of_nonneg hre]

private lemma weakBilin_norm_sublevel_absConvex {𝕜 E F : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]
    (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) (y : F) (r : ℝ) :
    AbsConvex 𝕜 {z : WeakBilin B | ‖B ((toWeakBilin B).symm z) y‖ ≤ r} := by
  refine ⟨fun a ha ↦ ?_, fun z₁ hz₁ z₂ hz₂ a b ha hb hab ↦ ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    change ‖B (a • (toWeakBilin B).symm z) y‖ ≤ r
    rw [map_smul, LinearMap.smul_apply, norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans hz
  · have h1 : ‖B ((toWeakBilin B).symm z₁) y‖ ≤ r := hz₁
    have h2 : ‖B ((toWeakBilin B).symm z₂) y‖ ≤ r := hz₂
    change ‖B (a • (toWeakBilin B).symm z₁ + b • (toWeakBilin B).symm z₂) y‖ ≤ r
    rw [map_add, LinearMap.add_apply, map_smul, map_smul, LinearMap.smul_apply,
      LinearMap.smul_apply]
    calc ‖a • B ((toWeakBilin B).symm z₁) y + b • B ((toWeakBilin B).symm z₂) y‖
        ≤ ‖a • B ((toWeakBilin B).symm z₁) y‖ + ‖b • B ((toWeakBilin B).symm z₂) y‖ :=
          norm_add_le _ _
      _ = ‖a‖ * ‖B ((toWeakBilin B).symm z₁) y‖ + ‖b‖ * ‖B ((toWeakBilin B).symm z₂) y‖ := by
          rw [norm_smul, norm_smul]
      _ ≤ ‖a‖ * r + ‖b‖ * r := by gcongr
      _ = (‖a‖ + ‖b‖) * r := by ring
      _ = r := by
          rw [rclike_norm_eq_re_of_nonneg ha, rclike_norm_eq_re_of_nonneg hb]
          have hsum : RCLike.re a + RCLike.re b = 1 := by
            simpa only [map_add, RCLike.one_re] using congrArg RCLike.re hab
          rw [hsum, one_mul]

/-! ### Section 1: Duality bornologies and standard families -/

namespace LinearMap

section FiniteBornologyDef

/-- The family of all finite subsets of `E`. -/
def finiteBornology (E : Type*) : Set (Set E) := {A : Set E | A.Finite}

/-- Definitional unfolding of `LinearMap.finiteBornology`. -/
theorem finiteBornology_def (E : Type*) : finiteBornology E = {A : Set E | A.Finite} := rfl

/-- Membership characterization for `LinearMap.finiteBornology`. -/
@[simp, grind =]
theorem mem_finiteBornology_iff {E : Type*} {A : Set E} : A ∈ finiteBornology E ↔ A.Finite :=
  Iff.rfl

end FiniteBornologyDef

section DualityBornology

variable {𝕜 E F : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [AddCommGroup F] [Module 𝕜 F]

/-- A family `𝔖 : Set (Set E)` is a **duality bornology** for `B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜` if it is
nonempty, upward-directed under inclusion, consists of `σ(E, F; B)`-bounded subsets of `E`, and is
closed (up to inclusion) under scaling by nonzero scalars. -/
def IsDualityBornology (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) (𝔖 : Set (Set E)) : Prop :=
  𝔖.Nonempty ∧ DirectedOn (· ⊆ ·) 𝔖 ∧
    (∀ A ∈ 𝔖, IsVonNBounded 𝕜 (toWeakBilin B '' A)) ∧
    (∀ A ∈ 𝔖, ∀ c : 𝕜, c ≠ 0 → ∃ C ∈ 𝔖, c • A ⊆ C)

/-- Definitional unfolding of `LinearMap.IsDualityBornology`. -/
theorem isDualityBornology_def (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) (𝔖 : Set (Set E)) :
    B.IsDualityBornology 𝔖 =
      (𝔖.Nonempty ∧ DirectedOn (· ⊆ ·) 𝔖 ∧
        (∀ A ∈ 𝔖, IsVonNBounded 𝕜 (toWeakBilin B '' A)) ∧
        (∀ A ∈ 𝔖, ∀ c : 𝕜, c ≠ 0 → ∃ C ∈ 𝔖, c • A ⊆ C)) := rfl

/-- Characterization of `LinearMap.IsDualityBornology`. -/
@[simp, grind =]
theorem isDualityBornology_iff {B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜} {𝔖 : Set (Set E)} :
    B.IsDualityBornology 𝔖 ↔
      𝔖.Nonempty ∧ DirectedOn (· ⊆ ·) 𝔖 ∧
        (∀ A ∈ 𝔖, IsVonNBounded 𝕜 (toWeakBilin B '' A)) ∧
        (∀ A ∈ 𝔖, ∀ c : 𝕜, c ≠ 0 → ∃ C ∈ 𝔖, c • A ⊆ C) := Iff.rfl

/-- Every duality bornology is nonempty. -/
theorem IsDualityBornology.nonempty {B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜} {𝔖 : Set (Set E)}
    (h : B.IsDualityBornology 𝔖) : 𝔖.Nonempty := h.1

/-- Every duality bornology is upward-directed under inclusion. -/
theorem IsDualityBornology.directedOn {B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜} {𝔖 : Set (Set E)}
    (h : B.IsDualityBornology 𝔖) : DirectedOn (· ⊆ ·) 𝔖 := h.2.1

/-- Every member of a duality bornology is `σ(E, F; B)`-bounded. -/
theorem IsDualityBornology.isVonNBounded {B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜} {𝔖 : Set (Set E)}
    (h : B.IsDualityBornology 𝔖) {A : Set E} (hA : A ∈ 𝔖) :
    IsVonNBounded 𝕜 (toWeakBilin B '' A) := h.2.2.1 A hA

/-- Scaling a member of a duality bornology by a nonzero scalar stays inside some member. -/
theorem IsDualityBornology.smul_subset {B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜} {𝔖 : Set (Set E)}
    (h : B.IsDualityBornology 𝔖) {A : Set E} (hA : A ∈ 𝔖) {c : 𝕜} (hc : c ≠ 0) :
    ∃ C ∈ 𝔖, c • A ⊆ C := h.2.2.2 A hA c hc

/-- A subset `A ⊆ E` is `σ(E, F; B)`-bounded if and only if `{‖B x y‖ : x ∈ A}` is bounded above
for every `y : F`. -/
theorem isVonNBounded_weakBilin_iff {B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜} {A : Set E} :
    IsVonNBounded 𝕜 (toWeakBilin B '' A) ↔
      ∀ y : F, ∃ C : ℝ, ∀ x ∈ A, ‖B x y‖ ≤ C := by
  rw [(B.weakBilin_withSeminorms).isVonNBounded_iff_seminorm_bounded]
  constructor
  · intro h y
    obtain ⟨r, _, hr⟩ := h y
    exact ⟨r, fun x hx ↦ (hr (toWeakBilin B x) (mem_image_of_mem _ hx)).le⟩
  · intro h y
    obtain ⟨C, hC⟩ := h y
    refine ⟨max C 0 + 1, by positivity, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact (hC x hx).trans_lt ((le_max_left C 0).trans_lt (lt_add_one _))

/-- For any `σ(E, F; B)`-bounded subset `A ⊆ E` and `y : F`, `{‖B x y‖ : x ∈ A}` is bounded above
in `ℝ`. -/
theorem bddAbove_image_norm_of_isVonNBounded_weakBilin {B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜} {A : Set E}
    (hA : IsVonNBounded 𝕜 (toWeakBilin B '' A)) (y : F) :
    BddAbove ((fun x : E ↦ ‖B x y‖) '' A) := by
  obtain ⟨C, hC⟩ := isVonNBounded_weakBilin_iff.mp hA y
  exact ⟨C, by rintro _ ⟨x, hx, rfl⟩; exact hC x hx⟩

/-- The finite subsets of `E` form a duality bornology for every pairing `B`. -/
theorem isDualityBornology_finiteBornology (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) :
    B.IsDualityBornology (finiteBornology E) := by
  refine ⟨⟨∅, finite_empty⟩, fun A hA A' hA' ↦ ⟨A ∪ A', hA.union hA', subset_union_left,
    subset_union_right⟩, fun A hA ↦ (hA.image (toWeakBilin B)).isCompact.isVonNBounded 𝕜,
    fun A hA c _ ↦ ⟨c • A, hA.image (c • ·), Subset.rfl⟩⟩

/-- The family of all Mackey disks in `E` for `B.flip` (i.e. `σ(E, F; B)`-compact balanced convex
subsets containing `0`). -/
def mackeyBornology [Module ℝ E] (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) : Set (Set E) :=
  {K : Set E | B.flip.IsMackeyDisk K}

/-- Definitional unfolding of `LinearMap.mackeyBornology`. -/
theorem mackeyBornology_def [Module ℝ E] (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) :
    B.mackeyBornology = {K : Set E | B.flip.IsMackeyDisk K} := rfl

/-- Membership characterization for `LinearMap.mackeyBornology`. -/
@[simp, grind =]
theorem mem_mackeyBornology_iff [Module ℝ E] {B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜} {K : Set E} :
    K ∈ B.mackeyBornology ↔ B.flip.IsMackeyDisk K := Iff.rfl

/-- The Mackey disks for `B.flip` form a duality bornology for `B`. -/
theorem isDualityBornology_mackeyBornology [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) : B.IsDualityBornology B.mackeyBornology := by
  refine ⟨⟨{0}, B.flip.isMackeyDisk_singleton_zero⟩, fun K₁ h₁ K₂ h₂ ↦ ?_,
    fun K hK ↦ hK.isCompact.isVonNBounded 𝕜, fun K hK c _ ↦ ⟨c • K, hK.smul c, Subset.rfl⟩⟩
  refine ⟨convexHull ℝ (K₁ ∪ K₂), h₁.convexHull_union h₂,
    subset_union_left.trans (subset_convexHull ℝ _),
    subset_union_right.trans (subset_convexHull ℝ _)⟩

/-- The family of all `σ(E, F; B)`-bounded subsets of `E`. -/
def weakBoundedBornology (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) : Set (Set E) :=
  {A : Set E | IsVonNBounded 𝕜 (toWeakBilin B '' A)}

/-- Definitional unfolding of `LinearMap.weakBoundedBornology`. -/
theorem weakBoundedBornology_def (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) :
    B.weakBoundedBornology = {A : Set E | IsVonNBounded 𝕜 (toWeakBilin B '' A)} := rfl

/-- Membership characterization for `LinearMap.weakBoundedBornology`. -/
@[simp, grind =]
theorem mem_weakBoundedBornology_iff {B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜} {A : Set E} :
    A ∈ B.weakBoundedBornology ↔ IsVonNBounded 𝕜 (toWeakBilin B '' A) := Iff.rfl

/-- All `σ(E, F; B)`-bounded subsets form a duality bornology for `B`. -/
theorem isDualityBornology_weakBoundedBornology (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) :
    B.IsDualityBornology B.weakBoundedBornology := by
  refine ⟨⟨∅, by simp⟩, fun A hA A' hA' ↦ ⟨A ∪ A', ?_, subset_union_left, subset_union_right⟩,
    fun _ hA ↦ hA, fun A hA c _ ↦ ⟨c • A, ?_, Subset.rfl⟩⟩
  · rw [mem_weakBoundedBornology_iff, image_union]
    exact hA.union hA'
  · rw [mem_weakBoundedBornology_iff, isVonNBounded_weakBilin_iff] at hA ⊢
    intro y
    obtain ⟨C, hC⟩ := hA y
    refine ⟨‖c‖ * max C 0, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [map_smul, LinearMap.smul_apply, norm_smul]
    exact mul_le_mul_of_nonneg_left ((hC x hx).trans (le_max_left C 0)) (norm_nonneg c)

end DualityBornology

end LinearMap

namespace StrongDual

section EquicontinuousBornologyDef

variable (𝕜 E : Type*) [SeminormedRing 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

/-- The family of all equicontinuous subsets of `StrongDual 𝕜 E`. -/
def equicontinuousBornology : Set (Set (StrongDual 𝕜 E)) :=
  {H : Set (StrongDual 𝕜 E) | IsEquicontinuous H}

/-- Definitional unfolding of `StrongDual.equicontinuousBornology`. -/
theorem equicontinuousBornology_def :
    equicontinuousBornology 𝕜 E = {H : Set (StrongDual 𝕜 E) | IsEquicontinuous H} := rfl

/-- Membership characterization for `StrongDual.equicontinuousBornology`. -/
@[simp, grind =]
theorem mem_equicontinuousBornology_iff {H : Set (StrongDual 𝕜 E)} :
    H ∈ equicontinuousBornology 𝕜 E ↔ IsEquicontinuous H := Iff.rfl

end EquicontinuousBornologyDef

section EquicontinuousBornologies

variable (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]

/-- The equicontinuous subsets of `StrongDual 𝕜 E` form a duality bornology for
`topDualPairing 𝕜 E`. -/
theorem isDualityBornology_equicontinuousBornology :
    (topDualPairing 𝕜 E).IsDualityBornology (equicontinuousBornology 𝕜 E) := by
  refine ⟨⟨∅, isEquicontinuous_empty⟩, fun H₁ h₁ H₂ h₂ ↦
    ⟨H₁ ∪ H₂, h₁.union h₂, subset_union_left, subset_union_right⟩,
    fun H hH ↦ hH.isVonNBounded_weakDual, fun H hH c _ ↦ ⟨c • H, hH.smul c, Subset.rfl⟩⟩

/-- The equicontinuous compactology on `StrongDual 𝕜 E` is a duality bornology for
`topDualPairing 𝕜 E`. -/
theorem isDualityBornology_equicontinuousCompactology :
    (topDualPairing 𝕜 E).IsDualityBornology (equicontinuousCompactology 𝕜 E) :=
  ⟨⟨{0}, singleton_mem_equicontinuousCompactology 𝕜 E 0⟩,
    directedOn_equicontinuousCompactology 𝕜 E,
    fun _ hK ↦ hK.1.isVonNBounded_weakDual,
    fun K hK c _ ↦ ⟨c • K, smul_mem_equicontinuousCompactology 𝕜 E hK c, Subset.rfl⟩⟩

/-- The equicontinuous disk compactology on `StrongDual 𝕜 E` is a duality bornology for
`topDualPairing 𝕜 E`. -/
theorem isDualityBornology_equicontinuousDiskCompactology :
    (topDualPairing 𝕜 E).IsDualityBornology (equicontinuousDiskCompactology 𝕜 E) :=
  ⟨⟨StrongDual.polar 𝕜 univ, polar_mem_equicontinuousDiskCompactology 𝕜 E univ_mem⟩,
    directedOn_equicontinuousDiskCompactology 𝕜 E,
    fun _ hK ↦ hK.1.isVonNBounded_weakDual,
    fun K hK c _ ↦ ⟨c • K, smul_mem_equicontinuousDiskCompactology 𝕜 E hK c, Subset.rfl⟩⟩

end EquicontinuousBornologies

end StrongDual

/-! ### Section 2: Polar seminorms -/

namespace LinearMap

section PolarSeminorm

variable {𝕜 E F : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [AddCommGroup F] [Module 𝕜 F]

/-- The **polar seminorm** `p_A(y) = sup_{x ∈ A} ‖B x y‖` (guarded by `insert 0` so that `p_∅ = 0`)
on `F` associated with a `σ(E, F; B)`-bounded subset `A ⊆ E`. -/
def polarSeminorm (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) (A : Set E)
    (hA : IsVonNBounded 𝕜 (toWeakBilin B '' A)) : Seminorm 𝕜 F :=
  Seminorm.ofSMulLE (fun y ↦ sSup (insert (0 : ℝ) ((fun x : E ↦ ‖B x y‖) '' A)))
    (by
      have hsub : insert (0 : ℝ) ((fun x : E ↦ ‖B x (0 : F)‖) '' A) ⊆ {0} := by
        rintro _ (rfl | ⟨x, -, rfl⟩) <;> simp
      refine le_antisymm ?_ (le_csSup ((bddAbove_singleton (a := (0 : ℝ))).mono hsub)
        (mem_insert 0 _))
      exact csSup_le (insert_nonempty 0 _) (fun r hr ↦ (hsub hr).le))
    (fun y₁ y₂ ↦ by
      have hb₁ : BddAbove (insert (0 : ℝ) ((fun x : E ↦ ‖B x y₁‖) '' A)) :=
        (bddAbove_image_norm_of_isVonNBounded_weakBilin hA y₁).insert 0
      have hb₂ : BddAbove (insert (0 : ℝ) ((fun x : E ↦ ‖B x y₂‖) '' A)) :=
        (bddAbove_image_norm_of_isVonNBounded_weakBilin hA y₂).insert 0
      refine csSup_le (insert_nonempty 0 _) ?_
      rintro _ (rfl | ⟨x, hx, rfl⟩)
      · exact add_nonneg (le_csSup hb₁ (mem_insert 0 _)) (le_csSup hb₂ (mem_insert 0 _))
      · dsimp only
        rw [map_add]
        exact (norm_add_le _ _).trans (add_le_add
          (le_csSup hb₁ (mem_insert_of_mem 0 (mem_image_of_mem _ hx)))
          (le_csSup hb₂ (mem_insert_of_mem 0 (mem_image_of_mem _ hx)))))
    (fun c y ↦ by
      have hb : BddAbove (insert (0 : ℝ) ((fun x : E ↦ ‖B x y‖) '' A)) :=
        (bddAbove_image_norm_of_isVonNBounded_weakBilin hA y).insert 0
      refine csSup_le (insert_nonempty 0 _) ?_
      rintro _ (rfl | ⟨x, hx, rfl⟩)
      · exact mul_nonneg (norm_nonneg c) (le_csSup hb (mem_insert 0 _))
      · dsimp only
        rw [map_smul, norm_smul]
        exact mul_le_mul_of_nonneg_left
          (le_csSup hb (mem_insert_of_mem 0 (mem_image_of_mem _ hx))) (norm_nonneg c))

/-- Pointwise formula for `B.polarSeminorm A hA`. -/
@[simp, grind =]
theorem polarSeminorm_apply (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) (A : Set E)
    (hA : IsVonNBounded 𝕜 (toWeakBilin B '' A)) (y : F) :
    B.polarSeminorm A hA y = sSup (insert (0 : ℝ) ((fun x : E ↦ ‖B x y‖) '' A)) := rfl

/-- Pointwise evaluation on `A` is bounded by `B.polarSeminorm A hA`. -/
theorem norm_apply_le_polarSeminorm (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) {A : Set E}
    (hA : IsVonNBounded 𝕜 (toWeakBilin B '' A)) {x : E} (hx : x ∈ A) (y : F) :
    ‖B x y‖ ≤ B.polarSeminorm A hA y :=
  le_csSup ((bddAbove_image_norm_of_isVonNBounded_weakBilin hA y).insert 0)
    (mem_insert_of_mem 0 (mem_image_of_mem _ hx))

/-- For any nonnegative threshold `M ≥ 0`, `p_A(y) ≤ M` iff `‖B x y‖ ≤ M` for all `x ∈ A`. -/
theorem polarSeminorm_le_iff (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) {A : Set E}
    (hA : IsVonNBounded 𝕜 (toWeakBilin B '' A)) {y : F} {M : ℝ} (hM : 0 ≤ M) :
    B.polarSeminorm A hA y ≤ M ↔ ∀ x ∈ A, ‖B x y‖ ≤ M := by
  rw [polarSeminorm_apply,
    csSup_le_iff ((bddAbove_image_norm_of_isVonNBounded_weakBilin hA y).insert 0)
      (insert_nonempty 0 _)]
  constructor
  · intro h x hx
    exact h _ (mem_insert_of_mem 0 (mem_image_of_mem _ hx))
  · rintro h _ (rfl | ⟨x, hx, rfl⟩)
    · exact hM
    · exact h x hx

/-- The closed unit ball `{y | p_A(y) ≤ 1}` of `B.polarSeminorm A hA` is precisely `B.polar A`. -/
theorem polarSeminorm_le_one_iff_mem_polar (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) {A : Set E}
    (hA : IsVonNBounded 𝕜 (toWeakBilin B '' A)) {y : F} :
    B.polarSeminorm A hA y ≤ 1 ↔ y ∈ B.polar A := by
  rw [polarSeminorm_le_iff B hA zero_le_one, polar_mem_iff]

/-- Kernel characterization: `p_A(y) = 0` iff `B x y = 0` for all `x ∈ A`. -/
theorem polarSeminorm_eq_zero_iff (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) {A : Set E}
    (hA : IsVonNBounded 𝕜 (toWeakBilin B '' A)) {y : F} :
    B.polarSeminorm A hA y = 0 ↔ ∀ x ∈ A, B x y = 0 := by
  constructor
  · intro hy x hx
    have h0 : ‖B x y‖ ≤ 0 := hy ▸ norm_apply_le_polarSeminorm B hA hx y
    exact norm_le_zero_iff.mp h0
  · intro h
    refine le_antisymm ((polarSeminorm_le_iff B hA le_rfl).mpr fun x hx ↦ ?_) (apply_nonneg _ y)
    rw [h x hx, norm_zero]

/-- Monotonicity of `polarSeminorm` in the set `A`. -/
theorem polarSeminorm_mono (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) {A₁ A₂ : Set E}
    (h₁ : IsVonNBounded 𝕜 (toWeakBilin B '' A₁)) (h₂ : IsVonNBounded 𝕜 (toWeakBilin B '' A₂))
    (hsub : A₁ ⊆ A₂) : B.polarSeminorm A₁ h₁ ≤ B.polarSeminorm A₂ h₂ := fun y ↦
  (polarSeminorm_le_iff B h₁ (apply_nonneg _ y)).mpr fun _ hx ↦
    norm_apply_le_polarSeminorm B h₂ (hsub hx) y

/-- Scaling invariance: `p_{c • A}(y) = ‖c‖ * p_A(y)`. -/
theorem polarSeminorm_smul (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) {A : Set E}
    (hA : IsVonNBounded 𝕜 (toWeakBilin B '' A)) (c : 𝕜)
    (hcA : IsVonNBounded 𝕜 (toWeakBilin B '' (c • A))) (y : F) :
    B.polarSeminorm (c • A) hcA y = ‖c‖ * B.polarSeminorm A hA y := by
  by_cases hc : c = 0
  · subst hc
    simp only [norm_zero, zero_mul]
    rw [polarSeminorm_eq_zero_iff]
    rintro _ ⟨_, -, rfl⟩
    simp
  · refine le_antisymm ?_ ?_
    · refine (polarSeminorm_le_iff B hcA (mul_nonneg (norm_nonneg c) (apply_nonneg _ y))).mpr ?_
      rintro _ ⟨x, hx, rfl⟩
      rw [map_smul, LinearMap.smul_apply, norm_smul]
      exact mul_le_mul_of_nonneg_left (norm_apply_le_polarSeminorm B hA hx y) (norm_nonneg c)
    · rw [← le_div_iff₀' (norm_pos_iff.mpr hc)]
      refine (polarSeminorm_le_iff B hA (div_nonneg (apply_nonneg _ y) (norm_nonneg c))).mpr
        fun x hx ↦ ?_
      rw [le_div_iff₀' (norm_pos_iff.mpr hc)]
      have := norm_apply_le_polarSeminorm B hcA (smul_mem_smul_set hx) y
      simpa only [map_smul, LinearMap.smul_apply, norm_smul] using this

/-- On a Mackey disk `K` for `B.flip`, `B.polarSeminorm K` agrees identically with
`B.flip.mackeySeminorm K`. -/
theorem polarSeminorm_eq_mackeySeminorm [Module ℝ E] (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) {K : Set E}
    (hK : B.flip.IsMackeyDisk K) :
    B.polarSeminorm K (hK.isCompact.isVonNBounded 𝕜) = B.flip.mackeySeminorm K hK := by
  ext y
  refine le_antisymm ?_ ?_
  · refine (polarSeminorm_le_iff B _ (apply_nonneg _ y)).mpr fun x hx ↦ ?_
    exact B.flip.norm_apply_le_mackeySeminorm hK y hx
  · refine (B.flip.mackeySeminorm_le_iff hK).mpr fun x hx ↦ ?_
    exact norm_apply_le_polarSeminorm B _ hx y

/-- Passing to the `σ(E, F; B)`-closed absolutely convex hull of `A` preserves the polar
seminorm. -/
theorem polarSeminorm_closedAbsConvexHull_weakBilin (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) {A : Set E}
    (hA : IsVonNBounded 𝕜 (toWeakBilin B '' A))
    (hA' : IsVonNBounded 𝕜
      (toWeakBilin B '' (toWeakBilin B ⁻¹' closedAbsConvexHull 𝕜 (toWeakBilin B '' A)))) :
    B.polarSeminorm (toWeakBilin B ⁻¹' closedAbsConvexHull 𝕜 (toWeakBilin B '' A)) hA' =
      B.polarSeminorm A hA := by
  ext y
  have hsubA : A ⊆ toWeakBilin B ⁻¹' closedAbsConvexHull 𝕜 (toWeakBilin B '' A) := fun x hx ↦ by
    have hmem : toWeakBilin B x ∈ toWeakBilin B '' A := mem_image_of_mem _ hx
    exact (subset_closedAbsConvexHull (𝕜 := 𝕜) (E := WeakBilin B) (s := toWeakBilin B '' A)) hmem
  refine le_antisymm ?_ (polarSeminorm_mono B hA hA' hsubA y)
  refine (polarSeminorm_le_iff B hA' (apply_nonneg _ y)).mpr fun x hx ↦ ?_
  set r : ℝ := B.polarSeminorm A hA y
  have hcont : Continuous (fun z : WeakBilin B ↦ ‖B ((toWeakBilin B).symm z) y‖) :=
    (WeakBilin.eval_continuous B y).norm
  have hS_closed : IsClosed {z : WeakBilin B | ‖B ((toWeakBilin B).symm z) y‖ ≤ r} :=
    isClosed_le hcont continuous_const
  have hsub : toWeakBilin B '' A ⊆ {z : WeakBilin B | ‖B ((toWeakBilin B).symm z) y‖ ≤ r} := by
    rintro _ ⟨u, hu, rfl⟩
    exact norm_apply_le_polarSeminorm B hA hu y
  exact closedAbsConvexHull_min hsub (weakBilin_norm_sublevel_absConvex B y r) hS_closed hx

end PolarSeminorm

/-! ### Section 3: Polar topologies, `PolarSpace`, saturated hull, and Hausdorff criterion -/

section PolarTopologyDef

variable {𝕜 E F : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [AddCommGroup F] [Module 𝕜 F]

/-- The seminorm family on `F` associated with a duality bornology `𝔖` on `E`. -/
def polarSeminormFamily (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) (𝔖 : Set (Set E))
    (h𝔖 : B.IsDualityBornology 𝔖) : SeminormFamily 𝕜 F {A : Set E // A ∈ 𝔖} :=
  fun A ↦ B.polarSeminorm A.1 (h𝔖.isVonNBounded A.2)

/-- Definitional unfolding of `LinearMap.polarSeminormFamily`. -/
theorem polarSeminormFamily_def (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) (𝔖 : Set (Set E))
    (h𝔖 : B.IsDualityBornology 𝔖) :
    B.polarSeminormFamily 𝔖 h𝔖 = fun A ↦ B.polarSeminorm A.1 (h𝔖.isVonNBounded A.2) := rfl

/-- Pointwise evaluation of `LinearMap.polarSeminormFamily`. -/
@[simp, grind =]
theorem polarSeminormFamily_apply (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) (𝔖 : Set (Set E))
    (h𝔖 : B.IsDualityBornology 𝔖) (A : {A : Set E // A ∈ 𝔖}) (y : F) :
    B.polarSeminormFamily 𝔖 h𝔖 A y = B.polarSeminorm A.1 (h𝔖.isVonNBounded A.2) y := rfl

/-- The **polar topology** (topology of uniform convergence on `𝔖`) on `F` induced by a duality
bornology `𝔖` for `B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜`. -/
@[instance_reducible]
def polarTopology (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) (𝔖 : Set (Set E))
    (h𝔖 : B.IsDualityBornology 𝔖) : TopologicalSpace F :=
  (B.polarSeminormFamily 𝔖 h𝔖).moduleFilterBasis.topology

/-- Definitional unfolding of `LinearMap.polarTopology`. -/
theorem polarTopology_def (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) (𝔖 : Set (Set E))
    (h𝔖 : B.IsDualityBornology 𝔖) :
    B.polarTopology 𝔖 h𝔖 = (B.polarSeminormFamily 𝔖 h𝔖).moduleFilterBasis.topology := rfl

end PolarTopologyDef

end LinearMap

section PolarSpaceCarrier

variable {𝕜 E F : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [AddCommGroup F] [Module 𝕜 F]

/-- Type synonym for `F` endowed with the polar topology `B.polarTopology 𝔖 h𝔖`. -/
@[nolint unusedArguments]
def PolarSpace (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) (𝔖 : Set (Set E))
    (_ : B.IsDualityBornology 𝔖) : Type _ := F

namespace PolarSpace

instance instAddCommGroup (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) (𝔖 : Set (Set E))
    (h𝔖 : B.IsDualityBornology 𝔖) : AddCommGroup (PolarSpace B 𝔖 h𝔖) :=
  inferInstanceAs (AddCommGroup F)

instance instSMul {𝕝 : Type*} [SMul 𝕝 F] (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) (𝔖 : Set (Set E))
    (h𝔖 : B.IsDualityBornology 𝔖) : SMul 𝕝 (PolarSpace B 𝔖 h𝔖) :=
  inferInstanceAs (SMul 𝕝 F)

instance instModuleAux {𝕝 : Type*} [Semiring 𝕝] [Module 𝕝 F] (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜)
    (𝔖 : Set (Set E)) (h𝔖 : B.IsDualityBornology 𝔖) : Module 𝕝 (PolarSpace B 𝔖 h𝔖) :=
  inferInstanceAs (Module 𝕝 F)

instance instModule (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) (𝔖 : Set (Set E))
    (h𝔖 : B.IsDualityBornology 𝔖) : Module 𝕜 (PolarSpace B 𝔖 h𝔖) :=
  inferInstanceAs (Module 𝕜 F)

instance instIsScalarTower {𝕝₁ 𝕝₂ : Type*} [SMul 𝕝₁ 𝕝₂] [SMul 𝕝₁ F] [SMul 𝕝₂ F]
    [IsScalarTower 𝕝₁ 𝕝₂ F] (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) (𝔖 : Set (Set E))
    (h𝔖 : B.IsDualityBornology 𝔖) : IsScalarTower 𝕝₁ 𝕝₂ (PolarSpace B 𝔖 h𝔖) :=
  inferInstanceAs (IsScalarTower 𝕝₁ 𝕝₂ F)

instance instNontrivial [Nontrivial F] (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) (𝔖 : Set (Set E))
    (h𝔖 : B.IsDualityBornology 𝔖) : Nontrivial (PolarSpace B 𝔖 h𝔖) :=
  inferInstanceAs (Nontrivial F)

instance instTopologicalSpace (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) (𝔖 : Set (Set E))
    (h𝔖 : B.IsDualityBornology 𝔖) : TopologicalSpace (PolarSpace B 𝔖 h𝔖) :=
  B.polarTopology 𝔖 h𝔖

/-- The polar seminorm family viewed directly on `PolarSpace B 𝔖 h𝔖`. -/
def seminormFamily (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) (𝔖 : Set (Set E))
    (h𝔖 : B.IsDualityBornology 𝔖) :
    SeminormFamily 𝕜 (PolarSpace B 𝔖 h𝔖) {A : Set E // A ∈ 𝔖} :=
  B.polarSeminormFamily 𝔖 h𝔖

/-- The topology on `PolarSpace B 𝔖 h𝔖` is generated by `PolarSpace.seminormFamily`. -/
theorem withSeminorms (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) (𝔖 : Set (Set E))
    (h𝔖 : B.IsDualityBornology 𝔖) :
    WithSeminorms (PolarSpace.seminormFamily B 𝔖 h𝔖) :=
  ⟨rfl⟩

instance instIsTopologicalAddGroup (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) (𝔖 : Set (Set E))
    (h𝔖 : B.IsDualityBornology 𝔖) : IsTopologicalAddGroup (PolarSpace B 𝔖 h𝔖) :=
  (PolarSpace.withSeminorms B 𝔖 h𝔖).isTopologicalAddGroup

instance instContinuousSMul (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) (𝔖 : Set (Set E))
    (h𝔖 : B.IsDualityBornology 𝔖) : ContinuousSMul 𝕜 (PolarSpace B 𝔖 h𝔖) :=
  (PolarSpace.withSeminorms B 𝔖 h𝔖).continuousSMul

instance instLocallyConvexSpace [Module ℝ F] [IsScalarTower ℝ 𝕜 F] (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜)
    (𝔖 : Set (Set E)) (h𝔖 : B.IsDualityBornology 𝔖) :
    LocallyConvexSpace ℝ (PolarSpace B 𝔖 h𝔖) :=
  (PolarSpace.withSeminorms B 𝔖 h𝔖).toLocallyConvexSpace

end PolarSpace

/-- Canonical `𝕜`-linear equivalence identifying `F` with `PolarSpace B 𝔖 h𝔖`. -/
def toPolarSpace (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) (𝔖 : Set (Set E))
    (h𝔖 : B.IsDualityBornology 𝔖) : F ≃ₗ[𝕜] PolarSpace B 𝔖 h𝔖 :=
  LinearEquiv.refl 𝕜 F

/-- Definitional unfolding of `toPolarSpace`. -/
theorem toPolarSpace_def (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) (𝔖 : Set (Set E))
    (h𝔖 : B.IsDualityBornology 𝔖) :
    toPolarSpace B 𝔖 h𝔖 = LinearEquiv.refl 𝕜 F := rfl

@[simp, grind =]
theorem toPolarSpace_symm_apply (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) (𝔖 : Set (Set E))
    (h𝔖 : B.IsDualityBornology 𝔖) (y : F) :
    (toPolarSpace B 𝔖 h𝔖).symm (toPolarSpace B 𝔖 h𝔖 y) = y := rfl

@[simp, grind =]
theorem toPolarSpace_apply_symm (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) (𝔖 : Set (Set E))
    (h𝔖 : B.IsDualityBornology 𝔖) (y : PolarSpace B 𝔖 h𝔖) :
    toPolarSpace B 𝔖 h𝔖 ((toPolarSpace B 𝔖 h𝔖).symm y) = y := rfl

namespace PolarSpace

/-- The polars `{B.polar A | A ∈ 𝔖}` form a neighborhood basis of `0` in `PolarSpace B 𝔖 h𝔖`. -/
theorem hasBasis_nhds_zero_polar (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) (𝔖 : Set (Set E))
    (h𝔖 : B.IsDualityBornology 𝔖) :
    (𝓝 (0 : PolarSpace B 𝔖 h𝔖)).HasBasis (fun A : Set E ↦ A ∈ 𝔖)
      (fun A ↦ toPolarSpace B 𝔖 h𝔖 '' B.polar A) := by
  have hbase := (PolarSpace.withSeminorms B 𝔖 h𝔖).hasBasis_zero_ball
  rw [hasBasis_iff]
  intro U
  constructor
  · intro hU
    obtain ⟨⟨s, r⟩, hr_pos, hsU⟩ := hbase.mem_iff.mp hU
    have hsup_gen : ∀ t : Finset {A : Set E // A ∈ 𝔖}, ∃ A ∈ 𝔖, ∀ a ∈ t, a.1 ⊆ A := by
      intro t
      induction t using Finset.induction with
      | empty =>
        obtain ⟨A₀, hA₀⟩ := h𝔖.nonempty
        exact ⟨A₀, hA₀, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
      | insert a t' _ ih =>
        obtain ⟨A₁, hA₁, hsub₁⟩ := ih
        obtain ⟨A₂, hA₂, hsub_a, hsub_A₁⟩ := h𝔖.directedOn a.1 a.2 A₁ hA₁
        refine ⟨A₂, hA₂, fun b hb ↦ ?_⟩
        rcases Finset.mem_insert.mp hb with rfl | hbt
        · exact hsub_a
        · exact (hsub₁ b hbt).trans hsub_A₁
    obtain ⟨A, hA, hAs⟩ := hsup_gen s
    obtain ⟨c, hc⟩ := NormedField.exists_lt_norm 𝕜 (2 / r)
    have hc_pos : 0 < ‖c‖ := (by positivity : (0 : ℝ) < 2 / r).trans hc
    have hc_ne : c ≠ 0 := norm_pos_iff.mp hc_pos
    obtain ⟨C, hC, hcA⟩ := h𝔖.smul_subset hA hc_ne
    refine ⟨C, hC, fun y hy ↦ hsU ?_⟩
    obtain ⟨y₀, hy₀, rfl⟩ := hy
    rw [Seminorm.mem_ball_zero]
    change (s.sup (PolarSpace.seminormFamily B 𝔖 h𝔖)) (toPolarSpace B 𝔖 h𝔖 y₀) < r
    have hlt_a : ∀ a ∈ s, PolarSpace.seminormFamily B 𝔖 h𝔖 a (toPolarSpace B 𝔖 h𝔖 y₀) < r := by
      intro a ha
      have hle : B.polarSeminorm a.1 (h𝔖.isVonNBounded a.2) y₀ ≤
          B.polarSeminorm A (h𝔖.isVonNBounded hA) y₀ :=
        B.polarSeminorm_mono _ _ (hAs a ha) y₀
      have hc_bound : ‖c‖ * B.polarSeminorm A (h𝔖.isVonNBounded hA) y₀ ≤ 1 := by
        have hsmul_bd : IsVonNBounded 𝕜 (toWeakBilin B '' (c • A)) :=
          (h𝔖.isVonNBounded hC).subset (image_mono hcA)
        rw [← B.polarSeminorm_smul (h𝔖.isVonNBounded hA) c hsmul_bd y₀]
        exact (B.polarSeminorm_mono hsmul_bd (h𝔖.isVonNBounded hC) hcA y₀).trans
          ((B.polarSeminorm_le_one_iff_mem_polar (h𝔖.isVonNBounded hC)).mpr hy₀)
      have hr2 : 2 / r < ‖c‖ := hc
      have h1 : B.polarSeminorm A (h𝔖.isVonNBounded hA) y₀ ≤ 1 / ‖c‖ := by
        rw [le_div_iff₀' hc_pos]
        exact hc_bound
      have h2 : 1 / ‖c‖ < r / 2 := by
        rw [div_lt_div_iff₀ hc_pos two_pos]
        have := (div_lt_iff₀ hr_pos).mp hr2
        linarith
      have h3 : r / 2 < r := by linarith
      exact hle.trans_lt (h1.trans_lt (h2.trans h3))
    rw [Seminorm.finset_sup_apply]
    exact (Finset.sup_lt_iff (α := ℝ≥0) (a := ⟨r, hr_pos.le⟩) hr_pos).mpr fun a ha ↦ hlt_a a ha
  · rintro ⟨A, hA, hAU⟩
    have hball : (B.polarSeminorm A (h𝔖.isVonNBounded hA)).ball 0 1 ⊆ B.polar A := fun y hy ↦
      (B.polarSeminorm_le_one_iff_mem_polar _).mp ((Seminorm.mem_ball_zero _).mp hy).le
    have hmem : (PolarSpace.seminormFamily B 𝔖 h𝔖 ⟨A, hA⟩).ball 0 1 ∈
        𝓝 (0 : PolarSpace B 𝔖 h𝔖) := by
      have hb := hbase.mem_of_mem (i := ({⟨A, hA⟩}, 1)) one_pos
      simpa only [Finset.sup_singleton] using hb
    refine Filter.mem_of_superset hmem fun y hy ↦
      hAU ⟨(toPolarSpace B 𝔖 h𝔖).symm y, hball hy, rfl⟩

/-- Filter convergence in `PolarSpace B 𝔖 h𝔖` is uniform convergence on every `A ∈ 𝔖`. -/
theorem tendsto_iff_uniform {ι : Type*} {l : Filter ι} (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜)
    (𝔖 : Set (Set E)) (h𝔖 : B.IsDualityBornology 𝔖) {f : ι → F} {y₀ : F} :
    Tendsto (fun i ↦ toPolarSpace B 𝔖 h𝔖 (f i)) l (𝓝 (toPolarSpace B 𝔖 h𝔖 y₀)) ↔
      ∀ A ∈ 𝔖, ∀ ε > 0, ∀ᶠ i in l, ∀ x ∈ A, ‖B x (f i - y₀)‖ ≤ ε := by
  rw [(PolarSpace.withSeminorms B 𝔖 h𝔖).tendsto_nhds _ _]
  constructor
  · intro h A hA ε hε
    filter_upwards [h ⟨A, hA⟩ ε hε] with i hi x hx
    exact (B.norm_apply_le_polarSeminorm (h𝔖.isVonNBounded hA) hx (f i - y₀)).trans hi.le
  · intro h ⟨A, hA⟩ ε hε
    filter_upwards [h A hA (ε / 2) (half_pos hε)] with i hi
    have hle : B.polarSeminorm A (h𝔖.isVonNBounded hA) (f i - y₀) ≤ ε / 2 :=
      (B.polarSeminorm_le_iff (h𝔖.isVonNBounded hA) (half_pos hε).le).mpr hi
    exact hle.trans_lt (half_lt_self hε)

/-- **Hausdorff Criterion for Polar Topologies**: `PolarSpace B 𝔖 h𝔖` is `T2` if and only if
`⋃₀ 𝔖` separates points of `F` via `B`. -/
theorem t2Space_iff (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) (𝔖 : Set (Set E))
    (h𝔖 : B.IsDualityBornology 𝔖) :
    T2Space (PolarSpace B 𝔖 h𝔖) ↔ ∀ y : F, (∀ A ∈ 𝔖, ∀ x ∈ A, B x y = 0) → y = 0 := by
  have hT1 := (PolarSpace.withSeminorms B 𝔖 h𝔖).separating_iff_T1
  constructor
  · intro _ y hy
    have h0 : ∀ A : {A : Set E // A ∈ 𝔖}, PolarSpace.seminormFamily B 𝔖 h𝔖 A y = 0 := fun A ↦
      (B.polarSeminorm_eq_zero_iff (h𝔖.isVonNBounded A.2)).mpr (hy A.1 A.2)
    by_contra hy0
    obtain ⟨A, hA⟩ := hT1.mpr inferInstance y hy0
    exact hA (h0 A)
  · intro h
    have : T1Space (PolarSpace B 𝔖 h𝔖) := hT1.mp fun y hy0 ↦ by
      by_contra hall
      push Not at hall
      exact hy0 (h y fun A hA x hx ↦ (B.polarSeminorm_eq_zero_iff (h𝔖.isVonNBounded hA)).mp
        (hall ⟨A, hA⟩) x hx)
    infer_instance

end PolarSpace

end PolarSpaceCarrier

namespace LinearMap

section PolarComparisonAndSaturatedHull

variable {𝕜 E F : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [AddCommGroup F] [Module 𝕜 F]

/-- Monotonicity of polar topologies: if every member of `𝔖₁` is contained in some member of `𝔖₂`,
then `B.polarTopology 𝔖₂ h₂ ≤ B.polarTopology 𝔖₁ h₁` (i.e. the `𝔖₂`-topology is finer). -/
theorem polarTopology_le_of_forall_subset (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜)
    {𝔖₁ 𝔖₂ : Set (Set E)} (h₁ : B.IsDualityBornology 𝔖₁) (h₂ : B.IsDualityBornology 𝔖₂)
    (hsub : ∀ A₁ ∈ 𝔖₁, ∃ A₂ ∈ 𝔖₂, A₁ ⊆ A₂) :
    B.polarTopology 𝔖₂ h₂ ≤ B.polarTopology 𝔖₁ h₁ := by
  let f : PolarSpace B 𝔖₂ h₂ →ₗ[𝕜] PolarSpace B 𝔖₁ h₁ := LinearMap.id
  have hcont : Continuous f :=
    WithSeminorms.continuous_of_isBounded (PolarSpace.withSeminorms B 𝔖₂ h₂)
      (PolarSpace.withSeminorms B 𝔖₁ h₁) f fun ⟨A₁, hA₁⟩ ↦ by
        obtain ⟨A₂, hA₂, hA₁₂⟩ := hsub A₁ hA₁
        refine ⟨{⟨A₂, hA₂⟩}, 1, fun y ↦ ?_⟩
        simp only [Finset.sup_singleton, one_smul, Seminorm.comp_apply]
        exact B.polarSeminorm_mono (h₁.isVonNBounded hA₁) (h₂.isVonNBounded hA₂) hA₁₂ y
  exact continuous_id_iff_le.mp hcont

/-- Two mutually cofinal duality bornologies generate the same polar topology. -/
theorem polarTopology_eq_of_cofinal (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜)
    {𝔖₁ 𝔖₂ : Set (Set E)} (h₁ : B.IsDualityBornology 𝔖₁) (h₂ : B.IsDualityBornology 𝔖₂)
    (h12 : ∀ A₁ ∈ 𝔖₁, ∃ A₂ ∈ 𝔖₂, A₁ ⊆ A₂) (h21 : ∀ A₂ ∈ 𝔖₂, ∃ A₁ ∈ 𝔖₁, A₂ ⊆ A₁) :
    B.polarTopology 𝔖₁ h₁ = B.polarTopology 𝔖₂ h₂ :=
  le_antisymm (B.polarTopology_le_of_forall_subset h₂ h₁ h21)
    (B.polarTopology_le_of_forall_subset h₁ h₂ h12)

/-- The **saturated hull** of a duality bornology `𝔖`: all subsets `S ⊆ E` contained in the
`σ(E, F; B)`-closed absolutely convex hull of some `A ∈ 𝔖`. -/
def saturatedHull (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) (𝔖 : Set (Set E)) : Set (Set E) :=
  {S : Set E | ∃ A ∈ 𝔖, S ⊆ toWeakBilin B ⁻¹' closedAbsConvexHull 𝕜 (toWeakBilin B '' A)}

/-- Definitional unfolding of `LinearMap.saturatedHull`. -/
theorem saturatedHull_def (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) (𝔖 : Set (Set E)) :
    B.saturatedHull 𝔖 =
      {S : Set E | ∃ A ∈ 𝔖, S ⊆ toWeakBilin B ⁻¹' closedAbsConvexHull 𝕜 (toWeakBilin B '' A)} :=
  rfl

/-- Membership characterization for `LinearMap.saturatedHull`. -/
@[simp, grind =]
theorem mem_saturatedHull_iff {B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜} {𝔖 : Set (Set E)} {S : Set E} :
    S ∈ B.saturatedHull 𝔖 ↔
      ∃ A ∈ 𝔖, S ⊆ toWeakBilin B ⁻¹' closedAbsConvexHull 𝕜 (toWeakBilin B '' A) := Iff.rfl

/-- Every member of `𝔖` belongs to `B.saturatedHull 𝔖`. -/
theorem subset_saturatedHull (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) (𝔖 : Set (Set E)) :
    𝔖 ⊆ B.saturatedHull 𝔖 := fun A hA ↦
  ⟨A, hA, fun x hx ↦ by
    have hmem : toWeakBilin B x ∈ toWeakBilin B '' A := mem_image_of_mem _ hx
    exact (subset_closedAbsConvexHull (𝕜 := 𝕜) (E := WeakBilin B) (s := toWeakBilin B '' A)) hmem⟩

/-- The `σ(E, F; B)`-closed absolutely convex hull of a `σ(E, F; B)`-bounded set is
`σ(E, F; B)`-bounded. -/
theorem isVonNBounded_closedAbsConvexHull_weakBilin (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) {A : Set E}
    (hA : IsVonNBounded 𝕜 (toWeakBilin B '' A)) :
    IsVonNBounded 𝕜 (closedAbsConvexHull 𝕜 (toWeakBilin B '' A)) := by
  have himg : toWeakBilin B '' (toWeakBilin B ⁻¹' closedAbsConvexHull 𝕜 (toWeakBilin B '' A)) =
      closedAbsConvexHull 𝕜 (toWeakBilin B '' A) :=
    image_preimage_eq _ (toWeakBilin B).surjective
  rw [← himg, isVonNBounded_weakBilin_iff]
  intro y
  obtain ⟨C, hC⟩ := isVonNBounded_weakBilin_iff.mp hA y
  set r : ℝ := max C 0
  have hcont : Continuous (fun z : WeakBilin B ↦ ‖B ((toWeakBilin B).symm z) y‖) :=
    (WeakBilin.eval_continuous B y).norm
  have hS_closed : IsClosed {z : WeakBilin B | ‖B ((toWeakBilin B).symm z) y‖ ≤ r} :=
    isClosed_le hcont continuous_const
  have hsub : toWeakBilin B '' A ⊆ {z : WeakBilin B | ‖B ((toWeakBilin B).symm z) y‖ ≤ r} := by
    rintro _ ⟨x, hx, rfl⟩
    exact (hC x hx).trans (le_max_left C 0)
  exact ⟨r, fun x hx ↦
    closedAbsConvexHull_min hsub (weakBilin_norm_sublevel_absConvex B y r) hS_closed hx⟩

/-- The saturated hull of a duality bornology is again a duality bornology. -/
theorem isDualityBornology_saturatedHull (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) {𝔖 : Set (Set E)}
    (h𝔖 : B.IsDualityBornology 𝔖) : B.IsDualityBornology (B.saturatedHull 𝔖) := by
  have : ContinuousSMul 𝕜 (WeakBilin B) := B.weakBilin_withSeminorms.continuousSMul
  refine ⟨h𝔖.nonempty.mono (B.subset_saturatedHull 𝔖), ?_, ?_, ?_⟩
  · rintro S₁ ⟨A₁, hA₁, hS₁⟩ S₂ ⟨A₂, hA₂, hS₂⟩
    obtain ⟨A, hA, h1A, h2A⟩ := h𝔖.directedOn A₁ hA₁ A₂ hA₂
    have hm₁ : closedAbsConvexHull 𝕜 (toWeakBilin B '' A₁) ⊆
        closedAbsConvexHull 𝕜 (toWeakBilin B '' A) :=
      (closedAbsConvexHull 𝕜).monotone (image_mono h1A)
    have hm₂ : closedAbsConvexHull 𝕜 (toWeakBilin B '' A₂) ⊆
        closedAbsConvexHull 𝕜 (toWeakBilin B '' A) :=
      (closedAbsConvexHull 𝕜).monotone (image_mono h2A)
    refine ⟨S₁ ∪ S₂, ⟨A, hA, union_subset (hS₁.trans (preimage_mono hm₁))
      (hS₂.trans (preimage_mono hm₂))⟩, subset_union_left, subset_union_right⟩
  · rintro S ⟨A, hA, hSA⟩
    refine (B.isVonNBounded_closedAbsConvexHull_weakBilin (h𝔖.isVonNBounded hA)).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hSA hx
  · rintro S ⟨A, hA, hSA⟩ c hc
    obtain ⟨C, hC, hcA⟩ := h𝔖.smul_subset hA hc
    refine ⟨c • S, ⟨C, hC, ?_⟩, Subset.rfl⟩
    have hcl_sub : c • closedAbsConvexHull 𝕜 (toWeakBilin B '' A) ⊆
        closedAbsConvexHull 𝕜 (toWeakBilin B '' C) := by
      let T : Set (WeakBilin B) :=
        (fun z : WeakBilin B ↦ c • z) ⁻¹' closedAbsConvexHull 𝕜 (toWeakBilin B '' C)
      have hT_closed : IsClosed T :=
        isClosed_closedAbsConvexHull.preimage (continuous_const_smul c)
      have hT_eq : T = c⁻¹ • closedAbsConvexHull 𝕜 (toWeakBilin B '' C) := by
        ext z
        constructor
        · intro hz
          exact ⟨c • z, hz, inv_smul_smul₀ hc z⟩
        · rintro ⟨w, hw, rfl⟩
          change c • (c⁻¹ • w) ∈ closedAbsConvexHull 𝕜 (toWeakBilin B '' C)
          rwa [smul_inv_smul₀ hc]
      have hT_abs : AbsConvex 𝕜 T := by
        rw [hT_eq]
        exact ⟨(absConvex_convexClosedHull (𝕜 := 𝕜)).1.smul c⁻¹,
          (absConvex_convexClosedHull (𝕜 := 𝕜)).2.smul c⁻¹⟩
      have hA_sub : toWeakBilin B '' A ⊆ T := by
        rintro _ ⟨x, hx, rfl⟩
        exact subset_closedAbsConvexHull (mem_image_of_mem _ (hcA (smul_mem_smul_set hx)))
      have hmin := closedAbsConvexHull_min hA_sub hT_abs hT_closed
      rintro _ ⟨z, hz, rfl⟩
      exact hmin hz
    rintro _ ⟨x, hx, rfl⟩
    exact hcl_sub (smul_mem_smul_set (hSA hx))

/-- **Saturated Hull Invariance**: replacing a duality bornology `𝔖` by its saturated hull does
not change the induced polar topology on `F`. -/
theorem polarTopology_saturatedHull_eq (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) {𝔖 : Set (Set E)}
    (h𝔖 : B.IsDualityBornology 𝔖) :
    B.polarTopology (B.saturatedHull 𝔖) (B.isDualityBornology_saturatedHull h𝔖) =
      B.polarTopology 𝔖 h𝔖 := by
  refine le_antisymm
    (B.polarTopology_le_of_forall_subset h𝔖 (B.isDualityBornology_saturatedHull h𝔖)
      fun A hA ↦ ⟨A, B.subset_saturatedHull 𝔖 hA, Subset.rfl⟩) ?_
  let f : PolarSpace B 𝔖 h𝔖 →ₗ[𝕜]
      PolarSpace B (B.saturatedHull 𝔖) (B.isDualityBornology_saturatedHull h𝔖) := LinearMap.id
  have hcont : Continuous f :=
    WithSeminorms.continuous_of_isBounded (PolarSpace.withSeminorms B 𝔖 h𝔖)
      (PolarSpace.withSeminorms B (B.saturatedHull 𝔖) (B.isDualityBornology_saturatedHull h𝔖))
      f fun ⟨S, hS⟩ ↦ by
        obtain ⟨A, hA, hSA⟩ := hS
        refine ⟨{⟨A, hA⟩}, 1, fun y ↦ ?_⟩
        simp only [Finset.sup_singleton, one_smul, Seminorm.comp_apply]
        have hA' : IsVonNBounded 𝕜
            (toWeakBilin B '' (toWeakBilin B ⁻¹'
              closedAbsConvexHull 𝕜 (toWeakBilin B '' A))) := by
          rw [image_preimage_eq _ (toWeakBilin B).surjective]
          exact B.isVonNBounded_closedAbsConvexHull_weakBilin (h𝔖.isVonNBounded hA)
        have hS_bd := (B.isDualityBornology_saturatedHull h𝔖).isVonNBounded ⟨A, hA, hSA⟩
        calc B.polarSeminorm S hS_bd y
            ≤ B.polarSeminorm
                (toWeakBilin B ⁻¹' closedAbsConvexHull 𝕜 (toWeakBilin B '' A)) hA' y :=
              B.polarSeminorm_mono _ hA' hSA y
          _ = B.polarSeminorm A (h𝔖.isVonNBounded hA) y := by
              rw [B.polarSeminorm_closedAbsConvexHull_weakBilin (h𝔖.isVonNBounded hA) hA']
  exact continuous_id_iff_le.mp hcont

end PolarComparisonAndSaturatedHull

/-! ### Section 4: Weak, Mackey, and Strong Polar Topologies -/

section WeakMackeyStrong

variable {𝕜 E F : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [AddCommGroup F] [Module 𝕜 F]

/-- The polar topology of finite subsets of `E` is precisely the weak topology `σ(F, E; B.flip)`. -/
theorem polarTopology_finiteBornology_eq_weakBilin (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) :
    B.polarTopology (finiteBornology E) (B.isDualityBornology_finiteBornology) =
      (inferInstance : TopologicalSpace (WeakBilin B.flip)) := by
  have h1 : B.polarTopology (finiteBornology E) (B.isDualityBornology_finiteBornology) ≤
      (inferInstance : TopologicalSpace (WeakBilin B.flip)) := by
    let f : PolarSpace B (finiteBornology E) (B.isDualityBornology_finiteBornology) →ₗ[𝕜]
        WeakBilin B.flip := LinearMap.id
    have hcont : Continuous f :=
      WithSeminorms.continuous_of_isBounded
        (PolarSpace.withSeminorms B (finiteBornology E) (B.isDualityBornology_finiteBornology))
        (B.flip.weakBilin_withSeminorms) f fun x ↦ by
          refine ⟨{⟨{x}, finite_singleton x⟩}, 1, fun y ↦ ?_⟩
          simp only [Finset.sup_singleton, one_smul, Seminorm.comp_apply]
          exact B.norm_apply_le_polarSeminorm
            (B.isDualityBornology_finiteBornology.isVonNBounded (finite_singleton x))
            (mem_singleton x) y
    exact continuous_id_iff_le.mp hcont
  have h2 : (inferInstance : TopologicalSpace (WeakBilin B.flip)) ≤
      B.polarTopology (finiteBornology E) (B.isDualityBornology_finiteBornology) := by
    let f : WeakBilin B.flip →ₗ[𝕜]
        PolarSpace B (finiteBornology E) (B.isDualityBornology_finiteBornology) := LinearMap.id
    have hcont : Continuous f :=
      WithSeminorms.continuous_of_isBounded (B.flip.weakBilin_withSeminorms)
        (PolarSpace.withSeminorms B (finiteBornology E) (B.isDualityBornology_finiteBornology))
        f fun ⟨A, hA⟩ ↦ by
          refine ⟨hA.toFinset, 1, fun y ↦ ?_⟩
          simp only [one_smul, Seminorm.comp_apply]
          refine (B.polarSeminorm_le_iff (B.isDualityBornology_finiteBornology.isVonNBounded hA)
            (apply_nonneg _ y)).mpr fun x hx ↦ ?_
          exact (Finset.le_sup (f := B.flip.toSeminormFamily) (hA.mem_toFinset.mpr hx)) y
    exact continuous_id_iff_le.mp hcont
  exact le_antisymm h1 h2

/-- The polar topology of Mackey disks in `E` for `B.flip` is precisely the Mackey topology
`τ(F, E; B.flip)`. -/
theorem polarTopology_mackeyBornology_eq_mackeyTopology [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) :
    B.polarTopology B.mackeyBornology B.isDualityBornology_mackeyBornology =
      B.flip.mackeyTopology := by
  have hfam : B.polarSeminormFamily B.mackeyBornology B.isDualityBornology_mackeyBornology =
      mackeySeminormFamily B.flip := by
    funext K
    exact B.polarSeminorm_eq_mackeySeminorm K.2
  rw [LinearMap.polarTopology_def, LinearMap.mackeyTopology_def, hfam]
  rfl

/-- The **strong bilinear topology** `β(F, E; B.flip)` on `F`: the polar topology of all
`σ(E, F; B)`-bounded subsets of `E`. -/
@[instance_reducible]
def strongBilinTopology (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) : TopologicalSpace F :=
  B.polarTopology B.weakBoundedBornology B.isDualityBornology_weakBoundedBornology

/-- Definitional unfolding of `LinearMap.strongBilinTopology`. -/
theorem strongBilinTopology_def (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) :
    B.strongBilinTopology =
      B.polarTopology B.weakBoundedBornology B.isDualityBornology_weakBoundedBornology := rfl

/-- The strong topology `β(F, E; B.flip)` is finer than the Mackey topology `τ(F, E; B.flip)`. -/
theorem strongBilinTopology_le_mackeyTopology [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) :
    B.strongBilinTopology ≤ B.flip.mackeyTopology := by
  rw [strongBilinTopology_def, ← B.polarTopology_mackeyBornology_eq_mackeyTopology]
  exact B.polarTopology_le_of_forall_subset B.isDualityBornology_mackeyBornology
    B.isDualityBornology_weakBoundedBornology
    fun K hK ↦ ⟨K, hK.isCompact.isVonNBounded 𝕜, Subset.rfl⟩

/-- The Mackey topology `τ(F, E; B.flip)` is finer than the weak topology `σ(F, E; B.flip)`. -/
theorem mackeyTopology_le_weakBilin_flip [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) :
    B.flip.mackeyTopology ≤ (inferInstance : TopologicalSpace (WeakBilin B.flip)) :=
  B.flip.mackeyTopology_le_weakBilin

end WeakMackeyStrong

end LinearMap

/-! ### Section 5: Locally convex topologies via the equicontinuous compactology -/

section EquicontinuousPolarCharacterization

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
  [IsScalarTower ℝ 𝕜 E] [tE : TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E]

/-- **Equicontinuous Representation Theorem**: the topology of any locally convex space `E` over
`[RCLike 𝕜]` is identical to the polar topology on `E` of all equicontinuous subsets of
`StrongDual 𝕜 E`. -/
theorem LocallyConvexSpace.topology_eq_polarTopology_equicontinuous :
    tE = (topDualPairing 𝕜 E).polarTopology (StrongDual.equicontinuousBornology 𝕜 E)
      (StrongDual.isDualityBornology_equicontinuousBornology 𝕜 E) := by
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  have : LocallyConvexSpace 𝕜 E := LocallyConvexSpace.of_real
  -- Step 1: `tE ≤ polarTopology` (every equicontinuous polar seminorm is continuous on `E`).
  have hle : tE ≤ (topDualPairing 𝕜 E).polarTopology (StrongDual.equicontinuousBornology 𝕜 E)
      (StrongDual.isDualityBornology_equicontinuousBornology 𝕜 E) := by
    let f : E →ₗ[𝕜] PolarSpace (topDualPairing 𝕜 E) (StrongDual.equicontinuousBornology 𝕜 E)
        (StrongDual.isDualityBornology_equicontinuousBornology 𝕜 E) := LinearMap.id
    have hcont : Continuous f :=
      (PolarSpace.withSeminorms (topDualPairing 𝕜 E)
        (StrongDual.equicontinuousBornology 𝕜 E)
        (StrongDual.isDualityBornology_equicontinuousBornology 𝕜 E)).continuous_of_continuous_comp
        f fun ⟨H, hH⟩ ↦ by
          obtain ⟨p, hp_cont, hpH⟩ :=
            StrongDual.isEquicontinuous_iff_exists_continuous_seminorm.mp hH
          have hdom : (PolarSpace.seminormFamily (topDualPairing 𝕜 E)
              (StrongDual.equicontinuousBornology 𝕜 E)
              (StrongDual.isDualityBornology_equicontinuousBornology 𝕜 E) ⟨H, hH⟩).comp f ≤ p := by
            intro x
            refine ((topDualPairing 𝕜 E).polarSeminorm_le_iff
              ((StrongDual.isDualityBornology_equicontinuousBornology 𝕜 E).isVonNBounded hH)
              (apply_nonneg p x)).mpr fun φ hφ ↦ hpH φ hφ x
          exact Seminorm.continuous_of_le hp_cont hdom
    exact continuous_id_iff_le.mp hcont
  -- Step 2: `polarTopology ≤ tE` (every `0`-nhd contains `polar (polar U)` by Bipolar Theorem).
  have hge : (topDualPairing 𝕜 E).polarTopology (StrongDual.equicontinuousBornology 𝕜 E)
      (StrongDual.isDualityBornology_equicontinuousBornology 𝕜 E) ≤ tE := by
    let g : PolarSpace (topDualPairing 𝕜 E) (StrongDual.equicontinuousBornology 𝕜 E)
        (StrongDual.isDualityBornology_equicontinuousBornology 𝕜 E) →ₗ[𝕜] E := LinearMap.id
    have hcont : Continuous g := by
      refine continuous_of_continuousAt_zero g ?_
      rw [ContinuousAt, map_zero]
      intro U hU
      obtain ⟨V, ⟨hV0, hVopen, hVabs⟩, hVU⟩ := (nhds_hasBasis_absConvex_open 𝕜 E).mem_iff.mp hU
      have hV_nhds : V ∈ 𝓝 (0 : E) := hVopen.mem_nhds hV0
      have hV2_nhds : (2 : 𝕜)⁻¹ • V ∈ 𝓝 (0 : E) :=
        (set_smul_mem_nhds_zero_iff (inv_ne_zero (two_ne_zero (α := 𝕜)))).mpr hV_nhds
      have hcl_sub : closure ((2 : 𝕜)⁻¹ • V) ⊆ V := by
        intro x hx
        have hmem_nhds : (fun y : E ↦ x - y) ⁻¹' ((2 : 𝕜)⁻¹ • V) ∈ 𝓝 x := by
          have hc : ContinuousAt (fun y : E ↦ x - y) x :=
            (continuous_const.sub continuous_id).continuousAt
          exact hc.preimage_mem_nhds (by simpa [sub_self] using hV2_nhds)
        obtain ⟨y, hy_sub, hy_mem⟩ := mem_closure_iff_nhds.mp hx _ hmem_nhds
        obtain ⟨v₁, hv₁, hv₁_eq⟩ := hy_sub
        obtain ⟨v₂, hv₂, hv₂_eq⟩ := hy_mem
        have hv₁_eq' : (2 : 𝕜)⁻¹ • v₁ = x - y := hv₁_eq
        have hv₂_eq' : (2 : 𝕜)⁻¹ • v₂ = y := hv₂_eq
        have hx_eq : x = (2 : 𝕜)⁻¹ • v₁ + (2 : 𝕜)⁻¹ • v₂ := by
          rw [hv₁_eq', hv₂_eq']; abel
        rw [hx_eq]
        have hhalf : (0 : ℝ) ≤ (2 : ℝ)⁻¹ := by norm_num
        have hsum : (2 : ℝ)⁻¹ + (2 : ℝ)⁻¹ = 1 := by norm_num
        have hconv := (hVabs.2.lift ℝ) hv₁ hv₂ hhalf hhalf hsum
        have hsmul : ∀ v : E, (2 : ℝ)⁻¹ • v = (2 : 𝕜)⁻¹ • v := fun v ↦ by
          rw [RCLike.real_smul_eq_coe_smul (K := 𝕜)]
          simp only [map_inv₀, map_ofNat]
        simpa only [hsmul] using hconv
      have hbp : (topDualPairing 𝕜 E).polar (StrongDual.polar 𝕜 ((2 : 𝕜)⁻¹ • V)) ⊆ U := by
        have hV2_abs : AbsConvex 𝕜 ((2 : 𝕜)⁻¹ • V) :=
          ⟨hVabs.1.smul _, hVabs.2.smul _⟩
        have hbi : (topDualPairing 𝕜 E).polar (StrongDual.polar 𝕜 ((2 : 𝕜)⁻¹ • V)) =
            closure ((2 : 𝕜)⁻¹ • V) :=
          hV2_abs.bipolar_eq_closure ⟨0, ⟨0, hV0, smul_zero _⟩⟩
        rw [hbi]
        exact hcl_sub.trans hVU
      have hpol_mem : toPolarSpace (topDualPairing 𝕜 E)
          (StrongDual.equicontinuousBornology 𝕜 E)
          (StrongDual.isDualityBornology_equicontinuousBornology 𝕜 E) ''
            (topDualPairing 𝕜 E).polar (StrongDual.polar 𝕜 ((2 : 𝕜)⁻¹ • V)) ∈
          𝓝 (0 : PolarSpace (topDualPairing 𝕜 E) (StrongDual.equicontinuousBornology 𝕜 E)
            (StrongDual.isDualityBornology_equicontinuousBornology 𝕜 E)) :=
        (PolarSpace.hasBasis_nhds_zero_polar _ _ _).mem_of_mem
          (StrongDual.isEquicontinuous_polar_nhds hV2_nhds)
      exact Filter.mem_of_superset hpol_mem (by rintro _ ⟨x, hx, rfl⟩; exact hbp hx)
    exact continuous_id_iff_le.mp hcont
  exact le_antisymm hle hge

/-- **Equicontinuous Compactology Representation Theorem**: the topology of any locally convex
space `E` coincides identically with the polar topology of `StrongDual.equicontinuousCompactology`.
-/
theorem LocallyConvexSpace.topology_eq_polarTopology_equicontinuousCompactology :
    tE = (topDualPairing 𝕜 E).polarTopology (StrongDual.equicontinuousCompactology 𝕜 E)
      (StrongDual.isDualityBornology_equicontinuousCompactology 𝕜 E) := by
  have h1 := LocallyConvexSpace.topology_eq_polarTopology_equicontinuous (𝕜 := 𝕜) (E := E)
  have h2 := (topDualPairing 𝕜 E).polarTopology_eq_of_cofinal
    (StrongDual.isDualityBornology_equicontinuousBornology 𝕜 E)
    (StrongDual.isDualityBornology_equicontinuousCompactology 𝕜 E)
    (fun H hH ↦ by
      obtain ⟨K, hK, hHK⟩ := StrongDual.exists_mem_equicontinuousDiskCompactology_superset 𝕜 E hH
      exact ⟨K, StrongDual.equicontinuousDiskCompactology_subset 𝕜 E hK, hHK⟩)
    (fun K hK ↦ ⟨K, hK.1, Subset.rfl⟩)
  exact h1.trans h2

/-- **Equicontinuous Disk Compactology Representation Theorem**: the topology of any locally convex
space `E` coincides identically with the polar topology of closed absolutely convex equicontinuous
subsets of `StrongDual 𝕜 E`. -/
theorem LocallyConvexSpace.topology_eq_polarTopology_equicontinuousDiskCompactology :
    tE = (topDualPairing 𝕜 E).polarTopology (StrongDual.equicontinuousDiskCompactology 𝕜 E)
      (StrongDual.isDualityBornology_equicontinuousDiskCompactology 𝕜 E) := by
  have h1 := LocallyConvexSpace.topology_eq_polarTopology_equicontinuous (𝕜 := 𝕜) (E := E)
  have h2 := (topDualPairing 𝕜 E).polarTopology_eq_of_cofinal
    (StrongDual.isDualityBornology_equicontinuousBornology 𝕜 E)
    (StrongDual.isDualityBornology_equicontinuousDiskCompactology 𝕜 E)
    (fun H hH ↦ StrongDual.exists_mem_equicontinuousDiskCompactology_superset 𝕜 E hH)
    (fun K hK ↦ ⟨K, hK.1, Subset.rfl⟩)
  exact h1.trans h2

/-- A filter/net in a locally convex space `E` converges to `x₀` if and only if it converges
uniformly on every equicontinuous subset of `StrongDual 𝕜 E`. -/
theorem LocallyConvexSpace.tendsto_iff_uniform_equicontinuous {ι : Type*} {l : Filter ι}
    {f : ι → E} {x₀ : E} :
    Tendsto f l (𝓝 x₀) ↔
      ∀ H : Set (StrongDual 𝕜 E), StrongDual.IsEquicontinuous H →
        ∀ ε > 0, ∀ᶠ i in l, ∀ φ ∈ H, ‖φ (f i - x₀)‖ ≤ ε := by
  have heq := LocallyConvexSpace.topology_eq_polarTopology_equicontinuous (𝕜 := 𝕜) (E := E)
  have hiff := PolarSpace.tendsto_iff_uniform (l := l) (topDualPairing 𝕜 E)
    (StrongDual.equicontinuousBornology 𝕜 E)
    (StrongDual.isDualityBornology_equicontinuousBornology 𝕜 E) (f := f) (y₀ := x₀)
  have hnhds : @nhds E tE x₀ =
      @nhds E ((topDualPairing 𝕜 E).polarTopology (StrongDual.equicontinuousBornology 𝕜 E)
        (StrongDual.isDualityBornology_equicontinuousBornology 𝕜 E)) x₀ := by
    congr 1
  rw [hnhds]
  exact hiff

/-- A filter/net in a locally convex space `E` converges to `x₀` if and only if it converges
uniformly on every closed absolutely convex equicontinuous subset of `StrongDual 𝕜 E`. -/
theorem LocallyConvexSpace.tendsto_iff_uniform_equicontinuousDisk {ι : Type*} {l : Filter ι}
    {f : ι → E} {x₀ : E} :
    Tendsto f l (𝓝 x₀) ↔
      ∀ K ∈ StrongDual.equicontinuousDiskCompactology 𝕜 E,
        ∀ ε > 0, ∀ᶠ i in l, ∀ φ ∈ K, ‖φ (f i - x₀)‖ ≤ ε := by
  have heq :=
    LocallyConvexSpace.topology_eq_polarTopology_equicontinuousDiskCompactology (𝕜 := 𝕜) (E := E)
  have hiff := PolarSpace.tendsto_iff_uniform (l := l) (topDualPairing 𝕜 E)
    (StrongDual.equicontinuousDiskCompactology 𝕜 E)
    (StrongDual.isDualityBornology_equicontinuousDiskCompactology 𝕜 E) (f := f) (y₀ := x₀)
  have hnhds : @nhds E tE x₀ =
      @nhds E ((topDualPairing 𝕜 E).polarTopology (StrongDual.equicontinuousDiskCompactology 𝕜 E)
        (StrongDual.isDualityBornology_equicontinuousDiskCompactology 𝕜 E)) x₀ := by
    congr 1
  rw [hnhds]
  exact hiff

end EquicontinuousPolarCharacterization

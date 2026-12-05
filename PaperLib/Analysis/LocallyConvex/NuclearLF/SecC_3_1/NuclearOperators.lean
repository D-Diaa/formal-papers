/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.BanachDisk
public import PaperLib.Analysis.LocallyConvex.Completion
public import PaperLib.Analysis.LocallyConvex.Nuclear
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_3_1.StrongTopology
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Equicontinuity

/-!
# Minkowski Local Banach Spaces, Banach Discs, and General Nuclear Operators

This module develops Minkowski local Banach spaces `p_U.LocalCompletion` associated to convex
circled neighborhoods of zero, `𝕜`-Banach disc spaces `LocallyConvex.DiskSpan 𝕜 B`, induced
Banach-space factorizations `LocallyConvex.inducedBanachMap`, and general nuclear operators
`LocallyConvex.IsNuclearOperator` between locally convex spaces over `[RCLike 𝕜]`, including
the equicontinuous/Banach-disc series characterization with vanishing refinements, strong
convergence of nuclear series, approximation by finite-rank operators, and compactness.

## Main declarations

- `Seminorm.toLocalCompletionCLM`, `LocallyConvex.span_eq_top_of_absorbent`,
  `LocallyConvex.continuous_gaugeSeminorm`: Minkowski seminorms and continuous maps to local
  Banach completions.
- `LocallyConvex.IsBoundedDisk`, `LocallyConvex.DiskSpan`, `LocallyConvex.IsBanachDisk`,
  `LocallyConvex.span_eq_iUnion_nat_smul`, `LocallyConvex.diskSpanEquivReal`,
  `LocallyConvex.isBanachDisk_iff_real`, `LocallyConvex.diskSpanInclusion`,
  `LocallyConvex.isBanachDisk_closedBall`, `LocallyConvex.diskSpanClosedBallEquiv`:
  `𝕜`-Banach discs and their Minkowski-gauge Banach spaces.
- `LocallyConvex.inducedBanachMap`, `LocallyConvex.inducedBanachMap_factorization`:
  induced Banach-space operator `Ê_U →L[𝕜] F_B` and factorization of `T : E →L[𝕜] F`.
- `LocallyConvex.IsNuclearOperator`,
  `LocallyConvex.isNuclearOperator_iff_mem_nuclearOperators`,
  `LocallyConvex.isNuclearOperator_iff_mem_range_completedProjectiveTensorToCLM`:
  general nuclear operators and coincidence with Banach-space nuclearity.
- `LocallyConvex.exists_hasSum_of_nuclear_series`,
  `LocallyConvex.isNuclearOperator_iff_exists_series`,
  `LocallyConvex.exists_series_tendsto_zero_of_isNuclearOperator`,
  `LocallyConvex.isNuclearOperator_iff_exists_series_tendsto_zero`,
  `LocallyConvex.mem_closure_finiteRank_of_isNuclearOperator`:
  strong convergence of nuclear series, equicontinuous/Banach-disc series characterizations with
  vanishing refinements, and approximation by finite-rank operators.
- `LocallyConvex.isCompactOperator_of_isNuclearOperator`,
  `LocallyConvex.exists_nhds_isCompact_closure_image_of_isNuclearOperator`,
  `LocallyConvex.isNuclearOperator_id_euclideanSpace_complex_fin_two`,
  `LocallyConvex.not_isNuclearOperator_id_lp_two_complex`:
  compactness of nuclear operators and positive/negative separation witnesses.
-/

@[expose] public section

open Bornology Filter Set Topology UniformSpace
open scoped ComplexOrder NNReal Pointwise Topology

/-! ### Continuous map to local Banach completions -/

namespace Seminorm

section ToLocalCompletionCLM

variable {𝕜 E : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [TopologicalSpace E] [IsTopologicalAddGroup E]

/-- The canonical continuous `𝕜`-linear map `E →L[𝕜] p.LocalCompletion` associated to a
continuous seminorm `p` on a topological vector space `E`. -/
noncomputable def toLocalCompletionCLM {p : Seminorm 𝕜 E} (hp : Continuous p) :
    E →L[𝕜] p.LocalCompletion :=
  ⟨p.toLocalCompletion, p.continuous_toLocalCompletion hp⟩

@[simp, grind =]
theorem toLocalCompletionCLM_apply {p : Seminorm 𝕜 E} (hp : Continuous p) (x : E) :
    toLocalCompletionCLM hp x = p.toLocalCompletion x := rfl

@[grind =]
theorem norm_toLocalCompletionCLM {p : Seminorm 𝕜 E} (hp : Continuous p) (x : E) :
    ‖toLocalCompletionCLM hp x‖ = p x :=
  p.norm_toLocalCompletion x

end ToLocalCompletionCLM

end Seminorm

namespace LocallyConvex

/-! ### Part 1A: Minkowski local Banach spaces `Ê_U` -/

section LocalBanachMinkowski

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
  [IsScalarTower ℝ 𝕜 E]

/-- An `ℝ`-absorbent subset `U ⊆ E` generates `E` as a `𝕜`-submodule. -/
theorem span_eq_top_of_absorbent {U : Set E} (hU_abs : Absorbent ℝ U) :
    Submodule.span 𝕜 U = ⊤ := by
  refine Submodule.eq_top_iff'.mpr fun x ↦ ?_
  obtain ⟨r, hr, hrx⟩ := (hU_abs x).exists_pos
  have hmem : x ∈ r • U := hrx r (by simp [Real.norm_eq_abs, abs_of_pos hr]) (mem_singleton x)
  rcases hmem with ⟨u, hu, hru⟩
  have hx : x = (r : 𝕜) • u := by
    simpa [RCLike.real_smul_eq_coe_smul] using hru.symm
  rw [hx]
  exact (Submodule.span 𝕜 U).smul_mem (r : 𝕜) (Submodule.subset_span hu)

/-- The Minkowski gauge seminorm `gaugeSeminorm` of a convex circled neighborhood of `0` is
continuous. -/
@[fun_prop]
theorem continuous_gaugeSeminorm [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] {U : Set E} (hU_bal : Balanced 𝕜 U) (hU_conv : Convex ℝ U)
    (hU_nhds : U ∈ 𝓝 (0 : E)) :
    Continuous (gaugeSeminorm hU_bal hU_conv (absorbent_nhds_zero hU_nhds)) :=
  continuous_gauge hU_conv hU_nhds

end LocalBanachMinkowski

/-! ### Part 1B: `𝕜`-bounded discs, Minkowski-gauge spans `F_B`, and `𝕜`-Banach discs -/

private lemma balanced_real_of_RCLike {𝕜 F : Type*} [RCLike 𝕜] [AddCommGroup F] [Module 𝕜 F]
    [Module ℝ F] [IsScalarTower ℝ 𝕜 F] {B : Set F} (hbal : Balanced 𝕜 B) : Balanced ℝ B := by
  intro r hr x hx
  rcases hx with ⟨b, hb, rfl⟩
  have hnorm : ‖(r : 𝕜)‖ ≤ 1 := by simpa [RCLike.norm_ofReal, Real.norm_eq_abs] using hr
  have hmem : (r : 𝕜) • b ∈ B := hbal.smul_mem hnorm hb
  simpa [RCLike.real_smul_eq_coe_smul] using hmem

section BoundedDiskDef

variable (𝕜 : Type*) [RCLike 𝕜]
variable {F : Type*} [AddCommGroup F] [Module 𝕜 F] [Module ℝ F] [TopologicalSpace F]

/-- A subset `B` of a topological `𝕜`-vector space `F` is a **`𝕜`-bounded disc**
(`LocallyConvex.IsBoundedDisk 𝕜 B`) if `0 ∈ B`, `B` is `𝕜`-balanced (circled), `ℝ`-convex, and
von Neumann bounded over `𝕜`. -/
class IsBoundedDisk (B : Set F) : Prop where
  /-- A bounded disc contains `0`. -/
  zero_mem : (0 : F) ∈ B
  /-- A bounded disc is circled (`𝕜`-balanced). -/
  balanced : Balanced 𝕜 B
  /-- A bounded disc is convex over `ℝ`. -/
  convex : Convex ℝ B
  /-- A bounded disc is von Neumann bounded over `𝕜`. -/
  isVonNBounded : IsVonNBounded 𝕜 B

/-- Characterization of `LocallyConvex.IsBoundedDisk`. -/
@[simp, grind =]
theorem isBoundedDisk_iff {B : Set F} :
    IsBoundedDisk 𝕜 B ↔
      (0 : F) ∈ B ∧ Balanced 𝕜 B ∧ Convex ℝ B ∧ IsVonNBounded 𝕜 B :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h0, hb, hc, hv⟩ ↦ ⟨h0, hb, hc, hv⟩⟩

end BoundedDiskDef

section BoundedDiskRealBridge

variable (𝕜 : Type*) [RCLike 𝕜]
variable {F : Type*} [AddCommGroup F] [Module 𝕜 F] [Module ℝ F] [IsScalarTower ℝ 𝕜 F]
  [TopologicalSpace F]

/-- Every `𝕜`-bounded disc is a real bounded disc (`_root_.IsBoundedDisk B`). -/
theorem IsBoundedDisk.toReal {B : Set F} (hB : IsBoundedDisk 𝕜 B) :
    _root_.IsBoundedDisk B where
  zero_mem := hB.zero_mem
  balanced := balanced_real_of_RCLike hB.balanced
  convex := hB.convex
  isVonNBounded := hB.isVonNBounded.restrict_scalars ℝ

/-- A `𝕜`-balanced real bounded disc is a `𝕜`-bounded disc when scalar multiplication by `𝕜` is
continuous. -/
theorem isBoundedDisk_of_real [ContinuousSMul 𝕜 F] {B : Set F}
    (hbal : Balanced 𝕜 B) (hB : _root_.IsBoundedDisk B) :
    IsBoundedDisk 𝕜 B where
  zero_mem := hB.zero_mem
  balanced := hbal
  convex := hB.convex
  isVonNBounded := hB.isVonNBounded.extend_scalars 𝕜

/-- Over a topological vector space with continuous `𝕜`-scalar multiplication,
`LocallyConvex.IsBoundedDisk 𝕜 B` holds iff `B` is `𝕜`-balanced and `_root_.IsBoundedDisk B`. -/
theorem isBoundedDisk_iff_real [ContinuousSMul 𝕜 F] {B : Set F} :
    IsBoundedDisk 𝕜 B ↔ Balanced 𝕜 B ∧ _root_.IsBoundedDisk B :=
  ⟨fun h ↦ ⟨h.balanced, h.toReal 𝕜⟩, fun ⟨hbal, hB⟩ ↦ isBoundedDisk_of_real 𝕜 hbal hB⟩

end BoundedDiskRealBridge

section DiskSpanAlg

variable (𝕜 : Type*) [RCLike 𝕜]
variable {F : Type*} [AddCommGroup F] [Module 𝕜 F]

/-- The `𝕜`-linear span `F_B = Submodule.span 𝕜 B` equipped with the Minkowski gauge of `B`. -/
def DiskSpan (B : Set F) : Type _ := ↥(Submodule.span 𝕜 B)

namespace DiskSpan

/-- Additive commutative group structure on `LocallyConvex.DiskSpan 𝕜 B`. -/
instance instAddCommGroup (B : Set F) : AddCommGroup (DiskSpan 𝕜 B) :=
  inferInstanceAs (AddCommGroup ↥(Submodule.span 𝕜 B))

/-- `𝕜`-module structure on `LocallyConvex.DiskSpan 𝕜 B`. -/
instance instModule (B : Set F) : Module 𝕜 (DiskSpan 𝕜 B) :=
  inferInstanceAs (Module 𝕜 ↥(Submodule.span 𝕜 B))

/-- `ℝ`-module structure on `LocallyConvex.DiskSpan 𝕜 B`, compatible with `Module 𝕜`. -/
instance instModuleReal (B : Set F) : Module ℝ (DiskSpan 𝕜 B) :=
  Module.compHom (DiskSpan 𝕜 B) (algebraMap ℝ 𝕜)

/-- Scalar tower `ℝ → 𝕜 → DiskSpan 𝕜 B`. -/
instance instIsScalarTowerReal (B : Set F) : IsScalarTower ℝ 𝕜 (DiskSpan 𝕜 B) :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

/-- Canonical `𝕜`-linear equivalence between `LocallyConvex.DiskSpan 𝕜 B` and
`↥(Submodule.span 𝕜 B)`. -/
def equivSubmodule (B : Set F) : DiskSpan 𝕜 B ≃ₗ[𝕜] Submodule.span 𝕜 B :=
  LinearEquiv.refl 𝕜 ↥(Submodule.span 𝕜 B)

/-- Coercion from `LocallyConvex.DiskSpan 𝕜 B` into the ambient vector space `F`. -/
instance instCoeOut (B : Set F) : CoeOut (DiskSpan 𝕜 B) F :=
  ⟨fun x ↦ (equivSubmodule 𝕜 B x : F)⟩

/-- Algebraic `𝕜`-linear inclusion `LocallyConvex.DiskSpan 𝕜 B →ₗ[𝕜] F`. -/
def inclusionLinear (B : Set F) : DiskSpan 𝕜 B →ₗ[𝕜] F :=
  (Submodule.span 𝕜 B).subtype.comp (equivSubmodule 𝕜 B).toLinearMap

@[simp, grind =]
theorem inclusionLinear_apply (B : Set F) (x : DiskSpan 𝕜 B) :
    inclusionLinear 𝕜 B x = (x : F) := rfl

@[simp] theorem coe_zero (B : Set F) : ((0 : DiskSpan 𝕜 B) : F) = 0 := rfl

@[simp] theorem coe_add (B : Set F) (x y : DiskSpan 𝕜 B) :
    ((x + y : DiskSpan 𝕜 B) : F) = (x : F) + (y : F) := rfl

@[simp] theorem coe_neg (B : Set F) (x : DiskSpan 𝕜 B) :
    ((-x : DiskSpan 𝕜 B) : F) = -(x : F) := rfl

@[simp] theorem coe_sub (B : Set F) (x y : DiskSpan 𝕜 B) :
    ((x - y : DiskSpan 𝕜 B) : F) = (x : F) - (y : F) := rfl

@[simp] theorem coe_smul (B : Set F) (c : 𝕜) (x : DiskSpan 𝕜 B) :
    ((c • x : DiskSpan 𝕜 B) : F) = c • (x : F) := rfl

/-- Every element of `LocallyConvex.DiskSpan 𝕜 B` lies in `Submodule.span 𝕜 B`. -/
theorem coe_mem (B : Set F) (x : DiskSpan 𝕜 B) : (x : F) ∈ Submodule.span 𝕜 B :=
  (equivSubmodule 𝕜 B x).2

/-- Extensionality for `LocallyConvex.DiskSpan 𝕜 B` via coercion to `F`. -/
@[ext]
theorem ext {B : Set F} {x y : DiskSpan 𝕜 B} (h : (x : F) = (y : F)) : x = y :=
  (equivSubmodule 𝕜 B).injective (Subtype.ext h)

/-- Places an element `x ∈ Submodule.span 𝕜 B` into `LocallyConvex.DiskSpan 𝕜 B`. -/
def ofMem (B : Set F) {x : F} (hx : x ∈ Submodule.span 𝕜 B) : DiskSpan 𝕜 B :=
  (equivSubmodule 𝕜 B).symm ⟨x, hx⟩

@[simp, grind =]
theorem coe_ofMem (B : Set F) {x : F} (hx : x ∈ Submodule.span 𝕜 B) :
    ((ofMem 𝕜 B hx : DiskSpan 𝕜 B) : F) = x := rfl

end DiskSpan

end DiskSpanAlg

section DiskSpanNormAndSpan

variable (𝕜 : Type*) [RCLike 𝕜]
variable {F : Type*} [AddCommGroup F] [Module 𝕜 F] [Module ℝ F]

namespace DiskSpan

@[simp]
theorem coe_real_smul [IsScalarTower ℝ 𝕜 F] (B : Set F) (r : ℝ) (x : DiskSpan 𝕜 B) :
    ((r • x : DiskSpan 𝕜 B) : F) = r • (x : F) := by
  change (algebraMap ℝ 𝕜 r) • (x : F) = r • (x : F)
  exact algebraMap_smul 𝕜 r (x : F)

/-- Minkowski-gauge norm functional `‖x‖ = gauge B (x : F)` on `LocallyConvex.DiskSpan 𝕜 B`. -/
noncomputable instance instNorm (B : Set F) : Norm (DiskSpan 𝕜 B) :=
  ⟨fun x ↦ gauge B (x : F)⟩

/-- Norm on `LocallyConvex.DiskSpan 𝕜 B` expressed directly via `gauge B`. -/
@[simp, grind =]
theorem norm_def (B : Set F) (x : DiskSpan 𝕜 B) : ‖x‖ = gauge B (x : F) := rfl

/-- For `0 ≤ r` and `(x : F) ∈ r • B`, `‖x‖ ≤ r` in `LocallyConvex.DiskSpan 𝕜 B`. -/
theorem norm_le_of_mem_smul {B : Set F} {x : DiskSpan 𝕜 B} {r : ℝ} (hr : 0 ≤ r)
    (hx : (x : F) ∈ r • B) : ‖x‖ ≤ r :=
  gauge_le_of_mem hr hx

/-- Every `x : LocallyConvex.DiskSpan 𝕜 B` with `(x : F) ∈ B` satisfies `‖x‖ ≤ 1`. -/
theorem norm_le_one_of_mem {B : Set F} {x : DiskSpan 𝕜 B} (hx : (x : F) ∈ B) : ‖x‖ ≤ 1 :=
  gauge_le_one_of_mem hx

end DiskSpan

variable [IsScalarTower ℝ 𝕜 F]

/-- For any `𝕜`-balanced set `B ⊆ F`, the `𝕜`-span of `B` coincides with the `ℝ`-span of `B`. -/
theorem span_𝕜_eq_span_real {B : Set F} (hbal : Balanced 𝕜 B) :
    (Submodule.span 𝕜 B : Set F) = (Submodule.span ℝ B : Set F) := by
  refine Subset.antisymm ?_ (Submodule.span_subset_span ℝ 𝕜 B)
  intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact (Submodule.span ℝ B).zero_mem
  | add _ _ _ _ ihx ihy => exact (Submodule.span ℝ B).add_mem ihx ihy
  | smul c y _ ihy =>
    by_cases hc : c = 0
    · simp [hc]
    · have hinv : ‖(‖c‖⁻¹ : ℝ) • c‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (norm_pos_iff.2 hc)),
          inv_mul_cancel₀ (norm_ne_zero_iff.2 hc)]
      have hunit : ∀ z ∈ Submodule.span ℝ B, ((‖c‖⁻¹ : ℝ) • c) • z ∈ Submodule.span ℝ B := by
        intro z hz
        induction hz using Submodule.span_induction with
        | mem b hb => exact Submodule.subset_span (hbal.smul_mem hinv hb)
        | zero => simp
        | add u v _ _ ihu ihv => rw [smul_add]; exact (Submodule.span ℝ B).add_mem ihu ihv
        | smul r u _ ihu =>
          rw [smul_comm]
          exact (Submodule.span ℝ B).smul_mem r ihu
      have hcy : c • y = ‖c‖ • (((‖c‖⁻¹ : ℝ) • c) • y) := by
        rw [smul_assoc, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hc), one_smul]
      rw [hcy]
      exact (Submodule.span ℝ B).smul_mem ‖c‖ (hunit y ihy)

/-- For a `𝕜`-balanced `ℝ`-convex set `B ⊆ F` containing `0`, `Submodule.span 𝕜 B` is the
countable union `⋃ m : ℕ, ((m + 1 : ℕ) : ℝ) • B`. -/
theorem span_eq_iUnion_nat_smul {B : Set F} (h0 : (0 : F) ∈ B) (hbal : Balanced 𝕜 B)
    (hconv : Convex ℝ B) :
    (Submodule.span 𝕜 B : Set F) = ⋃ m : ℕ, ((m + 1 : ℕ) : ℝ) • B := by
  have hbalR : Balanced ℝ B := balanced_real_of_RCLike hbal
  ext x
  simp only [SetLike.mem_coe, mem_iUnion]
  constructor
  · intro hx
    have hx_real : x ∈ Submodule.span ℝ B :=
      (Set.ext_iff.1 (span_𝕜_eq_span_real 𝕜 hbal) x).1 hx
    have hex : ∀ y ∈ Submodule.span ℝ B, ∃ R : ℝ, 0 < R ∧ y ∈ R • B := fun y hy ↦ by
      induction hy using Submodule.span_induction with
      | mem b hb => exact ⟨1, one_pos, ⟨b, hb, one_smul ℝ b⟩⟩
      | zero => exact ⟨1, one_pos, ⟨0, h0, smul_zero (1 : ℝ)⟩⟩
      | add _ _ _ _ ih1 ih2 =>
        rcases ih1 with ⟨R₁, hR₁, h1⟩
        rcases ih2 with ⟨R₂, hR₂, h2⟩
        exact ⟨R₁ + R₂, add_pos hR₁ hR₂, hconv.add_smul hR₁.le hR₂.le ▸ add_mem_add h1 h2⟩
      | smul a _ _ ih =>
        rcases ih with ⟨R, hR, z, hz, rfl⟩
        refine ⟨(|a| + 1) * R, mul_pos (by positivity) hR,
          hbalR.smul_mono ?_ ⟨z, hz, mul_smul a R z⟩⟩
        simp only [Real.norm_eq_abs, abs_mul, abs_of_pos hR,
          abs_of_pos (by positivity : 0 < |a| + 1)]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hR.le
    rcases hex x hx_real with ⟨R, hR, hxR⟩
    obtain ⟨m, hm⟩ := exists_nat_gt R
    refine ⟨m, hbalR.smul_mono ?_ hxR⟩
    simp only [Real.norm_eq_abs, abs_of_pos hR, abs_of_pos (by positivity : (0 : ℝ) < (m + 1 : ℕ))]
    have hm' : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
    exact hm.le.trans hm'
  · rintro ⟨m, b, hb, rfl⟩
    change ((m + 1 : ℕ) : ℝ) • b ∈ Submodule.span 𝕜 B
    have hsmul : (((m + 1 : ℕ) : ℝ) : 𝕜) • b = ((m + 1 : ℕ) : ℝ) • b :=
      algebraMap_smul 𝕜 _ b
    rw [← hsmul]
    exact (Submodule.span 𝕜 B).smul_mem _ (Submodule.subset_span hb)

end DiskSpanNormAndSpan

section DiskSpanKTopological

variable (𝕜 : Type*) [RCLike 𝕜]
variable {F : Type*} [AddCommGroup F] [Module 𝕜 F] [Module ℝ F] [IsScalarTower ℝ 𝕜 F]
  [TopologicalSpace F]

/-- Canonical `ℝ`-linear equivalence between `LocallyConvex.DiskSpan 𝕜 B` and `_root_.DiskSpan B`
for any `𝕜`-bounded disc `B`. -/
def diskSpanRealLinearEquiv (B : Set F) [hB : IsBoundedDisk 𝕜 B] :
    DiskSpan 𝕜 B ≃ₗ[ℝ] _root_.DiskSpan B where
  toFun x := _root_.DiskSpan.ofMem B
    ((Set.ext_iff.1 (span_𝕜_eq_span_real 𝕜 hB.balanced) (x : F)).1 x.coe_mem)
  invFun y := DiskSpan.ofMem 𝕜 B (Submodule.span_subset_span ℝ 𝕜 B y.coe_mem)
  map_add' _ _ := _root_.DiskSpan.ext rfl
  map_smul' r x := _root_.DiskSpan.ext (DiskSpan.coe_real_smul 𝕜 B r x)
  left_inv _ := DiskSpan.ext 𝕜 rfl
  right_inv _ := _root_.DiskSpan.ext rfl

@[simp, grind =]
theorem coe_diskSpanRealLinearEquiv (B : Set F) [IsBoundedDisk 𝕜 B] (x : DiskSpan 𝕜 B) :
    ((diskSpanRealLinearEquiv 𝕜 B x : _root_.DiskSpan B) : F) = (x : F) := rfl

@[simp, grind =]
theorem coe_diskSpanRealLinearEquiv_symm (B : Set F) [IsBoundedDisk 𝕜 B] (y : _root_.DiskSpan B) :
    (((diskSpanRealLinearEquiv 𝕜 B).symm y : DiskSpan 𝕜 B) : F) = (y : F) := rfl

namespace DiskSpan

/-- Seminormed additive commutative group structure on `LocallyConvex.DiskSpan 𝕜 B`. -/
noncomputable instance instSeminormedAddCommGroup (B : Set F) [hB : IsBoundedDisk 𝕜 B] :
    SeminormedAddCommGroup (DiskSpan 𝕜 B) :=
  let _ : _root_.IsBoundedDisk B := hB.toReal 𝕜
  SeminormedAddCommGroup.ofCore (𝕜 := ℝ)
    { norm_nonneg := fun x ↦ gauge_nonneg (x : F)
      norm_triangle := fun x y ↦ by
        have h := norm_add_le (diskSpanRealLinearEquiv 𝕜 B x) (diskSpanRealLinearEquiv 𝕜 B y)
        simpa [DiskSpan.norm_def, _root_.DiskSpan.norm_def] using h
      norm_smul := fun c x ↦ by
        simpa [DiskSpan.norm_def, DiskSpan.coe_real_smul] using
          gauge_smul (balanced_real_of_RCLike hB.balanced) c (x : F) }

/-- Normed `𝕜`-vector space structure on `LocallyConvex.DiskSpan 𝕜 B`. -/
noncomputable instance instNormedSpace (B : Set F) [hB : IsBoundedDisk 𝕜 B] :
    NormedSpace 𝕜 (DiskSpan 𝕜 B) where
  norm_smul_le c x := by
    rw [norm_def, norm_def, coe_smul]
    exact (gauge_smul hB.balanced c (x : F)).le

/-- Normed `ℝ`-vector space structure on `LocallyConvex.DiskSpan 𝕜 B`. -/
noncomputable instance instNormedSpaceReal (B : Set F) [hB : IsBoundedDisk 𝕜 B] :
    NormedSpace ℝ (DiskSpan 𝕜 B) where
  norm_smul_le r x := by
    rw [norm_def, norm_def, coe_real_smul, Real.norm_eq_abs]
    exact (gauge_smul (balanced_real_of_RCLike hB.balanced) r (x : F)).le

/-- In a `T1Space` topological vector space `F`, `LocallyConvex.DiskSpan 𝕜 B` is a
`NormedAddCommGroup` under the Minkowski gauge `gauge B`. -/
noncomputable instance instNormedAddCommGroup [T1Space F] (B : Set F) [hB : IsBoundedDisk 𝕜 B] :
    NormedAddCommGroup (DiskSpan 𝕜 B) :=
  let _ : _root_.IsBoundedDisk B := hB.toReal 𝕜
  { instSeminormedAddCommGroup 𝕜 B with
    eq_of_dist_eq_zero := fun {x y} hxy ↦ by
      have hdist : dist (diskSpanRealLinearEquiv 𝕜 B x) (diskSpanRealLinearEquiv 𝕜 B y) = 0 := by
        simpa [dist_eq_norm, DiskSpan.norm_def, _root_.DiskSpan.norm_def] using hxy
      exact (diskSpanRealLinearEquiv 𝕜 B).injective (eq_of_dist_eq_zero hdist) }

/-- If `‖x‖ < r` in `LocallyConvex.DiskSpan 𝕜 B`, then `(x : F) ∈ r • B`. -/
theorem norm_lt_imp_mem_smul {B : Set F} [hB : IsBoundedDisk 𝕜 B] {x : DiskSpan 𝕜 B} {r : ℝ}
    (hr : ‖x‖ < r) : (x : F) ∈ r • B :=
  let _ : _root_.IsBoundedDisk B := hB.toReal 𝕜
  _root_.DiskSpan.norm_lt_imp_mem_smul (x := diskSpanRealLinearEquiv 𝕜 B x) hr

end DiskSpan

/-- Canonical `ℝ`-linear isometric equivalence between `LocallyConvex.DiskSpan 𝕜 B` and
`_root_.DiskSpan B` for any `𝕜`-bounded disc `B`. -/
noncomputable def diskSpanEquivReal (B : Set F) [hB : IsBoundedDisk 𝕜 B] :
    let _ : _root_.IsBoundedDisk B := hB.toReal 𝕜
    DiskSpan 𝕜 B ≃ₗᵢ[ℝ] _root_.DiskSpan B :=
  let _ : _root_.IsBoundedDisk B := hB.toReal 𝕜
  { diskSpanRealLinearEquiv 𝕜 B with
    norm_map' := fun _ ↦ rfl }

/-- A **`𝕜`-Banach disc** (`LocallyConvex.IsBanachDisk 𝕜 B`) is a `𝕜`-bounded disc whose
Minkowski-gauge space `LocallyConvex.DiskSpan 𝕜 B` is complete. -/
class IsBanachDisk (B : Set F) : Prop extends IsBoundedDisk 𝕜 B where
  /-- Completeness of `LocallyConvex.DiskSpan 𝕜 B`. -/
  completeSpace : CompleteSpace (DiskSpan 𝕜 B)

/-- Characterization of `LocallyConvex.IsBanachDisk`. -/
@[simp, grind =]
theorem isBanachDisk_iff {B : Set F} :
    IsBanachDisk 𝕜 B ↔ ∃ _ : IsBoundedDisk 𝕜 B, CompleteSpace (DiskSpan 𝕜 B) :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun ⟨hB, hc⟩ ↦ { toIsBoundedDisk := hB, completeSpace := hc }⟩

/-- `LocallyConvex.DiskSpan 𝕜 B` is complete whenever `B` is a `𝕜`-Banach disc. -/
instance DiskSpan.instCompleteSpace (B : Set F) [hB : IsBanachDisk 𝕜 B] :
    CompleteSpace (DiskSpan 𝕜 B) :=
  hB.completeSpace

/-- Over a topological vector space with continuous `𝕜`-scalar multiplication,
`LocallyConvex.IsBanachDisk 𝕜 B` holds iff `B` is `𝕜`-balanced and a real Banach disc
`_root_.IsBanachDisk B`. -/
theorem isBanachDisk_iff_real [ContinuousSMul 𝕜 F] {B : Set F} :
    IsBanachDisk 𝕜 B ↔ Balanced 𝕜 B ∧ _root_.IsBanachDisk B := by
  constructor
  · intro hB
    have hreal : _root_.IsBoundedDisk B := hB.toIsBoundedDisk.toReal 𝕜
    have hcomp : CompleteSpace (_root_.DiskSpan B) :=
      (diskSpanEquivReal 𝕜 B).toIsometryEquiv.completeSpace_iff.1 hB.completeSpace
    exact ⟨hB.balanced, { toIsBoundedDisk := hreal, completeSpace := hcomp }⟩
  · rintro ⟨hbal, hB⟩
    have hB' : IsBoundedDisk 𝕜 B := isBoundedDisk_of_real 𝕜 hbal hB.isBoundedDisk
    have hcomp : CompleteSpace (DiskSpan 𝕜 B) :=
      (diskSpanEquivReal 𝕜 B).toIsometryEquiv.completeSpace_iff.2 hB.completeSpace
    exact { toIsBoundedDisk := hB', completeSpace := hcomp }

/-- Canonical continuous `𝕜`-linear inclusion `LocallyConvex.DiskSpan 𝕜 B →L[𝕜] F`. -/
noncomputable def diskSpanInclusion [IsTopologicalAddGroup F] (B : Set F)
    [hB : IsBoundedDisk 𝕜 B] : DiskSpan 𝕜 B →L[𝕜] F where
  toLinearMap := DiskSpan.inclusionLinear 𝕜 B
  cont := by
    let _ : _root_.IsBoundedDisk B := hB.toReal 𝕜
    exact (_root_.diskSpanInclusion B).continuous.comp (diskSpanEquivReal 𝕜 B).continuous

@[simp, grind =]
theorem diskSpanInclusion_apply [IsTopologicalAddGroup F] (B : Set F) [IsBoundedDisk 𝕜 B]
    (x : DiskSpan 𝕜 B) : diskSpanInclusion 𝕜 B x = (x : F) := rfl

/-- `LocallyConvex.diskSpanInclusion 𝕜 B` is injective. -/
theorem diskSpanInclusion_injective [IsTopologicalAddGroup F] (B : Set F) [IsBoundedDisk 𝕜 B] :
    Function.Injective (diskSpanInclusion 𝕜 B) :=
  fun _ _ ↦ DiskSpan.ext 𝕜

end DiskSpanKTopological

section ClosedBallBanachDisk

variable (𝕜 : Type*) [RCLike 𝕜]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace ℝ F]

/-- In a normed `𝕜`-space `F`, `Metric.closedBall (0 : F) r` is a `𝕜`-bounded disc for `0 ≤ r`. -/
theorem isBoundedDisk_closedBall {r : ℝ} (hr : 0 ≤ r) :
    IsBoundedDisk 𝕜 (Metric.closedBall (0 : F) r) where
  zero_mem := Metric.mem_closedBall_self hr
  balanced := balanced_closedBall_zero
  convex := convex_closedBall 0 r
  isVonNBounded := NormedSpace.isVonNBounded_closedBall 𝕜 F r

variable [IsScalarTower ℝ 𝕜 F]

/-- For `r > 0` in a normed `𝕜`-space `F`, `LocallyConvex.DiskSpan 𝕜 (Metric.closedBall 0 r)` is
topologically `𝕜`-linearly isomorphic to `F`. -/
noncomputable def diskSpanClosedBallEquiv {r : ℝ} (hr : 0 < r) :
    let _ : IsBoundedDisk 𝕜 (Metric.closedBall (0 : F) r) := isBoundedDisk_closedBall 𝕜 hr.le
    DiskSpan 𝕜 (Metric.closedBall (0 : F) r) ≃L[𝕜] F :=
  let _ : IsBoundedDisk 𝕜 (Metric.closedBall (0 : F) r) := isBoundedDisk_closedBall 𝕜 hr.le
  have hspan : Submodule.span 𝕜 (Metric.closedBall (0 : F) r) = ⊤ :=
    span_eq_top_of_absorbent (absorbent_nhds_zero (Metric.closedBall_mem_nhds (0 : F) hr))
  let fwd : DiskSpan 𝕜 (Metric.closedBall (0 : F) r) →L[𝕜] F :=
    diskSpanInclusion 𝕜 (Metric.closedBall (0 : F) r)
  let invLin : F →ₗ[𝕜] DiskSpan 𝕜 (Metric.closedBall (0 : F) r) :=
    { toFun := fun y ↦ DiskSpan.ofMem 𝕜 (Metric.closedBall (0 : F) r) (by simp [hspan])
      map_add' := fun _ _ ↦ DiskSpan.ext 𝕜 rfl
      map_smul' := fun _ _ ↦ DiskSpan.ext 𝕜 rfl }
  let inv : F →L[𝕜] DiskSpan 𝕜 (Metric.closedBall (0 : F) r) :=
    invLin.mkContinuous r⁻¹ fun y ↦ by
      change gauge (Metric.closedBall (0 : F) r) y ≤ r⁻¹ * ‖y‖
      rw [gauge_closedBall hr.le, div_eq_inv_mul]
  ContinuousLinearEquiv.equivOfInverse fwd inv
    (fun _ ↦ DiskSpan.ext 𝕜 rfl) (fun _ ↦ rfl)

@[simp, grind =]
theorem diskSpanClosedBallEquiv_apply {r : ℝ} (hr : 0 < r)
    (x : let _ : IsBoundedDisk 𝕜 (Metric.closedBall (0 : F) r) := isBoundedDisk_closedBall 𝕜 hr.le
      DiskSpan 𝕜 (Metric.closedBall (0 : F) r)) :
    diskSpanClosedBallEquiv 𝕜 hr x = (x : F) := rfl

/-- In a Banach space `F` over `[RCLike 𝕜]`, `Metric.closedBall (0 : F) r` is a `𝕜`-Banach disc
for every `r > 0`. -/
theorem isBanachDisk_closedBall [CompleteSpace F] {r : ℝ} (hr : 0 < r) :
    IsBanachDisk 𝕜 (Metric.closedBall (0 : F) r) := by
  let hB : IsBoundedDisk 𝕜 (Metric.closedBall (0 : F) r) := isBoundedDisk_closedBall 𝕜 hr.le
  let e := diskSpanClosedBallEquiv 𝕜 (F := F) hr
  let u : DiskSpan 𝕜 (Metric.closedBall (0 : F) r) ≃ᵤ F :=
    { toEquiv := e.toEquiv
      uniformContinuous_toFun := e.toContinuousLinearMap.uniformContinuous
      uniformContinuous_invFun := e.symm.toContinuousLinearMap.uniformContinuous }
  have hcomp : CompleteSpace (DiskSpan 𝕜 (Metric.closedBall (0 : F) r)) :=
    u.completeSpace_iff.2 inferInstance
  exact { toIsBoundedDisk := hB, completeSpace := hcomp }

end ClosedBallBanachDisk

/-! ### Part 1C: Induced Banach-space operator `T̂ : Ê_U →L[𝕜] F_B` -/

section InducedBanachMap

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
  [AddCommGroup F] [Module 𝕜 F]

/-- If `U ⊆ E` is `ℝ`-absorbent and `T '' U ⊆ B`, then `T` maps every `x : E` into
`Submodule.span 𝕜 B`. -/
theorem map_mem_span_of_image_subset {U : Set E} (hU_abs : Absorbent ℝ U)
    {B : Set F} (T : E →ₗ[𝕜] F) (hTU : T '' U ⊆ B) (x : E) :
    T x ∈ Submodule.span 𝕜 B := by
  have hx : x ∈ Submodule.span 𝕜 U := by
    rw [span_eq_top_of_absorbent hU_abs]
    trivial
  have hmap : T x ∈ Submodule.map T (Submodule.span 𝕜 U) := Submodule.mem_map_of_mem hx
  rw [LinearMap.map_span] at hmap
  exact Submodule.span_mono hTU hmap

variable [Module ℝ F] [IsScalarTower ℝ 𝕜 F]

/-- If `U ⊆ E` is `ℝ`-absorbent and `T '' U ⊆ B`, then `gauge B (T x) ≤ gauge U x`. -/
theorem gauge_apply_le_gauge_of_image_subset {U : Set E} (hU_abs : Absorbent ℝ U)
    {B : Set F} (T : E →ₗ[𝕜] F) (hTU : T '' U ⊆ B) (x : E) :
    gauge B (T x) ≤ gauge U x := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨r, hr0, hrx, u, hu, hru⟩ :=
    exists_lt_of_gauge_lt hU_abs (lt_add_of_pos_right (gauge U x) hε)
  have hTx : T x ∈ r • B := by
    refine ⟨T u, hTU ⟨u, hu, rfl⟩, ?_⟩
    change r • T u = T x
    have hru' : (r : 𝕜) • u = x := by
      simpa [RCLike.real_smul_eq_coe_smul] using hru
    rw [← hru', map_smul, ← RCLike.real_smul_eq_coe_smul]
  exact (gauge_le_of_mem hr0.le hTx).trans hrx.le

variable [TopologicalSpace E] [ContinuousSMul ℝ E] [TopologicalSpace F] [T1Space F]

/-- Given a continuous linear map `T : E →L[𝕜] F`, a convex circled neighborhood `U ∈ 𝓝 (0 : E)`,
and a `𝕜`-Banach disc `B ⊆ F` with `T '' U ⊆ B`, `inducedBanachMap` is the induced contractive
Banach-space operator `T̂ : (gaugeSeminorm ...).LocalCompletion →L[𝕜] DiskSpan 𝕜 B`. -/
noncomputable def inducedBanachMap (T : E →L[𝕜] F) {U : Set E} (hU_bal : Balanced 𝕜 U)
    (hU_conv : Convex ℝ U) (hU_nhds : U ∈ 𝓝 (0 : E)) (B : Set F) [IsBanachDisk 𝕜 B]
    (hTU : T '' U ⊆ B) :
    (gaugeSeminorm hU_bal hU_conv (absorbent_nhds_zero hU_nhds)).LocalCompletion →L[𝕜]
      DiskSpan 𝕜 B :=
  let hU_abs : Absorbent ℝ U := absorbent_nhds_zero hU_nhds
  let p : Seminorm 𝕜 E := gaugeSeminorm hU_bal hU_conv hU_abs
  let f : E →ₗ[𝕜] DiskSpan 𝕜 B :=
    { toFun := fun x ↦ DiskSpan.ofMem 𝕜 B (map_mem_span_of_image_subset hU_abs T.toLinearMap hTU x)
      map_add' := fun x y ↦ DiskSpan.ext 𝕜 (map_add T x y)
      map_smul' := fun c x ↦ DiskSpan.ext 𝕜 (map_smul T c x) }
  p.localCompletionLift f 1 fun x ↦ by
    rw [one_mul]
    exact gauge_apply_le_gauge_of_image_subset hU_abs T.toLinearMap hTU x

@[simp, grind =]
theorem coe_inducedBanachMap_toLocalCompletion (T : E →L[𝕜] F) {U : Set E}
    (hU_bal : Balanced 𝕜 U) (hU_conv : Convex ℝ U) (hU_nhds : U ∈ 𝓝 (0 : E)) (B : Set F)
    [IsBanachDisk 𝕜 B] (hTU : T '' U ⊆ B) (x : E) :
    ((inducedBanachMap T hU_bal hU_conv hU_nhds B hTU
        ((gaugeSeminorm hU_bal hU_conv (absorbent_nhds_zero hU_nhds)).toLocalCompletion x) :
          DiskSpan 𝕜 B) : F) = T x := by
  simp [inducedBanachMap]

/-- The induced Banach-space operator `T̂` is a contraction (`‖T̂‖ ≤ 1`). -/
theorem norm_inducedBanachMap_le_one (T : E →L[𝕜] F) {U : Set E} (hU_bal : Balanced 𝕜 U)
    (hU_conv : Convex ℝ U) (hU_nhds : U ∈ 𝓝 (0 : E)) (B : Set F) [IsBanachDisk 𝕜 B]
    (hTU : T '' U ⊆ B) :
    ‖inducedBanachMap T hU_bal hU_conv hU_nhds B hTU‖ ≤ 1 := by
  unfold inducedBanachMap
  exact Seminorm.norm_localCompletionLift_le _ _ 1 zero_le_one _

/-- **Canonical Banach-space factorization**: `i_B ∘ T̂ ∘ π_U = T`. -/
theorem inducedBanachMap_factorization [IsTopologicalAddGroup E] [IsTopologicalAddGroup F]
    (T : E →L[𝕜] F) {U : Set E} (hU_bal : Balanced 𝕜 U) (hU_conv : Convex ℝ U)
    (hU_nhds : U ∈ 𝓝 (0 : E)) (B : Set F) [IsBanachDisk 𝕜 B] (hTU : T '' U ⊆ B) :
    (diskSpanInclusion 𝕜 B).comp
        ((inducedBanachMap T hU_bal hU_conv hU_nhds B hTU).comp
          (Seminorm.toLocalCompletionCLM (continuous_gaugeSeminorm hU_bal hU_conv hU_nhds))) =
      T := by
  ext x
  simp [ContinuousLinearMap.comp_apply, Seminorm.toLocalCompletionCLM_apply]

end InducedBanachMap

/-! ### Part 2: General nuclear operators and Banach-space coincidence -/

section GeneralNuclearDef

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
  [TopologicalSpace E] [ContinuousSMul ℝ E]
  [AddCommGroup F] [Module 𝕜 F] [Module ℝ F] [IsScalarTower ℝ 𝕜 F]
  [TopologicalSpace F] [T1Space F]

/-- A continuous linear operator `T : E →L[𝕜] F` between locally convex spaces over `[RCLike 𝕜]`
is **nuclear** (`LocallyConvex.IsNuclearOperator T`) if there exist a convex circled neighborhood
`U ∈ 𝓝 (0 : E)` and a `𝕜`-Banach disc `B ⊆ F` with `T '' U ⊆ B` such that the induced
Banach-space operator `T̂ : Ê_U →L[𝕜] F_B` belongs to `TauCeti.nuclearOperators 𝕜 Ê_U F_B`. -/
def IsNuclearOperator (T : E →L[𝕜] F) : Prop :=
  ∃ (U : Set E) (hU_bal : Balanced 𝕜 U) (hU_conv : Convex ℝ U) (hU_nhds : U ∈ 𝓝 (0 : E))
    (B : Set F) (_ : IsBanachDisk 𝕜 B) (hTU : T '' U ⊆ B),
      inducedBanachMap T hU_bal hU_conv hU_nhds B hTU ∈ TauCeti.nuclearOperators 𝕜 _ _

/-- **Compactness of nuclear operators**: every nuclear operator `T : E →L[𝕜] F` between Hausdorff
locally convex spaces over `[RCLike 𝕜]` is a compact operator (`IsCompactOperator T`). -/
theorem isCompactOperator_of_isNuclearOperator [IsTopologicalAddGroup E] [IsTopologicalAddGroup F]
    {T : E →L[𝕜] F} (hT : IsNuclearOperator T) : IsCompactOperator T := by
  rcases hT with ⟨U, hU_bal, hU_conv, hU_nhds, B, hB, hTU, hnuc⟩
  have hcomp_hat : IsCompactOperator (inducedBanachMap T hU_bal hU_conv hU_nhds B hTU) :=
    TauCeti.isCompactOperator_of_mem_nuclearOperators hnuc
  have hfac := inducedBanachMap_factorization T hU_bal hU_conv hU_nhds B hTU
  rw [← hfac, ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_comp]
  exact (hcomp_hat.comp_clm _).clm_comp (diskSpanInclusion 𝕜 B)

/-- Every nuclear operator `T : E →L[𝕜] F` maps some neighborhood `U ∈ 𝓝 (0 : E)` into a
relatively compact set (`IsCompact (closure (T '' U))`). -/
theorem exists_nhds_isCompact_closure_image_of_isNuclearOperator [IsTopologicalAddGroup E]
    [IsTopologicalAddGroup F] {T : E →L[𝕜] F} (hT : IsNuclearOperator T) :
    ∃ U ∈ 𝓝 (0 : E), IsCompact (closure (T '' U)) :=
  (isCompactOperator_iff_exists_mem_nhds_isCompact_closure_image T).1
    (isCompactOperator_of_isNuclearOperator hT)

end GeneralNuclearDef

section BanachCoincidence

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
  [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace ℝ F] [IsScalarTower ℝ 𝕜 F]
  [CompleteSpace F]

/-- For a Banach space `E` and `r > 0`, the local Banach completion of the Minkowski gauge of
`Metric.closedBall (0 : E) r` is topologically `𝕜`-linearly isomorphic to `E`. -/
private noncomputable def localCompletionClosedBallEquiv {r : ℝ} (hr : 0 < r) :
    (gaugeSeminorm (𝕜 := 𝕜) (balanced_closedBall_zero (E := E) (r := r))
      (convex_closedBall (0 : E) r)
      (absorbent_nhds_zero (Metric.closedBall_mem_nhds (0 : E) hr))).LocalCompletion ≃L[𝕜] E :=
  let hU_bal : Balanced 𝕜 (Metric.closedBall (0 : E) r) := balanced_closedBall_zero
  let hU_conv : Convex ℝ (Metric.closedBall (0 : E) r) := convex_closedBall 0 r
  let hU_nhds : Metric.closedBall (0 : E) r ∈ 𝓝 (0 : E) := Metric.closedBall_mem_nhds 0 hr
  let p := gaugeSeminorm hU_bal hU_conv (absorbent_nhds_zero hU_nhds)
  have hp_eq : ∀ x : E, p x = ‖x‖ / r := fun x ↦ gauge_closedBall hr.le x
  let fwd : p.LocalCompletion →L[𝕜] E :=
    p.localCompletionLift LinearMap.id r fun x ↦ by
      change ‖x‖ ≤ r * p x
      rw [hp_eq x, mul_div_cancel₀ _ hr.ne']
  let inv : E →L[𝕜] p.LocalCompletion :=
    Seminorm.toLocalCompletionCLM (continuous_gaugeSeminorm hU_bal hU_conv hU_nhds)
  ContinuousLinearEquiv.equivOfInverse fwd inv
    (fun z ↦ by
      induction z using p.localCompletionInduction with
      | hclosed => exact isClosed_eq (inv.continuous.comp fwd.continuous) continuous_id
      | ih x => simp [fwd, inv, Seminorm.toLocalCompletionCLM_apply])
    (fun x ↦ by simp [fwd, inv, Seminorm.toLocalCompletionCLM_apply])

/-- **Banach-space coincidence**: for Banach spaces `E, F` over `[RCLike 𝕜]`, a continuous linear
operator `T : E →L[𝕜] F` is nuclear in the locally convex sense iff
`T ∈ TauCeti.nuclearOperators 𝕜 E F`. -/
theorem isNuclearOperator_iff_mem_nuclearOperators {T : E →L[𝕜] F} :
    IsNuclearOperator T ↔ T ∈ TauCeti.nuclearOperators 𝕜 E F := by
  constructor
  · rintro ⟨U, hU_bal, hU_conv, hU_nhds, B, hB, hTU, hnuc⟩
    have hfac := inducedBanachMap_factorization T hU_bal hU_conv hU_nhds B hTU
    rw [← hfac]
    exact TauCeti.comp_left_mem_nuclearOperators (diskSpanInclusion 𝕜 B)
      (TauCeti.comp_right_mem_nuclearOperators hnuc _)
  · intro hT
    let U : Set E := Metric.closedBall 0 1
    let hU_bal : Balanced 𝕜 U := balanced_closedBall_zero
    let hU_conv : Convex ℝ U := convex_closedBall 0 1
    let hU_nhds : U ∈ 𝓝 (0 : E) := Metric.closedBall_mem_nhds 0 zero_lt_one
    let r : ℝ := ‖T‖ + 1
    have hr : 0 < r := by positivity
    let B : Set F := Metric.closedBall 0 r
    have hB : IsBanachDisk 𝕜 B := isBanachDisk_closedBall 𝕜 hr
    have hTU : T '' U ⊆ B := by
      rintro _ ⟨x, hx, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
      calc ‖T x‖ ≤ ‖T‖ * ‖x‖ := T.le_opNorm x
        _ ≤ ‖T‖ * 1 := mul_le_mul_of_nonneg_left hx (norm_nonneg T)
        _ ≤ ‖T‖ + 1 := by linarith
    refine ⟨U, hU_bal, hU_conv, hU_nhds, B, hB, hTU, ?_⟩
    let p := gaugeSeminorm hU_bal hU_conv (absorbent_nhds_zero hU_nhds)
    let eE : p.LocalCompletion ≃L[𝕜] E :=
      localCompletionClosedBallEquiv (𝕜 := 𝕜) (E := E) zero_lt_one
    let eF : DiskSpan 𝕜 B ≃L[𝕜] F := diskSpanClosedBallEquiv 𝕜 hr
    have hcomp : inducedBanachMap T hU_bal hU_conv hU_nhds B hTU =
        eF.symm.toContinuousLinearMap.comp (T.comp eE.toContinuousLinearMap) := by
      refine ContinuousLinearMap.ext fun z ↦ ?_
      induction z using p.localCompletionInduction with
      | hclosed =>
        exact isClosed_eq (inducedBanachMap T hU_bal hU_conv hU_nhds B hTU).continuous
          (eF.symm.toContinuousLinearMap.comp (T.comp eE.toContinuousLinearMap)).continuous
      | ih x =>
        apply eF.injective
        have heE : eE (p.toLocalCompletion x) = x := by
          simp [eE, localCompletionClosedBallEquiv, p]
        change (inducedBanachMap T hU_bal hU_conv hU_nhds B hTU (p.toLocalCompletion x) : F) =
          eF (eF.symm (T (eE (p.toLocalCompletion x))))
        rw [ContinuousLinearEquiv.apply_symm_apply, heE, coe_inducedBanachMap_toLocalCompletion]
    rw [hcomp]
    exact TauCeti.comp_left_mem_nuclearOperators eF.symm.toContinuousLinearMap
      (TauCeti.comp_right_mem_nuclearOperators hT eE.toContinuousLinearMap)

/-- For Banach spaces `E, F` over `[RCLike 𝕜]`, `T : E →L[𝕜] F` is nuclear iff it belongs to the
range of `LocallyConvex.completedProjectiveTensorToCLM 𝕜 E F`. -/
theorem isNuclearOperator_iff_mem_range_completedProjectiveTensorToCLM {T : E →L[𝕜] F} :
    IsNuclearOperator T ↔
      T ∈ LinearMap.range (completedProjectiveTensorToCLM 𝕜 E F).toLinearMap := by
  rw [isNuclearOperator_iff_mem_nuclearOperators,
    range_completedProjectiveTensorToCLM_eq_nuclearOperators]

end BanachCoincidence

/-! ### Part 3: Nuclear series, strong convergence, and compactness -/

section TailScalingHelper

/-- **du Bois-Reymond tail-scaling lemma**: for any nonnegative summable real sequence `a : ℕ → ℝ`,
there exists a sequence `α : ℕ → ℝ` with `∀ n, 1 ≤ α n`, `Tendsto α atTop atTop`, and
`Summable (fun n ↦ α n * a n)`. -/
private lemma exists_tendsto_atTop_summable_mul {a : ℕ → ℝ} (ha0 : ∀ n, 0 ≤ a n)
    (ha : Summable a) :
    ∃ α : ℕ → ℝ, (∀ n, 1 ≤ α n) ∧ Tendsto α atTop atTop ∧ Summable (fun n ↦ α n * a n) := by
  have htail_zero : Tendsto (fun N : ℕ ↦ ∑' n, a (n + N)) atTop (𝓝 0) := by
    have hsum := ha.hasSum.tendsto_sum_nat
    have heq : ∀ N : ℕ, (∑' n, a (n + N)) = (∑' n, a n) - ∑ i ∈ Finset.range N, a i := fun N ↦ by
      have hsplit := ha.sum_add_tsum_nat_add N
      linarith
    simp_rw [heq]
    have hsub := (tendsto_const_nhds (x := ∑' n, a n)).sub hsum
    simpa only [sub_self] using hsub
  have hexN : ∀ k : ℕ, ∃ N : ℕ, ∑' n, a (n + N) < (1 / 2 : ℝ) ^ k := fun k ↦ by
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
    have hev := (Metric.tendsto_atTop.1 htail_zero) ((1 / 2 : ℝ) ^ k) hpos
    rcases hev with ⟨N, hN⟩
    refine ⟨N, ?_⟩
    have hlt := hN N le_rfl
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (tsum_nonneg fun n ↦ ha0 (n + N))] at hlt
    exact hlt
  choose N₀ hN₀ using hexN
  let M : ℕ → ℕ := Nat.rec (N₀ 0) fun k prev ↦ max (prev + 1) (N₀ (k + 1))
  have hM_strict : StrictMono M := strictMono_nat_of_lt_succ fun k ↦
    lt_of_lt_of_le (Nat.lt_succ_self (M k)) (le_max_left _ _)
  have hM_ge : ∀ k, N₀ k ≤ M k := fun k ↦ by
    cases k with
    | zero => exact le_rfl
    | succ k => exact le_max_right _ _
  have htail_M : ∀ k, ∑' n, a (n + M k) < (1 / 2 : ℝ) ^ k := fun k ↦ by
    have hle : ∑' n, a (n + M k) ≤ ∑' n, a (n + N₀ k) := by
      have h1 := ha.sum_add_tsum_nat_add (M k)
      have h2 := ha.sum_add_tsum_nat_add (N₀ k)
      have hsum_le : ∑ i ∈ Finset.range (N₀ k), a i ≤ ∑ i ∈ Finset.range (M k), a i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (hM_ge k)) fun _ _ _ ↦ ha0 _
      linarith
    exact hle.trans_lt (hN₀ k)
  let ind : ℕ → ℕ → ℝ := fun k n ↦ @ite ℝ (M k ≤ n) (Nat.decLe (M k) n) 1 0
  have hind_nonneg : ∀ k n, 0 ≤ ind k n := fun k n ↦ by
    dsimp only [ind]
    split_ifs <;> norm_num
  have hind_one : ∀ k n, M k ≤ n → ind k n = 1 := fun k n h ↦ by
    dsimp only [ind]
    split_ifs
    rfl
  have hM_ge_self : ∀ k, k ≤ M k := hM_strict.id_le
  let α : ℕ → ℝ := fun n ↦ 1 + ∑ k ∈ Finset.range (n + 1), ind k n
  have hα_ge_one : ∀ n, 1 ≤ α n := fun n ↦ by
    dsimp only [α]
    have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.range (n + 1), ind k n :=
      Finset.sum_nonneg fun k _ ↦ hind_nonneg k n
    linarith
  have hα_atTop : Tendsto α atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    obtain ⟨K, hK⟩ := exists_nat_gt b
    refine ⟨M K, fun n hn ↦ ?_⟩
    have hK_le_n : K ≤ n := (hM_ge_self K).trans hn
    have hsub : Finset.range K ⊆ Finset.range (n + 1) :=
      Finset.range_mono (by omega)
    have hsum_ge : (K : ℝ) ≤ ∑ k ∈ Finset.range (n + 1), ind k n := by
      have h1 : ∑ k ∈ Finset.range K, ind k n = (K : ℝ) := by
        have hterm : ∀ k ∈ Finset.range K, ind k n = 1 := fun k hk ↦ by
          apply hind_one
          exact (hM_strict.monotone (Finset.mem_range.1 hk).le).trans hn
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      rw [← h1]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ hind_nonneg k n
    dsimp only [α]
    linarith
  have hα_sum : Summable (fun n ↦ α n * a n) := by
    refine summable_of_sum_range_le (fun n ↦ mul_nonneg (by linarith [hα_ge_one n]) (ha0 n))
      (c := (∑' n, a n) + 2) fun N ↦ ?_
    have hsplit : ∑ n ∈ Finset.range N, α n * a n =
        (∑ n ∈ Finset.range N, a n) +
          ∑ n ∈ Finset.range N, (∑ k ∈ Finset.range (n + 1), ind k n) * a n := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      dsimp only [α]
      ring
    rw [hsplit]
    have hfirst : ∑ n ∈ Finset.range N, a n ≤ ∑' n, a n :=
      ha.sum_le_tsum (Finset.range N) fun _ _ ↦ ha0 _
    have hsecond : ∑ n ∈ Finset.range N, (∑ k ∈ Finset.range (n + 1), ind k n) * a n ≤ 2 := by
      have hle_N : ∑ n ∈ Finset.range N, (∑ k ∈ Finset.range (n + 1), ind k n) * a n ≤
          ∑ n ∈ Finset.range N, (∑ k ∈ Finset.range N, ind k n) * a n := by
        refine Finset.sum_le_sum fun n hn ↦ ?_
        refine mul_le_mul_of_nonneg_right ?_ (ha0 n)
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ ↦ hind_nonneg k n
        exact Finset.range_mono (Nat.succ_le_of_lt (Finset.mem_range.1 hn))
      have hswap : ∑ n ∈ Finset.range N, (∑ k ∈ Finset.range N, ind k n) * a n =
          ∑ k ∈ Finset.range N, ∑ n ∈ Finset.range N, ind k n * a n := by
        simp_rw [Finset.sum_mul]
        exact Finset.sum_comm
      have hterm_k : ∀ k ∈ Finset.range N,
          ∑ n ∈ Finset.range N, ind k n * a n ≤ (1 / 2 : ℝ) ^ k := fun k _ ↦ by
        have hle_tail : ∑ n ∈ Finset.range N, ind k n * a n ≤ ∑' m, a (m + M k) := by
          have hsub : ∑ n ∈ Finset.range N, ind k n * a n =
              ∑ n ∈ (Finset.range N).filter (fun n ↦ M k ≤ n), a n := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            dsimp only [ind]
            split_ifs <;> ring
          rw [hsub]
          let S : Finset ℕ := ((Finset.range N).filter (fun n ↦ M k ≤ n)).image (fun n ↦ n - M k)
          have hinj : ∑ n ∈ (Finset.range N).filter (fun n ↦ M k ≤ n), a n =
              ∑ m ∈ S, a (m + M k) := by
            symm
            rw [Finset.sum_image]
            · refine Finset.sum_congr rfl fun n hn ↦ ?_
              rw [Nat.sub_add_cancel (Finset.mem_filter.1 hn).2]
            · intro x hx y hy hxy
              dsimp only at hxy
              have hx' := (Finset.mem_filter.1 hx).2
              have hy' := (Finset.mem_filter.1 hy).2
              omega
          rw [hinj]
          have hshift : Summable (fun m ↦ a (m + M k)) := (summable_nat_add_iff (M k)).2 ha
          exact hshift.sum_le_tsum S fun m _ ↦ ha0 (m + M k)
        exact hle_tail.trans (htail_M k).le
      have hgeom : ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k ≤ 2 := by
        have hsum_geom : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) :=
          summable_geometric_of_lt_one (by norm_num) (by norm_num)
        calc ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k
            ≤ ∑' k : ℕ, (1 / 2 : ℝ) ^ k :=
              hsum_geom.sum_le_tsum (Finset.range N) fun k _ ↦ by positivity
          _ = 2 := by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
      exact hle_N.trans (hswap ▸ (Finset.sum_le_sum hterm_k).trans hgeom)
    linarith
  exact ⟨α, hα_ge_one, hα_atTop, hα_sum⟩

end TailScalingHelper

section NuclearSeriesAndCompactness

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

/-- Auxiliary lemma: equicontinuity of a bounded family of functionals on `p.LocalCompletion`
pulled back along `p.toLocalCompletionCLM`. -/
private lemma equicontinuous_comp_toLocalCompletionCLM [IsTopologicalAddGroup E] {ι : Type*}
    {p : Seminorm 𝕜 E} (hp : Continuous p) (u : ι → StrongDual 𝕜 p.LocalCompletion)
    (hu : ∀ i, ‖u i‖ ≤ 1) :
    Equicontinuous (fun i (x : E) ↦ (u i).comp (Seminorm.toLocalCompletionCLM hp) x) := by
  let π : E →L[𝕜] p.LocalCompletion := Seminorm.toLocalCompletionCLM hp
  let F : ι → E →+ 𝕜 := fun i ↦ ((u i).comp π).toLinearMap.toAddMonoidHom
  refine equicontinuous_of_equicontinuousAt_zero F ?_
  rw [Metric.equicontinuousAt_iff_right]
  intro ε hε
  filter_upwards [p.ball_mem_nhds hp hε] with x hx i
  rw [Seminorm.mem_ball_zero] at hx
  change dist (u i (π 0)) (u i (π x)) < ε
  rw [map_zero, map_zero, dist_zero_left]
  calc ‖u i (π x)‖ ≤ ‖u i‖ * ‖π x‖ := (u i).le_opNorm _
    _ ≤ 1 * p x := by
      rw [Seminorm.norm_toLocalCompletionCLM]
      exact mul_le_mul_of_nonneg_right (hu i) (apply_nonneg p x)
    _ < ε := by linarith

variable [Module ℝ E] [IsScalarTower ℝ 𝕜 E]

/-- Auxiliary lemma: if `∀ x ∈ U, ‖φ x‖ ≤ 1` for a convex circled neighborhood `U`, then `φ`
factors through `p_U.LocalCompletion` with dual norm `≤ 1`. -/
private lemma lift_strongDual_of_le_one_on_nhds [ContinuousSMul ℝ E] {U : Set E}
    (hU_bal : Balanced 𝕜 U) (hU_conv : Convex ℝ U) (hU_nhds : U ∈ 𝓝 (0 : E))
    (φ : StrongDual 𝕜 E) (hφU : ∀ x ∈ U, ‖φ x‖ ≤ 1) :
    ∃ ψ : StrongDual 𝕜 (gaugeSeminorm hU_bal hU_conv (absorbent_nhds_zero hU_nhds)).LocalCompletion,
      ‖ψ‖ ≤ 1 ∧ ∀ x : E,
        ψ ((gaugeSeminorm hU_bal hU_conv (absorbent_nhds_zero hU_nhds)).toLocalCompletion x) =
          φ x := by
  have hU_abs : Absorbent ℝ U := absorbent_nhds_zero hU_nhds
  let p := gaugeSeminorm hU_bal hU_conv hU_abs
  have hbound : ∀ x : E, ‖φ x‖ ≤ 1 * p x := fun x ↦ by
    rw [one_mul]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨r, hr0, hrx, u, hu, hru⟩ :=
      exists_lt_of_gauge_lt hU_abs (lt_add_of_pos_right (gauge U x) hε)
    have hru' : (r : 𝕜) • u = x := by
      simpa [RCLike.real_smul_eq_coe_smul] using hru
    have hpx : p x = gauge U x := rfl
    calc ‖φ x‖ = ‖φ ((r : 𝕜) • u)‖ := by rw [hru']
      _ = ‖(r : 𝕜)‖ * ‖φ u‖ := by rw [map_smul, norm_smul]
      _ = r * ‖φ u‖ := by rw [RCLike.norm_ofReal, abs_of_pos hr0]
      _ ≤ r * 1 := mul_le_mul_of_nonneg_left (hφU u hu) hr0.le
      _ ≤ p x + ε := by rw [hpx]; linarith
  refine ⟨p.localCompletionLift φ.toLinearMap 1 hbound,
    Seminorm.norm_localCompletionLift_le p φ.toLinearMap 1 zero_le_one hbound, fun x ↦ ?_⟩
  exact p.localCompletionLift_apply_toLocalCompletion φ.toLinearMap 1 hbound x

variable [PolynormableSpace 𝕜 E]

/-- Auxiliary lemma: an equicontinuous family `φ : ι → StrongDual 𝕜 E` on a polynormable space `E`
admits a convex circled neighborhood `U ∈ 𝓝 (0 : E)` on which `∀ i, ∀ x ∈ U, ‖φ i x‖ ≤ 1`. -/
private lemma exists_balanced_convex_nhds_of_equicontinuous {ι : Type*}
    {φ : ι → StrongDual 𝕜 E} (hφ : Equicontinuous (fun i (x : E) ↦ φ i x)) :
    ∃ (U : Set E) (_ : Balanced 𝕜 U) (_ : Convex ℝ U) (_ : U ∈ 𝓝 (0 : E)),
      ∀ i, ∀ x ∈ U, ‖φ i x‖ ≤ 1 := by
  have _ : IsTopologicalAddGroup E := PolynormableSpace.isTopologicalAddGroup 𝕜 E
  have h0 : EquicontinuousAt (fun i (x : E) ↦ φ i x) 0 := hφ 0
  have hnhds : {x : E | ∀ i, ‖φ i x‖ < 1} ∈ 𝓝 (0 : E) := by
    have hmem := (Metric.equicontinuousAt_iff_right.1 h0) 1 zero_lt_one
    filter_upwards [hmem] with x hx i
    simpa [dist_eq_norm, map_zero] using hx i
  obtain ⟨p, hp_cont, hp_sub⟩ := (PolynormableSpace.hasBasis_zero_ball 𝕜 E).mem_iff.1 hnhds
  refine ⟨p.ball 0 1, p.balanced_ball_zero 1, p.convex_ball 0 1,
    p.ball_mem_nhds hp_cont zero_lt_one, fun i x hx ↦ (hp_sub hx i).le⟩

variable [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
  [AddCommGroup F] [Module 𝕜 F] [Module ℝ F] [IsScalarTower ℝ 𝕜 F]
  [TopologicalSpace F] [IsTopologicalAddGroup F] [PolynormableSpace 𝕜 F] [T1Space F]

omit [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
  [Module ℝ F] [IsScalarTower ℝ 𝕜 F] [PolynormableSpace 𝕜 F] [T1Space F] in
/-- Auxiliary lemma: evaluating a strong-topology `HasSum` in `E →L[𝕜] F` at a point `x : E`
yields a `HasSum` in `F`. -/
private lemma hasSum_eval_of_strong {f : ℕ → E →L[𝕜] F} {T : E →L[𝕜] F} (hf : HasSum f T)
    (x : E) : HasSum (fun n ↦ f n x) (T x) := by
  let ev : (E →L[𝕜] F) →+ F :=
    { toFun := fun S ↦ S x
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  exact hf.map ev (continuous_eval_const x)

omit [PolynormableSpace 𝕜 E] [T1Space F] in
/-- Auxiliary lemma: operator-norm convergence in `Ê_U →L[𝕜] F_B` pushes forward to strong
operator convergence in `E →L[𝕜] F`. -/
private lemma hasSum_strong_of_factorization {U : Set E} (hU_bal : Balanced 𝕜 U)
    (hU_conv : Convex ℝ U) (hU_nhds : U ∈ 𝓝 (0 : E)) {B : Set F} [IsBanachDisk 𝕜 B]
    {S : (gaugeSeminorm hU_bal hU_conv (absorbent_nhds_zero hU_nhds)).LocalCompletion →L[𝕜]
      DiskSpan 𝕜 B}
    {f : ℕ → (gaugeSeminorm hU_bal hU_conv (absorbent_nhds_zero hU_nhds)).LocalCompletion →L[𝕜]
      DiskSpan 𝕜 B}
    (hf : HasSum f S) :
    HasSum
      (fun n ↦ (diskSpanInclusion 𝕜 B).comp
        ((f n).comp
          (Seminorm.toLocalCompletionCLM (continuous_gaugeSeminorm hU_bal hU_conv hU_nhds))))
      ((diskSpanInclusion 𝕜 B).comp
        (S.comp
          (Seminorm.toLocalCompletionCLM (continuous_gaugeSeminorm hU_bal hU_conv hU_nhds)))) := by
  let p := gaugeSeminorm hU_bal hU_conv (absorbent_nhds_zero hU_nhds)
  let π := Seminorm.toLocalCompletionCLM (continuous_gaugeSeminorm hU_bal hU_conv hU_nhds)
  let ι := diskSpanInclusion 𝕜 B
  let Φ : (p.LocalCompletion →L[𝕜] DiskSpan 𝕜 B) →L[𝕜] (E →L[𝕜] F) :=
    (ContinuousLinearMap.postcomp E ι).comp (ContinuousLinearMap.precomp (DiskSpan 𝕜 B) π)
  have hΦ : ∀ A : p.LocalCompletion →L[𝕜] DiskSpan 𝕜 B, Φ A = ι.comp (A.comp π) := fun _ ↦ rfl
  simpa only [hΦ] using Φ.hasSum hf

/-- **Strong convergence of nuclear series**: for every `lam : ℕ → 𝕜` with
`Summable (fun n ↦ ‖lam n‖)`, equicontinuous family `φ : ℕ → StrongDual 𝕜 E`, `𝕜`-Banach disc
`B ⊆ F`, and sequence `y : ℕ → F` with `∀ n, y n ∈ B`, there exists a unique continuous linear
operator `T : E →L[𝕜] F` such that the series `∑ n, lam n • (φ n).smulRight (y n)` converges to
`T` in the strong operator topology of uniform convergence on bounded subsets of `E`, and `T` is
nuclear (`LocallyConvex.IsNuclearOperator T`). -/
theorem exists_hasSum_of_nuclear_series
    {lam : ℕ → 𝕜} (hlam : Summable (fun n ↦ ‖lam n‖))
    {φ : ℕ → StrongDual 𝕜 E} (hφ : Equicontinuous (fun n (x : E) ↦ φ n x))
    {B : Set F} [hB : IsBanachDisk 𝕜 B]
    {y : ℕ → F} (hy : ∀ n, y n ∈ B) :
    ∃! T : E →L[𝕜] F,
      HasSum (fun n ↦ lam n • (φ n).smulRight (y n)) T ∧ IsNuclearOperator T := by
  obtain ⟨U, hU_bal, hU_conv, hU_nhds, hφU⟩ := exists_balanced_convex_nhds_of_equicontinuous hφ
  let hU_abs : Absorbent ℝ U := absorbent_nhds_zero hU_nhds
  let p := gaugeSeminorm hU_bal hU_conv hU_abs
  let hp : Continuous p := continuous_gaugeSeminorm hU_bal hU_conv hU_nhds
  let π := Seminorm.toLocalCompletionCLM hp
  let ι := diskSpanInclusion 𝕜 B
  choose ψ hψ_norm hψ_eq using fun n ↦
    lift_strongDual_of_le_one_on_nhds hU_bal hU_conv hU_nhds (φ n) (hφU n)
  let yb : ℕ → DiskSpan 𝕜 B := fun n ↦ DiskSpan.ofMem 𝕜 B (Submodule.subset_span (hy n))
  have hyb_norm : ∀ n, ‖yb n‖ ≤ 1 := fun n ↦ DiskSpan.norm_le_one_of_mem 𝕜 (hy n)
  let terms : ℕ → (p.LocalCompletion →L[𝕜] DiskSpan 𝕜 B) :=
    fun n ↦ lam n • (ψ n).smulRight (yb n)
  have hnorm_sum : Summable (fun n ↦ ‖terms n‖) := by
    refine hlam.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    calc ‖terms n‖ = ‖lam n‖ * ‖(ψ n).smulRight (yb n)‖ := norm_smul _ _
      _ = ‖lam n‖ * (‖ψ n‖ * ‖yb n‖) := by rw [ContinuousLinearMap.norm_smulRight_apply]
      _ ≤ ‖lam n‖ * (1 * 1) := by
        gcongr
        · exact hψ_norm n
        · exact hyb_norm n
      _ = ‖lam n‖ := by ring
  let S : p.LocalCompletion →L[𝕜] DiskSpan 𝕜 B := ∑' n, terms n
  have hS : HasSum terms S := (Summable.of_norm hnorm_sum).hasSum
  let T : E →L[𝕜] F := ι.comp (S.comp π)
  have hterm_eq : ∀ n, ι.comp ((terms n).comp π) = lam n • (φ n).smulRight (y n) := fun n ↦ by
    ext x
    simp [terms, ι, π, yb, p, hψ_eq n, smul_smul]
  have hT_hasSum : HasSum (fun n ↦ lam n • (φ n).smulRight (y n)) T := by
    have h := hasSum_strong_of_factorization hU_bal hU_conv hU_nhds hS
    exact h.congr_fun fun n ↦ (hterm_eq n).symm
  have hS_nuc : S ∈ TauCeti.nuclearOperators 𝕜 p.LocalCompletion (DiskSpan 𝕜 B) := by
    rw [TauCeti.mem_nuclearOperators_iff_exists_unit_hasSum]
    refine ⟨lam, ψ, yb, hlam, hψ_norm, hyb_norm, fun z ↦ ?_⟩
    have hz := (ContinuousLinearMap.apply 𝕜 (DiskSpan 𝕜 B) z).hasSum hS
    simpa [terms] using hz
  let c : ℝ := ‖S‖ + 1
  have hc : 0 < c := by positivity
  let V : Set E := c⁻¹ • U
  have hV_bal : Balanced 𝕜 V := hU_bal.smul (c⁻¹ : ℝ)
  have hV_conv : Convex ℝ V := hU_conv.smul c⁻¹
  have hV_nhds : V ∈ 𝓝 (0 : E) := (set_smul_mem_nhds_zero_iff (inv_ne_zero hc.ne')).2 hU_nhds
  have hTV : T '' V ⊆ B := by
    rintro _ ⟨x, ⟨u, hu, rfl⟩, rfl⟩
    have hpu : p u ≤ 1 := gauge_le_one_of_mem hu
    have hnorm_Sx : ‖S (π (c⁻¹ • u))‖ < 1 := by
      have hsmul : (c⁻¹ : ℝ) • u = ((c⁻¹ : ℝ) : 𝕜) • u := (algebraMap_smul 𝕜 c⁻¹ u).symm
      rw [hsmul, map_smul, map_smul, norm_smul, RCLike.norm_ofReal,
        abs_of_pos (inv_pos.2 hc)]
      calc c⁻¹ * ‖S (π u)‖ ≤ c⁻¹ * (‖S‖ * ‖π u‖) := by
            gcongr; exact S.le_opNorm _
        _ ≤ c⁻¹ * (‖S‖ * 1) := by
            rw [Seminorm.norm_toLocalCompletionCLM]; gcongr
        _ = ‖S‖ / (‖S‖ + 1) := by rw [mul_one, div_eq_inv_mul, mul_comm]
        _ < 1 := (div_lt_one hc).2 (lt_add_one ‖S‖)
    have hmem : ((S (π (c⁻¹ • u)) : DiskSpan 𝕜 B) : F) ∈ (1 : ℝ) • B :=
      DiskSpan.norm_lt_imp_mem_smul 𝕜 hnorm_Sx
    simpa [T, ι, one_smul] using hmem
  have hT_nuc : IsNuclearOperator T := by
    refine ⟨V, hV_bal, hV_conv, hV_nhds, B, hB, hTV, ?_⟩
    let pV := gaugeSeminorm hV_bal hV_conv (absorbent_nhds_zero hV_nhds)
    have hp_le : p ≤ pV := fun x ↦ by
      change gauge U x ≤ gauge (c⁻¹ • U) x
      rw [gauge_smul_left_of_nonneg (inv_nonneg.2 hc.le), Pi.smul_apply, inv_inv, smul_eq_mul]
      have hc1 : 1 ≤ c := by dsimp only [c]; linarith [norm_nonneg S]
      calc gauge U x = 1 * gauge U x := (one_mul _).symm
        _ ≤ c * gauge U x := mul_le_mul_of_nonneg_right hc1 (gauge_nonneg x)
    let L : pV.LocalCompletion →L[𝕜] p.LocalCompletion := Seminorm.localLinkingOfLe hp_le
    have hfac : inducedBanachMap T hV_bal hV_conv hV_nhds B hTV = S.comp L := by
      refine ContinuousLinearMap.ext fun z ↦ ?_
      induction z using pV.localCompletionInduction with
      | hclosed =>
        exact isClosed_eq (inducedBanachMap T hV_bal hV_conv hV_nhds B hTV).continuous
          (S.comp L).continuous
      | ih x =>
        apply DiskSpan.ext 𝕜
        rw [coe_inducedBanachMap_toLocalCompletion]
        change ι (S (π x)) = ((S (L (pV.toLocalCompletion x)) : DiskSpan 𝕜 B) : F)
        rw [Seminorm.localLinkingOfLe_apply_toLocalCompletion hp_le x]
        rfl
    rw [hfac]
    exact TauCeti.comp_right_mem_nuclearOperators hS_nuc L
  refine ⟨T, ⟨hT_hasSum, hT_nuc⟩, fun T' ⟨hT'_sum, _⟩ ↦ ?_⟩
  exact hT'_sum.unique hT_hasSum

/-- **Equicontinuous/Banach-disc series characterization**: for Hausdorff locally convex spaces
`E, F` over `[RCLike 𝕜]`, a continuous linear map `T : E →L[𝕜] F` is nuclear iff there exist
`lam : ℕ → 𝕜` with `∑ ‖lam n‖ < ∞`, an equicontinuous sequence `φ : ℕ → StrongDual 𝕜 E`, a
`𝕜`-Banach disc `B ⊆ F`, and `y : ℕ → F` with `∀ n, y n ∈ B` such that
`T x = ∑' n, lam n • φ n x • y n` for every `x : E` (and in fact
`HasSum (fun n ↦ lam n • (φ n).smulRight (y n)) T` in the strong operator topology). -/
theorem isNuclearOperator_iff_exists_series {T : E →L[𝕜] F} :
    IsNuclearOperator T ↔
      ∃ (lam : ℕ → 𝕜) (φ : ℕ → StrongDual 𝕜 E) (B : Set F) (_ : IsBanachDisk 𝕜 B) (y : ℕ → F),
        Summable (fun n ↦ ‖lam n‖) ∧
        Equicontinuous (fun n (x : E) ↦ φ n x) ∧
        (∀ n, y n ∈ B) ∧
        HasSum (fun n ↦ lam n • (φ n).smulRight (y n)) T ∧
        (∀ x : E, HasSum (fun n ↦ lam n • φ n x • y n) (T x)) := by
  constructor
  · rintro ⟨U, hU_bal, hU_conv, hU_nhds, B, hB, hTU, hnuc⟩
    let p := gaugeSeminorm hU_bal hU_conv (absorbent_nhds_zero hU_nhds)
    let hp : Continuous p := continuous_gaugeSeminorm hU_bal hU_conv hU_nhds
    let π := Seminorm.toLocalCompletionCLM hp
    let That := inducedBanachMap T hU_bal hU_conv hU_nhds B hTU
    obtain ⟨lam, u, yb, hlam, hu, hyb, hsum_pt⟩ :=
      TauCeti.mem_nuclearOperators_iff_exists_unit_hasSum.1 hnuc
    let lam' : ℕ → 𝕜 := fun n ↦ (2 : 𝕜) * lam n
    let yb' : ℕ → DiskSpan 𝕜 B := fun n ↦ ((2 : 𝕜)⁻¹) • yb n
    have hlam' : Summable (fun n ↦ ‖lam' n‖) := by
      simpa only [lam', norm_mul] using hlam.mul_left ‖(2 : 𝕜)‖
    have hyb'_lt : ∀ n, ‖yb' n‖ < 1 := fun n ↦ by
      rw [norm_smul, norm_inv, RCLike.norm_ofNat]
      have h1 : ‖yb n‖ ≤ 1 := hyb n
      linarith
    have hy_mem : ∀ n, ((yb' n : DiskSpan 𝕜 B) : F) ∈ B := fun n ↦ by
      simpa only [one_smul] using DiskSpan.norm_lt_imp_mem_smul 𝕜 (hyb'_lt n)
    let φ : ℕ → StrongDual 𝕜 E := fun n ↦ (u n).comp π
    have hφ_eq : Equicontinuous (fun n (x : E) ↦ φ n x) :=
      equicontinuous_comp_toLocalCompletionCLM hp u hu
    have hnorm_sum : Summable (fun n ↦ ‖lam' n • (u n).smulRight (yb' n)‖) := by
      refine hlam'.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
      rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply]
      calc ‖lam' n‖ * (‖u n‖ * ‖yb' n‖) ≤ ‖lam' n‖ * (1 * 1) := by
            gcongr
            · exact hu n
            · exact (hyb'_lt n).le
        _ = ‖lam' n‖ := by ring
    have hThat_sum : HasSum (fun n ↦ lam' n • (u n).smulRight (yb' n)) That := by
      let S : p.LocalCompletion →L[𝕜] DiskSpan 𝕜 B := ∑' n, lam' n • (u n).smulRight (yb' n)
      have hS : HasSum (fun n ↦ lam' n • (u n).smulRight (yb' n)) S :=
        (Summable.of_norm hnorm_sum).hasSum
      have hST : S = That := by
        refine ContinuousLinearMap.ext fun z ↦ ?_
        have hz := (ContinuousLinearMap.apply 𝕜 (DiskSpan 𝕜 B) z).hasSum hS
        have hz' : HasSum (fun n ↦ lam n • u n z • yb n) (S z) := by
          refine hz.congr_fun fun n ↦ ?_
          simp only [lam', yb', ContinuousLinearMap.apply_apply, smul_apply,
            ContinuousLinearMap.smulRight_apply, smul_smul]
          congr 1
          ring_nf
        exact hz'.unique (hsum_pt z)
      exact hST ▸ hS
    have hT_strong : HasSum (fun n ↦ lam' n • (φ n).smulRight ((yb' n : DiskSpan 𝕜 B) : F)) T := by
      have h := hasSum_strong_of_factorization hU_bal hU_conv hU_nhds hThat_sum
      have hfac := inducedBanachMap_factorization T hU_bal hU_conv hU_nhds B hTU
      rw [hfac] at h
      refine h.congr_fun fun n ↦ ?_
      ext x
      simp [φ, π, p, smul_smul]
    refine ⟨lam', φ, B, hB, fun n ↦ (yb' n : F), hlam', hφ_eq, hy_mem, hT_strong, fun x ↦ ?_⟩
    simpa only [smul_apply, ContinuousLinearMap.smulRight_apply] using
      hasSum_eval_of_strong hT_strong x
  · rintro ⟨lam, φ, B, hB, y, hlam, hφ, hy, -, hT_pt⟩
    obtain ⟨T', ⟨hT'_sum, hT'_nuc⟩, -⟩ := exists_hasSum_of_nuclear_series hlam hφ hy
    have hTT' : T = T' := by
      ext x
      have hx' : HasSum (fun n ↦ lam n • φ n x • y n) (T' x) := by
        simpa only [smul_apply, ContinuousLinearMap.smulRight_apply] using
          hasSum_eval_of_strong hT'_sum x
      exact (hT_pt x).unique hx'
    exact hTT' ▸ hT'_nuc

/-- **Vanishing refinement of nuclear series**: every nuclear operator `T : E →L[𝕜] F` admits a
nuclear series representation `T = ∑ n, lam n • (φ n).smulRight (y n)` (converging in the strong
operator topology) together with a neighborhood `U ∈ 𝓝 (0 : E)` and a `𝕜`-Banach disc `B ⊆ F` such
that:
1. `Summable (fun n ↦ ‖lam n‖)`;
2. `φ` is equicontinuous and converges to `0` uniformly on `U`;
3. `y : ℕ → DiskSpan 𝕜 B` satisfies `(y n : F) ∈ B` for all `n`, `y n → 0` in `DiskSpan 𝕜 B`, and
   `(y n : F) → 0` in `F`. -/
theorem exists_series_tendsto_zero_of_isNuclearOperator {T : E →L[𝕜] F} (hT : IsNuclearOperator T) :
    ∃ (lam : ℕ → 𝕜) (φ : ℕ → StrongDual 𝕜 E) (U : Set E) (B : Set F) (_ : IsBanachDisk 𝕜 B)
      (y : ℕ → DiskSpan 𝕜 B),
      Summable (fun n ↦ ‖lam n‖) ∧
      Equicontinuous (fun n (x : E) ↦ φ n x) ∧
      U ∈ 𝓝 (0 : E) ∧
      (∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ U, ‖φ n x‖ ≤ ε) ∧
      (∀ n, (y n : F) ∈ B) ∧
      Tendsto y atTop (𝓝 0) ∧
      Tendsto (fun n ↦ (y n : F)) atTop (𝓝 0) ∧
      HasSum (fun n ↦ lam n • (φ n).smulRight (y n : F)) T ∧
      (∀ x : E, HasSum (fun n ↦ lam n • φ n x • (y n : F)) (T x)) := by
  obtain ⟨lam, φ, B, hB, y, hlam, hφ, hy, hT_strong, -⟩ :=
    isNuclearOperator_iff_exists_series.1 hT
  obtain ⟨U, _, _, hU_nhds, hφU⟩ := exists_balanced_convex_nhds_of_equicontinuous hφ
  obtain ⟨α, hα_ge, hα_atTop, hα_sum⟩ :=
    exists_tendsto_atTop_summable_mul (fun n ↦ norm_nonneg (lam n)) hlam
  let c : ℕ → ℝ := fun n ↦ Real.sqrt (α n)
  have hc_ge_one : ∀ n, 1 ≤ c n := fun n ↦ by
    simpa [c] using Real.sqrt_le_sqrt (hα_ge n)
  have hc_pos : ∀ n, 0 < c n := fun n ↦ lt_of_lt_of_le zero_lt_one (hc_ge_one n)
  have hc_sq : ∀ n, c n * c n = α n := fun n ↦
    Real.mul_self_sqrt (le_trans zero_le_one (hα_ge n))
  have hc_atTop : Tendsto c atTop atTop :=
    Filter.tendsto_atTop_atTop.2 fun b ↦ by
      obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.1 hα_atTop (max b 0 ^ 2)
      refine ⟨N, fun n hn ↦ ?_⟩
      have h1 : max b 0 ≤ Real.sqrt (α n) := by
        rw [← Real.sqrt_sq (le_max_right b 0)]
        exact Real.sqrt_le_sqrt (hN n hn)
      exact (le_max_left b 0).trans h1
  have hcinv_zero : Tendsto (fun n ↦ (c n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hc_atTop
  let lam' : ℕ → 𝕜 := fun n ↦ (α n : 𝕜) * lam n
  let φ' : ℕ → StrongDual 𝕜 E := fun n ↦ (((c n)⁻¹ : ℝ) : 𝕜) • φ n
  let yb : ℕ → DiskSpan 𝕜 B := fun n ↦ DiskSpan.ofMem 𝕜 B (Submodule.subset_span (hy n))
  let y' : ℕ → DiskSpan 𝕜 B := fun n ↦ (((c n)⁻¹ : ℝ) : 𝕜) • yb n
  have hlam' : Summable (fun n ↦ ‖lam' n‖) := by
    refine hα_sum.congr fun n ↦ ?_
    rw [norm_mul, RCLike.norm_ofReal, abs_of_pos (lt_of_lt_of_le zero_lt_one (hα_ge n))]
  have hcinv_norm : ∀ n, ‖(((c n)⁻¹ : ℝ) : 𝕜)‖ = (c n)⁻¹ := fun n ↦ by
    rw [RCLike.norm_ofReal, abs_of_pos (inv_pos.2 (hc_pos n))]
  have hcinv_le_one : ∀ n, ‖(((c n)⁻¹ : ℝ) : 𝕜)‖ ≤ 1 := fun n ↦ by
    rw [hcinv_norm n]
    exact inv_le_one_of_one_le₀ (hc_ge_one n)
  have hφ'_eq : Equicontinuous (fun n (x : E) ↦ φ' n x) := by
    let F_hom : ℕ → E →+ 𝕜 := fun n ↦ (φ' n).toLinearMap.toAddMonoidHom
    refine equicontinuous_of_equicontinuousAt_zero F_hom ?_
    rw [Metric.equicontinuousAt_iff_right]
    intro ε hε
    have h0 := (Metric.equicontinuousAt_iff_right.1 (hφ 0)) ε hε
    filter_upwards [h0] with x hx n
    change dist (φ' n 0) (φ' n x) < ε
    rw [map_zero, dist_zero_left]
    have hx' : ‖φ n x‖ < ε := by simpa [dist_eq_norm, map_zero] using hx n
    calc ‖φ' n x‖ = ‖(((c n)⁻¹ : ℝ) : 𝕜)‖ * ‖φ n x‖ := by
          simp [φ']
      _ ≤ 1 * ‖φ n x‖ := mul_le_mul_of_nonneg_right (hcinv_le_one n) (norm_nonneg _)
      _ < ε := by linarith
  have hφ'_unif : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ U, ‖φ' n x‖ ≤ ε := fun ε hε ↦ by
    have hev := (Metric.tendsto_atTop.1 hcinv_zero) ε hε
    filter_upwards [eventually_ge_atTop hev.choose] with n hn x hx
    have hlt := hev.choose_spec n hn
    rw [Real.dist_eq, sub_zero, abs_of_pos (inv_pos.2 (hc_pos n))] at hlt
    calc ‖φ' n x‖ = (c n)⁻¹ * ‖φ n x‖ := by
          rw [show φ' n x = (((c n)⁻¹ : ℝ) : 𝕜) • φ n x from rfl, norm_smul, hcinv_norm n]
      _ ≤ (c n)⁻¹ * 1 := mul_le_mul_of_nonneg_left (hφU n x hx) (inv_pos.2 (hc_pos n)).le
      _ ≤ ε := by linarith
  have hy'_mem : ∀ n, (y' n : F) ∈ B := fun n ↦ by
    have hmem : (((c n)⁻¹ : ℝ) : 𝕜) • (yb n : F) ∈ B :=
      hB.balanced.smul_mem (hcinv_le_one n) (hy n)
    simpa [y', DiskSpan.coe_smul] using hmem
  have hy'_zero : Tendsto y' atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hcinv_zero
    calc ‖y' n‖ = (c n)⁻¹ * ‖yb n‖ := by
          rw [show y' n = (((c n)⁻¹ : ℝ) : 𝕜) • yb n from rfl, norm_smul, hcinv_norm n]
      _ ≤ (c n)⁻¹ * 1 := mul_le_mul_of_nonneg_left
          (DiskSpan.norm_le_one_of_mem 𝕜 (hy n)) (inv_pos.2 (hc_pos n)).le
      _ = (c n)⁻¹ := mul_one _
  have hy'_coe_zero : Tendsto (fun n ↦ (y' n : F)) atTop (𝓝 0) := by
    have hcomp := ((diskSpanInclusion 𝕜 B).continuous.tendsto 0).comp hy'_zero
    rw [map_zero] at hcomp
    exact hcomp
  have hterm_eq : ∀ n, lam' n • (φ' n).smulRight (y' n : F) = lam n • (φ n).smulRight (y n) :=
    fun n ↦ by
      ext x
      simp only [lam', φ', y', yb, smul_apply, ContinuousLinearMap.smulRight_apply,
        DiskSpan.coe_smul, DiskSpan.coe_ofMem, smul_eq_mul, smul_smul]
      congr 1
      have hcalc : (α n : 𝕜) * (((c n)⁻¹ : ℝ) : 𝕜) * (((c n)⁻¹ : ℝ) : 𝕜) = 1 := by
        have hreal : α n * (c n)⁻¹ * (c n)⁻¹ = 1 := by
          rw [← hc_sq n]
          field_simp [(hc_pos n).ne']
        exact_mod_cast hreal
      calc ((α n : 𝕜) * lam n) * ((((c n)⁻¹ : ℝ) : 𝕜) * φ n x * (((c n)⁻¹ : ℝ) : 𝕜))
          = ((α n : 𝕜) * (((c n)⁻¹ : ℝ) : 𝕜) * (((c n)⁻¹ : ℝ) : 𝕜)) * (lam n * φ n x) := by ring
        _ = lam n * φ n x := by rw [hcalc, one_mul]
  have hT'_strong : HasSum (fun n ↦ lam' n • (φ' n).smulRight (y' n : F)) T :=
    hT_strong.congr_fun fun n ↦ hterm_eq n
  have hT'_pt : ∀ x : E, HasSum (fun n ↦ lam' n • φ' n x • (y' n : F)) (T x) := fun x ↦ by
    simpa only [smul_apply, ContinuousLinearMap.smulRight_apply] using
      hasSum_eval_of_strong hT'_strong x
  exact ⟨lam', φ', U, B, hB, y', hlam', hφ'_eq, hU_nhds, hφ'_unif, hy'_mem,
    hy'_zero, hy'_coe_zero, hT'_strong, hT'_pt⟩

/-- **Equivalence with the vanishing nuclear series representation**: a continuous linear operator
`T : E →L[𝕜] F` is nuclear iff it admits a nuclear series representation whose dual functionals
converge uniformly to `0` on some neighborhood of `0` and whose target vectors lie in a `𝕜`-Banach
disc `B` and converge to `0` in `DiskSpan 𝕜 B`. -/
theorem isNuclearOperator_iff_exists_series_tendsto_zero {T : E →L[𝕜] F} :
    IsNuclearOperator T ↔
      ∃ (lam : ℕ → 𝕜) (φ : ℕ → StrongDual 𝕜 E) (U : Set E) (B : Set F) (_ : IsBanachDisk 𝕜 B)
        (y : ℕ → DiskSpan 𝕜 B),
        Summable (fun n ↦ ‖lam n‖) ∧
        Equicontinuous (fun n (x : E) ↦ φ n x) ∧
        U ∈ 𝓝 (0 : E) ∧
        (∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ U, ‖φ n x‖ ≤ ε) ∧
        (∀ n, (y n : F) ∈ B) ∧
        Tendsto y atTop (𝓝 0) ∧
        Tendsto (fun n ↦ (y n : F)) atTop (𝓝 0) ∧
        HasSum (fun n ↦ lam n • (φ n).smulRight (y n : F)) T ∧
        (∀ x : E, HasSum (fun n ↦ lam n • φ n x • (y n : F)) (T x)) := by
  refine ⟨exists_series_tendsto_zero_of_isNuclearOperator, ?_⟩
  rintro ⟨lam, φ, _, B, hB, y, hlam, hφ, -, -, hy_mem, -, -, hT_strong, hT_pt⟩
  exact isNuclearOperator_iff_exists_series.2
    ⟨lam, φ, B, hB, fun n ↦ (y n : F), hlam, hφ, hy_mem, hT_strong, hT_pt⟩

/-- Every nuclear operator `T : E →L[𝕜] F` lies in the closure (with respect to the strong operator
topology) of the range of `LocallyConvex.projectiveTensorToCLM 𝕜 E F` (finite-rank continuous
linear operators). -/
theorem mem_closure_finiteRank_of_isNuclearOperator {T : E →L[𝕜] F} (hT : IsNuclearOperator T) :
    T ∈ closure (LinearMap.range (projectiveTensorToCLM 𝕜 E F).toLinearMap : Set (E →L[𝕜] F)) := by
  obtain ⟨lam, φ, B, _, y, -, -, -, hT_strong, -⟩ := isNuclearOperator_iff_exists_series.1 hT
  refine mem_closure_of_tendsto hT_strong.tendsto_sum_nat (Eventually.of_forall fun N ↦ ?_)
  change (∑ n ∈ Finset.range N, lam n • (φ n).smulRight (y n)) ∈
    LinearMap.range (projectiveTensorToCLM 𝕜 E F).toLinearMap
  refine Submodule.sum_mem _ fun n _ ↦ ?_
  refine Submodule.smul_mem _ (lam n) ?_
  exact ⟨ProjectiveTensor.tmul 𝕜 (StrongDual 𝕜 E) F (φ n) (y n),
    projectiveTensorToCLM_tmul (φ n) (y n)⟩

end NuclearSeriesAndCompactness

/-! ### Positive and negative separation witnesses -/

section SeparationWitnesses

/-- Positive nontrivial witness: the identity operator on `EuclideanSpace ℂ (Fin 2)` is nuclear. -/
theorem isNuclearOperator_id_euclideanSpace_complex_fin_two :
    Nontrivial (EuclideanSpace ℂ (Fin 2)) ∧
      IsNuclearOperator (ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2))) :=
  ⟨(TauCeti.id_mem_nuclearOperators_euclideanSpace_fin_two ℂ).1,
    isNuclearOperator_iff_mem_nuclearOperators.2
      (TauCeti.id_mem_nuclearOperators_euclideanSpace_fin_two ℂ).2⟩

/-- Negative nontrivial witness: the identity operator on `lp (fun _ : ℕ ↦ ℂ) 2` is not
nuclear. -/
theorem not_isNuclearOperator_id_lp_two_complex :
    Nontrivial (lp (fun _ : ℕ ↦ ℂ) 2) ∧
      ¬ IsNuclearOperator (ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) 2)) :=
  ⟨(TauCeti.not_id_mem_nuclearOperators_lp_two ℂ).1, fun h ↦
    (TauCeti.not_id_mem_nuclearOperators_lp_two ℂ).2.2
      (isNuclearOperator_iff_mem_nuclearOperators.1 h)⟩

end SeparationWitnesses

end LocallyConvex

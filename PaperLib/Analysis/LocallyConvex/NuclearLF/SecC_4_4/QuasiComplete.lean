/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.AbsConvex
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_4_4.PettisIntegral

/-!
# Pettis Integrals of Compactly Supported Continuous Functions in Quasi-Complete Spaces

This file establishes existence and mean-value inclusion for Pettis integrals of continuous,
compactly supported functions valued in a Hausdorff quasi-complete locally convex topological
vector space over `𝕜` (`[RCLike 𝕜]`), together with the corresponding Pettis–Fubini specialization
for compactly supported continuous functions on products.

## Main results

* `MeasureTheory.isCompact_closure_convexHull_of_isCompact`: in a quasi-complete locally convex
  space, the closed convex hull of a compact set is compact.
* `MeasureTheory.isCompact_closedAbsConvexHull_of_isCompact`: in a quasi-complete locally convex
  space, the closed absolutely convex hull of a compact set is compact.
* `MeasureTheory.Continuous.isWeaklyIntegrable_of_hasCompactSupport`: every continuous compactly
  supported function into a topological vector space is weakly integrable against any measure
  finite on compacts.
* `MeasureTheory.Continuous.hasPettisIntegral_of_hasCompactSupport`: every continuous compactly
  supported function into a Hausdorff quasi-complete locally convex space has a Pettis integral
  lying in `E` (rather than merely in `(E')*`), and contained in the scaled closed convex hull
  `μ.real (tsupport f) • closure (convexHull ℝ (insert 0 (Set.range f)))`.
* `MeasureTheory.pettisIntegral_mem_smul_closure_convexHull`: mean-value inclusion for the Pettis
  integral of a continuous compactly supported function.
* `MeasureTheory.pettisIntegral_prod_fubini_of_hasCompactSupport`: Pettis–Fubini theorem for
  continuous compactly supported functions `f : X × Y → E` valued in a Hausdorff quasi-complete
  locally convex space.

## References

* Bourbaki, *Integration*, Ch. III, §3, Prop. 7 and §4, Remark.
* Schaefer, *Topological Vector Spaces*, Ch. II, Cor. to 4.3.
-/

@[expose] public section

open MeasureTheory Set Filter ContinuousLinearMap
open scoped Topology Pointwise

namespace MeasureTheory

open PaperLib.MeasureTheory

/-! ### Compactness of closed convex and absolutely convex hulls -/

section CompactHull

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [UniformSpace E] [IsUniformAddGroup E]
  [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [QuasiCompleteSpace ℝ E]

/-- In a quasi-complete locally convex space, the closed convex hull of a compact set is
compact. -/
theorem isCompact_closure_convexHull_of_isCompact {K : Set E} (hK : IsCompact K) :
    IsCompact (closure (convexHull ℝ K)) :=
  isCompact_closure_of_totallyBounded_quasiComplete (𝕜 := ℝ) hK.totallyBounded.convexHull

/-- In a quasi-complete locally convex space, the closed absolutely convex hull of a compact set
is compact. -/
theorem isCompact_closedAbsConvexHull_of_isCompact {K : Set E} (hK : IsCompact K) :
    IsCompact (closedAbsConvexHull ℝ K) :=
  isCompact_closedAbsConvexHull_of_totallyBounded hK.totallyBounded

end CompactHull

/-! ### Weak integrability and Pettis existence for compactly supported continuous functions -/

section CompactSupportPettis

/-- Every continuous, compactly supported function `f : X → E` into a topological `𝕜`-vector space
is weakly `μ`-integrable with respect to any measure `μ` finite on compacts. -/
theorem Continuous.isWeaklyIntegrable_of_hasCompactSupport {𝕜 X E : Type*} [RCLike 𝕜]
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasureOnCompacts μ] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    {f : X → E} (hf : Continuous f) (hsupp : HasCompactSupport f) :
    IsWeaklyIntegrable 𝕜 f μ := fun φ ↦
  (φ.continuous.comp hf).integrable_of_hasCompactSupport (hsupp.comp_left (map_zero φ))

/-- Helper: for a continuous compactly supported function `f : X → E`, the image `Set.range f`
lies in `insert 0 (f '' tsupport f)` and is therefore compact once `0` is adjoined. -/
private lemma isCompact_insert_zero_range_of_hasCompactSupport {X E : Type*}
    [TopologicalSpace X] [Zero E] [TopologicalSpace E] {f : X → E} (hf : Continuous f)
    (hsupp : HasCompactSupport f) : IsCompact (insert (0 : E) (f '' tsupport f)) :=
  (hsupp.image hf).insert 0

private lemma range_subset_insert_zero_image_tsupport {X E : Type*} [TopologicalSpace X]
    [Zero E] {f : X → E} : range f ⊆ insert (0 : E) (f '' tsupport f) := by
  rintro _ ⟨x, rfl⟩
  by_cases hx : x ∈ tsupport f
  · exact mem_insert_of_mem _ (mem_image_of_mem f hx)
  · exact image_eq_zero_of_notMem_tsupport hx ▸ mem_insert _ _

/-- Key finite-dimensional separation step: for any finite set `S : Finset (StrongDual 𝕜 E)`,
there exists `z` in the scaled closed convex hull `μ.real (tsupport f) • K` matching
`∫ x, φ (f x) ∂μ` for every `φ ∈ S`. -/
private lemma exists_mem_smul_forall_mem_finset_eq {𝕜 X E : Type*} [RCLike 𝕜]
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasureOnCompacts μ] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
    [IsScalarTower ℝ 𝕜 E] [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul 𝕜 E]
    [LocallyConvexSpace ℝ E] [QuasiCompleteSpace ℝ E] {f : X → E}
    (hf : Continuous f) (hsupp : HasCompactSupport f) (S : Finset (StrongDual 𝕜 E)) :
    ∃ z ∈ μ.real (tsupport f) •
        closure (convexHull ℝ (insert (0 : E) (f '' tsupport f))),
      ∀ φ ∈ S, φ z = ∫ x, φ (f x) ∂μ := by
  classical
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul (M := ℝ) (α := E) 𝕜
  set K : Set E := closure (convexHull ℝ (insert (0 : E) (f '' tsupport f)))
  set M : ℝ := μ.real (tsupport f)
  have hK_comp : IsCompact K :=
    isCompact_closure_convexHull_of_isCompact
      (isCompact_insert_zero_range_of_hasCompactSupport hf hsupp)
  have hK_conv : Convex ℝ K := (convex_convexHull ℝ _).closure
  have h0K : (0 : E) ∈ K := subset_closure (subset_convexHull ℝ _ (mem_insert 0 _))
  have hMK_comp : IsCompact (M • K) := hK_comp.image (continuous_const_smul M)
  have hMK_conv : Convex ℝ (M • K) := hK_conv.smul M
  have hmeas_tsupp : MeasurableSet (tsupport f) := isClosed_tsupport f |>.measurableSet
  have hfin_tsupp : μ (tsupport f) ≠ ⊤ := hsupp.measure_lt_top.ne
  -- Evaluation map into the finite-dimensional `𝕜`-vector space `S → 𝕜`.
  let T : E →L[𝕜] (S → 𝕜) := ContinuousLinearMap.pi fun φ : S ↦ φ.1
  let v : S → 𝕜 := fun φ ↦ ∫ x, φ.1 (f x) ∂μ
  have hTMK_comp : IsCompact (T '' (M • K)) := hMK_comp.image T.continuous
  have hTMK_closed : IsClosed (T '' (M • K)) := hTMK_comp.isClosed
  have hTMK_conv : Convex ℝ (T '' (M • K)) :=
    hMK_conv.linear_image (T.toLinearMap.restrictScalars ℝ)
  -- Show `v ∈ T '' (M • K)` by contradiction via Hahn–Banach separation on `S → 𝕜`.
  suffices hv : v ∈ T '' (M • K) by
    rcases hv with ⟨z, hzMK, hTz⟩
    refine ⟨z, hzMK, fun φ hφ ↦ ?_⟩
    exact congrFun hTz ⟨φ, hφ⟩
  by_contra hv
  obtain ⟨L, u, hLu, huv⟩ :=
    RCLike.geometric_hahn_banach_closed_point (𝕜 := 𝕜) hTMK_conv hTMK_closed hv
  -- Pull back `L : StrongDual 𝕜 (S → 𝕜)` to `ψ : StrongDual 𝕜 E`.
  let ψ : StrongDual 𝕜 E := L.comp T
  -- Expand `L` in the standard basis of `S → 𝕜` to evaluate `L v = ∫ x, ψ (f x) ∂μ`.
  have hL_expand : ∀ w : S → 𝕜, L w = ∑ φ : S, w φ * L (Pi.single φ 1) := fun w ↦ by
    have hw : w = ∑ φ : S, w φ • Pi.single φ (1 : 𝕜) := by
      ext φ₀
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hw]
    simp [map_sum, map_smul, smul_eq_mul]
  have hint_comp : ∀ φ : S, Integrable (fun x ↦ φ.1 (f x) * L (Pi.single φ 1)) μ := fun φ ↦
    ((hf.isWeaklyIntegrable_of_hasCompactSupport hsupp) φ.1).mul_const _
  have hLv : L v = ∫ x, ψ (f x) ∂μ := by
    rw [hL_expand v]
    have hsum :
        (∑ φ : S, v φ * L (Pi.single φ 1)) =
          ∑ φ : S, ∫ x, φ.1 (f x) * L (Pi.single φ 1) ∂μ :=
      Finset.sum_congr rfl fun φ _ ↦ (integral_mul_const _ _).symm
    rw [hsum, ← integral_finsetSum _ fun φ _ ↦ hint_comp φ]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    exact (hL_expand (T (f x))).symm
  have hre_Lv : RCLike.re (L v) = ∫ x, RCLike.re (ψ (f x)) ∂μ := by
    rw [hLv]
    have hψ_int : Integrable (fun x ↦ ψ (f x)) μ :=
      (hf.isWeaklyIntegrable_of_hasCompactSupport hsupp) ψ
    exact (RCLike.reCLM.integral_comp_comm hψ_int).symm
  have hre_eq_set : ∫ x, RCLike.re (ψ (f x)) ∂μ = ∫ x in tsupport f, RCLike.re (ψ (f x)) ∂μ := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
    rw [image_eq_zero_of_notMem_tsupport hx, map_zero, map_zero]
  -- Bound `RCLike.re (ψ (f x))` pointwise on `tsupport f` by `u / M`.
  by_cases hM : M = 0
  · have hμ0 : μ (tsupport f) = 0 := by
      simpa [M, Measure.real, ENNReal.toReal_eq_zero_iff, hfin_tsupp] using hM
    have hLv0 : RCLike.re (L v) = 0 := by
      rw [hre_Lv, hre_eq_set, setIntegral_measure_zero _ hμ0]
    have h0MK : (0 : E) ∈ M • K := ⟨0, h0K, by simp⟩
    have h0u : (0 : ℝ) < u := by simpa using hLu (T 0) (mem_image_of_mem T h0MK)
    linarith
  · have hM_pos : 0 < M := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hM)
    have hbound : ∀ x ∈ tsupport f, RCLike.re (ψ (f x)) ≤ u / M := by
      intro x hx
      have hfxK : f x ∈ K :=
        subset_closure (subset_convexHull ℝ _ (mem_insert_of_mem 0 (mem_image_of_mem f hx)))
      have hMfx : M • f x ∈ M • K := smul_mem_smul_set hfxK
      have hlt : RCLike.re (L (T (M • f x))) < u := hLu _ (mem_image_of_mem T hMfx)
      have hsmul : RCLike.re (L (T (M • f x))) = M * RCLike.re (ψ (f x)) := by
        change RCLike.reCLM (ψ (M • f x)) = M * RCLike.reCLM (ψ (f x))
        rw [map_smul_of_tower, RCLike.reCLM.map_smul, smul_eq_mul]
      rw [hsmul] at hlt
      exact (le_div_iff₀' hM_pos).mpr hlt.le
    have hint_re : IntegrableOn (fun x ↦ RCLike.re (ψ (f x))) (tsupport f) μ :=
      (RCLike.reCLM.integrable_comp
        ((hf.isWeaklyIntegrable_of_hasCompactSupport hsupp) ψ)).integrableOn
    have hint_const : IntegrableOn (fun _ : X ↦ u / M) (tsupport f) μ :=
      integrableOn_const (hs := hsupp.measure_lt_top.ne)
    have hle : ∫ x in tsupport f, RCLike.re (ψ (f x)) ∂μ ≤ ∫ _ in tsupport f, (u / M) ∂μ :=
      setIntegral_mono_on hint_re hint_const hmeas_tsupp hbound
    rw [setIntegral_const, smul_eq_mul, mul_div_cancel₀ u hM] at hle
    rw [hre_Lv, hre_eq_set] at huv
    linarith

/-- Mean-value existence theorem for the Pettis integral of a continuous compactly supported
function (Bourbaki, *Integration*, Ch. III, §3, Prop. 7): if `E` is a Hausdorff quasi-complete
locally convex `𝕜`-TVS and `f : X → E` is continuous with compact support, then there exists
`z ∈ μ.real (tsupport f) • closure (convexHull ℝ (insert 0 (f '' tsupport f)))` such that
`φ z = ∫ x, φ (f x) ∂μ` for every `φ : StrongDual 𝕜 E`. -/
theorem Continuous.exists_pettisIntegral_mem_smul_closure_convexHull {𝕜 X E : Type*} [RCLike 𝕜]
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasureOnCompacts μ] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
    [IsScalarTower ℝ 𝕜 E] [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul 𝕜 E]
    [LocallyConvexSpace ℝ E] [QuasiCompleteSpace ℝ E] [T2Space E] {f : X → E}
    (hf : Continuous f) (hsupp : HasCompactSupport f) :
    ∃ z ∈ μ.real (tsupport f) •
        closure (convexHull ℝ (insert (0 : E) (f '' tsupport f))),
      ∀ φ : StrongDual 𝕜 E, φ z = ∫ x, φ (f x) ∂μ := by
  classical
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul (M := ℝ) (α := E) 𝕜
  set K : Set E :=
    μ.real (tsupport f) • closure (convexHull ℝ (insert (0 : E) (f '' tsupport f)))
  have hK_comp : IsCompact K :=
    (isCompact_closure_convexHull_of_isCompact
      (isCompact_insert_zero_range_of_hasCompactSupport hf hsupp)).image (continuous_const_smul _)
  let A : Finset (StrongDual 𝕜 E) → Set E :=
    fun S ↦ {z ∈ K | ∀ φ ∈ S, φ z = ∫ x, φ (f x) ∂μ}
  have hA_closed : ∀ S, IsClosed (A S) := fun S ↦ by
    have hEq : A S = K ∩ ⋂ φ ∈ S, {z : E | φ z = ∫ x, φ (f x) ∂μ} := by
      ext z; simp [A]
    rw [hEq]
    exact hK_comp.isClosed.inter <| isClosed_biInter fun φ _ ↦
      isClosed_eq φ.continuous continuous_const
  have hA_comp : ∀ S, IsCompact (A S) := fun S ↦
    hK_comp.of_isClosed_subset (hA_closed S) fun _ hz ↦ hz.1
  have hA_nonempty : ∀ S, (A S).Nonempty := fun S ↦
    exists_mem_smul_forall_mem_finset_eq hf hsupp S
  have hA_dir : Directed (· ⊇ ·) A := fun S₁ S₂ ↦
    ⟨S₁ ∪ S₂, fun z hz ↦ ⟨hz.1, fun φ hφ ↦ hz.2 φ (Finset.mem_union_left S₂ hφ)⟩,
      fun z hz ↦ ⟨hz.1, fun φ hφ ↦ hz.2 φ (Finset.mem_union_right S₁ hφ)⟩⟩
  obtain ⟨z, hz⟩ :=
    IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      A hA_dir hA_nonempty hA_comp hA_closed
  have hzK : z ∈ K := (mem_iInter.mp hz ∅).1
  refine ⟨z, hzK, fun φ ↦ ?_⟩
  exact (mem_iInter.mp hz {φ}).2 φ (Finset.mem_singleton_self φ)

/-- Existence of the Pettis integral in `E` for every continuous, compactly supported function
`f : X → E` valued in a Hausdorff quasi-complete locally convex space `E`. -/
theorem Continuous.hasPettisIntegral_of_hasCompactSupport {𝕜 X E : Type*} [RCLike 𝕜]
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasureOnCompacts μ] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
    [IsScalarTower ℝ 𝕜 E] [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul 𝕜 E]
    [LocallyConvexSpace ℝ E] [QuasiCompleteSpace ℝ E] [T2Space E] {f : X → E}
    (hf : Continuous f) (hsupp : HasCompactSupport f) :
    HasPettisIntegral 𝕜 f μ := by
  obtain ⟨z, -, hz⟩ := hf.exists_pettisIntegral_mem_smul_closure_convexHull (𝕜 := 𝕜) (μ := μ) hsupp
  exact ⟨hf.isWeaklyIntegrable_of_hasCompactSupport hsupp, z, hz⟩

/-- Mean-value inclusion: for a continuous compactly supported function `f : X → E` into a
Hausdorff quasi-complete locally convex space `E`, `pettisIntegral 𝕜 f μ` belongs to
`μ.real (tsupport f) • closure (convexHull ℝ (insert 0 (f '' tsupport f)))`. -/
theorem pettisIntegral_mem_smul_closure_convexHull {𝕜 X E : Type*} [RCLike 𝕜]
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasureOnCompacts μ] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
    [IsScalarTower ℝ 𝕜 E] [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul 𝕜 E]
    [LocallyConvexSpace ℝ E] [QuasiCompleteSpace ℝ E] [T2Space E] {f : X → E}
    (hf : Continuous f) (hsupp : HasCompactSupport f) :
    pettisIntegral 𝕜 f μ ∈
      μ.real (tsupport f) • closure (convexHull ℝ (insert (0 : E) (f '' tsupport f))) := by
  have : SeparatingDual 𝕜 E := separatingDual_of_locallyConvexSpace
  obtain ⟨z, hzK, hz⟩ :=
    hf.exists_pettisIntegral_mem_smul_closure_convexHull (𝕜 := 𝕜) (μ := μ) hsupp
  have hEq : z = pettisIntegral 𝕜 f μ :=
    eq_pettisIntegral_of_forall_apply_eq (hf.isWeaklyIntegrable_of_hasCompactSupport hsupp) hz
  rwa [← hEq]

/-- Mean-value inclusion in terms of the closed absolutely convex hull: `pettisIntegral 𝕜 f μ`
lies in `μ.real (tsupport f) • closedAbsConvexHull ℝ (insert 0 (f '' tsupport f))`. -/
theorem pettisIntegral_mem_smul_closedAbsConvexHull {𝕜 X E : Type*} [RCLike 𝕜]
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasureOnCompacts μ] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
    [IsScalarTower ℝ 𝕜 E] [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul 𝕜 E]
    [LocallyConvexSpace ℝ E] [QuasiCompleteSpace ℝ E] [T2Space E] {f : X → E}
    (hf : Continuous f) (hsupp : HasCompactSupport f) :
    pettisIntegral 𝕜 f μ ∈
      μ.real (tsupport f) • closedAbsConvexHull ℝ (insert (0 : E) (f '' tsupport f)) := by
  have hsub :
      closure (convexHull ℝ (insert (0 : E) (f '' tsupport f))) ⊆
        closedAbsConvexHull ℝ (insert (0 : E) (f '' tsupport f)) := by
    refine closure_minimal ?_ isClosed_closedAbsConvexHull
    exact convexHull_min subset_closedAbsConvexHull absConvex_convexClosedHull.2
  exact Set.smul_set_mono hsub (pettisIntegral_mem_smul_closure_convexHull hf hsupp)

/-- The real convex hull of a `𝕜`-balanced (circled) set is again `𝕜`-balanced. -/
private lemma balanced_convexHull_real {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] {s : Set E} (hs : Balanced 𝕜 s) :
    Balanced 𝕜 (convexHull ℝ s) := by
  suffices Convex ℝ {x : E | ∀ a : 𝕜, ‖a‖ ≤ 1 → a • x ∈ convexHull ℝ s} by
    rw [balanced_iff_smul_mem] at hs ⊢
    refine fun a ha x hx ↦ convexHull_min ?_ this hx a ha
    exact fun y hy a ha ↦ subset_convexHull ℝ s (hs ha hy)
  intro x hx y hy u v hu hv huv a ha
  have hcomm : ∀ (r : ℝ) (z : E), a • (r • z) = r • (a • z) := fun r z ↦ by
    rw [← algebraMap_smul 𝕜 r z, ← algebraMap_smul 𝕜 r (a • z), smul_comm]
  rw [smul_add, hcomm u x, hcomm v y]
  exact convex_convexHull ℝ s (hx a ha) (hy a ha) hu hv huv

/-- In a quasi-complete locally convex space over `𝕜` (`[RCLike 𝕜]`, simultaneously covering `ℝ` and
`ℂ`), the closed convex circled (`𝕜`-balanced) hull `closure (convexHull ℝ (balancedHull 𝕜 K))` of
a compact set `K` is compact, closed, `ℝ`-convex, and `𝕜`-balanced. -/
theorem isCompact_closure_convexHull_balancedHull_of_isCompact {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [UniformSpace E]
    [IsUniformAddGroup E] [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E] [QuasiCompleteSpace ℝ E]
    {K : Set E} (hK : IsCompact K) :
    IsCompact (closure (convexHull ℝ (balancedHull 𝕜 K))) ∧
      Convex ℝ (closure (convexHull ℝ (balancedHull 𝕜 K))) ∧
      Balanced 𝕜 (closure (convexHull ℝ (balancedHull 𝕜 K))) := by
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul (M := ℝ) (α := E) 𝕜
  have hsub : balancedHull 𝕜 K ⊆
      (fun p : 𝕜 × E ↦ p.1 • p.2) '' (Metric.closedBall (0 : 𝕜) 1 ×ˢ K) := by
    intro y hy
    obtain ⟨r, hr, x, hx, rfl⟩ := mem_balancedHull_iff.mp hy
    exact ⟨(r, x), ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hr, hx⟩, rfl⟩
  have hcomp_img : IsCompact ((fun p : 𝕜 × E ↦ p.1 • p.2) '' (Metric.closedBall (0 : 𝕜) 1 ×ˢ K)) :=
    ((isCompact_closedBall (0 : 𝕜) 1).prod hK).image continuous_smul
  have htb : TotallyBounded (balancedHull 𝕜 K) := hcomp_img.totallyBounded.subset hsub
  refine ⟨isCompact_closure_of_totallyBounded_quasiComplete (𝕜 := ℝ) htb.convexHull,
    (convex_convexHull ℝ _).closure,
    (balanced_convexHull_real (balancedHull.balanced K)).closure⟩

/-- Mean-value inclusion in the closed convex circled hull over `𝕜` (`[RCLike 𝕜]`): for a
continuous compactly supported `f : X → E` into a Hausdorff quasi-complete locally convex space,
`pettisIntegral 𝕜 f μ` belongs to
`μ.real (tsupport f) • closure (convexHull ℝ (balancedHull 𝕜 (insert 0 (f '' tsupport f))))`. -/
theorem pettisIntegral_mem_smul_closure_convexHull_balancedHull {𝕜 X E : Type*} [RCLike 𝕜]
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasureOnCompacts μ] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
    [IsScalarTower ℝ 𝕜 E] [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul 𝕜 E]
    [LocallyConvexSpace ℝ E] [QuasiCompleteSpace ℝ E] [T2Space E] {f : X → E}
    (hf : Continuous f) (hsupp : HasCompactSupport f) :
    pettisIntegral 𝕜 f μ ∈
      μ.real (tsupport f) •
        closure (convexHull ℝ (balancedHull 𝕜 (insert (0 : E) (f '' tsupport f)))) := by
  have hsub : closure (convexHull ℝ (insert (0 : E) (f '' tsupport f))) ⊆
      closure (convexHull ℝ (balancedHull 𝕜 (insert (0 : E) (f '' tsupport f)))) :=
    closure_mono (convexHull_mono (subset_balancedHull 𝕜))
  exact Set.smul_set_mono hsub (pettisIntegral_mem_smul_closure_convexHull hf hsupp)

end CompactSupportPettis

/-! ### Continuity and compact support of parametric Pettis integrals -/

section ParametricPettis

/-- Continuity of a parametric Pettis integral with uniform compact support: if `f : X → Y → E`
is jointly continuous on `K ×ˢ univ` into a Hausdorff quasi-complete locally convex space `E`,
and `f x y = 0` for all `x ∈ K` and `y ∉ L` where `L ⊆ Y` is compact, then
`x ↦ pettisIntegral 𝕜 (f x) ν` is continuous on `K`. -/
theorem continuousOn_pettisIntegral_of_compact_support {𝕜 X Y E : Type*} [RCLike 𝕜]
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {ν : Measure Y} [IsFiniteMeasureOnCompacts ν]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul 𝕜 E]
    [LocallyConvexSpace ℝ E] [QuasiCompleteSpace ℝ E] [T2Space E]
    {K : Set X} {L : Set Y} (hL : IsCompact L) {f : X → Y → E}
    (hf : ContinuousOn f.uncurry (K ×ˢ univ)) (hsupp : ∀ x ∈ K, ∀ y ∉ L, f x y = 0) :
    ContinuousOn (fun x ↦ pettisIntegral 𝕜 (f x) ν) K := by
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul (M := ℝ) (α := E) 𝕜
  have : SeparatingDual 𝕜 E := separatingDual_of_locallyConvexSpace
  have hcont_x : ∀ x ∈ K, Continuous (f x) := fun x hx ↦ by
    have hcomp : ContinuousOn (f.uncurry ∘ fun y : Y ↦ (x, y)) univ :=
      hf.comp (continuous_const.prodMk continuous_id).continuousOn fun y _ ↦ ⟨hx, mem_univ y⟩
    exact continuousOn_univ.mp hcomp
  have htsupp_sub : ∀ x ∈ K, tsupport (f x) ⊆ L := fun x hx ↦
    closure_minimal (fun y hy ↦ by_contra fun hyL ↦ hy (hsupp x hx y hyL)) hL.isClosed
  have hsupp_x : ∀ x ∈ K, HasCompactSupport (f x) := fun x hx ↦
    HasCompactSupport.of_support_subset_isCompact hL fun y hy ↦
      by_contra fun hyL ↦ hy (hsupp x hx y hyL)
  intro x₀ hx₀
  set M : ℝ := ν.real L
  by_cases hM : M = 0
  · have hνL : ν L = 0 := by
      simpa [M, Measure.real, ENNReal.toReal_eq_zero_iff, hL.measure_lt_top.ne] using hM
    have hzero : ∀ x ∈ K, pettisIntegral 𝕜 (f x) ν = 0 := fun x hx ↦ by
      have hν_tsupp : ν (tsupport (f x)) = 0 := measure_mono_null (htsupp_sub x hx) hνL
      refine pettisIntegral_eq_of_forall_apply_eq
        ((hcont_x x hx).isWeaklyIntegrable_of_hasCompactSupport (hsupp_x x hx)) fun φ ↦ ?_
      rw [map_zero]
      have hae : (fun y ↦ φ (f x y)) =ᵐ[ν] 0 := by
        filter_upwards [compl_mem_ae_iff.mpr hν_tsupp] with y hy
        rw [image_eq_zero_of_notMem_tsupport hy, map_zero, Pi.zero_apply]
      rw [integral_congr_ae hae]
      simp
    exact (continuousWithinAt_const (b := (0 : E))).congr hzero (hzero x₀ hx₀)
  · have hM_pos : 0 < M := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hM)
    rw [ContinuousWithinAt, tendsto_iff_forall_eventually_mem]
    intro U hU
    have hU0 : (fun z ↦ z + pettisIntegral 𝕜 (f x₀) ν) ⁻¹' U ∈ 𝓝 (0 : E) :=
      (continuous_id.add continuous_const).continuousAt.preimage_mem_nhds (by simpa using hU)
    obtain ⟨W, ⟨hW_nhds, hW_closed, hW_abs⟩, hWU⟩ :=
      (nhds_hasBasis_absConvex_closed ℝ E).mem_iff.mp hU0
    let V : Set E := (fun z : E ↦ M • z) ⁻¹' W
    have hV_nhds : V ∈ 𝓝 (0 : E) :=
      (continuous_const_smul M).continuousAt.preimage_mem_nhds (by simpa using hW_nhds)
    have hV_closed : IsClosed V := hW_closed.preimage (continuous_const_smul M)
    have hV_conv : Convex ℝ V := hW_abs.2.linear_preimage (LinearMap.lsmul ℝ E M)
    have hV_bal : Balanced ℝ V := fun r hr ↦ by
      intro z hz
      rcases hz with ⟨w, hwV, rfl⟩
      change M • (r • w) ∈ W
      rw [smul_comm]
      exact hW_abs.1 r hr (smul_mem_smul_set hwV)
    have h0V : (0 : E) ∈ V := mem_of_mem_nhds hV_nhds
    -- By joint continuity on `K ×ˢ univ` and compactness of `L`, choose `A ∈ 𝓝[K] x₀`.
    have hcov : ∀ y ∈ L, ∃ A ∈ 𝓝[K] x₀, ∃ O : Set Y, IsOpen O ∧ y ∈ O ∧
        ∀ x ∈ A, ∀ y' ∈ O, f x y' - f x₀ y' ∈ V := fun y _ ↦ by
      have hdiff_cont : ContinuousWithinAt (fun p : X × Y ↦ f p.1 p.2 - f x₀ p.2)
          (K ×ˢ univ) (x₀, y) :=
        (hf (x₀, y) ⟨hx₀, mem_univ y⟩).sub
          ((hcont_x x₀ hx₀).comp continuous_snd).continuousWithinAt
      have hpre : (fun p : X × Y ↦ f p.1 p.2 - f x₀ p.2) ⁻¹' V ∈ 𝓝[K ×ˢ univ] (x₀, y) :=
        hdiff_cont (by simpa using hV_nhds)
      rw [nhdsWithin_prod_eq, nhdsWithin_univ, Filter.mem_prod_iff] at hpre
      rcases hpre with ⟨A, hA, B, hB, hAB⟩
      obtain ⟨O, hOB, hO_open, hyO⟩ := mem_nhds_iff.mp hB
      exact ⟨A, hA, O, hO_open, hyO, fun x hx y' hy' ↦ hAB (mk_mem_prod hx (hOB hy'))⟩
    choose A hA O hO_open hyO hAO using hcov
    obtain ⟨s, hs⟩ := hL.elim_finite_subcover (fun y : L ↦ O y.1 y.2) (fun y ↦ hO_open y.1 y.2)
      fun y hy ↦ mem_iUnion.mpr ⟨⟨y, hy⟩, hyO y hy⟩
    have hA_nhds : (⋂ y ∈ s, A y.1 y.2) ∩ K ∈ 𝓝[K] x₀ :=
      Filter.inter_mem ((Filter.biInter_mem s.finite_toSet).mpr fun y _ ↦ hA y.1 y.2)
        self_mem_nhdsWithin
    filter_upwards [hA_nhds] with x ⟨hxA, hxK⟩
    let g : Y → E := fun y ↦ f x y - f x₀ y
    have hg_cont : Continuous g := (hcont_x x hxK).sub (hcont_x x₀ hx₀)
    have hg_tsupp : tsupport g ⊆ L := by
      refine closure_minimal (fun y hy ↦ by_contra fun hyL ↦ hy ?_) hL.isClosed
      simp [g, hsupp x hxK y hyL, hsupp x₀ hx₀ y hyL]
    have hg_supp : HasCompactSupport g :=
      HasCompactSupport.of_support_subset_isCompact hL fun y hy ↦ subset_closure hy |> hg_tsupp
    have hg_memV : ∀ y ∈ tsupport g, g y ∈ V := fun y hy ↦ by
      have hyL : y ∈ L := hg_tsupp hy
      have hyU := hs hyL
      simp only [mem_iUnion] at hyU
      rcases hyU with ⟨y₀, hy₀s, hyO₀⟩
      exact hAO y₀.1 y₀.2 x (mem_iInter₂.mp hxA y₀ hy₀s) y hyO₀
    have hhull_sub : closure (convexHull ℝ (insert (0 : E) (g '' tsupport g))) ⊆ V := by
      refine closure_minimal (convexHull_min ?_ hV_conv) hV_closed
      rintro z (rfl | ⟨y, hy, rfl⟩)
      · exact h0V
      · exact hg_memV y hy
    have hpettis_mem : pettisIntegral 𝕜 g ν ∈ ν.real (tsupport g) • V :=
      Set.smul_set_mono hhull_sub (pettisIntegral_mem_smul_closure_convexHull hg_cont hg_supp)
    rcases hpettis_mem with ⟨z, hzV, hgz⟩
    have hdiff_eq : pettisIntegral 𝕜 (f x) ν - pettisIntegral 𝕜 (f x₀) ν = pettisIntegral 𝕜 g ν :=
      (pettisIntegral_sub ((hcont_x x hxK).hasPettisIntegral_of_hasCompactSupport (hsupp_x x hxK))
        ((hcont_x x₀ hx₀).hasPettisIntegral_of_hasCompactSupport (hsupp_x x₀ hx₀))).symm
    have hle_M : ν.real (tsupport g) ≤ M :=
      ENNReal.toReal_mono hL.measure_lt_top.ne (measure_mono hg_tsupp)
    have hratio : ‖ν.real (tsupport g) / M‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg measureReal_nonneg hM_pos.le)]
      exact (div_le_one hM_pos).mpr hle_M
    have hbal_z : (ν.real (tsupport g) / M) • z ∈ V :=
      hV_bal (ν.real (tsupport g) / M) hratio (smul_mem_smul_set hzV)
    have hW_mem : pettisIntegral 𝕜 g ν ∈ W := by
      rw [← hgz]
      dsimp only
      have hscal : ν.real (tsupport g) • z = M • ((ν.real (tsupport g) / M) • z) := by
        rw [smul_smul, mul_div_cancel₀ _ hM]
      rw [hscal]
      exact hbal_z
    have hadd_eq : pettisIntegral 𝕜 g ν + pettisIntegral 𝕜 (f x₀) ν = pettisIntegral 𝕜 (f x) ν := by
      rw [← hdiff_eq, sub_add_cancel]
    exact hadd_eq ▸ hWU hW_mem

/-- Compact support of the right-slice Pettis integral `x ↦ pettisIntegral 𝕜 (fun y ↦ f (x, y)) ν`
for a compactly supported `f : X × Y → E`. -/
theorem HasCompactSupport.pettisIntegral_prod_right {𝕜 X Y E : Type*} [RCLike 𝕜]
    [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [MeasurableSpace Y] {ν : Measure Y}
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
    [LocallyConvexSpace ℝ E] [T1Space E] {f : X × Y → E} (hsupp : HasCompactSupport f) :
    HasCompactSupport (fun x ↦ pettisIntegral 𝕜 (fun y ↦ f (x, y)) ν) := by
  have : SeparatingDual 𝕜 E := separatingDual_of_locallyConvexSpace
  refine HasCompactSupport.of_support_subset_isCompact (hsupp.image continuous_fst) fun x hx ↦ ?_
  by_contra hnot
  apply hx
  dsimp only
  have hzero : (fun y ↦ f (x, y)) = 0 := funext fun y ↦ by
    by_contra hne
    exact hnot ⟨(x, y), subset_tsupport f hne, rfl⟩
  rw [hzero, pettisIntegral_zero]

/-- Compact support of the left-slice Pettis integral `y ↦ pettisIntegral 𝕜 (fun x ↦ f (x, y)) μ`
for a compactly supported `f : X × Y → E`. -/
theorem HasCompactSupport.pettisIntegral_prod_left {𝕜 X Y E : Type*} [RCLike 𝕜]
    [TopologicalSpace X] [MeasurableSpace X] [TopologicalSpace Y] [T2Space Y] {μ : Measure X}
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
    [LocallyConvexSpace ℝ E] [T1Space E] {f : X × Y → E} (hsupp : HasCompactSupport f) :
    HasCompactSupport (fun y ↦ pettisIntegral 𝕜 (fun x ↦ f (x, y)) μ) := by
  have : SeparatingDual 𝕜 E := separatingDual_of_locallyConvexSpace
  refine HasCompactSupport.of_support_subset_isCompact (hsupp.image continuous_snd) fun y hy ↦ ?_
  by_contra hnot
  apply hy
  dsimp only
  have hzero : (fun x ↦ f (x, y)) = 0 := funext fun x ↦ by
    by_contra hne
    exact hnot ⟨(x, y), subset_tsupport f hne, rfl⟩
  rw [hzero, pettisIntegral_zero]

/-- Continuity of the right-slice Pettis integral `x ↦ pettisIntegral 𝕜 (fun y ↦ f (x, y)) ν` for
continuous compactly supported `f : X × Y → E` into a Hausdorff quasi-complete locally convex
space. -/
theorem Continuous.pettisIntegral_prod_right {𝕜 X Y E : Type*} [RCLike 𝕜]
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {ν : Measure Y} [IsFiniteMeasureOnCompacts ν]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul 𝕜 E]
    [LocallyConvexSpace ℝ E] [QuasiCompleteSpace ℝ E] [T2Space E]
    {f : X × Y → E} (hf : Continuous f) (hsupp : HasCompactSupport f) :
    Continuous (fun x ↦ pettisIntegral 𝕜 (fun y ↦ f (x, y)) ν) := by
  rw [← continuousOn_univ]
  refine continuousOn_pettisIntegral_of_compact_support (hsupp.image continuous_snd)
    hf.continuousOn fun x _ y hy ↦ ?_
  by_contra hne
  exact hy ⟨(x, y), subset_tsupport f hne, rfl⟩

/-- Continuity of the left-slice Pettis integral `y ↦ pettisIntegral 𝕜 (fun x ↦ f (x, y)) μ` for
continuous compactly supported `f : X × Y → E` into a Hausdorff quasi-complete locally convex
space. -/
theorem Continuous.pettisIntegral_prod_left {𝕜 X Y E : Type*} [RCLike 𝕜]
    [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace Y] {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul 𝕜 E]
    [LocallyConvexSpace ℝ E] [QuasiCompleteSpace ℝ E] [T2Space E]
    {f : X × Y → E} (hf : Continuous f) (hsupp : HasCompactSupport f) :
    Continuous (fun y ↦ pettisIntegral 𝕜 (fun x ↦ f (x, y)) μ) := by
  rw [← continuousOn_univ]
  refine continuousOn_pettisIntegral_of_compact_support (hsupp.image continuous_fst)
    (hf.comp continuous_swap).continuousOn fun y _ x hx ↦ ?_
  by_contra hne
  exact hx ⟨(x, y), subset_tsupport f hne, rfl⟩

end ParametricPettis

/-! ### Pettis–Fubini for compactly supported continuous functions (Remark C.4.4.2) -/

/-- Each horizontal slice `y ↦ f (x, y)` of a compactly supported function `f : X × Y → E` has
compact support. -/
private lemma HasCompactSupport.prod_right {X Y E : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] [Zero E] {f : X × Y → E} (hsupp : HasCompactSupport f) (x : X) :
    HasCompactSupport (fun y ↦ f (x, y)) :=
  HasCompactSupport.of_support_subset_isCompact (hsupp.image continuous_snd) fun y hy ↦
    ⟨(x, y), subset_tsupport f hy, rfl⟩

/-- Each vertical slice `x ↦ f (x, y)` of a compactly supported function `f : X × Y → E` has
compact support. -/
private lemma HasCompactSupport.prod_left {X Y E : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [Zero E] {f : X × Y → E} (hsupp : HasCompactSupport f) (y : Y) :
    HasCompactSupport (fun x ↦ f (x, y)) :=
  HasCompactSupport.of_support_subset_isCompact (hsupp.image continuous_fst) fun x hx ↦
    ⟨(x, y), subset_tsupport f hx, rfl⟩

section CompactSupportPettisFubini

variable {𝕜 X Y E : Type*} [RCLike 𝕜]
  [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y}
  [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
  [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul 𝕜 E]
  [LocallyConvexSpace ℝ E] [QuasiCompleteSpace ℝ E] [T2Space E]

/-- Pettis–Fubini theorem for compactly supported continuous functions: if `f : X × Y → E` is
continuous and compactly supported into a Hausdorff quasi-complete locally convex space `E`, and
`μ, ν` are `s`-finite measures finite on compacts on `X, Y` (with open measurability on `X × Y`),
then:
1. `f` has a Pettis integral in `E` with respect to `μ.prod ν`,
2. every slice `f (x, ·)` and `f (·, y)` has a Pettis integral in `E`,
3. both iterated functions `x ↦ pettisIntegral 𝕜 (fun y ↦ f (x, y)) ν` and
   `y ↦ pettisIntegral 𝕜 (fun x ↦ f (x, y)) μ` have Pettis integrals in `E`, and
4. all three Pettis integrals agree in `E`. -/
theorem pettisIntegral_prod_fubini_of_hasCompactSupport
    [T2Space X] [T2Space Y] [OpensMeasurableSpace (X × Y)]
    [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ν] [SFinite μ] [SFinite ν]
    {f : X × Y → E} (hf : Continuous f) (hsupp : HasCompactSupport f) :
    HasPettisIntegral 𝕜 f (μ.prod ν) ∧
      (∀ x, HasPettisIntegral 𝕜 (fun y ↦ f (x, y)) ν) ∧
      (∀ y, HasPettisIntegral 𝕜 (fun x ↦ f (x, y)) μ) ∧
      HasPettisIntegral 𝕜 (fun x ↦ pettisIntegral 𝕜 (fun y ↦ f (x, y)) ν) μ ∧
      HasPettisIntegral 𝕜 (fun y ↦ pettisIntegral 𝕜 (fun x ↦ f (x, y)) μ) ν ∧
      pettisIntegral 𝕜 f (μ.prod ν) =
        pettisIntegral 𝕜 (fun x ↦ pettisIntegral 𝕜 (fun y ↦ f (x, y)) ν) μ ∧
      pettisIntegral 𝕜 f (μ.prod ν) =
        pettisIntegral 𝕜 (fun y ↦ pettisIntegral 𝕜 (fun x ↦ f (x, y)) μ) ν := by
  have : SeparatingDual 𝕜 E := separatingDual_of_locallyConvexSpace
  have hprod : HasPettisIntegral 𝕜 f (μ.prod ν) :=
    hf.hasPettisIntegral_of_hasCompactSupport hsupp
  have hright : ∀ x, HasPettisIntegral 𝕜 (fun y ↦ f (x, y)) ν := fun x ↦
    (hf.comp (continuous_const.prodMk continuous_id)).hasPettisIntegral_of_hasCompactSupport
      (hsupp.prod_right x)
  have hleft : ∀ y, HasPettisIntegral 𝕜 (fun x ↦ f (x, y)) μ := fun y ↦
    (hf.comp (continuous_id.prodMk continuous_const)).hasPettisIntegral_of_hasCompactSupport
      (hsupp.prod_left y)
  refine ⟨hprod, hright, hleft,
    hasPettisIntegral_pettisIntegral_right hprod hright,
    hasPettisIntegral_pettisIntegral_left hprod hleft,
    pettisIntegral_prod_eq_right hprod hright,
    pettisIntegral_prod_eq_left hprod hleft⟩

end CompactSupportPettisFubini

end MeasureTheory

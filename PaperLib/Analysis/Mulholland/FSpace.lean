module

public import PaperLib.Analysis.Mulholland.Defs
public import Mathlib.Analysis.LocallyConvex.SeparatingDual
public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.Analysis.Normed.Operator.Extend

import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.RCLike.Extend
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Convex.Gauge.Basic

/-!
# Banach Envelopes, Maximal Banach Subspaces, and HBEP for $F$-Spaces

This file develops the Banach-envelope, maximal-Banach-subspace, duality, and Hahn–Banach
extension infrastructure for topological vector spaces and $F$-spaces over `𝕜 ∈ {ℝ, ℂ}`
(`RCLike 𝕜`), building on `PaperLib.Analysis.Mulholland.Defs`:

1. **Local boundedness and the Hahn–Banach extension property (`HasHBEP`)**:
   Equivalence between `NormedSpace.LocallyBoundedTVS` and existence of a von Neumann bounded
   neighborhood of `0` (`NormedSpace.locallyBoundedTVS_iff_exists_isVonNBounded`), sufficiency of
   `PolynormableSpace 𝕜 X` (`NormedSpace.HasHBEP.of_polynormable`) and `LocallyConvexSpace ℝ X`
   (`NormedSpace.HasHBEP.of_locallyConvexSpace`), invariance under continuous linear equivalences
   and closed subspaces, and separation of points (`NormedSpace.HasHBEP.separatingDual`).
2. **Banach envelope seminorm, continuity, and definiteness**:
   Absorbency (`NormedSpace.absorbent_banachEnvelopeBall`) and balancedness
   (`NormedSpace.balanced_banachEnvelopeBall`), bundling as a continuous `Seminorm 𝕜 X`
   (`NormedSpace.banachEnvelopeSeminorm`, `NormedSpace.continuous_banachEnvelopeSeminorm`), the
   sharp dual bound `NormedSpace.norm_continuousLinearMap_le_sSup_banachEnvelopeGauge`, and norm
   definiteness `NormedSpace.banachEnvelopeGauge_eq_zero_iff` under `[SeparatingDual 𝕜 X]` and
   `Bornology.IsVonNBounded 𝕜 (Metric.closedBall (0 : X) 1)`.
3. **Completion `BanachEnvelope`, dual isomorphism, and universal identification**:
   The type-synonym carrier `NormedSpace.BanachEnvelopePre` with `AddCommGroup`, `Module`,
   `SeminormedAddCommGroup`, `NormedSpace 𝕜`, and conditional `NormedAddCommGroup`; its completion
   `NormedSpace.BanachEnvelope` (a Banach space); the canonical dense map
   `NormedSpace.toBanachEnvelope`; the isometric dual isomorphism
   `NormedSpace.banachEnvelopeDualEquiv`; and the canonical identification theorem
   `NormedSpace.banachEnvelopeEquiv` / `NormedSpace.banachEnvelopeEquivOfBall` (specialized to
   `NormedSpace.banachEnvelopeSelfEquiv` on Banach spaces).
4. **Maximal Banach subspaces**:
   Homogeneous and closed homogeneous subspaces (`NormedSpace.IsHomogeneousSubspace`,
   `NormedSpace.IsBanachSubspace`, `NormedSpace.banachSubspaces`), closure stability
   (`NormedSpace.IsHomogeneousSubspace.topologicalClosure`), induced Banach space structure on
   Banach subspaces, and Zorn existence `NormedSpace.exists_maximal_banachSubspace`.

## Main declarations

* `NormedSpace.locallyBoundedTVS_iff_exists_isVonNBounded`, `NormedSpace.HasHBEP.of_polynormable`,
  `NormedSpace.HasHBEP.of_locallyConvexSpace`, `NormedSpace.HasHBEP.separatingDual`.
* `NormedSpace.absorbent_banachEnvelopeBall`, `NormedSpace.balanced_banachEnvelopeBall`,
  `NormedSpace.banachEnvelopeSeminorm`, `NormedSpace.continuous_banachEnvelopeSeminorm`,
  `NormedSpace.banachEnvelopeGauge_eq_zero_iff`.
* `NormedSpace.BanachEnvelopePre`, `NormedSpace.BanachEnvelope`,
  `NormedSpace.toBanachEnvelopePre`, `NormedSpace.toBanachEnvelope`,
  `NormedSpace.banachEnvelopeDualEquiv`, `NormedSpace.norm_banachEnvelopeDualEquiv`,
  `NormedSpace.banachEnvelopeEquiv`, `NormedSpace.banachEnvelopeEquivOfBall`,
  `NormedSpace.banachEnvelopeSelfEquiv`.
* `NormedSpace.IsHomogeneousSubspace`, `NormedSpace.IsBanachSubspace`,
  `NormedSpace.banachSubspaces`, `NormedSpace.IsHomogeneousSubspace.topologicalClosure`,
  `NormedSpace.IsBanachSubspace.of_range`, `NormedSpace.IsHomogeneousSubspace.maximal_isClosed`,
  `NormedSpace.exists_maximal_banachSubspace`,
  `NormedSpace.exists_fSpace_separatingDual_banachEnvelopeGauge_eq_zero`.
-/

@[expose] public section

open Filter Set Topology
open scoped ComplexOrder ENNReal NNReal Pointwise

namespace NormedSpace

section Helpers

private lemma continuousSMul_real_of_rclike {𝕜 X : Type*} [RCLike 𝕜] [MulAction 𝕜 X] [SMul ℝ X]
    [IsScalarTower ℝ 𝕜 X] [TopologicalSpace X] [ContinuousSMul 𝕜 X] : ContinuousSMul ℝ X :=
  ⟨by
    have hEq : (fun p : ℝ × X ↦ p.1 • p.2) = fun p : ℝ × X ↦ (p.1 : 𝕜) • p.2 := by
      ext p
      rw [RCLike.ofReal_alg, smul_one_smul]
    rw [hEq]
    exact ((continuous_algebraMap ℝ 𝕜).comp continuous_fst).smul continuous_snd⟩

private lemma isTopologicalAddGroup_of_continuousSMul {𝕜 X : Type*} [Ring 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [TopologicalSpace X] [ContinuousAdd X] [ContinuousConstSMul 𝕜 X] :
    IsTopologicalAddGroup X :=
  have _ : ContinuousNeg X := ⟨by
    have hEq : (fun x : X ↦ -x) = fun x : X ↦ (-1 : 𝕜) • x := by
      ext x
      simp
    rw [hEq]
    exact continuous_const_smul (-1 : 𝕜)⟩
  ⟨⟩

private lemma convex_closedBall_rclike (𝕜 : Type*) [RCLike 𝕜] (M : ℝ) :
    Convex 𝕜 (Metric.closedBall (0 : 𝕜) M) := by
  intro x hx y hy a b ha hb hab
  rw [Metric.mem_closedBall, dist_zero_right] at hx hy ⊢
  obtain ⟨ra, hra, rfl⟩ := RCLike.nonneg_iff_exists_ofReal.1 ha
  obtain ⟨rb, hrb, rfl⟩ := RCLike.nonneg_iff_exists_ofReal.1 hb
  have hsum : ra + rb = 1 := by
    have hre := congrArg RCLike.re hab
    simpa using hre
  calc
    ‖(ra : 𝕜) • x + (rb : 𝕜) • y‖ ≤ ‖(ra : 𝕜) • x‖ + ‖(rb : 𝕜) • y‖ := norm_add_le _ _
    _ = ra * ‖x‖ + rb * ‖y‖ := by
      rw [norm_smul, norm_smul, RCLike.norm_ofReal, RCLike.norm_ofReal,
        abs_of_nonneg hra, abs_of_nonneg hrb]
    _ ≤ ra * M + rb * M :=
      add_le_add (mul_le_mul_of_nonneg_left hx hra) (mul_le_mul_of_nonneg_left hy hrb)
    _ = (ra + rb) * M := by ring
    _ = M := by rw [hsum, one_mul]

end Helpers

section LocallyBoundedAndHBEP

/-- If a topological `𝕜`-vector space `X` admits a von Neumann bounded neighborhood `A` of `0`,
then `X` satisfies `LocallyBoundedTVS 𝕜 X`. -/
theorem locallyBoundedTVS_of_isVonNBounded {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [TopologicalSpace X] {A : Set X} (hA0 : A ∈ 𝓝 (0 : X))
    (hAbdd : Bornology.IsVonNBounded 𝕜 A) : LocallyBoundedTVS 𝕜 X := by
  rw [locallyBoundedTVS_iff]
  refine ⟨interior A, interior_mem_nhds.2 hA0, isOpen_interior, ?_⟩
  intro U hU _
  have hAbs : Absorbs 𝕜 U (interior A) := (hAbdd hU).mono_right interior_subset
  rw [absorbs_iff_norm] at hAbs
  obtain ⟨r, hr⟩ := hAbs
  refine ⟨max r 0 + 1, by positivity, fun s hs ↦ ?_⟩
  have hs_pos : 0 < s := lt_of_le_of_lt (by positivity) hs
  have hr_le : r ≤ ‖(s : 𝕜)‖ := by
    rw [RCLike.norm_ofReal, abs_of_pos hs_pos]
    exact (le_max_left r 0).trans (by linarith)
  exact hr (s : 𝕜) hr_le

/-- If the unit closed ball `Metric.closedBall (0 : X) 1` is von Neumann bounded, then `X` is
locally bounded (`LocallyBoundedTVS 𝕜 X`). -/
theorem locallyBoundedTVS_of_isVonNBounded_closedBall {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [PseudoMetricSpace X]
    (hbdd : Bornology.IsVonNBounded 𝕜 (Metric.closedBall (0 : X) 1)) :
    LocallyBoundedTVS 𝕜 X :=
  locallyBoundedTVS_of_isVonNBounded (Metric.closedBall_mem_nhds 0 zero_lt_one) hbdd

/-- Over `𝕜` with continuous scalar multiplication, `LocallyBoundedTVS 𝕜 X` holds if and only if
`X` admits a von Neumann bounded neighborhood of `0`. -/
theorem locallyBoundedTVS_iff_exists_isVonNBounded {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [TopologicalSpace X] [ContinuousSMul 𝕜 X] :
    LocallyBoundedTVS 𝕜 X ↔ ∃ A ∈ 𝓝 (0 : X), Bornology.IsVonNBounded 𝕜 A := by
  refine ⟨?_, fun ⟨A, hA0, hAbdd⟩ ↦ locallyBoundedTVS_of_isVonNBounded hA0 hAbdd⟩
  rintro hloc
  rw [locallyBoundedTVS_iff] at hloc
  obtain ⟨A, hA0, _, hA⟩ := hloc
  refine ⟨A, hA0, fun U hU ↦ ?_⟩
  obtain ⟨W, ⟨hW0, hWopen, hWbal⟩, hWU⟩ :=
    (nhds_basis_open_balanced 𝕜 X).mem_iff.1 hU
  obtain ⟨t, ht, hAt⟩ := hA W hW0 hWopen
  rw [absorbs_iff_norm]
  refine ⟨t + 1, fun c hc ↦ ?_⟩
  have hc_gt : t < ‖c‖ := by linarith
  have hc_pos : 0 < ‖c‖ := ht.trans hc_gt
  have hsub : A ⊆ (‖c‖ : 𝕜) • W := hAt ‖c‖ hc_gt
  have hnorm_eq : ‖(‖c‖ : 𝕜)‖ = ‖c‖ := by
    rw [RCLike.norm_ofReal, abs_of_pos hc_pos]
  rw [hWbal.smul_congr hnorm_eq] at hsub
  exact hsub.trans (Set.smul_set_mono hWU)

/-- Every polynormable topological `𝕜`-vector space has the Hahn–Banach extension property. -/
theorem HasHBEP.of_polynormable (𝕜 X : Type*) [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [TopologicalSpace X] [PolynormableSpace 𝕜 X] : HasHBEP 𝕜 X := by
  intro M _ φ
  exact StrongDual.exists_extension M φ

/-- Every real locally convex topological vector space over `𝕜` (`RCLike 𝕜`) has `HasHBEP 𝕜 X`. -/
theorem HasHBEP.of_locallyConvexSpace (𝕜 X : Type*) [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [Module ℝ X] [IsScalarTower ℝ 𝕜 X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul 𝕜 X] [LocallyConvexSpace ℝ X] : HasHBEP 𝕜 X := by
  have hcsmR : ContinuousSMul ℝ X := continuousSMul_real_of_rclike (𝕜 := 𝕜)
  have hpoly : PolynormableSpace ℝ X := LocallyConvexSpace.toPolynormableSpace
  intro M _ φ
  let M_R : Submodule ℝ X := M.restrictScalars ℝ
  let φ_R : StrongDual ℝ M_R :=
    RCLike.reCLM.comp (φ.restrictScalars ℝ)
  obtain ⟨g, hg⟩ := StrongDual.exists_extension M_R φ_R
  refine ⟨g.extendRCLike, fun x ↦ ?_⟩
  rw [StrongDual.extendRCLike_apply]
  have h1 : g (x : X) = RCLike.re (φ x) := hg x
  have hIx : (RCLike.I : 𝕜) • (x : X) = (((RCLike.I : 𝕜) • x : M) : X) := rfl
  have h2 : g ((RCLike.I : 𝕜) • (x : X)) = RCLike.re (φ ((RCLike.I : 𝕜) • x)) := by
    rw [hIx]
    exact hg ((RCLike.I : 𝕜) • x)
  rw [h1, h2, map_smul, smul_eq_mul]
  obtain hI | hI := RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜)
  · have him : RCLike.im (φ x) = 0 := by
      have hm := RCLike.mul_im_I_ax (φ x)
      rw [hI, RCLike.zero_im, mul_zero] at hm
      exact hm.symm
    have hre : (RCLike.re (φ x) : 𝕜) = φ x := by
      conv_rhs => rw [← RCLike.re_add_im (φ x), him, RCLike.ofReal_zero, zero_mul, add_zero]
    simp [hI, hre]
  · have hre_mul : RCLike.re ((RCLike.I : 𝕜) * φ x) = -RCLike.im (φ x) := by
      simp [RCLike.mul_re, hI]
    rw [hre_mul, RCLike.ofReal_neg, mul_neg, sub_neg_eq_add, mul_comm (RCLike.I : 𝕜),
      RCLike.re_add_im]

/-- The Hahn–Banach extension property is preserved under continuous linear equivalences. -/
theorem HasHBEP.of_continuousLinearEquiv {𝕜 X Y : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [TopologicalSpace X] [AddCommGroup Y] [Module 𝕜 Y] [TopologicalSpace Y]
    (hX : HasHBEP 𝕜 X) (e : X ≃L[𝕜] Y) : HasHBEP 𝕜 Y := by
  intro N hN φ
  let M : Submodule 𝕜 X := N.comap e.toLinearMap
  have hM : IsClosed (M : Set X) := hN.preimage e.continuous
  let eMN : M ≃L[𝕜] N :=
    { toFun := fun x ↦ ⟨e x.1, x.2⟩
      invFun := fun y ↦ ⟨e.symm y.1, by simp [M]⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
      map_add' := fun x₁ x₂ ↦ Subtype.ext (map_add e x₁.1 x₂.1)
      map_smul' := fun c x ↦ Subtype.ext (map_smul e c x.1)
      continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun :=
        (e.symm.continuous.comp continuous_subtype_val).subtype_mk fun y ↦ by simp [M] }
  obtain ⟨ψ, hψ⟩ := hX M hM (φ.comp eMN.toContinuousLinearMap)
  refine ⟨ψ.comp e.symm.toContinuousLinearMap, fun y ↦ ?_⟩
  have hy := hψ (eMN.symm y)
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, eMN.apply_symm_apply] at hy
  exact hy

/-- A closed subspace of a space with `HasHBEP` also satisfies `HasHBEP`. -/
theorem HasHBEP.submodule {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [TopologicalSpace X] (hX : HasHBEP 𝕜 X) (N : Submodule 𝕜 X) (hN : IsClosed (N : Set X)) :
    HasHBEP 𝕜 N := by
  intro M hM φ
  let M' : Submodule 𝕜 X := M.map N.subtype
  have hM'_eq : (M' : Set X) = ((↑) : N → X) '' (M : Set N) := rfl
  have hM'_closed : IsClosed (M' : Set X) := by
    rw [hM'_eq]
    exact hN.isClosedEmbedding_subtypeVal.isClosedMap _ hM
  have hmem (x : M') : (x : X) ∈ N := by
    obtain ⟨y, _, hy⟩ := Submodule.mem_map.1 x.2
    exact hy ▸ y.2
  have hmemM (x : M') : (⟨x.1, hmem x⟩ : N) ∈ M := by
    obtain ⟨y, hyM, hy⟩ := Submodule.mem_map.1 x.2
    convert hyM using 1
    exact Subtype.ext hy.symm
  let eMM' : M' ≃L[𝕜] M :=
    { toFun := fun x ↦ ⟨⟨x.1, hmem x⟩, hmemM x⟩
      invFun := fun y ↦ ⟨(y.1 : X), Submodule.mem_map.2 ⟨y.1, y.2, rfl⟩⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      map_add' := fun _ _ ↦ Subtype.ext (Subtype.ext rfl)
      map_smul' := fun _ _ ↦ Subtype.ext (Subtype.ext rfl)
      continuous_toFun := continuous_subtype_val.subtype_mk _ |>.subtype_mk _
      continuous_invFun :=
        (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  obtain ⟨ψ, hψ⟩ := hX M' hM'_closed (φ.comp eMM'.toContinuousLinearMap)
  refine ⟨ψ.comp N.subtypeL, fun y ↦ ?_⟩
  have hy := hψ (eMM'.symm y)
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    eMM'.apply_symm_apply] at hy
  exact hy

/-- Any Hausdorff topological vector space over `𝕜` satisfying `HasHBEP 𝕜 X` has a separating
continuous dual (`SeparatingDual 𝕜 X`). -/
theorem HasHBEP.separatingDual {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul 𝕜 X] [T2Space X]
    (hX : HasHBEP 𝕜 X) : SeparatingDual 𝕜 X := by
  refine ⟨fun x hx ↦ ?_⟩
  let M : Submodule 𝕜 X := Submodule.span 𝕜 {x}
  have hM_closed : IsClosed (M : Set X) := M.isClosed_of_finiteDimensional
  let e : 𝕜 ≃ₗ[𝕜] M := LinearEquiv.toSpanNonzeroSingleton 𝕜 X x hx
  let φ : M →L[𝕜] 𝕜 := e.symm.toLinearMap.toContinuousLinearMap
  obtain ⟨φ', hφ'⟩ := hX M hM_closed φ
  refine ⟨φ', ?_⟩
  have hxM : x ∈ M := Submodule.subset_span (Set.mem_singleton x)
  have hval : φ ⟨x, hxM⟩ = 1 := by
    change e.symm ⟨x, hxM⟩ = 1
    exact LinearEquiv.coord_self 𝕜 X x hx
  have hEq := hφ' ⟨x, hxM⟩
  rw [hval] at hEq
  intro hzero
  change φ' x = 1 at hEq
  rw [hzero] at hEq
  exact zero_ne_one hEq

end LocallyBoundedAndHBEP

section BanachEnvelopeSeminorm

/-- `banachEnvelopeBall 𝕜 X` is `ℝ`-absorbent whenever scalar multiplication by `𝕜` is
continuous. -/
theorem absorbent_banachEnvelopeBall (𝕜 X : Type*) [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [Module ℝ X] [IsScalarTower ℝ 𝕜 X] [PseudoMetricSpace X] [ContinuousSMul 𝕜 X] :
    Absorbent ℝ (banachEnvelopeBall 𝕜 X) := by
  have hcsmR : ContinuousSMul ℝ X := continuousSMul_real_of_rclike (𝕜 := 𝕜)
  have hAbs : Absorbent ℝ (Metric.closedBall (0 : X) 1) :=
    absorbent_nhds_zero (Metric.closedBall_mem_nhds 0 zero_lt_one)
  refine hAbs.mono ?_
  rw [banachEnvelopeBall_def]
  exact (subset_convexHull 𝕜 _).trans subset_closure

/-- `banachEnvelopeBall 𝕜 X` is `𝕜`-absorbent whenever scalar multiplication by `𝕜` is
continuous. -/
theorem absorbent_banachEnvelopeBall_base (𝕜 X : Type*) [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [PseudoMetricSpace X] [ContinuousSMul 𝕜 X] :
    Absorbent 𝕜 (banachEnvelopeBall 𝕜 X) := by
  have hAbs : Absorbent 𝕜 (Metric.closedBall (0 : X) 1) :=
    absorbent_nhds_zero (Metric.closedBall_mem_nhds 0 zero_lt_one)
  refine hAbs.mono ?_
  rw [banachEnvelopeBall_def]
  exact (subset_convexHull 𝕜 _).trans subset_closure

/-- `banachEnvelopeBall 𝕜 X` is `𝕜`-balanced whenever `Metric.closedBall (0 : X) 1` is
`𝕜`-balanced and constant scalar multiplication is continuous. -/
theorem balanced_banachEnvelopeBall (𝕜 X : Type*) [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [PseudoMetricSpace X] [ContinuousConstSMul 𝕜 X]
    (hbal : Balanced 𝕜 (Metric.closedBall (0 : X) 1)) :
    Balanced 𝕜 (banachEnvelopeBall 𝕜 X) := by
  rw [banachEnvelopeBall_def]
  exact hbal.convexHull.closure

/-- Membership characterization for the unit sublevel of `banachEnvelopeGauge 𝕜 X`. -/
theorem banachEnvelopeGauge_le_one_iff (𝕜 X : Type*) [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [Module ℝ X] [IsScalarTower ℝ 𝕜 X] [PseudoMetricSpace X] [ContinuousAdd X]
    [ContinuousSMul 𝕜 X] {x : X} :
    banachEnvelopeGauge 𝕜 X x ≤ 1 ↔ x ∈ banachEnvelopeBall 𝕜 X := by
  have hcsmR : ContinuousSMul ℝ X := continuousSMul_real_of_rclike (𝕜 := 𝕜)
  have htop : IsTopologicalAddGroup X := isTopologicalAddGroup_of_continuousSMul (𝕜 := 𝕜)
  have hnhds : banachEnvelopeBall 𝕜 X ∈ 𝓝 (0 : X) := by
    refine Filter.mem_of_superset (Metric.closedBall_mem_nhds 0 zero_lt_one) ?_
    rw [banachEnvelopeBall_def]
    exact (subset_convexHull 𝕜 _).trans subset_closure
  rw [banachEnvelopeGauge_def,
    gauge_le_one_iff_mem_closure (convex_banachEnvelopeBall_real 𝕜 X) hnhds,
    (isClosed_banachEnvelopeBall 𝕜 X).closure_eq]

/-- Every element of `Metric.closedBall (0 : X) 1` has Banach envelope gauge at most `1`. -/
theorem banachEnvelopeGauge_le_one_of_mem_closedBall (𝕜 X : Type*) [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [Module ℝ X] [PseudoMetricSpace X] {x : X}
    (hx : x ∈ Metric.closedBall (0 : X) 1) :
    banachEnvelopeGauge 𝕜 X x ≤ 1 := by
  refine banachEnvelopeGauge_le_one_of_mem 𝕜 X ?_
  rw [banachEnvelopeBall_def]
  exact subset_closure (subset_convexHull 𝕜 _ hx)

/-- Subadditivity of `banachEnvelopeGauge 𝕜 X`. -/
theorem banachEnvelopeGauge_add_le (𝕜 X : Type*) [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [Module ℝ X] [IsScalarTower ℝ 𝕜 X] [PseudoMetricSpace X] [ContinuousAdd X]
    [ContinuousSMul 𝕜 X] (x y : X) :
    banachEnvelopeGauge 𝕜 X (x + y) ≤
      banachEnvelopeGauge 𝕜 X x + banachEnvelopeGauge 𝕜 X y := by
  rw [banachEnvelopeGauge_def, banachEnvelopeGauge_def, banachEnvelopeGauge_def]
  exact gauge_add_le (convex_banachEnvelopeBall_real 𝕜 X) (absorbent_banachEnvelopeBall 𝕜 X) x y

/-- Absolute homogeneity of `banachEnvelopeGauge 𝕜 X` when `Metric.closedBall (0 : X) 1` is
`𝕜`-balanced. -/
theorem banachEnvelopeGauge_smul (𝕜 X : Type*) [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [Module ℝ X] [IsScalarTower ℝ 𝕜 X] [PseudoMetricSpace X] [ContinuousConstSMul 𝕜 X]
    (hbal : Balanced 𝕜 (Metric.closedBall (0 : X) 1)) (c : 𝕜) (x : X) :
    banachEnvelopeGauge 𝕜 X (c • x) = ‖c‖ * banachEnvelopeGauge 𝕜 X x := by
  rw [banachEnvelopeGauge_def, banachEnvelopeGauge_def]
  exact gauge_smul (balanced_banachEnvelopeBall 𝕜 X hbal) c x

/-- Symmetry under negation of `banachEnvelopeGauge 𝕜 X` when `Metric.closedBall (0 : X) 1` is
`𝕜`-balanced. -/
theorem banachEnvelopeGauge_neg (𝕜 X : Type*) [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [Module ℝ X] [IsScalarTower ℝ 𝕜 X] [PseudoMetricSpace X] [ContinuousConstSMul 𝕜 X]
    (hbal : Balanced 𝕜 (Metric.closedBall (0 : X) 1)) (x : X) :
    banachEnvelopeGauge 𝕜 X (-x) = banachEnvelopeGauge 𝕜 X x := by
  rw [← neg_one_smul 𝕜 x, banachEnvelopeGauge_smul 𝕜 X hbal (-1) x, norm_neg, norm_one, one_mul]

/-- The Banach envelope gauge bundled as a `Seminorm 𝕜 X`. -/
noncomputable def banachEnvelopeSeminorm (𝕜 X : Type*) [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [Module ℝ X] [IsScalarTower ℝ 𝕜 X] [PseudoMetricSpace X] [ContinuousAdd X]
    [ContinuousSMul 𝕜 X] (hbal : Balanced 𝕜 (Metric.closedBall (0 : X) 1)) :
    Seminorm 𝕜 X :=
  gaugeSeminorm (balanced_banachEnvelopeBall 𝕜 X hbal) (convex_banachEnvelopeBall_real 𝕜 X)
    (absorbent_banachEnvelopeBall 𝕜 X)

/-- Coercion of `banachEnvelopeSeminorm 𝕜 X hbal` to a function equals `banachEnvelopeGauge 𝕜 X`. -/
theorem coe_banachEnvelopeSeminorm (𝕜 X : Type*) [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [Module ℝ X] [IsScalarTower ℝ 𝕜 X] [PseudoMetricSpace X] [ContinuousAdd X]
    [ContinuousSMul 𝕜 X] (hbal : Balanced 𝕜 (Metric.closedBall (0 : X) 1)) :
    ⇑(banachEnvelopeSeminorm 𝕜 X hbal) = banachEnvelopeGauge 𝕜 X :=
  rfl

/-- Evaluation of `banachEnvelopeSeminorm 𝕜 X hbal` equals `banachEnvelopeGauge 𝕜 X`. -/
@[simp]
theorem banachEnvelopeSeminorm_apply (𝕜 X : Type*) [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [Module ℝ X] [IsScalarTower ℝ 𝕜 X] [PseudoMetricSpace X] [ContinuousAdd X]
    [ContinuousSMul 𝕜 X] (hbal : Balanced 𝕜 (Metric.closedBall (0 : X) 1)) (x : X) :
    banachEnvelopeSeminorm 𝕜 X hbal x = banachEnvelopeGauge 𝕜 X x :=
  rfl

/-- Elements of `Metric.closedBall (0 : X) 1` have `banachEnvelopeSeminorm` at most `1`. -/
theorem banachEnvelopeSeminorm_le_one_of_mem_closedBall (𝕜 X : Type*) [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [Module ℝ X] [IsScalarTower ℝ 𝕜 X] [PseudoMetricSpace X] [ContinuousAdd X]
    [ContinuousSMul 𝕜 X] (hbal : Balanced 𝕜 (Metric.closedBall (0 : X) 1)) {x : X}
    (hx : x ∈ Metric.closedBall (0 : X) 1) :
    banachEnvelopeSeminorm 𝕜 X hbal x ≤ 1 :=
  banachEnvelopeGauge_le_one_of_mem_closedBall 𝕜 X hx

/-- Continuity of `banachEnvelopeGauge 𝕜 X` on `X`. -/
@[continuity, fun_prop]
theorem continuous_banachEnvelopeGauge (𝕜 X : Type*) [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [Module ℝ X] [IsScalarTower ℝ 𝕜 X] [PseudoMetricSpace X] [ContinuousAdd X]
    [ContinuousSMul 𝕜 X] : Continuous (banachEnvelopeGauge 𝕜 X) := by
  have hcsmR : ContinuousSMul ℝ X := continuousSMul_real_of_rclike (𝕜 := 𝕜)
  have htop : IsTopologicalAddGroup X := isTopologicalAddGroup_of_continuousSMul (𝕜 := 𝕜)
  have hnhds : banachEnvelopeBall 𝕜 X ∈ 𝓝 (0 : X) := by
    refine Filter.mem_of_superset (Metric.closedBall_mem_nhds 0 zero_lt_one) ?_
    rw [banachEnvelopeBall_def]
    exact (subset_convexHull 𝕜 _).trans subset_closure
  change Continuous (fun x ↦ gauge (banachEnvelopeBall 𝕜 X) x)
  exact continuous_gauge (convex_banachEnvelopeBall_real 𝕜 X) hnhds

/-- Continuity of `banachEnvelopeSeminorm 𝕜 X hbal` on `X`. -/
@[continuity, fun_prop]
theorem continuous_banachEnvelopeSeminorm (𝕜 X : Type*) [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [Module ℝ X] [IsScalarTower ℝ 𝕜 X] [PseudoMetricSpace X] [ContinuousAdd X]
    [ContinuousSMul 𝕜 X] (hbal : Balanced 𝕜 (Metric.closedBall (0 : X) 1)) :
    Continuous (banachEnvelopeSeminorm 𝕜 X hbal) :=
  continuous_banachEnvelopeGauge 𝕜 X

private lemma continuousLinearMap_norm_image_bddAbove {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [PseudoMetricSpace X]
    (hbdd : Bornology.IsVonNBounded 𝕜 (Metric.closedBall (0 : X) 1)) (φ : StrongDual 𝕜 X) :
    BddAbove ((fun y ↦ ‖φ y‖) '' Metric.closedBall (0 : X) 1) := by
  have himg : Bornology.IsVonNBounded 𝕜 (φ '' Metric.closedBall (0 : X) 1) := hbdd.image φ
  obtain ⟨C, hC⟩ := (NormedSpace.image_isVonNBounded_iff 𝕜).1 himg
  refine ⟨C, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact hC y hy

private lemma continuousLinearMap_norm_le_sSup_on_envelopeBall {𝕜 X : Type*} [RCLike 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [PseudoMetricSpace X]
    (hbdd : Bornology.IsVonNBounded 𝕜 (Metric.closedBall (0 : X) 1))
    (φ : StrongDual 𝕜 X) {y : X} (hy : y ∈ banachEnvelopeBall 𝕜 X) :
    ‖φ y‖ ≤ sSup ((fun z ↦ ‖φ z‖) '' Metric.closedBall (0 : X) 1) := by
  set M : ℝ := sSup ((fun z ↦ ‖φ z‖) '' Metric.closedBall (0 : X) 1)
  have hBdd : BddAbove ((fun z ↦ ‖φ z‖) '' Metric.closedBall (0 : X) 1) :=
    continuousLinearMap_norm_image_bddAbove hbdd φ
  have hsub : Metric.closedBall (0 : X) 1 ⊆ φ ⁻¹' Metric.closedBall (0 : 𝕜) M := by
    intro z hz
    rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
    exact le_csSup hBdd ⟨z, hz, rfl⟩
  have hconv : Convex 𝕜 (φ ⁻¹' Metric.closedBall (0 : 𝕜) M) :=
    (convex_closedBall_rclike 𝕜 M).linear_preimage φ.toLinearMap
  have hclosed : IsClosed (φ ⁻¹' Metric.closedBall (0 : 𝕜) M) :=
    Metric.isClosed_closedBall.preimage φ.continuous
  have hEnvSub : banachEnvelopeBall 𝕜 X ⊆ φ ⁻¹' Metric.closedBall (0 : 𝕜) M := by
    rw [banachEnvelopeBall_def]
    exact closure_minimal (convexHull_min hsub hconv) hclosed
  have hy_mem := hEnvSub hy
  rwa [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right] at hy_mem

/-- The supremum of `‖φ ·‖` on `banachEnvelopeBall 𝕜 X` agrees with its supremum on
`Metric.closedBall (0 : X) 1` whenever the unit closed ball is von Neumann bounded. -/
theorem sSup_norm_image_banachEnvelopeBall_eq {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [PseudoMetricSpace X]
    (hbdd : Bornology.IsVonNBounded 𝕜 (Metric.closedBall (0 : X) 1)) (φ : StrongDual 𝕜 X) :
    sSup ((fun y ↦ ‖φ y‖) '' banachEnvelopeBall 𝕜 X) =
      sSup ((fun y ↦ ‖φ y‖) '' Metric.closedBall (0 : X) 1) := by
  apply le_antisymm
  · refine csSup_le ?_ ?_
    · exact ⟨‖φ 0‖, 0, zero_mem_banachEnvelopeBall 𝕜 X, rfl⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact continuousLinearMap_norm_le_sSup_on_envelopeBall hbdd φ hy
  · refine csSup_le ?_ ?_
    · exact ⟨‖φ 0‖, 0, Metric.mem_closedBall_self zero_le_one, rfl⟩
    · rintro _ ⟨y, hy, rfl⟩
      have hBddEnv : BddAbove ((fun z ↦ ‖φ z‖) '' banachEnvelopeBall 𝕜 X) := by
        refine ⟨sSup ((fun z ↦ ‖φ z‖) '' Metric.closedBall (0 : X) 1), ?_⟩
        rintro _ ⟨z, hz, rfl⟩
        exact continuousLinearMap_norm_le_sSup_on_envelopeBall hbdd φ hz
      have hy_env : y ∈ banachEnvelopeBall 𝕜 X := by
        rw [banachEnvelopeBall_def]
        exact subset_closure (subset_convexHull 𝕜 _ hy)
      exact le_csSup hBddEnv ⟨y, hy_env, rfl⟩

/-- Every continuous linear functional `φ : StrongDual 𝕜 X` is dominated by a constant multiple
of `banachEnvelopeGauge 𝕜 X` whenever `Metric.closedBall (0 : X) 1` is von Neumann bounded. -/
theorem norm_continuousLinearMap_le_sSup_banachEnvelopeGauge {𝕜 X : Type*} [RCLike 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [Module ℝ X] [IsScalarTower ℝ 𝕜 X] [PseudoMetricSpace X]
    [ContinuousSMul 𝕜 X] (hbdd : Bornology.IsVonNBounded 𝕜 (Metric.closedBall (0 : X) 1))
    (φ : StrongDual 𝕜 X) (x : X) :
    ‖φ x‖ ≤ sSup ((fun y ↦ ‖φ y‖) '' Metric.closedBall (0 : X) 1) * banachEnvelopeGauge 𝕜 X x := by
  set M : ℝ := sSup ((fun y ↦ ‖φ y‖) '' Metric.closedBall (0 : X) 1)
  have hBdd : BddAbove ((fun y ↦ ‖φ y‖) '' Metric.closedBall (0 : X) 1) :=
    continuousLinearMap_norm_image_bddAbove hbdd φ
  have hM_nonneg : 0 ≤ M := by
    have h0 : 0 ∈ (fun y ↦ ‖φ y‖) '' Metric.closedBall (0 : X) 1 :=
      ⟨0, Metric.mem_closedBall_self zero_le_one, by simp⟩
    exact le_csSup hBdd h0
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  by_cases hM0 : M = 0
  · obtain ⟨r, hr0, -, hr_mem⟩ := exists_lt_of_gauge_lt (absorbent_banachEnvelopeBall 𝕜 X)
      (lt_add_of_pos_right (banachEnvelopeGauge 𝕜 X x) one_pos)
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ hr0.ne'] at hr_mem
    have hbound : ‖φ (r⁻¹ • x)‖ ≤ M :=
      continuousLinearMap_norm_le_sSup_on_envelopeBall hbdd φ hr_mem
    have hscaled : ‖φ (r⁻¹ • x)‖ = r⁻¹ * ‖φ x‖ := by
      rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), map_smul, norm_smul, RCLike.norm_ofReal,
        abs_of_pos (inv_pos.2 hr0)]
    rw [hM0, hscaled] at hbound
    have hφ0 : ‖φ x‖ = 0 := by
      have hle : r⁻¹ * ‖φ x‖ ≤ 0 := hbound
      have hle0 : ‖φ x‖ ≤ 0 := by
        nlinarith [inv_pos.2 hr0]
      exact le_antisymm hle0 (norm_nonneg _)
    rw [hφ0, hM0, zero_mul, zero_add]
    exact hε.le
  · have hM_pos : 0 < M := hM_nonneg.lt_of_ne' hM0
    obtain ⟨r, hr0, hr_lt, hr_mem⟩ := exists_lt_of_gauge_lt (absorbent_banachEnvelopeBall 𝕜 X)
      (lt_add_of_pos_right (banachEnvelopeGauge 𝕜 X x) (div_pos hε hM_pos))
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ hr0.ne'] at hr_mem
    have hbound : ‖φ (r⁻¹ • x)‖ ≤ M :=
      continuousLinearMap_norm_le_sSup_on_envelopeBall hbdd φ hr_mem
    have hscaled : ‖φ (r⁻¹ • x)‖ = r⁻¹ * ‖φ x‖ := by
      rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), map_smul, norm_smul, RCLike.norm_ofReal,
        abs_of_pos (inv_pos.2 hr0)]
    rw [hscaled] at hbound
    have hle_Mr : ‖φ x‖ ≤ M * r := ((inv_mul_le_iff₀ hr0).1 hbound).trans_eq (mul_comm r M)
    have hle_sum : M * r ≤ M * (banachEnvelopeGauge 𝕜 X x + ε / M) :=
      mul_le_mul_of_nonneg_left hr_lt.le hM_nonneg
    calc
      ‖φ x‖ ≤ M * r := hle_Mr
      _ ≤ M * (banachEnvelopeGauge 𝕜 X x + ε / M) := hle_sum
      _ = M * banachEnvelopeGauge 𝕜 X x + ε := by field_simp [hM0]

/-- When `X` has a separating dual and `Metric.closedBall (0 : X) 1` is von Neumann bounded,
`banachEnvelopeGauge 𝕜 X` is positive-definite (`banachEnvelopeGauge 𝕜 X x = 0 ↔ x = 0`). -/
theorem banachEnvelopeGauge_eq_zero_iff {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [Module ℝ X] [IsScalarTower ℝ 𝕜 X] [PseudoMetricSpace X] [ContinuousSMul 𝕜 X]
    [SeparatingDual 𝕜 X] (hbdd : Bornology.IsVonNBounded 𝕜 (Metric.closedBall (0 : X) 1))
    {x : X} : banachEnvelopeGauge 𝕜 X x = 0 ↔ x = 0 := by
  refine ⟨fun hx ↦ SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := 𝕜) fun φ ↦ ?_,
    fun h ↦ by simp [h]⟩
  have hle := norm_continuousLinearMap_le_sSup_banachEnvelopeGauge hbdd φ x
  rw [hx, mul_zero] at hle
  exact norm_le_zero_iff.1 hle

end BanachEnvelopeSeminorm

section BanachEnvelopeCarrier

/-- Type-synonym wrapper carrying the Banach envelope seminorm on `X` without polluting instances on
`X` itself. -/
@[ext]
structure BanachEnvelopePre (𝕜 X : Type*) where
  /-- Wrap a vector of `X` into `BanachEnvelopePre 𝕜 X`. -/
  of (𝕜) ::
  /-- Unwrap a vector of `BanachEnvelopePre 𝕜 X` back to `X`. -/
  toVec : X

namespace BanachEnvelopePre

variable {𝕜 X Y : Type*}

/-- Canonical bijection between `BanachEnvelopePre 𝕜 X` and `X`. -/
@[simps]
protected def equiv : BanachEnvelopePre 𝕜 X ≃ X where
  toFun := toVec
  invFun := of 𝕜
  left_inv _ := rfl
  right_inv _ := rfl

/-- Unwrapping after wrapping is the identity. -/
@[simp]
theorem toVec_of (x : X) : (of 𝕜 x).toVec = x := rfl

/-- Wrapping after unwrapping is the identity. -/
@[simp]
theorem of_toVec (x : BanachEnvelopePre 𝕜 X) : of 𝕜 x.toVec = x := rfl

instance instNontrivial [Nontrivial X] : Nontrivial (BanachEnvelopePre 𝕜 X) :=
  (BanachEnvelopePre.equiv).nontrivial

instance instUnique [Unique X] : Unique (BanachEnvelopePre 𝕜 X) :=
  (BanachEnvelopePre.equiv).unique

instance instAddCommGroup [AddCommGroup X] : AddCommGroup (BanachEnvelopePre 𝕜 X) :=
  (BanachEnvelopePre.equiv).addCommGroup

instance instSMul {S : Type*} [SMul S X] : SMul S (BanachEnvelopePre 𝕜 X) :=
  ⟨fun c x ↦ of 𝕜 (c • x.toVec)⟩

instance instMulAction {S : Type*} [Monoid S] [MulAction S X] :
    MulAction S (BanachEnvelopePre 𝕜 X) where
  one_smul x := by ext; exact one_smul S x.toVec
  mul_smul a b x := by ext; exact mul_smul a b x.toVec

instance instDistribMulAction {S : Type*} [Monoid S] [AddCommGroup X]
    [DistribMulAction S X] : DistribMulAction S (BanachEnvelopePre 𝕜 X) where
  smul_zero a := by ext; exact smul_zero a
  smul_add a x y := by ext; exact smul_add a x.toVec y.toVec

instance instModule {S : Type*} [Semiring S] [AddCommGroup X] [Module S X] :
    Module S (BanachEnvelopePre 𝕜 X) where
  add_smul a b x := by ext; exact add_smul a b x.toVec
  zero_smul x := by ext; exact zero_smul S x.toVec

instance instIsScalarTower {S₁ S₂ : Type*} [SMul S₁ S₂]
    [SMul S₁ X] [SMul S₂ X] [IsScalarTower S₁ S₂ X] :
    IsScalarTower S₁ S₂ (BanachEnvelopePre 𝕜 X) where
  smul_assoc a b x := by ext; exact smul_assoc a b x.toVec

/-- Wrapping commutes with scalar multiplication. -/
@[simp] theorem of_smul {S : Type*} [SMul S X] (c : S) (x : X) :
    of 𝕜 (c • x) = c • of 𝕜 x := rfl

/-- Unwrapping commutes with scalar multiplication. -/
@[simp] theorem toVec_smul {S : Type*} [SMul S X] (c : S)
    (x : BanachEnvelopePre 𝕜 X) : (c • x).toVec = c • x.toVec := rfl

section AlgebraLemmas

variable [AddCommGroup X]

/-- Wrapping `0` yields `0`. -/
@[simp] theorem of_zero : of 𝕜 (0 : X) = 0 := rfl

/-- Unwrapping `0` yields `0`. -/
@[simp] theorem toVec_zero : (0 : BanachEnvelopePre 𝕜 X).toVec = 0 := rfl

/-- Wrapping commutes with addition. -/
@[simp] theorem of_add (x y : X) : of 𝕜 (x + y) = of 𝕜 x + of 𝕜 y := rfl

/-- Unwrapping commutes with addition. -/
@[simp] theorem toVec_add (x y : BanachEnvelopePre 𝕜 X) : (x + y).toVec = x.toVec + y.toVec := rfl

/-- Wrapping commutes with negation. -/
@[simp] theorem of_neg (x : X) : of 𝕜 (-x) = -of 𝕜 x := rfl

/-- Unwrapping commutes with negation. -/
@[simp] theorem toVec_neg (x : BanachEnvelopePre 𝕜 X) : (-x).toVec = -x.toVec := rfl

/-- Wrapping commutes with subtraction. -/
@[simp] theorem of_sub (x y : X) : of 𝕜 (x - y) = of 𝕜 x - of 𝕜 y := rfl

/-- Unwrapping commutes with subtraction. -/
@[simp] theorem toVec_sub (x y : BanachEnvelopePre 𝕜 X) : (x - y).toVec = x.toVec - y.toVec := rfl

/-- `BanachEnvelopePre.toVec` as an `S`-linear equivalence to `X`. -/
@[simps]
protected def linearEquiv (S : Type*) [DivisionRing S] [Module S X] :
    BanachEnvelopePre 𝕜 X ≃ₗ[S] X where
  toFun := toVec
  invFun := of 𝕜
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end AlgebraLemmas

section Seminormed

/-- Norm on `BanachEnvelopePre 𝕜 X` given by `banachEnvelopeGauge 𝕜 X`. -/
noncomputable instance instNorm [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] [Module ℝ X]
    [PseudoMetricSpace X] : Norm (BanachEnvelopePre 𝕜 X) where
  norm x := banachEnvelopeGauge 𝕜 X x.toVec

/-- Distance on `BanachEnvelopePre 𝕜 X` induced by `banachEnvelopeGauge 𝕜 X`. -/
noncomputable instance instDist [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] [Module ℝ X]
    [PseudoMetricSpace X] : Dist (BanachEnvelopePre 𝕜 X) where
  dist x y := banachEnvelopeGauge 𝕜 X (-x.toVec + y.toVec)

/-- Definitional unfolding of the norm on `BanachEnvelopePre 𝕜 X`. -/
theorem norm_def [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] [Module ℝ X] [PseudoMetricSpace X]
    (x : BanachEnvelopePre 𝕜 X) : ‖x‖ = banachEnvelopeGauge 𝕜 X x.toVec :=
  rfl

/-- Norm of a wrapped element `of 𝕜 x` in `BanachEnvelopePre 𝕜 X`. -/
@[simp]
theorem norm_of [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] [Module ℝ X] [PseudoMetricSpace X]
    (x : X) : ‖of 𝕜 x‖ = banachEnvelopeGauge 𝕜 X x :=
  rfl

/-- Definitional unfolding of the distance on `BanachEnvelopePre 𝕜 X`. -/
theorem dist_def [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] [Module ℝ X] [PseudoMetricSpace X]
    (x y : BanachEnvelopePre 𝕜 X) : dist x y = banachEnvelopeGauge 𝕜 X (-x.toVec + y.toVec) :=
  rfl

/-- `BanachEnvelopePre 𝕜 X` is a seminormed abelian group under `banachEnvelopeGauge 𝕜 X`. -/
noncomputable instance instSeminormedAddCommGroup [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [Module ℝ X] [IsScalarTower ℝ 𝕜 X] [PseudoMetricSpace X] [ContinuousAdd X]
    [ContinuousSMul 𝕜 X] [hbal : Fact (Balanced 𝕜 (Metric.closedBall (0 : X) 1))] :
    SeminormedAddCommGroup (BanachEnvelopePre 𝕜 X) where
  dist_eq _ _ := rfl
  dist_self x := by simp [dist_def]
  dist_comm x y := by
    simp only [dist_def]
    have heq : -y.toVec + x.toVec = -(-x.toVec + y.toVec) := by abel
    rw [heq, banachEnvelopeGauge_neg 𝕜 X hbal.out]
  dist_triangle x y z := by
    simp only [dist_def]
    have heq : -x.toVec + z.toVec = (-x.toVec + y.toVec) + (-y.toVec + z.toVec) := by abel
    rw [heq]
    exact banachEnvelopeGauge_add_le 𝕜 X _ _

/-- `BanachEnvelopePre 𝕜 X` is a normed `𝕜`-vector space under `banachEnvelopeGauge 𝕜 X`. -/
noncomputable instance instNormedSpace [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] [Module ℝ X]
    [IsScalarTower ℝ 𝕜 X] [PseudoMetricSpace X] [ContinuousAdd X] [ContinuousSMul 𝕜 X]
    [hbal : Fact (Balanced 𝕜 (Metric.closedBall (0 : X) 1))] :
    NormedSpace 𝕜 (BanachEnvelopePre 𝕜 X) where
  norm_smul_le c x := by
    simp only [norm_def, toVec_smul]
    exact (banachEnvelopeGauge_smul 𝕜 X hbal.out c x.toVec).le

/-- When `X` has a separating dual and bounded unit closed ball, `BanachEnvelopePre 𝕜 X` is a
proper `NormedAddCommGroup` extending `instSeminormedAddCommGroup`. -/
@[instance_reducible]
noncomputable def normedAddCommGroup (𝕜 X : Type*) [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [Module ℝ X] [IsScalarTower ℝ 𝕜 X] [PseudoMetricSpace X] [ContinuousAdd X]
    [ContinuousSMul 𝕜 X] [Fact (Balanced 𝕜 (Metric.closedBall (0 : X) 1))] [SeparatingDual 𝕜 X]
    (hbdd : Bornology.IsVonNBounded 𝕜 (Metric.closedBall (0 : X) 1)) :
    NormedAddCommGroup (BanachEnvelopePre 𝕜 X) :=
  NormedAddCommGroup.ofSeparation fun x hx ↦ by
    ext
    exact (banachEnvelopeGauge_eq_zero_iff hbdd).1 hx

end Seminormed

end BanachEnvelopePre

/-- For any seminormed space `X`, `Metric.closedBall (0 : X) 1` is `𝕜`-balanced. -/
instance fact_balanced_closedBall_of_normed (𝕜 X : Type*) [RCLike 𝕜] [SeminormedAddCommGroup X]
    [NormedSpace 𝕜 X] : Fact (Balanced 𝕜 (Metric.closedBall (0 : X) 1)) :=
  ⟨balanced_closedBall_zero⟩

/-- The *Banach envelope* of `(X, d)`, realized as the Hausdorff completion of
`BanachEnvelopePre 𝕜 X` equipped with the Banach envelope seminorm `banachEnvelopeGauge 𝕜 X`. -/
abbrev BanachEnvelope (𝕜 X : Type*) [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] [Module ℝ X]
    [IsScalarTower ℝ 𝕜 X] [PseudoMetricSpace X] [ContinuousAdd X] [ContinuousSMul 𝕜 X]
    [Fact (Balanced 𝕜 (Metric.closedBall (0 : X) 1))] : Type _ :=
  UniformSpace.Completion (BanachEnvelopePre 𝕜 X)

/-- The canonical continuous linear map `X →L[𝕜] BanachEnvelopePre 𝕜 X`. -/
noncomputable def toBanachEnvelopePre (𝕜 X : Type*) [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [Module ℝ X] [IsScalarTower ℝ 𝕜 X] [PseudoMetricSpace X] [ContinuousAdd X]
    [ContinuousSMul 𝕜 X] [Fact (Balanced 𝕜 (Metric.closedBall (0 : X) 1))] :
    X →L[𝕜] BanachEnvelopePre 𝕜 X where
  toFun := BanachEnvelopePre.of 𝕜
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by
    have htopX : IsTopologicalAddGroup X := isTopologicalAddGroup_of_continuousSMul (𝕜 := 𝕜)
    refine continuous_of_continuousAt_zero
      (AddMonoidHom.mk' (BanachEnvelopePre.of 𝕜) fun _ _ ↦ rfl) ?_
    rw [ContinuousAt, map_zero, Metric.nhds_basis_ball.tendsto_right_iff]
    intro ε hε
    have hcont : ContinuousAt (banachEnvelopeGauge 𝕜 X) 0 :=
      (continuous_banachEnvelopeGauge 𝕜 X).continuousAt
    rw [ContinuousAt, banachEnvelopeGauge_zero] at hcont
    exact Filter.Eventually.mono (hcont (Metric.ball_mem_nhds 0 hε)) fun y hy ↦ by
      rw [Metric.mem_ball, dist_zero_right] at hy
      rw [Metric.mem_ball, dist_zero_right, BanachEnvelopePre.norm_def]
      change banachEnvelopeGauge 𝕜 X y < ε
      simpa [Real.norm_of_nonneg (banachEnvelopeGauge_nonneg 𝕜 X y)] using hy

/-- Evaluation of `toBanachEnvelopePre 𝕜 X` wraps the input into `BanachEnvelopePre 𝕜 X`. -/
theorem toBanachEnvelopePre_apply (𝕜 X : Type*) [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [Module ℝ X] [IsScalarTower ℝ 𝕜 X] [PseudoMetricSpace X] [ContinuousAdd X]
    [ContinuousSMul 𝕜 X] [Fact (Balanced 𝕜 (Metric.closedBall (0 : X) 1))] (x : X) :
    toBanachEnvelopePre 𝕜 X x = BanachEnvelopePre.of 𝕜 x :=
  rfl

/-- Norm of `toBanachEnvelopePre 𝕜 X x` equals `banachEnvelopeGauge 𝕜 X x`. -/
@[simp]
theorem norm_toBanachEnvelopePre (𝕜 X : Type*) [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [Module ℝ X] [IsScalarTower ℝ 𝕜 X] [PseudoMetricSpace X] [ContinuousAdd X]
    [ContinuousSMul 𝕜 X] [Fact (Balanced 𝕜 (Metric.closedBall (0 : X) 1))] (x : X) :
    ‖toBanachEnvelopePre 𝕜 X x‖ = banachEnvelopeGauge 𝕜 X x :=
  rfl

/-- Continuity of `BanachEnvelopePre.of 𝕜 : X → BanachEnvelopePre 𝕜 X`. -/
@[continuity, fun_prop]
theorem continuous_toBanachEnvelopePre (𝕜 X : Type*) [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [Module ℝ X] [IsScalarTower ℝ 𝕜 X] [PseudoMetricSpace X] [ContinuousAdd X]
    [ContinuousSMul 𝕜 X] [Fact (Balanced 𝕜 (Metric.closedBall (0 : X) 1))] :
    Continuous (toBanachEnvelopePre 𝕜 X) :=
  (toBanachEnvelopePre 𝕜 X).continuous

/-- The canonical continuous linear map `X →L[𝕜] BanachEnvelope 𝕜 X`. -/
noncomputable def toBanachEnvelope (𝕜 X : Type*) [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [Module ℝ X] [IsScalarTower ℝ 𝕜 X] [PseudoMetricSpace X] [ContinuousAdd X]
    [ContinuousSMul 𝕜 X] [Fact (Balanced 𝕜 (Metric.closedBall (0 : X) 1))] :
    X →L[𝕜] BanachEnvelope 𝕜 X :=
  UniformSpace.Completion.toComplL.comp (toBanachEnvelopePre 𝕜 X)

/-- Evaluation of `toBanachEnvelope 𝕜 X` sends `x` to the completion class of
`BanachEnvelopePre.of 𝕜 x`. -/
theorem toBanachEnvelope_apply (𝕜 X : Type*) [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [Module ℝ X] [IsScalarTower ℝ 𝕜 X] [PseudoMetricSpace X] [ContinuousAdd X]
    [ContinuousSMul 𝕜 X] [Fact (Balanced 𝕜 (Metric.closedBall (0 : X) 1))] (x : X) :
    toBanachEnvelope 𝕜 X x = (BanachEnvelopePre.of 𝕜 x : BanachEnvelope 𝕜 X) :=
  rfl

/-- Norm of `toBanachEnvelope 𝕜 X x` equals `banachEnvelopeGauge 𝕜 X x`. -/
@[simp]
theorem norm_toBanachEnvelope (𝕜 X : Type*) [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [Module ℝ X] [IsScalarTower ℝ 𝕜 X] [PseudoMetricSpace X] [ContinuousAdd X]
    [ContinuousSMul 𝕜 X] [Fact (Balanced 𝕜 (Metric.closedBall (0 : X) 1))] (x : X) :
    ‖toBanachEnvelope 𝕜 X x‖ = banachEnvelopeGauge 𝕜 X x := by
  rw [toBanachEnvelope_apply, UniformSpace.Completion.norm_coe, BanachEnvelopePre.norm_of]

/-- The image of `X` under `toBanachEnvelope 𝕜 X` is dense in `BanachEnvelope 𝕜 X`. -/
theorem denseRange_toBanachEnvelope (𝕜 X : Type*) [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [Module ℝ X] [IsScalarTower ℝ 𝕜 X] [PseudoMetricSpace X] [ContinuousAdd X]
    [ContinuousSMul 𝕜 X] [Fact (Balanced 𝕜 (Metric.closedBall (0 : X) 1))] :
    DenseRange (toBanachEnvelope 𝕜 X) := by
  have hsurj : Function.Surjective (toBanachEnvelopePre 𝕜 X) := fun y ↦ ⟨y.toVec, rfl⟩
  have hEq : (toBanachEnvelope 𝕜 X : X → BanachEnvelope 𝕜 X) =
      ((↑) : BanachEnvelopePre 𝕜 X → BanachEnvelope 𝕜 X) ∘ toBanachEnvelopePre 𝕜 X := rfl
  rw [hEq]
  exact UniformSpace.Completion.denseRange_coe.comp hsurj.denseRange
    (UniformSpace.Completion.continuous_coe (BanachEnvelopePre 𝕜 X))

/-- When `X` has a separating dual and bounded unit closed ball, `toBanachEnvelope 𝕜 X` is
injective. -/
theorem toBanachEnvelope_injective (𝕜 X : Type*) [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [Module ℝ X] [IsScalarTower ℝ 𝕜 X] [PseudoMetricSpace X] [ContinuousAdd X]
    [ContinuousSMul 𝕜 X] [Fact (Balanced 𝕜 (Metric.closedBall (0 : X) 1))] [SeparatingDual 𝕜 X]
    (hbdd : Bornology.IsVonNBounded 𝕜 (Metric.closedBall (0 : X) 1)) :
    Function.Injective (toBanachEnvelope 𝕜 X) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hnorm : banachEnvelopeGauge 𝕜 X x = 0 := by
    rw [← norm_toBanachEnvelope 𝕜 X x, hx, norm_zero]
  exact (banachEnvelopeGauge_eq_zero_iff hbdd).1 hnorm

/-- **Banach envelope dual isomorphism (Kalton)**: when `Metric.closedBall (0 : X) 1` is von
Neumann bounded and `𝕜`-balanced, restriction along `toBanachEnvelope 𝕜 X` induces a linear
isomorphism `StrongDual 𝕜 X ≃ₗ[𝕜] StrongDual 𝕜 (BanachEnvelope 𝕜 X)` between the continuous
dual of `X` and the continuous dual of its Banach envelope. -/
noncomputable def banachEnvelopeDualEquiv (𝕜 X : Type*) [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [Module ℝ X] [IsScalarTower ℝ 𝕜 X] [PseudoMetricSpace X] [ContinuousAdd X]
    [ContinuousSMul 𝕜 X] [Fact (Balanced 𝕜 (Metric.closedBall (0 : X) 1))]
    (hbdd : Bornology.IsVonNBounded 𝕜 (Metric.closedBall (0 : X) 1)) :
    StrongDual 𝕜 X ≃ₗ[𝕜] StrongDual 𝕜 (BanachEnvelope 𝕜 X) :=
  let res : StrongDual 𝕜 (BanachEnvelope 𝕜 X) →ₗ[𝕜] StrongDual 𝕜 X :=
    { toFun := fun ψ ↦ ψ.comp (toBanachEnvelope 𝕜 X)
      map_add' := fun ψ₁ ψ₂ ↦ by ext x; simp
      map_smul' := fun c ψ ↦ by ext x; simp }
  have hinj : Function.Injective res := by
    intro ψ₁ ψ₂ h
    ext u
    refine (denseRange_toBanachEnvelope 𝕜 X).induction_on u ?_ ?_
    · exact isClosed_eq ψ₁.continuous ψ₂.continuous
    · intro x
      exact DFunLike.congr_fun h x
  have hsurj : Function.Surjective res := by
    intro φ
    set M : ℝ := sSup ((fun y ↦ ‖φ y‖) '' Metric.closedBall (0 : X) 1)
    let φPreLM : BanachEnvelopePre 𝕜 X →ₗ[𝕜] 𝕜 :=
      φ.toLinearMap.comp (BanachEnvelopePre.linearEquiv (𝕜 := 𝕜) 𝕜).toLinearMap
    let φPre : BanachEnvelopePre 𝕜 X →L[𝕜] 𝕜 :=
      φPreLM.mkContinuous M fun y ↦ by
        exact norm_continuousLinearMap_le_sSup_banachEnvelopeGauge hbdd φ y.toVec
    refine ⟨φPre.fromCompletion, ?_⟩
    ext x
    change φPre.fromCompletion (BanachEnvelopePre.of 𝕜 x : BanachEnvelope 𝕜 X) = φ x
    rw [ContinuousLinearMap.fromCompletion_apply_coe]
    rfl
  (LinearEquiv.ofBijective res ⟨hinj, hsurj⟩).symm

/-- Inverse of `banachEnvelopeDualEquiv` is restriction along `toBanachEnvelope 𝕜 X`. -/
@[simp]
theorem banachEnvelopeDualEquiv_symm_apply (𝕜 X : Type*) [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [Module ℝ X] [IsScalarTower ℝ 𝕜 X] [PseudoMetricSpace X] [ContinuousAdd X]
    [ContinuousSMul 𝕜 X] [Fact (Balanced 𝕜 (Metric.closedBall (0 : X) 1))]
    (hbdd : Bornology.IsVonNBounded 𝕜 (Metric.closedBall (0 : X) 1))
    (ψ : StrongDual 𝕜 (BanachEnvelope 𝕜 X)) :
    (banachEnvelopeDualEquiv 𝕜 X hbdd).symm ψ = ψ.comp (toBanachEnvelope 𝕜 X) :=
  rfl

/-- Precomposing the extended dual functional with `toBanachEnvelope 𝕜 X` recovers `φ`. -/
@[simp]
theorem banachEnvelopeDualEquiv_comp_toBanachEnvelope (𝕜 X : Type*) [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [Module ℝ X] [IsScalarTower ℝ 𝕜 X] [PseudoMetricSpace X] [ContinuousAdd X]
    [ContinuousSMul 𝕜 X] [Fact (Balanced 𝕜 (Metric.closedBall (0 : X) 1))]
    (hbdd : Bornology.IsVonNBounded 𝕜 (Metric.closedBall (0 : X) 1)) (φ : StrongDual 𝕜 X) :
    (banachEnvelopeDualEquiv 𝕜 X hbdd φ).comp (toBanachEnvelope 𝕜 X) = φ :=
  (banachEnvelopeDualEquiv 𝕜 X hbdd).symm_apply_apply φ

/-- Pointwise evaluation of the extended dual functional on the image of `toBanachEnvelope 𝕜 X`. -/
@[simp]
theorem banachEnvelopeDualEquiv_apply_toBanachEnvelope (𝕜 X : Type*) [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [Module ℝ X] [IsScalarTower ℝ 𝕜 X] [PseudoMetricSpace X] [ContinuousAdd X]
    [ContinuousSMul 𝕜 X] [Fact (Balanced 𝕜 (Metric.closedBall (0 : X) 1))]
    (hbdd : Bornology.IsVonNBounded 𝕜 (Metric.closedBall (0 : X) 1)) (φ : StrongDual 𝕜 X)
    (x : X) :
    banachEnvelopeDualEquiv 𝕜 X hbdd φ (toBanachEnvelope 𝕜 X x) = φ x :=
  DFunLike.congr_fun (banachEnvelopeDualEquiv_comp_toBanachEnvelope 𝕜 X hbdd φ) x

/-- Exact operator norm formula for the Banach envelope dual isomorphism: the dual norm on
`BanachEnvelope 𝕜 X` equals `sSup {‖φ y‖ | y ∈ Metric.closedBall 0 1}`. -/
theorem norm_banachEnvelopeDualEquiv (𝕜 X : Type*) [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [Module ℝ X] [IsScalarTower ℝ 𝕜 X] [PseudoMetricSpace X] [ContinuousAdd X]
    [ContinuousSMul 𝕜 X] [Fact (Balanced 𝕜 (Metric.closedBall (0 : X) 1))]
    (hbdd : Bornology.IsVonNBounded 𝕜 (Metric.closedBall (0 : X) 1)) (φ : StrongDual 𝕜 X) :
    ‖banachEnvelopeDualEquiv 𝕜 X hbdd φ‖ =
      sSup ((fun y ↦ ‖φ y‖) '' Metric.closedBall (0 : X) 1) := by
  set M : ℝ := sSup ((fun y ↦ ‖φ y‖) '' Metric.closedBall (0 : X) 1)
  set Φ := banachEnvelopeDualEquiv 𝕜 X hbdd φ
  have hBdd : BddAbove ((fun y ↦ ‖φ y‖) '' Metric.closedBall (0 : X) 1) :=
    continuousLinearMap_norm_image_bddAbove hbdd φ
  have hM_nonneg : 0 ≤ M :=
    le_csSup hBdd ⟨0, Metric.mem_closedBall_self zero_le_one, by simp⟩
  apply le_antisymm
  · refine Φ.opNorm_le_bound hM_nonneg fun u ↦ ?_
    refine UniformSpace.Completion.induction_on u ?_ ?_
    · exact isClosed_le (continuous_norm.comp Φ.continuous) (continuous_const.mul continuous_norm)
    · intro y
      have hy : Φ (y : BanachEnvelope 𝕜 X) = φ y.toVec :=
        banachEnvelopeDualEquiv_apply_toBanachEnvelope 𝕜 X hbdd φ y.toVec
      rw [hy, UniformSpace.Completion.norm_coe, BanachEnvelopePre.norm_def]
      exact norm_continuousLinearMap_le_sSup_banachEnvelopeGauge hbdd φ y.toVec
  · refine csSup_le ⟨0, 0, Metric.mem_closedBall_self zero_le_one, by simp⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    calc
      ‖φ y‖ = ‖Φ (toBanachEnvelope 𝕜 X y)‖ := by
        rw [banachEnvelopeDualEquiv_apply_toBanachEnvelope]
      _ ≤ ‖Φ‖ * ‖toBanachEnvelope 𝕜 X y‖ := Φ.le_opNorm _
      _ = ‖Φ‖ * banachEnvelopeGauge 𝕜 X y := by rw [norm_toBanachEnvelope]
      _ ≤ ‖Φ‖ * 1 :=
        mul_le_mul_of_nonneg_left (banachEnvelopeGauge_le_one_of_mem_closedBall 𝕜 X hy)
          (ContinuousLinearMap.opNorm_nonneg _)
      _ = ‖Φ‖ := mul_one _

/-- Operator norm of any functional on `BanachEnvelope 𝕜 X` as the supremum over
`banachEnvelopeBall 𝕜 X`. -/
theorem norm_banachEnvelopeDualEquiv_eq_sSup_ball (𝕜 X : Type*) [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [Module ℝ X] [IsScalarTower ℝ 𝕜 X] [PseudoMetricSpace X] [ContinuousAdd X]
    [ContinuousSMul 𝕜 X] [Fact (Balanced 𝕜 (Metric.closedBall (0 : X) 1))]
    (hbdd : Bornology.IsVonNBounded 𝕜 (Metric.closedBall (0 : X) 1)) (φ : StrongDual 𝕜 X) :
    ‖banachEnvelopeDualEquiv 𝕜 X hbdd φ‖ =
      sSup ((fun y ↦ ‖φ y‖) '' banachEnvelopeBall 𝕜 X) := by
  rw [norm_banachEnvelopeDualEquiv, sSup_norm_image_banachEnvelopeBall_eq hbdd]

/-- Operator norm of `ψ : StrongDual 𝕜 (BanachEnvelope 𝕜 X)` computed on the unit ball of `X`. -/
theorem norm_strongDual_banachEnvelope (𝕜 X : Type*) [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [Module ℝ X] [IsScalarTower ℝ 𝕜 X] [PseudoMetricSpace X] [ContinuousAdd X]
    [ContinuousSMul 𝕜 X] [Fact (Balanced 𝕜 (Metric.closedBall (0 : X) 1))]
    (hbdd : Bornology.IsVonNBounded 𝕜 (Metric.closedBall (0 : X) 1))
    (ψ : StrongDual 𝕜 (BanachEnvelope 𝕜 X)) :
    ‖ψ‖ = sSup ((fun y ↦ ‖ψ (toBanachEnvelope 𝕜 X y)‖) '' Metric.closedBall (0 : X) 1) := by
  have h := norm_banachEnvelopeDualEquiv 𝕜 X hbdd ((banachEnvelopeDualEquiv 𝕜 X hbdd).symm ψ)
  rw [LinearEquiv.apply_symm_apply] at h
  simpa using h

/-- **Universal / canonical Banach envelope identification**: any Banach space `Y` linearly
isomorphic to `X` via `ι : X ≃ₗ[𝕜] Y` matching `banachEnvelopeGauge 𝕜 X` is linearly
isometrically equivalent to `BanachEnvelope 𝕜 X`. -/
noncomputable def banachEnvelopeEquiv {𝕜 X Y : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [Module ℝ X] [IsScalarTower ℝ 𝕜 X] [PseudoMetricSpace X] [ContinuousAdd X]
    [ContinuousSMul 𝕜 X] [Fact (Balanced 𝕜 (Metric.closedBall (0 : X) 1))]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    (ι : X ≃ₗ[𝕜] Y) (hnorm : ∀ x : X, banachEnvelopeGauge 𝕜 X x = ‖ι x‖) :
    BanachEnvelope 𝕜 X ≃ₗᵢ[𝕜] Y :=
  ι.extendOfIsometry (toBanachEnvelope 𝕜 X).toLinearMap LinearMap.id
    (denseRange_toBanachEnvelope 𝕜 X) denseRange_id fun x ↦ by
      simp [hnorm x]

/-- Evaluation of `banachEnvelopeEquiv` on the canonical image `toBanachEnvelope 𝕜 X x` equals
`ι x`. -/
@[simp]
theorem banachEnvelopeEquiv_toBanachEnvelope {𝕜 X Y : Type*} [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [Module ℝ X] [IsScalarTower ℝ 𝕜 X] [PseudoMetricSpace X] [ContinuousAdd X]
    [ContinuousSMul 𝕜 X] [Fact (Balanced 𝕜 (Metric.closedBall (0 : X) 1))]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    (ι : X ≃ₗ[𝕜] Y) (hnorm : ∀ x : X, banachEnvelopeGauge 𝕜 X x = ‖ι x‖) (x : X) :
    banachEnvelopeEquiv ι hnorm (toBanachEnvelope 𝕜 X x) = ι x :=
  LinearEquiv.extendOfIsometry_eq ι (toBanachEnvelope 𝕜 X).toLinearMap LinearMap.id
    (denseRange_toBanachEnvelope 𝕜 X) denseRange_id _ x

/-- Evaluation of the inverse `(banachEnvelopeEquiv ι hnorm).symm` equals
`toBanachEnvelope 𝕜 X (ι.symm y)`. -/
@[simp]
theorem banachEnvelopeEquiv_symm_apply {𝕜 X Y : Type*} [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [Module ℝ X] [IsScalarTower ℝ 𝕜 X] [PseudoMetricSpace X] [ContinuousAdd X]
    [ContinuousSMul 𝕜 X] [Fact (Balanced 𝕜 (Metric.closedBall (0 : X) 1))]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    (ι : X ≃ₗ[𝕜] Y) (hnorm : ∀ x : X, banachEnvelopeGauge 𝕜 X x = ‖ι x‖) (y : Y) :
    (banachEnvelopeEquiv ι hnorm).symm y = toBanachEnvelope 𝕜 X (ι.symm y) :=
  LinearEquiv.extendOfIsometry_symm_eq ι (toBanachEnvelope 𝕜 X).toLinearMap LinearMap.id
    (denseRange_toBanachEnvelope 𝕜 X) denseRange_id _ y

/-- Ball-matching version of `banachEnvelopeEquiv`: if `banachEnvelopeBall 𝕜 X` equals the
preimage under `ι : X ≃ₗ[𝕜] Y` of the closed unit ball in the Banach space `Y`, then
`BanachEnvelope 𝕜 X ≃ₗᵢ[𝕜] Y`. -/
noncomputable def banachEnvelopeEquivOfBall {𝕜 X Y : Type*} [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [Module ℝ X] [IsScalarTower ℝ 𝕜 X] [PseudoMetricSpace X] [ContinuousAdd X]
    [ContinuousSMul 𝕜 X] [Fact (Balanced 𝕜 (Metric.closedBall (0 : X) 1))]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    (ι : X ≃ₗ[𝕜] Y) (hball : banachEnvelopeBall 𝕜 X = ι ⁻¹' Metric.closedBall (0 : Y) 1) :
    BanachEnvelope 𝕜 X ≃ₗᵢ[𝕜] Y :=
  banachEnvelopeEquiv ι fun x ↦ by
    let _ : Module ℝ Y := .restrictScalars ℝ 𝕜 Y
    let _ : IsScalarTower ℝ 𝕜 Y := .restrictScalars ℝ 𝕜 Y
    let instNSR : NormedSpace ℝ Y :=
      { norm_smul_le := fun c y ↦ by
          rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), norm_smul, RCLike.norm_ofReal,
            Real.norm_eq_abs] }
    rw [banachEnvelopeGauge_def, hball]
    have hpre := (ι.toLinearMap.restrictScalars ℝ).gauge_preimage (Metric.closedBall (0 : Y) 1) x
    change gauge ((ι.toLinearMap.restrictScalars ℝ) ⁻¹' Metric.closedBall (0 : Y) 1) x = ‖ι x‖
    rw [hpre]
    change gauge (Metric.closedBall (0 : Y) 1) (ι x) = ‖ι x‖
    rw [@gauge_closedBall Y _ instNSR 1 zero_le_one (ι x), div_one]

/-- Evaluation of `banachEnvelopeEquivOfBall` on `toBanachEnvelope 𝕜 X x` equals `ι x`. -/
@[simp]
theorem banachEnvelopeEquivOfBall_toBanachEnvelope {𝕜 X Y : Type*} [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [Module ℝ X] [IsScalarTower ℝ 𝕜 X] [PseudoMetricSpace X] [ContinuousAdd X]
    [ContinuousSMul 𝕜 X] [Fact (Balanced 𝕜 (Metric.closedBall (0 : X) 1))]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    (ι : X ≃ₗ[𝕜] Y) (hball : banachEnvelopeBall 𝕜 X = ι ⁻¹' Metric.closedBall (0 : Y) 1)
    (x : X) :
    banachEnvelopeEquivOfBall ι hball (toBanachEnvelope 𝕜 X x) = ι x :=
  banachEnvelopeEquiv_toBanachEnvelope ι _ x

/-- Benchmark witness: for a Banach space `X`, `BanachEnvelope 𝕜 X` is linearly isometrically
equivalent to `X` itself. -/
noncomputable def banachEnvelopeSelfEquiv (𝕜 X : Type*) [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X] [Module ℝ X] [IsScalarTower ℝ 𝕜 X] :
    BanachEnvelope 𝕜 X ≃ₗᵢ[𝕜] X :=
  banachEnvelopeEquiv (LinearEquiv.refl 𝕜 X) (banachEnvelopeGauge_of_normed 𝕜 X)

/-- On a normed space `X`, `toBanachEnvelope 𝕜 X` is an isometry, and the dual isomorphism
`banachEnvelopeDualEquiv` preserves the operator norm. -/
noncomputable def banachEnvelopeDualEquivₗᵢ (𝕜 X : Type*) [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [Module ℝ X] [IsScalarTower ℝ 𝕜 X] :
    StrongDual 𝕜 X ≃ₗᵢ[𝕜] StrongDual 𝕜 (BanachEnvelope 𝕜 X) where
  toLinearEquiv := banachEnvelopeDualEquiv 𝕜 X (NormedSpace.isVonNBounded_closedBall 𝕜 X 1)
  norm_map' φ := by
    rw [norm_banachEnvelopeDualEquiv]
    apply le_antisymm
    · refine csSup_le ⟨0, 0, Metric.mem_closedBall_self zero_le_one, by simp⟩ ?_
      rintro _ ⟨y, hy, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hy
      exact (φ.le_opNorm y).trans (mul_le_of_le_one_right (ContinuousLinearMap.opNorm_nonneg _) hy)
    · refine φ.opNorm_le_bound ?_ fun x ↦ ?_
      · exact le_csSup
          (continuousLinearMap_norm_image_bddAbove (NormedSpace.isVonNBounded_closedBall 𝕜 X 1) φ)
          ⟨0, Metric.mem_closedBall_self zero_le_one, by simp⟩
      · have hle := norm_continuousLinearMap_le_sSup_banachEnvelopeGauge
          (NormedSpace.isVonNBounded_closedBall 𝕜 X 1) φ x
        rwa [banachEnvelopeGauge_of_normed] at hle

end BanachEnvelopeCarrier

section MaximalBanachSubspaces

/-- A `𝕜`-subspace `V : Submodule 𝕜 X` is *homogeneous* (`IsHomogeneousSubspace 𝕜 V`) if the
$F$-norm `fNorm` is positively/absolutely `𝕜`-homogeneous on `V`. -/
def IsHomogeneousSubspace (𝕜 : Type*) {X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [Dist X] [Zero X] (V : Submodule 𝕜 X) : Prop :=
  ∀ (c : 𝕜) (x : X), x ∈ V → fNorm (c • x) = ‖c‖ * fNorm x

/-- Definitional unfolding of `NormedSpace.IsHomogeneousSubspace`. -/
theorem isHomogeneousSubspace_def (𝕜 : Type*) {X : Type*} [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [Dist X] [Zero X] (V : Submodule 𝕜 X) :
    IsHomogeneousSubspace 𝕜 V = (∀ (c : 𝕜) (x : X), x ∈ V → fNorm (c • x) = ‖c‖ * fNorm x) :=
  rfl

/-- Equivalence characterization of `NormedSpace.IsHomogeneousSubspace`. -/
@[simp, grind =]
theorem isHomogeneousSubspace_iff (𝕜 : Type*) {X : Type*} [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [Dist X] [Zero X] (V : Submodule 𝕜 X) :
    IsHomogeneousSubspace 𝕜 V ↔ ∀ (c : 𝕜) (x : X), x ∈ V → fNorm (c • x) = ‖c‖ * fNorm x :=
  Iff.rfl

/-- A `𝕜`-subspace `V : Submodule 𝕜 X` is a *Banach subspace* (`IsBanachSubspace 𝕜 V`) if `fNorm`
is `𝕜`-homogeneous on `V` and `V` is closed in `X`. -/
def IsBanachSubspace (𝕜 : Type*) {X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [PseudoMetricSpace X] (V : Submodule 𝕜 X) : Prop :=
  IsHomogeneousSubspace 𝕜 V ∧ IsClosed (V : Set X)

/-- Definitional unfolding of `NormedSpace.IsBanachSubspace`. -/
theorem isBanachSubspace_def (𝕜 : Type*) {X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [PseudoMetricSpace X] (V : Submodule 𝕜 X) :
    IsBanachSubspace 𝕜 V = (IsHomogeneousSubspace 𝕜 V ∧ IsClosed (V : Set X)) :=
  rfl

/-- Equivalence characterization of `NormedSpace.IsBanachSubspace`. -/
@[simp, grind =]
theorem isBanachSubspace_iff (𝕜 : Type*) {X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [PseudoMetricSpace X] (V : Submodule 𝕜 X) :
    IsBanachSubspace 𝕜 V ↔ IsHomogeneousSubspace 𝕜 V ∧ IsClosed (V : Set X) :=
  Iff.rfl

/-- The family of all `𝕜`-subspaces of `X` on which `fNorm` is homogeneous. -/
def banachSubspaces (𝕜 X : Type*) [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] [Dist X] [Zero X] :
    Set (Submodule 𝕜 X) :=
  {V | IsHomogeneousSubspace 𝕜 V}

/-- Membership characterization for `NormedSpace.banachSubspaces`. -/
@[simp]
theorem mem_banachSubspaces_iff {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] [Dist X]
    [Zero X] {V : Submodule 𝕜 X} :
    V ∈ banachSubspaces 𝕜 X ↔ IsHomogeneousSubspace 𝕜 V :=
  Iff.rfl

/-- The trivial subspace `⊥` is always homogeneous on a pseudometric space. -/
theorem IsHomogeneousSubspace.bot (𝕜 X : Type*) [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [PseudoMetricSpace X] : IsHomogeneousSubspace 𝕜 (⊥ : Submodule 𝕜 X) := by
  intro c x hx
  rw [(Submodule.mem_bot 𝕜).1 hx, smul_zero, fNorm_zero, mul_zero]

/-- The trivial subspace `⊥` is a Banach subspace on any metric vector space. -/
theorem IsBanachSubspace.bot (𝕜 X : Type*) [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [MetricSpace X] : IsBanachSubspace 𝕜 (⊥ : Submodule 𝕜 X) :=
  ⟨IsHomogeneousSubspace.bot 𝕜 X, isClosed_singleton⟩

/-- The topological closure of a homogeneous subspace is again homogeneous. -/
theorem IsHomogeneousSubspace.topologicalClosure {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [PseudoMetricSpace X] [ContinuousAdd X] [ContinuousConstSMul 𝕜 X]
    {V : Submodule 𝕜 X} (hV : IsHomogeneousSubspace 𝕜 V) :
    IsHomogeneousSubspace 𝕜 V.topologicalClosure := by
  intro c x hx
  change x ∈ (V.topologicalClosure : Set X) at hx
  rw [Submodule.topologicalClosure_coe] at hx
  have hclosed : IsClosed {y : X | fNorm (c • y) = ‖c‖ * fNorm y} := by
    have hf : Continuous (fNorm : X → ℝ) := continuous_id.dist continuous_const
    exact isClosed_eq (hf.comp (continuous_const_smul c)) (continuous_const.mul hf)
  exact closure_minimal (fun y hy ↦ hV c y hy) hclosed hx

/-- The topological closure of a homogeneous subspace is a Banach subspace. -/
theorem IsBanachSubspace.topologicalClosure {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [PseudoMetricSpace X] [ContinuousAdd X] [ContinuousConstSMul 𝕜 X]
    {V : Submodule 𝕜 X} (hV : IsHomogeneousSubspace 𝕜 V) :
    IsBanachSubspace 𝕜 V.topologicalClosure :=
  ⟨hV.topologicalClosure, V.isClosed_topologicalClosure⟩

/-- Any homogeneous subspace `V` of an $F$-space `X` is a `NormedAddCommGroup` under the
restricted metric and norm `‖x‖ := fNorm (x : X)`. -/
@[instance_reducible]
noncomputable def IsHomogeneousSubspace.normedAddCommGroup {𝕜 X : Type*} [RCLike 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [MetricSpace X] (hX : IsFSpace 𝕜 X)
    {V : Submodule 𝕜 X} (_hV : IsHomogeneousSubspace 𝕜 V) : NormedAddCommGroup V where
  norm x := fNorm (x : X)
  dist_eq x y := by
    change dist (x : X) (y : X) = fNorm ((-x + y : V) : X)
    rw [dist_comm, dist_eq_fNorm_sub hX, Submodule.coe_add, Submodule.coe_neg, sub_eq_neg_add]

/-- Any homogeneous subspace `V` of an $F$-space `X` is a `NormedSpace 𝕜 V` with respect to
`IsHomogeneousSubspace.normedAddCommGroup`. -/
@[instance_reducible]
noncomputable def IsHomogeneousSubspace.normedSpace {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [MetricSpace X] (hX : IsFSpace 𝕜 X) {V : Submodule 𝕜 X}
    (hV : IsHomogeneousSubspace 𝕜 V) :
    @NormedSpace 𝕜 V _ (hV.normedAddCommGroup hX).toSeminormedAddCommGroup :=
  let _ := hV.normedAddCommGroup hX
  { norm_smul_le := fun c x ↦ (hV c x.1 x.2).le }

/-- Any closed subspace of an $F$-space is complete (`CompleteSpace V`). -/
theorem IsBanachSubspace.completeSpace {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [MetricSpace X] (hX : IsFSpace 𝕜 X) {V : Submodule 𝕜 X} (hV : IsBanachSubspace 𝕜 V) :
    CompleteSpace V :=
  have _ : CompleteSpace X := hX.completeSpace
  hV.2.completeSpace_coe

/-- A subspace maximal in `banachSubspaces 𝕜 X` is automatically closed, hence an
`IsBanachSubspace`. -/
theorem IsHomogeneousSubspace.maximal_isClosed {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [PseudoMetricSpace X] [ContinuousAdd X] [ContinuousConstSMul 𝕜 X]
    {V : Submodule 𝕜 X} (hV : IsHomogeneousSubspace 𝕜 V)
    (hmax : ∀ W ∈ banachSubspaces 𝕜 X, V ≤ W → W = V) :
    IsClosed (V : Set X) := by
  have heq : V.topologicalClosure = V :=
    hmax V.topologicalClosure hV.topologicalClosure V.le_topologicalClosure
  rw [← heq]
  exact V.isClosed_topologicalClosure

/-- Maximality among all homogeneous subspaces (`banachSubspaces 𝕜 X`) is equivalent to being a
closed Banach subspace that is maximal among all `IsBanachSubspace`s. -/
theorem maximal_in_banachSubspaces_iff {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [PseudoMetricSpace X] [ContinuousAdd X] [ContinuousConstSMul 𝕜 X] {V : Submodule 𝕜 X} :
    (V ∈ banachSubspaces 𝕜 X ∧ ∀ W ∈ banachSubspaces 𝕜 X, V ≤ W → W = V) ↔
      (IsBanachSubspace 𝕜 V ∧ ∀ W : Submodule 𝕜 X, IsBanachSubspace 𝕜 W → V ≤ W → W = V) := by
  refine ⟨fun ⟨hV, hmax⟩ ↦ ⟨⟨hV, hV.maximal_isClosed hmax⟩, fun W hW hVW ↦ hmax W hW.1 hVW⟩, ?_⟩
  rintro ⟨⟨hV, _⟩, hmax⟩
  refine ⟨hV, fun W hW hVW ↦ ?_⟩
  have hcl : W.topologicalClosure = V :=
    hmax W.topologicalClosure (IsBanachSubspace.topologicalClosure hW)
      (hVW.trans W.le_topologicalClosure)
  exact le_antisymm (hcl ▸ W.le_topologicalClosure) hVW

/-- **Existence of maximal Banach subspaces (Zorn's lemma)**: every homogeneous subspace `V₀` of
an $F$-space `X` (for instance `⊥`, or an isometrically embedded Banach subspace) is contained in
a maximal Banach subspace `V` (`IsBanachSubspace 𝕜 V`, hence complete and closed, and maximal in
`banachSubspaces 𝕜 X`). -/
theorem exists_maximal_banachSubspace {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [PseudoMetricSpace X] [ContinuousAdd X] [ContinuousConstSMul 𝕜 X] {V₀ : Submodule 𝕜 X}
    (hV₀ : IsHomogeneousSubspace 𝕜 V₀) :
    ∃ V : Submodule 𝕜 X, V₀ ≤ V ∧ IsBanachSubspace 𝕜 V ∧
      ∀ W ∈ banachSubspaces 𝕜 X, V ≤ W → W = V := by
  have hchain : ∀ c ⊆ banachSubspaces 𝕜 X, IsChain (· ≤ ·) c →
      ∀ y ∈ c, ∃ ub ∈ banachSubspaces 𝕜 X, ∀ z ∈ c, z ≤ ub := by
    intro c hc hch y hy
    refine ⟨sSup c, ?_, fun z hz ↦ le_sSup hz⟩
    intro a x hx
    rw [Submodule.mem_sSup_of_directed ⟨y, hy⟩ hch.directedOn] at hx
    obtain ⟨W, hWc, hxW⟩ := hx
    exact hc hWc a x hxW
  obtain ⟨V, hV₀V, hmax⟩ := zorn_le_nonempty₀ (banachSubspaces 𝕜 X) hchain V₀ hV₀
  have hV_hom : IsHomogeneousSubspace 𝕜 V := hmax.prop
  have hmax' : ∀ W ∈ banachSubspaces 𝕜 X, V ≤ W → W = V :=
    fun W hW hVW ↦ le_antisymm (hmax.2 hW hVW) hVW
  exact ⟨V, hV₀V, ⟨hV_hom, hV_hom.maximal_isClosed hmax'⟩, hmax'⟩

/-- Any linear map `θ : Y →ₗ[𝕜] X` from a seminormed space `Y` preserving `fNorm (θ y) = ‖y‖`
has a homogeneous range `LinearMap.range θ`. -/
theorem IsHomogeneousSubspace.of_range {𝕜 X Y : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [Dist X] [Zero X] [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y] (θ : Y →ₗ[𝕜] X)
    (hθ : ∀ y : Y, fNorm (θ y) = ‖y‖) :
    IsHomogeneousSubspace 𝕜 (LinearMap.range θ) := by
  rintro c _ ⟨y, rfl⟩
  rw [← map_smul, hθ (c • y), hθ y, norm_smul]

/-- Any linear map `θ : Y →ₗ[𝕜] X` from a Banach space `Y` into an $F$-space `X` satisfying
`fNorm (θ y) = ‖y‖` has a Banach subspace `LinearMap.range θ` (`IsBanachSubspace 𝕜`). -/
theorem IsBanachSubspace.of_range {𝕜 X Y : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [MetricSpace X] (hX : IsFSpace 𝕜 X) [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    [CompleteSpace Y] (θ : Y →ₗ[𝕜] X) (hθ : ∀ y : Y, fNorm (θ y) = ‖y‖) :
    IsBanachSubspace 𝕜 (LinearMap.range θ) := by
  refine ⟨IsHomogeneousSubspace.of_range θ hθ, ?_⟩
  have hiso : Isometry θ := Isometry.of_dist_eq fun y₁ y₂ ↦ by
    rw [dist_eq_fNorm_sub hX, ← map_sub, hθ (y₁ - y₂), dist_eq_norm]
  rw [LinearMap.coe_range]
  exact (hiso.isUniformInducing.isComplete_range).isClosed

/-- Witness: on any normed space `X`, the whole space `⊤` is a Banach subspace (and the unique
maximal Banach subspace). -/
theorem isBanachSubspace_top_of_normed (𝕜 X : Type*) [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] : IsBanachSubspace 𝕜 (⊤ : Submodule 𝕜 X) := by
  refine ⟨fun c x _ ↦ ?_, isClosed_univ⟩
  rw [fNorm_def, fNorm_def, dist_zero_right, dist_zero_right, norm_smul]

/-- Witness: on any normed space `X`, any maximal element of `banachSubspaces 𝕜 X` equals `⊤`. -/
theorem maximal_banachSubspace_eq_top_of_normed {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {V : Submodule 𝕜 X}
    (hmax : ∀ W ∈ banachSubspaces 𝕜 X, V ≤ W → W = V) : V = ⊤ :=
  (hmax ⊤ (isBanachSubspace_top_of_normed 𝕜 X).1 le_top).symm

end MaximalBanachSubspaces

section Witnesses

private structure TruncReal where
  of ::
  val : ℝ

private noncomputable def truncRealEquivFun : TruncReal ≃ ℝ where
  toFun := TruncReal.val
  invFun := TruncReal.of
  left_inv x := by cases x; rfl
  right_inv _ := rfl

private noncomputable instance : AddCommGroup TruncReal :=
  truncRealEquivFun.addCommGroup

private noncomputable instance : Module ℝ TruncReal where
  smul r x := ⟨r * x.val⟩
  one_smul x := by
    change TruncReal.of (1 * x.val) = x
    rw [one_mul]
  mul_smul a b x := by
    change TruncReal.of ((a * b) * x.val) = TruncReal.of (a * (b * x.val))
    rw [mul_assoc]
  smul_zero a := by
    change TruncReal.of (a * 0) = TruncReal.of 0
    rw [mul_zero]
  smul_add a x y := by
    change TruncReal.of (a * (x.val + y.val)) = TruncReal.of (a * x.val + a * y.val)
    rw [mul_add]
  add_smul a b x := by
    change TruncReal.of ((a + b) * x.val) = TruncReal.of (a * x.val + b * x.val)
    rw [add_mul]
  zero_smul x := by
    change TruncReal.of (0 * x.val) = TruncReal.of 0
    rw [zero_mul]

private noncomputable instance : MetricSpace TruncReal where
  dist x y := min |x.val - y.val| (1 / 2)
  dist_self x := by simp
  dist_comm x y := by simp [abs_sub_comm]
  dist_triangle x y z := by
    have htri : |x.val - z.val| ≤ |x.val - y.val| + |y.val - z.val| := abs_sub_le _ _ _
    rcases le_total |x.val - y.val| (1 / 2) with h1 | h1
    · rcases le_total |y.val - z.val| (1 / 2) with h2 | h2
      · rw [min_eq_left h1, min_eq_left h2]
        exact (min_le_left _ _).trans htri
      · rw [min_eq_right h2]
        exact (min_le_right _ _).trans (le_add_of_nonneg_left (le_min (abs_nonneg _) (by norm_num)))
    · rw [min_eq_right h1]
      exact (min_le_right _ _).trans (le_add_of_nonneg_right (le_min (abs_nonneg _) (by norm_num)))
  eq_of_dist_eq_zero {x y} h := by
    rcases min_eq_iff.1 h with ⟨h0, -⟩ | ⟨h0, -⟩
    · exact congrArg TruncReal.of (sub_eq_zero.1 (abs_eq_zero.1 h0))
    · norm_num at h0

private noncomputable def truncRealEquiv : TruncReal ≃ᵤ ℝ where
  toFun := TruncReal.val
  invFun := TruncReal.of
  left_inv x := by cases x; rfl
  right_inv _ := rfl
  uniformContinuous_toFun := by
    rw [Metric.uniformContinuous_iff]
    intro ε hε
    refine ⟨min ε (1 / 2), lt_min hε (by norm_num), fun {x y} hxy ↦ ?_⟩
    rcases lt_min_iff.1 hxy with ⟨hxy1, hxy2⟩
    change min |x.val - y.val| (1 / 2) < ε at hxy1
    change min |x.val - y.val| (1 / 2) < 1 / 2 at hxy2
    change |x.val - y.val| < ε
    rcases min_lt_iff.1 hxy2 with h2 | h2
    · rwa [min_eq_left h2.le] at hxy1
    · exact absurd h2 (lt_irrefl _)
  uniformContinuous_invFun := by
    rw [Metric.uniformContinuous_iff]
    intro ε hε
    refine ⟨ε, hε, fun {x y} hxy ↦ ?_⟩
    exact (min_le_left _ _).trans_lt hxy

/-- Sharpness witness for `banachEnvelopeGauge_eq_zero_iff`: on `ℝ` equipped with the truncated
translation-invariant metric `d(x, y) = min |x - y| (1 / 2)`, all hypotheses of `IsFSpace ℝ`,
`SeparatingDual ℝ`, and `Balanced ℝ (Metric.closedBall 0 1)` hold, yet `Metric.closedBall 0 1` is
not von Neumann bounded and `banachEnvelopeGauge ℝ X (1 : ℝ) = 0`. -/
theorem exists_fSpace_separatingDual_banachEnvelopeGauge_eq_zero :
    ∃ (X : Type) (_ : AddCommGroup X) (_ : Module ℝ X) (_ : MetricSpace X),
      IsFSpace ℝ X ∧ SeparatingDual ℝ X ∧ Balanced ℝ (Metric.closedBall (0 : X) 1) ∧
        ∃ x : X, x ≠ 0 ∧ banachEnvelopeGauge ℝ X x = 0 := by
  have hcomp : CompleteSpace TruncReal := truncRealEquiv.completeSpace_iff.2 inferInstance
  have hcadd : ContinuousAdd TruncReal := by
    refine ⟨?_⟩
    rw [← truncRealEquiv.toHomeomorph.comp_continuous_iff]
    change Continuous fun p : TruncReal × TruncReal ↦ p.1.val + p.2.val
    exact (truncRealEquiv.toHomeomorph.continuous.comp continuous_fst).add
      (truncRealEquiv.toHomeomorph.continuous.comp continuous_snd)
  have hcsm : ContinuousSMul ℝ TruncReal := by
    refine ⟨?_⟩
    rw [← truncRealEquiv.toHomeomorph.comp_continuous_iff]
    change Continuous fun p : ℝ × TruncReal ↦ p.1 * p.2.val
    exact continuous_fst.mul (truncRealEquiv.toHomeomorph.continuous.comp continuous_snd)
  have hdist : ∀ x y a : TruncReal, dist (x + a) (y + a) = dist x y := fun x y a ↦ by
    change min |(x.val + a.val) - (y.val + a.val)| (1 / 2) = min |x.val - y.val| (1 / 2)
    ring_nf
  have hsep : SeparatingDual ℝ TruncReal := ⟨fun x hx ↦ by
    let φ : StrongDual ℝ TruncReal :=
      { toFun := TruncReal.val
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        cont := truncRealEquiv.toHomeomorph.continuous }
    refine ⟨φ, fun h ↦ hx ?_⟩
    cases x
    change TruncReal.of _ = TruncReal.of 0
    exact congrArg TruncReal.of h⟩
  have hball_univ : Metric.closedBall (0 : TruncReal) 1 = Set.univ := by
    ext x
    simp only [Metric.mem_closedBall, Set.mem_univ, iff_true]
    change min |x.val - 0| (1 / 2) ≤ 1
    exact (min_le_right _ _).trans (by norm_num)
  have hbal : Balanced ℝ (Metric.closedBall (0 : TruncReal) 1) := by
    rw [hball_univ]
    exact balanced_univ
  refine ⟨TruncReal, inferInstance, inferInstance, inferInstance,
    ⟨hcadd, hcsm, hdist, hcomp⟩, hsep, hbal, TruncReal.of 1, ?_, ?_⟩
  · intro h
    exact one_ne_zero (congrArg TruncReal.val h)
  · rw [banachEnvelopeGauge_def, banachEnvelopeBall_def, hball_univ, convexHull_univ, closure_univ]
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (gauge_nonneg _)
    have hle : gauge (Set.univ : Set TruncReal) (TruncReal.of 1) ≤ ε :=
      gauge_le_of_mem hε.le (by rw [Set.smul_set_univ₀ hε.ne']; exact Set.mem_univ _)
    linarith

end Witnesses

end NormedSpace

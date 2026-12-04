module

public import PaperLib.Analysis.Fourier.CosineSeries
public import PaperLib.Analysis.IntegralOperator.HilleTamarkinCompact
public import PaperLib.Analysis.PDE.McKeanVlasov.Basic
public import PaperLib.Analysis.PDE.McKeanVlasov.Frechet

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.RegularityCompacts

/-!
# Even Hilbert Subspace and Linearized Operator for Periodic McKean–Vlasov

This module establishes the regularity bootstrap for $L^2$ consistency fixed points, the
reflection-invariant even Hilbert subspace $L^2_{\mathrm{even}}(\mathrm{AddCircle}\ L)$ with its
complete orthonormal cosine basis and orthogonal projection, and Hilbert–Schmidt compactness and
self-adjointness of the linearized McKean–Vlasov operator.

## Main declarations

* **$L^2$ fixed-point regularity bootstrap**:
  `PaperLib.McKeanVlasov.consistencyMap_eq_contDiff`.
* **Closed even Hilbert subspace and complete orthonormal cosine basis**:
  `PaperLib.McKeanVlasov.torusReflectCLM`, `PaperLib.McKeanVlasov.norm_torusReflectCLM_le`,
  `PaperLib.McKeanVlasov.torusReflectCLM_ae_eq`,
  `PaperLib.McKeanVlasov.torusReflectCLM_torusReflectCLM`,
  `PaperLib.McKeanVlasov.isSelfAdjoint_torusReflectCLM`, `PaperLib.McKeanVlasov.evenL2Submodule`,
  `PaperLib.McKeanVlasov.evenL2Submodule_def`, `PaperLib.McKeanVlasov.isClosed_evenL2Submodule`,
  `PaperLib.McKeanVlasov.instCompleteSpaceEvenL2Submodule`,
  `PaperLib.McKeanVlasov.mem_evenL2Submodule_iff`,
  `PaperLib.McKeanVlasov.homogeneousL2_mem_evenL2Submodule`,
  `PaperLib.McKeanVlasov.torusCosModeL2_mem_evenL2Submodule`,
  `PaperLib.McKeanVlasov.consistencyL2Map_mem_evenL2Submodule`,
  `PaperLib.McKeanVlasov.consistencyFDerivCLM_homogeneous_mem_evenL2Submodule`,
  `PaperLib.McKeanVlasov.evenCosBasis`, `PaperLib.McKeanVlasov.evenCosBasis_apply`,
  `PaperLib.McKeanVlasov.repr_evenCosBasis_apply`,
  `PaperLib.McKeanVlasov.tendsto_cosFourierCoeff_zero`,
  `PaperLib.McKeanVlasov.evenProjCLM`, `PaperLib.McKeanVlasov.evenProjCLM_coe`.
* **Compactness and self-adjointness of the linearized operator**:
  `PaperLib.McKeanVlasov.linearizedEvenCLM`, `PaperLib.McKeanVlasov.linearizedEvenCLM_def`,
  `PaperLib.McKeanVlasov.consistencyFDerivCLM_homogeneous_even_eq`,
  `PaperLib.McKeanVlasov.linearizedEvenCLM_torusCosMode_zero`,
  `PaperLib.McKeanVlasov.linearizedEvenCLM_torusCosMode_succ`,
  `PaperLib.McKeanVlasov.isCompactOperator_linearizedEvenCLM`,
  `PaperLib.McKeanVlasov.isSelfAdjoint_linearizedEvenCLM`.
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory MeasureTheory.Measure Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace

namespace PaperLib.McKeanVlasov

private lemma integrable_torus_continuous {L : ℝ} [Fact (0 < L)] (f : AddCircle L → ℝ)
    (hf : Continuous f) : Integrable f volume :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private lemma periodicConv_ae_congr' {L : ℝ} [Fact (0 < L)] {W₁ W₂ u₁ u₂ : AddCircle L → ℝ}
    (hW : W₁ =ᵐ[volume] W₂) (hu : u₁ =ᵐ[volume] u₂) (x : AddCircle L) :
    periodicConv L W₁ u₁ x = periodicConv L W₂ u₂ x := by
  rw [periodicConv_def, periodicConv_def]
  refine integral_congr_ae ?_
  have hW_sub : (fun y : AddCircle L ↦ W₁ (x - y)) =ᵐ[volume] fun y ↦ W₂ (x - y) :=
    (measurePreserving_sub_left volume x).quasiMeasurePreserving.ae_eq_comp hW
  filter_upwards [hW_sub, hu] with y hyW hyu
  rw [hyW, hyu]

/-! ### 1. Regularity Bootstrap for `L²` Consistency Fixed Points -/

section RegularityBootstrap

/-- Regularity bootstrap for `L²(AddCircle L)` fixed points of `consistencyL2Map`: whenever
`W` has a `C^k` representative `W₀` (`2 ≤ k`) and `consistencyL2Map L σ W (κ, u) = u`, the
canonical continuous representative `u₀ := consistencyMap L σ κ W u` agrees with `u` almost
everywhere, is `C^k` smooth, strictly positive, unit-mass, and solves the classical stationary
McKean–Vlasov PDE everywhere on `AddCircle L`. -/
theorem consistencyMap_eq_contDiff (L σ κ : ℝ) [Fact (0 < L)] (hσ : 0 < σ)
    (W u : Lp ℝ 2 (volume : Measure (AddCircle L))) {W₀ : AddCircle L → ℝ}
    (hW : (W : AddCircle L → ℝ) =ᵐ[volume] W₀) {k : ℕ∞} (hk : 2 ≤ k)
    (hW₀ : ContDiff ℝ k (torusLift L W₀)) (hfix : consistencyL2Map L σ W (κ, u) = u) :
    let u₀ := consistencyMap L σ κ W u
    (u : AddCircle L → ℝ) =ᵐ[volume] u₀ ∧
      ContDiff ℝ k (torusLift L u₀) ∧
      (∀ x : AddCircle L, 0 < u₀ x) ∧
      (∫ x : AddCircle L, u₀ x = 1) ∧
      IsStationaryMcKeanVlasov L σ κ W₀ u₀ := by
  intro u₀
  have hu_ae : (u : AddCircle L → ℝ) =ᵐ[volume] u₀ := by
    have h1 : (u : AddCircle L → ℝ) = (consistencyL2Map L σ W (κ, u) : AddCircle L → ℝ) := by
      rw [hfix]
    rw [h1]
    exact consistencyL2Map_ae_eq L σ W κ u
  have hconv_eq : periodicConv L W u = periodicConv L u W₀ := by
    ext x
    rw [periodicConv_ae_congr' hW EventuallyEq.rfl x, periodicConv_comm]
  have hu_int : Integrable (u : AddCircle L → ℝ) := (Lp.memLp u).integrable one_le_two
  have hconv_cd : ContDiff ℝ k (torusLift L (periodicConv L W u)) := by
    rw [hconv_eq]
    exact contDiff_torusLift_periodicConv hu_int hW₀
  have hu₀_cd : ContDiff ℝ k (torusLift L u₀) := by
    have hexp : ContDiff ℝ k
        (fun x : ℝ ↦ Real.exp (-σ⁻¹ * κ * torusLift L (periodicConv L W u) x)) :=
      Real.contDiff_exp.comp (contDiff_const.mul hconv_cd)
    have heq : torusLift L u₀ =
        fun x : ℝ ↦ Real.exp (-σ⁻¹ * κ * torusLift L (periodicConv L W u) x) /
          partitionFun L σ κ W u := by
      ext x
      exact consistencyMap_def L σ κ W u (x : AddCircle L)
    rw [heq]
    exact hexp.div_const (partitionFun L σ κ W u)
  have hu₀_cont : Continuous u₀ := continuous_iff_continuous_torusLift.mpr hu₀_cd.continuous
  have hW₀_int : Integrable W₀ :=
    integrable_torus_continuous W₀ (continuous_iff_continuous_torusLift.mpr hW₀.continuous)
  have hu₀_eq_W₀ : u₀ = consistencyMap L σ κ W₀ u₀ := by
    have hconv_W₀ : periodicConv L W u = periodicConv L W₀ u₀ :=
      funext fun x ↦ periodicConv_ae_congr' hW hu_ae x
    have hZ_eq : partitionFun L σ κ W u = partitionFun L σ κ W₀ u₀ := by
      rw [partitionFun_def, partitionFun_def, hconv_W₀]
    ext x
    dsimp only [u₀]
    rw [consistencyMap_def, consistencyMap_def, hconv_W₀, hZ_eq]
  have hu₀_pos : ∀ x : AddCircle L, 0 < u₀ x := fun x ↦ by
    rw [hu₀_eq_W₀]
    exact consistencyMap_pos σ κ hW₀_int hu₀_cont x
  have hu₀_mass : ∫ x : AddCircle L, u₀ x = 1 := by
    rw [hu₀_eq_W₀]
    exact integral_consistencyMap_eq_one σ κ hW₀_int hu₀_cont
  have hu₀_c2 : ContDiff ℝ 2 (torusLift L u₀) := hu₀_cd.of_le (WithTop.coe_le_coe.mpr hk)
  have hpde : IsStationaryMcKeanVlasov L σ κ W₀ u₀ :=
    (isStationaryMcKeanVlasov_iff_consistencyMap_eq hσ hW₀_int hu₀_c2 hu₀_pos hu₀_mass).mpr
      hu₀_eq_W₀.symm
  exact ⟨hu_ae, hu₀_cd, hu₀_pos, hu₀_mass, hpde⟩

end RegularityBootstrap

/-! ### 2. Closed Even Hilbert Subspace and Complete Orthonormal Cosine Basis -/

section EvenHilbertSubspace

/-- Reflection operator `(R u)(x) = u(-x)` on `L²(AddCircle L)`. -/
def torusReflectCLM (L : ℝ) [Fact (0 < L)] :
    Lp ℝ 2 (volume : Measure (AddCircle L)) →L[ℝ] Lp ℝ 2 (volume : Measure (AddCircle L)) :=
  let toLM :
      Lp ℝ 2 (volume : Measure (AddCircle L)) →ₗ[ℝ] Lp ℝ 2 (volume : Measure (AddCircle L)) :=
    { toFun := Lp.compMeasurePreserving (fun x : AddCircle L ↦ 0 - x)
        (measurePreserving_sub_left volume 0)
      map_add' := map_add _
      map_smul' := fun c u ↦ by
        refine Lp.ext ?_
        have hmp := measurePreserving_sub_left (volume : Measure (AddCircle L)) 0
        have h1 := Lp.coeFn_compMeasurePreserving (c • u) hmp
        have h2 := Lp.coeFn_smul c
          (Lp.compMeasurePreserving (fun x : AddCircle L ↦ 0 - x) hmp u)
        have h3 := hmp.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_smul c u)
        have h4 := Lp.coeFn_compMeasurePreserving u hmp
        filter_upwards [h1, h2, h3, h4] with x hx1 hx2 hx3 hx4
        simp only [Function.comp_apply, RingHom.id_apply, Pi.smul_apply, smul_eq_mul] at *
        rw [hx1, hx2, hx3, hx4] }
  LinearMap.mkContinuous toLM 1 fun u ↦ by
    rw [one_mul]
    exact (Lp.norm_compMeasurePreserving u (measurePreserving_sub_left volume 0)).le

/-- Nonexpansiveness of the torus reflection operator `torusReflectCLM L`. -/
theorem norm_torusReflectCLM_le (L : ℝ) [Fact (0 < L)]
    (u : Lp ℝ 2 (volume : Measure (AddCircle L))) :
    ‖torusReflectCLM L u‖ ≤ ‖u‖ :=
  (Lp.norm_compMeasurePreserving u (measurePreserving_sub_left volume 0)).le

/-- Almost-everywhere formula
`(torusReflectCLM L u : AddCircle L → ℝ) =ᵐ[volume] fun x ↦ u (-x)`. -/
theorem torusReflectCLM_ae_eq (L : ℝ) [Fact (0 < L)]
    (u : Lp ℝ 2 (volume : Measure (AddCircle L))) :
    (torusReflectCLM L u : AddCircle L → ℝ) =ᵐ[volume] fun x ↦ (u : AddCircle L → ℝ) (-x) := by
  have h : (torusReflectCLM L u : AddCircle L → ℝ) =ᵐ[volume]
      (u : AddCircle L → ℝ) ∘ (fun x : AddCircle L ↦ 0 - x) :=
    Lp.coeFn_compMeasurePreserving u
      (measurePreserving_sub_left (volume : Measure (AddCircle L)) 0)
  filter_upwards [h] with x hx
  exact hx.trans (by simp)

/-- `torusReflectCLM L` is an involution on `L²(AddCircle L)`. -/
theorem torusReflectCLM_torusReflectCLM (L : ℝ) [Fact (0 < L)]
    (u : Lp ℝ 2 (volume : Measure (AddCircle L))) :
    torusReflectCLM L (torusReflectCLM L u) = u := by
  refine Lp.ext ?_
  have h1 := torusReflectCLM_ae_eq L (torusReflectCLM L u)
  have h2 := (measurePreserving_sub_left (volume : Measure (AddCircle L))
    0).quasiMeasurePreserving.ae_eq_comp (torusReflectCLM_ae_eq L u)
  filter_upwards [h1, h2] with x hx1 hx2
  simp only [Function.comp_apply, zero_sub] at hx2
  rw [hx1, hx2, neg_neg]

/-- `torusReflectCLM L` is self-adjoint on `L²(AddCircle L)`. -/
theorem isSelfAdjoint_torusReflectCLM (L : ℝ) [Fact (0 < L)] :
    IsSelfAdjoint (torusReflectCLM L) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  change ⟪torusReflectCLM L u, v⟫_ℝ = ⟪u, torusReflectCLM L v⟫_ℝ
  have hLHS : ⟪torusReflectCLM L u, v⟫_ℝ =
      ∫ x : AddCircle L, (u : AddCircle L → ℝ) (-x) * (v : AddCircle L → ℝ) x := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [torusReflectCLM_ae_eq L u] with x hx
    simp only [RCLike.inner_apply, conj_trivial]
    rw [hx, mul_comm]
  have hRHS : ⟪u, torusReflectCLM L v⟫_ℝ =
      ∫ x : AddCircle L, (u : AddCircle L → ℝ) x * (v : AddCircle L → ℝ) (-x) := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [torusReflectCLM_ae_eq L v] with x hx
    simp only [RCLike.inner_apply, conj_trivial]
    rw [hx, mul_comm]
  rw [hLHS, hRHS, ← integral_sub_left_eq_self
    (fun x : AddCircle L ↦ (u : AddCircle L → ℝ) (-x) * (v : AddCircle L → ℝ) x) volume 0]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [zero_sub, neg_neg]

/-- Closed Hilbert subspace `L²_even(AddCircle L) = ker(R - I)` of reflection-invariant
functions in `L²(AddCircle L)`. -/
@[expose]
def evenL2Submodule (L : ℝ) [Fact (0 < L)] :
    Submodule ℝ (Lp ℝ 2 (volume : Measure (AddCircle L))) :=
  LinearMap.ker
    (torusReflectCLM L -
      ContinuousLinearMap.id ℝ (Lp ℝ 2 (volume : Measure (AddCircle L)))).toLinearMap

/-- Definitional unfolding of `evenL2Submodule`. -/
theorem evenL2Submodule_def (L : ℝ) [Fact (0 < L)] :
    evenL2Submodule L =
      LinearMap.ker
        (torusReflectCLM L -
          ContinuousLinearMap.id ℝ (Lp ℝ 2 (volume : Measure (AddCircle L)))).toLinearMap :=
  rfl

/-- `evenL2Submodule L` is a closed linear subspace of `L²(AddCircle L)`. -/
theorem isClosed_evenL2Submodule (L : ℝ) [Fact (0 < L)] :
    IsClosed (evenL2Submodule L : Set (Lp ℝ 2 (volume : Measure (AddCircle L)))) :=
  ContinuousLinearMap.isClosed_ker
    (torusReflectCLM L - ContinuousLinearMap.id ℝ (Lp ℝ 2 (volume : Measure (AddCircle L))))

instance instCompleteSpaceEvenL2Submodule (L : ℝ) [Fact (0 < L)] :
    CompleteSpace (evenL2Submodule L) :=
  (isClosed_evenL2Submodule L).completeSpace_coe

private lemma mem_evenL2Submodule_iff_reflect (L : ℝ) [Fact (0 < L)]
    (u : Lp ℝ 2 (volume : Measure (AddCircle L))) :
    u ∈ evenL2Submodule L ↔ torusReflectCLM L u = u := by
  rw [evenL2Submodule_def, LinearMap.mem_ker]
  change (torusReflectCLM L -
      ContinuousLinearMap.id ℝ (Lp ℝ 2 (volume : Measure (AddCircle L)))) u = 0 ↔
    torusReflectCLM L u = u
  rw [_root_.sub_apply, ContinuousLinearMap.id_apply, sub_eq_zero]

/-- Membership characterization of `evenL2Submodule L`: `u ∈ evenL2Submodule L` iff
`u(-x) = u(x)` for almost every `x : AddCircle L`. -/
theorem mem_evenL2Submodule_iff (L : ℝ) [Fact (0 < L)]
    (u : Lp ℝ 2 (volume : Measure (AddCircle L))) :
    u ∈ evenL2Submodule L ↔
      ∀ᵐ x : AddCircle L, (u : AddCircle L → ℝ) (-x) = (u : AddCircle L → ℝ) x := by
  rw [mem_evenL2Submodule_iff_reflect, Lp.ext_iff]
  constructor
  · intro h
    filter_upwards [torusReflectCLM_ae_eq L u, h] with x hx1 hx2
    rw [← hx1, hx2]
  · intro h
    filter_upwards [torusReflectCLM_ae_eq L u, h] with x hx1 hx2
    rw [hx1, hx2]

private lemma ae_comp_neg_addCircle {L : ℝ} [Fact (0 < L)] {f g : AddCircle L → ℝ}
    (h : f =ᵐ[volume] g) : (fun x : AddCircle L ↦ f (-x)) =ᵐ[volume] fun x ↦ g (-x) := by
  have h1 := (measurePreserving_sub_left (volume : Measure (AddCircle L))
    0).quasiMeasurePreserving.ae_eq_comp h
  filter_upwards [h1] with x hx
  simpa only [Function.comp_apply, zero_sub] using hx

/-- The uniform density `homogeneousL2 L` lies in `evenL2Submodule L`. -/
theorem homogeneousL2_mem_evenL2Submodule (L : ℝ) [Fact (0 < L)] :
    homogeneousL2 L ∈ evenL2Submodule L := by
  rw [mem_evenL2Submodule_iff]
  filter_upwards [homogeneousL2_ae_eq L, ae_comp_neg_addCircle (homogeneousL2_ae_eq L)] with
    x hx1 hx2
  rw [hx1, hx2]

/-- Every orthonormal cosine mode `torusCosModeL2 L k` lies in `evenL2Submodule L`. -/
theorem torusCosModeL2_mem_evenL2Submodule (L : ℝ) [Fact (0 < L)] (k : ℕ) :
    torusCosModeL2 L k ∈ evenL2Submodule L := by
  rw [mem_evenL2Submodule_iff]
  filter_upwards [torusCosModeL2_ae_eq L k, ae_comp_neg_addCircle (torusCosModeL2_ae_eq L k)] with
    x hx1 hx2
  rw [hx1, hx2, torusCosMode_neg]

private lemma periodicConv_even_of_even_ae {L : ℝ} [Fact (0 < L)] {W u : AddCircle L → ℝ}
    (hW : ∀ᵐ y : AddCircle L, W (-y) = W y) (hu : ∀ᵐ y : AddCircle L, u (-y) = u y)
    (x : AddCircle L) :
    periodicConv L W u (-x) = periodicConv L W u x := by
  rw [periodicConv_def, periodicConv_def,
    ← integral_sub_left_eq_self (fun y : AddCircle L ↦ W (-x - y) * u y) volume 0]
  refine integral_congr_ae ?_
  have hW' : (fun y : AddCircle L ↦ W (-y)) =ᵐ[volume] W := hW
  have hW_sub := (measurePreserving_sub_left volume x).quasiMeasurePreserving.ae_eq_comp hW'
  filter_upwards [hW_sub, hu] with y hyW hyu
  have h1 : W (-(x - y)) = W (x - y) := hyW
  rw [zero_sub, show -x - -y = -(x - y) by abel, h1, hyu]

/-- Invariance of `evenL2Submodule L` under `consistencyL2Map L σ W` whenever
`W ∈ evenL2Submodule L`. -/
theorem consistencyL2Map_mem_evenL2Submodule (L σ κ : ℝ) [Fact (0 < L)]
    {W u : Lp ℝ 2 (volume : Measure (AddCircle L))}
    (hW : W ∈ evenL2Submodule L) (hu : u ∈ evenL2Submodule L) :
    consistencyL2Map L σ W (κ, u) ∈ evenL2Submodule L := by
  rw [mem_evenL2Submodule_iff] at hW hu ⊢
  have hconv_even := periodicConv_even_of_even_ae hW hu
  have h1 := consistencyL2Map_ae_eq L σ W κ u
  filter_upwards [h1, ae_comp_neg_addCircle h1] with x hx1 hx2
  rw [hx1, hx2, consistencyMap_def, consistencyMap_def, hconv_even x]

/-- Invariance of `evenL2Submodule L` under the linearized consistency operator
`consistencyFDerivCLM L σ κ W (homogeneousL2 L)` whenever `W ∈ evenL2Submodule L`. -/
theorem consistencyFDerivCLM_homogeneous_mem_evenL2Submodule (L σ κ : ℝ) [Fact (0 < L)]
    {W φ : Lp ℝ 2 (volume : Measure (AddCircle L))}
    (hW : W ∈ evenL2Submodule L) (hφ : φ ∈ evenL2Submodule L) :
    consistencyFDerivCLM L σ κ W (homogeneousL2 L) φ ∈ evenL2Submodule L := by
  rw [mem_evenL2Submodule_iff] at hW hφ ⊢
  have hconv_even := periodicConv_even_of_even_ae hW hφ
  have h1 := consistencyFDerivCLM_homogeneous_apply L σ κ W φ
  filter_upwards [h1, ae_comp_neg_addCircle h1] with x hx1 hx2
  rw [hx1, hx2, hconv_even x]

/-- Complete orthonormal Hilbert basis of `evenL2Submodule L` given by the cosine modes
`{torusCosModeL2 L k}_{k ∈ ℕ}`. -/
def evenCosBasis (L : ℝ) [Fact (0 < L)] : HilbertBasis ℕ ℝ (evenL2Submodule L) :=
  have hortho : Orthonormal ℝ (fun k : ℕ ↦
      (⟨torusCosModeL2 L k, torusCosModeL2_mem_evenL2Submodule L k⟩ : evenL2Submodule L)) := by
    rw [orthonormal_iff_ite]
    intro m k
    exact inner_torusCosModeL2_eq_ite L m k
  have hortho_bot : (Submodule.span ℝ (Set.range fun k : ℕ ↦
      (⟨torusCosModeL2 L k, torusCosModeL2_mem_evenL2Submodule L k⟩ : evenL2Submodule L)))ᗮ =
      ⊥ := by
    let vec : ℕ → evenL2Submodule L :=
      fun k ↦ ⟨torusCosModeL2 L k, torusCosModeL2_mem_evenL2Submodule L k⟩
    change (Submodule.span ℝ (Set.range vec))ᗮ = ⊥
    rw [eq_bot_iff]
    intro u hu
    rw [Submodule.mem_orthogonal] at hu
    have hL : 0 < L := Fact.out
    have hL2 : (0 : ℝ) < L / 2 := half_pos hL
    let f : AddCircle L → ℝ := (u.1 : AddCircle L → ℝ)
    let g : ℝ → ℝ := torusLift L f
    have hmp_mk := AddCircle.measurePreserving_mk L (-L / 2)
    have hsub_add : -L / 2 + L = L / 2 := by ring
    have hg_memLp_full : MemLp g 2 (volume.restrict (Ioc (-L / 2) (L / 2))) := by
      have hcomp := (Lp.memLp u.1).comp_measurePreserving hmp_mk
      rwa [hsub_add] at hcomp
    have hg_memLp : MemLp g 2 (volume.restrict (Ioc 0 (L / 2))) :=
      hg_memLp_full.mono_measure
        (Measure.restrict_mono (Ioc_subset_Ioc (by linarith) le_rfl) le_rfl)
    have hf_even : ∀ᵐ x : AddCircle L, f (-x) = f x := (mem_evenL2Submodule_iff L u.1).mp u.2
    have hg_even_full : ∀ᵐ t ∂(volume.restrict (Ioc (-L / 2) (L / 2))), g (-t) = g t := by
      have hae := hmp_mk.quasiMeasurePreserving.ae hf_even
      rw [hsub_add] at hae
      filter_upwards [hae] with t ht
      change f ((-t : ℝ) : AddCircle L) = f (t : AddCircle L)
      rw [AddCircle.coe_neg, ht]
    have hcos_zero : ∀ k : ℕ,
        ∫ t in (0 : ℝ)..(L / 2), g t * Real.cos (k * Real.pi * (t - 0) / (L / 2 - 0)) = 0 := by
      intro k
      have hortho_u : ⟪vec k, u⟫_ℝ = 0 :=
        hu (vec k) (Submodule.subset_span ⟨k, rfl⟩)
      have hint_torus : ∫ x : AddCircle L, f x * torusCosMode L k x = 0 := by
        have hinner_eq : ⟪vec k, u⟫_ℝ = ∫ x : AddCircle L, f x * torusCosMode L k x := by
          change ⟪torusCosModeL2 L k, u.1⟫_ℝ = _
          rw [MeasureTheory.L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [torusCosModeL2_ae_eq L k] with x hx
          simp only [RCLike.inner_apply, conj_trivial]
          rw [hx]
        exact hinner_eq ▸ hortho_u
      have hint_Icc : ∫ t in (-L / 2)..(L / 2), g t * torusCosMode L k (t : AddCircle L) = 0 := by
        have hp := AddCircle.intervalIntegral_preimage L (-L / 2)
          (fun x : AddCircle L ↦ f x * torusCosMode L k x)
        rw [hsub_add] at hp
        exact hp.trans hint_torus
      have hint_g_int : IntervalIntegrable (fun t : ℝ ↦ g t * torusCosMode L k (t : AddCircle L))
          volume (-L / 2) (L / 2) := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
        obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
          ((continuous_torusCosMode L k).comp (AddCircle.continuous_mk' L)).continuousOn
        refine ((hg_memLp_full.integrable one_le_two).norm.const_mul M).mono'
          ((hg_memLp_full.aestronglyMeasurable.mul
            ((continuous_torusCosMode L k).comp
              (AddCircle.continuous_mk' L)).aestronglyMeasurable)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        rw [Real.norm_eq_abs, abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right
          (by simpa [Real.norm_eq_abs] using hM t (Ioc_subset_Icc_self ht)) (abs_nonneg (g t))
      have hint_L : IntervalIntegrable (fun t : ℝ ↦ g t * torusCosMode L k (t : AddCircle L))
          volume (-L / 2) 0 :=
        hint_g_int.mono_set (uIcc_subset_uIcc_left
          (by rw [uIcc_of_le (by linarith)]; exact ⟨by linarith, by linarith⟩))
      have hint_R : IntervalIntegrable (fun t : ℝ ↦ g t * torusCosMode L k (t : AddCircle L))
          volume 0 (L / 2) :=
        hint_g_int.mono_set (uIcc_subset_uIcc_right
          (by rw [uIcc_of_le (by linarith)]; exact ⟨by linarith, by linarith⟩))
      have hsplit : ∫ t in (-L / 2)..(L / 2), g t * torusCosMode L k (t : AddCircle L) =
          (∫ t in (-L / 2)..0, g t * torusCosMode L k (t : AddCircle L)) +
            ∫ t in (0 : ℝ)..(L / 2), g t * torusCosMode L k (t : AddCircle L) :=
        (intervalIntegral.integral_add_adjacent_intervals hint_L hint_R).symm
      have hleft_eq : ∫ t in (-L / 2)..0, g t * torusCosMode L k (t : AddCircle L) =
          ∫ t in (0 : ℝ)..(L / 2), g t * torusCosMode L k (t : AddCircle L) := by
        have hg_even_neg : ∀ᵐ t ∂(volume.restrict (Ioc (-L / 2) 0)), g (-t) = g t :=
          ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc le_rfl hL2.le) hg_even_full
        have hcongr : ∫ t in (-L / 2)..0, g t * torusCosMode L k (t : AddCircle L) =
            ∫ t in (-L / 2)..0, g (-t) * torusCosMode L k ((-t : ℝ) : AddCircle L) := by
          refine intervalIntegral.integral_congr_ae ?_
          rw [uIoc_of_le (by linarith)]
          filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp hg_even_neg] with t ht hmem
          rw [ht hmem, AddCircle.coe_neg, torusCosMode_neg]
        have hneg := intervalIntegral.integral_comp_neg
          (fun t : ℝ ↦ g t * torusCosMode L k (t : AddCircle L)) (a := (-L / 2 : ℝ)) (b := 0)
        rw [neg_zero, show -(-L / 2) = L / 2 by ring] at hneg
        exact hcongr.trans hneg
      have hhalf_zero :
          ∫ t in (0 : ℝ)..(L / 2), g t * torusCosMode L k (t : AddCircle L) = 0 := by
        linarith
      rcases eq_or_ne k 0 with rfl | hk
      · have hconst : ∫ t in (0 : ℝ)..(L / 2), g t * Real.sqrt (1 / L) = 0 :=
          (intervalIntegral.integral_congr fun t _ ↦ by rw [torusCosMode_zero]).trans hhalf_zero
        rw [intervalIntegral.integral_mul_const] at hconst
        have hint_g0 :=
          (mul_eq_zero.mp hconst).resolve_right (Real.sqrt_pos.mpr (by positivity)).ne'
        simpa using hint_g0
      · have hmode : ∫ t in (0 : ℝ)..(L / 2),
            g t * (Real.sqrt (2 / L) * Real.cos (2 * Real.pi * k * t / L)) = 0 :=
          (intervalIntegral.integral_congr fun t _ ↦ by
            rw [torusCosMode_coe_of_ne_zero hk]).trans hhalf_zero
        have hpull :
            (fun t : ℝ ↦ g t * (Real.sqrt (2 / L) * Real.cos (2 * Real.pi * k * t / L))) =
            fun t : ℝ ↦ Real.sqrt (2 / L) *
              (g t * Real.cos (k * Real.pi * (t - 0) / (L / 2 - 0))) := by
          ext t
          have harg : 2 * Real.pi * (k : ℝ) * t / L =
              (k : ℝ) * Real.pi * (t - 0) / (L / 2 - 0) := by
            rw [sub_zero, sub_zero, div_div_eq_mul_div]
            ring
          rw [harg]
          ring
        rw [hpull, intervalIntegral.integral_const_mul] at hmode
        exact (mul_eq_zero.mp hmode).resolve_left (Real.sqrt_pos.mpr (by positivity)).ne'
    have hg_zero_pos : g =ᵐ[volume.restrict (Ioc 0 (L / 2))] 0 :=
      TauCeti.ae_eq_zero_of_forall_integral_mul_cos_eq_zero hg_memLp hcos_zero
    have hg_zero_neg : g =ᵐ[volume.restrict (Ioc (-L / 2) 0)] 0 := by
      have hmp_neg : MeasurePreserving (fun t : ℝ ↦ -t)
          (volume.restrict (Ioc (-L / 2) 0)) (volume.restrict (Ico 0 (L / 2))) := by
        have h := ((volume : Measure ℝ).measurePreserving_neg).restrict_preimage
          (measurableSet_Ico (a := (0 : ℝ)) (b := L / 2))
        have hpre : (Neg.neg ⁻¹' Ico (0 : ℝ) (L / 2)) = Ioc (-L / 2) 0 := by
          ext t
          simp only [mem_preimage, mem_Ico, mem_Ioc]
          constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
        rwa [hpre] at h
      have hg_zero_ico : g =ᵐ[volume.restrict (Ico 0 (L / 2))] 0 := by
        rwa [Measure.restrict_congr_set Ico_ae_eq_Ioc]
      have hg_even_neg : ∀ᵐ t ∂(volume.restrict (Ioc (-L / 2) 0)), g (-t) = g t :=
        ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc le_rfl hL2.le) hg_even_full
      filter_upwards [hmp_neg.quasiMeasurePreserving.ae_eq_comp hg_zero_ico, hg_even_neg] with
        t ht1 ht2
      rw [← ht2]
      exact ht1
    have hg_zero_full : g =ᵐ[volume.restrict (Ioc (-L / 2) (L / 2))] 0 := by
      rw [← Ioc_union_Ioc_eq_Ioc (by linarith) hL2.le,
        Measure.restrict_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc]
      exact ae_add_measure_iff.mpr ⟨hg_zero_neg, hg_zero_pos⟩
    have hlint_zero : ∫⁻ x : AddCircle L, ‖f x‖ₑ = 0 := by
      rw [← AddCircle.lintegral_preimage L (-L / 2), hsub_add]
      have hzero_enorm :
          (fun t : ℝ ↦ ‖f (t : AddCircle L)‖ₑ) =ᵐ[volume.restrict (Ioc (-L / 2) (L / 2))]
          fun _ ↦ 0 := by
        filter_upwards [hg_zero_full] with t ht
        change ‖g t‖ₑ = 0
        rw [ht, Pi.zero_apply, eNorm_zero]
      rw [lintegral_congr_ae hzero_enorm, lintegral_zero]
    have hnorm_zero := (lintegral_eq_zero_iff' (Lp.aestronglyMeasurable u.1).eNorm).mp hlint_zero
    have hf_ae_zero : (u.1 : AddCircle L → ℝ) =ᵐ[volume]
        (0 : Lp ℝ 2 (volume : Measure (AddCircle L))) := by
      filter_upwards [hnorm_zero, Lp.coeFn_zero ℝ 2 (volume : Measure (AddCircle L))] with x hx h0
      rw [h0, Pi.zero_apply]
      simpa [f] using hx
    rw [Submodule.mem_bot]
    exact Subtype.ext (Lp.ext hf_ae_zero)
  HilbertBasis.mkOfOrthogonalEqBot hortho hortho_bot

/-- Coercion of `evenCosBasis L k` to `L²(AddCircle L)` is `torusCosModeL2 L k`. -/
@[simp]
theorem evenCosBasis_apply (L : ℝ) [Fact (0 < L)] (k : ℕ) :
    (evenCosBasis L k : Lp ℝ 2 (volume : Measure (AddCircle L))) = torusCosModeL2 L k := by
  have h : evenCosBasis L k =
      (⟨torusCosModeL2 L k, torusCosModeL2_mem_evenL2Submodule L k⟩ : evenL2Submodule L) := by
    rw [evenCosBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]
  rw [h]

/-- Inner product with `evenCosBasis L k` equals the `k`-th cosine Fourier coefficient
`cosFourierCoeff L u.1 k`. -/
theorem repr_evenCosBasis_apply (L : ℝ) [Fact (0 < L)] (u : evenL2Submodule L) (k : ℕ) :
    ⟪u, evenCosBasis L k⟫_ℝ = cosFourierCoeff L (u.1 : AddCircle L → ℝ) k := by
  change ⟪u.1, (evenCosBasis L k : Lp ℝ 2 (volume : Measure (AddCircle L)))⟫_ℝ = _
  rw [evenCosBasis_apply, MeasureTheory.L2.inner_def, cosFourierCoeff_def]
  refine integral_congr_ae ?_
  filter_upwards [torusCosModeL2_ae_eq L k] with x hx
  simp only [RCLike.inner_apply, conj_trivial]
  rw [hx, mul_comm]

/-- Riemann–Lebesgue decay of cosine Fourier coefficients for any `W ∈ evenL2Submodule L`:
`cosFourierCoeff L W.1 j → 0` as `j → ∞`. -/
theorem tendsto_cosFourierCoeff_zero {L : ℝ} [Fact (0 < L)] (W : evenL2Submodule L) :
    Tendsto (fun j : ℕ ↦ cosFourierCoeff L (W.1 : AddCircle L → ℝ) j) atTop (𝓝 0) := by
  have hW_summable : Summable (fun j : ℕ ↦ ‖(evenCosBasis L).repr W j‖ ^ 2) := by
    simpa [Real.norm_eq_abs] using
      (Subtype.property ((evenCosBasis L).repr W)).summable
        (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hrew : (fun j : ℕ ↦ ‖cosFourierCoeff L (W.1 : AddCircle L → ℝ) j‖) =
      fun j : ℕ ↦ Real.sqrt (‖(evenCosBasis L).repr W j‖ ^ 2) := by
    ext j
    rw [Real.sqrt_sq (norm_nonneg _), HilbertBasis.repr_apply_apply, real_inner_comm,
      repr_evenCosBasis_apply]
  rw [hrew]
  simpa [Function.comp_def] using
    (Real.continuous_sqrt.tendsto 0).comp hW_summable.tendsto_atTop_zero

/-- Continuous linear symmetrization projection `u ↦ (1 / 2) • (u + R u)` onto
`evenL2Submodule L`. -/
def evenProjCLM (L : ℝ) [Fact (0 < L)] :
    Lp ℝ 2 (volume : Measure (AddCircle L)) →L[ℝ] evenL2Submodule L :=
  let P : Lp ℝ 2 (volume : Measure (AddCircle L)) →L[ℝ] Lp ℝ 2 (volume : Measure (AddCircle L)) :=
    (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ _ + torusReflectCLM L)
  have hP_mem : ∀ u, P u ∈ evenL2Submodule L := fun u ↦ by
    rw [evenL2Submodule_def, LinearMap.mem_ker]
    change (torusReflectCLM L -
        ContinuousLinearMap.id ℝ (Lp ℝ 2 (volume : Measure (AddCircle L)))) (P u) = 0
    rw [_root_.sub_apply, ContinuousLinearMap.id_apply, sub_eq_zero]
    simp only [P, smul_apply, add_apply, ContinuousLinearMap.id_apply, map_smul, map_add,
      torusReflectCLM_torusReflectCLM, add_comm]
  { toLinearMap := (P : Lp ℝ 2 _ →ₗ[ℝ] Lp ℝ 2 _).codRestrict (evenL2Submodule L) hP_mem
    cont := P.continuous.subtype_mk hP_mem }

/-- Coercion of `evenProjCLM L u` when `u ∈ evenL2Submodule L` equals `u`. -/
theorem evenProjCLM_coe (L : ℝ) [Fact (0 < L)] {u : Lp ℝ 2 (volume : Measure (AddCircle L))}
    (hu : u ∈ evenL2Submodule L) :
    (evenProjCLM L u : Lp ℝ 2 (volume : Measure (AddCircle L))) = u := by
  change (1 / 2 : ℝ) • (u + torusReflectCLM L u) = u
  rw [(mem_evenL2Submodule_iff_reflect L u).mp hu, ← two_smul ℝ u, smul_smul]
  norm_num

end EvenHilbertSubspace

/-! ### 3. Compactness and Self-Adjointness of the Linearized Operator -/

section LinearizedOperator

/-- Restriction of the linearized consistency operator
`consistencyFDerivCLM L σ 1 W.1 (homogeneousL2 L)` to `evenL2Submodule L`. -/
def linearizedEvenCLM (L σ : ℝ) [Fact (0 < L)] (W : evenL2Submodule L) :
    evenL2Submodule L →L[ℝ] evenL2Submodule L :=
  (evenProjCLM L).comp
    ((consistencyFDerivCLM L σ 1 W.1 (homogeneousL2 L)).comp (evenL2Submodule L).subtypeL)

/-- Definitional unfolding of `linearizedEvenCLM L σ W φ` into `L²(AddCircle L)`. -/
theorem linearizedEvenCLM_def (L σ : ℝ) [Fact (0 < L)] (W φ : evenL2Submodule L) :
    (linearizedEvenCLM L σ W φ : Lp ℝ 2 (volume : Measure (AddCircle L))) =
      consistencyFDerivCLM L σ 1 W.1 (homogeneousL2 L) φ.1 := by
  have hmem := consistencyFDerivCLM_homogeneous_mem_evenL2Submodule L σ 1 W.2 φ.2
  change (evenProjCLM L (consistencyFDerivCLM L σ 1 W.1 (homogeneousL2 L) φ.1) :
    Lp ℝ 2 (volume : Measure (AddCircle L))) = _
  rw [evenProjCLM_coe L hmem]

/-- Homogeneity in `κ` of the linearized consistency operator on `evenL2Submodule L`:
`consistencyFDerivCLM L σ κ W.1 (homogeneousL2 L) φ.1 = κ • (linearizedEvenCLM L σ W φ).1`. -/
theorem consistencyFDerivCLM_homogeneous_even_eq (L σ κ : ℝ) [Fact (0 < L)]
    (W φ : evenL2Submodule L) :
    consistencyFDerivCLM L σ κ W.1 (homogeneousL2 L) φ.1 =
      κ • (linearizedEvenCLM L σ W φ : Lp ℝ 2 (volume : Measure (AddCircle L))) := by
  rw [linearizedEvenCLM_def]
  refine Lp.ext ?_
  have h1 := consistencyFDerivCLM_homogeneous_apply L σ κ W.1 φ.1
  have h2 := Lp.coeFn_smul κ (consistencyFDerivCLM L σ 1 W.1 (homogeneousL2 L) φ.1)
  have h3 := consistencyFDerivCLM_homogeneous_apply L σ 1 W.1 φ.1
  filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
  simp only [Pi.smul_apply, smul_eq_mul] at hx2
  rw [hx1, hx2, hx3]
  ring

/-- `linearizedEvenCLM L σ W` annihilates the zero-frequency cosine mode `evenCosBasis L 0`. -/
theorem linearizedEvenCLM_torusCosMode_zero (L σ : ℝ) [Fact (0 < L)] (W : evenL2Submodule L) :
    linearizedEvenCLM L σ W (evenCosBasis L 0) = 0 := by
  refine Subtype.ext ?_
  rw [linearizedEvenCLM_def, evenCosBasis_apply, ZeroMemClass.coe_zero]
  refine Lp.ext ?_
  have h1 := consistencyFDerivCLM_homogeneous_apply L σ 1 W.1 (torusCosModeL2 L 0)
  have hzero := Lp.coeFn_zero ℝ 2 (volume : Measure (AddCircle L))
  let c : ℝ := Real.sqrt (1 / L) * ∫ y : AddCircle L, (W.1 : AddCircle L → ℝ) y
  have hconv : ∀ x : AddCircle L, periodicConv L W.1 (torusCosModeL2 L 0) x = c := fun x ↦ by
    have hae : (torusCosModeL2 L 0 : AddCircle L → ℝ) =ᵐ[volume]
        fun _ : AddCircle L ↦ Real.sqrt (1 / L) := by
      filter_upwards [torusCosModeL2_ae_eq L 0] with y hy
      rw [hy, torusCosMode_zero]
    rw [periodicConv_ae_congr' EventuallyEq.rfl hae x, periodicConv_const_right]
  have hint_c : L⁻¹ * ∫ _ : AddCircle L, c = c := by
    have hL_ne : L ≠ 0 := (Fact.out : 0 < L).ne'
    rw [integral_const, smul_eq_mul, Measure.real_def, AddCircle.measure_univ,
      ENNReal.toReal_ofReal (Fact.out : 0 < L).le]
    field_simp
  filter_upwards [h1, hzero] with x hx1 hx0
  simp only [Pi.zero_apply] at hx0
  rw [hx1, hx0]
  simp_rw [hconv]
  rw [hint_c, sub_self, mul_zero]

/-- Eigenvalue action of `linearizedEvenCLM L σ W` on positive-frequency cosine modes
`evenCosBasis L (k + 1)`. -/
theorem linearizedEvenCLM_torusCosMode_succ (L σ : ℝ) [Fact (0 < L)] (W : evenL2Submodule L)
    (k : ℕ) :
    linearizedEvenCLM L σ W (evenCosBasis L (k + 1)) =
      (-cosFourierCoeff L (W.1 : AddCircle L → ℝ) (k + 1) / (σ * Real.sqrt (2 * L))) •
        evenCosBasis L (k + 1) := by
  refine Subtype.ext ?_
  rw [linearizedEvenCLM_def, SetLike.val_smul, evenCosBasis_apply]
  have hWeven := (mem_evenL2Submodule_iff L W.1).mp W.2
  rw [consistencyFDerivCLM_homogeneous_torusCosMode L σ 1 W.1 hWeven (Nat.succ_pos k)]
  congr 1
  ring

private def linearizedKernel (L σ : ℝ) [Fact (0 < L)] (W₀ : AddCircle L → ℝ)
    (x y : AddCircle L) : ℝ :=
  -σ⁻¹ * L⁻¹ * (W₀ (x - y) - L⁻¹ * ∫ z : AddCircle L, W₀ z)

private lemma measurePreserving_sub_prod (L : ℝ) [Fact (0 < L)] :
    MeasurePreserving (fun p : AddCircle L × AddCircle L ↦ (p.1 - p.2, p.2))
      ((volume : Measure (AddCircle L)).prod volume)
      ((volume : Measure (AddCircle L)).prod volume) := by
  let Φ : AddCircle L × AddCircle L → AddCircle L × AddCircle L := fun p ↦ (p.1 - p.2, p.2)
  have hΦ_meas : Measurable Φ :=
    (continuous_sub.comp (continuous_fst.prodMk continuous_snd)).measurable.prodMk measurable_snd
  refine ⟨hΦ_meas, ?_⟩
  ext s hs
  rw [Measure.map_apply hΦ_meas hs, Measure.prod_apply hs, Measure.prod_apply (hΦ_meas hs)]
  have hs_meas : Measurable (s.indicator fun _ : AddCircle L × AddCircle L ↦ (1 : ℝ≥0∞)) :=
    measurable_const.indicator hs
  have hprod_ind : ∀ (t : Set (AddCircle L × AddCircle L)) (ht : MeasurableSet t),
      (∫⁻ x : AddCircle L, volume (Prod.mk x ⁻¹' t)) =
        ∫⁻ x : AddCircle L, ∫⁻ y : AddCircle L, t.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, y) := by
    intro t ht
    refine lintegral_congr fun x ↦ ?_
    rw [← one_mul (volume (Prod.mk x ⁻¹' t)),
      ← lintegral_indicator_const (measurable_prodMk_left ht) (1 : ℝ≥0∞)]
    rfl
  rw [hprod_ind _ (hΦ_meas hs), hprod_ind _ hs]
  have hswap1 : (∫⁻ x : AddCircle L, ∫⁻ y : AddCircle L,
      (Φ ⁻¹' s).indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, y)) =
      ∫⁻ y : AddCircle L, ∫⁻ x : AddCircle L,
        s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x - y, y) := by
    have hm : Measurable (Function.uncurry fun x y : AddCircle L ↦
        (Φ ⁻¹' s).indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, y)) := hs_meas.comp hΦ_meas
    rw [lintegral_lintegral_swap hm.aemeasurable]
    refine lintegral_congr fun y ↦ lintegral_congr fun x ↦ ?_
    by_cases h : (x - y, y) ∈ s <;> simp [Φ, h]
  have hsub : (∫⁻ y : AddCircle L, ∫⁻ x : AddCircle L,
      s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x - y, y)) =
      ∫⁻ y : AddCircle L, ∫⁻ x : AddCircle L,
        s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, y) := by
    refine lintegral_congr fun y ↦ ?_
    simpa only [Function.comp_def] using
      (measurePreserving_sub_right (volume : Measure (AddCircle L)) y).lintegral_comp_emb
        (MeasurableEquiv.subRight y).measurableEmbedding
        (fun x : AddCircle L ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, y))
  have hswap2 : (∫⁻ y : AddCircle L, ∫⁻ x : AddCircle L,
      s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, y)) =
      ∫⁻ x : AddCircle L, ∫⁻ y : AddCircle L,
        s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, y) := by
    have hm : Measurable (Function.uncurry fun y x : AddCircle L ↦
        s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, y)) := hs_meas.comp measurable_swap
    exact lintegral_lintegral_swap hm.aemeasurable
  exact hswap1.trans (hsub.trans hswap2)

private lemma memLp_linearizedKernel (L σ : ℝ) [Fact (0 < L)] {W₀ : AddCircle L → ℝ}
    (hW₀_mem : MemLp W₀ 2 volume) :
    MemLp (Function.uncurry (linearizedKernel L σ W₀)) 2
      ((volume : Measure (AddCircle L)).prod volume) := by
  have hsub_mem : MemLp (fun p : AddCircle L × AddCircle L ↦ W₀ (p.1 - p.2)) 2
      ((volume : Measure (AddCircle L)).prod volume) :=
    (hW₀_mem.comp_fst volume).comp_measurePreserving (measurePreserving_sub_prod L)
  exact (hsub_mem.sub (memLp_const _)).const_mul (-σ⁻¹ * L⁻¹)

private lemma consistencyFDerivCLM_one_eq_regularKernelCLM (L σ : ℝ) [Fact (0 < L)]
    (W : evenL2Submodule L) :
    let W₀ : AddCircle L → ℝ := (Lp.aestronglyMeasurable W.1).mk W.1
    have hW₀_ae : (W.1 : AddCircle L → ℝ) =ᵐ[volume] W₀ := (Lp.aestronglyMeasurable W.1).ae_eq_mk
    have hK_mem : MemLp (Function.uncurry (linearizedKernel L σ W₀)) 2
        ((volume : Measure (AddCircle L)).prod volume) :=
      memLp_linearizedKernel L σ ((Lp.memLp W.1).ae_eq hW₀_ae)
    have hreg : IsRegularKernelLp (volume : Measure (AddCircle L)) 2 (linearizedKernel L σ W₀) :=
      isRegularKernelLp_two_of_memLp hK_mem
    consistencyFDerivCLM L σ 1 W.1 (homogeneousL2 L) =
      regularKernelCLM (linearizedKernel L σ W₀) 2 hreg := by
  intro W₀ hW₀_ae hK_mem hreg
  refine ContinuousLinearMap.ext fun φ ↦ ?_
  rw [eq_comm, regularKernelCLM_eq_iff hreg]
  have hW₀_mem : MemLp W₀ 2 volume := (Lp.memLp W.1).ae_eq hW₀_ae
  have hφ_int : Integrable (φ : AddCircle L → ℝ) := (Lp.memLp φ).integrable one_le_two
  have hint_conv : (∫ y : AddCircle L, periodicConv L W.1 φ y) =
      (∫ z : AddCircle L, W₀ z) * (∫ y : AddCircle L, (φ : AddCircle L → ℝ) y) := by
    have hconv_ae : periodicConv L W.1 φ = periodicConv L W₀ φ :=
      funext fun x ↦ periodicConv_ae_congr' hW₀_ae EventuallyEq.rfl x
    rw [hconv_ae, integral_periodicConv (hW₀_mem.integrable one_le_two) hφ_int]
  filter_upwards [consistencyFDerivCLM_homogeneous_apply L σ 1 W.1 φ] with x hx
  rw [hx, periodicConv_ae_congr' hW₀_ae EventuallyEq.rfl x, hint_conv, periodicConv_def]
  have hint1 : Integrable (fun y : AddCircle L ↦ W₀ (x - y) * (φ : AddCircle L → ℝ) y) :=
    (hW₀_mem.comp_measurePreserving (measurePreserving_sub_left volume x)).integrable_mul
      (Lp.memLp φ)
  have hint2 : Integrable
      (fun y : AddCircle L ↦ (L⁻¹ * ∫ z : AddCircle L, W₀ z) * (φ : AddCircle L → ℝ) y) :=
    hφ_int.const_mul _
  have hrew : (fun y : AddCircle L ↦ linearizedKernel L σ W₀ x y * (φ : AddCircle L → ℝ) y) =
      fun y : AddCircle L ↦ (-σ⁻¹ * L⁻¹) *
        (W₀ (x - y) * (φ : AddCircle L → ℝ) y -
          (L⁻¹ * ∫ z : AddCircle L, W₀ z) * (φ : AddCircle L → ℝ) y) := by
    ext y
    dsimp only [linearizedKernel]
    ring
  rw [hrew, integral_const_mul, integral_sub hint1 hint2, integral_const_mul]
  ring

/-- `linearizedEvenCLM L σ W` is a compact operator on `evenL2Submodule L`. -/
theorem isCompactOperator_linearizedEvenCLM (L σ : ℝ) [Fact (0 < L)] (W : evenL2Submodule L) :
    IsCompactOperator (linearizedEvenCLM L σ W) := by
  let W₀ : AddCircle L → ℝ := (Lp.aestronglyMeasurable W.1).mk W.1
  have hW₀_ae := (Lp.aestronglyMeasurable W.1).ae_eq_mk
  have hK_mem := memLp_linearizedKernel L σ ((Lp.memLp W.1).ae_eq hW₀_ae)
  have hreg := isRegularKernelLp_two_of_memLp hK_mem
  have hcomp : IsCompactOperator (consistencyFDerivCLM L σ 1 W.1 (homogeneousL2 L)) := by
    rw [consistencyFDerivCLM_one_eq_regularKernelCLM L σ W]
    exact isCompactOperator_regularKernelCLM_two hK_mem hreg
  exact (hcomp.comp_clm (evenL2Submodule L).subtypeL).clm_comp (evenProjCLM L)

/-- `linearizedEvenCLM L σ W` is self-adjoint on `evenL2Submodule L`. -/
theorem isSelfAdjoint_linearizedEvenCLM (L σ : ℝ) [Fact (0 < L)] (W : evenL2Submodule L) :
    IsSelfAdjoint (linearizedEvenCLM L σ W) := by
  let W₀ : AddCircle L → ℝ := (Lp.aestronglyMeasurable W.1).mk W.1
  have hW₀_ae := (Lp.aestronglyMeasurable W.1).ae_eq_mk
  have hK_mem := memLp_linearizedKernel L σ ((Lp.memLp W.1).ae_eq hW₀_ae)
  have hreg := isRegularKernelLp_two_of_memLp hK_mem
  have hW₀_even : ∀ᵐ y : AddCircle L, W₀ (-y) = W₀ y := by
    filter_upwards [ae_comp_neg_addCircle hW₀_ae.symm, (mem_evenL2Submodule_iff L W.1).mp W.2,
      hW₀_ae] with y hy1 hy2 hy3
    dsimp only [W₀] at *
    rw [hy1, hy2, hy3]
  have hSymm : ∀ᵐ z : AddCircle L × AddCircle L ∂((volume : Measure (AddCircle L)).prod volume),
      star (linearizedKernel L σ W₀ z.2 z.1) = linearizedKernel L σ W₀ z.1 z.2 := by
    have hΨ_qmp := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure (AddCircle L)))
      (ν := (volume : Measure (AddCircle L)))).comp
      (measurePreserving_sub_prod L).quasiMeasurePreserving
    filter_upwards [hΨ_qmp.ae hW₀_even] with z hz
    dsimp only [Function.comp_apply] at hz
    simp only [star_trivial, linearizedKernel]
    rw [show z.2 - z.1 = -(z.1 - z.2) by abel, hz]
  have hsa_full : IsSelfAdjoint (consistencyFDerivCLM L σ 1 W.1 (homogeneousL2 L)) := by
    rw [consistencyFDerivCLM_one_eq_regularKernelCLM L σ W]
    exact isSelfAdjoint_regularKernelCLM_two_ae hK_mem hreg hSymm
  have hsymm_full := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hsa_full
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  change ⟪(linearizedEvenCLM L σ W u : Lp ℝ 2 _), v.1⟫_ℝ =
    ⟪u.1, (linearizedEvenCLM L σ W v : Lp ℝ 2 _)⟫_ℝ
  rw [linearizedEvenCLM_def, linearizedEvenCLM_def]
  exact hsymm_full u.1 v.1

end LinearizedOperator

end PaperLib.McKeanVlasov

end

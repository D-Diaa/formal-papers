module

public import PaperLib.Analysis.OperatorIdeal.PartialTrace
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import TauCeti.Analysis.Normed.Module.TensorProduct.Completion
public import TauCeti.RepresentationTheory.Continuous.LeftRegular.Basic

import Mathlib.Data.ZMod.Basic
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Basic
import TauCeti.Analysis.Normed.Module.TensorProduct.Associator
import TauCeti.MeasureTheory.Function.Lp.LocallyCompact
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic

/-!
# The Fourier Algebra `A(G)` of a Locally Compact Group

This module constructs Eymard's Fourier algebra `PaperLib.TopologicalGroup.FourierAlgebra G μ` of
a locally compact Hausdorff group `G` equipped with a left Haar measure `μ` under standard Lean
axioms, realized concretely as the quotient Banach space of the projective tensor product
`L²(G, μ) ⊗̂ L²(G, μ)*` embedded into `C₀(G, ℂ)` via coefficient functions of the left regular
representation:

1. **Check map `f ↦ f(·⁻¹)`**: `PaperLib.TopologicalGroup.checkFn` on arbitrary functions and
   `PaperLib.ZeroAtInftyContinuousMap.check` as a `ℂ`-linear isometric involution on `C₀(G, ℂ)`.
2. **Left regular coefficient functions in `C₀(G, ℂ)`**:
   `PaperLib.TopologicalGroup.leftRegularCoeff μ ξ η g = ⟪η, μ.leftRegular ℂ ℂ 2 g ξ⟫_ℂ` is
   continuous, bounded by `‖ξ‖ * ‖η‖`, vanishes at infinity on `G`
   (`PaperLib.TopologicalGroup.leftRegularCoeffC0`), and lifts via
   `TauCeti.CompletedProjectiveTensor.liftIsometry` to a contractive `ℂ`-linear map
   `PaperLib.TopologicalGroup.fourierCoeffMap μ` from
   `TauCeti.CompletedProjectiveTensor ℂ (Lp ℂ 2 μ) (ContinuousLinearMap.HilbertDual ℂ (Lp ℂ 2 μ))`
   into `C₀(G, ℂ)`.
3. **The Fourier algebra `PaperLib.TopologicalGroup.FourierAlgebra G μ`**: defined as the range of
   `fourierCoeffMap μ` in `C₀(G, ℂ)` endowed with the quotient Banach space norm of
   `CompletedProjectiveTensor / ker (fourierCoeffMap μ)`, together with canonical embedding
   `FourierAlgebra.toC0CLM`, coefficient map `FourierAlgebra.coeff`, and the inversion involution
   `FourierAlgebra.check`, which sends `u ↦ u(·⁻¹)` and preserves `A(G)` on any locally compact
   Hausdorff group without assuming unimodularity or inversion-invariance of `μ`.

## Main declarations

- `PaperLib.TopologicalGroup.checkFn`, `PaperLib.ZeroAtInftyContinuousMap.check`: group-inversion
  involution on functions and `C₀(G, ℂ)`.
- `PaperLib.TopologicalGroup.leftRegularCoeff`, `PaperLib.TopologicalGroup.leftRegularCoeffC0`,
  `PaperLib.TopologicalGroup.fourierCoeffMap`: coefficient functions of the left regular
  representation and their projective tensor product lift into `C₀(G, ℂ)`.
- `PaperLib.TopologicalGroup.FourierAlgebra`,
  `PaperLib.TopologicalGroup.FourierAlgebra.toC0CLM`,
  `PaperLib.TopologicalGroup.FourierAlgebra.coeff`,
  `PaperLib.TopologicalGroup.FourierAlgebra.check`,
  `PaperLib.TopologicalGroup.FourierAlgebra.comapLIE`:
  the Banach space `A(G)`, its contractive embedding into `C₀(G, ℂ)`, coefficient realization,
  inversion involution, and isometric transport along topological group isomorphisms.

## References

- P. Eymard, *L'algèbre de Fourier d'un groupe localement compact*, Bull. Soc. Math. France **92**
  (1964), 181–236, doi:10.24033/bsmf.1607.
- E. Kaniuth and A. T.-M. Lau, *Fourier and Fourier-Stieltjes Algebras on Locally Compact Groups*,
  Mathematical Surveys and Monographs, vol. 231, Amer. Math. Soc., 2018, doi:10.1090/surv/231.
- G. B. Folland, *A Course in Abstract Harmonic Analysis*, 2nd ed., CRC Press, 2015,
  doi:10.1201/b19172.
-/

public section

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal NNReal InnerProductSpace Pointwise ZeroAtInfty

namespace PaperLib

namespace TopologicalGroup

/-! ### Group-inversion check map -/

section CheckMap

/-- The group-inversion check map `checkFn f g = f g⁻¹`. -/
def checkFn {G : Type*} [Inv G] {α : Type*} (f : G → α) : G → α :=
  fun g ↦ f g⁻¹

/-- Definitional formula for `PaperLib.TopologicalGroup.checkFn`. -/
theorem checkFn_apply {G : Type*} [Inv G] {α : Type*} (f : G → α) (g : G) :
    checkFn f g = f g⁻¹ := (rfl)

@[simp, grind =]
theorem checkFn_checkFn {G : Type*} [InvolutiveInv G] {α : Type*} (f : G → α) :
    checkFn (checkFn f) = f := by
  ext g
  simp [checkFn_apply]

@[simp]
theorem checkFn_add {G : Type*} [Inv G] {α : Type*} [Add α] (f₁ f₂ : G → α) :
    checkFn (f₁ + f₂) = checkFn f₁ + checkFn f₂ :=
  funext fun _ ↦ rfl

@[simp]
theorem checkFn_sub {G : Type*} [Inv G] {α : Type*} [Sub α] (f₁ f₂ : G → α) :
    checkFn (f₁ - f₂) = checkFn f₁ - checkFn f₂ :=
  funext fun _ ↦ rfl

@[simp]
theorem checkFn_neg {G : Type*} [Inv G] {α : Type*} [Neg α] (f : G → α) :
    checkFn (-f) = -checkFn f :=
  funext fun _ ↦ rfl

@[simp]
theorem checkFn_mul {G : Type*} [Inv G] {α : Type*} [Mul α] (f₁ f₂ : G → α) :
    checkFn (f₁ * f₂) = checkFn f₁ * checkFn f₂ :=
  funext fun _ ↦ rfl

@[simp]
theorem checkFn_smul {G : Type*} [Inv G] {R α : Type*} [SMul R α] (c : R) (f : G → α) :
    checkFn (c • f) = c • checkFn f :=
  funext fun _ ↦ rfl

end CheckMap

end TopologicalGroup

namespace ZeroAtInftyContinuousMap

section Check

variable {G : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]

/-- Group-inversion check map `f ↦ (g ↦ f g⁻¹)` on `C₀(G, β)`. -/
def check {β : Type*} [Zero β] [TopologicalSpace β] (f : C₀(G, β)) : C₀(G, β) :=
  f.comp (Homeomorph.inv G).toCocompactMap

@[simp, grind =]
theorem check_apply {β : Type*} [Zero β] [TopologicalSpace β] (f : C₀(G, β)) (g : G) :
    check f g = f g⁻¹ := (rfl)

@[simp, grind =]
theorem check_check {β : Type*} [Zero β] [TopologicalSpace β] (f : C₀(G, β)) :
    check (check f) = f := by
  ext g
  simp

@[simp]
theorem check_zero {β : Type*} [Zero β] [TopologicalSpace β] :
    check (0 : C₀(G, β)) = 0 := by
  ext g; simp

@[simp]
theorem check_add {β : Type*} [AddZeroClass β] [TopologicalSpace β] [ContinuousAdd β]
    (f₁ f₂ : C₀(G, β)) :
    check (f₁ + f₂) = check f₁ + check f₂ := by
  ext g; simp

@[simp]
theorem check_sub {β : Type*} [AddCommGroup β] [TopologicalSpace β] [IsTopologicalAddGroup β]
    (f₁ f₂ : C₀(G, β)) :
    check (f₁ - f₂) = check f₁ - check f₂ := by
  ext g; simp

@[simp]
theorem check_neg {β : Type*} [AddCommGroup β] [TopologicalSpace β] [IsTopologicalAddGroup β]
    (f : C₀(G, β)) :
    check (-f) = -check f := by
  ext g; simp

@[simp]
theorem check_mul {β : Type*} [MulZeroClass β] [TopologicalSpace β] [ContinuousMul β]
    (f₁ f₂ : C₀(G, β)) :
    check (f₁ * f₂) = check f₁ * check f₂ := by
  ext g; simp

@[simp]
theorem check_smul {R β : Type*} [Zero β] [TopologicalSpace β] [SMulZeroClass R β]
    [ContinuousConstSMul R β] (c : R) (f : C₀(G, β)) :
    check (c • f) = c • check f := by
  ext g; simp

@[simp]
theorem norm_check {β : Type*} [NormedAddCommGroup β] (f : C₀(G, β)) :
    ‖check f‖ = ‖f‖ := by
  refine le_antisymm ?_ ?_
  · rw [_root_.ZeroAtInftyContinuousMap.norm_le (norm_nonneg f)]
    intro g
    rw [check_apply]
    exact f.norm_coe_le_norm g⁻¹
  · rw [_root_.ZeroAtInftyContinuousMap.norm_le (norm_nonneg (check f))]
    intro g
    have h := (check f).norm_coe_le_norm g⁻¹
    simpa [check_apply] using h

end Check

end ZeroAtInftyContinuousMap

namespace TopologicalGroup

/-! ### Left regular coefficient functions in `C₀(G, ℂ)` -/

section LeftRegularCoeff

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]

omit [LocallyCompactSpace G] in
/-- Coefficient function `(ξ *ₗ η)(g) = ⟪η, λ(g) ξ⟫_ℂ` of the left regular representation
`μ.leftRegular ℂ ℂ 2` for `ξ, η : Lp ℂ 2 μ`. -/
noncomputable def leftRegularCoeff (μ : Measure G) [μ.IsMulLeftInvariant]
    (ξ η : Lp ℂ 2 μ) (g : G) : ℂ :=
  ⟪η, μ.leftRegular ℂ ℂ 2 g ξ⟫_ℂ

omit [LocallyCompactSpace G] in
/-- Definitional formula for `PaperLib.TopologicalGroup.leftRegularCoeff`. -/
theorem leftRegularCoeff_def (μ : Measure G) [μ.IsMulLeftInvariant]
    (ξ η : Lp ℂ 2 μ) (g : G) :
    leftRegularCoeff μ ξ η g = ⟪η, μ.leftRegular ℂ ℂ 2 g ξ⟫_ℂ := (rfl)

/-- Continuity of `leftRegularCoeff μ ξ η` on `G`. -/
theorem continuous_leftRegularCoeff (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    (ξ η : Lp ℂ 2 μ) :
    Continuous (leftRegularCoeff μ ξ η) :=
  continuous_const.inner
    (MeasureTheory.Measure.continuous_leftRegular_apply μ (p := 2) (by norm_num) ξ)

omit [LocallyCompactSpace G] in
/-- Pointwise norm bound `‖leftRegularCoeff μ ξ η g‖ ≤ ‖ξ‖ * ‖η‖`. -/
theorem norm_leftRegularCoeff_le (μ : Measure G) [μ.IsMulLeftInvariant]
    (ξ η : Lp ℂ 2 μ) (g : G) :
    ‖leftRegularCoeff μ ξ η g‖ ≤ ‖ξ‖ * ‖η‖ := by
  rw [leftRegularCoeff_def]
  calc
    ‖⟪η, μ.leftRegular ℂ ℂ 2 g ξ⟫_ℂ‖
        ≤ ‖η‖ * ‖μ.leftRegular ℂ ℂ 2 g ξ‖ := norm_inner_le_norm _ _
    _ = ‖ξ‖ * ‖η‖ := by
        rw [MeasureTheory.Measure.norm_leftRegular_apply, mul_comm]

omit [LocallyCompactSpace G] in
/-- For compactly supported continuous functions `f, h : G → ℂ`, `leftRegularCoeff` vanishes
outside the compact set `(tsupport h) * (tsupport f)⁻¹`. -/
private theorem leftRegularCoeff_toLp_eq_zero_of_notMem (μ : Measure G) [μ.IsHaarMeasure]
    {f h : G → ℂ} (hf_supp : HasCompactSupport f) (hf_cont : Continuous f)
    (hh_supp : HasCompactSupport h) (hh_cont : Continuous h)
    {g : G} (hg : g ∉ (tsupport h) * (tsupport f)⁻¹) :
    leftRegularCoeff μ
      ((hf_cont.memLp_of_hasCompactSupport hf_supp).toLp f)
      ((hh_cont.memLp_of_hasCompactSupport hh_supp).toLp h) g = 0 := by
  have hf_mem : MemLp f 2 μ := hf_cont.memLp_of_hasCompactSupport hf_supp
  have hh_mem : MemLp h 2 μ := hh_cont.memLp_of_hasCompactSupport hh_supp
  rw [leftRegularCoeff_def, L2.inner_def]
  refine integral_eq_zero_of_ae ?_
  have hf_shift :=
    (MeasureTheory.measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae_eq_comp
      hf_mem.coeFn_toLp
  filter_upwards [hh_mem.coeFn_toLp,
    MeasureTheory.Measure.coeFn_leftRegular μ (𝕜 := ℂ) (E := ℂ) (p := 2) g (hf_mem.toLp f),
    hf_shift] with x hx1 hx2 hx3
  have hx2' : (μ.leftRegular ℂ ℂ 2 g (hf_mem.toLp f)) x = f (g⁻¹ * x) :=
    hx2.trans hx3
  rw [hx1, hx2']
  have hzero : starRingEnd ℂ (h x) * f (g⁻¹ * x) = 0 := by
    by_cases hhx : h x = 0
    · simp [hhx]
    · have hfx : f (g⁻¹ * x) = 0 := by
        by_contra hfx_ne
        have hx_supp : x ∈ tsupport h := subset_tsupport h hhx
        have hgx_supp : g⁻¹ * x ∈ tsupport f := subset_tsupport f hfx_ne
        apply hg
        refine ⟨x, hx_supp, (g⁻¹ * x)⁻¹, ?_, by group⟩
        rw [Set.mem_inv, inv_inv]
        exact hgx_supp
      simp [hfx]
  simpa [RCLike.inner_apply, mul_comm] using hzero.symm

/-- Every left regular coefficient function `leftRegularCoeff μ ξ η` vanishes at infinity on `G`.
-/
theorem tendsto_cocompact_leftRegularCoeff (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    (ξ η : Lp ℂ 2 μ) :
    Tendsto (leftRegularCoeff μ ξ η) (cocompact G) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]
  intro ε hε
  let δ : ℝ := min 1 (ε / (2 * (‖ξ‖ + ‖η‖ + 1)))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
  have hδ_enn : ENNReal.ofReal δ ≠ 0 := (ENNReal.ofReal_pos.mpr hδ).ne'
  obtain ⟨f, hf_supp, hf_dist, hf_cont, hf_mem⟩ :=
    (Lp.memLp ξ).exists_hasCompactSupport_eLpNorm_sub_le_of_locallyCompactSpace (by norm_num) hδ_enn
  obtain ⟨h, hh_supp, hh_dist, hh_cont, hh_mem⟩ :=
    (Lp.memLp η).exists_hasCompactSupport_eLpNorm_sub_le_of_locallyCompactSpace
      (by norm_num) hδ_enn
  let ξ₀ : Lp ℂ 2 μ := hf_mem.toLp f
  let η₀ : Lp ℂ 2 μ := hh_mem.toLp h
  have hξ_norm : ‖ξ - ξ₀‖ ≤ δ := by
    rw [Lp.norm_def,
      eLpNorm_congr_ae ((Lp.coeFn_sub ξ ξ₀).trans (EventuallyEq.rfl.sub hf_mem.coeFn_toLp))]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hf_dist).trans_eq (ENNReal.toReal_ofReal hδ.le)
  have hη_norm : ‖η - η₀‖ ≤ δ := by
    rw [Lp.norm_def,
      eLpNorm_congr_ae ((Lp.coeFn_sub η η₀).trans (EventuallyEq.rfl.sub hh_mem.coeFn_toLp))]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hh_dist).trans_eq (ENNReal.toReal_ofReal hδ.le)
  have hη₀_norm : ‖η₀‖ ≤ ‖η‖ + 1 := by
    have h1 : ‖η₀ - η‖ ≤ 1 := (norm_sub_rev η₀ η).trans_le (hη_norm.trans (min_le_left _ _))
    linarith [norm_sub_norm_le η₀ η]
  let K : Set G := (tsupport h) * (tsupport f)⁻¹
  have hK : IsCompact K := hh_supp.mul hf_supp.inv
  filter_upwards [hK.compl_mem_cocompact] with g hg
  have hgK : g ∉ K := hg
  have h0 : leftRegularCoeff μ ξ₀ η₀ g = 0 :=
    leftRegularCoeff_toLp_eq_zero_of_notMem μ hf_supp hf_cont hh_supp hh_cont hgK
  rw [leftRegularCoeff_def] at h0
  have hsplit : leftRegularCoeff μ ξ η g =
      leftRegularCoeff μ (ξ - ξ₀) η₀ g + leftRegularCoeff μ ξ (η - η₀) g := by
    simp only [leftRegularCoeff_def, map_sub, inner_sub_left, inner_sub_right, h0]
    ring
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), hsplit]
  have hpos_den : 0 < ‖ξ‖ + ‖η‖ + 1 := by
    have := norm_nonneg ξ
    have := norm_nonneg η
    linarith
  calc
    ‖leftRegularCoeff μ (ξ - ξ₀) η₀ g + leftRegularCoeff μ ξ (η - η₀) g‖
        ≤ ‖leftRegularCoeff μ (ξ - ξ₀) η₀ g‖ + ‖leftRegularCoeff μ ξ (η - η₀) g‖ :=
          norm_add_le _ _
    _ ≤ ‖ξ - ξ₀‖ * ‖η₀‖ + ‖ξ‖ * ‖η - η₀‖ :=
          add_le_add (norm_leftRegularCoeff_le μ _ _ g) (norm_leftRegularCoeff_le μ _ _ g)
    _ ≤ δ * (‖η‖ + 1) + ‖ξ‖ * δ :=
          add_le_add (mul_le_mul hξ_norm hη₀_norm (norm_nonneg _) hδ.le)
            (mul_le_mul_of_nonneg_left hη_norm (norm_nonneg _))
    _ = δ * (‖ξ‖ + ‖η‖ + 1) := by ring
    _ ≤ (ε / (2 * (‖ξ‖ + ‖η‖ + 1))) * (‖ξ‖ + ‖η‖ + 1) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hpos_den.le
    _ = ε / 2 := by field_simp
    _ < ε := half_lt_self hε

/-- Left regular coefficient function `ξ *ₗ η` as an element of `C₀(G, ℂ)`. -/
noncomputable def leftRegularCoeffC0 (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    (ξ η : Lp ℂ 2 μ) : C₀(G, ℂ) where
  toFun := leftRegularCoeff μ ξ η
  continuous_toFun := continuous_leftRegularCoeff μ ξ η
  zero_at_infty' := tendsto_cocompact_leftRegularCoeff μ ξ η

@[simp, grind =]
theorem leftRegularCoeffC0_apply (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    (ξ η : Lp ℂ 2 μ) (g : G) :
    leftRegularCoeffC0 μ ξ η g = ⟪η, μ.leftRegular ℂ ℂ 2 g ξ⟫_ℂ := (rfl)

/-- Supremum norm bound `‖leftRegularCoeffC0 μ ξ η‖ ≤ ‖ξ‖ * ‖η‖` in `C₀(G, ℂ)`. -/
theorem norm_leftRegularCoeffC0_le (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    (ξ η : Lp ℂ 2 μ) :
    ‖leftRegularCoeffC0 μ ξ η‖ ≤ ‖ξ‖ * ‖η‖ := by
  rw [_root_.ZeroAtInftyContinuousMap.norm_le (mul_nonneg (norm_nonneg ξ) (norm_nonneg η))]
  exact norm_leftRegularCoeff_le μ ξ η

private noncomputable def leftRegularCoeffLinear (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    (ξ : Lp ℂ 2 μ) :
    ContinuousLinearMap.HilbertDual ℂ (Lp ℂ 2 μ) →L[ℂ] C₀(G, ℂ) :=
  LinearMap.mkContinuous
    { toFun η' :=
        leftRegularCoeffC0 μ ξ ((ContinuousLinearMap.HilbertDual.toDualEquiv ℂ (Lp ℂ 2 μ)).symm η')
      map_add' η₁' η₂' := by
        ext g
        simp [leftRegularCoeffC0_apply, inner_add_left]
      map_smul' c η' := by
        ext g
        simp only [leftRegularCoeffC0_apply, map_smulₛₗ, RingHomCompTriple.comp_apply,
          RingHom.id_apply, inner_smul_left, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] }
    ‖ξ‖ fun η' ↦ by
      calc
        ‖leftRegularCoeffC0 μ ξ
            ((ContinuousLinearMap.HilbertDual.toDualEquiv ℂ (Lp ℂ 2 μ)).symm η')‖
            ≤ ‖ξ‖ * ‖(ContinuousLinearMap.HilbertDual.toDualEquiv ℂ (Lp ℂ 2 μ)).symm η'‖ :=
              norm_leftRegularCoeffC0_le μ _ _
        _ = ‖ξ‖ * ‖η'‖ := by rw [LinearIsometryEquiv.norm_map]

private theorem leftRegularCoeffLinear_apply (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    (ξ : Lp ℂ 2 μ) (η' : ContinuousLinearMap.HilbertDual ℂ (Lp ℂ 2 μ)) :
    leftRegularCoeffLinear μ ξ η' =
      leftRegularCoeffC0 μ ξ ((ContinuousLinearMap.HilbertDual.toDualEquiv ℂ (Lp ℂ 2 μ)).symm η') :=
  (rfl)

private theorem norm_leftRegularCoeffLinear_le (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    (ξ : Lp ℂ 2 μ) :
    ‖leftRegularCoeffLinear μ ξ‖ ≤ ‖ξ‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg ξ) _

/-- Continuous `ℂ`-bilinear coefficient map
`Lp ℂ 2 μ →L[ℂ] ContinuousLinearMap.HilbertDual ℂ (Lp ℂ 2 μ) →L[ℂ] C₀(G, ℂ)` sending
`(ξ, toDualEquiv η) ↦ ξ *ₗ η`. -/
noncomputable def leftRegularCoeffBilinear (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] :
    Lp ℂ 2 μ →L[ℂ] ContinuousLinearMap.HilbertDual ℂ (Lp ℂ 2 μ) →L[ℂ] C₀(G, ℂ) :=
  LinearMap.mkContinuous
    { toFun := leftRegularCoeffLinear μ
      map_add' ξ₁ ξ₂ := by
        apply ContinuousLinearMap.ext; intro η'
        ext g
        simp [leftRegularCoeffLinear_apply, leftRegularCoeffC0_apply, inner_add_right]
      map_smul' c ξ := by
        apply ContinuousLinearMap.ext; intro η'
        ext g
        simp [leftRegularCoeffLinear_apply, leftRegularCoeffC0_apply, inner_smul_right] }
    1 fun ξ ↦ by
      rw [one_mul]
      exact norm_leftRegularCoeffLinear_le μ ξ

/-- Projective tensor product coefficient map `θ_λ : L²(G, μ) ⊗̂ L²(G, μ)* →L[ℂ] C₀(G, ℂ)`. -/
noncomputable def fourierCoeffMap (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] :
    TauCeti.CompletedProjectiveTensor ℂ (Lp ℂ 2 μ)
      (ContinuousLinearMap.HilbertDual ℂ (Lp ℂ 2 μ)) →L[ℂ] C₀(G, ℂ) :=
  TauCeti.CompletedProjectiveTensor.liftIsometry ℂ (Lp ℂ 2 μ)
    (ContinuousLinearMap.HilbertDual ℂ (Lp ℂ 2 μ)) C₀(G, ℂ) (leftRegularCoeffBilinear μ)

/-- Operator norm bound `‖fourierCoeffMap μ‖ ≤ 1`. -/
theorem norm_fourierCoeffMap_le (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] :
    ‖fourierCoeffMap μ‖ ≤ 1 := by
  rw [fourierCoeffMap, LinearIsometryEquiv.norm_map]
  exact LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Evaluation of `fourierCoeffMap μ` on an elementary tensor `ξ ⊗ₜ toDualEquiv η`. -/
@[grind =]
theorem fourierCoeffMap_tmul (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    (ξ η : Lp ℂ 2 μ) (g : G) :
    fourierCoeffMap μ
        (TauCeti.CompletedProjectiveTensor.tmulL ξ
          (ContinuousLinearMap.HilbertDual.toDualEquiv ℂ (Lp ℂ 2 μ) η)) g =
      ⟪η, μ.leftRegular ℂ ℂ 2 g ξ⟫_ℂ := by
  rw [fourierCoeffMap, TauCeti.CompletedProjectiveTensor.tmulL_apply,
    TauCeti.CompletedProjectiveTensor.liftIsometry_coe,
    TauCeti.ProjectiveTensor.liftIsometry_apply_tmul]
  change leftRegularCoeffC0 μ ξ
    ((ContinuousLinearMap.HilbertDual.toDualEquiv ℂ _).symm
      (ContinuousLinearMap.HilbertDual.toDualEquiv ℂ _ η)) g = _
  rw [LinearIsometryEquiv.symm_apply_apply, leftRegularCoeffC0_apply]

end LeftRegularCoeff

/-! ### Eymard's Fourier algebra `A(G)` -/

section FourierAlgebraDef

universe u

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]

/-- **Eymard's Fourier algebra `A(G)`** of a locally compact group `G` with left Haar
measure `μ`, realized as the range of `fourierCoeffMap μ` in `C₀(G, ℂ)` equipped with the
quotient Banach space norm of `CompletedProjectiveTensor / ker (fourierCoeffMap μ)`. -/
@[ext]
structure FourierAlgebra where
  /-- The underlying continuous function vanishing at infinity on `G`. -/
  toC0 : C₀(G, ℂ)
  /-- Membership in the image of `L²(G, μ) ⊗̂ L²(G, μ)*`. -/
  mem_range : toC0 ∈ Set.range (fourierCoeffMap μ)

end FourierAlgebraDef

namespace FourierAlgebra

section BanachSpace

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]

instance instCoeFun : CoeFun (FourierAlgebra G μ) (fun _ ↦ G → ℂ) where
  coe u g := u.toC0 g

@[simp, grind =]
theorem coe_apply (u : FourierAlgebra G μ) (g : G) : (u : G → ℂ) g = u.toC0 g := (rfl)

/-- Injectivity of the underlying `C₀(G, ℂ)` coercion `FourierAlgebra.toC0`. -/
theorem toC0_injective : Function.Injective (toC0 : FourierAlgebra G μ → C₀(G, ℂ)) :=
  fun _ _ ↦ FourierAlgebra.ext

noncomputable instance instAddCommGroup : AddCommGroup (FourierAlgebra G μ) where
  zero := ⟨0, ⟨0, map_zero _⟩⟩
  add u v := ⟨u.toC0 + v.toC0, by
    obtain ⟨x, hx⟩ := u.mem_range
    obtain ⟨y, hy⟩ := v.mem_range
    exact ⟨x + y, by rw [map_add, hx, hy]⟩⟩
  neg u := ⟨-u.toC0, by
    obtain ⟨x, hx⟩ := u.mem_range
    exact ⟨-x, by rw [map_neg, hx]⟩⟩
  sub u v := ⟨u.toC0 - v.toC0, by
    obtain ⟨x, hx⟩ := u.mem_range
    obtain ⟨y, hy⟩ := v.mem_range
    exact ⟨x - y, by rw [map_sub, hx, hy]⟩⟩
  nsmul n u := ⟨n • u.toC0, by
    obtain ⟨x, hx⟩ := u.mem_range
    exact ⟨n • x, by rw [map_nsmul, hx]⟩⟩
  zsmul z u := ⟨z • u.toC0, by
    obtain ⟨x, hx⟩ := u.mem_range
    exact ⟨z • x, by rw [map_zsmul, hx]⟩⟩
  add_assoc _ _ _ := FourierAlgebra.ext (add_assoc _ _ _)
  zero_add _ := FourierAlgebra.ext (zero_add _)
  add_zero _ := FourierAlgebra.ext (add_zero _)
  nsmul_zero _ := FourierAlgebra.ext (zero_smul ℕ _)
  nsmul_succ n u := FourierAlgebra.ext (succ_nsmul u.toC0 n)
  sub_eq_add_neg _ _ := FourierAlgebra.ext (sub_eq_add_neg _ _)
  zsmul_zero' _ := FourierAlgebra.ext (zero_zsmul _)
  zsmul_succ' n u := FourierAlgebra.ext (SubNegMonoid.zsmul_succ' n u.toC0)
  zsmul_neg' n u := FourierAlgebra.ext (SubNegMonoid.zsmul_neg' n u.toC0)
  neg_add_cancel _ := FourierAlgebra.ext (neg_add_cancel _)
  add_comm _ _ := FourierAlgebra.ext (add_comm _ _)

noncomputable instance instSMul : SMul ℂ (FourierAlgebra G μ) where
  smul c u := ⟨c • u.toC0, by
    obtain ⟨x, hx⟩ := u.mem_range
    exact ⟨c • x, by rw [map_smul, hx]⟩⟩

noncomputable instance instModule : Module ℂ (FourierAlgebra G μ) where
  one_smul u := FourierAlgebra.ext (one_smul ℂ u.toC0)
  mul_smul a b u := FourierAlgebra.ext (mul_smul a b u.toC0)
  smul_zero a := FourierAlgebra.ext (smul_zero a)
  smul_add a u v := FourierAlgebra.ext (smul_add a u.toC0 v.toC0)
  add_smul r s u := FourierAlgebra.ext (add_smul r s u.toC0)
  zero_smul u := FourierAlgebra.ext (zero_smul ℂ u.toC0)

@[simp, grind =] theorem toC0_zero : (0 : FourierAlgebra G μ).toC0 = 0 := rfl

@[simp, grind =] theorem toC0_add (u v : FourierAlgebra G μ) :
    (u + v).toC0 = u.toC0 + v.toC0 := rfl

@[simp, grind =] theorem toC0_neg (u : FourierAlgebra G μ) : (-u).toC0 = -u.toC0 := rfl

@[simp, grind =] theorem toC0_sub (u v : FourierAlgebra G μ) :
    (u - v).toC0 = u.toC0 - v.toC0 := rfl

@[simp, grind =] theorem toC0_smul (c : ℂ) (u : FourierAlgebra G μ) :
    (c • u).toC0 = c • u.toC0 := rfl

instance instIsClosedKer :
    IsClosed (LinearMap.ker (fourierCoeffMap μ).toLinearMap :
      Set (TauCeti.CompletedProjectiveTensor ℂ (Lp ℂ 2 μ)
        (ContinuousLinearMap.HilbertDual ℂ (Lp ℂ 2 μ)))) :=
  isClosed_eq (fourierCoeffMap μ).continuous continuous_const

/-- Canonical `ℂ`-linear bijection between the quotient Banach space
`CompletedProjectiveTensor / ker (fourierCoeffMap μ)` and `FourierAlgebra G μ`. -/
noncomputable def quotientLinearEquiv :
    (TauCeti.CompletedProjectiveTensor ℂ (Lp ℂ 2 μ)
      (ContinuousLinearMap.HilbertDual ℂ (Lp ℂ 2 μ)) ⧸
        LinearMap.ker (fourierCoeffMap μ).toLinearMap) ≃ₗ[ℂ] FourierAlgebra G μ :=
  let toAlg :
      (TauCeti.CompletedProjectiveTensor ℂ (Lp ℂ 2 μ)
        (ContinuousLinearMap.HilbertDual ℂ (Lp ℂ 2 μ))) →ₗ[ℂ] FourierAlgebra G μ :=
    { toFun x := ⟨fourierCoeffMap μ x, ⟨x, rfl⟩⟩
      map_add' x y := FourierAlgebra.ext (map_add (fourierCoeffMap μ) x y)
      map_smul' c x := by
        apply FourierAlgebra.ext
        change fourierCoeffMap μ (c • x) = (c • (⟨fourierCoeffMap μ x, ⟨x, rfl⟩⟩ :
          FourierAlgebra G μ)).toC0
        rw [toC0_smul, map_smul] }
  LinearEquiv.ofBijective
    (Submodule.liftQ (LinearMap.ker (fourierCoeffMap μ).toLinearMap) toAlg
      fun x hx ↦ FourierAlgebra.ext (by
        have hx0 : fourierCoeffMap μ x = 0 := LinearMap.mem_ker.mp hx
        exact hx0))
    ⟨fun q₁ q₂ h ↦ by
      induction q₁ using Submodule.Quotient.induction_on with
      | H x₁ =>
        induction q₂ using Submodule.Quotient.induction_on with
        | H x₂ =>
          rw [Submodule.Quotient.eq, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
            map_sub, sub_eq_zero]
          exact congrArg toC0 h,
     fun u ↦ by
      obtain ⟨x, hx⟩ := u.mem_range
      exact ⟨Submodule.Quotient.mk x, FourierAlgebra.ext hx⟩⟩

private theorem toC0_quotientLinearEquiv_mk
    (x : TauCeti.CompletedProjectiveTensor ℂ (Lp ℂ 2 μ)
      (ContinuousLinearMap.HilbertDual ℂ (Lp ℂ 2 μ))) :
    (quotientLinearEquiv (Submodule.Quotient.mk x)).toC0 = fourierCoeffMap μ x := (rfl)

private theorem norm_set_nonempty (u : FourierAlgebra G μ) :
    ((fun x ↦ ‖x‖) '' {x | fourierCoeffMap μ x = u.toC0}).Nonempty := by
  obtain ⟨x, hx⟩ := u.mem_range
  exact ⟨‖x‖, x, hx, rfl⟩

private theorem norm_set_bddBelow (u : FourierAlgebra G μ) :
    BddBelow ((fun x ↦ ‖x‖) '' {x | fourierCoeffMap μ x = u.toC0}) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨x, _, rfl⟩
  exact norm_nonneg x

private theorem norm_quotient_eq_sInf (u : FourierAlgebra G μ) :
    ‖quotientLinearEquiv.symm u‖ =
      sInf ((fun x ↦ ‖x‖) '' {x | fourierCoeffMap μ x = u.toC0}) := by
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (quotientLinearEquiv.symm u)
  have hxu : fourierCoeffMap μ x = u.toC0 := by
    have h := congrArg quotientLinearEquiv hx
    rw [LinearEquiv.apply_symm_apply] at h
    exact (toC0_quotientLinearEquiv_mk x).symm.trans (congrArg toC0 h)
  apply le_antisymm
  · refine le_csInf (norm_set_nonempty u) ?_
    rintro _ ⟨y, hy, rfl⟩
    have hmk :
        (Submodule.Quotient.mk y :
          TauCeti.CompletedProjectiveTensor ℂ (Lp ℂ 2 μ)
            (ContinuousLinearMap.HilbertDual ℂ (Lp ℂ 2 μ)) ⧸
              LinearMap.ker (fourierCoeffMap μ).toLinearMap) =
          Submodule.Quotient.mk x := by
      rw [Submodule.Quotient.eq, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub,
        sub_eq_zero, hy, hxu]
    rw [← hx, ← hmk]
    exact Submodule.Quotient.norm_mk_le _ y
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨y, hy_mk, hy_lt⟩ := Submodule.Quotient.norm_mk_lt (quotientLinearEquiv.symm u) hε
    have hyu : fourierCoeffMap μ y = u.toC0 := by
      have h := congrArg quotientLinearEquiv hy_mk
      rw [LinearEquiv.apply_symm_apply] at h
      exact (toC0_quotientLinearEquiv_mk y).symm.trans (congrArg toC0 h)
    exact (csInf_le (norm_set_bddBelow u) ⟨y, hyu, rfl⟩).trans hy_lt.le

private theorem sInf_norm_le_toC0 (u : FourierAlgebra G μ) :
    ‖u.toC0‖ ≤ sInf ((fun x ↦ ‖x‖) '' {x | fourierCoeffMap μ x = u.toC0}) := by
  refine le_csInf (norm_set_nonempty u) ?_
  rintro _ ⟨y, hy, rfl⟩
  rw [← hy]
  exact (ContinuousLinearMap.le_opNorm (fourierCoeffMap μ) y).trans
    ((mul_le_mul_of_nonneg_right (norm_fourierCoeffMap_le μ) (norm_nonneg y)).trans_eq
      (one_mul _))

private theorem sInf_norm_zero :
    sInf ((fun x ↦ ‖x‖) '' {x | fourierCoeffMap μ x = (0 : FourierAlgebra G μ).toC0}) = 0 := by
  apply le_antisymm
  · have hmem :
        (0 : ℝ) ∈ (fun x ↦ ‖x‖) '' {x | fourierCoeffMap μ x = (0 : FourierAlgebra G μ).toC0} :=
      ⟨0, map_zero _, norm_zero⟩
    exact csInf_le (norm_set_bddBelow 0) hmem
  · refine le_csInf (norm_set_nonempty 0) ?_
    rintro _ ⟨x, _, rfl⟩
    exact norm_nonneg x

private theorem sInf_norm_neg (u : FourierAlgebra G μ) :
    sInf ((fun x ↦ ‖x‖) '' {x | fourierCoeffMap μ x = (-u).toC0}) =
      sInf ((fun x ↦ ‖x‖) '' {x | fourierCoeffMap μ x = u.toC0}) := by
  congr 1
  ext r
  simp only [Set.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨-x, ?_, norm_neg x⟩
    change fourierCoeffMap μ (-x) = u.toC0
    have hx' : fourierCoeffMap μ x = (-u).toC0 := hx
    rw [map_neg, hx', toC0_neg, neg_neg]
  · rintro ⟨x, hx, rfl⟩
    refine ⟨-x, ?_, norm_neg x⟩
    change fourierCoeffMap μ (-x) = (-u).toC0
    have hx' : fourierCoeffMap μ x = u.toC0 := hx
    rw [map_neg, hx', toC0_neg]

private theorem sInf_norm_add_le (u v : FourierAlgebra G μ) :
    sInf ((fun x ↦ ‖x‖) '' {x | fourierCoeffMap μ x = (u + v).toC0}) ≤
      sInf ((fun x ↦ ‖x‖) '' {x | fourierCoeffMap μ x = u.toC0}) +
      sInf ((fun x ↦ ‖x‖) '' {x | fourierCoeffMap μ x = v.toC0}) := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨_, ⟨x, hx, rfl⟩, hlt_x⟩ :=
    (csInf_lt_iff (norm_set_bddBelow u) (norm_set_nonempty u)).mp (lt_add_of_pos_right _ hε2)
  obtain ⟨_, ⟨y, hy, rfl⟩, hlt_y⟩ :=
    (csInf_lt_iff (norm_set_bddBelow v) (norm_set_nonempty v)).mp (lt_add_of_pos_right _ hε2)
  have hxy : fourierCoeffMap μ (x + y) = (u + v).toC0 := by
    rw [map_add, hx, hy, toC0_add]
  have hle := csInf_le (norm_set_bddBelow (u + v)) ⟨x + y, hxy, rfl⟩
  calc
    sInf ((fun z ↦ ‖z‖) '' {z | fourierCoeffMap μ z = (u + v).toC0})
        ≤ ‖x + y‖ := hle
    _ ≤ ‖x‖ + ‖y‖ := norm_add_le x y
    _ ≤ (sInf ((fun z ↦ ‖z‖) '' {z | fourierCoeffMap μ z = u.toC0}) + ε / 2) +
          (sInf ((fun z ↦ ‖z‖) '' {z | fourierCoeffMap μ z = v.toC0}) + ε / 2) :=
        add_le_add hlt_x.le hlt_y.le
    _ = sInf ((fun z ↦ ‖z‖) '' {z | fourierCoeffMap μ z = u.toC0}) +
          sInf ((fun z ↦ ‖z‖) '' {z | fourierCoeffMap μ z = v.toC0}) + ε := by ring

private theorem sInf_norm_smul_le (c : ℂ) (u : FourierAlgebra G μ) :
    sInf ((fun x ↦ ‖x‖) '' {x | fourierCoeffMap μ x = (c • u).toC0}) ≤
      ‖c‖ * sInf ((fun x ↦ ‖x‖) '' {x | fourierCoeffMap μ x = u.toC0}) := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  by_cases hc : c = 0
  · subst hc
    rw [toC0_smul, zero_smul, norm_zero, zero_mul, zero_add]
    have h0 : sInf ((fun x ↦ ‖x‖) '' {x | fourierCoeffMap μ x = (0 : C₀(G, ℂ))}) = 0 :=
      sInf_norm_zero
    rw [h0]
    exact hε.le
  · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    have hδ : 0 < ε / ‖c‖ := div_pos hε hc_pos
    obtain ⟨_, ⟨x, hx, rfl⟩, hlt⟩ :=
      (csInf_lt_iff (norm_set_bddBelow u) (norm_set_nonempty u)).mp
        (lt_add_of_pos_right _ hδ)
    have hcx : fourierCoeffMap μ (c • x) = (c • u).toC0 := by
      rw [map_smul, hx, toC0_smul]
    have hle := csInf_le (norm_set_bddBelow (c • u)) ⟨c • x, hcx, rfl⟩
    calc
      sInf ((fun z ↦ ‖z‖) '' {z | fourierCoeffMap μ z = (c • u).toC0})
          ≤ ‖c • x‖ := hle
      _ = ‖c‖ * ‖x‖ := norm_smul c x
      _ ≤ ‖c‖ * (sInf ((fun z ↦ ‖z‖) '' {z | fourierCoeffMap μ z = u.toC0}) + ε / ‖c‖) :=
          mul_le_mul_of_nonneg_left hlt.le hc_pos.le
      _ = ‖c‖ * sInf ((fun z ↦ ‖z‖) '' {z | fourierCoeffMap μ z = u.toC0}) + ε := by
          rw [mul_add, mul_div_cancel₀ _ hc_pos.ne']

private theorem sInf_norm_smul (c : ℂ) (u : FourierAlgebra G μ) :
    sInf ((fun x ↦ ‖x‖) '' {x | fourierCoeffMap μ x = (c • u).toC0}) =
      ‖c‖ * sInf ((fun x ↦ ‖x‖) '' {x | fourierCoeffMap μ x = u.toC0}) := by
  by_cases hc : c = 0
  · subst hc
    rw [zero_smul, norm_zero, zero_mul, sInf_norm_zero]
  · apply le_antisymm (sInf_norm_smul_le c u)
    have h1 := sInf_norm_smul_le c⁻¹ (c • u)
    rw [inv_smul_smul₀ hc, norm_inv] at h1
    have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    have hmul := mul_le_mul_of_nonneg_left h1 hc_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul] at hmul

noncomputable instance instNorm : Norm (FourierAlgebra G μ) where
  norm u := sInf ((fun x ↦ ‖x‖) '' {x | fourierCoeffMap μ x = u.toC0})

private theorem norm_def (u : FourierAlgebra G μ) :
    ‖u‖ = sInf ((fun x ↦ ‖x‖) '' {x | fourierCoeffMap μ x = u.toC0}) := (rfl)

private theorem norm_eq_quotient (u : FourierAlgebra G μ) :
    ‖u‖ = ‖quotientLinearEquiv.symm u‖ :=
  (norm_quotient_eq_sInf u).symm

/-- `NormedSpace.Core` certificate for the quotient norm on `FourierAlgebra G μ`. -/
theorem normedSpaceCore : NormedSpace.Core ℂ (FourierAlgebra G μ) where
  norm_nonneg u := le_csInf (norm_set_nonempty u) (by rintro _ ⟨x, _, rfl⟩; exact norm_nonneg x)
  norm_smul c u := sInf_norm_smul c u
  norm_triangle u v := sInf_norm_add_le u v
  norm_eq_zero_iff u := by
    constructor
    · intro h
      have h0 : ‖u.toC0‖ ≤ 0 := (sInf_norm_le_toC0 u).trans_eq h
      exact FourierAlgebra.ext (norm_le_zero_iff.mp h0)
    · rintro rfl
      exact sInf_norm_zero

noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (FourierAlgebra G μ) :=
  NormedAddCommGroup.ofCore normedSpaceCore

noncomputable instance instNormedSpace : NormedSpace ℂ (FourierAlgebra G μ) :=
  NormedSpace.ofCore normedSpaceCore

/-- Isometric `ℂ`-linear equivalence between `FourierAlgebra G μ` and the quotient Banach space
`(L²(G, μ) ⊗̂ L²(G, μ)*) ⧸ ker(θ_λ)`. -/
noncomputable def quotientIsometryEquiv :
    FourierAlgebra G μ ≃ₗᵢ[ℂ]
      (TauCeti.CompletedProjectiveTensor ℂ (Lp ℂ 2 μ)
        (ContinuousLinearMap.HilbertDual ℂ (Lp ℂ 2 μ)) ⧸
          LinearMap.ker (fourierCoeffMap μ).toLinearMap) where
  toLinearEquiv := quotientLinearEquiv.symm
  norm_map' u := (norm_eq_quotient u).symm

noncomputable instance instCompleteSpace : CompleteSpace (FourierAlgebra G μ) :=
  (completeSpace_congr (e := quotientIsometryEquiv.toEquiv)
    quotientIsometryEquiv.isometry.isUniformEmbedding).mpr inferInstance

/-- The canonical quotient projection `CompletedProjectiveTensor →L[ℂ] FourierAlgebra G μ`. -/
noncomputable def mkQuotient :
    TauCeti.CompletedProjectiveTensor ℂ (Lp ℂ 2 μ)
      (ContinuousLinearMap.HilbertDual ℂ (Lp ℂ 2 μ)) →L[ℂ] FourierAlgebra G μ :=
  LinearMap.mkContinuous
    { toFun x := ⟨fourierCoeffMap μ x, ⟨x, rfl⟩⟩
      map_add' x y := FourierAlgebra.ext (map_add (fourierCoeffMap μ) x y)
      map_smul' c x := by
        apply FourierAlgebra.ext
        change fourierCoeffMap μ (c • x) = (c • (⟨fourierCoeffMap μ x, ⟨x, rfl⟩⟩ :
          FourierAlgebra G μ)).toC0
        rw [toC0_smul, map_smul] }
    1 fun x ↦ by
      rw [one_mul, norm_def]
      exact csInf_le (norm_set_bddBelow ⟨fourierCoeffMap μ x, ⟨x, rfl⟩⟩) ⟨x, rfl, rfl⟩

@[simp, grind =]
theorem toC0_mkQuotient
    (x : TauCeti.CompletedProjectiveTensor ℂ (Lp ℂ 2 μ)
      (ContinuousLinearMap.HilbertDual ℂ (Lp ℂ 2 μ))) :
    (mkQuotient x).toC0 = fourierCoeffMap μ x := (rfl)

/-- The isometric quotient equivalence maps `mkQuotient x` to the quotient class of `x`. -/
theorem quotientIsometryEquiv_mkQuotient
    (x : TauCeti.CompletedProjectiveTensor ℂ (Lp ℂ 2 μ)
      (ContinuousLinearMap.HilbertDual ℂ (Lp ℂ 2 μ))) :
    quotientIsometryEquiv (mkQuotient x) = Submodule.Quotient.mk x := by
  apply quotientIsometryEquiv.symm.injective
  rw [LinearIsometryEquiv.symm_apply_apply]
  exact FourierAlgebra.ext rfl

/-- Contractivity of the quotient projection `‖mkQuotient x‖ ≤ ‖x‖`. -/
theorem norm_mkQuotient_le
    (x : TauCeti.CompletedProjectiveTensor ℂ (Lp ℂ 2 μ)
      (ContinuousLinearMap.HilbertDual ℂ (Lp ℂ 2 μ))) :
    ‖mkQuotient x‖ ≤ ‖x‖ := by
  have hnorm :
      ‖(mkQuotient : TauCeti.CompletedProjectiveTensor ℂ (Lp ℂ 2 μ)
          (ContinuousLinearMap.HilbertDual ℂ (Lp ℂ 2 μ)) →L[ℂ] FourierAlgebra G μ)‖ ≤ 1 :=
    LinearMap.mkContinuous_norm_le _ zero_le_one _
  calc
    ‖mkQuotient x‖ ≤ ‖mkQuotient‖ * ‖x‖ := ContinuousLinearMap.le_opNorm mkQuotient x
    _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg x)
    _ = ‖x‖ := one_mul _

/-- Contractive injective `ℂ`-linear embedding `FourierAlgebra G μ →L[ℂ] C₀(G, ℂ)`. -/
noncomputable def toC0CLM : FourierAlgebra G μ →L[ℂ] C₀(G, ℂ) :=
  LinearMap.mkContinuous
    { toFun := toC0
      map_add' _ _ := rfl
      map_smul' _ _ := toC0_smul _ _ }
    1 fun u ↦ by
      rw [one_mul, norm_def]
      exact sInf_norm_le_toC0 u

/-- Sup-norm bound `‖u.toC0‖ ≤ ‖u‖` for every `u : FourierAlgebra G μ`. -/
theorem norm_toC0_le (u : FourierAlgebra G μ) : ‖u.toC0‖ ≤ ‖u‖ := by
  have hnorm : ‖(toC0CLM : FourierAlgebra G μ →L[ℂ] C₀(G, ℂ))‖ ≤ 1 :=
    LinearMap.mkContinuous_norm_le _ zero_le_one _
  calc
    ‖u.toC0‖ = ‖toC0CLM u‖ := rfl
    _ ≤ ‖(toC0CLM : FourierAlgebra G μ →L[ℂ] C₀(G, ℂ))‖ * ‖u‖ :=
      ContinuousLinearMap.le_opNorm toC0CLM u
    _ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg u)
    _ = ‖u‖ := one_mul _

/-- Pointwise evaluation bound `‖u g‖ ≤ ‖u‖` for every `u : FourierAlgebra G μ` and `g : G`. -/
theorem norm_apply_le (u : FourierAlgebra G μ) (g : G) : ‖u g‖ ≤ ‖u‖ :=
  (u.toC0.norm_coe_le_norm g).trans (norm_toC0_le u)

/-- Coefficient element `ξ *ₗ η` in `FourierAlgebra G μ` for `ξ, η : Lp ℂ 2 μ`. -/
noncomputable def coeff (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    (ξ η : Lp ℂ 2 μ) :
    FourierAlgebra G μ :=
  mkQuotient (TauCeti.CompletedProjectiveTensor.tmulL ξ
    (ContinuousLinearMap.HilbertDual.toDualEquiv ℂ (Lp ℂ 2 μ) η))

@[simp, grind =]
theorem coeff_apply (ξ η : Lp ℂ 2 μ) (g : G) :
    coeff μ ξ η g = ⟪η, μ.leftRegular ℂ ℂ 2 g ξ⟫_ℂ := by
  change (mkQuotient _).toC0 g = _
  rw [toC0_mkQuotient, fourierCoeffMap_tmul]

/-- Norm bound `‖FourierAlgebra.coeff μ ξ η‖ ≤ ‖ξ‖ * ‖η‖`. -/
theorem norm_coeff_le (ξ η : Lp ℂ 2 μ) : ‖coeff μ ξ η‖ ≤ ‖ξ‖ * ‖η‖ := by
  calc
    ‖coeff μ ξ η‖
        ≤ ‖TauCeti.CompletedProjectiveTensor.tmulL ξ
            (ContinuousLinearMap.HilbertDual.toDualEquiv ℂ (Lp ℂ 2 μ) η)‖ :=
          norm_mkQuotient_le _
    _ ≤ ‖ξ‖ * ‖ContinuousLinearMap.HilbertDual.toDualEquiv ℂ (Lp ℂ 2 μ) η‖ := by
          rw [TauCeti.CompletedProjectiveTensor.tmulL_apply]
          exact TauCeti.CompletedProjectiveTensor.norm_coe_tmul_le
            ξ (ContinuousLinearMap.HilbertDual.toDualEquiv ℂ (Lp ℂ 2 μ) η)
    _ = ‖ξ‖ * ‖η‖ := by rw [LinearIsometryEquiv.norm_map]

/-- The `ℂ`-linear span of coefficient functions `coeff μ ξ η` is norm-dense in
`FourierAlgebra G μ`. -/
theorem dense_span_coeff :
    Dense (Submodule.span ℂ {u : FourierAlgebra G μ | ∃ ξ η : Lp ℂ 2 μ, u = coeff μ ξ η} :
      Set (FourierAlgebra G μ)) := by
  rw [Metric.dense_iff]
  intro u ε hε
  obtain ⟨x, hx⟩ := u.mem_range
  have hu : u = mkQuotient x := FourierAlgebra.ext (hx.symm.trans (toC0_mkQuotient x).symm)
  let S₀ : Submodule ℂ (TauCeti.CompletedProjectiveTensor ℂ (Lp ℂ 2 μ)
      (ContinuousLinearMap.HilbertDual ℂ (Lp ℂ 2 μ))) :=
    Submodule.span ℂ {z | ∃ (ξ : Lp ℂ 2 μ) (η' : ContinuousLinearMap.HilbertDual ℂ (Lp ℂ 2 μ)),
      z = TauCeti.CompletedProjectiveTensor.tmulL ξ η'}
  have hS₀_dense : Dense (S₀ : Set (TauCeti.CompletedProjectiveTensor ℂ (Lp ℂ 2 μ)
      (ContinuousLinearMap.HilbertDual ℂ (Lp ℂ 2 μ)))) := by
    rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]
    intro z
    induction z using UniformSpace.Completion.induction_on with
    | hp => exact isClosed_closure
    | ih w =>
      refine subset_closure ?_
      induction w with
      | mk t =>
        induction t using TensorProduct.inductionOn with
        | tmul ξ η' =>
          exact Submodule.subset_span
            ⟨ξ, η', (TauCeti.CompletedProjectiveTensor.tmulL_apply ξ η').symm⟩
        | add t₁ t₂ ih₁ ih₂ =>
          have hadd_mk :
              (⟨t₁ + t₂⟩ : TauCeti.ProjectiveTensor ℂ (Lp ℂ 2 μ)
                (ContinuousLinearMap.HilbertDual ℂ (Lp ℂ 2 μ))) = ⟨t₁⟩ + ⟨t₂⟩ := by
            apply (TauCeti.ProjectiveTensor.addEquiv ℂ (Lp ℂ 2 μ)
              (ContinuousLinearMap.HilbertDual ℂ (Lp ℂ 2 μ))).injective
            rw [map_add, TauCeti.ProjectiveTensor.addEquiv_apply,
              TauCeti.ProjectiveTensor.addEquiv_apply,
              TauCeti.ProjectiveTensor.addEquiv_apply]
          change ((⟨t₁ + t₂⟩ : TauCeti.ProjectiveTensor ℂ (Lp ℂ 2 μ)
              (ContinuousLinearMap.HilbertDual ℂ (Lp ℂ 2 μ))) :
            TauCeti.CompletedProjectiveTensor ℂ (Lp ℂ 2 μ)
              (ContinuousLinearMap.HilbertDual ℂ (Lp ℂ 2 μ))) ∈ S₀
          rw [hadd_mk, UniformSpace.Completion.coe_add]
          exact Submodule.add_mem S₀ ih₁ ih₂
  obtain ⟨y, hy_ball, hyS⟩ := Metric.dense_iff.mp hS₀_dense x ε hε
  refine ⟨mkQuotient y, ?_, ?_⟩
  · rw [Metric.mem_ball] at hy_ball ⊢
    rw [dist_eq_norm] at hy_ball
    rw [dist_eq_norm, hu, ← map_sub]
    exact (norm_mkQuotient_le (y - x)).trans_lt hy_ball
  · refine Submodule.span_induction (p := fun w _ ↦
        mkQuotient w ∈ Submodule.span ℂ
          {u : FourierAlgebra G μ | ∃ ξ η : Lp ℂ 2 μ, u = coeff μ ξ η})
      ?_ ?_ ?_ ?_ hyS
    · rintro _ ⟨ξ, η', rfl⟩
      let η : Lp ℂ 2 μ := (ContinuousLinearMap.HilbertDual.toDualEquiv ℂ (Lp ℂ 2 μ)).symm η'
      have hη : ContinuousLinearMap.HilbertDual.toDualEquiv ℂ (Lp ℂ 2 μ) η = η' :=
        LinearIsometryEquiv.apply_symm_apply _ _
      rw [← hη]
      exact Submodule.subset_span ⟨ξ, η, rfl⟩
    · rw [map_zero]
      exact Submodule.zero_mem _
    · intro _ _ _ _ h1 h2
      rw [map_add]
      exact Submodule.add_mem _ h1 h2
    · intro c _ _ h1
      rw [map_smul]
      exact Submodule.smul_mem _ c h1

private noncomputable def conjLp {α : Type*} [MeasurableSpace α] {ν : Measure α}
    (ξ : Lp ℂ 2 ν) : Lp ℂ 2 ν :=
  (RCLike.conjCLE (K := ℂ)).toContinuousLinearMap.compLp ξ

private theorem coeFn_conjLp {α : Type*} [MeasurableSpace α] {ν : Measure α}
    (ξ : Lp ℂ 2 ν) :
    (conjLp ξ : α → ℂ) =ᵐ[ν] fun s ↦ starRingEnd ℂ (ξ s) :=
  (RCLike.conjCLE (K := ℂ)).toContinuousLinearMap.coeFn_compLp ξ

private theorem conjLp_add {α : Type*} [MeasurableSpace α] {ν : Measure α}
    (ξ₁ ξ₂ : Lp ℂ 2 ν) :
    conjLp (ξ₁ + ξ₂) = conjLp ξ₁ + conjLp ξ₂ := by
  rw [Lp.ext_iff]
  filter_upwards [coeFn_conjLp (ξ₁ + ξ₂), Lp.coeFn_add ξ₁ ξ₂,
    Lp.coeFn_add (conjLp ξ₁) (conjLp ξ₂), coeFn_conjLp ξ₁, coeFn_conjLp ξ₂] with s h1 h2 h3 h4 h5
  rw [h1, h2, Pi.add_apply, map_add, h3, Pi.add_apply, h4, h5]

private theorem conjLp_smul {α : Type*} [MeasurableSpace α] {ν : Measure α}
    (c : ℂ) (ξ : Lp ℂ 2 ν) :
    conjLp (c • ξ) = starRingEnd ℂ c • conjLp ξ := by
  rw [Lp.ext_iff]
  filter_upwards [coeFn_conjLp (c • ξ), Lp.coeFn_smul c ξ,
    Lp.coeFn_smul (starRingEnd ℂ c) (conjLp ξ), coeFn_conjLp ξ] with s h1 h2 h3 h4
  rw [h1, h2, Pi.smul_apply, smul_eq_mul, map_mul, h3, Pi.smul_apply, smul_eq_mul, h4]

private theorem norm_conjLp {α : Type*} [MeasurableSpace α] {ν : Measure α}
    (ξ : Lp ℂ 2 ν) : ‖conjLp ξ‖ = ‖ξ‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  congr 1
  refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
  filter_upwards [coeFn_conjLp ξ] with s hs
  rw [hs, RCLike.norm_conj]

/-- For any locally compact group (note that `⟪η, λ(g⁻¹) ξ⟫ = ⟪conjLp ξ, λ(g) (conjLp η)⟫`),
the check map `u ↦ u(·⁻¹)` preserves `FourierAlgebra G μ`. -/
noncomputable def check (u : FourierAlgebra G μ) : FourierAlgebra G μ where
  toC0 := ZeroAtInftyContinuousMap.check u.toC0
  mem_range := by
    obtain ⟨x, hx⟩ := u.mem_range
    let fSwap : Lp ℂ 2 μ →L[ℂ] ContinuousLinearMap.HilbertDual ℂ (Lp ℂ 2 μ) :=
      LinearMap.mkContinuous
        { toFun ξ := ContinuousLinearMap.HilbertDual.toDualEquiv ℂ (Lp ℂ 2 μ) (conjLp ξ)
          map_add' ξ₁ ξ₂ := by simp [conjLp_add]
          map_smul' c ξ := by
            simp only [conjLp_smul, map_smulₛₗ, RingHomCompTriple.comp_apply,
              RingHom.id_apply] }
        1 fun ξ ↦ by
          change ‖ContinuousLinearMap.HilbertDual.toDualEquiv ℂ (Lp ℂ 2 μ) (conjLp ξ)‖ ≤ 1 * ‖ξ‖
          rw [one_mul, LinearIsometryEquiv.norm_map, norm_conjLp]
    let gSwap : ContinuousLinearMap.HilbertDual ℂ (Lp ℂ 2 μ) →L[ℂ] Lp ℂ 2 μ :=
      LinearMap.mkContinuous
        { toFun η' := conjLp ((ContinuousLinearMap.HilbertDual.toDualEquiv ℂ (Lp ℂ 2 μ)).symm η')
          map_add' η₁' η₂' := by simp [conjLp_add]
          map_smul' c η' := by
            simp only [map_smulₛₗ, conjLp_smul, RingHom.id_apply, starRingEnd_self_apply] }
        1 fun η' ↦ by
          change ‖conjLp ((ContinuousLinearMap.HilbertDual.toDualEquiv ℂ (Lp ℂ 2 μ)).symm η')‖ ≤
            1 * ‖η'‖
          rw [one_mul, norm_conjLp, LinearIsometryEquiv.norm_map]
    let commCLM := (TauCeti.CompletedProjectiveTensor.comm ℂ
      (ContinuousLinearMap.HilbertDual ℂ (Lp ℂ 2 μ))
      (Lp ℂ 2 μ)).toLinearIsometry.toContinuousLinearMap
    let swapTensor :
        TauCeti.CompletedProjectiveTensor ℂ (Lp ℂ 2 μ)
          (ContinuousLinearMap.HilbertDual ℂ (Lp ℂ 2 μ)) →L[ℂ]
        TauCeti.CompletedProjectiveTensor ℂ (Lp ℂ 2 μ)
          (ContinuousLinearMap.HilbertDual ℂ (Lp ℂ 2 μ)) :=
      commCLM.comp (TauCeti.CompletedProjectiveTensor.mapL fSwap gSwap)
    let checkC0 : C₀(G, ℂ) →L[ℂ] C₀(G, ℂ) :=
      LinearMap.mkContinuous
        { toFun f := ZeroAtInftyContinuousMap.check f
          map_add' _ _ := rfl
          map_smul' _ _ := by ext g; rfl }
        1 fun f ↦ by
          rw [one_mul, _root_.ZeroAtInftyContinuousMap.norm_le (norm_nonneg f)]
          intro g
          exact f.norm_coe_le_norm g⁻¹
    refine ⟨swapTensor x, ?_⟩
    have heq : (fourierCoeffMap μ).comp swapTensor = checkC0.comp (fourierCoeffMap μ) := by
      apply TauCeti.CompletedProjectiveTensor.continuousLinearMap_ext
      intro ξ η'
      let η : Lp ℂ 2 μ := (ContinuousLinearMap.HilbertDual.toDualEquiv ℂ (Lp ℂ 2 μ)).symm η'
      have hη : ContinuousLinearMap.HilbertDual.toDualEquiv ℂ (Lp ℂ 2 μ) η = η' :=
        LinearIsometryEquiv.apply_symm_apply _ _
      rw [← hη]
      ext g
      have hswap_tmul :
          swapTensor
            ((⟨ξ ⊗ₜ[ℂ] ContinuousLinearMap.HilbertDual.toDualEquiv ℂ (Lp ℂ 2 μ) η⟩ :
              TauCeti.ProjectiveTensor ℂ (Lp ℂ 2 μ)
                (ContinuousLinearMap.HilbertDual ℂ (Lp ℂ 2 μ))) :
              TauCeti.CompletedProjectiveTensor ℂ (Lp ℂ 2 μ)
                (ContinuousLinearMap.HilbertDual ℂ (Lp ℂ 2 μ))) =
            ((⟨gSwap (ContinuousLinearMap.HilbertDual.toDualEquiv ℂ (Lp ℂ 2 μ) η) ⊗ₜ[ℂ]
                fSwap ξ⟩ :
              TauCeti.ProjectiveTensor ℂ (Lp ℂ 2 μ)
                (ContinuousLinearMap.HilbertDual ℂ (Lp ℂ 2 μ))) :
              TauCeti.CompletedProjectiveTensor ℂ (Lp ℂ 2 μ)
                (ContinuousLinearMap.HilbertDual ℂ (Lp ℂ 2 μ))) := by
        simp only [swapTensor, commCLM, ContinuousLinearMap.comp_apply,
          TauCeti.CompletedProjectiveTensor.mapL_coe,
          LinearIsometry.coe_toContinuousLinearMap,
          LinearIsometryEquiv.coe_toLinearIsometry,
          TauCeti.CompletedProjectiveTensor.comm_coe,
          TauCeti.ProjectiveTensor.mapL_tmul,
          TauCeti.ProjectiveTensor.comm_tmul]
      simp only [ContinuousLinearMap.comp_apply, hswap_tmul]
      rw [fourierCoeffMap, TauCeti.CompletedProjectiveTensor.liftIsometry_coe,
        TauCeti.ProjectiveTensor.liftIsometry_apply_tmul,
        TauCeti.CompletedProjectiveTensor.liftIsometry_coe,
        TauCeti.ProjectiveTensor.liftIsometry_apply_tmul]
      have hlhs :
          (leftRegularCoeffBilinear μ)
              (gSwap (ContinuousLinearMap.HilbertDual.toDualEquiv ℂ (Lp ℂ 2 μ) η))
              (fSwap ξ) g =
            leftRegularCoeffC0 μ (conjLp η) (conjLp ξ) g := by
        simp only [fSwap, gSwap, leftRegularCoeffBilinear, leftRegularCoeffLinear,
          LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
          LinearIsometryEquiv.symm_apply_apply]
      have hrhs :
          checkC0
              ((leftRegularCoeffBilinear μ) ξ
                ((ContinuousLinearMap.HilbertDual.toDualEquiv ℂ (Lp ℂ 2 μ)) η)) g =
            leftRegularCoeffC0 μ ξ η g⁻¹ := by
        change ZeroAtInftyContinuousMap.check
            ((leftRegularCoeffBilinear μ) ξ
              ((ContinuousLinearMap.HilbertDual.toDualEquiv ℂ (Lp ℂ 2 μ)) η)) g = _
        rw [ZeroAtInftyContinuousMap.check_apply]
        simp only [leftRegularCoeffBilinear, leftRegularCoeffLinear,
          LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
          LinearIsometryEquiv.symm_apply_apply]
      rw [hlhs, hrhs]
      simp only [leftRegularCoeffC0_apply]
      have hunit :=
        (MeasureTheory.Measure.isUnitary_leftRegular (μ := μ) (𝕜 := ℂ) (E := ℂ)).inner_map_map
          g (conjLp η) (μ.leftRegular ℂ ℂ 2 g⁻¹ (conjLp ξ))
      have hcancel :
          μ.leftRegular ℂ ℂ 2 g (μ.leftRegular ℂ ℂ 2 g⁻¹ (conjLp ξ)) = conjLp ξ :=
        Representation.self_inv_apply (μ.leftRegular ℂ ℂ 2).toRepresentation g (conjLp ξ)
      rw [hcancel] at hunit
      have hsymm :
          ⟪conjLp ξ, μ.leftRegular ℂ ℂ 2 g (conjLp η)⟫_ℂ =
            starRingEnd ℂ ⟪conjLp η, μ.leftRegular ℂ ℂ 2 g⁻¹ (conjLp ξ)⟫_ℂ := by
        rw [← inner_conj_symm, hunit]
      rw [hsymm, L2.inner_def, L2.inner_def, ← integral_conj]
      refine integral_congr_ae ?_
      have hξ_shift :=
        (MeasureTheory.measurePreserving_mul_left μ g).quasiMeasurePreserving.ae_eq_comp
          (coeFn_conjLp ξ)
      filter_upwards [
        coeFn_conjLp η,
        MeasureTheory.Measure.coeFn_leftRegular μ (𝕜 := ℂ) (E := ℂ) (p := 2) g⁻¹ (conjLp ξ),
        hξ_shift,
        MeasureTheory.Measure.coeFn_leftRegular μ (𝕜 := ℂ) (E := ℂ) (p := 2) g⁻¹ ξ]
        with s hs1 hs2 hs3 hs4
      have hinv : (g⁻¹)⁻¹ * s = g * s := by rw [inv_inv]
      have hs3' : (conjLp ξ : G → ℂ) (g * s) = starRingEnd ℂ (ξ (g * s)) := hs3
      have hs2' : (μ.leftRegular ℂ ℂ 2 g⁻¹ (conjLp ξ)) s = starRingEnd ℂ (ξ (g * s)) :=
        hs2.trans ((congrArg (conjLp ξ : G → ℂ) hinv).trans hs3')
      have hs4' : (μ.leftRegular ℂ ℂ 2 g⁻¹ ξ) s = ξ (g * s) :=
        hs4.trans (congrArg ξ hinv)
      rw [hs1, hs2', hs4']
      simp [RCLike.inner_apply]
    have h1 := DFunLike.congr_fun heq x
    simp only [ContinuousLinearMap.comp_apply] at h1
    rw [h1, hx]
    rfl

@[simp, grind =]
theorem check_apply (u : FourierAlgebra G μ) (g : G) :
    u.check g = u g⁻¹ := by
  change (ZeroAtInftyContinuousMap.check u.toC0) g = u.toC0 g⁻¹
  rw [ZeroAtInftyContinuousMap.check_apply]

@[simp, grind =]
theorem check_check (u : FourierAlgebra G μ) :
    u.check.check = u := by
  ext g
  simp

end BanachSpace

section Transport

universe u₁ u₂

variable {G₁ : Type u₁} [Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁]
  [LocallyCompactSpace G₁] [MeasurableSpace G₁] [BorelSpace G₁]
  {μ₁ : Measure G₁} [μ₁.IsHaarMeasure] [μ₁.Regular]
  {G₂ : Type u₂} [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂]
  [LocallyCompactSpace G₂] [MeasurableSpace G₂] [BorelSpace G₂]
  {μ₂ : Measure G₂} [μ₂.IsHaarMeasure] [μ₂.Regular]

omit [Group G₁] [IsTopologicalGroup G₁] [LocallyCompactSpace G₁]
  [μ₁.IsHaarMeasure] [μ₁.Regular] [Group G₂] [IsTopologicalGroup G₂]
  [LocallyCompactSpace G₂] [μ₂.IsHaarMeasure] [μ₂.Regular] in
private theorem memLp_comp_scale (e : G₁ ≃ₜ G₂) {c : ℝ} (_hc : 0 < c)
    (hmap : Measure.map e μ₁ = ENNReal.ofReal c • μ₂) (ξ : Lp ℂ 2 μ₂) :
    MemLp (fun x : G₁ ↦ (ξ : G₂ → ℂ) (e x)) 2 μ₁ :=
  ((Lp.memLp ξ).smul_measure ENNReal.ofReal_ne_top).comp_measurePreserving
    ⟨e.continuous.measurable, hmap⟩

omit [Group G₁] [IsTopologicalGroup G₁] [LocallyCompactSpace G₁]
  [μ₁.IsHaarMeasure] [μ₁.Regular] [Group G₂] [IsTopologicalGroup G₂]
  [LocallyCompactSpace G₂] [μ₂.IsHaarMeasure] [μ₂.Regular] in
private noncomputable def scalePullbackLpLM (e : G₁ ≃ₜ G₂) {c : ℝ} (hc : 0 < c)
    (hmap : Measure.map e μ₁ = ENNReal.ofReal c • μ₂) :
    Lp ℂ 2 μ₂ →ₗ[ℂ] Lp ℂ 2 μ₁ where
  toFun ξ := ((Real.sqrt c)⁻¹ : ℂ) • (memLp_comp_scale e hc hmap ξ).toLp (fun x ↦ ξ (e x))
  map_add' ξ₁ ξ₂ := by
    have hmp : MeasurePreserving e μ₁ (ENNReal.ofReal c • μ₂) := ⟨e.continuous.measurable, hmap⟩
    have hae_add : (ξ₁ + ξ₂ : Lp ℂ 2 μ₂) =ᵐ[ENNReal.ofReal c • μ₂] fun y ↦ ξ₁ y + ξ₂ y :=
      (Lp.coeFn_add ξ₁ ξ₂).filter_mono (Measure.ae_smul_measure_le _)
    rw [← smul_add, Lp.ext_iff]
    filter_upwards [Lp.coeFn_smul ((Real.sqrt c)⁻¹ : ℂ)
        ((memLp_comp_scale e hc hmap (ξ₁ + ξ₂)).toLp _),
      Lp.coeFn_smul ((Real.sqrt c)⁻¹ : ℂ)
        ((memLp_comp_scale e hc hmap ξ₁).toLp _ + (memLp_comp_scale e hc hmap ξ₂).toLp _),
      Lp.coeFn_add ((memLp_comp_scale e hc hmap ξ₁).toLp _)
        ((memLp_comp_scale e hc hmap ξ₂).toLp _),
      (memLp_comp_scale e hc hmap (ξ₁ + ξ₂)).coeFn_toLp,
      (memLp_comp_scale e hc hmap ξ₁).coeFn_toLp,
      (memLp_comp_scale e hc hmap ξ₂).coeFn_toLp,
      hmp.quasiMeasurePreserving.ae_eq_comp hae_add]
      with x hs1 hs2 hadd h12 h1 h2 hcomp
    rw [hs1, hs2, Pi.smul_apply, Pi.smul_apply, hadd, Pi.add_apply, h12, h1, h2]
    have hcomp' : (ξ₁ + ξ₂ : Lp ℂ 2 μ₂) (e x) = ξ₁ (e x) + ξ₂ (e x) := hcomp
    rw [hcomp']
  map_smul' r ξ := by
    have hmp : MeasurePreserving e μ₁ (ENNReal.ofReal c • μ₂) := ⟨e.continuous.measurable, hmap⟩
    have hae_smul : (r • ξ : Lp ℂ 2 μ₂) =ᵐ[ENNReal.ofReal c • μ₂] fun y ↦ r • ξ y :=
      (Lp.coeFn_smul r ξ).filter_mono (Measure.ae_smul_measure_le _)
    rw [RingHom.id_apply, Lp.ext_iff]
    filter_upwards [Lp.coeFn_smul ((Real.sqrt c)⁻¹ : ℂ)
        ((memLp_comp_scale e hc hmap (r • ξ)).toLp _),
      Lp.coeFn_smul r
        (((Real.sqrt c)⁻¹ : ℂ) • (memLp_comp_scale e hc hmap ξ).toLp _),
      Lp.coeFn_smul ((Real.sqrt c)⁻¹ : ℂ) ((memLp_comp_scale e hc hmap ξ).toLp _),
      (memLp_comp_scale e hc hmap (r • ξ)).coeFn_toLp,
      (memLp_comp_scale e hc hmap ξ).coeFn_toLp,
      hmp.quasiMeasurePreserving.ae_eq_comp hae_smul]
      with x hs1 hsr hs2 hrξ hξ hcomp
    rw [hs1, hsr, Pi.smul_apply, Pi.smul_apply, hs2, Pi.smul_apply, hrξ, hξ]
    have hcomp' : (r • ξ : Lp ℂ 2 μ₂) (e x) = r • ξ (e x) := hcomp
    rw [hcomp']
    simp only [smul_eq_mul]
    ring

omit [Group G₁] [IsTopologicalGroup G₁] [LocallyCompactSpace G₁]
  [μ₁.IsHaarMeasure] [μ₁.Regular] [Group G₂] [IsTopologicalGroup G₂]
  [LocallyCompactSpace G₂] [μ₂.IsHaarMeasure] [μ₂.Regular] in
private noncomputable def scalePullbackLpLI (e : G₁ ≃ₜ G₂) {c : ℝ} (hc : 0 < c)
    (hmap : Measure.map e μ₁ = ENNReal.ofReal c • μ₂) :
    Lp ℂ 2 μ₂ →ₗᵢ[ℂ] Lp ℂ 2 μ₁ :=
  { scalePullbackLpLM e hc hmap with
    norm_map' ξ := by
      change ‖((Real.sqrt c)⁻¹ : ℂ) • (memLp_comp_scale e hc hmap ξ).toLp (fun x ↦ ξ (e x))‖ = ‖ξ‖
      have hc_ne : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
      have hmp : MeasurePreserving e μ₁ (ENNReal.ofReal c • μ₂) := ⟨e.continuous.measurable, hmap⟩
      have hsqrt_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
      have hcomp_norm : eLpNorm (fun x : G₁ ↦ (ξ : G₂ → ℂ) (e x)) 2 μ₁ =
          eLpNorm (ξ : G₂ → ℂ) 2 (ENNReal.ofReal c • μ₂) :=
        eLpNorm_comp_measurePreserving
          ((Lp.aestronglyMeasurable ξ).smul_measure (ENNReal.ofReal c)) hmp
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hsqrt_pos.le,
        Lp.norm_def, Lp.norm_def,
        eLpNorm_congr_ae (memLp_comp_scale e hc hmap ξ).coeFn_toLp,
        hcomp_norm, eLpNorm_smul_measure_of_ne_zero hc_ne]
      have hhalf : ((1 : ℝ≥0∞) / 2).toReal = 1 / 2 := by norm_num
      simp only [smul_eq_mul, ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
        ENNReal.toReal_ofReal hc.le, hhalf]
      rw [← Real.sqrt_eq_rpow, ← mul_assoc, inv_mul_cancel₀ hsqrt_pos.ne', one_mul] }

omit [Group G₁] [IsTopologicalGroup G₁] [LocallyCompactSpace G₁]
  [μ₁.IsHaarMeasure] [μ₁.Regular] [Group G₂] [IsTopologicalGroup G₂]
  [LocallyCompactSpace G₂] [μ₂.IsHaarMeasure] [μ₂.Regular] in
private theorem coeFn_scalePullbackLpLI (e : G₁ ≃ₜ G₂) {c : ℝ} (hc : 0 < c)
    (hmap : Measure.map e μ₁ = ENNReal.ofReal c • μ₂) (ξ : Lp ℂ 2 μ₂) :
    (scalePullbackLpLI e hc hmap ξ : G₁ → ℂ) =ᵐ[μ₁]
      fun x ↦ ((Real.sqrt c)⁻¹ : ℂ) * ξ (e x) := by
  filter_upwards [Lp.coeFn_smul ((Real.sqrt c)⁻¹ : ℂ)
      ((memLp_comp_scale e hc hmap ξ).toLp _),
    (memLp_comp_scale e hc hmap ξ).coeFn_toLp] with x hx1 hx2
  change (((Real.sqrt c)⁻¹ : ℂ) • (memLp_comp_scale e hc hmap ξ).toLp (fun x ↦ ξ (e x)) :
    Lp ℂ 2 μ₁) x = _
  rw [hx1, Pi.smul_apply, hx2, smul_eq_mul]

private noncomputable def scalePullbackTensorCLM (e : G₁ ≃ₜ* G₂) {c : ℝ} (hc : 0 < c)
    (hmap : Measure.map e μ₁ = ENNReal.ofReal c • μ₂) :
    TauCeti.CompletedProjectiveTensor ℂ (Lp ℂ 2 μ₂)
      (ContinuousLinearMap.HilbertDual ℂ (Lp ℂ 2 μ₂)) →L[ℂ]
    TauCeti.CompletedProjectiveTensor ℂ (Lp ℂ 2 μ₁)
      (ContinuousLinearMap.HilbertDual ℂ (Lp ℂ 2 μ₁)) :=
  let fLp := (scalePullbackLpLI (μ₁ := μ₁) (μ₂ := μ₂) e.toHomeomorph hc hmap).toContinuousLinearMap
  let d₁ := ContinuousLinearMap.HilbertDual.toDualEquiv ℂ (Lp ℂ 2 μ₁)
  let d₂ := ContinuousLinearMap.HilbertDual.toDualEquiv ℂ (Lp ℂ 2 μ₂)
  TauCeti.CompletedProjectiveTensor.mapL fLp
    (d₁.toLinearIsometry.toContinuousLinearMap.comp
      (fLp.comp d₂.symm.toLinearIsometry.toContinuousLinearMap))

omit [IsTopologicalGroup G₁] [LocallyCompactSpace G₁] [μ₁.IsHaarMeasure] [μ₁.Regular]
  [IsTopologicalGroup G₂] [LocallyCompactSpace G₂] [μ₂.IsHaarMeasure] [μ₂.Regular] in
private theorem norm_scalePullbackTensorCLM_le (e : G₁ ≃ₜ* G₂) {c : ℝ} (hc : 0 < c)
    (hmap : Measure.map e μ₁ = ENNReal.ofReal c • μ₂) :
    ‖scalePullbackTensorCLM (μ₁ := μ₁) (μ₂ := μ₂) e hc hmap‖ ≤ 1 := by
  let fLp := (scalePullbackLpLI (μ₁ := μ₁) (μ₂ := μ₂) e.toHomeomorph hc hmap).toContinuousLinearMap
  let d₁ := ContinuousLinearMap.HilbertDual.toDualEquiv ℂ (Lp ℂ 2 μ₁)
  let d₂ := ContinuousLinearMap.HilbertDual.toDualEquiv ℂ (Lp ℂ 2 μ₂)
  let gLp : ContinuousLinearMap.HilbertDual ℂ (Lp ℂ 2 μ₂) →L[ℂ]
      ContinuousLinearMap.HilbertDual ℂ (Lp ℂ 2 μ₁) :=
    d₁.toLinearIsometry.toContinuousLinearMap.comp
      (fLp.comp d₂.symm.toLinearIsometry.toContinuousLinearMap)
  have hf_le : ‖fLp‖ ≤ 1 := LinearIsometry.norm_toContinuousLinearMap_le _
  have hg_le : ‖gLp‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun η' ↦ ?_
    rw [one_mul]
    simp only [gLp, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.norm_map, fLp]
    rw [LinearIsometry.norm_map, LinearIsometryEquiv.norm_map]
  exact (TauCeti.CompletedProjectiveTensor.norm_mapL_le fLp gLp).trans
    ((mul_le_mul hf_le hg_le (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))

private theorem fourierCoeffMap_scalePullbackTensorCLM (e : G₁ ≃ₜ* G₂) {c : ℝ} (hc : 0 < c)
    (hmap : Measure.map e μ₁ = ENNReal.ofReal c • μ₂)
    (z : TauCeti.CompletedProjectiveTensor ℂ (Lp ℂ 2 μ₂)
      (ContinuousLinearMap.HilbertDual ℂ (Lp ℂ 2 μ₂))) :
    fourierCoeffMap μ₁ (scalePullbackTensorCLM e hc hmap z) =
      (fourierCoeffMap μ₂ z).comp e.toHomeomorph.toCocompactMap := by
  let fLp := (scalePullbackLpLI (μ₁ := μ₁) (μ₂ := μ₂) e.toHomeomorph hc hmap).toContinuousLinearMap
  let d₁ := ContinuousLinearMap.HilbertDual.toDualEquiv ℂ (Lp ℂ 2 μ₁)
  let d₂ := ContinuousLinearMap.HilbertDual.toDualEquiv ℂ (Lp ℂ 2 μ₂)
  let compC0 : C₀(G₂, ℂ) →L[ℂ] C₀(G₁, ℂ) :=
    LinearMap.mkContinuous
      { toFun φ := φ.comp e.toHomeomorph.toCocompactMap
        map_add' _ _ := rfl
        map_smul' _ _ := rfl }
      1 fun φ ↦ by
        rw [one_mul, _root_.ZeroAtInftyContinuousMap.norm_le (norm_nonneg φ)]
        intro x
        exact φ.norm_coe_le_norm (e x)
  have heq : (fourierCoeffMap μ₁).comp (scalePullbackTensorCLM e hc hmap) =
      compC0.comp (fourierCoeffMap μ₂) := by
    apply TauCeti.CompletedProjectiveTensor.continuousLinearMap_ext
    intro ξ η'
    let η : Lp ℂ 2 μ₂ := d₂.symm η'
    have hη : d₂ η = η' := d₂.apply_symm_apply η'
    rw [← hη]
    ext g
    have hT_tmul :
        scalePullbackTensorCLM e hc hmap
          ((⟨ξ ⊗ₜ[ℂ] d₂ η⟩ :
            TauCeti.ProjectiveTensor ℂ (Lp ℂ 2 μ₂)
              (ContinuousLinearMap.HilbertDual ℂ (Lp ℂ 2 μ₂))) :
            TauCeti.CompletedProjectiveTensor ℂ (Lp ℂ 2 μ₂)
              (ContinuousLinearMap.HilbertDual ℂ (Lp ℂ 2 μ₂))) =
          ((⟨fLp ξ ⊗ₜ[ℂ] d₁ (fLp η)⟩ :
            TauCeti.ProjectiveTensor ℂ (Lp ℂ 2 μ₁)
              (ContinuousLinearMap.HilbertDual ℂ (Lp ℂ 2 μ₁))) :
            TauCeti.CompletedProjectiveTensor ℂ (Lp ℂ 2 μ₁)
              (ContinuousLinearMap.HilbertDual ℂ (Lp ℂ 2 μ₁))) := by
      simp [scalePullbackTensorCLM, fLp, d₁, d₂]
    simp only [ContinuousLinearMap.comp_apply, hT_tmul]
    rw [fourierCoeffMap, TauCeti.CompletedProjectiveTensor.liftIsometry_coe,
      TauCeti.ProjectiveTensor.liftIsometry_apply_tmul,
      fourierCoeffMap, TauCeti.CompletedProjectiveTensor.liftIsometry_coe,
      TauCeti.ProjectiveTensor.liftIsometry_apply_tmul]
    change leftRegularCoeffC0 μ₁ (fLp ξ) (d₁.symm (d₁ (fLp η))) g =
      leftRegularCoeffC0 μ₂ ξ (d₂.symm (d₂ η)) (e g)
    rw [d₁.symm_apply_apply, d₂.symm_apply_apply,
      leftRegularCoeffC0_apply, leftRegularCoeffC0_apply, L2.inner_def, L2.inner_def]
    have hmp : MeasurePreserving e μ₁ (ENNReal.ofReal c • μ₂) := ⟨e.continuous.measurable, hmap⟩
    have hξ_ae := coeFn_scalePullbackLpLI (μ₁ := μ₁) (μ₂ := μ₂) e.toHomeomorph hc hmap ξ
    have hη_ae := coeFn_scalePullbackLpLI (μ₁ := μ₁) (μ₂ := μ₂) e.toHomeomorph hc hmap η
    have hξ_shift :=
      (MeasureTheory.measurePreserving_mul_left μ₁ g⁻¹).quasiMeasurePreserving.ae_eq_comp hξ_ae
    have hlhs :
        (∫ x : G₁, ⟪fLp η x, μ₁.leftRegular ℂ ℂ 2 g (fLp ξ) x⟫_ℂ ∂μ₁) =
          ∫ x : G₁, (c⁻¹ : ℂ) * (starRingEnd ℂ (η (e x)) * ξ ((e g)⁻¹ * e x)) ∂μ₁ := by
      refine integral_congr_ae ?_
      filter_upwards [hη_ae,
        MeasureTheory.Measure.coeFn_leftRegular μ₁ (𝕜 := ℂ) (E := ℂ) (p := 2) g (fLp ξ),
        hξ_shift] with x hxη hxlr hxξ
      have hxξ' : (fLp ξ : G₁ → ℂ) (g⁻¹ * x) = ((Real.sqrt c)⁻¹ : ℂ) * ξ (e (g⁻¹ * x)) := hxξ
      change ⟪(scalePullbackLpLI e.toHomeomorph hc hmap η : G₁ → ℂ) x,
        μ₁.leftRegular ℂ ℂ 2 g (fLp ξ) x⟫_ℂ = _
      rw [hxη, hxlr, hxξ']
      have heg : e (g⁻¹ * x) = (e g)⁻¹ * e x := by rw [map_mul, map_inv]
      change ⟪((Real.sqrt c)⁻¹ : ℂ) * η (e x), ((Real.sqrt c)⁻¹ : ℂ) * ξ (e (g⁻¹ * x))⟫_ℂ = _
      rw [heg]
      have hcsq : ((Real.sqrt c : ℂ)⁻¹) * ((Real.sqrt c : ℂ)⁻¹) = (c⁻¹ : ℂ) := by
        rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hc.le]
      calc
        ⟪((Real.sqrt c)⁻¹ : ℂ) * η (e x), ((Real.sqrt c)⁻¹ : ℂ) * ξ ((e g)⁻¹ * e x)⟫_ℂ
            = (((Real.sqrt c : ℂ)⁻¹) * ((Real.sqrt c : ℂ)⁻¹)) *
                (starRingEnd ℂ (η (e x)) * ξ ((e g)⁻¹ * e x)) := by
              simp [RCLike.inner_apply, Complex.conj_ofReal]
              ring
        _ = (c⁻¹ : ℂ) * (starRingEnd ℂ (η (e x)) * ξ ((e g)⁻¹ * e x)) := by rw [hcsq]
    have hrhs_ae :
        (∫ y : G₂, ⟪η y, μ₂.leftRegular ℂ ℂ 2 (e g) ξ y⟫_ℂ ∂μ₂) =
          ∫ y : G₂, starRingEnd ℂ (η y) * ξ ((e g)⁻¹ * y) ∂μ₂ := by
      refine integral_congr_ae ?_
      filter_upwards [
        MeasureTheory.Measure.coeFn_leftRegular μ₂ (𝕜 := ℂ) (E := ℂ) (p := 2) (e g) ξ]
        with y hylr
      rw [hylr]
      simp [RCLike.inner_apply, mul_comm]
    rw [hlhs, hrhs_ae,
      hmp.integral_comp e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
        (fun y : G₂ ↦ (c⁻¹ : ℂ) * (starRingEnd ℂ (η y) * ξ ((e g)⁻¹ * y))),
      integral_smul_measure, integral_const_mul, ENNReal.toReal_ofReal hc.le,
      Complex.real_smul, ← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      mul_inv_cancel₀ hc.ne', Complex.ofReal_one, one_mul]
  exact DFunLike.congr_fun heq z

private noncomputable def comapOneWay (e : G₁ ≃ₜ* G₂) {c : ℝ} (hc : 0 < c)
    (hmap : Measure.map e μ₁ = ENNReal.ofReal c • μ₂) (u : FourierAlgebra G₂ μ₂) :
    FourierAlgebra G₁ μ₁ where
  toC0 := u.toC0.comp e.toHomeomorph.toCocompactMap
  mem_range := by
    obtain ⟨z, hz⟩ := u.mem_range
    refine ⟨scalePullbackTensorCLM e hc hmap z, ?_⟩
    rw [fourierCoeffMap_scalePullbackTensorCLM, hz]

private theorem norm_comapOneWay_le (e : G₁ ≃ₜ* G₂) {c : ℝ} (hc : 0 < c)
    (hmap : Measure.map e μ₁ = ENNReal.ofReal c • μ₂) (u : FourierAlgebra G₂ μ₂) :
    ‖comapOneWay e hc hmap u‖ ≤ ‖u‖ := by
  rw [norm_def, norm_def]
  refine le_csInf (norm_set_nonempty u) ?_
  rintro _ ⟨z, hz, rfl⟩
  have hTz : fourierCoeffMap μ₁ (scalePullbackTensorCLM e hc hmap z) =
      (comapOneWay e hc hmap u).toC0 := by
    change fourierCoeffMap μ₁ (scalePullbackTensorCLM e hc hmap z) =
      u.toC0.comp e.toHomeomorph.toCocompactMap
    rw [fourierCoeffMap_scalePullbackTensorCLM, hz]
  exact (csInf_le (norm_set_bddBelow _) ⟨scalePullbackTensorCLM e hc hmap z, hTz, rfl⟩).trans
    (((scalePullbackTensorCLM e hc hmap).le_opNorm z).trans
      ((mul_le_mul_of_nonneg_right (norm_scalePullbackTensorCLM_le e hc hmap)
        (norm_nonneg z)).trans_eq (one_mul _)))

omit [IsTopologicalGroup G₁] [LocallyCompactSpace G₁] [μ₁.IsHaarMeasure] [μ₁.Regular]
  [IsTopologicalGroup G₂] [LocallyCompactSpace G₂] [μ₂.IsHaarMeasure] [μ₂.Regular] in
private theorem map_symm_eq_inv_smul (e : G₁ ≃ₜ* G₂) {c : ℝ} (hc : 0 < c)
    (hmap : Measure.map e μ₁ = ENNReal.ofReal c • μ₂) :
    Measure.map e.symm μ₂ = ENNReal.ofReal c⁻¹ • μ₁ := by
  have hc_ne : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  have hc_top : ENNReal.ofReal c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hm₁ : Measurable (e : G₁ → G₂) := e.continuous.measurable
  have hm₂ : Measurable (e.symm : G₂ → G₁) := e.symm.continuous.measurable
  have h1 : Measure.map e.symm (Measure.map e μ₁) = μ₁ := by
    rw [Measure.map_map hm₂ hm₁]
    have hcomp : (e.symm : G₂ → G₁) ∘ (e : G₁ → G₂) = id := funext e.symm_apply_apply
    rw [hcomp, Measure.map_id]
  rw [hmap, Measure.map_smul] at h1
  · have h2 := congrArg (fun ν : Measure G₁ ↦ (ENNReal.ofReal c)⁻¹ • ν) h1
    rw [smul_smul, ENNReal.inv_mul_cancel hc_ne hc_top, one_smul,
      ← ENNReal.ofReal_inv_of_pos hc] at h2
    exact h2
  · exact hm₂.aemeasurable

/-- **Isometric pullback of Fourier algebras** along a topological group isomorphism
`e : G₁ ≃ₜ* G₂` satisfying `Measure.map e μ₁ = ENNReal.ofReal c • μ₂` (`0 < c`), sending
`u : FourierAlgebra G₂ μ₂` to `x ↦ u (e x)` in `FourierAlgebra G₁ μ₁`. -/
noncomputable def comapLIE (e : G₁ ≃ₜ* G₂) {c : ℝ} (hc : 0 < c)
    (hmap : Measure.map e μ₁ = ENNReal.ofReal c • μ₂) :
    FourierAlgebra G₂ μ₂ ≃ₗᵢ[ℂ] FourierAlgebra G₁ μ₁ where
  toFun := comapOneWay e hc hmap
  invFun := comapOneWay e.symm (inv_pos.mpr hc) (map_symm_eq_inv_smul e hc hmap)
  left_inv u := by
    ext y
    change u.toC0 (e (e.symm y)) = u.toC0 y
    rw [e.apply_symm_apply]
  right_inv v := by
    ext x
    change v.toC0 (e.symm (e x)) = v.toC0 x
    rw [e.symm_apply_apply]
  map_add' u₁ u₂ := by
    ext x
    rfl
  map_smul' r u := by
    ext x
    change (r • u).toC0 (e x) = r • u.toC0 (e x)
    rw [toC0_smul]
    rfl
  norm_map' u := by
    apply le_antisymm (norm_comapOneWay_le e hc hmap u)
    have hinv := norm_comapOneWay_le (μ₁ := μ₂) (μ₂ := μ₁) e.symm (inv_pos.mpr hc)
      (map_symm_eq_inv_smul e hc hmap) (comapOneWay e hc hmap u)
    have hleft : comapOneWay e.symm (inv_pos.mpr hc) (map_symm_eq_inv_smul e hc hmap)
        (comapOneWay e hc hmap u) = u := by
      ext y
      change u.toC0 (e (e.symm y)) = u.toC0 y
      rw [e.apply_symm_apply]
    rwa [hleft] at hinv

@[simp, grind =]
theorem comapLIE_apply (e : G₁ ≃ₜ* G₂) {c : ℝ} (hc : 0 < c)
    (hmap : Measure.map e μ₁ = ENNReal.ofReal c • μ₂) (u : FourierAlgebra G₂ μ₂) (x : G₁) :
    comapLIE (μ₁ := μ₁) (μ₂ := μ₂) e hc hmap u x = u (e x) := (rfl)

@[simp, grind =]
theorem comapLIE_symm_apply (e : G₁ ≃ₜ* G₂) {c : ℝ} (hc : 0 < c)
    (hmap : Measure.map e μ₁ = ENNReal.ofReal c • μ₂) (v : FourierAlgebra G₁ μ₁) (y : G₂) :
    (comapLIE (μ₁ := μ₁) (μ₂ := μ₂) e hc hmap).symm v y = v (e.symm y) := (rfl)

end Transport

/-- Concrete non-vacuity and sharpness witness on `Multiplicative (ZMod 3)` with discrete Haar
measure: there exist `ξ, η ∈ L²` whose coefficient `u = coeff μ ξ η` is nonzero with `u.check ≠ u`.
-/
private theorem exists_nontrivial_coeff_check_zmod3 :
    let _ : TopologicalSpace (Multiplicative (ZMod 3)) := ⊥
    let _ : DiscreteTopology (Multiplicative (ZMod 3)) := ⟨rfl⟩
    let _ : MeasurableSpace (Multiplicative (ZMod 3)) := ⊤
    let _ : BorelSpace (Multiplicative (ZMod 3)) := ⟨borel_eq_top_of_discrete.symm⟩
    ∃ (μ : Measure (Multiplicative (ZMod 3))) (_ : μ.IsHaarMeasure) (_ : μ.Regular)
      (ξ η : Lp ℂ 2 μ), coeff μ ξ η ≠ 0 ∧ (coeff μ ξ η).check ≠ coeff μ ξ η := by
  let _ : TopologicalSpace (Multiplicative (ZMod 3)) := ⊥
  let _ : DiscreteTopology (Multiplicative (ZMod 3)) := ⟨rfl⟩
  let _ : MeasurableSpace (Multiplicative (ZMod 3)) := ⊤
  let _ : BorelSpace (Multiplicative (ZMod 3)) := ⟨borel_eq_top_of_discrete.symm⟩
  let μ : Measure (Multiplicative (ZMod 3)) := Measure.haar
  let g : Multiplicative (ZMod 3) := Multiplicative.ofAdd (1 : ZMod 3)
  let f : Multiplicative (ZMod 3) → ℂ := Set.indicator {1} fun _ ↦ (1 : ℂ)
  let h : Multiplicative (ZMod 3) → ℂ := Set.indicator {g} fun _ ↦ (1 : ℂ)
  have hf : MemLp f 2 μ := (continuous_of_discreteTopology (f := f)).memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace f)
  have hh : MemLp h 2 μ := (continuous_of_discreteTopology (f := h)).memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace h)
  let ξ : Lp ℂ 2 μ := hf.toLp f
  let η : Lp ℂ 2 μ := hh.toLp h
  have heval (k : Multiplicative (ZMod 3)) : coeff μ ξ η k = μ.real {g} • f (k⁻¹ * g) := by
    rw [coeff_apply, L2.inner_def]
    have hshift := (measurePreserving_mul_left μ k⁻¹).quasiMeasurePreserving.ae_eq_comp
      hf.coeFn_toLp
    have hcongr : (fun s ↦ ⟪η s, μ.leftRegular ℂ ℂ 2 k ξ s⟫_ℂ) =ᵐ[μ]
        Set.indicator {g} (fun _ ↦ f (k⁻¹ * g)) := by
      filter_upwards [hh.coeFn_toLp,
        MeasureTheory.Measure.coeFn_leftRegular μ (𝕜 := ℂ) (E := ℂ) (p := 2) k ξ,
        hshift] with s hs1 hs2 hs3
      rw [hs1, hs2.trans hs3]
      by_cases hsg : s = g
      · subst hsg; simp [h, RCLike.inner_apply]
      · simp [h, hsg, RCLike.inner_apply]
    rw [integral_congr_ae hcongr, integral_indicator_const _ (MeasurableSet.singleton g)]
  have hμ1_pos : 0 < (μ {1}).toReal := ENNReal.toReal_pos
    (IsOpen.measure_ne_zero μ (isOpen_discrete {1}) (Set.singleton_nonempty 1))
    (isCompact_singleton.measure_lt_top).ne
  have hug : coeff μ ξ η g ≠ 0 := by
    rw [heval g, inv_mul_cancel]
    simp only [f, Set.indicator_of_mem (Set.mem_singleton _), Complex.real_smul, mul_one,
      measureReal_def, ne_eq, Complex.ofReal_eq_zero]
    simpa using hμ1_pos.ne'
  have hgg : g * g ≠ (1 : Multiplicative (ZMod 3)) := by decide
  have hcheck : (coeff μ ξ η).check g = 0 := by
    rw [check_apply, heval g⁻¹, inv_inv]
    simp [f, hgg]
  refine ⟨μ, inferInstance, inferInstance, ξ, η,
    fun h0 ↦ hug (by simp [h0]),
    fun hceq ↦ hug ((congrArg (fun u : FourierAlgebra _ μ ↦ u g) hceq).symm.trans hcheck)⟩

end FourierAlgebra

end TopologicalGroup

end PaperLib

module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Measure.WithDensity
public import TauCeti.MeasureTheory.Function.Lp.LinftyAlgebra

import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Order.Compact
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Banach Function Spaces, Solid BF-Spaces, and Weighted `L¹` Spaces

This module develops the base layer of Banach function space theory over `ℝ` or `ℂ` (`[RCLike 𝕜]`):

* `PaperLib.MeasureTheory.IsBFSpace`: topological BF-spaces `(E, ι)` injecting `E` `𝕜`-linearly into
  `α →ₘ[μ] 𝕜` with local `μ`-integrability and uniform `L¹` bounds on compact sets, together with
  continuous restriction `PaperLib.MeasureTheory.restrictCompactToL1CLM` into
  `Lp 𝕜 1 (μ.restrict K)` and global `L¹` bounds on compact spaces.
* `PaperLib.MeasureTheory.IsSolidBFSpace`: solid BF-spaces admitting norm-nonincreasing lifts of
  `μ`-a.e. dominated measurable classes (`PaperLib.MeasureTheory.IsSolidBFSpace.lift`), modulus
  invariance of the norm, measurable indicator projections (`PaperLib.MeasureTheory.indicatorMem`,
  `PaperLib.MeasureTheory.indicatorCLM`), and the contractive pointwise `Lp 𝕜 ∞ μ` Banach algebra
  action `PaperLib.MeasureTheory.linftyActCLM`.
* `PaperLib.MeasureTheory.IsLuxemburgZaanenBFSpace`: Luxemburg–Zaanen Banach function spaces over
  arbitrary measure spaces (formulated without the Fatou property), automatic integrability on
  finite-measure sets via solid truncations, and embedding into `IsSolidBFSpace` under locally
  finite Borel measures (`PaperLib.MeasureTheory.IsLuxemburgZaanenBFSpace.toIsSolidBFSpace`).
* Canonical realizations: unweighted `Lp 𝕜 p μ` (`1 ≤ p ≤ ∞`) via
  `PaperLib.MeasureTheory.lpToAEEqFunLM`, and weighted integrable spaces
  `PaperLib.MeasureTheory.WeightedLpOne` with continuous positive weight `w`.

## Main declarations

* `PaperLib.MeasureTheory.IsBFSpace`, `PaperLib.MeasureTheory.isBFSpace_iff`,
  `PaperLib.MeasureTheory.restrictCompactToL1CLM`
* `PaperLib.MeasureTheory.IsSolidBFSpace`, `PaperLib.MeasureTheory.isSolidBFSpace_iff`,
  `PaperLib.MeasureTheory.IsSolidBFSpace.lift`, `PaperLib.MeasureTheory.indicatorMem`,
  `PaperLib.MeasureTheory.indicatorCLM`, `PaperLib.MeasureTheory.linftyActCLM`
* `PaperLib.MeasureTheory.HasCompactIndicators`, `PaperLib.MeasureTheory.hasCompactIndicators_iff`
* `PaperLib.MeasureTheory.IsLuxemburgZaanenBFSpace`,
  `PaperLib.MeasureTheory.isLuxemburgZaanenBFSpace_iff`,
  `PaperLib.MeasureTheory.IsLuxemburgZaanenBFSpace.integrableOn_of_measure_lt_top`,
  `PaperLib.MeasureTheory.IsLuxemburgZaanenBFSpace.toIsSolidBFSpace`
* `PaperLib.MeasureTheory.lpToAEEqFunLM`, `PaperLib.MeasureTheory.instIsLuxemburgZaanenBFSpaceLp`,
  `PaperLib.MeasureTheory.instIsSolidBFSpaceLp`
* `PaperLib.MeasureTheory.WeightedLpOne`, `PaperLib.MeasureTheory.weightedLpOneEquivLp`,
  `PaperLib.MeasureTheory.weightedLpOneToAEEqFunLM`,
  `PaperLib.MeasureTheory.instIsSolidBFSpaceWeightedLpOne`,
  `PaperLib.MeasureTheory.WeightedLpOne.compact_indicator_mem`
-/

public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace PaperLib.MeasureTheory

/-! ### Topological BF-Spaces -/

/-- A topological *BF-space* over `(α, μ)` is a `𝕜`-Banach space `E` equipped with an injective
`𝕜`-linear map `ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)` whose images are locally `μ`-integrable and satisfy uniform
`L¹` bounds on all compact subsets of `α`. -/
class IsBFSpace (𝕜 : Type*) [RCLike 𝕜] {α E : Type*} [TopologicalSpace α] [MeasurableSpace α]
    (μ : Measure α) [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    (ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)) : Prop where
  /-- The embedding into `μ`-almost everywhere equivalence classes is injective. -/
  injective : Function.Injective ι
  /-- Every vector in `E` embeds as a locally `μ`-integrable function on `α`. -/
  locallyIntegrable (f : E) : LocallyIntegrable (ι f) μ
  /-- On every compact set `K ⊆ α`, the `L¹` seminorm over `K` is bounded by the `E`-norm. -/
  compact_l1_bound {K : Set α} (hK : IsCompact K) :
    ∃ C > 0, ∀ f : E, ∫ x in K, ‖(ι f) x‖ ∂μ ≤ C * ‖f‖

section BFSpaceAPI

variable {𝕜 α E : Type*} [RCLike 𝕜] [TopologicalSpace α] [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]

/-- Explicit characterization of `IsBFSpace`. -/
@[grind =]
theorem isBFSpace_iff (ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)) :
    IsBFSpace 𝕜 μ ι ↔
      Function.Injective ι ∧
      (∀ f : E, LocallyIntegrable (ι f) μ) ∧
      (∀ ⦃K : Set α⦄, IsCompact K → ∃ C > 0, ∀ f : E, ∫ x in K, ‖(ι f) x‖ ∂μ ≤ C * ‖f‖) :=
  ⟨fun h ↦ ⟨h.injective, h.locallyIntegrable, fun _ hK ↦ h.compact_l1_bound hK⟩,
    fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, fun hK ↦ h₃ hK⟩⟩

/-- In a BF-space, `ι f` is integrable on every compact subset `K ⊆ α`. -/
theorem IsBFSpace.integrableOn_isCompact (ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)) [IsBFSpace 𝕜 μ ι]
    (f : E) {K : Set α} (hK : IsCompact K) :
    IntegrableOn (ι f) K μ :=
  (IsBFSpace.locallyIntegrable (ι := ι) f).integrableOn_isCompact hK

/-- On a compact space `α`, every element of a BF-space is globally `μ`-integrable. -/
theorem IsBFSpace.integrable [CompactSpace α] (ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)) [IsBFSpace 𝕜 μ ι]
    (f : E) : Integrable (ι f) μ :=
  integrableOn_univ.mp <| IsBFSpace.integrableOn_isCompact ι f isCompact_univ

/-- On a compact space `α`, a BF-space admits a global `L¹(μ)` norm bound. -/
theorem IsBFSpace.global_l1_bound [CompactSpace α] (ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)) [IsBFSpace 𝕜 μ ι] :
    ∃ C > 0, ∀ f : E, ∫ x, ‖(ι f) x‖ ∂μ ≤ C * ‖f‖ := by
  obtain ⟨C, hC, hbound⟩ := IsBFSpace.compact_l1_bound (ι := ι) isCompact_univ
  exact ⟨C, hC, fun f ↦ by simpa only [Measure.restrict_univ] using hbound f⟩

/-- Underlying linear map restricting a BF-space `E` to `Lp 𝕜 1 (μ.restrict K)` on a compact set. -/
private def restrictCompactToL1LM (ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)) [IsBFSpace 𝕜 μ ι]
    {K : Set α} (hKc : IsCompact K) :
    E →ₗ[𝕜] Lp 𝕜 1 (μ.restrict K) where
  toFun f := (memLp_one_iff_integrable.mpr (IsBFSpace.integrableOn_isCompact ι f hKc)).toLp (ι f)
  map_add' f g := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ ?_
    filter_upwards [ae_restrict_of_ae (AEEqFun.coeFn_add (ι f) (ι g))] with x hx
    simpa only [map_add, Pi.add_apply] using hx
  map_smul' c f := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ ?_
    filter_upwards [ae_restrict_of_ae (AEEqFun.coeFn_smul c (ι f))] with x hx
    simpa only [map_smul, Pi.smul_apply] using hx

/-- Continuous `𝕜`-linear restriction from a BF-space `(E, ι)` into `Lp 𝕜 1 (μ.restrict K)` on any
compact subset `K ⊆ α`. -/
def restrictCompactToL1CLM (ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)) [IsBFSpace 𝕜 μ ι]
    {K : Set α} (hKc : IsCompact K) : E →L[𝕜] Lp 𝕜 1 (μ.restrict K) :=
  LinearMap.mkContinuous (restrictCompactToL1LM ι hKc)
    (IsBFSpace.compact_l1_bound (ι := ι) hKc).choose
    fun f ↦ by
      have hf : Integrable (ι f) (μ.restrict K) := IsBFSpace.integrableOn_isCompact ι f hKc
      have hnorm : ‖restrictCompactToL1LM ι hKc f‖ = ∫ x in K, ‖(ι f) x‖ ∂μ := by
        rw [restrictCompactToL1LM, LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp,
          eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable,
          ← integral_norm_eq_lintegral_eNorm hf.aestronglyMeasurable]
      rw [hnorm]
      exact (IsBFSpace.compact_l1_bound (ι := ι) hKc).choose_spec.2 f

theorem restrictCompactToL1CLM_def (ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)) [IsBFSpace 𝕜 μ ι]
    {K : Set α} (hKc : IsCompact K) (f : E) :
    restrictCompactToL1CLM ι hKc f =
      (memLp_one_iff_integrable.mpr (IsBFSpace.integrableOn_isCompact ι f hKc)).toLp (ι f) := by
  rfl

/-- Almost-everywhere evaluation of `restrictCompactToL1CLM` on `μ.restrict K`. -/
theorem coeFn_restrictCompactToL1CLM (ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)) [IsBFSpace 𝕜 μ ι]
    {K : Set α} (hKc : IsCompact K) (f : E) :
    (restrictCompactToL1CLM ι hKc f : α → 𝕜) =ᵐ[μ.restrict K] ι f := by
  rw [restrictCompactToL1CLM_def]
  exact MemLp.coeFn_toLp _

/-- Exact `L¹(μ.restrict K)` norm of `restrictCompactToL1CLM ι hKc f`. -/
@[simp, grind =]
theorem norm_restrictCompactToL1CLM_apply (ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)) [IsBFSpace 𝕜 μ ι]
    {K : Set α} (hKc : IsCompact K) (f : E) :
    ‖restrictCompactToL1CLM ι hKc f‖ = ∫ x in K, ‖(ι f) x‖ ∂μ := by
  have hf : Integrable (ι f) (μ.restrict K) := IsBFSpace.integrableOn_isCompact ι f hKc
  rw [restrictCompactToL1CLM_def, Lp.norm_toLp,
    eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable,
    ← integral_norm_eq_lintegral_eNorm hf.aestronglyMeasurable]

end BFSpaceAPI

/-! ### Solid BF-Spaces and Contractive `L^∞` Module Structure -/

/-- A *solid BF-space* over `(α, μ)` is a BF-space `(E, ι)` closed under `μ`-almost everywhere
modulus domination with norm control `‖f'‖ ≤ ‖g‖`. -/
class IsSolidBFSpace (𝕜 : Type*) [RCLike 𝕜] {α E : Type*} [TopologicalSpace α] [MeasurableSpace α]
    (μ : Measure α) [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    (ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)) : Prop extends IsBFSpace 𝕜 μ ι where
  /-- Any `μ`-a.e. measurable scalar class dominated in norm `μ`-a.e. by `ι g` lifts to `E` with
  norm at most `‖g‖`. -/
  solid (g : E) (f : α →ₘ[μ] 𝕜) : (∀ᵐ x ∂μ, ‖f x‖ ≤ ‖(ι g) x‖) → ∃ f' : E, ι f' = f ∧ ‖f'‖ ≤ ‖g‖

section SolidBFSpaceHelpers

variable {𝕜 α E : Type*} [RCLike 𝕜] [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Almost-everywhere pointwise norm estimate for `m.1 * ι g` against `((‖m‖ : 𝕜) • g)`. -/
private lemma ae_norm_mul_le_smul_norm (ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)) (m : Lp 𝕜 ∞ μ) (g : E) :
    ∀ᵐ x ∂μ, ‖(m.1 * ι g : α →ₘ[μ] 𝕜) x‖ ≤ ‖(ι ((‖m‖ : 𝕜) • g)) x‖ := by
  rw [map_smul]
  filter_upwards [AEEqFun.coeFn_mul m.1 (ι g), AEEqFun.coeFn_smul (‖m‖ : 𝕜) (ι g),
    Lp.ae_norm_le_norm_top m] with x hmul hsmul hm
  rw [hmul, Pi.mul_apply, norm_mul, hsmul, Pi.smul_apply, norm_smul, RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg m)]
  exact mul_le_mul_of_nonneg_right hm (norm_nonneg _)

end SolidBFSpaceHelpers

section SolidBFSpaceAPI

variable {𝕜 α E : Type*} [RCLike 𝕜] [TopologicalSpace α] [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]

/-- Explicit characterization of `IsSolidBFSpace`. -/
@[grind =]
theorem isSolidBFSpace_iff (ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)) :
    IsSolidBFSpace 𝕜 μ ι ↔
      IsBFSpace 𝕜 μ ι ∧
      ∀ (g : E) (f : α →ₘ[μ] 𝕜), (∀ᵐ x ∂μ, ‖f x‖ ≤ ‖(ι g) x‖) →
        ∃ f' : E, ι f' = f ∧ ‖f'‖ ≤ ‖g‖ :=
  ⟨fun h ↦ ⟨h.toIsBFSpace, h.solid⟩, fun ⟨h₁, h₂⟩ ↦ { toIsBFSpace := h₁, solid := h₂ }⟩

/-- Canonical lift of `f : α →ₘ[μ] 𝕜` into `E` when `‖f x‖ ≤ ‖(ι g) x‖` holds `μ`-a.e. -/
def IsSolidBFSpace.lift {ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)} [IsSolidBFSpace 𝕜 μ ι]
    (g : E) (f : α →ₘ[μ] 𝕜) (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖(ι g) x‖) : E :=
  (IsSolidBFSpace.solid (ι := ι) g f h).choose

theorem IsSolidBFSpace.lift_def {ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)} [IsSolidBFSpace 𝕜 μ ι]
    (g : E) (f : α →ₘ[μ] 𝕜) (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖(ι g) x‖) :
    IsSolidBFSpace.lift g f h = (IsSolidBFSpace.solid (ι := ι) g f h).choose := by
  rfl

/-- Defining specification of `IsSolidBFSpace.lift`. -/
theorem IsSolidBFSpace.lift_spec {ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)} [IsSolidBFSpace 𝕜 μ ι]
    (g : E) (f : α →ₘ[μ] 𝕜) (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖(ι g) x‖) :
    ι (IsSolidBFSpace.lift g f h) = f ∧ ‖IsSolidBFSpace.lift g f h‖ ≤ ‖g‖ :=
  (IsSolidBFSpace.solid (ι := ι) g f h).choose_spec

@[simp, grind =]
theorem IsSolidBFSpace.apply_lift {ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)} [IsSolidBFSpace 𝕜 μ ι]
    (g : E) (f : α →ₘ[μ] 𝕜) (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖(ι g) x‖) :
    ι (IsSolidBFSpace.lift g f h) = f :=
  (IsSolidBFSpace.lift_spec g f h).1

theorem IsSolidBFSpace.norm_lift_le {ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)} [IsSolidBFSpace 𝕜 μ ι]
    (g : E) (f : α →ₘ[μ] 𝕜) (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖(ι g) x‖) :
    ‖IsSolidBFSpace.lift g f h‖ ≤ ‖g‖ :=
  (IsSolidBFSpace.lift_spec g f h).2

/-- Uniqueness of the solid lift: `ι f' = f` implies `f' = IsSolidBFSpace.lift g f h`. -/
theorem IsSolidBFSpace.eq_lift_of_apply_eq {ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)} [IsSolidBFSpace 𝕜 μ ι]
    {g f' : E} {f : α →ₘ[μ] 𝕜} (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖(ι g) x‖) (hf' : ι f' = f) :
    f' = IsSolidBFSpace.lift g f h :=
  IsBFSpace.injective (𝕜 := 𝕜) (μ := μ) (ι := ι) <| hf'.trans (IsSolidBFSpace.apply_lift g f h).symm

/-- Lattice monotonicity of the norm in a solid BF-space. -/
theorem IsSolidBFSpace.norm_le_of_ae_norm_le (ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)) [IsSolidBFSpace 𝕜 μ ι]
    {f g : E} (h : ∀ᵐ x ∂μ, ‖(ι f) x‖ ≤ ‖(ι g) x‖) : ‖f‖ ≤ ‖g‖ := by
  rw [IsSolidBFSpace.eq_lift_of_apply_eq h rfl]
  exact IsSolidBFSpace.norm_lift_le g (ι f) h

/-- Modulus invariance of the norm in a solid BF-space: `μ`-almost everywhere equality of pointwise
norms implies equality of `E`-norms. -/
theorem IsSolidBFSpace.norm_eq_of_ae_norm_eq (ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)) [IsSolidBFSpace 𝕜 μ ι]
    {f g : E} (h : ∀ᵐ x ∂μ, ‖(ι f) x‖ = ‖(ι g) x‖) : ‖f‖ = ‖g‖ :=
  le_antisymm
    (IsSolidBFSpace.norm_le_of_ae_norm_le ι (h.mono fun _ hx ↦ hx.le))
    (IsSolidBFSpace.norm_le_of_ae_norm_le ι (h.mono fun _ hx ↦ hx.ge))

/-- Restriction of `g : E` to a measurable set `s` in a solid BF-space. -/
def indicatorMem (ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)) [IsSolidBFSpace 𝕜 μ ι]
    {s : Set α} (hs : MeasurableSet s) (g : E) : E :=
  IsSolidBFSpace.lift (ι := ι) g
    (AEEqFun.mk (s.indicator (ι g)) ((AEEqFun.aestronglyMeasurable (ι g)).indicator hs))
    (by
      filter_upwards [AEEqFun.coeFn_mk (s.indicator (ι g))
        ((AEEqFun.aestronglyMeasurable (ι g)).indicator hs)] with x hx
      rw [hx]
      exact norm_indicator_le_norm_self (ι g) x)

theorem indicatorMem_def (ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)) [IsSolidBFSpace 𝕜 μ ι]
    {s : Set α} (hs : MeasurableSet s) (g : E) :
    indicatorMem ι hs g =
      IsSolidBFSpace.lift (ι := ι) g
        (AEEqFun.mk (s.indicator (ι g)) ((AEEqFun.aestronglyMeasurable (ι g)).indicator hs))
        (by
          filter_upwards [AEEqFun.coeFn_mk (s.indicator (ι g))
            ((AEEqFun.aestronglyMeasurable (ι g)).indicator hs)] with x hx
          rw [hx]
          exact norm_indicator_le_norm_self (ι g) x) := by
  rfl

@[simp, grind =]
theorem apply_indicatorMem (ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)) [IsSolidBFSpace 𝕜 μ ι]
    {s : Set α} (hs : MeasurableSet s) (g : E) :
    ι (indicatorMem ι hs g) =
      AEEqFun.mk (s.indicator (ι g)) ((AEEqFun.aestronglyMeasurable (ι g)).indicator hs) :=
  IsSolidBFSpace.apply_lift _ _ _

/-- Almost-everywhere evaluation of `indicatorMem`. -/
theorem coeFn_indicatorMem (ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)) [IsSolidBFSpace 𝕜 μ ι]
    {s : Set α} (hs : MeasurableSet s) (g : E) :
    (ι (indicatorMem ι hs g) : α → 𝕜) =ᵐ[μ] s.indicator (ι g) := by
  rw [apply_indicatorMem]
  exact AEEqFun.coeFn_mk _ _

/-- Measurable indicator restriction is norm-nonincreasing. -/
theorem norm_indicatorMem_le (ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)) [IsSolidBFSpace 𝕜 μ ι]
    {s : Set α} (hs : MeasurableSet s) (g : E) :
    ‖indicatorMem ι hs g‖ ≤ ‖g‖ :=
  IsSolidBFSpace.norm_lift_le _ _ _

/-- Continuous `𝕜`-linear projection multiplying elements of `E` by the indicator of `s`. -/
def indicatorCLM (ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)) [IsSolidBFSpace 𝕜 μ ι]
    {s : Set α} (hs : MeasurableSet s) : E →L[𝕜] E :=
  LinearMap.mkContinuous
    { toFun := indicatorMem ι hs
      map_add' := fun f g ↦ IsBFSpace.injective (𝕜 := 𝕜) (μ := μ) (ι := ι) <| by
        rw [map_add]
        refine AEEqFun.ext ?_
        filter_upwards [coeFn_indicatorMem ι hs (f + g),
          AEEqFun.coeFn_add (ι (indicatorMem ι hs f)) (ι (indicatorMem ι hs g)),
          coeFn_indicatorMem ι hs f, coeFn_indicatorMem ι hs g,
          AEEqFun.coeFn_add (ι f) (ι g)] with x hfg hadd hf hg hadd0
        rw [hfg, hadd, Pi.add_apply, hf, hg]
        by_cases hxs : x ∈ s
        · simp only [Set.indicator_of_mem hxs, map_add, hadd0, Pi.add_apply]
        · simp only [Set.indicator_of_notMem hxs, add_zero]
      map_smul' := fun c f ↦ IsBFSpace.injective (𝕜 := 𝕜) (μ := μ) (ι := ι) <| by
        rw [RingHom.id_apply, map_smul]
        refine AEEqFun.ext ?_
        filter_upwards [coeFn_indicatorMem ι hs (c • f),
          AEEqFun.coeFn_smul c (ι (indicatorMem ι hs f)),
          coeFn_indicatorMem ι hs f,
          AEEqFun.coeFn_smul c (ι f)] with x hcf hsmul hf hsmul0
        rw [hcf, hsmul, Pi.smul_apply, hf]
        by_cases hxs : x ∈ s
        · simp only [Set.indicator_of_mem hxs, map_smul, hsmul0, Pi.smul_apply]
        · simp only [Set.indicator_of_notMem hxs, smul_zero] }
    1 (fun g ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      simpa only [one_mul] using norm_indicatorMem_le ι hs g)

@[simp, grind =]
theorem indicatorCLM_apply (ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)) [IsSolidBFSpace 𝕜 μ ι]
    {s : Set α} (hs : MeasurableSet s) (g : E) :
    indicatorCLM ι hs g = indicatorMem ι hs g := by
  rfl

theorem norm_indicatorCLM_le (ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)) [IsSolidBFSpace 𝕜 μ ι]
    {s : Set α} (hs : MeasurableSet s) :
    ‖indicatorCLM ι hs‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

@[simp, grind =]
theorem indicatorCLM_comp_self (ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)) [IsSolidBFSpace 𝕜 μ ι]
    {s : Set α} (hs : MeasurableSet s) :
    (indicatorCLM ι hs).comp (indicatorCLM ι hs) = indicatorCLM ι hs := by
  ext g
  refine IsBFSpace.injective (𝕜 := 𝕜) (μ := μ) (ι := ι) (AEEqFun.ext ?_)
  filter_upwards [coeFn_indicatorMem ι hs (indicatorMem ι hs g),
    coeFn_indicatorMem ι hs g] with x hx₁ hx₂
  by_cases hxs : x ∈ s
  · simp only [ContinuousLinearMap.comp_apply, indicatorCLM_apply, hx₁,
      Set.indicator_of_mem hxs, hx₂]
  · simp only [ContinuousLinearMap.comp_apply, indicatorCLM_apply, hx₁, hx₂,
      Set.indicator_of_notMem hxs]

/-- Raw pointwise `L^∞` multiplication action on `E` via the canonical solid lift. -/
private def linftyActAux (ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)) [IsSolidBFSpace 𝕜 μ ι]
    (m : Lp 𝕜 ∞ μ) (g : E) : E :=
  IsSolidBFSpace.lift (ι := ι) ((‖m‖ : 𝕜) • g) (m.1 * ι g) (ae_norm_mul_le_smul_norm ι m g)

private lemma apply_linftyActAux (ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)) [IsSolidBFSpace 𝕜 μ ι]
    (m : Lp 𝕜 ∞ μ) (g : E) :
    ι (linftyActAux ι m g) = m.1 * ι g :=
  IsSolidBFSpace.apply_lift _ _ _

private lemma norm_linftyActAux_le (ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)) [IsSolidBFSpace 𝕜 μ ι]
    (m : Lp 𝕜 ∞ μ) (g : E) :
    ‖linftyActAux ι m g‖ ≤ ‖m‖ * ‖g‖ := by
  refine (IsSolidBFSpace.norm_lift_le _ _ _).trans ?_
  rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg m)]

/-- Bilinear `𝕜`-linear map underlying `linftyActCLM`. -/
private def linftyActBilinear (ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)) [IsSolidBFSpace 𝕜 μ ι] :
    Lp 𝕜 ∞ μ →ₗ[𝕜] E →ₗ[𝕜] E :=
  LinearMap.mk₂ 𝕜 (linftyActAux ι)
    (fun m₁ m₂ g ↦ IsBFSpace.injective (𝕜 := 𝕜) (μ := μ) (ι := ι) <| by
      rw [map_add, apply_linftyActAux, apply_linftyActAux, apply_linftyActAux]
      refine AEEqFun.ext ?_
      filter_upwards [AEEqFun.coeFn_mul (m₁ + m₂).1 (ι g),
        AEEqFun.coeFn_add (m₁.1 * ι g) (m₂.1 * ι g),
        AEEqFun.coeFn_mul m₁.1 (ι g), AEEqFun.coeFn_mul m₂.1 (ι g),
        Lp.coeFn_add m₁ m₂] with x h₁₂ hadd h₁ h₂ hm
      simp only [h₁₂, hadd, h₁, h₂, Pi.mul_apply, Pi.add_apply]
      have hmx : ((m₁ + m₂ : Lp 𝕜 ∞ μ) : α → 𝕜) x = m₁ x + m₂ x := hm
      rw [hmx, add_mul])
    (fun c m g ↦ IsBFSpace.injective (𝕜 := 𝕜) (μ := μ) (ι := ι) <| by
      rw [map_smul, apply_linftyActAux, apply_linftyActAux]
      refine AEEqFun.ext ?_
      filter_upwards [AEEqFun.coeFn_mul (c • m).1 (ι g), AEEqFun.coeFn_smul c (m.1 * ι g),
        AEEqFun.coeFn_mul m.1 (ι g), Lp.coeFn_smul c m] with x h₁ h₂ h₃ h₄
      simp only [h₁, h₂, h₃, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
      have hmx : ((c • m : Lp 𝕜 ∞ μ) : α → 𝕜) x = c * m x := h₄
      rw [hmx, mul_assoc])
    (fun m g₁ g₂ ↦ IsBFSpace.injective (𝕜 := 𝕜) (μ := μ) (ι := ι) <| by
      rw [map_add, apply_linftyActAux, apply_linftyActAux, apply_linftyActAux, map_add]
      refine AEEqFun.ext ?_
      filter_upwards [AEEqFun.coeFn_mul m.1 (ι g₁ + ι g₂),
        AEEqFun.coeFn_add (m.1 * ι g₁) (m.1 * ι g₂),
        AEEqFun.coeFn_mul m.1 (ι g₁), AEEqFun.coeFn_mul m.1 (ι g₂),
        AEEqFun.coeFn_add (ι g₁) (ι g₂)] with x h₁₂ hadd h₁ h₂ hg
      simp only [h₁₂, hadd, h₁, h₂, hg, Pi.mul_apply, Pi.add_apply, mul_add])
    (fun c m g ↦ IsBFSpace.injective (𝕜 := 𝕜) (μ := μ) (ι := ι) <| by
      rw [map_smul, apply_linftyActAux, apply_linftyActAux, map_smul]
      refine AEEqFun.ext ?_
      filter_upwards [AEEqFun.coeFn_mul m.1 (c • ι g), AEEqFun.coeFn_smul c (m.1 * ι g),
        AEEqFun.coeFn_mul m.1 (ι g), AEEqFun.coeFn_smul c (ι g)] with x h₁ h₂ h₃ h₄
      simp only [h₁, h₂, h₃, h₄, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, mul_left_comm])

/-- Pointwise multiplication by `Lp 𝕜 ∞ μ` as a contractive continuous `𝕜`-linear map
`Lp 𝕜 ∞ μ →L[𝕜] (E →L[𝕜] E)` on any solid BF-space `(E, ι)`. -/
def linftyActCLM (ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)) [IsSolidBFSpace 𝕜 μ ι] :
    Lp 𝕜 ∞ μ →L[𝕜] E →L[𝕜] E :=
  LinearMap.mkContinuous₂ (linftyActBilinear ι) 1
    (fun m g ↦ by
      change ‖linftyActAux ι m g‖ ≤ 1 * ‖m‖ * ‖g‖
      simpa only [one_mul] using norm_linftyActAux_le ι m g)

/-- Express `linftyActCLM ι m g` directly as a canonical solid lift. -/
theorem linftyActCLM_eq_lift (ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)) [IsSolidBFSpace 𝕜 μ ι]
    (m : Lp 𝕜 ∞ μ) (g : E)
    (h : ∀ᵐ x ∂μ, ‖(m.1 * ι g : α →ₘ[μ] 𝕜) x‖ ≤ ‖(ι ((‖m‖ : 𝕜) • g)) x‖) :
    linftyActCLM ι m g = IsSolidBFSpace.lift (ι := ι) ((‖m‖ : 𝕜) • g) (m.1 * ι g) h := by
  rfl

@[simp, grind =]
theorem apply_linftyActCLM (ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)) [IsSolidBFSpace 𝕜 μ ι]
    (m : Lp 𝕜 ∞ μ) (g : E) :
    ι (linftyActCLM ι m g) = m.1 * ι g :=
  apply_linftyActAux ι m g

/-- Pointwise `μ`-almost everywhere formula for `linftyActCLM`. -/
theorem coeFn_linftyActCLM (ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)) [IsSolidBFSpace 𝕜 μ ι]
    (m : Lp 𝕜 ∞ μ) (g : E) :
    (ι (linftyActCLM ι m g) : α → 𝕜) =ᵐ[μ] fun x ↦ m x * (ι g) x := by
  rw [apply_linftyActCLM]
  exact AEEqFun.coeFn_mul m.1 (ι g)

/-- Banach module norm estimate `‖linftyActCLM ι m g‖ ≤ ‖m‖ * ‖g‖`. -/
theorem norm_linftyActCLM_apply_le (ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)) [IsSolidBFSpace 𝕜 μ ι]
    (m : Lp 𝕜 ∞ μ) (g : E) :
    ‖linftyActCLM ι m g‖ ≤ ‖m‖ * ‖g‖ :=
  norm_linftyActAux_le ι m g

theorem norm_linftyActCLM_le (ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)) [IsSolidBFSpace 𝕜 μ ι] (m : Lp 𝕜 ∞ μ) :
    ‖linftyActCLM ι m‖ ≤ ‖m‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg m) (norm_linftyActCLM_apply_le ι m)

theorem opNorm_linftyActCLM_le (ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)) [IsSolidBFSpace 𝕜 μ ι] :
    ‖linftyActCLM ι‖ ≤ 1 :=
  LinearMap.mkContinuous₂_norm_le _ zero_le_one _

/-- Unitality of the `Lp 𝕜 ∞ μ` action on `E`. -/
@[simp, grind =]
theorem linftyActCLM_one (ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)) [IsSolidBFSpace 𝕜 μ ι] :
    linftyActCLM ι 1 = ContinuousLinearMap.id 𝕜 E := by
  ext g
  refine IsBFSpace.injective (𝕜 := 𝕜) (μ := μ) (ι := ι) (AEEqFun.ext ?_)
  filter_upwards [coeFn_linftyActCLM ι 1 g, Lp.coeFn_one (E := 𝕜) (μ := μ)] with x hx h1
  simp only [hx, h1, Pi.one_apply, one_mul, ContinuousLinearMap.id_apply]

/-- Multiplicativity (associativity compatibility) of the `Lp 𝕜 ∞ μ` action on `E`. -/
theorem linftyActCLM_mul (ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)) [IsSolidBFSpace 𝕜 μ ι] (m₁ m₂ : Lp 𝕜 ∞ μ) :
    linftyActCLM ι (m₁ * m₂) = (linftyActCLM ι m₁).comp (linftyActCLM ι m₂) := by
  ext g
  refine IsBFSpace.injective (𝕜 := 𝕜) (μ := μ) (ι := ι) (AEEqFun.ext ?_)
  filter_upwards [coeFn_linftyActCLM ι (m₁ * m₂) g,
    coeFn_linftyActCLM ι m₁ (linftyActCLM ι m₂ g),
    coeFn_linftyActCLM ι m₂ g, Lp.coeFn_mul m₁ m₂] with x h₁₂ h₁ h₂ hmul
  simp only [ContinuousLinearMap.comp_apply, h₁₂, h₁, h₂, hmul, Pi.mul_apply, mul_assoc]

@[simp, grind =]
theorem linftyActCLM_mul_apply (ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)) [IsSolidBFSpace 𝕜 μ ι]
    (m₁ m₂ : Lp 𝕜 ∞ μ) (g : E) :
    linftyActCLM ι (m₁ * m₂) g = linftyActCLM ι m₁ (linftyActCLM ι m₂ g) := by
  rw [linftyActCLM_mul, ContinuousLinearMap.comp_apply]

end SolidBFSpaceAPI

/-! ### Compact Indicator Membership and Luxemburg–Zaanen Banach Function Spaces -/

/-- Property that a function space `(E, ι)` over `(α, μ)` contains the indicator function
`K.indicator 1` of every compact subset `K ⊆ α`. -/
class HasCompactIndicators (𝕜 : Type*) [RCLike 𝕜] {α E : Type*}
    [TopologicalSpace α] [MeasurableSpace α] (μ : Measure α) [AddCommMonoid E] [Module 𝕜 E]
    (ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)) : Prop where
  /-- Every compact subset `K ⊆ α` has an indicator representative in `E`. -/
  compact_indicator_mem {K : Set α} (hK : IsCompact K) :
    ∃ e : E, ∀ᵐ x ∂μ, (ι e) x = K.indicator (fun _ ↦ (1 : 𝕜)) x

/-- Explicit characterization of `HasCompactIndicators`. -/
@[grind =]
theorem hasCompactIndicators_iff {𝕜 α E : Type*} [RCLike 𝕜]
    [TopologicalSpace α] [MeasurableSpace α] {μ : Measure α} [AddCommMonoid E] [Module 𝕜 E]
    (ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)) :
    HasCompactIndicators 𝕜 μ ι ↔
      ∀ ⦃K : Set α⦄, IsCompact K → ∃ e : E, ∀ᵐ x ∂μ, (ι e) x = K.indicator (fun _ ↦ (1 : 𝕜)) x :=
  ⟨fun h _ hK ↦ h.compact_indicator_mem hK, fun h ↦ ⟨fun hK ↦ h hK⟩⟩

/-- A *Luxemburg–Zaanen Banach function space* over an arbitrary measure space `(α, μ)` (without
assuming any topology or the sequential Fatou property): `ι` is injective and solid, and on every
measurable set `s` of finite measure `s.indicator 1` lies in `ι '' univ` while the `L¹` seminorm
over `s` is bounded by the `E`-norm. -/
class IsLuxemburgZaanenBFSpace (𝕜 : Type*) [RCLike 𝕜] {α E : Type*} [MeasurableSpace α]
    (μ : Measure α) [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    (ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)) : Prop where
  /-- The embedding `ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)` is injective. -/
  injective : Function.Injective ι
  /-- Solidity under `μ`-almost everywhere modulus domination. -/
  solid (g : E) (f : α →ₘ[μ] 𝕜) : (∀ᵐ x ∂μ, ‖f x‖ ≤ ‖(ι g) x‖) → ∃ f' : E, ι f' = f ∧ ‖f'‖ ≤ ‖g‖
  /-- Every measurable set of finite measure has its scalar indicator in `E`. -/
  indicator_mem_of_measure_lt_top {s : Set α} (hs : MeasurableSet s) (hμs : μ s < ∞) :
    ∃ e : E, ∀ᵐ x ∂μ, (ι e) x = s.indicator (fun _ ↦ (1 : 𝕜)) x
  /-- Set integration of `‖ι f‖` over finite-measure measurable sets is bounded by `‖f‖`. -/
  finite_measure_l1_bound {s : Set α} (hs : MeasurableSet s) (hμs : μ s < ∞) :
    ∃ C > 0, ∀ f : E, ∫ x in s, ‖(ι f) x‖ ∂μ ≤ C * ‖f‖

section BanachFunctionSpaceAPI

variable {𝕜 α E : Type*} [RCLike 𝕜] [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]

/-- Explicit characterization of `IsLuxemburgZaanenBFSpace`. -/
@[grind =]
theorem isLuxemburgZaanenBFSpace_iff (ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)) :
    IsLuxemburgZaanenBFSpace 𝕜 μ ι ↔
      Function.Injective ι ∧
      (∀ (g : E) (f : α →ₘ[μ] 𝕜), (∀ᵐ x ∂μ, ‖f x‖ ≤ ‖(ι g) x‖) →
        ∃ f' : E, ι f' = f ∧ ‖f'‖ ≤ ‖g‖) ∧
      (∀ ⦃s : Set α⦄, MeasurableSet s → μ s < ∞ →
        ∃ e : E, ∀ᵐ x ∂μ, (ι e) x = s.indicator (fun _ ↦ (1 : 𝕜)) x) ∧
      (∀ ⦃s : Set α⦄, MeasurableSet s → μ s < ∞ →
        ∃ C > 0, ∀ f : E, ∫ x in s, ‖(ι f) x‖ ∂μ ≤ C * ‖f‖) :=
  ⟨fun h ↦ ⟨h.injective, h.solid, fun _ hs hμ ↦ h.indicator_mem_of_measure_lt_top hs hμ,
      fun _ hs hμ ↦ h.finite_measure_l1_bound hs hμ⟩,
    fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, fun hs hμ ↦ h₃ hs hμ, fun hs hμ ↦ h₄ hs hμ⟩⟩

/-- Every element of a Luxemburg–Zaanen Banach function space is genuinely `μ`-integrable on every
measurable set `s` with `μ s < ∞` (ruling out totalized Bochner-integral vanishing via solid
height truncations and the Monotone Convergence Theorem). -/
theorem IsLuxemburgZaanenBFSpace.integrableOn_of_measure_lt_top (ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜))
    [IsLuxemburgZaanenBFSpace 𝕜 μ ι] {s : Set α} (hs : MeasurableSet s) (hμs : μ s < ∞) (f : E) :
    IntegrableOn (ι f) s μ := by
  obtain ⟨C, hC, hbound⟩ := IsLuxemburgZaanenBFSpace.finite_measure_l1_bound (ι := ι) hs hμs
  have : IsFiniteMeasure (μ.restrict s) := ⟨by rw [Measure.restrict_apply_univ]; exact hμs⟩
  have hf_meas : AEStronglyMeasurable (ι f) μ := AEEqFun.aestronglyMeasurable (ι f)
  refine ⟨hf_meas.restrict, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  let u : ℕ → α → 𝕜 := fun n ↦ s.indicator fun x ↦ ((min ‖(ι f) x‖ (n : ℝ) : ℝ) : 𝕜)
  have hu_meas (n : ℕ) : AEStronglyMeasurable (u n) μ :=
    ((RCLike.continuous_ofReal.comp
      (continuous_norm.min continuous_const)).comp_aestronglyMeasurable hf_meas).indicator hs
  have hu_dom (n : ℕ) : ∀ᵐ x ∂μ, ‖AEEqFun.mk (u n) (hu_meas n) x‖ ≤ ‖(ι f) x‖ := by
    filter_upwards [AEEqFun.coeFn_mk (u n) (hu_meas n)] with x hx
    rw [hx]
    by_cases hxs : x ∈ s
    · simp only [u, Set.indicator_of_mem hxs, RCLike.norm_ofReal,
        abs_of_nonneg (le_min (norm_nonneg _) (Nat.cast_nonneg n)), min_le_iff, le_refl, true_or]
    · simp only [u, Set.indicator_of_notMem hxs, norm_zero, norm_nonneg]
  have hl_le (n : ℕ) :
      ∫⁻ x in s, ENNReal.ofReal (min ‖(ι f) x‖ (n : ℝ)) ∂μ ≤ ENNReal.ofReal (C * ‖f‖) := by
    obtain ⟨g, hg_eq, hg_norm⟩ :=
      IsLuxemburgZaanenBFSpace.solid (ι := ι) f (AEEqFun.mk (u n) (hu_meas n)) (hu_dom n)
    have hgi_u : Integrable (u n) (μ.restrict s) :=
      (integrable_const (n : ℝ)).mono' (hu_meas n).restrict (Eventually.of_forall fun x ↦ by
        by_cases hxs : x ∈ s
        · simp [u, Set.indicator_of_mem hxs,
            abs_of_nonneg (le_min (norm_nonneg _) (Nat.cast_nonneg n))]
        · simp [u, Set.indicator_of_notMem hxs])
    have hg_ae : (ι g : α → 𝕜) =ᵐ[μ.restrict s] u n := by
      rw [hg_eq]
      exact ae_restrict_of_ae (AEEqFun.coeFn_mk (u n) (hu_meas n))
    have hgi : Integrable (ι g) (μ.restrict s) := hgi_u.congr hg_ae.symm
    have heq_lint : ∫⁻ x in s, ENNReal.ofReal (min ‖(ι f) x‖ (n : ℝ)) ∂μ =
        ∫⁻ x in s, ‖(ι g) x‖ₑ ∂μ := by
      refine lintegral_congr_ae ?_
      filter_upwards [hg_ae, ae_restrict_mem hs] with x hx hxs
      rw [hx, ← ofReal_norm]
      simp only [u, Set.indicator_of_mem hxs, RCLike.norm_ofReal,
        abs_of_nonneg (le_min (norm_nonneg _) (Nat.cast_nonneg n))]
    rw [heq_lint, ← ENNReal.ofReal_toReal hgi.2.ne,
      ← integral_norm_eq_lintegral_eNorm hgi.aestronglyMeasurable]
    exact ENNReal.ofReal_le_ofReal <| (hbound g).trans (mul_le_mul_of_nonneg_left hg_norm hC.le)
  have hsup : ∀ x, ‖(ι f) x‖ₑ = ⨆ n : ℕ, ENNReal.ofReal (min ‖(ι f) x‖ (n : ℝ)) := fun x ↦ by
    apply le_antisymm
    · obtain ⟨n, hn⟩ := exists_nat_ge ‖(ι f) x‖
      refine le_trans ?_ (le_iSup (fun m : ℕ ↦ ENNReal.ofReal (min ‖(ι f) x‖ (m : ℝ))) n)
      rw [min_eq_left hn, ofReal_norm]
    · exact iSup_le fun n ↦ by
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (min_le_left _ _)
  have h_mct : ∫⁻ x in s, ‖(ι f) x‖ₑ ∂μ =
      ⨆ n : ℕ, ∫⁻ x in s, ENNReal.ofReal (min ‖(ι f) x‖ (n : ℝ)) ∂μ := by
    simp_rw [hsup]
    exact lintegral_iSup'
      (fun n ↦ (hf_meas.restrict.norm.aemeasurable.min aemeasurable_const).ennreal_ofReal)
      (Eventually.of_forall fun x n m hnm ↦
        ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.mpr hnm)))
  rw [h_mct]
  exact (iSup_le hl_le).trans_lt ENNReal.ofReal_lt_top

/-- On a Hausdorff Borel space with finite measure on compacts, every Luxemburg–Zaanen Banach
function space contains all compact indicators. -/
instance IsLuxemburgZaanenBFSpace.toHasCompactIndicators [TopologicalSpace α] [T2Space α]
    [BorelSpace α] [IsFiniteMeasureOnCompacts μ] (ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜))
    [IsLuxemburgZaanenBFSpace 𝕜 μ ι] : HasCompactIndicators 𝕜 μ ι where
  compact_indicator_mem hK :=
    IsLuxemburgZaanenBFSpace.indicator_mem_of_measure_lt_top
      hK.isClosed.measurableSet hK.measure_lt_top

/-- On a Hausdorff Borel space with a locally finite measure (in particular, whenever `α` is weakly
locally compact and `[IsFiniteMeasureOnCompacts μ]` holds), every Luxemburg–Zaanen Banach function
space is a solid BF-space. -/
theorem IsLuxemburgZaanenBFSpace.toIsSolidBFSpace [TopologicalSpace α] [T2Space α] [BorelSpace α]
    [IsLocallyFiniteMeasure μ] (ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)) [IsLuxemburgZaanenBFSpace 𝕜 μ ι] :
    IsSolidBFSpace 𝕜 μ ι where
  injective := IsLuxemburgZaanenBFSpace.injective
  locallyIntegrable f x := by
    obtain ⟨U, hxU, hUo, hμU⟩ := μ.exists_isOpen_measure_lt_top x
    exact ⟨U, hUo.mem_nhds hxU,
      IsLuxemburgZaanenBFSpace.integrableOn_of_measure_lt_top ι hUo.measurableSet hμU f⟩
  compact_l1_bound hK :=
    IsLuxemburgZaanenBFSpace.finite_measure_l1_bound hK.isClosed.measurableSet hK.measure_lt_top
  solid := IsLuxemburgZaanenBFSpace.solid

end BanachFunctionSpaceAPI

/-! ### Canonical Realization 1: Unweighted `Lp 𝕜 p μ` (`1 ≤ p ≤ ∞`) -/

section LpInstances

variable (𝕜 : Type*) [RCLike 𝕜] {α : Type*} [MeasurableSpace α] (μ : Measure α) (p : ℝ≥0∞)

/-- Canonical `𝕜`-linear inclusion `Lp 𝕜 p μ →ₗ[𝕜] (α →ₘ[μ] 𝕜)`. -/
@[expose] def lpToAEEqFunLM : Lp 𝕜 p μ →ₗ[𝕜] (α →ₘ[μ] 𝕜) where
  toFun f := f.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem lpToAEEqFunLM_def (f : Lp 𝕜 p μ) : lpToAEEqFunLM 𝕜 μ p f = f.1 := rfl

@[simp, grind =]
theorem lpToAEEqFunLM_apply (f : Lp 𝕜 p μ) : lpToAEEqFunLM 𝕜 μ p f = f.1 := rfl

@[simp, grind =]
theorem coeFn_lpToAEEqFunLM (f : Lp 𝕜 p μ) : (lpToAEEqFunLM 𝕜 μ p f : α → 𝕜) = f := rfl

/-- For `1 ≤ p ≤ ∞`, `Lp 𝕜 p μ` is a Luxemburg–Zaanen Banach function space. -/
instance instIsLuxemburgZaanenBFSpaceLp [Fact (1 ≤ p)] :
    IsLuxemburgZaanenBFSpace 𝕜 μ (lpToAEEqFunLM 𝕜 μ p) where
  injective _ _ h := Subtype.ext h
  solid g f h := by
    have hf : f ∈ Lp 𝕜 p μ := Lp.mem_Lp_of_ae_le h
    exact ⟨⟨f, hf⟩, rfl, Lp.norm_le_norm_of_ae_le h⟩
  indicator_mem_of_measure_lt_top hs hμs :=
    ⟨indicatorConstLp p hs hμs.ne (1 : 𝕜),
      indicatorConstLp_coeFn (p := p) (hs := hs) (hμs := hμs.ne)⟩
  finite_measure_l1_bound {s} _ hμs := by
    have : IsFiniteMeasure (μ.restrict s) := ⟨by rw [Measure.restrict_apply_univ]; exact hμs⟩
    let C : ℝ := max ((μ s).toReal ^ (1 - 1 / p.toReal)) 1
    refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun f ↦ ?_⟩
    have hint : Integrable (f : α → 𝕜) (μ.restrict s) :=
      memLp_one_iff_integrable.mp (((Lp.memLp f).restrict s).mono_exponent Fact.out)
    have hnorm₁ : ∫ x in s, ‖(f : α → 𝕜) x‖ ∂μ =
        (eLpNorm (f : α → 𝕜) 1 (μ.restrict s)).toReal := by
      rw [integral_norm_eq_lintegral_eNorm hint.aestronglyMeasurable,
        eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable]
    have hle : eLpNorm (f : α → 𝕜) 1 (μ.restrict s) ≤
        eLpNorm (f : α → 𝕜) p μ * (μ s) ^ (1 - 1 / p.toReal) := by
      have h₁ := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (f := (f : α → 𝕜))
        (p := 1) (q := p) (μ := μ.restrict s) Fact.out (Lp.aestronglyMeasurable f).restrict
      rw [ENNReal.toReal_one, div_one, Measure.restrict_apply_univ] at h₁
      exact h₁.trans (mul_le_mul_of_nonneg_right
        (eLpNorm_mono_measure _ Measure.restrict_le_self) zero_le)
    have hfin : (μ s) ^ (1 - 1 / p.toReal) ≠ ∞ := by
      by_cases hp_top : p = ∞
      · simp [hp_top, hμs.ne]
      · refine ENNReal.rpow_ne_top_of_nonneg ?_ hμs.ne
        have hp1 : 1 ≤ p.toReal := by
          simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hp_top (Fact.out : 1 ≤ p)
        exact sub_nonneg.mpr (div_le_one_of_le₀ hp1 ENNReal.toReal_nonneg)
    calc ∫ x in s, ‖(lpToAEEqFunLM 𝕜 μ p f) x‖ ∂μ
        = (eLpNorm (f : α → 𝕜) 1 (μ.restrict s)).toReal := hnorm₁
      _ ≤ (eLpNorm (f : α → 𝕜) p μ * (μ s) ^ (1 - 1 / p.toReal)).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top f) hfin) hle
      _ = (μ s).toReal ^ (1 - 1 / p.toReal) * ‖f‖ := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_rpow, mul_comm, Lp.norm_def]
      _ ≤ C * ‖f‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)

/-- On a Hausdorff Borel space with a locally finite measure (including any locally compact or
proper Hausdorff Borel space with `[IsFiniteMeasureOnCompacts μ]`), `Lp 𝕜 p μ` (`1 ≤ p ≤ ∞`) is a
solid BF-space. -/
instance instIsSolidBFSpaceLp [Fact (1 ≤ p)] [TopologicalSpace α] [T2Space α] [BorelSpace α]
    [IsLocallyFiniteMeasure μ] : IsSolidBFSpace 𝕜 μ (lpToAEEqFunLM 𝕜 μ p) :=
  IsLuxemburgZaanenBFSpace.toIsSolidBFSpace (lpToAEEqFunLM 𝕜 μ p)

end LpInstances

/-! ### Canonical Realization 2: Weighted Integrable Space `WeightedLpOne` -/

/-- The weighted integrable Banach space `L¹_w(μ)` over `𝕜`, realized as a structure wrapping
`Lp 𝕜 1 (μ.withDensity fun x ↦ ENNReal.ofReal (w x))` so that `‖f‖ = ∫ x, ‖f x‖ * w x ∂μ` when
`w` is measurable and strictly positive. -/
@[ext]
structure WeightedLpOne (𝕜 : Type*) [RCLike 𝕜] {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (w : α → ℝ) where
  /-- Underlying `L¹` equivalence class with respect to the weighted measure `w · μ`. -/
  toLp : Lp 𝕜 1 (μ.withDensity fun x ↦ ENNReal.ofReal (w x))

section WeightedLpOneAlgebra

variable {𝕜 α : Type*} [RCLike 𝕜] [MeasurableSpace α] {μ : Measure α} {w : α → ℝ}

/-- Zero element of `WeightedLpOne 𝕜 μ w`. -/
instance instZeroWeightedLpOne : Zero (WeightedLpOne 𝕜 μ w) := ⟨⟨0⟩⟩

/-- Pointwise addition on `WeightedLpOne 𝕜 μ w`. -/
instance instAddWeightedLpOne : Add (WeightedLpOne 𝕜 μ w) := ⟨fun f g ↦ ⟨f.toLp + g.toLp⟩⟩

/-- Negation on `WeightedLpOne 𝕜 μ w`. -/
instance instNegWeightedLpOne : Neg (WeightedLpOne 𝕜 μ w) := ⟨fun f ↦ ⟨-f.toLp⟩⟩

/-- Subtraction on `WeightedLpOne 𝕜 μ w`. -/
instance instSubWeightedLpOne : Sub (WeightedLpOne 𝕜 μ w) := ⟨fun f g ↦ ⟨f.toLp - g.toLp⟩⟩

/-- Natural-number scalar multiplication on `WeightedLpOne 𝕜 μ w`. -/
instance instSMulNatWeightedLpOne : SMul ℕ (WeightedLpOne 𝕜 μ w) := ⟨fun n f ↦ ⟨n • f.toLp⟩⟩

/-- Integer scalar multiplication on `WeightedLpOne 𝕜 μ w`. -/
instance instSMulIntWeightedLpOne : SMul ℤ (WeightedLpOne 𝕜 μ w) := ⟨fun n f ↦ ⟨n • f.toLp⟩⟩

/-- `𝕜`-scalar multiplication on `WeightedLpOne 𝕜 μ w`. -/
instance instSMulWeightedLpOne : SMul 𝕜 (WeightedLpOne 𝕜 μ w) := ⟨fun c f ↦ ⟨c • f.toLp⟩⟩

/-- Norm on `WeightedLpOne 𝕜 μ w` induced by `L¹(w · μ)`. -/
instance instNormWeightedLpOne : Norm (WeightedLpOne 𝕜 μ w) := ⟨fun f ↦ ‖f.toLp‖⟩

/-- Metric distance on `WeightedLpOne 𝕜 μ w`. -/
instance instDistWeightedLpOne : Dist (WeightedLpOne 𝕜 μ w) := ⟨fun f g ↦ dist f.toLp g.toLp⟩

/-- Extended metric distance on `WeightedLpOne 𝕜 μ w`. -/
instance instEDistWeightedLpOne : EDist (WeightedLpOne 𝕜 μ w) := ⟨fun f g ↦ edist f.toLp g.toLp⟩

@[simp, grind =]
theorem WeightedLpOne.toLp_zero : (0 : WeightedLpOne 𝕜 μ w).toLp = 0 := rfl

@[simp, grind =]
theorem WeightedLpOne.toLp_add (f g : WeightedLpOne 𝕜 μ w) :
    (f + g).toLp = f.toLp + g.toLp := rfl

@[simp, grind =]
theorem WeightedLpOne.toLp_neg (f : WeightedLpOne 𝕜 μ w) : (-f).toLp = -f.toLp := rfl

@[simp, grind =]
theorem WeightedLpOne.toLp_sub (f g : WeightedLpOne 𝕜 μ w) :
    (f - g).toLp = f.toLp - g.toLp := rfl

@[simp, grind =]
theorem WeightedLpOne.toLp_smul (c : 𝕜) (f : WeightedLpOne 𝕜 μ w) :
    (c • f).toLp = c • f.toLp := rfl

@[simp, grind =]
theorem WeightedLpOne.norm_toLp (f : WeightedLpOne 𝕜 μ w) : ‖f.toLp‖ = ‖f‖ := rfl

/-- Normed additive commutative group structure on `WeightedLpOne 𝕜 μ w`. -/
instance instNormedAddCommGroupWeightedLpOne : NormedAddCommGroup (WeightedLpOne 𝕜 μ w) where
  add_assoc a b c := WeightedLpOne.ext (add_assoc a.toLp b.toLp c.toLp)
  zero_add a := WeightedLpOne.ext (zero_add a.toLp)
  add_zero a := WeightedLpOne.ext (add_zero a.toLp)
  nsmul n a := n • a
  nsmul_zero a := WeightedLpOne.ext (zero_smul ℕ a.toLp)
  nsmul_succ n a := WeightedLpOne.ext (succ_nsmul a.toLp n)
  zsmul n a := n • a
  zsmul_zero' a := WeightedLpOne.ext (zero_smul ℤ a.toLp)
  zsmul_succ' n a := WeightedLpOne.ext (SubNegMonoid.zsmul_succ' n a.toLp)
  zsmul_neg' n a := WeightedLpOne.ext (SubNegMonoid.zsmul_neg' n a.toLp)
  neg_add_cancel a := WeightedLpOne.ext (neg_add_cancel a.toLp)
  add_comm a b := WeightedLpOne.ext (add_comm a.toLp b.toLp)
  sub_eq_add_neg a b := WeightedLpOne.ext (sub_eq_add_neg a.toLp b.toLp)
  dist_self a := dist_self a.toLp
  dist_comm a b := dist_comm a.toLp b.toLp
  dist_triangle a b c := dist_triangle a.toLp b.toLp c.toLp
  edist_dist a b := PseudoMetricSpace.edist_dist a.toLp b.toLp
  eq_of_dist_eq_zero h := WeightedLpOne.ext (eq_of_dist_eq_zero h)
  dist_eq a b := Lp.dist_eq_norm a.toLp b.toLp

/-- Normed `𝕜`-vector space structure on `WeightedLpOne 𝕜 μ w`. -/
instance instNormedSpaceWeightedLpOne : NormedSpace 𝕜 (WeightedLpOne 𝕜 μ w) where
  one_smul a := WeightedLpOne.ext (one_smul 𝕜 a.toLp)
  mul_smul c d a := WeightedLpOne.ext (mul_smul c d a.toLp)
  smul_zero c := WeightedLpOne.ext (smul_zero c)
  smul_add c a b := WeightedLpOne.ext (smul_add c a.toLp b.toLp)
  add_smul c d a := WeightedLpOne.ext (add_smul c d a.toLp)
  zero_smul a := WeightedLpOne.ext (zero_smul 𝕜 a.toLp)
  norm_smul_le c f := norm_smul_le c f.toLp

variable (𝕜 μ w) in
/-- Canonical `𝕜`-linear isometric equivalence between `WeightedLpOne 𝕜 μ w` and
`Lp 𝕜 1 (μ.withDensity fun x ↦ ENNReal.ofReal (w x))`. -/
@[expose] def weightedLpOneEquivLp :
    WeightedLpOne 𝕜 μ w ≃ₗᵢ[𝕜] Lp 𝕜 1 (μ.withDensity fun x ↦ ENNReal.ofReal (w x)) where
  toFun := WeightedLpOne.toLp
  invFun f := ⟨f⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

@[simp, grind =]
theorem weightedLpOneEquivLp_apply (f : WeightedLpOne 𝕜 μ w) :
    weightedLpOneEquivLp 𝕜 μ w f = f.toLp := rfl

@[simp, grind =]
theorem weightedLpOneEquivLp_symm_apply
    (f : Lp 𝕜 1 (μ.withDensity fun x ↦ ENNReal.ofReal (w x))) :
    (weightedLpOneEquivLp 𝕜 μ w).symm f = ⟨f⟩ := rfl

/-- `WeightedLpOne 𝕜 μ w` is a Banach space (`CompleteSpace`). -/
instance instCompleteSpaceWeightedLpOne : CompleteSpace (WeightedLpOne 𝕜 μ w) :=
  ((weightedLpOneEquivLp 𝕜 μ w).isometry.isUniformInducing.completeSpace_congr
    (weightedLpOneEquivLp 𝕜 μ w).surjective).mpr inferInstance

end WeightedLpOneAlgebra

section WeightedLpOneRealHelper

private lemma norm_le_two_div_mul_weight {a c wx : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (hwx : 0 < wx)
    (hle : c / 2 ≤ wx) : a ≤ (2 / c) * (a * wx) := by
  calc a = a * (wx / wx) := by rw [div_self hwx.ne', mul_one]
    _ ≤ a * (wx / (c / 2)) := by gcongr
    _ = (2 / c) * (a * wx) := by ring

end WeightedLpOneRealHelper

section WeightedLpOneEmbedding

variable (𝕜 : Type*) [RCLike 𝕜] {α : Type*} [MeasurableSpace α] (μ : Measure α) {w : α → ℝ}

/-- Quasi-measure-preserving identity from `(α, μ)` to `(α, μ.withDensity (ENNReal.ofReal ∘ w))`
for measurable strictly positive `w`. -/
theorem quasiMeasurePreserving_id_withDensity (hw_meas : Measurable w)
    (hw_pos : ∀ x, 0 < w x) :
    QuasiMeasurePreserving id μ (μ.withDensity fun x ↦ ENNReal.ofReal (w x)) := by
  refine ⟨measurable_id.aemeasurable, ?_⟩
  rw [Measure.map_id]
  exact withDensity_absolutelyContinuous' hw_meas.ennreal_ofReal.aemeasurable
    (Eventually.of_forall fun x ↦ (ENNReal.ofReal_pos.mpr (hw_pos x)).ne')

/-- Natural `𝕜`-linear embedding `WeightedLpOne 𝕜 μ w →ₗ[𝕜] (α →ₘ[μ] 𝕜)` for measurable strictly
positive `w : α → ℝ`. -/
def weightedLpOneToAEEqFunLM (hw_meas : Measurable w) (hw_pos : ∀ x, 0 < w x) :
    WeightedLpOne 𝕜 μ w →ₗ[𝕜] (α →ₘ[μ] 𝕜) where
  toFun f :=
    f.toLp.1.compQuasiMeasurePreserving id (quasiMeasurePreserving_id_withDensity μ hw_meas hw_pos)
  map_add' f g := by
    have hqmp := quasiMeasurePreserving_id_withDensity μ hw_meas hw_pos
    refine AEEqFun.ext ?_
    filter_upwards [(f + g).toLp.1.coeFn_compQuasiMeasurePreserving hqmp,
      AEEqFun.coeFn_add (f.toLp.1.compQuasiMeasurePreserving id hqmp)
        (g.toLp.1.compQuasiMeasurePreserving id hqmp),
      f.toLp.1.coeFn_compQuasiMeasurePreserving hqmp,
      g.toLp.1.coeFn_compQuasiMeasurePreserving hqmp,
      hqmp.ae (Lp.coeFn_add f.toLp g.toLp)] with x hfg hadd hf hg hlp
    simp only [hfg, hadd, hf, hg, Function.comp_apply, id_eq, Pi.add_apply]
    exact hlp
  map_smul' c f := by
    rw [RingHom.id_apply]
    have hqmp := quasiMeasurePreserving_id_withDensity μ hw_meas hw_pos
    refine AEEqFun.ext ?_
    filter_upwards [(c • f).toLp.1.coeFn_compQuasiMeasurePreserving hqmp,
      AEEqFun.coeFn_smul c (f.toLp.1.compQuasiMeasurePreserving id hqmp),
      f.toLp.1.coeFn_compQuasiMeasurePreserving hqmp,
      hqmp.ae (Lp.coeFn_smul c f.toLp)] with x hcf hsmul hf hlp
    simp only [hcf, hsmul, hf, Function.comp_apply, id_eq, Pi.smul_apply]
    exact hlp

theorem weightedLpOneToAEEqFunLM_def (hw_meas : Measurable w) (hw_pos : ∀ x, 0 < w x)
    (f : WeightedLpOne 𝕜 μ w) :
    weightedLpOneToAEEqFunLM 𝕜 μ hw_meas hw_pos f =
      f.toLp.1.compQuasiMeasurePreserving id
        (quasiMeasurePreserving_id_withDensity μ hw_meas hw_pos) := by
  rfl

/-- Almost-everywhere agreement between `weightedLpOneToAEEqFunLM` and `f.toLp`. -/
theorem coeFn_weightedLpOneToAEEqFunLM (hw_meas : Measurable w) (hw_pos : ∀ x, 0 < w x)
    (f : WeightedLpOne 𝕜 μ w) :
    (weightedLpOneToAEEqFunLM 𝕜 μ hw_meas hw_pos f : α → 𝕜) =ᵐ[μ] f.toLp :=
  f.toLp.1.coeFn_compQuasiMeasurePreserving (quasiMeasurePreserving_id_withDensity μ hw_meas hw_pos)

/-- Injectivity of `weightedLpOneToAEEqFunLM`. -/
theorem weightedLpOneToAEEqFunLM_injective (hw_meas : Measurable w) (hw_pos : ∀ x, 0 < w x) :
    Function.Injective (weightedLpOneToAEEqFunLM 𝕜 μ hw_meas hw_pos) := by
  intro f g hfg
  ext1
  refine Lp.ext ?_
  have h_ae_μ : (f.toLp : α → 𝕜) =ᵐ[μ] (g.toLp : α → 𝕜) :=
    (coeFn_weightedLpOneToAEEqFunLM 𝕜 μ hw_meas hw_pos f).symm.trans <|
      (AEEqFun.ext_iff.mp hfg).trans (coeFn_weightedLpOneToAEEqFunLM 𝕜 μ hw_meas hw_pos g)
  exact (withDensity_absolutelyContinuous μ _).ae_eq h_ae_μ

variable {𝕜 μ}

/-- Every `f : WeightedLpOne 𝕜 μ w` has `x ↦ ‖(ι f) x‖ * w x` integrable with respect to `μ`. -/
theorem WeightedLpOne.integrable_norm_mul (hw_meas : Measurable w) (hw_pos : ∀ x, 0 < w x)
    (f : WeightedLpOne 𝕜 μ w) :
    Integrable (fun x ↦ ‖(weightedLpOneToAEEqFunLM 𝕜 μ hw_meas hw_pos f) x‖ * w x) μ := by
  have hf_meas : AEStronglyMeasurable
      (fun x ↦ ‖(weightedLpOneToAEEqFunLM 𝕜 μ hw_meas hw_pos f) x‖ * w x) μ :=
    (AEEqFun.aestronglyMeasurable _).norm.mul hw_meas.aestronglyMeasurable
  refine ⟨hf_meas, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hl_eq : ∫⁻ x, ‖‖(weightedLpOneToAEEqFunLM 𝕜 μ hw_meas hw_pos f) x‖ * w x‖ₑ ∂μ =
      ∫⁻ x, ‖(f.toLp : α → 𝕜) x‖ₑ ∂(μ.withDensity fun x ↦ ENNReal.ofReal (w x)) := by
    rw [lintegral_withDensity_eq_lintegral_mul_non_measurable₀ μ
      hw_meas.ennreal_ofReal.aemeasurable (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine lintegral_congr_ae ?_
    filter_upwards [coeFn_weightedLpOneToAEEqFunLM 𝕜 μ hw_meas hw_pos f] with x hx
    dsimp only [Pi.mul_apply]
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (hw_pos x).le),
      ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, hx, mul_comm]
  rw [hl_eq, ← eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable f.toLp)]
  exact Lp.eLpNorm_lt_top f.toLp

/-- Explicit integral formula `‖f‖ = ∫ x, ‖(ι f) x‖ * w x ∂μ` for the `WeightedLpOne` norm. -/
theorem WeightedLpOne.norm_eq_integral (hw_meas : Measurable w) (hw_pos : ∀ x, 0 < w x)
    (f : WeightedLpOne 𝕜 μ w) :
    ‖f‖ = ∫ x, ‖(weightedLpOneToAEEqFunLM 𝕜 μ hw_meas hw_pos f) x‖ * w x ∂μ := by
  have hint := WeightedLpOne.integrable_norm_mul hw_meas hw_pos f
  rw [integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun x ↦ mul_nonneg (norm_nonneg _) (hw_pos x).le)
    hint.aestronglyMeasurable]
  change ‖f.toLp‖ = _
  rw [Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable f.toLp)]
  congr 1
  rw [lintegral_withDensity_eq_lintegral_mul_non_measurable₀ μ
    hw_meas.ennreal_ofReal.aemeasurable (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine lintegral_congr_ae ?_
  filter_upwards [coeFn_weightedLpOneToAEEqFunLM 𝕜 μ hw_meas hw_pos f] with x hx
  dsimp only [Pi.mul_apply]
  rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, hx, mul_comm]

/-- Membership helper for `WeightedLpOne.ofIntegrable`. -/
private lemma memLp_withDensity_of_integrable_mul (hw_meas : Measurable w) (hw_pos : ∀ x, 0 < w x)
    {g : α → 𝕜} (hg : AEStronglyMeasurable g μ) (hint : Integrable (fun x ↦ ‖g x‖ * w x) μ) :
    MemLp g 1 (μ.withDensity fun x ↦ ENNReal.ofReal (w x)) := by
  have hg_ν : AEStronglyMeasurable g (μ.withDensity fun x ↦ ENNReal.ofReal (w x)) :=
    hg.mono_ac (withDensity_absolutelyContinuous μ _)
  rw [memLp_iff, eLpNorm_one_eq_lintegral_eNorm hg_ν,
    lintegral_withDensity_eq_lintegral_mul_non_measurable₀ μ
      hw_meas.ennreal_ofReal.aemeasurable (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hl : ∫⁻ x, ((fun x ↦ ENNReal.ofReal (w x)) * fun x ↦ ‖g x‖ₑ) x ∂μ =
      ∫⁻ x, ‖‖g x‖ * w x‖ₑ ∂μ := by
    refine lintegral_congr fun x ↦ ?_
    dsimp only [Pi.mul_apply]
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (hw_pos x).le),
      ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, mul_comm]
  rw [hl]
  exact hint.2

/-- Construct an element of `WeightedLpOne 𝕜 μ w` from a `μ`-a.e. strongly measurable function `g`
with `x ↦ ‖g x‖ * w x` `μ`-integrable. -/
def WeightedLpOne.ofIntegrable (hw_meas : Measurable w) (hw_pos : ∀ x, 0 < w x)
    (g : α → 𝕜) (hg : AEStronglyMeasurable g μ) (hint : Integrable (fun x ↦ ‖g x‖ * w x) μ) :
    WeightedLpOne 𝕜 μ w :=
  ⟨(memLp_withDensity_of_integrable_mul hw_meas hw_pos hg hint).toLp g⟩

/-- Almost-everywhere evaluation of `WeightedLpOne.ofIntegrable`. -/
theorem WeightedLpOne.coeFn_ofIntegrable (hw_meas : Measurable w) (hw_pos : ∀ x, 0 < w x)
    (g : α → 𝕜) (hg : AEStronglyMeasurable g μ) (hint : Integrable (fun x ↦ ‖g x‖ * w x) μ) :
    (weightedLpOneToAEEqFunLM 𝕜 μ hw_meas hw_pos
      (WeightedLpOne.ofIntegrable hw_meas hw_pos g hg hint) : α → 𝕜) =ᵐ[μ] g := by
  have hmem := memLp_withDensity_of_integrable_mul hw_meas hw_pos hg hint
  refine (coeFn_weightedLpOneToAEEqFunLM 𝕜 μ hw_meas hw_pos _).trans ?_
  change (hmem.toLp g : α → 𝕜) =ᵐ[μ] g
  simpa only [Function.comp_id] using
    (quasiMeasurePreserving_id_withDensity μ hw_meas hw_pos).ae_eq_comp hmem.coeFn_toLp

/-- Solidity of `WeightedLpOne 𝕜 μ w` for measurable strictly positive `w`. -/
theorem WeightedLpOne.solid (hw_meas : Measurable w) (hw_pos : ∀ x, 0 < w x)
    (g : WeightedLpOne 𝕜 μ w) (f : α →ₘ[μ] 𝕜)
    (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖(weightedLpOneToAEEqFunLM 𝕜 μ hw_meas hw_pos g) x‖) :
    ∃ f' : WeightedLpOne 𝕜 μ w,
      weightedLpOneToAEEqFunLM 𝕜 μ hw_meas hw_pos f' = f ∧ ‖f'‖ ≤ ‖g‖ := by
  have hdom : ∀ᵐ x ∂μ, ‖f x‖ * w x ≤
      ‖(weightedLpOneToAEEqFunLM 𝕜 μ hw_meas hw_pos g) x‖ * w x :=
    h.mono fun x hx ↦ mul_le_mul_of_nonneg_right hx (hw_pos x).le
  have hint : Integrable (fun x ↦ ‖f x‖ * w x) μ :=
    (WeightedLpOne.integrable_norm_mul hw_meas hw_pos g).mono'
      (f.aestronglyMeasurable.norm.mul hw_meas.aestronglyMeasurable)
      (hdom.mono fun x hx ↦ by
        rwa [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (hw_pos x).le)])
  let f' := WeightedLpOne.ofIntegrable hw_meas hw_pos f f.aestronglyMeasurable hint
  have hf'_eq : weightedLpOneToAEEqFunLM 𝕜 μ hw_meas hw_pos f' = f :=
    AEEqFun.ext (WeightedLpOne.coeFn_ofIntegrable hw_meas hw_pos f f.aestronglyMeasurable hint)
  refine ⟨f', hf'_eq, ?_⟩
  rw [WeightedLpOne.norm_eq_integral hw_meas hw_pos f',
    WeightedLpOne.norm_eq_integral hw_meas hw_pos g, hf'_eq]
  exact integral_mono_ae hint (WeightedLpOne.integrable_norm_mul hw_meas hw_pos g) hdom

/-- For any continuous strictly positive weight `w : α → ℝ` on a Borel topological space `α`,
`WeightedLpOne 𝕜 μ w` is a solid BF-space. -/
instance instIsSolidBFSpaceWeightedLpOne [TopologicalSpace α] [BorelSpace α]
    (hw_cont : Continuous w) (hw_pos : ∀ x, 0 < w x) :
    IsSolidBFSpace 𝕜 μ (weightedLpOneToAEEqFunLM 𝕜 μ hw_cont.measurable hw_pos) where
  injective := weightedLpOneToAEEqFunLM_injective 𝕜 μ hw_cont.measurable hw_pos
  locallyIntegrable f x₀ := by
    let U : Set α := {x | w x₀ / 2 < w x}
    have hUo : IsOpen U := isOpen_lt continuous_const hw_cont
    refine ⟨U, hUo.mem_nhds (half_lt_self (hw_pos x₀)), ?_⟩
    have h_int := (WeightedLpOne.integrable_norm_mul hw_cont.measurable hw_pos f).const_mul
      (2 / w x₀)
    refine h_int.integrableOn.mono' (AEEqFun.aestronglyMeasurable _).restrict ?_
    filter_upwards [ae_restrict_mem hUo.measurableSet] with x hxU
    exact norm_le_two_div_mul_weight (norm_nonneg _) (hw_pos x₀) (hw_pos x) (le_of_lt hxU)
  compact_l1_bound {K} hKc := by
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact ⟨1, zero_lt_one, fun _ ↦ by simp only [Measure.restrict_empty, integral_zero_measure,
        one_mul, norm_nonneg]⟩
    · obtain ⟨x₀, _, hmin⟩ := hKc.exists_isMinOn hKne hw_cont.continuousOn
      have hm_pos : 0 < w x₀ := hw_pos x₀
      let W : Set α := {x | w x₀ / 2 < w x}
      have hWo : IsOpen W := isOpen_lt continuous_const hw_cont
      have hKW : K ⊆ W := fun x hxK ↦ lt_of_lt_of_le (half_lt_self hm_pos) (hmin hxK)
      refine ⟨2 / w x₀, div_pos zero_lt_two hm_pos, fun f ↦ ?_⟩
      have h_glob : Integrable
          (fun x ↦ (2 / w x₀) *
            (‖(weightedLpOneToAEEqFunLM 𝕜 μ hw_cont.measurable hw_pos f) x‖ * w x)) μ :=
        (WeightedLpOne.integrable_norm_mul hw_cont.measurable hw_pos f).const_mul (2 / w x₀)
      have h_ae_W : ∀ᵐ x ∂μ.restrict W,
          ‖(weightedLpOneToAEEqFunLM 𝕜 μ hw_cont.measurable hw_pos f) x‖ ≤
            (2 / w x₀) *
              (‖(weightedLpOneToAEEqFunLM 𝕜 μ hw_cont.measurable hw_pos f) x‖ * w x) := by
        filter_upwards [ae_restrict_mem hWo.measurableSet] with x hxW
        exact norm_le_two_div_mul_weight (norm_nonneg _) hm_pos (hw_pos x) (le_of_lt hxW)
      have h_ae_K : ∀ᵐ x ∂μ.restrict K,
          ‖(weightedLpOneToAEEqFunLM 𝕜 μ hw_cont.measurable hw_pos f) x‖ ≤
            (2 / w x₀) *
              (‖(weightedLpOneToAEEqFunLM 𝕜 μ hw_cont.measurable hw_pos f) x‖ * w x) :=
        ae_mono (Measure.restrict_mono hKW le_rfl) h_ae_W
      have h_int_K : IntegrableOn
          (fun x ↦ ‖(weightedLpOneToAEEqFunLM 𝕜 μ hw_cont.measurable hw_pos f) x‖) K μ :=
        h_glob.integrableOn.mono' (AEEqFun.aestronglyMeasurable _).norm.restrict
          (h_ae_K.mono fun x hx ↦ by rwa [Real.norm_of_nonneg (norm_nonneg _)])
      calc ∫ x in K, ‖(weightedLpOneToAEEqFunLM 𝕜 μ hw_cont.measurable hw_pos f) x‖ ∂μ
          ≤ ∫ x in K, (2 / w x₀) *
              (‖(weightedLpOneToAEEqFunLM 𝕜 μ hw_cont.measurable hw_pos f) x‖ * w x) ∂μ :=
            integral_mono_ae h_int_K h_glob.integrableOn h_ae_K
        _ ≤ ∫ x, (2 / w x₀) *
              (‖(weightedLpOneToAEEqFunLM 𝕜 μ hw_cont.measurable hw_pos f) x‖ * w x) ∂μ :=
            setIntegral_le_integral h_glob
              (Eventually.of_forall fun x ↦
                mul_nonneg (div_nonneg zero_le_two hm_pos.le)
                  (mul_nonneg (norm_nonneg _) (hw_pos x).le))
        _ = (2 / w x₀) * ‖f‖ := by
            rw [integral_const_mul,
              ← WeightedLpOne.norm_eq_integral hw_cont.measurable hw_pos f]
  solid := WeightedLpOne.solid hw_cont.measurable hw_pos

/-- On a Borel space with finite measure on compacts and continuous positive weight `w`, the scalar
indicator of every compact measurable subset `K ⊆ α` belongs to `WeightedLpOne 𝕜 μ w`. -/
theorem WeightedLpOne.compact_indicator_mem [TopologicalSpace α] [BorelSpace α]
    [IsFiniteMeasureOnCompacts μ] (hw_cont : Continuous w) (hw_pos : ∀ x, 0 < w x)
    {K : Set α} (hKm : MeasurableSet K) (hKc : IsCompact K) :
    ∃ e : WeightedLpOne 𝕜 μ w,
      ∀ᵐ x ∂μ, (weightedLpOneToAEEqFunLM 𝕜 μ hw_cont.measurable hw_pos e) x =
        K.indicator (fun _ ↦ (1 : 𝕜)) x := by
  let g : α → 𝕜 := K.indicator fun _ ↦ (1 : 𝕜)
  have hg_meas : AEStronglyMeasurable g μ := aestronglyMeasurable_const.indicator hKm
  have : IsFiniteMeasure (μ.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hKc.measure_lt_top⟩
  have hint : Integrable (fun x ↦ ‖g x‖ * w x) μ := by
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · simp only [g, Set.indicator_empty, norm_zero, zero_mul]
      exact integrable_zero α ℝ μ
    · obtain ⟨x₁, _, hmax⟩ := hKc.exists_isMaxOn hKne hw_cont.continuousOn
      have hw_K : IntegrableOn w K μ :=
        (integrable_const (w x₁)).mono' hw_cont.measurable.aestronglyMeasurable.restrict
          (by
            filter_upwards [ae_restrict_mem hKm] with x hxK
            rw [Real.norm_of_nonneg (hw_pos x).le]
            exact hmax hxK)
      refine (hw_K.integrable_indicator hKm).congr (Eventually.of_forall fun x ↦ ?_)
      by_cases hxK : x ∈ K
      · simp [g, Set.indicator_of_mem hxK]
      · simp [g, Set.indicator_of_notMem hxK]
  exact ⟨WeightedLpOne.ofIntegrable hw_cont.measurable hw_pos g hg_meas hint,
    WeightedLpOne.coeFn_ofIntegrable hw_cont.measurable hw_pos g hg_meas hint⟩

/-- On a Hausdorff Borel space with finite measure on compacts and continuous positive weight `w`,
`WeightedLpOne 𝕜 μ w` satisfies `HasCompactIndicators`. -/
instance WeightedLpOne.instHasCompactIndicators [TopologicalSpace α] [T2Space α] [BorelSpace α]
    [IsFiniteMeasureOnCompacts μ] (hw_cont : Continuous w) (hw_pos : ∀ x, 0 < w x) :
    HasCompactIndicators 𝕜 μ (weightedLpOneToAEEqFunLM 𝕜 μ hw_cont.measurable hw_pos) where
  compact_indicator_mem hKc :=
    WeightedLpOne.compact_indicator_mem hw_cont hw_pos hKc.isClosed.measurableSet hKc

end WeightedLpOneEmbedding

end PaperLib.MeasureTheory

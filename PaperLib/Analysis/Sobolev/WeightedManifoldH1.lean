module

public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume

import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.Metrizable
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.MeasureTheory.Measure.Regular
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.Support
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Weighted Sobolev Spaces `H¹_V(M)` on Possibly Non-Compact Riemannian Manifolds

For a possibly non-compact smooth Riemannian manifold `(M, g)` with volume `dV` and an admissible
potential `V : M → ℝ` (`RiemannianSobolev.IsAdmissiblePotential`), `WeightedSobolevH1 I M V` is the
Hilbert completion of `SmoothCompactFun I M` (`C_c^∞(M)`) for `⟪u, v⟫ = ∫ ⟪∇u, ∇v⟫ dV + ∫ V u v dV`
under standard Lean axioms.
-/

public section

open Bundle Filter Function MeasureTheory Metric Module Set TauCeti TauCeti.Manifold
  TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

noncomputable section

namespace RiemannianSobolev

private theorem secondCountable_of_lindelof {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [LindelofSpace M] :
    SecondCountableTopology M := by
  have : SecondCountableTopology H := I.secondCountableTopology
  obtain ⟨s, hsc, hsU⟩ := LindelofSpace.elim_nhds_subcover (fun x : M ↦ (chartAt H x).source)
    fun x ↦ chart_source_mem_nhds H x
  exact ChartedSpace.secondCountable_of_countable_cover H hsU hsc

section Potential

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- A locally integrable potential `V : M → ℝ` bounded below a.e. by a positive constant. -/
class IsAdmissiblePotential (V : M → ℝ) : Prop where
  /-- Local integrability of `V` with respect to `riemannianVolume I M`. -/
  locallyIntegrable : LocallyIntegrable V (riemannianVolume I M)
  /-- Uniform positive almost-everywhere lower bound on `V`. -/
  exists_lower_bound : ∃ v₀ > 0, ∀ᵐ x ∂riemannianVolume I M, v₀ ≤ V x

/-- The weighted volume measure `V dV` on `(M, g)`. -/
def weightedMeasure (V : M → ℝ) : Measure M :=
  (riemannianVolume I M).withDensity (fun x ↦ ENNReal.ofReal (V x))

theorem weightedMeasure_def (V : M → ℝ) :
    weightedMeasure I M V = (riemannianVolume I M).withDensity (fun x ↦ ENNReal.ofReal (V x)) := by
  rw [weightedMeasure]

variable {I M}

theorem IsAdmissiblePotential.of_continuous {V : M → ℝ} (hV : Continuous V)
    (hpos : ∃ v₀ > 0, ∀ x : M, v₀ ≤ V x) : IsAdmissiblePotential I M V where
  locallyIntegrable := hV.locallyIntegrable
  exists_lower_bound := let ⟨v₀, hv₀, h⟩ := hpos; ⟨v₀, hv₀, Filter.Eventually.of_forall h⟩

theorem IsAdmissiblePotential.of_locallyBounded {V : M → ℝ}
    (hmeas : AEStronglyMeasurable V (riemannianVolume I M))
    (hbdd : ∀ K : Set M, IsCompact K → ∃ C : ℝ, ∀ᵐ x ∂(riemannianVolume I M).restrict K, |V x| ≤ C)
    (hpos : ∃ v₀ > 0, ∀ᵐ x ∂riemannianVolume I M, v₀ ≤ V x) : IsAdmissiblePotential I M V where
  locallyIntegrable := by
    have : LocallyCompactSpace H := I.locallyCompactSpace
    have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
    rw [locallyIntegrable_iff]; intro K hK; obtain ⟨C, hC⟩ := hbdd K hK
    have : IsFiniteMeasure ((riemannianVolume I M).restrict K) :=
      isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
    exact Integrable.mono' (integrable_const C) hmeas.restrict
      (hC.mono fun _ hx ↦ by rwa [Real.norm_eq_abs])
  exists_lower_bound := hpos

theorem IsAdmissiblePotential.ae_nonneg {V : M → ℝ} [hV : IsAdmissiblePotential I M V] :
    ∀ᵐ x ∂riemannianVolume I M, 0 ≤ V x :=
  let ⟨_, hv₀, h⟩ := hV.exists_lower_bound; h.mono fun _ hx ↦ hv₀.le.trans hx

theorem IsAdmissiblePotential.aestronglyMeasurable {V : M → ℝ} [hV : IsAdmissiblePotential I M V] :
    AEStronglyMeasurable V (riemannianVolume I M) := by
  have := secondCountable_of_lindelof I M; exact hV.locallyIntegrable.aestronglyMeasurable

end Potential

section SmoothCompact

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]

/-- The real vector subspace of smooth real-valued functions on `M` with compact support. -/
def smoothCompactSubmodule : Submodule ℝ C^∞⟮I, M; ℝ⟯ where
  carrier := {u | HasCompactSupport (u : M → ℝ)}
  add_mem' {_ _} hu hv := hu.add hv
  zero_mem' := HasCompactSupport.zero
  smul_mem' _ {_} hu := hu.smul_left

/-- Smooth real-valued functions with compact support on `M`. -/
abbrev SmoothCompactFun : Type _ := smoothCompactSubmodule I M

variable {I M}

@[simp] theorem mem_smoothCompactSubmodule_iff {u : C^∞⟮I, M; ℝ⟯} :
    u ∈ smoothCompactSubmodule I M ↔ HasCompactSupport (u : M → ℝ) := by
  rw [smoothCompactSubmodule]; rfl

/-- Coercion of compactly supported smooth functions to `M → ℝ`. -/
instance instDFunLikeSmoothCompactFun : DFunLike (SmoothCompactFun I M) M (fun _ ↦ ℝ) where
  coe u := (u.1 : M → ℝ)
  coe_injective _ _ h := Subtype.ext (DFunLike.ext _ _ (congrFun h))

/-- Construct an element of `SmoothCompactFun I M` from a smooth map and compact support. -/
def SmoothCompactFun.mk (f : C^∞⟮I, M; ℝ⟯) (hsupp : HasCompactSupport (f : M → ℝ)) :
    SmoothCompactFun I M := ⟨f, mem_smoothCompactSubmodule_iff.2 hsupp⟩

@[ext] theorem SmoothCompactFun.ext {u v : SmoothCompactFun I M} (h : ∀ x, u x = v x) : u = v :=
  DFunLike.ext u v h

@[simp] theorem SmoothCompactFun.coe_zero : ⇑(0 : SmoothCompactFun I M) = 0 := rfl

@[simp] theorem SmoothCompactFun.coe_add (u v : SmoothCompactFun I M) : ⇑(u + v) = ⇑u + ⇑v := rfl

@[simp] theorem SmoothCompactFun.coe_neg (u : SmoothCompactFun I M) : ⇑(-u) = -⇑u := rfl

@[simp] theorem SmoothCompactFun.coe_sub (u v : SmoothCompactFun I M) : ⇑(u - v) = ⇑u - ⇑v := rfl

@[simp] theorem SmoothCompactFun.coe_smul (c : ℝ) (u : SmoothCompactFun I M) :
    ⇑(c • u) = c • ⇑u := rfl

@[simp] theorem SmoothCompactFun.coe_mk (f : C^∞⟮I, M; ℝ⟯) (hsupp : HasCompactSupport (f : M → ℝ)) :
    ⇑(SmoothCompactFun.mk (I := I) (M := M) f hsupp) = (f : M → ℝ) := by
  rw [SmoothCompactFun.mk]; rfl

theorem SmoothCompactFun.contMDiff (u : SmoothCompactFun I M) : ContMDiff I 𝓘(ℝ) ∞ (u : M → ℝ) :=
  u.1.contMDiff

theorem SmoothCompactFun.continuous (u : SmoothCompactFun I M) : Continuous (u : M → ℝ) :=
  u.contMDiff.continuous

@[simp] theorem SmoothCompactFun.hasCompactSupport (u : SmoothCompactFun I M) :
    HasCompactSupport (u : M → ℝ) := mem_smoothCompactSubmodule_iff.1 u.2

end SmoothCompact

section PreHilbert

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M] (V : M → ℝ)

/-- Type synonym of `SmoothCompactFun I M` carrying the weighted `H¹_V` pre-inner product. -/
def PreWeightedSobolevH1 : Type _ := let _ := V; SmoothCompactFun I M

/-- Additive group structure on `PreWeightedSobolevH1 I M V`. -/
instance instAddCommGroupPreWeightedSobolevH1 : AddCommGroup (PreWeightedSobolevH1 I M V) :=
  inferInstanceAs (AddCommGroup (SmoothCompactFun I M))

/-- Real module structure on `PreWeightedSobolevH1 I M V`. -/
instance instModulePreWeightedSobolevH1 : Module ℝ (PreWeightedSobolevH1 I M V) :=
  inferInstanceAs (Module ℝ (SmoothCompactFun I M))

namespace PreWeightedSobolevH1

variable {I M V}

/-- View a compactly supported smooth function as an element of `PreWeightedSobolevH1`. -/
def toPre : SmoothCompactFun I M ≃ₗ[ℝ] PreWeightedSobolevH1 I M V := LinearEquiv.refl ℝ _

/-- View an element of `PreWeightedSobolevH1` as a compactly supported smooth function. -/
def ofPre : PreWeightedSobolevH1 I M V ≃ₗ[ℝ] SmoothCompactFun I M := toPre.symm

@[simp] theorem toPre_ofPre (u : PreWeightedSobolevH1 I M V) : toPre (ofPre u) = u := by
  rw [toPre, ofPre]; rfl

@[simp] theorem ofPre_toPre (u : SmoothCompactFun I M) : ofPre (toPre (V := V) u) = u := by
  rw [toPre, ofPre]; rfl

variable [FiniteDimensional ℝ E] [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M]
  [LindelofSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

private theorem integrable_inner_mgradient_sc (u v : SmoothCompactFun I M) :
    Integrable (fun x ↦ ⟪mgradient I (u : M → ℝ) x, mgradient I (v : M → ℝ) x⟫_ℝ)
      (riemannianVolume I M) :=
  (continuous_inner_mgradient (u.contMDiff.of_le (by simp))
    (v.contMDiff.of_le (by simp))).integrable_of_hasCompactSupport
    (u.hasCompactSupport.inner_mgradient (I := I) (mgradient I (v : M → ℝ)))

private theorem integrable_potential_mul_sc [hV : IsAdmissiblePotential I M V]
    (u v : SmoothCompactFun I M) :
    Integrable (fun x ↦ V x * (u x * v x)) (riemannianVolume I M) := by
  let f : M → ℝ := fun x ↦ u x * v x
  have hcomp : HasCompactSupport f := u.hasCompactSupport.mul_right
  have hcont : Continuous f := u.continuous.mul v.continuous
  have hVint := hV.locallyIntegrable.integrableOn_isCompact hcomp.isCompact
  obtain ⟨C, hC⟩ := hcomp.isCompact.exists_bound_of_continuousOn hcont.continuousOn
  have hint_on : IntegrableOn (fun x ↦ V x * f x) (tsupport f) (riemannianVolume I M) :=
    Integrable.mono' (hVint.norm.const_mul C)
      (hVint.aestronglyMeasurable.mul hcont.aestronglyMeasurable)
      ((ae_restrict_mem (isClosed_tsupport f).measurableSet).mono fun x hx ↦ by
        rw [Real.norm_eq_abs, abs_mul, mul_comm C]
        exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hC x hx) (abs_nonneg _))
  rw [← integrableOn_univ, ← Set.union_compl_self (tsupport f)]
  exact hint_on.union ((integrableOn_zero (μ := riemannianVolume I M)).congr_fun
    (fun _ hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx])
    (isClosed_tsupport f).isOpen_compl.measurableSet)

private theorem integral_potential_mul_add_left [IsAdmissiblePotential I M V]
    (u v w : SmoothCompactFun I M) :
    ∫ x, V x * ((u + v) x * w x) ∂riemannianVolume I M =
      ∫ x, V x * (u x * w x) ∂riemannianVolume I M +
        ∫ x, V x * (v x * w x) ∂riemannianVolume I M := by
  rw [show (fun x ↦ V x * ((u + v) x * w x)) = fun x ↦ V x * (u x * w x) + V x * (v x * w x) by
    ext x; simp only [SmoothCompactFun.coe_add, Pi.add_apply]; ring]
  exact integral_add (integrable_potential_mul_sc u w) (integrable_potential_mul_sc v w)

private theorem integral_inner_mgradient_add_left_sc (u v w : SmoothCompactFun I M) :
    ∫ x, ⟪mgradient I ((u + v : SmoothCompactFun I M) : M → ℝ) x, mgradient I (w : M → ℝ) x⟫_ℝ
        ∂riemannianVolume I M =
      ∫ x, ⟪mgradient I (u : M → ℝ) x, mgradient I (w : M → ℝ) x⟫_ℝ ∂riemannianVolume I M +
        ∫ x, ⟪mgradient I (v : M → ℝ) x, mgradient I (w : M → ℝ) x⟫_ℝ ∂riemannianVolume I M := by
  have hu := u.contMDiff.of_le (n := ∞) (m := 1) (by simp)
  have hv := v.contMDiff.of_le (n := ∞) (m := 1) (by simp)
  rw [SmoothCompactFun.coe_add, mgradient_add (hu.mdifferentiable one_ne_zero)
    (hv.mdifferentiable one_ne_zero)]
  simp only [Pi.add_apply, inner_add_left]
  exact integral_add (integrable_inner_mgradient_sc u w) (integrable_inner_mgradient_sc v w)

/-- The `H¹_V` pre-inner product `∫ ⟪∇u, ∇v⟫ dV + ∫ V u v dV` on `SmoothCompactFun I M`. -/
abbrev preInner [IsAdmissiblePotential I M V] :
    PreInnerProductSpace.Core ℝ (PreWeightedSobolevH1 I M V) where
  inner u v :=
    ∫ x, ⟪mgradient I (ofPre u : M → ℝ) x, mgradient I (ofPre v : M → ℝ) x⟫_ℝ
      ∂riemannianVolume I M + ∫ x, V x * (ofPre u x * ofPre v x) ∂riemannianVolume I M
  conj_inner_symm u v := by
    simp only [conj_trivial, real_inner_comm (mgradient I (ofPre u : M → ℝ) _),
      mul_comm (ofPre u _)]
  re_inner_nonneg _ := by
    simp only [RCLike.re_to_real]
    exact add_nonneg (integral_nonneg fun _ ↦ real_inner_self_nonneg) (integral_nonneg_of_ae
      ((IsAdmissiblePotential.ae_nonneg (I := I) (M := M) (V := V)).mono
        fun _ hVx ↦ mul_nonneg hVx (mul_self_nonneg _)))
  add_left _ _ _ := by
    simp only [map_add, integral_inner_mgradient_add_left_sc, integral_potential_mul_add_left]; ring
  smul_left u v r := by
    have hmul : (fun x ↦ V x * (r * ofPre u x * ofPre v x)) =
        fun x ↦ r * (V x * (ofPre u x * ofPre v x)) := by ext x; ring
    simp only [map_smul, SmoothCompactFun.coe_smul, Pi.smul_apply, smul_eq_mul, mgradient_smul,
      inner_smul_left, conj_trivial, hmul, integral_const_mul]; ring

/-- Seminormed group structure on `PreWeightedSobolevH1 I M V`. -/
instance instSeminormedAddCommGroupPreWeightedSobolevH1 [IsAdmissiblePotential I M V] :
    SeminormedAddCommGroup (PreWeightedSobolevH1 I M V) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (c := preInner)

/-- Inner product space structure on `PreWeightedSobolevH1 I M V`. -/
instance instInnerProductSpacePreWeightedSobolevH1 [IsAdmissiblePotential I M V] :
    InnerProductSpace ℝ (PreWeightedSobolevH1 I M V) := InnerProductSpace.ofCore preInner

theorem inner_toPre [IsAdmissiblePotential I M V] (u v : SmoothCompactFun I M) :
    ⟪toPre (V := V) u, toPre (V := V) v⟫_ℝ =
      ∫ x, ⟪mgradient I (u : M → ℝ) x, mgradient I (v : M → ℝ) x⟫_ℝ ∂riemannianVolume I M +
        ∫ x, V x * (u x * v x) ∂riemannianVolume I M := by rw [toPre]; rfl

end PreWeightedSobolevH1
end PreHilbert

section WeightedH1

private def mkSmoothCompactL2Linear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [MeasurableSpace M] (μ : Measure M)
    (hmem : ∀ u : SmoothCompactFun I M, MemLp (u : M → ℝ) 2 μ) :
    SmoothCompactFun I M →ₗ[ℝ] Lp ℝ 2 μ where
  toFun u := (hmem u).toLp _
  map_add' u v := Lp.ext (by
    filter_upwards [(hmem (u + v)).coeFn_toLp, Lp.coeFn_add ((hmem u).toLp _) ((hmem v).toLp _),
      (hmem u).coeFn_toLp, (hmem v).coeFn_toLp] with _ h1 h2 h3 h4
    rw [h1, h2, Pi.add_apply, h3, h4, SmoothCompactFun.coe_add, Pi.add_apply])
  map_smul' c u := Lp.ext (by
    filter_upwards [(hmem (c • u)).coeFn_toLp, Lp.coeFn_smul c ((hmem u).toLp _),
      (hmem u).coeFn_toLp] with _ h1 h2 h3
    rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3, SmoothCompactFun.coe_smul, Pi.smul_apply])

private theorem inner_mkSmoothCompactL2Linear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [MeasurableSpace M] (μ : Measure M)
    (hmem : ∀ u : SmoothCompactFun I M, MemLp (u : M → ℝ) 2 μ) (u v : SmoothCompactFun I M) :
    ⟪mkSmoothCompactL2Linear μ hmem u, mkSmoothCompactL2Linear μ hmem v⟫_ℝ =
      ∫ x, u x * v x ∂μ := by
  change ⟪(hmem u).toLp _, (hmem v).toLp _⟫_ℝ = _; rw [L2.inner_toLp]
  exact integral_congr_ae ((hmem u).coeFn_toLp.mono fun _ hx ↦ by simp [hx, mul_comm])

private theorem hasCompactSupport_laplaceBeltrami_sc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (φ : SmoothCompactFun I M) : HasCompactSupport (laplaceBeltrami I (φ : M → ℝ)) := by
  refine HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport.isCompact fun x hx ↦ ?_
  by_contra hnot; refine hx ?_; rw [laplaceBeltrami_def]
  refine divergence_eq_zero_of_notMem_tsupport (E := E) I (X := mgradient I (φ : M → ℝ)) fun h ↦
    hnot (closure_minimal (fun y (hy : y ∈ Function.support
      (fun z ↦ (mgradient I (φ : M → ℝ) z : E))) ↦ by_contra fun hy_not ↦ hy ?_)
      (isClosed_tsupport _) h)
  change (mgradient I (φ : M → ℝ) y : E) = 0
  rw [mgradient_eq_zero_iff.mpr ((notMem_tsupport_iff_eventuallyEq.mp hy_not).mvfderiv_eq.trans
    mvfderiv_zero)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

private theorem memLp_smoothCompact (u : SmoothCompactFun I M) :
    MemLp (u : M → ℝ) 2 (riemannianVolume I M) :=
  u.continuous.memLp_of_hasCompactSupport u.hasCompactSupport

variable {V : M → ℝ} [hV : IsAdmissiblePotential I M V]

variable (I M V) in
/-- The **weighted Sobolev space** `H¹_V(M)`: the Hilbert completion of `SmoothCompactFun I M`. -/
abbrev WeightedSobolevH1 := UniformSpace.Completion (PreWeightedSobolevH1 I M V)

/-- Inclusion of compactly supported smooth functions into `WeightedSobolevH1 I M V`. -/
def ofSmoothCompact : SmoothCompactFun I M →ₗ[ℝ] WeightedSobolevH1 I M V :=
  UniformSpace.Completion.toComplL.toLinearMap ∘ₗ PreWeightedSobolevH1.toPre.toLinearMap

theorem ofSmoothCompact_apply (u : SmoothCompactFun I M) :
    ofSmoothCompact (V := V) u =
      ((PreWeightedSobolevH1.toPre (V := V) u : PreWeightedSobolevH1 I M V) :
        WeightedSobolevH1 I M V) := by rw [ofSmoothCompact]; rfl

@[simp] theorem inner_ofSmoothCompact (u v : SmoothCompactFun I M) :
    ⟪ofSmoothCompact (V := V) u, ofSmoothCompact (V := V) v⟫_ℝ =
      ∫ x, ⟪mgradient I (u : M → ℝ) x, mgradient I (v : M → ℝ) x⟫_ℝ ∂riemannianVolume I M +
        ∫ x, V x * (u x * v x) ∂riemannianVolume I M := by
  rw [ofSmoothCompact_apply, ofSmoothCompact_apply, UniformSpace.Completion.inner_coe,
    PreWeightedSobolevH1.inner_toPre]

theorem norm_ofSmoothCompact_sq (u : SmoothCompactFun I M) :
    ‖ofSmoothCompact (V := V) u‖ ^ 2 =
      ∫ x, ‖mgradient I (u : M → ℝ) x‖ ^ 2 ∂riemannianVolume I M +
        ∫ x, V x * u x ^ 2 ∂riemannianVolume I M := by
  rw [← real_inner_self_eq_norm_sq, inner_ofSmoothCompact]
  simp only [real_inner_self_eq_norm_sq, sq]

theorem denseRange_ofSmoothCompact : DenseRange (ofSmoothCompact (I := I) (M := M) (V := V)) :=
  UniformSpace.Completion.denseRange_coe.comp PreWeightedSobolevH1.toPre.surjective.denseRange
    (UniformSpace.Completion.continuous_coe _)

@[elab_as_elim]
theorem induction_on {p : WeightedSobolevH1 I M V → Prop} (w : WeightedSobolevH1 I M V)
    (hp : IsClosed {w | p w}) (h : ∀ u : SmoothCompactFun I M, p (ofSmoothCompact u)) : p w :=
  denseRange_ofSmoothCompact.induction_on w hp h

private theorem mul_norm_sc_L2_sq_le {v₀ : ℝ}
    (hV_lb : ∀ᵐ x ∂riemannianVolume I M, v₀ ≤ V x) (u : SmoothCompactFun I M) :
    v₀ * ‖mkSmoothCompactL2Linear (riemannianVolume I M) memLp_smoothCompact u‖ ^ 2 ≤
      ‖PreWeightedSobolevH1.toPre (V := V) u‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_mkSmoothCompactL2Linear,
    PreWeightedSobolevH1.inner_toPre, ← integral_const_mul]
  exact le_add_of_nonneg_of_le (integral_nonneg fun _ ↦ real_inner_self_nonneg)
    (integral_mono_ae (((u.continuous.mul u.continuous).integrable_of_hasCompactSupport
      u.hasCompactSupport.mul_right).const_mul v₀)
      (PreWeightedSobolevH1.integrable_potential_mul_sc u u)
      (hV_lb.mono fun _ hx ↦ mul_le_mul_of_nonneg_right hx (mul_self_nonneg _)))

private def preToL2 : PreWeightedSobolevH1 I M V →L[ℝ] Lp ℝ 2 (riemannianVolume I M) :=
  let v₀ := hV.exists_lower_bound.choose
  let hv₀ := hV.exists_lower_bound.choose_spec.1
  let hlb := hV.exists_lower_bound.choose_spec.2
  LinearMap.mkContinuous ((mkSmoothCompactL2Linear (riemannianVolume I M) memLp_smoothCompact).comp
    PreWeightedSobolevH1.ofPre.toLinearMap) (Real.sqrt v₀⁻¹) fun u ↦ by
      obtain ⟨u, rfl⟩ := PreWeightedSobolevH1.toPre.surjective u
      rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
        mul_pow, Real.sq_sqrt (inv_nonneg.2 hv₀.le), inv_mul_eq_div, le_div_iff₀ hv₀, mul_comm]
      simpa using mul_norm_sc_L2_sq_le hlb u

/-- Continuous linear embedding `WeightedSobolevH1 I M V →L[ℝ] L²(M, dV)`. -/
def toL2 : WeightedSobolevH1 I M V →L[ℝ] Lp ℝ 2 (riemannianVolume I M) := preToL2.fromCompletion

theorem toL2_ofSmoothCompact_ae (u : SmoothCompactFun I M) :
    toL2 (V := V) (ofSmoothCompact u) =ᵐ[riemannianVolume I M] (u : M → ℝ) := by
  rw [toL2, ofSmoothCompact_apply, ContinuousLinearMap.fromCompletion_apply_coe]
  exact (memLp_smoothCompact u).coeFn_toLp

@[simp] theorem inner_toL2_ofSmoothCompact (u v : SmoothCompactFun I M) :
    ⟪toL2 (V := V) (ofSmoothCompact u), toL2 (V := V) (ofSmoothCompact v)⟫_ℝ =
      ∫ x, u x * v x ∂riemannianVolume I M := by
  rw [toL2, ofSmoothCompact_apply, ofSmoothCompact_apply,
    ContinuousLinearMap.fromCompletion_apply_coe, ContinuousLinearMap.fromCompletion_apply_coe]
  exact inner_mkSmoothCompactL2Linear _ memLp_smoothCompact u v

theorem mul_norm_toL2_sq_le {v₀ : ℝ} (hV_lb : ∀ᵐ x ∂riemannianVolume I M, v₀ ≤ V x)
    (w : WeightedSobolevH1 I M V) : v₀ * ‖toL2 w‖ ^ 2 ≤ ‖w‖ ^ 2 :=
  induction_on w (isClosed_le (by fun_prop) (by fun_prop)) fun u ↦ by
    simpa [toL2, ofSmoothCompact_apply, ContinuousLinearMap.fromCompletion_apply_coe,
      UniformSpace.Completion.norm_coe, preToL2] using mul_norm_sc_L2_sq_le hV_lb u

theorem norm_toL2_le {v₀ : ℝ} (hv₀ : 0 < v₀) (hV_lb : ∀ᵐ x ∂riemannianVolume I M, v₀ ≤ V x)
    (w : WeightedSobolevH1 I M V) : ‖toL2 w‖ ≤ Real.sqrt v₀⁻¹ * ‖w‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
    mul_pow, Real.sq_sqrt (inv_nonneg.2 hv₀.le), inv_mul_eq_div, le_div_iff₀ hv₀, mul_comm]
  exact mul_norm_toL2_sq_le hV_lb w

private theorem aemeasurable_ofReal_V :
    AEMeasurable (fun x ↦ ENNReal.ofReal (V x)) (riemannianVolume I M) :=
  (IsAdmissiblePotential.aestronglyMeasurable
    (I := I) (M := M) (V := V)).aemeasurable.ennreal_ofReal

private theorem memLp_weighted_sc (u : SmoothCompactFun I M) :
    MemLp (u : M → ℝ) 2 (weightedMeasure I M V) := by
  rw [memLp_two_iff_integrable_sq_norm u.continuous.aestronglyMeasurable, weightedMeasure_def,
    integrable_withDensity_iff_integrable_smul₀' (aemeasurable_ofReal_V (V := V))
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact (PreWeightedSobolevH1.integrable_potential_mul_sc (V := V) u u).congr
    ((IsAdmissiblePotential.ae_nonneg (I := I) (M := M) (V := V)).mono fun _ hVx ↦ by
      dsimp only; rw [ENNReal.toReal_ofReal hVx, smul_eq_mul, Real.norm_eq_abs, sq_abs, sq])

private theorem integral_weightedMeasure_eq (f : M → ℝ) :
    ∫ x, f x ∂weightedMeasure I M V =
      ∫ x, (ENNReal.ofReal (V x)).toReal • f x ∂riemannianVolume I M := by
  rw [weightedMeasure_def]
  exact integral_withDensity_eq_integral_toReal_smul₀
    (aemeasurable_ofReal_V (E := E) (H := H) (I := I) (M := M) (V := V))
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) f

private theorem inner_weighted_sc (u v : SmoothCompactFun I M) :
    ⟪mkSmoothCompactL2Linear (I := I) (weightedMeasure I M V) (memLp_weighted_sc (I := I) (V := V))
        u, mkSmoothCompactL2Linear (I := I) (weightedMeasure I M V)
        (memLp_weighted_sc (I := I) (V := V)) v⟫_ℝ =
      ∫ x, V x * (u x * v x) ∂riemannianVolume I M := by
  rw [inner_mkSmoothCompactL2Linear, integral_weightedMeasure_eq]
  exact integral_congr_ae ((IsAdmissiblePotential.ae_nonneg (I := I) (M := M) (V := V)).mono
    fun _ hVx ↦ by dsimp only; rw [ENNReal.toReal_ofReal hVx, smul_eq_mul])

private def preToWeightedL2 : PreWeightedSobolevH1 I M V →L[ℝ] Lp ℝ 2 (weightedMeasure I M V) :=
  LinearMap.mkContinuous ((mkSmoothCompactL2Linear (I := I) (weightedMeasure I M V)
    (memLp_weighted_sc (I := I) (V := V))).comp PreWeightedSobolevH1.ofPre.toLinearMap) 1 fun u ↦ by
      obtain ⟨u, rfl⟩ := PreWeightedSobolevH1.toPre.surjective u
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
        ← real_inner_self_eq_norm_sq, PreWeightedSobolevH1.inner_toPre]
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
        PreWeightedSobolevH1.ofPre_toPre, inner_weighted_sc]
      exact le_add_of_nonneg_left (integral_nonneg fun _ ↦ real_inner_self_nonneg)

/-- Continuous linear embedding `WeightedSobolevH1 I M V →L[ℝ] L²(M, V dV)`. -/
def toWeightedL2 : WeightedSobolevH1 I M V →L[ℝ] Lp ℝ 2 (weightedMeasure I M V) :=
  preToWeightedL2.fromCompletion

theorem toWeightedL2_ofSmoothCompact_ae (u : SmoothCompactFun I M) :
    toWeightedL2 (V := V) (ofSmoothCompact u) =ᵐ[weightedMeasure I M V] (u : M → ℝ) := by
  rw [toWeightedL2, ofSmoothCompact_apply, ContinuousLinearMap.fromCompletion_apply_coe]
  exact (memLp_weighted_sc (V := V) u).coeFn_toLp

@[simp] theorem inner_toWeightedL2_ofSmoothCompact (u v : SmoothCompactFun I M) :
    ⟪toWeightedL2 (V := V) (ofSmoothCompact u), toWeightedL2 (V := V) (ofSmoothCompact v)⟫_ℝ =
      ∫ x, V x * (u x * v x) ∂riemannianVolume I M := by
  rw [toWeightedL2, ofSmoothCompact_apply, ofSmoothCompact_apply,
    ContinuousLinearMap.fromCompletion_apply_coe, ContinuousLinearMap.fromCompletion_apply_coe]
  exact inner_weighted_sc u v

theorem norm_toWeightedL2_le (w : WeightedSobolevH1 I M V) : ‖toWeightedL2 w‖ ≤ ‖w‖ :=
  induction_on w (isClosed_le (by fun_prop) continuous_norm) fun _ ↦ by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, inner_toWeightedL2_ofSmoothCompact, inner_ofSmoothCompact]
    exact le_add_of_nonneg_left (integral_nonneg fun _ ↦ real_inner_self_nonneg)

theorem toWeightedL2_ae_eq_toL2 (w : WeightedSobolevH1 I M V) :
    toWeightedL2 w =ᵐ[riemannianVolume I M] toL2 w := by
  obtain ⟨v₀, hv₀, hlb⟩ := hV.exists_lower_bound
  have hμ_ac : riemannianVolume I M ≪ weightedMeasure I M V := by
    rw [weightedMeasure_def]
    exact withDensity_absolutelyContinuous' (aemeasurable_ofReal_V (V := V))
      (hlb.mono fun _ hx ↦ (ENNReal.ofReal_pos.2 (hv₀.trans_le hx)).ne')
  have hle_m : riemannianVolume I M ≤ ENNReal.ofReal v₀⁻¹ • weightedMeasure I M V := by
    rw [weightedMeasure_def]; refine Measure.le_iff.2 fun s hs ↦ ?_
    rw [smul_apply, smul_eq_mul, withDensity_apply _ hs, ← setLIntegral_one,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono_ae ((aemeasurable_ofReal_V (V := V)).const_mul _).restrict
      (hlb.mono fun _ hx _ ↦ ?_)
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 hv₀.le)]
    exact ENNReal.one_le_ofReal.2 (by rwa [inv_mul_eq_div, one_le_div hv₀])
  let incl := Lp.LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) (c := ENNReal.ofReal v₀⁻¹)
    ENNReal.ofReal_ne_top hle_m
  have hcl : IsClosed {w : WeightedSobolevH1 I M V |
      toWeightedL2 w =ᵐ[riemannianVolume I M] toL2 w} := by
    rw [show {w : WeightedSobolevH1 I M V | toWeightedL2 w =ᵐ[riemannianVolume I M] toL2 w} =
        {w | incl (toWeightedL2 w) = toL2 w} by
      ext w; simp only [Set.mem_ofPred_eq]
      exact ⟨fun h ↦ Lp.ext ((Lp.coeFn_LpToLpOfMeasureLeSMul _ _ _).trans h),
        fun h ↦ (Lp.coeFn_LpToLpOfMeasureLeSMul _ _ _).symm.trans (by rw [h])⟩]
    exact isClosed_eq (incl.continuous.comp toWeightedL2.continuous) toL2.continuous
  exact induction_on w hcl fun u ↦
    (hμ_ac.ae_eq (toWeightedL2_ofSmoothCompact_ae u)).trans (toL2_ofSmoothCompact_ae u).symm

/-- The **potential bilinear form** `(w, v) ↦ ⟪toWeightedL2 w, toWeightedL2 v⟫`. -/
def potentialForm : WeightedSobolevH1 I M V →L[ℝ] WeightedSobolevH1 I M V →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp toWeightedL2 toWeightedL2

/-- The **Dirichlet bilinear form** `D(w, v) = ⟪w, v⟫_{H¹_V} - potentialForm w v`. -/
def dirichletForm : WeightedSobolevH1 I M V →L[ℝ] WeightedSobolevH1 I M V →L[ℝ] ℝ :=
  innerSL ℝ - (innerSL ℝ).bilinearComp (toWeightedL2 (I := I) (M := M) (V := V)) toWeightedL2

@[simp] theorem potentialForm_apply (w v : WeightedSobolevH1 I M V) :
    potentialForm w v = ⟪toWeightedL2 w, toWeightedL2 v⟫_ℝ := by rw [potentialForm]; rfl

@[simp] theorem dirichletForm_apply (w v : WeightedSobolevH1 I M V) :
    dirichletForm w v = ⟪w, v⟫_ℝ - potentialForm w v := by rw [dirichletForm, potentialForm]; rfl

theorem inner_eq_dirichletForm_add_potentialForm (w v : WeightedSobolevH1 I M V) :
    ⟪w, v⟫_ℝ = dirichletForm w v + potentialForm w v := by rw [dirichletForm_apply, sub_add_cancel]

theorem potentialForm_ofSmoothCompact (u v : SmoothCompactFun I M) :
    potentialForm (ofSmoothCompact (V := V) u) (ofSmoothCompact (V := V) v) =
      ∫ x, V x * (u x * v x) ∂riemannianVolume I M := by
  rw [potentialForm_apply, inner_toWeightedL2_ofSmoothCompact]

theorem dirichletForm_ofSmoothCompact (u v : SmoothCompactFun I M) :
    dirichletForm (ofSmoothCompact (V := V) u) (ofSmoothCompact (V := V) v) =
      ∫ x, ⟪mgradient I (u : M → ℝ) x, mgradient I (v : M → ℝ) x⟫_ℝ ∂riemannianVolume I M := by
  rw [dirichletForm_apply, inner_ofSmoothCompact, potentialForm_ofSmoothCompact,
    add_sub_cancel_right]

theorem potentialForm_comm (w v : WeightedSobolevH1 I M V) :
    potentialForm w v = potentialForm v w := by
  rw [potentialForm_apply, potentialForm_apply, real_inner_comm]

theorem dirichletForm_comm (w v : WeightedSobolevH1 I M V) :
    dirichletForm w v = dirichletForm v w := by
  rw [dirichletForm_apply, dirichletForm_apply, real_inner_comm, potentialForm_comm]

theorem potentialForm_self_nonneg (w : WeightedSobolevH1 I M V) : 0 ≤ potentialForm w w := by
  rw [potentialForm_apply]; exact real_inner_self_nonneg

theorem dirichletForm_self_nonneg (w : WeightedSobolevH1 I M V) : 0 ≤ dirichletForm w w :=
  induction_on w (isClosed_le continuous_const (by fun_prop)) fun _ ↦ by
    rw [dirichletForm_ofSmoothCompact]; exact integral_nonneg fun _ ↦ real_inner_self_nonneg

theorem mul_norm_toL2_sq_le_potentialForm {v₀ : ℝ}
    (hV_lb : ∀ᵐ x ∂riemannianVolume I M, v₀ ≤ V x) (w : WeightedSobolevH1 I M V) :
    v₀ * ‖toL2 w‖ ^ 2 ≤ potentialForm w w :=
  induction_on w (isClosed_le (by fun_prop) (by fun_prop)) fun u ↦ by
    rw [← real_inner_self_eq_norm_sq, inner_toL2_ofSmoothCompact, potentialForm_ofSmoothCompact,
      ← integral_const_mul]
    exact integral_mono_ae (((u.continuous.mul u.continuous).integrable_of_hasCompactSupport
      u.hasCompactSupport.mul_right).const_mul v₀)
      (PreWeightedSobolevH1.integrable_potential_mul_sc u u)
      (hV_lb.mono fun _ hx ↦ mul_le_mul_of_nonneg_right hx (mul_self_nonneg _))

theorem potentialForm_eq_integral (w v : WeightedSobolevH1 I M V) :
    potentialForm w v = ∫ x, V x * (toL2 w x * toL2 v x) ∂riemannianVolume I M := by
  rw [potentialForm_apply, L2.inner_def, integral_weightedMeasure_eq]; refine integral_congr_ae ?_
  filter_upwards [IsAdmissiblePotential.ae_nonneg (I := I) (M := M) (V := V),
    toWeightedL2_ae_eq_toL2 w, toWeightedL2_ae_eq_toL2 v] with _ hVx hw hv
  rw [ENNReal.toReal_ofReal hVx, smul_eq_mul, hw, hv, RCLike.inner_apply, conj_trivial]; ring

section Green

variable [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

theorem dirichletForm_ofSmoothCompact_right (w : WeightedSobolevH1 I M V)
    (φ : SmoothCompactFun I M) : dirichletForm w (ofSmoothCompact φ) =
      ∫ x, toL2 w x * -laplaceBeltrami I (φ : M → ℝ) x ∂riemannianVolume I M := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have := secondCountable_of_lindelof I M
  let Δφ : Lp ℝ 2 (riemannianVolume I M) :=
    (((continuous_laplaceBeltrami (φ.contMDiff.of_le (by simp))).neg).memLp_of_hasCompactSupport
      (hasCompactSupport_laplaceBeltrami_sc φ).neg).toLp _
  have heq : dirichletForm w (ofSmoothCompact φ) = ⟪toL2 w, Δφ⟫_ℝ :=
    induction_on w (isClosed_eq (by fun_prop) (by fun_prop)) fun u ↦ by
      rw [dirichletForm_ofSmoothCompact, L2.inner_toLp]
      have hG := integral_mul_laplaceBeltrami (u.contMDiff.of_le (n := ∞) (m := 1) (by simp))
        u.hasCompactSupport (φ.contMDiff.of_le (n := ∞) (m := 2) (by simp))
      have hneg : ∫ x, u x * -laplaceBeltrami I (φ : M → ℝ) x ∂riemannianVolume I M =
          -∫ x, u x * laplaceBeltrami I (φ : M → ℝ) x ∂riemannianVolume I M := by
        simp_rw [mul_neg]; exact integral_neg _
      rw [hG, neg_neg] at hneg; rw [← hneg]
      exact integral_congr_ae ((toL2_ofSmoothCompact_ae (V := V) u).mono fun _ hx ↦ by
        simp only [hx, RCLike.inner_apply, conj_trivial, Pi.neg_apply, mul_comm])
  rw [heq, L2.inner_toLp]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by simp [mul_comm])

theorem inner_ofSmoothCompact_right (w : WeightedSobolevH1 I M V) (φ : SmoothCompactFun I M) :
    ⟪w, ofSmoothCompact φ⟫_ℝ =
      ∫ x, toL2 w x * (-laplaceBeltrami I (φ : M → ℝ) x + V x * φ x) ∂riemannianVolume I M := by
  rw [inner_eq_dirichletForm_add_potentialForm, dirichletForm_ofSmoothCompact_right,
    potentialForm_eq_integral]
  have h1 : Integrable (fun x ↦ toL2 w x * -laplaceBeltrami I (φ : M → ℝ) x)
      (riemannianVolume I M) :=
    ((Lp.memLp (toL2 w)).integrable_inner
      (((continuous_laplaceBeltrami (φ.contMDiff.of_le (by simp))).neg).memLp_of_hasCompactSupport
        (hasCompactSupport_laplaceBeltrami_sc φ).neg)).congr
      (Filter.Eventually.of_forall fun _ ↦ by simp [RCLike.inner_apply, mul_comm])
  have hwd_int : ∀ f : M → ℝ, Integrable f (weightedMeasure I M V) ↔
      Integrable (fun x ↦ (ENNReal.ofReal (V x)).toReal • f x) (riemannianVolume I M) := fun _ ↦ by
    rw [weightedMeasure_def]
    exact integrable_withDensity_iff_integrable_smul₀' (aemeasurable_ofReal_V (V := V))
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)
  have h2 : Integrable (fun x ↦ toL2 w x * (V x * φ x)) (riemannianVolume I M) := by
    refine ((hwd_int _).1 (L2.integrable_inner (𝕜 := ℝ) (toWeightedL2 w)
      (toWeightedL2 (ofSmoothCompact (V := V) φ)))).congr ?_
    filter_upwards [IsAdmissiblePotential.ae_nonneg (I := I) (M := M) (V := V),
      toWeightedL2_ae_eq_toL2 w, toWeightedL2_ae_eq_toL2 (ofSmoothCompact (V := V) φ),
      toL2_ofSmoothCompact_ae (V := V) φ] with _ hVx hw hφw hφ
    rw [ENNReal.toReal_ofReal hVx, smul_eq_mul, hw, hφw, hφ, RCLike.inner_apply, conj_trivial]; ring
  rw [integral_congr_ae ((toL2_ofSmoothCompact_ae (V := V) φ).mono fun _ hφ ↦ by
      dsimp only; rw [hφ]; ring : (fun x ↦ V x * (toL2 w x * toL2 (ofSmoothCompact (V := V) φ) x))
      =ᵐ[riemannianVolume I M] fun x ↦ toL2 w x * (V x * φ x)), ← integral_add h1 h2]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)

theorem toL2_injective : Function.Injective (toL2 (I := I) (M := M) (V := V)) :=
  (injective_iff_map_eq_zero toL2).2 fun _ hw ↦
    denseRange_ofSmoothCompact.eq_zero_of_inner_left ℝ fun φ ↦ by
      rw [inner_ofSmoothCompact_right, hw]
      exact integral_eq_zero_of_ae
        ((Lp.coeFn_zero ℝ 2 _).mono fun _ hx ↦ by dsimp only; rw [hx, Pi.zero_apply, zero_mul])

end Green

theorem denseRange_toL2 [IsManifold I ∞ M] [T2Space M] :
    DenseRange (toL2 (I := I) (M := M) (V := V)) := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have := secondCountable_of_lindelof I M
  have : MetrizableSpace M := Manifold.metrizableSpace I M
  have := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure (riemannianVolume I M)
  refine fun f ↦ (mem_closure_iff_nhds_basis Metric.nhds_basis_closedEBall).2 fun ε hε ↦ ?_
  have hε2 : ε / 2 ≠ 0 := (ENNReal.half_pos hε.ne').ne'
  obtain ⟨g, hgc, hfg, hg, _⟩ :=
    (Lp.memLp f).exists_hasCompactSupport_eLpNorm_sub_le (by norm_num) hε2
  obtain ⟨η, hη_pos, hη_lt⟩ := ENNReal.exists_nnreal_pos_mul_lt
    (ENNReal.rpow_ne_top_of_nonneg (by positivity)
      (hgc.isCompact.measure_lt_top (μ := riemannianVolume I M)).ne :
      (riemannianVolume I M (tsupport g)) ^ ((2 : ℝ≥0∞).toReal)⁻¹ ≠ ⊤) hε2
  obtain ⟨φ, hφ_dist, hφ_supp⟩ := hg.exists_contMDiff_approx I (⊤ : ℕ∞) continuous_const
    (fun _ ↦ NNReal.coe_pos.2 hη_pos)
  let u := SmoothCompactFun.mk (I := I) (M := M) ⟨φ, φ.contMDiff⟩
    (HasCompactSupport.of_support_subset_isCompact hgc.isCompact
      (hφ_supp.trans (subset_tsupport g)))
  refine ⟨toL2 (V := V) (ofSmoothCompact u), ⟨ofSmoothCompact u, rfl⟩, ?_⟩
  rw [Metric.mem_closedEBall', ← Lp.toLp_coeFn f (Lp.memLp f),
    show toL2 (V := V) (ofSmoothCompact u) = (memLp_smoothCompact u).toLp (u : M → ℝ) from
      Lp.ext ((toL2_ofSmoothCompact_ae u).trans (memLp_smoothCompact u).coeFn_toLp.symm),
    Lp.edist_toLp_toLp, ← ENNReal.add_halves ε, ← sub_add_sub_cancel (⇑f) g]
  refine (eLpNorm_add_le (by norm_num)).trans (add_le_add hfg ?_)
  have hsupp_diff : Function.support (g - (u : M → ℝ)) ⊆ tsupport g := fun x hx ↦
    by_contra fun hxK ↦ hx (by
      have hu0 : u x = 0 := by_contra fun hu ↦ hxK (subset_tsupport g (hφ_supp hu))
      simp [image_eq_zero_of_notMem_tsupport hxK, hu0])
  exact (eLpNorm_le_of_ae_bound_of_support_subset (hg.sub u.continuous).aestronglyMeasurable
    hsupp_diff (Filter.Eventually.of_forall fun x ↦ by
      rw [Pi.sub_apply, ← dist_eq_norm, dist_comm]; exact (hφ_dist x).le)).trans
    (by rw [ENNReal.ofReal_coe_nnreal, mul_comm]; exact hη_lt.le)

theorem not_finiteDimensional [Nontrivial E] [Nonempty M] [I.Boundaryless] [IsManifold I ∞ M]
    [T2Space M] : ¬ FiniteDimensional ℝ (WeightedSobolevH1 I M V) := by
  intro hfin
  let S := LinearMap.range (toL2 (I := I) (M := M) (V := V)).toLinearMap
  have hS_univ : (S : Set (Lp ℝ 2 (riemannianVolume I M))) = univ := by
    rw [← S.isClosed_of_finiteDimensional.closure_eq]
    exact (denseRange_toL2 (I := I) (M := M) (V := V)).closure_eq
  have hL2_fin : FiniteDimensional ℝ (Lp ℝ 2 (riemannianVolume I M)) :=
    Module.Finite.of_surjective _ fun f ↦ hS_univ ▸ mem_univ f
  obtain ⟨p₀⟩ := ‹Nonempty M›
  obtain ⟨W, hpW, hWfin⟩ := (riemannianVolume I M).finiteAt_nhds p₀
  have hnhdsE : (extChartAt I p₀) '' ((extChartAt I p₀).source ∩ W) ∈ 𝓝 (extChartAt I p₀ p₀) := by
    rw [(extChartAt I p₀).image_source_inter_eq']
    exact Filter.inter_mem ((extChartAt_target_eventuallyEqSet (I := I) (x := p₀)).mono fun y hy ↦
      by change y ∈ (extChartAt I p₀).target; rw [hy, I.range_eq_univ]; trivial)
      (extChartAt_preimage_mem_nhds hpW)
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.1 hnhdsE
  set y₀ := extChartAt I p₀ p₀
  set B : ℕ → Set E := fun k ↦ ball y₀ (r / (k + 1)) \ closedBall y₀ (r / (k + 2))
  set A : ℕ → Set M := fun k ↦ (extChartAt I p₀).source ∩ (extChartAt I p₀) ⁻¹' B k
  have hAopen (k : ℕ) : IsOpen (A k) :=
    isOpen_extChartAt_preimage' p₀ (isOpen_ball.sdiff isClosed_closedBall)
  have hBsub (k : ℕ) : B k ⊆ ball y₀ r := fun _ hy ↦
    ball_subset_ball (div_le_self hr.le (by linarith [Nat.cast_nonneg (α := ℝ) k])) hy.1
  have hAW (k : ℕ) : A k ⊆ W := fun x hx ↦ by
    obtain ⟨z, hz, hzeq⟩ := hrsub (hBsub k hx.2)
    exact (extChartAt I p₀).injOn hz.1 hx.1 hzeq ▸ hz.2
  have hAne (k : ℕ) : (A k).Nonempty := by
    obtain ⟨v, hv⟩ := exists_norm_eq E (by positivity : 0 ≤ (r / (k + 1) + r / (k + 2)) / 2)
    have hlt_r := div_lt_div_of_pos_left hr (by positivity : (0 : ℝ) < k + 1)
      (by linarith : (k : ℝ) + 1 < k + 2)
    have hyB : y₀ + v ∈ B k := ⟨by rw [mem_ball, dist_eq_norm, add_sub_cancel_left, hv]; linarith,
      by rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, hv, not_le]; linarith⟩
    obtain ⟨x, hx, hxeq⟩ := hrsub (hBsub k hyB)
    exact ⟨x, hx.1, by rwa [mem_preimage, hxeq]⟩
  refine L2.not_finiteDimensional_of_pairwise_disjoint (𝕜 := ℝ) (μ := riemannianVolume I M)
    (fun k ↦ (hAopen k).measurableSet)
    (fun k ↦ ((hAopen k).measure_pos (riemannianVolume I M) (hAne k)).ne')
    (fun k ↦ ((measure_mono (hAW k)).trans_lt hWfin).ne) (fun i j hij ↦ ?_) hL2_fin
  wlog hlt : i < j generalizing i j
  · exact (this j i hij.symm ((Nat.lt_or_gt_of_ne hij).resolve_left hlt)).symm
  exact Set.disjoint_left.2 fun _ hxi hxj ↦ hxi.2.2 (ball_subset_closedBall (ball_subset_ball
    (div_le_div_of_nonneg_left hr.le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hlt 1)) hxj.2.1))

theorem not_finiteDimensional_of_not_compactSpace [Nontrivial E] [I.Boundaryless]
    [IsManifold I ∞ M] [T2Space M] (hnc : ¬ CompactSpace M) :
    ¬ FiniteDimensional ℝ (WeightedSobolevH1 I M V) := by
  have : Nonempty M := by_contra fun h ↦
    hnc ⟨by simp [Set.univ_eq_empty_iff.mpr (not_nonempty_iff.mp h)]⟩
  exact not_finiteDimensional

section Stampacchia

private theorem exists_subseq_tendsto_weak_of_bounded {u : ℕ → WeightedSobolevH1 I M V} {C : ℝ}
    (hbdd : ∀ n, ‖u n‖ ≤ C) : ∃ (w : WeightedSobolevH1 I M V) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (WeightedSobolevH1 I M V) (u (φ k))) atTop
        (𝓝 (toWeakSpace ℝ (WeightedSobolevH1 I M V) w)) := by
  have hK : IsCompact (toWeakSpace ℝ (WeightedSobolevH1 I M V) '' closedBall 0 (max C 0)) :=
    TauCeti.isCompact_toWeakSpace_closedBall
      TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace 0 (max C 0)
  exact TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure
    (by rwa [hK.isClosed.closure_eq]) (u := u) fun n ↦
      mem_closedBall_zero_iff.2 ((hbdd n).trans (le_max_left C 0))

private def smoothPosPart (δ t : ℝ) : ℝ := (t + Real.sqrt (t ^ 2 + δ ^ 2)) / 2 - δ / 2

private theorem smoothPosPart_zero {δ : ℝ} (hδ : 0 < δ) : smoothPosPart δ 0 = 0 := by
  simp only [smoothPosPart, zero_pow two_ne_zero, zero_add, Real.sqrt_sq hδ.le, sub_self]

private theorem contDiff_smoothPosPart {δ : ℝ} (_hδ : 0 < δ) :
    ContDiff ℝ ∞ (smoothPosPart δ) := by
  rw [show smoothPosPart δ = fun t ↦ (t + Real.sqrt (t ^ 2 + δ ^ 2)) / 2 - δ / 2 from rfl]
  exact ((contDiff_id.add
    (((contDiff_id.pow 2).add contDiff_const).sqrt fun _ ↦ by positivity)).div_const 2).sub
    contDiff_const

private theorem hasDerivAt_smoothPosPart {δ : ℝ} (_hδ : 0 < δ) (t : ℝ) :
    HasDerivAt (smoothPosPart δ) ((1 + t / Real.sqrt (t ^ 2 + δ ^ 2)) / 2) t := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 + δ ^ 2) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).add_const (δ ^ 2)
  have h2 := (Real.hasDerivAt_sqrt (by positivity : t ^ 2 + δ ^ 2 ≠ 0)).comp t h1
  rw [show 1 / (2 * Real.sqrt (t ^ 2 + δ ^ 2)) * (2 * t) =
    t / Real.sqrt (t ^ 2 + δ ^ 2) by field_simp] at h2
  exact (((hasDerivAt_id t).add h2).div_const 2).sub_const (δ / 2)

private theorem smoothPosPart_sq_add_le {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    smoothPosPart δ t ^ 2 + smoothPosPart δ (-t) ^ 2 ≤ t ^ 2 := by
  set s := Real.sqrt (t ^ 2 + δ ^ 2)
  have hs_sq : s ^ 2 = t ^ 2 + δ ^ 2 := Real.sq_sqrt (by positivity)
  have hδs : δ ≤ s := by
    rw [← Real.sqrt_sq hδ.le]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg t])
  rw [show smoothPosPart δ t = (t + (s - δ)) / 2 by dsimp [smoothPosPart]; ring,
    show smoothPosPart δ (-t) = (-t + (s - δ)) / 2 by dsimp [smoothPosPart]; rw [neg_sq]; ring,
    show ((t + (s - δ)) / 2) ^ 2 + ((-t + (s - δ)) / 2) ^ 2 = (t ^ 2 + (s - δ) ^ 2) / 2 by ring]
  nlinarith

private theorem deriv_smoothPosPart_sq_add_le {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    deriv (smoothPosPart δ) t ^ 2 + deriv (smoothPosPart δ ∘ Neg.neg) t ^ 2 ≤ 1 := by
  have hder_neg : deriv (smoothPosPart δ ∘ Neg.neg) t = -deriv (smoothPosPart δ) (-t) := by
    linarith [(((hasDerivAt_smoothPosPart hδ (-t)).deriv ▸
      hasDerivAt_smoothPosPart hδ (-t)).comp t (hasDerivAt_neg t)).deriv]
  rw [hder_neg, neg_sq, (hasDerivAt_smoothPosPart hδ t).deriv,
    (hasDerivAt_smoothPosPart hδ (-t)).deriv]
  have hs0 : 0 < Real.sqrt (t ^ 2 + δ ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hdiv : (t / Real.sqrt (t ^ 2 + δ ^ 2)) ^ 2 ≤ 1 := by
    rw [div_pow, div_le_one (sq_pos_of_pos hs0), Real.sq_sqrt (by positivity)]
    linarith [sq_nonneg δ]
  simp only [neg_sq, neg_div]; nlinarith

private theorem abs_smoothPosPart_sub_max_le {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    |smoothPosPart δ t - max t 0| ≤ δ / 2 := by
  set s := Real.sqrt (t ^ 2 + δ ^ 2)
  have h1 : |t| ≤ s := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg δ])
  have h2 : s ≤ |t| + δ :=
    Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [sq_abs t, abs_nonneg t, hδ]⟩
  have hmax : max t 0 = (t + |t|) / 2 := by
    rcases le_total t 0 with ht | ht
    · rw [max_eq_right ht, abs_of_nonpos ht]; ring
    · rw [max_eq_left ht, abs_of_nonneg ht]; ring
  rw [hmax, smoothPosPart,
    show (t + s) / 2 - δ / 2 - (t + |t|) / 2 = (s - |t| - δ) / 2 by ring, abs_le]
  constructor <;> linarith

private def compSmoothCompact (F : ℝ → ℝ) (hF : ContDiff ℝ ∞ F) (hF0 : F 0 = 0)
    (u : SmoothCompactFun I M) : SmoothCompactFun I M :=
  SmoothCompactFun.mk ⟨F ∘ u, (contMDiff_iff_contDiff.2 hF).comp u.contMDiff⟩
    (u.hasCompactSupport.comp_left hF0)

private theorem norm_sq_comp_smoothPosPart_add_le {δ : ℝ} (hδ : 0 < δ)
    (u : SmoothCompactFun I M) :
    ‖ofSmoothCompact (V := V) (compSmoothCompact (smoothPosPart δ) (contDiff_smoothPosPart hδ)
      (smoothPosPart_zero hδ) u)‖ ^ 2 +
    ‖ofSmoothCompact (V := V) (compSmoothCompact (smoothPosPart δ ∘ Neg.neg)
      ((contDiff_smoothPosPart hδ).comp contDiff_neg) (by simp [smoothPosPart_zero hδ]) u)‖ ^ 2 ≤
      ‖ofSmoothCompact (V := V) u‖ ^ 2 := by
  let up := compSmoothCompact (smoothPosPart δ) (contDiff_smoothPosPart hδ)
    (smoothPosPart_zero hδ) u
  let un := compSmoothCompact (smoothPosPart δ ∘ Neg.neg)
    ((contDiff_smoothPosPart hδ).comp contDiff_neg) (by simp [smoothPosPart_zero hδ]) u
  have hmg (v : SmoothCompactFun I M) :
      Integrable (fun x ↦ ‖mgradient I (v : M → ℝ) x‖ ^ 2) (riemannianVolume I M) := by
    simpa only [real_inner_self_eq_norm_sq] using
      PreWeightedSobolevH1.integrable_inner_mgradient_sc v v
  have hpot (v : SmoothCompactFun I M) :
      Integrable (fun x ↦ V x * v x ^ 2) (riemannianVolume I M) := by
    simpa only [sq] using PreWeightedSobolevH1.integrable_potential_mul_sc (V := V) v v
  rw [norm_ofSmoothCompact_sq up, norm_ofSmoothCompact_sq un, norm_ofSmoothCompact_sq u]
  have hD : (∫ x, ‖mgradient I (up : M → ℝ) x‖ ^ 2 ∂riemannianVolume I M) +
      (∫ x, ‖mgradient I (un : M → ℝ) x‖ ^ 2 ∂riemannianVolume I M) ≤
      ∫ x, ‖mgradient I (u : M → ℝ) x‖ ^ 2 ∂riemannianVolume I M := by
    rw [← integral_add (hmg up) (hmg un)]
    refine integral_mono ((hmg up).add (hmg un)) (hmg u) fun x ↦ ?_
    have hsm := (u.contMDiff.of_le (n := ∞) (m := 1) (by simp)).mdifferentiable one_ne_zero x
    have hdp := mgradient_comp_deriv (((contDiff_smoothPosPart hδ).differentiable (by simp)) _) hsm
    have hdn := mgradient_comp_deriv
      ((((contDiff_smoothPosPart hδ).comp contDiff_neg).differentiable (by simp)) _) hsm
    change ‖mgradient I (smoothPosPart δ ∘ u) x‖ ^ 2 +
      ‖mgradient I ((smoothPosPart δ ∘ Neg.neg) ∘ u) x‖ ^ 2 ≤ ‖mgradient I (u : M → ℝ) x‖ ^ 2
    rw [hdp, hdn, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, ← add_mul]
    exact mul_le_of_le_one_left (sq_nonneg _) (deriv_smoothPosPart_sq_add_le hδ (u x))
  have hP : (∫ x, V x * up x ^ 2 ∂riemannianVolume I M) +
      (∫ x, V x * un x ^ 2 ∂riemannianVolume I M) ≤
      ∫ x, V x * u x ^ 2 ∂riemannianVolume I M := by
    rw [← integral_add (hpot up) (hpot un)]
    refine integral_mono_ae ((hpot up).add (hpot un)) (hpot u)
      ((IsAdmissiblePotential.ae_nonneg (I := I) (M := M) (V := V)).mono fun x hVx ↦ ?_)
    dsimp only; rw [show V x * up x ^ 2 + V x * un x ^ 2 = V x * (up x ^ 2 + un x ^ 2) by ring]
    exact mul_le_mul_of_nonneg_left (smoothPosPart_sq_add_le hδ (u x)) hVx
  linarith

private theorem tendsto_toL2_smoothPosPart {s : ℕ → SmoothCompactFun I M}
    {w : WeightedSobolevH1 I M V}
    (hs : Tendsto (fun n ↦ ofSmoothCompact (V := V) (s n)) atTop (𝓝 w))
    {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n)
    (hδ_le : ∀ n, δ n ≤ 1 / ((n + 1 : ℝ) * (1 + Real.sqrt ((riemannianVolume I M).real
      (tsupport (s n : M → ℝ)))))) :
    ∃ g : Lp ℝ 2 (riemannianVolume I M),
      (g =ᵐ[riemannianVolume I M] fun x ↦ max (toL2 w x) 0) ∧
      Tendsto (fun n ↦ toL2 (V := V) (ofSmoothCompact (compSmoothCompact (smoothPosPart (δ n))
        (contDiff_smoothPosPart (hδ n)) (smoothPosPart_zero (hδ n)) (s n)))) atTop (𝓝 g) := by
  set μ := riemannianVolume I M
  have hmax_mem : MemLp (fun x ↦ max (toL2 w x) 0) 2 μ :=
    (Lp.memLp (toL2 w)).norm.mono'
      ((Lp.aestronglyMeasurable (toL2 w)).sup aestronglyMeasurable_const)
      (Filter.Eventually.of_forall fun x ↦ by
        simp only [Real.norm_eq_abs]; rcases le_total (toL2 w x) 0 with h | h
        · rw [max_eq_right h, abs_zero]; exact abs_nonneg _
        · rw [max_eq_left h])
  let gPos : Lp ℝ 2 μ := hmax_mem.toLp (fun x ↦ max (toL2 w x) 0)
  refine ⟨gPos, hmax_mem.coeFn_toLp, tendsto_iff_norm_sub_tendsto_zero.2 ?_⟩
  have hzero : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) +
      ‖toL2 (V := V) (ofSmoothCompact (s n)) - toL2 w‖) atTop (𝓝 0) := by
    simpa only [add_zero, Function.comp_apply] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).add
        (tendsto_iff_norm_sub_tendsto_zero.1 ((toL2.continuous.tendsto w).comp hs))
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hzero
  have hsn_max : MemLp (fun x ↦ max (s n x) 0) 2 μ :=
    ((s n).continuous.max continuous_const).memLp_of_hasCompactSupport
      ((s n).hasCompactSupport.comp_left (g := fun t : ℝ ↦ max t 0) (max_self 0))
  let gn : Lp ℝ 2 μ := hsn_max.toLp (fun x ↦ max (s n x) 0)
  let up := compSmoothCompact (smoothPosPart (δ n)) (contDiff_smoothPosPart (hδ n))
    (smoothPosPart_zero (hδ n)) (s n)
  let vol := μ.real (tsupport (s n : M → ℝ))
  have hd1 : ‖toL2 (V := V) (ofSmoothCompact up) - gn‖ ≤ 1 / ((n : ℝ) + 1) := by
    have hsupp : Function.support (fun x ↦ (up x : ℝ) - max (s n x) 0) ⊆
        tsupport (s n : M → ℝ) := fun x hx ↦
      by_contra fun hxK ↦ hx (by
        change smoothPosPart (δ n) (s n x) - max (s n x) 0 = 0
        rw [image_eq_zero_of_notMem_tsupport hxK, smoothPosPart_zero (hδ n), max_self, sub_self])
    have hmem_diff : MemLp (fun x ↦ (up x : ℝ) - max (s n x) 0) 2 μ :=
      (memLp_smoothCompact up).sub hsn_max
    rw [show toL2 (V := V) (ofSmoothCompact up) - gn =
        hmem_diff.toLp (fun x ↦ (up x : ℝ) - max (s n x) 0) from Lp.ext (by
      filter_upwards [Lp.coeFn_sub (toL2 (V := V) (ofSmoothCompact up)) gn,
        toL2_ofSmoothCompact_ae (V := V) up, hsn_max.coeFn_toLp, hmem_diff.coeFn_toLp]
        with _ h1 h2 h3 h4
      rw [h1, Pi.sub_apply, h2, h3, h4])]
    refine (hmem_diff.norm_toLp_le_of_support_subset (s := tsupport (s n : M → ℝ))
      (s n).hasCompactSupport.isCompact.measure_lt_top.ne hsupp (half_pos (hδ n)).le
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]; exact abs_smoothPosPart_sub_max_le (hδ n) (s n x))).trans ?_
    rw [show (μ (tsupport (s n : M → ℝ)) ^ (2 : ℝ≥0∞).toReal⁻¹).toReal = Real.sqrt vol by
      rw [← ENNReal.toReal_rpow, ENNReal.toReal_ofNat, inv_eq_one_div, ← Real.sqrt_eq_rpow]; rfl]
    refine (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (hδ_le n) two_pos.le) (Real.sqrt_nonneg _)).trans ?_
    have : (0 : ℝ) < (n + 1 : ℝ) * (1 + Real.sqrt vol) := by positivity
    rw [show Real.sqrt vol * (1 / ((n + 1 : ℝ) * (1 + Real.sqrt vol)) / 2) =
      Real.sqrt vol / (2 * ((n + 1 : ℝ) * (1 + Real.sqrt vol))) by field_simp,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Real.sqrt_nonneg vol, Nat.cast_nonneg (α := ℝ) n]
  have hd2 : ‖gn - gPos‖ ≤ ‖toL2 (V := V) (ofSmoothCompact (s n)) - toL2 w‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [Lp.coeFn_sub gn gPos, hsn_max.coeFn_toLp, hmax_mem.coeFn_toLp,
      Lp.coeFn_sub (toL2 (V := V) (ofSmoothCompact (s n))) (toL2 w),
      toL2_ofSmoothCompact_ae (V := V) (s n)] with _ h1 h2 h3 h4 h5
    rw [h1, Pi.sub_apply, h2, h3, h4, Pi.sub_apply, h5, Real.norm_eq_abs, Real.norm_eq_abs]
    exact abs_max_sub_max_le_abs _ _ _
  exact (norm_sub_le_norm_sub_add_norm_sub _ gn _).trans (add_le_add hd1 hd2)

theorem exists_posPart_negPart (w : WeightedSobolevH1 I M V) :
    ∃ wPos wNeg : WeightedSobolevH1 I M V,
      (toL2 wPos =ᵐ[riemannianVolume I M] fun x ↦ max (toL2 w x) 0) ∧
      (toL2 wNeg =ᵐ[riemannianVolume I M] fun x ↦ max (-toL2 w x) 0) ∧
      ‖wPos‖ ^ 2 + ‖wNeg‖ ^ 2 ≤ ‖w‖ ^ 2 := by
  have hmem : w ∈ closure (range (ofSmoothCompact (I := I) (M := M) (V := V))) := by
    rw [denseRange_ofSmoothCompact.closure_eq]; exact mem_univ w
  obtain ⟨f, hf, hlim⟩ := mem_closure_iff_seq_limit.1 hmem
  choose s hs_eq using hf
  have hs : Tendsto (fun n ↦ ofSmoothCompact (V := V) (s n)) atTop (𝓝 w) := by
    simpa only [hs_eq] using hlim
  let δ (n : ℕ) : ℝ :=
    1 / ((n + 1 : ℝ) * (1 + Real.sqrt ((riemannianVolume I M).real (tsupport (s n : M → ℝ)))))
  have hδ (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  let up (n : ℕ) := compSmoothCompact (smoothPosPart (δ n)) (contDiff_smoothPosPart (hδ n))
    (smoothPosPart_zero (hδ n)) (s n)
  let un (n : ℕ) := compSmoothCompact (smoothPosPart (δ n) ∘ Neg.neg)
    ((contDiff_smoothPosPart (hδ n)).comp contDiff_neg) (by simp [smoothPosPart_zero (hδ n)]) (s n)
  have hsum_sq (n : ℕ) := norm_sq_comp_smoothPosPart_add_le (V := V) (hδ n) (s n)
  obtain ⟨R₀, hR₀⟩ := isBounded_iff_forall_norm_le.1 (Metric.isBounded_range_of_tendsto _ hs)
  have hR (n : ℕ) : ‖ofSmoothCompact (V := V) (s n)‖ ≤ max R₀ 0 :=
    (hR₀ _ ⟨n, rfl⟩).trans (le_max_left _ _)
  have hbdd_p (n : ℕ) : ‖ofSmoothCompact (V := V) (up n)‖ ≤ max R₀ 0 :=
    (sq_le_sq₀ (norm_nonneg _) (le_max_right _ _)).1 (by
      nlinarith [hsum_sq n, sq_nonneg ‖ofSmoothCompact (V := V) (un n)‖, hR n,
        norm_nonneg (ofSmoothCompact (V := V) (s n))])
  have hbdd_n (n : ℕ) : ‖ofSmoothCompact (V := V) (un n)‖ ≤ max R₀ 0 :=
    (sq_le_sq₀ (norm_nonneg _) (le_max_right _ _)).1 (by
      nlinarith [hsum_sq n, sq_nonneg ‖ofSmoothCompact (V := V) (up n)‖, hR n,
        norm_nonneg (ofSmoothCompact (V := V) (s n))])
  obtain ⟨wPos, φ₁, hφ₁, hweak₁⟩ := exists_subseq_tendsto_weak_of_bounded hbdd_p
  obtain ⟨wNeg, φ₂, hφ₂, hweak₂⟩ := exists_subseq_tendsto_weak_of_bounded
    (u := fun k ↦ ofSmoothCompact (V := V) (un (φ₁ k))) (fun k ↦ hbdd_n (φ₁ k))
  have hweak_p : Tendsto (fun k ↦ toWeakSpace ℝ (WeightedSobolevH1 I M V)
      (ofSmoothCompact (V := V) (up (φ₁ (φ₂ k))))) atTop
      (𝓝 (toWeakSpace ℝ (WeightedSobolevH1 I M V) wPos)) := hweak₁.comp hφ₂.tendsto_atTop
  obtain ⟨gPos, hgPos_ae, hgPos_lim⟩ := tendsto_toL2_smoothPosPart hs hδ (fun _ ↦ le_rfl)
  obtain ⟨gNeg, hgNeg_ae, hgNeg_lim⟩ := tendsto_toL2_smoothPosPart
    (by simpa only [map_neg] using hs.neg : Tendsto (fun n ↦ ofSmoothCompact (V := V) (-s n))
      atTop (𝓝 (-w))) hδ fun n ↦ by
      rw [show tsupport ((-s n : SmoothCompactFun I M) : M → ℝ) = tsupport (s n : M → ℝ) from
        tsupport_neg (s n : M → ℝ)]
  have hgNeg_lim' : Tendsto (fun n ↦ toL2 (V := V) (ofSmoothCompact (un n))) atTop (𝓝 gNeg) :=
    hgNeg_lim.congr fun _ ↦ by congr 2
  have hweak_L2 {u_seq : ℕ → WeightedSobolevH1 I M V} {wLim : WeightedSobolevH1 I M V}
      {gLim : Lp ℝ 2 (riemannianVolume I M)}
      (hwk : Tendsto (fun k ↦ toWeakSpace ℝ _ (u_seq k)) atTop (𝓝 (toWeakSpace ℝ _ wLim)))
      (hstr : Tendsto (fun k ↦ toL2 (u_seq k)) atTop (𝓝 gLim)) : toL2 wLim = gLim :=
    ext_inner_left ℝ fun g ↦ tendsto_nhds_unique
      ((TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hwk) ((innerSL ℝ g).comp toL2))
      (((innerSL ℝ g).continuous.tendsto _).comp hstr)
  have hwPos_L2 := hweak_L2 hweak_p (hgPos_lim.comp (hφ₁.comp hφ₂).tendsto_atTop)
  have hwNeg_L2 := hweak_L2 hweak₂ (hgNeg_lim'.comp (hφ₁.comp hφ₂).tendsto_atTop)
  refine ⟨wPos, wNeg, hwPos_L2 ▸ hgPos_ae, ?_, ?_⟩
  · rw [hwNeg_L2]; filter_upwards [hgNeg_ae, Lp.coeFn_neg (toL2 w)] with _ hx hneg
    rw [hx, map_neg, hneg, Pi.neg_apply]
  · have hinner_lim : Tendsto (fun k ↦ ⟪wPos, ofSmoothCompact (V := V) (up (φ₁ (φ₂ k)))⟫_ℝ +
        ⟪wNeg, ofSmoothCompact (V := V) (un (φ₁ (φ₂ k)))⟫_ℝ) atTop
        (𝓝 (‖wPos‖ ^ 2 + ‖wNeg‖ ^ 2)) := by
      simpa only [innerSL_apply_apply, real_inner_self_eq_norm_sq] using
        ((TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hweak_p) (innerSL ℝ wPos)).add
          ((TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hweak₂) (innerSL ℝ wNeg))
    have hinner_le (k : ℕ) : ⟪wPos, ofSmoothCompact (V := V) (up (φ₁ (φ₂ k)))⟫_ℝ +
        ⟪wNeg, ofSmoothCompact (V := V) (un (φ₁ (φ₂ k)))⟫_ℝ ≤
        Real.sqrt (‖wPos‖ ^ 2 + ‖wNeg‖ ^ 2) * ‖ofSmoothCompact (V := V) (s (φ₁ (φ₂ k)))‖ := by
      have hcs : ‖wPos‖ * ‖ofSmoothCompact (V := V) (up (φ₁ (φ₂ k)))‖ +
          ‖wNeg‖ * ‖ofSmoothCompact (V := V) (un (φ₁ (φ₂ k)))‖ ≤
          Real.sqrt ((‖wPos‖ ^ 2 + ‖wNeg‖ ^ 2) *
            (‖ofSmoothCompact (V := V) (up (φ₁ (φ₂ k)))‖ ^ 2 +
              ‖ofSmoothCompact (V := V) (un (φ₁ (φ₂ k)))‖ ^ 2)) :=
        Real.le_sqrt_of_sq_le (by
          nlinarith [sq_nonneg (‖wPos‖ * ‖ofSmoothCompact (V := V) (un (φ₁ (φ₂ k)))‖ -
            ‖wNeg‖ * ‖ofSmoothCompact (V := V) (up (φ₁ (φ₂ k)))‖)])
      refine (add_le_add (real_inner_le_norm _ _) (real_inner_le_norm _ _)).trans (hcs.trans ?_)
      rw [Real.sqrt_mul (by positivity)]
      exact mul_le_mul_of_nonneg_left
        ((Real.sqrt_le_sqrt (hsum_sq (φ₁ (φ₂ k)))).trans_eq (Real.sqrt_sq (norm_nonneg _)))
        (Real.sqrt_nonneg _)
    have hfinal := le_of_tendsto_of_tendsto hinner_lim
      (((continuous_norm.tendsto w).comp (hs.comp (hφ₁.comp hφ₂).tendsto_atTop)).const_mul _)
      (Filter.Eventually.of_forall hinner_le)
    have hS0 : 0 ≤ ‖wPos‖ ^ 2 + ‖wNeg‖ ^ 2 := by positivity
    rcases hS0.eq_or_lt with h0 | hpos
    · rw [← h0]; exact sq_nonneg _
    · have hsqrt_pos : 0 < Real.sqrt (‖wPos‖ ^ 2 + ‖wNeg‖ ^ 2) := Real.sqrt_pos.2 hpos
      have hsq := Real.sq_sqrt hS0
      have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _)
        (by nlinarith : Real.sqrt (‖wPos‖ ^ 2 + ‖wNeg‖ ^ 2) ≤ ‖w‖) 2
      rwa [hsq] at h2

/-- The **positive part** `w₊ ∈ H¹_V(M)` of `w ∈ H¹_V(M)`. -/
def posPart (w : WeightedSobolevH1 I M V) : WeightedSobolevH1 I M V :=
  (exists_posPart_negPart w).choose

/-- The **negative part** `w₋ ∈ H¹_V(M)` of `w ∈ H¹_V(M)`. -/
def negPart (w : WeightedSobolevH1 I M V) : WeightedSobolevH1 I M V :=
  (exists_posPart_negPart w).choose_spec.choose

/-- The **absolute value** `|w| = w₊ + w₋ ∈ H¹_V(M)` of `w ∈ H¹_V(M)`. -/
def absPart (w : WeightedSobolevH1 I M V) : WeightedSobolevH1 I M V := posPart w + negPart w

@[simp] theorem absPart_apply (w : WeightedSobolevH1 I M V) : absPart w = posPart w + negPart w :=
  by rw [absPart]

theorem toL2_posPart_ae (w : WeightedSobolevH1 I M V) :
    toL2 (posPart w) =ᵐ[riemannianVolume I M] fun x ↦ max (toL2 w x) 0 :=
  (exists_posPart_negPart w).choose_spec.choose_spec.1

theorem toL2_negPart_ae (w : WeightedSobolevH1 I M V) :
    toL2 (negPart w) =ᵐ[riemannianVolume I M] fun x ↦ max (-toL2 w x) 0 :=
  (exists_posPart_negPart w).choose_spec.choose_spec.2.1

theorem toL2_absPart_ae (w : WeightedSobolevH1 I M V) :
    toL2 (absPart w) =ᵐ[riemannianVolume I M] fun x ↦ |toL2 w x| := by
  rw [absPart_apply, map_add]
  filter_upwards [Lp.coeFn_add (toL2 (posPart w)) (toL2 (negPart w)),
    toL2_posPart_ae w, toL2_negPart_ae w] with x hadd hp hn
  rw [hadd, Pi.add_apply, hp, hn]
  rcases le_total (toL2 w x) 0 with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h), zero_add, abs_of_nonpos h]
  · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h), add_zero, abs_of_nonneg h]

theorem norm_sq_posPart_add_negPart_le (w : WeightedSobolevH1 I M V) :
    ‖posPart w‖ ^ 2 + ‖negPart w‖ ^ 2 ≤ ‖w‖ ^ 2 :=
  (exists_posPart_negPart w).choose_spec.choose_spec.2.2

@[simp] theorem posPart_sub_negPart [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (w : WeightedSobolevH1 I M V) : posPart w - negPart w = w := by
  apply toL2_injective; rw [map_sub]; apply Lp.ext
  filter_upwards [Lp.coeFn_sub (toL2 (posPart w)) (toL2 (negPart w)),
    toL2_posPart_ae w, toL2_negPart_ae w] with x hsub hp hn
  rw [hsub, Pi.sub_apply, hp, hn]
  rcases le_total (toL2 w x) 0 with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h)]; ring
  · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h)]; ring

theorem inner_posPart_negPart_nonpos [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (w : WeightedSobolevH1 I M V) : ⟪posPart w, negPart w⟫_ℝ ≤ 0 := by
  have h1 := norm_sub_sq_real (posPart w) (negPart w)
  rw [posPart_sub_negPart w] at h1; linarith [norm_sq_posPart_add_negPart_le w]

end Stampacchia
end WeightedH1

section CompactEmbedding

/-- The critical Sobolev exponent `2* = 2d / (d - 2)` in dimension `d`. -/
def sobolevCriticalExp (d : ℕ) : ℝ := 2 * (d : ℝ) / ((d : ℝ) - 2)

theorem sobolevCriticalExp_def (d : ℕ) :
    sobolevCriticalExp d = 2 * (d : ℝ) / ((d : ℝ) - 2) := by rw [sobolevCriticalExp]

theorem two_lt_sobolevCriticalExp {d : ℕ} (hd : 2 < d) : 2 < sobolevCriticalExp d := by
  have hd' : (2 : ℝ) < d := Nat.cast_lt.2 hd
  rw [sobolevCriticalExp_def, lt_div_iff₀ (by linarith)]; linarith

theorem fact_one_le_ofReal_of_two_le {q : ℝ} (hq : 2 ≤ q) : Fact (1 ≤ ENNReal.ofReal q) :=
  ⟨ENNReal.one_le_ofReal.2 (by linarith)⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  (d : ℕ) (V : M → ℝ) [IsAdmissiblePotential I M V]

/-- Predicate asserting continuous embeddings `H¹_V(M) →L[ℝ] L^q(M, dV)` for `q ∈ [2, 2*]` that
are compact for `q ∈ [2, 2*)`. -/
def HasCompactWeightedSobolevEmbedding : Prop :=
  ∃ embed : ∀ (q : ℝ) [Fact (1 ≤ ENNReal.ofReal q)], q ∈ Set.Icc 2 (sobolevCriticalExp d) →
      WeightedSobolevH1 I M V →L[ℝ] Lp ℝ (ENNReal.ofReal q) (riemannianVolume I M),
    (∀ (q : ℝ) [Fact (1 ≤ ENNReal.ofReal q)] (hq : q ∈ Set.Icc 2 (sobolevCriticalExp d))
      (w : WeightedSobolevH1 I M V),
      (embed q hq w : M → ℝ) =ᵐ[riemannianVolume I M] (toL2 w : M → ℝ)) ∧
    (∀ (q : ℝ) [Fact (1 ≤ ENNReal.ofReal q)] (hq : q ∈ Set.Icc 2 (sobolevCriticalExp d)),
      q < sobolevCriticalExp d → IsCompactOperator (embed q hq))

theorem hasCompactWeightedSobolevEmbedding_iff :
    HasCompactWeightedSobolevEmbedding I M d V ↔
      ∃ embed : ∀ (q : ℝ) [Fact (1 ≤ ENNReal.ofReal q)], q ∈ Set.Icc 2 (sobolevCriticalExp d) →
          WeightedSobolevH1 I M V →L[ℝ] Lp ℝ (ENNReal.ofReal q) (riemannianVolume I M),
        (∀ (q : ℝ) [Fact (1 ≤ ENNReal.ofReal q)] (hq : q ∈ Set.Icc 2 (sobolevCriticalExp d))
          (w : WeightedSobolevH1 I M V),
          (embed q hq w : M → ℝ) =ᵐ[riemannianVolume I M] (toL2 w : M → ℝ)) ∧
        (∀ (q : ℝ) [Fact (1 ≤ ENNReal.ofReal q)] (hq : q ∈ Set.Icc 2 (sobolevCriticalExp d)),
          q < sobolevCriticalExp d → IsCompactOperator (embed q hq)) := by
  rw [HasCompactWeightedSobolevEmbedding]

variable {I M d V}

/-- Chosen continuous embedding `H¹_V(M) →L[ℝ] L^q(M, dV)` for `q ∈ [2, 2*]`. -/
def HasCompactWeightedSobolevEmbedding.embedLq (hEmb : HasCompactWeightedSobolevEmbedding I M d V)
    (q : ℝ) [Fact (1 ≤ ENNReal.ofReal q)] (hq : q ∈ Set.Icc 2 (sobolevCriticalExp d)) :
    WeightedSobolevH1 I M V →L[ℝ] Lp ℝ (ENNReal.ofReal q) (riemannianVolume I M) :=
  hEmb.choose q hq

theorem HasCompactWeightedSobolevEmbedding.embedLq_ae_eq_toL2
    (hEmb : HasCompactWeightedSobolevEmbedding I M d V) (q : ℝ) [Fact (1 ≤ ENNReal.ofReal q)]
    (hq : q ∈ Set.Icc 2 (sobolevCriticalExp d)) (w : WeightedSobolevH1 I M V) :
    (hEmb.embedLq q hq w : M → ℝ) =ᵐ[riemannianVolume I M] (toL2 w : M → ℝ) :=
  hEmb.choose_spec.1 q hq w

theorem HasCompactWeightedSobolevEmbedding.isCompactOperator_embedLq
    (hEmb : HasCompactWeightedSobolevEmbedding I M d V) (q : ℝ) [Fact (1 ≤ ENNReal.ofReal q)]
    (hq : q ∈ Set.Icc 2 (sobolevCriticalExp d)) (hsub : q < sobolevCriticalExp d) :
    IsCompactOperator (hEmb.embedLq q hq) :=
  hEmb.choose_spec.2 q hq hsub

end CompactEmbedding

section EuclideanWitness

local notation "E₃" => EuclideanSpace ℝ (Fin 3)

theorem isAdmissiblePotential_euclidean_one :
    let _ : MeasurableSpace E₃ := borel _
    let _ : BorelSpace E₃ := ⟨rfl⟩
    let _ : RiemannianBundle (fun x : E₃ ↦ TangentSpace 𝓘(ℝ, E₃) x) :=
      ⟨(riemannianMetricVectorSpace E₃).toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E₃ (fun x : E₃ ↦ TangentSpace 𝓘(ℝ, E₃) x) :=
      ⟨⟨_, (riemannianMetricVectorSpace E₃).contMDiff.continuous, fun _ _ _ ↦ rfl⟩⟩
    IsAdmissiblePotential 𝓘(ℝ, E₃) E₃ (fun _ ↦ (1 : ℝ)) := by
  let _ : MeasurableSpace E₃ := borel _
  let _ : BorelSpace E₃ := ⟨rfl⟩
  let _ : RiemannianBundle (fun x : E₃ ↦ TangentSpace 𝓘(ℝ, E₃) x) :=
    ⟨(riemannianMetricVectorSpace E₃).toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E₃ (fun x : E₃ ↦ TangentSpace 𝓘(ℝ, E₃) x) :=
    ⟨⟨_, (riemannianMetricVectorSpace E₃).contMDiff.continuous, fun _ _ _ ↦ rfl⟩⟩
  exact IsAdmissiblePotential.of_continuous continuous_const ⟨1, zero_lt_one, fun _ ↦ le_rfl⟩

theorem not_finiteDimensional_euclidean_one :
    let _ : MeasurableSpace E₃ := borel _
    let _ : BorelSpace E₃ := ⟨rfl⟩
    let _ : RiemannianBundle (fun x : E₃ ↦ TangentSpace 𝓘(ℝ, E₃) x) :=
      ⟨(riemannianMetricVectorSpace E₃).toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E₃ (fun x : E₃ ↦ TangentSpace 𝓘(ℝ, E₃) x) :=
      ⟨⟨_, (riemannianMetricVectorSpace E₃).contMDiff.continuous, fun _ _ _ ↦ rfl⟩⟩
    let _ : IsAdmissiblePotential 𝓘(ℝ, E₃) E₃ (fun _ ↦ (1 : ℝ)) :=
      isAdmissiblePotential_euclidean_one
    ¬ FiniteDimensional ℝ (WeightedSobolevH1 𝓘(ℝ, E₃) E₃ (fun _ ↦ (1 : ℝ))) := by
  let _ : MeasurableSpace E₃ := borel _
  let _ : BorelSpace E₃ := ⟨rfl⟩
  let _ : RiemannianBundle (fun x : E₃ ↦ TangentSpace 𝓘(ℝ, E₃) x) :=
    ⟨(riemannianMetricVectorSpace E₃).toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E₃ (fun x : E₃ ↦ TangentSpace 𝓘(ℝ, E₃) x) :=
    ⟨⟨_, (riemannianMetricVectorSpace E₃).contMDiff.continuous, fun _ _ _ ↦ rfl⟩⟩
  let _ : IsAdmissiblePotential 𝓘(ℝ, E₃) E₃ (fun _ ↦ (1 : ℝ)) :=
    isAdmissiblePotential_euclidean_one
  exact not_finiteDimensional

end EuclideanWitness
end RiemannianSobolev
end

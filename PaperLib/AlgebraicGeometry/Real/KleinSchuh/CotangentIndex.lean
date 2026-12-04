module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.Topology.VectorBundle.Basic
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Winding
public import TauCeti.Geometry.Manifold.Complex.FundamentalClass
public import TauCeti.Topology.VectorBundle.Orientation.Complex.Basic
public import TauCeti.Topology.VectorBundle.Orientation.SectionIndex.Degree

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Homotopy.Affine
import TauCeti.Analysis.Complex.Determinant
import TauCeti.Topology.VectorBundle.RestrictScalars

/-!
# Holomorphic Cotangent Line Bundle and Local Section Indices on Compact Riemann Surfaces

For any Riemann surface `M` modelled on `𝓘(ℂ, ℂ)` (`IsManifold 𝓘(ℂ, ℂ) ∞ M`), this module
constructs the holomorphic cotangent line bundle `CotangentFiber M` via a `VectorBundleCore ℂ M ℂ`
indexed by the holomorphic maximal atlas with transition cocycle
`z ↦ (deriv (e₁.symm ≫ₕ e₂) (e₁ z))⁻¹ • id`, equips it with its canonical complex orientation as a
rank-2 real vector bundle, and packages continuous global sections (`ContinuousOneForm M`).

## Main declarations

* `PaperLib.AlgebraicGeometry.Real.KleinSchuh.cotangentCore`: the `VectorBundleCore ℂ M ℂ` of the
  holomorphic cotangent line bundle of a Riemann surface `M`.
* `PaperLib.AlgebraicGeometry.Real.KleinSchuh.ContinuousOneForm`: a continuous global section of the
  holomorphic cotangent line bundle, specified by continuous chart representatives satisfying
  the 1-form cocycle transformation law.
* `PaperLib.AlgebraicGeometry.Real.KleinSchuh.ContinuousOneForm.localIndex`: the local section index
  of a continuous 1-form at a point of `M`.
* `PaperLib.AlgebraicGeometry.Real.KleinSchuh.ContinuousOneForm.sum_localIndex_eq`: for a compact
  Riemann surface `M`, any two continuous 1-forms with finite zero sets have the same sum of
  local indices (both equal to `⟨e(T^* M), [M]⟩`).
* `PaperLib.AlgebraicGeometry.Real.KleinSchuh.ContinuousOneForm.localIndex_eq_sign_det`: at a
  transverse zero in any holomorphic chart, the local index is the sign of the real Jacobian
  determinant.
* `PaperLib.AlgebraicGeometry.Real.KleinSchuh.ContinuousOneForm.localIndex_eq_pow_of_lt_norm` and
  `PaperLib.AlgebraicGeometry.Real.KleinSchuh.ContinuousOneForm.localIndex_eq_neg_pow_of_lt_norm`:
  local index formulas `k` and `-k` for leading terms `c · w^k` and `c · conj(w)^k` (`c ≠ 0`).
-/

public section

noncomputable section

open Bundle CategoryTheory Complex Filter Metric Module Set Topology
open scoped ContDiff Manifold ComplexConjugate unitInterval

namespace PaperLib.AlgebraicGeometry.Real.KleinSchuh

section CotangentBundle

/-- Index type for the holomorphic cotangent bundle core: all charts in the `C^∞` holomorphic
maximal atlas of `M`. -/
abbrev HolChart (M : Type) [TopologicalSpace M] [ChartedSpace ℂ M] :=
  { e : OpenPartialHomeomorph M ℂ // e ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ) ∞ M }

variable {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M]

private theorem transition_contDiffOn (e₁ e₂ : HolChart M) :
    ContDiffOn ℂ ∞ (e₁.1.symm ≫ₕ e₂.1) (e₁.1.symm ≫ₕ e₂.1).source := by
  have h := (IsManifold.compatible_of_mem_maximalAtlas e₁.2 e₂.2).1
  simpa [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    range_id, contDiffOn_univ] using h

private theorem transition_differentiableAt (e₁ e₂ : HolChart M) {x : M}
    (hx₁ : x ∈ e₁.1.source) (hx₂ : x ∈ e₂.1.source) :
    DifferentiableAt ℂ (e₁.1.symm ≫ₕ e₂.1) (e₁.1 x) := by
  have hmem : e₁.1 x ∈ (e₁.1.symm ≫ₕ e₂.1).source := by
    simp [e₁.1.map_source hx₁, e₁.1.left_inv hx₁, hx₂]
  have hdiff := (transition_contDiffOn e₁ e₂).differentiableOn (by simp)
  exact hdiff.differentiableAt ((e₁.1.symm ≫ₕ e₂.1).open_source.mem_nhds hmem)

private theorem deriv_transition_comp (e₁ e₂ e₃ : HolChart M) {x : M}
    (hx₁ : x ∈ e₁.1.source) (hx₂ : x ∈ e₂.1.source) (hx₃ : x ∈ e₃.1.source) :
    deriv (e₂.1.symm ≫ₕ e₃.1) (e₂.1 x) * deriv (e₁.1.symm ≫ₕ e₂.1) (e₁.1 x) =
      deriv (e₁.1.symm ≫ₕ e₃.1) (e₁.1 x) := by
  have hd₁₂ := transition_differentiableAt e₁ e₂ hx₁ hx₂
  have hd₂₃ := transition_differentiableAt e₂ e₃ hx₂ hx₃
  have hval : (e₁.1.symm ≫ₕ e₂.1) (e₁.1 x) = e₂.1 x := by
    simp [OpenPartialHomeomorph.coe_trans, e₁.1.left_inv hx₁]
  have hcomp : HasDerivAt ((e₂.1.symm ≫ₕ e₃.1) ∘ (e₁.1.symm ≫ₕ e₂.1))
      (deriv (e₂.1.symm ≫ₕ e₃.1) (e₂.1 x) * deriv (e₁.1.symm ≫ₕ e₂.1) (e₁.1 x)) (e₁.1 x) := by
    rw [← hval]
    exact (hval.symm ▸ hd₂₃.hasDerivAt).comp (e₁.1 x) hd₁₂.hasDerivAt
  have hev : ((e₂.1.symm ≫ₕ e₃.1) ∘ (e₁.1.symm ≫ₕ e₂.1)) =ᶠ[𝓝 (e₁.1 x)] (e₁.1.symm ≫ₕ e₃.1) := by
    have hU : IsOpen ((e₁.1.symm ≫ₕ e₂.1).source ∩ (e₁.1.symm ≫ₕ e₃.1).source) :=
      (e₁.1.symm ≫ₕ e₂.1).open_source.inter (e₁.1.symm ≫ₕ e₃.1).open_source
    have hmem : e₁.1 x ∈ (e₁.1.symm ≫ₕ e₂.1).source ∩ (e₁.1.symm ≫ₕ e₃.1).source := by
      simp [e₁.1.map_source hx₁, e₁.1.left_inv hx₁, hx₂, hx₃]
    filter_upwards [hU.mem_nhds hmem] with z hz
    have hz2 : e₁.1.symm z ∈ e₂.1.source := hz.1.2
    simp [OpenPartialHomeomorph.coe_trans, e₂.1.left_inv hz2]
  exact (hcomp.congr_of_eventuallyEq hev.symm).deriv.symm

private theorem deriv_transition_self (e : HolChart M) {x : M} (hx : x ∈ e.1.source) :
    deriv (e.1.symm ≫ₕ e.1) (e.1 x) = 1 := by
  have hev : (e.1.symm ≫ₕ e.1 : ℂ → ℂ) =ᶠ[𝓝 (e.1 x)] id := by
    filter_upwards [e.1.open_target.mem_nhds (e.1.map_source hx)] with z hz
    simp [OpenPartialHomeomorph.coe_trans, e.1.right_inv hz]
  exact ((hasDerivAt_id (e.1 x)).congr_of_eventuallyEq hev).deriv

private theorem deriv_transition_ne_zero (e₁ e₂ : HolChart M) {x : M}
    (hx₁ : x ∈ e₁.1.source) (hx₂ : x ∈ e₂.1.source) :
    deriv (e₁.1.symm ≫ₕ e₂.1) (e₁.1 x) ≠ 0 := by
  have h := deriv_transition_comp e₁ e₂ e₁ hx₁ hx₂ hx₁
  rw [deriv_transition_self e₁ hx₁] at h
  exact right_ne_zero_of_mul_eq_one h

private theorem continuousOn_deriv_transition (e₁ e₂ : HolChart M) :
    ContinuousOn (fun x : M ↦ deriv (e₁.1.symm ≫ₕ e₂.1) (e₁.1 x)) (e₁.1.source ∩ e₂.1.source) := by
  have hcont : ContinuousOn (deriv (e₁.1.symm ≫ₕ e₂.1)) (e₁.1.symm ≫ₕ e₂.1).source := by
    have hc := (transition_contDiffOn e₁ e₂).deriv_of_isOpen (e₁.1.symm ≫ₕ e₂.1).open_source
      (m := 0) (by simp)
    exact hc.continuousOn
  refine hcont.comp (e₁.1.continuousOn.mono inter_subset_left) fun x hx ↦ ?_
  simp [e₁.1.map_source hx.1, e₁.1.left_inv hx.1, hx.2]

variable [IsManifold 𝓘(ℂ, ℂ) ∞ M]

variable (M) in
/-- The `VectorBundleCore ℂ M ℂ` of the holomorphic cotangent line bundle `T^* M` of a Riemann
surface `M`, indexed by all charts in the `C^∞` holomorphic maximal atlas. -/
def cotangentCore : VectorBundleCore ℂ M ℂ (HolChart M) where
  baseSet e := e.1.source
  isOpen_baseSet e := e.1.open_source
  indexAt x := ⟨chartAt ℂ x, IsManifold.chart_mem_maximalAtlas x⟩
  mem_baseSet_at x := mem_chart_source ℂ x
  coordChange e₁ e₂ x :=
    (deriv (e₁.1.symm ≫ₕ e₂.1) (e₁.1 x))⁻¹ • ContinuousLinearMap.id ℂ ℂ
  coordChange_self e x hx v := by
    change (deriv (e.1.symm ≫ₕ e.1) (e.1 x))⁻¹ * v = v
    rw [deriv_transition_self e hx, inv_one, one_mul]
  continuousOn_coordChange e₁ e₂ := by
    have hinv : ContinuousOn (fun x : M ↦ (deriv (e₁.1.symm ≫ₕ e₂.1) (e₁.1 x))⁻¹)
        (e₁.1.source ∩ e₂.1.source) :=
      (continuousOn_deriv_transition e₁ e₂).inv₀ fun x hx ↦
        deriv_transition_ne_zero e₁ e₂ hx.1 hx.2
    exact hinv.smul continuousOn_const
  coordChange_comp e₁ e₂ e₃ x hx v := by
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    rw [← mul_assoc, ← mul_inv, deriv_transition_comp e₁ e₂ e₃ hx.1.1 hx.1.2 hx.2]

variable (M) in
/-- The fibre family of the holomorphic cotangent line bundle `T^* M`. -/
abbrev CotangentFiber : M → Type :=
  (cotangentCore M).Fiber

/-- The real vector bundle structure on `CotangentFiber M` obtained by restricting scalars from
`ℂ`. -/
local instance instVectorBundleRealCotangent :
    VectorBundle ℝ ℂ (CotangentFiber M) :=
  VectorBundle.restrictScalars ℝ ℂ ℂ (CotangentFiber M)

variable (M) in
/-- The canonical real orientation of `T^* M`, reindexed to `Fin 2`. -/
def cotangentOrientation :
    TauCeti.VectorBundleOrientation ℂ (CotangentFiber M) (Fin 2) :=
  (TauCeti.VectorBundleOrientation.complex ℂ (CotangentFiber M)).reindex
    (finCongr (by simp))

variable (M) in
/-- A **continuous 1-form** on a Riemann surface `M`: a family of continuous complex functions
`repr e : M → ℂ` for each holomorphic chart `e`, transforming as a section of `T^* M`:
`repr e₂ x = (deriv (e₁.symm ≫ₕ e₂) (e₁ x))⁻¹ * repr e₁ x` on `e₁.source ∩ e₂.source`. -/
structure ContinuousOneForm where
  /-- Chart representative `a_e(x)` (representing `Re(a_e(z) dz)` in chart `e`). -/
  repr : HolChart M → M → ℂ
  /-- Continuity of each chart representative on its chart source. -/
  continuousOn_repr : ∀ e : HolChart M, ContinuousOn (repr e) e.1.source
  /-- 1-form cocycle transformation law on chart overlaps. -/
  repr_change : ∀ (e₁ e₂ : HolChart M) {x : M}, x ∈ e₁.1.source → x ∈ e₂.1.source →
    repr e₂ x = (deriv (e₁.1.symm ≫ₕ e₂.1) (e₁.1 x))⁻¹ * repr e₁ x

namespace ContinuousOneForm

/-- The section of `cotangentCore M` associated to a `ContinuousOneForm`. -/
def toSection (α : ContinuousOneForm M) (x : M) : CotangentFiber M x :=
  α.repr ((cotangentCore M).indexAt x) x

theorem toSection_eq_zero_iff (α : ContinuousOneForm M) (e : HolChart M) {x : M}
    (hx : x ∈ e.1.source) :
    α.toSection x = 0 ↔ α.repr e x = 0 := by
  have h := α.repr_change ((cotangentCore M).indexAt x) e (mem_chart_source ℂ x) hx
  have hne := deriv_transition_ne_zero ((cotangentCore M).indexAt x) e (mem_chart_source ℂ x) hx
  change α.repr ((cotangentCore M).indexAt x) x = 0 ↔ α.repr e x = 0
  rw [h, mul_eq_zero, inv_eq_zero, or_iff_right hne]

theorem localTriv_toSection (α : ContinuousOneForm M) (e : HolChart M) {x : M}
    (hx : x ∈ e.1.source) :
    ((cotangentCore M).localTriv e
      (TotalSpace.mk' ℂ x (α.toSection x))).2 = α.repr e x := by
  rw [VectorBundleCore.localTriv_apply]
  change (deriv (((cotangentCore M).indexAt x).1.symm ≫ₕ e.1)
    (((cotangentCore M).indexAt x).1 x))⁻¹ * α.repr ((cotangentCore M).indexAt x) x = α.repr e x
  exact (α.repr_change ((cotangentCore M).indexAt x) e (mem_chart_source ℂ x) hx).symm

@[fun_prop]
theorem continuous_toSection (α : ContinuousOneForm M) :
    Continuous fun x : M ↦ TotalSpace.mk' ℂ x (α.toSection x) := by
  rw [continuous_iff_continuousAt]
  intro x
  let e : HolChart M := (cotangentCore M).indexAt x
  let triv := (cotangentCore M).localTriv e
  have hmem : TotalSpace.mk' ℂ x (α.toSection x) ∈ triv.toOpenPartialHomeomorph.source :=
    ((cotangentCore M).mem_localTriv_source (i := e) _).2 (mem_chart_source ℂ x)
  have hcont_triv : ContinuousAt
      (fun y : M ↦ triv.toOpenPartialHomeomorph (TotalSpace.mk' ℂ y (α.toSection y))) x := by
    have heq : (fun y : M ↦ triv.toOpenPartialHomeomorph (TotalSpace.mk' ℂ y (α.toSection y)))
        =ᶠ[𝓝 x] fun y : M ↦ (y, α.repr e y) := by
      filter_upwards [e.1.open_source.mem_nhds (mem_chart_source ℂ x)] with y hy
      ext
      · simp [triv, VectorBundleCore.localTriv_apply]
      · exact α.localTriv_toSection e hy
    refine ContinuousAt.congr ?_ heq.symm
    exact continuousAt_id.prodMk
      ((α.continuousOn_repr e).continuousAt (e.1.open_source.mem_nhds (mem_chart_source ℂ x)))
  have hsymm : ContinuousAt triv.toOpenPartialHomeomorph.symm
      (triv.toOpenPartialHomeomorph (TotalSpace.mk' ℂ x (α.toSection x))) :=
    triv.toOpenPartialHomeomorph.continuousOn_symm.continuousAt
      (triv.toOpenPartialHomeomorph.open_target.mem_nhds
        (triv.toOpenPartialHomeomorph.map_source hmem))
  have hback : ContinuousAt
      (fun y : M ↦ triv.toOpenPartialHomeomorph.symm
        (triv.toOpenPartialHomeomorph (TotalSpace.mk' ℂ y (α.toSection y)))) x :=
    ContinuousAt.comp (g := triv.toOpenPartialHomeomorph.symm) hsymm hcont_triv
  refine hback.congr ?_
  filter_upwards [e.1.open_source.mem_nhds (mem_chart_source ℂ x)] with y hy
  exact triv.toOpenPartialHomeomorph.left_inv
    (((cotangentCore M).mem_localTriv_source (i := e) _).2 hy)

private theorem mem_localTriv_baseSet (e : HolChart M) {x : M} (hx : x ∈ e.1.source) :
    x ∈ ((cotangentCore M).localTriv e).baseSet := by
  change x ∈ (cotangentCore M).baseSet e
  exact hx

section LocalIndex

variable [T2Space M]

/-- The local index of a continuous 1-form `α` at a point `z : M`. -/
def localIndex (α : ContinuousOneForm M) (z : M) : ℤ :=
  (cotangentOrientation M).sectionIndex Complex.finrank_real_complex
    (TauCeti.complexHomologicalOrientation M) α.continuous_toSection z

/-- At any point where `α` is nonzero in a chart, its local index vanishes. -/
theorem localIndex_of_ne_zero (α : ContinuousOneForm M) (e : HolChart M) {z : M}
    (hz : z ∈ e.1.source) (hne : α.repr e z ≠ 0) :
    α.localIndex z = 0 :=
  (cotangentOrientation M).sectionIndex_of_ne_zero Complex.finrank_real_complex
    (TauCeti.complexHomologicalOrientation M) α.continuous_toSection
    (mt (α.toSection_eq_zero_iff e hz).1 hne)

/-- **Fundamental Two-Sections Identity**: on a compact Riemann surface `M`, any two continuous
1-forms with finite zero sets have the same sum of local indices (both equal `⟨e(T^* M), [M]⟩`). -/
theorem sum_localIndex_eq [CompactSpace M] (α₁ α₂ : ContinuousOneForm M)
    (hZ₁ : {x : M | α₁.toSection x = 0}.Finite)
    (hZ₂ : {x : M | α₂.toSection x = 0}.Finite) :
    ∑ z ∈ hZ₁.toFinset, α₁.localIndex z = ∑ z ∈ hZ₂.toFinset, α₂.localIndex z := by
  have h1 := (cotangentOrientation M).evalFundamentalClass_eulerClass_eq_sum_sectionIndex
    Complex.finrank_real_complex (TauCeti.complexHomologicalOrientation M)
    α₁.continuous_toSection Complex.finrank_real_complex hZ₁
  have h2 := (cotangentOrientation M).evalFundamentalClass_eulerClass_eq_sum_sectionIndex
    Complex.finrank_real_complex (TauCeti.complexHomologicalOrientation M)
    α₂.continuous_toSection Complex.finrank_real_complex hZ₂
  exact h1.symm.trans h2

omit [T2Space M] in
private theorem mapOrientation_cotangent (e : HolChart M) {x : M} (hx : x ∈ e.1.source) :
    let _ : ((cotangentCore M).localTriv e).IsLinear ℝ :=
      Trivialization.isLinear_restrictScalars ℝ ℂ ((cotangentCore M).localTriv e)
    ((cotangentCore M).localTriv e).mapOrientation (Fin 2)
        (mem_localTriv_baseSet e hx) (cotangentOrientation M x) =
      Complex.orientation := by
  let _ : ((cotangentCore M).localTriv e).IsLinear ℝ :=
    Trivialization.isLinear_restrictScalars ℝ ℂ ((cotangentCore M).localTriv e)
  dsimp only [cotangentOrientation]
  rw [TauCeti.VectorBundleOrientation.reindex_apply, Trivialization.mapOrientation_reindex]
  have _ : MemTrivializationAtlas ((cotangentCore M).localTriv e) := ⟨⟨e, rfl⟩⟩
  rw [TauCeti.VectorBundleOrientation.mapOrientation_complex ℂ (CotangentFiber M)
    ((cotangentCore M).localTriv e) (mem_localTriv_baseSet e hx),
    TauCeti.reindex_complexOrientation_complex]

private theorem complex_localOrientation_eq_refl :
    Complex.orientation.localOrientation Complex.finrank_real_complex =
      (OpenPartialHomeomorph.refl ℂ).localOrientationOfOrientedChart
        (by rw [OpenPartialHomeomorph.refl_source]; exact mem_univ 0)
        Complex.orientation Complex.finrank_real_complex := by
  let e : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (ULift.{0} (Fin 2)) :=
    ((Complex.orientation.finOrthonormalBasis (by norm_num)
      Complex.finrank_real_complex).reindex Equiv.ulift.symm).repr
  have hE : finrank ℝ (EuclideanSpace ℝ (ULift.{0} (Fin 2))) = 2 :=
    TauCeti.finrank_euclideanSpace_ulift_fin 2
  set ωE := Complex.orientation.map (Fin 2) e.toLinearEquiv
  have h1 := Orientation.localOrientation_map e.toContinuousLinearEquiv
    Complex.orientation Complex.finrank_real_complex hE
  change ωE.localOrientation hE = _ at h1
  rw [Orientation.localOrientation_euclideanSpace ωE hE] at h1
  have h2 :=
    OpenPartialHomeomorph.localOrientationOfOrientedChart_transHomeomorph_linearIsometryEquiv
      (OpenPartialHomeomorph.refl ℂ) (by rw [OpenPartialHomeomorph.refl_source]; exact mem_univ 0)
      Complex.orientation Complex.finrank_real_complex e hE
  let eC : C(ℂ, EuclideanSpace ℝ (ULift.{0} (Fin 2))) :=
    (e.toContinuousLinearEquiv : ℂ →L[ℝ] EuclideanSpace ℝ (ULift.{0} (Fin 2)))
  let φe := (OpenPartialHomeomorph.refl ℂ).transHomeomorph e.toHomeomorph
  have h4 := OpenPartialHomeomorph.localHomologyMap_localOrientationOfOrientedChart
    ωE hE eC φe (OpenPartialHomeomorph.refl _) (a := (0 : ℂ))
    (by simp [φe]) (by simp) (Filter.Eventually.of_forall fun _ ↦ by simp [eC, φe])
    (fun x hx ↦ by
      have hx' : e x = e 0 := by simpa [eC] using hx
      exact e.injective hx')
  have hmap : ((OpenPartialHomeomorph.refl ℂ).localOrientationOfOrientedChart
      (by rw [OpenPartialHomeomorph.refl_source]; exact mem_univ 0)
      Complex.orientation Complex.finrank_real_complex).map
      e.toContinuousLinearEquiv.complZeroPairIso =
      (OpenPartialHomeomorph.refl _).localOrientationOfOrientedChart
        (by rw [OpenPartialHomeomorph.refl_source]; exact mem_univ 0) ωE hE := by
    apply Subtype.ext
    have he0 : eC 0 = 0 := map_zero e
    have hpre0 : eC ⁻¹' {0} ⊆ {0} := fun x hx ↦ by
      have hx' : e x = e 0 := by
        have h0 : e x = 0 := by exact hx
        exact h0.trans (map_zero e).symm
      exact e.injective hx'
    have h4' : ∀ (y : EuclideanSpace ℝ (ULift.{0} (Fin 2))) (hy : y = 0)
        (hpre : eC ⁻¹' {y} ⊆ {0}),
        TauCeti.localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) eC hpre 2
          (φe.localOrientationOfOrientedChart (by simp [φe]) ωE hE).val =
          ((OpenPartialHomeomorph.refl _).localOrientationOfOrientedChart
            (by rw [OpenPartialHomeomorph.refl_source]; exact mem_univ y) ωE hE).val →
        TauCeti.localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) eC hpre0 2
          (φe.localOrientationOfOrientedChart (by simp [φe]) ωE hE).val =
          ((OpenPartialHomeomorph.refl _).localOrientationOfOrientedChart
            (by rw [OpenPartialHomeomorph.refl_source]; exact mem_univ 0) ωE hE).val := by
      rintro y rfl hpre h
      exact h
    have h4'' := h4' (eC 0) he0 _ h4
    have heq_hom : e.toContinuousLinearEquiv.complZeroPairIso.hom =
        TopPair.ofSubsetMap (X := TopCat.of ℂ)
          (Y := TopCat.of (EuclideanSpace ℝ (ULift.{0} (Fin 2))))
          (B := ({0} : Set ℂ)ᶜ) (B' := ({0} : Set (EuclideanSpace ℝ (ULift.{0} (Fin 2))))ᶜ)
          (TopCat.ofHom eC)
          ((mapsTo_preimage _ _).mono_left (compl_subset_compl.2 hpre0)) := by
      apply TopPair.hom_ext_of_fst
      ext x
      exact (e.toContinuousLinearEquiv.complZeroPairIso_hom_fst_apply x).trans
        (TopPair.ofSubsetMap_fst_apply (TopCat.ofHom eC) _ x).symm
    have h4''' :
        (TopPair.singularHomologyMap
            (TopPair.ofSubsetMap (X := TopCat.of ℂ)
              (Y := TopCat.of (EuclideanSpace ℝ (ULift.{0} (Fin 2))))
              (B := ({0} : Set ℂ)ᶜ)
              (B' := ({0} : Set (EuclideanSpace ℝ (ULift.{0} (Fin 2))))ᶜ)
              (TopCat.ofHom eC)
              ((mapsTo_preimage _ _).mono_left (compl_subset_compl.2 hpre0)))
            (ModuleCat.of ℤ (ULift.{0} ℤ)) 2)
          (φe.localOrientationOfOrientedChart (by simp [φe]) ωE hE).val =
          ((OpenPartialHomeomorph.refl _).localOrientationOfOrientedChart
            (by rw [OpenPartialHomeomorph.refl_source]; exact mem_univ 0) ωE hE).val := by
      simpa only [← TauCeti.localHomologyMap_def (ModuleCat.of ℤ (ULift.{0} ℤ)) eC hpre0 2]
        using h4''
    rw [TauCeti.LocalOrientation.coe_map, heq_hom, ← h4''', h2]
  have hcancel : ∀ {o₁ o₂ : TauCeti.LocalOrientation ℂ (0 : ℂ) 2},
      o₁.map e.toContinuousLinearEquiv.complZeroPairIso =
      o₂.map e.toContinuousLinearEquiv.complZeroPairIso → o₁ = o₂ := fun h ↦ by
    have h' := congrArg (fun o ↦ o.map e.toContinuousLinearEquiv.complZeroPairIso.symm) h
    rw [← TauCeti.LocalOrientation.map_trans, ← TauCeti.LocalOrientation.map_trans,
      Iso.self_symm_id, TauCeti.LocalOrientation.map_refl, TauCeti.LocalOrientation.map_refl] at h'
    exact h'
  exact hcancel (h1.symm.trans hmap.symm)

private theorem chart_translate_localOrientation (φ : HolChart M) {z : M} (hz : z ∈ φ.1.source) :
    TauCeti.localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
      (⟨fun x : φ.1.source ↦ φ.1 x - φ.1 z,
        φ.1.continuousOn.domRestrict.sub continuous_const⟩ : C(φ.1.source, ℂ))
      (S := {⟨z, hz⟩}) (T := {0})
      (fun x hx ↦ Subtype.ext (φ.1.injOn x.2 hz (sub_eq_zero.1 (by exact hx)))) 2
      ((φ.1.open_source.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨z, hz⟩ 2).symm
        (TauCeti.complexHomologicalOrientation M z)).val =
    (Complex.orientation.localOrientation Complex.finrank_real_complex).val := by
  have hM := TauCeti.complexHomologicalOrientation_apply_of_mem_maximalAtlas φ.2 hz
  rw [hM, complex_localOrientation_eq_refl]
  have _ : Nonempty φ.1.source := ⟨⟨z, hz⟩⟩
  let φ' : OpenPartialHomeomorph φ.1.source ℂ :=
    (φ.1.open_source.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).trans φ.1
  have hφ'src : φ'.source = univ := by
    ext x
    simp [φ']
  have hφ'apply : ∀ x : φ.1.source, φ' x = φ.1 x := fun x ↦ by
    simp [φ']
  have hsub : (⟨Subtype.val, continuous_subtype_val⟩ : C(φ.1.source, M)) ⁻¹' {z} ⊆ {⟨z, hz⟩} :=
    fun x hx ↦ Subtype.ext (by exact hx)
  have hpull : (φ.1.open_source.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨z, hz⟩ 2).symm
      (φ.1.localOrientationOfOrientedChart hz Complex.orientation Complex.finrank_real_complex) =
      φ'.localOrientationOfOrientedChart (hφ'src.symm ▸ mem_univ (⟨z, hz⟩ : φ.1.source))
        Complex.orientation Complex.finrank_real_complex := by
    apply (φ.1.open_source.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨z, hz⟩ 2).injective
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext
    rw [IsOpenEmbedding.coe_localOrientationEquiv, TauCeti.localHomologyIsoOfIsOpenEmbedding_hom]
    exact (OpenPartialHomeomorph.localHomologyMap_localOrientationOfOrientedChart
      Complex.orientation Complex.finrank_real_complex
      (⟨Subtype.val, continuous_subtype_val⟩ : C(φ.1.source, M)) φ' φ.1
      (hφ'src.symm ▸ mem_univ (⟨z, hz⟩ : φ.1.source)) hz
      (Filter.Eventually.of_forall fun x ↦ (hφ'apply x).symm) hsub).symm
  rw [hpull]
  let f : C(φ.1.source, ℂ) :=
    ⟨fun x : φ.1.source ↦ φ.1 x - φ.1 z, φ.1.continuousOn.domRestrict.sub continuous_const⟩
  let ψadd : OpenPartialHomeomorph ℂ ℂ := (Homeomorph.addLeft (φ.1 z)).toOpenPartialHomeomorph
  have hpush := OpenPartialHomeomorph.localHomologyMap_localOrientationOfOrientedChart
    Complex.orientation Complex.finrank_real_complex f φ' ψadd
    (hφ'src.symm ▸ mem_univ (⟨z, hz⟩ : φ.1.source)) (mem_univ _)
    (Filter.Eventually.of_forall fun x ↦ by
      change φ.1 z + (φ.1 x.1 - φ.1 z) = φ' x
      rw [hφ'apply x, add_sub_cancel])
    (fun x hx ↦ by
      change φ.1 x.1 - φ.1 z = φ.1 z - φ.1 z at hx
      rw [sub_self] at hx
      exact Subtype.ext (φ.1.injOn x.2 hz (sub_eq_zero.1 hx)))
  have hpush0 : ∀ (y : ℂ) (hy : y = 0) (hpre : f ⁻¹' {y} ⊆ {⟨z, hz⟩}),
      TauCeti.localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) f hpre 2
        (φ'.localOrientationOfOrientedChart (hφ'src.symm ▸ mem_univ (⟨z, hz⟩ : φ.1.source))
          Complex.orientation Complex.finrank_real_complex).val =
      (ψadd.localOrientationOfOrientedChart (mem_univ y)
        Complex.orientation Complex.finrank_real_complex).val →
      TauCeti.localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) f
        (fun x hx ↦ Subtype.ext (φ.1.injOn x.2 hz (sub_eq_zero.1 (by exact hx)))) 2
        (φ'.localOrientationOfOrientedChart (hφ'src.symm ▸ mem_univ (⟨z, hz⟩ : φ.1.source))
          Complex.orientation Complex.finrank_real_complex).val =
      (ψadd.localOrientationOfOrientedChart (mem_univ 0)
        Complex.orientation Complex.finrank_real_complex).val := by
    rintro y rfl hpre h
    exact h
  have hpush' := hpush0 (f ⟨z, hz⟩) (sub_self (φ.1 z)) _ hpush
  have htr : (ψadd.localOrientationOfOrientedChart (mem_univ 0)
      Complex.orientation Complex.finrank_real_complex).val =
      ((OpenPartialHomeomorph.refl ℂ).localOrientationOfOrientedChart
        (by rw [OpenPartialHomeomorph.refl_source]; exact mem_univ 0)
        Complex.orientation Complex.finrank_real_complex).val := by
    have hd : HasFDerivAt (ψadd ∘ (OpenPartialHomeomorph.refl ℂ).symm)
        (ContinuousLinearMap.id ℝ ℂ) 0 := by
      have hfun : (ψadd ∘ (OpenPartialHomeomorph.refl ℂ).symm) = fun x : ℂ ↦ φ.1 z + x := by
        ext x; simp [ψadd]
      rw [hfun]
      exact (hasFDerivAt_id (0 : ℂ)).const_add (φ.1 z)
    have hdet1 : (ContinuousLinearMap.id ℝ ℂ).det = 1 := LinearMap.det_id
    have hch := OpenPartialHomeomorph.coe_localOrientationOfOrientedChart_eq_sign_det_smul
      Complex.orientation Complex.finrank_real_complex
      (OpenPartialHomeomorph.refl ℂ) ψadd (mem_univ 0) (mem_univ 0) hd (hdet1 ▸ one_ne_zero)
    rw [hdet1, sign_one, SignType.coe_one, one_smul] at hch
    exact hch
  exact hpush'.trans htr

/-- **Transverse zero formula**: if `α` vanishes at `z` (isolated in `U ⊆ φ.source`) and its
representative in a holomorphic chart `φ ∈ maximalAtlas` has invertible real derivative `A` at
`φ z`, then `α.localIndex z = SignType.sign A.det`. -/
theorem localIndex_eq_sign_det (α : ContinuousOneForm M) (φ : HolChart M) {z : M}
    {U : Set M} (hU : IsOpen U) (hz : z ∈ U) (hUφ : U ⊆ φ.1.source)
    (hUz : ∀ x ∈ U, α.repr φ x = 0 → x = z) (hz0 : α.repr φ z = 0)
    {A : ℂ →L[ℝ] ℂ} (hA : HasFDerivAt (fun y : ℂ ↦ α.repr φ (φ.1.symm y)) A (φ.1 z))
    (hdet : A.det ≠ 0) :
    α.localIndex z = SignType.sign A.det := by
  let e := (cotangentCore M).localTriv φ
  let _ : e.IsLinear ℝ := Trivialization.isLinear_restrictScalars ℝ ℂ e
  have hUe : U ⊆ e.baseSet := fun x hx ↦ mem_localTriv_baseSet φ (hUφ hx)
  have hA' : HasFDerivAt
      (fun y : ℂ ↦ (e (TotalSpace.mk' ℂ (φ.1.symm y) (α.toSection (φ.1.symm y)))).2) A (φ.1 z) := by
    refine hA.congr_of_eventuallyEq ?_
    filter_upwards [φ.1.open_target.mem_nhds (φ.1.map_source (hUφ hz))] with y hy
    exact α.localTriv_toSection φ (φ.1.map_target hy)
  exact (cotangentOrientation M).sectionIndex_eq_sign_det_of_hasFDerivAt
    Complex.finrank_real_complex (TauCeti.complexHomologicalOrientation M)
    α.continuous_toSection e φ.1 hU hz
    (fun x hx h0 ↦ hUz x hx ((α.toSection_eq_zero_iff φ (hUφ hx)).1 h0))
    ((α.toSection_eq_zero_iff φ (hUφ hz)).2 hz0)
    hUe hUφ
    (fun x hx ↦ mapOrientation_cotangent φ (hUφ hx))
    (chart_translate_localOrientation φ (hUφ hz))
    hA' hdet

/-- **Comparison with local degree on a small disc**: if in a holomorphic chart `φ` around `z`,
`ball (φ z) r ⊆ φ.target` (`r > 0`) and `g : C(ℂ, ℂ)` satisfies `g 0 = 0`, `g w ≠ 0` for `w ≠ 0`,
and `‖α.repr φ (φ.symm (φ z + w)) - g w‖ < ‖g w‖` for all `0 < ‖w‖ < r`, then `α.localIndex z`
equals the local degree of `g` at `0`. -/
theorem localIndex_eq_localDegree_of_lt_norm (α : ContinuousOneForm M) (φ : HolChart M) {z : M}
    (hz : z ∈ φ.1.source) {r : ℝ} (hr : 0 < r) (hball : ball (φ.1 z) r ⊆ φ.1.target)
    (g : C(ℂ, ℂ)) (hg0 : g 0 = 0) (hgne : ∀ w : ℂ, w ≠ 0 → g w ≠ 0)
    (hbound : ∀ w : ℂ, 0 < ‖w‖ → ‖w‖ < r →
      ‖α.repr φ (φ.1.symm (φ.1 z + w)) - g w‖ < ‖g w‖) :
    α.localIndex z =
      (TauCeti.complexHomologicalOrientation ℂ).localDegree
        (TauCeti.complexHomologicalOrientation ℂ) Complex.finrank_real_complex g 0 := by
  let e := (cotangentCore M).localTriv φ
  let _ : e.IsLinear ℝ := Trivialization.isLinear_restrictScalars ℝ ℂ e
  let B : Set ℂ := ball (0 : ℂ) r
  have hBopen : IsOpen B := isOpen_ball
  have h0B : (0 : ℂ) ∈ B := mem_ball_self hr
  have hBmap : ∀ w ∈ B, φ.1 z + w ∈ φ.1.target := fun w hw ↦
    hball (by simpa [B, mem_ball, dist_eq_norm] using hw)
  let U : Set M := φ.1.symm '' ball (φ.1 z) r
  have hUopen : IsOpen U := φ.1.isOpen_image_symm_of_subset_target isOpen_ball hball
  have hzU : z ∈ U := ⟨φ.1 z, mem_ball_self hr, φ.1.left_inv hz⟩
  have hUφ : U ⊆ φ.1.source := by
    rintro _ ⟨y, hy, rfl⟩
    exact φ.1.map_target (hball hy)
  have hUe : U ⊆ e.baseSet := fun x hx ↦ mem_localTriv_baseSet φ (hUφ hx)
  have hrepr_ne : ∀ w : ℂ, 0 < ‖w‖ → ‖w‖ < r → α.repr φ (φ.1.symm (φ.1 z + w)) ≠ 0 := by
    intro w hw0 hwr h0
    have hb := hbound w hw0 hwr
    rw [h0, zero_sub, norm_neg] at hb
    exact lt_irrefl _ hb
  have hUz : ∀ x ∈ U, α.toSection x = 0 → x = z := by
    rintro _ ⟨y, hy, rfl⟩ hx0
    have hr0 : α.repr φ (φ.1.symm y) = 0 :=
      (α.toSection_eq_zero_iff φ (φ.1.map_target (hball hy))).1 hx0
    by_contra hne
    have hw0 : 0 < ‖y - φ.1 z‖ := by
      rw [norm_pos_iff, sub_ne_zero]
      intro hyz
      apply hne
      rw [hyz, φ.1.left_inv hz]
    have hwr : ‖y - φ.1 z‖ < r := by simpa [mem_ball, dist_eq_norm] using hy
    exact hrepr_ne (y - φ.1 z) hw0 hwr (by simpa using hr0)
  -- Fibre coordinate on `U`
  let sU : C(U, ℂ) :=
    ⟨fun x ↦ α.repr φ x.1,
      (α.continuousOn_repr φ).comp_continuous continuous_subtype_val fun x ↦ hUφ x.2⟩
  have hsU_eq : ∀ x : U, sU x = (e (TotalSpace.mk' ℂ x.1 (α.toSection x.1))).2 := fun x ↦
    (α.localTriv_toSection φ (hUφ x.2)).symm
  have hsUz : sU ⁻¹' ({0} : Set ℂ) ⊆ {(⟨z, hzU⟩ : U)} := fun x hx ↦
    Subtype.ext (hUz x.1 x.2 ((α.toSection_eq_zero_iff φ (hUφ x.2)).2 hx))
  have hsec := (cotangentOrientation M).localHomologyMap_eq_sectionIndex_smul
    Complex.finrank_real_complex (TauCeti.complexHomologicalOrientation M)
    α.continuous_toSection e hUopen hzU hUz hUe
    (fun x hx ↦ mapOrientation_cotangent φ (hUφ hx)) sU hsU_eq hsUz
  -- Transport `B → U` via `w ↦ φ.symm (φ z + w)`
  let ψ : C(B, U) :=
    ⟨fun w ↦ ⟨φ.1.symm (φ.1 z + w.1), φ.1 z + w.1,
      by
        have hw : ‖(w : ℂ)‖ < r := by rw [← dist_zero_right]; exact mem_ball.1 w.2
        simpa [mem_ball, dist_eq_norm] using hw, rfl⟩,
      Continuous.subtype_mk
        (φ.1.continuousOn_symm.comp_continuous (continuous_const.add continuous_subtype_val)
          fun w ↦ hBmap w.1 w.2) _⟩
  let fB : C(B, ℂ) := sU.comp ψ
  let gB : C(B, ℂ) := g.comp ⟨Subtype.val, continuous_subtype_val⟩
  have hfB_pre : fB ⁻¹' {0} = {⟨0, h0B⟩} := by
    ext w
    simp only [mem_preimage, mem_singleton_iff, fB, ContinuousMap.comp_apply, sU, ψ]
    constructor
    · intro h0
      by_contra hne
      have hw0 : 0 < ‖(w : ℂ)‖ := norm_pos_iff.2 fun h ↦ hne (Subtype.ext h)
      have hwr : ‖(w : ℂ)‖ < r := by rw [← dist_zero_right]; exact mem_ball.1 w.2
      exact hrepr_ne w.1 hw0 hwr h0
    · intro h0
      subst h0
      have h0eq : α.repr φ z = 0 := by
        have hlim : Tendsto (fun w : ℂ ↦ α.repr φ (φ.1.symm (φ.1 z + w))) (𝓝[≠] 0) (𝓝 0) := by
          rw [Metric.tendsto_nhdsWithin_nhds]
          intro ε hε
          have hgc : ContinuousAt g 0 := g.continuous.continuousAt
          rw [Metric.continuousAt_iff, hg0] at hgc
          obtain ⟨δ, hδ, hδg⟩ := hgc (ε / 2) (half_pos hε)
          refine ⟨min δ r, lt_min hδ hr, fun w hw hwd ↦ ?_⟩
          have hw0 : 0 < ‖w‖ := norm_pos_iff.2 (by simpa using hw)
          have hwr : ‖w‖ < r := (by simpa [dist_eq_norm] using hwd : ‖w‖ < min δ r).trans_le
            (min_le_right _ _)
          have hwδ : dist w 0 < δ := hwd.trans_le (min_le_left _ _)
          have hgw : ‖g w‖ < ε / 2 := by simpa [dist_eq_norm] using hδg hwδ
          have hsub := hbound w hw0 hwr
          have htri : ‖α.repr φ (φ.1.symm (φ.1 z + w))‖ ≤
              ‖α.repr φ (φ.1.symm (φ.1 z + w)) - g w‖ + ‖g w‖ :=
            (norm_le_insert' _ _).trans_eq (add_comm _ _)
          simpa [dist_eq_norm] using
            (htri.trans_lt (add_lt_add (hsub.trans hgw) hgw)).trans_eq (add_halves ε)
        have hcont : ContinuousAt (fun w : ℂ ↦ α.repr φ (φ.1.symm (φ.1 z + w))) 0 := by
          have h1 : ContinuousAt (α.repr φ) (φ.1.symm (φ.1 z + 0)) := by
            rw [add_zero, φ.1.left_inv hz]
            exact (α.continuousOn_repr φ).continuousAt (φ.1.open_source.mem_nhds hz)
          have h2 : ContinuousAt φ.1.symm (φ.1 z + 0) :=
            φ.1.continuousOn_symm.continuousAt
              (φ.1.open_target.mem_nhds (by simpa using φ.1.map_source hz))
          exact ContinuousAt.comp (g := α.repr φ) h1
            (ContinuousAt.comp (g := φ.1.symm) h2 (continuousAt_const.add continuousAt_id))
        have hlim2 : Tendsto (fun w : ℂ ↦ α.repr φ (φ.1.symm (φ.1 z + w))) (𝓝[≠] 0)
            (𝓝 (α.repr φ z)) := by
          simpa [φ.1.left_inv hz] using hcont.tendsto.mono_left nhdsWithin_le_nhds
        exact tendsto_nhds_unique hlim2 hlim
      simpa [φ.1.left_inv hz] using h0eq
  -- Homotopy between `fB` and `gB` on `B`
  let H : fB.Homotopy gB := ContinuousMap.Homotopy.affine fB gB
  have hHpre : H ⁻¹' {0} = (univ : Set I) ×ˢ ({⟨0, h0B⟩} : Set B) := by
    ext p
    rcases p with ⟨t, w⟩
    simp only [mem_preimage, mem_singleton_iff, mem_prod, mem_univ, true_and, H,
      ContinuousMap.Homotopy.affine_apply, AffineMap.lineMap_apply_module]
    constructor
    · intro h0
      by_contra hne
      have hw0 : 0 < ‖(w : ℂ)‖ := norm_pos_iff.2 fun h ↦ hne (Subtype.ext h)
      have hwr : ‖(w : ℂ)‖ < r := by rw [← dist_zero_right]; exact mem_ball.1 w.2
      have hbd := hbound w.1 hw0 hwr
      have heq : (1 - (t : ℝ)) • (fB w - gB w) + gB w = 0 := by
        have hlin : (1 - (t : ℝ)) • (fB w - gB w) + gB w =
            (1 - (t : ℝ)) • fB w + (t : ℝ) • gB w := by
          simp only [Complex.real_smul]
          push_cast
          ring
        rw [hlin, h0]
      have hnorm : ‖gB w‖ = ‖(1 - (t : ℝ)) • (fB w - gB w)‖ := by
        conv_lhs => rw [eq_neg_of_add_eq_zero_right heq]
        exact norm_neg _
      have h1mt : |1 - (t : ℝ)| ≤ 1 := by
        rw [abs_of_nonneg (sub_nonneg.2 t.2.2)]
        linarith [t.2.1]
      have hle : ‖gB w‖ ≤ ‖fB w - gB w‖ := by
        rw [hnorm, norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) h1mt
      exact (not_le_of_gt hbd) hle
    · intro hw
      subst hw
      have hf0 : fB ⟨0, h0B⟩ = 0 := by
        have : (⟨0, h0B⟩ : B) ∈ fB ⁻¹' {0} := by rw [hfB_pre]; exact rfl
        exact this
      have hgB0 : gB ⟨0, h0B⟩ = 0 := hg0
      simp [hf0, hgB0]
  have hHcomp : IsCompact (H ⁻¹' {0}) := by
    rw [hHpre]
    exact isCompact_univ.prod isCompact_singleton
  have _ : Nonempty B := ⟨⟨0, h0B⟩⟩
  let _ : ChartedSpace ℂ B :=
    { atlas := {hBopen.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _}
      chartAt := fun _ ↦ hBopen.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _
      mem_chart_source := fun _ ↦ mem_univ _
      chart_mem_atlas := fun _ ↦ mem_singleton _ }
  let oℂ := TauCeti.complexHomologicalOrientation ℂ
  let oB := oℂ.comap hBopen.isOpenEmbedding_subtypeVal
  have hdeg_hom := oB.localDegree_eq_of_homotopy_of_isCompact oℂ
    Complex.finrank_real_complex Complex.finrank_real_complex H hHcomp
  have hg_pre : g ⁻¹' {0} ⊆ range (Subtype.val : B → ℂ) := by
    intro w hw
    have hw0 : w = 0 := by
      by_contra hne
      exact hgne w hne hw
    subst hw0
    exact ⟨⟨0, h0B⟩, rfl⟩
  have hdeg_exc : oB.localDegree oℂ Complex.finrank_real_complex gB 0 =
      oℂ.localDegree oℂ Complex.finrank_real_complex g 0 :=
    oℂ.localDegree_comap_comp oℂ Complex.finrank_real_complex Complex.finrank_real_complex
      (j := ⟨Subtype.val, continuous_subtype_val⟩) hBopen.isOpenEmbedding_subtypeVal g hg_pre
  -- Connect `α.localIndex z` to `oB.localDegree oℂ _ fB 0`
  have hdeg_fB : oB.localDegree oℂ Complex.finrank_real_complex fB 0 = α.localIndex z := by
    rw [TauCeti.HomologicalOrientation.localDegree_eq_iff oB oℂ Complex.finrank_real_complex
      Complex.finrank_real_complex fB (hfB_pre.symm ▸ isCompact_singleton)]
    have hoℂ0 : (oℂ 0).val =
        (Complex.orientation.localOrientation Complex.finrank_real_complex).val := by
      rw [complex_localOrientation_eq_refl]
      exact congrArg Subtype.val (TauCeti.complexHomologicalOrientation_apply (M := ℂ) 0)
    dsimp only [localIndex]
    rw [hoℂ0, ← hsec]
    -- Show `ψ` maps `oB ⟨0, h0B⟩` to the local orientation of `M` restricted to `U` at `z`
    have hψ_pre : ψ ⁻¹' {⟨z, hzU⟩} ⊆ {⟨0, h0B⟩} := fun w hw ↦ by
      have h1 : φ.1.symm (φ.1 z + w.1) = z := congrArg Subtype.val (by exact hw)
      have h2 := congrArg φ.1 h1
      rw [φ.1.right_inv (hBmap w.1 w.2)] at h2
      exact Subtype.ext (add_eq_left.1 h2)
    have hψ_ori : TauCeti.localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) ψ hψ_pre 2
        (oB ⟨0, h0B⟩).val =
        ((hUopen.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨z, hzU⟩ 2).symm
          (TauCeti.complexHomologicalOrientation M z)).val := by
      apply (ConcreteCategory.bijective_of_isIso
        (TauCeti.localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℤ (ULift.{0} ℤ))
          hUopen.isOpenEmbedding_subtypeVal ⟨z, hzU⟩ 2).hom).1
      rw [TauCeti.localHomologyIsoOfIsOpenEmbedding_hom,
        hUopen.isOpenEmbedding_subtypeVal.localHomologyMap_localOrientationEquiv_symm]
      let jU : C(U, M) := ⟨Subtype.val, continuous_subtype_val⟩
      have hjU_pre : jU ⁻¹' {z} ⊆ {⟨z, hzU⟩} := fun x hx ↦ Subtype.ext (by exact hx)
      have hcomp_jU := ConcreteCategory.congr_hom
        (TauCeti.localHomologyMap_comp (ModuleCat.of ℤ (ULift.{0} ℤ)) ψ jU hψ_pre hjU_pre 2)
        (oB ⟨0, h0B⟩).val
      simp only [ConcreteCategory.comp_apply] at hcomp_jU
      rw [hcomp_jU]
      -- Now `jU ∘ ψ : B → M` is `w ↦ φ.symm (φ z + w)`, taking `oB ⟨0, h0B⟩` to `oM z`
      have _ : Nonempty B := ⟨⟨0, h0B⟩⟩
      let χB : OpenPartialHomeomorph B ℂ :=
        (hBopen.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).trans
          (Homeomorph.addLeft (φ.1 z)).toOpenPartialHomeomorph
      have hχB_src : χB.source = univ := by ext w; simp [χB]
      have hχB_apply : ∀ w : B, χB w = φ.1 z + w.1 := fun w ↦ by simp [χB]
      have hoB0 : oB ⟨0, h0B⟩ =
          χB.localOrientationOfOrientedChart (hχB_src.symm ▸ mem_univ (⟨0, h0B⟩ : B))
            Complex.orientation Complex.finrank_real_complex := by
        apply (hBopen.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨0, h0B⟩ 2).injective
        rw [TauCeti.HomologicalOrientation.localOrientationEquiv_comap_apply]
        apply Subtype.ext
        rw [IsOpenEmbedding.coe_localOrientationEquiv,
          TauCeti.localHomologyIsoOfIsOpenEmbedding_hom,
          TauCeti.complexHomologicalOrientation_apply (M := ℂ) 0]
        -- `Subtype.val : B → ℂ` satisfies `(addLeft (φ z)) ∘ Subtype.val = χB`
        have htr_id : ((OpenPartialHomeomorph.refl ℂ).localOrientationOfOrientedChart
            (mem_univ 0) Complex.orientation Complex.finrank_real_complex).val =
            ((Homeomorph.addLeft (φ.1 z)).toOpenPartialHomeomorph.localOrientationOfOrientedChart
              (mem_univ 0) Complex.orientation Complex.finrank_real_complex).val := by
          have hd : HasFDerivAt
              ((Homeomorph.addLeft (φ.1 z)).toOpenPartialHomeomorph ∘
                (OpenPartialHomeomorph.refl ℂ).symm)
              (ContinuousLinearMap.id ℝ ℂ) 0 := by
            have hfun : ((Homeomorph.addLeft (φ.1 z)).toOpenPartialHomeomorph ∘
                (OpenPartialHomeomorph.refl ℂ).symm) = fun x : ℂ ↦ φ.1 z + x := by
              ext x; simp
            rw [hfun]
            exact (hasFDerivAt_id (0 : ℂ)).const_add (φ.1 z)
          have hdet1 : (ContinuousLinearMap.id ℝ ℂ).det = 1 := LinearMap.det_id
          have hch := OpenPartialHomeomorph.coe_localOrientationOfOrientedChart_eq_sign_det_smul
            Complex.orientation Complex.finrank_real_complex
            (OpenPartialHomeomorph.refl ℂ) (Homeomorph.addLeft (φ.1 z)).toOpenPartialHomeomorph
            (mem_univ 0) (mem_univ 0) hd (hdet1 ▸ one_ne_zero)
          rw [hdet1, sign_one, SignType.coe_one, one_smul] at hch
          exact hch.symm
        change _ = (TauCeti.localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
          ⟨Subtype.val, continuous_subtype_val⟩ _ 2) _
        simp only [chartAt_self_eq]
        rw [htr_id]
        exact (OpenPartialHomeomorph.localHomologyMap_localOrientationOfOrientedChart
          Complex.orientation Complex.finrank_real_complex
          ⟨Subtype.val, continuous_subtype_val⟩ χB
          (Homeomorph.addLeft (φ.1 z)).toOpenPartialHomeomorph
          (hχB_src.symm ▸ mem_univ (⟨0, h0B⟩ : B)) (mem_univ 0)
          (Filter.Eventually.of_forall fun w ↦ by simp [hχB_apply])
          (fun w hw ↦ Subtype.ext (by exact hw))).symm
      rw [hoB0, TauCeti.complexHomologicalOrientation_apply_of_mem_maximalAtlas φ.2 hz]
      have hj0 : (jU.comp ψ) ⟨0, h0B⟩ = z := by
        change φ.1.symm (φ.1 z + 0) = z
        rw [add_zero, φ.1.left_inv hz]
      have hpush := OpenPartialHomeomorph.localHomologyMap_localOrientationOfOrientedChart
        Complex.orientation Complex.finrank_real_complex
        (jU.comp ψ) χB φ.1 (hχB_src.symm ▸ mem_univ (⟨0, h0B⟩ : B)) (hj0.symm ▸ hz)
        (Filter.Eventually.of_forall fun w ↦ by
          change φ.1 (φ.1.symm (φ.1 z + w.1)) = χB w
          rw [φ.1.right_inv (hBmap w.1 w.2), hχB_apply])
        (fun w hw ↦ hψ_pre (hjU_pre (hj0 ▸ hw)))
      have htr_z : ∀ (y : M) (hy : y = z) (hyφ : y ∈ φ.1.source)
          (hpre : (jU.comp ψ) ⁻¹' {y} ⊆ {⟨0, h0B⟩}),
          TauCeti.localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) (jU.comp ψ) hpre 2
            (χB.localOrientationOfOrientedChart (hχB_src.symm ▸ mem_univ (⟨0, h0B⟩ : B))
              Complex.orientation Complex.finrank_real_complex).val =
          (φ.1.localOrientationOfOrientedChart hyφ
            Complex.orientation Complex.finrank_real_complex).val →
          TauCeti.localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) (jU.comp ψ)
            (fun w hw ↦ hψ_pre (hjU_pre hw)) 2
            (χB.localOrientationOfOrientedChart (hχB_src.symm ▸ mem_univ (⟨0, h0B⟩ : B))
              Complex.orientation Complex.finrank_real_complex).val =
          (φ.1.localOrientationOfOrientedChart hz
            Complex.orientation Complex.finrank_real_complex).val := by
        rintro y rfl hyφ hpre h
        exact h
      exact htr_z _ hj0 (hj0.symm ▸ hz) _ hpush
    -- Now combine `hψ_ori` with `fB = sU ∘ ψ` and `fundamentalClassOn_singleton`
    have hcomp_fB := ConcreteCategory.congr_hom
      (TauCeti.localHomologyMap_comp (ModuleCat.of ℤ (ULift.{0} ℤ)) ψ sU hψ_pre hsUz 2)
      (oB ⟨0, h0B⟩).val
    simp only [ConcreteCategory.comp_apply] at hcomp_fB
    rw [← hψ_ori, hcomp_fB]
    -- Transport `fundamentalClassOn` from `fB ⁻¹' {0}` to `{⟨0, h0B⟩}` via `hfB_pre`
    have heq_fc : ∀ (S : Set B) (hS : S = {⟨0, h0B⟩}) (hcomp : IsCompact S)
        (hsub : fB ⁻¹' {0} ⊆ S),
        TauCeti.localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) fB hsub 2
          (oB.fundamentalClassOn Complex.finrank_real_complex hcomp) =
        TauCeti.localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) fB
          (fun w hw ↦ hψ_pre (hsUz hw)) 2 (oB ⟨0, h0B⟩).val := by
      rintro S rfl hcomp hsub
      rw [TauCeti.HomologicalOrientation.fundamentalClassOn_singleton]
    exact heq_fc (fB ⁻¹' {0}) hfB_pre (hfB_pre.symm ▸ isCompact_singleton) (subset_refl _)
  exact hdeg_fB.symm.trans (hdeg_hom.trans hdeg_exc)

private theorem localDegree_const_mul_pow (c : ℂ) (hc : c ≠ 0) (k : ℕ) (hk : 1 ≤ k) :
    (TauCeti.complexHomologicalOrientation ℂ).localDegree
      (TauCeti.complexHomologicalOrientation ℂ) Complex.finrank_real_complex
      ⟨fun w ↦ c * w ^ k, by fun_prop⟩ 0 = (k : ℤ) := by
  let oℂ := TauCeti.complexHomologicalOrientation ℂ
  let γ : I → ℂ := fun t ↦
    (((1 - (t : ℝ)) * ‖c‖ + (t : ℝ) : ℝ) : ℂ) *
      Complex.exp (Complex.I * (((1 - (t : ℝ)) * c.arg : ℝ) : ℂ))
  have hγ_ne : ∀ t : I, γ t ≠ 0 := fun t ↦ by
    refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
    have hpos : 0 < (1 - (t : ℝ)) * ‖c‖ + (t : ℝ) := by
      rcases t.2.1.eq_or_lt with ht | ht
      · rw [← ht]; simp [norm_pos_iff.2 hc]
      · nlinarith [t.2.2, norm_nonneg c]
    exact Complex.ofReal_ne_zero.2 hpos.ne'
  let H : ContinuousMap.Homotopy ⟨fun w : ℂ ↦ c * w ^ k, by fun_prop⟩
      ⟨fun w : ℂ ↦ w ^ k, by fun_prop⟩ :=
    { toFun p := γ p.1 * p.2 ^ k
      continuous_toFun := by
        have hγc : Continuous γ := by
          dsimp [γ]
          fun_prop
        exact (hγc.comp continuous_fst).mul (continuous_snd.pow k)
      map_zero_left w := by
        change γ 0 * w ^ k = c * w ^ k
        simp only [γ, Set.Icc.coe_zero, sub_zero, one_mul, add_zero]
        rw [mul_comm Complex.I, Complex.norm_mul_exp_arg_mul_I]
      map_one_left w := by
        change γ 1 * w ^ k = w ^ k
        simp [γ] }
  have hHpre : H ⁻¹' {0} = (univ : Set I) ×ˢ ({0} : Set ℂ) := by
    ext ⟨t, w⟩
    change γ t * w ^ k = 0 ↔ t ∈ univ ∧ w = 0
    simp [mul_eq_zero, pow_eq_zero_iff (by omega : k ≠ 0), hγ_ne t]
  have hHcomp : IsCompact (H ⁻¹' {0}) := hHpre ▸ isCompact_univ.prod isCompact_singleton
  exact (oℂ.localDegree_eq_of_homotopy_of_isCompact oℂ Complex.finrank_real_complex
    Complex.finrank_real_complex H hHcomp).trans (oℂ.localDegree_pow k)

private theorem localDegree_const_mul_conj_pow (c : ℂ) (hc : c ≠ 0) (k : ℕ) (hk : 1 ≤ k) :
    (TauCeti.complexHomologicalOrientation ℂ).localDegree
      (TauCeti.complexHomologicalOrientation ℂ) Complex.finrank_real_complex
      ⟨fun w ↦ c * conj (w ^ k), by fun_prop⟩ 0 = -(k : ℤ) := by
  let oℂ := TauCeti.complexHomologicalOrientation ℂ
  let γ : I → ℂ := fun t ↦
    (((1 - (t : ℝ)) * ‖c‖ + (t : ℝ) : ℝ) : ℂ) *
      Complex.exp (Complex.I * (((1 - (t : ℝ)) * c.arg : ℝ) : ℂ))
  have hγ_ne : ∀ t : I, γ t ≠ 0 := fun t ↦ by
    refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
    have hpos : 0 < (1 - (t : ℝ)) * ‖c‖ + (t : ℝ) := by
      rcases t.2.1.eq_or_lt with ht | ht
      · rw [← ht]; simp [norm_pos_iff.2 hc]
      · nlinarith [t.2.2, norm_nonneg c]
    exact Complex.ofReal_ne_zero.2 hpos.ne'
  let H : ContinuousMap.Homotopy ⟨fun w : ℂ ↦ c * conj (w ^ k), by fun_prop⟩
      ⟨fun w : ℂ ↦ conj (w ^ k), by fun_prop⟩ :=
    { toFun p := γ p.1 * conj (p.2 ^ k)
      continuous_toFun := by
        have hγc : Continuous γ := by
          dsimp [γ]
          fun_prop
        exact (hγc.comp continuous_fst).mul (Complex.continuous_conj.comp (continuous_snd.pow k))
      map_zero_left w := by
        change γ 0 * conj (w ^ k) = c * conj (w ^ k)
        simp only [γ, Set.Icc.coe_zero, sub_zero, one_mul, add_zero]
        rw [mul_comm Complex.I, Complex.norm_mul_exp_arg_mul_I]
      map_one_left w := by
        change γ 1 * conj (w ^ k) = conj (w ^ k)
        simp [γ] }
  have hHpre : H ⁻¹' {0} = (univ : Set I) ×ˢ ({0} : Set ℂ) := by
    ext ⟨t, w⟩
    change γ t * conj (w ^ k) = 0 ↔ t ∈ univ ∧ w = 0
    simp [mul_eq_zero, map_eq_zero, pow_eq_zero_iff (by omega : k ≠ 0), hγ_ne t]
  have hHcomp : IsCompact (H ⁻¹' {0}) := hHpre ▸ isCompact_univ.prod isCompact_singleton
  exact (oℂ.localDegree_eq_of_homotopy_of_isCompact oℂ Complex.finrank_real_complex
    Complex.finrank_real_complex H hHcomp).trans (oℂ.localDegree_conj_pow k)

/-- **Holomorphic zero of order `k` (`k ≥ 1`)**: if `‖α.repr φ (φ.symm (φ z + w)) - c * w ^ k‖ <
‖c * w ^ k‖` on a punctured ball `0 < ‖w‖ < r` with `c ≠ 0`, then `α.localIndex z = k`. -/
theorem localIndex_eq_pow_of_lt_norm (α : ContinuousOneForm M) (φ : HolChart M) {z : M}
    (hz : z ∈ φ.1.source) {r : ℝ} (hr : 0 < r) (hball : ball (φ.1 z) r ⊆ φ.1.target)
    {c : ℂ} (hc : c ≠ 0) {k : ℕ} (hk : 1 ≤ k)
    (hbound : ∀ w : ℂ, 0 < ‖w‖ → ‖w‖ < r →
      ‖α.repr φ (φ.1.symm (φ.1 z + w)) - c * w ^ k‖ < ‖c * w ^ k‖) :
    α.localIndex z = (k : ℤ) :=
  (α.localIndex_eq_localDegree_of_lt_norm φ hz hr hball ⟨fun w ↦ c * w ^ k, by fun_prop⟩
    (by simp [zero_pow (by omega : k ≠ 0)])
    (fun w hw ↦ mul_ne_zero hc (pow_ne_zero k hw)) hbound).trans
    (localDegree_const_mul_pow c hc k hk)

/-- **Anti-holomorphic zero of order `k` (`k ≥ 1`)**: if
`‖α.repr φ (φ.symm (φ z + w)) - c * conj (w ^ k)‖ < ‖c * conj (w ^ k)‖` on a punctured ball
`0 < ‖w‖ < r` with `c ≠ 0`, then `α.localIndex z = -k`. -/
theorem localIndex_eq_neg_pow_of_lt_norm (α : ContinuousOneForm M) (φ : HolChart M) {z : M}
    (hz : z ∈ φ.1.source) {r : ℝ} (hr : 0 < r) (hball : ball (φ.1 z) r ⊆ φ.1.target)
    {c : ℂ} (hc : c ≠ 0) {k : ℕ} (hk : 1 ≤ k)
    (hbound : ∀ w : ℂ, 0 < ‖w‖ → ‖w‖ < r →
      ‖α.repr φ (φ.1.symm (φ.1 z + w)) - c * conj (w ^ k)‖ < ‖c * conj (w ^ k)‖) :
    α.localIndex z = -(k : ℤ) :=
  (α.localIndex_eq_localDegree_of_lt_norm φ hz hr hball ⟨fun w ↦ c * conj (w ^ k), by fun_prop⟩
    (by simp [zero_pow (by omega : k ≠ 0)])
    (fun w hw ↦ mul_ne_zero hc (map_ne_zero _ |>.2 (pow_ne_zero k hw))) hbound).trans
    (localDegree_const_mul_conj_pow c hc k hk)

end LocalIndex

end ContinuousOneForm

end CotangentBundle

end PaperLib.AlgebraicGeometry.Real.KleinSchuh

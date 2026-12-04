module

public import PaperLib.AlgebraicGeometry.Cohomology.KollarBundleLaplacian
public import PaperLib.AlgebraicGeometry.Cohomology.KollarChartLaplacian

import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Positivity
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity

/-!
# Global Chart Bridge, Extension by Zero, and Coordinate L² Integration

Connects the local coordinate expression of the twisted Dolbeault Laplacian
(`KollarChartLaplacian`) to global bundle-valued `(p, q)`-forms on a compact Hausdorff Kähler
manifold `(M, σ)` with Hermitian holomorphic line bundle `(L, h)`:

1. Smooth scalar multiplication `smulBundleForm` of global bundle forms and monotonicity of
   Kähler volume integrals (`integralTopForm_vol_le_of_le`).
2. Holomorphic trivializing charts `BundleChart h hσ`, pulling back global bundle forms to
   coordinate space (`chartForm`, `chartCoord`) and intertwining `∂̄_L`, `∂̄_L^*`, and `Δ_{∂̄_L}`
   with their chart-local counterparts and with `secondOrderDiffOp`.
3. Extension by zero `extendFromChart` from compactly supported chart forms back to global bundle
   forms, support locality of `∂̄_L`, `∂̄_L^*`, `Δ_{∂̄_L}`, and exact coordinate `L²` integration
   formulas (`bundleL2Inner_eq_integral_of_zero_outside`, `bundleL2Inner_extendFromChart_left`,
   `bundleL2Inner_extendFromChart_right`).
-/

@[expose] public section

noncomputable section

open Bundle TopologicalSpace Topology MeasureTheory Filter Set TauCeti
open TauCeti.SmoothAlmostComplexStructure
open scoped Bundle ContDiff Manifold TauCeti.ComplexManifold ComplexConjugate
  RealInnerProductSpace SchwartzMap BesselPotentialSpace

namespace AlgebraicGeometry.Kollar

local instance instFiniteDimensionalRealFinComplexGE (d : ℕ) :
    FiniteDimensional ℝ (Fin d → ℂ) := FiniteDimensional.trans ℝ ℂ (Fin d → ℂ)

local instance (priority := high) instIsManifoldRealInfOfComplexGE {d : ℕ} {N : Type*}
    [TopologicalSpace N] [ChartedSpace (Fin d → ℂ) N] [IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ N] :
    IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ N := IsManifold.restrictScalars ℝ ‹_›

local instance (priority := high) instIsManifoldRealTwoOfComplexGE {d : ℕ} {N : Type*}
    [TopologicalSpace N] [ChartedSpace (Fin d → ℂ) N] [IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ N] :
    IsManifold 𝓘(ℝ, Fin d → ℂ) 2 N := IsManifold.of_le (n := ∞) (by simp)

local instance (priority := high) instIsManifoldRealOneOfComplexGE {d : ℕ} {N : Type*}
    [TopologicalSpace N] [ChartedSpace (Fin d → ℂ) N] [IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ N] :
    IsManifold 𝓘(ℝ, Fin d → ℂ) 1 N := IsManifold.of_le (n := ∞) (by simp)

/-! ### 1. Smooth scalar multiplication of global bundle forms -/

section SmulBundleForm

variable {d : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ M] {L : HolomorphicLineBundle (Fin d → ℂ) M}

/-- Pointwise multiplication of a global smooth `L`-valued `(p, q)`-form by a smooth complex
function `g : M → ℂ`. -/
def smulBundleForm {p q : ℕ} (g : M → ℂ) (hg : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ g)
    (α : BundleDolbeaultForm L ⊤ p q) : BundleDolbeaultForm L ⊤ p q :=
  ⟨fun i ↦ smulSmoothTypeForm (fun y : (⊤ ⊓ L.cover i : Opens M) ↦ g y.1)
      (hg.comp contMDiff_subtype_val) (α.localForm i),
   fun i j x hxW hi hj v ↦ by
    rw [smulSmoothTypeForm_apply, smulSmoothTypeForm_apply, α.compat i j x hxW hi hj v]; ring⟩

/-- Pointwise evaluation of `smulBundleForm`. -/
@[simp] theorem smulBundleForm_apply {p q : ℕ} (g : M → ℂ)
    (hg : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ g) (α : BundleDolbeaultForm L ⊤ p q)
    (i : L.ι) (x : (⊤ ⊓ L.cover i : Opens M)) (v : Fin (p + q) → Fin d → ℂ) :
    ((smulBundleForm g hg α).localForm i).1.1 x v = g x.1 * (α.localForm i).1.1 x v :=
  smulSmoothTypeForm_apply (fun y : (⊤ ⊓ L.cover i : Opens M) ↦ g y.1)
    (hg.comp contMDiff_subtype_val) (α.localForm i) x v

/-- `smulBundleForm` is additive in the form argument. -/
theorem smulBundleForm_add_right {p q : ℕ} (g : M → ℂ)
    (hg : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ g) (α β : BundleDolbeaultForm L ⊤ p q) :
    smulBundleForm g hg (α + β) = smulBundleForm g hg α + smulBundleForm g hg β := by
  ext i x v; rw [smulBundleForm_apply]
  change g x.1 * ((α.localForm i).1.1 x v + (β.localForm i).1.1 x v) =
    ((smulBundleForm g hg α).localForm i).1.1 x v + ((smulBundleForm g hg β).localForm i).1.1 x v
  rw [smulBundleForm_apply, smulBundleForm_apply, mul_add]

/-- `smulBundleForm` commutes with complex scalar multiplication. -/
theorem smulBundleForm_smul_right {p q : ℕ} (g : M → ℂ)
    (hg : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ g) (c : ℂ) (α : BundleDolbeaultForm L ⊤ p q) :
    smulBundleForm g hg (c • α) = c • smulBundleForm g hg α := by
  ext i x v; rw [smulBundleForm_apply]
  change g x.1 * (c * (α.localForm i).1.1 x v) =
    c * ((smulBundleForm g hg α).localForm i).1.1 x v
  rw [smulBundleForm_apply]; ring

/-- `smulBundleForm` is additive in the scalar function. -/
theorem smulBundleForm_add_left {p q : ℕ} {g₁ g₂ : M → ℂ}
    (hg₁ : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ g₁)
    (hg₂ : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ g₂) (α : BundleDolbeaultForm L ⊤ p q) :
    smulBundleForm (fun x ↦ g₁ x + g₂ x) (hg₁.add hg₂) α =
      smulBundleForm g₁ hg₁ α + smulBundleForm g₂ hg₂ α := by
  ext i x v; rw [smulBundleForm_apply]
  change (g₁ x.1 + g₂ x.1) * (α.localForm i).1.1 x v =
    ((smulBundleForm g₁ hg₁ α).localForm i).1.1 x v +
      ((smulBundleForm g₂ hg₂ α).localForm i).1.1 x v
  rw [smulBundleForm_apply, smulBundleForm_apply, add_mul]

/-- `smulBundleForm` by constant `1` is the identity. -/
theorem smulBundleForm_one_left {p q : ℕ} (α : BundleDolbeaultForm L ⊤ p q) :
    smulBundleForm (fun _ : M ↦ (1 : ℂ)) contMDiff_const α = α := by
  ext i x v; rw [smulBundleForm_apply, one_mul]

/-- `smulBundleForm` respects pointwise equality of scalar functions. -/
theorem smulBundleForm_congr_left {p q : ℕ} {g₁ g₂ : M → ℂ}
    (hg₁ : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ g₁)
    (hg₂ : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ g₂) (heq : ∀ x, g₁ x = g₂ x)
    (α : BundleDolbeaultForm L ⊤ p q) :
    smulBundleForm g₁ hg₁ α = smulBundleForm g₂ hg₂ α := by
  ext i x v; rw [smulBundleForm_apply, smulBundleForm_apply, heq]

/-- Pointwise Hermitian inner product with `smulBundleForm` on the left. -/
theorem bundlePointwiseInner_smulBundleForm_left (h : HermitianLineMetric L)
    {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M} (hσ : σ.IsKahler (Fin d → ℂ)) {p q : ℕ}
    (g : M → ℂ) (hg : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ g)
    (α β : BundleDolbeaultForm L ⊤ p q) (x : M) :
    bundlePointwiseInner h hσ (smulBundleForm g hg α) β x =
      conj (g x) * bundlePointwiseInner h hσ α β x := by
  obtain ⟨i, hi⟩ := L.exists_mem_cover x
  rw [bundlePointwiseInner_eq_of_mem h hσ _ β hi, bundlePointwiseInner_eq_of_mem h hσ α β hi]
  have hpt : ((smulBundleForm g hg α).localForm i).1.1 ⟨x, trivial, hi⟩ =
      (g x • (α.localForm i).1).1 ⟨x, trivial, hi⟩ :=
    ContinuousAlternatingMap.ext fun v ↦ smulBundleForm_apply g hg α i ⟨x, trivial, hi⟩ v
  rw [kahlerPointwiseInner_congr_left _ hpt, kahlerPointwiseInner_smul_left, mul_left_comm]

/-- Pointwise Hermitian inner product with `smulBundleForm` on the right. -/
theorem bundlePointwiseInner_smulBundleForm_right (h : HermitianLineMetric L)
    {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M} (hσ : σ.IsKahler (Fin d → ℂ)) {p q : ℕ}
    (g : M → ℂ) (hg : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ g)
    (α β : BundleDolbeaultForm L ⊤ p q) (x : M) :
    bundlePointwiseInner h hσ α (smulBundleForm g hg β) x =
      g x * bundlePointwiseInner h hσ α β x := by
  rw [← bundlePointwiseInner_conj_symm, bundlePointwiseInner_smulBundleForm_left, map_mul,
    Complex.conj_conj, bundlePointwiseInner_conj_symm]

private lemma kahlerVolumeForm_apply_pos' {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) (x : M)
    (c : Module.Basis (Fin (2 * d)) ℝ (TangentSpace 𝓘(ℝ, Fin d → ℂ) x))
    (hc : c.orientation = (kahlerOrientation (d := d) (M := M)).orientationAt x) :
    0 < (kahlerVolumeForm hσ).1 x c := by
  let xg := WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric x
  let _ := (kahlerWithMetricOrientation hσ).fact_finrank_tangentSpace xg
  let cg : Module.Basis (Fin (2 * d)) ℝ (TangentSpace 𝓘(ℝ, Fin d → ℂ) xg) := c
  have hcg : cg.orientation = (kahlerWithMetricOrientation hσ).orientationAt xg :=
    hc.trans (orientationAt_kahlerWithMetricOrientation hσ xg).symm
  rw [kahlerVolumeForm_apply]
  change 0 < riemannianVolumeForm (kahlerWithMetricOrientation hσ) xg cg
  rw [riemannianVolumeForm_apply]
  exact _root_.Orientation.volumeForm_apply_pos_iff.mpr hcg

/-- Monotonicity of `integralTopForm` against `kahlerVolumeForm` on compact `M`. -/
theorem integralTopForm_vol_le_of_le [CompactSpace M] [NeZero d]
    {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M} (hσ : σ.IsKahler (Fin d → ℂ)) {f g : M → ℝ}
    (hf : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ) ∞ f) (hg : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ) ∞ g)
    (hle : ∀ x, f x ≤ g x) :
    integralTopForm (kahlerOrientation (d := d) (M := M))
        (fun x ↦ f x • (kahlerVolumeForm hσ).1 x) ≤
      integralTopForm (kahlerOrientation (d := d) (M := M))
        (fun x ↦ g x • (kahlerVolumeForm hσ).1 x) := by
  have : NeZero (2 * d) := ⟨by have := NeZero.ne d; omega⟩
  have hdiff : (fun x ↦ (g x - f x) • (kahlerVolumeForm hσ).1 x) =
      (fun x ↦ g x • (kahlerVolumeForm hσ).1 x) +
        ((-1 : ℝ) • fun x ↦ f x • (kahlerVolumeForm hσ).1 x) := by
    funext x; ext v; simp [sub_eq_add_neg, add_mul]
  have hnn : 0 ≤ integralTopForm (kahlerOrientation (d := d) (M := M))
      (fun x ↦ (g x - f x) • (kahlerVolumeForm hσ).1 x) :=
    integralTopForm_nonneg (kahlerOrientation (d := d) (M := M)) fun x c hc ↦ by
      rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul]
      exact mul_nonneg (sub_nonneg.mpr (hle x)) (kahlerVolumeForm_apply_pos' hσ x c hc).le
  rw [hdiff, integralTopForm_add_of_compactSpace _
      (((kahlerVolumeForm hσ).isSmoothForm.fun_smul hg).of_le bot_le)
      ((((kahlerVolumeForm hσ).isSmoothForm.fun_smul hf).smul (-1)).of_le bot_le),
    integralTopForm_smul] at hnn
  linarith

end SmulBundleForm

/-! ### 2. Holomorphic trivializing charts `BundleChart` and pullback functoriality -/

section BundleChartSection

variable {d : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ M] {L : HolomorphicLineBundle (Fin d → ℂ) M}

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ M] in
private lemma bijective_mfderiv_opens_inclusion
    {U V : Opens M} (hUV : U ≤ V) (z : U) :
    Function.Bijective (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (Opens.inclusion hUV) z) := by
  have h1 := mfderiv_comp (I := 𝓘(ℝ, Fin d → ℂ)) (I' := 𝓘(ℝ, Fin d → ℂ)) (I'' := 𝓘(ℝ, Fin d → ℂ))
    z ((contMDiff_subtype_val (I := 𝓘(ℝ, Fin d → ℂ)) (n := ∞) (U := V)).mdifferentiableAt (by simp))
    ((contMDiff_inclusion (I := 𝓘(ℝ, Fin d → ℂ)) (n := ∞) hUV).mdifferentiableAt (by simp))
  rw [show Subtype.val ∘ Opens.inclusion hUV = Subtype.val from rfl,
    Manifold.mfderiv_subtype_val, Manifold.mfderiv_subtype_val] at h1
  have heq : (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (Opens.inclusion hUV) z :
      (Fin d → ℂ) → (Fin d → ℂ)) = id := funext fun v ↦ by
    have hv := congrArg (fun L ↦ L v) h1.symm
    change (Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin d → ℂ)) (Opens.inclusion hUV z))
        (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (Opens.inclusion hUV) z v) =
      (Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin d → ℂ)) z) v at hv
    simp only [Manifold.tangentSpaceOpenEquiv_apply] at hv
    exact hv
  change Function.Bijective (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (Opens.inclusion hUV) z :
    (Fin d → ℂ) → (Fin d → ℂ))
  rw [heq]; exact Function.bijective_id

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ M] in
private lemma contMDiff_weight_inv_complex
    (h : HermitianLineMetric L) (i : L.ι) :
    ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞
      (fun y : (⊤ ⊓ L.cover i : Opens M) ↦ (((h.weight i ⟨y.1, y.2.2⟩)⁻¹ : ℝ) : ℂ)) :=
  Complex.ofRealCLM.contMDiff.comp fun y ↦
    ((h.smooth_weight i).comp (contMDiff_inclusion (I := 𝓘(ℝ, Fin d → ℂ)) (n := ∞)
      (inf_le_right : ⊤ ⊓ L.cover i ≤ L.cover i)) y).inv₀ (h.weight_pos i ⟨y.1, y.2.2⟩).ne'

private lemma formCoordFun_of_notMem' {U_ℂ : Opens (Fin d → ℂ)} {k : ℕ}
    (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) U_ℂ ℂ k) {x : CoordinateSpace (2 * d)}
    (hx : x ∉ chartDom U_ℂ) : formCoordFun φ x = 0 := by
  classical exact dite_eq_right hx

/-- A holomorphic coordinate chart centered at a point `base : M` lying inside a trivializing
open `L.cover idx` of the Hermitian holomorphic line bundle `(L, h)`. -/
structure BundleChart (h : HermitianLineMetric L) {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) where
  /-- Base point of the holomorphic chart `chartAt (Fin d → ℂ) base`. -/
  base : M
  /-- Trivialization index of `L` containing `base`. -/
  idx : L.ι
  /-- Membership of `base` in `L.cover idx`. -/
  mem_cover : base ∈ L.cover idx

namespace BundleChart

variable {h : HermitianLineMetric L} {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
  {hσ : σ.IsKahler (Fin d → ℂ)} (C : BundleChart h hσ)

/-- The holomorphic chart `chartAt (Fin d → ℂ) C.base`. -/
abbrev chart : OpenPartialHomeomorph M (Fin d → ℂ) := chartAt (Fin d → ℂ) C.base

/-- Open domain in `M` on which both `C.chart` and `L.cover C.idx` are defined. -/
def dom : Opens M :=
  ⟨C.chart.source ∩ (L.cover C.idx : Set M), C.chart.open_source.inter (L.cover C.idx).isOpen⟩

/-- The base point belongs to `C.dom`. -/
theorem base_mem_W_M : C.base ∈ C.dom := ⟨mem_chart_source (Fin d → ℂ) C.base, C.mem_cover⟩

/-- Open image of `C.dom` inside `Fin d → ℂ`. -/
def cod : Opens (Fin d → ℂ) :=
  ⟨C.chart.target ∩ C.chart.symm ⁻¹' (L.cover C.idx : Set M),
    C.chart.continuousOn_symm.isOpen_inter_preimage C.chart.open_target (L.cover C.idx).isOpen⟩

/-- Real Euclidean coordinate of `C.base` in `chartDom C.cod`. -/
def coordBase : CoordinateSpace (2 * d) := (coordToComplex d).symm (C.chart C.base)

/-- `C.coordBase` lies in `chartDom C.cod`. -/
theorem coordBase_mem : C.coordBase ∈ chartDom C.cod := by
  change coordToComplex d ((coordToComplex d).symm (C.chart C.base)) ∈ (C.cod : Set (Fin d → ℂ))
  rw [(coordToComplex d).apply_symm_apply]
  exact ⟨C.chart.map_source (mem_chart_source (Fin d → ℂ) C.base), by
    rw [Set.mem_preimage, C.chart.left_inv (mem_chart_source (Fin d → ℂ) C.base)]
    exact C.mem_cover⟩

/-- Inclusion `C.dom ≤ ⊤ ⊓ L.cover C.idx`. -/
theorem W_M_le_top_inf : C.dom ≤ ⊤ ⊓ L.cover C.idx := fun _ hz ↦ ⟨trivial, hz.2⟩

/-- Inverse chart embedding `C.cod → C.dom`. -/
def toW (y : C.cod) : C.dom := ⟨C.chart.symm y.1, C.chart.map_target y.2.1, y.2.2⟩

/-- Inverse chart embedding `C.cod → ⊤ ⊓ L.cover C.idx`. -/
def toOpen (y : C.cod) : (⊤ ⊓ L.cover C.idx : Opens M) := ⟨C.chart.symm y.1, trivial, y.2.2⟩

/-- Inverse chart map `C.cod → M`. -/
def toM (y : C.cod) : M := C.chart.symm y.1

/-- Forward chart map `C.dom → C.cod`. -/
def fromW (z : C.dom) : C.cod :=
  ⟨C.chart z.1, C.chart.map_source z.2.1, by
    rw [Set.mem_preimage, C.chart.left_inv z.2.1]; exact z.2.2⟩

/-- `C.fromW (C.toW y) = y`. -/
@[simp] theorem fromW_toW (y : C.cod) : C.fromW (C.toW y) = y :=
  Subtype.ext (C.chart.right_inv y.2.1)

/-- `C.toW (C.fromW z) = z`. -/
@[simp] theorem toW_fromW (z : C.dom) : C.toW (C.fromW z) = z :=
  Subtype.ext (C.chart.left_inv z.2.1)

/-- `C.toM` is a holomorphic local diffeomorphism. -/
theorem isLocalDiffeomorph_toM : IsLocalDiffeomorph 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ∞ C.toM := by
  intro y
  have h1 := C.chart.isLocalDiffeomorphAt_symm_of_mem_maximalAtlas
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, Fin d → ℂ)) (n := ∞) C.base) y.2.1
  have h2 : IsLocalDiffeomorphAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ∞ (Subtype.val : C.cod → Fin d → ℂ)
      y :=
    isLocalDiffeomorphAt_of_mfderiv_eq
      (contMDiff_subtype_val (I := 𝓘(ℂ, Fin d → ℂ)) (U := C.cod)).contMDiffOn
      isOpen_univ (Set.mem_univ y)
      ((ModelWithCorners.isInteriorPoint_iff (I := 𝓘(ℂ, Fin d → ℂ))).mpr (by
        rw [(isOpen_extChartAt_target y).interior_eq]; exact mem_extChartAt_target y))
      (by simp) (e := Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℂ, Fin d → ℂ)) y)
      (Manifold.mfderiv_subtype_val (I := 𝓘(ℂ, Fin d → ℂ)) (U := C.cod) y).symm
  exact h2.comp (hg := h1)

/-- `C.toM` is `C^∞` as a real manifold map. -/
theorem contMDiff_toM_real : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ C.toM := by
  simpa only [modelWithCornersSelf_restrictScalars] using
    C.isLocalDiffeomorph_toM.contMDiff.restrictScalars ℝ

/-- `C.toW` is holomorphic. -/
theorem contMDiff_toW_complex : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ∞ C.toW := by
  rw [← ContMDiff.subtypeVal_comp_iff]; exact C.isLocalDiffeomorph_toM.contMDiff

/-- `C.toW` is smooth as a real manifold map. -/
theorem contMDiff_toW_real : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ C.toW := by
  simpa only [modelWithCornersSelf_restrictScalars] using C.contMDiff_toW_complex.restrictScalars ℝ

/-- `C.toOpen` is holomorphic. -/
theorem contMDiff_toOpen_complex : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ∞ C.toOpen := by
  rw [← ContMDiff.subtypeVal_comp_iff]; exact C.isLocalDiffeomorph_toM.contMDiff

/-- `C.toOpen` is smooth as a real manifold map. -/
theorem contMDiff_toOpen_real : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ C.toOpen := by
  simpa only [modelWithCornersSelf_restrictScalars] using
    C.contMDiff_toOpen_complex.restrictScalars ℝ

/-- `C.fromW` is holomorphic. -/
theorem contMDiff_fromW_complex : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ∞ C.fromW := by
  rw [← ContMDiff.subtypeVal_comp_iff]; intro z
  have h1 : ContMDiffAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ∞ C.chart z.1 :=
    (contMDiffOn_chart (I := 𝓘(ℂ, Fin d → ℂ)) (n := ∞) (x := C.base)).contMDiffAt
      (C.chart.open_source.mem_nhds z.2.1)
  exact h1.comp z (contMDiff_subtype_val (I := 𝓘(ℂ, Fin d → ℂ)) (U := C.dom) z)

/-- `C.fromW` is smooth as a real manifold map. -/
theorem contMDiff_fromW_real : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ C.fromW := by
  simpa only [modelWithCornersSelf_restrictScalars] using
    C.contMDiff_fromW_complex.restrictScalars ℝ

/-- `mfderiv C.toW y` is bijective at every `y : C.cod`. -/
theorem bijective_mfderiv_toW (y : C.cod) :
    Function.Bijective (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) C.toW y) := by
  have h1 := mfderiv_comp (I := 𝓘(ℝ, Fin d → ℂ)) (I' := 𝓘(ℝ, Fin d → ℂ)) (I'' := 𝓘(ℝ, Fin d → ℂ))
    y (C.contMDiff_fromW_real.mdifferentiableAt (by simp))
    (C.contMDiff_toW_real.mdifferentiableAt (by simp))
  have h2 := mfderiv_comp (I := 𝓘(ℝ, Fin d → ℂ)) (I' := 𝓘(ℝ, Fin d → ℂ)) (I'' := 𝓘(ℝ, Fin d → ℂ))
    (C.toW y) (C.contMDiff_toW_real.mdifferentiableAt (by simp))
    (C.contMDiff_fromW_real.mdifferentiableAt (by simp))
  rw [show C.fromW ∘ C.toW = id from funext C.fromW_toW, mfderiv_id] at h1
  rw [show C.toW ∘ C.fromW = id from funext C.toW_fromW, mfderiv_id, C.fromW_toW] at h2
  refine ⟨fun u₁ u₂ hu ↦ ?_,
    fun v ↦ ⟨mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) C.fromW (C.toW y) v, ?_⟩⟩
  · have hL := congrArg (fun L ↦ L u₁) h1.symm
    have hR := congrArg (fun L ↦ L u₂) h1.symm
    change mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) C.fromW (C.toW y)
        (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) C.toW y u₁) = u₁ at hL
    change mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) C.fromW (C.toW y)
        (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) C.toW y u₂) = u₂ at hR
    exact hL.symm.trans ((congrArg _ hu).trans hR)
  · exact congrArg (fun L ↦ L v) h2.symm

/-- `mfderiv C.toOpen y` is bijective at every `y : C.cod`. -/
theorem bijective_mfderiv_toOpen (y : C.cod) :
    Function.Bijective (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) C.toOpen y) := by
  have hc := mfderiv_comp (I := 𝓘(ℝ, Fin d → ℂ)) (I' := 𝓘(ℝ, Fin d → ℂ)) (I'' := 𝓘(ℝ, Fin d → ℂ))
    y ((contMDiff_inclusion (I := 𝓘(ℝ, Fin d → ℂ)) (n := ∞) C.W_M_le_top_inf).mdifferentiableAt
      (by simp))
    (C.contMDiff_toW_real.mdifferentiableAt (by simp))
  rw [show Opens.inclusion C.W_M_le_top_inf ∘ C.toW = C.toOpen from rfl] at hc
  rw [hc]
  exact (bijective_mfderiv_opens_inclusion C.W_M_le_top_inf (C.toW y)).comp
    (C.bijective_mfderiv_toW y)

/-- `mfderiv C.toM y` is bijective at every `y : C.cod`. -/
theorem bijective_mfderiv_toM (y : C.cod) :
    Function.Bijective (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) C.toM y) := by
  have hc := mfderiv_comp (I := 𝓘(ℝ, Fin d → ℂ)) (I' := 𝓘(ℝ, Fin d → ℂ)) (I'' := 𝓘(ℝ, Fin d → ℂ))
    y ((contMDiff_subtype_val (I := 𝓘(ℝ, Fin d → ℂ)) (n := ∞)
      (U := (⊤ ⊓ L.cover C.idx : Opens M))).mdifferentiableAt (by simp))
    (C.contMDiff_toOpen_real.mdifferentiableAt (by simp))
  rw [show Subtype.val ∘ C.toOpen = C.toM from rfl, Manifold.mfderiv_subtype_val] at hc
  rw [hc]
  exact (Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin d → ℂ)) (C.toOpen y)).bijective.comp
    (C.bijective_mfderiv_toOpen y)

/-- Pulled-back Kähler form on `C.cod`. -/
def sig : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) C.cod :=
  SmoothForm.mpullback C.toM C.contMDiff_toM_real σ

/-- `C.sig` equals the pullback of the restricted Kähler form on `⊤ ⊓ L.cover C.idx`. -/
theorem σ_U_eq_mpullback_toOpen :
    C.sig = SmoothForm.mpullback C.toOpen C.contMDiff_toOpen_real
      (SmoothForm.mpullback Subtype.val contMDiff_subtype_val σ) := by
  have h := SmoothForm.mpullback_comp (F := ℝ) (f := C.toOpen) (hf := C.contMDiff_toOpen_real)
    (g := (Subtype.val : (⊤ ⊓ L.cover C.idx : Opens M) → M))
    (hg := contMDiff_subtype_val (I := 𝓘(ℝ, Fin d → ℂ)) (n := ∞)) (k := 2)
  exact congrArg (fun T ↦ T σ) h

/-- `C.sig` is a Kähler form on `C.cod`. -/
theorem hσ_U : C.sig.IsKahler (Fin d → ℂ) :=
  hσ.mpullback_of_isLocalDiffeomorph C.isLocalDiffeomorph_toM

/-- Pulled-back positive Hermitian weight `w_U : C.cod → ℝ`. -/
def wtU (y : C.cod) : ℝ := h.weight C.idx ⟨C.chart.symm y.1, y.2.2⟩

/-- Smoothness of `C.wtU`. -/
theorem hw_sm : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ) ∞ C.wtU := by
  let g : C.cod → L.cover C.idx := fun y ↦ ⟨C.chart.symm y.1, y.2.2⟩
  have hg : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ g :=
    (ContMDiff.subtypeVal_comp_iff (L.cover C.idx) g).mp C.contMDiff_toM_real
  exact (h.smooth_weight C.idx).comp hg

/-- Strict positivity of `C.wtU`. -/
theorem hw_pos (y : C.cod) : 0 < C.wtU y := h.weight_pos C.idx ⟨C.chart.symm y.1, y.2.2⟩

/-- Pullback of a global smooth `L`-valued `(p, q)`-form to `C.cod`. -/
def chartForm {p q : ℕ} (α : BundleDolbeaultForm L ⊤ p q) :
    SmoothForm 𝓘(ℝ, Fin d → ℂ) C.cod ℂ (p + q) :=
  SmoothForm.mpullback C.toOpen C.contMDiff_toOpen_real (α.localForm C.idx).1

/-- `C.chartForm α` has bidegree `(p, q)` on `C.cod`. -/
theorem chartForm_isOfType {p q : ℕ} (α : BundleDolbeaultForm L ⊤ p q) :
    (C.chartForm α).IsOfType (ofComplexManifold (Fin d → ℂ) C.cod) p q := by
  have hJ := isPseudoholomorphic_ofComplexManifold_iff.mpr
    (C.contMDiff_toOpen_complex.mdifferentiable (by simp))
  exact (((ofComplexManifold (Fin d → ℂ) _).mem_typeForms p q _).mp (α.localForm C.idx).2).mpullback
    C.contMDiff_toOpen_real hJ

/-- Real-coordinate `(p, q)`-form function `CoordinateSpace (2 * d) → TypeFormFiber d p q`
representing a global bundle form `α` in chart `C`. -/
def chartCoord {p q : ℕ} (α : BundleDolbeaultForm L ⊤ p q) (x : CoordinateSpace (2 * d)) :
    TypeFormFiber d p q :=
  typeFormProj d p q (formCoordFun (C.chartForm α) x)

/-- `C.chartCoord α` is `C^∞` on `chartDom C.cod`. -/
theorem contDiffOn_chartCoord {p q : ℕ} (α : BundleDolbeaultForm L ⊤ p q) :
    ContDiffOn ℝ ∞ (C.chartCoord α) (chartDom C.cod) :=
  (typeFormProj d p q).contDiff.comp_contDiffOn (contDiffOn_formCoordFun (C.chartForm α))

/-- `C.chartCoord α` vanishes outside `chartDom C.cod`. -/
theorem chartCoord_of_notMem {p q : ℕ} (α : BundleDolbeaultForm L ⊤ p q)
    {x : CoordinateSpace (2 * d)} (hx : x ∉ chartDom C.cod) : C.chartCoord α x = 0 := by
  rw [chartCoord, formCoordFun_of_notMem' _ hx, map_zero]

/-- `typeFormIncl` applied to `C.chartCoord α x` recovers `formCoordFun (C.chartForm α) x`. -/
theorem typeFormIncl_chartCoord {p q : ℕ} (α : BundleDolbeaultForm L ⊤ p q)
    (x : CoordinateSpace (2 * d)) :
    typeFormIncl d p q (C.chartCoord α x) = formCoordFun (C.chartForm α) x := by
  by_cases hx : x ∈ chartDom C.cod
  · rw [chartCoord, formCoordFun_of_mem _ hx]
    have ht := (C.chartForm_isOfType α).apply ⟨coordToComplex d x, hx⟩
    rw [toEndomorphism_ofComplexManifold] at ht
    exact typeFormIncl_typeFormProj ht
  · rw [C.chartCoord_of_notMem α hx, map_zero, formCoordFun_of_notMem' _ hx]

/-- `C.chartCoord` preserves zero. -/
@[simp] theorem chartCoord_zero {p q : ℕ} (x : CoordinateSpace (2 * d)) :
    C.chartCoord (0 : BundleDolbeaultForm L ⊤ p q) x = 0 := by
  by_cases hx : x ∈ chartDom C.cod
  · have h0 : formCoordFun (C.chartForm (0 : BundleDolbeaultForm L ⊤ p q)) x = 0 := by
      rw [formCoordFun_of_mem _ hx]
      exact ContinuousAlternatingMap.ext fun v ↦ by
        rw [chartForm, SmoothForm.coe_mpullback, mpullback_apply]; rfl
    rw [chartCoord, h0, map_zero]
  · exact C.chartCoord_of_notMem 0 hx

/-- `C.chartForm` is additive. -/
theorem chartForm_add {p q : ℕ} (α β : BundleDolbeaultForm L ⊤ p q) :
    C.chartForm (α + β) = C.chartForm α + C.chartForm β := by
  have hloc : ((α + β).localForm C.idx).1 = (α.localForm C.idx).1 + (β.localForm C.idx).1 := rfl
  rw [chartForm, hloc, map_add]; rfl

/-- `C.chartForm` preserves complex scalar multiplication. -/
theorem chartForm_smul {p q : ℕ} (c : ℂ) (α : BundleDolbeaultForm L ⊤ p q) :
    C.chartForm (c • α) = c • C.chartForm α := by
  ext y v
  change (C.chartForm (c • α)).1 y v = c * (C.chartForm α).1 y v
  rw [chartForm, chartForm, SmoothForm.coe_mpullback, SmoothForm.coe_mpullback, mpullback_apply,
    mpullback_apply]; rfl

/-- `C.chartCoord` is additive. -/
@[simp] theorem chartCoord_add {p q : ℕ} (α β : BundleDolbeaultForm L ⊤ p q)
    (x : CoordinateSpace (2 * d)) :
    C.chartCoord (α + β) x = C.chartCoord α x + C.chartCoord β x := by
  by_cases hx : x ∈ chartDom C.cod
  · have hpt : formCoordFun (C.chartForm (α + β)) x =
        formCoordFun (C.chartForm α) x + formCoordFun (C.chartForm β) x := by
      rw [C.chartForm_add, formCoordFun_of_mem _ hx, formCoordFun_of_mem _ hx,
        formCoordFun_of_mem _ hx]; rfl
    rw [chartCoord, chartCoord, chartCoord, hpt, map_add]
  · simp only [C.chartCoord_of_notMem _ hx, add_zero]

/-- `C.chartCoord` preserves complex scalar multiplication. -/
@[simp] theorem chartCoord_smul {p q : ℕ} (c : ℂ) (α : BundleDolbeaultForm L ⊤ p q)
    (x : CoordinateSpace (2 * d)) :
    C.chartCoord (c • α) x = c • C.chartCoord α x := by
  by_cases hx : x ∈ chartDom C.cod
  · have hpt : formCoordFun (C.chartForm (c • α)) x = c • formCoordFun (C.chartForm α) x := by
      rw [C.chartForm_smul, formCoordFun_of_mem _ hx, formCoordFun_of_mem _ hx]; rfl
    rw [chartCoord, chartCoord, hpt, typeFormProj_smul]
  · simp only [C.chartCoord_of_notMem _ hx, smul_zero]

/-- `C.chartCoord` of `smulBundleForm`. -/
theorem chartCoord_smulBundleForm {p q : ℕ} (g : M → ℂ)
    (hg : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ g) (α : BundleDolbeaultForm L ⊤ p q)
    {x : CoordinateSpace (2 * d)} (hx : x ∈ chartDom C.cod) :
    C.chartCoord (smulBundleForm g hg α) x =
      g (C.chart.symm (coordToComplex d x)) • C.chartCoord α x := by
  have hpt : formCoordFun (C.chartForm (smulBundleForm g hg α)) x =
      g (C.chart.symm (coordToComplex d x)) • formCoordFun (C.chartForm α) x := by
    rw [formCoordFun_of_mem _ hx, formCoordFun_of_mem _ hx]
    refine ContinuousAlternatingMap.ext fun v ↦ ?_
    let y : C.cod := ⟨coordToComplex d x, hx⟩
    let vT : Fin (p + q) → TangentSpace 𝓘(ℝ, Fin d → ℂ) y := v
    change (C.chartForm (smulBundleForm g hg α)).1 y vT =
      g (C.chart.symm (coordToComplex d x)) * (C.chartForm α).1 y vT
    rw [chartForm, chartForm, SmoothForm.coe_mpullback, SmoothForm.coe_mpullback,
      mpullback_apply, mpullback_apply]
    exact smulBundleForm_apply g hg α C.idx (C.toOpen y) _
  rw [chartCoord, chartCoord, hpt, typeFormProj_smul]

/-- `C.chartForm` intertwines `∂̄_L` with `delBar` on `C.cod`. -/
theorem chartForm_delBarBundle {p q : ℕ} (α : BundleDolbeaultForm L ⊤ p q) :
    C.chartForm (BundleDolbeaultForm.delBarBundle L ⊤ p q α) =
      (ofComplexManifold (Fin d → ℂ) C.cod).delBar (C.chartForm α) := by
  have hJ := isPseudoholomorphic_ofComplexManifold_iff.mpr
    (C.contMDiff_toOpen_complex.mdifferentiable (by simp))
  have hloc : ((BundleDolbeaultForm.delBarBundle L ⊤ p q α).localForm C.idx).1 =
      (ofComplexManifold (Fin d → ℂ) _).delBar (α.localForm C.idx).1 :=
    (congrArg Subtype.val (BundleDolbeaultForm.delBarBundle_localForm L ⊤ p q α C.idx)).trans
      (coe_delBarType _ p q _)
  rw [chartForm, hloc]
  exact (ofComplexManifold (Fin d → ℂ) C.cod).mpullback_delBar C.contMDiff_toOpen_real hJ
    (α.localForm C.idx).1

/-- `C.chartForm` intertwines `∂̄_L^*` with `localDelBarAdj` on `C.cod`. -/
theorem chartForm_delBarBundleAdj {p q : ℕ} (β : BundleDolbeaultForm L ⊤ p (q + 1)) :
    C.chartForm (delBarBundleAdj h hσ p q β) =
      localDelBarAdj C.hσ_U C.hw_sm C.hw_pos p q (C.chartForm β) := by
  by_cases hbd : p ≤ d ∧ q + 1 ≤ d
  · obtain ⟨hp, hq1⟩ := hbd
    let l := (d - (q + 1)) + (d - p)
    have hkl : (p + (q + 1)) + l = 2 * d := by omega
    have hlk : (l + 1) + (p + q) = 2 * d := by omega
    have hwM : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞
        (fun y : (⊤ ⊓ L.cover C.idx : Opens M) ↦ (h.weight C.idx ⟨y.1, y.2.2⟩ : ℂ)) :=
      Complex.ofRealCLM.contMDiff.comp
        ((h.smooth_weight C.idx).comp (contMDiff_inclusion (I := 𝓘(ℝ, Fin d → ℂ)) (n := ∞)
          inf_le_right))
    have hwinvM := contMDiff_weight_inv_complex h C.idx
    have hloc := delBarBundleAdj_localForm_coe h hσ hp hq1 (l := l) rfl β C.idx hwM hwinvM
    have hJ := isPseudoholomorphic_ofComplexManifold_iff.mpr
      (C.contMDiff_toOpen_complex.mdifferentiable (by simp))
    have hmp_smul : ∀ {k : ℕ} (g : (⊤ ⊓ L.cover C.idx : Opens M) → ℂ)
        (hg : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ g)
        (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) (⊤ ⊓ L.cover C.idx : Opens M) ℂ k),
        SmoothForm.mpullback C.toOpen C.contMDiff_toOpen_real (smulSmoothForm g hg φ) =
          smulSmoothForm (g ∘ C.toOpen) (hg.comp C.contMDiff_toOpen_real)
            (SmoothForm.mpullback C.toOpen C.contMDiff_toOpen_real φ) := fun g hg φ ↦ by
      ext y v; simp only [SmoothForm.coe_mpullback, mpullback_apply, smulSmoothForm_apply,
        Function.comp_apply]
    rw [chartForm, hloc]
    let innerForm := complexHodgeStar (isKahler_restrict (⊤ ⊓ L.cover C.idx) hσ) hlk
      (smulSmoothForm
        (fun y : (⊤ ⊓ L.cover C.idx : Opens M) ↦ (((h.weight C.idx ⟨y.1, y.2.2⟩)⁻¹ : ℝ) : ℂ))
        (contMDiff_weight_inv_complex h C.idx)
        ((ofComplexManifold (Fin d → ℂ) _).del
          (smulSmoothForm
            (fun y : (⊤ ⊓ L.cover C.idx : Opens M) ↦ (h.weight C.idx ⟨y.1, y.2.2⟩ : ℂ)) hwM
            (complexHodgeStar (isKahler_restrict (⊤ ⊓ L.cover C.idx) hσ) hkl
              (β.localForm C.idx).1))))
    have hneg : SmoothForm.mpullback C.toOpen C.contMDiff_toOpen_real (-innerForm) =
        -SmoothForm.mpullback C.toOpen C.contMDiff_toOpen_real innerForm :=
      LinearMap.map_neg (SmoothForm.mpullback C.toOpen C.contMDiff_toOpen_real) innerForm
    rw [hneg]; dsimp only [innerForm]
    rw [mpullback_complexHodgeStar C.contMDiff_toOpen_complex C.hσ_U
        (isKahler_restrict (⊤ ⊓ L.cover C.idx) hσ) C.σ_U_eq_mpullback_toOpen
        C.bijective_mfderiv_toOpen hlk,
      hmp_smul,
      (ofComplexManifold (Fin d → ℂ) C.cod).mpullback_del C.contMDiff_toOpen_real hJ,
      hmp_smul,
      mpullback_complexHodgeStar C.contMDiff_toOpen_complex C.hσ_U
        (isKahler_restrict (⊤ ⊓ L.cover C.idx) hσ) C.σ_U_eq_mpullback_toOpen
        C.bijective_mfderiv_toOpen hkl]
    have hbd' : p ≤ d ∧ q + 1 ≤ d := ⟨hp, hq1⟩
    have hrhs : localDelBarAdj C.hσ_U C.hw_sm C.hw_pos p q (C.chartForm β) =
        -complexHodgeStar C.hσ_U hlk
          (smulSmoothForm (fun y : C.cod ↦ ((C.wtU y : ℂ)⁻¹))
            (contMDiff_ofReal_invWeight C.hw_sm C.hw_pos)
            ((ofComplexManifold (Fin d → ℂ) C.cod).del
              (smulSmoothForm (fun y : C.cod ↦ (C.wtU y : ℂ))
                (contMDiff_ofReal_weight C.hw_sm)
                (complexHodgeStar C.hσ_U hkl (C.chartForm β))))) := by
      change (if h : p ≤ d ∧ q + 1 ≤ d then _ else (0 : _ →ₗ[ℂ] _)) (C.chartForm β) = _
      simp only [hbd']; rfl
    rw [hrhs]
    congr 1; apply congrArg (complexHodgeStar C.hσ_U hlk)
    ext y v
    rw [smulSmoothForm_apply, smulSmoothForm_apply, Function.comp_apply, Complex.ofReal_inv]
    rfl
  · have hgt : d < p ∨ d < q + 1 := by omega
    rw [delBarBundleAdj_eq_zero_of_lt h hσ hgt, localDelBarAdj_eq_zero_of_lt C.hσ_U C.hw_sm C.hw_pos
      hgt]
    ext y v; rw [chartForm, SmoothForm.coe_mpullback, mpullback_apply]; rfl

/-- `C.chartForm` intertwines `dolbeaultLaplacianBundle` with `localDolbeaultLaplacian`. -/
theorem chartForm_dolbeaultLaplacianBundle {p q : ℕ} (α : BundleDolbeaultForm L ⊤ p q) :
    C.chartForm (dolbeaultLaplacianBundle h hσ p q α) =
      localDolbeaultLaplacian C.hσ_U C.hw_sm C.hw_pos p q (C.chartForm α) := by
  cases q with
  | zero =>
    rw [dolbeaultLaplacianBundle_zero_apply, localDolbeaultLaplacian_zero_apply,
      C.chartForm_delBarBundleAdj, C.chartForm_delBarBundle]
  | succ q' =>
    have h1 : C.chartForm (BundleDolbeaultForm.delBarBundle L ⊤ p q'
        (delBarBundleAdj h hσ p q' α)) =
        (ofComplexManifold (Fin d → ℂ) C.cod).delBar
          (localDelBarAdj C.hσ_U C.hw_sm C.hw_pos p q' (C.chartForm α)) :=
      (C.chartForm_delBarBundle (delBarBundleAdj h hσ p q' α)).trans
        (congrArg ((ofComplexManifold (Fin d → ℂ) C.cod).delBar) (C.chartForm_delBarBundleAdj α))
    have h2 : C.chartForm (delBarBundleAdj h hσ p (q' + 1)
        (BundleDolbeaultForm.delBarBundle L ⊤ p (q' + 1) α)) =
        localDelBarAdj C.hσ_U C.hw_sm C.hw_pos p (q' + 1)
          ((ofComplexManifold (Fin d → ℂ) C.cod).delBar (C.chartForm α)) :=
      (C.chartForm_delBarBundleAdj (BundleDolbeaultForm.delBarBundle L ⊤ p (q' + 1) α)).trans
        (congrArg (localDelBarAdj C.hσ_U C.hw_sm C.hw_pos p (q' + 1)) (C.chartForm_delBarBundle α))
    refine (congrArg C.chartForm (dolbeaultLaplacianBundle_succ_apply h hσ p q' α)).trans ?_
    refine (C.chartForm_add _ _).trans ?_
    rw [h1, h2, localDolbeaultLaplacian_succ_apply]

/-- In chart coordinates on `chartDom C.cod`, `dolbeaultLaplacianBundle` equals the elliptic
`secondOrderDiffOp` from `KollarChartLaplacian`. -/
theorem chartCoord_dolbeaultLaplacianBundle {p q : ℕ} (α : BundleDolbeaultForm L ⊤ p q)
    {x : CoordinateSpace (2 * d)} (hx : x ∈ chartDom C.cod) :
    C.chartCoord (dolbeaultLaplacianBundle h hσ p q α) x =
      secondOrderDiffOp (laplacianPrincipal C.hσ_U) (laplacianFirstOp C.hσ_U C.wtU p q)
        (laplacianZeroOp C.hσ_U C.wtU p q) (C.chartCoord α) x := by
  rw [chartCoord, formCoordFun_of_mem _ hx, C.chartForm_dolbeaultLaplacianBundle]
  exact localDolbeaultLaplacian_eq_secondOrderDiffOp C.hσ_U C.hw_sm C.hw_pos p q (C.chartForm α)
    (C.chartForm_isOfType α) hx

/-- In chart coordinates on `chartDom C.cod`, `delBarBundle` acts as a first-order operator. -/
theorem chartCoord_delBarBundle {p q : ℕ} (α : BundleDolbeaultForm L ⊤ p q)
    {x : CoordinateSpace (2 * d)} (hx : x ∈ chartDom C.cod) :
    C.chartCoord (BundleDolbeaultForm.delBarBundle L ⊤ p q α) x =
      ∑ r : Fin (2 * d), delBarTypeDirOp d p q r
        (lineDeriv ℝ (C.chartCoord α) x (coordBasis r)) := by
  rw [chartCoord, C.chartForm_delBarBundle]
  exact typeFormProj_delBar_eq (C.chartForm α) (C.chartForm_isOfType α) hx

/-- In chart coordinates on `chartDom C.cod`, `delBarBundleAdj` acts as a first-order operator. -/
theorem chartCoord_delBarBundleAdj {p q : ℕ} (β : BundleDolbeaultForm L ⊤ p (q + 1))
    {x : CoordinateSpace (2 * d)} (hx : x ∈ chartDom C.cod) :
    C.chartCoord (delBarBundleAdj h hσ p q β) x =
      ∑ r : Fin (2 * d), localDelBarAdjDirOp C.hσ_U p q x r
          (lineDeriv ℝ (C.chartCoord β) x (coordBasis r)) +
        localDelBarAdjZeroOp C.hσ_U C.wtU p q x (C.chartCoord β x) := by
  rw [chartCoord, C.chartForm_delBarBundleAdj]
  exact typeFormProj_localDelBarAdj_eq C.hσ_U C.hw_sm C.hw_pos p q (C.chartForm β)
    (C.chartForm_isOfType β) hx

/-! ### 3. Extension by zero from a chart and coordinate `L²` integration -/

/-- Image in `M` of a subset `S ⊆ chartDom C.cod` under the chart inverse. -/
def chartImage (S : Set (CoordinateSpace (2 * d))) : Set M :=
  C.chart.symm '' ((coordToComplex d) '' S)

/-- If `K ⊆ chartDom C.cod` is compact, then `C.chartImage K` is compact and in `C.dom`. -/
theorem isCompact_and_subset_chartImage {K : Set (CoordinateSpace (2 * d))} (hK : IsCompact K)
    (hKU : K ⊆ chartDom C.cod) :
    IsCompact (C.chartImage K) ∧ C.chartImage K ⊆ (C.dom : Set M) := by
  have hKU' : (coordToComplex d) '' K ⊆ (C.cod : Set (Fin d → ℂ)) := by
    rintro _ ⟨x, hx, rfl⟩; exact hKU hx
  have hKc : IsCompact ((coordToComplex d) '' K) := hK.image (coordToComplex d).continuous
  refine ⟨hKc.image_of_continuousOn
      (C.chart.continuousOn_symm.mono (hKU'.trans Set.inter_subset_left)), ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have hyU : y ∈ C.cod := hKU' hy
  exact ⟨C.chart.map_target hyU.1, hyU.2⟩

/-- Lifting a coordinate function `ζ : CoordinateSpace (2 * d) → ℝ` by zero outside `C.dom`. -/
def liftFun (ζ : CoordinateSpace (2 * d) → ℝ) (z : M) : ℝ := by
  classical
  exact if z ∈ C.dom then ζ ((coordToComplex d).symm (C.chart z)) else 0

/-- Evaluation of `C.liftFun` at `z ∈ C.dom`. -/
@[simp] theorem liftFun_of_mem (ζ : CoordinateSpace (2 * d) → ℝ) {z : M} (hz : z ∈ C.dom) :
    C.liftFun ζ z = ζ ((coordToComplex d).symm (C.chart z)) := by
  classical simp only [liftFun, hz, ↓reduceIte]

/-- Evaluation of `C.liftFun` at `z ∉ C.dom`. -/
@[simp] theorem liftFun_of_notMem (ζ : CoordinateSpace (2 * d) → ℝ) {z : M} (hz : z ∉ C.dom) :
    C.liftFun ζ z = 0 := by
  classical simp only [liftFun, hz, ↓reduceIte]

/-- Evaluation of `C.liftFun` along `C.toM`. -/
@[simp] theorem liftFun_toM (ζ : CoordinateSpace (2 * d) → ℝ) {x : CoordinateSpace (2 * d)}
    (hx : x ∈ chartDom C.cod) : C.liftFun ζ (C.chart.symm (coordToComplex d x)) = ζ x := by
  have hm : C.chart.symm (coordToComplex d x) ∈ C.dom := ⟨C.chart.map_target hx.1, hx.2⟩
  rw [C.liftFun_of_mem ζ hm, C.chart.right_inv hx.1, (coordToComplex d).symm_apply_apply]

/-- `C.liftFun ζ` vanishes outside `C.chartImage (tsupport ζ)`. -/
theorem liftFun_eq_zero_of_notMem {ζ : CoordinateSpace (2 * d) → ℝ} {z : M}
    (hz : z ∉ C.chartImage (tsupport ζ)) : C.liftFun ζ z = 0 := by
  by_cases hW : z ∈ C.dom
  · rw [C.liftFun_of_mem ζ hW]
    refine image_eq_zero_of_notMem_tsupport fun hmem ↦ hz ?_
    refine ⟨C.chart z, ⟨(coordToComplex d).symm (C.chart z), hmem,
      (coordToComplex d).apply_symm_apply _⟩, C.chart.left_inv hW.1⟩
  · exact C.liftFun_of_notMem ζ hW

/-- Smoothness of `C.liftFun ζ` on `M` when `ζ` is smooth and compactly supported in
`chartDom C.cod`. -/
theorem contMDiff_liftFun [T2Space M] {ζ : CoordinateSpace (2 * d) → ℝ} (hζ_sm : ContDiff ℝ ∞ ζ)
    (hζ_comp : HasCompactSupport ζ) (hζ_sub : tsupport ζ ⊆ chartDom C.cod) :
    ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ) ∞ (C.liftFun ζ) := by
  obtain ⟨hK_comp, hK_sub⟩ := C.isCompact_and_subset_chartImage hζ_comp hζ_sub
  intro z
  by_cases hW : z ∈ C.dom
  · have hch : ContMDiffAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ C.chart z := by
      simpa only [modelWithCornersSelf_restrictScalars] using
        ((contMDiffOn_chart (I := 𝓘(ℂ, Fin d → ℂ)) (n := ∞) (x := C.base)).restrictScalars
          ℝ).contMDiffAt (C.chart.open_source.mem_nhds hW.1)
    have hsm : ContMDiffAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ) ∞
        (fun w ↦ ζ ((coordToComplex d).symm (C.chart w))) z :=
      (hζ_sm.comp (coordToComplex d).symm.contDiff).contMDiff.contMDiffAt.comp z hch
    refine hsm.congr_of_eventuallyEq ?_
    filter_upwards [C.dom.isOpen.mem_nhds hW] with w hw
    exact C.liftFun_of_mem ζ hw
  · refine contMDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [hK_comp.isClosed.isOpen_compl.mem_nhds (fun h ↦ hW (hK_sub h))] with w hw
    exact C.liftFun_eq_zero_of_notMem hw

/-- Extension by zero of a compactly supported smooth chart form `φ : CoordinateSpace (2 * d) →
TypeFormFiber d p q` (with `tsupport φ ⊆ chartDom C.cod`) to a global bundle form in
`BundleDolbeaultForm L ⊤ p q`. -/
def extendFromChart [T2Space M] {p q : ℕ} (φ : CoordinateSpace (2 * d) → TypeFormFiber d p q)
    (hφ_sm : ContDiff ℝ ∞ φ) (hφ_comp : HasCompactSupport φ)
    (hφ_sub : tsupport φ ⊆ chartDom C.cod) : BundleDolbeaultForm L ⊤ p q := by
  classical
  let φ_U : SmoothForm 𝓘(ℝ, Fin d → ℂ) C.cod ℂ (p + q) :=
    smoothFormOfContDiffOn C.cod
      (fun z ↦ typeFormIncl d p q (φ ((coordToComplex d).symm z)))
      (((typeFormIncl d p q).contDiff.comp
        (hφ_sm.comp (coordToComplex d).symm.contDiff)).contDiffOn)
  let φ_W : SmoothForm 𝓘(ℝ, Fin d → ℂ) C.dom ℂ (p + q) :=
    SmoothForm.mpullback C.fromW C.contMDiff_fromW_real φ_U
  have hφ_U_type : φ_U.IsOfType (ofComplexManifold (Fin d → ℂ) C.cod) p q :=
    SmoothForm.isOfType_iff_forall.mpr ⟨rfl, fun y ↦ by
      rw [toEndomorphism_ofComplexManifold]
      exact typeFormIncl_isOfType d p q (φ ((coordToComplex d).symm y.1))⟩
  have hφ_W_type : φ_W.IsOfType (ofComplexManifold (Fin d → ℂ) C.dom) p q :=
    hφ_U_type.mpullback C.contMDiff_fromW_real
      (isPseudoholomorphic_ofComplexManifold_iff.mpr
        (C.contMDiff_fromW_complex.mdifferentiable (by simp)))
  have hK := C.isCompact_and_subset_chartImage hφ_comp hφ_sub
  have hφ_W_zero : ∀ z : C.dom, z.1 ∉ C.chartImage (tsupport φ) → φ_W.1 z = 0 := fun z hz ↦ by
    ext v; rw [SmoothForm.coe_mpullback, mpullback_apply]
    have hx0 : φ ((coordToComplex d).symm (C.chart z.1)) = 0 :=
      image_eq_zero_of_notMem_tsupport fun hmem ↦ hz
        ⟨C.chart z.1, ⟨(coordToComplex d).symm (C.chart z.1), hmem,
          (coordToComplex d).apply_symm_apply _⟩, C.chart.left_inv z.2.1⟩
    change typeFormIncl d p q (φ ((coordToComplex d).symm (C.chart z.1))) _ = 0
    rw [hx0, map_zero]; rfl
  let raw (j : L.ι) : RoughForm 𝓘(ℝ, Fin d → ℂ) (⊤ ⊓ L.cover j : Opens M) ℂ (p + q) :=
    fun z ↦ if hz : z.1 ∈ C.dom then L.cocycle j C.idx z.1 • φ_W.1 ⟨z.1, hz⟩ else 0
  have hraw_sm (j : L.ι) : IsSmoothForm 𝓘(ℝ, Fin d → ℂ) ∞ (raw j) := by
    let O : Bool → Opens M := fun b ↦
      if b then C.dom ⊓ L.cover j
      else ⟨(L.cover j : Set M) \ C.chartImage (tsupport φ),
        (L.cover j).isOpen.sdiff hK.1.isClosed⟩
    have hOle (b : Bool) : O b ≤ ⊤ ⊓ L.cover j := by
      cases b
      · exact fun x hx ↦ ⟨trivial, hx.1⟩
      · exact fun x hx ↦ ⟨trivial, hx.2⟩
    refine IsSmoothForm.of_mpullback_inclusion (U := O) hOle (fun z ↦ ?_) fun b ↦ ?_
    · by_cases hz : z.1 ∈ C.dom
      · exact ⟨true, hz, z.2.2⟩
      · exact ⟨false, z.2.2, fun hm ↦ hz (hK.2 hm)⟩
    · cases b
      · have h0 : mpullback 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (Opens.inclusion (hOle false))
            (raw j) = (0 : SmoothForm 𝓘(ℝ, Fin d → ℂ) (O false) ℂ (p + q)).1 := by
          funext z; ext v; rw [mpullback_inclusion_apply]; dsimp only [raw]
          by_cases hz : z.1 ∈ C.dom
          · simp only [hz, ↓reduceDIte]
            change L.cocycle j C.idx z.1 * φ_W.1 ⟨z.1, hz⟩ v = (0 : ℂ)
            rw [hφ_W_zero ⟨z.1, hz⟩ z.2.2]; exact mul_zero _
          · simp only [hz, ↓reduceDIte]; rfl
        rw [h0]; exact (0 : SmoothForm 𝓘(ℝ, Fin d → ℂ) (O false) ℂ (p + q)).isSmoothForm
      · have hincW : O true ≤ C.dom := inf_le_left
        have hincC : O true ≤ L.cover j ⊓ L.cover C.idx := fun x hx ↦ ⟨hx.2, hx.1.2⟩
        have hcoc_sm : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞
            (fun z : O true ↦ L.cocycle j C.idx z.1) := by
          have hc : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞
              (fun z : (L.cover j ⊓ L.cover C.idx : Opens M) ↦ L.cocycle j C.idx z.1) := by
            simpa only [modelWithCornersSelf_restrictScalars] using
              (L.holomorphic_cocycle j C.idx).restrictScalars ℝ
          exact hc.comp (contMDiff_inclusion (I := 𝓘(ℝ, Fin d → ℂ)) (n := ∞) hincC)
        let ψ : SmoothForm 𝓘(ℝ, Fin d → ℂ) (O true) ℂ (p + q) :=
          smulSmoothForm (fun z : O true ↦ L.cocycle j C.idx z.1) hcoc_sm
            (SmoothForm.mpullback (Opens.inclusion hincW)
              (contMDiff_inclusion (I := 𝓘(ℝ, Fin d → ℂ)) (n := ∞) hincW) φ_W)
        have h1 : mpullback 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (Opens.inclusion (hOle true))
            (raw j) = ψ.1 := by
          funext z; ext v; rw [mpullback_inclusion_apply]; dsimp only [raw]
          have hz : z.1 ∈ C.dom := z.2.1
          simp only [hz, ↓reduceDIte]
          change L.cocycle j C.idx z.1 * φ_W.1 (Opens.inclusion hincW z) v = ψ.1 z v
          rw [smulSmoothForm_apply, SmoothForm.coe_mpullback (f := Opens.inclusion hincW)]
          have hmp := congrArg (fun A : (Fin d → ℂ) [⋀^Fin (p + q)]→L[ℝ] ℂ ↦ A v)
            (mpullback_inclusion_apply hincW φ_W.1 z)
          exact congrArg (L.cocycle j C.idx z.1 * ·) hmp.symm
        rw [h1]; exact ψ.isSmoothForm
  refine ⟨fun j ↦ ⟨⟨raw j, (hraw_sm j).mem_smoothBundleForms⟩,
      ((ofComplexManifold (Fin d → ℂ) _).mem_typeForms p q _).mpr <|
        SmoothForm.isOfType_iff_forall.mpr ⟨rfl, fun z ↦ by
          dsimp only [raw]; by_cases hz : z.1 ∈ C.dom
          · simp only [hz, ↓reduceDIte]
            have ht := hφ_W_type.apply ⟨z.1, hz⟩
            rw [toEndomorphism_ofComplexManifold] at ht ⊢
            exact ht.smul (L.cocycle j C.idx z.1)
          · simp only [hz, ↓reduceDIte]
            exact ContinuousAlternatingMap.isOfType_iff.mpr ⟨rfl, by simp⟩⟩⟩,
    fun j k z _ hj hk v ↦ by
      change (raw j ⟨z, trivial, hj⟩) v = L.cocycle j k z * (raw k ⟨z, trivial, hk⟩) v
      dsimp only [raw]; by_cases hz : z ∈ C.dom
      · simp only [hz, ↓reduceDIte]
        change L.cocycle j C.idx z * φ_W.1 ⟨z, hz⟩ v =
          L.cocycle j k z * (L.cocycle k C.idx z * φ_W.1 ⟨z, hz⟩ v)
        rw [← mul_assoc, L.cocycle_mul j k C.idx z hj hk hz.2]
      · simp only [hz, ↓reduceDIte]; change (0 : ℂ) = L.cocycle j k z * 0; rw [mul_zero]⟩

/-- `C.extendFromChart` vanishes outside `C.chartImage (tsupport φ)`. -/
theorem extendFromChart_eq_zero_of_notMem [T2Space M] {p q : ℕ}
    (φ : CoordinateSpace (2 * d) → TypeFormFiber d p q)
    (hφ_sm : ContDiff ℝ ∞ φ) (hφ_comp : HasCompactSupport φ)
    (hφ_sub : tsupport φ ⊆ chartDom C.cod) (j : L.ι) {z : M} (hj : z ∈ L.cover j)
    (hz : z ∉ C.chartImage (tsupport φ)) :
    ((C.extendFromChart φ hφ_sm hφ_comp hφ_sub).localForm j).1.1 ⟨z, trivial, hj⟩ = 0 := by
  classical
  ext v
  let φ_U : SmoothForm 𝓘(ℝ, Fin d → ℂ) C.cod ℂ (p + q) :=
    smoothFormOfContDiffOn C.cod
      (fun w ↦ typeFormIncl d p q (φ ((coordToComplex d).symm w)))
      (((typeFormIncl d p q).contDiff.comp
        (hφ_sm.comp (coordToComplex d).symm.contDiff)).contDiffOn)
  let φ_W : SmoothForm 𝓘(ℝ, Fin d → ℂ) C.dom ℂ (p + q) :=
    SmoothForm.mpullback C.fromW C.contMDiff_fromW_real φ_U
  change (if hW : z ∈ C.dom then L.cocycle j C.idx z • φ_W.1 ⟨z, hW⟩ else
      (0 : (Fin d → ℂ) [⋀^Fin (p + q)]→L[ℝ] ℂ)) v = 0
  by_cases hW : z ∈ C.dom
  · simp only [hW, ↓reduceDIte]
    let zW : C.dom := ⟨z, hW⟩
    let vT : Fin (p + q) → TangentSpace 𝓘(ℝ, Fin d → ℂ) zW := v
    change L.cocycle j C.idx z * φ_W.1 zW vT = 0
    rw [SmoothForm.coe_mpullback, mpullback_apply]
    have hx0 : φ ((coordToComplex d).symm (C.chart z)) = 0 :=
      image_eq_zero_of_notMem_tsupport fun hmem ↦ hz
        ⟨C.chart z, ⟨(coordToComplex d).symm (C.chart z), hmem,
          (coordToComplex d).apply_symm_apply _⟩, C.chart.left_inv hW.1⟩
    change L.cocycle j C.idx z * typeFormIncl d p q (φ ((coordToComplex d).symm (C.chart z))) _ = 0
    rw [hx0, map_zero]
    change L.cocycle j C.idx z * (0 : ℂ) = 0; rw [mul_zero]
  · simp only [hW, ↓reduceDIte]; rfl

/-- `C.chartForm (C.extendFromChart φ)` equals the pulled-back chart form on `C.cod`. -/
theorem chartForm_extendFromChart [T2Space M] {p q : ℕ}
    (φ : CoordinateSpace (2 * d) → TypeFormFiber d p q)
    (hφ_sm : ContDiff ℝ ∞ φ) (hφ_comp : HasCompactSupport φ)
    (hφ_sub : tsupport φ ⊆ chartDom C.cod) (y : C.cod) :
    (C.chartForm (C.extendFromChart φ hφ_sm hφ_comp hφ_sub)).1 y =
      typeFormIncl d p q (φ ((coordToComplex d).symm y.1)) := by
  classical
  let φ_U : SmoothForm 𝓘(ℝ, Fin d → ℂ) C.cod ℂ (p + q) :=
    smoothFormOfContDiffOn C.cod
      (fun z ↦ typeFormIncl d p q (φ ((coordToComplex d).symm z)))
      (((typeFormIncl d p q).contDiff.comp
        (hφ_sm.comp (coordToComplex d).symm.contDiff)).contDiffOn)
  let φ_W : SmoothForm 𝓘(ℝ, Fin d → ℂ) C.dom ℂ (p + q) :=
    SmoothForm.mpullback C.fromW C.contMDiff_fromW_real φ_U
  have hinc : SmoothForm.mpullback (Opens.inclusion C.W_M_le_top_inf)
      (contMDiff_inclusion (I := 𝓘(ℝ, Fin d → ℂ)) (n := ∞) C.W_M_le_top_inf)
      ((C.extendFromChart φ hφ_sm hφ_comp hφ_sub).localForm C.idx).1 = φ_W := by
    ext z v; rw [SmoothForm.coe_mpullback, mpullback_inclusion_apply]
    change (if hz : z.1 ∈ C.dom then L.cocycle C.idx C.idx z.1 • φ_W.1 ⟨z.1, hz⟩ else
      (0 : (Fin d → ℂ) [⋀^Fin (p + q)]→L[ℝ] ℂ)) v = φ_W.1 z v
    have hz : z.1 ∈ C.dom := z.2
    simp only [hz, ↓reduceDIte]
    change L.cocycle C.idx C.idx z.1 * φ_W.1 z v = φ_W.1 z v
    rw [L.cocycle_self C.idx z.1 z.2.2, one_mul]
  have hcomp : C.chartForm (C.extendFromChart φ hφ_sm hφ_comp hφ_sub) = φ_U := by
    have h1 := congrArg (fun T ↦ T ((C.extendFromChart φ hφ_sm hφ_comp hφ_sub).localForm C.idx).1)
      (SmoothForm.mpullback_comp (F := ℂ) (f := C.toW) (hf := C.contMDiff_toW_real)
        (g := Opens.inclusion C.W_M_le_top_inf)
        (hg := contMDiff_inclusion (I := 𝓘(ℝ, Fin d → ℂ)) (n := ∞) C.W_M_le_top_inf) (k := p + q))
    have h2 := congrArg (fun T ↦ T φ_U)
      (SmoothForm.mpullback_comp (F := ℂ) (f := C.toW) (hf := C.contMDiff_toW_real)
        (g := C.fromW) (hg := C.contMDiff_fromW_real) (k := p + q))
    change C.chartForm _ = SmoothForm.mpullback C.toW C.contMDiff_toW_real
      (SmoothForm.mpullback (Opens.inclusion C.W_M_le_top_inf)
        (contMDiff_inclusion (I := 𝓘(ℝ, Fin d → ℂ)) (n := ∞) C.W_M_le_top_inf) _) at h1
    have h3 : SmoothForm.mpullback C.toW C.contMDiff_toW_real φ_W = φ_U := by
      refine h2.symm.trans ?_
      ext z v; rw [SmoothForm.coe_mpullback]
      have hid : C.fromW ∘ C.toW = id := funext C.fromW_toW
      rw [hid, mpullback_id]
    exact h1.trans ((congrArg (SmoothForm.mpullback C.toW C.contMDiff_toW_real) hinc).trans h3)
  rw [hcomp]; rfl

/-- `C.chartCoord (C.extendFromChart φ) x = φ x` for EVERY `x : CoordinateSpace (2 * d)`. -/
@[simp] theorem chartCoord_extendFromChart [T2Space M] {p q : ℕ}
    (φ : CoordinateSpace (2 * d) → TypeFormFiber d p q)
    (hφ_sm : ContDiff ℝ ∞ φ) (hφ_comp : HasCompactSupport φ)
    (hφ_sub : tsupport φ ⊆ chartDom C.cod) (x : CoordinateSpace (2 * d)) :
    C.chartCoord (C.extendFromChart φ hφ_sm hφ_comp hφ_sub) x = φ x := by
  by_cases hx : x ∈ chartDom C.cod
  · rw [chartCoord, formCoordFun_of_mem _ hx, C.chartForm_extendFromChart,
      (coordToComplex d).symm_apply_apply, typeFormProj_typeFormIncl]
  · rw [C.chartCoord_of_notMem _ hx]
    exact (image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hφ_sub hm)).symm

/-- `C.extendFromChart` of `ζ • C.chartCoord α` equals `smulBundleForm (C.liftFun ζ) α`. -/
theorem extendFromChart_smul_chartCoord [T2Space M] {p q : ℕ} {ζ : CoordinateSpace (2 * d) → ℝ}
    (hζ_sm : ContDiff ℝ ∞ ζ) (hζ_comp : HasCompactSupport ζ) (hζ_sub : tsupport ζ ⊆ chartDom C.cod)
    (α : BundleDolbeaultForm L ⊤ p q) :
    C.extendFromChart (fun x ↦ ζ x • C.chartCoord α x)
        (contDiff_smul_of_contDiffOn_of_tsupport_subset (isOpen_chartDom C.cod) hζ_sm hζ_sub
          (C.contDiffOn_chartCoord α))
        (hζ_comp.smul_right) ((tsupport_smul_subset_left ζ _).trans hζ_sub) =
      smulBundleForm (fun z ↦ (C.liftFun ζ z : ℂ))
        (Complex.ofRealCLM.contMDiff.comp (C.contMDiff_liftFun hζ_sm hζ_comp hζ_sub)) α := by
  classical
  ext j z v
  have hR := smulBundleForm_apply (fun w ↦ (C.liftFun ζ w : ℂ))
    (Complex.ofRealCLM.contMDiff.comp (C.contMDiff_liftFun hζ_sm hζ_comp hζ_sub)) α j z v
  rw [hR]
  let φ := fun x ↦ ζ x • C.chartCoord α x
  have hφ_sm : ContDiff ℝ ∞ φ :=
    contDiff_smul_of_contDiffOn_of_tsupport_subset (isOpen_chartDom C.cod) hζ_sm hζ_sub
      (C.contDiffOn_chartCoord α)
  have hφ_comp : HasCompactSupport φ := hζ_comp.smul_right
  have hφ_sub : tsupport φ ⊆ chartDom C.cod := (tsupport_smul_subset_left ζ _).trans hζ_sub
  by_cases hW : z.1 ∈ C.dom
  · let zW : C.dom := ⟨z.1, hW⟩
    let φ_U : SmoothForm 𝓘(ℝ, Fin d → ℂ) C.cod ℂ (p + q) :=
      smoothFormOfContDiffOn C.cod
        (fun w ↦ typeFormIncl d p q (φ ((coordToComplex d).symm w)))
        (((typeFormIncl d p q).contDiff.comp
          (hφ_sm.comp (coordToComplex d).symm.contDiff)).contDiffOn)
    have hLHS : ((C.extendFromChart φ hφ_sm hφ_comp hφ_sub).localForm j).1.1 z v =
        L.cocycle j C.idx z.1 *
          (SmoothForm.mpullback C.fromW C.contMDiff_fromW_real φ_U).1 zW v := by
      change (if hz : z.1 ∈ C.dom then L.cocycle j C.idx z.1 •
        (SmoothForm.mpullback C.fromW C.contMDiff_fromW_real φ_U).1 ⟨z.1, hz⟩ else
          (0 : (Fin d → ℂ) [⋀^Fin (p + q)]→L[ℝ] ℂ)) v = _
      simp only [hW, ↓reduceDIte]; rfl
    have hφU : ∀ y : C.cod, φ_U.1 y =
        (ζ ((coordToComplex d).symm y.1) : ℂ) • (C.chartForm α).1 y := fun y ↦ by
      have hx : (coordToComplex d).symm y.1 ∈ chartDom C.cod := by
        change coordToComplex d ((coordToComplex d).symm y.1) ∈ (C.cod : Set (Fin d → ℂ))
        rw [(coordToComplex d).apply_symm_apply]; exact y.2
      change typeFormIncl d p q (ζ ((coordToComplex d).symm y.1) •
        C.chartCoord α ((coordToComplex d).symm y.1)) = _
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ), typeFormIncl_smul, C.typeFormIncl_chartCoord,
        formCoordFun_of_mem _ hx]
      have hy_eq : (⟨coordToComplex d ((coordToComplex d).symm y.1), hx⟩ : C.cod) = y :=
        Subtype.ext ((coordToComplex d).apply_symm_apply y.1)
      rw [hy_eq]; rfl
    have hpb_back : (SmoothForm.mpullback C.fromW C.contMDiff_fromW_real (C.chartForm α)).1 zW v =
        (α.localForm C.idx).1.1 ⟨z.1, trivial, hW.2⟩ v := by
      have h1 := congrArg (fun T ↦ T (α.localForm C.idx).1)
        (SmoothForm.mpullback_comp (F := ℂ) (f := C.fromW) (hf := C.contMDiff_fromW_real)
          (g := C.toOpen) (hg := C.contMDiff_toOpen_real) (k := p + q))
      have hcomp : C.toOpen ∘ C.fromW = Opens.inclusion C.W_M_le_top_inf :=
        funext fun w ↦ Subtype.ext (C.chart.left_inv w.2.1)
      have h2 : SmoothForm.mpullback C.fromW C.contMDiff_fromW_real (C.chartForm α) =
          SmoothForm.mpullback (Opens.inclusion C.W_M_le_top_inf)
            (contMDiff_inclusion (I := 𝓘(ℝ, Fin d → ℂ)) (n := ∞) C.W_M_le_top_inf)
            (α.localForm C.idx).1 := by
        refine h1.symm.trans ?_
        ext w u; rw [SmoothForm.coe_mpullback, SmoothForm.coe_mpullback, hcomp]
      rw [h2, SmoothForm.coe_mpullback, mpullback_inclusion_apply]; rfl
    let vT : Fin (p + q) → TangentSpace 𝓘(ℝ, Fin d → ℂ) zW := v
    rw [hLHS]; change L.cocycle j C.idx z.1 *
      (SmoothForm.mpullback C.fromW C.contMDiff_fromW_real φ_U).1 zW vT = _
    rw [SmoothForm.coe_mpullback, mpullback_apply, hφU (C.fromW zW),
      ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    have hpb_eq : (C.chartForm α).1 (C.fromW zW)
        (fun i ↦ mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) C.fromW zW (vT i)) =
        (α.localForm C.idx).1.1 ⟨z.1, trivial, hW.2⟩ v := by
      rw [← hpb_back, SmoothForm.coe_mpullback]
      exact (mpullback_apply C.fromW (C.chartForm α).1 zW vT).symm
    rw [hpb_eq, C.liftFun_of_mem ζ hW, α.compat j C.idx z.1 trivial z.2.2 hW.2 v]
    change L.cocycle j C.idx z.1 * ((ζ ((coordToComplex d).symm (C.chart z.1)) : ℂ) * _) = _; ring
  · have hnot : z.1 ∉ C.chartImage (tsupport φ) := fun hm ↦
      hW ((C.isCompact_and_subset_chartImage hφ_comp hφ_sub).2 hm)
    rw [C.extendFromChart_eq_zero_of_notMem φ hφ_sm hφ_comp hφ_sub j z.2.2 hnot,
      C.liftFun_of_notMem ζ hW]
    change (0 : ℂ) = ((0 : ℝ) : ℂ) * _; simp

/-- Local vanishing of `∂̄_L` on any open set where a bundle form vanishes. -/
theorem delBarBundle_eq_zero_of_eq_zero_nhds {p q : ℕ} {α : BundleDolbeaultForm L ⊤ p q}
    {U : Set M} (hU : IsOpen U)
    (h0 : ∀ (i : L.ι) (z : M) (hi : z ∈ L.cover i), z ∈ U →
      (α.localForm i).1.1 ⟨z, trivial, hi⟩ = 0)
    (i : L.ι) {z : M} (hi : z ∈ L.cover i) (hz : z ∈ U) :
    ((BundleDolbeaultForm.delBarBundle L ⊤ p q α).localForm i).1.1 ⟨z, trivial, hi⟩ = 0 := by
  let O : Opens M := ⟨U ∩ (L.cover i : Set M), hU.inter (L.cover i).isOpen⟩
  have hOle : O ≤ ⊤ ⊓ L.cover i := fun x hx ↦ ⟨trivial, hx.2⟩
  have hpb0 : SmoothForm.mpullback (Opens.inclusion hOle)
      (contMDiff_inclusion (I := 𝓘(ℝ, Fin d → ℂ)) (n := ∞) hOle) (α.localForm i).1 = 0 := by
    ext w v; rw [SmoothForm.coe_mpullback, mpullback_inclusion_apply]
    rw [h0 i w.1 w.2.2 w.2.1]; rfl
  have hJ := isPseudoholomorphic_ofComplexManifold_iff.mpr
    ((contMDiff_inclusion (I := 𝓘(ℂ, Fin d → ℂ)) (n := ∞) hOle).mdifferentiable (by simp))
  have hd := (ofComplexManifold (Fin d → ℂ) O).mpullback_delBar
    (contMDiff_inclusion (I := 𝓘(ℝ, Fin d → ℂ)) (n := ∞) hOle) hJ (α.localForm i).1
  rw [hpb0, map_zero] at hd
  have hloc : ((BundleDolbeaultForm.delBarBundle L ⊤ p q α).localForm i).1 =
      (ofComplexManifold (Fin d → ℂ) _).delBar (α.localForm i).1 :=
    (congrArg Subtype.val (BundleDolbeaultForm.delBarBundle_localForm L ⊤ p q α i)).trans
      (coe_delBarType _ p q _)
  ext v
  have hpt := congrArg (fun θ : SmoothForm _ O ℂ _ ↦ θ.1 ⟨z, hz, hi⟩ v) hd
  rw [SmoothForm.coe_mpullback, mpullback_inclusion_apply] at hpt
  rw [hloc]; exact hpt

/-- Local vanishing of `∂̄_L^*` on any open set where a bundle form vanishes. -/
theorem delBarBundleAdj_eq_zero_of_eq_zero_nhds {p q : ℕ} {β : BundleDolbeaultForm L ⊤ p (q + 1)}
    {U : Set M} (hU : IsOpen U)
    (h0 : ∀ (i : L.ι) (z : M) (hi : z ∈ L.cover i), z ∈ U →
      (β.localForm i).1.1 ⟨z, trivial, hi⟩ = 0)
    (i : L.ι) {z : M} (hi : z ∈ L.cover i) (hz : z ∈ U) :
    ((delBarBundleAdj h hσ p q β).localForm i).1.1 ⟨z, trivial, hi⟩ = 0 := by
  by_cases hbd : p ≤ d ∧ q + 1 ≤ d
  · obtain ⟨hp, hq1⟩ := hbd
    let l := (d - (q + 1)) + (d - p)
    have hkl : (p + (q + 1)) + l = 2 * d := by omega
    have hlk : (l + 1) + (p + q) = 2 * d := by omega
    let O : Opens M := ⟨U ∩ (L.cover i : Set M), hU.inter (L.cover i).isOpen⟩
    have hOle : O ≤ ⊤ ⊓ L.cover i := fun x hx ↦ ⟨trivial, hx.2⟩
    have hpb0 : SmoothForm.mpullback (Opens.inclusion hOle)
        (contMDiff_inclusion (I := 𝓘(ℝ, Fin d → ℂ)) (n := ∞) hOle) (β.localForm i).1 = 0 := by
      ext w v; rw [SmoothForm.coe_mpullback, mpullback_inclusion_apply]
      rw [h0 i w.1 w.2.2 w.2.1]; rfl
    have hwM : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞
        (fun y : (⊤ ⊓ L.cover i : Opens M) ↦ (h.weight i ⟨y.1, y.2.2⟩ : ℂ)) :=
      Complex.ofRealCLM.contMDiff.comp
        ((h.smooth_weight i).comp (contMDiff_inclusion (I := 𝓘(ℝ, Fin d → ℂ)) (n := ∞)
          inf_le_right))
    have hloc := delBarBundleAdj_localForm_coe h hσ hp hq1 (l := l) rfl β i hwM
      (contMDiff_weight_inv_complex h i)
    have hσ_pb : SmoothForm.mpullback Subtype.val contMDiff_subtype_val σ =
        SmoothForm.mpullback (Opens.inclusion hOle)
          (contMDiff_inclusion (I := 𝓘(ℝ, Fin d → ℂ)) (n := ∞) hOle)
          (SmoothForm.mpullback Subtype.val contMDiff_subtype_val σ) := by
      have hc := congrArg (fun T ↦ T σ)
        (SmoothForm.mpullback_comp (F := ℝ) (f := Opens.inclusion hOle)
          (hf := contMDiff_inclusion (I := 𝓘(ℝ, Fin d → ℂ)) (n := ∞) hOle)
          (g := (Subtype.val : (⊤ ⊓ L.cover i : Opens M) → M))
          (hg := contMDiff_subtype_val (I := 𝓘(ℝ, Fin d → ℂ)) (n := ∞)) (k := 2))
      exact hc
    have hJ := isPseudoholomorphic_ofComplexManifold_iff.mpr
      ((contMDiff_inclusion (I := 𝓘(ℂ, Fin d → ℂ)) (n := ∞) hOle).mdifferentiable (by simp))
    have hmp_smul : ∀ {k : ℕ} (g : (⊤ ⊓ L.cover i : Opens M) → ℂ)
        (hg : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ g)
        (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) (⊤ ⊓ L.cover i : Opens M) ℂ k),
        SmoothForm.mpullback (Opens.inclusion hOle)
            (contMDiff_inclusion (I := 𝓘(ℝ, Fin d → ℂ)) (n := ∞) hOle) (smulSmoothForm g hg φ) =
          smulSmoothForm (g ∘ Opens.inclusion hOle)
            (hg.comp (contMDiff_inclusion (I := 𝓘(ℝ, Fin d → ℂ)) (n := ∞) hOle))
            (SmoothForm.mpullback (Opens.inclusion hOle)
              (contMDiff_inclusion (I := 𝓘(ℝ, Fin d → ℂ)) (n := ∞) hOle) φ) := fun g hg φ ↦ by
      ext w v
      rw [SmoothForm.coe_mpullback, mpullback_inclusion_apply, smulSmoothForm_apply,
        Function.comp_apply, SmoothForm.coe_mpullback, mpullback_inclusion_apply]
      let v' : Fin _ → TangentSpace 𝓘(ℝ, Fin d → ℂ) (Opens.inclusion hOle w) := v
      exact smulSmoothForm_apply g hg φ (Opens.inclusion hOle w) v'
    have hpb_adj : SmoothForm.mpullback (Opens.inclusion hOle)
        (contMDiff_inclusion (I := 𝓘(ℝ, Fin d → ℂ)) (n := ∞) hOle)
        ((delBarBundleAdj h hσ p q β).localForm i).1 = 0 := by
      let innerF := complexHodgeStar (isKahler_restrict (⊤ ⊓ L.cover i) hσ) hlk
        (smulSmoothForm
          (fun y : (⊤ ⊓ L.cover i : Opens M) ↦ (((h.weight i ⟨y.1, y.2.2⟩)⁻¹ : ℝ) : ℂ))
          (contMDiff_weight_inv_complex h i)
          ((ofComplexManifold (Fin d → ℂ) _).del
            (smulSmoothForm
              (fun y : (⊤ ⊓ L.cover i : Opens M) ↦ (h.weight i ⟨y.1, y.2.2⟩ : ℂ)) hwM
              (complexHodgeStar (isKahler_restrict (⊤ ⊓ L.cover i) hσ) hkl (β.localForm i).1))))
      have hneg := LinearMap.map_neg
        (SmoothForm.mpullback (Opens.inclusion hOle)
          (contMDiff_inclusion (I := 𝓘(ℝ, Fin d → ℂ)) (n := ∞) hOle)) innerF
      rw [hloc]; change SmoothForm.mpullback _ _ (-innerF) = 0; rw [hneg]; dsimp only [innerF]
      rw [mpullback_complexHodgeStar (contMDiff_inclusion (I := 𝓘(ℂ, Fin d → ℂ)) (n := ∞) hOle)
          (isKahler_restrict O hσ) (isKahler_restrict (⊤ ⊓ L.cover i) hσ) hσ_pb
          (bijective_mfderiv_opens_inclusion hOle) hlk,
        hmp_smul, (ofComplexManifold (Fin d → ℂ) O).mpullback_del
          (contMDiff_inclusion (I := 𝓘(ℝ, Fin d → ℂ)) (n := ∞) hOle) hJ,
        hmp_smul, mpullback_complexHodgeStar
          (contMDiff_inclusion (I := 𝓘(ℂ, Fin d → ℂ)) (n := ∞) hOle)
          (isKahler_restrict O hσ) (isKahler_restrict (⊤ ⊓ L.cover i) hσ) hσ_pb
          (bijective_mfderiv_opens_inclusion hOle) hkl,
        hpb0, map_zero]
      have hsm0 : ∀ {k : ℕ} (g : O → ℂ) (hg : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ g),
          smulSmoothForm g hg (0 : SmoothForm 𝓘(ℝ, Fin d → ℂ) O ℂ k) = 0 := fun g hg ↦ by
        ext w v; rw [smulSmoothForm_apply]; simp
      rw [hsm0, map_zero, hsm0, map_zero, neg_zero]
    ext v
    have hpt := congrArg (fun θ : SmoothForm _ O ℂ _ ↦ θ.1 ⟨z, hz, hi⟩ v) hpb_adj
    rw [SmoothForm.coe_mpullback, mpullback_inclusion_apply] at hpt
    exact hpt
  · rw [delBarBundleAdj_eq_zero_of_lt h hσ (by omega)]; rfl

/-- Local vanishing of `dolbeaultLaplacianBundle` on any open set where a bundle form vanishes. -/
theorem dolbeaultLaplacianBundle_eq_zero_of_eq_zero_nhds {p q : ℕ}
    {α : BundleDolbeaultForm L ⊤ p q} {U : Set M} (hU : IsOpen U)
    (h0 : ∀ (i : L.ι) (z : M) (hi : z ∈ L.cover i), z ∈ U →
      (α.localForm i).1.1 ⟨z, trivial, hi⟩ = 0)
    (i : L.ι) {z : M} (hi : z ∈ L.cover i) (hz : z ∈ U) :
    ((dolbeaultLaplacianBundle h hσ p q α).localForm i).1.1 ⟨z, trivial, hi⟩ = 0 := by
  cases q with
  | zero =>
    rw [dolbeaultLaplacianBundle_zero_apply]
    exact delBarBundleAdj_eq_zero_of_eq_zero_nhds (h := h) (hσ := hσ) hU
      (fun j w hj hw ↦ delBarBundle_eq_zero_of_eq_zero_nhds hU h0 j hj hw) i hi hz
  | succ q' =>
    rw [dolbeaultLaplacianBundle_succ_apply]
    have h1 := delBarBundle_eq_zero_of_eq_zero_nhds hU
      (fun j w hj hw ↦ delBarBundleAdj_eq_zero_of_eq_zero_nhds (h := h) (hσ := hσ) hU h0 j hj hw)
      i hi hz
    have h2 := delBarBundleAdj_eq_zero_of_eq_zero_nhds (h := h) (hσ := hσ) hU
      (fun j w hj hw ↦ delBarBundle_eq_zero_of_eq_zero_nhds hU h0 j hj hw) i hi hz
    ext v
    change ((BundleDolbeaultForm.delBarBundle L ⊤ p q' _).localForm i).1.1 ⟨z, trivial, hi⟩ v +
      ((delBarBundleAdj h hσ p (q' + 1) _).localForm i).1.1 ⟨z, trivial, hi⟩ v = 0
    rw [h1, h2]; simp

/-- Pointwise comparison between `bundleMetricOp` in chart `C` and `bundlePointwiseInner` on `M`. -/
theorem inner_bundleMetricOp_chartCoord {p q : ℕ} (u v : BundleDolbeaultForm L ⊤ p q)
    {x : CoordinateSpace (2 * d)} (hx : x ∈ chartDom C.cod) :
    inner ℂ (bundleMetricOp C.hσ_U C.wtU p q x (C.chartCoord u x)) (C.chartCoord v x) =
      bundlePointwiseInner h hσ u v (C.chart.symm (coordToComplex d x)) := by
  rw [inner_bundleMetricOp_eq C.hσ_U C.wtU p q hx (C.chartCoord u x) (C.chartCoord v x),
    bundlePointwiseInner_eq_of_mem h hσ u v hx.2]
  have hu_eq : (constSmoothForm C.cod (typeFormIncl d p q (C.chartCoord u x))).1
      ⟨coordToComplex d x, hx⟩ = (C.chartForm u).1 ⟨coordToComplex d x, hx⟩ := by
    rw [constSmoothForm_apply, C.typeFormIncl_chartCoord, formCoordFun_of_mem _ hx]
  have hv_eq : (constSmoothForm C.cod (typeFormIncl d p q (C.chartCoord v x))).1
      ⟨coordToComplex d x, hx⟩ = (C.chartForm v).1 ⟨coordToComplex d x, hx⟩ := by
    rw [constSmoothForm_apply, C.typeFormIncl_chartCoord, formCoordFun_of_mem _ hx]
  rw [kahlerPointwiseInner_congr_left C.hσ_U hu_eq, kahlerPointwiseInner_congr_right C.hσ_U hv_eq]
  congr 1
  exact mpullback_kahlerPointwiseInner C.contMDiff_toOpen_complex C.hσ_U
    (isKahler_restrict (⊤ ⊓ L.cover C.idx) hσ) C.σ_U_eq_mpullback_toOpen
    C.bijective_mfderiv_toOpen (u.localForm C.idx).1 (v.localForm C.idx).1 ⟨coordToComplex d x, hx⟩

/-- Coordinate `L²` integration formula for any pair of global bundle forms whose pointwise
inner product vanishes outside `C.chartImage K` for a compact `K ⊆ chartDom C.cod`. -/
theorem bundleL2Inner_eq_integral_of_zero_outside [T2Space M] {p q : ℕ}
    (u v : BundleDolbeaultForm L ⊤ p q) {K : Set (CoordinateSpace (2 * d))}
    (hK : IsCompact K) (hKU : K ⊆ chartDom C.cod)
    (hzero : ∀ z ∉ C.chartImage K, bundlePointwiseInner h hσ u v z = 0) :
    bundleL2Inner h hσ u v =
      ∫ x : CoordinateSpace (2 * d),
        inner ℂ (bundleMetricOp C.hσ_U C.wtU p q x (C.chartCoord u x)) (C.chartCoord v x) *
          (kahlerVolDensity C.hσ_U x : ℂ) := by
  classical
  obtain ⟨hKM_comp, hKM_sub⟩ := C.isCompact_and_subset_chartImage hK hKU
  let fC : M → ℂ := bundlePointwiseInner h hσ u v
  let gC : CoordinateSpace (2 * d) → ℂ := fun x ↦
    inner ℂ (bundleMetricOp C.hσ_U C.wtU p q x (C.chartCoord u x)) (C.chartCoord v x) *
      (kahlerVolDensity C.hσ_U x : ℂ)
  have hgC_zero : ∀ x ∉ K, gC x = 0 := fun x hx ↦ by
    by_cases hxU : x ∈ chartDom C.cod
    · have hnot : C.chart.symm (coordToComplex d x) ∉ C.chartImage K := fun hm ↦ by
        rcases hm with ⟨y, ⟨x', hx', rfl⟩, hy⟩
        have h1 : coordToComplex d x' = coordToComplex d x := by
          have := congrArg C.chart hy
          rwa [C.chart.right_inv (hKU hx').1, C.chart.right_inv hxU.1] at this
        exact hx ((coordToComplex d).injective h1 ▸ hx')
      dsimp only [gC]
      rw [C.inner_bundleMetricOp_chartCoord u v hxU, hzero _ hnot, zero_mul]
    · simp only [gC, C.chartCoord_of_notMem u hxU, map_zero, inner_zero_left, zero_mul]
  have hreal_part : ∀ (φM : M → ℝ) (hφ_sm : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ) ∞ φM)
      (hφ_zero : ∀ z ∉ C.chartImage K, φM z = 0),
      integralTopForm (kahlerOrientation (d := d) (M := M))
          (fun z ↦ φM z • (kahlerVolumeForm hσ).1 z) =
        ∫ x : CoordinateSpace (2 * d),
          if x ∈ chartDom C.cod then
            φM (C.chart.symm (coordToComplex d x)) * kahlerVolDensity C.hσ_U x
          else 0 := fun φM hφ_sm hφ_zero ↦ by
    let η : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℝ (2 * d) :=
      ⟨fun z ↦ φM z • (kahlerVolumeForm hσ).1 z,
        ((kahlerVolumeForm hσ).isSmoothForm.fun_smul hφ_sm).mem_smoothBundleForms⟩
    have htsupp : _root_.tsupport (α := (Fin d → ℂ) [⋀^Fin (2 * d)]→L[ℝ] ℝ) η.1 ⊆ C.chartImage K :=
      closure_minimal (fun z hz ↦ by
        by_contra hnot; exact hz (ContinuousAlternatingMap.ext fun v ↦ by
          change φM z * (kahlerVolumeForm hσ).1 z v = 0; rw [hφ_zero z hnot, zero_mul]))
        hKM_comp.isClosed
    have hcomp : IsCompact (_root_.tsupport (α := (Fin d → ℂ) [⋀^Fin (2 * d)]→L[ℝ] ℝ) η.1) :=
      hKM_comp.of_isClosed_subset isClosed_closure htsupp
    rw [show (fun z ↦ φM z • (kahlerVolumeForm hσ).1 z) = η.1 from rfl,
      integralTopForm_kahlerOrientation_of_tsupport_subset_chart hcomp C.base
        (htsupp.trans (hKM_sub.trans Set.inter_subset_left)),
      ← integral_indicator
        (C.chart.open_target.preimage (coordToComplex d).continuous).measurableSet]
    refine integral_congr_ae (.of_forall fun x ↦ ?_); dsimp only
    let bT : Fin (2 * d) → TangentSpace 𝓘(ℝ, Fin d → ℂ) (coordToComplex d x) := stdRealBasis d
    by_cases hxU : x ∈ chartDom C.cod
    · have hxt : x ∈ (coordToComplex d) ⁻¹' C.chart.target := hxU.1
      simp only [Set.indicator_of_mem hxt, hxU, ↓reduceIte]
      let yU : C.cod := ⟨coordToComplex d x, hxU⟩
      let bU : Fin (2 * d) → TangentSpace 𝓘(ℝ, Fin d → ℂ) yU := stdRealBasis d
      have hmf_pt (r : Fin (2 * d)) :
          mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) C.chart.symm (coordToComplex d x) (bT r) =
            mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) C.toM yU (bU r) := by
        have hch : ContMDiffAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ C.chart.symm
            (coordToComplex d x) := by
          simpa only [modelWithCornersSelf_restrictScalars] using
            ((contMDiffOn_chart_symm (I := 𝓘(ℂ, Fin d → ℂ)) (n := ∞)
              (x := C.base)).restrictScalars ℝ).contMDiffAt (C.chart.open_target.mem_nhds hxU.1)
        have hc := mfderiv_comp (I := 𝓘(ℝ, Fin d → ℂ)) (I' := 𝓘(ℝ, Fin d → ℂ))
          (I'' := 𝓘(ℝ, Fin d → ℂ)) yU (hch.mdifferentiableAt (by simp))
          ((contMDiff_subtype_val (I := 𝓘(ℝ, Fin d → ℂ)) (n := ∞) (U := C.cod)).mdifferentiableAt
            (by simp))
        rw [show C.chart.symm ∘ (Subtype.val : C.cod → Fin d → ℂ) = C.toM from rfl,
          Manifold.mfderiv_subtype_val] at hc
        have hv := congrArg (fun L ↦ L (bU r)) hc.symm
        change (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) C.chart.symm (coordToComplex d x))
            ((Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin d → ℂ)) yU) (bU r)) =
          mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) C.toM yU (bU r) at hv
        rw [Manifold.tangentSpaceOpenEquiv_apply] at hv; exact hv
      change mpullback 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) C.chart.symm η.1 (coordToComplex d x) bT = _
      rw [mpullback_apply]
      have hvol := congrArg (fun θ : SmoothForm _ C.cod ℝ (2 * d) ↦ θ.1 yU bU)
        (mpullback_kahlerVolumeForm C.isLocalDiffeomorph_toM.contMDiff C.hσ_U hσ rfl
          C.bijective_mfderiv_toM)
      rw [SmoothForm.coe_mpullback, mpullback_apply] at hvol
      have hvd : (kahlerVolumeForm C.hσ_U).1 yU bU = kahlerVolDensity C.hσ_U x :=
        (congrArg (fun η : (Fin d → ℂ) [⋀^Fin (2 * d)]→L[ℝ] ℝ ↦ η (stdRealBasis d))
          (formCoordFun_of_mem (kahlerVolumeForm C.hσ_U) hxU)).symm
      change φM (C.toM yU) * (kahlerVolumeForm hσ).1 (C.toM yU)
        (fun r ↦ mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) C.chart.symm (coordToComplex d x) (bT r)) =
        _
      simp_rw [hmf_pt]; rw [hvol, hvd]; rfl
    · simp only [hxU, ↓reduceIte]
      by_cases hxt : x ∈ (coordToComplex d) ⁻¹' C.chart.target
      · rw [Set.indicator_of_mem hxt]
        change mpullback 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) C.chart.symm η.1 (coordToComplex d x) bT =
          0
        rw [mpullback_apply]
        have hnot : C.chart.symm (coordToComplex d x) ∉ C.chartImage K := fun hm ↦
          hxU ⟨hxt, (hKM_sub hm).2⟩
        change φM (C.chart.symm (coordToComplex d x)) * _ = 0
        rw [hφ_zero _ hnot, zero_mul]
      · rw [Set.indicator_of_notMem hxt]
  have hre_pt : ∀ x, (gC x).re = if x ∈ chartDom C.cod then
      (fC (C.chart.symm (coordToComplex d x))).re * kahlerVolDensity C.hσ_U x else 0 := fun x ↦ by
    by_cases hxU : x ∈ chartDom C.cod
    · simp only [hxU, ↓reduceIte]; dsimp only [gC, fC]
      rw [C.inner_bundleMetricOp_chartCoord u v hxU, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero]
    · simp only [hxU, ↓reduceIte, gC, C.chartCoord_of_notMem u hxU, map_zero, inner_zero_left,
        zero_mul, Complex.zero_re]
  have him_pt : ∀ x, (gC x).im = if x ∈ chartDom C.cod then
      (fC (C.chart.symm (coordToComplex d x))).im * kahlerVolDensity C.hσ_U x else 0 := fun x ↦ by
    by_cases hxU : x ∈ chartDom C.cod
    · simp only [hxU, ↓reduceIte]; dsimp only [gC, fC]
      rw [C.inner_bundleMetricOp_chartCoord u v hxU, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, zero_add]
    · simp only [hxU, ↓reduceIte, gC, C.chartCoord_of_notMem u hxU, map_zero, inner_zero_left,
        zero_mul, Complex.zero_im]
  have hgC_cont : Continuous gC := by
    rw [continuous_iff_continuousAt]; intro x
    by_cases hxU : x ∈ chartDom C.cod
    · have h1 : ContinuousOn (fun y ↦ inner ℂ
          (bundleMetricOp C.hσ_U C.wtU p q y (C.chartCoord u y)) (C.chartCoord v y))
          (chartDom C.cod) :=
        ContinuousOn.inner (𝕜 := ℂ)
          ((contDiffOn_bundleMetricOp C.hσ_U C.hw_sm p q).continuousOn.clm_apply
            (C.contDiffOn_chartCoord u).continuousOn)
          (C.contDiffOn_chartCoord v).continuousOn
      have h2 := Complex.continuous_ofReal.comp_continuousOn
        (contDiffOn_kahlerVolDensity C.hσ_U).continuousOn
      exact (h1.mul h2).continuousAt ((isOpen_chartDom C.cod).mem_nhds hxU)
    · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds (fun hm ↦ hxU (hKU hm))] with y hy
      exact (hgC_zero y hy).symm
  have hgC_int : Integrable gC :=
    hgC_cont.integrable_of_hasCompactSupport
      (hK.of_isClosed_subset isClosed_closure (closure_minimal (fun x hx ↦ by
        by_contra hnot; exact hx (hgC_zero x hnot)) hK.isClosed))
  apply Complex.ext
  · rw [bundleL2Inner_re, ← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ hgC_int]
    change _ = ∫ x, (gC x).re; simp_rw [hre_pt]
    exact hreal_part (fun z ↦ (fC z).re) (contMDiff_re_bundlePointwiseInner h hσ u v)
      (fun z hz ↦ by rw [show fC z = 0 from hzero z hz, Complex.zero_re])
  · rw [bundleL2Inner_im, ← Complex.imCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ hgC_int]
    change _ = ∫ x, (gC x).im; simp_rw [him_pt]
    exact hreal_part (fun z ↦ (fC z).im) (contMDiff_im_bundlePointwiseInner h hσ u v)
      (fun z hz ↦ by rw [show fC z = 0 from hzero z hz, Complex.zero_im])

/-- Coordinate `L²` inner product with `C.extendFromChart φ` on the left. -/
theorem bundleL2Inner_extendFromChart_left [T2Space M] {p q : ℕ}
    (φ : CoordinateSpace (2 * d) → TypeFormFiber d p q)
    (hφ_sm : ContDiff ℝ ∞ φ) (hφ_comp : HasCompactSupport φ)
    (hφ_sub : tsupport φ ⊆ chartDom C.cod) (v : BundleDolbeaultForm L ⊤ p q) :
    bundleL2Inner h hσ (C.extendFromChart φ hφ_sm hφ_comp hφ_sub) v =
      ∫ x : CoordinateSpace (2 * d),
        inner ℂ (bundleMetricOp C.hσ_U C.wtU p q x (φ x)) (C.chartCoord v x) *
          (kahlerVolDensity C.hσ_U x : ℂ) := by
  have hzero : ∀ z ∉ C.chartImage (tsupport φ),
      bundlePointwiseInner h hσ (C.extendFromChart φ hφ_sm hφ_comp hφ_sub) v z = 0 := fun z hz ↦ by
    obtain ⟨j, hj⟩ := L.exists_mem_cover z
    rw [bundlePointwiseInner_eq_of_mem h hσ _ v hj]
    have h0 : ((C.extendFromChart φ hφ_sm hφ_comp hφ_sub).localForm j).1.1 ⟨z, trivial, hj⟩ =
        (0 : SmoothForm 𝓘(ℝ, Fin d → ℂ) (⊤ ⊓ L.cover j : Opens M) ℂ (p + q)).1 ⟨z, trivial, hj⟩ :=
      C.extendFromChart_eq_zero_of_notMem φ hφ_sm hφ_comp hφ_sub j hj hz
    have hkz : kahlerPointwiseInner (isKahler_restrict (⊤ ⊓ L.cover j) hσ)
        (0 : SmoothForm 𝓘(ℝ, Fin d → ℂ) (⊤ ⊓ L.cover j : Opens M) ℂ (p + q))
        (v.localForm j).1 ⟨z, trivial, hj⟩ = 0 := by
      have hs := kahlerPointwiseInner_smul_left (isKahler_restrict (⊤ ⊓ L.cover j) hσ) 0
        (0 : SmoothForm 𝓘(ℝ, Fin d → ℂ) (⊤ ⊓ L.cover j : Opens M) ℂ (p + q))
        (v.localForm j).1 ⟨z, trivial, hj⟩
      simpa only [zero_smul, map_zero, zero_mul] using hs
    rw [kahlerPointwiseInner_congr_left _ h0, hkz, mul_zero]
  rw [C.bundleL2Inner_eq_integral_of_zero_outside _ v hφ_comp hφ_sub hzero]
  exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [C.chartCoord_extendFromChart])

/-- Coordinate `L²` inner product with `C.extendFromChart φ` on the right. -/
theorem bundleL2Inner_extendFromChart_right [T2Space M] {p q : ℕ}
    (u : BundleDolbeaultForm L ⊤ p q) (φ : CoordinateSpace (2 * d) → TypeFormFiber d p q)
    (hφ_sm : ContDiff ℝ ∞ φ) (hφ_comp : HasCompactSupport φ)
    (hφ_sub : tsupport φ ⊆ chartDom C.cod) :
    bundleL2Inner h hσ u (C.extendFromChart φ hφ_sm hφ_comp hφ_sub) =
      ∫ x : CoordinateSpace (2 * d),
        inner ℂ (bundleMetricOp C.hσ_U C.wtU p q x (C.chartCoord u x)) (φ x) *
          (kahlerVolDensity C.hσ_U x : ℂ) := by
  have hzero : ∀ z ∉ C.chartImage (tsupport φ),
      bundlePointwiseInner h hσ u (C.extendFromChart φ hφ_sm hφ_comp hφ_sub) z = 0 := fun z hz ↦ by
    obtain ⟨j, hj⟩ := L.exists_mem_cover z
    rw [bundlePointwiseInner_eq_of_mem h hσ u _ hj]
    have h0 : ((C.extendFromChart φ hφ_sm hφ_comp hφ_sub).localForm j).1.1 ⟨z, trivial, hj⟩ =
        (0 : SmoothForm 𝓘(ℝ, Fin d → ℂ) (⊤ ⊓ L.cover j : Opens M) ℂ (p + q)).1 ⟨z, trivial, hj⟩ :=
      C.extendFromChart_eq_zero_of_notMem φ hφ_sm hφ_comp hφ_sub j hj hz
    have hkz : kahlerPointwiseInner (isKahler_restrict (⊤ ⊓ L.cover j) hσ)
        (u.localForm j).1 (0 : SmoothForm 𝓘(ℝ, Fin d → ℂ) (⊤ ⊓ L.cover j : Opens M) ℂ (p + q))
        ⟨z, trivial, hj⟩ = 0 := by
      have hs := kahlerPointwiseInner_smul_right (isKahler_restrict (⊤ ⊓ L.cover j) hσ) 0
        (u.localForm j).1 (0 : SmoothForm 𝓘(ℝ, Fin d → ℂ) (⊤ ⊓ L.cover j : Opens M) ℂ (p + q))
        ⟨z, trivial, hj⟩
      simpa only [zero_smul, zero_mul] using hs
    rw [kahlerPointwiseInner_congr_right _ h0, hkz, mul_zero]
  rw [C.bundleL2Inner_eq_integral_of_zero_outside u _ hφ_comp hφ_sub hzero]
  exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [C.chartCoord_extendFromChart])

end BundleChart

end BundleChartSection

end AlgebraicGeometry.Kollar

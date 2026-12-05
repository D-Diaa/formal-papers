module

public import PaperLib.Geometry.Lie.Cohomology.Semidirect
public import PaperLib.Geometry.Manifold.LieGroupoid.Morphism
public import PaperLib.GroupTheory.GroupAction.CrossedModule.CatOneGroup

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Strict Lie 2-Groups, Smooth Crossed Modules, and Lie 2-Group Actions

This module develops the smooth theory of **strict Lie 2-groups**, **smooth crossed modules of Lie
groups**, and **smooth right actions of Lie 2-groups on Lie groupoids**, following Baez--Lauda
(2004), Baez--Schreiber (2007), Mackenzie (2005), and Loday (1982):

1. **Strict Lie 2-groups** (`LieGroupoid.LieTwoGroup`): Lie groupoids `G₁ ⇉ G₀` whose object and
   arrow manifolds are smooth real Lie groups such that source `src`, target `tgt`, unit `unit`,
   and composable partial multiplication `mul` are group homomorphisms (equivalently satisfying the
   middle-four interchange law `mul (a₁ * a₂) (b₁ * b₂) = mul a₁ b₁ * mul a₂ b₂`). We derive the
   canonical `IsCatOneGroup` bridge (`toIsCatOneGroup`), the explicit group-theoretic formulas for
   vertical composition (`mul_eq_vertComp`) and groupoid inversion (`inv_eq_vertInv`),
   multiplicative compatibility of groupoid inversion (`inv_mul_group`), and smooth functoriality
   of group multiplication and group inversion (`mulMorphism`, `groupInvMorphism`).
2. **Morphisms of Lie 2-groups** (`LieGroupoid.LieTwoGroup.Morphism`): smooth groupoid functors
   whose object and arrow maps are group homomorphisms, with identity, composition, and the
   forgetful `CatOneGroupHom` functor (`toCatOneGroupHom`).
3. **Smooth crossed modules of Lie groups** (`LieGroupoid.SmoothCrossedModule`): smooth
   automorphism actions `act : SmoothAutHom IG G IH H` paired with smooth boundary homomorphisms
   `bdy : ContMDiffMonoidMorphism IH IG ∞ H G` satisfying equivariance
   `bdy (act g h) = g * bdy h * g⁻¹` and the Peiffer identity `act (bdy h₁) h₂ = h₁ * h₂ * h₁⁻¹`,
   together with the canonical semidirect Lie 2-group `SmoothCrossedModule.toLieTwoGroup`
   (`H ⋊ G ⇉ G`), conjugation crossed modules (`SmoothCrossedModule.conj`), and discrete Lie
   2-groups (`LieTwoGroup.discrete`).
4. **Smooth right actions of Lie 2-groups** (`LieGroupoid.LieTwoGroup.RightAction`):
   jointly smooth right Lie group actions on objects and arrows assembling into a smooth Lie
   groupoid morphism `𝔼 × 𝔾 → 𝔼`, right-translation diffeomorphisms, equivariant morphisms, and a
   genuinely non-abelian 2-dimensional affine Lie 2-group witness on `ℝ ⋊ ℝ`.

## Main declarations

* `LieGroupoid.LieTwoGroup`, `LieGroupoid.LieTwoGroup.toIsCatOneGroup`,
  `LieGroupoid.LieTwoGroup.mul_eq_vertComp`, `LieGroupoid.LieTwoGroup.inv_eq_vertInv`,
  `LieGroupoid.LieTwoGroup.inv_mul_group`, `LieGroupoid.LieTwoGroup.mulMorphism`,
  `LieGroupoid.LieTwoGroup.groupInvMorphism`.
* `LieGroupoid.LieTwoGroup.Morphism`, `LieGroupoid.LieTwoGroup.Morphism.id`,
  `LieGroupoid.LieTwoGroup.Morphism.comp`, `LieGroupoid.LieTwoGroup.Morphism.toCatOneGroupHom`,
  `LieGroupoid.LieTwoGroup.discrete`.
* `LieGroupoid.SmoothCrossedModule`, `LieGroupoid.SmoothCrossedModule.toLieGroupoid`,
  `LieGroupoid.SmoothCrossedModule.toLieTwoGroup`, `LieGroupoid.SmoothCrossedModule.conj`.
* `LieGroupoid.LieTwoGroup.RightAction`, `LieGroupoid.LieTwoGroup.RightAction.actionMorphism`,
  `LieGroupoid.LieTwoGroup.RightAction.EquivariantMorphism`,
  `LieGroupoid.LieTwoGroup.rightActionProd`,
  `LieGroupoid.exists_noncomm_smoothCrossedModule_lieTwoGroup`.
-/

public section

open Function Manifold Set Topology PaperLib
open scoped ContDiff LieGroup Manifold

universe u₁ v₁ w₁ z₁ u₂ v₂ w₂ z₂ u₃ v₃ w₃ z₃

namespace LieGroupoid

/-! ### 0. Submersion stability under precomposition by diffeomorphisms -/

private theorem isSubmersionOfComplement_comp_diffeomorph
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E₁ H₁ : Type u₁} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
    {I₁ : ModelWithCorners ℝ E₁ H₁}
    {E₂ H₂ : Type v₁} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
    {I₂ : ModelWithCorners ℝ E₂ H₂}
    {M : Type w₁} [TopologicalSpace M] [ChartedSpace H₁ M] [IsManifold I₁ ∞ M]
    {M' : Type z₁} [TopologicalSpace M'] [ChartedSpace H₁ M']
    {N : Type w₂} [TopologicalSpace N] [ChartedSpace H₂ N]
    {f : M' → N} (hf : Manifold.IsSubmersionOfComplement F I₁ I₂ ∞ f)
    (φ : M ≃ₘ^∞⟮I₁, I₁⟯ M') :
    Manifold.IsSubmersionOfComplement F I₁ I₂ ∞ (f ∘ φ) := by
  refine Manifold.isSubmersionOfComplement_iff.mpr fun x ↦ ?_
  have hF := Manifold.isSubmersionOfComplement_iff.mp hf (φ x)
  let domChart' : OpenPartialHomeomorph M H₁ :=
    { toFun := hF.domChart ∘ φ
      invFun := φ.symm ∘ hF.domChart.symm
      source := φ ⁻¹' hF.domChart.source
      target := hF.domChart.target
      map_source' := fun _ hy ↦ hF.domChart.map_source hy
      map_target' := fun _ hy ↦ by
        simp only [mem_preimage, comp_apply, Diffeomorph.apply_symm_apply]
        exact hF.domChart.map_target hy
      left_inv' := fun y hy ↦ by
        simp only [comp_apply, hF.domChart.left_inv hy, Diffeomorph.symm_apply_apply]
      right_inv' := fun y hy ↦ by
        simp only [comp_apply, Diffeomorph.apply_symm_apply, hF.domChart.right_inv hy]
      open_source := hF.domChart.open_source.preimage φ.continuous
      open_target := hF.domChart.open_target
      continuousOn_toFun := hF.domChart.continuousOn.comp φ.continuous.continuousOn fun _ hy ↦ hy
      continuousOn_invFun := φ.symm.continuous.continuousOn.comp hF.domChart.continuousOn_symm
        (mapsTo_univ _ _) }
  have hx' : x ∈ domChart'.source := hF.mem_domChart_source
  have hmem' : domChart' ∈ IsManifold.maximalAtlas I₁ ∞ M := by
    rw [IsManifold.mem_maximalAtlas_iff_contMDiffOn]
    refine ⟨(contMDiffOn_of_mem_maximalAtlas hF.domChart_mem_maximalAtlas).comp
        φ.contMDiff.contMDiffOn (fun _ hy ↦ hy), ?_⟩
    exact (φ.symm.contMDiff.contMDiffOn (s := univ)).comp
      (contMDiffOn_symm_of_mem_maximalAtlas hF.domChart_mem_maximalAtlas) (mapsTo_univ _ _)
  refine Manifold.IsSubmersionAtOfComplement.mk_of_continuousAt
    (hF.contMDiffAt.continuousAt.comp φ.continuous.continuousAt) hF.equiv
    domChart' hF.codChart hx' hF.mem_codChart_source hmem' hF.codChart_mem_maximalAtlas ?_
  intro v hv
  have hv_tgt : v ∈ (hF.domChart.extend I₁).target := hv
  have hsymm : φ ((domChart'.extend I₁).symm v) = (hF.domChart.extend I₁).symm v :=
    Diffeomorph.apply_symm_apply φ _
  change (hF.codChart.extend I₂) (f (φ ((domChart'.extend I₁).symm v))) = (Prod.fst ∘ hF.equiv) v
  rw [hsymm]
  exact hF.writtenInCharts hv_tgt

private theorem isSubmersionOfComplement_snd_prod'
    {E₁ H₁ : Type u₁} {E₂ H₂ : Type v₁}
    {M₁ : Type w₁} {M₂ : Type z₁}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [TopologicalSpace H₁] [TopologicalSpace H₂]
    {I₁ : ModelWithCorners ℝ E₁ H₁} {I₂ : ModelWithCorners ℝ E₂ H₂}
    [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁]
    [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂] :
    Manifold.IsSubmersionOfComplement E₁ (I₁.prod I₂) I₂ ∞ (@Prod.snd M₁ M₂) := by
  refine Manifold.isSubmersionOfComplement_iff.2 fun p ↦ ?_
  refine Manifold.IsSubmersionAtOfComplement.mk_of_continuousAt continuous_snd.continuousAt
    (ContinuousLinearEquiv.prodComm ℝ E₁ E₂)
    (chartAt (ModelProd H₁ H₂) p) (chartAt H₂ p.2)
    (mem_chart_source _ p) (mem_chart_source _ p.2)
    (IsManifold.chart_mem_maximalAtlas p) (IsManifold.chart_mem_maximalAtlas p.2)
    (fun v hv ↦ ?_)
  rw [← extChartAt, ← extChartAt] at *
  rw [extChartAt_prod] at hv ⊢
  exact (extChartAt I₂ p.2).right_inv hv.2

/-! ### 1. Strict Lie 2-groups and Loday's $\mathrm{cat}^1$-group bridge -/

section LieTwoGroup

variable {EG₀ HG₀ : Type u₁} [NormedAddCommGroup EG₀] [NormedSpace ℝ EG₀]
  [TopologicalSpace HG₀] (IG₀ : ModelWithCorners ℝ EG₀ HG₀)
  {EG₁ HG₁ : Type v₁} [NormedAddCommGroup EG₁] [NormedSpace ℝ EG₁]
  [TopologicalSpace HG₁] (IG₁ : ModelWithCorners ℝ EG₁ HG₁)
  (G₀ : Type w₁) [TopologicalSpace G₀] [ChartedSpace HG₀ G₀] [Group G₀] [LieGroup IG₀ ∞ G₀]
  (G₁ : Type z₁) [TopologicalSpace G₁] [ChartedSpace HG₁ G₁] [Group G₁] [LieGroup IG₁ ∞ G₁]

/-- A strict Lie 2-group `G₁ ⇉ G₀`: a Lie groupoid whose object space `G₀` and arrow space `G₁`
are smooth real Lie groups such that `src`, `tgt`, and `unit` preserve group multiplication and
partial composition satisfies the middle-four interchange law with group multiplication. -/
structure LieTwoGroup extends LieGroupoid IG₀ IG₁ G₀ G₁ where
  /-- Source preserves group multiplication: `src (k₁ * k₂) = src k₁ * src k₂`. -/
  map_mul_src (k₁ k₂ : G₁) : src (k₁ * k₂) = src k₁ * src k₂
  /-- Target preserves group multiplication: `tgt (k₁ * k₂) = tgt k₁ * tgt k₂`. -/
  map_mul_tgt (k₁ k₂ : G₁) : tgt (k₁ * k₂) = tgt k₁ * tgt k₂
  /-- Unit section preserves group multiplication: `unit (g₁ * g₂) = unit g₁ * unit g₂`. -/
  map_mul_unit (g₁ g₂ : G₀) : unit (g₁ * g₂) = unit g₁ * unit g₂
  /-- Middle-four interchange law between partial composition `mul` and group multiplication `*`. -/
  mul_interchange {a₁ b₁ a₂ b₂ : G₁} (h₁ : src a₁ = tgt b₁) (h₂ : src a₂ = tgt b₂) :
    mul (a₁ * a₂) (b₁ * b₂) = mul a₁ b₁ * mul a₂ b₂

end LieTwoGroup

namespace LieTwoGroup

section Basic

variable {EG₀ HG₀ : Type u₁} [NormedAddCommGroup EG₀] [NormedSpace ℝ EG₀]
  [TopologicalSpace HG₀] {IG₀ : ModelWithCorners ℝ EG₀ HG₀}
  {EG₁ HG₁ : Type v₁} [NormedAddCommGroup EG₁] [NormedSpace ℝ EG₁]
  [TopologicalSpace HG₁] {IG₁ : ModelWithCorners ℝ EG₁ HG₁}
  {G₀ : Type w₁} [TopologicalSpace G₀] [ChartedSpace HG₀ G₀] [Group G₀] [LieGroup IG₀ ∞ G₀]
  {G₁ : Type z₁} [TopologicalSpace G₁] [ChartedSpace HG₁ G₁] [Group G₁] [LieGroup IG₁ ∞ G₁]
  (𝔾 : LieTwoGroup IG₀ IG₁ G₀ G₁)

/-- Source map of a Lie 2-group packaged as a group homomorphism `G₁ →* G₀`. -/
def srcMonoidHom : G₁ →* G₀ :=
  MonoidHom.mk' 𝔾.src 𝔾.map_mul_src

/-- Target map of a Lie 2-group packaged as a group homomorphism `G₁ →* G₀`. -/
def tgtMonoidHom : G₁ →* G₀ :=
  MonoidHom.mk' 𝔾.tgt 𝔾.map_mul_tgt

/-- Unit map of a Lie 2-group packaged as a group homomorphism `G₀ →* G₁`. -/
def unitMonoidHom : G₀ →* G₁ :=
  MonoidHom.mk' 𝔾.unit 𝔾.map_mul_unit

@[simp] theorem srcMonoidHom_apply (k : G₁) : 𝔾.srcMonoidHom k = 𝔾.src k := by rfl

@[simp] theorem tgtMonoidHom_apply (k : G₁) : 𝔾.tgtMonoidHom k = 𝔾.tgt k := by rfl

@[simp] theorem unitMonoidHom_apply (g : G₀) : 𝔾.unitMonoidHom g = 𝔾.unit g := by rfl

@[simp] theorem src_one : 𝔾.src 1 = 1 := 𝔾.srcMonoidHom.map_one

@[simp] theorem tgt_one : 𝔾.tgt 1 = 1 := 𝔾.tgtMonoidHom.map_one

@[simp] theorem unit_one : 𝔾.unit 1 = 1 := 𝔾.unitMonoidHom.map_one

@[simp] theorem src_group_inv (k : G₁) : 𝔾.src k⁻¹ = (𝔾.src k)⁻¹ := 𝔾.srcMonoidHom.map_inv k

@[simp] theorem tgt_group_inv (k : G₁) : 𝔾.tgt k⁻¹ = (𝔾.tgt k)⁻¹ := 𝔾.tgtMonoidHom.map_inv k

@[simp] theorem unit_group_inv (g : G₀) : 𝔾.unit g⁻¹ = (𝔾.unit g)⁻¹ := 𝔾.unitMonoidHom.map_inv g

/-- Source map packaged as a `ContMDiffMonoidMorphism`. -/
def srcContMDiffMonoidMorphism : ContMDiffMonoidMorphism IG₁ IG₀ ∞ G₁ G₀ where
  toMonoidHom := 𝔾.srcMonoidHom
  contMDiff_toFun := 𝔾.contMDiff_src

/-- Target map packaged as a `ContMDiffMonoidMorphism`. -/
def tgtContMDiffMonoidMorphism : ContMDiffMonoidMorphism IG₁ IG₀ ∞ G₁ G₀ where
  toMonoidHom := 𝔾.tgtMonoidHom
  contMDiff_toFun := 𝔾.contMDiff_tgt

/-- Unit map packaged as a `ContMDiffMonoidMorphism`. -/
def unitContMDiffMonoidMorphism : ContMDiffMonoidMorphism IG₀ IG₁ ∞ G₀ G₁ where
  toMonoidHom := 𝔾.unitMonoidHom
  contMDiff_toFun := 𝔾.contMDiff_unit

/-- For `x ∈ ker(src)` and `y ∈ ker(tgt)`, partial composition coincides with group multiplication
`mul x y = x * y`. -/
theorem mul_eq_group_mul_of_src_eq_one_of_tgt_eq_one {x y : G₁}
    (hx : 𝔾.src x = 1) (hy : 𝔾.tgt y = 1) : 𝔾.mul x y = x * y := by
  have hx1 : 𝔾.mul x 1 = x := by
    rw [← 𝔾.unit_one, ← hx, 𝔾.mul_unit_right]
  have h1y : 𝔾.mul 1 y = y := by
    rw [← 𝔾.unit_one, ← hy, 𝔾.mul_unit_left]
  calc
    𝔾.mul x y = 𝔾.mul (x * 1) (1 * y) := by rw [mul_one, one_mul]
    _ = 𝔾.mul x 1 * 𝔾.mul 1 y :=
        𝔾.mul_interchange (hx.trans 𝔾.tgt_one.symm) (𝔾.src_one.trans hy.symm)
    _ = x * y := by rw [hx1, h1y]

/-- Every strict Lie 2-group induces Loday's `IsCatOneGroup` structure on
`(srcMonoidHom, tgtMonoidHom, unitMonoidHom)`. -/
theorem toIsCatOneGroup :
    IsCatOneGroup 𝔾.srcMonoidHom 𝔾.tgtMonoidHom 𝔾.unitMonoidHom where
  source_embed := 𝔾.src_unit
  target_embed := 𝔾.tgt_unit
  commute_ker x y hx hy := by
    have hxs : 𝔾.src x = 1 := hx
    have hyt : 𝔾.tgt y = 1 := hy
    have hx1 : 𝔾.mul x 1 = x := by rw [← 𝔾.unit_one, ← hxs, 𝔾.mul_unit_right]
    have h1y : 𝔾.mul 1 y = y := by rw [← 𝔾.unit_one, ← hyt, 𝔾.mul_unit_left]
    have hxy := 𝔾.mul_eq_group_mul_of_src_eq_one_of_tgt_eq_one hxs hyt
    have hyx : 𝔾.mul x y = y * x := by
      calc
        𝔾.mul x y = 𝔾.mul (1 * x) (y * 1) := by rw [one_mul, mul_one]
        _ = 𝔾.mul 1 y * 𝔾.mul x 1 :=
            𝔾.mul_interchange (𝔾.src_one.trans hyt.symm) (hxs.trans 𝔾.tgt_one.symm)
        _ = y * x := by rw [h1y, hx1]
    exact hxy.symm.trans hyx

/-- In any Lie 2-group, composable partial multiplication is given in terms of the group law by
`mul a b = a * (unit (src a))⁻¹ * b`. -/
theorem mul_eq_vertComp {a b : G₁} (hab : 𝔾.src a = 𝔾.tgt b) :
    𝔾.mul a b = a * (𝔾.unit (𝔾.src a))⁻¹ * b := by
  let g : G₀ := 𝔾.src a
  have ha_ker : 𝔾.src (a * (𝔾.unit g)⁻¹) = 1 := by
    rw [𝔾.map_mul_src, 𝔾.src_group_inv, 𝔾.src_unit, mul_inv_cancel]
  have h1 : 𝔾.src (𝔾.unit g) = 𝔾.tgt b := by
    rw [𝔾.src_unit]
    exact hab
  have h2 : 𝔾.mul (𝔾.unit g) b = b := by
    have hg : g = 𝔾.tgt b := hab
    rw [hg, 𝔾.mul_unit_left]
  have ha1 : 𝔾.mul (a * (𝔾.unit g)⁻¹) 1 = a * (𝔾.unit g)⁻¹ := by
    rw [← 𝔾.unit_one, ← ha_ker, 𝔾.mul_unit_right]
  calc
    𝔾.mul a b = 𝔾.mul ((a * (𝔾.unit g)⁻¹) * 𝔾.unit g) (1 * b) := by
      rw [inv_mul_cancel_right, one_mul]
    _ = 𝔾.mul (a * (𝔾.unit g)⁻¹) 1 * 𝔾.mul (𝔾.unit g) b :=
      𝔾.mul_interchange (ha_ker.trans 𝔾.tgt_one.symm) h1
    _ = a * (𝔾.unit g)⁻¹ * b := by rw [ha1, h2]

/-- In any Lie 2-group, groupoid inversion is given in terms of group operations by
`inv a = unit (src a) * a⁻¹ * unit (tgt a)`. -/
theorem inv_eq_vertInv (a : G₁) :
    𝔾.inv a = 𝔾.unit (𝔾.src a) * a⁻¹ * 𝔾.unit (𝔾.tgt a) := by
  let v : G₁ := 𝔾.unit (𝔾.src a) * a⁻¹ * 𝔾.unit (𝔾.tgt a)
  have htv : 𝔾.tgt v = 𝔾.src a := by
    simp only [v, 𝔾.map_mul_tgt, 𝔾.tgt_group_inv, 𝔾.tgt_unit, inv_mul_cancel_right]
  refine 𝔾.toLieGroupoid.mul_left_cancel (by simp) htv.symm ?_
  rw [𝔾.mul_inv_right, 𝔾.mul_eq_vertComp htv.symm]
  simp only [v]
  group

/-- Groupoid inversion preserves the group identity: `inv 1 = 1`. -/
@[simp]
theorem inv_one : 𝔾.inv 1 = 1 := by
  rw [𝔾.inv_eq_vertInv, 𝔾.src_one, 𝔾.tgt_one, 𝔾.unit_one, _root_.inv_one, mul_one, mul_one]

/-- Groupoid inversion is a group homomorphism on `G₁`: `inv (k₁ * k₂) = inv k₁ * inv k₂`. -/
theorem inv_mul_group (k₁ k₂ : G₁) : 𝔾.inv (k₁ * k₂) = 𝔾.inv k₁ * 𝔾.inv k₂ := by
  have hc1 : 𝔾.src k₁ = 𝔾.tgt (𝔾.inv k₁) := (𝔾.tgt_inv k₁).symm
  have hc2 : 𝔾.src k₂ = 𝔾.tgt (𝔾.inv k₂) := (𝔾.tgt_inv k₂).symm
  have hc12 : 𝔾.src (k₁ * k₂) = 𝔾.tgt (𝔾.inv k₁ * 𝔾.inv k₂) := by
    rw [𝔾.map_mul_src, 𝔾.map_mul_tgt, hc1, hc2]
  refine 𝔾.toLieGroupoid.mul_left_cancel (by simp) hc12 ?_
  rw [𝔾.mul_inv_right, 𝔾.mul_interchange hc1 hc2, 𝔾.mul_inv_right, 𝔾.mul_inv_right,
    ← 𝔾.map_mul_unit, ← 𝔾.map_mul_tgt]

/-- Group inversion preserves composable groupoid multiplication:
`(mul a b)⁻¹ = mul a⁻¹ b⁻¹`. -/
theorem group_inv_mul {a b : G₁} (hab : 𝔾.src a = 𝔾.tgt b) :
    (𝔾.mul a b)⁻¹ = 𝔾.mul a⁻¹ b⁻¹ := by
  have hab_inv : 𝔾.src a⁻¹ = 𝔾.tgt b⁻¹ := by
    rw [𝔾.src_group_inv, 𝔾.tgt_group_inv, hab]
  have h11 : 𝔾.mul 1 1 = 1 := by
    simpa [𝔾.tgt_one, 𝔾.unit_one] using 𝔾.mul_unit_left (1 : G₁)
  refine _root_.mul_left_cancel (a := 𝔾.mul a b) ?_
  rw [mul_inv_cancel, ← 𝔾.mul_interchange hab hab_inv, mul_inv_cancel, mul_inv_cancel, h11]

/-- Group multiplication on `𝔾` as a smooth Lie groupoid morphism `𝔾 × 𝔾 → 𝔾`. -/
def mulMorphism : (𝔾.toLieGroupoid.prod 𝔾.toLieGroupoid).Morphism 𝔾.toLieGroupoid where
  mapObj p := p.1 * p.2
  mapHom q := q.1 * q.2
  contMDiff_mapObj := contMDiff_mul IG₀ ∞
  contMDiff_mapHom := contMDiff_mul IG₁ ∞
  map_src q := by rw [prod_src]; exact 𝔾.map_mul_src q.1 q.2
  map_tgt q := by rw [prod_tgt]; exact 𝔾.map_mul_tgt q.1 q.2
  map_unit p := by rw [prod_unit]; exact (𝔾.map_mul_unit p.1 p.2).symm
  map_mul h := by
    rw [prod_mul]
    rw [prod_src, prod_tgt] at h
    exact (𝔾.mul_interchange (congrArg Prod.fst h) (congrArg Prod.snd h)).symm

@[simp]
theorem mulMorphism_mapObj (p : G₀ × G₀) : 𝔾.mulMorphism.mapObj p = p.1 * p.2 := by rfl

@[simp]
theorem mulMorphism_mapHom (q : G₁ × G₁) : 𝔾.mulMorphism.mapHom q = q.1 * q.2 := by rfl

/-- Group inversion `(·)⁻¹` on `𝔾` as a smooth Lie groupoid morphism `𝔾 → 𝔾`. -/
def groupInvMorphism : 𝔾.toLieGroupoid.Morphism 𝔾.toLieGroupoid where
  mapObj g := g⁻¹
  mapHom k := k⁻¹
  contMDiff_mapObj := _root_.contMDiff_inv IG₀ ∞
  contMDiff_mapHom := _root_.contMDiff_inv IG₁ ∞
  map_src k := 𝔾.src_group_inv k
  map_tgt k := 𝔾.tgt_group_inv k
  map_unit g := (𝔾.unit_group_inv g).symm
  map_mul h := 𝔾.group_inv_mul h

@[simp]
theorem groupInvMorphism_mapObj (g : G₀) : 𝔾.groupInvMorphism.mapObj g = g⁻¹ := by rfl

@[simp]
theorem groupInvMorphism_mapHom (k : G₁) : 𝔾.groupInvMorphism.mapHom k = k⁻¹ := by rfl

end Basic

/-! ### 2. Morphisms of strict Lie 2-groups and discrete Lie 2-groups -/

section Morphisms

variable {EG₀ HG₀ : Type u₁} [NormedAddCommGroup EG₀] [NormedSpace ℝ EG₀]
  [TopologicalSpace HG₀] {IG₀ : ModelWithCorners ℝ EG₀ HG₀}
  {EG₁ HG₁ : Type v₁} [NormedAddCommGroup EG₁] [NormedSpace ℝ EG₁]
  [TopologicalSpace HG₁] {IG₁ : ModelWithCorners ℝ EG₁ HG₁}
  {G₀ : Type w₁} [TopologicalSpace G₀] [ChartedSpace HG₀ G₀] [Group G₀] [LieGroup IG₀ ∞ G₀]
  {G₁ : Type z₁} [TopologicalSpace G₁] [ChartedSpace HG₁ G₁] [Group G₁] [LieGroup IG₁ ∞ G₁]
  {EH₀ HH₀ : Type u₂} [NormedAddCommGroup EH₀] [NormedSpace ℝ EH₀]
  [TopologicalSpace HH₀] {IH₀ : ModelWithCorners ℝ EH₀ HH₀}
  {EH₁ HH₁ : Type v₂} [NormedAddCommGroup EH₁] [NormedSpace ℝ EH₁]
  [TopologicalSpace HH₁] {IH₁ : ModelWithCorners ℝ EH₁ HH₁}
  {H₀ : Type w₂} [TopologicalSpace H₀] [ChartedSpace HH₀ H₀] [Group H₀] [LieGroup IH₀ ∞ H₀]
  {H₁ : Type z₂} [TopologicalSpace H₁] [ChartedSpace HH₁ H₁] [Group H₁] [LieGroup IH₁ ∞ H₁]

/-- A smooth morphism of strict Lie 2-groups `𝔾 → ℍ`: a smooth Lie groupoid morphism whose object
and arrow components are group homomorphisms. -/
@[ext]
structure Morphism (𝔾 : LieTwoGroup IG₀ IG₁ G₀ G₁) (ℍ : LieTwoGroup IH₀ IH₁ H₀ H₁)
    extends 𝔾.toLieGroupoid.Morphism ℍ.toLieGroupoid where
  /-- Object map preserves group multiplication. -/
  map_mul_obj (g₁ g₂ : G₀) : mapObj (g₁ * g₂) = mapObj g₁ * mapObj g₂
  /-- Arrow map preserves group multiplication. -/
  map_mul_hom (k₁ k₂ : G₁) : mapHom (k₁ * k₂) = mapHom k₁ * mapHom k₂

namespace Morphism

variable {𝔾 : LieTwoGroup IG₀ IG₁ G₀ G₁} {ℍ : LieTwoGroup IH₀ IH₁ H₀ H₁}

/-- Object-level group homomorphism of a Lie 2-group morphism. -/
def objMonoidHom (F : 𝔾.Morphism ℍ) : G₀ →* H₀ :=
  MonoidHom.mk' F.mapObj F.map_mul_obj

/-- Arrow-level group homomorphism of a Lie 2-group morphism. -/
def homMonoidHom (F : 𝔾.Morphism ℍ) : G₁ →* H₁ :=
  MonoidHom.mk' F.mapHom F.map_mul_hom

@[simp] theorem objMonoidHom_apply (F : 𝔾.Morphism ℍ) (g : G₀) :
    F.objMonoidHom g = F.mapObj g := by rfl

@[simp] theorem homMonoidHom_apply (F : 𝔾.Morphism ℍ) (k : G₁) :
    F.homMonoidHom k = F.mapHom k := by rfl

/-- Underlying `CatOneGroupHom` of a Lie 2-group morphism. -/
def toCatOneGroupHom (F : 𝔾.Morphism ℍ) :
    CatOneGroupHom 𝔾.srcMonoidHom 𝔾.tgtMonoidHom 𝔾.unitMonoidHom
      ℍ.srcMonoidHom ℍ.tgtMonoidHom ℍ.unitMonoidHom where
  homTotal := F.homMonoidHom
  homBase := F.objMonoidHom
  comm_source' := F.map_src
  comm_target' := F.map_tgt
  comm_embed' := F.map_unit

/-- Identity morphism on a strict Lie 2-group. -/
def id (𝔾 : LieTwoGroup IG₀ IG₁ G₀ G₁) : 𝔾.Morphism 𝔾 where
  toMorphism := LieGroupoid.Morphism.id 𝔾.toLieGroupoid
  map_mul_obj _ _ := by simp
  map_mul_hom _ _ := by simp

@[simp]
theorem id_toMorphism (𝔾 : LieTwoGroup IG₀ IG₁ G₀ G₁) :
    (Morphism.id 𝔾).toMorphism = LieGroupoid.Morphism.id 𝔾.toLieGroupoid := by rfl

/-- Composition of strict Lie 2-group morphisms. -/
def comp
    {EK₀ HK₀ : Type u₃} [NormedAddCommGroup EK₀] [NormedSpace ℝ EK₀]
    [TopologicalSpace HK₀] {IK₀ : ModelWithCorners ℝ EK₀ HK₀}
    {EK₁ HK₁ : Type v₃} [NormedAddCommGroup EK₁] [NormedSpace ℝ EK₁]
    [TopologicalSpace HK₁] {IK₁ : ModelWithCorners ℝ EK₁ HK₁}
    {K₀ : Type w₃} [TopologicalSpace K₀] [ChartedSpace HK₀ K₀] [Group K₀] [LieGroup IK₀ ∞ K₀]
    {K₁ : Type z₃} [TopologicalSpace K₁] [ChartedSpace HK₁ K₁] [Group K₁] [LieGroup IK₁ ∞ K₁]
    {𝕂 : LieTwoGroup IK₀ IK₁ K₀ K₁}
    (G : ℍ.Morphism 𝕂) (F : 𝔾.Morphism ℍ) : 𝔾.Morphism 𝕂 where
  toMorphism := G.toMorphism.comp F.toMorphism
  map_mul_obj g₁ g₂ := by simp [F.map_mul_obj, G.map_mul_obj]
  map_mul_hom k₁ k₂ := by simp [F.map_mul_hom, G.map_mul_hom]

@[simp]
theorem comp_toMorphism
    {EK₀ HK₀ : Type u₃} [NormedAddCommGroup EK₀] [NormedSpace ℝ EK₀]
    [TopologicalSpace HK₀] {IK₀ : ModelWithCorners ℝ EK₀ HK₀}
    {EK₁ HK₁ : Type v₃} [NormedAddCommGroup EK₁] [NormedSpace ℝ EK₁]
    [TopologicalSpace HK₁] {IK₁ : ModelWithCorners ℝ EK₁ HK₁}
    {K₀ : Type w₃} [TopologicalSpace K₀] [ChartedSpace HK₀ K₀] [Group K₀] [LieGroup IK₀ ∞ K₀]
    {K₁ : Type z₃} [TopologicalSpace K₁] [ChartedSpace HK₁ K₁] [Group K₁] [LieGroup IK₁ ∞ K₁]
    {𝕂 : LieTwoGroup IK₀ IK₁ K₀ K₁}
    (G : ℍ.Morphism 𝕂) (F : 𝔾.Morphism ℍ) :
    (G.comp F).toMorphism = G.toMorphism.comp F.toMorphism := by rfl

@[simp]
theorem comp_id (F : 𝔾.Morphism ℍ) : F.comp (Morphism.id 𝔾) = F := by
  ext <;> simp

@[simp]
theorem id_comp (F : 𝔾.Morphism ℍ) : (Morphism.id ℍ).comp F = F := by
  ext <;> simp

end Morphism

/-- Discrete Lie 2-group `G ⇉ G` associated to any smooth real Lie group `G`. -/
def discrete
    {EG HG : Type u₁} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
    [TopologicalSpace HG] (IG : ModelWithCorners ℝ EG HG)
    (G : Type w₁) [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup IG ∞ G] :
    LieTwoGroup IG IG G G where
  toLieGroupoid := LieGroupoid.discrete IG G
  map_mul_src _ _ := by simp
  map_mul_tgt _ _ := by simp
  map_mul_unit _ _ := by simp
  mul_interchange _ _ := by simp

@[simp]
theorem discrete_toLieGroupoid
    {EG HG : Type u₁} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
    [TopologicalSpace HG] (IG : ModelWithCorners ℝ EG HG)
    (G : Type w₁) [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup IG ∞ G] :
    (discrete IG G).toLieGroupoid = LieGroupoid.discrete IG G := by rfl

end Morphisms

end LieTwoGroup

/-! ### 3. Smooth crossed modules of Lie groups and associated Lie 2-groups -/

section SmoothCrossedModule

variable {EG HG : Type u₁} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  [TopologicalSpace HG] (IG : ModelWithCorners ℝ EG HG)
  {EH HH : Type v₁} [NormedAddCommGroup EH] [NormedSpace ℝ EH]
  [TopologicalSpace HH] (IH : ModelWithCorners ℝ EH HH)
  (G : Type w₁) [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup IG ∞ G]
  (H : Type z₁) [TopologicalSpace H] [ChartedSpace HH H] [Group H] [LieGroup IH ∞ H]

/-- A smooth crossed module `(G, H, bdy, act)` of real Lie groups consists of a smooth automorphism
action `act : G → Aut(H)` and a smooth group homomorphism `bdy : H → G` satisfying equivariance
`bdy (act g h) = g * bdy h * g⁻¹` and the Peiffer identity `act (bdy h₁) h₂ = h₁ * h₂ * h₁⁻¹`. -/
structure SmoothCrossedModule where
  /-- Smooth automorphism action `α : G → Aut(H)`. -/
  act : LieCohomology.SmoothAutHom IG G IH H
  /-- Smooth boundary group homomorphism `∂ : H → G`. -/
  bdy : ContMDiffMonoidMorphism IH IG ∞ H G
  /-- Equivariance of `bdy` with respect to conjugation in `G`. -/
  bdy_act (g : G) (h : H) : bdy (act g h) = g * bdy h * g⁻¹
  /-- Peiffer identity relating `act (bdy h₁)` to conjugation by `h₁` in `H`. -/
  peiffer (h₁ h₂ : H) : act (bdy h₁) h₂ = h₁ * h₂ * h₁⁻¹

end SmoothCrossedModule

namespace SmoothCrossedModule

section Construction

variable {EG HG : Type u₁} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  {EH HH : Type v₁} [NormedAddCommGroup EH] [NormedSpace ℝ EH]
  [TopologicalSpace HH] {IH : ModelWithCorners ℝ EH HH}
  {G : Type w₁} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup IG ∞ G]
  {H : Type z₁} [TopologicalSpace H] [ChartedSpace HH H] [Group H] [LieGroup IH ∞ H]
  (C : SmoothCrossedModule IG IH G H)

omit [LieGroup IG ∞ G] [LieGroup IH ∞ H] in
/-- Right-multiplied form `bdy (act g h) * g = g * bdy h` of boundary equivariance. -/
theorem bdy_act_mul (g : G) (h : H) : C.bdy (C.act g h) * g = g * C.bdy h := by
  rw [C.bdy_act, inv_mul_cancel_right]

omit [LieGroup IG ∞ G] [LieGroup IH ∞ H] in
/-- Right-multiplied form `act (bdy h₁) h₂ * h₁ = h₁ * h₂` of the Peiffer identity. -/
theorem peiffer_mul (h₁ h₂ : H) : C.act (C.bdy h₁) h₂ * h₁ = h₁ * h₂ := by
  rw [C.peiffer, inv_mul_cancel_right]

omit [LieGroup IG ∞ G] [LieGroup IH ∞ H] in
/-- Elements in the kernel of `bdy` are central in `H`. -/
theorem commute_of_bdy_eq_one {h₁ : H} (hh₁ : C.bdy h₁ = 1) (h₂ : H) : Commute h₁ h₂ := by
  have hp := C.peiffer_mul h₁ h₂
  rw [hh₁, map_one, MulAut.one_apply] at hp
  exact hp.symm

/-- Smooth involutive inversion `(h, g) ↦ (h⁻¹, bdy h * g)` on `SemidirectLieGroup C.act` as a
manifold diffeomorphism. -/
def invSemidirectDiffeomorph :
    LieCohomology.SemidirectLieGroup C.act ≃ₘ^∞⟮IH.prod IG, IH.prod IG⟯
      LieCohomology.SemidirectLieGroup C.act where
  toFun p := (LieCohomology.SemidirectLieGroup.toProdEquiv C.act).symm
    (((LieCohomology.SemidirectLieGroup.toProdEquiv C.act p).1)⁻¹,
     C.bdy (LieCohomology.SemidirectLieGroup.toProdEquiv C.act p).1 *
       (LieCohomology.SemidirectLieGroup.toProdEquiv C.act p).2)
  invFun p := (LieCohomology.SemidirectLieGroup.toProdEquiv C.act).symm
    (((LieCohomology.SemidirectLieGroup.toProdEquiv C.act p).1)⁻¹,
     C.bdy (LieCohomology.SemidirectLieGroup.toProdEquiv C.act p).1 *
       (LieCohomology.SemidirectLieGroup.toProdEquiv C.act p).2)
  left_inv p := LieCohomology.SemidirectLieGroup.ext C.act (_root_.inv_inv _) (by
    change C.bdy p.1⁻¹ * (C.bdy p.1 * p.2) = p.2
    rw [map_inv, inv_mul_cancel_left])
  right_inv p := LieCohomology.SemidirectLieGroup.ext C.act (_root_.inv_inv _) (by
    change C.bdy p.1⁻¹ * (C.bdy p.1 * p.2) = p.2
    rw [map_inv, inv_mul_cancel_left])
  contMDiff_toFun :=
    ((_root_.contMDiff_inv IH ∞).comp contMDiff_fst).prodMk
      ((C.bdy.contMDiff_toFun.comp contMDiff_fst).mul contMDiff_snd)
  contMDiff_invFun :=
    ((_root_.contMDiff_inv IH ∞).comp contMDiff_fst).prodMk
      ((C.bdy.contMDiff_toFun.comp contMDiff_fst).mul contMDiff_snd)

/-- Underlying Lie groupoid `H ⋊ G ⇉ G` associated to a smooth crossed module `C`, with
`src (h, g) = g`, `tgt (h, g) = bdy h * g`, `unit g = (1, g)`, `inv (h, g) = (h⁻¹, bdy h * g)`,
and `mul (h₂, g₂) (h₁, g₁) = (h₂ * h₁, g₁)` when `g₂ = bdy h₁ * g₁`. -/
def toLieGroupoid :
    LieGroupoid IG (IH.prod IG) G (LieCohomology.SemidirectLieGroup C.act) where
  src p := (LieCohomology.SemidirectLieGroup.toProdEquiv C.act p).2
  tgt p := C.bdy (LieCohomology.SemidirectLieGroup.toProdEquiv C.act p).1 *
    (LieCohomology.SemidirectLieGroup.toProdEquiv C.act p).2
  unit g := (LieCohomology.SemidirectLieGroup.toProdEquiv C.act).symm (1, g)
  inv p := C.invSemidirectDiffeomorph p
  mul p₂ p₁ := (LieCohomology.SemidirectLieGroup.toProdEquiv C.act).symm
    ((LieCohomology.SemidirectLieGroup.toProdEquiv C.act p₂).1 *
       (LieCohomology.SemidirectLieGroup.toProdEquiv C.act p₁).1,
     (LieCohomology.SemidirectLieGroup.toProdEquiv C.act p₁).2)
  src_unit _ := rfl
  tgt_unit g := by
    change C.bdy 1 * g = g
    rw [map_one, one_mul]
  src_mul _ := rfl
  tgt_mul {p₂ p₁} h := by
    change C.bdy (p₂.1 * p₁.1) * p₁.2 = C.bdy p₂.1 * p₂.2
    have hh : p₂.2 = C.bdy p₁.1 * p₁.2 := h
    rw [map_mul, _root_.mul_assoc, ← hh]
  mul_unit_right p := LieCohomology.SemidirectLieGroup.ext C.act (mul_one _) rfl
  mul_unit_left p := LieCohomology.SemidirectLieGroup.ext C.act (one_mul _) rfl
  mul_assoc _ _ := LieCohomology.SemidirectLieGroup.ext C.act (_root_.mul_assoc _ _ _) rfl
  src_inv _ := rfl
  tgt_inv p := by
    change C.bdy p.1⁻¹ * (C.bdy p.1 * p.2) = p.2
    rw [map_inv, inv_mul_cancel_left]
  mul_inv_right p := LieCohomology.SemidirectLieGroup.ext C.act (mul_inv_cancel _) rfl
  mul_inv_left p := LieCohomology.SemidirectLieGroup.ext C.act (inv_mul_cancel _) rfl
  contMDiff_src := contMDiff_snd
  contMDiff_tgt := (C.bdy.contMDiff_toFun.comp contMDiff_fst).mul contMDiff_snd
  contMDiff_unit := contMDiff_const.prodMk contMDiff_id
  contMDiff_inv := C.invSemidirectDiffeomorph.contMDiff
  contMDiffOn_mul :=
    (((contMDiff_fst.comp contMDiff_fst).mul (contMDiff_fst.comp contMDiff_snd)).prodMk
      (contMDiff_snd.comp contMDiff_snd)).contMDiffOn
  isSubmersion_src := (isSubmersionOfComplement_snd_prod' (M₁ := H) (M₂ := G)).isSubmersion
  isSubmersion_tgt :=
    (isSubmersionOfComplement_comp_diffeomorph
      (isSubmersionOfComplement_snd_prod' (M₁ := H) (M₂ := G))
      C.invSemidirectDiffeomorph).isSubmersion

@[simp]
theorem toLieGroupoid_src (p : LieCohomology.SemidirectLieGroup C.act) :
    C.toLieGroupoid.src p = (LieCohomology.SemidirectLieGroup.toProdEquiv C.act p).2 := by rfl

@[simp]
theorem toLieGroupoid_tgt (p : LieCohomology.SemidirectLieGroup C.act) :
    C.toLieGroupoid.tgt p =
      C.bdy (LieCohomology.SemidirectLieGroup.toProdEquiv C.act p).1 *
        (LieCohomology.SemidirectLieGroup.toProdEquiv C.act p).2 := by rfl

@[simp]
theorem toLieGroupoid_unit (g : G) :
    LieCohomology.SemidirectLieGroup.toProdEquiv C.act (C.toLieGroupoid.unit g) = (1, g) := by rfl

@[simp]
theorem toLieGroupoid_inv (p : LieCohomology.SemidirectLieGroup C.act) :
    LieCohomology.SemidirectLieGroup.toProdEquiv C.act (C.toLieGroupoid.inv p) =
      (((LieCohomology.SemidirectLieGroup.toProdEquiv C.act p).1)⁻¹,
       C.bdy (LieCohomology.SemidirectLieGroup.toProdEquiv C.act p).1 *
         (LieCohomology.SemidirectLieGroup.toProdEquiv C.act p).2) := by rfl

@[simp]
theorem toLieGroupoid_mul (p₂ p₁ : LieCohomology.SemidirectLieGroup C.act) :
    LieCohomology.SemidirectLieGroup.toProdEquiv C.act (C.toLieGroupoid.mul p₂ p₁) =
      ((LieCohomology.SemidirectLieGroup.toProdEquiv C.act p₂).1 *
         (LieCohomology.SemidirectLieGroup.toProdEquiv C.act p₁).1,
       (LieCohomology.SemidirectLieGroup.toProdEquiv C.act p₁).2) := by rfl

/-- Strict Lie 2-group `H ⋊ G ⇉ G` associated to a smooth crossed module `C`. -/
def toLieTwoGroup :
    LieTwoGroup IG (IH.prod IG) G (LieCohomology.SemidirectLieGroup C.act) where
  toLieGroupoid := C.toLieGroupoid
  map_mul_src _ _ := rfl
  map_mul_tgt k₁ k₂ := by
    change C.bdy (k₁.1 * C.act k₁.2 k₂.1) * (k₁.2 * k₂.2) =
      (C.bdy k₁.1 * k₁.2) * (C.bdy k₂.1 * k₂.2)
    rw [map_mul, C.bdy_act]
    group
  map_mul_unit g₁ g₂ := LieCohomology.SemidirectLieGroup.ext C.act (by
    change (1 : H) = 1 * C.act g₁ 1
    rw [map_one, mul_one]) rfl
  mul_interchange {a₁ b₁ a₂ b₂} h₁ _ := LieCohomology.SemidirectLieGroup.ext C.act (by
    have ha₁ : a₁.2 = C.bdy b₁.1 * b₁.2 := h₁
    rw [toLieGroupoid_mul, LieCohomology.SemidirectLieGroup.toProdEquiv_mul,
      LieCohomology.SemidirectLieGroup.toProdEquiv_mul,
      LieCohomology.SemidirectLieGroup.toProdEquiv_mul,
      toLieGroupoid_mul, toLieGroupoid_mul]
    dsimp only [LieCohomology.SemidirectLieGroup.toProdEquiv_apply]
    have hmid : C.act a₁.2 a₂.1 * b₁.1 = b₁.1 * C.act b₁.2 a₂.1 := by
      rw [ha₁, map_mul, MulAut.mul_apply, C.peiffer_mul]
    have h1 : (a₁.1 * C.act a₁.2 a₂.1) * (b₁.1 * C.act b₁.2 b₂.1) =
        a₁.1 * (C.act a₁.2 a₂.1 * b₁.1) * C.act b₁.2 b₂.1 := by group
    rw [h1, hmid, map_mul]
    group) rfl

@[simp]
theorem toLieTwoGroup_toLieGroupoid :
    C.toLieTwoGroup.toLieGroupoid = C.toLieGroupoid := by rfl

end Construction

/-- The conjugation smooth crossed module `id : G → G` associated to any smooth real Lie group `G`,
with `G` acting on itself by `SmoothAutHom.conj`. -/
noncomputable def conj
    {EG HG : Type u₁} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
    [TopologicalSpace HG] (IG : ModelWithCorners ℝ EG HG)
    (G : Type w₁) [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup IG ∞ G] :
    SmoothCrossedModule IG IG G G where
  act := LieCohomology.SmoothAutHom.conj (I := IG) (G := G)
  bdy := ContMDiffMonoidMorphism.id
  bdy_act g h := by simp
  peiffer h₁ h₂ := by simp

end SmoothCrossedModule

/-! ### 4. Smooth right actions of strict Lie 2-groups on Lie groupoids -/

namespace LieTwoGroup

section RightAction

variable {EM HM : Type u₁} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {EE HE : Type v₁} [NormedAddCommGroup EE] [NormedSpace ℝ EE]
  [TopologicalSpace HE] {IE : ModelWithCorners ℝ EE HE}
  {E₀ : Type w₁} [TopologicalSpace E₀] [ChartedSpace HM E₀] [IsManifold IM ∞ E₀]
  {E₁ : Type z₁} [TopologicalSpace E₁] [ChartedSpace HE E₁] [IsManifold IE ∞ E₁]
  {EG₀ HG₀ : Type u₂} [NormedAddCommGroup EG₀] [NormedSpace ℝ EG₀]
  [TopologicalSpace HG₀] {IG₀ : ModelWithCorners ℝ EG₀ HG₀}
  {EG₁ HG₁ : Type v₂} [NormedAddCommGroup EG₁] [NormedSpace ℝ EG₁]
  [TopologicalSpace HG₁] {IG₁ : ModelWithCorners ℝ EG₁ HG₁}
  {G₀ : Type w₂} [TopologicalSpace G₀] [ChartedSpace HG₀ G₀] [Group G₀] [LieGroup IG₀ ∞ G₀]
  {G₁ : Type z₂} [TopologicalSpace G₁] [ChartedSpace HG₁ G₁] [Group G₁] [LieGroup IG₁ ∞ G₁]

/-- A smooth right action of a strict Lie 2-group `𝔾` (`G₁ ⇉ G₀`) on a Lie groupoid `𝔼`
(`E₁ ⇉ E₀`), consisting of jointly smooth right Lie group actions `actObj : E₀ → G₀ → E₀` and
`actHom : E₁ → G₁ → E₁` that form a smooth Lie groupoid functor `𝔼 × 𝔾 → 𝔼`. -/
structure RightAction (𝔼 : LieGroupoid IM IE E₀ E₁) (𝔾 : LieTwoGroup IG₀ IG₁ G₀ G₁) where
  /-- Right action on objects `E₀ × G₀ → E₀`. -/
  actObj : E₀ → G₀ → E₀
  /-- Right action on arrows `E₁ × G₁ → E₁`. -/
  actHom : E₁ → G₁ → E₁
  /-- Joint smoothness of the object action. -/
  contMDiff_actObj : ContMDiff (IM.prod IG₀) IM ∞ (fun p : E₀ × G₀ ↦ actObj p.1 p.2)
  /-- Joint smoothness of the arrow action. -/
  contMDiff_actHom : ContMDiff (IE.prod IG₁) IE ∞ (fun q : E₁ × G₁ ↦ actHom q.1 q.2)
  /-- Identity action law on objects: `actObj p 1 = p`. -/
  actObj_one (p : E₀) : actObj p 1 = p
  /-- Right group action law on objects: `actObj (actObj p g₁) g₂ = actObj p (g₁ * g₂)`. -/
  actObj_mul (p : E₀) (g₁ g₂ : G₀) : actObj (actObj p g₁) g₂ = actObj p (g₁ * g₂)
  /-- Identity action law on arrows: `actHom γ 1 = γ`. -/
  actHom_one (γ : E₁) : actHom γ 1 = γ
  /-- Right group action law on arrows: `actHom (actHom γ k₁) k₂ = actHom γ (k₁ * k₂)`. -/
  actHom_mul_group (γ : E₁) (k₁ k₂ : G₁) : actHom (actHom γ k₁) k₂ = actHom γ (k₁ * k₂)
  /-- Compatibility with source maps: `src (actHom γ k) = actObj (src γ) (src k)`. -/
  src_actHom (γ : E₁) (k : G₁) : 𝔼.src (actHom γ k) = actObj (𝔼.src γ) (𝔾.src k)
  /-- Compatibility with target maps: `tgt (actHom γ k) = actObj (tgt γ) (tgt k)`. -/
  tgt_actHom (γ : E₁) (k : G₁) : 𝔼.tgt (actHom γ k) = actObj (𝔼.tgt γ) (𝔾.tgt k)
  /-- Compatibility with unit arrows: `actHom (unit p) (unit g) = unit (actObj p g)`. -/
  unit_actObj (p : E₀) (g : G₀) : actHom (𝔼.unit p) (𝔾.unit g) = 𝔼.unit (actObj p g)
  /-- Functoriality on composable arrow pairs (interchange of groupoid composition and action). -/
  mul_actHom {γ₂ γ₁ : E₁} {k₂ k₁ : G₁} (hγ : 𝔼.src γ₂ = 𝔼.tgt γ₁) (hk : 𝔾.src k₂ = 𝔾.tgt k₁) :
    actHom (𝔼.mul γ₂ γ₁) (𝔾.mul k₂ k₁) = 𝔼.mul (actHom γ₂ k₂) (actHom γ₁ k₁)

attribute [simp] RightAction.actObj_one RightAction.actHom_one
  RightAction.src_actHom RightAction.tgt_actHom RightAction.unit_actObj

namespace RightAction

variable {𝔼 : LieGroupoid IM IE E₀ E₁} {𝔾 : LieTwoGroup IG₀ IG₁ G₀ G₁}

/-- The smooth Lie groupoid morphism `𝔼 × 𝔾 → 𝔼` underlying a `RightAction`. -/
def actionMorphism (ρ : RightAction 𝔼 𝔾) :
    (𝔼.prod 𝔾.toLieGroupoid).Morphism 𝔼 where
  mapObj p := ρ.actObj p.1 p.2
  mapHom q := ρ.actHom q.1 q.2
  contMDiff_mapObj := ρ.contMDiff_actObj
  contMDiff_mapHom := ρ.contMDiff_actHom
  map_src q := by rw [prod_src]; exact ρ.src_actHom q.1 q.2
  map_tgt q := by rw [prod_tgt]; exact ρ.tgt_actHom q.1 q.2
  map_unit p := by rw [prod_unit]; exact ρ.unit_actObj p.1 p.2
  map_mul h := by
    rw [prod_mul]
    rw [prod_src, prod_tgt] at h
    exact ρ.mul_actHom (congrArg Prod.fst h) (congrArg Prod.snd h)

@[simp]
theorem actionMorphism_mapObj (ρ : RightAction 𝔼 𝔾) (p : E₀ × G₀) :
    ρ.actionMorphism.mapObj p = ρ.actObj p.1 p.2 := by rfl

@[simp]
theorem actionMorphism_mapHom (ρ : RightAction 𝔼 𝔾) (q : E₁ × G₁) :
    ρ.actionMorphism.mapHom q = ρ.actHom q.1 q.2 := by rfl

/-- Compatibility of a Lie 2-group right action with groupoid inversion:
`actHom (inv γ) (inv k) = inv (actHom γ k)`. -/
@[simp]
theorem inv_actHom (ρ : RightAction 𝔼 𝔾) (γ : E₁) (k : G₁) :
    ρ.actHom (𝔼.inv γ) (𝔾.inv k) = 𝔼.inv (ρ.actHom γ k) := by
  simpa using ρ.actionMorphism.map_inv (γ, k)

/-- Right translation by `g : G₀` on the object manifold `E₀` as a smooth diffeomorphism. -/
def mulRightObj (ρ : RightAction 𝔼 𝔾) (g : G₀) : E₀ ≃ₘ^∞⟮IM, IM⟯ E₀ where
  toFun p := ρ.actObj p g
  invFun p := ρ.actObj p g⁻¹
  left_inv p := by dsimp only; rw [ρ.actObj_mul, mul_inv_cancel, ρ.actObj_one]
  right_inv p := by dsimp only; rw [ρ.actObj_mul, inv_mul_cancel, ρ.actObj_one]
  contMDiff_toFun := ρ.contMDiff_actObj.comp (contMDiff_id.prodMk contMDiff_const)
  contMDiff_invFun := ρ.contMDiff_actObj.comp (contMDiff_id.prodMk contMDiff_const)

@[simp]
theorem mulRightObj_apply (ρ : RightAction 𝔼 𝔾) (g : G₀) (p : E₀) :
    ρ.mulRightObj g p = ρ.actObj p g := by rfl

/-- Right translation by `k : G₁` on the arrow manifold `E₁` as a smooth diffeomorphism. -/
def mulRightHom (ρ : RightAction 𝔼 𝔾) (k : G₁) : E₁ ≃ₘ^∞⟮IE, IE⟯ E₁ where
  toFun γ := ρ.actHom γ k
  invFun γ := ρ.actHom γ k⁻¹
  left_inv γ := by dsimp only; rw [ρ.actHom_mul_group, mul_inv_cancel, ρ.actHom_one]
  right_inv γ := by dsimp only; rw [ρ.actHom_mul_group, inv_mul_cancel, ρ.actHom_one]
  contMDiff_toFun := ρ.contMDiff_actHom.comp (contMDiff_id.prodMk contMDiff_const)
  contMDiff_invFun := ρ.contMDiff_actHom.comp (contMDiff_id.prodMk contMDiff_const)

@[simp]
theorem mulRightHom_apply (ρ : RightAction 𝔼 𝔾) (k : G₁) (γ : E₁) :
    ρ.mulRightHom k γ = ρ.actHom γ k := by rfl

/-- A `𝔾`-equivariant smooth Lie groupoid morphism between two Lie groupoids carrying right
actions of the same strict Lie 2-group `𝔾`. -/
@[ext]
structure EquivariantMorphism
    {EM' HM' : Type u₃} [NormedAddCommGroup EM'] [NormedSpace ℝ EM']
    [TopologicalSpace HM'] {IM' : ModelWithCorners ℝ EM' HM'}
    {EE' HE' : Type v₃} [NormedAddCommGroup EE'] [NormedSpace ℝ EE']
    [TopologicalSpace HE'] {IE' : ModelWithCorners ℝ EE' HE'}
    {E₀' : Type w₃} [TopologicalSpace E₀'] [ChartedSpace HM' E₀'] [IsManifold IM' ∞ E₀']
    {E₁' : Type z₃} [TopologicalSpace E₁'] [ChartedSpace HE' E₁'] [IsManifold IE' ∞ E₁']
    {𝔼' : LieGroupoid IM' IE' E₀' E₁'}
    (ρ : RightAction 𝔼 𝔾) (ρ' : RightAction 𝔼' 𝔾)
    extends 𝔼.Morphism 𝔼' where
  /-- Equivariance on objects: `mapObj (ρ.actObj p g) = ρ'.actObj (mapObj p) g`. -/
  map_actObj (p : E₀) (g : G₀) : mapObj (ρ.actObj p g) = ρ'.actObj (mapObj p) g
  /-- Equivariance on arrows: `mapHom (ρ.actHom γ k) = ρ'.actHom (mapHom γ) k`. -/
  map_actHom (γ : E₁) (k : G₁) : mapHom (ρ.actHom γ k) = ρ'.actHom (mapHom γ) k

end RightAction

/-- Canonical right action of a strict Lie 2-group `𝔾` on the product Lie groupoid `𝕏 × 𝔾` via
right multiplication on the `𝔾`-factor. -/
def rightActionProd (𝕏 : LieGroupoid IM IE E₀ E₁) (𝔾 : LieTwoGroup IG₀ IG₁ G₀ G₁) :
    RightAction (𝕏.prod 𝔾.toLieGroupoid) 𝔾 where
  actObj p g := (p.1, p.2 * g)
  actHom q k := (q.1, q.2 * k)
  contMDiff_actObj :=
    (contMDiff_fst.comp contMDiff_fst).prodMk
      ((contMDiff_snd.comp contMDiff_fst).mul contMDiff_snd)
  contMDiff_actHom :=
    (contMDiff_fst.comp contMDiff_fst).prodMk
      ((contMDiff_snd.comp contMDiff_fst).mul contMDiff_snd)
  actObj_one p := Prod.ext rfl (mul_one p.2)
  actObj_mul p g₁ g₂ := Prod.ext rfl (_root_.mul_assoc p.2 g₁ g₂)
  actHom_one q := Prod.ext rfl (mul_one q.2)
  actHom_mul_group q k₁ k₂ := Prod.ext rfl (_root_.mul_assoc q.2 k₁ k₂)
  src_actHom q k := by simp [𝔾.map_mul_src]
  tgt_actHom q k := by simp [𝔾.map_mul_tgt]
  unit_actObj p g := by simp [𝔾.map_mul_unit]
  mul_actHom {q₂ q₁} {k₂ k₁} hq hk := by
    rw [prod_src, prod_tgt] at hq
    simp [𝔾.mul_interchange (congrArg Prod.snd hq) hk]

@[simp]
theorem rightActionProd_actObj (𝕏 : LieGroupoid IM IE E₀ E₁) (𝔾 : LieTwoGroup IG₀ IG₁ G₀ G₁)
    (p : E₀ × G₀) (g : G₀) :
    (rightActionProd 𝕏 𝔾).actObj p g = (p.1, p.2 * g) := by rfl

@[simp]
theorem rightActionProd_actHom (𝕏 : LieGroupoid IM IE E₀ E₁) (𝔾 : LieTwoGroup IG₀ IG₁ G₀ G₁)
    (q : E₁ × G₁) (k : G₁) :
    (rightActionProd 𝕏 𝔾).actHom q k = (q.1, q.2 * k) := by rfl

end RightAction

end LieTwoGroup

/-! ### 5. Non-abelian affine Lie 2-group witness on `ℝ ⋊ ℝ` -/

section Witness

private noncomputable def expScaleSmoothAutHom :
    LieCohomology.SmoothAutHom 𝓘(ℝ, ℝ) (Multiplicative ℝ) 𝓘(ℝ, ℝ) (Multiplicative ℝ) where
  toMonoidHom :=
    { toFun a :=
        { toFun x := Multiplicative.ofAdd (Real.exp (Multiplicative.toAdd a) *
              Multiplicative.toAdd x)
          invFun x := Multiplicative.ofAdd (Real.exp (-Multiplicative.toAdd a) *
              Multiplicative.toAdd x)
          left_inv x := by
            apply Multiplicative.toAdd.injective
            change Real.exp (-Multiplicative.toAdd a) *
              (Real.exp (Multiplicative.toAdd a) * Multiplicative.toAdd x) = Multiplicative.toAdd x
            rw [← _root_.mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
          right_inv x := by
            apply Multiplicative.toAdd.injective
            change Real.exp (Multiplicative.toAdd a) *
              (Real.exp (-Multiplicative.toAdd a) * Multiplicative.toAdd x) = Multiplicative.toAdd x
            rw [← _root_.mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
          map_mul' x y := by
            apply Multiplicative.toAdd.injective
            change Real.exp (Multiplicative.toAdd a) *
                (Multiplicative.toAdd x + Multiplicative.toAdd y) =
              Real.exp (Multiplicative.toAdd a) * Multiplicative.toAdd x +
                Real.exp (Multiplicative.toAdd a) * Multiplicative.toAdd y
            exact mul_add _ _ _ }
      map_one' := by
        ext x
        apply Multiplicative.toAdd.injective
        change Real.exp 0 * Multiplicative.toAdd x = Multiplicative.toAdd x
        rw [Real.exp_zero, one_mul]
      map_mul' a b := by
        ext x
        apply Multiplicative.toAdd.injective
        change Real.exp (Multiplicative.toAdd a + Multiplicative.toAdd b) *
            Multiplicative.toAdd x =
          Real.exp (Multiplicative.toAdd a) *
            (Real.exp (Multiplicative.toAdd b) * Multiplicative.toAdd x)
        rw [Real.exp_add, _root_.mul_assoc] }
  contMDiff_toFun := by
    change ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × ℝ ↦ Real.exp p.1 * p.2)
    exact (Real.contDiff_exp.contMDiff.comp contMDiff_fst).mul contMDiff_snd

/-- Non-degenerate witness: there exists a smooth crossed module `C` of 2-dimensional connected
real Lie groups whose associated strict Lie 2-group `C.toLieTwoGroup` has genuinely non-abelian
object and arrow Lie groups. -/
theorem exists_noncomm_smoothCrossedModule_lieTwoGroup :
    ∃ (G : Type) (_ : TopologicalSpace G) (_ : ChartedSpace (ModelProd ℝ ℝ) G)
      (_ : Group G) (_ : LieGroup (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞ G)
      (C : SmoothCrossedModule (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) G G),
      (∃ g₁ g₂ : G, g₁ * g₂ ≠ g₂ * g₁) ∧
      (∃ k₁ k₂ : LieCohomology.SemidirectLieGroup C.act, k₁ * k₂ ≠ k₂ * k₁) := by
  let G := LieCohomology.SemidirectLieGroup expScaleSmoothAutHom
  let C := SmoothCrossedModule.conj (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) G
  refine ⟨G, inferInstance, inferInstance, inferInstance, inferInstance, C, ?_, ?_⟩
  · let g₁ : G := (LieCohomology.SemidirectLieGroup.toProdEquiv expScaleSmoothAutHom).symm
      (Multiplicative.ofAdd 1, Multiplicative.ofAdd 0)
    let g₂ : G := (LieCohomology.SemidirectLieGroup.toProdEquiv expScaleSmoothAutHom).symm
      (Multiplicative.ofAdd 0, Multiplicative.ofAdd 1)
    refine ⟨g₁, g₂, fun heq ↦ ?_⟩
    have h1 := congrArg (fun z : G ↦
      Multiplicative.toAdd
        (LieCohomology.SemidirectLieGroup.toProdEquiv expScaleSmoothAutHom z).1) heq
    change (1 : ℝ) + Real.exp 0 * 0 = 0 + Real.exp 1 * 1 at h1
    have hexp : Real.exp 1 = 1 := by linarith
    have hgt : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    linarith
  · let g₁ : G := (LieCohomology.SemidirectLieGroup.toProdEquiv expScaleSmoothAutHom).symm
      (Multiplicative.ofAdd 1, Multiplicative.ofAdd 0)
    let g₂ : G := (LieCohomology.SemidirectLieGroup.toProdEquiv expScaleSmoothAutHom).symm
      (Multiplicative.ofAdd 0, Multiplicative.ofAdd 1)
    let k₁ := LieCohomology.SemidirectLieGroup.inr C.act g₁
    let k₂ := LieCohomology.SemidirectLieGroup.inr C.act g₂
    refine ⟨k₁, k₂, fun heq ↦ ?_⟩
    have hg : g₁ * g₂ = g₂ * g₁ := by
      have hs := congrArg (LieCohomology.SemidirectLieGroup.snd C.act) heq
      simpa only [k₁, k₂, map_mul, LieCohomology.SemidirectLieGroup.snd_inr] using hs
    have h1 := congrArg (fun z : G ↦
      Multiplicative.toAdd
        (LieCohomology.SemidirectLieGroup.toProdEquiv expScaleSmoothAutHom z).1) hg
    change (1 : ℝ) + Real.exp 0 * 0 = 0 + Real.exp 1 * 1 at h1
    have hgt : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    linarith

end Witness

end LieGroupoid

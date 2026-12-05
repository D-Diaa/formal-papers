module

public import PaperLib.Geometry.Riemannian.CurvatureDecomposition
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Symmetric

import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Symmetric Two-Tensors on Real Inner Product Spaces

This module under standard Lean axioms develops the algebra and Hilbert–Schmidt geometry of
symmetric bilinear forms (`SymmetricTwoTensor W`) on a real vector space `W`, together with the
metric trace, the traceless subspace `S₀²(W)`, explicit orthonormal bases and dimension formulas,
the resolution of the identity on `S₀²(W)`, the self-adjoint endomorphism correspondence
`S ↦ S.toEnd`, and the symmetric derivation action `symActionQuad` on quadrilinear forms.
-/

public section

noncomputable section

open LinearMap (BilinForm)
open Module
open scoped InnerProductSpace RealInnerProductSpace

namespace RiemannianGeometry

/-! ### 1. Symmetric Two-Tensors and Linear Structure -/

section LinearStructure

/-- The space `S²(W)` of real symmetric bilinear forms on a real vector space `W`. -/
@[ext]
structure SymmetricTwoTensor (W : Type*) [AddCommGroup W] [Module ℝ W] where
  /-- The underlying real bilinear form on `W`. -/
  toBilinForm : LinearMap.BilinForm ℝ W
  /-- Symmetry of the underlying bilinear form. -/
  isSymm' : toBilinForm.IsSymm

variable {W : Type*} [AddCommGroup W] [Module ℝ W]

namespace SymmetricTwoTensor

/-- `FunLike` instance allowing `S : SymmetricTwoTensor W` to be applied as `S u v : ℝ`. -/
instance instFunLike : FunLike (SymmetricTwoTensor W) W (W → ℝ) where
  coe S u v := S.toBilinForm u v
  coe_injective _ _ h :=
    SymmetricTwoTensor.ext (LinearMap.ext₂ fun u v ↦ congrFun (congrFun h u) v)

/-- Two symmetric two-tensors are equal if they agree pointwise on all pairs of vectors. -/
@[ext] theorem ext_apply {S T : SymmetricTwoTensor W} (h : ∀ u v : W, S u v = T u v) : S = T :=
  SymmetricTwoTensor.ext (LinearMap.ext₂ h)

/-- Evaluating the underlying bilinear form agrees with applying the symmetric two-tensor. -/
@[simp] theorem toBilinForm_apply (S : SymmetricTwoTensor W) (u v : W) :
    S.toBilinForm u v = S u v := rfl

/-- The underlying bilinear form of a `SymmetricTwoTensor W` is symmetric. -/
theorem isSymm (S : SymmetricTwoTensor W) : S.toBilinForm.IsSymm := S.isSymm'

/-- Symmetry of evaluation: `S u v = S v u`. -/
theorem comm (S : SymmetricTwoTensor W) (u v : W) : S u v = S v u := S.isSymm'.eq u v

/-- Left additivity of evaluation on `SymmetricTwoTensor W`. -/
theorem map_add_left (S : SymmetricTwoTensor W) (u₁ u₂ v : W) :
    S (u₁ + u₂) v = S u₁ v + S u₂ v := by
  simp only [← toBilinForm_apply, map_add, LinearMap.add_apply]

/-- Right additivity of evaluation on `SymmetricTwoTensor W`. -/
theorem map_add_right (S : SymmetricTwoTensor W) (u v₁ v₂ : W) :
    S u (v₁ + v₂) = S u v₁ + S u v₂ := by simp only [← toBilinForm_apply, map_add]

/-- Left real scalar homogeneity of evaluation on `SymmetricTwoTensor W`. -/
theorem map_smul_left (S : SymmetricTwoTensor W) (c : ℝ) (u v : W) :
    S (c • u) v = c * S u v := by
  simp only [← toBilinForm_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]

/-- Right real scalar homogeneity of evaluation on `SymmetricTwoTensor W`. -/
theorem map_smul_right (S : SymmetricTwoTensor W) (c : ℝ) (u v : W) :
    S u (c • v) = c * S u v := by simp only [← toBilinForm_apply, map_smul, smul_eq_mul]

/-- Left zero evaluation on `SymmetricTwoTensor W`. -/
@[simp] theorem map_zero_left (S : SymmetricTwoTensor W) (v : W) :
    S 0 v = 0 := by simp only [← toBilinForm_apply, map_zero, LinearMap.zero_apply]

/-- Right zero evaluation on `SymmetricTwoTensor W`. -/
@[simp] theorem map_zero_right (S : SymmetricTwoTensor W) (u : W) : S u 0 = 0 := by
  simp only [← toBilinForm_apply, map_zero]

/-- Left negation evaluation on `SymmetricTwoTensor W`. -/
@[simp] theorem map_neg_left (S : SymmetricTwoTensor W) (u v : W) :
    S (-u) v = -S u v := by simp only [← toBilinForm_apply, map_neg, LinearMap.neg_apply]

/-- Right negation evaluation on `SymmetricTwoTensor W`. -/
@[simp] theorem map_neg_right (S : SymmetricTwoTensor W) (u v : W) : S u (-v) = -S u v := by
  simp only [← toBilinForm_apply, map_neg]

/-- Left subtraction evaluation on `SymmetricTwoTensor W`. -/
theorem map_sub_left (S : SymmetricTwoTensor W) (u₁ u₂ v : W) :
    S (u₁ - u₂) v = S u₁ v - S u₂ v := by
  simp only [← toBilinForm_apply, map_sub, LinearMap.sub_apply]

/-- Right subtraction evaluation on `SymmetricTwoTensor W`. -/
theorem map_sub_right (S : SymmetricTwoTensor W) (u v₁ v₂ : W) :
    S u (v₁ - v₂) = S u v₁ - S u v₂ := by simp only [← toBilinForm_apply, map_sub]

/-- Left finite-sum evaluation on `SymmetricTwoTensor W`. -/
theorem map_sum_left {ι : Type*} (S : SymmetricTwoTensor W) (s : Finset ι) (f : ι → W)
    (v : W) : S (∑ i ∈ s, f i) v = ∑ i ∈ s, S (f i) v := by
  simp only [← toBilinForm_apply, map_sum, LinearMap.sum_apply]

/-- Right finite-sum evaluation on `SymmetricTwoTensor W`. -/
theorem map_sum_right {ι : Type*} (S : SymmetricTwoTensor W) (u : W) (s : Finset ι)
    (f : ι → W) : S u (∑ i ∈ s, f i) = ∑ i ∈ s, S u (f i) := by
  simp only [← toBilinForm_apply, map_sum]

/-- Pointwise additive commutative group structure on `SymmetricTwoTensor W`. -/
instance instAddCommGroup : AddCommGroup (SymmetricTwoTensor W) where
  zero := ⟨0, LinearMap.BilinForm.isSymm_zero⟩
  add S T := ⟨S.toBilinForm + T.toBilinForm, S.isSymm'.add T.isSymm'⟩
  neg S := ⟨-S.toBilinForm, S.isSymm'.neg⟩
  sub S T := ⟨S.toBilinForm - T.toBilinForm, S.isSymm'.sub T.isSymm'⟩
  nsmul n S := ⟨n • S.toBilinForm, S.isSymm'.smul n⟩
  zsmul z S := ⟨z • S.toBilinForm, S.isSymm'.smul z⟩
  add_assoc _ _ _ := SymmetricTwoTensor.ext (add_assoc _ _ _)
  zero_add _ := SymmetricTwoTensor.ext (zero_add _)
  add_zero _ := SymmetricTwoTensor.ext (add_zero _)
  nsmul_zero _ := SymmetricTwoTensor.ext (zero_nsmul _)
  nsmul_succ _ _ := SymmetricTwoTensor.ext (succ_nsmul _ _)
  zsmul_zero' _ := SymmetricTwoTensor.ext (zero_zsmul _)
  zsmul_succ' _ _ := SymmetricTwoTensor.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := SymmetricTwoTensor.ext (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := SymmetricTwoTensor.ext (neg_add_cancel _)
  add_comm _ _ := SymmetricTwoTensor.ext (add_comm _ _)
  sub_eq_add_neg _ _ := SymmetricTwoTensor.ext (sub_eq_add_neg _ _)

/-- Inhabited instance on `SymmetricTwoTensor W`, given by `0`. -/
instance instInhabited : Inhabited (SymmetricTwoTensor W) := ⟨0⟩

/-- Pointwise `ℝ`-module structure on `SymmetricTwoTensor W`. -/
instance instModule : Module ℝ (SymmetricTwoTensor W) where
  smul c S := ⟨c • S.toBilinForm, S.isSymm'.smul c⟩
  one_smul _ := SymmetricTwoTensor.ext (one_smul _ _)
  mul_smul _ _ _ := SymmetricTwoTensor.ext (mul_smul _ _ _)
  smul_zero _ := SymmetricTwoTensor.ext (smul_zero _)
  smul_add _ _ _ := SymmetricTwoTensor.ext (smul_add _ _ _)
  add_smul _ _ _ := SymmetricTwoTensor.ext (add_smul _ _ _)
  zero_smul _ := SymmetricTwoTensor.ext (zero_smul _ _)

/-- Underlying bilinear form of `0 : SymmetricTwoTensor W`. -/
@[simp] theorem toBilinForm_zero : (0 : SymmetricTwoTensor W).toBilinForm = 0 := rfl

/-- Underlying bilinear form of `S + T`. -/
@[simp] theorem toBilinForm_add (S T : SymmetricTwoTensor W) :
    (S + T).toBilinForm = S.toBilinForm + T.toBilinForm := rfl

/-- Underlying bilinear form of `-S`. -/
@[simp] theorem toBilinForm_neg (S : SymmetricTwoTensor W) :
    (-S).toBilinForm = -S.toBilinForm := rfl

/-- Underlying bilinear form of `S - T`. -/
@[simp] theorem toBilinForm_sub (S T : SymmetricTwoTensor W) :
    (S - T).toBilinForm = S.toBilinForm - T.toBilinForm := rfl

/-- Underlying bilinear form of `c • S`. -/
@[simp] theorem toBilinForm_smul (c : ℝ) (S : SymmetricTwoTensor W) :
    (c • S).toBilinForm = c • S.toBilinForm := rfl

/-- Pointwise evaluation of `0 : SymmetricTwoTensor W`. -/
@[simp, grind =] theorem zero_apply (u v : W) : (0 : SymmetricTwoTensor W) u v = 0 := rfl

/-- Pointwise evaluation of `S + T`. -/
@[simp, grind =] theorem add_apply (S T : SymmetricTwoTensor W) (u v : W) :
    (S + T) u v = S u v + T u v := rfl

/-- Pointwise evaluation of `S - T`. -/
@[simp, grind =] theorem sub_apply (S T : SymmetricTwoTensor W) (u v : W) :
    (S - T) u v = S u v - T u v := rfl

/-- Pointwise evaluation of `-S`. -/
@[simp, grind =] theorem neg_apply (S : SymmetricTwoTensor W) (u v : W) : (-S) u v = -S u v := rfl

/-- Pointwise evaluation of `c • S`. -/
@[simp, grind =] theorem smul_apply (c : ℝ) (S : SymmetricTwoTensor W) (u v : W) :
    (c • S) u v = c * S u v := rfl

variable (W)

/-- Canonical `ℝ`-linear embedding `SymmetricTwoTensor W →ₗ[ℝ] LinearMap.BilinForm ℝ W`. -/
def toBilinFormLinear : SymmetricTwoTensor W →ₗ[ℝ] LinearMap.BilinForm ℝ W where
  toFun := SymmetricTwoTensor.toBilinForm
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation of `toBilinFormLinear`. -/
@[simp] theorem toBilinFormLinear_apply (S : SymmetricTwoTensor W) :
    toBilinFormLinear W S = S.toBilinForm := by rfl

/-- `toBilinFormLinear` is injective. -/
theorem toBilinFormLinear_injective : Function.Injective (toBilinFormLinear W) :=
  fun _ _ h ↦ SymmetricTwoTensor.ext h

end SymmetricTwoTensor

end LinearStructure

/-! ### 2. Hilbert–Schmidt Inner Product Space and Finite Dimensionality -/

section HilbertSchmidt

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

namespace SymmetricTwoTensor

/-- Normed additive commutative group structure on `SymmetricTwoTensor W` induced by the
Hilbert–Schmidt inner product, sharing `toAddCommGroup` definitionally with `instAddCommGroup`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (SymmetricTwoTensor W) :=
  let core : InnerProductSpace.Core ℝ (SymmetricTwoTensor W) :=
    { inner := fun S T ↦ LinearMap.BilinForm.hilbertSchmidtInner S.toBilinForm T.toBilinForm
      conj_inner_symm := fun S T ↦ by
        simpa only [conj_trivial] using
          LinearMap.BilinForm.hilbertSchmidtInner_comm T.toBilinForm S.toBilinForm
      re_inner_nonneg := fun S ↦ by
        rw [RCLike.re_to_real, ← LinearMap.BilinForm.hilbertSchmidtNormSq_def]
        exact LinearMap.BilinForm.hilbertSchmidtNormSq_nonneg S.toBilinForm
      add_left := fun _ _ _ ↦ by
        rw [SymmetricTwoTensor.toBilinForm_add]
        exact LinearMap.BilinForm.hilbertSchmidtInner_add_left _ _ _
      smul_left := fun _ _ _ ↦ by
        rw [SymmetricTwoTensor.toBilinForm_smul, conj_trivial]
        exact LinearMap.BilinForm.hilbertSchmidtInner_smul_left _ _ _
      definite := fun S hS ↦ by
        rw [← LinearMap.BilinForm.hilbertSchmidtNormSq_def] at hS
        exact SymmetricTwoTensor.ext
          (LinearMap.BilinForm.hilbertSchmidtNormSq_eq_zero_iff.mp hS) }
  let h := @InnerProductSpace.Core.toNormedAddCommGroup ℝ (SymmetricTwoTensor W) _ _ _ core
  { toAddCommGroup := SymmetricTwoTensor.instAddCommGroup,
    norm := h.norm, dist := h.dist, dist_self := h.dist_self, dist_comm := h.dist_comm,
    dist_triangle := h.dist_triangle, edist := h.edist, edist_dist := h.edist_dist,
    eq_of_dist_eq_zero := h.eq_of_dist_eq_zero, dist_eq := h.dist_eq }

/-- Real inner product space structure on `SymmetricTwoTensor W` equipped with the
Hilbert–Schmidt inner product, sharing `toModule` definitionally with `instModule`. -/
instance instInnerProductSpace : InnerProductSpace ℝ (SymmetricTwoTensor W) where
  toModule := SymmetricTwoTensor.instModule
  norm_smul_le c S := by
    change √(LinearMap.BilinForm.hilbertSchmidtInner (c • S).toBilinForm (c • S).toBilinForm) ≤
      |c| * √(LinearMap.BilinForm.hilbertSchmidtInner S.toBilinForm S.toBilinForm)
    rw [SymmetricTwoTensor.toBilinForm_smul, LinearMap.BilinForm.hilbertSchmidtInner_smul_left,
      LinearMap.BilinForm.hilbertSchmidtInner_smul_right, ← mul_assoc, ← sq,
      Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
  inner S T := LinearMap.BilinForm.hilbertSchmidtInner S.toBilinForm T.toBilinForm
  norm_sq_eq_re_inner S := by
    change √(LinearMap.BilinForm.hilbertSchmidtInner S.toBilinForm S.toBilinForm) ^ 2 =
      LinearMap.BilinForm.hilbertSchmidtInner S.toBilinForm S.toBilinForm
    rw [← LinearMap.BilinForm.hilbertSchmidtNormSq_def]
    exact Real.sq_sqrt (LinearMap.BilinForm.hilbertSchmidtNormSq_nonneg S.toBilinForm)
  conj_inner_symm S T := by
    simpa only [conj_trivial] using
      LinearMap.BilinForm.hilbertSchmidtInner_comm T.toBilinForm S.toBilinForm
  add_left _ _ _ := by
    rw [SymmetricTwoTensor.toBilinForm_add]
    exact LinearMap.BilinForm.hilbertSchmidtInner_add_left _ _ _
  smul_left _ _ _ := by
    rw [SymmetricTwoTensor.toBilinForm_smul, conj_trivial]
    exact LinearMap.BilinForm.hilbertSchmidtInner_smul_left _ _ _

/-- Finite-dimensionality of `SymmetricTwoTensor W` when `W` is finite-dimensional. -/
instance instFiniteDimensional : FiniteDimensional ℝ (SymmetricTwoTensor W) :=
  FiniteDimensional.of_injective (toBilinFormLinear W) (toBilinFormLinear_injective W)

/-- Unfolding formula for the Hilbert–Schmidt inner product on `SymmetricTwoTensor W`. -/
theorem inner_def (S T : SymmetricTwoTensor W) :
    ⟪S, T⟫_ℝ = LinearMap.BilinForm.hilbertSchmidtInner S.toBilinForm T.toBilinForm := rfl

/-- Synonym for `inner_def` identifying `⟪S, T⟫_ℝ` with `hilbertSchmidtInner`. -/
theorem inner_eq_hilbertSchmidtInner (S T : SymmetricTwoTensor W) :
    ⟪S, T⟫_ℝ = LinearMap.BilinForm.hilbertSchmidtInner S.toBilinForm T.toBilinForm := rfl

/-- Orthonormal-basis formula for the Hilbert–Schmidt inner product on `SymmetricTwoTensor W`. -/
theorem inner_eq_sum {ι : Type*} [Fintype ι] (S T : SymmetricTwoTensor W)
    (b : OrthonormalBasis ι ℝ W) : ⟪S, T⟫_ℝ = ∑ i, ∑ j, S (b i) (b j) * T (b i) (b j) := by
  rw [inner_def, LinearMap.BilinForm.hilbertSchmidtInner_eq_sum _ _ b]; rfl

/-- Squared Hilbert–Schmidt norm formula `‖S‖ ^ 2 = hilbertSchmidtNormSq S.toBilinForm`. -/
theorem norm_sq_eq_hilbertSchmidtNormSq (S : SymmetricTwoTensor W) :
    ‖S‖ ^ 2 = LinearMap.BilinForm.hilbertSchmidtNormSq S.toBilinForm := by
  rw [← real_inner_self_eq_norm_sq, inner_def, LinearMap.BilinForm.hilbertSchmidtNormSq_def]

/-- Orthonormal-basis formula for the squared Hilbert–Schmidt norm on `SymmetricTwoTensor W`. -/
theorem norm_sq_eq_sum {ι : Type*} [Fintype ι] (S : SymmetricTwoTensor W)
    (b : OrthonormalBasis ι ℝ W) : ‖S‖ ^ 2 = ∑ i, ∑ j, (S (b i) (b j)) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_sum S S b]; simp only [sq]

end SymmetricTwoTensor

end HilbertSchmidt

/-! ### 3. Metric Tensor, Trace Functional, and Traceless Subspace -/

section TraceAndMetric

section MetricDef

variable (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- The Riemannian metric two-tensor `g = ⟪·, ·⟫_ℝ` as an element of `SymmetricTwoTensor W`. -/
def metricTwoTensor : SymmetricTwoTensor W where
  toBilinForm := innerₗ W
  isSymm' := LinearMap.BilinForm.isSymm_iff.mpr isSymm_inner

/-- Definitional unfolding of `metricTwoTensor W`. -/
theorem metricTwoTensor_def :
    metricTwoTensor W = ⟨innerₗ W, LinearMap.BilinForm.isSymm_iff.mpr isSymm_inner⟩ := by rfl

/-- Pointwise evaluation of `metricTwoTensor W`: `g u v = ⟪u, v⟫_ℝ`. -/
@[simp, grind =] theorem metricTwoTensor_apply (u v : W) :
    metricTwoTensor W u v = ⟪u, v⟫_ℝ := by rfl

/-- Underlying bilinear form of `metricTwoTensor W`. -/
@[simp] theorem toBilinForm_metricTwoTensor :
    (metricTwoTensor W).toBilinForm = innerₗ W := by rfl

end MetricDef

variable (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- Squared Hilbert–Schmidt norm of the metric two-tensor `g`: `‖g‖ ^ 2 = dim W`. -/
@[simp] theorem norm_sq_metricTwoTensor :
    ‖metricTwoTensor W‖ ^ 2 = (Module.finrank ℝ W : ℝ) := by
  rw [SymmetricTwoTensor.norm_sq_eq_hilbertSchmidtNormSq, toBilinForm_metricTwoTensor,
    LinearMap.BilinForm.hilbertSchmidtNormSq_innerₗ]

/-- The metric trace linear functional `S ↦ tr_g S` on `SymmetricTwoTensor W`. -/
def traceMap : SymmetricTwoTensor W →ₗ[ℝ] ℝ :=
  TauCeti.bilinFormTrace.comp (SymmetricTwoTensor.toBilinFormLinear W)

/-- Definitional unfolding of `traceMap W`. -/
theorem traceMap_def :
    traceMap W = TauCeti.bilinFormTrace.comp (SymmetricTwoTensor.toBilinFormLinear W) := by rfl

/-- Evaluation of `traceMap W` in terms of `TauCeti.bilinFormTrace`. -/
@[simp] theorem traceMap_apply (S : SymmetricTwoTensor W) :
    traceMap W S = TauCeti.bilinFormTrace S.toBilinForm := by rfl

/-- Orthonormal-basis formula for the trace functional on `SymmetricTwoTensor W`. -/
theorem traceMap_eq_sum {ι : Type*} [Fintype ι] (S : SymmetricTwoTensor W)
    (b : OrthonormalBasis ι ℝ W) : traceMap W S = ∑ i, S (b i) (b i) := by
  rw [traceMap_apply, TauCeti.bilinFormTrace_eq_sum _ b]; rfl

/-- The trace of `S` equals its Hilbert–Schmidt inner product with the metric two-tensor. -/
theorem traceMap_eq_inner_metricTwoTensor (S : SymmetricTwoTensor W) :
    traceMap W S = ⟪S, metricTwoTensor W⟫_ℝ := by
  rw [traceMap_apply, SymmetricTwoTensor.inner_def, toBilinForm_metricTwoTensor,
    LinearMap.BilinForm.hilbertSchmidtInner_innerₗ_right]

/-- The metric trace of `metricTwoTensor W` equals `Module.finrank ℝ W`. -/
theorem traceMap_metricTwoTensor :
    traceMap W (metricTwoTensor W) = (Module.finrank ℝ W : ℝ) := by
  rw [traceMap_apply, toBilinForm_metricTwoTensor, TauCeti.bilinFormTrace_inner]

/-- Surjectivity of `traceMap W` whenever `1 ≤ Module.finrank ℝ W`. -/
theorem traceMap_surjective (hn : 1 ≤ Module.finrank ℝ W) :
    Function.Surjective (traceMap W) := fun r ↦ by
  refine ⟨(r / (Module.finrank ℝ W : ℝ)) • metricTwoTensor W, ?_⟩
  have hne : (Module.finrank ℝ W : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [map_smul, smul_eq_mul, traceMap_metricTwoTensor, div_mul_cancel₀ _ hne]

/-- The subspace `S₀²(W)` of traceless (trace-free) symmetric two-tensors on `W`. -/
def tracelessSubspace : Submodule ℝ (SymmetricTwoTensor W) := LinearMap.ker (traceMap W)

/-- Definitional unfolding of `tracelessSubspace W`. -/
theorem tracelessSubspace_def :
    tracelessSubspace W = LinearMap.ker (traceMap W) := by rfl

/-- Membership characterization for `tracelessSubspace W`. -/
@[simp, grind =] theorem mem_tracelessSubspace_iff {S : SymmetricTwoTensor W} :
    S ∈ tracelessSubspace W ↔ traceMap W S = 0 := by rfl

/-- Any traceless symmetric two-tensor is Hilbert–Schmidt orthogonal to `metricTwoTensor W`. -/
theorem inner_metricTwoTensor_eq_zero_of_mem_tracelessSubspace {S : SymmetricTwoTensor W}
    (hS : S ∈ tracelessSubspace W) : ⟪S, metricTwoTensor W⟫_ℝ = 0 := by
  rw [← traceMap_eq_inner_metricTwoTensor, (mem_tracelessSubspace_iff W).mp hS]

/-- Membership in `tracelessSubspace W` is equivalent to orthogonality to `metricTwoTensor W`. -/
theorem mem_tracelessSubspace_iff_inner_metricTwoTensor {S : SymmetricTwoTensor W} :
    S ∈ tracelessSubspace W ↔ ⟪S, metricTwoTensor W⟫_ℝ = 0 := by
  rw [mem_tracelessSubspace_iff, traceMap_eq_inner_metricTwoTensor]

end TraceAndMetric

/-! ### 4. Rank-One Reproducing Tensors, Orthonormal Bases, Dimensions, and Resolution -/

section RankOneAndResolution

variable (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- The symmetrized rank-one two-tensor `(a, b) ↦ (1 / 2) * (⟪u, a⟫ * ⟪v, b⟫ + ⟪v, a⟫ * ⟪u, b⟫)`
on `W`, representing the reproducing kernel for evaluation `S ↦ S u v`. -/
def symRankOne (u v : W) : SymmetricTwoTensor W where
  toBilinForm := LinearMap.mk₂ ℝ
    (fun a b ↦ (1 / 2 : ℝ) * (⟪u, a⟫_ℝ * ⟪v, b⟫_ℝ + ⟪v, a⟫_ℝ * ⟪u, b⟫_ℝ))
    (fun _ _ _ ↦ by simp only [inner_add_right]; ring)
    (fun _ _ _ ↦ by simp only [inner_smul_right, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [inner_add_right]; ring)
    (fun _ _ _ ↦ by simp only [inner_smul_right, smul_eq_mul]; ring)
  isSymm' := LinearMap.BilinForm.isSymm_def.mpr fun _ _ ↦ by simp only [LinearMap.mk₂_apply]; ring

/-- Pointwise evaluation formula for `symRankOne W u v`. -/
@[simp, grind =] theorem symRankOne_apply (u v a b : W) :
    symRankOne W u v a b = (1 / 2 : ℝ) * (⟪u, a⟫_ℝ * ⟪v, b⟫_ℝ + ⟪v, a⟫_ℝ * ⟪u, b⟫_ℝ) := by rfl

/-- Symmetry of `symRankOne` in its vector arguments: `symRankOne W u v = symRankOne W v u`. -/
theorem symRankOne_symm (u v : W) : symRankOne W u v = symRankOne W v u := by
  ext a b; simp only [symRankOne_apply]; ring

variable {W} [FiniteDimensional ℝ W]

/-- Reproducing property: `⟪S, symRankOne W u v⟫_ℝ = S u v`. -/
@[simp] theorem inner_symRankOne_left (S : SymmetricTwoTensor W) (u v : W) :
    ⟪S, symRankOne W u v⟫_ℝ = S u v := by
  let b := stdOrthonormalBasis ℝ W
  rw [SymmetricTwoTensor.inner_eq_sum S (symRankOne W u v) b]
  simp only [symRankOne_apply]
  have hsum (x y : W) : ∑ i, ∑ j, S (b i) (b j) * (⟪x, b i⟫_ℝ * ⟪y, b j⟫_ℝ) = S x y := by
    conv_rhs => rw [← b.sum_repr' x, S.map_sum_left]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    conv_rhs => rw [S.map_smul_left, ← b.sum_repr' y, S.map_sum_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [S.map_smul_right, real_inner_comm x (b i), real_inner_comm y (b j)]; ring
  simp_rw [mul_add, ← mul_assoc, mul_comm (S _ _) (1 / 2 : ℝ), mul_assoc,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsum u v, hsum v u, S.comm v u]; ring

/-- Reproducing property on the right: `⟪symRankOne W u v, S⟫_ℝ = S u v`. -/
@[simp] theorem inner_symRankOne_right (u v : W) (S : SymmetricTwoTensor W) :
    ⟪symRankOne W u v, S⟫_ℝ = S u v := by rw [real_inner_comm, inner_symRankOne_left]

/-- The metric trace of `symRankOne W u v` is `⟪u, v⟫_ℝ`. -/
theorem traceMap_symRankOne (u v : W) : traceMap W (symRankOne W u v) = ⟪u, v⟫_ℝ := by
  rw [traceMap_eq_inner_metricTwoTensor, inner_symRankOne_right, metricTwoTensor_apply]

private def symmetricTwoTensorBasisVec {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ W)
    (p : {p : Fin n × Fin n // p.1 ≤ p.2}) : SymmetricTwoTensor W :=
  if p.1.1 = p.1.2 then symRankOne W (b p.1.1) (b p.1.1)
  else √2 • symRankOne W (b p.1.1) (b p.1.2)

private lemma inner_symmetricTwoTensorBasisVec_right {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ W) (S : SymmetricTwoTensor W)
    (p : {p : Fin n × Fin n // p.1 ≤ p.2}) :
    ⟪S, symmetricTwoTensorBasisVec b p⟫_ℝ =
      if p.1.1 = p.1.2 then S (b p.1.1) (b p.1.1) else √2 * S (b p.1.1) (b p.1.2) := by
  dsimp [symmetricTwoTensorBasisVec]
  split_ifs <;> simp [inner_symRankOne_left, inner_smul_right]

private lemma orthonormal_symmetricTwoTensorBasisVec {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ W) :
    Orthonormal ℝ (symmetricTwoTensorBasisVec b) := by
  classical
  rw [orthonormal_iff_ite]
  rintro ⟨⟨i₁, j₁⟩, hp⟩ ⟨⟨i₂, j₂⟩, hq⟩
  dsimp only at hp hq
  rw [inner_symmetricTwoTensorBasisVec_right]; dsimp [symmetricTwoTensorBasisVec]
  by_cases hne : (⟨(i₁, j₁), hp⟩ : {p : Fin n × Fin n // p.1 ≤ p.2}) = ⟨(i₂, j₂), hq⟩
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp (Subtype.ext_iff.mp hne)
    by_cases h1 : i₁ = j₁
    · subst h1; simp [symRankOne_apply]; norm_num
    · have hlt : i₁ < j₁ := lt_of_le_of_ne hp h1
      simp only [eq_false h1, ↓reduceIte, SymmetricTwoTensor.smul_apply, symRankOne_apply,
        b.inner_eq_ite, eq_false hlt.ne', mul_one, mul_zero, add_zero]
      nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  · have hne' : ¬(i₁ = i₂ ∧ j₁ = j₂) := fun ⟨h1, h2⟩ ↦ hne (Subtype.ext (Prod.ext h1 h2))
    have hcross : ¬(j₁ = i₂ ∧ i₁ = j₂) := fun ⟨h1, h2⟩ ↦ hne' ⟨by omega, by omega⟩
    have hzero : symRankOne W (b i₁) (b j₁) (b i₂) (b j₂) = 0 := by
      simp only [symRankOne_apply, b.inner_eq_ite]
      by_cases a : i₁ = i₂ <;> by_cases c : j₁ = j₂ <;>
        by_cases d : j₁ = i₂ <;> by_cases e : i₁ = j₂ <;> simp_all
    simp only [eq_false hne, ↓reduceIte]
    split_ifs <;> simp_all [SymmetricTwoTensor.smul_apply]

/-- Explicit orthonormal basis of `SymmetricTwoTensor W` indexed by upper-triangular pairs
`{p : Fin n × Fin n // p.1 ≤ p.2}`, constructed from `b : OrthonormalBasis (Fin n) ℝ W`. -/
def symmetricTwoTensorOrthonormalBasis {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ W) :
    OrthonormalBasis {p : Fin n × Fin n // p.1 ≤ p.2} ℝ (SymmetricTwoTensor W) :=
  OrthonormalBasis.mkOfOrthogonalEqBot (orthonormal_symmetricTwoTensorBasisVec b) <| by
    rw [Submodule.eq_bot_iff]; intro S hS
    have horth (i j : Fin n) (hij : i ≤ j) : S (b i) (b j) = 0 := by
      have h0 := Submodule.inner_right_of_mem_orthogonal
        (Submodule.subset_span (Set.mem_range_self ⟨(i, j), hij⟩)) hS
      rw [real_inner_comm, inner_symmetricTwoTensorBasisVec_right] at h0; dsimp at h0
      split_ifs at h0 with heq
      · subst heq; exact h0
      · exact (mul_eq_zero.mp h0).resolve_left (by positivity)
    have hall (i j : Fin n) : S (b i) (b j) = 0 :=
      (le_total i j).elim (horth i j) (fun h ↦ S.comm (b i) (b j) ▸ horth j i h)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by
      rw [SymmetricTwoTensor.norm_sq_eq_sum S b]
      exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
        rw [hall i j, sq, mul_zero]))

/-- Pointwise evaluation formula for `symmetricTwoTensorOrthonormalBasis b`. -/
theorem symmetricTwoTensorOrthonormalBasis_apply {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ W)
    (p : {p : Fin n × Fin n // p.1 ≤ p.2}) (u v : W) :
    symmetricTwoTensorOrthonormalBasis b p u v =
      if p.1.1 = p.1.2 then ⟪b p.1.1, u⟫_ℝ * ⟪b p.1.1, v⟫_ℝ
      else (√2 / 2 : ℝ) * (⟪b p.1.1, u⟫_ℝ * ⟪b p.1.2, v⟫_ℝ +
        ⟪b p.1.2, u⟫_ℝ * ⟪b p.1.1, v⟫_ℝ) := by
  have hcoe : symmetricTwoTensorOrthonormalBasis b p = symmetricTwoTensorBasisVec b p :=
    congrFun (OrthonormalBasis.coe_of_orthogonal_eq_bot_mk _ _) p
  rw [hcoe]; dsimp [symmetricTwoTensorBasisVec]
  split_ifs <;> simp only [SymmetricTwoTensor.smul_apply, symRankOne_apply] <;> ring

private lemma card_upperTriangularFin (n : ℕ) :
    Fintype.card {p : Fin n × Fin n // p.1 ≤ p.2} = n * (n + 1) / 2 := by
  have heq : {p : Fin n × Fin n // p.1 ≤ p.2} ≃ Σ j : Fin n, Fin (j.1 + 1) :=
    ⟨fun p ↦ ⟨p.1.2, ⟨p.1.1.1, Nat.lt_succ_of_le p.2⟩⟩,
     fun q ↦ ⟨(⟨q.2.1, Nat.lt_of_lt_of_le q.2.2 q.1.isLt⟩, q.1), Nat.le_of_lt_succ q.2.2⟩,
     fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, ⟨_, _⟩⟩ ↦ rfl⟩
  rw [Fintype.card_congr heq, Fintype.card_sigma]
  simp only [Fintype.card_fin, Fin.sum_univ_eq_sum_range (fun k ↦ k + 1), Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one, Finset.sum_range_id]
  cases n with
  | zero => simp
  | succ k =>
    rw [show k + 1 - 1 = k by omega, mul_comm (k + 1) k,
      show (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) by ring,
      Nat.add_mul_div_left _ _ (by decide)]

/-- Dimension of the space of symmetric two-tensors: `dim S²(W) = n (n + 1) / 2`. -/
theorem finrank_symmetricTwoTensor :
    Module.finrank ℝ (SymmetricTwoTensor W) =
      Module.finrank ℝ W * (Module.finrank ℝ W + 1) / 2 := by
  let b := symmetricTwoTensorOrthonormalBasis (stdOrthonormalBasis ℝ W)
  rw [Module.finrank_eq_card_basis b.toBasis, card_upperTriangularFin]

/-- Dimension of the traceless subspace: `dim S₀²(W) = (n - 1) (n + 2) / 2`. -/
theorem finrank_tracelessSubspace :
    Module.finrank ℝ (tracelessSubspace W) =
      (Module.finrank ℝ W - 1) * (Module.finrank ℝ W + 2) / 2 := by
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ W) with hn0 | hn
  · have hle := Submodule.finrank_le (tracelessSubspace W)
    rw [finrank_symmetricTwoTensor, hn0] at hle
    simp only [hn0, zero_tsub, zero_mul, Nat.zero_div]; omega
  · have hrank := LinearMap.finrank_range_add_finrank_ker (traceMap W)
    rw [LinearMap.range_eq_top.mpr (traceMap_surjective W hn), finrank_top, Module.finrank_self,
      show LinearMap.ker (traceMap W) = tracelessSubspace W from rfl,
      finrank_symmetricTwoTensor] at hrank
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [Nat.succ_eq_add_one] at hm
    rw [hm, show (m + 1) * (m + 1 + 1) = m * (m + 3) + 2 by ring,
      Nat.add_div_right _ (by decide)] at hrank
    rw [hm, Nat.add_sub_cancel, show m + 1 + 2 = m + 3 by omega]; omega

/-- Orthogonal projection of `S : SymmetricTwoTensor W` onto `tracelessSubspace W`
when `1 ≤ Module.finrank ℝ W`. -/
theorem starProjection_tracelessSubspace (S : SymmetricTwoTensor W)
    (hn : 1 ≤ Module.finrank ℝ W) :
    (tracelessSubspace W).starProjection S =
      S - (traceMap W S / (Module.finrank ℝ W : ℝ)) • metricTwoTensor W := by
  have hn' : (Module.finrank ℝ W : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ ?_
  · rw [mem_tracelessSubspace_iff, map_sub, map_smul, smul_eq_mul, traceMap_metricTwoTensor,
      div_mul_cancel₀ _ hn', sub_self]
  · intro T hT
    rw [sub_sub_cancel, inner_smul_left, RCLike.conj_to_real, real_inner_comm,
      inner_metricTwoTensor_eq_zero_of_mem_tracelessSubspace (W := W) hT, mul_zero]

/-- Orthogonal projection of `symRankOne W u v` onto `S₀²(W)` when `1 ≤ Module.finrank ℝ W`. -/
theorem starProjection_symRankOne (u v : W) (hn : 1 ≤ Module.finrank ℝ W) :
    (tracelessSubspace W).starProjection (symRankOne W u v) =
      symRankOne W u v - (⟪u, v⟫_ℝ / (Module.finrank ℝ W : ℝ)) • metricTwoTensor W := by
  rw [starProjection_tracelessSubspace (symRankOne W u v) hn, traceMap_symRankOne]

/-- **Orthonormal Resolution of Identity on `S₀²(W)`**: for any orthonormal basis `b` of
`tracelessSubspace W` and any `u, v, w, z : W` (with `1 ≤ dim W`),
`∑ j, (b j) u v * (b j) w z = (1 / 2) * (⟪u, w⟫ * ⟪v, z⟫ + ⟪u, z⟫ * ⟪v, w⟫)`
`- (1 / dim W) * ⟪u, v⟫ * ⟪w, z⟫`. -/
theorem sum_orthonormalBasis_tracelessSubspace {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (tracelessSubspace W)) (hn : 1 ≤ Module.finrank ℝ W)
    (u v w z : W) :
    ∑ j : ι, (b j : SymmetricTwoTensor W) u v * (b j : SymmetricTwoTensor W) w z =
      (1 / 2 : ℝ) * (⟪u, w⟫_ℝ * ⟪v, z⟫_ℝ + ⟪u, z⟫_ℝ * ⟪v, w⟫_ℝ) -
        (1 / (Module.finrank ℝ W : ℝ)) * ⟪u, v⟫_ℝ * ⟪w, z⟫_ℝ := by
  have hcoeff (j : ι) (x y : W) : (b j : SymmetricTwoTensor W) x y =
      ⟪b j, (tracelessSubspace W).orthogonalProjectionOnto (symRankOne W x y)⟫_ℝ := by
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, inner_symRankOne_left]
  calc ∑ j : ι, (b j : SymmetricTwoTensor W) u v * (b j : SymmetricTwoTensor W) w z
      = ∑ j : ι, ⟪(tracelessSubspace W).orthogonalProjectionOnto (symRankOne W u v), b j⟫_ℝ *
          ⟪b j, (tracelessSubspace W).orthogonalProjectionOnto (symRankOne W w z)⟫_ℝ :=
          Finset.sum_congr rfl fun j _ ↦ by rw [hcoeff j u v, hcoeff j w z, real_inner_comm (b j)]
    _ = ⟪(tracelessSubspace W).starProjection (symRankOne W u v), symRankOne W w z⟫_ℝ := by
          rw [b.sum_inner_mul_inner, Submodule.coe_inner]
          simp_rw [Submodule.coe_orthogonalProjectionOnto_apply]
          rw [← Submodule.inner_starProjection_left_eq_right,
            Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _)]
    _ = (1 / 2 : ℝ) * (⟪u, w⟫_ℝ * ⟪v, z⟫_ℝ + ⟪u, z⟫_ℝ * ⟪v, w⟫_ℝ) -
          (1 / (Module.finrank ℝ W : ℝ)) * ⟪u, v⟫_ℝ * ⟪w, z⟫_ℝ := by
          rw [inner_symRankOne_left, starProjection_symRankOne u v hn]
          simp only [SymmetricTwoTensor.sub_apply, SymmetricTwoTensor.smul_apply,
            symRankOne_apply, metricTwoTensor_apply]; ring

end RankOneAndResolution

/-! ### 5. Self-Adjoint Endomorphism Correspondence and Action on Quadrilinear Forms -/

section EndomorphismAndQuadAction

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

namespace SymmetricTwoTensor

/-- The symmetric linear endomorphism `S.toEnd : W →ₗ[ℝ] W` uniquely characterized by
`⟪S.toEnd u, v⟫_ℝ = S u v`. -/
def toEnd (S : SymmetricTwoTensor W) : W →ₗ[ℝ] W where
  toFun u := ∑ i, S u (stdOrthonormalBasis ℝ W i) • stdOrthonormalBasis ℝ W i
  map_add' _ _ := by simp only [map_add_left, add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp only [map_smul_left, RingHom.id_apply, Finset.smul_sum, smul_smul]

/-- Definitional unfolding of `SymmetricTwoTensor.toEnd`. -/
theorem toEnd_def (S : SymmetricTwoTensor W) (u : W) :
    S.toEnd u = ∑ i, S u (stdOrthonormalBasis ℝ W i) • stdOrthonormalBasis ℝ W i := by rfl

/-- Fundamental inner-product characterization on the left: `⟪S.toEnd u, v⟫_ℝ = S u v`. -/
@[simp] theorem inner_toEnd_left (S : SymmetricTwoTensor W) (u v : W) :
    ⟪S.toEnd u, v⟫_ℝ = S u v := by
  let b := stdOrthonormalBasis ℝ W
  rw [toEnd_def, sum_inner]
  conv_rhs => rw [← b.sum_repr' v, S.map_sum_right]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [S.map_smul_right, real_inner_smul_left, mul_comm]

/-- Fundamental inner-product characterization on the right: `⟪u, S.toEnd v⟫_ℝ = S u v`. -/
@[simp] theorem inner_toEnd_right (S : SymmetricTwoTensor W) (u v : W) :
    ⟪u, S.toEnd v⟫_ℝ = S u v := by rw [real_inner_comm, inner_toEnd_left, S.comm]

/-- Symmetry (self-adjointness) of `S.toEnd`: `⟪S.toEnd u, v⟫_ℝ = ⟪u, S.toEnd v⟫_ℝ`. -/
theorem isSymmetric_toEnd (S : SymmetricTwoTensor W) : S.toEnd.IsSymmetric :=
  fun u v ↦ by rw [inner_toEnd_left, inner_toEnd_right]

/-- Orthonormal-basis expansion of `S.toEnd u` for any orthonormal basis `b`. -/
theorem toEnd_apply_eq_sum {ι : Type*} [Fintype ι] (S : SymmetricTwoTensor W)
    (b : OrthonormalBasis ι ℝ W) (u : W) : S.toEnd u = ∑ i, S u (b i) • b i := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_toEnd_left, sum_inner]
  conv_lhs => rw [← b.sum_repr' v, S.map_sum_right]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [S.map_smul_right, real_inner_smul_left, mul_comm]

/-- `toEnd` maps `0 : SymmetricTwoTensor W` to `0`. -/
@[simp] theorem toEnd_zero : (0 : SymmetricTwoTensor W).toEnd = 0 := by
  ext u; refine ext_inner_right ℝ fun v ↦ by simp

/-- `toEnd` preserves addition. -/
@[simp] theorem toEnd_add (S₁ S₂ : SymmetricTwoTensor W) :
    (S₁ + S₂).toEnd = S₁.toEnd + S₂.toEnd := by
  ext u; refine ext_inner_right ℝ fun v ↦ by simp [inner_add_left]

/-- `toEnd` preserves subtraction. -/
@[simp] theorem toEnd_sub (S₁ S₂ : SymmetricTwoTensor W) :
    (S₁ - S₂).toEnd = S₁.toEnd - S₂.toEnd := by
  ext u; refine ext_inner_right ℝ fun v ↦ by simp [inner_sub_left]

/-- `toEnd` preserves negation. -/
@[simp] theorem toEnd_neg (S : SymmetricTwoTensor W) : (-S).toEnd = -S.toEnd := by
  ext u; refine ext_inner_right ℝ fun v ↦ by simp

/-- `toEnd` preserves scalar multiplication. -/
@[simp] theorem toEnd_smul (c : ℝ) (S : SymmetricTwoTensor W) :
    (c • S).toEnd = c • S.toEnd := by
  ext u; refine ext_inner_right ℝ fun v ↦ by simp [real_inner_smul_left]

variable (W) in
/-- Bundled `ℝ`-linear embedding `SymmetricTwoTensor W →ₗ[ℝ] (W →ₗ[ℝ] W)` sending `S` to
`S.toEnd`. -/
def toEndLinear : SymmetricTwoTensor W →ₗ[ℝ] (W →ₗ[ℝ] W) where
  toFun := SymmetricTwoTensor.toEnd
  map_add' := toEnd_add
  map_smul' := toEnd_smul

/-- `toEndLinear W` is injective. -/
theorem toEndLinear_injective : Function.Injective (toEndLinear W) := fun S T h ↦ by
  ext u v; have h' : S.toEnd u = T.toEnd u := LinearMap.congr_fun h u
  rw [← inner_toEnd_left S u v, ← inner_toEnd_left T u v, h']

end SymmetricTwoTensor

/-- `toEnd` maps the metric two-tensor `metricTwoTensor W` to `LinearMap.id`. -/
@[simp] theorem toEnd_metricTwoTensor : (metricTwoTensor W).toEnd = LinearMap.id := by
  ext u; refine ext_inner_right ℝ fun v ↦ ?_
  rw [SymmetricTwoTensor.inner_toEnd_left, metricTwoTensor_apply, LinearMap.id_apply]

/-- Trace of `S.toEnd` in any orthonormal basis equals `traceMap W S`. -/
theorem sum_inner_toEnd_eq_traceMap {ι : Type*} [Fintype ι] (S : SymmetricTwoTensor W)
    (b : OrthonormalBasis ι ℝ W) : ∑ i, ⟪S.toEnd (b i), b i⟫_ℝ = traceMap W S := by
  simp only [SymmetricTwoTensor.inner_toEnd_left, traceMap_eq_sum W S b]

/-- Action of a symmetric two-tensor `S : SymmetricTwoTensor W` on a quadrilinear form
`T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ` by derivation through `S.toEnd`. -/
def symActionQuad (S : SymmetricTwoTensor W)
    (T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ) :
    W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun u v ↦ LinearMap.mk₂ ℝ
      (fun w z ↦ T (S.toEnd u) v w z + T u (S.toEnd v) w z +
        T u v (S.toEnd w) z + T u v w (S.toEnd z))
      (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; ring)
      (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring)
      (fun _ _ _ ↦ by simp only [map_add]; ring)
      (fun _ _ _ ↦ by simp only [map_smul, smul_eq_mul]; ring))
    (fun _ _ _ ↦ by ext; simp only [LinearMap.mk₂_apply, map_add, LinearMap.add_apply]; ring)
    (fun _ _ _ ↦ by
      ext; simp only [LinearMap.mk₂_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by ext; simp only [LinearMap.mk₂_apply, map_add, LinearMap.add_apply]; ring)
    (fun _ _ _ ↦ by
      ext; simp only [LinearMap.mk₂_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring)

/-- Pointwise evaluation formula for `symActionQuad S T`. -/
@[simp, grind =] theorem symActionQuad_apply (S : SymmetricTwoTensor W)
    (T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (u v w z : W) :
    symActionQuad S T u v w z =
      T (S.toEnd u) v w z + T u (S.toEnd v) w z +
        T u v (S.toEnd w) z + T u v w (S.toEnd z) := by rfl

/-- Zero law in the first argument of `symActionQuad`. -/
@[simp] theorem symActionQuad_zero_left (T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ) :
    symActionQuad (0 : SymmetricTwoTensor W) T = 0 := by ext u v w z; simp

/-- Additivity in the first argument of `symActionQuad`. -/
theorem symActionQuad_add_left (S₁ S₂ : SymmetricTwoTensor W)
    (T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ) :
    symActionQuad (S₁ + S₂) T = symActionQuad S₁ T + symActionQuad S₂ T := by
  ext u v w z; simp only [symActionQuad_apply, SymmetricTwoTensor.toEnd_add, LinearMap.add_apply,
    map_add]; ring

/-- Scalar homogeneity in the first argument of `symActionQuad`. -/
@[simp] theorem symActionQuad_smul_left (c : ℝ) (S : SymmetricTwoTensor W)
    (T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ) :
    symActionQuad (c • S) T = c • symActionQuad S T := by
  ext u v w z
  simp only [symActionQuad_apply, SymmetricTwoTensor.toEnd_smul, LinearMap.smul_apply, map_smul,
    smul_eq_mul]; ring

/-- Zero law in the second argument of `symActionQuad`. -/
@[simp] theorem symActionQuad_zero_right (S : SymmetricTwoTensor W) :
    symActionQuad S (0 : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ) = 0 := by ext u v w z; simp

/-- Additivity in the second argument of `symActionQuad`. -/
theorem symActionQuad_add_right (S : SymmetricTwoTensor W)
    (T₁ T₂ : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ) :
    symActionQuad S (T₁ + T₂) = symActionQuad S T₁ + symActionQuad S T₂ := by
  ext u v w z; simp only [symActionQuad_apply, LinearMap.add_apply]; ring

/-- Scalar homogeneity in the second argument of `symActionQuad`. -/
@[simp] theorem symActionQuad_smul_right (c : ℝ) (S : SymmetricTwoTensor W)
    (T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ) :
    symActionQuad S (c • T) = c • symActionQuad S T := by
  ext u v w z; simp only [symActionQuad_apply, LinearMap.smul_apply, smul_eq_mul]; ring

/-- Action of `metricTwoTensor W` on any quadrilinear form multiplies it by `4`. -/
@[simp] theorem symActionQuad_metricTwoTensor (T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ) :
    symActionQuad (metricTwoTensor W) T = (4 : ℝ) • T := by
  ext u v w z; simp only [symActionQuad_apply, toEnd_metricTwoTensor, LinearMap.id_apply,
    LinearMap.smul_apply, smul_eq_mul]; ring

/-- Coordinate orthonormal-basis expansion of `symActionQuad S T u v w z`. -/
theorem symActionQuad_apply_basis {ι : Type*} [Fintype ι] (S : SymmetricTwoTensor W)
    (T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (b : OrthonormalBasis ι ℝ W) (u v w z : W) :
    symActionQuad S T u v w z =
      (∑ i, S u (b i) * T (b i) v w z) + (∑ i, S v (b i) * T u (b i) w z) +
      (∑ i, S w (b i) * T u v (b i) z) + (∑ i, S z (b i) * T u v w (b i)) := by
  rw [symActionQuad_apply, S.toEnd_apply_eq_sum b u, S.toEnd_apply_eq_sum b v,
    S.toEnd_apply_eq_sum b w, S.toEnd_apply_eq_sum b z]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]

private lemma sum_linear_toEnd_mul {ι : Type*} [Fintype ι] (S : SymmetricTwoTensor W)
    (b : OrthonormalBasis ι ℝ W) (f g : W →ₗ[ℝ] ℝ) :
    ∑ i, f (S.toEnd (b i)) * g (b i) = ∑ i, f (b i) * g (S.toEnd (b i)) := by
  simp_rw [S.toEnd_apply_eq_sum b, map_sum, map_smul, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [S.comm (b j) (b i)]; ring

private lemma sum_three_swap₁ {ι : Type*} [Fintype ι] (F : ι → ι → ι → ℝ) :
    (∑ j, ∑ k, ∑ l, F j k l) = ∑ k, ∑ l, ∑ j, F j k l :=
  Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)

private lemma sum_four_swap₁ {ι : Type*} [Fintype ι] (F : ι → ι → ι → ι → ℝ) :
    (∑ i, ∑ j, ∑ k, ∑ l, F i j k l) = ∑ j, ∑ k, ∑ l, ∑ i, F i j k l :=
  Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ sum_three_swap₁ _)

/-- Self-adjointness of `symActionQuad S` with respect to `quadHilbertSchmidtInner`:
`⟨S · T₁, T₂⟩_HS = ⟨T₁, S · T₂⟩_HS`. -/
theorem quadHilbertSchmidtInner_symActionQuad_left (S : SymmetricTwoTensor W)
    (T₁ T₂ : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ) :
    LinearMap.BilinForm.quadHilbertSchmidtInner (symActionQuad S T₁) T₂ =
      LinearMap.BilinForm.quadHilbertSchmidtInner T₁ (symActionQuad S T₂) := by
  let b := stdOrthonormalBasis ℝ W
  rw [LinearMap.BilinForm.quadHilbertSchmidtInner_eq_sum _ _ b,
    LinearMap.BilinForm.quadHilbertSchmidtInner_eq_sum _ _ b]
  simp_rw [symActionQuad_apply, add_mul, mul_add, Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_
  · rw [sum_four_swap₁]; symm; rw [sum_four_swap₁]; symm
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
      Finset.sum_congr rfl fun l _ ↦ sum_linear_toEnd_mul S b
        ⟨⟨fun x ↦ T₁ x (b j) (b k) (b l), fun _ _ ↦ by simp⟩, fun _ _ ↦ by simp⟩
        ⟨⟨fun x ↦ T₂ x (b j) (b k) (b l), fun _ _ ↦ by simp⟩, fun _ _ ↦ by simp⟩
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sum_three_swap₁]; symm; rw [sum_three_swap₁]; symm
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ sum_linear_toEnd_mul S b
      ⟨⟨fun x ↦ T₁ (b i) x (b k) (b l), fun _ _ ↦ by simp⟩, fun _ _ ↦ by simp⟩
      ⟨⟨fun x ↦ T₂ (b i) x (b k) (b l), fun _ _ ↦ by simp⟩, fun _ _ ↦ by simp⟩
  · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]; symm; rw [Finset.sum_comm]; symm
    exact Finset.sum_congr rfl fun l _ ↦ sum_linear_toEnd_mul S b
      ⟨⟨fun x ↦ T₁ (b i) (b j) x (b l), fun _ _ ↦ by simp⟩, fun _ _ ↦ by simp⟩
      ⟨⟨fun x ↦ T₂ (b i) (b j) x (b l), fun _ _ ↦ by simp⟩, fun _ _ ↦ by simp⟩
  · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦
        sum_linear_toEnd_mul S b (T₁ (b i) (b j) (b k)) (T₂ (b i) (b j) (b k))

end EndomorphismAndQuadAction

/-! ### 6. Non-Degenerate Witness on `EuclideanSpace ℝ (Fin 3)` -/

section EuclideanThreeWitness

/-- Dimension of symmetric two-tensors on `EuclideanSpace ℝ (Fin 3)` equals `6`. -/
theorem finrank_symmetricTwoTensor_euclideanThree :
    Module.finrank ℝ (SymmetricTwoTensor (EuclideanSpace ℝ (Fin 3))) = 6 := by
  rw [finrank_symmetricTwoTensor, finrank_euclideanSpace_fin]

/-- Dimension of traceless symmetric two-tensors on `EuclideanSpace ℝ (Fin 3)` equals `5`. -/
theorem finrank_tracelessSubspace_euclideanThree :
    Module.finrank ℝ (tracelessSubspace (EuclideanSpace ℝ (Fin 3))) = 5 := by
  rw [finrank_tracelessSubspace, finrank_euclideanSpace_fin]

/-- A concrete non-diagonal traceless symmetric two-tensor on `EuclideanSpace ℝ (Fin 3)`,
represented by the symmetric matrix `[[1, 1, 0], [1, -1, 0], [0, 0, 0]]`. -/
def euclideanThreeTracelessForm : SymmetricTwoTensor (EuclideanSpace ℝ (Fin 3)) where
  toBilinForm := LinearMap.mk₂ ℝ
    (fun u v ↦ u 0 * v 0 - u 1 * v 1 + u 0 * v 1 + u 1 * v 0)
    (fun _ _ _ ↦ by simp only [PiLp.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [PiLp.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [PiLp.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [PiLp.smul_apply, smul_eq_mul]; ring)
  isSymm' := LinearMap.BilinForm.isSymm_def.mpr fun _ _ ↦ by simp only [LinearMap.mk₂_apply]; ring

/-- Coordinate formula for `euclideanThreeTracelessForm`. -/
@[simp] theorem euclideanThreeTracelessForm_apply (u v : EuclideanSpace ℝ (Fin 3)) :
    euclideanThreeTracelessForm u v = u 0 * v 0 - u 1 * v 1 + u 0 * v 1 + u 1 * v 0 := by rfl

/-- `euclideanThreeTracelessForm` belongs to the traceless subspace `S₀²(ℝ³)`. -/
theorem euclideanThreeTracelessForm_mem_tracelessSubspace :
    euclideanThreeTracelessForm ∈ tracelessSubspace (EuclideanSpace ℝ (Fin 3)) := by
  rw [mem_tracelessSubspace_iff, traceMap_eq_sum _ _ (EuclideanSpace.basisFun (Fin 3) ℝ)]
  simp [Fin.sum_univ_three]

/-- `euclideanThreeTracelessForm` has squared Hilbert–Schmidt norm `4` (hence is nonzero). -/
theorem norm_sq_euclideanThreeTracelessForm : ‖euclideanThreeTracelessForm‖ ^ 2 = 4 := by
  rw [SymmetricTwoTensor.norm_sq_eq_sum _ (EuclideanSpace.basisFun (Fin 3) ℝ)]
  simp [Fin.sum_univ_three]; norm_num

/-- Action of `euclideanThreeTracelessForm.toEnd` on standard basis vectors of `ℝ³`. -/
theorem toEnd_euclideanThreeTracelessForm_basisFun :
    let e := EuclideanSpace.basisFun (Fin 3) ℝ
    euclideanThreeTracelessForm.toEnd (e 0) = e 0 + e 1 ∧
      euclideanThreeTracelessForm.toEnd (e 1) = e 0 - e 1 ∧
      euclideanThreeTracelessForm.toEnd (e 2) = 0 := by
  intro e; refine ⟨?_, ?_, ?_⟩ <;> refine ext_inner_right ℝ fun v ↦ ?_
  · simp [e, SymmetricTwoTensor.inner_toEnd_left, inner_add_left,
      EuclideanSpace.inner_single_left]
  · simp [e, SymmetricTwoTensor.inner_toEnd_left, inner_sub_left,
      EuclideanSpace.inner_single_left]; ring
  · simp [e, SymmetricTwoTensor.inner_toEnd_left]

/-- Explicit evaluation of `symActionQuad euclideanThreeTracelessForm` on the Kulkarni–Nomizu
curvature tensor `(innerₗ _) ⊙ (innerₗ _)` on `EuclideanSpace ℝ (Fin 3)`. -/
theorem symActionQuad_euclideanThreeTracelessForm_kulkarniNomizu :
    let e := EuclideanSpace.basisFun (Fin 3) ℝ
    let R0 := LinearMap.BilinForm.kulkarniNomizu
      (innerₗ (EuclideanSpace ℝ (Fin 3))) (innerₗ (EuclideanSpace ℝ (Fin 3)))
    symActionQuad euclideanThreeTracelessForm R0 (e 0) (e 2) (e 0) (e 2) = -4 ∧
      symActionQuad euclideanThreeTracelessForm R0 (e 0) (e 1) (e 0) (e 1) = 0 := by
  intro e R0; rcases toEnd_euclideanThreeTracelessForm_basisFun with ⟨he0, he1, he2⟩
  dsimp only [e, R0]
  simp only [symActionQuad_apply, he0, he1, he2, map_add, map_sub, LinearMap.add_apply,
    LinearMap.sub_apply, map_zero, LinearMap.zero_apply,
    LinearMap.BilinForm.kulkarniNomizu_apply, innerₗ_apply_apply,
    (EuclideanSpace.basisFun (Fin 3) ℝ).inner_eq_ite]; norm_num

/-- Explicit evaluation of `sum_orthonormalBasis_tracelessSubspace` on `ℝ³`. -/
theorem sum_orthonormalBasis_tracelessSubspace_euclideanThree {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (tracelessSubspace (EuclideanSpace ℝ (Fin 3)))) :
    let e := EuclideanSpace.basisFun (Fin 3) ℝ
    (∑ j : ι, (b j : SymmetricTwoTensor (EuclideanSpace ℝ (Fin 3))) (e 0) (e 0) *
        (b j : SymmetricTwoTensor (EuclideanSpace ℝ (Fin 3))) (e 0) (e 0) = 2 / 3) ∧
      (∑ j : ι, (b j : SymmetricTwoTensor (EuclideanSpace ℝ (Fin 3))) (e 0) (e 0) *
        (b j : SymmetricTwoTensor (EuclideanSpace ℝ (Fin 3))) (e 1) (e 1) = -1 / 3) ∧
      (∑ j : ι, (b j : SymmetricTwoTensor (EuclideanSpace ℝ (Fin 3))) (e 0) (e 1) *
        (b j : SymmetricTwoTensor (EuclideanSpace ℝ (Fin 3))) (e 0) (e 1) = 1 / 2) := by
  intro e
  refine ⟨?_, ?_, ?_⟩ <;>
    rw [sum_orthonormalBasis_tracelessSubspace b (by rw [finrank_euclideanSpace_fin]; decide)] <;>
    simp [e.inner_eq_ite] <;> norm_num

end EuclideanThreeWitness

end RiemannianGeometry

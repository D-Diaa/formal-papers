module

public import PaperLib.Analysis.CStarAlgebra.PureState
public import PaperLib.Analysis.LocallyCompactQuantumGroups.CompactHaar.KacTraciality
public import PaperLib.Analysis.OperatorAlgebras.NoncommutativeGeometry.FreeSphere
public import Mathlib.RingTheory.HopfAlgebra.Basic

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.LinearAlgebra.Projection

/-!
# Unital Spatial Tensor Slices, Woronowicz Algebras, and Dense Coordinate Hopf `*`-Algebras

This module equips the minimal (spatial) C*-tensor product `SpatialTensorProduct A B` of unital
complex C*-algebras with its canonical unital C*-algebra structure, norm-contractive left and right
Fubini slice maps, point-separating product functionals, injectivity of the algebraic tensor map,
and the classical compact product isomorphism `C(X, ℂ) ⊗_min C(Y, ℂ) ≃⋆ₐ[ℂ] C(X × Y, ℂ)`. Building
on this analytic tensor calculus, it develops Woronowicz's compact matrix quantum group axioms
(`WoronowiczAlgebra N`), proves automatic biunitarity, involutivity of the C*-antipode, and the
dense coordinate Kac-type Hopf `*`-algebra theorem (`HopfAlgebra ℂ W.coordAlgebra`,
`TauCeti.StarCoalgebra ℂ W.coordAlgebra`, and `HopfAlgebra.IsKacAntipode ℂ W.coordAlgebra`).

## Main declarations

- `CStarAlgebra.SpatialTensorProduct.instCStarAlgebra`,
  `CStarAlgebra.SpatialTensorProduct.includeLeft`, `CStarAlgebra.SpatialTensorProduct.includeRight`,
  `CStarAlgebra.SpatialTensorProduct.algHom`, `CStarAlgebra.SpatialTensorProduct.swapEquiv`:
  unital C*-algebra structure, factor inclusions, algebraic tensor `*`-homomorphism, and flip
  isomorphism on `SpatialTensorProduct A B`.
- `CStarAlgebra.SpatialTensorProduct.sliceRight`, `CStarAlgebra.SpatialTensorProduct.sliceLeft`,
  `CStarAlgebra.SpatialTensorProduct.eq_of_forall_slice`,
  `CStarAlgebra.SpatialTensorProduct.algHom_injective`,
  `CStarAlgebra.SpatialTensorProduct.continuousMapProdEquiv`: contractive Fubini slice maps,
  point separation by product functionals, algebraic tensor injectivity, and classical compact
  product isomorphism.
- `CStarAlgebra.IsBiunitaryMatrix`, `CStarAlgebra.WoronowiczAlgebra`,
  `CStarAlgebra.WoronowiczAlgebra.coordAlgebra`,
  `CStarAlgebra.WoronowiczAlgebra.instHopfAlgebraCoordAlgebra`,
  `CStarAlgebra.WoronowiczAlgebra.instStarCoalgebraCoordAlgebra`,
  `CStarAlgebra.WoronowiczAlgebra.isKacAntipode_coordAlgebra`: Woronowicz compact matrix quantum
  group C*-algebras and their dense coordinate Kac-type Hopf `*`-algebras.
-/

@[expose] public section

open Filter Function Set Topology Coalgebra HopfAlgebra
open scoped CStarAlgebra InnerProductSpace Matrix Pointwise TensorProduct

namespace CStarAlgebra
universe u

/-! ### 1. Unital spatial C*-tensor product, contractive slices, and algebraic injectivity -/
section UnitalSpatialTensor

/-- On unital C*-algebras `A` and `B`, the elementary spatial operator `spatialElemOp A B 1 1` is
the identity bounded operator on `SpatialHilbert A B`. -/
theorem spatialElemOp_one_one (A B : Type u) [CStarAlgebra A] [CStarAlgebra B] :
    spatialElemOp A B 1 1 = 1 := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  have _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  let _ : PartialOrder B := CStarAlgebra.spectralOrder B
  have _ : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B
  have h1A : nonUnitalSpectralGNSRep A 1 = 1 := (unitalGelfandNaimarkRep A).map_one
  have h1B : nonUnitalSpectralGNSRep B 1 = 1 := (unitalGelfandNaimarkRep B).map_one
  refine extendTensorOp_ext fun ξ η ↦ ?_
  rw [spatialElemOp_tmul, h1A, h1B]; rfl

/-- The identity operator belongs to `spatialTensorSubalgebra A B` for unital `A` and `B`. -/
theorem one_mem_spatialTensorSubalgebra (A B : Type u) [CStarAlgebra A] [CStarAlgebra B] :
    (1 : SpatialHilbert A B →L[ℂ] SpatialHilbert A B) ∈ spatialTensorSubalgebra A B := by
  rw [← spatialElemOp_one_one A B]
  exact NonUnitalStarSubalgebra.le_topologicalClosure _ (Submodule.subset_span ⟨1, 1, rfl⟩)

namespace SpatialTensorProduct
section UnitalInstances
variable (A B : Type u) [CStarAlgebra A] [CStarAlgebra B]

noncomputable instance instOne : One (SpatialTensorProduct A B) :=
  ⟨⟨1, one_mem_spatialTensorSubalgebra A B⟩⟩

noncomputable instance instPowNat : Pow (SpatialTensorProduct A B) ℕ :=
  ⟨fun x n ↦ ⟨x.1 ^ n, by
    induction n with
    | zero => rw [pow_zero]; exact one_mem_spatialTensorSubalgebra A B
    | succ n ih => rw [pow_succ]; exact (spatialTensorSubalgebra A B).mul_mem ih x.2⟩⟩

noncomputable instance instNatCast : NatCast (SpatialTensorProduct A B) :=
  ⟨fun n ↦ ⟨n, by
    induction n with
    | zero => rw [Nat.cast_zero]; exact (spatialTensorSubalgebra A B).zero_mem
    | succ n ih =>
      rw [Nat.cast_succ]; exact (spatialTensorSubalgebra A B).add_mem ih
        (one_mem_spatialTensorSubalgebra A B)⟩⟩

noncomputable instance instIntCast : IntCast (SpatialTensorProduct A B) :=
  ⟨fun z ↦ ⟨z, by
    cases z with
    | ofNat n =>
      rw [Int.ofNat_eq_natCast, Int.cast_natCast]; exact ((n : SpatialTensorProduct A B)).2
    | negSucc n =>
      rw [Int.cast_negSucc]
      exact (spatialTensorSubalgebra A B).neg_mem (((n + 1 : ℕ) : SpatialTensorProduct A B)).2⟩⟩

noncomputable instance instRing : Ring (SpatialTensorProduct A B) where
  __ := (inferInstance : NonUnitalRing (SpatialTensorProduct A B))
  one := 1
  one_mul x := SpatialTensorProduct.ext (one_mul x.1)
  mul_one x := SpatialTensorProduct.ext (mul_one x.1)
  npow n x := x ^ n
  npow_zero x := SpatialTensorProduct.ext (pow_zero x.1)
  npow_succ n x := SpatialTensorProduct.ext (pow_succ x.1 n)
  natCast n := n
  natCast_zero := SpatialTensorProduct.ext Nat.cast_zero
  natCast_succ n := SpatialTensorProduct.ext (Nat.cast_succ n)
  intCast z := z
  intCast_ofNat n := SpatialTensorProduct.ext <| by
    change ((Int.ofNat n : ℤ) : SpatialHilbert A B →L[ℂ] SpatialHilbert A B) =
      (n : SpatialHilbert A B →L[ℂ] SpatialHilbert A B)
    rw [Int.ofNat_eq_natCast, Int.cast_natCast]
  intCast_negSucc n := SpatialTensorProduct.ext (Int.cast_negSucc n)

noncomputable instance instAlgebra : Algebra ℂ (SpatialTensorProduct A B) :=
  Algebra.ofModule
    (fun c x y ↦ SpatialTensorProduct.ext <| by
      change (c • x.1) * y.1 = c • (x.1 * y.1); exact smul_mul_assoc c x.1 y.1)
    (fun c x y ↦ SpatialTensorProduct.ext <| by
      change x.1 * (c • y.1) = c • (x.1 * y.1); exact mul_smul_comm c x.1 y.1)

noncomputable instance instNormedRing : NormedRing (SpatialTensorProduct A B) where
  __ := instRing A B
  __ := (inferInstance : NonUnitalNormedRing (SpatialTensorProduct A B))

noncomputable instance instNormedAlgebra :
    NormedAlgebra ℂ (SpatialTensorProduct A B) where
  __ := instAlgebra A B
  norm_smul_le := norm_smul_le

/-- Canonical unital C*-algebra structure on `SpatialTensorProduct A B`. -/
noncomputable instance instCStarAlgebra : CStarAlgebra (SpatialTensorProduct A B) where
  __ := instNormedRing A B
  __ := instNormedAlgebra A B
  __ := (inferInstance : NonUnitalCStarAlgebra (SpatialTensorProduct A B))

/-- When `C` and `D` are commutative unital C*-algebras, `SpatialTensorProduct C D` is
commutative. -/
noncomputable instance instCommCStarAlgebra (C D : Type u) [CommCStarAlgebra C]
    [CommCStarAlgebra D] : CommCStarAlgebra (SpatialTensorProduct C D) where
  __ := instCStarAlgebra C D
  mul_comm x y := by
    apply SpatialTensorProduct.ext
    have hspan_comm : ∀ u ∈ spatialTensorAlgSpan C D, ∀ v ∈ spatialTensorAlgSpan C D,
        u * v = v * u := by
      intro u hu v hv
      let M : Submodule ℂ (SpatialHilbert C D →L[ℂ] SpatialHilbert C D) :=
        Submodule.span ℂ {T | ∃ (c : C) (d : D), T = spatialElemOp C D c d}
      have huM : u ∈ M := hu
      have hvM : v ∈ M := hv
      refine Submodule.span_induction (p := fun u _ ↦ u * v = v * u) ?_ ?_ ?_ ?_ huM
      · rintro _ ⟨c₁, d₁, rfl⟩
        refine Submodule.span_induction
          (p := fun v _ ↦ spatialElemOp C D c₁ d₁ * v = v * spatialElemOp C D c₁ d₁)
          ?_ ?_ ?_ ?_ hvM
        · rintro _ ⟨c₂, d₂, rfl⟩
          rw [spatialElemOp_mul, spatialElemOp_mul, mul_comm c₁ c₂, mul_comm d₁ d₂]
        · simp
        · intro w₁ w₂ _ _ h₁ h₂; rw [mul_add, add_mul, h₁, h₂]
        · intro z w _ hw; rw [mul_smul_comm, smul_mul_assoc, hw]
      · simp
      · intro u₁ u₂ _ _ h₁ h₂; rw [add_mul, mul_add, h₁, h₂]
      · intro z w _ hw; rw [smul_mul_assoc, mul_smul_comm, hw]
    have hleft : ∀ u ∈ spatialTensorAlgSpan C D, u * y.1 = y.1 * u := fun u hu ↦
      isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)
        |>.closure_subset_iff.mpr (fun v hv ↦ hspan_comm u hu v hv) y.2
    exact isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)
      |>.closure_subset_iff.mpr (fun u hu ↦ hleft u hu) x.2
end UnitalInstances
section AlgebraicCalculus
variable {A B : Type u} [CStarAlgebra A] [CStarAlgebra B]

@[simp, grind =] theorem tmul_one_one : tmul A B 1 1 = 1 :=
  SpatialTensorProduct.ext (spatialElemOp_one_one A B)

@[simp, grind =] theorem tmul_mul_tmul (a₁ a₂ : A) (b₁ b₂ : B) :
    tmul A B a₁ b₁ * tmul A B a₂ b₂ = tmul A B (a₁ * a₂) (b₁ * b₂) :=
  SpatialTensorProduct.ext <| show spatialElemOp A B a₁ b₁ * spatialElemOp A B a₂ b₂ =
    spatialElemOp A B (a₁ * a₂) (b₁ * b₂) from spatialElemOp_mul A B a₁ a₂ b₁ b₂

@[simp, grind =] theorem star_tmul (a : A) (b : B) :
    star (tmul A B a b) = tmul A B (star a) (star b) :=
  SpatialTensorProduct.ext <| show star (spatialElemOp A B a b) =
    spatialElemOp A B (star a) (star b) from spatialElemOp_star A B a b

variable (A B) in
/-- First-factor unital `*`-homomorphism `a ↦ a ⊗ 1` into `SpatialTensorProduct A B`. -/
noncomputable def includeLeft : A →⋆ₐ[ℂ] SpatialTensorProduct A B where
  toFun a := tmul A B a 1
  map_one' := tmul_one_one
  map_mul' a₁ a₂ := by rw [tmul_mul_tmul, one_mul]
  map_zero' := LinearMap.map_zero₂ (tmul A B) 1
  map_add' a₁ a₂ := LinearMap.map_add₂ (tmul A B) a₁ a₂ 1
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, LinearMap.map_smul₂,
      tmul_one_one]
  map_star' a := by rw [star_tmul, star_one]

variable (A B) in
/-- Second-factor unital `*`-homomorphism `b ↦ 1 ⊗ b` into `SpatialTensorProduct A B`. -/
noncomputable def includeRight : B →⋆ₐ[ℂ] SpatialTensorProduct A B where
  toFun b := tmul A B 1 b
  map_one' := tmul_one_one
  map_mul' b₁ b₂ := by rw [tmul_mul_tmul, one_mul]
  map_zero' := map_zero (tmul A B 1)
  map_add' b₁ b₂ := map_add (tmul A B 1) b₁ b₂
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul, tmul_one_one]
  map_star' b := by rw [star_tmul, star_one]

@[simp, grind =] theorem includeLeft_apply (a : A) : includeLeft A B a = tmul A B a 1 := rfl

@[simp, grind =] theorem includeRight_apply (b : B) : includeRight A B b = tmul A B 1 b := rfl

theorem includeLeft_mul_includeRight (a : A) (b : B) :
    includeLeft A B a * includeRight A B b = tmul A B a b := by
  rw [includeLeft_apply, includeRight_apply, tmul_mul_tmul, mul_one, one_mul]

theorem commute_includeLeft_includeRight (a : A) (b : B) :
    Commute (includeLeft A B a) (includeRight A B b) := by
  rw [Commute, SemiconjBy, includeLeft_mul_includeRight, includeLeft_apply, includeRight_apply,
    tmul_mul_tmul, one_mul, mul_one]

theorem norm_tmul_le (a : A) (b : B) : ‖tmul A B a b‖ ≤ ‖a‖ * ‖b‖ := by
  rw [← includeLeft_mul_includeRight]
  exact (norm_mul_le _ _).trans (mul_le_mul
    (NonUnitalStarAlgHom.norm_apply_le (includeLeft A B).toNonUnitalStarAlgHom a)
    (NonUnitalStarAlgHom.norm_apply_le (includeRight A B).toNonUnitalStarAlgHom b)
    (norm_nonneg _) (norm_nonneg a))

variable (A B) in
/-- Canonical unital `*`-homomorphism from the algebraic tensor product `A ⊗[ℂ] B` to
`SpatialTensorProduct A B`. -/
noncomputable def algHom : A ⊗[ℂ] B →⋆ₐ[ℂ] SpatialTensorProduct A B :=
  let f : A ⊗[ℂ] B →ₐ[ℂ] SpatialTensorProduct A B :=
    Algebra.TensorProduct.lift (includeLeft A B).toAlgHom (includeRight A B).toAlgHom
      commute_includeLeft_includeRight
  { toFun := f
    map_one' := f.map_one'
    map_mul' := f.map_mul'
    map_zero' := f.map_zero'
    map_add' := f.map_add'
    commutes' := f.commutes'
    map_star' := fun t ↦ by
      refine TensorProduct.inductionOn t (fun a b ↦ ?_) (fun x y hx hy ↦ ?_)
      · simp [f, TensorProduct.star_tmul]
      · rw [star_add, map_add, map_add, star_add, hx, hy] }

@[simp, grind =]
theorem algHom_tmul (a : A) (b : B) : algHom A B (a ⊗ₜ[ℂ] b) = tmul A B a b := by
  change includeLeft A B a * includeRight A B b = tmul A B a b
  exact includeLeft_mul_includeRight a b

variable (A B) in
/-- `algHom A B` has norm-dense range in `SpatialTensorProduct A B`. -/
theorem denseRange_algHom : DenseRange (algHom A B) := by
  refine (isSpatialCStarTensorProduct_spatialTensorProduct A B).1.mono ?_
  have hsub : Submodule.span ℂ {t | ∃ (a : A) (b : B), t = tmul A B a b} ≤
      (algHom A B).range.toSubalgebra.toSubmodule := by
    rw [Submodule.span_le]
    rintro _ ⟨a, b, rfl⟩
    exact ⟨a ⊗ₜ[ℂ] b, algHom_tmul a b⟩
  exact hsub

/-- Two unital `*`-homomorphisms out of `SpatialTensorProduct A B` into a C*-algebra `C` that
agree on all elementary tensors `tmul A B a b` are equal. -/
theorem hom_ext {C : Type*} [CStarAlgebra C] {φ ψ : SpatialTensorProduct A B →⋆ₐ[ℂ] C}
    (h : ∀ (a : A) (b : B), φ (tmul A B a b) = ψ (tmul A B a b)) : φ = ψ := by
  have hcont_φ : Continuous φ :=
    NonUnitalStarAlgHom.instContinuousLinearMapClassComplex.map_continuous φ.toNonUnitalStarAlgHom
  have hcont_ψ : Continuous ψ :=
    NonUnitalStarAlgHom.instContinuousLinearMapClassComplex.map_continuous ψ.toNonUnitalStarAlgHom
  have halg : ∀ t : A ⊗[ℂ] B, φ (algHom A B t) = ψ (algHom A B t) := fun t ↦ by
    refine TensorProduct.inductionOn t (fun a b ↦ ?_) (fun x y hx hy ↦ ?_)
    · rw [algHom_tmul, h a b]
    · rw [map_add, map_add, map_add, hx, hy]
  exact DFunLike.coe_injective
    (DenseRange.equalizer (denseRange_algHom A B) hcont_φ hcont_ψ (funext halg))

end AlgebraicCalculus

section SwapAndSlices

/-- Dense algebraic tensor-flip linear map into `SpatialHilbert B A`. -/
noncomputable def swapHilbertLinear (A B : Type u) [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] :
    SpectralGNSSpace A ⊗[ℂ] SpectralGNSSpace B →ₗ[ℂ] SpatialHilbert B A :=
  (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ)
    (E := SpectralGNSSpace B ⊗[ℂ] SpectralGNSSpace A)).toLinearMap.comp
    (TensorProduct.comm ℂ (SpectralGNSSpace A) (SpectralGNSSpace B)).toLinearMap

private lemma inner_swapHilbertLinear (A B : Type u) [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] (x y : SpectralGNSSpace A ⊗[ℂ] SpectralGNSSpace B) :
    ⟪swapHilbertLinear A B x, swapHilbertLinear A B y⟫_ℂ = ⟪x, y⟫_ℂ := by
  refine TensorProduct.inductionOn x (fun ξ₁ η₁ ↦ ?_) (fun x₁ x₂ hx₁ hx₂ ↦ ?_)
  · refine TensorProduct.inductionOn y (fun ξ₂ η₂ ↦ ?_) (fun y₁ y₂ hy₁ hy₂ ↦ ?_)
    · change ⟪((η₁ ⊗ₜ[ℂ] ξ₁ : _) : SpatialHilbert B A),
          ((η₂ ⊗ₜ[ℂ] ξ₂ : _) : SpatialHilbert B A)⟫_ℂ = ⟪ξ₁ ⊗ₜ[ℂ] η₁, ξ₂ ⊗ₜ[ℂ] η₂⟫_ℂ
      rw [UniformSpace.Completion.inner_coe, TensorProduct.inner_tmul, TensorProduct.inner_tmul,
        mul_comm]
    · simp only [map_add, inner_add_right, hy₁, hy₂]
  · simp only [map_add, inner_add_left, hx₁, hx₂]

private lemma norm_swapHilbertLinear (A B : Type u) [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] (x : SpectralGNSSpace A ⊗[ℂ] SpectralGNSSpace B) :
    ‖swapHilbertLinear A B x‖ ≤ 1 * ‖(x : SpatialHilbert A B)‖ := by
  rw [one_mul, UniformSpace.Completion.norm_coe]
  have hsq : ‖swapHilbertLinear A B x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ), inner_swapHilbertLinear]
  nlinarith [norm_nonneg (swapHilbertLinear A B x), norm_nonneg x]

/-- Unitary tensor-flip operator `SpatialHilbert A B →L[ℂ] SpatialHilbert B A`. -/
noncomputable def swapHilbertCLM (A B : Type u) [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] :
    SpatialHilbert A B →L[ℂ] SpatialHilbert B A :=
  (swapHilbertLinear A B).extendOfNorm
    (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ)
      (E := SpectralGNSSpace A ⊗[ℂ] SpectralGNSSpace B)).toLinearMap

private lemma swapHilbertCLM_tmul (A B : Type u) [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] (ξ : SpectralGNSSpace A) (η : SpectralGNSSpace B) :
    swapHilbertCLM A B ((ξ ⊗ₜ[ℂ] η : _) : SpatialHilbert A B) =
      ((η ⊗ₜ[ℂ] ξ : _) : SpatialHilbert B A) := by
  dsimp only [swapHilbertCLM]
  exact LinearMap.extendOfNorm_eq UniformSpace.Completion.denseRange_coe
    ⟨1, norm_swapHilbertLinear A B⟩ (ξ ⊗ₜ[ℂ] η)

private lemma swapHilbertCLM_comp_self (A B : Type u) [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] :
    (swapHilbertCLM B A).comp (swapHilbertCLM A B) = ContinuousLinearMap.id ℂ _ := by
  refine extendTensorOp_ext fun ξ η ↦ ?_
  rw [ContinuousLinearMap.comp_apply, swapHilbertCLM_tmul, swapHilbertCLM_tmul,
    ContinuousLinearMap.id_apply]

private lemma adjoint_swapHilbertCLM (A B : Type u) [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] :
    (swapHilbertCLM A B).adjoint = swapHilbertCLM B A := by
  refine ContinuousLinearMap.ext fun ζ₁ ↦ ext_inner_left ℂ fun ζ₂ ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  refine UniformSpace.Completion.induction_on₂ ζ₂ ζ₁
    (isClosed_eq (Continuous.inner (by fun_prop) continuous_snd)
      (Continuous.inner continuous_fst (by fun_prop))) fun x y ↦ ?_
  refine TensorProduct.inductionOn x (fun ξ₁ η₁ ↦ ?_) (fun x₁ x₂ hx₁ hx₂ ↦ ?_)
  · refine TensorProduct.inductionOn y (fun η₂ ξ₂ ↦ ?_) (fun y₁ y₂ hy₁ hy₂ ↦ ?_)
    · rw [swapHilbertCLM_tmul, swapHilbertCLM_tmul, UniformSpace.Completion.inner_coe,
        UniformSpace.Completion.inner_coe, TensorProduct.inner_tmul, TensorProduct.inner_tmul,
        mul_comm]
    · simp only [UniformSpace.Completion.coe_add, map_add, inner_add_right, hy₁, hy₂]
  · simp only [UniformSpace.Completion.coe_add, map_add, inner_add_left, hx₁, hx₂]

/-- Conjugation `*`-homomorphism on bounded operators induced by `swapHilbertCLM`. -/
noncomputable def swapOpHom (A B : Type u) [CStarAlgebra A] [CStarAlgebra B] :
    (SpatialHilbert A B →L[ℂ] SpatialHilbert A B) →⋆ₐ[ℂ]
      (SpatialHilbert B A →L[ℂ] SpatialHilbert B A) where
  toFun T := (swapHilbertCLM A B).comp (T.comp (swapHilbertCLM B A))
  map_one' := by
    change (swapHilbertCLM A B).comp ((ContinuousLinearMap.id ℂ _).comp (swapHilbertCLM B A)) =
      ContinuousLinearMap.id ℂ _
    rw [ContinuousLinearMap.id_comp, swapHilbertCLM_comp_self]
  map_mul' S T := by
    ext ζ
    simp only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply]
    have hcomp := DFunLike.congr_fun (swapHilbertCLM_comp_self A B)
      (T (swapHilbertCLM B A ζ))
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hcomp
    rw [hcomp]
  map_zero' := by ext ζ; simp
  map_add' S T := by ext ζ; simp
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    ext ζ
    simp only [smul_apply, one_apply_eq_self, ContinuousLinearMap.comp_apply, map_smul]
    exact congrArg (c • ·) (DFunLike.congr_fun (swapHilbertCLM_comp_self B A) ζ)
  map_star' T := by
    simp only [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp,
      adjoint_swapHilbertCLM, ContinuousLinearMap.comp_assoc]

private lemma swapOpHom_spatialElemOp (A B : Type u) [CStarAlgebra A] [CStarAlgebra B]
    (a : A) (b : B) :
    swapOpHom A B (spatialElemOp A B a b) = spatialElemOp B A b a := by
  refine extendTensorOp_ext fun η ξ ↦ ?_
  dsimp only [swapOpHom, StarAlgHom.coe_mk, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
    OneHom.coe_mk, ContinuousLinearMap.comp_apply]
  rw [swapHilbertCLM_tmul, spatialElemOp_tmul, swapHilbertCLM_tmul, spatialElemOp_tmul]

lemma swapOpHom_mem_subalgebra (A B : Type u) [CStarAlgebra A] [CStarAlgebra B]
    {T : SpatialHilbert A B →L[ℂ] SpatialHilbert A B} (hT : T ∈ spatialTensorSubalgebra A B) :
    swapOpHom A B T ∈ spatialTensorSubalgebra B A := by
  have hcont : Continuous (swapOpHom A B) :=
    NonUnitalStarAlgHom.instContinuousLinearMapClassComplex.map_continuous
      (swapOpHom A B).toNonUnitalStarAlgHom
  have hspan : ∀ S ∈ spatialTensorAlgSpan A B, swapOpHom A B S ∈ spatialTensorSubalgebra B A := by
    intro S hS
    let M : Submodule ℂ (SpatialHilbert A B →L[ℂ] SpatialHilbert A B) :=
      Submodule.span ℂ {U | ∃ (a : A) (b : B), U = spatialElemOp A B a b}
    have hSM : S ∈ M := hS
    refine Submodule.span_induction
      (p := fun S _ ↦ swapOpHom A B S ∈ spatialTensorSubalgebra B A) ?_ ?_ ?_ ?_ hSM
    · rintro _ ⟨a, b, rfl⟩
      rw [swapOpHom_spatialElemOp]
      exact NonUnitalStarSubalgebra.le_topologicalClosure _ (Submodule.subset_span ⟨b, a, rfl⟩)
    · rw [map_zero]; exact (spatialTensorSubalgebra B A).zero_mem
    · intro u v _ _ hu hv; rw [map_add]; exact (spatialTensorSubalgebra B A).add_mem hu hv
    · intro c u _ hu; rw [map_smul]; exact (spatialTensorSubalgebra B A).smul_mem c hu
  exact ((isClosed_spatialTensorSubalgebra B A).preimage hcont).closure_subset_iff.mpr hspan hT

/-- Canonical tensor-flip `*`-homomorphism
`SpatialTensorProduct A B →⋆ₐ[ℂ] SpatialTensorProduct B A`. -/
noncomputable def swapStarAlgHom (A B : Type u) [CStarAlgebra A] [CStarAlgebra B] :
    SpatialTensorProduct A B →⋆ₐ[ℂ] SpatialTensorProduct B A where
  toFun x := ⟨swapOpHom A B x.1, swapOpHom_mem_subalgebra A B x.2⟩
  map_one' := SpatialTensorProduct.ext (swapOpHom A B).map_one'
  map_mul' x y := SpatialTensorProduct.ext ((swapOpHom A B).map_mul' x.1 y.1)
  map_zero' := SpatialTensorProduct.ext (swapOpHom A B).map_zero'
  map_add' x y := SpatialTensorProduct.ext ((swapOpHom A B).map_add' x.1 y.1)
  commutes' c := SpatialTensorProduct.ext ((swapOpHom A B).commutes' c)
  map_star' x := SpatialTensorProduct.ext ((swapOpHom A B).map_star' x.1)

lemma swapOpHom_swapOpHom (A B : Type u) [CStarAlgebra A] [CStarAlgebra B]
    (T : SpatialHilbert A B →L[ℂ] SpatialHilbert A B) :
    swapOpHom B A (swapOpHom A B T) = T := by
  ext ζ
  change swapHilbertCLM B A (swapHilbertCLM A B (T (swapHilbertCLM B A (swapHilbertCLM A B ζ)))) =
    T ζ
  have h1 := DFunLike.congr_fun (swapHilbertCLM_comp_self A B) ζ
  have h2 := DFunLike.congr_fun (swapHilbertCLM_comp_self A B) (T ζ)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
  rw [h1, h2]

/-- Canonical tensor-flip `*`-isomorphism
`SpatialTensorProduct A B ≃⋆ₐ[ℂ] SpatialTensorProduct B A` sending `a ⊗ b ↦ b ⊗ a`. -/
noncomputable def swapEquiv (A B : Type u) [CStarAlgebra A] [CStarAlgebra B] :
    SpatialTensorProduct A B ≃⋆ₐ[ℂ] SpatialTensorProduct B A :=
  StarAlgEquiv.ofStarAlgHom (swapStarAlgHom A B) (swapStarAlgHom B A)
    (StarAlgHom.ext fun x ↦ SpatialTensorProduct.ext (swapOpHom_swapOpHom _ _ x.1))
    (StarAlgHom.ext fun x ↦ SpatialTensorProduct.ext (swapOpHom_swapOpHom _ _ x.1))

@[simp, grind =]
theorem swapEquiv_tmul {A B : Type u} [CStarAlgebra A] [CStarAlgebra B] (a : A) (b : B) :
    swapEquiv A B (tmul A B a b) = tmul B A b a :=
  SpatialTensorProduct.ext <| by
    change swapOpHom A B (spatialElemOp A B a b) = spatialElemOp B A b a
    exact swapOpHom_spatialElemOp A B a b

@[simp, grind =]
theorem swapEquiv_symm {A B : Type u} [CStarAlgebra A] [CStarAlgebra B] :
    (swapEquiv A B).symm = swapEquiv B A :=
  StarAlgEquiv.ext fun _ ↦ rfl

private lemma opNorm_le_of_inner_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (T : H →L[ℂ] H) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ ξ η : H, ‖⟪ξ, T η⟫_ℂ‖ ≤ C * ‖ξ‖ * ‖η‖) : ‖T‖ ≤ C := by
  refine T.opNorm_le_bound hC fun η ↦ ?_
  by_cases h0 : ‖T η‖ = 0
  · rw [h0]; positivity
  · have hpos : 0 < ‖T η‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have h1 := h (T η) η
    rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm, sq] at h1
    nlinarith

/-- Inclusion of `SpatialTensorProduct A B` into bounded operators on `SpatialHilbert A B`. -/
noncomputable def toSpatialOp {A B : Type u} [CStarAlgebra A] [CStarAlgebra B] :
    SpatialTensorProduct A B →L[ℂ] (SpatialHilbert A B →L[ℂ] SpatialHilbert A B) :=
  ({ toFun := fun U ↦ U.1
     map_add' := fun _ _ ↦ rfl
     map_smul' := fun _ _ ↦ rfl } : SpatialTensorProduct A B →ₗ[ℂ] _).mkContinuous 1
    fun U ↦ by rw [one_mul]; rfl

/-- Algebraic right slice map `id ⊗ θ : A ⊗[ℂ] B →ₗ[ℂ] A`. -/
noncomputable def algSliceRight {A B : Type u} [CStarAlgebra A] [CStarAlgebra B]
    (θ : B →ₗ[ℂ] ℂ) : A ⊗[ℂ] B →ₗ[ℂ] A :=
  TensorProduct.lift
    { toFun := fun a ↦ θ.smulRight a
      map_add' := fun a₁ a₂ ↦ LinearMap.ext fun b ↦ smul_add (θ b) a₁ a₂
      map_smul' := fun c a ↦ LinearMap.ext fun b ↦ smul_comm (θ b) c a }

private noncomputable def algSliceLeft {A B : Type u} [CStarAlgebra A] [CStarAlgebra B]
    (ψ : A →ₗ[ℂ] ℂ) : A ⊗[ℂ] B →ₗ[ℂ] B :=
  TensorProduct.lift
    { toFun := fun a ↦ ψ a • LinearMap.id
      map_add' := fun a₁ a₂ ↦ LinearMap.ext fun b ↦ by simp [add_smul]
      map_smul' := fun c a ↦ LinearMap.ext fun b ↦ by simp [mul_smul] }

private lemma norm_algSliceRight_le {A B : Type u} [CStarAlgebra A] [CStarAlgebra B]
    (θ : StrongDual ℂ B) (t : A ⊗[ℂ] B) :
    ‖algSliceRight θ.toLinearMap t‖ ≤ ‖θ‖ * ‖algHom A B t‖ := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  have _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  let _ : PartialOrder B := CStarAlgebra.spectralOrder B
  have _ : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B
  have hnormA (a : A) : ‖a‖ = ‖nonUnitalSpectralGNSRep A a‖ :=
    (norm_gelfandNaimarkRep A a).symm
  have hnormB (b : B) : ‖b‖ = ‖nonUnitalSpectralGNSRep B b‖ :=
    (norm_gelfandNaimarkRep B b).symm
  rw [hnormA]
  refine opNorm_le_of_inner_le (nonUnitalSpectralGNSRep A (algSliceRight θ.toLinearMap t))
    (mul_nonneg (norm_nonneg θ) (norm_nonneg _)) fun ξ₁ ξ₂ ↦ ?_
  let ψξ : A →ₗ[ℂ] ℂ :=
    { toFun := fun a ↦ ⟪ξ₁, nonUnitalSpectralGNSRep A a ξ₂⟫_ℂ
      map_add' := fun a₁ a₂ ↦ by rw [map_add, add_apply, inner_add_right]
      map_smul' := fun c a ↦ by rw [map_smul, smul_apply, inner_smul_right, RingHom.id_apply,
        smul_eq_mul] }
  let bξ : B := algSliceLeft ψξ t
  have hθb : ⟪ξ₁, nonUnitalSpectralGNSRep A (algSliceRight θ.toLinearMap t) ξ₂⟫_ℂ = θ bξ := by
    change ψξ (algSliceRight θ.toLinearMap t) = θ (algSliceLeft ψξ t)
    refine TensorProduct.inductionOn t (fun a b ↦ ?_) (fun x y hx hy ↦ ?_)
    · simp [algSliceRight, algSliceLeft, mul_comm]
    · simp only [map_add, hx, hy]
  have hinnerB (η₁ η₂ : SpectralGNSSpace B) :
      ⟪η₁, nonUnitalSpectralGNSRep B (algSliceLeft ψξ t) η₂⟫_ℂ =
        ⟪((ξ₁ ⊗ₜ[ℂ] η₁ : _) : SpatialHilbert A B),
          toSpatialOp (algHom A B t) ((ξ₂ ⊗ₜ[ℂ] η₂ : _) : SpatialHilbert A B)⟫_ℂ := by
    refine TensorProduct.inductionOn t (fun a b ↦ ?_) (fun x y hx hy ↦ ?_)
    · rw [algHom_tmul]
      change ⟪η₁, nonUnitalSpectralGNSRep B (ψξ a • b) η₂⟫_ℂ =
        ⟪((ξ₁ ⊗ₜ[ℂ] η₁ : _) : SpatialHilbert A B),
          spatialElemOp A B a b ((ξ₂ ⊗ₜ[ℂ] η₂ : _) : SpatialHilbert A B)⟫_ℂ
      rw [map_smul, smul_apply, inner_smul_right, spatialElemOp_tmul,
        UniformSpace.Completion.inner_coe, TensorProduct.inner_tmul]
      rfl
    · simp only [map_add, add_apply, inner_add_right, hx, hy]
  have hb_norm : ‖bξ‖ ≤ ‖algHom A B t‖ * ‖ξ₁‖ * ‖ξ₂‖ := by
    rw [hnormB]
    refine opNorm_le_of_inner_le (nonUnitalSpectralGNSRep B bξ) (by positivity) fun η₁ η₂ ↦ ?_
    rw [hinnerB]
    have hcs := @norm_inner_le_norm ℂ _ _ _ _
      ((ξ₁ ⊗ₜ[ℂ] η₁ : _) : SpatialHilbert A B)
      (toSpatialOp (algHom A B t) ((ξ₂ ⊗ₜ[ℂ] η₂ : _) : SpatialHilbert A B))
    have hvec₁ : ‖((ξ₁ ⊗ₜ[ℂ] η₁ : _) : SpatialHilbert A B)‖ = ‖ξ₁‖ * ‖η₁‖ := by
      rw [UniformSpace.Completion.norm_coe, TensorProduct.norm_tmul]
    have hvec₂ : ‖((ξ₂ ⊗ₜ[ℂ] η₂ : _) : SpatialHilbert A B)‖ = ‖ξ₂‖ * ‖η₂‖ := by
      rw [UniformSpace.Completion.norm_coe, TensorProduct.norm_tmul]
    have hop := (toSpatialOp (algHom A B t)).le_opNorm ((ξ₂ ⊗ₜ[ℂ] η₂ : _) : SpatialHilbert A B)
    rw [hvec₁] at hcs
    rw [hvec₂] at hop
    have hS : ‖toSpatialOp (algHom A B t)‖ = ‖algHom A B t‖ := rfl
    rw [hS] at hop
    have hmul : ‖ξ₁‖ * ‖η₁‖ * ‖toSpatialOp (algHom A B t)
        ((ξ₂ ⊗ₜ[ℂ] η₂ : _) : SpatialHilbert A B)‖ ≤
        ‖ξ₁‖ * ‖η₁‖ * (‖algHom A B t‖ * (‖ξ₂‖ * ‖η₂‖)) :=
      mul_le_mul_of_nonneg_left hop (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    linarith [hcs.trans hmul]
  rw [hθb]
  exact (θ.le_opNorm bξ).trans (by
    have := mul_le_mul_of_nonneg_left hb_norm (norm_nonneg θ)
    linarith)

/-- Right Fubini slice map `id ⊗ θ : SpatialTensorProduct A B →L[ℂ] A` associated to a continuous
linear functional `θ : StrongDual ℂ B`. -/
noncomputable def sliceRight {A B : Type u} [CStarAlgebra A] [CStarAlgebra B]
    (θ : StrongDual ℂ B) : SpatialTensorProduct A B →L[ℂ] A :=
  (algSliceRight θ.toLinearMap).extendOfNorm (algHom A B).toLinearMap

@[simp]
theorem sliceRight_algHom {A B : Type u} [CStarAlgebra A] [CStarAlgebra B]
    (θ : StrongDual ℂ B) (t : A ⊗[ℂ] B) :
    sliceRight θ (algHom A B t) = algSliceRight θ.toLinearMap t :=
  LinearMap.extendOfNorm_eq (denseRange_algHom A B) ⟨‖θ‖, norm_algSliceRight_le θ⟩ t

@[simp, grind =]
theorem sliceRight_tmul {A B : Type u} [CStarAlgebra A] [CStarAlgebra B]
    (θ : StrongDual ℂ B) (a : A) (b : B) :
    sliceRight θ (tmul A B a b) = θ b • a := by
  rw [← algHom_tmul, sliceRight_algHom]
  rfl

theorem norm_sliceRight_le {A B : Type u} [CStarAlgebra A] [CStarAlgebra B]
    (θ : StrongDual ℂ B) (T : SpatialTensorProduct A B) :
    ‖sliceRight θ T‖ ≤ ‖θ‖ * ‖T‖ :=
  LinearMap.norm_extendOfNorm_apply_le (denseRange_algHom A B) ‖θ‖ (norm_algSliceRight_le θ) T

/-- Left Fubini slice map `ψ ⊗ id : SpatialTensorProduct A B →L[ℂ] B` associated to a continuous
linear functional `ψ : StrongDual ℂ A`. -/
noncomputable def sliceLeft {A B : Type u} [CStarAlgebra A] [CStarAlgebra B]
    (ψ : StrongDual ℂ A) : SpatialTensorProduct A B →L[ℂ] B :=
  let swapCLM : SpatialTensorProduct A B →L[ℂ] SpatialTensorProduct B A :=
    (swapEquiv A B).toAlgEquiv.toLinearMap.mkContinuous 1 fun x ↦ by
      rw [one_mul]; exact (StarAlgEquiv.norm_map (swapEquiv A B) x).le
  (sliceRight ψ).comp swapCLM

@[simp, grind =]
theorem sliceLeft_tmul {A B : Type u} [CStarAlgebra A] [CStarAlgebra B]
    (ψ : StrongDual ℂ A) (a : A) (b : B) :
    sliceLeft ψ (tmul A B a b) = ψ a • b := by
  change sliceRight ψ (swapEquiv A B (tmul A B a b)) = ψ a • b
  rw [swapEquiv_tmul, sliceRight_tmul]

theorem norm_sliceLeft_le {A B : Type u} [CStarAlgebra A] [CStarAlgebra B]
    (ψ : StrongDual ℂ A) (T : SpatialTensorProduct A B) :
    ‖sliceLeft ψ T‖ ≤ ‖ψ‖ * ‖T‖ := by
  change ‖sliceRight ψ (swapEquiv A B T)‖ ≤ ‖ψ‖ * ‖T‖
  exact (norm_sliceRight_le ψ (swapEquiv A B T)).trans_eq (by rw [StarAlgEquiv.norm_map])

/-- Fubini symmetry `ψ ((id ⊗ θ) T) = θ ((ψ ⊗ id) T)` for continuous linear functionals on
`SpatialTensorProduct A B`. -/
theorem apply_sliceRight_eq_apply_sliceLeft {A B : Type u} [CStarAlgebra A] [CStarAlgebra B]
    (ψ : StrongDual ℂ A) (θ : StrongDual ℂ B) (T : SpatialTensorProduct A B) :
    ψ (sliceRight θ T) = θ (sliceLeft ψ T) := by
  let L : SpatialTensorProduct A B →L[ℂ] ℂ := ψ.comp (sliceRight θ)
  let R : SpatialTensorProduct A B →L[ℂ] ℂ := θ.comp (sliceLeft ψ)
  have halg : ∀ t : A ⊗[ℂ] B, L (algHom A B t) = R (algHom A B t) := fun t ↦ by
    refine TensorProduct.inductionOn t (fun a b ↦ ?_) (fun x y hx hy ↦ ?_)
    · simp [L, R, mul_comm]
    · simp only [map_add, hx, hy]
  exact congrFun (DenseRange.equalizer (denseRange_algHom A B) L.continuous
    R.continuous (funext halg)) T

/-- Product functionals `(ψ, θ) ↦ ψ (sliceRight θ ·)` separate all points of
`SpatialTensorProduct A B`. -/
theorem eq_of_forall_slice {A B : Type u} [CStarAlgebra A] [CStarAlgebra B]
    {T₁ T₂ : SpatialTensorProduct A B}
    (h : ∀ (ψ : StrongDual ℂ A) (θ : StrongDual ℂ B),
      ψ (sliceRight θ T₁) = ψ (sliceRight θ T₂)) : T₁ = T₂ := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  have _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  let _ : PartialOrder B := CStarAlgebra.spectralOrder B
  have _ : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B
  suffices h0 : ∀ S : SpatialTensorProduct A B,
      (∀ (ψ : StrongDual ℂ A) (θ : StrongDual ℂ B), ψ (sliceRight θ S) = 0) → S = 0 by
    exact sub_eq_zero.mp (h0 (T₁ - T₂) fun ψ θ ↦ by rw [map_sub, map_sub, h ψ θ, sub_self])
  intro S hS
  apply SpatialTensorProduct.ext
  change S.1 = (0 : SpatialHilbert A B →L[ℂ] SpatialHilbert A B)
  refine extendTensorOp_ext fun ξ₂ η₂ ↦ ext_inner_left ℂ fun ζ ↦ ?_
  rw [zero_apply, inner_zero_right]
  refine UniformSpace.Completion.induction_on ζ
    (isClosed_eq (Continuous.inner continuous_id continuous_const) continuous_const) fun x ↦ ?_
  refine TensorProduct.inductionOn x (fun ξ₁ η₁ ↦ ?_) (fun x₁ x₂ hx₁ hx₂ ↦ ?_)
  · let ψ : StrongDual ℂ A :=
      ({ toFun := fun a ↦ ⟪ξ₁, nonUnitalSpectralGNSRep A a ξ₂⟫_ℂ
         map_add' := fun a₁ a₂ ↦ by rw [map_add, add_apply, inner_add_right]
         map_smul' := fun c a ↦ by rw [map_smul, smul_apply, inner_smul_right, RingHom.id_apply,
           smul_eq_mul] } : A →ₗ[ℂ] ℂ).mkContinuous (‖ξ₁‖ * ‖ξ₂‖) fun a ↦ by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        have hcs := @norm_inner_le_norm ℂ _ _ _ _ ξ₁ (nonUnitalSpectralGNSRep A a ξ₂)
        have hop := (nonUnitalSpectralGNSRep A a).le_opNorm ξ₂
        have hle := NonUnitalStarAlgHom.norm_apply_le (nonUnitalSpectralGNSRep A) a
        have h1 : ‖nonUnitalSpectralGNSRep A a ξ₂‖ ≤ ‖a‖ * ‖ξ₂‖ :=
          hop.trans (mul_le_mul_of_nonneg_right hle (norm_nonneg ξ₂))
        have h2 := mul_le_mul_of_nonneg_left h1 (norm_nonneg ξ₁)
        linarith [hcs.trans h2]
    let θ : StrongDual ℂ B :=
      ({ toFun := fun b ↦ ⟪η₁, nonUnitalSpectralGNSRep B b η₂⟫_ℂ
         map_add' := fun b₁ b₂ ↦ by rw [map_add, add_apply, inner_add_right]
         map_smul' := fun c b ↦ by rw [map_smul, smul_apply, inner_smul_right, RingHom.id_apply,
           smul_eq_mul] } : B →ₗ[ℂ] ℂ).mkContinuous (‖η₁‖ * ‖η₂‖) fun b ↦ by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        have hcs := @norm_inner_le_norm ℂ _ _ _ _ η₁ (nonUnitalSpectralGNSRep B b η₂)
        have hop := (nonUnitalSpectralGNSRep B b).le_opNorm η₂
        have hle := NonUnitalStarAlgHom.norm_apply_le (nonUnitalSpectralGNSRep B) b
        have h1 : ‖nonUnitalSpectralGNSRep B b η₂‖ ≤ ‖b‖ * ‖η₂‖ :=
          hop.trans (mul_le_mul_of_nonneg_right hle (norm_nonneg η₂))
        have h2 := mul_le_mul_of_nonneg_left h1 (norm_nonneg η₁)
        linarith [hcs.trans h2]
    have hident : ∀ U : SpatialTensorProduct A B,
        ψ (sliceRight θ U) =
          ⟪((ξ₁ ⊗ₜ[ℂ] η₁ : _) : SpatialHilbert A B),
            toSpatialOp U ((ξ₂ ⊗ₜ[ℂ] η₂ : _) : SpatialHilbert A B)⟫_ℂ := by
      have hcontL : Continuous (fun U : SpatialTensorProduct A B ↦ ψ (sliceRight θ U)) :=
        (ψ.comp (sliceRight θ)).continuous
      have hcontR : Continuous (fun U : SpatialTensorProduct A B ↦
          ⟪((ξ₁ ⊗ₜ[ℂ] η₁ : _) : SpatialHilbert A B),
            toSpatialOp U ((ξ₂ ⊗ₜ[ℂ] η₂ : _) : SpatialHilbert A B)⟫_ℂ) :=
        Continuous.inner continuous_const
          ((ContinuousLinearMap.apply ℂ (SpatialHilbert A B)
            ((ξ₂ ⊗ₜ[ℂ] η₂ : _) : SpatialHilbert A B)).continuous.comp
            (toSpatialOp (A := A)).continuous)
      refine DenseRange.equalizer (denseRange_algHom A B) hcontL hcontR (funext fun t ↦ ?_) |>
        congrFun
      refine TensorProduct.inductionOn t (fun a b ↦ ?_) (fun u v hu hv ↦ ?_)
      · change ψ (sliceRight θ (algHom A B (a ⊗ₜ[ℂ] b))) =
          ⟪((ξ₁ ⊗ₜ[ℂ] η₁ : _) : SpatialHilbert A B),
            toSpatialOp (algHom A B (a ⊗ₜ[ℂ] b)) ((ξ₂ ⊗ₜ[ℂ] η₂ : _) : SpatialHilbert A B)⟫_ℂ
        rw [algHom_tmul, sliceRight_tmul, map_smul, smul_eq_mul]
        change θ b * ψ a = ⟪((ξ₁ ⊗ₜ[ℂ] η₁ : _) : SpatialHilbert A B),
          spatialElemOp A B a b ((ξ₂ ⊗ₜ[ℂ] η₂ : _) : SpatialHilbert A B)⟫_ℂ
        rw [spatialElemOp_tmul, UniformSpace.Completion.inner_coe, TensorProduct.inner_tmul]
        exact mul_comm _ _
      · dsimp only [Function.comp_apply] at hu hv ⊢
        rw [map_add, map_add, map_add, map_add, add_apply, inner_add_right, hu, hv]
    change ⟪((ξ₁ ⊗ₜ[ℂ] η₁ : _) : SpatialHilbert A B),
      toSpatialOp S ((ξ₂ ⊗ₜ[ℂ] η₂ : _) : SpatialHilbert A B)⟫_ℂ = 0
    rw [← hident S, hS ψ θ]
  · rw [UniformSpace.Completion.coe_add, inner_add_left, hx₁, hx₂, add_zero]

/-- **Algebraic tensor injectivity**: for any unital C*-algebras `A` and `B`, the canonical
`*`-homomorphism `algHom A B : A ⊗[ℂ] B →⋆ₐ[ℂ] SpatialTensorProduct A B` is injective. -/
theorem algHom_injective (A B : Type u) [CStarAlgebra A] [CStarAlgebra B] :
    Injective (algHom A B) := by
  rw [injective_iff_map_eq_zero]
  intro t ht
  have hsum : ∃ (n : ℕ) (a : Fin n → A) (b : Fin n → B), t = ∑ k : Fin n, a k ⊗ₜ[ℂ] b k := by
    refine TensorProduct.inductionOn t (fun a b ↦ ⟨1, fun _ ↦ a, fun _ ↦ b, by simp⟩) ?_
    rintro x y ⟨n₁, a₁, b₁, rfl⟩ ⟨n₂, a₂, b₂, rfl⟩
    refine ⟨n₁ + n₂, Fin.append a₁ a₂, Fin.append b₁ b₂, ?_⟩
    rw [Fin.sum_univ_add]; simp [Fin.append_left, Fin.append_right]
  rcases hsum with ⟨n, a, b, rfl⟩
  let V : Submodule ℂ B := Submodule.span ℂ (Set.range b)
  have _ : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (Set.finite_range b)
  let m := Module.finrank ℂ V; let e : Module.Basis (Fin m) ℂ V := Module.finBasis ℂ V
  have hb_exp (k : Fin n) : b k =
      ∑ j : Fin m, e.repr ⟨b k, Submodule.subset_span ⟨k, rfl⟩⟩ j • (e j : B) := by
    simpa only [map_sum, map_smul, Submodule.subtype_apply] using
      congrArg V.subtype (e.sum_repr ⟨b k, Submodule.subset_span ⟨k, rfl⟩⟩).symm
  let a' : Fin m → A := fun j ↦ ∑ k : Fin n, e.repr ⟨b k, Submodule.subset_span ⟨k, rfl⟩⟩ j • a k
  have ht_eq : ∑ k : Fin n, a k ⊗ₜ[ℂ] b k = ∑ j : Fin m, a' j ⊗ₜ[ℂ] (e j : B) := by
    conv_lhs => arg 2; ext k; rw [hb_exp k, TensorProduct.tmul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [a', TensorProduct.sum_tmul, TensorProduct.smul_tmul, TensorProduct.tmul_smul]
  rw [ht_eq] at ht ⊢
  have ha'_zero (j₀ : Fin m) : a' j₀ = 0 := by
    obtain ⟨θ, hθ_ext, -⟩ := exists_extension_norm_eq V (e.coord j₀).toContinuousLinearMap
    have hθ_basis (j : Fin m) : θ (e j : B) = if j = j₀ then 1 else 0 := by
      simpa [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, eq_comm] using
        hθ_ext (e j)
    have hslice := congrArg (sliceRight θ) ht
    simpa only [map_zero, map_sum, algHom_tmul, sliceRight_tmul, hθ_basis, ite_smul, one_smul,
      zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using hslice
  simp [ha'_zero]

/-- Product-point bounded linear functional `(f ⊗ g ↦ f p.1 * g p.2)`. -/
noncomputable def prodPointCLM {X Y : Type u} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] (p : X × Y) :
    SpatialTensorProduct C(X, ℂ) C(Y, ℂ) →L[ℂ] ℂ :=
  (ContinuousMap.evalCLM ℂ p.1).comp (sliceRight (ContinuousMap.evalCLM ℂ p.2))

@[simp]
lemma prodPointCLM_tmul {X Y : Type u} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] (p : X × Y) (f : C(X, ℂ)) (g : C(Y, ℂ)) :
    prodPointCLM p (tmul C(X, ℂ) C(Y, ℂ) f g) = f p.1 * g p.2 := by
  simp [prodPointCLM, mul_comm]

lemma prodPointCLM_one {X Y : Type u} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] (p : X × Y) :
    prodPointCLM p 1 = 1 := by
  rw [← tmul_one_one, prodPointCLM_tmul]; simp

lemma prodPointCLM_mul {X Y : Type u} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] (p : X × Y)
    (T₁ T₂ : SpatialTensorProduct C(X, ℂ) C(Y, ℂ)) :
    prodPointCLM p (T₁ * T₂) = prodPointCLM p T₁ * prodPointCLM p T₂ := by
  have halg : ∀ t₁ t₂ : C(X, ℂ) ⊗[ℂ] C(Y, ℂ),
      prodPointCLM p (algHom _ _ t₁ * algHom _ _ t₂) =
        prodPointCLM p (algHom _ _ t₁) * prodPointCLM p (algHom _ _ t₂) := fun t₁ t₂ ↦ by
    refine TensorProduct.inductionOn t₁ (fun f₁ g₁ ↦ ?_) (fun u₁ u₂ hu₁ hu₂ ↦ ?_)
    · refine TensorProduct.inductionOn t₂ (fun f₂ g₂ ↦ ?_) (fun v₁ v₂ hv₁ hv₂ ↦ ?_)
      · simp only [algHom_tmul, tmul_mul_tmul, prodPointCLM_tmul, ContinuousMap.mul_apply]; ring
      · simp only [map_add, mul_add, hv₁, hv₂]
    · simp only [map_add, add_mul, hu₁, hu₂]
  have hleft : ∀ t₁ : C(X, ℂ) ⊗[ℂ] C(Y, ℂ),
      prodPointCLM p (algHom _ _ t₁ * T₂) = prodPointCLM p (algHom _ _ t₁) * prodPointCLM p T₂ :=
    fun t₁ ↦ congrFun (DenseRange.equalizer (denseRange_algHom C(X, ℂ) C(Y, ℂ))
      ((prodPointCLM p).continuous.comp (continuous_const.mul continuous_id))
      (continuous_const.mul (prodPointCLM p).continuous) (funext fun t₂ ↦ halg t₁ t₂)) T₂
  exact congrFun (DenseRange.equalizer (denseRange_algHom C(X, ℂ) C(Y, ℂ))
    ((prodPointCLM p).continuous.comp (continuous_id.mul continuous_const))
    ((prodPointCLM p).continuous.mul continuous_const) (funext hleft)) T₁

lemma prodPointCLM_star {X Y : Type u} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] (p : X × Y)
    (T : SpatialTensorProduct C(X, ℂ) C(Y, ℂ)) :
    prodPointCLM p (star T) = star (prodPointCLM p T) := by
  have halg : ∀ t : C(X, ℂ) ⊗[ℂ] C(Y, ℂ),
      prodPointCLM p (star (algHom _ _ t)) = star (prodPointCLM p (algHom _ _ t)) := fun t ↦ by
    refine TensorProduct.inductionOn t (fun f g ↦ ?_) (fun u v hu hv ↦ ?_)
    · simp only [algHom_tmul, star_tmul, prodPointCLM_tmul, ContinuousMap.star_apply, star_mul']
    · simp only [map_add, star_add, hu, hv]
  exact congrFun (DenseRange.equalizer (denseRange_algHom C(X, ℂ) C(Y, ℂ))
    ((prodPointCLM p).continuous.comp continuous_star)
    (continuous_star.comp (prodPointCLM p).continuous) (funext halg)) T

/-- Product-point `*`-character `(f ⊗ g ↦ f p.1 * g p.2)` on
`SpatialTensorProduct C(X, ℂ) C(Y, ℂ)`. -/
noncomputable def prodPointStarAlgHom {X Y : Type u} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] (p : X × Y) :
    SpatialTensorProduct C(X, ℂ) C(Y, ℂ) →⋆ₐ[ℂ] ℂ where
  toFun := prodPointCLM p
  map_one' := prodPointCLM_one p
  map_mul' := prodPointCLM_mul p
  map_zero' := map_zero (prodPointCLM p)
  map_add' := map_add (prodPointCLM p)
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, prodPointCLM_one, smul_eq_mul, mul_one]; rfl
  map_star' := prodPointCLM_star p

/-- Product-point Gelfand character on `SpatialTensorProduct C(X, ℂ) C(Y, ℂ)`. -/
noncomputable def prodPointCharacter {X Y : Type u} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] (p : X × Y) :
    WeakDual.characterSpace ℂ (SpatialTensorProduct C(X, ℂ) C(Y, ℂ)) :=
  ⟨prodPointCLM p, by
    rw [WeakDual.CharacterSpace.eq_set_map_one_map_mul]
    exact ⟨prodPointCLM_one p, prodPointCLM_mul p⟩⟩

lemma continuous_prodPointCharacter (X Y : Type u) [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] :
    Continuous (prodPointCharacter (X := X) (Y := Y)) := by
  refine Continuous.subtype_mk (WeakDual.continuous_of_continuous_eval fun T ↦ ?_) _
  change Continuous (fun q : X × Y ↦ prodPointCLM q T)
  rw [continuous_iff_continuousAt]; intro p; rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  obtain ⟨t, ht_dist⟩ := Metric.denseRange_iff.mp (denseRange_algHom C(X, ℂ) C(Y, ℂ)) T (ε / 3)
    (by linarith)
  have hcont_alg : Continuous (fun q : X × Y ↦ prodPointCLM q (algHom _ _ t)) := by
    refine TensorProduct.inductionOn t (fun f g ↦ ?_) (fun u v hu hv ↦ ?_)
    · simp_rw [algHom_tmul, prodPointCLM_tmul]
      exact (f.continuous.comp continuous_fst).mul (g.continuous.comp continuous_snd)
    · simp_rw [map_add]; exact hu.add hv
  have hbound (r : X × Y) :
      dist (prodPointCLM r T) (prodPointCLM r (algHom _ _ t)) ≤ dist T (algHom _ _ t) := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    have h1 := (ContinuousMap.evalCLM ℂ r.1).le_opNorm
      (sliceRight (ContinuousMap.evalCLM ℂ r.2) (T - algHom _ _ t))
    have h2 := norm_sliceRight_le (ContinuousMap.evalCLM ℂ r.2) (T - algHom _ _ t)
    have hn1 : ‖(ContinuousMap.evalCLM ℂ r.1 : C(X, ℂ) →L[ℂ] ℂ)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
        simpa using ContinuousMap.norm_coe_le_norm f r.1
    have hn2 : ‖(ContinuousMap.evalCLM ℂ r.2 : C(Y, ℂ) →L[ℂ] ℂ)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun g ↦ by
        simpa using ContinuousMap.norm_coe_le_norm g r.2
    have h2' : ‖sliceRight (ContinuousMap.evalCLM ℂ r.2) (T - algHom _ _ t)‖ ≤
        ‖T - algHom _ _ t‖ :=
      h2.trans ((mul_le_mul_of_nonneg_right hn2 (norm_nonneg _)).trans_eq (one_mul _))
    exact h1.trans ((mul_le_mul_of_nonneg_right hn1 (norm_nonneg _)).trans (by simpa using h2'))
  filter_upwards [(Metric.tendsto_nhds.mp hcont_alg.continuousAt (ε / 3) (by linarith))] with q hq
  have htr1 := dist_triangle (prodPointCLM q T) (prodPointCLM q (algHom _ _ t)) (prodPointCLM p T)
  have htr2 := dist_triangle (prodPointCLM q (algHom _ _ t))
    (prodPointCLM p (algHom _ _ t)) (prodPointCLM p T)
  rw [dist_comm (prodPointCLM p (algHom _ _ t))] at htr2
  linarith [hbound q, hbound p]

lemma bijective_prodPointCharacter (X Y : Type u) [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] :
    Bijective (prodPointCharacter (X := X) (Y := Y)) := by
  refine ⟨fun p₁ p₂ hp ↦ ?_, fun ω ↦ ?_⟩
  · have hx : WeakDual.CharacterSpace.homeoEval X ℂ p₁.1 =
        WeakDual.CharacterSpace.homeoEval X ℂ p₂.1 := by
      ext f
      have hf := congrArg (fun χ : WeakDual.characterSpace ℂ _ ↦ χ (includeLeft _ _ f)) hp
      change prodPointCLM p₁ (tmul _ _ f 1) = prodPointCLM p₂ (tmul _ _ f 1) at hf
      simp only [prodPointCLM_tmul, ContinuousMap.one_apply, mul_one] at hf
      exact hf
    have hy : WeakDual.CharacterSpace.homeoEval Y ℂ p₁.2 =
        WeakDual.CharacterSpace.homeoEval Y ℂ p₂.2 := by
      ext g
      have hg := congrArg (fun χ : WeakDual.characterSpace ℂ _ ↦ χ (includeRight _ _ g)) hp
      change prodPointCLM p₁ (tmul _ _ 1 g) = prodPointCLM p₂ (tmul _ _ 1 g) at hg
      simp only [prodPointCLM_tmul, ContinuousMap.one_apply, one_mul] at hg
      exact hg
    exact Prod.ext ((WeakDual.CharacterSpace.homeoEval X ℂ).injective hx)
      ((WeakDual.CharacterSpace.homeoEval Y ℂ).injective hy)
  · let ωHom : SpatialTensorProduct C(X, ℂ) C(Y, ℂ) →⋆ₐ[ℂ] ℂ :=
      { WeakDual.CharacterSpace.toAlgHom ω with map_star' := fun T ↦ map_star ω T }
    let ωX := WeakDual.CharacterSpace.compContinuousMap (includeLeft C(X, ℂ) C(Y, ℂ)) ω
    let ωY := WeakDual.CharacterSpace.compContinuousMap (includeRight C(X, ℂ) C(Y, ℂ)) ω
    let x : X := (WeakDual.CharacterSpace.homeoEval X ℂ).symm ωX
    let y : Y := (WeakDual.CharacterSpace.homeoEval Y ℂ).symm ωY
    have hx (f : C(X, ℂ)) : f x = ω (includeLeft C(X, ℂ) C(Y, ℂ) f) :=
      congrArg (fun χ : WeakDual.characterSpace ℂ C(X, ℂ) ↦ χ f)
        ((WeakDual.CharacterSpace.homeoEval X ℂ).apply_symm_apply ωX)
    have hy (g : C(Y, ℂ)) : g y = ω (includeRight C(X, ℂ) C(Y, ℂ) g) :=
      congrArg (fun χ : WeakDual.characterSpace ℂ C(Y, ℂ) ↦ χ g)
        ((WeakDual.CharacterSpace.homeoEval Y ℂ).apply_symm_apply ωY)
    refine ⟨(x, y), Subtype.ext (ContinuousLinearMap.ext fun T ↦ ?_)⟩
    refine DFunLike.congr_fun (hom_ext (φ := prodPointStarAlgHom (x, y)) (ψ := ωHom) fun f g ↦ ?_) T
    change prodPointCLM (x, y) (tmul _ _ f g) = ω (tmul _ _ f g)
    rw [prodPointCLM_tmul, ← includeLeft_mul_includeRight, map_mul ω, hx f, hy g]

/-- Classical compact Hausdorff product isomorphism
`SpatialTensorProduct C(X, ℂ) C(Y, ℂ) ≃⋆ₐ[ℂ] C(X × Y, ℂ)`. -/
noncomputable def continuousMapProdEquiv (X Y : Type u) [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] :
    SpatialTensorProduct C(X, ℂ) C(Y, ℂ) ≃⋆ₐ[ℂ] C(X × Y, ℂ) := by
  let eEquiv := Equiv.ofBijective _ (bijective_prodPointCharacter X Y)
  have hc : Continuous eEquiv := continuous_prodPointCharacter X Y
  let eHomeo := hc.homeoOfEquivCompactToT2 (f := eEquiv)
  exact (gelfandStarTransform (SpatialTensorProduct C(X, ℂ) C(Y, ℂ))).trans
    (Homeomorph.compStarAlgEquiv' ℂ ℂ eHomeo)

@[simp, grind =]
theorem continuousMapProdEquiv_tmul {X Y : Type u} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (f : C(X, ℂ)) (g : C(Y, ℂ)) (p : X × Y) :
    continuousMapProdEquiv X Y (tmul C(X, ℂ) C(Y, ℂ) f g) p = f p.1 * g p.2 :=
  prodPointCLM_tmul p f g
end SwapAndSlices
end SpatialTensorProduct
end UnitalSpatialTensor

/-! ### 2. Woronowicz algebras, biunitarity, and the dense coordinate Hopf `*`-algebra -/
section WoronowiczStructure

/-- A square matrix `u ∈ M_N(A)` over a `*`-ring is **biunitary** if both `u` and its entrywise
adjoint `u.map star` are unitary in `M_N(A)`. -/
def IsBiunitaryMatrix {A : Type*} [Ring A] [StarRing A] {N : ℕ}
    (u : Matrix (Fin N) (Fin N) A) : Prop :=
  u ∈ unitary (Matrix (Fin N) (Fin N) A) ∧ u.map star ∈ unitary (Matrix (Fin N) (Fin N) A)

theorem isBiunitaryMatrix_iff {A : Type*} [Ring A] [StarRing A] {N : ℕ}
    {u : Matrix (Fin N) (Fin N) A} :
    IsBiunitaryMatrix u ↔
      (∀ i j : Fin N, ∑ k : Fin N, star (u k i) * u k j = if i = j then 1 else 0) ∧
      (∀ i j : Fin N, ∑ k : Fin N, u i k * star (u j k) = if i = j then 1 else 0) ∧
      (∀ i j : Fin N, ∑ k : Fin N, u k i * star (u k j) = if i = j then 1 else 0) ∧
      (∀ i j : Fin N, ∑ k : Fin N, star (u i k) * u j k = if i = j then 1 else 0) := by
  simp only [IsBiunitaryMatrix, Unitary.mem_iff, ← Matrix.ext_iff, Matrix.mul_apply,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.map_apply, star_star,
    Matrix.one_apply, and_assoc]

/-- A **Woronowicz algebra** of matrix size `N` is a unital C*-algebra `A` equipped with a unitary
fundamental matrix `u ∈ M_N(A)` whose entries generate `A` as a norm-dense `*`-subalgebra and admit
unital `*`-homomorphisms `comul : A →⋆ₐ[ℂ] A ⊗_min A`, `counit : A →⋆ₐ[ℂ] ℂ`, and
`antipode : A →⋆ₐ[ℂ] Aᵐᵒᵖ` acting on `u` by the matrix comultiplication, counit, and adjoint
transpose formulas. -/
structure WoronowiczAlgebra (N : ℕ) : Type (u + 1) where
  /-- Underlying unital C*-algebra `A = C(G)`. -/
  A : Type u
  /-- C*-algebra structure on `A`. -/
  [instCStarAlgebra : CStarAlgebra A]
  /-- Fundamental `N × N` matrix `u = (u_{ij})`. -/
  u : Matrix (Fin N) (Fin N) A
  /-- Unitarity of `u` in `M_N(A)`. -/
  unitary_u : u ∈ unitary (Matrix (Fin N) (Fin N) A)
  /-- Norm density of the `*`-subalgebra generated by the entries `u i j`. -/
  dense_adjoin : (StarAlgebra.adjoin ℂ {a : A | ∃ i j : Fin N, a = u i j}).topologicalClosure = ⊤
  /-- C*-comultiplication `Δ : A →⋆ₐ[ℂ] A ⊗_min A`. -/
  comul : A →⋆ₐ[ℂ] SpatialTensorProduct A A
  /-- Action of `Δ` on matrix entries: `Δ(u_{ij}) = ∑_k u_{ik} ⊗ u_{kj}`. -/
  comul_u : ∀ i j : Fin N,
    comul (u i j) = ∑ k : Fin N, SpatialTensorProduct.tmul A A (u i k) (u k j)
  /-- C*-counit `ε : A →⋆ₐ[ℂ] ℂ`. -/
  counit : A →⋆ₐ[ℂ] ℂ
  /-- Action of `ε` on matrix entries: `ε(u_{ij}) = δ_{ij}`. -/
  counit_u : ∀ i j : Fin N, counit (u i j) = if i = j then 1 else 0
  /-- C*-antipode `S : A →⋆ₐ[ℂ] Aᵐᵒᵖ`. -/
  antipode : A →⋆ₐ[ℂ] Aᵐᵒᵖ
  /-- Action of `S` on matrix entries: `S(u_{ij}) = op(u_{ji}^*)`. -/
  antipode_u : ∀ i j : Fin N, antipode (u i j) = MulOpposite.op (star (u j i))

attribute [instance] WoronowiczAlgebra.instCStarAlgebra
namespace WoronowiczAlgebra
variable {N : ℕ} (W : WoronowiczAlgebra.{u} N)

/-- Dense `*`-subalgebra `𝒜 = C(G)_smooth ⊆ W.A` generated by the matrix entries `W.u i j`. -/
noncomputable def coordAlgebra : StarSubalgebra ℂ W.A :=
  StarAlgebra.adjoin ℂ {a : W.A | ∃ i j : Fin N, a = W.u i j}

theorem u_mem_coordAlgebra (i j : Fin N) : W.u i j ∈ W.coordAlgebra :=
  StarAlgebra.subset_adjoin ℂ _ ⟨i, j, rfl⟩

/-- `(i, j)`-th fundamental generator viewed inside `W.coordAlgebra`. -/
noncomputable def uCoord (i j : Fin N) : W.coordAlgebra :=
  ⟨W.u i j, W.u_mem_coordAlgebra i j⟩

theorem topologicalClosure_coordAlgebra : W.coordAlgebra.topologicalClosure = ⊤ :=
  W.dense_adjoin

/-- Two unital `*`-homomorphisms out of `W.A` into any C*-algebra `B` agreeing on all `W.u i j`
are equal. -/
theorem hom_ext {B : Type*} [CStarAlgebra B] {φ ψ : W.A →⋆ₐ[ℂ] B}
    (h : ∀ i j : Fin N, φ (W.u i j) = ψ (W.u i j)) : φ = ψ := by
  have hcont_φ : Continuous φ :=
    NonUnitalStarAlgHom.instContinuousLinearMapClassComplex.map_continuous φ.toNonUnitalStarAlgHom
  have hcont_ψ : Continuous ψ :=
    NonUnitalStarAlgHom.instContinuousLinearMapClassComplex.map_continuous ψ.toNonUnitalStarAlgHom
  have hle : W.coordAlgebra ≤ StarAlgHom.equalizer φ ψ := by
    refine StarAlgebra.adjoin_le ?_
    rintro _ ⟨i, j, rfl⟩
    exact h i j
  have htop : (⊤ : StarSubalgebra ℂ W.A) ≤ StarAlgHom.equalizer φ ψ := by
    rw [← W.topologicalClosure_coordAlgebra]
    exact StarSubalgebra.topologicalClosure_minimal hle (isClosed_eq hcont_φ hcont_ψ)
  exact StarAlgHom.ext fun a ↦ htop trivial

/-- Two unital `*`-homomorphisms out of `W.coordAlgebra` agreeing on all `W.uCoord i j` are
equal. -/
theorem coordAlgebra_hom_ext {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B]
    {φ ψ : W.coordAlgebra →⋆ₐ[ℂ] B}
    (h : ∀ i j : Fin N, φ (W.uCoord i j) = ψ (W.uCoord i j)) : φ = ψ := by
  ext ⟨a, ha⟩
  refine StarAlgebra.adjoin_induction (p := fun x hx ↦ φ ⟨x, hx⟩ = ψ ⟨x, hx⟩)
    ?_ ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨i, j, rfl⟩; exact h i j
  · intro c; exact (φ.commutes c).trans (ψ.commutes c).symm
  · intro x y hx hy ihx ihy
    change φ (⟨x, hx⟩ + ⟨y, hy⟩) = ψ (⟨x, hx⟩ + ⟨y, hy⟩); rw [map_add, map_add, ihx, ihy]
  · intro x y hx hy ihx ihy
    change φ (⟨x, hx⟩ * ⟨y, hy⟩) = ψ (⟨x, hx⟩ * ⟨y, hy⟩); rw [map_mul, map_mul, ihx, ihy]
  · intro x hx ihx
    change φ (star ⟨x, hx⟩) = ψ (star ⟨x, hx⟩); rw [map_star, map_star, ihx]

/-- Underlying linear `*`-anti-endomorphism `S_0 : W.A →ₗ[ℂ] W.A` of `W.antipode`. -/
noncomputable def antipodeLin : W.A →ₗ[ℂ] W.A :=
  (MulOpposite.opLinearEquiv ℂ).symm.toLinearMap.comp W.antipode.toLinearMap

@[simp, grind =]
theorem antipodeLin_one : W.antipodeLin 1 = 1 := by simp [antipodeLin]

@[simp, grind =]
theorem antipodeLin_mul (a b : W.A) : W.antipodeLin (a * b) = W.antipodeLin b * W.antipodeLin a :=
  show MulOpposite.unop (W.antipode (a * b)) =
    MulOpposite.unop (W.antipode b) * MulOpposite.unop (W.antipode a) by
    rw [map_mul, MulOpposite.unop_mul]

@[simp, grind =]
theorem antipodeLin_star (a : W.A) : W.antipodeLin (star a) = star (W.antipodeLin a) :=
  show MulOpposite.unop (W.antipode (star a)) = star (MulOpposite.unop (W.antipode a)) by
    rw [map_star, MulOpposite.unop_star]

@[simp, grind =]
theorem antipodeLin_u (i j : Fin N) : W.antipodeLin (W.u i j) = star (W.u j i) :=
  show MulOpposite.unop (W.antipode (W.u i j)) = star (W.u j i) by
    rw [W.antipode_u, MulOpposite.unop_op]

@[grind =]
theorem antipodeLin_star_u (i j : Fin N) : W.antipodeLin (star (W.u i j)) = W.u j i := by
  rw [antipodeLin_star, antipodeLin_u, star_star]

/-- In every Woronowicz algebra, `S_0 ∘ S_0 = id_A` (`S^2 = id` on `W.A`). -/
@[simp, grind =]
theorem antipodeLin_antipodeLin (a : W.A) : W.antipodeLin (W.antipodeLin a) = a := by
  let sq : W.A →⋆ₐ[ℂ] W.A :=
    { toFun := fun x ↦ W.antipodeLin (W.antipodeLin x), map_one' := by simp
      map_mul' := fun x y ↦ by simp, map_zero' := by simp
      map_add' := fun x y ↦ by simp, map_star' := fun x ↦ by simp
      commutes' := fun c ↦ by rw [Algebra.algebraMap_eq_smul_one]; simp }
  exact DFunLike.congr_fun (W.hom_ext (φ := sq) (ψ := .id ℂ W.A) fun i j ↦ by simp [sq]) a

/-- Automatic biunitarity: in any Woronowicz algebra, both `u` and `ū = u.map star` are unitary. -/
theorem isBiunitaryMatrix_u : IsBiunitaryMatrix W.u := by
  have hu := Unitary.mem_iff.mp W.unitary_u
  refine ⟨W.unitary_u, Unitary.mem_iff.mpr ⟨?_, ?_⟩⟩
  · ext i j
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.map_apply, star_star, Matrix.one_apply]
    have hrow := congrFun (congrFun hu.2 j) i
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.one_apply] at hrow
    have hS := congrArg W.antipodeLin hrow; rw [map_sum] at hS
    simp only [antipodeLin_mul, antipodeLin_star_u, antipodeLin_u] at hS
    by_cases hij : i = j
    · subst hij; simpa using hS
    · simpa [hij, Ne.symm hij] using hS
  · ext i j
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.map_apply, star_star, Matrix.one_apply]
    have hcol := congrFun (congrFun hu.1 j) i
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.one_apply] at hcol
    have hS := congrArg W.antipodeLin hcol; rw [map_sum] at hS
    simp only [antipodeLin_mul, antipodeLin_star_u, antipodeLin_u] at hS
    by_cases hij : i = j
    · subst hij; simpa using hS
    · simpa [hij, Ne.symm hij] using hS

theorem norm_u_le_one (i j : Fin N) : ‖W.u i j‖ ≤ 1 := by
  have hcol := (isBiunitaryMatrix_iff.mp W.isBiunitaryMatrix_u).1 j j
  simp only [↓reduceIte] at hcol
  exact norm_le_one_of_sum_star_mul_self_eq_one hcol i

/-- A Woronowicz algebra is **cocommutative** if `τ ∘ Δ = Δ`, where `τ` is the spatial tensor
flip `swapEquiv`. -/
def IsCocommutative : Prop :=
  (SpatialTensorProduct.swapEquiv W.A W.A).toStarAlgHom.comp W.comul = W.comul

theorem isCocommutative_iff :
    W.IsCocommutative ↔
      ∀ i j : Fin N,
        ∑ k : Fin N, SpatialTensorProduct.tmul W.A W.A (W.u k j) (W.u i k) =
          ∑ k : Fin N, SpatialTensorProduct.tmul W.A W.A (W.u i k) (W.u k j) := by
  refine ⟨fun h i j ↦ ?_, fun h ↦ W.hom_ext fun i j ↦ ?_⟩
  · have hij := DFunLike.congr_fun h (W.u i j)
    simpa [W.comul_u, map_sum] using hij
  · simpa [W.comul_u, map_sum] using h i j

/-- Inclusion of `W.coordAlgebra ⊗[ℂ] W.coordAlgebra` into `SpatialTensorProduct W.A W.A`. -/
noncomputable def coordTensorToSpatial :
    W.coordAlgebra ⊗[ℂ] W.coordAlgebra →⋆ₐ[ℂ] SpatialTensorProduct W.A W.A :=
  let inc : W.coordAlgebra →⋆ₐ[ℂ] W.A := W.coordAlgebra.subtype
  let mapAlg : W.coordAlgebra ⊗[ℂ] W.coordAlgebra →ₐ[ℂ] W.A ⊗[ℂ] W.A :=
    Algebra.TensorProduct.map inc.toAlgHom inc.toAlgHom
  let mapStar : W.coordAlgebra ⊗[ℂ] W.coordAlgebra →⋆ₐ[ℂ] W.A ⊗[ℂ] W.A :=
    { toFun := mapAlg, map_one' := mapAlg.map_one', map_mul' := mapAlg.map_mul'
      map_zero' := mapAlg.map_zero', map_add' := mapAlg.map_add', commutes' := mapAlg.commutes'
      map_star' := fun t ↦ by
        refine TensorProduct.inductionOn t (fun a b ↦ ?_) (fun x y hx hy ↦ ?_)
        · simp [mapAlg, TensorProduct.star_tmul, map_star]
        · rw [star_add, map_add, map_add, star_add, hx, hy] }
  (SpatialTensorProduct.algHom W.A W.A).comp mapStar

@[simp]
theorem coordTensorToSpatial_tmul (u v : W.coordAlgebra) :
    W.coordTensorToSpatial (u ⊗ₜ[ℂ] v) = SpatialTensorProduct.tmul W.A W.A u v := by
  change SpatialTensorProduct.algHom W.A W.A
    (Algebra.TensorProduct.map W.coordAlgebra.subtype.toAlgHom
      W.coordAlgebra.subtype.toAlgHom (u ⊗ₜ[ℂ] v)) = _
  rw [Algebra.TensorProduct.map_tmul, SpatialTensorProduct.algHom_tmul]; rfl

lemma injective_coordTensorToSpatial : Injective W.coordTensorToSpatial := by
  have hinj_alg := SpatialTensorProduct.algHom_injective W.A W.A
  obtain ⟨K, hK⟩ := Submodule.exists_isCompl W.coordAlgebra.toSubalgebra.toSubmodule
  let p : W.A →ₗ[ℂ] W.coordAlgebra :=
    W.coordAlgebra.toSubalgebra.toSubmodule.projectionOnto K hK
  have hp : p.comp W.coordAlgebra.toSubalgebra.toSubmodule.subtype = LinearMap.id :=
    Submodule.projectionOnto_comp_subtype hK
  have hleft : LeftInverse (TensorProduct.map p p)
      (TensorProduct.map W.coordAlgebra.toSubalgebra.toSubmodule.subtype
        W.coordAlgebra.toSubalgebra.toSubmodule.subtype) := fun t ↦ by
    change ((TensorProduct.map p p).comp
      (TensorProduct.map W.coordAlgebra.toSubalgebra.toSubmodule.subtype
        W.coordAlgebra.toSubalgebra.toSubmodule.subtype)) t = t
    rw [← TensorProduct.map_comp, hp, TensorProduct.map_id, LinearMap.id_apply]
  exact hinj_alg.comp hleft.injective

/-- Every element of `W.coordAlgebra` has comultiplication in the image of
`W.coordTensorToSpatial`. -/
lemma exists_coordTensor_eq_comul (x : W.coordAlgebra) :
    ∃ t : W.coordAlgebra ⊗[ℂ] W.coordAlgebra, W.coordTensorToSpatial t = W.comul x.1 := by
  rcases x with ⟨a, ha⟩
  refine StarAlgebra.adjoin_induction
    (p := fun a _ ↦ ∃ t, W.coordTensorToSpatial t = W.comul a) ?_ ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨i, j, rfl⟩
    refine ⟨∑ k : Fin N, W.uCoord i k ⊗ₜ[ℂ] W.uCoord k j, ?_⟩
    rw [map_sum, W.comul_u]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [coordTensorToSpatial, uCoord]
  · intro c
    exact ⟨algebraMap ℂ _ c, (W.coordTensorToSpatial.commutes c).trans (W.comul.commutes c).symm⟩
  · rintro x y _ _ ⟨tx, htx⟩ ⟨ty, hty⟩
    exact ⟨tx + ty, by rw [map_add, map_add, htx, hty]⟩
  · rintro x y _ _ ⟨tx, htx⟩ ⟨ty, hty⟩
    exact ⟨tx * ty, by rw [map_mul, map_mul, htx, hty]⟩
  · rintro x _ ⟨tx, htx⟩
    exact ⟨star tx, by rw [map_star, map_star, htx]⟩

/-- Restricted `*`-algebra comultiplication
`Δ : W.coordAlgebra →⋆ₐ[ℂ] W.coordAlgebra ⊗[ℂ] W.coordAlgebra`. -/
noncomputable def coordComulStarAlgHom :
    W.coordAlgebra →⋆ₐ[ℂ] (W.coordAlgebra ⊗[ℂ] W.coordAlgebra) where
  toFun x := (W.exists_coordTensor_eq_comul x).choose
  map_one' := W.injective_coordTensorToSpatial <| by
    rw [(W.exists_coordTensor_eq_comul 1).choose_spec, map_one, Submonoid.coe_one, map_one]
  map_mul' x y := W.injective_coordTensorToSpatial <| by
    rw [(W.exists_coordTensor_eq_comul (x * y)).choose_spec, map_mul,
      (W.exists_coordTensor_eq_comul x).choose_spec,
      (W.exists_coordTensor_eq_comul y).choose_spec, Submonoid.coe_mul, map_mul]
  map_zero' := W.injective_coordTensorToSpatial <| by
    rw [(W.exists_coordTensor_eq_comul 0).choose_spec, map_zero, ZeroMemClass.coe_zero, map_zero]
  map_add' x y := W.injective_coordTensorToSpatial <| by
    rw [(W.exists_coordTensor_eq_comul (x + y)).choose_spec, map_add,
      (W.exists_coordTensor_eq_comul x).choose_spec,
      (W.exists_coordTensor_eq_comul y).choose_spec, AddMemClass.coe_add, map_add]
  commutes' c := W.injective_coordTensorToSpatial <| by
    rw [(W.exists_coordTensor_eq_comul (algebraMap ℂ _ c)).choose_spec]
    simp [Algebra.algebraMap_eq_smul_one]
  map_star' x := W.injective_coordTensorToSpatial <| by
    rw [(W.exists_coordTensor_eq_comul (star x)).choose_spec, map_star,
      (W.exists_coordTensor_eq_comul x).choose_spec, StarMemClass.coe_star, map_star]

@[simp, grind =]
theorem coordComulStarAlgHom_uCoord (i j : Fin N) :
    W.coordComulStarAlgHom (W.uCoord i j) = ∑ k : Fin N, W.uCoord i k ⊗ₜ[ℂ] W.uCoord k j := by
  apply W.injective_coordTensorToSpatial
  change W.coordTensorToSpatial (W.exists_coordTensor_eq_comul (W.uCoord i j)).choose = _
  rw [(W.exists_coordTensor_eq_comul (W.uCoord i j)).choose_spec]
  change W.comul (W.u i j) = _
  rw [W.comul_u, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [coordTensorToSpatial, uCoord]

/-- Restricted `*`-algebra counit `ε : W.coordAlgebra →⋆ₐ[ℂ] ℂ`. -/
noncomputable def coordCounitStarAlgHom : W.coordAlgebra →⋆ₐ[ℂ] ℂ :=
  W.counit.comp W.coordAlgebra.subtype

@[simp, grind =]
theorem coordCounitStarAlgHom_uCoord (i j : Fin N) :
    W.coordCounitStarAlgHom (W.uCoord i j) = if i = j then 1 else 0 :=
  W.counit_u i j

/-- `W.coordAlgebra` is closed under `W.antipodeLin`. -/
lemma antipodeLin_mem_coordAlgebra {a : W.A} (ha : a ∈ W.coordAlgebra) :
    W.antipodeLin a ∈ W.coordAlgebra := by
  refine StarAlgebra.adjoin_induction (p := fun x _ ↦ W.antipodeLin x ∈ W.coordAlgebra)
    ?_ ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨i, j, rfl⟩
    rw [W.antipodeLin_u]
    exact star_mem (W.u_mem_coordAlgebra j i)
  · intro c
    rw [Algebra.algebraMap_eq_smul_one, map_smul, W.antipodeLin_one]
    exact W.coordAlgebra.smul_mem W.coordAlgebra.one_mem c
  · intro x y _ _ hx hy; rw [map_add]; exact W.coordAlgebra.add_mem hx hy
  · intro x y _ _ hx hy; rw [W.antipodeLin_mul]; exact W.coordAlgebra.mul_mem hy hx
  · intro x _ hx; rw [W.antipodeLin_star]; exact star_mem hx

/-- Restricted `*`-anti-homomorphism antipode `S : W.coordAlgebra →⋆ₐ[ℂ] (W.coordAlgebra)ᵐᵒᵖ`. -/
noncomputable def coordAntipodeStarAlgHom : W.coordAlgebra →⋆ₐ[ℂ] (W.coordAlgebra)ᵐᵒᵖ where
  toFun x := MulOpposite.op ⟨W.antipodeLin x.1, W.antipodeLin_mem_coordAlgebra x.2⟩
  map_one' := MulOpposite.unop_injective <| Subtype.ext W.antipodeLin_one
  map_mul' x y := MulOpposite.unop_injective <| Subtype.ext (W.antipodeLin_mul x.1 y.1)
  map_zero' := MulOpposite.unop_injective <| Subtype.ext (map_zero W.antipodeLin)
  map_add' x y := MulOpposite.unop_injective <| Subtype.ext (map_add W.antipodeLin x.1 y.1)
  commutes' c := MulOpposite.unop_injective <| Subtype.ext <| by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    simp [W.antipodeLin_one]
  map_star' x := MulOpposite.unop_injective <| Subtype.ext (W.antipodeLin_star x.1)

lemma coordAlgebra_algHom_ext {B : Type*} [Ring B] [Algebra ℂ B]
    {φ ψ : W.coordAlgebra →ₐ[ℂ] B}
    (h₁ : ∀ i j : Fin N, φ (W.uCoord i j) = ψ (W.uCoord i j))
    (h₂ : ∀ i j : Fin N, φ (star (W.uCoord i j)) = ψ (star (W.uCoord i j))) : φ = ψ := by
  ext ⟨a, ha⟩
  have ha' : a ∈ Algebra.adjoin ℂ
      ({x : W.A | ∃ i j : Fin N, x = W.u i j} ∪
        star {x : W.A | ∃ i j : Fin N, x = W.u i j}) := ha
  refine Algebra.adjoin_induction (p := fun x hx ↦ φ ⟨x, hx⟩ = ψ ⟨x, hx⟩) ?_ ?_ ?_ ?_ ha'
  · rintro _ (⟨i, j, rfl⟩ | hx)
    · exact h₁ i j
    · rcases Set.mem_star.mp hx with ⟨i, j, hij⟩
      have heq : star (W.u i j) = _ := congrArg star hij.symm
      rw [star_star] at heq; subst heq; exact h₂ i j
  · intro c; exact (φ.commutes c).trans (ψ.commutes c).symm
  · intro x y hx hy ihx ihy
    change φ (⟨x, hx⟩ + ⟨y, hy⟩) = ψ (⟨x, hx⟩ + ⟨y, hy⟩); rw [map_add, map_add, ihx, ihy]
  · intro x y hx hy ihx ihy
    change φ (⟨x, hx⟩ * ⟨y, hy⟩) = ψ (⟨x, hx⟩ * ⟨y, hy⟩); rw [map_mul, map_mul, ihx, ihy]

/-- Canonical `Bialgebra ℂ` instance on the dense coordinate `*`-subalgebra `W.coordAlgebra`. -/
noncomputable instance instBialgebraCoordAlgebra : Bialgebra ℂ W.coordAlgebra :=
  Bialgebra.ofAlgHom W.coordComulStarAlgHom.toAlgHom W.coordCounitStarAlgHom.toAlgHom
    (W.coordAlgebra_algHom_ext
      (fun i j ↦ by
        simp only [AlgHom.comp_apply, StarAlgHom.coe_toAlgHom, coordComulStarAlgHom_uCoord,
          map_sum, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, TensorProduct.sum_tmul,
          TensorProduct.tmul_sum]
        exact Finset.sum_comm)
      (fun i j ↦ by
        simp only [AlgHom.comp_apply, StarAlgHom.coe_toAlgHom, map_star,
          coordComulStarAlgHom_uCoord, star_sum, TensorProduct.star_tmul, map_sum,
          Algebra.TensorProduct.map_tmul, AlgHom.id_apply, TensorProduct.sum_tmul,
          TensorProduct.tmul_sum]
        exact Finset.sum_comm))
    (W.coordAlgebra_algHom_ext
      (fun i j ↦ by
        simp only [AlgHom.comp_apply, StarAlgHom.coe_toAlgHom, coordComulStarAlgHom_uCoord,
          map_sum, Algebra.TensorProduct.map_tmul, coordCounitStarAlgHom_uCoord, AlgHom.id_apply]
        rw [Fintype.sum_eq_single i (fun k hk ↦ by simp [Ne.symm hk])]
        simp)
      (fun i j ↦ by
        simp only [AlgHom.comp_apply, StarAlgHom.coe_toAlgHom, map_star,
          coordComulStarAlgHom_uCoord, star_sum, TensorProduct.star_tmul, map_sum,
          Algebra.TensorProduct.map_tmul, coordCounitStarAlgHom_uCoord, AlgHom.id_apply,
          apply_ite star, star_one, star_zero]
        rw [Fintype.sum_eq_single i (fun k hk ↦ by simp [Ne.symm hk])]
        simp))
    (W.coordAlgebra_algHom_ext
      (fun i j ↦ by
        simp only [AlgHom.comp_apply, StarAlgHom.coe_toAlgHom, coordComulStarAlgHom_uCoord,
          map_sum, Algebra.TensorProduct.map_tmul, coordCounitStarAlgHom_uCoord, AlgHom.id_apply]
        rw [Fintype.sum_eq_single j (fun k hk ↦ by simp [hk])]
        simp)
      (fun i j ↦ by
        simp only [AlgHom.comp_apply, StarAlgHom.coe_toAlgHom, map_star,
          coordComulStarAlgHom_uCoord, star_sum, TensorProduct.star_tmul, map_sum,
          Algebra.TensorProduct.map_tmul, coordCounitStarAlgHom_uCoord, AlgHom.id_apply,
          apply_ite star, star_one, star_zero]
        rw [Fintype.sum_eq_single j (fun k hk ↦ by simp [hk])]
        simp))

/-- Canonical `TauCeti.StarCoalgebra ℂ` instance on `W.coordAlgebra`. -/
instance instStarCoalgebraCoordAlgebra : TauCeti.StarCoalgebra ℂ W.coordAlgebra where
  comul_star x := W.coordComulStarAlgHom.map_star' x

/-- **Woronowicz Dense Hopf `*`-Algebra Theorem**: `W.coordAlgebra` is a complex Hopf algebra with
antipode induced by `W.antipodeLin`. -/
noncomputable instance instHopfAlgebraCoordAlgebra : HopfAlgebra ℂ W.coordAlgebra :=
  let S : W.coordAlgebra →ₗ[ℂ] W.coordAlgebra :=
    (MulOpposite.opLinearEquiv ℂ).symm.toLinearMap.comp W.coordAntipodeStarAlgHom.toLinearMap
  have hS_mul (x y : W.coordAlgebra) : S (x * y) = S y * S x := by
    change MulOpposite.unop (W.coordAntipodeStarAlgHom (x * y)) =
      MulOpposite.unop (W.coordAntipodeStarAlgHom y) *
        MulOpposite.unop (W.coordAntipodeStarAlgHom x)
    rw [map_mul, MulOpposite.unop_mul]
  have hS_star (x : W.coordAlgebra) : S (star x) = star (S x) := by
    change MulOpposite.unop (W.coordAntipodeStarAlgHom (star x)) =
      star (MulOpposite.unop (W.coordAntipodeStarAlgHom x))
    rw [map_star, MulOpposite.unop_star]
  have hS_u (i j : Fin N) : S (W.uCoord i j) = star (W.uCoord j i) :=
    Subtype.ext (W.antipodeLin_u i j)
  have hS_star_u (i j : Fin N) : S (star (W.uCoord i j)) = W.uCoord j i := by
    rw [hS_star, hS_u, star_star]
  have hS1 : S 1 = 1 := Subtype.ext W.antipodeLin_one
  { instBialgebraCoordAlgebra W with
    antipode := S
    mul_antipode_rTensor_comul := LinearMap.ext fun ⟨a, ha⟩ ↦ by
      obtain ⟨hbi₁, hbi₂, hbi₃, hbi₄⟩ := isBiunitaryMatrix_iff.mp W.isBiunitaryMatrix_u
      have hsub (p q : W.coordAlgebra)
          (h : W.coordAlgebra.subtype p = W.coordAlgebra.subtype q) : p = q := Subtype.ext h
      dsimp only [LinearMap.comp_apply, Algebra.linearMap_apply]
      have ha_alg : a ∈ Algebra.adjoin ℂ
          ({x : W.A | ∃ i j : Fin N, x = W.u i j} ∪
            star {x : W.A | ∃ i j : Fin N, x = W.u i j}) := ha
      refine Algebra.adjoin_induction
        (p := fun a ha ↦
          LinearMap.mul' ℂ W.coordAlgebra
            (S.rTensor W.coordAlgebra (Coalgebra.comul (⟨a, ha⟩ : W.coordAlgebra))) =
          algebraMap ℂ W.coordAlgebra (Coalgebra.counit (⟨a, ha⟩ : W.coordAlgebra)))
        ?_ ?_ ?_ ?_ ha_alg
      · rintro _ (⟨i, j, rfl⟩ | ha_star)
        · change LinearMap.mul' ℂ W.coordAlgebra
              (S.rTensor W.coordAlgebra (W.coordComulStarAlgHom (W.uCoord i j))) =
            algebraMap ℂ W.coordAlgebra (W.coordCounitStarAlgHom (W.uCoord i j))
          rw [coordComulStarAlgHom_uCoord, coordCounitStarAlgHom_uCoord, map_sum, map_sum]
          simp only [LinearMap.rTensor_tmul, LinearMap.mul'_apply, hS_u]
          refine hsub _ _ ?_
          simp only [map_sum, map_mul, map_star, apply_ite (algebraMap ℂ W.coordAlgebra),
            apply_ite W.coordAlgebra.subtype, map_one, map_zero]
          exact hbi₁ i j
        · rcases Set.mem_star.mp ha_star with ⟨i, j, hstar⟩
          have ha_eq : star (W.u i j) = _ := congrArg star hstar.symm
          rw [star_star] at ha_eq; subst ha_eq
          change LinearMap.mul' ℂ W.coordAlgebra
              (S.rTensor W.coordAlgebra (W.coordComulStarAlgHom (star (W.uCoord i j)))) =
            algebraMap ℂ W.coordAlgebra (W.coordCounitStarAlgHom (star (W.uCoord i j)))
          rw [map_star W.coordComulStarAlgHom, map_star W.coordCounitStarAlgHom,
            coordComulStarAlgHom_uCoord, coordCounitStarAlgHom_uCoord, star_sum, map_sum, map_sum]
          simp only [TensorProduct.star_tmul, LinearMap.rTensor_tmul, LinearMap.mul'_apply,
            hS_star_u, apply_ite star, star_one, star_zero]
          refine hsub _ _ ?_
          simp only [map_sum, map_mul, map_star, apply_ite (algebraMap ℂ W.coordAlgebra),
            apply_ite W.coordAlgebra.subtype, map_one, map_zero]
          exact hbi₃ i j
      · intro c
        change LinearMap.mul' ℂ W.coordAlgebra
            (S.rTensor W.coordAlgebra (Coalgebra.comul (algebraMap ℂ W.coordAlgebra c))) =
          algebraMap ℂ W.coordAlgebra (Coalgebra.counit (algebraMap ℂ W.coordAlgebra c))
        rw [Bialgebra.comul_algebraMap, Bialgebra.counit_algebraMap,
          Algebra.TensorProduct.algebraMap_apply, LinearMap.rTensor_tmul, LinearMap.mul'_apply,
          mul_one, Algebra.algebraMap_eq_smul_one, map_smul, hS1]
      · intro x y hx hy ihx ihy
        change LinearMap.mul' ℂ W.coordAlgebra
            (S.rTensor W.coordAlgebra (Coalgebra.comul (⟨x, hx⟩ + ⟨y, hy⟩ : W.coordAlgebra))) =
          algebraMap ℂ W.coordAlgebra (Coalgebra.counit (⟨x, hx⟩ + ⟨y, hy⟩ : W.coordAlgebra))
        rw [map_add, map_add, map_add, ihx, ihy, map_add, map_add]
      · intro x y hx hy ihx ihy
        let X : W.coordAlgebra := ⟨x, hx⟩; let Y : W.coordAlgebra := ⟨y, hy⟩
        change LinearMap.mul' ℂ W.coordAlgebra
            (S.rTensor W.coordAlgebra (Coalgebra.comul (X * Y))) =
          algebraMap ℂ W.coordAlgebra (Coalgebra.counit (X * Y))
        have ihx₀ : LinearMap.mul' ℂ W.coordAlgebra
            (S.rTensor W.coordAlgebra (Coalgebra.comul X)) =
            algebraMap ℂ W.coordAlgebra (Coalgebra.counit X) := ihx
        have ihy₀ : LinearMap.mul' ℂ W.coordAlgebra
            (S.rTensor W.coordAlgebra (Coalgebra.comul Y)) =
            algebraMap ℂ W.coordAlgebra (Coalgebra.counit Y) := ihy
        let rx := ℛ ℂ X; let ry := ℛ ℂ Y
        have hcx : Coalgebra.comul (R := ℂ) X = ∑ p ∈ rx.index, rx.left p ⊗ₜ[ℂ] rx.right p :=
          rx.eq.symm
        have hcy : Coalgebra.comul (R := ℂ) Y = ∑ q ∈ ry.index, ry.left q ⊗ₜ[ℂ] ry.right q :=
          ry.eq.symm
        have ihx' : ∑ p ∈ rx.index, S (rx.left p) * rx.right p =
            algebraMap ℂ W.coordAlgebra (Coalgebra.counit X) := by simpa [hcx, map_sum] using ihx₀
        have ihy' : ∑ q ∈ ry.index, S (ry.left q) * ry.right q =
            algebraMap ℂ W.coordAlgebra (Coalgebra.counit Y) := by simpa [hcy, map_sum] using ihy₀
        rw [Bialgebra.comul_mul, Bialgebra.counit_mul, hcx, hcy, Finset.sum_mul]
        simp_rw [Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, map_sum,
          LinearMap.rTensor_tmul, LinearMap.mul'_apply, hS_mul]
        rw [Finset.sum_comm]
        have hstep (q : _) :
            ∑ p ∈ rx.index, S (ry.left q) * S (rx.left p) * (rx.right p * ry.right q) =
              algebraMap ℂ W.coordAlgebra (Coalgebra.counit X) * (S (ry.left q) * ry.right q) := by
          calc ∑ p ∈ rx.index, S (ry.left q) * S (rx.left p) * (rx.right p * ry.right q)
              = S (ry.left q) * (∑ p ∈ rx.index, S (rx.left p) * rx.right p) * ry.right q := by
                  rw [Finset.mul_sum, Finset.sum_mul]
                  exact Finset.sum_congr rfl fun p _ ↦ by simp only [mul_assoc]
            _ = algebraMap ℂ W.coordAlgebra (Coalgebra.counit X) *
                (S (ry.left q) * ry.right q) := by
                  rw [ihx', ← Algebra.commutes _ (S (ry.left q)), mul_assoc]
        simp_rw [hstep, ← Finset.mul_sum, ihy', ← map_mul]
    mul_antipode_lTensor_comul := LinearMap.ext fun ⟨a, ha⟩ ↦ by
      obtain ⟨hbi₁, hbi₂, hbi₃, hbi₄⟩ := isBiunitaryMatrix_iff.mp W.isBiunitaryMatrix_u
      have hsub (p q : W.coordAlgebra)
          (h : W.coordAlgebra.subtype p = W.coordAlgebra.subtype q) : p = q := Subtype.ext h
      dsimp only [LinearMap.comp_apply, Algebra.linearMap_apply]
      have ha_alg : a ∈ Algebra.adjoin ℂ
          ({x : W.A | ∃ i j : Fin N, x = W.u i j} ∪
            star {x : W.A | ∃ i j : Fin N, x = W.u i j}) := ha
      refine Algebra.adjoin_induction
        (p := fun a ha ↦
          LinearMap.mul' ℂ W.coordAlgebra
            (S.lTensor W.coordAlgebra (Coalgebra.comul (⟨a, ha⟩ : W.coordAlgebra))) =
          algebraMap ℂ W.coordAlgebra (Coalgebra.counit (⟨a, ha⟩ : W.coordAlgebra)))
        ?_ ?_ ?_ ?_ ha_alg
      · rintro _ (⟨i, j, rfl⟩ | ha_star)
        · change LinearMap.mul' ℂ W.coordAlgebra
              (S.lTensor W.coordAlgebra (W.coordComulStarAlgHom (W.uCoord i j))) =
            algebraMap ℂ W.coordAlgebra (W.coordCounitStarAlgHom (W.uCoord i j))
          rw [coordComulStarAlgHom_uCoord, coordCounitStarAlgHom_uCoord, map_sum, map_sum]
          simp only [LinearMap.lTensor_tmul, LinearMap.mul'_apply, hS_u]
          refine hsub _ _ ?_
          simp only [map_sum, map_mul, map_star, apply_ite (algebraMap ℂ W.coordAlgebra),
            apply_ite W.coordAlgebra.subtype, map_one, map_zero]
          exact hbi₂ i j
        · rcases Set.mem_star.mp ha_star with ⟨i, j, hstar⟩
          have ha_eq : star (W.u i j) = _ := congrArg star hstar.symm
          rw [star_star] at ha_eq; subst ha_eq
          change LinearMap.mul' ℂ W.coordAlgebra
              (S.lTensor W.coordAlgebra (W.coordComulStarAlgHom (star (W.uCoord i j)))) =
            algebraMap ℂ W.coordAlgebra (W.coordCounitStarAlgHom (star (W.uCoord i j)))
          rw [map_star W.coordComulStarAlgHom, map_star W.coordCounitStarAlgHom,
            coordComulStarAlgHom_uCoord, coordCounitStarAlgHom_uCoord, star_sum, map_sum, map_sum]
          simp only [TensorProduct.star_tmul, LinearMap.lTensor_tmul, LinearMap.mul'_apply,
            hS_star_u, apply_ite star, star_one, star_zero]
          refine hsub _ _ ?_
          simp only [map_sum, map_mul, map_star, apply_ite (algebraMap ℂ W.coordAlgebra),
            apply_ite W.coordAlgebra.subtype, map_one, map_zero]
          exact hbi₄ i j
      · intro c
        change LinearMap.mul' ℂ W.coordAlgebra
            (S.lTensor W.coordAlgebra (Coalgebra.comul (algebraMap ℂ W.coordAlgebra c))) =
          algebraMap ℂ W.coordAlgebra (Coalgebra.counit (algebraMap ℂ W.coordAlgebra c))
        rw [Bialgebra.comul_algebraMap, Bialgebra.counit_algebraMap,
          Algebra.TensorProduct.algebraMap_apply, LinearMap.lTensor_tmul, LinearMap.mul'_apply,
          hS1, mul_one]
      · intro x y hx hy ihx ihy
        change LinearMap.mul' ℂ W.coordAlgebra
            (S.lTensor W.coordAlgebra (Coalgebra.comul (⟨x, hx⟩ + ⟨y, hy⟩ : W.coordAlgebra))) =
          algebraMap ℂ W.coordAlgebra (Coalgebra.counit (⟨x, hx⟩ + ⟨y, hy⟩ : W.coordAlgebra))
        rw [map_add, map_add, map_add, ihx, ihy, map_add, map_add]
      · intro x y hx hy ihx ihy
        let X : W.coordAlgebra := ⟨x, hx⟩; let Y : W.coordAlgebra := ⟨y, hy⟩
        change LinearMap.mul' ℂ W.coordAlgebra
            (S.lTensor W.coordAlgebra (Coalgebra.comul (X * Y))) =
          algebraMap ℂ W.coordAlgebra (Coalgebra.counit (X * Y))
        have ihx₀ : LinearMap.mul' ℂ W.coordAlgebra (S.lTensor W.coordAlgebra
            (Coalgebra.comul X)) = algebraMap ℂ W.coordAlgebra (Coalgebra.counit X) := ihx
        have ihy₀ : LinearMap.mul' ℂ W.coordAlgebra (S.lTensor W.coordAlgebra
            (Coalgebra.comul Y)) = algebraMap ℂ W.coordAlgebra (Coalgebra.counit Y) := ihy
        let rx := ℛ ℂ X; let ry := ℛ ℂ Y
        have hcx : Coalgebra.comul (R := ℂ) X = ∑ p ∈ rx.index, rx.left p ⊗ₜ[ℂ] rx.right p :=
          rx.eq.symm
        have hcy : Coalgebra.comul (R := ℂ) Y = ∑ q ∈ ry.index, ry.left q ⊗ₜ[ℂ] ry.right q :=
          ry.eq.symm
        have ihx' : ∑ p ∈ rx.index, rx.left p * S (rx.right p) =
            algebraMap ℂ W.coordAlgebra (Coalgebra.counit X) := by simpa [hcx, map_sum] using ihx₀
        have ihy' : ∑ q ∈ ry.index, ry.left q * S (ry.right q) =
            algebraMap ℂ W.coordAlgebra (Coalgebra.counit Y) := by simpa [hcy, map_sum] using ihy₀
        rw [Bialgebra.comul_mul, Bialgebra.counit_mul, hcx, hcy, Finset.sum_mul]
        simp_rw [Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, map_sum,
          LinearMap.lTensor_tmul, LinearMap.mul'_apply, hS_mul]
        have hstep (p : _) :
            ∑ q ∈ ry.index, rx.left p * ry.left q * (S (ry.right q) * S (rx.right p)) =
              algebraMap ℂ W.coordAlgebra (Coalgebra.counit Y) * (rx.left p * S (rx.right p)) := by
          calc ∑ q ∈ ry.index, rx.left p * ry.left q * (S (ry.right q) * S (rx.right p))
              = rx.left p * (∑ q ∈ ry.index, ry.left q * S (ry.right q)) * S (rx.right p) := by
                  rw [Finset.mul_sum, Finset.sum_mul]
                  exact Finset.sum_congr rfl fun q _ ↦ by simp only [mul_assoc]
            _ = algebraMap ℂ W.coordAlgebra (Coalgebra.counit Y) *
                (rx.left p * S (rx.right p)) := by
                  rw [ihy', ← Algebra.commutes _ (rx.left p), mul_assoc]
        simp_rw [hstep, ← Finset.mul_sum, ihx', ← map_mul, mul_comm (Coalgebra.counit Y)] }

/-- Canonical `StarModule ℂ` instance on `W.coordAlgebra`. -/
instance instStarModuleCoordAlgebra : StarModule ℂ W.coordAlgebra where
  star_smul c x := Subtype.ext (star_smul c x.1)

/-- The coordinate Hopf `*`-algebra `W.coordAlgebra` of every Woronowicz algebra has a Kac-type
involutive antipode (`S^2 = id`). -/
theorem isKacAntipode_coordAlgebra : HopfAlgebra.IsKacAntipode ℂ W.coordAlgebra :=
  (HopfAlgebra.isKacAntipode_iff_antipode_star (R := ℂ) (A := W.coordAlgebra)).mpr fun x ↦
    Subtype.ext (antipodeLin_star W x.1)
end WoronowiczAlgebra
end WoronowiczStructure
end CStarAlgebra

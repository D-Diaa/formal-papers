/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.PseudoRiemannian.Soliton
public import Mathlib.Topology.Algebra.Module.Multilinear.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.BilinearTensor
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame

import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Smooth Symmetric Tensor Fields, Polarization, and Covariant Derivatives

Intrinsic theory of smooth totally symmetric covariant `(0, m)` tensor fields, symmetrized tensor
products, multilinear polarization, and local-frame covariant differentiation on smooth manifolds,
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `PseudoRiemannian.SmoothSymTensorField`: smooth totally symmetric `(0, m)` tensor fields equipped
  with `DFunLike`, `@[ext]`, `AddCommGroup`, and `Module ℝ`.
- `SmoothSymTensorField.ofScalar`, `ofVectorField`, `ofSymBilin`, `metricSymTensor`,
  `symCovDerivForm`, `symMul`, `symMulPow`: canonical constructors and symmetrized tensor product.
- `PseudoRiemannian.polarization_identity`,
  `PseudoRiemannian.symmetric_multilinearMap_eq_zero_iff_apply_self`,
  `PseudoRiemannian.symmetric_continuousMultilinearMap_eq_zero_iff_apply_self`: alternating-sum
  multilinear polarization over `ℝ`.
- `PseudoRiemannian.covDeriv`, `covDeriv_apply`, `covDeriv_eq_sum_localFrameCoeff`,
  `covDeriv_symMul_diag`, `covDeriv_ofVectorField_diag`,
  `covDeriv_ofSymBilin_eq_derivBilinearTensor`: covariant derivative of smooth symmetric tensor
  fields and product/low-rank rules.
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Module Set TauCeti.Manifold
open scoped BigOperators ContDiff Manifold Topology

noncomputable section

namespace PseudoRiemannian

/-! ### 1. Smooth Totally Symmetric Covariant Tensor Fields -/

section SymTensorDef

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A **smooth totally symmetric `(0, m)` tensor field** on a smooth manifold `M`: a smooth family
of continuous symmetric `m`-linear real forms on the tangent spaces `T_x M`. -/
structure SmoothSymTensorField (m : ℕ) where
  /-- The underlying pointwise continuous multilinear form at each `x : M`. -/
  toFun : (x : M) → ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ TangentSpace I x) ℝ
  /-- Total symmetry under all permutations of `Fin m`. -/
  symm' : ∀ (x : M) (σ : Equiv.Perm (Fin m)) (v : Fin m → TangentSpace I x),
    toFun x (v ∘ σ) = toFun x v
  /-- Smoothness on all globally smooth `m`-tuples of vector fields. -/
  contMDiff' : ∀ (X : Fin m → Π y : M, TangentSpace I y),
    (∀ i, CMDiff ∞ (T% (X i))) → ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ toFun y (fun i ↦ X i y))

end SymTensorDef

namespace SmoothSymTensorField

section AlgebraicInstances

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {m : ℕ}

/-- Function-like coercion evaluating a smooth symmetric tensor field at `x : M`. -/
instance : DFunLike (SmoothSymTensorField I M m) M
    (fun x ↦ ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ TangentSpace I x) ℝ) where
  coe K := K.toFun
  coe_injective K₁ K₂ h := by cases K₁; cases K₂; congr 1

/-- Pointwise evaluation of `SmoothSymTensorField.mk`. -/
@[simp, grind =]
theorem coe_mk
    (f : (x : M) → ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ TangentSpace I x) ℝ)
    (hsym : ∀ (x : M) (σ : Equiv.Perm (Fin m)) (v : Fin m → TangentSpace I x),
      f x (v ∘ σ) = f x v)
    (hcont : ∀ (X : Fin m → Π y : M, TangentSpace I y), (∀ i, CMDiff ∞ (T% (X i))) →
      ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ f y (fun i ↦ X i y)))
    (x : M) : (⟨f, hsym, hcont⟩ : SmoothSymTensorField I M m) x = f x := by rfl

/-- Pointwise evaluation symmetry of a smooth symmetric tensor field. -/
theorem symm (K : SmoothSymTensorField I M m) (x : M) (σ : Equiv.Perm (Fin m))
    (v : Fin m → TangentSpace I x) : K x (v ∘ σ) = K x v :=
  K.symm' x σ v

/-- Smoothness of pairing a smooth symmetric tensor field with globally smooth vector fields. -/
theorem contMDiff (K : SmoothSymTensorField I M m)
    {X : Fin m → Π y : M, TangentSpace I y} (hX : ∀ i, CMDiff ∞ (T% (X i))) :
    ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ K y (fun i ↦ X i y)) :=
  K.contMDiff' X hX

/-- Two smooth symmetric tensor fields are equal iff they agree pointwise. -/
@[ext]
theorem ext {K₁ K₂ : SmoothSymTensorField I M m} (h : ∀ x v, K₁ x v = K₂ x v) : K₁ = K₂ :=
  DFunLike.ext K₁ K₂ fun x ↦ ContinuousMultilinearMap.ext (h x)

/-- Zero smooth symmetric tensor field. -/
instance : Zero (SmoothSymTensorField I M m) where
  zero := ⟨fun _ ↦ 0, fun _ _ _ ↦ rfl, fun _ _ ↦ contMDiff_const⟩

/-- Pointwise addition of smooth symmetric tensor fields. -/
instance : Add (SmoothSymTensorField I M m) where
  add K₁ K₂ :=
    { toFun := fun x ↦ K₁ x + K₂ x
      symm' := fun x σ v ↦ by simp only [_root_.add_apply, K₁.symm, K₂.symm]
      contMDiff' := fun X hX ↦ (K₁.contMDiff hX).add (K₂.contMDiff hX) }

/-- Pointwise negation of a smooth symmetric tensor field. -/
instance : Neg (SmoothSymTensorField I M m) where
  neg K :=
    { toFun := fun x ↦ -K x
      symm' := fun x σ v ↦ by simp only [_root_.neg_apply, K.symm]
      contMDiff' := fun X hX ↦ (K.contMDiff hX).neg }

/-- Pointwise subtraction of smooth symmetric tensor fields. -/
instance : Sub (SmoothSymTensorField I M m) where
  sub K₁ K₂ :=
    { toFun := fun x ↦ K₁ x - K₂ x
      symm' := fun x σ v ↦ by simp only [_root_.sub_apply, K₁.symm, K₂.symm]
      contMDiff' := fun X hX ↦ (K₁.contMDiff hX).sub (K₂.contMDiff hX) }

/-- Pointwise real scalar multiplication on smooth symmetric tensor fields. -/
instance : SMul ℝ (SmoothSymTensorField I M m) where
  smul c K :=
    { toFun := fun x ↦ c • K x
      symm' := fun x σ v ↦ by simp only [_root_.smul_apply, smul_eq_mul, K.symm]
      contMDiff' := fun X hX ↦ contMDiff_const.mul (K.contMDiff hX) }

/-- Pointwise evaluation of the zero symmetric tensor field. -/
@[simp, grind =]
theorem zero_apply (x : M) : (0 : SmoothSymTensorField I M m) x = 0 := by rfl

/-- Pointwise evaluation of `K₁ + K₂`. -/
@[simp, grind =]
theorem add_apply (K₁ K₂ : SmoothSymTensorField I M m) (x : M) :
    (K₁ + K₂) x = K₁ x + K₂ x := by rfl

/-- Pointwise evaluation of `-K`. -/
@[simp, grind =]
theorem neg_apply (K : SmoothSymTensorField I M m) (x : M) : (-K) x = -K x := by rfl

/-- Pointwise evaluation of `K₁ - K₂`. -/
@[simp, grind =]
theorem sub_apply (K₁ K₂ : SmoothSymTensorField I M m) (x : M) :
    (K₁ - K₂) x = K₁ x - K₂ x := by rfl

/-- Pointwise evaluation of `c • K`. -/
@[simp, grind =]
theorem smul_apply (c : ℝ) (K : SmoothSymTensorField I M m) (x : M) :
    (c • K) x = c • K x := by rfl

/-- Additive commutative group structure on smooth symmetric tensor fields. -/
instance : AddCommGroup (SmoothSymTensorField I M m) where
  add_assoc a b c := by ext x v; simp [add_assoc]
  zero_add a := by ext x v; simp
  add_zero a := by ext x v; simp
  neg_add_cancel a := by ext x v; simp
  add_comm a b := by ext x v; simp [add_comm]
  sub_eq_add_neg a b := by ext x v; simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Real vector space structure on smooth symmetric tensor fields. -/
instance : Module ℝ (SmoothSymTensorField I M m) where
  one_smul a := by ext x v; simp
  mul_smul r s a := by ext x v; simp [mul_assoc]
  smul_zero r := by ext x v; simp
  smul_add r a b := by ext x v; simp
  add_smul r s a := by ext x v; simp [add_mul]
  zero_smul a := by ext x v; simp

end AlgebraicInstances

/-! ### 2. Canonical Constructors and Symmetrized Product -/

section Constructors

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Constant scalar function as a rank-`0` smooth symmetric tensor field. -/
def ofScalar (c : ℝ) : SmoothSymTensorField I M 0 where
  toFun _ :=
    { toFun := fun _ ↦ c
      map_update_add' := fun _ i ↦ i.elim0
      map_update_smul' := fun _ i ↦ i.elim0
      cont := continuous_const }
  symm' _ _ _ := rfl
  contMDiff' _ _ := contMDiff_const

/-- Definitional unfolding of `ofScalar`. -/
theorem ofScalar_def (c : ℝ) (x : M) (v : Fin 0 → TangentSpace I x) :
    (ofScalar (I := I) (M := M) c) x v = c := by rfl

/-- Evaluation of `ofScalar`. -/
@[simp, grind =]
theorem ofScalar_apply (c : ℝ) (x : M) (v : Fin 0 → TangentSpace I x) :
    (ofScalar (I := I) (M := M) c) x v = c := by rfl

/-- Lowering a smooth vector field `V` by a smooth nondegenerate metric `g` into a smooth
rank-`1` symmetric tensor field (`v ↦ g_x(V_x, v 0)`). -/
def ofVectorField (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (V : Π y : M, TangentSpace I y) (hV : CMDiff ∞ (T% V)) :
    SmoothSymTensorField I M 1 where
  toFun x :=
    { toFun := fun v ↦ g x (V x) (v 0)
      map_update_add' := fun v i a b ↦ by fin_cases i; simp [map_add]
      map_update_smul' := fun v i c a ↦ by fin_cases i; simp [map_smul]
      cont := (g x (V x)).continuous.comp (continuous_apply 0) }
  symm' x σ v := by
    have h0 : σ 0 = 0 := Subsingleton.elim _ _
    exact congrArg (fun j ↦ g x (V x) (v j)) h0
  contMDiff' X hX x :=
    (contMDiffAt_totalSpace_iff.mp ((g.contMDiff x).clm_bundle_apply₂ (hV x) (hX 0 x))).2

/-- Definitional unfolding of `ofVectorField`. -/
theorem ofVectorField_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (V : Π y : M, TangentSpace I y) (hV : CMDiff ∞ (T% V)) (x : M)
    (v : Fin 1 → TangentSpace I x) :
    ofVectorField g V hV x v = g x (V x) (v 0) := by rfl

/-- Evaluation of `ofVectorField`. -/
@[simp, grind =]
theorem ofVectorField_apply (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (V : Π y : M, TangentSpace I y) (hV : CMDiff ∞ (T% V)) (x : M)
    (v : Fin 1 → TangentSpace I x) :
    ofVectorField g V hV x v = g x (V x) (v 0) := by rfl

private theorem continuous_clm₂_of_equiv {E₀ V : Type*} [NormedAddCommGroup E₀]
    [NormedSpace ℝ E₀] [TopologicalSpace V] [AddCommGroup V] [Module ℝ V]
    (e : V ≃L[ℝ] E₀) (Bx : V →L[ℝ] V →L[ℝ] ℝ) :
    Continuous (fun v : Fin 2 → V ↦ Bx (v 0) (v 1)) := by
  let B₀ : E₀ →L[ℝ] E₀ →L[ℝ] ℝ :=
    (ContinuousLinearMap.precomp ℝ (e.symm : E₀ →L[ℝ] V)).comp
      (Bx.comp (e.symm : E₀ →L[ℝ] V))
  have hcont : Continuous (fun v : Fin 2 → V ↦ B₀ (e (v 0)) (e (v 1))) :=
    B₀.isBoundedBilinearMap.continuous.comp
      ((e.continuous.comp (continuous_apply 0)).prodMk
        (e.continuous.comp (continuous_apply 1)))
  refine hcont.congr fun v ↦ ?_
  change Bx (e.symm (e (v 0))) (e.symm (e (v 1))) = Bx (v 0) (v 1)
  rw [e.symm_apply_apply, e.symm_apply_apply]

private lemma fin2_eq_zero_or_one (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨_ | _ | n, hn⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · omega

/-- Packaging a smooth symmetric continuous bilinear form field `B` as a `SmoothSymTensorField`
of rank `2`. -/
def ofSymBilin (B : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (hsym : ∀ x u v, B x u v = B x v u)
    (hB : ∀ X Y : Π y : M, TangentSpace I y,
      CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ B y (X y) (Y y))) :
    SmoothSymTensorField I M 2 where
  toFun x :=
    { toFun := fun v ↦ B x (v 0) (v 1)
      map_update_add' := fun v i a b ↦ by
        rcases fin2_eq_zero_or_one i with rfl | rfl <;>
          simp [Function.update_self, Function.update_of_ne]
      map_update_smul' := fun v i c a ↦ by
        rcases fin2_eq_zero_or_one i with rfl | rfl <;>
          simp [Function.update_self, Function.update_of_ne]
      cont := continuous_clm₂_of_equiv
        ((trivializationAt E (TangentSpace I : M → Type _) x).continuousLinearEquivAt ℝ x
          (FiberBundle.mem_baseSet_trivializationAt' x))
        (B x) }
  symm' x σ v := by
    change B x (v (σ 0)) (v (σ 1)) = B x (v 0) (v 1)
    rcases fin2_eq_zero_or_one (σ 0) with h0 | h0 <;>
      rcases fin2_eq_zero_or_one (σ 1) with h1 | h1
    · exact absurd (σ.injective (h0.trans h1.symm)) (by decide)
    · rw [h0, h1]
    · rw [h0, h1, hsym]
    · exact absurd (σ.injective (h0.trans h1.symm)) (by decide)
  contMDiff' X hX := hB (X 0) (X 1) (hX 0) (hX 1)

/-- Definitional unfolding of `ofSymBilin`. -/
theorem ofSymBilin_def (B : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (hsym : ∀ x u v, B x u v = B x v u)
    (hB : ∀ X Y : Π y : M, TangentSpace I y, CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) →
      ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ B y (X y) (Y y)))
    (x : M) (v : Fin 2 → TangentSpace I x) :
    ofSymBilin B hsym hB x v = B x (v 0) (v 1) := by rfl

/-- Evaluation of `ofSymBilin`. -/
@[simp, grind =]
theorem ofSymBilin_apply (B : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (hsym : ∀ x u v, B x u v = B x v u)
    (hB : ∀ X Y : Π y : M, TangentSpace I y, CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) →
      ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ B y (X y) (Y y)))
    (x : M) (v : Fin 2 → TangentSpace I x) :
    ofSymBilin B hsym hB x v = B x (v 0) (v 1) := by rfl

/-- The pseudo-Riemannian metric `g` viewed as a smooth symmetric `(0, 2)` tensor field. -/
def metricSymTensor (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    SmoothSymTensorField I M 2 :=
  ofSymBilin (fun x ↦ g x) g.apply_comm fun _X _Y hX hY x ↦
    (contMDiffAt_totalSpace_iff.mp ((g.contMDiff x).clm_bundle_apply₂ (hX x) (hY x))).2

/-- Definitional unfolding of `metricSymTensor`. -/
theorem metricSymTensor_def (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (v : Fin 2 → TangentSpace I x) : metricSymTensor g x v = g x (v 0) (v 1) := by rfl

/-- Evaluation of `metricSymTensor`. -/
@[simp, grind =]
theorem metricSymTensor_apply (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (v : Fin 2 → TangentSpace I x) : metricSymTensor g x v = g x (v 0) (v 1) := by rfl

section SymCovDerivForm

variable [FiniteDimensional ℝ E]

/-- The symmetrized covariant derivative `(1 / 2) • 𝓛_V g` of a smooth vector field `V` with
respect to `g` and its Levi-Civita connection, as a smooth symmetric `(0, 2)` tensor field. -/
def symCovDerivForm (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {V : Π y : M, TangentSpace I y} (hV : CMDiff ∞ (T% V)) :
    SmoothSymTensorField I M 2 :=
  ofSymBilin
    (fun x ↦ ((1 / 2 : ℝ) • g.lieDerivMetric g.leviCivitaConnection V x).toContinuousBilinearMap)
    (fun x u v ↦ by
      simp only [LinearMap.toContinuousBilinearMap_apply, LinearMap.smul_apply, smul_eq_mul,
        g.lieDerivMetric_comm])
    (fun X Y hX hY ↦ by
      have h1 : ContMDiff I 𝓘(ℝ) ∞
          (fun y ↦ g y (g.leviCivitaConnection V y (X y)) (Y y)) := fun y ↦
        (contMDiffAt_totalSpace_iff.mp ((g.contMDiff y).clm_bundle_apply₂
          ((g.leviCivitaConnection.contMDiff_apply hX hV) y) (hY y))).2
      have h2 : ContMDiff I 𝓘(ℝ) ∞
          (fun y ↦ g y (X y) (g.leviCivitaConnection V y (Y y))) := fun y ↦
        (contMDiffAt_totalSpace_iff.mp ((g.contMDiff y).clm_bundle_apply₂
          (hX y) ((g.leviCivitaConnection.contMDiff_apply hY hV) y))).2
      have hfun : (fun y ↦ (1 / 2 : ℝ) *
          (g y (g.leviCivitaConnection V y (X y)) (Y y) +
            g y (X y) (g.leviCivitaConnection V y (Y y)))) =
          fun y ↦ (((1 / 2 : ℝ) •
            g.lieDerivMetric g.leviCivitaConnection V y).toContinuousBilinearMap) (X y) (Y y) :=
        funext fun y ↦ by
          simp [LinearMap.toContinuousBilinearMap_apply, LinearMap.smul_apply,
            g.lieDerivMetric_apply]
      exact hfun ▸ contMDiff_const.mul (h1.add h2))

/-- Definitional unfolding of `symCovDerivForm`. -/
theorem symCovDerivForm_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {V : Π y : M, TangentSpace I y} (hV : CMDiff ∞ (T% V)) (x : M)
    (v : Fin 2 → TangentSpace I x) :
    symCovDerivForm g hV x v =
      (1 / 2 : ℝ) * g.lieDerivMetric g.leviCivitaConnection V x (v 0) (v 1) := by
  simp [symCovDerivForm, ofSymBilin_apply]

/-- Evaluation of `symCovDerivForm`. -/
@[simp, grind =]
theorem symCovDerivForm_apply (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {V : Π y : M, TangentSpace I y} (hV : CMDiff ∞ (T% V)) (x : M)
    (v : Fin 2 → TangentSpace I x) :
    symCovDerivForm g hV x v =
      (1 / 2 : ℝ) * g.lieDerivMetric g.leviCivitaConnection V x (v 0) (v 1) :=
  symCovDerivForm_def g hV x v

/-- Diagonal evaluation `(symCovDerivForm g hV) x (fun _ ↦ u) = g_x(∇_u V, u)`. -/
theorem symCovDerivForm_apply_diag (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {V : Π y : M, TangentSpace I y} (hV : CMDiff ∞ (T% V)) (x : M)
    (u : TangentSpace I x) :
    symCovDerivForm g hV x (fun _ ↦ u) = g x (g.leviCivitaConnection V x u) u := by
  rw [symCovDerivForm_apply, g.lieDerivMetric_apply, g.apply_comm x u]; ring

/-- Additivity of `symCovDerivForm` in the smooth vector field `V`. -/
theorem symCovDerivForm_add (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {V₁ V₂ : Π y : M, TangentSpace I y} (hV₁ : CMDiff ∞ (T% V₁)) (hV₂ : CMDiff ∞ (T% V₂)) :
    symCovDerivForm g (hV₁.add_section hV₂) = symCovDerivForm g hV₁ + symCovDerivForm g hV₂ := by
  ext x v
  simp only [add_apply, _root_.add_apply, symCovDerivForm_apply, g.lieDerivMetric_apply]
  rw [g.leviCivitaConnection.isCovariantDerivativeOnUniv.add
    (hV₁.mdifferentiable (by simp) x) (hV₂.mdifferentiable (by simp) x)]
  simp only [_root_.add_apply, map_add]
  ring

end SymCovDerivForm

section SymMul

private theorem castAdd_ne_natAdd {m₁ m₂ : ℕ} (i : Fin m₁) (j : Fin m₂) :
    Fin.castAdd m₂ i ≠ Fin.natAdd m₁ j := fun h ↦ by
  have h1 := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at h1
  omega

private lemma update_castAdd_lt {m₁ m₂ : ℕ} [DecidableEq (Fin (m₁ + m₂))] {V : Type*}
    (v : Fin (m₁ + m₂) → V) (k : Fin (m₁ + m₂)) (σ : Equiv.Perm (Fin (m₁ + m₂)))
    (hlt : (σ.symm k).val < m₁) (w : V) :
    (fun i ↦ Function.update v k w (σ (Fin.castAdd m₂ i))) =
      Function.update (fun i ↦ v (σ (Fin.castAdd m₂ i))) ⟨(σ.symm k).val, hlt⟩ w := by
  ext i; by_cases hi : i = ⟨(σ.symm k).val, hlt⟩
  · subst hi
    have hsym : Fin.castAdd m₂ ⟨(σ.symm k).val, hlt⟩ = σ.symm k := Fin.ext rfl
    have hk : σ (Fin.castAdd m₂ ⟨(σ.symm k).val, hlt⟩) = k := by rw [hsym, σ.apply_symm_apply]
    rw [Function.update_self, hk, Function.update_self]
  · have hne : σ (Fin.castAdd m₂ i) ≠ k := fun heq ↦ hi <| Fin.ext <| by
      have := congrArg Fin.val (σ.eq_symm_apply.mpr heq)
      simpa [Fin.val_castAdd] using this
    simp [hi, hne]

private lemma update_natAdd_lt {m₁ m₂ : ℕ} [DecidableEq (Fin (m₁ + m₂))] {V : Type*}
    (v : Fin (m₁ + m₂) → V) (k : Fin (m₁ + m₂)) (σ : Equiv.Perm (Fin (m₁ + m₂)))
    (hlt : (σ.symm k).val < m₁) (w : V) :
    (fun j ↦ Function.update v k w (σ (Fin.natAdd m₁ j))) =
      fun j ↦ v (σ (Fin.natAdd m₁ j)) := by
  ext j
  have hne : σ (Fin.natAdd m₁ j) ≠ k := fun heq ↦ by
    have := congrArg Fin.val (σ.eq_symm_apply.mpr heq)
    simp only [Fin.val_natAdd] at this
    omega
  simp [hne]

private lemma update_castAdd_ge {m₁ m₂ : ℕ} [DecidableEq (Fin (m₁ + m₂))] {V : Type*}
    (v : Fin (m₁ + m₂) → V) (k : Fin (m₁ + m₂)) (σ : Equiv.Perm (Fin (m₁ + m₂)))
    (hge : m₁ ≤ (σ.symm k).val) (w : V) :
    (fun i ↦ Function.update v k w (σ (Fin.castAdd m₂ i))) =
      fun i ↦ v (σ (Fin.castAdd m₂ i)) := by
  ext i
  have hne : σ (Fin.castAdd m₂ i) ≠ k := fun heq ↦ by
    have := congrArg Fin.val (σ.eq_symm_apply.mpr heq)
    simp only [Fin.val_castAdd] at this
    omega
  simp [hne]

private lemma update_natAdd_ge {m₁ m₂ : ℕ} [DecidableEq (Fin (m₁ + m₂))] {V : Type*}
    (v : Fin (m₁ + m₂) → V) (k : Fin (m₁ + m₂)) (σ : Equiv.Perm (Fin (m₁ + m₂)))
    (hge : m₁ ≤ (σ.symm k).val) (w : V) :
    (fun j ↦ Function.update v k w (σ (Fin.natAdd m₁ j))) =
      Function.update (fun j ↦ v (σ (Fin.natAdd m₁ j)))
        ⟨(σ.symm k).val - m₁, by have := (σ.symm k).isLt; omega⟩ w := by
  have hklt := (σ.symm k).isLt
  ext j; by_cases hj : j = ⟨(σ.symm k).val - m₁, by omega⟩
  · subst hj
    have hsym : Fin.natAdd m₁ ⟨(σ.symm k).val - m₁, by omega⟩ = σ.symm k :=
      Fin.ext (by simp only [Fin.val_natAdd]; omega)
    have hk : σ (Fin.natAdd m₁ ⟨(σ.symm k).val - m₁, by omega⟩) = k := by
      rw [hsym, σ.apply_symm_apply]
    rw [Function.update_self, hk, Function.update_self]
  · have hne : σ (Fin.natAdd m₁ j) ≠ k := fun heq ↦ hj <| Fin.ext <| by
      have h1 := congrArg Fin.val (σ.eq_symm_apply.mpr heq)
      simp only [Fin.val_natAdd] at h1
      change j.val = (σ.symm k).val - m₁
      omega
    simp [hj, hne]

private def permMulMap {V : Type*} [AddCommMonoid V] [Module ℝ V] [TopologicalSpace V]
    {m₁ m₂ : ℕ}
    (K₁ : ContinuousMultilinearMap ℝ (fun _ : Fin m₁ ↦ V) ℝ)
    (K₂ : ContinuousMultilinearMap ℝ (fun _ : Fin m₂ ↦ V) ℝ)
    (σ : Equiv.Perm (Fin (m₁ + m₂))) :
    ContinuousMultilinearMap ℝ (fun _ : Fin (m₁ + m₂) ↦ V) ℝ where
  toFun v :=
    K₁ (fun i ↦ v (σ (Fin.castAdd m₂ i))) * K₂ (fun j ↦ v (σ (Fin.natAdd m₁ j)))
  map_update_add' v k a b := by
    by_cases hlt : (σ.symm k).val < m₁
    · rw [update_castAdd_lt v k σ hlt (a + b), update_natAdd_lt v k σ hlt (a + b),
        update_castAdd_lt v k σ hlt a, update_natAdd_lt v k σ hlt a,
        update_castAdd_lt v k σ hlt b, update_natAdd_lt v k σ hlt b,
        K₁.map_update_add, add_mul]
    · have hge : m₁ ≤ (σ.symm k).val := le_of_not_gt hlt
      rw [update_castAdd_ge v k σ hge (a + b), update_natAdd_ge v k σ hge (a + b),
        update_castAdd_ge v k σ hge a, update_natAdd_ge v k σ hge a,
        update_castAdd_ge v k σ hge b, update_natAdd_ge v k σ hge b,
        K₂.map_update_add, mul_add]
  map_update_smul' v k c a := by
    by_cases hlt : (σ.symm k).val < m₁
    · rw [update_castAdd_lt v k σ hlt (c • a), update_natAdd_lt v k σ hlt (c • a),
        update_castAdd_lt v k σ hlt a, update_natAdd_lt v k σ hlt a,
        K₁.map_update_smul, RingHom.id_apply, smul_eq_mul, smul_eq_mul, mul_assoc]
    · have hge : m₁ ≤ (σ.symm k).val := le_of_not_gt hlt
      rw [update_castAdd_ge v k σ hge (c • a), update_natAdd_ge v k σ hge (c • a),
        update_castAdd_ge v k σ hge a, update_natAdd_ge v k σ hge a,
        K₂.map_update_smul, RingHom.id_apply, smul_eq_mul, smul_eq_mul, mul_left_comm]
  cont :=
    (K₁.cont.comp (continuous_pi fun _ ↦ continuous_apply _)).mul
      (K₂.cont.comp (continuous_pi fun _ ↦ continuous_apply _))

@[simp]
private lemma permMulMap_apply {V : Type*} [AddCommMonoid V] [Module ℝ V] [TopologicalSpace V]
    {m₁ m₂ : ℕ}
    (K₁ : ContinuousMultilinearMap ℝ (fun _ : Fin m₁ ↦ V) ℝ)
    (K₂ : ContinuousMultilinearMap ℝ (fun _ : Fin m₂ ↦ V) ℝ)
    (σ : Equiv.Perm (Fin (m₁ + m₂))) (v : Fin (m₁ + m₂) → V) :
    permMulMap K₁ K₂ σ v =
      K₁ (fun i ↦ v (σ (Fin.castAdd m₂ i))) * K₂ (fun j ↦ v (σ (Fin.natAdd m₁ j))) :=
  rfl

omit [IsManifold I ∞ M] in
private lemma contMDiff_finsetSum {ι : Type*} (s : Finset ι) (f : ι → M → ℝ)
    (hf : ∀ i ∈ s, ContMDiff I 𝓘(ℝ) ∞ (f i)) :
    ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ ∑ i ∈ s, f i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [contMDiff_const]
  | @insert a s ha ih =>
    have hfun : (fun y ↦ ∑ i ∈ insert a s, f i y) = fun y ↦ f a y + ∑ i ∈ s, f i y := by
      funext y; exact Finset.sum_insert ha
    exact hfun ▸ (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- The **symmetrized tensor product** `K₁ ⊙ K₂` of smooth symmetric tensor fields of ranks `m₁`
and `m₂`, defined by averaging `K₁ ⊗ K₂` over all permutations of `Fin (m₁ + m₂)`. -/
def symMul {m₁ m₂ : ℕ} (K₁ : SmoothSymTensorField I M m₁)
    (K₂ : SmoothSymTensorField I M m₂) : SmoothSymTensorField I M (m₁ + m₂) where
  toFun x := (1 / ((m₁ + m₂).factorial : ℝ)) •
    ∑ σ : Equiv.Perm (Fin (m₁ + m₂)), permMulMap (K₁ x) (K₂ x) σ
  symm' x τ v := by
    simp only [_root_.smul_apply, _root_.sum_apply, smul_eq_mul, permMulMap_apply]
    congr 1
    exact Equiv.sum_comp (Equiv.mulLeft τ)
      (fun σ ↦ K₁ x (fun i ↦ v (σ (Fin.castAdd m₂ i))) * K₂ x (fun j ↦ v (σ (Fin.natAdd m₁ j))))
  contMDiff' X hX := by
    have hfun : (fun y ↦ (1 / ((m₁ + m₂).factorial : ℝ)) *
        ∑ σ : Equiv.Perm (Fin (m₁ + m₂)),
          K₁ y (fun i ↦ X (σ (Fin.castAdd m₂ i)) y) *
            K₂ y (fun j ↦ X (σ (Fin.natAdd m₁ j)) y)) =
        fun y ↦ (((1 / ((m₁ + m₂).factorial : ℝ)) •
          ∑ σ : Equiv.Perm (Fin (m₁ + m₂)), permMulMap (K₁ y) (K₂ y) σ)) (fun i ↦ X i y) :=
      funext fun y ↦ by simp
    refine hfun ▸ contMDiff_const.mul (contMDiff_finsetSum Finset.univ
      (fun (σ : Equiv.Perm (Fin (m₁ + m₂))) y ↦
        K₁ y (fun i ↦ X (σ (Fin.castAdd m₂ i)) y) *
          K₂ y (fun j ↦ X (σ (Fin.natAdd m₁ j)) y)) fun σ _ ↦ ?_)
    exact (K₁.contMDiff (X := fun i ↦ X (σ (Fin.castAdd m₂ i))) fun _ ↦ hX _).mul
      (K₂.contMDiff (X := fun j ↦ X (σ (Fin.natAdd m₁ j))) fun _ ↦ hX _)

/-- Definitional unfolding of `symMul`. -/
theorem symMul_def {m₁ m₂ : ℕ} (K₁ : SmoothSymTensorField I M m₁)
    (K₂ : SmoothSymTensorField I M m₂) (x : M) (v : Fin (m₁ + m₂) → TangentSpace I x) :
    (K₁.symMul K₂) x v = (1 / ((m₁ + m₂).factorial : ℝ)) *
      ∑ σ : Equiv.Perm (Fin (m₁ + m₂)),
        K₁ x (fun i ↦ v (σ (Fin.castAdd m₂ i))) * K₂ x (fun j ↦ v (σ (Fin.natAdd m₁ j))) := by
  simp [symMul]

/-- Pointwise evaluation of `symMul`. -/
@[simp, grind =]
theorem symMul_apply {m₁ m₂ : ℕ} (K₁ : SmoothSymTensorField I M m₁)
    (K₂ : SmoothSymTensorField I M m₂) (x : M) (v : Fin (m₁ + m₂) → TangentSpace I x) :
    (K₁.symMul K₂) x v = (1 / ((m₁ + m₂).factorial : ℝ)) *
      ∑ σ : Equiv.Perm (Fin (m₁ + m₂)),
        K₁ x (fun i ↦ v (σ (Fin.castAdd m₂ i))) * K₂ x (fun j ↦ v (σ (Fin.natAdd m₁ j))) :=
  symMul_def K₁ K₂ x v

/-- Diagonal evaluation of the symmetrized tensor product:
`(K₁ ⊙ K₂)_x(u, ..., u) = K₁(u, ..., u) * K₂(u, ..., u)`. -/
theorem symMul_apply_diag {m₁ m₂ : ℕ} (K₁ : SmoothSymTensorField I M m₁)
    (K₂ : SmoothSymTensorField I M m₂) (x : M) (u : TangentSpace I x) :
    (K₁.symMul K₂) x (fun _ ↦ u) = K₁ x (fun _ ↦ u) * K₂ x (fun _ ↦ u) := by
  rw [symMul_apply, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, one_div, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]

/-- Left additivity of `symMul`. -/
theorem symMul_add_left {m₁ m₂ : ℕ} (K₁ K₁' : SmoothSymTensorField I M m₁)
    (K₂ : SmoothSymTensorField I M m₂) :
    (K₁ + K₁').symMul K₂ = K₁.symMul K₂ + K₁'.symMul K₂ := by
  ext x v
  simp only [add_apply, _root_.add_apply, symMul_apply, add_mul, Finset.sum_add_distrib, mul_add]

/-- Right additivity of `symMul`. -/
theorem symMul_add_right {m₁ m₂ : ℕ} (K₁ : SmoothSymTensorField I M m₁)
    (K₂ K₂' : SmoothSymTensorField I M m₂) :
    K₁.symMul (K₂ + K₂') = K₁.symMul K₂ + K₁.symMul K₂' := by
  ext x v
  simp only [add_apply, _root_.add_apply, symMul_apply, mul_add, Finset.sum_add_distrib]

/-- Left scalar homogeneity of `symMul`. -/
theorem symMul_smul_left {m₁ m₂ : ℕ} (c : ℝ) (K₁ : SmoothSymTensorField I M m₁)
    (K₂ : SmoothSymTensorField I M m₂) :
    (c • K₁).symMul K₂ = c • (K₁.symMul K₂) := by
  ext x v
  simp only [smul_apply, _root_.smul_apply, smul_eq_mul, symMul_apply, mul_assoc,
    ← Finset.mul_sum]
  ring

/-- Right scalar homogeneity of `symMul`. -/
theorem symMul_smul_right {m₁ m₂ : ℕ} (c : ℝ) (K₁ : SmoothSymTensorField I M m₁)
    (K₂ : SmoothSymTensorField I M m₂) :
    K₁.symMul (c • K₂) = c • (K₁.symMul K₂) := by
  ext x v
  simp only [smul_apply, _root_.smul_apply, smul_eq_mul, symMul_apply, mul_left_comm (K₁ x _),
    ← Finset.mul_sum]
  ring

/-- Left annihilation of `symMul` by `0`. -/
@[simp]
theorem symMul_zero_left {m₁ m₂ : ℕ} (K₂ : SmoothSymTensorField I M m₂) :
    (0 : SmoothSymTensorField I M m₁).symMul K₂ = 0 := by
  ext x v; simp [symMul_apply]

/-- Right annihilation of `symMul` by `0`. -/
@[simp]
theorem symMul_zero_right {m₁ m₂ : ℕ} (K₁ : SmoothSymTensorField I M m₁) :
    K₁.symMul (0 : SmoothSymTensorField I M m₂) = 0 := by
  ext x v; simp [symMul_apply]

/-- Iterated `m`-fold symmetrized power of a smooth symmetric `1`-form field. -/
def symMulPow (K : SmoothSymTensorField I M 1) : (m : ℕ) → SmoothSymTensorField I M m
  | 0 => ofScalar 1
  | m + 1 => (symMulPow K m).symMul K

/-- Zeroth symmetrized power equals `ofScalar 1`. -/
@[simp]
theorem symMulPow_zero (K : SmoothSymTensorField I M 1) : K.symMulPow 0 = ofScalar 1 := by rfl

/-- Successor step of `symMulPow`. -/
@[simp]
theorem symMulPow_succ (K : SmoothSymTensorField I M 1) (m : ℕ) :
    K.symMulPow (m + 1) = (K.symMulPow m).symMul K := by rfl

/-- Diagonal evaluation of an `m`-fold symmetrized power equals the `m`-th power of the
1-form evaluation. -/
theorem symMulPow_apply_diag (K : SmoothSymTensorField I M 1) (m : ℕ) (x : M)
    (u : TangentSpace I x) : K.symMulPow m x (fun _ ↦ u) = (K x (fun _ ↦ u)) ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [symMulPow_succ, symMul_apply_diag, ih, pow_succ]

end SymMul

end Constructors

end SmoothSymTensorField

/-! ### 3. Symmetric Multilinear Polarization Identity -/

section Polarization

private lemma finset_powerset_neg_one_pow {α : Type*} [DecidableEq α] (U : Finset α) :
    ∑ s ∈ U.powerset, (-1 : ℝ) ^ (U.card - s.card) = if U = ∅ then 1 else 0 := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert a U ha ih =>
    rw [Finset.powerset_insert]
    have hdisj : Disjoint U.powerset (U.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro s hs1 hs2
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hs2
      exact ha (Finset.mem_powerset.mp hs1 (Finset.mem_insert_self a t))
    have hinj : ∀ s₁ ∈ U.powerset, ∀ s₂ ∈ U.powerset, insert a s₁ = insert a s₂ → s₁ = s₂ :=
      fun s₁ hs₁ s₂ hs₂ heq ↦ by
        have h1 : a ∉ s₁ := fun h ↦ ha (Finset.mem_powerset.mp hs₁ h)
        have h2 : a ∉ s₂ := fun h ↦ ha (Finset.mem_powerset.mp hs₂ h)
        simpa [h1, h2] using congrArg (fun t ↦ t.erase a) heq
    rw [Finset.sum_union hdisj, Finset.sum_image (fun s₁ hs₁ s₂ hs₂ ↦ hinj s₁ hs₁ s₂ hs₂),
      Finset.card_insert_of_notMem ha]
    have h1 : ∑ s ∈ U.powerset, (-1 : ℝ) ^ (U.card + 1 - s.card) =
        - ∑ s ∈ U.powerset, (-1 : ℝ) ^ (U.card - s.card) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hle : s.card ≤ U.card := Finset.card_le_card (Finset.mem_powerset.mp hs)
      rw [show U.card + 1 - s.card = (U.card - s.card) + 1 by omega, pow_succ, mul_neg_one]
    have h2 : ∑ s ∈ U.powerset, (-1 : ℝ) ^ (U.card + 1 - (insert a s).card) =
        ∑ s ∈ U.powerset, (-1 : ℝ) ^ (U.card - s.card) :=
      Finset.sum_congr rfl fun s hs ↦ by
        have has : a ∉ s := fun h ↦ ha (Finset.mem_powerset.mp hs h)
        rw [Finset.card_insert_of_notMem has,
          show U.card + 1 - (s.card + 1) = U.card - s.card by omega]
    rw [h1, h2, neg_add_cancel]
    simp [Finset.insert_ne_empty a U]

/-- **Alternating-sum polarization identity** for symmetric multilinear maps over `ℝ`:
`∑_{t ⊆ Fin k} (-1)^{k - |t|} S(∑_{i ∈ t} v_i, ..., ∑_{i ∈ t} v_i) = k! S(v_0, ..., v_{k-1})`. -/
theorem polarization_identity {V : Type*} [AddCommMonoid V] [Module ℝ V] {k : ℕ}
    (S : (Fin k → V) →ₘₗ[ℝ] ℝ)
    (hsym : ∀ (σ : Equiv.Perm (Fin k)) (v : Fin k → V), S (v ∘ σ) = S v)
    (v : Fin k → V) :
    ∑ t : Finset (Fin k), (-1 : ℝ) ^ (k - t.card) * S (fun _ ↦ ∑ i ∈ t, v i) =
      (k.factorial : ℝ) * S v := by
  classical
  have hexp (t : Finset (Fin k)) :
      S (fun _ ↦ ∑ i ∈ t, v i) =
        ∑ α : Fin k → Fin k, if Finset.image α Finset.univ ⊆ t then S (v ∘ α) else 0 := by
    have hrewrite : (fun _ : Fin k ↦ ∑ i ∈ t, v i) =
        fun _ ↦ ∑ i : Fin k, if i ∈ t then v i else 0 := by ext _; simp [Finset.sum_ite_mem]
    rw [hrewrite, S.map_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    split_ifs with hsub
    · congr 1; funext j
      simp [hsub (Finset.mem_image_of_mem α (Finset.mem_univ j))]
    · obtain ⟨j, hj⟩ : ∃ j, α j ∉ t := by
        by_contra hnone; push Not at hnone
        exact hsub (Finset.image_subset_iff.mpr fun j _ ↦ hnone j)
      exact S.map_coord_zero j (by simp [hj])
  simp_rw [hexp, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner (α : Fin k → Fin k) :
      (∑ t : Finset (Fin k),
        (-1 : ℝ) ^ (k - t.card) * (if Finset.image α Finset.univ ⊆ t then S (v ∘ α) else 0)) =
      if Function.Bijective α then S v else 0 := by
    set A : Finset (Fin k) := Finset.image α Finset.univ
    have hsplit :
        (∑ t : Finset (Fin k), (-1 : ℝ) ^ (k - t.card) * (if A ⊆ t then S (v ∘ α) else 0)) =
          (∑ t ∈ (Finset.univ.filter (fun t : Finset (Fin k) ↦ A ⊆ t)),
            (-1 : ℝ) ^ (k - t.card)) * S (v ∘ α) := by
      rw [Finset.sum_mul, Finset.sum_filter]
      refine Finset.sum_congr rfl fun t _ ↦ by split_ifs <;> ring
    have hcoeff :
        (∑ t ∈ (Finset.univ.filter (fun t : Finset (Fin k) ↦ A ⊆ t)),
          (-1 : ℝ) ^ (k - t.card)) =
        ∑ s ∈ (Aᶜ).powerset, (-1 : ℝ) ^ ((Aᶜ).card - s.card) :=
      Finset.sum_nbij' (fun t ↦ t \ A) (fun s ↦ A ∪ s)
        (fun t ht ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
          rw [Finset.mem_powerset, Finset.subset_compl_iff_disjoint_right]
          exact disjoint_sdiff_self_left)
        (fun _ _ ↦ by simp)
        (fun t ht ↦ Finset.union_sdiff_of_subset (Finset.mem_filter.mp ht).2)
        (fun s hs ↦ Finset.union_sdiff_cancel_left
          (Finset.subset_compl_iff_disjoint_right.mp (Finset.mem_powerset.mp hs)).symm)
        (fun t ht ↦ by
          have hsub := (Finset.mem_filter.mp ht).2
          have hle := Finset.card_le_card hsub
          have hle' : t.card ≤ k := by simpa using Finset.card_le_univ t
          rw [Finset.card_sdiff_of_subset hsub, Finset.card_compl, Fintype.card_fin]
          congr 1; omega)
    rw [hsplit, hcoeff, finset_powerset_neg_one_pow]
    have hbij : Aᶜ = ∅ ↔ Function.Bijective α := by
      rw [Finset.compl_eq_empty_iff,
        (Fintype.bijective_iff_surjective_and_card α).trans (and_iff_left rfl)]
      refine ⟨fun h y ↦ ?_, fun h ↦ by ext y; simp [A, h y]⟩
      obtain ⟨x, _, hx⟩ := Finset.mem_image.mp (h.symm ▸ Finset.mem_univ y)
      exact ⟨x, hx⟩
    by_cases hα : Function.Bijective α
    · simp only [hbij.mpr hα, ↓reduceIte, hα, one_mul]
      exact hsym (Equiv.ofBijective α hα) v
    · have hne : Aᶜ ≠ ∅ := mt hbij.mp hα
      simp only [hne, ↓reduceIte, hα, zero_mul]
  simp_rw [hinner]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  congr 1
  rw [← Fintype.card_coe]
  have heq : (Finset.univ.filter (fun α : Fin k → Fin k ↦ Function.Bijective α)) ≃
      Equiv.Perm (Fin k) :=
    { toFun := fun α ↦ Equiv.ofBijective α.1 (Finset.mem_filter.mp α.2).2
      invFun := fun σ ↦ ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.bijective⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ Equiv.ext fun _ ↦ rfl }
  rw [Fintype.card_congr heq, Fintype.card_perm, Fintype.card_fin]

/-- **Symmetric multilinear polarization**: a symmetric `ℝ`-multilinear map vanishes iff it
vanishes on the diagonal `(u, ..., u)`. -/
theorem symmetric_multilinearMap_eq_zero_iff_apply_self {V : Type*} [AddCommMonoid V]
    [Module ℝ V] {k : ℕ} (S : (Fin k → V) →ₘₗ[ℝ] ℝ)
    (hsym : ∀ (σ : Equiv.Perm (Fin k)) (v : Fin k → V), S (v ∘ σ) = S v) :
    S = 0 ↔ ∀ u : V, S (fun _ ↦ u) = 0 := by
  refine ⟨fun h u ↦ by simp [h], fun h ↦ MultilinearMap.ext fun v ↦ ?_⟩
  have hpol := polarization_identity S hsym v
  simp_rw [h, mul_zero, Finset.sum_const_zero] at hpol
  exact eq_zero_of_ne_zero_of_mul_left_eq_zero
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)) hpol.symm

/-- **Symmetric continuous multilinear polarization**: a symmetric continuous `ℝ`-multilinear map
vanishes iff it vanishes on the diagonal `(u, ..., u)`. -/
theorem symmetric_continuousMultilinearMap_eq_zero_iff_apply_self {V : Type*}
    [AddCommMonoid V] [Module ℝ V] [TopologicalSpace V] {k : ℕ}
    (S : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ V) ℝ)
    (hsym : ∀ (σ : Equiv.Perm (Fin k)) (v : Fin k → V), S (v ∘ σ) = S v) :
    S = 0 ↔ ∀ u : V, S (fun _ ↦ u) = 0 := by
  refine ⟨fun h u ↦ by simp [h], fun h ↦ ContinuousMultilinearMap.ext fun v ↦ ?_⟩
  have h0 := (symmetric_multilinearMap_eq_zero_iff_apply_self S.toMultilinearMap hsym).2 h
  exact congrArg (fun L : (Fin k → V) →ₘₗ[ℝ] ℝ ↦ L v) h0

/-- A smooth symmetric tensor field vanishes iff its diagonal evaluation `K_x(u, ..., u)`
vanishes everywhere. -/
theorem SmoothSymTensorField.eq_zero_iff_apply_self
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {m : ℕ} (K : SmoothSymTensorField I M m) :
    K = 0 ↔ ∀ (x : M) (u : TangentSpace I x), K x (fun _ ↦ u) = 0 := by
  refine ⟨fun h x u ↦ by simp [h], fun h ↦ SmoothSymTensorField.ext fun x v ↦ ?_⟩
  have hpt : K x = 0 :=
    (symmetric_continuousMultilinearMap_eq_zero_iff_apply_self (K x) (K.symm x)).2 (h x)
  simp [hpt]

end Polarization

/-! ### 4. Covariant Derivative of Smooth Symmetric Tensor Fields -/

section CovDeriv

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] in
private lemma eval_sum_smul {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    {m : ℕ} {ι : Type*} [Fintype ι]
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ V) ℝ)
    (c : Fin m → ι → ℝ) (F : Fin m → ι → V) :
    L (fun i ↦ ∑ k, c i k • F i k) =
      ∑ α : Fin m → ι, (∏ i : Fin m, c i (α i)) * L (fun i ↦ F i (α i)) := by
  classical
  rw [L.map_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [L.map_smul_univ, smul_eq_mul]

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] in
private lemma eval_update_sum_smul {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    {m : ℕ} {ι : Type*} [Fintype ι]
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ V) ℝ)
    (c : Fin m → ι → ℝ) (F : ι → V) (i : Fin m) (d : ι → ℝ) (G : ι → V) :
    L (Function.update (fun j ↦ ∑ k, c j k • F k) i (∑ k, d k • G k)) =
      ∑ α : Fin m → ι, d (α i) * (∏ j ∈ Finset.univ.erase i, c j (α j)) *
        L (Function.update (fun j ↦ F (α j)) i (G (α i))) := by
  classical
  have hupd : Function.update (fun j ↦ ∑ k, c j k • F k) i (∑ k, d k • G k) =
      fun j ↦ ∑ k, (if j = i then d k else c j k) • (if j = i then G k else F k) := by
    ext j; by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  rw [hupd, eval_sum_smul]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hprod : ∏ j ∈ Finset.univ.erase i, (if j = i then d (α j) else c j (α j)) =
      ∏ j ∈ Finset.univ.erase i, c j (α j) :=
    Finset.prod_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
  have harg : (fun j ↦ if j = i then G (α j) else F (α j)) =
      Function.update (fun j ↦ F (α j)) i (G (α i)) := by
    ext j; by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  simp only [↓reduceIte, hprod, harg]

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem eventuallyEq_sum_localFrameCoeff_sym
    (e : Trivialization E (π E (TangentSpace I : M → Type _))) [MemTrivializationAtlas e]
    (b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E) {x : M} (hx : x ∈ e.baseSet)
    {F : Fin (Module.finrank ℝ E) → Π y : M, TangentSpace I y}
    (hFeq : ∀ k, ∀ᶠ y in 𝓝 x, F k y = e.localFrame b k y)
    (S : Π y : M, TangentSpace I y) :
    S =ᶠ[𝓝 x] fun y ↦ ∑ k, e.localFrameCoeff I b k y (S y) • F k y := by
  filter_upwards [e.open_baseSet.mem_nhds hx, Filter.eventually_all.2 hFeq] with y hy hFy
  refine ((e.basisAt b hy).sum_repr (S y)).symm.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [hFy k, e.localFrame_apply_of_mem_baseSet b hy,
    e.localFrameCoeff_apply_of_mem_baseSet b hy S k]

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] in
private theorem mdifferentiableAt_finset_sum_real {ι : Type*} (s : Finset ι)
    (f : ι → M → ℝ) {x : M} (hf : ∀ i ∈ s, MDiffAt (f i) x) :
    MDiffAt (fun y ↦ ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mdifferentiableAt_const
  | @insert a s ha ih =>
    have hfun : (fun y ↦ ∑ i ∈ insert a s, f i y) = fun y ↦ f a y + ∑ i ∈ s, f i y := by
      funext y; exact Finset.sum_insert ha
    exact hfun ▸ (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] in
private theorem mvfderiv_finset_sum_real {ι : Type*} (s : Finset ι)
    (f : ι → M → ℝ) {x : M} (hf : ∀ i ∈ s, MDiffAt (f i) x) :
    mvfderiv I (fun y ↦ ∑ i ∈ s, f i y) x = ∑ i ∈ s, mvfderiv I (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mvfderiv_const]
  | @insert a s ha ih =>
    have hfun : (fun y ↦ ∑ i ∈ insert a s, f i y) = fun y ↦ f a y + ∑ i ∈ s, f i y := by
      funext y; exact Finset.sum_insert ha
    rw [hfun, Finset.sum_insert ha,
      mvfderiv_fun_add (hf a (Finset.mem_insert_self a s))
        (mdifferentiableAt_finset_sum_real s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] in
private theorem mvfderiv_finset_prod_real {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → M → ℝ) {x : M} (hf : ∀ i ∈ s, MDiffAt (f i) x) :
    MDiffAt (fun y ↦ ∏ i ∈ s, f i y) x ∧
      ∀ u : TangentSpace I x,
        mvfderiv I (fun y ↦ ∏ i ∈ s, f i y) x u =
          ∑ i ∈ s, mvfderiv I (f i) x u * ∏ j ∈ s.erase i, f j x := by
  classical
  induction s using Finset.induction_on with
  | empty => refine ⟨by simpa using mdifferentiableAt_const, fun u ↦ by simp [mvfderiv_const]⟩
  | @insert a s ha ih =>
    have ih' := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfun : (fun y ↦ ∏ i ∈ insert a s, f i y) = fun y ↦ f a y * ∏ i ∈ s, f i y := by
      funext y; exact Finset.prod_insert ha
    refine ⟨hfun ▸ hfa.mul ih'.1, fun u ↦ ?_⟩
    rw [hfun, mvfderiv_fun_mul hfa ih'.1, _root_.add_apply, _root_.smul_apply, _root_.smul_apply,
      smul_eq_mul, smul_eq_mul, ih'.2 u, Finset.sum_insert ha, Finset.erase_insert ha,
      Finset.mul_sum]
    have hrest : ∑ i ∈ s, mvfderiv I (f i) x u * ∏ j ∈ (insert a s).erase i, f j x =
        ∑ i ∈ s, f a x * (mvfderiv I (f i) x u * ∏ j ∈ s.erase i, f j x) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : a ≠ i := fun h ↦ ha (h ▸ hi)
      rw [Finset.erase_insert_of_ne hne,
        Finset.prod_insert (fun h ↦ ha (Finset.mem_of_mem_erase h))]
      ring
    rw [hrest]; ring

/-- Evaluating a smooth symmetric tensor field on `m` vector fields that are differentiable at `x`
yields a function differentiable at `x`. -/
theorem SmoothSymTensorField.mdifferentiableAt_eval {m : ℕ}
    (K : SmoothSymTensorField I M m) {W : Fin m → Π y : M, TangentSpace I y} {x : M}
    (hW : ∀ i, MDiffAt (T% (W i)) x) :
    MDiffAt (fun y ↦ K y (fun i ↦ W i y)) x := by
  classical
  let e := trivializationAt E (TangentSpace I : M → Type _) x
  let b := Module.finBasis ℝ E
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  obtain ⟨F, hF, hFeq⟩ := e.exists_contMDiff_eventuallyEq_localFrame (I := I) b hx
  let c : Fin m → Fin (Module.finrank ℝ E) → M → ℝ :=
    fun i k y ↦ e.localFrameCoeff I b k y (W i y)
  have hc (i : Fin m) (k : Fin (Module.finrank ℝ E)) : MDiffAt (c i k) x :=
    mdifferentiableAt_localFrameCoeff b hx (hW i) k
  have hW_ev : ∀ᶠ y in 𝓝 x, ∀ i, W i y = ∑ k, c i k y • F k y :=
    Filter.eventually_all.2 fun i ↦ eventuallyEq_sum_localFrameCoeff_sym e b hx hFeq (W i)
  have hK_ev : (fun y ↦ K y (fun i ↦ W i y)) =ᶠ[𝓝 x]
      fun y ↦ ∑ α : Fin m → Fin (Module.finrank ℝ E),
        (∏ i : Fin m, c i (α i) y) * K y (fun i ↦ F (α i) y) := by
    filter_upwards [hW_ev] with y hy
    rw [show (fun i ↦ W i y) = fun i ↦ ∑ k, c i k y • F k y from funext hy,
      eval_sum_smul (L := K y) (c := fun i k ↦ c i k y) (F := fun _ k ↦ F k y)]
  refine MDifferentiableAt.congr_of_eventuallyEq ?_ hK_ev
  refine mdifferentiableAt_finset_sum_real Finset.univ _ fun α _ ↦ ?_
  have hprod := (mvfderiv_finset_prod_real Finset.univ (fun i y ↦ c i (α i) y)
    fun i _ ↦ hc i (α i)).1
  exact hprod.mul
    ((K.contMDiff (X := fun i ↦ F (α i)) fun i ↦ hF (α i)).mdifferentiableAt (by simp))

private def covDerivAux {m : ℕ}
    (cov : CovariantDerivative I E (fun y : M ↦ TangentSpace I y))
    (K : SmoothSymTensorField I M m) (x : M) (u : TangentSpace I x)
    (W : Fin m → Π y : M, TangentSpace I y) : ℝ :=
  mvfderiv I (fun y ↦ K y (fun i ↦ W i y)) x u -
    ∑ i : Fin m, K x (Function.update (fun j ↦ W j x) i (cov (W i) x u))

omit [FiniteDimensional ℝ E] [T2Space M] in
private lemma cov_sum_smul_frame {ι : Type*}
    (cov : CovariantDerivative I E (fun y : M ↦ TangentSpace I y))
    {x : M} (s : Finset ι) (f : ι → M → ℝ) (S : ι → Π y : M, TangentSpace I y)
    (hf : ∀ k ∈ s, MDiffAt (f k) x) (hS : ∀ k ∈ s, MDiffAt (T% (S k)) x)
    (u : TangentSpace I x) :
    MDiffAt (T% (fun y ↦ ∑ k ∈ s, f k y • S k y)) x ∧
      cov (fun y ↦ ∑ k ∈ s, f k y • S k y) x u =
        ∑ k ∈ s, (mvfderiv I (f k) x u • S k x + f k x • cov (S k) x u) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨(mdifferentiableAt_zeroSection (IB := I) (F := E) (E := TangentSpace I)
      (x := x)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦
        TotalSpace.ext rfl (by simp only [Finset.sum_empty]; exact HEq.rfl)), ?_⟩
    change cov (0 : Π y : M, TangentSpace I y) x u = 0
    rw [cov.zero]; simp
  | @insert a s ha ih =>
    have ih' := ih (fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))
      (fun k hk ↦ hS k (Finset.mem_insert_of_mem hk))
    have hfa := hf a (Finset.mem_insert_self a s)
    have hSa := hS a (Finset.mem_insert_self a s)
    have ha_md : MDiffAt (T% (f a • S a)) x := hfa.smul_section hSa
    have hfun : (fun y ↦ ∑ k ∈ insert a s, f k y • S k y) =
        (f a • S a) + fun y ↦ ∑ k ∈ s, f k y • S k y := by
      funext y; exact Finset.sum_insert ha
    refine ⟨(mdifferentiableAt_add_section ha_md ih'.1).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ TotalSpace.ext rfl (heq_of_eq (Finset.sum_insert ha))),
      ?_⟩
    rw [hfun, cov.isCovariantDerivativeOnUniv.add ha_md ih'.1, _root_.add_apply,
      cov.isCovariantDerivativeOnUniv.leibniz hSa hfa, _root_.add_apply, _root_.smul_apply,
      ContinuousLinearMap.smulRight_apply, ih'.2, Finset.sum_insert ha,
      add_comm (f a x • cov (S a) x u)]

omit [FiniteDimensional ℝ E] [T2Space M] in
private lemma covDerivAux_eq_sum_of_expansion {m d : ℕ}
    (cov : CovariantDerivative I E (fun y : M ↦ TangentSpace I y))
    (K : SmoothSymTensorField I M m) (x : M) (u : TangentSpace I x)
    {F : Fin d → Π y : M, TangentSpace I y} (hF : ∀ k, CMDiff ∞ (T% (F k)))
    {W : Fin m → Π y : M, TangentSpace I y} (hW : ∀ i, MDiffAt (T% (W i)) x)
    (c : Fin m → Fin d → M → ℝ) (hc : ∀ i k, MDiffAt (c i k) x)
    (hW_ev : ∀ i, W i =ᶠ[𝓝 x] fun y ↦ ∑ k, c i k y • F k y) :
    covDerivAux cov K x u W =
      ∑ α : Fin m → Fin d,
        (∏ i : Fin m, c i (α i) x) * covDerivAux cov K x u (fun i ↦ F (α i)) := by
  classical
  have hWx (i : Fin m) : W i x = ∑ k, c i k x • F k x := (hW_ev i).self_of_nhds
  have hK_ev : (fun y ↦ K y (fun i ↦ W i y)) =ᶠ[𝓝 x]
      fun y ↦ ∑ α : Fin m → Fin d, (∏ i : Fin m, c i (α i) y) * K y (fun i ↦ F (α i) y) := by
    filter_upwards [Filter.eventually_all.2 hW_ev] with y hy
    rw [show (fun i ↦ W i y) = fun i ↦ ∑ k, c i k y • F k y from funext hy,
      eval_sum_smul (L := K y) (c := fun i k ↦ c i k y) (F := fun _ k ↦ F k y)]
  have hprod (α : Fin m → Fin d) :=
    mvfderiv_finset_prod_real Finset.univ (fun i y ↦ c i (α i) y) fun i _ ↦ hc i (α i)
  have hKF (α : Fin m → Fin d) : MDiffAt (fun y ↦ K y (fun i ↦ F (α i) y)) x :=
    (K.contMDiff (X := fun i ↦ F (α i)) fun i ↦ hF (α i)).mdifferentiableAt (by simp)
  have hmd (α : Fin m → Fin d) :
      MDiffAt (fun y ↦ (∏ i : Fin m, c i (α i) y) * K y (fun i ↦ F (α i) y)) x :=
    (hprod α).1.mul (hKF α)
  have hderiv_K : mvfderiv I (fun y ↦ K y (fun i ↦ W i y)) x u =
      ∑ α : Fin m → Fin d,
        ((∑ i : Fin m, mvfderiv I (c i (α i)) x u *
            ∏ j ∈ Finset.univ.erase i, c j (α j) x) * K x (fun i ↦ F (α i) x) +
          (∏ i : Fin m, c i (α i) x) *
            mvfderiv I (fun y ↦ K y (fun i ↦ F (α i) y)) x u) := by
    rw [Filter.EventuallyEq.mvfderiv_eq hK_ev,
      mvfderiv_finset_sum_real Finset.univ
        (fun α y ↦ (∏ i : Fin m, c i (α i) y) * K y (fun i ↦ F (α i) y))
        fun α _ ↦ hmd α]
    simp only [_root_.sum_apply]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [mvfderiv_fun_mul (hprod α).1 (hKF α), _root_.add_apply, _root_.smul_apply,
      _root_.smul_apply, smul_eq_mul, smul_eq_mul, (hprod α).2 u]
    ring
  have hcovW (i : Fin m) : cov (W i) x u =
      ∑ k : Fin d, (mvfderiv I (c i k) x u • F k x + c i k x • cov (F k) x u) := by
    have hsm := cov_sum_smul_frame cov Finset.univ (c i) F (fun k _ ↦ hc i k)
      (fun k _ ↦ (hF k).mdifferentiableAt (by simp)) u
    rw [cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq (hW i) hsm.1 Filter.univ_mem
      (hW_ev i), hsm.2]
  have hsplit_cov (i : Fin m) :
      K x (Function.update (fun j ↦ W j x) i (cov (W i) x u)) =
        (∑ α : Fin m → Fin d, mvfderiv I (c i (α i)) x u *
            (∏ j ∈ Finset.univ.erase i, c j (α j) x) * K x (fun j ↦ F (α j) x)) +
        ∑ α : Fin m → Fin d, (∏ j : Fin m, c j (α j) x) *
            K x (Function.update (fun j ↦ F (α j) x) i (cov (F (α i)) x u)) := by
    rw [hcovW i, Finset.sum_add_distrib, (K x).map_update_add,
      show (fun j ↦ W j x) = fun j ↦ ∑ k, c j k x • F k x from funext hWx,
      eval_update_sum_smul (K x) (fun j k ↦ c j k x) (fun k ↦ F k x) i
        (fun k ↦ mvfderiv I (c i k) x u) (fun k ↦ F k x),
      eval_update_sum_smul (K x) (fun j k ↦ c j k x) (fun k ↦ F k x) i
        (fun k ↦ c i k x) (fun k ↦ cov (F k) x u)]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun α _ ↦ ?_)
      (Finset.sum_congr rfl fun α _ ↦ ?_)
    · rw [Function.update_eq_self]
    · rw [Finset.mul_prod_erase Finset.univ (fun j ↦ c j (α j) x) (Finset.mem_univ i)]
  simp only [covDerivAux]
  rw [hderiv_K]
  simp_rw [hsplit_cov, mul_sub]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun (i : Fin m) (α : Fin m → Fin d) ↦ mvfderiv I (c i (α i)) x u *
        (∏ j ∈ Finset.univ.erase i, c j (α j) x) * K x (fun j ↦ F (α j) x)),
    Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun (i : Fin m) (α : Fin m → Fin d) ↦ (∏ j, c j (α j) x) *
        K x (Function.update (fun j ↦ F (α j) x) i (cov (F (α i)) x u)))]
  simp_rw [Finset.sum_mul, ← Finset.mul_sum]
  abel

omit [T2Space M] in
private lemma covDerivAux_eq_frame {m : ℕ}
    (cov : CovariantDerivative I E (fun y : M ↦ TangentSpace I y))
    (K : SmoothSymTensorField I M m) (x : M) (u : TangentSpace I x)
    (e : Trivialization E (π E (TangentSpace I : M → Type _))) [MemTrivializationAtlas e]
    (b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E) (hx : x ∈ e.baseSet)
    {F : Fin (Module.finrank ℝ E) → Π y : M, TangentSpace I y}
    (hF : ∀ k, CMDiff ∞ (T% (F k)))
    (hFeq : ∀ k, ∀ᶠ y in 𝓝 x, F k y = e.localFrame b k y)
    {W : Fin m → Π y : M, TangentSpace I y} (hW : ∀ i, MDiffAt (T% (W i)) x) :
    covDerivAux cov K x u W =
      ∑ α : Fin m → Fin (Module.finrank ℝ E),
        (∏ i : Fin m, e.localFrameCoeff I b (α i) x (W i x)) *
          covDerivAux cov K x u (fun i ↦ F (α i)) :=
  covDerivAux_eq_sum_of_expansion cov K x u hF hW
    (fun i k y ↦ e.localFrameCoeff I b k y (W i y))
    (fun i k ↦ mdifferentiableAt_localFrameCoeff b hx (hW i) k)
    (fun i ↦ eventuallyEq_sum_localFrameCoeff_sym e b hx hFeq (W i))

omit [FiniteDimensional ℝ E] [T2Space M] in
private lemma prod_update_frameCoeff {m : ℕ} [DecidableEq (Fin m)]
    (e : Trivialization E (π E (TangentSpace I : M → Type _))) [MemTrivializationAtlas e]
    (b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E) (x : M)
    (v : Fin m → TangentSpace I x) (i : Fin m) (w : TangentSpace I x)
    (α : Fin m → Fin (Module.finrank ℝ E)) :
    (∏ j : Fin m, e.localFrameCoeff I b (α j) x (Function.update v i w j)) =
      e.localFrameCoeff I b (α i) x w *
        ∏ j ∈ Finset.univ.erase i, e.localFrameCoeff I b (α j) x (v j) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- The **covariant derivative** `(∇_u K)` of a smooth symmetric `(0, m)` tensor field `K` at
`x : M` in direction `u : T_x M`, as a continuous multilinear `m`-form on `T_x M`. -/
def covDeriv {m : ℕ} (cov : CovariantDerivative I E (fun y : M ↦ TangentSpace I y))
    (K : SmoothSymTensorField I M m) (x : M) (u : TangentSpace I x) :
    ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ TangentSpace I x) ℝ :=
  let M_map : (Fin m → TangentSpace I x) →ₘₗ[ℝ] ℝ :=
    { toFun := fun v ↦ covDerivAux cov K x u (fun i ↦ FiberBundle.extend E (v i))
      map_update_add' := fun v i a b ↦ by
        let e := trivializationAt E (TangentSpace I : M → Type _) x
        let b_bas := Module.finBasis ℝ E
        have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
        obtain ⟨F, hF, hFeq⟩ := e.exists_contMDiff_eventuallyEq_localFrame (I := I) b_bas hx
        have h_eq (w : TangentSpace I x) := covDerivAux_eq_frame cov K x u e b_bas hx hF hFeq
          (W := fun j ↦ FiberBundle.extend E (Function.update v i w j))
          (fun _ ↦ mdifferentiableAt_extend I E _)
        simp only [extend_apply_self] at h_eq
        rw [h_eq (a + b), h_eq a, h_eq b, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [prod_update_frameCoeff e b_bas x v i (a + b) α,
          prod_update_frameCoeff e b_bas x v i a α,
          prod_update_frameCoeff e b_bas x v i b α, map_add]
        ring
      map_update_smul' := fun v i r a ↦ by
        let e := trivializationAt E (TangentSpace I : M → Type _) x
        let b_bas := Module.finBasis ℝ E
        have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
        obtain ⟨F, hF, hFeq⟩ := e.exists_contMDiff_eventuallyEq_localFrame (I := I) b_bas hx
        have h_eq (w : TangentSpace I x) := covDerivAux_eq_frame cov K x u e b_bas hx hF hFeq
          (W := fun j ↦ FiberBundle.extend E (Function.update v i w j))
          (fun _ ↦ mdifferentiableAt_extend I E _)
        simp only [extend_apply_self] at h_eq
        rw [h_eq (r • a), h_eq a, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [prod_update_frameCoeff e b_bas x v i (r • a) α,
          prod_update_frameCoeff e b_bas x v i a α, map_smul, smul_eq_mul]
        ring }
  { M_map with cont := M_map.continuous_of_finiteDimensional }

/-- **Tensorial evaluation formula for `covDeriv`**: for any `m`-tuple of vector fields `W i`
differentiable at `x`, `(∇_u K)(W_0(x), ..., W_{m-1}(x))` equals
`u(K(W_0, ..., W_{m-1})) - ∑ i, K_x(..., ∇_u W_i, ...)`. -/
theorem covDeriv_apply {m : ℕ}
    (cov : CovariantDerivative I E (fun y : M ↦ TangentSpace I y))
    (K : SmoothSymTensorField I M m) (x : M) (u : TangentSpace I x)
    {W : Fin m → Π y : M, TangentSpace I y} (hW : ∀ i, MDiffAt (T% (W i)) x) :
    covDeriv cov K x u (fun i ↦ W i x) =
      mvfderiv I (fun y ↦ K y (fun i ↦ W i y)) x u -
        ∑ i : Fin m, K x (Function.update (fun j ↦ W j x) i (cov (W i) x u)) := by
  classical
  let e := trivializationAt E (TangentSpace I : M → Type _) x
  let b := Module.finBasis ℝ E
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  obtain ⟨F, hF, hFeq⟩ := e.exists_contMDiff_eventuallyEq_localFrame (I := I) b hx
  have h1 := covDerivAux_eq_frame cov K x u e b hx hF hFeq
    (W := fun i ↦ FiberBundle.extend E (W i x)) (fun _ ↦ mdifferentiableAt_extend I E _)
  have h2 := covDerivAux_eq_frame cov K x u e b hx hF hFeq hW
  simp only [extend_apply_self] at h1
  change covDerivAux cov K x u (fun i ↦ FiberBundle.extend E (W i x)) = covDerivAux cov K x u W
  rw [h1, h2]

/-- Local-frame expansion of `covDeriv cov K x u v` around `x ∈ e.baseSet`. -/
theorem covDeriv_eq_sum_localFrameCoeff {m : ℕ}
    (cov : CovariantDerivative I E (fun y : M ↦ TangentSpace I y))
    (K : SmoothSymTensorField I M m) (x : M) (u : TangentSpace I x)
    (e : Trivialization E (π E (TangentSpace I : M → Type _))) [MemTrivializationAtlas e]
    (b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E) (hx : x ∈ e.baseSet)
    {F : Fin (Module.finrank ℝ E) → Π y : M, TangentSpace I y}
    (hF : ∀ k, CMDiff ∞ (T% (F k)))
    (hFeq : ∀ k, ∀ᶠ y in 𝓝 x, F k y = e.localFrame b k y)
    (v : Fin m → TangentSpace I x) :
    covDeriv cov K x u v =
      ∑ α : Fin m → Fin (Module.finrank ℝ E),
        (∏ i : Fin m, e.localFrameCoeff I b (α i) x (v i)) *
          (mvfderiv I (fun y ↦ K y (fun i ↦ F (α i) y)) x u -
            ∑ i : Fin m, K x (Function.update (fun j ↦ F (α j) x) i (cov (F (α i)) x u))) := by
  have h := covDerivAux_eq_frame cov K x u e b hx hF hFeq
    (W := fun i ↦ FiberBundle.extend E (v i)) (fun _ ↦ mdifferentiableAt_extend I E _)
  change covDerivAux cov K x u (fun i ↦ FiberBundle.extend E (v i)) = _
  rw [h]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  simp only [extend_apply_self, covDerivAux]

/-- Symmetry of `covDeriv cov K x u` in its `m` tensor slots. -/
theorem covDeriv_symm {m : ℕ}
    (cov : CovariantDerivative I E (fun y : M ↦ TangentSpace I y))
    (K : SmoothSymTensorField I M m) (x : M) (u : TangentSpace I x)
    (σ : Equiv.Perm (Fin m)) (v : Fin m → TangentSpace I x) :
    covDeriv cov K x u (v ∘ σ) = covDeriv cov K x u v := by
  let W (i : Fin m) := FiberBundle.extend E (v i)
  have hW (i : Fin m) : MDiffAt (T% (W i)) x := mdifferentiableAt_extend I E (v i)
  have h1 := covDeriv_apply cov K x u (W := fun i ↦ W (σ i)) (fun i ↦ hW (σ i))
  have h2 := covDeriv_apply cov K x u hW
  simp only [W, extend_apply_self] at h1 h2
  have hfun : (fun y ↦ K y (fun i ↦ W (σ i) y)) = fun y ↦ K y (fun i ↦ W i y) :=
    funext fun y ↦ K.symm y σ (fun i ↦ W i y)
  have hupd (i : Fin m) :
      Function.update (fun j ↦ v (σ j)) i (cov (W (σ i)) x u) =
        (Function.update v (σ i) (cov (W (σ i)) x u)) ∘ σ := by
    ext j; by_cases hj : j = i
    · subst hj; simp
    · simp [Function.update_of_ne hj, Function.update_of_ne (σ.injective.ne hj)]
  change covDeriv cov K x u (fun i ↦ v (σ i)) = covDeriv cov K x u v
  rw [h1, h2, hfun]
  congr 1
  have hsum : (∑ i : Fin m, K x (Function.update (fun j ↦ v (σ j)) i (cov (W (σ i)) x u))) =
      ∑ i : Fin m, K x (Function.update v (σ i) (cov (W (σ i)) x u)) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [hupd i, K.symm x σ]
  rw [hsum]
  exact Equiv.sum_comp σ fun i ↦ K x (Function.update v i (cov (W i) x u))

/-- Additivity of `covDeriv` in the direction vector `u`. -/
theorem covDeriv_add_dir {m : ℕ}
    (cov : CovariantDerivative I E (fun y : M ↦ TangentSpace I y))
    (K : SmoothSymTensorField I M m) (x : M) (u₁ u₂ : TangentSpace I x) :
    covDeriv cov K x (u₁ + u₂) = covDeriv cov K x u₁ + covDeriv cov K x u₂ := by
  ext v
  let W (i : Fin m) := FiberBundle.extend E (v i)
  have hW (i : Fin m) : MDiffAt (T% (W i)) x := mdifferentiableAt_extend I E (v i)
  have h := covDeriv_apply cov K x (u₁ + u₂) hW
  have h₁ := covDeriv_apply cov K x u₁ hW
  have h₂ := covDeriv_apply cov K x u₂ hW
  simp only [W, extend_apply_self] at h h₁ h₂
  rw [_root_.add_apply, h, h₁, h₂, map_add]
  have hsum : (∑ i : Fin m, K x (Function.update v i (cov (W i) x (u₁ + u₂)))) =
      (∑ i : Fin m, K x (Function.update v i (cov (W i) x u₁))) +
        ∑ i : Fin m, K x (Function.update v i (cov (W i) x u₂)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_add, (K x).map_update_add]
  rw [hsum]; ring

/-- Scalar homogeneity of `covDeriv` in the direction vector `u`. -/
theorem covDeriv_smul_dir {m : ℕ}
    (cov : CovariantDerivative I E (fun y : M ↦ TangentSpace I y))
    (K : SmoothSymTensorField I M m) (x : M) (c : ℝ) (u : TangentSpace I x) :
    covDeriv cov K x (c • u) = c • covDeriv cov K x u := by
  ext v
  let W (i : Fin m) := FiberBundle.extend E (v i)
  have hW (i : Fin m) : MDiffAt (T% (W i)) x := mdifferentiableAt_extend I E (v i)
  have h := covDeriv_apply cov K x (c • u) hW
  have h₁ := covDeriv_apply cov K x u hW
  simp only [W, extend_apply_self] at h h₁
  rw [_root_.smul_apply, smul_eq_mul, h, h₁, map_smul, smul_eq_mul]
  have hsm : (∑ i : Fin m, K x (Function.update v i (cov (W i) x (c • u)))) =
      c * ∑ i : Fin m, K x (Function.update v i (cov (W i) x u)) := by
    simp_rw [map_smul, (K x).map_update_smul, smul_eq_mul, ← Finset.mul_sum]
  rw [hsm]; ring

/-- Vanishing of `covDeriv` in direction `0`. -/
@[simp]
theorem covDeriv_zero_dir {m : ℕ}
    (cov : CovariantDerivative I E (fun y : M ↦ TangentSpace I y))
    (K : SmoothSymTensorField I M m) (x : M) : covDeriv cov K x 0 = 0 := by
  simpa using covDeriv_smul_dir cov K x 0 0

/-- Covariant derivative of the zero tensor field vanishes. -/
@[simp]
theorem covDeriv_zero {m : ℕ}
    (cov : CovariantDerivative I E (fun y : M ↦ TangentSpace I y))
    (x : M) (u : TangentSpace I x) :
    covDeriv cov (0 : SmoothSymTensorField I M m) x u = 0 := by
  ext v
  have he := covDeriv_apply cov (0 : SmoothSymTensorField I M m) x u
    (W := fun i ↦ FiberBundle.extend E (v i)) (fun _ ↦ mdifferentiableAt_extend I E _)
  simp only [extend_apply_self, SmoothSymTensorField.zero_apply, _root_.zero_apply,
    mvfderiv_const, Finset.sum_const_zero, sub_zero] at he
  exact he

/-- Additivity of `covDeriv` in the tensor field. -/
theorem covDeriv_add {m : ℕ}
    (cov : CovariantDerivative I E (fun y : M ↦ TangentSpace I y))
    (K₁ K₂ : SmoothSymTensorField I M m) (x : M) (u : TangentSpace I x) :
    covDeriv cov (K₁ + K₂) x u = covDeriv cov K₁ x u + covDeriv cov K₂ x u := by
  ext v
  let W (i : Fin m) := FiberBundle.extend E (v i)
  have hW (i : Fin m) : MDiffAt (T% (W i)) x := mdifferentiableAt_extend I E (v i)
  have h := covDeriv_apply cov (K₁ + K₂) x u hW
  have h₁ := covDeriv_apply cov K₁ x u hW
  have h₂ := covDeriv_apply cov K₂ x u hW
  simp only [W, extend_apply_self] at h h₁ h₂
  rw [_root_.add_apply, h, h₁, h₂]
  simp only [SmoothSymTensorField.add_apply, _root_.add_apply]
  rw [mvfderiv_fun_add (K₁.mdifferentiableAt_eval hW) (K₂.mdifferentiableAt_eval hW),
    _root_.add_apply, Finset.sum_add_distrib]
  ring

/-- Negation compatibility of `covDeriv`. -/
theorem covDeriv_neg {m : ℕ}
    (cov : CovariantDerivative I E (fun y : M ↦ TangentSpace I y))
    (K : SmoothSymTensorField I M m) (x : M) (u : TangentSpace I x) :
    covDeriv cov (-K) x u = -covDeriv cov K x u := by
  have h := covDeriv_add cov K (-K) x u
  rw [add_neg_cancel, covDeriv_zero] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

/-- Subtraction compatibility of `covDeriv`. -/
theorem covDeriv_sub {m : ℕ}
    (cov : CovariantDerivative I E (fun y : M ↦ TangentSpace I y))
    (K₁ K₂ : SmoothSymTensorField I M m) (x : M) (u : TangentSpace I x) :
    covDeriv cov (K₁ - K₂) x u = covDeriv cov K₁ x u - covDeriv cov K₂ x u := by
  rw [sub_eq_add_neg, covDeriv_add, covDeriv_neg, sub_eq_add_neg]

/-- Real scalar linearity of `covDeriv` in the tensor field. -/
theorem covDeriv_smul {m : ℕ}
    (cov : CovariantDerivative I E (fun y : M ↦ TangentSpace I y))
    (c : ℝ) (K : SmoothSymTensorField I M m) (x : M) (u : TangentSpace I x) :
    covDeriv cov (c • K) x u = c • covDeriv cov K x u := by
  ext v
  let W (i : Fin m) := FiberBundle.extend E (v i)
  have hW (i : Fin m) : MDiffAt (T% (W i)) x := mdifferentiableAt_extend I E (v i)
  have h := covDeriv_apply cov (c • K) x u hW
  have h₁ := covDeriv_apply cov K x u hW
  simp only [W, extend_apply_self] at h h₁
  rw [_root_.smul_apply, smul_eq_mul, h, h₁]
  have hsm : (fun y ↦ (c • K) y (fun i ↦ W i y)) = c • fun y ↦ K y (fun i ↦ W i y) :=
    funext fun y ↦ by simp [SmoothSymTensorField.smul_apply]
  have hsum : (∑ i : Fin m, (c • K) x (Function.update v i (cov (W i) x u))) =
      c * ∑ i : Fin m, K x (Function.update v i (cov (W i) x u)) := by
    simp only [SmoothSymTensorField.smul_apply, _root_.smul_apply, smul_eq_mul]
    rw [← Finset.mul_sum]
  rw [hsm, TauCeti.mvfderiv_const_smul_field, _root_.smul_apply, smul_eq_mul, hsum]
  ring

/-- Covariant derivative of a constant scalar field (`ofScalar c`) vanishes. -/
@[simp]
theorem covDeriv_ofScalar {cov : CovariantDerivative I E (fun y : M ↦ TangentSpace I y)}
    (c : ℝ) (x : M) (u : TangentSpace I x) :
    covDeriv cov (SmoothSymTensorField.ofScalar (I := I) (M := M) c) x u = 0 := by
  ext v
  have hv : v = fun i ↦ (FiberBundle.extend E (v i)) x := funext fun i ↦ i.elim0
  rw [hv, covDeriv_apply cov (SmoothSymTensorField.ofScalar (I := I) (M := M) c) x u
    (W := fun i ↦ FiberBundle.extend E (v i)) (fun i ↦ i.elim0)]
  simp only [SmoothSymTensorField.ofScalar_apply, mvfderiv_const, _root_.zero_apply,
    Finset.univ_eq_empty, Finset.sum_empty]
  ring

omit [FiniteDimensional ℝ E] [T2Space M] in
private lemma sum_symMul_update {m₁ m₂ : ℕ} (K₁ : SmoothSymTensorField I M m₁)
    (K₂ : SmoothSymTensorField I M m₂) (x : M) (u w : TangentSpace I x) :
    ∑ k : Fin (m₁ + m₂), (K₁.symMul K₂) x (Function.update (fun _ ↦ u) k w) =
      (∑ i : Fin m₁, K₁ x (Function.update (fun _ ↦ u) i w)) * K₂ x (fun _ ↦ u) +
        K₁ x (fun _ ↦ u) * (∑ j : Fin m₂, K₂ x (Function.update (fun _ ↦ u) j w)) := by
  simp_rw [SmoothSymTensorField.symMul_apply]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hperm (σ : Equiv.Perm (Fin (m₁ + m₂))) :
      (∑ k : Fin (m₁ + m₂),
        K₁ x (fun i ↦ Function.update (fun _ ↦ u) k w (σ (Fin.castAdd m₂ i))) *
          K₂ x (fun j ↦ Function.update (fun _ ↦ u) k w (σ (Fin.natAdd m₁ j)))) =
      (∑ i : Fin m₁, K₁ x (Function.update (fun _ ↦ u) i w)) * K₂ x (fun _ ↦ u) +
        K₁ x (fun _ ↦ u) * (∑ j : Fin m₂, K₂ x (Function.update (fun _ ↦ u) j w)) := by
    rw [← Equiv.sum_comp σ (fun k ↦
      K₁ x (fun i ↦ Function.update (fun _ ↦ u) k w (σ (Fin.castAdd m₂ i))) *
        K₂ x (fun j ↦ Function.update (fun _ ↦ u) k w (σ (Fin.natAdd m₁ j)))),
      Fin.sum_univ_add]
    congr 1
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i₀ _ ↦ ?_
      have h1 : (fun i ↦ Function.update (fun _ ↦ u) (σ (Fin.castAdd m₂ i₀)) w
          (σ (Fin.castAdd m₂ i))) = Function.update (fun _ ↦ u) i₀ w := by
        ext i; by_cases hi : i = i₀
        · subst hi; simp
        · simp [Function.update_of_ne hi,
            Function.update_of_ne (σ.injective.ne fun h ↦ hi (Fin.castAdd_injective m₁ m₂ h))]
      have h2 : (fun j ↦ Function.update (fun _ ↦ u) (σ (Fin.castAdd m₂ i₀)) w
          (σ (Fin.natAdd m₁ j))) = fun _ ↦ u := funext fun j ↦ by
        simp [Function.update_of_ne (σ.injective.ne
          (SmoothSymTensorField.castAdd_ne_natAdd i₀ j).symm)]
      rw [h1, h2]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j₀ _ ↦ ?_
      have h1 : (fun i ↦ Function.update (fun _ ↦ u) (σ (Fin.natAdd m₁ j₀)) w
          (σ (Fin.castAdd m₂ i))) = fun _ ↦ u := funext fun i ↦ by
        simp [Function.update_of_ne (σ.injective.ne
          (SmoothSymTensorField.castAdd_ne_natAdd i j₀))]
      have h2 : (fun j ↦ Function.update (fun _ ↦ u) (σ (Fin.natAdd m₁ j₀)) w
          (σ (Fin.natAdd m₁ j))) = Function.update (fun _ ↦ u) j₀ w := by
        ext j; by_cases hj : j = j₀
        · subst hj; simp
        · simp [Function.update_of_ne hj,
            Function.update_of_ne (σ.injective.ne fun h ↦ hj (Fin.natAdd_injective m₂ m₁ h))]
      rw [h1, h2]
  simp_rw [hperm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    one_div, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m₁ + m₂)))]

/-- **Diagonal product rule for `covDeriv`** on symmetrized tensor products. -/
theorem covDeriv_symMul_diag {m₁ m₂ : ℕ}
    (cov : CovariantDerivative I E (fun y : M ↦ TangentSpace I y))
    (K₁ : SmoothSymTensorField I M m₁) (K₂ : SmoothSymTensorField I M m₂)
    (x : M) (u : TangentSpace I x) :
    covDeriv cov (K₁.symMul K₂) x u (fun _ ↦ u) =
      covDeriv cov K₁ x u (fun _ ↦ u) * K₂ x (fun _ ↦ u) +
        K₁ x (fun _ ↦ u) * covDeriv cov K₂ x u (fun _ ↦ u) := by
  let W := FiberBundle.extend E u
  have hW : MDiffAt (T% W) x := mdifferentiableAt_extend I E u
  have he1 := covDeriv_apply cov (K₁.symMul K₂) x u (W := fun _ ↦ W) (fun _ ↦ hW)
  have he2 := covDeriv_apply cov K₁ x u (W := fun _ ↦ W) (fun _ ↦ hW)
  have he3 := covDeriv_apply cov K₂ x u (W := fun _ ↦ W) (fun _ ↦ hW)
  simp only [W, extend_apply_self] at he1 he2 he3
  rw [he1, he2, he3]
  have hdiag : (fun y ↦ (K₁.symMul K₂) y (fun _ ↦ W y)) =
      fun y ↦ K₁ y (fun _ ↦ W y) * K₂ y (fun _ ↦ W y) :=
    funext fun y ↦ K₁.symMul_apply_diag K₂ y (W y)
  have h1 := K₁.mdifferentiableAt_eval (W := fun _ ↦ W) (fun _ ↦ hW)
  have h2 := K₂.mdifferentiableAt_eval (W := fun _ ↦ W) (fun _ ↦ hW)
  rw [hdiag, mvfderiv_fun_mul h1 h2]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, W, extend_apply_self,
    sum_symMul_update]
  ring

/-- Evaluation of `covDeriv` on `ofVectorField g V hV` for a `g`-compatible connection `cov`. -/
theorem covDeriv_ofVectorField_apply
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun y : M ↦ TangentSpace I y)}
    (hcov : g.IsMetricCompatible cov) {V : Π y : M, TangentSpace I y}
    (hV : CMDiff ∞ (T% V)) (x : M) (u : TangentSpace I x) (v : Fin 1 → TangentSpace I x) :
    covDeriv cov (SmoothSymTensorField.ofVectorField g V hV) x u v = g x (cov V x u) (v 0) := by
  let W := FiberBundle.extend E (v 0)
  have hW : MDiffAt (T% W) x := mdifferentiableAt_extend I E (v 0)
  have hfun : (fun (_ : Fin 1) ↦ v 0) = v := by ext i; fin_cases i; rfl
  have heval := covDeriv_apply cov (SmoothSymTensorField.ofVectorField g V hV) x u
    (W := fun _ ↦ W) (fun _ ↦ hW)
  simp only [W, extend_apply_self, hfun, SmoothSymTensorField.ofVectorField_apply,
    Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at heval
  rw [heval, hcov.mvfderiv_eq (hV.mdifferentiableAt (by simp)) hW u]
  simp only [W, extend_apply_self, Function.update_self]
  ring

/-- Diagonal evaluation of `covDeriv` on `ofVectorField g V hV`. -/
theorem covDeriv_ofVectorField_diag
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {V : Π y : M, TangentSpace I y} (hV : CMDiff ∞ (T% V))
    (x : M) (u : TangentSpace I x) :
    covDeriv g.leviCivitaConnection (SmoothSymTensorField.ofVectorField g V hV) x u (fun _ ↦ u) =
      g x (g.leviCivitaConnection V x u) u :=
  covDeriv_ofVectorField_apply g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
    hV x u (fun _ ↦ u)

/-- Bridge between `covDeriv` on `ofSymBilin B` and `CovariantDerivative.derivBilinearTensor B`. -/
theorem covDeriv_ofSymBilin_eq_derivBilinearTensor
    (cov : CovariantDerivative I E (fun y : M ↦ TangentSpace I y))
    (B : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (hsym : ∀ x u v, B x u v = B x v u)
    (hB : ∀ X Y : Π y : M, TangentSpace I y, CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) →
      ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ B y (X y) (Y y)))
    (x : M) (u : TangentSpace I x) (v : Fin 2 → TangentSpace I x) :
    covDeriv cov (SmoothSymTensorField.ofSymBilin B hsym hB) x u v =
      cov.derivBilinearTensor B x (v 0) (v 1) u := by
  let K := SmoothSymTensorField.ofSymBilin B hsym hB
  have hb : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ B y (σ y) (τ y)) x := fun σ τ hσ hτ ↦ by
    have hW := K.mdifferentiableAt_eval (W := ![σ, τ]) (fun i ↦ by fin_cases i <;> assumption)
    simpa [K] using hW
  let W : Fin 2 → Π y : M, TangentSpace I y := fun i ↦ FiberBundle.extend E (v i)
  have hW (i : Fin 2) : MDiffAt (T% (W i)) x := mdifferentiableAt_extend I E (v i)
  have hev := covDeriv_apply cov K x u hW
  simp only [W, extend_apply_self, K, SmoothSymTensorField.ofSymBilin_apply,
    Fin.sum_univ_two] at hev
  simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
    Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)] at hev
  rw [hev, cov.derivBilinearTensor_apply_eq_extend hb (v 0) (v 1) u]
  have hfun : (fun y ↦ B y (FiberBundle.extend E (v 0) y) (FiberBundle.extend E (v 1) y)) =
      fun y ↦ B y (W 0 y) (W 1 y) := rfl
  simp only [W, hfun]
  ring

end CovDeriv

end PseudoRiemannian

end

module

public import PaperLib.Geometry.Manifold.CartanCalculus
public import Mathlib.LinearAlgebra.Determinant
public import TauCeti.Geometry.Manifold.VectorBundle.Hom

import Mathlib.Geometry.Manifold.VectorBundle.Tensoriality
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Topology.VectorBundle.Coordinates

/-!
# Smooth Algebra, Invariants, and Lie Derivative of Tangent-Bundle Endomorphisms

On a `C^∞` real manifold `M` modeled on a normed real vector space `E`, smooth sections
`Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯` of the tangent
endomorphism bundle `End(TM)` form a `C^∞⟮I, M; ℝ⟯`-linear associative algebra acting on smooth
vector fields, equipped in finite dimension with smooth trace, smooth determinant, and a smooth Lie
derivative along vector fields:

1. **Endomorphism algebra, action on vector fields, and rank-one tensors**: the smooth identity
   section `ContMDiffSection.clmId`, compositional powers `ContMDiffSection.clmPow`, evaluation
   `ContMDiffSection.applyVectorField` on smooth vector fields, section extensionality
   `ContMDiffSection.ext_applyVectorField` on Hausdorff finite-dimensional manifolds, and the
   smooth rank-one endomorphism `ContMDiffSection.rankOneTangentEnd` realizing `X ⊗ α`.
2. **Smooth trace and determinant**: for `[FiniteDimensional ℝ E]`, the smooth trace
   `ContMDiffSection.tangentEndTrace` (including `tr(X ⊗ α) = α(X)`) and smooth determinant
   `ContMDiffSection.tangentEndDet` (multiplicative under `clmComp`).
3. **Smooth Lie derivative and trace commutation**: for `[FiniteDimensional ℝ E]`, the smooth
   section `ContMDiffSection.lieDerivTangentEnd` characterized on smooth vector fields by
   `(L_X N)(Y) = [X, N Y] - N [X, Y]`, its `C^∞⟮I, M; ℝ⟯`-Leibniz and composition-derivation laws,
   invariance of powers `N^k` when `L_X N = 0`, and commutation with trace
   `X(tr N) = tr(L_X N)` (`ContMDiffSection.vectorFieldDerivation_tangentEndTrace`).

## Main declarations

- `ContMDiffSection.clmId`, `ContMDiffSection.clmPow`, `ContMDiffSection.toLinearMap_clmPow_apply`.
- `ContMDiffSection.applyVectorField`, `ContMDiffSection.ext_applyVectorField`,
  `ContMDiffSection.rankOneTangentEnd`, `ContMDiffSection.applyVectorField_rankOneTangentEnd`.
- `ContMDiffSection.tangentEndTrace`, `ContMDiffSection.tangentEndTrace_rankOneTangentEnd`,
  `ContMDiffSection.tangentEndDet`, `ContMDiffSection.tangentEndDet_clmComp`.
- `ContMDiffSection.lieDerivTangentEnd`, `ContMDiffSection.applyVectorField_lieDerivTangentEnd`,
  `ContMDiffSection.lieDerivTangentEnd_smul_contMDiffMap`,
  `ContMDiffSection.lieDerivTangentEnd_clmComp`,
  `ContMDiffSection.lieDerivTangentEnd_clmPow_eq_zero`,
  `ContMDiffSection.vectorFieldDerivation_tangentEndTrace`,
  `ContMDiffSection.vectorFieldDerivation_tangentEndTrace_clmPow_eq_zero`.
-/

public section

open Bundle FiberBundle Filter Manifold VectorField TauCeti
open scoped ContDiff Manifold Topology

namespace ContMDiffSection

/-! ### Endomorphism algebra, action on vector fields, and rank-one endomorphisms -/

section Algebra

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Smooth identity section `x ↦ id_{T_x M}` of the tangent endomorphism bundle `End(TM)`. -/
noncomputable def clmId :
    Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯ :=
  ⟨fun x ↦ ContinuousLinearMap.id ℝ (TangentSpace I x),
    TauCeti.contMDiff_hom_bundle_of_inCoordinates_eq_const fun _ _ hx _ ↦
      ContinuousLinearMap.inCoordinates_id hx⟩

/-- Pointwise evaluation of `clmId` is the continuous linear identity on `TangentSpace I x`. -/
@[simp, grind =] theorem clmId_apply (x : M) :
    (clmId : Cₛ^∞⟮I; E →L[ℝ] E, fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y⟯) x =
      ContinuousLinearMap.id ℝ (TangentSpace I x) := by rfl

/-- Right identity law for composition of smooth tangent endomorphisms. -/
@[simp, grind =] theorem clmComp_clmId
    (N : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯) :
    N.clmComp clmId = N :=
  ext fun x ↦ by rw [clmComp_apply, clmId_apply, ContinuousLinearMap.comp_id]

/-- Left identity law for composition of smooth tangent endomorphisms. -/
@[simp, grind =] theorem clmId_clmComp
    (N : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯) :
    clmId.clmComp N = N :=
  ext fun x ↦ by rw [clmComp_apply, clmId_apply, ContinuousLinearMap.id_comp]

/-- Associativity of fiberwise composition on smooth tangent endomorphisms. -/
theorem clmComp_assoc
    (N₁ N₂ N₃ : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯) :
    (N₁.clmComp N₂).clmComp N₃ = N₁.clmComp (N₂.clmComp N₃) :=
  ext fun x ↦ by
    rw [clmComp_apply, clmComp_apply, clmComp_apply, clmComp_apply, ContinuousLinearMap.comp_assoc]

/-- Left zero law for composition of smooth tangent endomorphisms. -/
@[simp, grind =] theorem zero_clmComp
    (N : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯) :
    (0 : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯).clmComp N = 0 :=
  ext fun x ↦ by simp

/-- Right zero law for composition of smooth tangent endomorphisms. -/
@[simp, grind =] theorem clmComp_zero
    (N : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯) :
    N.clmComp
      (0 : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯) = 0 :=
  ext fun x ↦ by simp

/-- Iterated compositional power `N^k` of a smooth tangent-bundle endomorphism (`0 ↦ clmId`,
`k + 1 ↦ N ∘ N^k`). -/
noncomputable def clmPow
    (N : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯) :
    ℕ → Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯
  | 0 => clmId
  | k + 1 => N.clmComp (clmPow N k)

/-- Zeroth compositional power of a smooth tangent endomorphism is `clmId`. -/
@[simp, grind =] theorem clmPow_zero
    (N : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯) :
    N.clmPow 0 = clmId := by rfl

/-- Successor step `N^(k + 1) = N ∘ N^k` for compositional powers of a tangent endomorphism. -/
@[simp, grind =] theorem clmPow_succ
    (N : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯) (k : ℕ) :
    N.clmPow (k + 1) = N.clmComp (N.clmPow k) := by rfl

/-- First compositional power of a smooth tangent endomorphism equals itself. -/
theorem clmPow_one
    (N : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯) :
    N.clmPow 1 = N := by simp

/-- Pointwise underlying linear map of `N.clmPow k` is the `k`-th power in `Module.End`. -/
@[simp, grind =] theorem toLinearMap_clmPow_apply
    (N : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯)
    (k : ℕ) (x : M) :
    (N.clmPow k x).toLinearMap = (N x).toLinearMap ^ k := by
  induction k with
  | zero =>
    rw [clmPow_zero, clmId_apply, pow_zero]
    rfl
  | succ k ih =>
    rw [clmPow_succ, clmComp_apply]
    change (N x).toLinearMap.comp (N.clmPow k x).toLinearMap = _
    rw [ih, pow_succ', Module.End.mul_eq_comp]

/-- Smooth evaluation `x ↦ N x (Y x)` of a smooth tangent endomorphism `N` on a smooth vector
field `Y`. -/
noncomputable def applyVectorField
    (N : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯)
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
  ⟨fun x ↦ N x (Y x), N.contMDiff.clm_bundle_apply Y.contMDiff⟩

/-- Pointwise formula `N.applyVectorField Y x = N x (Y x)`. -/
@[simp, grind =] theorem applyVectorField_apply
    (N : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯)
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    N.applyVectorField Y x = N x (Y x) := by rfl

/-- Applying the zero tangent endomorphism to any vector field yields `0`. -/
@[simp, grind =] theorem applyVectorField_zero_left
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    (0 : Cₛ^∞⟮I; E →L[ℝ] E,
      fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯).applyVectorField Y = 0 :=
  ext fun x ↦ by simp

/-- Applying any tangent endomorphism to the zero vector field yields `0`. -/
@[simp, grind =] theorem applyVectorField_zero_right
    (N : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯) :
    N.applyVectorField 0 = 0 := ext fun x ↦ by simp

/-- Additivity of `applyVectorField` in the endomorphism argument. -/
@[simp, grind =] theorem applyVectorField_add_left
    (N₁ N₂ : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯)
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    (N₁ + N₂).applyVectorField Y = N₁.applyVectorField Y + N₂.applyVectorField Y :=
  ext fun x ↦ by simp

/-- Additivity of `applyVectorField` in the vector-field argument. -/
@[simp, grind =] theorem applyVectorField_add_right
    (N : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯)
    (Y₁ Y₂ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    N.applyVectorField (Y₁ + Y₂) = N.applyVectorField Y₁ + N.applyVectorField Y₂ :=
  ext fun x ↦ by simp

/-- Negation law for `applyVectorField` in the endomorphism argument. -/
@[simp, grind =] theorem applyVectorField_neg_left
    (N : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯)
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    (-N).applyVectorField Y = -N.applyVectorField Y := ext fun x ↦ by simp

/-- Negation law for `applyVectorField` in the vector-field argument. -/
@[simp, grind =] theorem applyVectorField_neg_right
    (N : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯)
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    N.applyVectorField (-Y) = -N.applyVectorField Y := ext fun x ↦ by simp

/-- Subtraction law for `applyVectorField` in the endomorphism argument. -/
@[simp, grind =] theorem applyVectorField_sub_left
    (N₁ N₂ : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯)
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    (N₁ - N₂).applyVectorField Y = N₁.applyVectorField Y - N₂.applyVectorField Y :=
  ext fun x ↦ by simp

/-- Subtraction law for `applyVectorField` in the vector-field argument. -/
@[simp, grind =] theorem applyVectorField_sub_right
    (N : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯)
    (Y₁ Y₂ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    N.applyVectorField (Y₁ - Y₂) = N.applyVectorField Y₁ - N.applyVectorField Y₂ :=
  ext fun x ↦ by simp

/-- Real scalar homogeneity of `applyVectorField` in the endomorphism argument. -/
@[simp, grind =] theorem applyVectorField_smul_left (c : ℝ)
    (N : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯)
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    (c • N).applyVectorField Y = c • N.applyVectorField Y := ext fun x ↦ by simp

/-- Real scalar homogeneity of `applyVectorField` in the vector-field argument. -/
@[simp, grind =] theorem applyVectorField_smul_right (c : ℝ)
    (N : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯)
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    N.applyVectorField (c • Y) = c • N.applyVectorField Y := ext fun x ↦ by simp

/-- `C^∞⟮I, M; ℝ⟯`-linearity of `applyVectorField` in the endomorphism argument. -/
@[simp, grind =] theorem applyVectorField_smul_contMDiffMap_left (f : C^∞⟮I, M; ℝ⟯)
    (N : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯)
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    (f • N).applyVectorField Y = f • N.applyVectorField Y := ext fun x ↦ by simp

/-- `C^∞⟮I, M; ℝ⟯`-linearity of `applyVectorField` in the vector-field argument. -/
@[simp, grind =] theorem applyVectorField_smul_contMDiffMap_right (f : C^∞⟮I, M; ℝ⟯)
    (N : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯)
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    N.applyVectorField (f • Y) = f • N.applyVectorField Y := ext fun x ↦ by simp

/-- The identity tangent endomorphism acts as the identity on smooth vector fields. -/
@[simp, grind =] theorem applyVectorField_clmId
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    clmId.applyVectorField Y = Y := ext fun x ↦ by simp

/-- Composition of tangent endomorphisms acts as iterated application on smooth vector fields. -/
@[simp, grind =] theorem applyVectorField_clmComp
    (N₁ N₂ : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯)
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    (N₁.clmComp N₂).applyVectorField Y = N₁.applyVectorField (N₂.applyVectorField Y) :=
  ext fun x ↦ by simp

/-- On a Hausdorff finite-dimensional smooth manifold, two smooth tangent endomorphisms are equal
if they agree on every globally smooth vector field. -/
theorem ext_applyVectorField [FiniteDimensional ℝ E] [T2Space M]
    {N₁ N₂ : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯}
    (h : ∀ Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯,
      N₁.applyVectorField Y = N₂.applyVectorField Y) :
    N₁ = N₂ := by
  ext x v
  obtain ⟨Y, hY⟩ := evalLinearMap_surjective (I := I) (F := E) (V := TangentSpace I) ∞ x v
  rw [evalLinearMap_apply] at hY
  rw [← hY]
  exact congr_arg (fun Z ↦ Z x) (h Y)

/-- On a Hausdorff finite-dimensional smooth manifold, equality of smooth tangent endomorphisms is
equivalent to equality of their actions on all smooth vector fields. -/
theorem applyVectorField_eq_iff [FiniteDimensional ℝ E] [T2Space M]
    {N₁ N₂ : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯} :
    N₁ = N₂ ↔
      ∀ Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯,
        N₁.applyVectorField Y = N₂.applyVectorField Y :=
  ⟨fun h _ ↦ h ▸ rfl, ext_applyVectorField⟩

/-- Smooth rank-one tangent endomorphism `X ⊗ α` sending `v ∈ T_x M` to `α_x(v) • X(x)`. -/
noncomputable def rankOneTangentEnd
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (α : SmoothForm I M ℝ 1) :
    Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯ :=
  ⟨fun x ↦ (SmoothForm.degreeOneEquiv α x).smulRight (X x), fun x₀ ↦ by
    rw [contMDiffAt_hom_bundle]
    refine ⟨contMDiffAt_id, ?_⟩
    let e := trivializationAt E (TangentSpace I) x₀
    have hx₀ : x₀ ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x₀
    have hα := ((contMDiffAt_hom_bundle _).mp ((SmoothForm.degreeOneEquiv α).contMDiff x₀)).2
    have hX := (contMDiffAt_section_iff x₀).mp (X.contMDiff x₀)
    have hsmul := ((contMDiffAt_const
      (c := ContinuousLinearMap.smulRightL ℝ E E)).clm_apply hα).clm_apply hX
    refine hsmul.congr_of_eventuallyEq ?_
    filter_upwards [e.open_baseSet.mem_nhds hx₀] with x hx
    ext u
    simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, SmoothForm.degreeOneEquiv_apply_apply_vec, map_smul,
      Trivialization.continuousLinearMapAt_apply, Trivial.eq_trivialization M ℝ,
      Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_comp,
      ContinuousLinearMap.smulRightL_apply_apply]
    congr 1
    exact congr_fun (e.coe_linearMapAt_of_mem (R := ℝ) hx) (X x)⟩

/-- Pointwise evaluation `(X ⊗ α)_x(v) = α_x(v) • X(x)`. -/
@[simp, grind =] theorem rankOneTangentEnd_apply
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (α : SmoothForm I M ℝ 1)
    (x : M) (v : TangentSpace I x) :
    rankOneTangentEnd X α x v = SmoothForm.degreeOneEquiv α x v • X x := by
  rfl

/-- Applying the rank-one endomorphism `X ⊗ α` to a vector field `Y` yields `α(Y) • X`. -/
@[simp, grind =] theorem applyVectorField_rankOneTangentEnd
    (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (α : SmoothForm I M ℝ 1) :
    (rankOneTangentEnd X α).applyVectorField Y = SmoothForm.evalVectorField α Y • X :=
  ext fun x ↦ by simp

end Algebra

/-! ### Smooth trace and determinant in finite dimension -/

section TraceAndDet

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

private lemma contMDiffAt_localFrameEntry
    (N : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯)
    (x₀ : M) (i j : Fin (Module.finrank ℝ E)) :
    CMDiffAt ∞ (fun y ↦
      (trivializationAt E (TangentSpace I) x₀).localFrameCoeff I (Module.finBasis ℝ E) i y
        (N y ((trivializationAt E (TangentSpace I) x₀).localFrame
          (Module.finBasis ℝ E) j y))) x₀ := by
  let e := trivializationAt E (TangentSpace I) x₀
  have hx₀ : x₀ ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x₀
  have hej : CMDiffAt ∞ (T% (e.localFrame (Module.finBasis ℝ E) j)) x₀ :=
    contMDiffAt_localFrame_of_mem ∞ e (Module.finBasis ℝ E) j hx₀
  exact contMDiffAt_localFrameCoeff (Module.finBasis ℝ E) hx₀
    ((N.contMDiff x₀).clm_bundle_apply hej) i

/-- Smooth trace function `x ↦ tr(N_x)` of a smooth tangent-bundle endomorphism on a
finite-dimensional manifold. -/
noncomputable def tangentEndTrace
    (N : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯) :
    C^∞⟮I, M; ℝ⟯ :=
  ⟨fun x ↦ LinearMap.trace ℝ (TangentSpace I x) (N x).toLinearMap, fun x₀ ↦ by
    let e := trivializationAt E (TangentSpace I) x₀
    let b := Module.finBasis ℝ E
    have hx₀ : x₀ ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x₀
    have hsum : CMDiffAt ∞
        (fun y ↦ ∑ i, e.localFrameCoeff I b i y (N y (e.localFrame b i y))) x₀ :=
      ContMDiffAt.sum fun i _ ↦ contMDiffAt_localFrameEntry N x₀ i i
    refine hsum.congr_of_eventuallyEq ?_
    filter_upwards [e.open_baseSet.mem_nhds hx₀] with y hy
    exact TauCeti.Manifold.trace_eq_sum_localFrameCoeff I b hy (N y).toLinearMap⟩

/-- Pointwise evaluation of `tangentEndTrace` is `LinearMap.trace` on `TangentSpace I x`. -/
@[simp, grind =] theorem tangentEndTrace_apply
    (N : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯) (x : M) :
    tangentEndTrace N x = LinearMap.trace ℝ (TangentSpace I x) (N x).toLinearMap := by rfl

/-- Trace of the zero tangent endomorphism is `0`. -/
@[simp, grind =] theorem tangentEndTrace_zero :
    tangentEndTrace (0 : Cₛ^∞⟮I; E →L[ℝ] E,
      fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯) = 0 :=
  ContMDiffMap.ext fun x ↦ by simp

/-- Additivity of `tangentEndTrace`. -/
@[simp, grind =] theorem tangentEndTrace_add
    (N₁ N₂ : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯) :
    tangentEndTrace (N₁ + N₂) = tangentEndTrace N₁ + tangentEndTrace N₂ :=
  ContMDiffMap.ext fun x ↦ by simp

/-- Negation law for `tangentEndTrace`. -/
@[simp, grind =] theorem tangentEndTrace_neg
    (N : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯) :
    tangentEndTrace (-N) = -tangentEndTrace N := ContMDiffMap.ext fun x ↦ by simp

/-- Subtraction law for `tangentEndTrace`. -/
@[simp, grind =] theorem tangentEndTrace_sub
    (N₁ N₂ : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯) :
    tangentEndTrace (N₁ - N₂) = tangentEndTrace N₁ - tangentEndTrace N₂ :=
  ContMDiffMap.ext fun x ↦ by simp

/-- Real scalar homogeneity of `tangentEndTrace`. -/
@[simp, grind =] theorem tangentEndTrace_smul (c : ℝ)
    (N : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯) :
    tangentEndTrace (c • N) = c • tangentEndTrace N := ContMDiffMap.ext fun x ↦ by simp

/-- `C^∞⟮I, M; ℝ⟯`-linearity of `tangentEndTrace`. -/
@[simp, grind =] theorem tangentEndTrace_smul_contMDiffMap (f : C^∞⟮I, M; ℝ⟯)
    (N : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯) :
    tangentEndTrace (f • N) = f * tangentEndTrace N := ContMDiffMap.ext fun x ↦ by simp

/-- Trace of the identity tangent endomorphism equals the constant function `finrank ℝ E`. -/
@[simp, grind =] theorem tangentEndTrace_clmId :
    tangentEndTrace (clmId : Cₛ^∞⟮I; E →L[ℝ] E,
      fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯) =
        ContMDiffMap.const (Module.finrank ℝ E : ℝ) := by
  ext x
  have hfin : Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E :=
    ((trivializationAt E (TangentSpace I) x).linearEquivAt ℝ x
      (mem_baseSet_trivializationAt E (TangentSpace I) x)).finrank_eq
  rw [tangentEndTrace_apply, clmId_apply]
  change LinearMap.trace ℝ (TangentSpace I x) LinearMap.id = (Module.finrank ℝ E : ℝ)
  rw [LinearMap.trace_id, hfin]

/-- Cyclicity `tr(N₁ ∘ N₂) = tr(N₂ ∘ N₁)` of `tangentEndTrace` under composition. -/
theorem tangentEndTrace_clmComp_comm
    (N₁ N₂ : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯) :
    tangentEndTrace (N₁.clmComp N₂) = tangentEndTrace (N₂.clmComp N₁) :=
  ContMDiffMap.ext fun x ↦ by
    simp only [tangentEndTrace_apply, clmComp_apply]
    exact LinearMap.trace_comp_comm' (N₂ x).toLinearMap (N₁ x).toLinearMap

/-- Trace of the rank-one tangent endomorphism `X ⊗ α` equals the pairing `α(X)`. -/
@[simp, grind =] theorem tangentEndTrace_rankOneTangentEnd
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (α : SmoothForm I M ℝ 1) :
    tangentEndTrace (rankOneTangentEnd X α) = SmoothForm.evalVectorField α X := by
  ext x
  let e := trivializationAt E (TangentSpace I) x
  let b := Module.finBasis ℝ E
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x
  rw [tangentEndTrace_apply,
    TauCeti.Manifold.trace_eq_sum_localFrameCoeff I b hx (rankOneTangentEnd X α x).toLinearMap]
  calc
    ∑ i, e.localFrameCoeff I b i x ((rankOneTangentEnd X α x).toLinearMap (e.localFrame b i x))
      = ∑ i, SmoothForm.degreeOneEquiv α x
          (e.localFrameCoeff I b i x (X x) • e.localFrame b i x) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [mul_comm]
    _ = SmoothForm.degreeOneEquiv α x
          (∑ i, e.localFrameCoeff I b i x (X x) • e.localFrame b i x) := by
          rw [map_sum]
    _ = SmoothForm.evalVectorField α X x := by
          rw [← e.eq_sum_localFrameCoeff_smul (I := I) (b := b) hx,
            SmoothForm.evalVectorField_apply]

/-- Smooth determinant function `x ↦ det(N_x)` of a smooth tangent-bundle endomorphism on a
finite-dimensional manifold. -/
noncomputable def tangentEndDet
    (N : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯) :
    C^∞⟮I, M; ℝ⟯ :=
  ⟨fun x ↦ LinearMap.det (N x).toLinearMap, fun x₀ ↦ by
    let e := trivializationAt E (TangentSpace I) x₀
    let b := Module.finBasis ℝ E
    have hx₀ : x₀ ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x₀
    let A (y : M) : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
      fun i j ↦ e.localFrameCoeff I b i y (N y (e.localFrame b j y))
    have hdet : CMDiffAt ∞ (fun y ↦ Matrix.det (A y)) x₀ := by
      have hexp : (fun y ↦ Matrix.det (A y)) =
          fun y ↦ ∑ σ : Equiv.Perm (Fin (Module.finrank ℝ E)),
            (Equiv.Perm.sign σ : ℝ) * ∏ i, A y (σ i) i := by
        ext y
        simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
      rw [hexp]
      refine ContMDiffAt.sum fun σ _ ↦ ?_
      have hprod : CMDiffAt ∞ (fun y ↦ ∏ i, A y (σ i) i) x₀ :=
        ContMDiffAt.prod fun i _ ↦ contMDiffAt_localFrameEntry N x₀ (σ i) i
      exact contMDiffAt_const.mul hprod
    refine hdet.congr_of_eventuallyEq ?_
    filter_upwards [e.open_baseSet.mem_nhds hx₀] with y hy
    rw [← LinearMap.det_toMatrix (e.basisAt b hy) (N y).toLinearMap]
    congr 1
    ext i j
    rw [LinearMap.toMatrix_apply, ← e.localFrame_apply_of_mem_baseSet b hy]
    have h := e.localFrameCoeff_apply_of_mem_baseSet (I := I) b hy
      (FiberBundle.extend E (N y (e.localFrame b j y))) i
    rwa [FiberBundle.extend_apply_self, eq_comm] at h⟩

/-- Pointwise evaluation of `tangentEndDet` is `LinearMap.det` on `TangentSpace I x`. -/
@[simp, grind =] theorem tangentEndDet_apply
    (N : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯) (x : M) :
    tangentEndDet N x = LinearMap.det (N x).toLinearMap := by rfl

/-- Determinant of the identity tangent endomorphism is `1`. -/
@[simp, grind =] theorem tangentEndDet_clmId :
    tangentEndDet (clmId : Cₛ^∞⟮I; E →L[ℝ] E,
      fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯) = 1 :=
  ContMDiffMap.ext fun x ↦ by
    rw [tangentEndDet_apply, clmId_apply, ContMDiffMap.coe_one, Pi.one_apply]
    exact LinearMap.det_id

/-- Multiplicativity `det(N₁ ∘ N₂) = det(N₁) * det(N₂)` of `tangentEndDet`. -/
@[simp, grind =] theorem tangentEndDet_clmComp
    (N₁ N₂ : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯) :
    tangentEndDet (N₁.clmComp N₂) = tangentEndDet N₁ * tangentEndDet N₂ :=
  ContMDiffMap.ext fun x ↦ by
    rw [tangentEndDet_apply, clmComp_apply]
    change LinearMap.det ((N₁ x).toLinearMap.comp (N₂ x).toLinearMap) = _
    rw [LinearMap.det_comp, ContMDiffMap.coe_mul, Pi.mul_apply, tangentEndDet_apply,
      tangentEndDet_apply]

/-- Determinant of `N.clmPow k` equals `(tangentEndDet N) ^ k`. -/
@[simp, grind =] theorem tangentEndDet_clmPow
    (N : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯) (k : ℕ) :
    tangentEndDet (N.clmPow k) = tangentEndDet N ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [clmPow_succ, tangentEndDet_clmComp, ih, pow_succ']

end TraceAndDet

/-! ### Smooth Lie derivative of a tangent endomorphism and trace commutation -/

section LieDeriv

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

private noncomputable def lieDerivTangentEndAux
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (N : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯)
    (Y : Π x : M, TangentSpace I x) (x : M) : TangentSpace I x :=
  mlieBracket I X (fun y ↦ N y (Y y)) x - N x (mlieBracket I X Y x)

private theorem lieDerivTangentEndAux_tensorial
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (N : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯) (x : M) :
    TensorialAt I E (lieDerivTangentEndAux X N · x) x where
  smul {f Y} hf hY := by
    have := FiniteDimensional.completeSpace ℝ E
    have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
    have hNY : MDiffAt (T% (fun y ↦ N y (Y y))) x := N.mdifferentiableAt.clm_bundle_apply hY
    have hNfY : (fun y ↦ N y ((f • Y) y)) = f • fun y ↦ N y (Y y) := by
      ext y; simp
    simp only [lieDerivTangentEndAux, hNfY, mlieBracket_smul_right hf hY,
      mlieBracket_smul_right hf hNY, map_add, map_smul]
    module
  add {Y Y'} hY hY' := by
    have := FiniteDimensional.completeSpace ℝ E
    have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
    have hNY : MDiffAt (T% (fun y ↦ N y (Y y))) x := N.mdifferentiableAt.clm_bundle_apply hY
    have hNY' : MDiffAt (T% (fun y ↦ N y (Y' y))) x := N.mdifferentiableAt.clm_bundle_apply hY'
    have hNYY' : (fun y ↦ N y ((Y + Y') y)) =
        (fun y ↦ N y (Y y)) + fun y ↦ N y (Y' y) := by
      ext y; simp
    simp only [lieDerivTangentEndAux, hNYY', mlieBracket_add_right hY hY',
      mlieBracket_add_right hNY hNY', map_add]
    abel

/-- Smooth Lie derivative `L_X N` of a smooth tangent-bundle endomorphism `N` along a smooth vector
field `X`, constructed fiberwise via `TensorialAt.mkHom` from `Y ↦ [X, N Y] - N [X, Y]`. -/
noncomputable def lieDerivTangentEnd
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (N : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯) :
    Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯ :=
  have := FiniteDimensional.completeSpace ℝ E
  ⟨fun x ↦ TensorialAt.mkHom (lieDerivTangentEndAux X N · x) x
      (lieDerivTangentEndAux_tensorial X N x),
    fun x₀ ↦ by
      let _ : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
      let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by simp)
      let e := trivializationAt E (TangentSpace I) x₀
      let b := Module.finBasis ℝ E
      have hx₀ : x₀ ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x₀
      have hlocal := TauCeti.Manifold.contMDiffOn_hom_of_localFrame (I := I) (e := e) (e' := e) b
        (f := id) contMDiffOn_id (fun y hy ↦ ⟨hy, hy⟩)
        (A := fun x ↦ TensorialAt.mkHom (lieDerivTangentEndAux X N · x) x
          (lieDerivTangentEndAux_tensorial X N x))
        (fun j y hy ↦ by
          have hej : CMDiffAt ∞ (T% (e.localFrame b j)) y :=
            contMDiffAt_localFrame_of_mem ∞ e b j hy
          have hNej : CMDiffAt ∞ (T% (fun z ↦ N z (e.localFrame b j z))) y :=
            (N.contMDiff y).clm_bundle_apply hej
          have hbr₁ : CMDiffAt ∞ (T% (mlieBracket I X (fun z ↦ N z (e.localFrame b j z)))) y :=
            ContMDiffAt.mlieBracket_vectorField (m := (⊤ : ℕ∞)) (n := (⊤ : ℕ∞))
              (X.contMDiff y) hNej (by simp)
          have hbr₂ : CMDiffAt ∞ (T% (mlieBracket I X (e.localFrame b j))) y :=
            ContMDiffAt.mlieBracket_vectorField (m := (⊤ : ℕ∞)) (n := (⊤ : ℕ∞))
              (X.contMDiff y) hej (by simp)
          have haux : CMDiffAt ∞ (T% (lieDerivTangentEndAux X N (e.localFrame b j))) y :=
            hbr₁.sub_section ((N.contMDiff y).clm_bundle_apply hbr₂)
          refine (haux.congr_of_eventuallyEq ?_).contMDiffWithinAt
          filter_upwards [e.open_baseSet.mem_nhds hy] with z hz
          have hejz : MDiffAt (T% (e.localFrame b j)) z :=
            (contMDiffAt_localFrame_of_mem ∞ e b j hz).mdifferentiableAt (by simp)
          exact congr_arg (TotalSpace.mk' E z)
            (TensorialAt.mkHom_apply (lieDerivTangentEndAux_tensorial X N z) hejz))
      exact hlocal.contMDiffAt (e.open_baseSet.mem_nhds hx₀)⟩

private theorem lieDerivTangentEnd_apply_mdiffAt
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (N : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯)
    {Y : Π x : M, TangentSpace I x} {x : M} (hY : MDiffAt (T% Y) x) :
    lieDerivTangentEnd X N x (Y x) =
      mlieBracket I X (fun y ↦ N y (Y y)) x - N x (mlieBracket I X Y x) := by
  have := FiniteDimensional.completeSpace ℝ E
  exact TensorialAt.mkHom_apply (lieDerivTangentEndAux_tensorial X N x) hY

private theorem lieDerivTangentEnd_apply_extend
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (N : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯)
    (x : M) (v : TangentSpace I x) :
    lieDerivTangentEnd X N x v = lieDerivTangentEndAux X N (extend E v) x := by
  rfl

/-- Pointwise formula `(L_X N)_x(Y x) = [X, N Y]_x - N_x([X, Y]_x)` on smooth vector fields. -/
@[simp, grind =] theorem lieDerivTangentEnd_apply_vectorField
    (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (N : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯) (x : M) :
    lieDerivTangentEnd X N x (Y x) =
      mlieBracket I X (N.applyVectorField Y) x - N x (mlieBracket I X Y x) :=
  lieDerivTangentEnd_apply_mdiffAt X N Y.mdifferentiableAt

/-- Characterization of `lieDerivTangentEnd` via the tangent Lie algebroid bracket:
`(L_X N)(Y) = [X, N(Y)] - N([X, Y])`. -/
theorem applyVectorField_lieDerivTangentEnd
    (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (N : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯) :
    (lieDerivTangentEnd X N).applyVectorField Y =
      (LieAlgebroid.tangent I M).bracket X (N.applyVectorField Y) -
        N.applyVectorField ((LieAlgebroid.tangent I M).bracket X Y) :=
  ext fun x ↦ by simp

/-- Lie derivative of the zero tangent endomorphism vanishes. -/
@[simp, grind =] theorem lieDerivTangentEnd_zero
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    lieDerivTangentEnd X
      (0 : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯) = 0 := by
  have := FiniteDimensional.completeSpace ℝ E
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  ext x v
  rw [lieDerivTangentEnd_apply_extend, lieDerivTangentEndAux]
  have hzero : (fun y : M ↦ (0 : TangentSpace I y)) = (0 : ℝ) • extend E v := by
    ext y; simp
  simp only [coe_zero, Pi.zero_apply, zero_apply]
  rw [hzero, mlieBracket_const_smul_right (mdifferentiableAt_extend ..)]
  simp

/-- Lie derivative along the zero vector field vanishes. -/
@[simp, grind =] theorem lieDerivTangentEnd_zero_left
    (N : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯) :
    lieDerivTangentEnd 0 N = 0 := by
  have := FiniteDimensional.completeSpace ℝ E
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  ext x v
  rw [lieDerivTangentEnd_apply_extend, lieDerivTangentEndAux]
  have hzero : ⇑(0 : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) = (0 : ℝ) • extend E v := by
    ext y; simp
  rw [hzero, mlieBracket_const_smul_left (mdifferentiableAt_extend ..),
    mlieBracket_const_smul_left (mdifferentiableAt_extend ..)]
  simp

/-- Additivity of `lieDerivTangentEnd` in the endomorphism argument. -/
@[simp, grind =] theorem lieDerivTangentEnd_add
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (N₁ N₂ : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯) :
    lieDerivTangentEnd X (N₁ + N₂) = lieDerivTangentEnd X N₁ + lieDerivTangentEnd X N₂ := by
  have := FiniteDimensional.completeSpace ℝ E
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  ext x v
  have hY : MDiffAt (T% (extend E v)) x := mdifferentiableAt_extend ..
  have h₁ : MDiffAt (T% (fun y ↦ N₁ y (extend E v y))) x :=
    N₁.mdifferentiableAt.clm_bundle_apply hY
  have h₂ : MDiffAt (T% (fun y ↦ N₂ y (extend E v y))) x :=
    N₂.mdifferentiableAt.clm_bundle_apply hY
  have hadd : (fun y ↦ (N₁ + N₂) y (extend E v y)) =
      (fun y ↦ N₁ y (extend E v y)) + fun y ↦ N₂ y (extend E v y) := by
    ext y; simp
  rw [coe_add, Pi.add_apply, add_apply, lieDerivTangentEnd_apply_extend,
    lieDerivTangentEnd_apply_extend, lieDerivTangentEnd_apply_extend,
    lieDerivTangentEndAux, lieDerivTangentEndAux, lieDerivTangentEndAux, hadd,
    mlieBracket_add_right h₁ h₂, coe_add, Pi.add_apply, add_apply]
  abel

/-- Additivity of `lieDerivTangentEnd` in the vector-field argument. -/
@[simp, grind =] theorem lieDerivTangentEnd_add_left
    (X₁ X₂ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (N : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯) :
    lieDerivTangentEnd (X₁ + X₂) N = lieDerivTangentEnd X₁ N + lieDerivTangentEnd X₂ N := by
  have := FiniteDimensional.completeSpace ℝ E
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  ext x v
  have h₁ : MDiffAt (T% fun y ↦ X₁ y) x := X₁.mdifferentiableAt
  have h₂ : MDiffAt (T% fun y ↦ X₂ y) x := X₂.mdifferentiableAt
  have hXadd : ⇑(X₁ + X₂) = (fun y ↦ X₁ y) + fun y ↦ X₂ y := by
    ext y; simp
  rw [coe_add, Pi.add_apply, add_apply, lieDerivTangentEnd_apply_extend,
    lieDerivTangentEnd_apply_extend, lieDerivTangentEnd_apply_extend,
    lieDerivTangentEndAux, lieDerivTangentEndAux, lieDerivTangentEndAux, hXadd,
    mlieBracket_add_left h₁ h₂, mlieBracket_add_left h₁ h₂, map_add]
  abel

/-- Negation law for `lieDerivTangentEnd` in the endomorphism argument. -/
@[simp, grind =] theorem lieDerivTangentEnd_neg
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (N : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯) :
    lieDerivTangentEnd X (-N) = -lieDerivTangentEnd X N := by
  rw [← add_eq_zero_iff_eq_neg, ← lieDerivTangentEnd_add, neg_add_cancel, lieDerivTangentEnd_zero]

/-- Subtraction law for `lieDerivTangentEnd` in the endomorphism argument. -/
@[simp, grind =] theorem lieDerivTangentEnd_sub
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (N₁ N₂ : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯) :
    lieDerivTangentEnd X (N₁ - N₂) = lieDerivTangentEnd X N₁ - lieDerivTangentEnd X N₂ := by
  rw [sub_eq_add_neg, lieDerivTangentEnd_add, lieDerivTangentEnd_neg, sub_eq_add_neg]

/-- Lie derivative of the identity tangent endomorphism vanishes. -/
@[simp, grind =] theorem lieDerivTangentEnd_clmId
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    lieDerivTangentEnd X clmId = 0 := by
  ext x v
  simp [lieDerivTangentEnd_apply_extend, lieDerivTangentEndAux]

/-- Function Leibniz rule `L_X (f • N) = X(f) • N + f • L_X N` for smooth scalar functions. -/
@[simp, grind =] theorem lieDerivTangentEnd_smul_contMDiffMap
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (f : C^∞⟮I, M; ℝ⟯)
    (N : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯) :
    lieDerivTangentEnd X (f • N) =
      TauCeti.vectorFieldDerivation X f • N + f • lieDerivTangentEnd X N := by
  have := FiniteDimensional.completeSpace ℝ E
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  ext x v
  have hf : MDiffAt f x := f.contMDiff.mdifferentiableAt (by simp)
  have hY : MDiffAt (T% (extend E v)) x := mdifferentiableAt_extend ..
  have hNY : MDiffAt (T% (fun y ↦ N y (extend E v y))) x :=
    N.mdifferentiableAt.clm_bundle_apply hY
  have hsmul : (fun y ↦ (f • N) y (extend E v y)) = ⇑f • fun y ↦ N y (extend E v y) := by
    ext y; simp
  rw [coe_add, Pi.add_apply, add_apply, smul_apply, smul_apply, FunLike.coe_smul,
    FunLike.coe_smul, Pi.smul_apply, Pi.smul_apply, lieDerivTangentEnd_apply_extend,
    lieDerivTangentEnd_apply_extend, lieDerivTangentEndAux, lieDerivTangentEndAux, hsmul,
    mlieBracket_smul_right hf hNY, smul_apply, FunLike.coe_smul, Pi.smul_apply, extend_apply_self,
    vectorFieldDerivation_apply_apply]
  module

/-- Composition derivation law `L_X (N₁ ∘ N₂) = (L_X N₁) ∘ N₂ + N₁ ∘ (L_X N₂)`. -/
theorem lieDerivTangentEnd_clmComp
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (N₁ N₂ : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯) :
    lieDerivTangentEnd X (N₁.clmComp N₂) =
      (lieDerivTangentEnd X N₁).clmComp N₂ + N₁.clmComp (lieDerivTangentEnd X N₂) := by
  ext x v
  let Y := extend E v
  have hY : MDiffAt (T% Y) x := mdifferentiableAt_extend ..
  let Z : Π y : M, TangentSpace I y := fun y ↦ N₂ y (Y y)
  have hZ : MDiffAt (T% Z) x := N₂.mdifferentiableAt.clm_bundle_apply hY
  have hYx : Y x = v := extend_apply_self E v
  have hZx : Z x = N₂ x v := by simp [Z, hYx]
  simp only [coe_add, Pi.add_apply, clmComp_apply, add_apply,
    ContinuousLinearMap.comp_apply]
  rw [← hYx, lieDerivTangentEnd_apply_mdiffAt X (N₁.clmComp N₂) hY,
    lieDerivTangentEnd_apply_mdiffAt X N₂ hY, hYx, ← hZx,
    lieDerivTangentEnd_apply_mdiffAt X N₁ hZ]
  simp only [clmComp_apply, ContinuousLinearMap.comp_apply, Z, map_sub]
  abel

/-- If `L_X N = 0`, then every compositional power `N^k` satisfies `L_X (N^k) = 0`. -/
theorem lieDerivTangentEnd_clmPow_eq_zero
    {X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    {N : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯}
    (hN : lieDerivTangentEnd X N = 0) (k : ℕ) :
    lieDerivTangentEnd X (N.clmPow k) = 0 := by
  induction k with
  | zero => simp
  | succ k ih => rw [clmPow_succ, lieDerivTangentEnd_clmComp, hN, ih]; simp

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private lemma mvfderiv_sum_apply {ι : Type*} (s : Finset ι) {g : ι → M → ℝ} {x : M}
    (hg : ∀ i ∈ s, MDiffAt (g i) x) (v : TangentSpace I x) :
    mvfderiv I (fun y ↦ ∑ i ∈ s, g i y) x v = ∑ i ∈ s, mvfderiv I (g i) x v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    simp [mvfderiv_const]
  | insert a s ha ih =>
    rw [Finset.forall_mem_insert] at hg
    have hs : MDiffAt (fun y ↦ ∑ i ∈ s, g i y) x := by
      have hg' := hg.2
      clear ih hg a ha
      induction s using Finset.induction_on with
      | empty => simpa using mdifferentiableAt_const (I := I) (I' := 𝓘(ℝ, ℝ))
      | insert b t hb iht =>
        rw [Finset.forall_mem_insert] at hg'
        have hfun' : (fun y ↦ ∑ i ∈ insert b t, g i y) = g b + fun y ↦ ∑ i ∈ t, g i y := by
          ext y; exact Finset.sum_insert hb
        rw [hfun']
        exact hg'.1.add (iht hg'.2)
    have hfun : (fun y ↦ ∑ i ∈ insert a s, g i y) = g a + fun y ↦ ∑ i ∈ s, g i y := by
      ext y; exact Finset.sum_insert ha
    rw [hfun, Finset.sum_insert ha, ← ih hg.2, mvfderiv_add hg.1 hs, add_apply]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private lemma mlieBracket_sum_right {ι : Type*} [CompleteSpace E] [IsManifold I 2 M]
    (s : Finset ι) {X : Π x : M, TangentSpace I x} {W : ι → Π x : M, TangentSpace I x} {x : M}
    (hX : MDiffAt (T% X) x) (hW : ∀ i ∈ s, MDiffAt (T% (W i)) x) :
    mlieBracket I X (fun y ↦ ∑ i ∈ s, W i y) x = ∑ i ∈ s, mlieBracket I X (W i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hzero : (fun y : M ↦ (0 : TangentSpace I y)) = (0 : ℝ) • X := by ext y; simp
    simpa only [Finset.sum_empty] using
      (congr_arg (fun Z ↦ mlieBracket I X Z x) hzero).trans <| by
        rw [mlieBracket_const_smul_right hX]
        simp
  | insert a s ha ih =>
    rw [Finset.forall_mem_insert] at hW
    have hs : MDiffAt (T% (fun y ↦ ∑ i ∈ s, W i y)) x := .sum_section hW.2
    have hfun : (fun y ↦ ∑ i ∈ insert a s, W i y) = W a + fun y ↦ ∑ i ∈ s, W i y := by
      ext y; exact Finset.sum_insert ha
    rw [hfun, Finset.sum_insert ha, mlieBracket_add_right hW.1 hs, ih hW.2]

/-- Directional derivative of the trace equals the trace of the Lie derivative:
`X(tr N) = tr(L_X N)`. -/
theorem vectorFieldDerivation_tangentEndTrace
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (N : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯) :
    TauCeti.vectorFieldDerivation X (tangentEndTrace N) =
      tangentEndTrace (lieDerivTangentEnd X N) := by
  have := FiniteDimensional.completeSpace ℝ E
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  ext x₀
  let e := trivializationAt E (TangentSpace I) x₀
  let b := Module.finBasis ℝ E
  have hx₀ : x₀ ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x₀
  let ej := e.localFrame b
  let θ := e.localFrameCoeff I b
  let M_entry (j i : Fin (Module.finrank ℝ E)) (y : M) : ℝ := θ j y (N y (ej i y))
  let Γ (i j : Fin (Module.finrank ℝ E)) : ℝ := θ i x₀ (mlieBracket I X (ej j) x₀)
  have hej (j) : MDiffAt (T% (ej j)) x₀ :=
    (contMDiffAt_localFrame_of_mem ∞ e b j hx₀).mdifferentiableAt (by simp)
  have hM (j i) : MDiffAt (M_entry j i) x₀ :=
    (contMDiffAt_localFrameEntry N x₀ j i).mdifferentiableAt (by simp)
  -- Step 1: Expand `X(tr N)(x₀)` as `∑ i, X(M_{i,i})(x₀)`.
  have htr_ev : (tangentEndTrace N : M → ℝ) =ᶠ[𝓝 x₀] fun y ↦ ∑ i, M_entry i i y := by
    filter_upwards [e.open_baseSet.mem_nhds hx₀] with y hy
    exact TauCeti.Manifold.trace_eq_sum_localFrameCoeff I b hy (N y).toLinearMap
  have hlhs : TauCeti.vectorFieldDerivation X (tangentEndTrace N) x₀ =
      ∑ i, mvfderiv I (M_entry i i) x₀ (X x₀) := by
    rw [vectorFieldDerivation_apply_apply, htr_ev.mvfderiv_eq]
    exact mvfderiv_sum_apply Finset.univ (fun i _ ↦ hM i i) (X x₀)
  -- Step 2: Expand `tr(L_X N)(x₀)` in the local frame `ej` at `x₀`.
  have hterm₁ (i : Fin (Module.finrank ℝ E)) :
      θ i x₀ (mlieBracket I X (fun y ↦ N y (ej i y)) x₀) =
        mvfderiv I (M_entry i i) x₀ (X x₀) + ∑ j, M_entry j i x₀ * Γ i j := by
    have hev : (fun y ↦ N y (ej i y)) =ᶠ[𝓝 x₀] fun y ↦ ∑ j, (M_entry j i • ej j) y := by
      filter_upwards [e.open_baseSet.mem_nhds hx₀] with y hy
      exact e.eq_sum_localFrameCoeff_smul (I := I) (b := b) (s := fun z ↦ N z (ej i z)) hy
    have hbr_sum := mlieBracket_sum_right Finset.univ (X := X) X.mdifferentiableAt
      (fun j _ ↦ (hM j i).smul_section (hej j))
    refine ((congr_arg (θ i x₀) ((EventuallyEq.rfl.mlieBracket_vectorField_eq hev).trans
      hbr_sum)).trans (map_sum (θ i x₀) _ _)).trans ?_
    have hsum : ∑ j, θ i x₀ (mlieBracket I X (M_entry j i • ej j) x₀) =
        ∑ j, ((if i = j then mvfderiv I (M_entry j i) x₀ (X x₀) else 0) +
          M_entry j i x₀ * Γ i j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mlieBracket_smul_right (hM j i) (hej j), map_add, map_smul, map_smul, smul_eq_mul,
        smul_eq_mul, TauCeti.Manifold.localFrameCoeff_localFrame b hx₀ i j]
      split_ifs <;> ring
    rw [hsum, Finset.sum_add_distrib, Finset.sum_ite_eq Finset.univ i]
    simp only [Finset.mem_univ, ↓reduceIte]
  have hterm₂ (i : Fin (Module.finrank ℝ E)) :
      θ i x₀ (N x₀ (mlieBracket I X (ej i) x₀)) = ∑ j, Γ j i * M_entry i j x₀ := by
    have hbr_eq : mlieBracket I X (ej i) x₀ = ∑ j, Γ j i • ej j x₀ :=
      e.eq_sum_localFrameCoeff_smul (I := I) (b := b) (s := mlieBracket I X (ej i)) hx₀
    rw [hbr_eq, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ContinuousLinearMap.map_smul, LinearMap.map_smul, smul_eq_mul]
  rw [hlhs, tangentEndTrace_apply,
    TauCeti.Manifold.trace_eq_sum_localFrameCoeff I b hx₀ (lieDerivTangentEnd X N x₀).toLinearMap]
  have hdiff : ∑ i, θ i x₀ ((lieDerivTangentEnd X N x₀).toLinearMap (ej i x₀)) =
      (∑ i, mvfderiv I (M_entry i i) x₀ (X x₀) + ∑ i, ∑ j, M_entry j i x₀ * Γ i j) -
        ∑ i, ∑ j, Γ j i * M_entry i j x₀ := by
    have hcongr : ∑ i, θ i x₀ ((lieDerivTangentEnd X N x₀).toLinearMap (ej i x₀)) =
        ∑ i, (θ i x₀ (mlieBracket I X (fun y ↦ N y (ej i y)) x₀) -
          θ i x₀ (N x₀ (mlieBracket I X (ej i) x₀))) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change θ i x₀ (lieDerivTangentEnd X N x₀ (ej i x₀)) = _
      rw [lieDerivTangentEnd_apply_mdiffAt X N (hej i), map_sub]
    rw [hcongr, Finset.sum_sub_distrib]
    congr 1
    · simp only [hterm₁, Finset.sum_add_distrib]
    · simp only [hterm₂]
  rw [hdiff]
  have hcomm : ∑ i, ∑ j, Γ j i * M_entry i j x₀ = ∑ i, ∑ j, M_entry j i x₀ * Γ i j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  linarith

/-- If `L_X N = 0`, then the trace of every compositional power `tr(N^k)` is constant along `X`. -/
theorem vectorFieldDerivation_tangentEndTrace_clmPow_eq_zero
    {X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    {N : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯}
    (hN : lieDerivTangentEnd X N = 0) (k : ℕ) :
    TauCeti.vectorFieldDerivation X (tangentEndTrace (N.clmPow k)) = 0 := by
  rw [vectorFieldDerivation_tangentEndTrace, lieDerivTangentEnd_clmPow_eq_zero hN k,
    tangentEndTrace_zero]

/-! ### Non-vacuity benchmark on the real plane `ℝ × ℝ` -/

/-- Non-vacuity witness on `ℝ × ℝ`: scaling the identity endomorphism by the first coordinate
`f(x, y) = x` produces trace `2 x`, determinant `x^2`, nonzero Lie derivative `clmId` along the
first coordinate vector field `(1, 0)`, and directional derivative of trace `2`. -/
theorem lieDerivTangentEnd_scaling_prod (p : ℝ × ℝ) :
    let X : Cₛ^∞⟮𝓘(ℝ, ℝ × ℝ); ℝ × ℝ, (TangentSpace 𝓘(ℝ, ℝ × ℝ) : ℝ × ℝ → Type _)⟯ :=
      TauCeti.derivationEquivSmoothVectorField (TauCeti.lineDerivation ℝ ((1 : ℝ), (0 : ℝ)))
    let f : C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; ℝ⟯ :=
      ⟨Prod.fst, (ContinuousLinearMap.fst ℝ ℝ ℝ).contMDiff⟩
    let N : Cₛ^∞⟮𝓘(ℝ, ℝ × ℝ); (ℝ × ℝ) →L[ℝ] (ℝ × ℝ),
        fun x : ℝ × ℝ ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℝ × ℝ) x⟯ :=
      f • clmId
    tangentEndTrace N p = 2 * p.1 ∧
      tangentEndDet N p = p.1 ^ 2 ∧
      lieDerivTangentEnd X N = clmId ∧
      TauCeti.vectorFieldDerivation X (tangentEndTrace N) p = 2 := by
  intro X f N
  have hfin : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
  have hXderiv : TauCeti.vectorFieldDerivation X = TauCeti.lineDerivation ℝ ((1 : ℝ), (0 : ℝ)) := by
    rw [← derivationEquivSmoothVectorField_symm_apply]
    exact TauCeti.derivationEquivSmoothVectorField.symm_apply_apply _
  have hXf : TauCeti.vectorFieldDerivation X f = 1 := by
    ext q
    rw [hXderiv, TauCeti.lineDerivation_apply_apply, ContMDiffMap.coe_one, Pi.one_apply]
    change fderiv ℝ (ContinuousLinearMap.fst ℝ ℝ ℝ) q ((1 : ℝ), (0 : ℝ)) = 1
    rw [(ContinuousLinearMap.fst ℝ ℝ ℝ).fderiv]
    rfl
  have hlie : lieDerivTangentEnd X N = clmId := by
    dsimp only [N]
    rw [lieDerivTangentEnd_smul_contMDiffMap, hXf, one_smul, lieDerivTangentEnd_clmId, smul_zero,
      add_zero]
  refine ⟨?_, ?_, hlie, ?_⟩
  · dsimp only [N]
    rw [tangentEndTrace_smul_contMDiffMap, tangentEndTrace_clmId, ContMDiffMap.coe_mul,
      Pi.mul_apply, hfin]
    change p.1 * 2 = 2 * p.1
    ring
  · dsimp only [N]
    rw [tangentEndDet_apply, smul_apply, clmId_apply]
    change LinearMap.det (p.1 • (LinearMap.id : (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ)) = p.1 ^ 2
    rw [LinearMap.det_smul, hfin, LinearMap.det_id, mul_one]
  · rw [vectorFieldDerivation_tangentEndTrace, hlie, tangentEndTrace_clmId, hfin]
    rfl

end LieDeriv

end ContMDiffSection

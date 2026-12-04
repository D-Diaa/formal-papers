module

public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.LinearAlgebra.ExteriorPower.BilinForm
public import TauCeti.Geometry.Manifold.Flow.Complete
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity

import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.Calculus.FDeriv.Det.Rpow
import TauCeti.Analysis.InnerProductSpace.ExteriorPower.Basic
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Parametric.Basic
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.IntegralCurve
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Surface
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.Translate

/-!
# Lawson–Simons Pointwise Second Variation of Exterior Powers

This module develops the pointwise second variation of exterior-power norms under smooth
vector-field flows on Riemannian manifolds, following Lawson–Simons:

1. Inner-product and norm helpers on `⋀[ℝ]^p W`, including the Gram-determinant formula,
   unit norm on orthonormal `p`-frames, sign invariance, and `±1` transition between any two
   orthonormal bases of a `p`-dimensional subspace.
2. Pushforward of `p`-vectors along the maximal flow `TauCeti.flowOf`, the pointwise second
   variation `Q_ξ(V) = d²/dt²|_{t = 0} ‖(φ_t^V)_* ξ‖`, its vanishing on the zero vector field,
   and its invariance over all orthonormal bases of an unoriented `p`-plane
   (`subspaceSecondVariation`).
3. The Lawson–Simons pointwise second variation formula
   `exteriorSecondVariation_ιMulti_orthonormal`, proved unconditionally under standard Lean axioms
   via
   surface covariant derivatives and Jacobi's determinant formula.

Compactness uniform margins, paired-flow Taylor contraction, iterated geometric decay, and the
round-sphere height-gradient witnesses are developed in
`PaperLib.Geometry.Riemannian.ExteriorVariationFlow`.

## Main declarations
* `TauCeti.Manifold.exteriorInner`, `TauCeti.Manifold.exteriorNorm`: inner product and norm
  on `⋀[ℝ]^p W` via `LinearMap.BilinForm.exteriorPower`, agreeing with Mathlib's
  `InnerProductSpace ℝ (⋀[ℝ]^p W)` in finite dimensions.
* `TauCeti.Manifold.ιMulti_orthonormal_eq_pm`: any two orthonormal bases of the same
  `p`-plane determine the same simple `p`-vector up to sign.
* `TauCeti.Manifold.exteriorFlowPushforward`, `TauCeti.Manifold.exteriorSecondVariation`,
  `TauCeti.Manifold.subspaceSecondVariation`: flow pushforward and pointwise second variation
  on `p`-vectors and unoriented `p`-planes.
* `TauCeti.Manifold.exteriorSecondVariation_zero`: zero-vector-field vanishing witness.
* `TauCeti.Manifold.exteriorSecondVariation_ιMulti_orthonormal`: Lawson–Simons pointwise
  second variation formula.
-/

public section

open Bundle CovariantDerivative Filter Manifold Metric Module Set TauCeti
open scoped ContDiff Manifold RealInnerProductSpace Topology

noncomputable section

namespace TauCeti.Manifold

/-! ### 1. Inner product, norm, and frame transitions on exterior powers -/

section ExteriorAlgebraic

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- The induced symmetric bilinear inner product on `⋀[ℝ]^p W`, defined via
`exteriorPower.pairingDual` and `innerₗ W` (matching `LinearMap.BilinForm.exteriorPower`). -/
def exteriorInner (p : ℕ) (ξ η : ⋀[ℝ]^p W) : ℝ :=
  (exteriorPower.pairingDual ℝ W p ∘ₗ exteriorPower.map p (innerₗ W)) ξ η

/-- The induced norm on `⋀[ℝ]^p W`, defined as `Real.sqrt (exteriorInner p ξ ξ)`. -/
def exteriorNorm (p : ℕ) (ξ : ⋀[ℝ]^p W) : ℝ :=
  Real.sqrt (exteriorInner p ξ ξ)

/-- Unfolding identity for `exteriorInner`. -/
theorem exteriorInner_def (p : ℕ) (ξ η : ⋀[ℝ]^p W) :
    exteriorInner p ξ η =
      (exteriorPower.pairingDual ℝ W p ∘ₗ exteriorPower.map p (innerₗ W)) ξ η := (rfl)

/-- Unfolding identity for `exteriorNorm`. -/
theorem exteriorNorm_def (p : ℕ) (ξ : ⋀[ℝ]^p W) :
    exteriorNorm p ξ = Real.sqrt (exteriorInner p ξ ξ) := (rfl)

/-- On simple `p`-vectors, `exteriorInner` evaluates to the determinant of cross inner products. -/
@[simp]
theorem exteriorInner_ιMulti_ιMulti (p : ℕ) (v w : Fin p → W) :
    exteriorInner p (exteriorPower.ιMulti ℝ p v) (exteriorPower.ιMulti ℝ p w) =
      (Matrix.of fun i j ↦ ⟪v j, w i⟫).det := by simp [exteriorInner_def]

/-- Self-pairing of a simple `p`-vector equals its Gram determinant. -/
theorem exteriorInner_ιMulti_self (p : ℕ) (v : Fin p → W) :
    exteriorInner p (exteriorPower.ιMulti ℝ p v) (exteriorPower.ιMulti ℝ p v) =
      (Matrix.gram ℝ v).det := by
  rw [exteriorInner_ιMulti_ιMulti, ← Matrix.det_transpose]; congr 1

/-- In finite dimensions, `exteriorInner` agrees with Mathlib's inner product on `⋀[ℝ]^p W`. -/
theorem exteriorInner_eq_inner [FiniteDimensional ℝ W] (p : ℕ) (ξ η : ⋀[ℝ]^p W) :
    exteriorInner p ξ η = ⟪ξ, η⟫ := by
  refine LinearMap.congr_fun₂ (f := exteriorPower.pairingDual ℝ W p ∘ₗ
    exteriorPower.map p (innerₗ W)) (g := innerₗ (⋀[ℝ]^p W))
    (exteriorPower.linearMap_ext <| AlternatingMap.ext fun v ↦
      exteriorPower.linearMap_ext <| AlternatingMap.ext fun w ↦ ?_) ξ η
  simp [exteriorPower.inner_ιMulti_ιMulti]

/-- In finite dimensions, `exteriorNorm` agrees with Mathlib's norm on `⋀[ℝ]^p W`. -/
theorem exteriorNorm_eq_norm [FiniteDimensional ℝ W] (p : ℕ) (ξ : ⋀[ℝ]^p W) :
    exteriorNorm p ξ = ‖ξ‖ := by
  rw [exteriorNorm_def, exteriorInner_eq_inner, norm_eq_sqrt_real_inner]

/-- Symmetry of `exteriorInner`. -/
theorem exteriorInner_symm (p : ℕ) (ξ η : ⋀[ℝ]^p W) :
    exteriorInner p η ξ = exteriorInner p ξ η := by
  refine LinearMap.congr_fun₂ (f := (exteriorPower.pairingDual ℝ W p ∘ₗ
    exteriorPower.map p (innerₗ W)).flip) (exteriorPower.linearMap_ext <| AlternatingMap.ext
      fun v ↦ exteriorPower.linearMap_ext <| AlternatingMap.ext fun w ↦ ?_) ξ η
  simp only [LinearMap.compAlternatingMap_apply, LinearMap.flip_apply, LinearMap.coe_comp,
    Function.comp_apply, exteriorPower.map_apply_ιMulti, exteriorPower.pairingDual_ιMulti_ιMulti,
    innerₗ_apply_apply]
  rw [← Matrix.det_transpose]
  congr 1; ext i j; exact real_inner_comm _ _

/-- Negation in the left slot of `exteriorInner`. -/
@[simp] theorem exteriorInner_neg_left (p : ℕ) (ξ η : ⋀[ℝ]^p W) :
    exteriorInner p (-ξ) η = -exteriorInner p ξ η := by simp [exteriorInner_def]

/-- Negation in the right slot of `exteriorInner`. -/
@[simp] theorem exteriorInner_neg_right (p : ℕ) (ξ η : ⋀[ℝ]^p W) :
    exteriorInner p ξ (-η) = -exteriorInner p ξ η := by simp [exteriorInner_def]

/-- Scalar multiplication in the left slot of `exteriorInner`. -/
@[simp] theorem exteriorInner_smul_left (p : ℕ) (c : ℝ) (ξ η : ⋀[ℝ]^p W) :
    exteriorInner p (c • ξ) η = c * exteriorInner p ξ η := by simp [exteriorInner_def]

/-- Scalar multiplication in the right slot of `exteriorInner`. -/
@[simp] theorem exteriorInner_smul_right (p : ℕ) (c : ℝ) (ξ η : ⋀[ℝ]^p W) :
    exteriorInner p ξ (c • η) = c * exteriorInner p ξ η := by simp [exteriorInner_def]

/-- Zero in the left slot of `exteriorInner`. -/
@[simp] theorem exteriorInner_zero_left (p : ℕ) (η : ⋀[ℝ]^p W) :
    exteriorInner p 0 η = 0 := by simp [exteriorInner_def]

/-- Zero in the right slot of `exteriorInner`. -/
@[simp] theorem exteriorInner_zero_right (p : ℕ) (ξ : ⋀[ℝ]^p W) :
    exteriorInner p ξ 0 = 0 := by simp [exteriorInner_def]

/-- Nonnegativity of `exteriorInner p ξ ξ` on finite-dimensional spaces. -/
theorem exteriorInner_self_nonneg [FiniteDimensional ℝ W] (p : ℕ) (ξ : ⋀[ℝ]^p W) :
    0 ≤ exteriorInner p ξ ξ := by rw [exteriorInner_eq_inner]; exact real_inner_self_nonneg

/-- Nonnegativity of `exteriorNorm`. -/
@[simp] theorem exteriorNorm_nonneg (p : ℕ) (ξ : ⋀[ℝ]^p W) : 0 ≤ exteriorNorm p ξ :=
  Real.sqrt_nonneg _

/-- Sign invariance of `exteriorNorm`. -/
@[simp] theorem exteriorNorm_neg (p : ℕ) (ξ : ⋀[ℝ]^p W) :
    exteriorNorm p (-ξ) = exteriorNorm p ξ := by simp [exteriorNorm_def]

/-- `exteriorNorm` of `0` is `0`. -/
@[simp] theorem exteriorNorm_zero (p : ℕ) : exteriorNorm p (0 : ⋀[ℝ]^p W) = 0 := by
  simp [exteriorNorm_def]

/-- Squared `exteriorNorm` equals `exteriorInner p ξ ξ` in finite dimensions. -/
theorem exteriorNorm_sq [FiniteDimensional ℝ W] (p : ℕ) (ξ : ⋀[ℝ]^p W) :
    exteriorNorm p ξ ^ 2 = exteriorInner p ξ ξ :=
  Real.sq_sqrt (exteriorInner_self_nonneg p ξ)

/-- Squared `exteriorNorm` of a simple `p`-vector equals its Gram determinant. -/
theorem exteriorNorm_sq_ιMulti (p : ℕ) (v : Fin p → W) :
    exteriorNorm p (exteriorPower.ιMulti ℝ p v) ^ 2 = (Matrix.gram ℝ v).det := by
  rw [exteriorNorm_def, exteriorInner_ιMulti_self]
  exact Real.sq_sqrt (Matrix.posSemidef_gram ℝ v).det_nonneg

/-- The simple `p`-vector of an orthonormal `p`-frame has unit `exteriorNorm`. -/
@[simp] theorem exteriorNorm_ιMulti_of_orthonormal {p : ℕ} {e : Fin p → W} (he : Orthonormal ℝ e) :
    exteriorNorm p (exteriorPower.ιMulti ℝ p e) = 1 := by
  rw [exteriorNorm_def, exteriorInner_ιMulti_self, Matrix.gram_eq_one_iff_orthonormal.mpr he,
    Matrix.det_one, Real.sqrt_one]

/-- Any two orthonormal `p`-frames spanning the same subspace determine the same simple
`p`-vector up to sign. -/
theorem ιMulti_orthonormal_eq_pm {p : ℕ} {e e' : Fin p → W}
    (he : Orthonormal ℝ e) (he' : Orthonormal ℝ e')
    (hspan : Submodule.span ℝ (Set.range e) = Submodule.span ℝ (Set.range e')) :
    exteriorPower.ιMulti ℝ p e' = exteriorPower.ιMulti ℝ p e ∨
      exteriorPower.ιMulti ℝ p e' = -exteriorPower.ιMulti ℝ p e := by
  let P : Submodule ℝ W := Submodule.span ℝ (Set.range e)
  let b : OrthonormalBasis (Fin p) ℝ P :=
    (Module.Basis.span he.linearIndependent).toOrthonormalBasis <|
      orthonormal_iff_ite.mpr fun i j ↦ by
        simpa [Module.Basis.span_apply] using (orthonormal_iff_ite.mp he) i j
  have he'_mem : ∀ i, e' i ∈ P := fun i ↦ by
    change e' i ∈ Submodule.span ℝ (Set.range e)
    rw [hspan]; exact Submodule.subset_span (Set.mem_range_self i)
  let v' : Fin p → P := fun i ↦ ⟨e' i, he'_mem i⟩
  have hv'_orth : Orthonormal ℝ v' :=
    orthonormal_iff_ite.mpr fun i j ↦ (orthonormal_iff_ite.mp he') i j
  have hv'_span : Submodule.span ℝ (Set.range v') = ⊤ := by
    apply Submodule.map_injective_of_injective P.injective_subtype
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype]
    exact hspan.symm
  let b' : OrthonormalBasis (Fin p) ℝ P :=
    (Module.Basis.mk hv'_orth.linearIndependent hv'_span.ge).toOrthonormalBasis <|
      orthonormal_iff_ite.mpr fun i j ↦ by simpa using (orthonormal_iff_ite.mp hv'_orth) i j
  have hsub_e : P.subtype ∘ (b : Fin p → P) = e := funext fun i ↦ by simp [b]
  have hsub_e' : P.subtype ∘ (b' : Fin p → P) = e' := funext fun i ↦ by simp [b', v']
  have hmap : exteriorPower.ιMulti ℝ p (b' : Fin p → P) =
      b.toBasis.det (b' : Fin p → P) • exteriorPower.ιMulti ℝ p (b : Fin p → P) := by
    refine (b.toBasis.exteriorPower p).ext_elem fun s ↦ ?_
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, exteriorPower.basis_repr_apply,
      exteriorPower.basis_repr_apply, exteriorPower.ιMultiDual_apply_ιMulti,
      exteriorPower.ιMultiDual_apply_ιMulti]
    have hemb : ∀ j : Fin p, Set.powersetCard.ofFinEmbEquiv.symm s j = j := fun j ↦ by
      have hf := (Set.powersetCard.ofFinEmbEquiv.symm s).strictMono
      apply le_antisymm _ (hf.id_le j)
      by_contra hlt; push Not at hlt
      have hinc : ∀ k : ℕ, (hk : j.1 + k < p) →
          j.1 + 1 + k ≤ (Set.powersetCard.ofFinEmbEquiv.symm s ⟨j.1 + k, hk⟩).1 := by
        intro k; induction k with
        | zero =>
          intro hk
          simpa [show (⟨j.1 + 0, hk⟩ : Fin p) = j from Fin.ext (Nat.add_zero j.1)] using
            Nat.succ_le_of_lt hlt
        | succ k ih =>
          intro hk
          exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt (hf (by simp [Fin.lt_def])))
      have hlast := hinc (p - 1 - j.1) (by omega)
      have hltp := (Set.powersetCard.ofFinEmbEquiv.symm s ⟨j.1 + (p - 1 - j.1), by omega⟩).2
      omega
    have hmat_b : (Matrix.of fun i j : Fin p ↦
        b.toBasis.coord (Set.powersetCard.ofFinEmbEquiv.symm s j) (b i)) = 1 := by
      ext i j
      rw [Matrix.of_apply, hemb, Matrix.one_apply, Module.Basis.coord_apply,
        ← OrthonormalBasis.coe_toBasis, Module.Basis.repr_self, Finsupp.single_apply, eq_comm]
    have hmat_b' : (Matrix.of fun i j : Fin p ↦
        b.toBasis.coord (Set.powersetCard.ofFinEmbEquiv.symm s j) (b' i)) =
        Matrix.transpose (b.toBasis.toMatrix (b' : Fin p → P)) := by
      ext i j
      rw [Matrix.of_apply, hemb, Matrix.transpose_apply, Module.Basis.coord_apply,
        Module.Basis.toMatrix_apply]
    rw [hmat_b, hmat_b', Matrix.det_one, mul_one, Matrix.det_transpose, Module.Basis.det_apply]
  have hpush := congrArg (exteriorPower.map p P.subtype) hmap
  simp only [exteriorPower.map_apply_ιMulti, map_smul, hsub_e, hsub_e'] at hpush
  rcases b.det_to_matrix_orthonormalBasis_real b' with h1 | hm1
  · exact Or.inl (by simpa [h1] using hpush)
  · exact Or.inr (by simpa [hm1] using hpush)

end ExteriorAlgebraic

/-! ### 2. Flow pushforward and pointwise second variation -/

section FlowVariationDefs

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Pushforward of a `p`-vector at `x` along the time-`t` map of the maximal flow of `V`. -/
def exteriorFlowPushforward (p : ℕ) (V : Π y : M, TangentSpace I y) (t : ℝ) (x : M) :
    ⋀[ℝ]^p (TangentSpace I x) →ₗ[ℝ] ⋀[ℝ]^p (TangentSpace I (flowOf V t x)) :=
  exteriorPower.map p (mfderiv I I (flowOf V t) x).toLinearMap

/-- Unfolding identity for `exteriorFlowPushforward`. -/
theorem exteriorFlowPushforward_def (p : ℕ) (V : Π y : M, TangentSpace I y) (t : ℝ) (x : M) :
    exteriorFlowPushforward I p V t x =
      exteriorPower.map p (mfderiv I I (flowOf V t) x).toLinearMap := (rfl)

/-- Action of `exteriorFlowPushforward` on a simple `p`-vector `ιMulti ℝ p v`. -/
@[simp] theorem exteriorFlowPushforward_ιMulti (p : ℕ) (V : Π y : M, TangentSpace I y)
    (t : ℝ) (x : M) (v : Fin p → TangentSpace I x) :
    exteriorFlowPushforward I p V t x (exteriorPower.ιMulti ℝ p v) =
      exteriorPower.ιMulti ℝ p (fun i ↦ mfderiv I I (flowOf V t) x (v i)) := by
  simp [exteriorFlowPushforward_def, Function.comp_def]

variable [RiemannianBundle (fun y : M ↦ TangentSpace I y)]

/-- Pointwise second variation `Q_ξ(V) = d²/dt²|_{t = 0} ‖(φ_t^V)_* ξ‖` of the exterior norm
of a `p`-vector `ξ ∈ ⋀[ℝ]^p (T_x M)` under the flow of `V`. -/
def exteriorSecondVariation (p : ℕ) (V : Π y : M, TangentSpace I y) (x : M)
    (ξ : ⋀[ℝ]^p (TangentSpace I x)) : ℝ :=
  deriv (deriv fun t ↦ exteriorNorm p (exteriorFlowPushforward I p V t x ξ)) 0

/-- Unfolding identity for `exteriorSecondVariation`. -/
theorem exteriorSecondVariation_def (p : ℕ) (V : Π y : M, TangentSpace I y) (x : M)
    (ξ : ⋀[ℝ]^p (TangentSpace I x)) :
    exteriorSecondVariation I p V x ξ =
      deriv (deriv fun t ↦ exteriorNorm p (exteriorFlowPushforward I p V t x ξ)) 0 := (rfl)

/-- Sign invariance `Q_{-ξ}(V) = Q_ξ(V)` of the pointwise second variation. -/
@[simp] theorem exteriorSecondVariation_neg (p : ℕ) (V : Π y : M, TangentSpace I y) (x : M)
    (ξ : ⋀[ℝ]^p (TangentSpace I x)) :
    exteriorSecondVariation I p V x (-ξ) = exteriorSecondVariation I p V x ξ := by
  simp only [exteriorSecondVariation_def, map_neg, exteriorNorm_neg]

/-- Two orthonormal `p`-frames spanning the same subspace yield the same exterior norm under
the flow pushforward at every time `t`. -/
theorem exteriorNorm_exteriorFlowPushforward_congr_span {p : ℕ}
    (V : Π y : M, TangentSpace I y) (t : ℝ) (x : M) {e e' : Fin p → TangentSpace I x}
    (he : Orthonormal ℝ e) (he' : Orthonormal ℝ e')
    (hspan : Submodule.span ℝ (Set.range e) = Submodule.span ℝ (Set.range e')) :
    exteriorNorm p (exteriorFlowPushforward I p V t x (exteriorPower.ιMulti ℝ p e')) =
      exteriorNorm p (exteriorFlowPushforward I p V t x (exteriorPower.ιMulti ℝ p e)) := by
  rcases ιMulti_orthonormal_eq_pm he he' hspan with h | h <;> simp [h]

/-- Plane invariance: any two orthonormal `p`-frames spanning the same subspace `P` have the
same pointwise second variation `Q_ξ(V)`. -/
theorem exteriorSecondVariation_congr_span {p : ℕ}
    (V : Π y : M, TangentSpace I y) (x : M) {e e' : Fin p → TangentSpace I x}
    (he : Orthonormal ℝ e) (he' : Orthonormal ℝ e')
    (hspan : Submodule.span ℝ (Set.range e) = Submodule.span ℝ (Set.range e')) :
    exteriorSecondVariation I p V x (exteriorPower.ιMulti ℝ p e') =
      exteriorSecondVariation I p V x (exteriorPower.ιMulti ℝ p e) := by
  rcases ιMulti_orthonormal_eq_pm he he' hspan with h | h <;> simp [h]

/-- The pointwise second variation `Q_P(V)` of an unoriented subspace `P ≤ T_x M`, defined as
`Q_ξ(V)` for any (equivalently, every) orthonormal basis `e` of `P`. -/
def subspaceSecondVariation [FiniteDimensional ℝ E]
    (V : Π y : M, TangentSpace I y) (x : M) (P : Submodule ℝ (TangentSpace I x)) : ℝ :=
  exteriorSecondVariation I (Module.finrank ℝ P) V x
    (exteriorPower.ιMulti ℝ (Module.finrank ℝ P) (fun i ↦ (stdOrthonormalBasis ℝ P i : _)))

/-- Unfolding identity for `subspaceSecondVariation`. -/
theorem subspaceSecondVariation_def [FiniteDimensional ℝ E]
    (V : Π y : M, TangentSpace I y) (x : M) (P : Submodule ℝ (TangentSpace I x)) :
    subspaceSecondVariation I V x P =
      exteriorSecondVariation I (Module.finrank ℝ P) V x
        (exteriorPower.ιMulti ℝ (Module.finrank ℝ P)
          (fun i ↦ (stdOrthonormalBasis ℝ P i : _))) := (rfl)

/-- `subspaceSecondVariation I V x P` equals `exteriorSecondVariation I p V x (ιMulti e)` for
every orthonormal `p`-frame `e` spanning `P`. -/
theorem subspaceSecondVariation_eq_of_orthonormal [FiniteDimensional ℝ E]
    (V : Π y : M, TangentSpace I y) (x : M) (P : Submodule ℝ (TangentSpace I x))
    {p : ℕ} {e : Fin p → TangentSpace I x} (he : Orthonormal ℝ e)
    (hspan : Submodule.span ℝ (Set.range e) = P) :
    subspaceSecondVariation I V x P =
      exteriorSecondVariation I p V x (exteriorPower.ιMulti ℝ p e) := by
  have hdim : Module.finrank ℝ P = p := by
    rw [← hspan, finrank_span_eq_card he.linearIndependent, Fintype.card_fin]
  subst hdim; rw [subspaceSecondVariation_def]
  have hb_orth : Orthonormal ℝ (fun i : Fin (Module.finrank ℝ P) ↦
      ((stdOrthonormalBasis ℝ P i : P) : TangentSpace I x)) :=
    orthonormal_iff_ite.mpr fun i j ↦ by
      simpa using (orthonormal_iff_ite.mp (stdOrthonormalBasis ℝ P).orthonormal) i j
  have hb_span : Submodule.span ℝ (Set.range fun i : Fin (Module.finrank ℝ P) ↦
      ((stdOrthonormalBasis ℝ P i : P) : TangentSpace I x)) = P := by
    change Submodule.span ℝ (Set.range (P.subtype ∘ (stdOrthonormalBasis ℝ P : _ → P))) = P
    rw [Set.range_comp, ← Submodule.map_span, ← OrthonormalBasis.coe_toBasis,
      (stdOrthonormalBasis ℝ P).toBasis.span_eq, Submodule.map_top, Submodule.range_subtype]
  exact exteriorSecondVariation_congr_span I V x he hb_orth (hspan.trans hb_span.symm)

end FlowVariationDefs

/-! ### 3. Matrix second-derivative helper and Lawson–Simons pointwise formula -/

section PointwiseFormula

/-- Second derivative at `t = 0` of `t ↦ √(det G(t))` when `G(0) = 1`, `G'(0) = A`,
`G''(0) = B`. -/
private theorem hasDerivAt_deriv_sqrt_det_at_one {p : ℕ}
    {G G' : ℝ → Matrix (Fin p) (Fin p) ℝ} {B : Matrix (Fin p) (Fin p) ℝ}
    (hG : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt G (G' t) t)
    (hG0 : G 0 = 1) (hG' : HasDerivAt G' B 0) :
    HasDerivAt (deriv fun t ↦ Real.sqrt (G t).det)
      ((1 / 2 : ℝ) * B.trace - (1 / 2 : ℝ) * (G' 0 * G' 0).trace +
        (1 / 4 : ℝ) * (G' 0).trace ^ 2) 0 := by
  open Matrix.Norms.Operator in
  have hdet0 : (G 0).det = 1 := by rw [hG0, Matrix.det_one]
  have hdet0_pos : (0 : ℝ) < (G 0).det := by rw [hdet0]; exact zero_lt_one
  have hG_cont : ContinuousAt G 0 := hG.self_of_nhds.continuousAt
  have hdet_pos : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < (G t).det :=
    ((Matrix.differentiable_det (G 0)).continuousAt.comp hG_cont).eventually
      (isOpen_Ioi.mem_nhds hdet0_pos)
  have hinv_diff : HasDerivAt (fun t ↦ (G t)⁻¹) (-(G' 0)) 0 := by
    have hu : IsUnit (G 0) := by rw [hG0]; exact isUnit_one
    have hring := (hasFDerivAt_ringInverse (𝕜 := ℝ) hu.unit).comp_hasDerivAt 0 hG.self_of_nhds
    have hev : (fun t ↦ (G t)⁻¹) =ᶠ[𝓝 (0 : ℝ)] Ring.inverse ∘ G := by
      filter_upwards with t
      exact Matrix.nonsing_inv_eq_ringInverse (G t)
    refine (hring.congr_of_eventuallyEq hev).congr_deriv ?_
    have hunit_inv :
        ((hu.unit⁻¹ : (Matrix (Fin p) (Fin p) ℝ)ˣ) : Matrix (Fin p) (Fin p) ℝ) = 1 := by
      have h1 : hu.unit = 1 := Units.ext (by simpa [IsUnit.unit_spec] using hG0)
      simp [h1]
    simp [ContinuousLinearMap.mulLeftRight_apply, hunit_inv]
  have hprod : HasDerivAt (fun t ↦ G' t * (G t)⁻¹) (B - G' 0 * G' 0) 0 := by
    have h := hG'.mul hinv_diff
    rw [hG0, inv_one, Matrix.mul_one, Matrix.mul_neg, ← sub_eq_add_neg] at h
    exact h
  have htr : HasDerivAt (fun t ↦ (G' t * (G t)⁻¹).trace) (B - G' 0 * G' 0).trace 0 :=
    hprod.matrix_trace
  have h2 := Matrix.hasDerivAt_deriv_abs_det_rpow (r := (1 / 2 : ℝ)) hG
    (by rw [hdet0]; exact one_ne_zero) htr
  have hsqrt_ev : (fun t ↦ Real.sqrt (G t).det) =ᶠ[𝓝 (0 : ℝ)]
      fun t ↦ |(G t).det| ^ (1 / 2 : ℝ) := by
    filter_upwards [hdet_pos] with t ht
    rw [abs_of_pos ht, Real.sqrt_eq_rpow]
  have hderiv_ev : deriv (fun t ↦ Real.sqrt (G t).det) =ᶠ[𝓝 (0 : ℝ)]
      deriv (fun t ↦ |(G t).det| ^ (1 / 2 : ℝ)) :=
    hsqrt_ev.deriv
  refine (h2.congr_of_eventuallyEq hderiv_ev).congr_deriv ?_
  rw [hG0, inv_one, Matrix.mul_one, Matrix.det_one, abs_one, Real.one_rpow, mul_one,
    Matrix.trace_sub]
  ring

/-- Helper converting entrywise derivatives into `HasDerivAt` for a matrix-valued curve
under the operator norm. -/
private theorem hasDerivAt_matrix_of_entries {p : ℕ}
    {f : ℝ → Matrix (Fin p) (Fin p) ℝ} {f' : Matrix (Fin p) (Fin p) ℝ} {t : ℝ}
    (h : ∀ i j : Fin p, HasDerivAt (fun s ↦ f s i j) (f' i j) t) :
    open Matrix.Norms.Operator in
    HasDerivAt f f' t := by
  open Matrix.Norms.Operator in
  let e : (Fin p → Fin p → ℝ) ≃L[ℝ] Matrix (Fin p) (Fin p) ℝ :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := Matrix.of
        invFun := fun A i j ↦ A i j
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have hpi : HasDerivAt (fun s i j ↦ f s i j) (fun i j ↦ f' i j) t :=
    hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ h i j
  exact e.hasFDerivAt.comp_hasDerivAt t hpi

/-- Helper lemma: inner products at two equal base points `y = x` agree on equal model vectors. -/
private theorem inner_tangentSpace_congr_base
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
    {y x : M} (hyx : y = x)
    (v₁ w₁ : TangentSpace I y) (v₂ w₂ : TangentSpace I x)
    (hv : HEq v₁ v₂) (hw : HEq w₁ w₂) :
    inner ℝ v₁ w₁ = inner ℝ v₂ w₂ := by
  subst hyx
  rw [eq_of_heq hv, eq_of_heq hw]

/-- Parseval identity for a vector `v` in a finite-dimensional real inner product space with
an orthonormal `p`-frame `e` and an orthonormal basis `f` of `(span (range e))ᗮ`. -/
private theorem inner_self_eq_sum_orthonormal_add_orthogonal {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {p q : ℕ}
    {e : Fin p → W} (he : Orthonormal ℝ e)
    (f : OrthonormalBasis (Fin q) ℝ (Submodule.span ℝ (Set.range e))ᗮ) (v : W) :
    ⟪v, v⟫ = (∑ j : Fin p, ⟪v, e j⟫ ^ 2) + (∑ α : Fin q, ⟪v, (f α : W)⟫ ^ 2) := by
  let g : Fin p ⊕ Fin q → W := Sum.elim e (fun α : Fin q ↦ (f α : W))
  have hfull_orth : Orthonormal ℝ g := by
    rw [orthonormal_iff_ite]
    intro a b
    rcases a with i | α <;> rcases b with j | β
    · simpa [g] using (orthonormal_iff_ite.mp he) i j
    · simp only [g, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ↓reduceIte]
      exact Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (Set.mem_range_self i))
        (f β).2
    · simp only [g, Sum.elim_inr, Sum.elim_inl, reduceCtorEq, ↓reduceIte]
      rw [real_inner_comm]
      exact Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (Set.mem_range_self j))
        (f α).2
    · simp only [g, Sum.elim_inr, Sum.inr.injEq]
      simpa [Submodule.coe_inner] using (orthonormal_iff_ite.mp f.orthonormal) α β
  have hfull_span : Submodule.span ℝ (Set.range g) = ⊤ := by
    let P : Submodule ℝ W := Submodule.span ℝ (Set.range e)
    rw [eq_top_iff]
    intro w _
    rw [← Submodule.starProjection_add_starProjection_orthogonal (K := P) w]
    refine Submodule.add_mem _ ?_ ?_
    · refine Submodule.span_le.mpr ?_ (Submodule.starProjection_apply_mem P w)
      rintro _ ⟨j, rfl⟩
      exact Submodule.subset_span ⟨Sum.inl j, rfl⟩
    · have hwQ : Pᗮ.starProjection w ∈ Pᗮ := Submodule.starProjection_apply_mem Pᗮ w
      have hfq : Submodule.span ℝ (Set.range fun α : Fin q ↦ (f α : W)) = Pᗮ := by
        have hc : (fun α : Fin q ↦ (f α : W)) = Pᗮ.subtype ∘ (f : Fin q → Pᗮ) := rfl
        rw [hc, Set.range_comp, ← Submodule.map_span, ← OrthonormalBasis.coe_toBasis,
          f.toBasis.span_eq, Submodule.map_top, Submodule.range_subtype]
      have hle : Submodule.span ℝ (Set.range fun α : Fin q ↦ (f α : W)) ≤
          Submodule.span ℝ (Set.range g) := by
        rw [Submodule.span_le]
        rintro _ ⟨α, rfl⟩
        exact Submodule.subset_span ⟨Sum.inr α, rfl⟩
      exact hle (hfq.symm ▸ hwQ)
  let b : Module.Basis (Fin p ⊕ Fin q) ℝ W :=
    Module.Basis.mk hfull_orth.linearIndependent hfull_span.ge
  let B : OrthonormalBasis (Fin p ⊕ Fin q) ℝ W :=
    b.toOrthonormalBasis (by simpa [b] using hfull_orth)
  have hB_apply : ∀ z, B z = g z := fun z ↦ by simp [B, b]
  rw [real_inner_self_eq_norm_sq, ← B.sum_sq_inner_right v, Fintype.sum_sum_type]
  congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by rw [hB_apply, real_inner_comm]; rfl

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [I.Boundaryless]
  [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
  [IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y)]

/-- For a smooth vector field `V` and a tangent vector `u ∈ T_x M`, the pushed-forward vector
`W(t) = d(φ_t^V)_x u` along the trajectory `γ(t) = φ_t^V(x)` is smooth near `t = 0` and has
first covariant derivative `∇_u V` and second covariant derivative `∇_u (∇_V V) + R(V_x, u) V_x`
at `t = 0`. -/
private theorem alongCurve_mfderiv_flowOf_zero
    {V : Π y : M, TangentSpace I y}
    (hV : ContMDiff I I.tangent ∞ (fun y ↦ (⟨y, V y⟩ : TangentBundle I M)))
    (x : M) (u : TangentSpace I x) :
    let cov := leviCivitaConnection I M
    let γ : ℝ → M := fun t ↦ flowOf V t x
    let W : ∀ t : ℝ, TangentSpace I (γ t) := fun t ↦ mfderiv I I (flowOf V t) x u
    ContMDiffAt 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (γ t) (W t)) 0 ∧
      HEq (alongCurve cov γ W 0) (cov V x u) ∧
      HEq (alongCurve cov γ (alongCurve cov γ W) 0)
        (cov (fun y ↦ cov V y (V y)) x u + cov.curvatureTensor x (V x) u (V x)) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨α, hα0, hα_smooth, hα_vel⟩ :=
    exists_contMDiffAt_curveVelocity_eq (I := I) (n := ∞) (by simp) x u 0
  subst hα0
  let cov := leviCivitaConnection I M
  have htor : cov.IsTorsionFree :=
    (isTorsionFree_iff_torsion_eq_zero _).2 (torsion_leviCivitaConnection_eq_zero I)
  have hV1 : CMDiff 1 (fun y ↦ (⟨y, V y⟩ : TangentBundle I M)) := hV.of_le (by simp)
  have hV_top : CMDiff (⊤ : ℕ∞) (fun y ↦ (⟨y, V y⟩ : TangentBundle I M)) := hV
  let F : ℝ → ℝ → M := fun s t ↦ flowOf V t (α s)
  have hdom0 : ((0 : ℝ), α 0) ∈ flowDomain V := mem_flowDomain_zero hV1 (α 0)
  have hF_smooth : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, 0) := by
    have hsnd : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (Prod.snd : ℝ × ℝ → ℝ) (0, 0) :=
      (contMDiff_iff_contDiff.mpr contDiff_snd).contMDiffAt
    have hfst : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (Prod.fst : ℝ × ℝ → ℝ) (0, 0) :=
      (contMDiff_iff_contDiff.mpr contDiff_fst).contMDiffAt
    exact contMDiffAt_flowOf_comp (I := I) (n := (⊤ : ℕ∞)) (by simp) hV_top
      (J := 𝓘(ℝ, ℝ × ℝ)) (τ := Prod.snd) (f := fun z : ℝ × ℝ ↦ α z.1)
      hsnd (hα_smooth.comp (0, 0) hfst) hdom0
  have hF_open : IsOpen {z : ℝ × ℝ | ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 3 (fun q : ℝ × ℝ ↦ F q.1 q.2) z} :=
    isOpen_iff_mem_nhds.mpr fun _ hz ↦ (contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp hz
  have hdom_nhds : ∀ᶠ z : ℝ × ℝ in 𝓝 ((0 : ℝ), (0 : ℝ)), (z.2, α z.1) ∈ flowDomain V := by
    have hα_cont : ContinuousAt (fun z : ℝ × ℝ ↦ α z.1) ((0 : ℝ), (0 : ℝ)) :=
      ContinuousAt.comp (g := α) (f := Prod.fst) hα_smooth.continuousAt continuous_fst.continuousAt
    have hcont : ContinuousAt (fun z : ℝ × ℝ ↦ (z.2, α z.1)) ((0 : ℝ), (0 : ℝ)) :=
      continuous_snd.continuousAt.prodMk hα_cont
    exact hcont.preimage_mem_nhds ((isOpen_flowDomain hV1).mem_nhds hdom0)
  obtain ⟨U, T, hUo, hTo, h0U, h0T, hUT⟩ :=
    isOpen_prod_iff.mp
      (hF_open.inter (isOpen_interior (s := {z : ℝ × ℝ | (z.2, α z.1) ∈ flowDomain V})))
      0 0 ⟨hF_smooth.of_le (by simp), mem_interior_iff_mem_nhds.mpr hdom_nhds⟩
  have hUT_dom : ∀ {s t : ℝ}, s ∈ U → t ∈ T → (t, α s) ∈ flowDomain V := by
    intro s t hs ht
    have hmem : (s, t) ∈ {z : ℝ × ℝ | (z.2, α z.1) ∈ flowDomain V} :=
      interior_subset (hUT ⟨hs, ht⟩).2
    exact hmem
  have hUT_smooth : ∀ {s t : ℝ}, s ∈ U → t ∈ T →
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 3 (fun q : ℝ × ℝ ↦ F q.1 q.2) (s, t) :=
    fun hs ht ↦ (hUT ⟨hs, ht⟩).1
  let Ws : ∀ s t : ℝ, TangentSpace I (F s t) := fun s t ↦ curveVelocity I (fun r ↦ F r t) s
  let γ : ℝ → M := F 0
  let W : ∀ t : ℝ, TangentSpace I (γ t) := fun t ↦ mfderiv I I (flowOf V t) (α 0) u
  have hWs0_eq : ∀ t ∈ T, Ws 0 t = W t := fun t ht ↦ by
    have hflow_diff : MDifferentiableAt I I (flowOf V t) (α 0) :=
      (contMDiffAt_flowOf_comp le_rfl hV1 contMDiffAt_const contMDiffAt_id
        (hUT_dom h0U ht)).mdifferentiableAt one_ne_zero
    have hα_diff : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I α Set.univ 0 :=
      (hα_smooth.mdifferentiableAt (by simp)).mdifferentiableWithinAt
    have hvel := curveVelocityWithin_map (f := flowOf V t) (γ := α) (s := Set.univ) (t := 0)
      hflow_diff uniqueDiffWithinAt_univ hα_diff
    rw [curveVelocityWithin_univ, curveVelocityWithin_univ, hα_vel] at hvel
    exact hvel
  have hWs_smooth : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I.tangent ∞
      (fun z : ℝ × ℝ ↦ TotalSpace.mk' E (F z.1 z.2) (Ws z.1 z.2)) (0, 0) := by
    have hswap : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun z : ℝ × ℝ ↦ (z.2, z.1)) :=
      contMDiff_iff_contDiff.mpr (by fun_prop)
    have hF_swap : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ (fun z : ℝ × ℝ ↦ F z.2 z.1) (0, 0) :=
      hF_smooth.comp (0, 0) hswap.contMDiffAt
    exact (hF_swap.contMDiffAt_curveVelocity_snd (f := fun a b ↦ F b a) (m := ∞)
      (by simp)).comp (0, 0) hswap.contMDiffAt
  have hW_smooth : ContMDiffAt 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t ↦ TotalSpace.mk' E (γ t) (W t)) 0 := by
    have hslice : ContMDiffAt 𝓘(ℝ, ℝ) I.tangent ∞
        (fun t ↦ TotalSpace.mk' E (F 0 t) (Ws 0 t)) 0 :=
      hWs_smooth.comp 0
        (contMDiff_iff_contDiff.mpr (contDiff_prodMk_right (n := ∞) (0 : ℝ))).contMDiffAt
    refine hslice.congr_of_eventuallyEq ?_
    filter_upwards [hTo.mem_nhds h0T] with t ht
    exact congrArg (TotalSpace.mk' E (γ t)) (hWs0_eq t ht).symm
  have hF_vel : ∀ {s t : ℝ}, s ∈ U → t ∈ T → curveVelocity I (F s) t = V (F s t) := by
    intro s t hs ht
    exact curveVelocity_flowOf hV1 (hUT_dom hs ht)
  have hDtWs : ∀ {s t : ℝ}, s ∈ U → t ∈ T →
      alongCurve cov (F s) (Ws s) t = cov V (F s t) (Ws s t) := by
    intro s t hs ht
    exact alongCurve_curveVelocity_eq_covariantDerivative cov htor
      ((hUT_smooth hs ht).of_le (by norm_num))
      ((hV (F s t)).mdifferentiableAt (by simp))
      (Filter.Eventually.mono (hUo.mem_nhds hs) fun r hr ↦ hF_vel hr ht)
  have hDtW0_heq : HEq (alongCurve cov γ W 0) (cov V (α 0) u) := by
    have h1 := hDtWs h0U h0T
    have hcongr : alongCurve cov (F 0) (Ws 0) 0 = alongCurve cov γ W 0 :=
      alongCurve_congr cov γ (Ws 0) (Filter.Eventually.mono (hTo.mem_nhds h0T) hWs0_eq)
    rw [hcongr, hWs0_eq 0 h0T] at h1
    rw [h1]
    have hflow0 : (flowOf V 0 : M → M) = id := funext (flowOf_zero V)
    change HEq (cov V (flowOf V 0 (α 0)) (mfderiv I I (flowOf V 0) (α 0) u)) (cov V (α 0) u)
    rw [hflow0]
    simp [mfderiv_id]
  have hDtDtW0_heq : HEq (alongCurve cov γ (alongCurve cov γ W) 0)
      (cov (fun y ↦ cov V y (V y)) (α 0) u + cov.curvatureTensor (α 0) (V (α 0)) u (V (α 0))) := by
    let G : ℝ → ℝ → M := fun t s ↦ F s t
    let Vt : ∀ t s : ℝ, TangentSpace I (G t s) := fun t s ↦ curveVelocity I (fun q ↦ G q s) t
    have hVt_eq : ∀ {s t : ℝ}, s ∈ U → t ∈ T → Vt t s = V (G t s) := by
      intro s t hs ht
      exact hF_vel hs ht
    have hVt_smooth : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I.tangent 2
        (fun z : ℝ × ℝ ↦ TotalSpace.mk' E (G z.1 z.2) (Vt z.1 z.2)) (0, 0) := by
      have hG_smooth : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ G z.1 z.2) (0, 0) :=
        (hF_smooth.of_le (by simp)).comp (0, 0)
          (contMDiff_iff_contDiff.mpr
            (by fun_prop : ContDiff ℝ 2 fun z : ℝ × ℝ ↦ (z.2, z.1))).contMDiffAt
      have hV_comp : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I.tangent 2
          (fun z : ℝ × ℝ ↦ TotalSpace.mk' E (G z.1 z.2) (V (G z.1 z.2))) (0, 0) :=
        ((hV.of_le (by simp) (G 0 0)).comp (0, 0) hG_smooth)
      refine hV_comp.congr_of_eventuallyEq ?_
      filter_upwards [(hTo.prod hUo).mem_nhds ⟨h0T, h0U⟩] with z hz
      exact congrArg (TotalSpace.mk' E (G z.1 z.2)) (hVt_eq hz.2 hz.1)
    have hcomm := alongCurve_alongCurve_sub_alongCurve_alongCurve cov (f := G) (W := Vt)
      (u := 0) (v := 0) hVt_smooth
    have hDsVt : ∀ t ∈ T, alongCurve cov (G t) (Vt t) 0 = alongCurve cov γ W t := fun t ht ↦ by
      have h1 : alongCurve cov (G t) (Vt t) 0 =
          alongCurve cov (fun r ↦ F r t) (fun r ↦ V (F r t)) 0 :=
        alongCurve_congr cov (G t) _
          (Filter.Eventually.mono (hUo.mem_nhds h0U) fun r hr ↦ hVt_eq hr ht)
      have hGt_diff : MDifferentiableAt 𝓘(ℝ, ℝ) I (G t) 0 := by
        have hinj : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) 3 (fun r : ℝ ↦ (r, t)) (0 : ℝ) :=
          (contMDiff_iff_contDiff.mpr (contDiff_prodMk_left (n := 3) t)).contMDiffAt
        exact ((hUT_smooth h0U ht).comp 0 hinj).mdifferentiableAt (by norm_num)
      have hpull : alongCurve cov (fun r ↦ F r t) (fun r ↦ V (F r t)) 0 =
          cov V (F 0 t) (Ws 0 t) :=
        alongCurve_pullback cov (fun r ↦ F r t) V (hasMFDerivAt_curveVelocity hGt_diff)
          ((hV (F 0 t)).mdifferentiableAt (by simp))
      have hcongr : alongCurve cov (F 0) (Ws 0) t = alongCurve cov γ W t :=
        alongCurve_congr cov γ (Ws 0) (Filter.Eventually.mono (hTo.mem_nhds ht) hWs0_eq)
      rw [h1, hpull, ← hDtWs h0U ht, hcongr]
    have hLHS1 : alongCurve cov (fun q ↦ G q 0) (fun q ↦ alongCurve cov (G q) (Vt q) 0) 0 =
        alongCurve cov γ (alongCurve cov γ W) 0 :=
      alongCurve_congr cov γ _ (Filter.Eventually.mono (hTo.mem_nhds h0T) hDsVt)
    have hG0 : G 0 = α := funext fun r ↦ flowOf_zero V (α r)
    have hDtVt_heq : ∀ s ∈ U,
        HEq (alongCurve cov (fun q ↦ G q s) (fun q ↦ Vt q s) 0) (cov V (α s) (V (α s))) :=
      fun s hs ↦ by
        have h1 : alongCurve cov (fun q ↦ G q s) (fun q ↦ Vt q s) 0 =
            alongCurve cov (F s) (fun q ↦ V (F s q)) 0 :=
          alongCurve_congr cov (F s) _
            (Filter.Eventually.mono (hTo.mem_nhds h0T) fun q hq ↦ hVt_eq hs hq)
        have hFs_diff : MDifferentiableAt 𝓘(ℝ, ℝ) I (F s) 0 := by
          have hinj : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) 3 (fun q : ℝ ↦ (s, q)) (0 : ℝ) :=
            (contMDiff_iff_contDiff.mpr (contDiff_prodMk_right (n := 3) s)).contMDiffAt
          exact ((hUT_smooth hs h0T).comp 0 hinj).mdifferentiableAt (by norm_num)
        have hpull := alongCurve_pullback cov (F s) V (hasMFDerivAt_curveVelocity hFs_diff)
          ((hV (F s 0)).mdifferentiableAt (by simp))
        rw [h1, hpull, hF_vel hs h0T]
        have hfl : (flowOf V 0 : M → M) = id := funext (flowOf_zero V)
        change HEq (cov V (flowOf V 0 (α s)) (V (flowOf V 0 (α s)))) (cov V (α s) (V (α s)))
        rw [hfl]
        rfl
    have hLHS2_heq :
        HEq (alongCurve cov (G 0) (fun r ↦ alongCurve cov (fun q ↦ G q r) (fun q ↦ Vt q r) 0) 0)
          (cov (fun y ↦ cov V y (V y)) (α 0) u) := by
      have hVV_smooth : ContMDiff I I.tangent ∞ (fun y ↦ TotalSpace.mk' E y (cov V y (V y))) :=
        cov.contMDiff_apply hV hV
      have hpull := alongCurve_pullback cov α (fun y ↦ cov V y (V y))
        (hasMFDerivAt_curveVelocity (hα_smooth.mdifferentiableAt (by simp)))
        ((hVV_smooth (α 0)).mdifferentiableAt (by simp))
      rw [hα_vel] at hpull
      rw [← hpull]
      let W₁ : ∀ r : ℝ, TangentSpace I (G 0 r) :=
        fun r ↦ alongCurve cov (fun q ↦ G q r) (fun q ↦ Vt q r) 0
      let W₂ : ∀ r : ℝ, TangentSpace I (α r) := fun r ↦ cov V (α r) (V (α r))
      suffices ∀ (β : ℝ → M) (hβα : β = α) (Z : ∀ r : ℝ, TangentSpace I (β r)),
          (∀ s ∈ U, HEq (Z s) (W₂ s)) → HEq (alongCurve cov β Z 0) (alongCurve cov α W₂ 0) by
        exact this (G 0) hG0 W₁ hDtVt_heq
      rintro β rfl Z hZ
      exact heq_of_eq (alongCurve_congr cov β Z
        (Filter.Eventually.mono (hUo.mem_nhds h0U) fun s hs ↦ eq_of_heq (hZ s hs)))
    have hcurv_heq :
        HEq (cov.curvatureTensor (G 0 0) (curveVelocity I (fun q ↦ G q 0) 0)
          (curveVelocity I (G 0) 0) (Vt 0 0))
          (cov.curvatureTensor (α 0) (V (α 0)) u (V (α 0))) := by
      rw [hF_vel h0U h0T, hVt_eq h0U h0T]
      suffices ∀ (β : ℝ → M), β = α →
          HEq (cov.curvatureTensor (β 0) (V (β 0)) (curveVelocity I β 0) (V (β 0)))
            (cov.curvatureTensor (α 0) (V (α 0)) u (V (α 0))) by
        exact this (G 0) hG0
      rintro β rfl
      rw [hα_vel]
    rw [hLHS1] at hcomm
    have hEq := sub_eq_iff_eq_add'.mp hcomm
    rw [hEq]
    suffices ∀ {y z : M} (hyz : y = z) (a₁ b₁ : TangentSpace I y) (a₂ b₂ : TangentSpace I z),
        HEq a₁ a₂ → HEq b₁ b₂ → HEq (a₁ + b₁) (a₂ + b₂) by
      exact this (flowOf_zero V (α 0)) _ _ _ _ hLHS2_heq hcurv_heq
    rintro y z rfl a₁ b₁ a₂ b₂ ha hb
    rw [eq_of_heq ha, eq_of_heq hb]
  exact ⟨hW_smooth, hDtW0_heq, hDtDtW0_heq⟩

/-- **Lawson–Simons pointwise second variation formula.** For a smooth vector field `V` on a
smooth boundaryless Riemannian manifold `M`, an orthonormal `p`-frame `e` at `x : M`, and an
orthonormal basis `f` of the orthogonal complement `(span (range e))ᗮ`, the pointwise second
variation `Q_ξ(V)` of `ξ = e₁ ∧ ⋯ ∧ e_p` is
`∑ i, ⟪∇_{e_i}(∇_V V), e_i⟫ + ∑ i, ⟪R(V_x, e_i) V_x, e_i⟫ + (∑ i, ⟪∇_{e_i} V, e_i⟫)²`
`- ∑ i, ∑ j, ⟪∇_{e_i} V, e_j⟫ ⟪∇_{e_j} V, e_i⟫ + ∑ i, ∑ α, ⟪∇_{e_i} V, f_α⟫²`. -/
theorem exteriorSecondVariation_ιMulti_orthonormal {p q : ℕ}
    {V : Π y : M, TangentSpace I y}
    (hV : ContMDiff I I.tangent ∞ (fun y ↦ (⟨y, V y⟩ : TangentBundle I M)))
    (x : M) {e : Fin p → TangentSpace I x} (he : Orthonormal ℝ e)
    (f : OrthonormalBasis (Fin q) ℝ (Submodule.span ℝ (Set.range e))ᗮ) :
    let cov := leviCivitaConnection I M
    exteriorSecondVariation I p V x (exteriorPower.ιMulti ℝ p e) =
      (∑ i : Fin p, ⟪cov (fun y ↦ cov V y (V y)) x (e i), e i⟫) +
      (∑ i : Fin p, ⟪cov.curvatureTensor x (V x) (e i) (V x), e i⟫) +
      (∑ i : Fin p, ⟪cov V x (e i), e i⟫) ^ 2 -
      (∑ i : Fin p, ∑ j : Fin p, ⟪cov V x (e i), e j⟫ * ⟪cov V x (e j), e i⟫) +
      (∑ i : Fin p, ∑ α : Fin q, ⟪cov V x (e i), (f α : TangentSpace I x)⟫ ^ 2) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let cov := leviCivitaConnection I M
  have hm := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have hV1 : CMDiff 1 (fun y ↦ (⟨y, V y⟩ : TangentBundle I M)) := hV.of_le (by simp)
  let γ : ℝ → M := fun t ↦ flowOf V t x
  let W : Fin p → ∀ t : ℝ, TangentSpace I (γ t) := fun i t ↦ mfderiv I I (flowOf V t) x (e i)
  have hW_info := fun i ↦ alongCurve_mfderiv_flowOf_zero hV x (e i)
  have hW_smooth : ∀ i : Fin p,
      ContMDiffAt 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (γ t) (W i t)) 0 :=
    fun i ↦ (hW_info i).1
  have hDW0 : ∀ i : Fin p, HEq (alongCurve cov γ (W i) 0) (cov V x (e i)) := fun i ↦ (hW_info i).2.1
  have hDDW0 : ∀ i : Fin p, HEq (alongCurve cov γ (alongCurve cov γ (W i)) 0)
      (cov (fun y ↦ cov V y (V y)) x (e i) + cov.curvatureTensor x (V x) (e i) (V x)) :=
    fun i ↦ (hW_info i).2.2
  have hγ0 : γ 0 = x := flowOf_zero V x
  have hW0_heq : ∀ i : Fin p, HEq (W i 0) (e i) := fun i ↦ by
    have hflow0 : (flowOf V 0 : M → M) = id := funext (flowOf_zero V)
    change HEq (mfderiv I I (flowOf V 0) x (e i)) (e i)
    rw [hflow0]
    simp [mfderiv_id]
  have hdom_open : IsOpen {t : ℝ | (t, x) ∈ flowDomain V} :=
    (isOpen_flowDomain hV1).preimage (continuous_id.prodMk continuous_const)
  have hopen_all : ∀ᶠ t in 𝓝 (0 : ℝ), (t, x) ∈ flowDomain V ∧
      ∀ i : Fin p, ContMDiffAt 𝓘(ℝ, ℝ) I.tangent 3 (fun s ↦ TotalSpace.mk' E (γ s) (W i s)) t := by
    refine Filter.Eventually.and (hdom_open.mem_nhds (mem_flowDomain_zero hV1 x)) ?_
    rw [Filter.eventually_all]
    intro i
    exact (contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp ((hW_smooth i).of_le (by simp))
  obtain ⟨T, hT_sub, hTo, h0T⟩ := _root_.mem_nhds_iff.mp hopen_all
  have hγ_mdiff : ∀ t ∈ T, MDifferentiableAt 𝓘(ℝ, ℝ) I γ t := fun t ht ↦
    mdifferentiableAt_flowOf hV1 (hT_sub ht).1
  have hW_on : ∀ i : Fin p,
      ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 3 (fun t ↦ TotalSpace.mk' E (γ t) (W i t)) T :=
    fun i t ht ↦ ((hT_sub ht).2 i).contMDiffWithinAt
  have hDW_on : ∀ i : Fin p,
      ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1
        (fun t ↦ TotalSpace.mk' E (γ t) (alongCurve cov γ (W i) t)) T :=
    fun i ↦ (contMDiffOn_alongCurveWithin_leviCivitaConnection (m := ∞) (k := ∞)
      (by simp) (by simp) hTo.uniqueDiffOn ((hW_on i).of_le (by norm_num))).congr fun t ht ↦ by
        rw [alongCurveWithin_of_mem_nhds _ _ _ (hTo.mem_nhds ht)]
  let G : ℝ → Matrix (Fin p) (Fin p) ℝ := fun t ↦ Matrix.of fun i j ↦ ⟪W i t, W j t⟫
  let G' : ℝ → Matrix (Fin p) (Fin p) ℝ := fun t ↦
    Matrix.of fun i j ↦ ⟪alongCurve cov γ (W i) t, W j t⟫ + ⟪W i t, alongCurve cov γ (W j) t⟫
  let B : Matrix (Fin p) (Fin p) ℝ := Matrix.of fun i j ↦
    ⟪alongCurve cov γ (alongCurve cov γ (W i)) 0, W j 0⟫ +
      2 * ⟪alongCurve cov γ (W i) 0, alongCurve cov γ (W j) 0⟫ +
      ⟪W i 0, alongCurve cov γ (alongCurve cov γ (W j)) 0⟫
  have hG_deriv : ∀ᶠ t in 𝓝 (0 : ℝ),
      open Matrix.Norms.Operator in HasDerivAt G (G' t) t := by
    filter_upwards [hTo.mem_nhds h0T] with t ht
    refine hasDerivAt_matrix_of_entries fun i j ↦ ?_
    have hWi_coord : DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ (W i) (γ t)) t :=
      differentiableAt_sectionCoord γ (W i) (((hT_sub ht).2 i).mdifferentiableAt (by norm_num))
        (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t))
    have hWj_coord : DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ (W j) (γ t)) t :=
      differentiableAt_sectionCoord γ (W j) (((hT_sub ht).2 j).mdifferentiableAt (by norm_num))
        (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t))
    exact hm.hasDerivAt_inner_alongCurve (hγ_mdiff t ht) hWi_coord hWj_coord
  have hG'_deriv : open Matrix.Norms.Operator in HasDerivAt G' B 0 := by
    refine hasDerivAt_matrix_of_entries fun i j ↦ ?_
    have hbase : γ 0 ∈ (trivializationAt E (TangentSpace I) (γ 0)).baseSet :=
      FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ 0)
    have hWi_coord : DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ (W i) (γ 0)) 0 :=
      differentiableAt_sectionCoord γ (W i) (((hT_sub h0T).2 i).mdifferentiableAt (by norm_num))
        hbase
    have hWj_coord : DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ (W j) (γ 0)) 0 :=
      differentiableAt_sectionCoord γ (W j) (((hT_sub h0T).2 j).mdifferentiableAt (by norm_num))
        hbase
    have hDWi_coord : DifferentiableAt ℝ
        (sectionCoord ℝ (F := E) γ (alongCurve cov γ (W i)) (γ 0)) 0 :=
      differentiableAt_sectionCoord γ (alongCurve cov γ (W i))
        (((hDW_on i 0 h0T).contMDiffAt (hTo.mem_nhds h0T)).mdifferentiableAt one_ne_zero) hbase
    have hDWj_coord : DifferentiableAt ℝ
        (sectionCoord ℝ (F := E) γ (alongCurve cov γ (W j)) (γ 0)) 0 :=
      differentiableAt_sectionCoord γ (alongCurve cov γ (W j))
        (((hDW_on j 0 h0T).contMDiffAt (hTo.mem_nhds h0T)).mdifferentiableAt one_ne_zero) hbase
    have h1 := hm.hasDerivAt_inner_alongCurve (hγ_mdiff 0 h0T) hDWi_coord hWj_coord
    have h2 := hm.hasDerivAt_inner_alongCurve (hγ_mdiff 0 h0T) hWi_coord hDWj_coord
    refine (h1.add h2).congr_deriv ?_
    simp only [B, Matrix.of_apply]
    ring
  have hG0 : G 0 = 1 := by
    ext i j
    simp only [G, Matrix.of_apply, Matrix.one_apply]
    rw [inner_tangentSpace_congr_base hγ0 (W i 0) (W j 0) (e i) (e j) (hW0_heq i) (hW0_heq j)]
    exact (orthonormal_iff_ite.mp he) i j
  have hnorm_eq : (fun t ↦ exteriorNorm p (exteriorFlowPushforward I p V t x
      (exteriorPower.ιMulti ℝ p e))) = fun t ↦ Real.sqrt (G t).det := by
    funext t
    rw [exteriorFlowPushforward_ιMulti, exteriorNorm_def, exteriorInner_ιMulti_self]
    rfl
  have h2 := hasDerivAt_deriv_sqrt_det_at_one hG_deriv hG0 hG'_deriv
  rw [exteriorSecondVariation_def, hnorm_eq, h2.deriv]
  have hinner_DW_W : ∀ i j : Fin p, ⟪alongCurve cov γ (W i) 0, W j 0⟫ = ⟪cov V x (e i), e j⟫ :=
    fun i j ↦ inner_tangentSpace_congr_base hγ0 _ _ _ _ (hDW0 i) (hW0_heq j)
  have hinner_DDW_W : ∀ i : Fin p,
      ⟪alongCurve cov γ (alongCurve cov γ (W i)) 0, W i 0⟫ =
        ⟪cov (fun y ↦ cov V y (V y)) x (e i), e i⟫ +
          ⟪cov.curvatureTensor x (V x) (e i) (V x), e i⟫ := fun i ↦ by
    rw [inner_tangentSpace_congr_base hγ0 _ _ _ _ (hDDW0 i) (hW0_heq i), inner_add_left]
  have hinner_DW_DW : ∀ i : Fin p,
      ⟪alongCurve cov γ (W i) 0, alongCurve cov γ (W i) 0⟫ =
        (∑ j : Fin p, ⟪cov V x (e i), e j⟫ ^ 2) +
          (∑ α : Fin q, ⟪cov V x (e i), (f α : TangentSpace I x)⟫ ^ 2) := fun i ↦ by
    rw [inner_tangentSpace_congr_base hγ0 _ _ _ _ (hDW0 i) (hDW0 i)]
    exact inner_self_eq_sum_orthonormal_add_orthogonal he f (cov V x (e i))
  have htr_G' : (G' 0).trace = 2 * ∑ i : Fin p, ⟪cov V x (e i), e i⟫ := by
    rw [Matrix.trace, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.diag_apply, G', Matrix.of_apply]
    rw [real_inner_comm _ (W i 0), hinner_DW_W]
    ring
  have htr_B : B.trace =
      2 * (∑ i : Fin p, ⟪cov (fun y ↦ cov V y (V y)) x (e i), e i⟫) +
      2 * (∑ i : Fin p, ⟪cov.curvatureTensor x (V x) (e i) (V x), e i⟫) +
      2 * (∑ i : Fin p, ∑ j : Fin p, ⟪cov V x (e i), e j⟫ ^ 2) +
      2 * (∑ i : Fin p, ∑ α : Fin q, ⟪cov V x (e i), (f α : TangentSpace I x)⟫ ^ 2) := by
    rw [Matrix.trace]
    have hdiag : ∀ i : Fin p, Matrix.diag B i =
        2 * ⟪cov (fun y ↦ cov V y (V y)) x (e i), e i⟫ +
        2 * ⟪cov.curvatureTensor x (V x) (e i) (V x), e i⟫ +
        2 * (∑ j : Fin p, ⟪cov V x (e i), e j⟫ ^ 2) +
        2 * (∑ α : Fin q, ⟪cov V x (e i), (f α : TangentSpace I x)⟫ ^ 2) := fun i ↦ by
      simp only [Matrix.diag_apply, B, Matrix.of_apply]
      rw [real_inner_comm (alongCurve cov γ (alongCurve cov γ (W i)) 0) (W i 0),
        hinner_DDW_W, hinner_DW_DW]
      ring
    simp_rw [hdiag, Finset.sum_add_distrib, ← Finset.mul_sum]
  have htr_G'sq : (G' 0 * G' 0).trace =
      2 * (∑ i : Fin p, ∑ j : Fin p, ⟪cov V x (e i), e j⟫ ^ 2) +
      2 * (∑ i : Fin p, ∑ j : Fin p, ⟪cov V x (e i), e j⟫ * ⟪cov V x (e j), e i⟫) := by
    rw [Matrix.trace]
    have hentry : ∀ i j : Fin p, G' 0 i j = ⟪cov V x (e i), e j⟫ + ⟪cov V x (e j), e i⟫ := by
      intro i j
      simp only [G', Matrix.of_apply]
      rw [real_inner_comm _ (W i 0), hinner_DW_W, hinner_DW_W]
    calc
      ∑ i : Fin p, Matrix.diag (G' 0 * G' 0) i
          = ∑ i : Fin p, ∑ j : Fin p, (G' 0 i j) * (G' 0 j i) := by
            simp only [Matrix.diag_apply, Matrix.mul_apply]
      _ = ∑ i : Fin p, ∑ j : Fin p,
            (⟪cov V x (e i), e j⟫ ^ 2 + ⟪cov V x (e j), e i⟫ ^ 2 +
              2 * (⟪cov V x (e i), e j⟫ * ⟪cov V x (e j), e i⟫)) := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hentry i j, hentry j i]
            ring
      _ = (∑ i : Fin p, ∑ j : Fin p, ⟪cov V x (e i), e j⟫ ^ 2) +
          (∑ i : Fin p, ∑ j : Fin p, ⟪cov V x (e j), e i⟫ ^ 2) +
          2 * (∑ i : Fin p, ∑ j : Fin p, ⟪cov V x (e i), e j⟫ * ⟪cov V x (e j), e i⟫) := by
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = 2 * (∑ i : Fin p, ∑ j : Fin p, ⟪cov V x (e i), e j⟫ ^ 2) +
          2 * (∑ i : Fin p, ∑ j : Fin p, ⟪cov V x (e i), e j⟫ * ⟪cov V x (e j), e i⟫) := by
            have hswap : (∑ i : Fin p, ∑ j : Fin p, ⟪cov V x (e j), e i⟫ ^ 2) =
                ∑ i : Fin p, ∑ j : Fin p, ⟪cov V x (e i), e j⟫ ^ 2 := Finset.sum_comm
            rw [hswap]
            ring
  rw [htr_B, htr_G'sq, htr_G']
  ring

end PointwiseFormula


section ZeroWitness

/-- **Zero-field witness:** the pointwise second variation of the zero vector field vanishes
identically for every `p`, `x`, and `ξ`. -/
@[simp]
theorem exteriorSecondVariation_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 1 M]
    [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
    (p : ℕ) (x : M) (ξ : ⋀[ℝ]^p (TangentSpace I x)) :
    exteriorSecondVariation I p (0 : Π y : M, TangentSpace I y) x ξ = 0 := by
  have h0_smooth : CMDiff 1 (fun y : M ↦ (⟨y, (0 : TangentSpace I y)⟩ : TangentBundle I M)) :=
    Bundle.contMDiff_zeroSection ℝ (TangentSpace I)
  have hflow_id : ∀ t : ℝ, (flowOf (0 : Π y : M, TangentSpace I y) t : M → M) = id := fun t ↦ by
    funext y
    exact flowOf_eq_of_isMIntegralCurve h0_smooth (isMIntegralCurve_const rfl) t
  have hconst : (fun t ↦ exteriorNorm p
      (exteriorFlowPushforward I p (0 : Π y : M, TangentSpace I y) t x ξ)) =
      fun _ ↦ exteriorNorm p ξ := by
    funext t
    have hnorm_eq : ∀ (f : M → M) (hf : f = id),
        exteriorNorm p (exteriorPower.map p (mfderiv I I f x).toLinearMap ξ) =
          exteriorNorm p ξ := by
      rintro f rfl
      simp [mfderiv_id]
    exact hnorm_eq _ (hflow_id t)
  rw [exteriorSecondVariation_def, hconst]
  simp


end ZeroWitness

end TauCeti.Manifold

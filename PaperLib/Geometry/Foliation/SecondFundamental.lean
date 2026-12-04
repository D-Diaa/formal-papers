/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Foliation.Operators

import Mathlib.Analysis.InnerProductSpace.Adjoint
import TauCeti.Geometry.Manifold.MFDeriv.ContinuousLinearMap
import TauCeti.Geometry.Manifold.MFDeriv.Inner
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Immersion
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Leafwise Second Fundamental Form, Mean Curvature, and Baxendale Divergence Identity

Extrinsic leafwise curvature geometry for a smooth distribution `D` (or foliation `F`) on a
Riemannian manifold `M` equipped with an isometric immersion `f : M → EuclideanSpace ℝ (Fin N)`:

1. Ambient normal projector `ambientNormalProj I D f x = id - ambientLeafProj I D f x` (`Q̃`) and
   its idempotence, symmetry, orthogonality to `ambientLeafProj`, and `C^n` regularity.
2. Leafwise extrinsic second fundamental form `foliatedSecondFundamental I D f x u v` (`α(u, v)`),
   defined extension-freely via `ambientNormalProj` and `mvfderiv I (ambientLeafProj I D f)` so
   that it satisfies the Weingarten identity `⟪α(u, v), N x⟫ = ⟪P̃ (dN(P u)), df (P v)⟫` for every
   differentiable normal section `N`, is uniquely determined by this identity, and is symmetric in
   `(u, v)` for any involutive foliation `F : TauCeti.Foliation I n M k`.
3. Leafwise mean curvature vector `foliatedMeanCurvature I D f x` (`H = Tr_D(α)`), basis
   independence, Parseval frame trace formula, and the mean-curvature/divergence identities
   (`inner_foliatedMeanCurvature_eq_neg_foliatedDiv`,
   `foliatedDiv_foliatedFrameVec_eq_neg_inner_foliatedMeanCurvature`).
4. Extrinsic frame divergence and squared-norm formulas:
   - `sum_foliatedDiv_smul_foliatedFrameVec_eq_zero`: `∑ i, div_D(X_i) • X_i = 0`,
   - `norm_sq_foliatedMeanCurvature_eq_sum_foliatedDiv_sq`: `‖H‖² = ∑ i, (div_D X_i)²`,
   - `norm_sq_foliatedMeanCurvature_eq_neg_sum_mvfderiv_foliatedDiv`:
     `‖H‖² = -∑ i, X_i (div_D X_i)`.
5. **Baxendale pointwise geometric divergence identity**
   (`baxendale_divergence_identity_eq_foliatedMeanCurvature_and_tension`): expressing
   `div V + (1/2) ∑ i, X_i (div X_i)` in terms of `‖H‖²`, `div_D (2 • V - κ)`, and `⟪κ, V⟫`.
6. `[Nontrivial]` witnesses: flat `ℝ³` horizontal foliation (`H = 0`) and the round unit circle
   `S¹ ⊂ ℝ²` (`H(x) = x`, `‖H(x)‖ = 1 ≠ 0`).

## Main declarations
- `TauCeti.Manifold.ambientNormalProj`, `TauCeti.Manifold.contMDiff_ambientNormalProj`.
- `TauCeti.Manifold.foliatedSecondFundamental`,
  `TauCeti.Manifold.inner_foliatedSecondFundamental_eq_weingarten`,
  `TauCeti.Manifold.foliatedSecondFundamental_unique_of_weingarten`,
  `TauCeti.Manifold.foliatedSecondFundamental_symm`.
- `TauCeti.Manifold.foliatedMeanCurvature`,
  `TauCeti.Manifold.inner_foliatedMeanCurvature_eq_neg_foliatedDiv`,
  `TauCeti.Manifold.foliatedDiv_foliatedFrameVec_eq_neg_inner_foliatedMeanCurvature`.
- `TauCeti.Manifold.sum_foliatedDiv_smul_foliatedFrameVec_eq_zero`,
  `TauCeti.Manifold.norm_sq_foliatedMeanCurvature_eq_sum_foliatedDiv_sq`,
  `TauCeti.Manifold.norm_sq_foliatedMeanCurvature_eq_neg_sum_mvfderiv_foliatedDiv`.
- `TauCeti.Manifold.baxendale_divergence_identity_eq_foliatedMeanCurvature_and_tension`.
-/

public section

open Bundle CovariantDerivative Filter Function Manifold Metric Module Set VectorField
open PaperLib.Geometry.Riemannian
open scoped Bundle ContDiff InnerProductSpace Manifold RealInnerProductSpace TauCeti Topology

noncomputable section

namespace TauCeti.Manifold

/-! ### 1. Ambient normal projector `Q̃ = I - P̃` -/

section AmbientNormalProj

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {N : ℕ}

variable (I) in
/-- **Ambient normal orthogonal projector** `Q̃_x = id - P̃_x` projecting `ℝ^N` orthogonally onto
the ambient normal space `ν(D)_x = (df_x (D x))ᗮ`. -/
def ambientNormalProj (D : Π x : M, Submodule ℝ (TangentSpace I x))
    (f : M → EuclideanSpace ℝ (Fin N)) (x : M) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) - ambientLeafProj I D f x

/-- Definitional unfolding of `ambientNormalProj`. -/
theorem ambientNormalProj_def (D : Π x : M, Submodule ℝ (TangentSpace I x))
    (f : M → EuclideanSpace ℝ (Fin N)) (x : M) :
    ambientNormalProj I D f x =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) - ambientLeafProj I D f x := (rfl)

@[simp, grind =]
theorem ambientNormalProj_apply (D : Π x : M, Submodule ℝ (TangentSpace I x))
    (f : M → EuclideanSpace ℝ (Fin N)) (x : M) (w : EuclideanSpace ℝ (Fin N)) :
    ambientNormalProj I D f x w = w - ambientLeafProj I D f x w := (rfl)

@[simp]
theorem ambientLeafProj_add_ambientNormalProj (D : Π x : M, Submodule ℝ (TangentSpace I x))
    (f : M → EuclideanSpace ℝ (Fin N)) (x : M) :
    ambientLeafProj I D f x + ambientNormalProj I D f x =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) := by
  rw [ambientNormalProj_def, add_sub_cancel]

@[simp]
theorem ambientNormalProj_add_ambientLeafProj (D : Π x : M, Submodule ℝ (TangentSpace I x))
    (f : M → EuclideanSpace ℝ (Fin N)) (x : M) :
    ambientNormalProj I D f x + ambientLeafProj I D f x =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) := by
  rw [add_comm, ambientLeafProj_add_ambientNormalProj]

theorem inner_ambientNormalProj_left (D : Π x : M, Submodule ℝ (TangentSpace I x))
    (f : M → EuclideanSpace ℝ (Fin N)) (x : M) (u v : EuclideanSpace ℝ (Fin N)) :
    inner ℝ (ambientNormalProj I D f x u) v = inner ℝ u (ambientNormalProj I D f x v) := by
  rw [ambientNormalProj_apply, ambientNormalProj_apply, inner_sub_left, inner_sub_right,
    inner_ambientLeafProj_left]

theorem ambientLeafProj_comp_ambientNormalProj {r : ℕ∞ω}
    (D : Π x : M, Submodule ℝ (TangentSpace I x)) {f : M → EuclideanSpace ℝ (Fin N)}
    (hf : IsIsometricImmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) r f) (x : M) :
    (ambientLeafProj I D f x).comp (ambientNormalProj I D f x) = 0 := by
  rw [ambientNormalProj_def, ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_id,
    ambientLeafProj_comp_self D hf x, sub_self]

theorem ambientNormalProj_comp_ambientLeafProj {r : ℕ∞ω}
    (D : Π x : M, Submodule ℝ (TangentSpace I x)) {f : M → EuclideanSpace ℝ (Fin N)}
    (hf : IsIsometricImmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) r f) (x : M) :
    (ambientNormalProj I D f x).comp (ambientLeafProj I D f x) = 0 := by
  rw [ambientNormalProj_def, ContinuousLinearMap.sub_comp, ContinuousLinearMap.id_comp,
    ambientLeafProj_comp_self D hf x, sub_self]

theorem ambientNormalProj_comp_self {r : ℕ∞ω}
    (D : Π x : M, Submodule ℝ (TangentSpace I x)) {f : M → EuclideanSpace ℝ (Fin N)}
    (hf : IsIsometricImmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) r f) (x : M) :
    (ambientNormalProj I D f x).comp (ambientNormalProj I D f x) = ambientNormalProj I D f x := by
  ext w
  have hid := congrArg (fun L : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) ↦ L w)
    (ambientLeafProj_comp_self D hf x)
  simp only [ContinuousLinearMap.comp_apply, ambientNormalProj_apply, map_sub] at hid ⊢
  rw [hid, sub_self, sub_zero]

theorem ambientNormalProj_mvfderiv_starProjection {r : ℕ∞ω}
    (D : Π x : M, Submodule ℝ (TangentSpace I x)) {f : M → EuclideanSpace ℝ (Fin N)}
    (hf : IsIsometricImmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) r f) (x : M)
    (u : TangentSpace I x) :
    ambientNormalProj I D f x (mvfderiv I f x ((D x).starProjection u)) = 0 := by
  rw [ambientNormalProj_apply, ambientLeafProj_mvfderiv_starProjection D hf x u, sub_self]

/-- Regularity of the ambient normal projector `Q̃` for a `C^n` distribution and `C^(n+1)` map. -/
theorem contMDiff_ambientNormalProj [IsManifold I 1 M] {n : ℕ∞ω} [IsManifold I (n + 1) M]
    [IsContMDiffRiemannianBundle I n E (fun x : M ↦ TangentSpace I x)]
    {k : ℕ} {D : Π x : M, Submodule ℝ (TangentSpace I x)} (hD : IsContMDiffDistribution I n k D)
    {f : M → EuclideanSpace ℝ (Fin N)}
    (hf : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (n + 1) f) :
    ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) n
      (ambientNormalProj I D f) :=
  contMDiff_const.sub (contMDiff_ambientLeafProj hD hf)

end AmbientNormalProj

/-! ### 2. Leafwise extrinsic second fundamental form and Weingarten identity -/

section SecondFundamental

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {N : ℕ}

variable (I) in
/-- **Leafwise extrinsic second fundamental form**
`α_x(u, v) = -Q̃_x (d_x P̃ (P_x u) (df_x (P_x v)))`,
taking values in the ambient normal bundle `ν(D)_x = range(Q̃_x) ⊆ ℝ^N`.
The sign convention matches the Weingarten identity `⟪α(u, v), N x⟫ = ⟪P̃ (dN (P u)), df (P v)⟫`
and `⟪H, v⟫ = -div_D (P̃ v)`. -/
def foliatedSecondFundamental (D : Π x : M, Submodule ℝ (TangentSpace I x))
    (f : M → EuclideanSpace ℝ (Fin N)) (x : M) (u v : TangentSpace I x) :
    EuclideanSpace ℝ (Fin N) :=
  -ambientNormalProj I D f x
    (mvfderiv I (ambientLeafProj I D f) x ((D x).starProjection u)
      (mvfderiv I f x ((D x).starProjection v)))

/-- Definitional unfolding of `foliatedSecondFundamental`. -/
theorem foliatedSecondFundamental_def (D : Π x : M, Submodule ℝ (TangentSpace I x))
    (f : M → EuclideanSpace ℝ (Fin N)) (x : M) (u v : TangentSpace I x) :
    foliatedSecondFundamental I D f x u v =
      -ambientNormalProj I D f x
        (mvfderiv I (ambientLeafProj I D f) x ((D x).starProjection u)
          (mvfderiv I f x ((D x).starProjection v))) := (rfl)

@[simp]
theorem foliatedSecondFundamental_add_left (D : Π x : M, Submodule ℝ (TangentSpace I x))
    (f : M → EuclideanSpace ℝ (Fin N)) (x : M) (u₁ u₂ v : TangentSpace I x) :
    foliatedSecondFundamental I D f x (u₁ + u₂) v =
      foliatedSecondFundamental I D f x u₁ v + foliatedSecondFundamental I D f x u₂ v := by
  simp only [foliatedSecondFundamental_def, map_add, add_apply, neg_add]

@[simp]
theorem foliatedSecondFundamental_smul_left (D : Π x : M, Submodule ℝ (TangentSpace I x))
    (f : M → EuclideanSpace ℝ (Fin N)) (x : M) (a : ℝ) (u v : TangentSpace I x) :
    foliatedSecondFundamental I D f x (a • u) v =
      a • foliatedSecondFundamental I D f x u v := by
  simp only [foliatedSecondFundamental_def, map_smul, smul_apply, smul_neg]

@[simp]
theorem foliatedSecondFundamental_add_right (D : Π x : M, Submodule ℝ (TangentSpace I x))
    (f : M → EuclideanSpace ℝ (Fin N)) (x : M) (u v₁ v₂ : TangentSpace I x) :
    foliatedSecondFundamental I D f x u (v₁ + v₂) =
      foliatedSecondFundamental I D f x u v₁ + foliatedSecondFundamental I D f x u v₂ := by
  simp only [foliatedSecondFundamental_def, map_add, neg_add]

@[simp]
theorem foliatedSecondFundamental_smul_right (D : Π x : M, Submodule ℝ (TangentSpace I x))
    (f : M → EuclideanSpace ℝ (Fin N)) (x : M) (a : ℝ) (u v : TangentSpace I x) :
    foliatedSecondFundamental I D f x u (a • v) =
      a • foliatedSecondFundamental I D f x u v := by
  simp only [foliatedSecondFundamental_def, map_smul, smul_neg]

theorem ambientLeafProj_foliatedSecondFundamental {r : ℕ∞ω}
    (D : Π x : M, Submodule ℝ (TangentSpace I x)) {f : M → EuclideanSpace ℝ (Fin N)}
    (hf : IsIsometricImmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) r f) (x : M)
    (u v : TangentSpace I x) :
    ambientLeafProj I D f x (foliatedSecondFundamental I D f x u v) = 0 := by
  rw [foliatedSecondFundamental_def, map_neg,
    show ambientLeafProj I D f x (ambientNormalProj I D f x _) =
      ((ambientLeafProj I D f x).comp (ambientNormalProj I D f x)) _ from rfl,
    ambientLeafProj_comp_ambientNormalProj D hf x, zero_apply, neg_zero]

theorem ambientNormalProj_foliatedSecondFundamental {r : ℕ∞ω}
    (D : Π x : M, Submodule ℝ (TangentSpace I x)) {f : M → EuclideanSpace ℝ (Fin N)}
    (hf : IsIsometricImmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) r f) (x : M)
    (u v : TangentSpace I x) :
    ambientNormalProj I D f x (foliatedSecondFundamental I D f x u v) =
      foliatedSecondFundamental I D f x u v := by
  rw [ambientNormalProj_apply, ambientLeafProj_foliatedSecondFundamental D hf x u v, sub_zero]

theorem inner_foliatedSecondFundamental_ambientLeafProj {r : ℕ∞ω}
    (D : Π x : M, Submodule ℝ (TangentSpace I x)) {f : M → EuclideanSpace ℝ (Fin N)}
    (hf : IsIsometricImmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) r f) (x : M)
    (u v : TangentSpace I x) (w : EuclideanSpace ℝ (Fin N)) :
    inner ℝ (foliatedSecondFundamental I D f x u v) (ambientLeafProj I D f x w) = 0 := by
  rw [← inner_ambientLeafProj_left, ambientLeafProj_foliatedSecondFundamental D hf x u v,
    inner_zero_left]

section SmoothSecondFundamental

variable [IsManifold I 2 M]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- For a `C¹` distribution and `C²` isometric immersion, `dP̃(P u)(df(P v))` is already normal,
so `α_x(u, v) = -d_x P̃ (P_x u) (df_x (P_x v))`. -/
theorem foliatedSecondFundamental_eq_neg_mvfderiv_ambientLeafProj {r : ℕ∞ω} {k : ℕ}
    {D : Π x : M, Submodule ℝ (TangentSpace I x)} (hD : IsContMDiffDistribution I 1 k D)
    {f : M → EuclideanSpace ℝ (Fin N)}
    (hf : IsIsometricImmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) r f) (hr : 2 ≤ r) {x : M}
    (u v : TangentSpace I x) :
    foliatedSecondFundamental I D f x u v =
      -mvfderiv I (ambientLeafProj I D f) x ((D x).starProjection u)
        (mvfderiv I f x ((D x).starProjection v)) := by
  rw [foliatedSecondFundamental_def, ambientNormalProj_apply]
  have hzero : ambientLeafProj I D f x
      (mvfderiv I (ambientLeafProj I D f) x ((D x).starProjection u)
        (mvfderiv I f x ((D x).starProjection v))) = 0 := by
    conv_lhs =>
      arg 2; arg 2
      rw [← ambientLeafProj_mvfderiv_starProjection D hf x v]
    exact ambientLeafProj_comp_mvfderiv_ambientLeafProj_apply hD hf hr ((D x).starProjection u)
      (mvfderiv I f x ((D x).starProjection v))
  rw [hzero, sub_zero]

/-- **Section formula**: for any differentiable vector field `Y` tangent to `D` near `x`,
`α_x(u, Y x) = -Q̃_x (D_{P_x u}(df(Y)))`. -/
theorem foliatedSecondFundamental_eq_neg_ambientNormalProj_mvfderiv {r : ℕ∞ω} {k : ℕ}
    {D : Π x : M, Submodule ℝ (TangentSpace I x)} (hD : IsContMDiffDistribution I 1 k D)
    {f : M → EuclideanSpace ℝ (Fin N)}
    (hf : IsIsometricImmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) r f) (hr : 2 ≤ r) {x : M}
    {Y : Π y : M, TangentSpace I y} (hY : MDiffAt (T% Y) x) (hYD : ∀ᶠ y in 𝓝 x, Y y ∈ D y)
    (u : TangentSpace I x) :
    foliatedSecondFundamental I D f x u (Y x) =
      -ambientNormalProj I D f x
        (mvfderiv I (fun y ↦ mvfderiv I f y (Y y)) x ((D x).starProjection u)) := by
  have : IsManifold I ((1 : ℕ∞ω) + 1) M := by
    simpa only [one_add_one_eq_two] using (inferInstance : IsManifold I 2 M)
  have hf2 : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (1 + 1) f :=
    hf.contMDiff.of_le (by simpa only [one_add_one_eq_two] using hr)
  let F := EuclideanSpace ℝ (Fin N)
  let P := ambientLeafProj I D f
  let g : M → EuclideanSpace ℝ (Fin N) := fun y ↦ mvfderiv I f y (Y y)
  have hP : MDiffAt P x := (contMDiff_ambientLeafProj hD hf2 x).mdifferentiableAt one_ne_zero
  have hg : MDifferentiableAt I 𝓘(ℝ, F) g x :=
    ((hf2.contMDiff_mvfderiv_apply (m := 1) le_rfl).mdifferentiable one_ne_zero
      (TotalSpace.mk' E x (Y x))).comp x hY
  have hev : (fun y ↦ P y (g y)) =ᶠ[𝓝 x] g := by
    filter_upwards [hYD] with y hy
    change ambientLeafProj I D f y (mvfderiv I f y (Y y)) = mvfderiv I f y (Y y)
    rw [← Submodule.starProjection_eq_self_iff.mpr hy,
      ambientLeafProj_mvfderiv_starProjection D hf y (Y y)]
  have hprod : mvfderiv I (fun y ↦ P y (g y)) x ((D x).starProjection u) =
      mvfderiv I P x ((D x).starProjection u) (g x) +
        P x (mvfderiv I g x ((D x).starProjection u)) :=
    mvfderiv_clm_apply_fun hP hg ((D x).starProjection u)
  rw [hev.mvfderiv_eq] at hprod
  have hQ := congrArg (ambientNormalProj I D f x) hprod
  rw [map_add, show ambientNormalProj I D f x (P x _) =
      ((ambientNormalProj I D f x).comp (ambientLeafProj I D f x)) _ from rfl,
    ambientNormalProj_comp_ambientLeafProj D hf x, zero_apply, add_zero] at hQ
  rw [foliatedSecondFundamental_def, Submodule.starProjection_eq_self_iff.mpr hYD.self_of_nhds]
  exact congrArg Neg.neg hQ.symm

/-- **Weingarten identity**: for every differentiable normal section `N : M → ℝ^N`
(`∀ᶠ y in 𝓝 x, ambientLeafProj I D f y (N y) = 0`),
`⟪α_x(u, v), N x⟫ = ⟪P̃_x (d_x N (P_x u)), df_x (P_x v)⟫`. -/
theorem inner_foliatedSecondFundamental_eq_weingarten {r : ℕ∞ω} {k : ℕ}
    {D : Π x : M, Submodule ℝ (TangentSpace I x)} (hD : IsContMDiffDistribution I 1 k D)
    {f : M → EuclideanSpace ℝ (Fin N)}
    (hf : IsIsometricImmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) r f) (hr : 2 ≤ r) {x : M}
    {η : M → EuclideanSpace ℝ (Fin N)} (hη : MDiffAt η x)
    (hη_orth : ∀ᶠ y in 𝓝 x, ambientLeafProj I D f y (η y) = 0) (u v : TangentSpace I x) :
    inner ℝ (foliatedSecondFundamental I D f x u v) (η x) =
      inner ℝ (ambientLeafProj I D f x (mvfderiv I η x ((D x).starProjection u)))
        (mvfderiv I f x ((D x).starProjection v)) := by
  have : IsManifold I ((1 : ℕ∞ω) + 1) M := by
    simpa only [one_add_one_eq_two] using (inferInstance : IsManifold I 2 M)
  have hf2 : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (1 + 1) f :=
    hf.contMDiff.of_le (by simpa only [one_add_one_eq_two] using hr)
  let F := EuclideanSpace ℝ (Fin N)
  let P := ambientLeafProj I D f
  have hP : MDiffAt P x := (contMDiff_ambientLeafProj hD hf2 x).mdifferentiableAt one_ne_zero
  have hprod : mvfderiv I (fun y ↦ P y (η y)) x ((D x).starProjection u) =
      mvfderiv I P x ((D x).starProjection u) (η x) +
        P x (mvfderiv I η x ((D x).starProjection u)) :=
    mvfderiv_clm_apply_fun hP hη ((D x).starProjection u)
  have hη_eq0 : (fun y ↦ P y (η y)) =ᶠ[𝓝 x] fun _ ↦ (0 : F) := hη_orth
  have hzero : mvfderiv I (fun y ↦ P y (η y)) x ((D x).starProjection u) = 0 := by
    rw [hη_eq0.mvfderiv_eq, mvfderiv_const, zero_apply]
  rw [hzero] at hprod
  have hneg : P x (mvfderiv I η x ((D x).starProjection u)) =
      -mvfderiv I P x ((D x).starProjection u) (η x) := eq_neg_of_add_eq_zero_right hprod.symm
  rw [foliatedSecondFundamental_eq_neg_mvfderiv_ambientLeafProj hD hf hr, hneg,
    inner_neg_left, inner_neg_left, inner_mvfderiv_ambientLeafProj_selfAdjoint hP, real_inner_comm]

/-- **Uniqueness from the Weingarten identity**: any normal vector `β ∈ ker(P̃_x)` satisfying the
Weingarten identity against every smooth ambient normal section `η` equals
`foliatedSecondFundamental I D f x u v`. -/
theorem foliatedSecondFundamental_unique_of_weingarten {r : ℕ∞ω} {k : ℕ}
    {D : Π x : M, Submodule ℝ (TangentSpace I x)} (hD : IsContMDiffDistribution I 1 k D)
    {f : M → EuclideanSpace ℝ (Fin N)}
    (hf : IsIsometricImmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) r f) (hr : 2 ≤ r) {x : M}
    {u v : TangentSpace I x} {β : EuclideanSpace ℝ (Fin N)}
    (hβ_orth : ambientLeafProj I D f x β = 0)
    (hβ : ∀ η : M → EuclideanSpace ℝ (Fin N), MDiffAt η x →
      (∀ᶠ y in 𝓝 x, ambientLeafProj I D f y (η y) = 0) →
      inner ℝ β (η x) = inner ℝ (ambientLeafProj I D f x (mvfderiv I η x ((D x).starProjection u)))
        (mvfderiv I f x ((D x).starProjection v))) :
    β = foliatedSecondFundamental I D f x u v := by
  have : IsManifold I ((1 : ℕ∞ω) + 1) M := by
    simpa only [one_add_one_eq_two] using (inferInstance : IsManifold I 2 M)
  have hf2 : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (1 + 1) f :=
    hf.contMDiff.of_le (by simpa only [one_add_one_eq_two] using hr)
  refine ext_inner_right ℝ fun w ↦ ?_
  let η : M → EuclideanSpace ℝ (Fin N) := fun y ↦ ambientNormalProj I D f y w
  have hη : MDiffAt η x :=
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin N)) w).differentiableAt.mdifferentiableAt
      |>.comp x ((contMDiff_ambientNormalProj hD hf2 x).mdifferentiableAt one_ne_zero)
  have hη_orth : ∀ᶠ y in 𝓝 x, ambientLeafProj I D f y (η y) = 0 :=
    Filter.Eventually.of_forall fun y ↦ by
      change ((ambientLeafProj I D f y).comp (ambientNormalProj I D f y)) w = 0
      rw [ambientLeafProj_comp_ambientNormalProj D hf y, zero_apply]
  have hQ_β : ambientNormalProj I D f x β = β := by rw [ambientNormalProj_apply, hβ_orth, sub_zero]
  rw [← hQ_β, inner_ambientNormalProj_left,
    ← ambientNormalProj_foliatedSecondFundamental D hf x u v, inner_ambientNormalProj_left]
  exact (hβ η hη hη_orth).trans
    (inner_foliatedSecondFundamental_eq_weingarten hD hf hr hη hη_orth u v).symm

/-- **Symmetry of the leafwise second fundamental form** for any involutive foliation
`F : TauCeti.Foliation I n M k`. -/
theorem foliatedSecondFundamental_symm {r n : ℕ∞ω} {k : ℕ} [IsManifold I (n + 1) M]
    (F : Foliation I n M k) {f : M → EuclideanSpace ℝ (Fin N)}
    (hf : IsIsometricImmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) r f) (hr : 2 ≤ r) {x : M}
    (u v : TangentSpace I x) :
    foliatedSecondFundamental I F.distribution f x u v =
      foliatedSecondFundamental I F.distribution f x v u := by
  have : IsManifold I 1 M := IsManifold.of_le (n := 2) (by simp)
  have : IsManifold I (minSmoothness ℝ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
  let D := F.distribution
  have hD1 : IsContMDiffDistribution I 1 k D := F.isContMDiffDistribution.of_le F.one_le
  let u' : D x := ⟨(D x).starProjection u, Submodule.starProjection_apply_mem _ _⟩
  let v' : D x := ⟨(D x).starProjection v, Submodule.starProjection_apply_mem _ _⟩
  obtain ⟨U, hU, hxU, X, hXcmd, hXD, hXx⟩ := hD1.exists_contMDiffOn_apply_eq u'
  obtain ⟨V, hV, hxV, Y, hYcmd, hYD, hYx⟩ := hD1.exists_contMDiffOn_apply_eq v'
  let W := U ∩ V
  have hW : IsOpen W := hU.inter hV
  have hxW : x ∈ W := ⟨hxU, hxV⟩
  have hXm : MDiff[W] (T% X) := (hXcmd.mono inter_subset_left).mdifferentiableOn one_ne_zero
  have hYm : MDiff[W] (T% Y) := (hYcmd.mono inter_subset_right).mdifferentiableOn one_ne_zero
  have hXa : MDiffAt (T% X) x := (hXm x hxW).mdifferentiableAt (hW.mem_nhds hxW)
  have hYa : MDiffAt (T% Y) x := (hYm x hxW).mdifferentiableAt (hW.mem_nhds hxW)
  have hXD_nhds : ∀ᶠ y in 𝓝 x, X y ∈ D y :=
    Filter.eventually_of_mem (hW.mem_nhds hxW) fun y hy ↦ hXD y hy.1
  have hYD_nhds : ∀ᶠ y in 𝓝 x, Y y ∈ D y :=
    Filter.eventually_of_mem (hW.mem_nhds hxW) fun y hy ↦ hYD y hy.2
  have hbr_mem : mlieBracket I X Y x ∈ D x :=
    F.isInvolutiveDistribution.mlieBracket_mem hW hXm hYm
      (fun y hy ↦ hXD y hy.1) (fun y hy ↦ hYD y hy.2) hxW
  have hbr_zero : ambientNormalProj I D f x (mvfderiv I f x (mlieBracket I X Y x)) = 0 := by
    rw [← Submodule.starProjection_eq_self_iff.mpr hbr_mem,
      ambientNormalProj_mvfderiv_starProjection D hf x]
  have hcomm := congrArg (ambientNormalProj I D f x)
    (mvfderiv_mlieBracket (hf.contMDiff.of_le hr x)
      (by simp [minSmoothness_of_isRCLikeNormedField]) hXa hYa)
  rw [hbr_zero, map_sub] at hcomm
  have heq : ambientNormalProj I D f x (mvfderiv I (fun y ↦ mvfderiv I f y (Y y)) x (X x)) =
      ambientNormalProj I D f x (mvfderiv I (fun y ↦ mvfderiv I f y (X y)) x (Y x)) :=
    (sub_eq_zero.mp hcomm.symm)
  have hPu : (D x).starProjection u = X x := hXx.symm
  have hPv : (D x).starProjection v = Y x := hYx.symm
  have h1 := foliatedSecondFundamental_eq_neg_ambientNormalProj_mvfderiv hD1 hf hr hYa hYD_nhds u
  have h2 := foliatedSecondFundamental_eq_neg_ambientNormalProj_mvfderiv hD1 hf hr hXa hXD_nhds v
  have hL : foliatedSecondFundamental I D f x u v = foliatedSecondFundamental I D f x u (Y x) := by
    simp only [foliatedSecondFundamental_def, hPv,
      Submodule.starProjection_eq_self_iff.mpr hYD_nhds.self_of_nhds]
  have hR : foliatedSecondFundamental I D f x v u = foliatedSecondFundamental I D f x v (X x) := by
    simp only [foliatedSecondFundamental_def, hPu,
      Submodule.starProjection_eq_self_iff.mpr hXD_nhds.self_of_nhds]
  rw [hL, hR, h1, h2, hPu, hPv, heq]

end SmoothSecondFundamental

end SecondFundamental

/-! ### 3. Leafwise mean curvature, Parseval divergence formulas, and Baxendale identity -/

section MeanCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {N : ℕ}

variable (I) in
/-- **Leafwise extrinsic mean curvature vector**
`H(x) = Tr_D(α_x) = ∑ k, α_x(e_k, e_k)` in `ℝ^N`. -/
def foliatedMeanCurvature (D : Π x : M, Submodule ℝ (TangentSpace I x))
    (f : M → EuclideanSpace ℝ (Fin N)) (x : M) : EuclideanSpace ℝ (Fin N) :=
  ∑ k, foliatedSecondFundamental I D f x
    (stdOrthonormalBasis ℝ (D x) k) (stdOrthonormalBasis ℝ (D x) k)

/-- Definitional unfolding of `foliatedMeanCurvature`. -/
theorem foliatedMeanCurvature_def (D : Π x : M, Submodule ℝ (TangentSpace I x))
    (f : M → EuclideanSpace ℝ (Fin N)) (x : M) :
    foliatedMeanCurvature I D f x =
      ∑ k, foliatedSecondFundamental I D f x
        (stdOrthonormalBasis ℝ (D x) k) (stdOrthonormalBasis ℝ (D x) k) := (rfl)

/-- Orthonormal-basis independence of `foliatedMeanCurvature I D f x`. -/
theorem foliatedMeanCurvature_eq_sum (D : Π x : M, Submodule ℝ (TangentSpace I x))
    (f : M → EuclideanSpace ℝ (Fin N)) (x : M) {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ ℝ (D x)) :
    foliatedMeanCurvature I D f x = ∑ k, foliatedSecondFundamental I D f x (b k) (b k) := by
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [foliatedMeanCurvature_def, sum_inner, sum_inner]
  let A : (D x) →ₗ[ℝ] (D x) :=
    { toFun := fun u ↦ (InnerProductSpace.toDual ℝ (D x)).symm
        { toFun := fun v ↦ inner ℝ (foliatedSecondFundamental I D f x u v) w
          map_add' := fun _ _ ↦ by
            simp only [Submodule.coe_add, foliatedSecondFundamental_add_right, inner_add_left]
          map_smul' := fun _ _ ↦ by
            simp only [SetLike.val_smul, foliatedSecondFundamental_smul_right,
              real_inner_smul_left, RingHom.id_apply, smul_eq_mul]
          cont := by
            have hlin : Continuous (fun v : D x ↦
                inner ℝ (foliatedSecondFundamental I D f x u v) w) := by
              simp only [foliatedSecondFundamental_def]
              fun_prop
            exact hlin }
      map_add' := fun _ _ ↦ (InnerProductSpace.toDual ℝ (D x)).injective <| by
        ext v; simp [foliatedSecondFundamental_add_left, inner_add_left]
      map_smul' := fun _ _ ↦ (InnerProductSpace.toDual ℝ (D x)).injective <| by
        ext v; simp [foliatedSecondFundamental_smul_left, real_inner_smul_left] }
  have h1 : LinearMap.trace ℝ (D x) A = ∑ k, inner ℝ (foliatedSecondFundamental I D f x
      (stdOrthonormalBasis ℝ (D x) k) (stdOrthonormalBasis ℝ (D x) k)) w := by
    rw [LinearMap.trace_eq_sum_inner A (stdOrthonormalBasis ℝ (D x))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [real_inner_comm]; exact InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := D x)
  have h2 : LinearMap.trace ℝ (D x) A =
      ∑ k, inner ℝ (foliatedSecondFundamental I D f x (b k) (b k)) w := by
    rw [LinearMap.trace_eq_sum_inner A b]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [real_inner_comm]; exact InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := D x)
  exact h1.symm.trans h2

/-- Parseval frame formula for the leafwise mean curvature:
`H(x) = ∑ j, α_x(X_j x, X_j x)`. -/
theorem foliatedMeanCurvature_eq_sum_frame {r : ℕ∞ω} (D : Π x : M, Submodule ℝ (TangentSpace I x))
    {f : M → EuclideanSpace ℝ (Fin N)}
    (hf : IsIsometricImmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) r f) (x : M) :
    foliatedMeanCurvature I D f x =
      ∑ j, foliatedSecondFundamental I D f x
        (foliatedFrameVec I D f j x) (foliatedFrameVec I D f j x) := by
  let bD := stdOrthonormalBasis ℝ (D x)
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [foliatedMeanCurvature_def, sum_inner, sum_inner]
  let B : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦
        { toFun := fun v ↦ inner ℝ (foliatedSecondFundamental I D f x u v) w
          map_add' := fun _ _ ↦ by rw [foliatedSecondFundamental_add_right, inner_add_left]
          map_smul' := fun _ _ ↦ by
            rw [foliatedSecondFundamental_smul_right, real_inner_smul_left]; rfl }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
          foliatedSecondFundamental_add_left, inner_add_left]
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
          foliatedSecondFundamental_smul_left, real_inner_smul_left, smul_eq_mul] }
  change ∑ k, B (bD k) (bD k) =
    ∑ j, B (foliatedFrameVec I D f j x) (foliatedFrameVec I D f j x)
  calc ∑ k, B (bD k) (bD k)
      = ∑ k, ∑ j, inner ℝ (bD k : TangentSpace I x) (foliatedFrameVec I D f j x) *
          B (bD k) (foliatedFrameVec I D f j x) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hrepr : (bD k : TangentSpace I x) =
            ∑ j, inner ℝ (bD k : TangentSpace I x) (foliatedFrameVec I D f j x) •
              foliatedFrameVec I D f j x := by
          rw [sum_inner_foliatedFrameVec_smul D hf x (bD k),
            Submodule.starProjection_eq_self_iff.mpr (bD k).2]
        calc B (bD k) (bD k)
            = B (bD k) (∑ j, inner ℝ (bD k : TangentSpace I x) (foliatedFrameVec I D f j x) •
                foliatedFrameVec I D f j x) := congrArg (B (bD k)) hrepr
          _ = ∑ j, inner ℝ (bD k : TangentSpace I x) (foliatedFrameVec I D f j x) *
                B (bD k) (foliatedFrameVec I D f j x) := by
              simp only [map_sum, map_smul, smul_eq_mul]
    _ = ∑ j, ∑ k, inner ℝ (bD k : TangentSpace I x) (foliatedFrameVec I D f j x) *
          B (bD k) (foliatedFrameVec I D f j x) := Finset.sum_comm
    _ = ∑ j, B (foliatedFrameVec I D f j x) (foliatedFrameVec I D f j x) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hrepr : ∑ k, inner ℝ (bD k : TangentSpace I x) (foliatedFrameVec I D f j x) •
            (bD k : TangentSpace I x) = foliatedFrameVec I D f j x := by
          simpa only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_inner] using
            congrArg Subtype.val
              (bD.sum_repr' ⟨foliatedFrameVec I D f j x, foliatedFrameVec_mem D f j x⟩)
        calc ∑ k, inner ℝ (bD k : TangentSpace I x) (foliatedFrameVec I D f j x) *
              B (bD k) (foliatedFrameVec I D f j x)
            = B (∑ k, inner ℝ (bD k : TangentSpace I x) (foliatedFrameVec I D f j x) •
                (bD k : TangentSpace I x)) (foliatedFrameVec I D f j x) := by
              simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
          _ = B (foliatedFrameVec I D f j x) (foliatedFrameVec I D f j x) := by rw [hrepr]

theorem ambientLeafProj_foliatedMeanCurvature {r : ℕ∞ω}
    (D : Π x : M, Submodule ℝ (TangentSpace I x)) {f : M → EuclideanSpace ℝ (Fin N)}
    (hf : IsIsometricImmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) r f) (x : M) :
    ambientLeafProj I D f x (foliatedMeanCurvature I D f x) = 0 := by
  rw [foliatedMeanCurvature_def, map_sum]
  exact Finset.sum_eq_zero fun k _ ↦ ambientLeafProj_foliatedSecondFundamental D hf x _ _

theorem ambientNormalProj_foliatedMeanCurvature {r : ℕ∞ω}
    (D : Π x : M, Submodule ℝ (TangentSpace I x)) {f : M → EuclideanSpace ℝ (Fin N)}
    (hf : IsIsometricImmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) r f) (x : M) :
    ambientNormalProj I D f x (foliatedMeanCurvature I D f x) = foliatedMeanCurvature I D f x := by
  rw [ambientNormalProj_apply, ambientLeafProj_foliatedMeanCurvature D hf x, sub_zero]

theorem inner_foliatedMeanCurvature_ambientLeafProj {r : ℕ∞ω}
    (D : Π x : M, Submodule ℝ (TangentSpace I x)) {f : M → EuclideanSpace ℝ (Fin N)}
    (hf : IsIsometricImmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) r f) (x : M)
    (w : EuclideanSpace ℝ (Fin N)) :
    inner ℝ (foliatedMeanCurvature I D f x) (ambientLeafProj I D f x w) = 0 := by
  rw [← inner_ambientLeafProj_left, ambientLeafProj_foliatedMeanCurvature D hf x, inner_zero_left]

section SecondOrderMeanCurvature

variable [IsManifold I 2 M]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- **Mean curvature–divergence identity**: for every `v ∈ ℝ^N`,
`⟪H(x), v⟫ = -foliatedDiv I D (fun y ↦ P_y ((df_y)^* v)) x`. -/
theorem inner_foliatedMeanCurvature_eq_neg_foliatedDiv {r : ℕ∞ω} {k : ℕ}
    {D : Π x : M, Submodule ℝ (TangentSpace I x)} (hD : IsContMDiffDistribution I 1 k D)
    {f : M → EuclideanSpace ℝ (Fin N)}
    (hf : IsIsometricImmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) r f) (hr : 2 ≤ r) (x : M)
    (v : EuclideanSpace ℝ (Fin N)) :
    inner ℝ (foliatedMeanCurvature I D f x) v =
      -foliatedDiv I D (fun y ↦ (D y).starProjection ((mvfderiv I f y).adjoint v)) x := by
  have : IsManifold I ((1 : ℕ∞ω) + 1) M := by
    simpa only [one_add_one_eq_two] using (inferInstance : IsManifold I 2 M)
  have hf2 : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (1 + 1) f :=
    hf.contMDiff.of_le (by simpa only [one_add_one_eq_two] using hr)
  let P := ambientLeafProj I D f
  have hP : MDiffAt P x := (contMDiff_ambientLeafProj hD hf2 x).mdifferentiableAt one_ne_zero
  let Xv : Π y : M, TangentSpace I y := fun y ↦ (D y).starProjection ((mvfderiv I f y).adjoint v)
  have hXv_eq : Xv = fun y ↦ ∑ i, v i • foliatedFrameVec I D f i y := funext fun y ↦ by
    refine ext_inner_right ℝ fun u ↦ ?_
    rw [sum_inner]
    simp only [Xv, real_inner_smul_left, inner_foliatedFrameVec,
      Submodule.inner_starProjection_left_eq_right, ContinuousLinearMap.adjoint_inner_left]
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
  have hXv_md : MDiffAt (T% Xv) x := by
    rw [hXv_eq]
    have hcmd : ContMDiff I I.tangent 1 (T% (fun y ↦ ∑ i, v i • foliatedFrameVec I D f i y)) :=
      ContMDiff.sum_section fun i _ ↦
        (contMDiff_foliatedFrameVec hD hf2 i).const_smul_section (a := v i)
    exact (hcmd x).mdifferentiableAt one_ne_zero
  have hXi_md (j : Fin N) : MDiffAt (T% (foliatedFrameVec I D f j)) x :=
    (contMDiff_foliatedFrameVec hD hf2 j x).mdifferentiableAt one_ne_zero
  have hg : ∀ y (a b : TangentSpace I y),
      inner ℝ a b = inner ℝ (mvfderiv I f y a) (mvfderiv I f y b) := fun y a b ↦ by
    rw [← inner_mfderiv_eq_inner_mvfderiv, hf.inner_mfderiv]
  rw [foliatedMeanCurvature_eq_sum_frame D hf x, sum_inner, foliatedDiv_eq_sum D hf Xv x,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [foliatedSecondFundamental_eq_neg_mvfderiv_ambientLeafProj hD hf hr,
    Submodule.starProjection_eq_self_iff.mpr (foliatedFrameVec_mem D f j x), inner_neg_left,
    foliatedConn_apply, Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr (foliatedFrameVec_mem D f j x),
    (isLeviCivitaConnection_leviCivitaConnection I (M := M)).inner_apply_eq_inner_mvfderiv
      (hf2.of_le (by norm_num) x) hg (hXi_md j) hXv_md (foliatedFrameVec I D f j x),
    show (fun y ↦ mvfderiv I f y (Xv y)) = fun y ↦ P y v from
      funext fun y ↦ (ambientLeafProj_apply D f y v).symm,
    TauCeti.mvfderiv_clm_apply_const hP v (foliatedFrameVec I D f j x),
    inner_mvfderiv_ambientLeafProj_selfAdjoint hP, real_inner_comm]

/-- Mean curvature–divergence identity specialized to frame basis vectors `e_i`:
`foliatedDiv I D (foliatedFrameVec I D f i) x = -⟪H(x), e_i⟫`. -/
theorem foliatedDiv_foliatedFrameVec_eq_neg_inner_foliatedMeanCurvature {r : ℕ∞ω} {k : ℕ}
    {D : Π x : M, Submodule ℝ (TangentSpace I x)} (hD : IsContMDiffDistribution I 1 k D)
    {f : M → EuclideanSpace ℝ (Fin N)}
    (hf : IsIsometricImmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) r f) (hr : 2 ≤ r) (x : M)
    (i : Fin N) :
    foliatedDiv I D (foliatedFrameVec I D f i) x =
      -inner ℝ (foliatedMeanCurvature I D f x) (EuclideanSpace.single i 1) := by
  have h := inner_foliatedMeanCurvature_eq_neg_foliatedDiv hD hf hr x (EuclideanSpace.single i 1)
  have hfeq : (fun y ↦ (D y).starProjection
        ((mvfderiv I f y).adjoint (EuclideanSpace.single i 1))) =
      foliatedFrameVec I D f i := funext fun y ↦ by
    rw [foliatedFrameVec_def, ambientTangentVec_def]
  rw [hfeq] at h
  linarith

/-- Vanishing divergence-weighted frame sum: `∑ i, div_D(X_i)(x) • X_i(x) = 0`. -/
theorem sum_foliatedDiv_smul_foliatedFrameVec_eq_zero {r : ℕ∞ω} {k : ℕ}
    {D : Π x : M, Submodule ℝ (TangentSpace I x)} (hD : IsContMDiffDistribution I 1 k D)
    {f : M → EuclideanSpace ℝ (Fin N)}
    (hf : IsIsometricImmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) r f) (hr : 2 ≤ r) (x : M) :
    ∑ i, foliatedDiv I D (foliatedFrameVec I D f i) x • foliatedFrameVec I D f i x = 0 := by
  have hinj : Injective (mvfderiv I f x) := fun a b hab ↦
    hf.mfderiv_injective x <| (NormedSpace.fromTangentSpace (f x)).injective <| by
      rwa [← mvfderiv_apply_eq_mfderiv_apply, ← mvfderiv_apply_eq_mfderiv_apply]
  apply hinj
  rw [map_zero, map_sum]
  simp_rw [map_smul, foliatedDiv_foliatedFrameVec_eq_neg_inner_foliatedMeanCurvature hD hf hr x,
    ← ambientLeafProj_single, neg_smul, Finset.sum_neg_distrib, ← map_smul, ← map_sum]
  have hrepr : ∑ i, inner ℝ (foliatedMeanCurvature I D f x) (EuclideanSpace.single i 1) •
      EuclideanSpace.single i (1 : ℝ) = foliatedMeanCurvature I D f x := by
    simpa only [EuclideanSpace.basisFun_apply, real_inner_comm] using
      (EuclideanSpace.basisFun (Fin N) ℝ).sum_repr' (foliatedMeanCurvature I D f x)
  rw [hrepr, ambientLeafProj_foliatedMeanCurvature D hf x, neg_zero]

/-- Squared norm of the leafwise mean curvature as sum of squared frame divergences:
`‖H(x)‖² = ∑ i, (div_D(X_i)(x))²`. -/
theorem norm_sq_foliatedMeanCurvature_eq_sum_foliatedDiv_sq {r : ℕ∞ω} {k : ℕ}
    {D : Π x : M, Submodule ℝ (TangentSpace I x)} (hD : IsContMDiffDistribution I 1 k D)
    {f : M → EuclideanSpace ℝ (Fin N)}
    (hf : IsIsometricImmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) r f) (hr : 2 ≤ r) (x : M) :
    ‖foliatedMeanCurvature I D f x‖ ^ 2 =
      ∑ i, (foliatedDiv I D (foliatedFrameVec I D f i) x) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [foliatedDiv_foliatedFrameVec_eq_neg_inner_foliatedMeanCurvature hD hf hr x i, neg_sq,
    EuclideanSpace.inner_single_right, one_mul, Real.norm_eq_abs, sq_abs, RCLike.conj_to_real]

private theorem foliatedDiv_finset_sum {ι : Type*} (s : Finset ι)
    (D : Π x : M, Submodule ℝ (TangentSpace I x)) (Y : ι → Π x : M, TangentSpace I x) (x : M)
    (hY : ∀ i ∈ s, MDiffAt (T% (Y i)) x) :
    foliatedDiv I D (fun y ↦ ∑ i ∈ s, Y i y) x = ∑ i ∈ s, foliatedDiv I D (Y i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact foliatedDiv_zero D x
  | @insert a s ha ih =>
    have hYa : MDiffAt (T% (Y a)) x := hY a (Finset.mem_insert_self a s)
    have hYs : MDiffAt (T% (fun y ↦ ∑ i ∈ s, Y i y)) x :=
      MDifferentiableAt.sum_section fun i hi ↦ hY i (Finset.mem_insert_of_mem hi)
    have hfun : (fun y ↦ ∑ i ∈ insert a s, Y i y) = Y a + (fun y ↦ ∑ i ∈ s, Y i y) :=
      funext fun y ↦ Finset.sum_insert ha
    rw [hfun, foliatedDiv_add D _ _ x hYa hYs, ih fun i hi ↦ hY i (Finset.mem_insert_of_mem hi),
      Finset.sum_insert ha]

/-- Squared norm of the leafwise mean curvature under pointwise differentiability of `div_D(X_i)`:
`‖H(x)‖² = -∑ i, X_i (div_D X_i)(x)`. -/
theorem norm_sq_foliatedMeanCurvature_eq_neg_sum_mvfderiv_foliatedDiv_of_mdiff {r : ℕ∞ω} {k : ℕ}
    {D : Π x : M, Submodule ℝ (TangentSpace I x)} (hD : IsContMDiffDistribution I 1 k D)
    {f : M → EuclideanSpace ℝ (Fin N)}
    (hf : IsIsometricImmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) r f) (hr : 2 ≤ r) {x : M}
    (hdiv : ∀ i, MDiffAt (foliatedDiv I D (foliatedFrameVec I D f i)) x) :
    ‖foliatedMeanCurvature I D f x‖ ^ 2 =
      -∑ i, mvfderiv I (foliatedDiv I D (foliatedFrameVec I D f i)) x
        (foliatedFrameVec I D f i x) := by
  have : IsManifold I ((1 : ℕ∞ω) + 1) M := by
    simpa only [one_add_one_eq_two] using (inferInstance : IsManifold I 2 M)
  have hf2 : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (1 + 1) f :=
    hf.contMDiff.of_le (by simpa only [one_add_one_eq_two] using hr)
  have hXi (i : Fin N) : MDiffAt (T% (foliatedFrameVec I D f i)) x :=
    (contMDiff_foliatedFrameVec hD hf2 i x).mdifferentiableAt one_ne_zero
  have hsum_zero : (fun y ↦ ∑ i, (foliatedDiv I D (foliatedFrameVec I D f i) •
      foliatedFrameVec I D f i) y) = 0 :=
    funext fun y ↦ sum_foliatedDiv_smul_foliatedFrameVec_eq_zero hD hf hr y
  have h0 : foliatedDiv I D (fun y ↦ ∑ i, (foliatedDiv I D (foliatedFrameVec I D f i) •
      foliatedFrameVec I D f i) y) x = 0 := by rw [hsum_zero, foliatedDiv_zero]
  rw [foliatedDiv_finset_sum Finset.univ D
    (fun i ↦ foliatedDiv I D (foliatedFrameVec I D f i) • foliatedFrameVec I D f i) x
    (fun i _ ↦ (hdiv i).smul_section (hXi i))] at h0
  have hterm (i : Fin N) :
      foliatedDiv I D (foliatedDiv I D (foliatedFrameVec I D f i) • foliatedFrameVec I D f i) x =
        (foliatedDiv I D (foliatedFrameVec I D f i) x) ^ 2 +
          mvfderiv I (foliatedDiv I D (foliatedFrameVec I D f i)) x
            (foliatedFrameVec I D f i x) := by
    rw [foliatedDiv_smul_function D _ _ x (hdiv i) (hXi i), sq,
      Submodule.starProjection_eq_self_iff.mpr (foliatedFrameVec_mem D f i x)]
  simp_rw [hterm, Finset.sum_add_distrib] at h0
  rw [norm_sq_foliatedMeanCurvature_eq_sum_foliatedDiv_sq hD hf hr x]
  linarith

/-- Smoothness of `foliatedDiv I D (foliatedFrameVec I D f i)` for a `C²` distribution and `C³`
isometric immersion. -/
theorem contMDiff_foliatedDiv_foliatedFrameVec [IsManifold I 3 M]
    [IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x)]
    {r : ℕ∞ω} {k : ℕ} {D : Π x : M, Submodule ℝ (TangentSpace I x)}
    (hD : IsContMDiffDistribution I 2 k D) {f : M → EuclideanSpace ℝ (Fin N)}
    (hf : IsIsometricImmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) r f) (hr : 3 ≤ r) (i : Fin N) :
    ContMDiff I 𝓘(ℝ) 1 (foliatedDiv I D (foliatedFrameVec I D f i)) := by
  have : IsManifold I ((2 : ℕ∞ω) + 1) M := by
    simpa only [show (2 : ℕ∞ω) + 1 = 3 by norm_num] using (inferInstance : IsManifold I 3 M)
  have hD1 : IsContMDiffDistribution I 1 k D := hD.of_le (by norm_num)
  have hr2 : (2 : ℕ∞ω) ≤ r := le_trans (by norm_num) hr
  have hf3 : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (2 + 1) f :=
    hf.contMDiff.of_le (by simpa only [show (2 : ℕ∞ω) + 1 = 3 by norm_num] using hr)
  let F := EuclideanSpace ℝ (Fin N)
  have hP2 : ContMDiff I 𝓘(ℝ, F →L[ℝ] F) 2 (ambientLeafProj I D f) :=
    contMDiff_ambientLeafProj hD hf3
  have hXj2 (j : Fin N) : ContMDiff I I.tangent 2 (T% (foliatedFrameVec I D f j)) :=
    contMDiff_foliatedFrameVec hD hf3 j
  have hfun : foliatedDiv I D (foliatedFrameVec I D f i) = fun y ↦
      ∑ j, inner ℝ
        (mvfderiv I (ambientLeafProj I D f) y (foliatedFrameVec I D f j y)
          (mvfderiv I f y (foliatedFrameVec I D f j y)))
        (EuclideanSpace.single i (1 : ℝ)) := funext fun y ↦ by
    rw [foliatedDiv_foliatedFrameVec_eq_neg_inner_foliatedMeanCurvature hD1 hf hr2 y i,
      foliatedMeanCurvature_eq_sum_frame D hf y, sum_inner, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [foliatedSecondFundamental_eq_neg_mvfderiv_ambientLeafProj hD1 hf hr2,
      Submodule.starProjection_eq_self_iff.mpr (foliatedFrameVec_mem D f j y),
      inner_neg_left, neg_neg]
  rw [hfun]
  refine contMDiff_finsetSum fun j _ ↦ ?_
  have hdP : ContMDiff I 𝓘(ℝ, F →L[ℝ] F) 1
      (fun y ↦ mvfderiv I (ambientLeafProj I D f) y (foliatedFrameVec I D f j y)) :=
    (hP2.contMDiff_mvfderiv_apply (m := 1) (by norm_num)).comp ((hXj2 j).of_le (by norm_num))
  have hf2 : ContMDiff I 𝓘(ℝ, F) 2 f := hf3.of_le (by norm_num)
  have hdf : ContMDiff I 𝓘(ℝ, F) 1
      (fun y ↦ mvfderiv I f y (foliatedFrameVec I D f j y)) :=
    (hf2.contMDiff_mvfderiv_apply (m := 1) (by norm_num)).comp ((hXj2 j).of_le (by norm_num))
  have happ : ContMDiff I 𝓘(ℝ, F) 1
      (fun y ↦ mvfderiv I (ambientLeafProj I D f) y (foliatedFrameVec I D f j y)
        (mvfderiv I f y (foliatedFrameVec I D f j y))) :=
    (isBoundedBilinearMap_apply.contDiff.contMDiff.of_le le_top).comp (hdP.prodMk_space hdf)
  exact ((innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).contDiff.contMDiff.of_le le_top |>.comp
    happ).congr fun y ↦ real_inner_comm _ _

/-- Squared norm of the leafwise mean curvature for a `C²` distribution and `C³` isometric
immersion: `‖H(x)‖² = -∑ i, X_i (div_D X_i)(x)`. -/
theorem norm_sq_foliatedMeanCurvature_eq_neg_sum_mvfderiv_foliatedDiv [IsManifold I 3 M]
    [IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x)]
    {r : ℕ∞ω} {k : ℕ} {D : Π x : M, Submodule ℝ (TangentSpace I x)}
    (hD : IsContMDiffDistribution I 2 k D) {f : M → EuclideanSpace ℝ (Fin N)}
    (hf : IsIsometricImmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) r f) (hr : 3 ≤ r) (x : M) :
    ‖foliatedMeanCurvature I D f x‖ ^ 2 =
      -∑ i, mvfderiv I (foliatedDiv I D (foliatedFrameVec I D f i)) x
        (foliatedFrameVec I D f i x) :=
  norm_sq_foliatedMeanCurvature_eq_neg_sum_mvfderiv_foliatedDiv_of_mdiff (hD.of_le (by norm_num))
    hf (le_trans (by norm_num) hr) fun i ↦
      (contMDiff_foliatedDiv_foliatedFrameVec hD hf hr i x).mdifferentiableAt one_ne_zero

/-- **Baxendale pointwise geometric divergence identity**: for any differentiable leafwise drift
`V` (`∀ᶠ y in 𝓝 x, V y ∈ D y`), differentiable tension `κ`, and differentiable frame divergences
`div_D(X_i)`,
`div V + (1 / 2) ∑ i, X_i (div X_i) = -(1 / 2) (‖H‖² - div_D (2 • V - κ) + 2 ⟪κ, V⟫)`. -/
theorem baxendale_divergence_identity_eq_foliatedMeanCurvature_and_tension {r : ℕ∞ω} {k : ℕ}
    {D : Π x : M, Submodule ℝ (TangentSpace I x)} (hD : IsContMDiffDistribution I 1 k D)
    {f : M → EuclideanSpace ℝ (Fin N)}
    (hf : IsIsometricImmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) r f) (hr : 2 ≤ r) {x : M}
    {V : Π y : M, TangentSpace I y} (hV : MDiffAt (T% V) x) (hVD : ∀ᶠ y in 𝓝 x, V y ∈ D y)
    (hκ : MDiffAt (T% (foliatedTension I D)) x)
    (hdiv : ∀ i, MDiffAt (foliatedDiv I D (foliatedFrameVec I D f i)) x) :
    divergence I V x + (1 / 2 : ℝ) *
        ∑ i, mvfderiv I (divergence I (foliatedFrameVec I D f i)) x (foliatedFrameVec I D f i x) =
      -(1 / 2 : ℝ) * (‖foliatedMeanCurvature I D f x‖ ^ 2 -
        foliatedDiv I D (fun y ↦ (2 : ℝ) • V y - foliatedTension I D y) x +
        2 * inner ℝ (foliatedTension I D x) (V x)) := by
  have : IsManifold I ((1 : ℕ∞ω) + 1) M := by
    simpa only [one_add_one_eq_two] using (inferInstance : IsManifold I 2 M)
  have hf2 : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (1 + 1) f :=
    hf.contMDiff.of_le (by simpa only [one_add_one_eq_two] using hr)
  have hP (y : M) := mdifferentiableAt_starProjection hD le_rfl y
  have hXi (i : Fin N) (y : M) : MDiffAt (T% (foliatedFrameVec I D f i)) y :=
    (contMDiff_foliatedFrameVec hD hf2 i y).mdifferentiableAt one_ne_zero
  have hdivV : divergence I V x =
      foliatedDiv I D V x - inner ℝ (foliatedTension I D x) (V x) := by
    linarith [inner_foliatedTension_eq_foliatedDiv_sub_divergence (hP x) hV hVD]
  have hdivXi (i : Fin N) : divergence I (foliatedFrameVec I D f i) = fun y ↦
      foliatedDiv I D (foliatedFrameVec I D f i) y -
        inner ℝ (foliatedTension I D y) (foliatedFrameVec I D f i y) := funext fun y ↦ by
    linarith [inner_foliatedTension_eq_foliatedDiv_sub_divergence (hP y) (hXi i y)
      (Filter.Eventually.of_forall fun z ↦ foliatedFrameVec_mem D f i z)]
  have hinner_md (i : Fin N) :
      MDiffAt (fun y ↦ inner ℝ (foliatedTension I D y) (foliatedFrameVec I D f i y)) x :=
    MDifferentiableAt.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y) hκ
      (hXi i x)
  have hsum_div :
      ∑ i, mvfderiv I (divergence I (foliatedFrameVec I D f i)) x (foliatedFrameVec I D f i x) =
        -‖foliatedMeanCurvature I D f x‖ ^ 2 - foliatedDiv I D (foliatedTension I D) x := by
    have hterm (i : Fin N) :
        mvfderiv I (divergence I (foliatedFrameVec I D f i)) x (foliatedFrameVec I D f i x) =
          mvfderiv I (foliatedDiv I D (foliatedFrameVec I D f i)) x (foliatedFrameVec I D f i x) -
            (inner ℝ (foliatedConn I D (foliatedTension I D) x (foliatedFrameVec I D f i x))
                (foliatedFrameVec I D f i x) +
              inner ℝ (foliatedTension I D x)
                (foliatedConn I D (foliatedFrameVec I D f i) x (foliatedFrameVec I D f i x))) := by
      rw [hdivXi i, mvfderiv_fun_sub (hdiv i) (hinner_md i), sub_apply,
        mvfderiv_inner_eq_foliatedConn (foliatedFrameVec I D f i) hκ (hXi i x)
          (foliatedTension_mem D x) (foliatedFrameVec_mem D f i x)]
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [← inner_sum, sum_foliatedConn_foliatedFrameVec_eq_zero hD hf hr x, inner_zero_right,
      add_zero, ← foliatedDiv_eq_sum D hf (foliatedTension I D) x]
    linarith [norm_sq_foliatedMeanCurvature_eq_neg_sum_mvfderiv_foliatedDiv_of_mdiff hD hf hr hdiv]
  have hdiv_lin : foliatedDiv I D (fun y ↦ (2 : ℝ) • V y - foliatedTension I D y) x =
      2 * foliatedDiv I D V x - foliatedDiv I D (foliatedTension I D) x := by
    have hfun : (fun y ↦ (2 : ℝ) • V y - foliatedTension I D y) =
        ((2 : ℝ) • V) + ((-1 : ℝ) • foliatedTension I D) := funext fun y ↦ by
      simp [sub_eq_add_neg]
    have h2V : MDiffAt (T% ((2 : ℝ) • V)) x :=
      (mdifferentiableAt_const (c := (2 : ℝ))).smul_section hV
    have hnegκ : MDiffAt (T% ((-1 : ℝ) • foliatedTension I D)) x :=
      (mdifferentiableAt_const (c := (-1 : ℝ))).smul_section hκ
    rw [hfun, foliatedDiv_add D _ _ x h2V hnegκ, foliatedDiv_smul D 2 V x hV,
      foliatedDiv_smul D (-1) (foliatedTension I D) x hκ]
    ring
  rw [hdivV, hsum_div, hdiv_lin]
  ring

end SecondOrderMeanCurvature

end MeanCurvature

/-! ### 4. Concrete `[Nontrivial]` witnesses -/

section Witnesses

/-- **Flat witness**: on `ℝ³` with the horizontal `2`-plane foliation `D = span{e₀, e₁}` and the
identity isometric embedding, both `foliatedSecondFundamental` and `foliatedMeanCurvature` vanish
identically. -/
theorem exists_flat_foliation_meanCurvature_zero :
    let F := Foliation.ofSubmodule (𝕜 := ℝ) (n := ∞)
      (Submodule.span ℝ ({EuclideanSpace.single (0 : Fin 3) (1 : ℝ),
        EuclideanSpace.single (1 : Fin 3) 1} : Set (EuclideanSpace ℝ (Fin 3)))) (by simp)
    ∀ x : EuclideanSpace ℝ (Fin 3),
      foliatedMeanCurvature 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) F.distribution id x = 0 := by
  intro F x
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
    Submodule.span ℝ ({EuclideanSpace.single (0 : Fin 3) (1 : ℝ),
      EuclideanSpace.single (1 : Fin 3) 1} : Set (EuclideanSpace ℝ (Fin 3)))
  have hP_const : ambientLeafProj 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) F.distribution id =
      fun _ ↦ S.starProjection := by
    funext y; ext w
    refine ext_inner_right ℝ fun z ↦ ?_
    rw [ambientLeafProj_apply]
    have hid (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y) :
        mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (id : EuclideanSpace ℝ (Fin 3) → _) y u = u := by
      rw [mvfderiv_eq_fderiv, fderiv_id]; rfl
    have hadj (v : EuclideanSpace ℝ (Fin 3)) :
        (mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (id : EuclideanSpace ℝ (Fin 3) → _) y).adjoint v =
          v := ext_inner_right ℝ fun u ↦ by
      rw [ContinuousLinearMap.adjoint_inner_left, hid u]; rfl
    rw [hid, hadj]
    have hD : F.distribution y = S := Foliation.ofSubmodule_distribution _ _ y
    let wT : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y := w
    have h1 : ((F.distribution y).starProjection wT : EuclideanSpace ℝ (Fin 3)) =
        S.starProjection w := by
      refine ext_inner_right ℝ fun v ↦ ?_
      let vE : EuclideanSpace ℝ (Fin 3) := v
      let v1 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y := S.starProjection vE
      let v2 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y := vE - S.starProjection vE
      have hv : (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y) = v1 + v2 :=
        (add_sub_cancel (S.starProjection vE) vE).symm
      have hmem : v1 ∈ F.distribution y := by
        rw [hD]; exact Submodule.starProjection_apply_mem S vE
      have horth : v2 ∈ (F.distribution y)ᗮ := by
        rw [hD]; exact Submodule.sub_starProjection_mem_orthogonal vE
      change inner ℝ ((F.distribution y).starProjection wT)
        (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y) = inner ℝ (S.starProjection w) vE
      conv_lhs => rw [hv, inner_add_right]
      rw [Submodule.inner_starProjection_left_eq_right,
        Submodule.starProjection_eq_self_iff.mpr hmem,
        Submodule.inner_right_of_mem_orthogonal (Submodule.starProjection_apply_mem _ _) horth,
        add_zero]
      change inner ℝ w (S.starProjection vE) = inner ℝ (S.starProjection w) vE
      rw [Submodule.inner_starProjection_left_eq_right]
    rw [h1]
  rw [foliatedMeanCurvature_def]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [foliatedSecondFundamental_def, hP_const, mvfderiv_const, zero_apply, zero_apply, map_zero,
    neg_zero]

/-- **Curved witness**: on the round unit circle `S¹ ⊂ ℝ²` with the full tangent foliation
`D y = ⊤` and the canonical isometric embedding `(↑) : S¹ → ℝ²`, the leafwise mean curvature at
every `x ∈ S¹` equals the unit outward radial vector `x`, so `‖H(x)‖ = 1` and `H(x) ≠ 0`. -/
theorem exists_round_circle_foliation_meanCurvature_ne_zero :
    let E2 := EuclideanSpace ℝ (Fin 2)
    let D : Π x : sphere (0 : E2) 1, Submodule ℝ (TangentSpace (𝓡 1) x) := fun _ ↦ ⊤
    ∀ x : sphere (0 : E2) 1,
      foliatedMeanCurvature (𝓡 1) D ((↑) : sphere (0 : E2) 1 → E2) x = (x : E2) ∧
      ‖foliatedMeanCurvature (𝓡 1) D ((↑) : sphere (0 : E2) 1 → E2) x‖ = 1 ∧
      foliatedMeanCurvature (𝓡 1) D ((↑) : sphere (0 : E2) 1 → E2) x ≠ 0 := by
  intro E2 D x
  have : Fact (Module.finrank ℝ E2 = 1 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let ι : sphere (0 : E2) 1 → E2 := (↑)
  have hι_iso : IsIsometricImmersion (𝓡 1) 𝓘(ℝ, E2) ω ι :=
    (isIsometricEmbedding_coe_sphere_euclideanSpace 1).isIsometricImmersion
  have hP_formula : ∀ y : sphere (0 : E2) 1, ∀ w : E2,
      ambientLeafProj (𝓡 1) D ι y w = w - inner ℝ (y : E2) w • (y : E2) := fun y w ↦ by
    have hnorm : ‖(y : E2)‖ = 1 := by simp
    have hyy : inner ℝ (y : E2) (y : E2) = 1 := by
      rw [real_inner_self_eq_norm_sq, hnorm, one_pow]
    have horth : w - inner ℝ (y : E2) w • (y : E2) ∈ (ℝ ∙ (y : E2))ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
        real_inner_smul_right, hyy, mul_one, sub_self]
    let u : TangentSpace (𝓡 1) y := (sphereTangentEquiv y).symm ⟨_, horth⟩
    have hdu : mvfderiv (𝓡 1) ι y u = w - inner ℝ (y : E2) w • (y : E2) := by
      have h := coe_sphereTangentEquiv_apply y u
      simp only [u, LinearIsometryEquiv.apply_symm_apply] at h
      rw [mvfderiv_apply_eq_mfderiv_apply]
      exact h.symm
    have h_inner_eq (v : TangentSpace (𝓡 1) y) :
        inner ℝ (ambientLeafProj (𝓡 1) D ι y w) (mvfderiv (𝓡 1) ι y v) =
          inner ℝ (mvfderiv (𝓡 1) ι y u) (mvfderiv (𝓡 1) ι y v) := by
      rw [ambientLeafProj_apply, ← inner_mfderiv_eq_inner_mvfderiv, hι_iso.inner_mfderiv]
      simp only [D, Submodule.starProjection_top, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.adjoint_inner_left, hdu, inner_sub_left, real_inner_smul_left]
      have h0 : inner ℝ (y : E2) (mvfderiv (𝓡 1) ι y v) = 0 :=
        inner_coe_mvfderiv_subtypeVal_sphere y v
      rw [h0, mul_zero, sub_zero]
    have hdiff_orth : ambientLeafProj (𝓡 1) D ι y w - mvfderiv (𝓡 1) ι y u = 0 := by
      have hmem1 : ambientLeafProj (𝓡 1) D ι y w ∈ (ℝ ∙ (y : E2))ᗮ := by
        rw [ambientLeafProj_apply, Submodule.mem_orthogonal_singleton_iff_inner_right]
        exact inner_coe_mvfderiv_subtypeVal_sphere y _
      have hmem2 : mvfderiv (𝓡 1) ι y u ∈ (ℝ ∙ (y : E2))ᗮ := by
        rw [hdu]; exact horth
      let d : TangentSpace (𝓡 1) y :=
        (sphereTangentEquiv y).symm ⟨ambientLeafProj (𝓡 1) D ι y w - mvfderiv (𝓡 1) ι y u,
          sub_mem hmem1 hmem2⟩
      have hd : mvfderiv (𝓡 1) ι y d = ambientLeafProj (𝓡 1) D ι y w - mvfderiv (𝓡 1) ι y u := by
        have h := coe_sphereTangentEquiv_apply y d
        simp only [d, LinearIsometryEquiv.apply_symm_apply] at h
        rw [mvfderiv_apply_eq_mfderiv_apply]
        exact h.symm
      have h0 : inner ℝ (mvfderiv (𝓡 1) ι y d) (mvfderiv (𝓡 1) ι y d) = 0 := by
        calc inner ℝ (mvfderiv (𝓡 1) ι y d) (mvfderiv (𝓡 1) ι y d)
            = inner ℝ (ambientLeafProj (𝓡 1) D ι y w - mvfderiv (𝓡 1) ι y u)
                (mvfderiv (𝓡 1) ι y d) := congrArg (inner ℝ · (mvfderiv (𝓡 1) ι y d)) hd
          _ = 0 := by rw [inner_sub_left, h_inner_eq d, sub_self]
      rw [← hd]; exact inner_self_eq_zero.mp h0
    rw [sub_eq_zero.mp hdiff_orth, hdu]
  have hdP (u : TangentSpace (𝓡 1) x) (w : E2) :
      mvfderiv (𝓡 1) (ambientLeafProj (𝓡 1) D ι) x u w =
        -(inner ℝ (mvfderiv (𝓡 1) ι x u) w • (x : E2) +
          inner ℝ (x : E2) w • mvfderiv (𝓡 1) ι x u) := by
    have hD1 : IsContMDiffDistribution (𝓡 1) 1 1 D := by
      simpa [finrank_euclideanSpace_fin] using
        isContMDiffDistribution_top (I := 𝓡 1) (M := sphere (0 : E2) 1) (n := (1 : ℕ∞ω))
    have hP_md : MDifferentiableAt (𝓡 1) 𝓘(ℝ, E2 →L[ℝ] E2) (ambientLeafProj (𝓡 1) D ι) x :=
      (contMDiff_ambientLeafProj hD1 (hι_iso.contMDiff.of_le le_top) x).mdifferentiableAt
        one_ne_zero
    let rfun : sphere (0 : E2) 1 → ℝ := fun y ↦ inner ℝ (y : E2) w
    rw [← TauCeti.mvfderiv_clm_apply_const hP_md w u,
      show (fun y ↦ ambientLeafProj (𝓡 1) D ι y w) = fun y ↦ w - rfun y • ι y
        from funext fun y ↦ hP_formula y w]
    have hι_md : MDifferentiableAt (𝓡 1) 𝓘(ℝ, E2) ι x :=
      (contMDiff_coe_sphere (m := 1) x).mdifferentiableAt one_ne_zero
    have hinner_md : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℝ) rfun x :=
      ((innerSL ℝ w).differentiableAt.mdifferentiableAt.comp x hι_md).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ real_inner_comm _ _)
    have hsub := mvfderiv_fun_sub (g := fun _ : sphere (0 : E2) 1 ↦ w)
      (g' := fun y ↦ rfun y • ι y) mdifferentiableAt_const (hinner_md.smul hι_md)
    have hsm := mvfderiv_fun_smul hinner_md hι_md
    rw [hsub, mvfderiv_const, hsm]
    have hd_inner : mvfderiv (𝓡 1) rfun x u = inner ℝ (mvfderiv (𝓡 1) ι x u) w := by
      have hc := (innerSL ℝ w).mvfderiv_comp_apply hι_md u
      have hcomp : (innerSL ℝ w ∘ ι) = rfun := funext fun y ↦ by
        simp only [Function.comp_apply, innerSL_apply_apply, rfun, ι, real_inner_comm]
      rw [hcomp] at hc
      rw [hc, innerSL_apply_apply, real_inner_comm]
    simp only [zero_sub, neg_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      hd_inner, rfun, ι]
    rw [add_comm]
  have hα (u v : TangentSpace (𝓡 1) x) :
      foliatedSecondFundamental (𝓡 1) D ι x u v = inner ℝ u v • (x : E2) := by
    have hD1 : IsContMDiffDistribution (𝓡 1) 1 1 D := by
      simpa [finrank_euclideanSpace_fin] using
        isContMDiffDistribution_top (I := 𝓡 1) (M := sphere (0 : E2) 1) (n := (1 : ℕ∞ω))
    rw [foliatedSecondFundamental_eq_neg_mvfderiv_ambientLeafProj hD1 hι_iso le_top]
    simp only [D, Submodule.starProjection_top, ContinuousLinearMap.id_apply, hdP, neg_neg]
    have h0 : inner ℝ (x : E2) (mvfderiv (𝓡 1) ι x v) = 0 :=
      inner_coe_mvfderiv_subtypeVal_sphere x v
    have hiso : inner ℝ (mvfderiv (𝓡 1) ι x u) (mvfderiv (𝓡 1) ι x v) = inner ℝ u v := by
      rw [← inner_mfderiv_eq_inner_mvfderiv, hι_iso.inner_mfderiv]
    rw [h0, zero_smul, add_zero, hiso]
  have hH : foliatedMeanCurvature (𝓡 1) D ι x = (x : E2) := by
    have hdim : Module.finrank ℝ (D x) = 1 := by
      rw [show D x = ⊤ from rfl, finrank_top]
      exact finrank_euclideanSpace_fin
    let b := (stdOrthonormalBasis ℝ (D x)).reindex (finCongr hdim)
    rw [foliatedMeanCurvature_eq_sum D ι x b, Fin.sum_univ_one, hα]
    have h1 : inner ℝ (b 0 : TangentSpace (𝓡 1) x) (b 0 : TangentSpace (𝓡 1) x) = 1 := by
      simpa only [Submodule.coe_inner] using b.inner_eq_one 0
    rw [h1, one_smul]
  have hnorm : ‖(x : E2)‖ = 1 := by simp
  refine ⟨hH, by rw [hH, hnorm], fun h0 ↦ ?_⟩
  rw [hH] at h0
  rw [h0, norm_zero] at hnorm
  norm_num at hnorm

end Witnesses

end TauCeti.Manifold

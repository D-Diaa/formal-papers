/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import TauCeti.Analysis.Normed.Module.Dual.Adjoint
public import TauCeti.Analysis.Normed.Module.Dual.Functoriality
public import TauCeti.Analysis.Normed.Operator.Banach

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Conjugate Normed Spaces, Quantitative Operator Surjectivity/Injectivity, and Complementation

Foundational quantitative functional analysis for bounded linear operators on normed and Banach
spaces under standard Lean axioms:

1. **Conjugate normed spaces** (`NormedSpace.ConjugateSpace 𝕜 E`): same underlying additive group
   and norm as `E`, with conjugate-linear scalar action `c • x = star c • x` over `RCLike 𝕜`,
   involutive linear isometry `ConjugateSpace.doubleConjEquiv`, and Fréchet–Riesz linear isometry
   `InnerProductSpace.dualEquivConjugate : StrongDual 𝕜 H ≃ₗᵢ[𝕜] ConjugateSpace 𝕜 H`.
2. **Quantitative topological injectivity and surjectivity**: `IsContractive`,
   `IsTopologicallyInjectiveWith`, `IsTopologicallyInjective`, `IsTopologicallySurjectiveWith`
   (open unit ball inclusion `B_F° ⊆ c T(B_E°)`), `IsStrictlySurjectiveWith`
   (closed unit ball inclusion `B_F ⊆ c T(B_E)`), `IsTopologicallySurjective`, `IsCoisometric`,
   and `IsStrictlyCoisometric`.
3. **Exact constant-preserving adjoint duality** (`ContinuousLinearMap.precomp 𝕜 T`) between
   `c`-topological injectivity and (strict) `c`-topological surjectivity in all four directions,
   including the exact Banach–Schauder open-ball series theorem when the domain is complete and the
   equivalence `Isometry T ↔ (precomp 𝕜 T).IsStrictlyCoisometric`.
4. **Quantitative retractions, coretractions, projections, and Dixmier complementation**:
   `IsRetractionWith`, `IsCoretractionWith`, `IsIsomorphismWith`, `Submodule.IsComplementedWith`,
   `Submodule.IsWeaklyComplementedWith`, projection characterization, and contractively complemented
   embedding of `StrongDual 𝕜 E` into the third dual via `NormedSpace.dixmierProjection`.

## Main declarations

- `NormedSpace.ConjugateSpace`, `NormedSpace.ConjugateSpace.doubleConjEquiv`,
  `InnerProductSpace.dualEquivConjugate`: conjugate normed space and Fréchet–Riesz duality.
- `ContinuousLinearMap.IsContractive`, `ContinuousLinearMap.IsTopologicallyInjectiveWith`,
  `ContinuousLinearMap.IsTopologicallyInjective`,
  `ContinuousLinearMap.IsTopologicallySurjectiveWith`,
  `ContinuousLinearMap.IsStrictlySurjectiveWith`,
  `ContinuousLinearMap.IsTopologicallySurjective`, `ContinuousLinearMap.IsCoisometric`,
  `ContinuousLinearMap.IsStrictlyCoisometric`: quantitative operator classes.
- `ContinuousLinearMap.IsTopologicallySurjectiveWith.precomp_injective`,
  `ContinuousLinearMap.IsStrictlySurjectiveWith.precomp_injective`,
  `ContinuousLinearMap.IsTopologicallyInjectiveWith.precomp_strictlySurjective`,
  `ContinuousLinearMap.isTopologicallyInjectiveWith_of_precomp_surjective`,
  `ContinuousLinearMap.isTopologicallyInjectiveWith_of_precomp_strictlySurjective`,
  `ContinuousLinearMap.isTopologicallySurjectiveWith_of_precomp_injective`,
  `ContinuousLinearMap.isometry_iff_precomp_isStrictlyCoisometric`: adjoint duality theorems.
- `ContinuousLinearMap.IsRetractionWith`, `ContinuousLinearMap.IsCoretractionWith`,
  `ContinuousLinearMap.IsIsomorphismWith`, `Submodule.IsComplementedWith`,
  `Submodule.IsWeaklyComplementedWith`, `Submodule.isComplementedWith_iff_exists_projection`,
  `NormedSpace.dixmierProjection`, `NormedSpace.isRetractionWith_one_dixmier`: quantitative
  retractions, complemented subspaces, and Dixmier projection.
-/

@[expose] public section

noncomputable section

open Filter Function Metric Set Topology
open scoped BigOperators NNReal

namespace NormedSpace

/-- The **conjugate normed space** `E^{cc}` over a scalar field `𝕜`: carries the same additive
group, topology, and norm as `E`, with scalar multiplication twisted by `star`
(`c • toConj x = toConj (star c • x)`). -/
@[ext]
structure ConjugateSpace (𝕜 E : Type*) where
  /-- The underlying vector in `E`. -/
  ofConj : E

namespace ConjugateSpace

section Basic

variable {𝕜 E : Type*}

/-- Canonical wrapper sending `x : E` to `ConjugateSpace 𝕜 E`. -/
def toConj (x : E) : ConjugateSpace 𝕜 E := ⟨x⟩

@[simp] lemma ofConj_toConj (x : E) : (toConj x : ConjugateSpace 𝕜 E).ofConj = x := rfl

@[simp] lemma toConj_ofConj (x : ConjugateSpace 𝕜 E) : toConj x.ofConj = x := rfl

section Seminormed

variable [SeminormedAddCommGroup E]

instance instSeminormedAddCommGroup : SeminormedAddCommGroup (ConjugateSpace 𝕜 E) where
  add x y := ⟨x.ofConj + y.ofConj⟩
  add_assoc x y z := ConjugateSpace.ext <| add_assoc x.ofConj y.ofConj z.ofConj
  zero := ⟨0⟩
  zero_add x := ConjugateSpace.ext <| zero_add x.ofConj
  add_zero x := ConjugateSpace.ext <| add_zero x.ofConj
  nsmul n x := ⟨n • x.ofConj⟩
  nsmul_zero x := ConjugateSpace.ext <| zero_nsmul x.ofConj
  nsmul_succ n x := ConjugateSpace.ext <| succ_nsmul x.ofConj n
  neg x := ⟨-x.ofConj⟩
  sub x y := ⟨x.ofConj - y.ofConj⟩
  sub_eq_add_neg x y := ConjugateSpace.ext <| sub_eq_add_neg x.ofConj y.ofConj
  zsmul n x := ⟨n • x.ofConj⟩
  zsmul_zero' x := ConjugateSpace.ext <| zero_zsmul x.ofConj
  zsmul_succ' n x := ConjugateSpace.ext <| SubNegMonoid.zsmul_succ' n x.ofConj
  zsmul_neg' n x := ConjugateSpace.ext <| SubNegMonoid.zsmul_neg' n x.ofConj
  neg_add_cancel x := ConjugateSpace.ext <| neg_add_cancel x.ofConj
  add_comm x y := ConjugateSpace.ext <| add_comm x.ofConj y.ofConj
  norm x := ‖x.ofConj‖
  dist x y := dist x.ofConj y.ofConj
  dist_self x := dist_self x.ofConj
  dist_comm x y := dist_comm x.ofConj y.ofConj
  dist_triangle x y z := dist_triangle x.ofConj y.ofConj z.ofConj
  dist_eq x y := dist_eq_norm_neg_add x.ofConj y.ofConj

@[simp] lemma ofConj_zero : (0 : ConjugateSpace 𝕜 E).ofConj = 0 := rfl

@[simp] lemma ofConj_add (x y : ConjugateSpace 𝕜 E) : (x + y).ofConj = x.ofConj + y.ofConj := rfl

@[simp] lemma ofConj_neg (x : ConjugateSpace 𝕜 E) : (-x).ofConj = -x.ofConj := rfl

@[simp] lemma ofConj_sub (x y : ConjugateSpace 𝕜 E) : (x - y).ofConj = x.ofConj - y.ofConj := rfl

@[simp] lemma norm_def (x : ConjugateSpace 𝕜 E) : ‖x‖ = ‖x.ofConj‖ := rfl

@[simp] lemma dist_def (x y : ConjugateSpace 𝕜 E) : dist x y = dist x.ofConj y.ofConj := rfl

@[simp] lemma toConj_zero : (toConj (0 : E) : ConjugateSpace 𝕜 E) = 0 := rfl

@[simp] lemma toConj_add (x y : E) :
    (toConj (x + y) : ConjugateSpace 𝕜 E) = toConj x + toConj y := rfl

@[simp] lemma toConj_neg (x : E) : (toConj (-x) : ConjugateSpace 𝕜 E) = -toConj x := rfl

@[simp] lemma toConj_sub (x y : E) :
    (toConj (x - y) : ConjugateSpace 𝕜 E) = toConj x - toConj y := rfl

@[simp] lemma norm_toConj (x : E) : ‖(toConj x : ConjugateSpace 𝕜 E)‖ = ‖x‖ := rfl

variable (𝕜 E) in
/-- Uniform equivalence between `ConjugateSpace 𝕜 E` and `E`. -/
def uniformEquiv : ConjugateSpace 𝕜 E ≃ᵤ E where
  toFun := ofConj
  invFun := toConj
  left_inv _ := rfl
  right_inv _ := rfl
  uniformContinuous_toFun :=
    (Isometry.of_dist_eq (f := (ofConj : ConjugateSpace 𝕜 E → E)) fun _ _ ↦ rfl).uniformContinuous
  uniformContinuous_invFun :=
    (Isometry.of_dist_eq (f := (toConj : E → ConjugateSpace 𝕜 E)) fun _ _ ↦ rfl).uniformContinuous

instance instCompleteSpace [CompleteSpace E] : CompleteSpace (ConjugateSpace 𝕜 E) :=
  (completeSpace_congr (uniformEquiv 𝕜 E).isUniformEmbedding).mpr inferInstance

end Seminormed

instance instNormedAddCommGroup [NormedAddCommGroup E] :
    NormedAddCommGroup (ConjugateSpace 𝕜 E) where
  dist_eq x y := dist_eq_norm_neg_add x.ofConj y.ofConj
  eq_of_dist_eq_zero h := ConjugateSpace.ext <| eq_of_dist_eq_zero h

section NormedSpace

variable [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

instance instSMul : SMul 𝕜 (ConjugateSpace 𝕜 E) :=
  ⟨fun c x ↦ ⟨star c • x.ofConj⟩⟩

@[simp] lemma ofConj_smul (c : 𝕜) (x : ConjugateSpace 𝕜 E) :
    (c • x).ofConj = star c • x.ofConj := rfl

@[simp] lemma smul_toConj (c : 𝕜) (x : E) :
    c • (toConj x : ConjugateSpace 𝕜 E) = toConj (star c • x) := rfl

instance instModule : Module 𝕜 (ConjugateSpace 𝕜 E) where
  one_smul x := ConjugateSpace.ext <| by simp
  mul_smul a b x := ConjugateSpace.ext <| by
    change star (a * b) • x.ofConj = star a • (star b • x.ofConj)
    rw [star_mul, mul_comm (star b) (star a), mul_smul]
  smul_zero a := ConjugateSpace.ext <| by
    change star a • (0 : E) = 0
    exact smul_zero (star a)
  smul_add a x y := ConjugateSpace.ext <| by
    change star a • (x.ofConj + y.ofConj) = star a • x.ofConj + star a • y.ofConj
    exact smul_add (star a) x.ofConj y.ofConj
  add_smul a b x := ConjugateSpace.ext <| by
    change star (a + b) • x.ofConj = star a • x.ofConj + star b • x.ofConj
    rw [star_add, add_smul]
  zero_smul x := ConjugateSpace.ext <| by
    change star (0 : 𝕜) • x.ofConj = 0
    rw [star_zero, zero_smul]

instance instNormedSpace : NormedSpace 𝕜 (ConjugateSpace 𝕜 E) where
  norm_smul_le c x := by
    rw [norm_def, ofConj_smul, norm_smul, norm_star, norm_def]

variable (𝕜 E) in
/-- The double conjugate space `(E^{cc})^{cc}` is `𝕜`-linearly isometrically isomorphic to `E`. -/
def doubleConjEquiv : ConjugateSpace 𝕜 (ConjugateSpace 𝕜 E) ≃ₗᵢ[𝕜] E where
  toFun x := x.ofConj.ofConj
  invFun x := toConj (toConj x)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' c x := by
    change (star c • x.ofConj).ofConj = _
    rw [ofConj_smul, star_star]
    rfl
  norm_map' _ := rfl

@[simp] lemma doubleConjEquiv_apply (x : ConjugateSpace 𝕜 (ConjugateSpace 𝕜 E)) :
    doubleConjEquiv 𝕜 E x = x.ofConj.ofConj := rfl

@[simp] lemma doubleConjEquiv_symm_apply (x : E) :
    (doubleConjEquiv 𝕜 E).symm x = toConj (toConj x) := rfl

end NormedSpace

end Basic

end ConjugateSpace

end NormedSpace

namespace InnerProductSpace

/-- The Fréchet–Riesz representation of a Hilbert space `H` over `𝕜` (`ℝ` or `ℂ`) as a `𝕜`-linear
isometric equivalence `StrongDual 𝕜 H ≃ₗᵢ[𝕜] NormedSpace.ConjugateSpace 𝕜 H`. -/
def dualEquivConjugate (𝕜 H : Type*) [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] :
    StrongDual 𝕜 H ≃ₗᵢ[𝕜] NormedSpace.ConjugateSpace 𝕜 H where
  toFun f := .toConj ((toDual 𝕜 H).symm f)
  invFun y := toDual 𝕜 H y.ofConj
  left_inv f := by simp
  right_inv y := by simp
  map_add' f g := NormedSpace.ConjugateSpace.ext <| map_add (toDual 𝕜 H).symm f g
  map_smul' c f := NormedSpace.ConjugateSpace.ext <| by
    change (toDual 𝕜 H).symm (c • f) = star c • (toDual 𝕜 H).symm f
    rw [LinearIsometryEquiv.map_smulₛₗ]
    rfl
  norm_map' f := LinearIsometryEquiv.norm_map (toDual 𝕜 H).symm f

@[simp] lemma ofConj_dualEquivConjugate_apply {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] (f : StrongDual 𝕜 H) :
    (dualEquivConjugate 𝕜 H f).ofConj = (toDual 𝕜 H).symm f := rfl

@[simp] lemma dualEquivConjugate_symm_apply {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] (y : NormedSpace.ConjugateSpace 𝕜 H) :
    (dualEquivConjugate 𝕜 H).symm y = toDual 𝕜 H y.ofConj := rfl

end InnerProductSpace

namespace ContinuousLinearMap

section OperatorClasses

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
  [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- A continuous linear map `T : E →L[𝕜] F` is **contractive** if `‖T‖ ≤ 1`. -/
def IsContractive (T : E →L[𝕜] F) : Prop := ‖T‖ ≤ 1

@[simp] lemma isContractive_iff (T : E →L[𝕜] F) : T.IsContractive ↔ ‖T‖ ≤ 1 := Iff.rfl

/-- A continuous linear map `T : E →L[𝕜] F` is **$c$-topologically injective** if `0 < c` and
`‖x‖ ≤ c * ‖T x‖` for all `x ∈ E`. -/
def IsTopologicallyInjectiveWith (c : ℝ) (T : E →L[𝕜] F) : Prop :=
  0 < c ∧ ∀ x : E, ‖x‖ ≤ c * ‖T x‖

@[simp] lemma isTopologicallyInjectiveWith_iff (c : ℝ) (T : E →L[𝕜] F) :
    T.IsTopologicallyInjectiveWith c ↔ 0 < c ∧ ∀ x : E, ‖x‖ ≤ c * ‖T x‖ := Iff.rfl

/-- A continuous linear map `T : E →L[𝕜] F` is **topologically injective** if it is
`c`-topologically injective for some `c > 0`. -/
def IsTopologicallyInjective (T : E →L[𝕜] F) : Prop :=
  ∃ c : ℝ, T.IsTopologicallyInjectiveWith c

@[simp] lemma isTopologicallyInjective_iff (T : E →L[𝕜] F) :
    T.IsTopologicallyInjective ↔ ∃ c : ℝ, T.IsTopologicallyInjectiveWith c := Iff.rfl

/-- A continuous linear map `T : E →L[𝕜] F` is **$c$-topologically surjective** if `0 < c` and
every `y ∈ F` with `‖y‖ < 1` admits `x ∈ E` with `‖x‖ < c` and `T x = y` (equivalently, over
`RCLike`, the open unit ball of `F` is contained in `c` times the image of the open unit ball of
`E`). -/
def IsTopologicallySurjectiveWith (c : ℝ) (T : E →L[𝕜] F) : Prop :=
  0 < c ∧ ∀ y : F, ‖y‖ < 1 → ∃ x : E, ‖x‖ < c ∧ T x = y

@[simp] lemma isTopologicallySurjectiveWith_iff (c : ℝ) (T : E →L[𝕜] F) :
    T.IsTopologicallySurjectiveWith c ↔
      0 < c ∧ ∀ y : F, ‖y‖ < 1 → ∃ x : E, ‖x‖ < c ∧ T x = y := Iff.rfl

/-- A continuous linear map `T : E →L[𝕜] F` is **strictly $c$-topologically surjective** if `0 < c`
and every `y ∈ F` admits `x ∈ E` with `T x = y` and `‖x‖ ≤ c * ‖y‖` (equivalently, over `RCLike`,
the closed unit ball of `F` is contained in `c` times the image of the closed unit ball of `E`). -/
def IsStrictlySurjectiveWith (c : ℝ) (T : E →L[𝕜] F) : Prop :=
  0 < c ∧ ∀ y : F, ∃ x : E, T x = y ∧ ‖x‖ ≤ c * ‖y‖

@[simp] lemma isStrictlySurjectiveWith_iff (c : ℝ) (T : E →L[𝕜] F) :
    T.IsStrictlySurjectiveWith c ↔
      0 < c ∧ ∀ y : F, ∃ x : E, T x = y ∧ ‖x‖ ≤ c * ‖y‖ := Iff.rfl

/-- A continuous linear map `T : E →L[𝕜] F` is **topologically surjective** if it is an open map. -/
def IsTopologicallySurjective (T : E →L[𝕜] F) : Prop := IsOpenMap T

@[simp] lemma isTopologicallySurjective_iff (T : E →L[𝕜] F) :
    T.IsTopologicallySurjective ↔ IsOpenMap T := Iff.rfl

/-- A continuous linear map `T : E →L[𝕜] F` is **coisometric** if it maps the open unit ball of `E`
onto the open unit ball of `F`. -/
def IsCoisometric (T : E →L[𝕜] F) : Prop :=
  T '' Metric.ball (0 : E) 1 = Metric.ball (0 : F) 1

@[simp] lemma isCoisometric_def (T : E →L[𝕜] F) :
    T.IsCoisometric ↔ T '' Metric.ball (0 : E) 1 = Metric.ball (0 : F) 1 := Iff.rfl

/-- A continuous linear map `T : E →L[𝕜] F` is **strictly coisometric** if it maps the closed unit
ball of `E` onto the closed unit ball of `F`. -/
def IsStrictlyCoisometric (T : E →L[𝕜] F) : Prop :=
  T '' Metric.closedBall (0 : E) 1 = Metric.closedBall (0 : F) 1

@[simp] lemma isStrictlyCoisometric_def (T : E →L[𝕜] F) :
    T.IsStrictlyCoisometric ↔ T '' Metric.closedBall (0 : E) 1 = Metric.closedBall (0 : F) 1 :=
  Iff.rfl

/-- Strict `c`-topological surjectivity implies `c`-topological surjectivity. -/
theorem IsStrictlySurjectiveWith.isTopologicallySurjectiveWith {c : ℝ}
    {T : E →L[𝕜] F} (hT : T.IsStrictlySurjectiveWith c) :
    T.IsTopologicallySurjectiveWith c := by
  refine ⟨hT.1, fun y hy ↦ ?_⟩
  obtain ⟨x, rfl, hx⟩ := hT.2 y
  refine ⟨x, hx.trans_lt ?_, rfl⟩
  nlinarith [hT.1]

/-- Monotonicity of `IsTopologicallyInjectiveWith` in the constant `c`. -/
theorem IsTopologicallyInjectiveWith.mono {c d : ℝ} {T : E →L[𝕜] F}
    (hT : T.IsTopologicallyInjectiveWith c) (hcd : c ≤ d) :
    T.IsTopologicallyInjectiveWith d :=
  ⟨hT.1.trans_le hcd, fun x ↦ (hT.2 x).trans (mul_le_mul_of_nonneg_right hcd (norm_nonneg _))⟩

/-- Monotonicity of `IsTopologicallySurjectiveWith` in the constant `c`. -/
theorem IsTopologicallySurjectiveWith.mono {c d : ℝ} {T : E →L[𝕜] F}
    (hT : T.IsTopologicallySurjectiveWith c) (hcd : c ≤ d) :
    T.IsTopologicallySurjectiveWith d :=
  ⟨hT.1.trans_le hcd, fun y hy ↦
    let ⟨x, hx, hTx⟩ := hT.2 y hy
    ⟨x, hx.trans_le hcd, hTx⟩⟩

/-- Monotonicity of `IsStrictlySurjectiveWith` in the constant `c`. -/
theorem IsStrictlySurjectiveWith.mono {c d : ℝ} {T : E →L[𝕜] F}
    (hT : T.IsStrictlySurjectiveWith c) (hcd : c ≤ d) :
    T.IsStrictlySurjectiveWith d :=
  ⟨hT.1.trans_le hcd, fun y ↦
    let ⟨x, hTx, hx⟩ := hT.2 y
    ⟨x, hTx, hx.trans (mul_le_mul_of_nonneg_right hcd (norm_nonneg _))⟩⟩

/-- Composition of `c₁`- and `c₂`-topologically injective operators is `(c₁ * c₂)`-topologically
injective. -/
theorem IsTopologicallyInjectiveWith.comp {c₁ c₂ : ℝ} {T : E →L[𝕜] F} {S : F →L[𝕜] G}
    (hS : S.IsTopologicallyInjectiveWith c₂) (hT : T.IsTopologicallyInjectiveWith c₁) :
    (S.comp T).IsTopologicallyInjectiveWith (c₁ * c₂) := by
  refine ⟨mul_pos hT.1 hS.1, fun x ↦ ?_⟩
  calc ‖x‖ ≤ c₁ * ‖T x‖ := hT.2 x
    _ ≤ c₁ * (c₂ * ‖S (T x)‖) := mul_le_mul_of_nonneg_left (hS.2 (T x)) hT.1.le
    _ = (c₁ * c₂) * ‖(S.comp T) x‖ := by simp [mul_assoc]

/-- Composition of strictly `c₁`- and `c₂`-topologically surjective operators is strictly
`(c₁ * c₂)`-topologically surjective. -/
theorem IsStrictlySurjectiveWith.comp {c₁ c₂ : ℝ} {T : E →L[𝕜] F} {S : F →L[𝕜] G}
    (hS : S.IsStrictlySurjectiveWith c₂) (hT : T.IsStrictlySurjectiveWith c₁) :
    (S.comp T).IsStrictlySurjectiveWith (c₁ * c₂) := by
  refine ⟨mul_pos hT.1 hS.1, fun z ↦ ?_⟩
  obtain ⟨y, rfl, hy⟩ := hS.2 z
  obtain ⟨x, rfl, hx⟩ := hT.2 y
  refine ⟨x, rfl, ?_⟩
  calc ‖x‖ ≤ c₁ * ‖T x‖ := hx
    _ ≤ c₁ * (c₂ * ‖S (T x)‖) := mul_le_mul_of_nonneg_left hy hT.1.le
    _ = (c₁ * c₂) * ‖(S.comp T) x‖ := by simp [mul_assoc]

end OperatorClasses

section RCLikeOpenBall

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Over `RCLike`, `T` is `c`-topologically surjective iff `0 < c` and the open unit ball of `F` is
contained in `((c : 𝕜) • T) '' Metric.ball 0 1`. -/
theorem isTopologicallySurjectiveWith_iff_ball_subset (c : ℝ) (T : E →L[𝕜] F) :
    T.IsTopologicallySurjectiveWith c ↔
      0 < c ∧ Metric.ball (0 : F) 1 ⊆ ((c : 𝕜) • T) '' Metric.ball (0 : E) 1 := by
  constructor
  · rintro ⟨hc, hT⟩
    refine ⟨hc, fun y hy ↦ ?_⟩
    obtain ⟨x, hx, rfl⟩ := hT y (by simpa using hy)
    have hc0 : (c : 𝕜) ≠ 0 := by exact_mod_cast hc.ne'
    refine ⟨(c : 𝕜)⁻¹ • x, ?_, ?_⟩
    · simp only [Metric.mem_ball, dist_zero_right, norm_smul, norm_inv, RCLike.norm_ofReal,
        abs_of_pos hc]
      rwa [inv_mul_lt_iff₀ hc, mul_one]
    · change (c : 𝕜) • T ((c : 𝕜)⁻¹ • x) = T x
      rw [map_smul, smul_smul, mul_inv_cancel₀ hc0, one_smul]
  · rintro ⟨hc, hsub⟩
    refine ⟨hc, fun y hy ↦ ?_⟩
    obtain ⟨x, hx, rfl⟩ := hsub (by simpa using hy)
    refine ⟨(c : 𝕜) • x, ?_, by simp⟩
    simp only [Metric.mem_ball, dist_zero_right] at hx
    rw [norm_smul, RCLike.norm_ofReal, abs_of_pos hc]
    nlinarith

/-- Every `c`-topologically surjective operator over `RCLike` produces preimages of norm `< c * r`
for every vector of norm `< r` (`r > 0`). -/
theorem IsTopologicallySurjectiveWith.exists_norm_lt {c r : ℝ} {T : E →L[𝕜] F}
    (hT : T.IsTopologicallySurjectiveWith c) (hr : 0 < r) {y : F} (hy : ‖y‖ < r) :
    ∃ x : E, ‖x‖ < c * r ∧ T x = y := by
  have hr_ne : (r : 𝕜) ≠ 0 := by exact_mod_cast hr.ne'
  have hy' : ‖(r : 𝕜)⁻¹ • y‖ < 1 := by
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hr, inv_mul_lt_iff₀ hr, mul_one]
    exact hy
  obtain ⟨u, hu, hTu⟩ := hT.2 ((r : 𝕜)⁻¹ • y) hy'
  refine ⟨(r : 𝕜) • u, ?_, ?_⟩
  · rw [norm_smul, RCLike.norm_ofReal, abs_of_pos hr]
    nlinarith [hT.1]
  · calc T ((r : 𝕜) • u) = (r : 𝕜) • T u := T.map_smul _ _
      _ = (r : 𝕜) • ((r : 𝕜)⁻¹ • y) := by rw [hTu]
      _ = y := by rw [smul_smul, mul_inv_cancel₀ hr_ne, one_smul]

/-- Over `RCLike`, a `c`-topologically surjective operator is an open map
(`IsTopologicallySurjective`). -/
theorem IsTopologicallySurjectiveWith.isTopologicallySurjective {c : ℝ} {T : E →L[𝕜] F}
    (hT : T.IsTopologicallySurjectiveWith c) : T.IsTopologicallySurjective := by
  refine IsOpenMap.of_nhds_le fun x ↦ ?_
  intro s hs
  rw [Filter.mem_map] at hs
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hs
  refine Metric.mem_nhds_iff.mpr ⟨ε / c, div_pos hε hT.1, fun y hy ↦ ?_⟩
  have hy' : ‖y - T x‖ < ε / c := by simpa [dist_eq_norm] using hy
  obtain ⟨u, hu, hTu⟩ := hT.exists_norm_lt (div_pos hε hT.1) hy'
  have hcu : ‖u‖ < ε := by
    rwa [mul_div_cancel₀ ε hT.1.ne'] at hu
  have hxmem : x + u ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact hcu
  have hTmem : T (x + u) ∈ s := hball hxmem
  have hTxu : T (x + u) = y := by rw [map_add, hTu, add_sub_cancel]
  exact hTxu ▸ hTmem

/-- Over `RCLike`, coisometric operators are exactly contractive `1`-topologically surjective
operators. -/
theorem isCoisometric_iff (T : E →L[𝕜] F) :
    T.IsCoisometric ↔ T.IsContractive ∧ T.IsTopologicallySurjectiveWith 1 := by
  rw [isCoisometric_def, isTopologicallySurjectiveWith_iff_ball_subset]
  simp only [RCLike.ofReal_one, one_smul, zero_lt_one, true_and, Subset.antisymm_iff]
  refine and_congr_left fun _ ↦ ?_
  constructor
  · intro hsub
    refine T.opNorm_le_bound zero_le_one fun x ↦ ?_
    by_contra! hgt
    obtain ⟨r, hxr, hrTx⟩ := exists_between (by simpa only [one_mul] using hgt)
    have hr_pos : 0 < r := (norm_nonneg x).trans_lt hxr
    have hmem : (r : 𝕜)⁻¹ • x ∈ Metric.ball (0 : E) 1 := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, norm_inv, RCLike.norm_ofReal,
        abs_of_pos hr_pos, inv_mul_lt_iff₀ hr_pos, mul_one]
      exact hxr
    have himg : T ((r : 𝕜)⁻¹ • x) ∈ Metric.ball (0 : F) 1 := hsub ⟨_, hmem, rfl⟩
    simp only [map_smul, Metric.mem_ball, dist_zero_right, norm_smul, norm_inv,
      RCLike.norm_ofReal, abs_of_pos hr_pos] at himg
    rw [inv_mul_lt_iff₀ hr_pos, mul_one] at himg
    linarith
  · intro hnorm
    rintro _ ⟨x, hx, rfl⟩
    simp only [Metric.mem_ball, dist_zero_right] at hx ⊢
    calc ‖T x‖ ≤ ‖T‖ * ‖x‖ := T.le_opNorm x
      _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg x)
      _ < 1 := by linarith

end RCLikeOpenBall

section RCLikeClosedBall

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Over `RCLike` into a `NormedAddCommGroup`, `T` is strictly `c`-topologically surjective iff
`0 < c` and the closed unit ball of `F` is contained in `((c : 𝕜) • T) '' Metric.closedBall 0 1`. -/
theorem isStrictlySurjectiveWith_iff_closedBall_subset (c : ℝ) (T : E →L[𝕜] F) :
    T.IsStrictlySurjectiveWith c ↔
      0 < c ∧ Metric.closedBall (0 : F) 1 ⊆ ((c : 𝕜) • T) '' Metric.closedBall (0 : E) 1 := by
  constructor
  · rintro ⟨hc, hT⟩
    refine ⟨hc, fun y hy ↦ ?_⟩
    obtain ⟨x, rfl, hx⟩ := hT y
    have hy1 : ‖T x‖ ≤ 1 := by simpa using hy
    have hc0 : (c : 𝕜) ≠ 0 := by exact_mod_cast hc.ne'
    refine ⟨(c : 𝕜)⁻¹ • x, ?_, ?_⟩
    · simp only [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_inv, RCLike.norm_ofReal,
        abs_of_pos hc]
      rw [inv_mul_le_iff₀ hc]
      nlinarith
    · change (c : 𝕜) • T ((c : 𝕜)⁻¹ • x) = T x
      rw [map_smul, smul_smul, mul_inv_cancel₀ hc0, one_smul]
  · rintro ⟨hc, hsub⟩
    refine ⟨hc, fun y ↦ ?_⟩
    rcases eq_or_ne y 0 with rfl | hy0
    · exact ⟨0, by simp, by simp⟩
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    have hy_mem : (‖y‖ : 𝕜)⁻¹ • y ∈ Metric.closedBall (0 : F) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_inv, RCLike.norm_ofReal,
        abs_of_pos hy_pos, inv_mul_cancel₀ hy_pos.ne']
    obtain ⟨u, hu, hTu⟩ := hsub hy_mem
    have hy_ne : (‖y‖ : 𝕜) ≠ 0 := by exact_mod_cast hy_pos.ne'
    refine ⟨((‖y‖ : 𝕜) * (c : 𝕜)) • u, ?_, ?_⟩
    · calc T (((‖y‖ : 𝕜) * (c : 𝕜)) • u)
          = (‖y‖ : 𝕜) • (((c : 𝕜) • T) u) := by simp [mul_smul]
        _ = (‖y‖ : 𝕜) • ((‖y‖ : 𝕜)⁻¹ • y) := by rw [hTu]
        _ = y := by rw [smul_smul, mul_inv_cancel₀ hy_ne, one_smul]
    · simp only [Metric.mem_closedBall, dist_zero_right] at hu
      rw [norm_smul, norm_mul, RCLike.norm_ofReal, RCLike.norm_ofReal, abs_of_pos hy_pos,
        abs_of_pos hc]
      calc (‖y‖ * c) * ‖u‖ ≤ (‖y‖ * c) * 1 :=
          mul_le_mul_of_nonneg_left hu (mul_nonneg hy_pos.le hc.le)
        _ = c * ‖y‖ := by ring

/-- Over `RCLike` into a `NormedAddCommGroup`, strictly coisometric operators are exactly
contractive strictly `1`-topologically surjective operators. -/
theorem isStrictlyCoisometric_iff (T : E →L[𝕜] F) :
    T.IsStrictlyCoisometric ↔
      T.IsContractive ∧ T.IsStrictlySurjectiveWith 1 := by
  rw [isStrictlyCoisometric_def, isStrictlySurjectiveWith_iff_closedBall_subset]
  simp only [RCLike.ofReal_one, one_smul, zero_lt_one, true_and, Subset.antisymm_iff]
  refine and_congr_left fun _ ↦ ?_
  constructor
  · intro hsub
    refine T.opNorm_le_bound zero_le_one fun x ↦ ?_
    rcases eq_or_lt_of_le (norm_nonneg x) with hx0 | hx_pos
    · by_contra! hgt
      have h0 : 0 < ‖T x‖ := by linarith [ hx0.symm ]
      obtain ⟨r, hr_pos, hrTx⟩ := exists_between h0
      have hmem : (r : 𝕜)⁻¹ • x ∈ Metric.closedBall (0 : E) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, ← hx0, mul_zero]
        exact zero_le_one
      have himg : T ((r : 𝕜)⁻¹ • x) ∈ Metric.closedBall (0 : F) 1 := hsub ⟨_, hmem, rfl⟩
      simp only [map_smul, Metric.mem_closedBall, dist_zero_right, norm_smul, norm_inv,
        RCLike.norm_ofReal, abs_of_pos hr_pos] at himg
      rw [inv_mul_le_iff₀ hr_pos, mul_one] at himg
      linarith
    have hmem : (‖x‖ : 𝕜)⁻¹ • x ∈ Metric.closedBall (0 : E) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_inv, RCLike.norm_ofReal,
        abs_of_pos hx_pos, inv_mul_cancel₀ hx_pos.ne']
    have himg : T ((‖x‖ : 𝕜)⁻¹ • x) ∈ Metric.closedBall (0 : F) 1 := hsub ⟨_, hmem, rfl⟩
    simp only [map_smul, Metric.mem_closedBall, dist_zero_right, norm_smul, norm_inv,
      RCLike.norm_ofReal, abs_of_pos hx_pos] at himg
    rw [inv_mul_le_iff₀ hx_pos] at himg
    linarith
  · intro hnorm
    rintro _ ⟨x, hx, rfl⟩
    simp only [Metric.mem_closedBall, dist_zero_right] at hx ⊢
    calc ‖T x‖ ≤ ‖T‖ * ‖x‖ := T.le_opNorm x
      _ ≤ 1 * 1 := mul_le_mul hnorm hx (norm_nonneg x) zero_le_one
      _ = 1 := one_mul 1

end RCLikeClosedBall

section AdjointDuality

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **(i-a)** If `T : E →L[𝕜] F` is `c`-topologically surjective, then its adjoint
`precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E` is `c`-topologically injective. -/
theorem IsTopologicallySurjectiveWith.precomp_injective {c : ℝ}
    {T : E →L[𝕜] F} (hT : T.IsTopologicallySurjectiveWith c) :
    (precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).IsTopologicallyInjectiveWith c := by
  have hc : 0 < c := hT.1
  refine ⟨hc, fun f ↦ f.opNorm_le_bound (mul_nonneg hc.le (norm_nonneg _)) fun y ↦ ?_⟩
  rcases eq_or_ne y 0 with rfl | hy0
  · simp
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  set A : ℝ := c * ‖(precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E) f‖
  have hA_nonneg : 0 ≤ A := mul_nonneg hc.le (norm_nonneg _)
  have hden_pos : 0 < A + 1 := by linarith
  have hη_pos : 0 < ε / (A + 1) := div_pos hε hden_pos
  have hr : 0 < ‖y‖ + ε / (A + 1) := add_pos (norm_pos_iff.mpr hy0) hη_pos
  obtain ⟨x, hx, hTx⟩ := hT.exists_norm_lt hr (lt_add_of_pos_right ‖y‖ hη_pos)
  calc ‖f y‖ = ‖(precomp 𝕜 T f) x‖ := by rw [← hTx]; rfl
    _ ≤ ‖precomp 𝕜 T f‖ * ‖x‖ := (precomp 𝕜 T f).le_opNorm x
    _ ≤ ‖precomp 𝕜 T f‖ * (c * (‖y‖ + ε / (A + 1))) :=
        mul_le_mul_of_nonneg_left hx.le (norm_nonneg _)
    _ = A * ‖y‖ + (A * ε) / (A + 1) := by dsimp [A]; ring
    _ < A * ‖y‖ + ε := by
        gcongr
        rw [div_lt_iff₀ hden_pos]
        nlinarith

/-- **(i-b)** If `T : E →L[𝕜] F` is strictly `c`-topologically surjective, then its adjoint
`precomp 𝕜 T` is `c`-topologically injective. -/
theorem IsStrictlySurjectiveWith.precomp_injective {c : ℝ}
    {T : E →L[𝕜] F} (hT : T.IsStrictlySurjectiveWith c) :
    (precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).IsTopologicallyInjectiveWith c :=
  hT.isTopologicallySurjectiveWith.precomp_injective

/-- **(ii)** If `T : E →L[𝕜] F` is `c`-topologically injective, then its adjoint `precomp 𝕜 T` is
strictly `c`-topologically surjective (by norm-preserving Hahn–Banach extension). -/
theorem IsTopologicallyInjectiveWith.precomp_strictlySurjective {c : ℝ}
    {T : E →L[𝕜] F} (hT : T.IsTopologicallyInjectiveWith c) :
    (precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).IsStrictlySurjectiveWith c := by
  refine ⟨hT.1, fun g ↦ ?_⟩
  have hinj : Function.Injective T := fun x y hxy ↦ sub_eq_zero.mp <| norm_le_zero_iff.mp <| by
    simpa [map_sub, hxy] using hT.2 (x - y)
  let e : E ≃ₗ[𝕜] T.range := LinearEquiv.ofInjective T.toLinearMap hinj
  let g₀_lin : T.range →ₗ[𝕜] 𝕜 := g.toLinearMap.comp e.symm.toLinearMap
  have hg₀_bound : ∀ z : T.range, ‖g₀_lin z‖ ≤ (c * ‖g‖) * ‖z‖ := by
    rintro ⟨_, ⟨x, rfl⟩⟩
    have hex : e.symm ⟨T x, ⟨x, rfl⟩⟩ = x := e.symm_apply_apply x
    change ‖g (e.symm ⟨T x, ⟨x, rfl⟩⟩)‖ ≤ (c * ‖g‖) * ‖T x‖
    rw [hex]
    calc ‖g x‖ ≤ ‖g‖ * ‖x‖ := g.le_opNorm x
      _ ≤ ‖g‖ * (c * ‖T x‖) := mul_le_mul_of_nonneg_left (hT.2 x) (norm_nonneg g)
      _ = (c * ‖g‖) * ‖T x‖ := by ring
  let g₀ : StrongDual 𝕜 T.range := g₀_lin.mkContinuous (c * ‖g‖) hg₀_bound
  have hg₀_norm : ‖g₀‖ ≤ c * ‖g‖ :=
    LinearMap.mkContinuous_norm_le g₀_lin (mul_nonneg hT.1.le (norm_nonneg g)) hg₀_bound
  obtain ⟨f, hf_ext, hf_norm⟩ := exists_extension_norm_eq T.range g₀
  refine ⟨f, ?_, hf_norm.trans_le hg₀_norm⟩
  ext x
  change f (T x) = g x
  have hfx : f (T.range.subtypeL ⟨T x, ⟨x, rfl⟩⟩) = g₀ ⟨T x, ⟨x, rfl⟩⟩ := hf_ext ⟨T x, ⟨x, rfl⟩⟩
  have hex : e.symm ⟨T x, ⟨x, rfl⟩⟩ = x := e.symm_apply_apply x
  simpa [g₀, g₀_lin, hex] using hfx

/-- **(iii-a)** If the adjoint `precomp 𝕜 T` is `c`-topologically surjective, then `T` is
`c`-topologically injective. -/
theorem isTopologicallyInjectiveWith_of_precomp_surjective {c : ℝ}
    {T : E →L[𝕜] F}
    (hT : (precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).IsTopologicallySurjectiveWith c) :
    T.IsTopologicallyInjectiveWith c := by
  refine ⟨hT.1, fun x ↦ ?_⟩
  by_contra! hgt
  have hx_pos : 0 < ‖x‖ := lt_of_le_of_lt (mul_nonneg hT.1.le (norm_nonneg (T x))) hgt
  obtain ⟨g, hg_norm, hgx⟩ := exists_dual_vector'' 𝕜 x
  set θ : ℝ := (c * ‖T x‖ + ‖x‖) / (2 * ‖x‖)
  have hθ_pos : 0 < θ :=
    div_pos (by linarith [mul_nonneg hT.1.le (norm_nonneg (T x))]) (by linarith)
  have hθ_lt : θ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hgθ_lt : ‖(θ : 𝕜) • g‖ < 1 := by
    rw [norm_smul, RCLike.norm_ofReal, abs_of_pos hθ_pos]
    exact (mul_le_of_le_one_right hθ_pos.le hg_norm).trans_lt hθ_lt
  obtain ⟨f, hf_lt, hfg⟩ := hT.2 ((θ : 𝕜) • g) hgθ_lt
  have hcalc : θ * ‖x‖ ≤ c * ‖T x‖ := by
    have h1 : ‖((θ : 𝕜) • g) x‖ = θ * ‖x‖ := by
      rw [smul_apply, hgx, norm_smul, RCLike.norm_ofReal, abs_of_pos hθ_pos,
        RCLike.norm_ofReal, abs_of_pos hx_pos]
    calc θ * ‖x‖ = ‖((θ : 𝕜) • g) x‖ := h1.symm
      _ = ‖f (T x)‖ := by rw [← hfg]; rfl
      _ ≤ ‖f‖ * ‖T x‖ := f.le_opNorm (T x)
      _ ≤ c * ‖T x‖ := mul_le_mul_of_nonneg_right hf_lt.le (norm_nonneg _)
  have hθx : θ * ‖x‖ = (c * ‖T x‖ + ‖x‖) / 2 := by
    dsimp [θ]; field_simp [hx_pos.ne']
  linarith

/-- **(iii-b)** If the adjoint `precomp 𝕜 T` is strictly `c`-topologically surjective, then `T` is
`c`-topologically injective. -/
theorem isTopologicallyInjectiveWith_of_precomp_strictlySurjective {c : ℝ}
    {T : E →L[𝕜] F}
    (hT : (precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).IsStrictlySurjectiveWith c) :
    T.IsTopologicallyInjectiveWith c :=
  isTopologicallyInjectiveWith_of_precomp_surjective hT.isTopologicallySurjectiveWith

/-- **(iv)** **Exact Open-Ball Banach–Schauder Duality Theorem.** If `E` is complete and the
adjoint `precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E` is `c`-topologically injective, then
`T : E →L[𝕜] F` is `c`-topologically surjective (with the exact same constant `c`). -/
theorem isTopologicallySurjectiveWith_of_precomp_injective [CompleteSpace E]
    {c : ℝ} {T : E →L[𝕜] F}
    (hT : (precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).IsTopologicallyInjectiveWith c) :
    T.IsTopologicallySurjectiveWith c := by
  have hc : 0 < c := hT.1
  let cNN : ℝ≥0 := ⟨c, hc.le⟩
  have hclos : ∀ w : F, w ∈ closure (T '' Metric.closedBall 0 (cNN * ‖w‖)) :=
    T.mem_closure_image_closedBall_of_norm_le_norm_comp (K := cNN) fun g ↦ hT.2 g
  refine ⟨hc, fun y hy ↦ ?_⟩
  rcases eq_or_ne y 0 with rfl | hy0
  · exact ⟨0, by simp [hc], by simp⟩
  set δ : ℝ := (1 - ‖y‖) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let r : ℕ → ℝ := fun n ↦ if n = 0 then ‖y‖ else (δ / 4) * (1 / 2 : ℝ) ^ (n - 1)
  have hr_pos : ∀ n, 0 < r n := by
    intro n
    by_cases hn : n = 0
    · simp [r, hn, norm_pos_iff.mpr hy0]
    · simp only [r, hn, ↓reduceIte]
      positivity
  -- Unconditional approximate preimage selector at every step `n` and vector `w : F`.
  have hex : ∀ (n : ℕ) (w : F), ∃ x : E, ‖x‖ ≤ c * ‖w‖ ∧ ‖w - T x‖ ≤ r (n + 1) := by
    intro n w
    obtain ⟨_, ⟨x, hx_ball, rfl⟩, hdist⟩ :=
      Metric.mem_closure_iff.mp (hclos w) (r (n + 1)) (hr_pos (n + 1))
    refine ⟨x, ?_, (dist_eq_norm w (T x) ▸ hdist).le⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hx_ball
    exact hx_ball
  choose nextStep hnextStep using hex
  let w : ℕ → F := fun n ↦ Nat.rec y (fun k wk ↦ wk - T (nextStep k wk)) n
  let u : ℕ → E := fun n ↦ nextStep n (w n)
  have hw_le : ∀ n, ‖w n‖ ≤ r n := by
    intro n
    induction n with
    | zero => simp [w, r]
    | succ k _ => exact (hnextStep k (w k)).2
  have hu_norm : ∀ n, ‖u n‖ ≤ c * r n := fun n ↦
    ((hnextStep n (w n)).1).trans (mul_le_mul_of_nonneg_left (hw_le n) hc.le)
  have hr_sum : Summable r := by
    rw [← summable_nat_add_iff 1]
    have heq : (fun n ↦ r (n + 1)) = fun n ↦ (δ / 4) * (1 / 2 : ℝ) ^ n := by
      ext n; simp [r]
    rw [heq]
    exact Summable.mul_left (δ / 4) summable_geometric_two
  have hu_sum_norm : Summable fun n ↦ ‖u n‖ :=
    .of_nonneg_of_le (fun n ↦ norm_nonneg _) hu_norm (hr_sum.mul_left c)
  have hu_sum : Summable u := hu_sum_norm.of_norm
  let x : E := ∑' n, u n
  have htsum_r : ∑' n, r n = ‖y‖ + δ / 2 := by
    rw [hr_sum.tsum_eq_zero_add]
    have heq : (fun n ↦ r (n + 1)) = fun n ↦ (δ / 4) * (1 / 2 : ℝ) ^ n := by
      ext n; simp [r]
    rw [heq, tsum_mul_left, tsum_geometric_two]
    simp [r]
    ring
  have hx_lt : ‖x‖ < c := by
    calc ‖x‖ ≤ ∑' n, ‖u n‖ := norm_tsum_le_tsum_norm hu_sum_norm
      _ ≤ ∑' n, c * r n := hu_sum_norm.tsum_le_tsum hu_norm (hr_sum.mul_left c)
      _ = c * ∑' n, r n := tsum_mul_left
      _ = c * (‖y‖ + δ / 2) := by rw [htsum_r]
      _ < c * 1 := by
          refine mul_lt_mul_of_pos_left ?_ hc
          dsimp [δ]; linarith
      _ = c := mul_one c
  have htele : ∀ n, ∑ i ∈ Finset.range n, T (u i) = y - w n := by
    intro n
    induction n with
    | zero => simp [w]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      change y - w k + T (u k) = y - (w k - T (u k))
      abel
  have hTx : T x = y := by
    have hL₁ : Tendsto (fun n ↦ T (∑ i ∈ Finset.range n, u i)) atTop (𝓝 (T x)) :=
      (T.continuous.tendsto x).comp hu_sum.hasSum.tendsto_sum_nat
    have hL₁' : Tendsto (fun n ↦ y - w n) atTop (𝓝 (T x)) := by
      refine hL₁.congr fun n ↦ ?_
      rw [map_sum, htele n]
    have hres0 : Tendsto w atTop (𝓝 0) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      simp only [sub_zero]
      exact squeeze_zero (fun _ ↦ norm_nonneg _) hw_le hr_sum.tendsto_atTop_zero
    have hL₂ : Tendsto (fun n ↦ y - w n) atTop (𝓝 y) := by
      simpa using tendsto_const_nhds.sub hres0
    exact tendsto_nhds_unique hL₁' hL₂
  exact ⟨x, hx_lt, hTx⟩

/-- A continuous linear map `T : E →L[𝕜] F` is an isometry iff it is contractive and
`1`-topologically injective. -/
theorem isometry_iff_isContractive_and_isTopologicallyInjectiveWith_one (T : E →L[𝕜] F) :
    Isometry T ↔ T.IsContractive ∧ T.IsTopologicallyInjectiveWith 1 := by
  rw [AddMonoidHomClass.isometry_iff_norm, isContractive_iff, isTopologicallyInjectiveWith_iff]
  constructor
  · intro h
    exact ⟨T.opNorm_le_bound zero_le_one fun x ↦ by simp [h x], zero_lt_one, fun x ↦ by simp [h x]⟩
  · rintro ⟨hcontr, -, hinj⟩ x
    apply le_antisymm
    · simpa using T.le_of_opNorm_le hcontr x
    · simpa using hinj x

/-- **Metric Duality.** Over `RCLike`, `T : E →L[𝕜] F` is an isometry iff its adjoint
`precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E` is strictly coisometric. -/
theorem isometry_iff_precomp_isStrictlyCoisometric (T : E →L[𝕜] F) :
    Isometry T ↔ (precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).IsStrictlyCoisometric := by
  rw [isometry_iff_isContractive_and_isTopologicallyInjectiveWith_one, isStrictlyCoisometric_iff]
  constructor
  · rintro ⟨hcontr, hinj⟩
    refine ⟨?_, hinj.precomp_strictlySurjective⟩
    rw [isContractive_iff]
    exact (norm_precomp_le T).trans hcontr
  · rintro ⟨hcontr_adj, hsurj_adj⟩
    refine ⟨?_, isTopologicallyInjectiveWith_of_precomp_strictlySurjective hsurj_adj⟩
    rw [isContractive_iff] at hcontr_adj ⊢
    refine T.opNorm_le_bound zero_le_one fun x ↦ ?_
    obtain ⟨f, hf_norm, hfx⟩ := exists_dual_vector'' 𝕜 (T x)
    have hfx_norm : ‖T x‖ = ‖(precomp 𝕜 T f) x‖ := by
      have h1 : ‖f (T x)‖ = ‖T x‖ := by
        rw [hfx, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
      exact h1.symm
    calc ‖T x‖ = ‖(precomp 𝕜 T f) x‖ := hfx_norm
      _ ≤ ‖precomp 𝕜 T f‖ * ‖x‖ := (precomp 𝕜 T f).le_opNorm x
      _ ≤ (‖(precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E)‖ * ‖f‖) * ‖x‖ :=
          mul_le_mul_of_nonneg_right ((precomp 𝕜 T).le_opNorm f) (norm_nonneg x)
      _ ≤ (1 * 1) * ‖x‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg x)
          exact mul_le_mul hcontr_adj hf_norm (norm_nonneg f) zero_le_one
      _ = 1 * ‖x‖ := by rw [one_mul 1]

end AdjointDuality

section RetractionsAndComplementation

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
  [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- A continuous linear map `T : E →L[𝕜] F` is a **$c$-retraction** if it admits a continuous
linear right inverse `S : F →L[𝕜] E` with `T.comp S = id` and `‖T‖ * ‖S‖ ≤ c`. -/
def IsRetractionWith (c : ℝ) (T : E →L[𝕜] F) : Prop :=
  ∃ S : F →L[𝕜] E, T.comp S = ContinuousLinearMap.id 𝕜 F ∧ ‖T‖ * ‖S‖ ≤ c

@[simp] lemma isRetractionWith_iff (c : ℝ) (T : E →L[𝕜] F) :
    T.IsRetractionWith c ↔
      ∃ S : F →L[𝕜] E, T.comp S = ContinuousLinearMap.id 𝕜 F ∧ ‖T‖ * ‖S‖ ≤ c := Iff.rfl

/-- A continuous linear map `T : E →L[𝕜] F` is a **$c$-coretraction** if it admits a continuous
linear left inverse `S : F →L[𝕜] E` with `S.comp T = id` and `‖T‖ * ‖S‖ ≤ c`. -/
def IsCoretractionWith (c : ℝ) (T : E →L[𝕜] F) : Prop :=
  ∃ S : F →L[𝕜] E, S.comp T = ContinuousLinearMap.id 𝕜 E ∧ ‖T‖ * ‖S‖ ≤ c

@[simp] lemma isCoretractionWith_iff (c : ℝ) (T : E →L[𝕜] F) :
    T.IsCoretractionWith c ↔
      ∃ S : F →L[𝕜] E, S.comp T = ContinuousLinearMap.id 𝕜 E ∧ ‖T‖ * ‖S‖ ≤ c := Iff.rfl

/-- A continuous linear map `T : E →L[𝕜] F` is a **$c$-isomorphism** if it admits a two-sided
continuous linear inverse `S : F →L[𝕜] E` with `‖T‖ * ‖S‖ ≤ c`. -/
def IsIsomorphismWith (c : ℝ) (T : E →L[𝕜] F) : Prop :=
  ∃ S : F →L[𝕜] E, T.comp S = ContinuousLinearMap.id 𝕜 F ∧
    S.comp T = ContinuousLinearMap.id 𝕜 E ∧ ‖T‖ * ‖S‖ ≤ c

@[simp] lemma isIsomorphismWith_iff (c : ℝ) (T : E →L[𝕜] F) :
    T.IsIsomorphismWith c ↔
      ∃ S : F →L[𝕜] E, T.comp S = ContinuousLinearMap.id 𝕜 F ∧
        S.comp T = ContinuousLinearMap.id 𝕜 E ∧ ‖T‖ * ‖S‖ ≤ c := Iff.rfl

/-- Composition of `c₁`- and `c₂`-retractions is a `(c₁ * c₂)`-retraction. -/
theorem IsRetractionWith.comp {c₁ c₂ : ℝ} {T : E →L[𝕜] F} {R : F →L[𝕜] G}
    (hR : R.IsRetractionWith c₂) (hT : T.IsRetractionWith c₁) :
    (R.comp T).IsRetractionWith (c₁ * c₂) := by
  obtain ⟨S₁, hTS₁, hnorm₁⟩ := hT
  obtain ⟨S₂, hRS₂, hnorm₂⟩ := hR
  have hc₁ : 0 ≤ c₁ := (mul_nonneg (norm_nonneg T) (norm_nonneg S₁)).trans hnorm₁
  refine ⟨S₁.comp S₂, ?_, ?_⟩
  · rw [ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc T S₁ S₂, hTS₁,
      ContinuousLinearMap.id_comp, hRS₂]
  · calc ‖R.comp T‖ * ‖S₁.comp S₂‖
        ≤ (‖R‖ * ‖T‖) * (‖S₁‖ * ‖S₂‖) :=
          mul_le_mul (opNorm_comp_le R T) (opNorm_comp_le S₁ S₂)
            (norm_nonneg _) (mul_nonneg (norm_nonneg R) (norm_nonneg T))
      _ = (‖T‖ * ‖S₁‖) * (‖R‖ * ‖S₂‖) := by ring
      _ ≤ c₁ * c₂ := mul_le_mul hnorm₁ hnorm₂
          (mul_nonneg (norm_nonneg R) (norm_nonneg S₂)) hc₁

/-- Composition of `c₁`- and `c₂`-coretractions is a `(c₁ * c₂)`-coretraction. -/
theorem IsCoretractionWith.comp {c₁ c₂ : ℝ} {T : E →L[𝕜] F} {R : F →L[𝕜] G}
    (hR : R.IsCoretractionWith c₂) (hT : T.IsCoretractionWith c₁) :
    (R.comp T).IsCoretractionWith (c₁ * c₂) := by
  obtain ⟨S₁, hS₁T, hnorm₁⟩ := hT
  obtain ⟨S₂, hS₂R, hnorm₂⟩ := hR
  have hc₁ : 0 ≤ c₁ := (mul_nonneg (norm_nonneg T) (norm_nonneg S₁)).trans hnorm₁
  refine ⟨S₁.comp S₂, ?_, ?_⟩
  · rw [ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc S₂ R T, hS₂R,
      ContinuousLinearMap.id_comp, hS₁T]
  · calc ‖R.comp T‖ * ‖S₁.comp S₂‖
        ≤ (‖R‖ * ‖T‖) * (‖S₁‖ * ‖S₂‖) :=
          mul_le_mul (opNorm_comp_le R T) (opNorm_comp_le S₁ S₂)
            (norm_nonneg _) (mul_nonneg (norm_nonneg R) (norm_nonneg T))
      _ = (‖T‖ * ‖S₁‖) * (‖R‖ * ‖S₂‖) := by ring
      _ ≤ c₁ * c₂ := mul_le_mul hnorm₁ hnorm₂
          (mul_nonneg (norm_nonneg R) (norm_nonneg S₂)) hc₁

/-- The adjoint of a `c`-retraction is a `c`-coretraction. -/
theorem IsRetractionWith.precompDual {c : ℝ} {T : E →L[𝕜] F} (hT : T.IsRetractionWith c) :
    (ContinuousLinearMap.precomp 𝕜 T :
      StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).IsCoretractionWith c := by
  obtain ⟨S, hTS, hnorm⟩ := hT
  refine ⟨ContinuousLinearMap.precomp 𝕜 S, ?_, ?_⟩
  · rw [← ContinuousLinearMap.precomp_comp, hTS, ContinuousLinearMap.precomp_id]
  · calc ‖(ContinuousLinearMap.precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E)‖ *
          ‖(ContinuousLinearMap.precomp 𝕜 S : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 F)‖
        ≤ ‖T‖ * ‖S‖ := mul_le_mul (norm_precomp_le T) (norm_precomp_le S)
            (norm_nonneg _) (norm_nonneg T)
      _ ≤ c := hnorm

/-- The adjoint of a `c`-coretraction is a `c`-retraction. -/
theorem IsCoretractionWith.precompDual {c : ℝ} {T : E →L[𝕜] F} (hT : T.IsCoretractionWith c) :
    (ContinuousLinearMap.precomp 𝕜 T :
      StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).IsRetractionWith c := by
  obtain ⟨S, hST, hnorm⟩ := hT
  refine ⟨ContinuousLinearMap.precomp 𝕜 S, ?_, ?_⟩
  · rw [← ContinuousLinearMap.precomp_comp, hST, ContinuousLinearMap.precomp_id]
  · calc ‖(ContinuousLinearMap.precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E)‖ *
          ‖(ContinuousLinearMap.precomp 𝕜 S : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 F)‖
        ≤ ‖T‖ * ‖S‖ := mul_le_mul (norm_precomp_le T) (norm_precomp_le S)
            (norm_nonneg _) (norm_nonneg T)
      _ ≤ c := hnorm

end RetractionsAndComplementation

end ContinuousLinearMap

namespace Submodule

section Complementation

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- A submodule `S ≤ E` is **$c$-complemented** in `E` if its continuous linear inclusion
`S.subtypeL : S →L[𝕜] E` is a `c`-coretraction. -/
def IsComplementedWith (c : ℝ) (S : Submodule 𝕜 E) : Prop :=
  S.subtypeL.IsCoretractionWith c

@[simp] lemma isComplementedWith_iff (c : ℝ) (S : Submodule 𝕜 E) :
    S.IsComplementedWith c ↔ S.subtypeL.IsCoretractionWith c := Iff.rfl

/-- A submodule `S ≤ E` is **weakly $c$-complemented** in `E` if the restriction map
`precomp 𝕜 S.subtypeL : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 S` is a `c`-retraction. -/
def IsWeaklyComplementedWith (c : ℝ) (S : Submodule 𝕜 E) : Prop :=
  (ContinuousLinearMap.precomp 𝕜 S.subtypeL :
    StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 S).IsRetractionWith c

@[simp] lemma isWeaklyComplementedWith_iff (c : ℝ) (S : Submodule 𝕜 E) :
    S.IsWeaklyComplementedWith c ↔
      (ContinuousLinearMap.precomp 𝕜 S.subtypeL :
        StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 S).IsRetractionWith c := Iff.rfl

/-- Every `c`-complemented subspace is weakly `c`-complemented. -/
theorem IsComplementedWith.isWeaklyComplementedWith {c : ℝ} {S : Submodule 𝕜 E}
    (hS : S.IsComplementedWith c) : S.IsWeaklyComplementedWith c :=
  hS.precompDual

/-- For `0 ≤ c`, a submodule `S ≤ E` is `c`-complemented in `E` iff there exists a bounded linear
idempotent `P : E →L[𝕜] E` (`P.comp P = P`) with `LinearMap.range P.toLinearMap = S` and
`‖P‖ ≤ c`. -/
theorem isComplementedWith_iff_exists_projection {c : ℝ} (hc : 0 ≤ c) (S : Submodule 𝕜 E) :
    S.IsComplementedWith c ↔
      ∃ P : E →L[𝕜] E, P.comp P = P ∧ LinearMap.range P.toLinearMap = S ∧ ‖P‖ ≤ c := by
  constructor
  · rintro ⟨R, hRS, hnorm⟩
    by_cases hbot : S = ⊥
    · subst hbot
      refine ⟨0, by ext; simp, ?_, by simpa using hc⟩
      ext x; simp
    · let P : E →L[𝕜] E := S.subtypeL.comp R
      refine ⟨P, ?_, ?_, ?_⟩
      · change (S.subtypeL.comp R).comp (S.subtypeL.comp R) = S.subtypeL.comp R
        rw [ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc R S.subtypeL R, hRS,
          ContinuousLinearMap.id_comp]
      · ext x
        constructor
        · rintro ⟨y, rfl⟩
          exact (R y).2
        · intro hx
          refine ⟨x, ?_⟩
          have hRx : R x = ⟨x, hx⟩ := by
            simpa using congrArg (fun L : S →L[𝕜] S ↦ L ⟨x, hx⟩) hRS
          change (R x : E) = x
          rw [hRx]
      · calc ‖P‖ ≤ ‖S.subtypeL‖ * ‖R‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ c := hnorm
  · rintro ⟨P, hP2, hrange, hPnorm⟩
    let R : E →L[𝕜] S := P.codRestrict S fun x ↦ hrange ▸ LinearMap.mem_range_self P.toLinearMap x
    have hRS : R.comp S.subtypeL = ContinuousLinearMap.id 𝕜 S := by
      ext ⟨x, hx⟩
      have hx_rng : x ∈ LinearMap.range P.toLinearMap := hrange.symm ▸ hx
      obtain ⟨y, rfl⟩ := hx_rng
      change P (P y) = P y
      exact congrArg (fun L : E →L[𝕜] E ↦ L y) hP2
    have hRnorm : ‖R‖ ≤ ‖P‖ :=
      R.opNorm_le_bound (norm_nonneg P) fun x ↦ P.le_opNorm x
    refine ⟨R, hRS, ?_⟩
    calc ‖S.subtypeL‖ * ‖R‖ ≤ 1 * ‖P‖ :=
        mul_le_mul S.norm_subtypeL_le hRnorm (norm_nonneg R) zero_le_one
      _ = ‖P‖ := one_mul ‖P‖
      _ ≤ c := hPnorm

end Complementation

end Submodule

namespace NormedSpace

section Dixmier

variable (𝕜 E : Type*) [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The **Dixmier projection** on the third topological dual `E^{***}`:
`inclusionInDoubleDual (StrongDual 𝕜 E) ∘L precomp 𝕜 (inclusionInDoubleDual 𝕜 E)`, a contractive
idempotent onto the canonical copy of `E^*` inside `E^{***}`. -/
def dixmierProjection :
    StrongDual 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 E)) →L[𝕜]
      StrongDual 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 E)) :=
  (inclusionInDoubleDual 𝕜 (StrongDual 𝕜 E)).comp
    (ContinuousLinearMap.precomp 𝕜 (inclusionInDoubleDual 𝕜 E))

variable {𝕜 E}

/-- Adjoint of `inclusionInDoubleDual 𝕜 E` is a left inverse to
`inclusionInDoubleDual 𝕜 (StrongDual 𝕜 E)`. -/
@[simp]
theorem precomp_inclusionInDoubleDual_comp_inclusionInDoubleDual :
    (ContinuousLinearMap.precomp 𝕜 (inclusionInDoubleDual 𝕜 E)).comp
      (inclusionInDoubleDual 𝕜 (StrongDual 𝕜 E)) =
      ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 E) := by
  ext f x
  rfl

/-- `dixmierProjection 𝕜 E` is idempotent (`P ∘L P = P`). -/
@[simp]
theorem dixmierProjection_idem :
    (dixmierProjection 𝕜 E).comp (dixmierProjection 𝕜 E) = dixmierProjection 𝕜 E := by
  dsimp [dixmierProjection]
  rw [ContinuousLinearMap.comp_assoc,
    ← ContinuousLinearMap.comp_assoc (ContinuousLinearMap.precomp 𝕜 (inclusionInDoubleDual 𝕜 E)),
    precomp_inclusionInDoubleDual_comp_inclusionInDoubleDual, ContinuousLinearMap.id_comp]

/-- `dixmierProjection 𝕜 E` is contractive (`‖dixmierProjection 𝕜 E‖ ≤ 1`). -/
theorem norm_dixmierProjection_le : ‖dixmierProjection 𝕜 E‖ ≤ 1 := by
  dsimp [dixmierProjection]
  set Q : StrongDual 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 E)) →L[𝕜] StrongDual 𝕜 E :=
    ContinuousLinearMap.precomp 𝕜 (inclusionInDoubleDual 𝕜 E)
  have hQ_le : ‖Q‖ ≤ 1 :=
    (ContinuousLinearMap.norm_precomp_le (inclusionInDoubleDual 𝕜 E)).trans
      (inclusionInDoubleDual_norm_le 𝕜 E)
  have hI_le : ‖inclusionInDoubleDual 𝕜 (StrongDual 𝕜 E)‖ ≤ 1 :=
    inclusionInDoubleDual_norm_le 𝕜 (StrongDual 𝕜 E)
  calc ‖(inclusionInDoubleDual 𝕜 (StrongDual 𝕜 E)).comp Q‖
      ≤ ‖inclusionInDoubleDual 𝕜 (StrongDual 𝕜 E)‖ * ‖Q‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * 1 := mul_le_mul hI_le hQ_le (ContinuousLinearMap.opNorm_nonneg Q) zero_le_one
    _ = 1 := one_mul 1

/-- `precomp 𝕜 (inclusionInDoubleDual 𝕜 E)` exhibits `StrongDual 𝕜 E` as a `1`-retract of the third
dual `E^{***}`, and `inclusionInDoubleDual 𝕜 (StrongDual 𝕜 E)` is a `1`-coretraction. -/
theorem isRetractionWith_one_dixmier :
    (ContinuousLinearMap.precomp 𝕜 (inclusionInDoubleDual 𝕜 E) :
      StrongDual 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 E)) →L[𝕜] StrongDual 𝕜 E).IsRetractionWith 1 ∧
    (inclusionInDoubleDual 𝕜 (StrongDual 𝕜 E)).IsCoretractionWith 1 := by
  set Q : StrongDual 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 E)) →L[𝕜] StrongDual 𝕜 E :=
    ContinuousLinearMap.precomp 𝕜 (inclusionInDoubleDual 𝕜 E)
  have hQ_le : ‖Q‖ ≤ 1 :=
    (ContinuousLinearMap.norm_precomp_le (inclusionInDoubleDual 𝕜 E)).trans
      (inclusionInDoubleDual_norm_le 𝕜 E)
  have hI_le : ‖inclusionInDoubleDual 𝕜 (StrongDual 𝕜 E)‖ ≤ 1 :=
    inclusionInDoubleDual_norm_le 𝕜 (StrongDual 𝕜 E)
  have hnorm : ‖Q‖ * ‖inclusionInDoubleDual 𝕜 (StrongDual 𝕜 E)‖ ≤ 1 :=
    calc ‖Q‖ * ‖inclusionInDoubleDual 𝕜 (StrongDual 𝕜 E)‖
        ≤ 1 * 1 := mul_le_mul hQ_le hI_le
            (ContinuousLinearMap.opNorm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  exact ⟨⟨inclusionInDoubleDual 𝕜 (StrongDual 𝕜 E),
      precomp_inclusionInDoubleDual_comp_inclusionInDoubleDual, hnorm⟩,
    ⟨Q, precomp_inclusionInDoubleDual_comp_inclusionInDoubleDual, by linarith⟩⟩

end Dixmier

end NormedSpace

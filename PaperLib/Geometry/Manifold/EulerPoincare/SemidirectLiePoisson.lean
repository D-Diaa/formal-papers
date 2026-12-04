module

public import PaperLib.Algebra.Lie.KupershmidtOperator.SemidirectProduct
public import PaperLib.Algebra.Lie.InvertibleDerivation
public import PaperLib.Geometry.Manifold.CartanCalculus
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import TauCeti.Geometry.Manifold.LieAlgebroid.Tangent

import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Semidirect-Product Lie Algebras, Lie--Poisson Two-Cocycles, and Coadjoint Untangling

This module connects `LieAlgebra.LieModuleSemidirect` and `LinearMap.BilinForm.IsLieTwoCocycle` to
infinite-dimensional differential geometry and Lie--Poisson mechanics under standard Lean axioms:

1. **Vector-field--function semidirect-product Lie algebra** (`VectFuncLieAlgebra`): equips smooth
   vector fields and smooth real functions on a manifold `M` with `LieRing`/`LieAlgebra ℝ` and
   `LieRingModule`/`LieModule ℝ` structures via `LieAlgebroid.tangent` and `vectorFieldDerivation`,
   realizing `Vect(M) ⋉ C^∞(M, ℝ)` as `LieAlgebra.LieModuleSemidirect`.
2. **Cocycle-modified Lie--Poisson brackets and coadjoint untangling** (`liePoissonSigmaBracket`,
   `IsVariationalDeriv`, `invariantPairingCocycle`, `pointEvalCocycle`, `coadjointUntangling_eq`):
   over any commutative ring `R` (or field `R` for inversion, and nontrivially normed field `𝕜`
   for directional variational derivatives), proves skew-symmetry, the Cendra--Marsden--Ratiu cyclic
   Jacobi equivalence with `LinearMap.BilinForm.IsLieTwoCocycle`, invariant-pairing `2`-cocycles on
   `LieModuleSemidirect L (V₁ × V₂)`, the point-evaluation `2`-cocycle on `VectFuncLieAlgebra`, and
   momentum-shift untangling.

## Main declarations

* `EulerPoincare.VectFuncLieAlgebra`, `EulerPoincare.instLieRingSmoothVectorField`,
  `EulerPoincare.instLieAlgebraSmoothVectorField`, `EulerPoincare.smoothVectorField_lie_apply`,
  `EulerPoincare.instLieRingModuleSmoothVectorFieldContMDiffMap`,
  `EulerPoincare.instLieModuleSmoothVectorFieldContMDiffMap`,
  `EulerPoincare.smoothVectorField_smul_function_apply`,
  `EulerPoincare.vectFuncLieAlgebra_liePart_lie`,
  `EulerPoincare.vectFuncLieAlgebra_modPart_lie`.
* `EulerPoincare.liePoissonSigmaBracket`, `EulerPoincare.liePoissonSigmaBracket_skew`,
  `EulerPoincare.IsVariationalDeriv`, `EulerPoincare.isVariationalDeriv_linear`,
  `EulerPoincare.liePoissonSigmaBracket_jacobi_on_linear_iff`.
* `EulerPoincare.invariantPairingCocycle`, `EulerPoincare.isAlt_invariantPairingCocycle`,
  `EulerPoincare.isLieTwoCocycle_invariantPairing`, `EulerPoincare.pointEvalCocycle`,
  `EulerPoincare.isAlt_pointEvalCocycle`, `EulerPoincare.isLieTwoCocycle_pointEvalCocycle`.
* `EulerPoincare.semidirectDualPairing`, `EulerPoincare.momentumShift`,
  `EulerPoincare.shiftedVariationalDeriv`,
  `EulerPoincare.coadjointUntangling_eq_of_mul_eq_neg_one`,
  `EulerPoincare.coadjointUntangling_eq`.
-/

public section

noncomputable section

open Bundle Manifold PaperLib TauCeti VectorField
open scoped ContDiff

namespace EulerPoincare

/-! ### 1. Vector-field and function specialization of `LieModuleSemidirect` -/

section VectFuncLieAlgebra

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- Smooth vector fields on `M` form a `LieRing` under the tangent Lie algebroid bracket
`(LieAlgebroid.tangent I M).bracket`. -/
scoped instance instLieRingSmoothVectorField :
    LieRing Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ where
  bracket X Y := (LieAlgebroid.tangent I M).bracket X Y
  add_lie X Y Z := by
    change (LieAlgebroid.tangent I M).bracket (X + Y) Z =
      (LieAlgebroid.tangent I M).bracket X Z + (LieAlgebroid.tangent I M).bracket Y Z
    rw [map_add, LinearMap.add_apply]
  lie_add X Y Z := ((LieAlgebroid.tangent I M).bracket X).map_add Y Z
  lie_self X := (LieAlgebroid.tangent I M).bracket_self X
  leibniz_lie X Y Z := (LieAlgebroid.tangent I M).bracket_bracket X Y Z

/-- Smooth vector fields on `M` form a real `LieAlgebra` under
`(LieAlgebroid.tangent I M).bracket`. -/
scoped instance instLieAlgebraSmoothVectorField :
    LieAlgebra ℝ Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ where
  lie_smul c X Y := ((LieAlgebroid.tangent I M).bracket X).map_smul c Y

/-- Pointwise evaluation of the Lie bracket of two smooth vector fields. -/
theorem smoothVectorField_lie_apply
    (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    ⁅X, Y⁆ x = mlieBracket I X Y x :=
  LieAlgebroid.tangent_bracket_apply X Y x

/-- Smooth vector fields act on `C^∞(M, ℝ)` as a `LieRingModule` via `vectorFieldDerivation`. -/
scoped instance instLieRingModuleSmoothVectorFieldContMDiffMap :
    LieRingModule Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ C^∞⟮I, M; ℝ⟯ where
  bracket X f := vectorFieldDerivation X f
  add_lie X Y f := by
    change vectorFieldDerivation (X + Y) f = vectorFieldDerivation X f + vectorFieldDerivation Y f
    rw [map_add, add_apply]
  lie_add X f g := (vectorFieldDerivation X).map_add f g
  leibniz_lie X Y f := by
    have h2 : minSmoothness ℝ 2 ≤ ∞ := by simp
    have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le h2
    ext x
    change vectorFieldDerivation X (vectorFieldDerivation Y f) x =
      vectorFieldDerivation ⁅X, Y⁆ f x + vectorFieldDerivation Y (vectorFieldDerivation X f) x
    have hX : ⇑(vectorFieldDerivation X f) = fun y ↦ mvfderiv I f y (X y) :=
      funext fun y ↦ ContMDiffSection.vectorFieldDerivation_apply_apply X f y
    have hY : ⇑(vectorFieldDerivation Y f) = fun y ↦ mvfderiv I f y (Y y) :=
      funext fun y ↦ ContMDiffSection.vectorFieldDerivation_apply_apply Y f y
    simp only [ContMDiffSection.vectorFieldDerivation_apply_apply, smoothVectorField_lie_apply]
    rw [hX, hY, mvfderiv_mlieBracket f.contMDiff.contMDiffAt h2
      (X.contMDiff.mdifferentiableAt (by simp))
      (Y.contMDiff.mdifferentiableAt (by simp))]
    ring

/-- Smooth vector fields act on `C^∞(M, ℝ)` as a real `LieModule` via `vectorFieldDerivation`. -/
scoped instance instLieModuleSmoothVectorFieldContMDiffMap :
    LieModule ℝ Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ C^∞⟮I, M; ℝ⟯ where
  smul_lie c X f := by
    change vectorFieldDerivation (c • X) f = c • vectorFieldDerivation X f
    rw [map_smul]
    rfl
  lie_smul c X f := (vectorFieldDerivation X).map_smul c f

/-- Pointwise evaluation of the Lie module action of a smooth vector field on a smooth function. -/
theorem smoothVectorField_smul_function_apply
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (f : C^∞⟮I, M; ℝ⟯) (x : M) :
    ⁅X, f⁆ x = mvfderiv I f x (X x) :=
  ContMDiffSection.vectorFieldDerivation_apply_apply X f x

end VectFuncLieAlgebra

/-- The concrete semidirect-product Lie algebra `Vect(M) ⋉ C^∞(M, ℝ)` of smooth vector fields
and smooth real functions on a manifold `M`, instantiated via `LieAlgebra.LieModuleSemidirect`. -/
abbrev VectFuncLieAlgebra {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] : Type _ :=
  LieAlgebra.LieModuleSemidirect Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ C^∞⟮I, M; ℝ⟯

section VectFuncLieAlgebraBracket

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- The vector-field component of `⁅(X₁, v₁), (X₂, v₂)⁆` in `VectFuncLieAlgebra I M` is
`(LieAlgebroid.tangent I M).bracket X₁ X₂`. -/
theorem vectFuncLieAlgebra_liePart_lie (a b : VectFuncLieAlgebra I M) :
    ⁅a, b⁆.liePart = (LieAlgebroid.tangent I M).bracket a.liePart b.liePart := rfl

/-- The function component of `⁅(X₁, v₁), (X₂, v₂)⁆` in `VectFuncLieAlgebra I M` is
`vectorFieldDerivation X₁ v₂ - vectorFieldDerivation X₂ v₁`. -/
theorem vectFuncLieAlgebra_modPart_lie (a b : VectFuncLieAlgebra I M) :
    ⁅a, b⁆.modPart =
      vectorFieldDerivation a.liePart b.modPart - vectorFieldDerivation b.liePart a.modPart := rfl

end VectFuncLieAlgebraBracket

/-! ### 2. `Σ`-modified Lie--Poisson brackets, invariant cocycles, and untangling -/

section LieTwoCocycleAndPoisson

/-- The `Σ`-modified Lie--Poisson bracket `{F, G}^Σ(μ) = ⟨μ, [dF(μ), dG(μ)]⟩ + Σ(dF(μ), dG(μ))`
associated to a dual pairing `pair` and a bilinear form `sigma`. -/
@[expose] def liePoissonSigmaBracket {R L LDual : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [AddCommGroup LDual] [Module R LDual]
    (pair : LDual →ₗ[R] L →ₗ[R] R) (sigma : LinearMap.BilinForm R L)
    (dF dG : LDual → L) : LDual → R :=
  fun μ ↦ pair μ ⁅dF μ, dG μ⁆ + sigma (dF μ) (dG μ)

/-- Definitional formula for `liePoissonSigmaBracket`. -/
theorem liePoissonSigmaBracket_def {R L LDual : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [AddCommGroup LDual] [Module R LDual]
    (pair : LDual →ₗ[R] L →ₗ[R] R) (sigma : LinearMap.BilinForm R L)
    (dF dG : LDual → L) :
    liePoissonSigmaBracket pair sigma dF dG =
      fun μ ↦ pair μ ⁅dF μ, dG μ⁆ + sigma (dF μ) (dG μ) := rfl

/-- Evaluation formula for `liePoissonSigmaBracket`. -/
@[simp, grind =]
theorem liePoissonSigmaBracket_apply {R L LDual : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [AddCommGroup LDual] [Module R LDual]
    (pair : LDual →ₗ[R] L →ₗ[R] R) (sigma : LinearMap.BilinForm R L)
    (dF dG : LDual → L) (μ : LDual) :
    liePoissonSigmaBracket pair sigma dF dG μ = pair μ ⁅dF μ, dG μ⁆ + sigma (dF μ) (dG μ) := rfl

/-- Skew-symmetry of the `Σ`-modified Lie--Poisson bracket when `sigma` is alternating
(`sigma.IsAlt`). -/
theorem liePoissonSigmaBracket_skew {R L LDual : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [AddCommGroup LDual] [Module R LDual]
    (pair : LDual →ₗ[R] L →ₗ[R] R) {sigma : LinearMap.BilinForm R L}
    (hsigma : sigma.IsAlt) (dF dG : LDual → L) (μ : LDual) :
    liePoissonSigmaBracket pair sigma dF dG μ = -liePoissonSigmaBracket pair sigma dG dF μ := by
  simp only [liePoissonSigmaBracket_apply, ← lie_skew (dG μ) (dF μ), map_neg,
    ← hsigma.neg_eq (dG μ) (dF μ)]
  abel

/-- `dF : LDual → L` is a variational derivative of `F : LDual → 𝕜` with respect to `pair` if
the directional derivative of `F` along every `δμ` at `μ` is `pair δμ (dF μ)`. -/
def IsVariationalDeriv {𝕜 L LDual : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup L] [Module 𝕜 L] [AddCommGroup LDual] [Module 𝕜 LDual]
    (pair : LDual →ₗ[𝕜] L →ₗ[𝕜] 𝕜) (F : LDual → 𝕜) (dF : LDual → L) : Prop :=
  ∀ μ δμ : LDual, HasDerivAt (fun t : 𝕜 ↦ F (μ + t • δμ)) (pair δμ (dF μ)) 0

/-- Equivalence characterization of `IsVariationalDeriv`. -/
@[simp, grind =]
theorem isVariationalDeriv_iff {𝕜 L LDual : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup L] [Module 𝕜 L] [AddCommGroup LDual] [Module 𝕜 LDual]
    (pair : LDual →ₗ[𝕜] L →ₗ[𝕜] 𝕜) (F : LDual → 𝕜) (dF : LDual → L) :
    IsVariationalDeriv pair F dF ↔
      ∀ μ δμ : LDual, HasDerivAt (fun t : 𝕜 ↦ F (μ + t • δμ)) (pair δμ (dF μ)) 0 := Iff.rfl

/-- Every affine functional `μ ↦ pair μ ξ + c` has constant variational derivative `ξ`. -/
theorem isVariationalDeriv_linear {𝕜 L LDual : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup L] [Module 𝕜 L] [AddCommGroup LDual] [Module 𝕜 LDual]
    (pair : LDual →ₗ[𝕜] L →ₗ[𝕜] 𝕜) (ξ : L) (c : 𝕜) :
    IsVariationalDeriv pair (fun μ ↦ pair μ ξ + c) (fun _ ↦ ξ) := by
  intro μ δμ
  have hfn : (fun t : 𝕜 ↦ pair (μ + t • δμ) ξ + c) = fun t : 𝕜 ↦ t * pair δμ ξ + (pair μ ξ + c) :=
    funext fun t ↦ by
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      ring
  rw [hfn]
  simpa using ((hasDerivAt_id (0 : 𝕜)).mul_const (pair δμ ξ)).add_const (pair μ ξ + c)

/-- **Cendra--Marsden--Ratiu Jacobi characterization.** For any bilinear form `sigma`, the
`Σ`-modified Lie--Poisson bracket satisfies the cyclic Jacobi identity on all linear functionals
`ℓ_ξ(μ) = pair μ ξ` if and only if `sigma` satisfies the Chevalley--Eilenberg `2`-cocycle
identity `LinearMap.BilinForm.IsLieTwoCocycle sigma`. -/
theorem liePoissonSigmaBracket_jacobi_on_linear_iff
    {R L LDual : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [AddCommGroup LDual] [Module R LDual]
    (pair : LDual →ₗ[R] L →ₗ[R] R) (sigma : LinearMap.BilinForm R L) :
    (∀ (μ : LDual) (ξ η ζ : L),
      liePoissonSigmaBracket pair sigma (fun _ ↦ ⁅ξ, η⁆) (fun _ ↦ ζ) μ +
        liePoissonSigmaBracket pair sigma (fun _ ↦ ⁅η, ζ⁆) (fun _ ↦ ξ) μ +
        liePoissonSigmaBracket pair sigma (fun _ ↦ ⁅ζ, ξ⁆) (fun _ ↦ η) μ = 0) ↔
      sigma.IsLieTwoCocycle := by
  have hjac : ∀ (μ : LDual) (ξ η ζ : L),
      liePoissonSigmaBracket pair sigma (fun _ ↦ ⁅ξ, η⁆) (fun _ ↦ ζ) μ +
        liePoissonSigmaBracket pair sigma (fun _ ↦ ⁅η, ζ⁆) (fun _ ↦ ξ) μ +
        liePoissonSigmaBracket pair sigma (fun _ ↦ ⁅ζ, ξ⁆) (fun _ ↦ η) μ =
      sigma ⁅ξ, η⁆ ζ + sigma ⁅η, ζ⁆ ξ + sigma ⁅ζ, ξ⁆ η := by
    intro μ ξ η ζ
    simp only [liePoissonSigmaBracket_apply]
    have hj : ⁅⁅ξ, η⁆, ζ⁆ + ⁅⁅η, ζ⁆, ξ⁆ + ⁅⁅ζ, ξ⁆, η⁆ = 0 := by
      rw [← lie_skew ⁅ξ, η⁆ ζ, ← lie_skew ⁅η, ζ⁆ ξ, ← lie_skew ⁅ζ, ξ⁆ η]
      have h := lie_jacobi ζ ξ η
      calc
        -⁅ζ, ⁅ξ, η⁆⁆ + -⁅ξ, ⁅η, ζ⁆⁆ + -⁅η, ⁅ζ, ξ⁆⁆ =
            -(⁅ζ, ⁅ξ, η⁆⁆ + ⁅ξ, ⁅η, ζ⁆⁆ + ⁅η, ⁅ζ, ξ⁆⁆) := by abel
        _ = 0 := by rw [h, neg_zero]
    have h1 : pair μ ⁅⁅ξ, η⁆, ζ⁆ + pair μ ⁅⁅η, ζ⁆, ξ⁆ + pair μ ⁅⁅ζ, ξ⁆, η⁆ = 0 := by
      rw [← map_add, ← map_add, hj, map_zero]
    calc
      (pair μ ⁅⁅ξ, η⁆, ζ⁆ + sigma ⁅ξ, η⁆ ζ) +
          (pair μ ⁅⁅η, ζ⁆, ξ⁆ + sigma ⁅η, ζ⁆ ξ) +
          (pair μ ⁅⁅ζ, ξ⁆, η⁆ + sigma ⁅ζ, ξ⁆ η)
        = (pair μ ⁅⁅ξ, η⁆, ζ⁆ + pair μ ⁅⁅η, ζ⁆, ξ⁆ + pair μ ⁅⁅ζ, ξ⁆, η⁆) +
            (sigma ⁅ξ, η⁆ ζ + sigma ⁅η, ζ⁆ ξ + sigma ⁅ζ, ξ⁆ η) := by abel
      _ = sigma ⁅ξ, η⁆ ζ + sigma ⁅η, ζ⁆ ξ + sigma ⁅ζ, ξ⁆ η := by rw [h1, zero_add]
  rw [LinearMap.BilinForm.isLieTwoCocycle_iff]
  constructor
  · intro h ξ η ζ
    have h0 := h 0 ξ η ζ
    rwa [hjac 0 ξ η ζ] at h0
  · intro hc μ ξ η ζ
    rw [hjac μ ξ η ζ, hc ξ η ζ]

section InvariantPairingCocycle

/-- Product `LieRingModule` structure on `V₁ × V₂` for diagonal action of `L`. -/
scoped instance instLieRingModuleProd {L V₁ V₂ : Type*} [LieRing L]
    [AddCommGroup V₁] [AddCommGroup V₂] [LieRingModule L V₁] [LieRingModule L V₂] :
    LieRingModule L (V₁ × V₂) where
  bracket X v := (⁅X, v.1⁆, ⁅X, v.2⁆)
  add_lie X Y v := by ext <;> exact add_lie X Y _
  lie_add X u w := by ext <;> exact lie_add X _ _
  leibniz_lie X Y v := by ext <;> exact leibniz_lie X Y _

/-- Product `LieModule` structure on `V₁ × V₂` for diagonal action of `L`. -/
scoped instance instLieModuleProd {R L V₁ V₂ : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [AddCommGroup V₁] [Module R V₁] [AddCommGroup V₂] [Module R V₂]
    [LieRingModule L V₁] [LieRingModule L V₂] [LieModule R L V₁] [LieModule R L V₂] :
    LieModule R L (V₁ × V₂) where
  smul_lie c X v := by ext <;> exact smul_lie c X _
  lie_smul c X v := by ext <;> exact lie_smul c X _

private theorem prod_lie_fst {L V₁ V₂ : Type*} [LieRing L] [AddCommGroup V₁] [AddCommGroup V₂]
    [LieRingModule L V₁] [LieRingModule L V₂] (X : L) (v : V₁ × V₂) :
    ⁅X, v⁆.1 = ⁅X, v.1⁆ := rfl

private theorem prod_lie_snd {L V₁ V₂ : Type*} [LieRing L] [AddCommGroup V₁] [AddCommGroup V₂]
    [LieRingModule L V₁] [LieRingModule L V₂] (X : L) (v : V₁ × V₂) :
    ⁅X, v⁆.2 = ⁅X, v.2⁆ := rfl

/-- The bilinear `2`-cochain `Σ_s((X₁, u₁, w₁), (X₂, u₂, w₂)) = s * (pairV u₁ w₂ - pairV u₂ w₁)`
on `LieAlgebra.LieModuleSemidirect L (V₁ × V₂)` induced by a pairing `pairV : V₁ →ₗ[R] V₂ →ₗ[R] R`.
-/
@[expose] def invariantPairingCocycle {R L V₁ V₂ : Type*} [CommRing R]
    [AddCommGroup L] [Module R L]
    [AddCommGroup V₁] [Module R V₁] [AddCommGroup V₂] [Module R V₂]
    (pairV : V₁ →ₗ[R] V₂ →ₗ[R] R) (s : R) :
    LinearMap.BilinForm R (LieAlgebra.LieModuleSemidirect L (V₁ × V₂)) :=
  LinearMap.mk₂ R
    (fun x y ↦ s * (pairV x.modPart.1 y.modPart.2 - pairV y.modPart.1 x.modPart.2))
    (fun x₁ x₂ y ↦ by
      simp only [LieAlgebra.LieModuleSemidirect.modPart_add, Prod.fst_add, Prod.snd_add, map_add,
        LinearMap.add_apply]
      ring)
    (fun c x y ↦ by
      simp only [LieAlgebra.LieModuleSemidirect.modPart_smul, Prod.smul_fst, Prod.smul_snd,
        map_smul, LinearMap.smul_apply, smul_eq_mul]
      ring)
    (fun x y₁ y₂ ↦ by
      simp only [LieAlgebra.LieModuleSemidirect.modPart_add, Prod.fst_add, Prod.snd_add, map_add,
        LinearMap.add_apply]
      ring)
    (fun c x y ↦ by
      simp only [LieAlgebra.LieModuleSemidirect.modPart_smul, Prod.smul_fst, Prod.smul_snd,
        map_smul, LinearMap.smul_apply, smul_eq_mul]
      ring)

/-- Evaluation formula for `invariantPairingCocycle`. -/
@[simp, grind =]
theorem invariantPairingCocycle_apply {R L V₁ V₂ : Type*} [CommRing R]
    [AddCommGroup L] [Module R L]
    [AddCommGroup V₁] [Module R V₁] [AddCommGroup V₂] [Module R V₂]
    (pairV : V₁ →ₗ[R] V₂ →ₗ[R] R) (s : R)
    (x y : LieAlgebra.LieModuleSemidirect L (V₁ × V₂)) :
    invariantPairingCocycle pairV s x y =
      s * (pairV x.modPart.1 y.modPart.2 - pairV y.modPart.1 x.modPart.2) :=
  rfl

/-- `invariantPairingCocycle pairV s` is alternating (`IsAlt`) for every bilinear pairing `pairV`
and scalar `s`. -/
theorem isAlt_invariantPairingCocycle {R L V₁ V₂ : Type*} [CommRing R]
    [AddCommGroup L] [Module R L]
    [AddCommGroup V₁] [Module R V₁] [AddCommGroup V₂] [Module R V₂]
    (pairV : V₁ →ₗ[R] V₂ →ₗ[R] R) (s : R) :
    (invariantPairingCocycle (L := L) pairV s).IsAlt := fun x ↦ by
  simp only [invariantPairingCocycle_apply, sub_self, mul_zero]

/-- If `pairV : V₁ →ₗ[R] V₂ →ₗ[R] R` is `L`-invariant, then `invariantPairingCocycle pairV s`
satisfies `LinearMap.BilinForm.IsLieTwoCocycle` on `LieAlgebra.LieModuleSemidirect L (V₁ × V₂)`
for every `s : R`. -/
theorem isLieTwoCocycle_invariantPairing {R L V₁ V₂ : Type*} [CommRing R]
    [LieRing L] [LieAlgebra R L]
    [AddCommGroup V₁] [Module R V₁] [LieRingModule L V₁] [LieModule R L V₁]
    [AddCommGroup V₂] [Module R V₂] [LieRingModule L V₂] [LieModule R L V₂]
    (pairV : V₁ →ₗ[R] V₂ →ₗ[R] R)
    (hinv : ∀ (X : L) (u : V₁) (w : V₂), pairV ⁅X, u⁆ w + pairV u ⁅X, w⁆ = 0) (s : R) :
    (invariantPairingCocycle (L := L) pairV s).IsLieTwoCocycle := by
  rw [LinearMap.BilinForm.isLieTwoCocycle_iff]
  intro x y z
  simp only [invariantPairingCocycle_apply, LieAlgebra.LieModuleSemidirect.modPart_lie,
    Prod.snd_sub, Prod.fst_sub, prod_lie_fst, prod_lie_snd, map_sub, LinearMap.sub_apply]
  have h1 := hinv x.liePart y.modPart.1 z.modPart.2
  have h2 := hinv y.liePart x.modPart.1 z.modPart.2
  have h3 := hinv y.liePart z.modPart.1 x.modPart.2
  have h4 := hinv z.liePart y.modPart.1 x.modPart.2
  have h5 := hinv z.liePart x.modPart.1 y.modPart.2
  have h6 := hinv x.liePart z.modPart.1 y.modPart.2
  linear_combination s * h1 - s * h2 + s * h3 - s * h4 + s * h5 - s * h6

end InvariantPairingCocycle

section PointEvalCocycle

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- Point-evaluation Chevalley--Eilenberg `2`-cocycle on `VectFuncLieAlgebra I M` at `x₀ : M`:
`Σ_{x₀}((X₁, f₁), (X₂, f₂)) = (X₁ f₂)(x₀) - (X₂ f₁)(x₀)`. -/
@[expose] def pointEvalCocycle (x₀ : M) : LinearMap.BilinForm ℝ (VectFuncLieAlgebra I M) :=
  LinearMap.mk₂ ℝ
    (fun a b ↦ vectorFieldDerivation a.liePart b.modPart x₀ -
      vectorFieldDerivation b.liePart a.modPart x₀)
    (fun a₁ a₂ b ↦ by
      simp only [LieAlgebra.LieModuleSemidirect.liePart_add,
        LieAlgebra.LieModuleSemidirect.modPart_add, map_add, add_apply,
        ContMDiffMap.coe_add, Pi.add_apply]
      ring)
    (fun c a b ↦ by
      rw [LieAlgebra.LieModuleSemidirect.liePart_smul, LieAlgebra.LieModuleSemidirect.modPart_smul,
        map_smul, (vectorFieldDerivation b.liePart).map_smul]
      simp only [smul_apply, ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul]
      ring)
    (fun a b₁ b₂ ↦ by
      simp only [LieAlgebra.LieModuleSemidirect.liePart_add,
        LieAlgebra.LieModuleSemidirect.modPart_add, map_add, add_apply,
        ContMDiffMap.coe_add, Pi.add_apply]
      ring)
    (fun c a b ↦ by
      rw [LieAlgebra.LieModuleSemidirect.liePart_smul, LieAlgebra.LieModuleSemidirect.modPart_smul,
        (vectorFieldDerivation a.liePart).map_smul, map_smul]
      simp only [smul_apply, ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul]
      ring)

/-- Evaluation formula for `pointEvalCocycle`. -/
@[simp, grind =]
theorem pointEvalCocycle_apply (x₀ : M) (a b : VectFuncLieAlgebra I M) :
    pointEvalCocycle I M x₀ a b =
      vectorFieldDerivation a.liePart b.modPart x₀ -
        vectorFieldDerivation b.liePart a.modPart x₀ := rfl

/-- `pointEvalCocycle I M x₀` is alternating (`IsAlt`). -/
theorem isAlt_pointEvalCocycle (x₀ : M) :
    (pointEvalCocycle I M x₀).IsAlt := fun a ↦ by
  simp only [pointEvalCocycle_apply, sub_self]

/-- For every point `x₀ : M`, `pointEvalCocycle I M x₀` satisfies
`LinearMap.BilinForm.IsLieTwoCocycle` on `VectFuncLieAlgebra I M`. -/
theorem isLieTwoCocycle_pointEvalCocycle [FiniteDimensional ℝ E] (x₀ : M) :
    (pointEvalCocycle I M x₀).IsLieTwoCocycle := by
  rw [LinearMap.BilinForm.isLieTwoCocycle_iff]
  intro a b c
  have hbr : ∀ (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (f : C^∞⟮I, M; ℝ⟯),
      vectorFieldDerivation ((LieAlgebroid.tangent I M).bracket X Y) f x₀ =
        vectorFieldDerivation X (vectorFieldDerivation Y f) x₀ -
          vectorFieldDerivation Y (vectorFieldDerivation X f) x₀ := by
    intro X Y f
    have h := DFunLike.congr_fun
      (leibniz_lie (L₁ := Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) X Y f) x₀
    change vectorFieldDerivation X (vectorFieldDerivation Y f) x₀ =
      vectorFieldDerivation ((LieAlgebroid.tangent I M).bracket X Y) f x₀ +
        vectorFieldDerivation Y (vectorFieldDerivation X f) x₀ at h
    linarith
  simp only [pointEvalCocycle_apply, vectFuncLieAlgebra_liePart_lie, vectFuncLieAlgebra_modPart_lie,
    map_sub, ContMDiffMap.coe_sub, Pi.sub_apply, hbr]
  ring

end PointEvalCocycle

section CoadjointUntangling

/-- The natural dual pairing between `LDual × (V₂ × V₁)` and
`LieAlgebra.LieModuleSemidirect L (V₁ × V₂)` induced by `pairG : LDual →ₗ[R] L →ₗ[R] R` and
`pairV : V₁ →ₗ[R] V₂ →ₗ[R] R`. -/
@[expose] def semidirectDualPairing {R L LDual V₁ V₂ : Type*} [CommRing R]
    [AddCommGroup L] [Module R L] [AddCommGroup LDual] [Module R LDual]
    [AddCommGroup V₁] [Module R V₁] [AddCommGroup V₂] [Module R V₂]
    (pairG : LDual →ₗ[R] L →ₗ[R] R) (pairV : V₁ →ₗ[R] V₂ →ₗ[R] R) :
    (LDual × (V₂ × V₁)) →ₗ[R] LieAlgebra.LieModuleSemidirect L (V₁ × V₂) →ₗ[R] R :=
  LinearMap.mk₂ R
    (fun z x ↦ pairG z.1 x.liePart + pairV x.modPart.1 z.2.1 + pairV z.2.2 x.modPart.2)
    (fun z₁ z₂ x ↦ by
      simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]
      ring)
    (fun c z x ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, smul_eq_mul]
      ring)
    (fun z x₁ x₂ ↦ by
      simp only [LieAlgebra.LieModuleSemidirect.liePart_add,
        LieAlgebra.LieModuleSemidirect.modPart_add, Prod.fst_add,
        Prod.snd_add, map_add, LinearMap.add_apply]
      ring)
    (fun c z x ↦ by
      simp only [LieAlgebra.LieModuleSemidirect.liePart_smul,
        LieAlgebra.LieModuleSemidirect.modPart_smul, Prod.smul_fst,
        Prod.smul_snd, map_smul, LinearMap.smul_apply, smul_eq_mul]
      ring)

/-- Evaluation formula for `semidirectDualPairing`. -/
@[simp, grind =]
theorem semidirectDualPairing_apply {R L LDual V₁ V₂ : Type*} [CommRing R]
    [AddCommGroup L] [Module R L] [AddCommGroup LDual] [Module R LDual]
    [AddCommGroup V₁] [Module R V₁] [AddCommGroup V₂] [Module R V₂]
    (pairG : LDual →ₗ[R] L →ₗ[R] R) (pairV : V₁ →ₗ[R] V₂ →ₗ[R] R)
    (z : LDual × (V₂ × V₁)) (x : LieAlgebra.LieModuleSemidirect L (V₁ × V₂)) :
    semidirectDualPairing pairG pairV z x =
      pairG z.1 x.liePart + pairV x.modPart.1 z.2.1 + pairV z.2.2 x.modPart.2 := rfl

/-- The coadjoint momentum shift `(m, a, b) ↦ (m + c • J a b, a, b)` on `LDual × (V₂ × V₁)`. -/
@[expose] def momentumShift {R LDual V₁ V₂ : Type*} [CommRing R]
    [AddCommGroup LDual] [Module R LDual]
    [AddCommGroup V₁] [Module R V₁] [AddCommGroup V₂] [Module R V₂]
    (J : V₂ →ₗ[R] V₁ →ₗ[R] LDual) (c : R) :
    LDual × (V₂ × V₁) → LDual × (V₂ × V₁) :=
  fun z ↦ (z.1 + c • J z.2.1 z.2.2, z.2.1, z.2.2)

/-- Definitional formula for `momentumShift`. -/
theorem momentumShift_def {R LDual V₁ V₂ : Type*} [CommRing R]
    [AddCommGroup LDual] [Module R LDual]
    [AddCommGroup V₁] [Module R V₁] [AddCommGroup V₂] [Module R V₂]
    (J : V₂ →ₗ[R] V₁ →ₗ[R] LDual) (c : R) :
    momentumShift J c = fun z ↦ (z.1 + c • J z.2.1 z.2.2, z.2.1, z.2.2) := rfl

/-- Evaluation formula for `momentumShift`. -/
@[simp, grind =]
theorem momentumShift_apply {R LDual V₁ V₂ : Type*} [CommRing R]
    [AddCommGroup LDual] [Module R LDual]
    [AddCommGroup V₁] [Module R V₁] [AddCommGroup V₂] [Module R V₂]
    (J : V₂ →ₗ[R] V₁ →ₗ[R] LDual) (c : R) (m : LDual) (a : V₂) (b : V₁) :
    momentumShift J c (m, a, b) = (m + c • J a b, a, b) := rfl

/-- Pulled-back variational derivative along `momentumShift J c`: if `dF` is the variational
derivative of `F`, then `shiftedVariationalDeriv dF J c` is the variational derivative of
`F ∘ momentumShift J c`. -/
@[expose] def shiftedVariationalDeriv {R L LDual V₁ V₂ : Type*} [CommRing R]
    [LieRing L] [AddCommGroup LDual] [Module R LDual]
    [AddCommGroup V₁] [Module R V₁] [LieRingModule L V₁]
    [AddCommGroup V₂] [Module R V₂] [LieRingModule L V₂]
    (dF : LDual × (V₂ × V₁) → LieAlgebra.LieModuleSemidirect L (V₁ × V₂))
    (J : V₂ →ₗ[R] V₁ →ₗ[R] LDual) (c : R) :
    LDual × (V₂ × V₁) → LieAlgebra.LieModuleSemidirect L (V₁ × V₂) :=
  fun z ↦
    let v := dF (momentumShift J c z)
    ⟨v.liePart, (v.modPart.1 - c • ⁅v.liePart, z.2.2⁆, v.modPart.2 + c • ⁅v.liePart, z.2.1⁆)⟩

/-- Definitional formula for `shiftedVariationalDeriv`. -/
theorem shiftedVariationalDeriv_def {R L LDual V₁ V₂ : Type*} [CommRing R]
    [LieRing L] [AddCommGroup LDual] [Module R LDual]
    [AddCommGroup V₁] [Module R V₁] [LieRingModule L V₁]
    [AddCommGroup V₂] [Module R V₂] [LieRingModule L V₂]
    (dF : LDual × (V₂ × V₁) → LieAlgebra.LieModuleSemidirect L (V₁ × V₂))
    (J : V₂ →ₗ[R] V₁ →ₗ[R] LDual) (c : R) :
    shiftedVariationalDeriv dF J c = fun z ↦
      let v := dF (momentumShift J c z)
      ⟨v.liePart, (v.modPart.1 - c • ⁅v.liePart, z.2.2⁆, v.modPart.2 + c • ⁅v.liePart, z.2.1⁆)⟩ :=
  rfl

/-- Evaluation formula for `shiftedVariationalDeriv`. -/
@[simp, grind =]
theorem shiftedVariationalDeriv_apply {R L LDual V₁ V₂ : Type*} [CommRing R]
    [LieRing L] [AddCommGroup LDual] [Module R LDual]
    [AddCommGroup V₁] [Module R V₁] [LieRingModule L V₁]
    [AddCommGroup V₂] [Module R V₂] [LieRingModule L V₂]
    (dF : LDual × (V₂ × V₁) → LieAlgebra.LieModuleSemidirect L (V₁ × V₂))
    (J : V₂ →ₗ[R] V₁ →ₗ[R] LDual) (c : R) (m : LDual) (a : V₂) (b : V₁) :
    shiftedVariationalDeriv dF J c (m, a, b) =
      let v := dF (m + c • J a b, a, b)
      ⟨v.liePart, (v.modPart.1 - c • ⁅v.liePart, b⁆, v.modPart.2 + c • ⁅v.liePart, a⁆)⟩ := rfl

/-- **Momentum-shift untangling theorem (general coupling parameter).** For `s * c = -1` over a
commutative ring `R`, the entangled `Σ_s`-modified Lie--Poisson bracket of pulled-back variational
derivatives at `(m, a, b)` equals the untangled block-diagonal Lie--Poisson bracket on `LDual` at
the shifted momentum `m + c • J a b` plus the canonical symplectic pairing on `V₂ × V₁`. -/
theorem coadjointUntangling_eq_of_mul_eq_neg_one
    {R L LDual V₁ V₂ : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [AddCommGroup LDual] [Module R LDual]
    [AddCommGroup V₁] [Module R V₁] [LieRingModule L V₁] [LieModule R L V₁]
    [AddCommGroup V₂] [Module R V₂] [LieRingModule L V₂] [LieModule R L V₂]
    (pairG : LDual →ₗ[R] L →ₗ[R] R) (pairV : V₁ →ₗ[R] V₂ →ₗ[R] R)
    (hinv : ∀ (X : L) (u : V₁) (w : V₂), pairV ⁅X, u⁆ w + pairV u ⁅X, w⁆ = 0)
    (J : V₂ →ₗ[R] V₁ →ₗ[R] LDual)
    (hJ : ∀ (a : V₂) (b : V₁) (X : L), pairG (J a b) X = pairV b ⁅X, a⁆)
    {s c : R} (hsc : s * c = -1)
    (dF dG : LDual × (V₂ × V₁) → LieAlgebra.LieModuleSemidirect L (V₁ × V₂))
    (m : LDual) (a : V₂) (b : V₁) :
    liePoissonSigmaBracket (semidirectDualPairing pairG pairV) (invariantPairingCocycle pairV s)
      (shiftedVariationalDeriv dF J c) (shiftedVariationalDeriv dG J c) (m, a, b) =
      pairG (m + c • J a b)
        ⁅(dF (m + c • J a b, a, b)).liePart, (dG (m + c • J a b, a, b)).liePart⁆ +
      s * (pairV (dF (m + c • J a b, a, b)).modPart.1 (dG (m + c • J a b, a, b)).modPart.2 -
        pairV (dG (m + c • J a b, a, b)).modPart.1 (dF (m + c • J a b, a, b)).modPart.2) := by
  simp only [liePoissonSigmaBracket_apply, semidirectDualPairing_apply,
    invariantPairingCocycle_apply, shiftedVariationalDeriv_apply,
    LieAlgebra.LieModuleSemidirect.liePart_lie, LieAlgebra.LieModuleSemidirect.modPart_lie,
    Prod.fst_sub, Prod.snd_sub, prod_lie_fst, prod_lie_snd]
  generalize (dF (m + c • J a b, a, b)).liePart = ξ₁
  generalize (dF (m + c • J a b, a, b)).modPart.1 = u₁
  generalize (dF (m + c • J a b, a, b)).modPart.2 = w₁
  generalize (dG (m + c • J a b, a, b)).liePart = ξ₂
  generalize (dG (m + c • J a b, a, b)).modPart.1 = u₂
  generalize (dG (m + c • J a b, a, b)).modPart.2 = w₂
  have hleib_b : ⁅ξ₁, ⁅ξ₂, b⁆⁆ - ⁅ξ₂, ⁅ξ₁, b⁆⁆ = ⁅⁅ξ₁, ξ₂⁆, b⁆ := by
    rw [leibniz_lie ξ₁ ξ₂ b]
    abel
  have hleib_a : ⁅ξ₁, ⁅ξ₂, a⁆⁆ - ⁅ξ₂, ⁅ξ₁, a⁆⁆ = ⁅⁅ξ₁, ξ₂⁆, a⁆ := by
    rw [leibniz_lie ξ₁ ξ₂ a]
    abel
  have hJab : pairG (J a b) ⁅ξ₁, ξ₂⁆ = pairV b ⁅⁅ξ₁, ξ₂⁆, a⁆ := hJ a b ⁅ξ₁, ξ₂⁆
  have hinv_b : pairV ⁅⁅ξ₁, ξ₂⁆, b⁆ a + pairV b ⁅⁅ξ₁, ξ₂⁆, a⁆ = 0 := hinv ⁅ξ₁, ξ₂⁆ b a
  have h1 := hinv ξ₂ u₁ a
  have h2 := hinv ξ₁ u₂ a
  have h3 := hinv ξ₁ b w₂
  have h4 := hinv ξ₂ b w₁
  have h5 := hinv ξ₁ b ⁅ξ₂, a⁆
  have h6 := hinv ξ₂ b ⁅ξ₁, a⁆
  have hba : pairV b ⁅ξ₁, ⁅ξ₂, a⁆⁆ - pairV b ⁅ξ₂, ⁅ξ₁, a⁆⁆ = pairG (J a b) ⁅ξ₁, ξ₂⁆ := by
    rw [← map_sub, hleib_a, hJab]
  have hbb : pairV ⁅ξ₁, ⁅ξ₂, b⁆⁆ a - pairV ⁅ξ₂, ⁅ξ₁, b⁆⁆ a = pairV ⁅⁅ξ₁, ξ₂⁆, b⁆ a := by
    rw [← LinearMap.sub_apply, ← map_sub, hleib_b]
  simp only [lie_add, lie_sub, lie_smul, map_add, map_sub, map_smul, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  linear_combination
    (pairV ⁅ξ₁, u₂⁆ a - pairV ⁅ξ₂, u₁⁆ a + pairV b ⁅ξ₁, w₂⁆ - pairV b ⁅ξ₂, w₁⁆ +
      c * pairG (J a b) ⁅ξ₁, ξ₂⁆) * hsc -
    c * hbb - c * hinv_b + (s * c) * h1 - (s * c) * h2 - (s * c) * h3 + (s * c) * h4 -
    (s * c * c) * h5 + (s * c * c) * h6 + (s * c * c) * hba + c * hba - c * hJab

/-- **Momentum-shift untangling theorem.** Over a field `R`, for `s ≠ 0`, shifting the momentum by
`-s⁻¹ • J a b` transforms the entangled `Σ_s`-modified Lie--Poisson bracket on
`LieAlgebra.LieModuleSemidirect L (V₁ × V₂)` into the untangled block-diagonal sum of the
Lie--Poisson bracket on `LDual` and the canonical symplectic pairing on `V₂ × V₁`. -/
theorem coadjointUntangling_eq
    {R L LDual V₁ V₂ : Type*} [Field R] [LieRing L] [LieAlgebra R L]
    [AddCommGroup LDual] [Module R LDual]
    [AddCommGroup V₁] [Module R V₁] [LieRingModule L V₁] [LieModule R L V₁]
    [AddCommGroup V₂] [Module R V₂] [LieRingModule L V₂] [LieModule R L V₂]
    (pairG : LDual →ₗ[R] L →ₗ[R] R) (pairV : V₁ →ₗ[R] V₂ →ₗ[R] R)
    (hinv : ∀ (X : L) (u : V₁) (w : V₂), pairV ⁅X, u⁆ w + pairV u ⁅X, w⁆ = 0)
    (J : V₂ →ₗ[R] V₁ →ₗ[R] LDual)
    (hJ : ∀ (a : V₂) (b : V₁) (X : L), pairG (J a b) X = pairV b ⁅X, a⁆)
    {s : R} (hs : s ≠ 0)
    (dF dG : LDual × (V₂ × V₁) → LieAlgebra.LieModuleSemidirect L (V₁ × V₂))
    (m : LDual) (a : V₂) (b : V₁) :
    liePoissonSigmaBracket (semidirectDualPairing pairG pairV) (invariantPairingCocycle pairV s)
      (shiftedVariationalDeriv dF J (-s⁻¹)) (shiftedVariationalDeriv dG J (-s⁻¹)) (m, a, b) =
      pairG (m - s⁻¹ • J a b)
        ⁅(dF (m - s⁻¹ • J a b, a, b)).liePart, (dG (m - s⁻¹ • J a b, a, b)).liePart⁆ +
      s * (pairV (dF (m - s⁻¹ • J a b, a, b)).modPart.1 (dG (m - s⁻¹ • J a b, a, b)).modPart.2 -
        pairV (dG (m - s⁻¹ • J a b, a, b)).modPart.1 (dF (m - s⁻¹ • J a b, a, b)).modPart.2) := by
  have hsc : s * (-s⁻¹) = -1 := by rw [mul_neg, mul_inv_cancel₀ hs]
  have h := coadjointUntangling_eq_of_mul_eq_neg_one pairG pairV hinv J hJ hsc dF dG m a b
  simpa only [neg_smul, ← sub_eq_add_neg] using h

end CoadjointUntangling

end LieTwoCocycleAndPoisson

end EulerPoincare

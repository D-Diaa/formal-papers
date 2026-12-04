module

public import PaperLib.Geometry.Contact.SasakianSphere
public import TauCeti.Geometry.Manifold.Riemannian.Killing.Basic

import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Affine

/-!
# Generalized Tanaka–Webster Connections on Almost Contact Metric Manifolds

Given a smooth almost contact metric manifold `(M, φ, ξ, η, g)`, an auxiliary `(1, 1)`-tensor
field `shp` (modeling the structural operator satisfying `∇_u ξ = φ(shp u)`, such as `shp = 0` on
cosymplectic manifolds, `shp = -id` on Sasakian manifolds, or `shp = -(id + h)` on contact metric
manifolds), and a real parameter `k : ℝ`, we develop the **generalized Tanaka–Webster connection**
`∇̂^{(k)} = ∇ + A^{(k)}` (Tanno, Cho):

`A^{(k)}_u v = ⟪φ(shp u), v⟫ ξ - η(v) φ(shp u) - (k * η(u)) φ v`.

We establish its basic algebraic properties, metric compatibility, Reeb parallelism under
`∇ξ = φ ∘ shp`, torsion `T^{(k)}(u, v) = A^{(k)}_u v - A^{(k)}_v u`, generalized Lie derivative
`L^{(k)}_X Y = [X, Y] + T^{(k)}(X, Y)`, commutator identities for `∇̂^{(k)} - ∇` and
`L^{(k)} - L` on `(1, 1)`-tensor fields, the structure Lie operator `L_ξ = [φ, shp]`, the Reeb
Killing characterization `IsKillingField I S.ξ ↔ ∀ x, S.structureLieOp shp x = 0`, and smooth
witnesses on flat cosymplectic `ℝ³` and the round Sasakian `3`-sphere `S³`.

## Main declarations
- `TauCeti.Manifold.AlmostContactMetricStructure.choOperator`, `choOperator_def`,
  `choOperator_apply`, `choOperator_add_left`, `choOperator_smul_left`, `choOperator_zero_left`,
  `choOperator_ξ_right`, `η_choOperator`, `choOperator_skew`: Cho connection perturbation
  operator.
- `TauCeti.Manifold.AlmostContactMetricStructure.gtwTorsion`, `gtwTorsion_def`,
  `gtwTorsion_apply`, `gtwTorsion_swap`, `gtwTorsion_self`, `gtwTorsionOperator`,
  `gtwTorsionOperator_def`, `gtwTorsionOperator_apply`: torsion of `∇̂^{(k)}`.
- `TauCeti.Manifold.AlmostContactMetricStructure.choOneForm`, `choOneForm_apply`,
  `genTanakaWebsterConnection`, `genTanakaWebsterConnection_def`,
  `genTanakaWebsterConnection_apply`, `isMetricCompatible_genTanakaWebsterConnection`,
  `genTanakaWebsterConnection_ξ_apply`, `genTanakaWebsterConnection_ξ_eq_zero_of_covDeriv_ξ`,
  `gtwTorsion_eq_genTanakaWebster_sub`, `genLieDeriv`, `genLieDeriv_def`,
  `genLieDeriv_eq_genTanakaWebster_sub`: bundled connection and generalized Lie derivative.
- `TauCeti.Manifold.AlmostContactMetricStructure.choCommutator`,
  `choCommutator_eq_genTanakaWebster_sub`, `torsionCommutator`,
  `torsionCommutator_eq_genLieDeriv_sub`: commutator formulas for `(1, 1)`-tensors.
- `TauCeti.Manifold.AlmostContactMetricStructure.structureLieOp`, `structureLieOp_ξ`,
  `isSymm_structureLieOp`, `lieDerivMetric_ξ_eq_inner_structureLieOp`,
  `isKillingField_ξ_iff_structureLieOp_eq_zero`: structure Lie operator and Reeb Killing
  criterion.
- `GeneralizedTanakaWebster.isKillingField_ξ_standardCosymplecticR3`,
  `GeneralizedTanakaWebster.structureLieOp_standardCosymplecticR3_eq_zero`,
  `GeneralizedTanakaWebster.gtwTorsion_standardCosymplecticR3_ne_zero`,
  `GeneralizedTanakaWebster.covDeriv_ξ_stdSphere_eq_φ_neg_id`,
  `GeneralizedTanakaWebster.isKillingField_ξ_stdSphere`,
  `GeneralizedTanakaWebster.structureLieOp_stdSphere_eq_zero`,
  `GeneralizedTanakaWebster.exists_structureLieOp_ne_zero_standardCosymplecticR3`:
  witnesses on `ℝ³` and `S³`.
-/

public section

open Bundle CovariantDerivative Module VectorField
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti.Manifold

namespace AlmostContactMetricStructure

/-! ### 1. Cho Operator and Generalized Tanaka–Webster Torsion -/

section Pointwise

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The pointwise **Cho operator** `A^{(k)}_u : T_x M →ₗ[ℝ] T_x M` associated with an almost
contact metric structure `S`, an endomorphism field `shp`, and parameter `k : ℝ`, given by
`v ↦ ⟪φ(shp u), v⟫ ξ - η(v) φ(shp u) - (k * η(u)) φ(v)`. -/
@[expose] def choOperator (S : AlmostContactMetricStructure I M)
    (shp : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x) (k : ℝ) (x : M)
    (u : TangentSpace I x) : TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
  (innerₗ (TangentSpace I x) (S.φ x (shp x u))).smulRight (S.ξ x) -
    (S.η x).smulRight (S.φ x (shp x u)) - (k * S.η x u) • S.φ x

/-- Unfolding lemma for `AlmostContactMetricStructure.choOperator`. -/
theorem choOperator_def (S : AlmostContactMetricStructure I M)
    (shp : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x) (k : ℝ) (x : M)
    (u : TangentSpace I x) :
    S.choOperator shp k x u =
      (innerₗ (TangentSpace I x) (S.φ x (shp x u))).smulRight (S.ξ x) -
        (S.η x).smulRight (S.φ x (shp x u)) - (k * S.η x u) • S.φ x := rfl

/-- Pointwise evaluation formula for `AlmostContactMetricStructure.choOperator`. -/
@[simp, grind =]
theorem choOperator_apply (S : AlmostContactMetricStructure I M)
    (shp : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x) (k : ℝ) (x : M)
    (u v : TangentSpace I x) :
    S.choOperator shp k x u v =
      inner ℝ (S.φ x (shp x u)) v • S.ξ x - S.η x v • S.φ x (shp x u) -
        (k * S.η x u) • S.φ x v := rfl

/-- Additivity of `choOperator` in its tangent direction argument `u`. -/
theorem choOperator_add_left (S : AlmostContactMetricStructure I M)
    (shp : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x) (k : ℝ) (x : M)
    (u₁ u₂ : TangentSpace I x) :
    S.choOperator shp k x (u₁ + u₂) =
      S.choOperator shp k x u₁ + S.choOperator shp k x u₂ := by
  ext v
  simp only [choOperator_apply, LinearMap.add_apply, map_add, inner_add_left]
  module

/-- Scalar homogeneity of `choOperator` in its tangent direction argument `u`. -/
theorem choOperator_smul_left (S : AlmostContactMetricStructure I M)
    (shp : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x) (k : ℝ) (x : M)
    (c : ℝ) (u : TangentSpace I x) :
    S.choOperator shp k x (c • u) = c • S.choOperator shp k x u := by
  ext v
  simp only [choOperator_apply, LinearMap.smul_apply, map_smul, real_inner_smul_left, smul_eq_mul]
  module

/-- Vanishing of `choOperator` at `u = 0`. -/
theorem choOperator_zero_left (S : AlmostContactMetricStructure I M)
    (shp : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x) (k : ℝ) (x : M) :
    S.choOperator shp k x 0 = 0 := by
  ext v
  simp

/-- Evaluating `choOperator` on the characteristic vector `ξ`: `A^{(k)}_u ξ = -φ(shp u)`. -/
theorem choOperator_ξ_right (S : AlmostContactMetricStructure I M)
    (shp : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x) (k : ℝ) (x : M)
    (u : TangentSpace I x) :
    S.choOperator shp k x u (S.ξ x) = -S.φ x (shp x u) := by
  rw [choOperator_apply, S.inner_ξ_right, S.η_φ, S.η_ξ, S.φ_ξ, zero_smul, one_smul, smul_zero,
    zero_sub, sub_zero]

/-- Contact covector evaluation of `choOperator`: `η(A^{(k)}_u v) = ⟪φ(shp u), v⟫`. -/
theorem η_choOperator (S : AlmostContactMetricStructure I M)
    (shp : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x) (k : ℝ) (x : M)
    (u v : TangentSpace I x) :
    S.η x (S.choOperator shp k x u v) = inner ℝ (S.φ x (shp x u)) v := by
  rw [choOperator_apply, map_sub, map_sub, map_smul, map_smul, map_smul, S.η_ξ, S.η_φ, S.η_φ]
  simp

/-- Skew-adjointness of `choOperator` with respect to the Riemannian metric:
`⟪A^{(k)}_u v, w⟫ + ⟪v, A^{(k)}_u w⟫ = 0`. -/
theorem choOperator_skew (S : AlmostContactMetricStructure I M)
    (shp : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x) (k : ℝ) (x : M)
    (u v w : TangentSpace I x) :
    inner ℝ (S.choOperator shp k x u v) w + inner ℝ v (S.choOperator shp k x u w) = 0 := by
  simp only [choOperator_apply, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, S.inner_ξ_left, S.inner_ξ_right, S.inner_φ_left x v w,
    real_inner_comm v (S.φ x (shp x u))]
  ring

/-- The **generalized Tanaka–Webster torsion tensor** `T^{(k)}(u, v) = A^{(k)}_u v - A^{(k)}_v u`.
-/
@[expose] def gtwTorsion (S : AlmostContactMetricStructure I M)
    (shp : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x) (k : ℝ) (x : M)
    (u v : TangentSpace I x) : TangentSpace I x :=
  S.choOperator shp k x u v - S.choOperator shp k x v u

/-- Unfolding lemma for `AlmostContactMetricStructure.gtwTorsion`. -/
theorem gtwTorsion_def (S : AlmostContactMetricStructure I M)
    (shp : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x) (k : ℝ) (x : M)
    (u v : TangentSpace I x) :
    S.gtwTorsion shp k x u v = S.choOperator shp k x u v - S.choOperator shp k x v u := rfl

/-- Evaluation formula for `AlmostContactMetricStructure.gtwTorsion`. -/
@[simp, grind =]
theorem gtwTorsion_apply (S : AlmostContactMetricStructure I M)
    (shp : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x) (k : ℝ) (x : M)
    (u v : TangentSpace I x) :
    S.gtwTorsion shp k x u v = S.choOperator shp k x u v - S.choOperator shp k x v u := rfl

/-- Skew-symmetry of the generalized Tanaka–Webster torsion tensor. -/
theorem gtwTorsion_swap (S : AlmostContactMetricStructure I M)
    (shp : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x) (k : ℝ) (x : M)
    (u v : TangentSpace I x) :
    S.gtwTorsion shp k x u v = -S.gtwTorsion shp k x v u := by
  rw [gtwTorsion_def, gtwTorsion_def, neg_sub]

/-- Vanishing of the generalized Tanaka–Webster torsion tensor on the diagonal. -/
theorem gtwTorsion_self (S : AlmostContactMetricStructure I M)
    (shp : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x) (k : ℝ) (x : M)
    (u : TangentSpace I x) :
    S.gtwTorsion shp k x u u = 0 := by
  simp

/-- The linear endomorphism `v ↦ T^{(k)}(u, v)` induced by the generalized Tanaka–Webster torsion.
-/
@[expose] def gtwTorsionOperator (S : AlmostContactMetricStructure I M)
    (shp : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x) (k : ℝ) (x : M)
    (u : TangentSpace I x) : TangentSpace I x →ₗ[ℝ] TangentSpace I x where
  toFun v := S.gtwTorsion shp k x u v
  map_add' v₁ v₂ := by
    simp only [gtwTorsion_apply, map_add, S.choOperator_add_left, LinearMap.add_apply]
    abel
  map_smul' c v := by
    simp only [gtwTorsion_apply, map_smul, S.choOperator_smul_left, LinearMap.smul_apply,
      RingHom.id_apply, smul_sub]

/-- Unfolding lemma for `AlmostContactMetricStructure.gtwTorsionOperator`. -/
theorem gtwTorsionOperator_def (S : AlmostContactMetricStructure I M)
    (shp : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x) (k : ℝ) (x : M)
    (u v : TangentSpace I x) :
    S.gtwTorsionOperator shp k x u v = S.gtwTorsion shp k x u v := rfl

/-- Evaluation formula for `AlmostContactMetricStructure.gtwTorsionOperator`. -/
@[simp, grind =]
theorem gtwTorsionOperator_apply (S : AlmostContactMetricStructure I M)
    (shp : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x) (k : ℝ) (x : M)
    (u v : TangentSpace I x) :
    S.gtwTorsionOperator shp k x u v = S.gtwTorsion shp k x u v := rfl

/-- For `shp = 0` and any `k ≠ 0`, `T^{(k)}(ξ, v)` is nonzero whenever `η(v) = 0` and `v ≠ 0`. -/
theorem gtwTorsion_zero_ξ_ne_zero (S : AlmostContactMetricStructure I M) {k : ℝ} (hk : k ≠ 0)
    (x : M) {v : TangentSpace I x} (hvη : S.η x v = 0) (hv0 : v ≠ 0) :
    S.gtwTorsion 0 k x (S.ξ x) v ≠ 0 := by
  have hval : S.gtwTorsion 0 k x (S.ξ x) v = -k • S.φ x v := by
    simp [gtwTorsion_apply, choOperator_apply, hvη]
  rw [hval]
  intro hzero
  have hφ0 : S.φ x v = 0 := (smul_eq_zero.mp hzero).resolve_left (neg_ne_zero.mpr hk)
  have hnorm : inner ℝ v v = 0 := by
    have h := S.inner_φ_φ' x v v
    rw [hφ0, inner_zero_left, hvη, mul_zero, sub_zero] at h
    exact h.symm
  exact hv0 (inner_self_eq_zero.mp hnorm)

/-- The **generalized Lie derivative** `L^{(k)}_X Y = [X, Y] + T^{(k)}(X, Y)` associated with
the generalized Tanaka–Webster connection. -/
@[expose] def genLieDeriv (S : AlmostContactMetricStructure I M)
    (shp : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x) (k : ℝ)
    (X Y : Π x : M, TangentSpace I x) (x : M) : TangentSpace I x :=
  mlieBracket I X Y x + S.gtwTorsion shp k x (X x) (Y x)

/-- Unfolding lemma for `AlmostContactMetricStructure.genLieDeriv`. -/
theorem genLieDeriv_def (S : AlmostContactMetricStructure I M)
    (shp : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x) (k : ℝ)
    (X Y : Π x : M, TangentSpace I x) (x : M) :
    S.genLieDeriv shp k X Y x = mlieBracket I X Y x + S.gtwTorsion shp k x (X x) (Y x) := rfl

end Pointwise

/-! ### 2. Generalized Tanaka–Webster Connection -/

section ChoOneForm

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The endomorphism-valued one-form `(y₀, x₀) ↦ A^{(k)}_{x₀} y₀` used to add `choOperator` to
the Levi-Civita connection (`addOneForm`). -/
@[expose] def choOneForm (S : AlmostContactMetricStructure I M)
    (shp : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x) (k : ℝ) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x :=
  LinearMap.toContinuousLinearMap
    { toFun y₀ := LinearMap.toContinuousLinearMap
        { toFun x₀ := S.choOperator shp k x x₀ y₀
          map_add' x₁ x₂ := by rw [S.choOperator_add_left, LinearMap.add_apply]
          map_smul' c x₀ := by rw [S.choOperator_smul_left, LinearMap.smul_apply]; rfl }
      map_add' y₁ y₂ := by
        ext x₀
        simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          add_apply, map_add]
      map_smul' c y₀ := by ext x₀; simp }

/-- Evaluation formula for `AlmostContactMetricStructure.choOneForm`. -/
@[simp, grind =]
theorem choOneForm_apply (S : AlmostContactMetricStructure I M)
    (shp : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x) (k : ℝ) (x : M)
    (y₀ x₀ : TangentSpace I x) :
    S.choOneForm shp k x y₀ x₀ = S.choOperator shp k x x₀ y₀ := rfl

end ChoOneForm

section Connection

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The **generalized Tanaka–Webster connection** `∇̂^{(k)} = ∇ + A^{(k)}` associated with an
almost contact metric structure `S`, endomorphism field `shp`, and parameter `k : ℝ`. -/
@[expose] def genTanakaWebsterConnection (S : AlmostContactMetricStructure I M)
    (shp : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x) (k : ℝ) :
    CovariantDerivative I E (TangentSpace I : M → Type _) :=
  (leviCivitaConnection I M).addOneForm (S.choOneForm shp k)

/-- Unfolding lemma for `AlmostContactMetricStructure.genTanakaWebsterConnection`. -/
theorem genTanakaWebsterConnection_def (S : AlmostContactMetricStructure I M)
    (shp : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x) (k : ℝ) :
    S.genTanakaWebsterConnection shp k =
      (leviCivitaConnection I M).addOneForm (S.choOneForm shp k) := rfl

/-- Pointwise evaluation of `AlmostContactMetricStructure.genTanakaWebsterConnection` on a vector
field and tangent direction: `∇̂^{(k)}_u Y = ∇_u Y + A^{(k)}_u (Y x)`. -/
@[simp, grind =]
theorem genTanakaWebsterConnection_apply (S : AlmostContactMetricStructure I M)
    (shp : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x) (k : ℝ)
    (Y : Π x : M, TangentSpace I x) (x : M) (u : TangentSpace I x) :
    S.genTanakaWebsterConnection shp k Y x u =
      leviCivitaConnection I M Y x u + S.choOperator shp k x u (Y x) := by
  simp only [genTanakaWebsterConnection_def, CovariantDerivative.addOneForm_apply,
    add_apply, choOneForm_apply]

/-- The generalized Tanaka–Webster connection is compatible with the Riemannian metric for any
choice of `shp` and `k : ℝ`. -/
theorem isMetricCompatible_genTanakaWebsterConnection (S : AlmostContactMetricStructure I M)
    (shp : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x) (k : ℝ) :
    CovariantDerivative.IsMetricCompatible
      (V := fun x : M ↦ TangentSpace I x) (S.genTanakaWebsterConnection shp k) := by
  rw [genTanakaWebsterConnection_def, (isMetricCompatible_leviCivitaConnection I).addOneForm_iff]
  intro x X u v
  rw [choOneForm_apply, choOneForm_apply]
  exact S.choOperator_skew shp k x X u v

/-- Evaluation of the generalized Tanaka–Webster connection on the Reeb field `ξ`:
`∇̂^{(k)}_u ξ = ∇_u ξ - φ(shp u)`. -/
theorem genTanakaWebsterConnection_ξ_apply (S : AlmostContactMetricStructure I M)
    (shp : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x) (k : ℝ)
    (x : M) (u : TangentSpace I x) :
    S.genTanakaWebsterConnection shp k S.ξ x u =
      leviCivitaConnection I M S.ξ x u - S.φ x (shp x u) := by
  rw [genTanakaWebsterConnection_apply, S.choOperator_ξ_right, sub_eq_add_neg]

/-- When `∇_u ξ = φ(shp u)`, the Reeb vector field `ξ` is parallel for `∇̂^{(k)}` along `u`. -/
theorem genTanakaWebsterConnection_ξ_eq_zero_of_covDeriv_ξ (S : AlmostContactMetricStructure I M)
    (shp : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x) (k : ℝ)
    {x : M} {u : TangentSpace I x}
    (h : leviCivitaConnection I M S.ξ x u = S.φ x (shp x u)) :
    S.genTanakaWebsterConnection shp k S.ξ x u = 0 := by
  rw [S.genTanakaWebsterConnection_ξ_apply, h, sub_self]

/-- On vector fields differentiable at `x`, the torsion formula
`(∇̂^{(k)}_X Y - ∇̂^{(k)}_Y X) - [X, Y] = T^{(k)}(X, Y)` holds. -/
theorem gtwTorsion_eq_genTanakaWebster_sub (S : AlmostContactMetricStructure I M)
    (shp : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x) (k : ℝ)
    {X Y : Π x : M, TangentSpace I x} {x : M}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    (S.genTanakaWebsterConnection shp k Y x (X x) -
        S.genTanakaWebsterConnection shp k X x (Y x)) -
      mlieBracket I X Y x = S.gtwTorsion shp k x (X x) (Y x) := by
  have htor : leviCivitaConnection I M Y x (X x) - leviCivitaConnection I M X x (Y x) =
      mlieBracket I X Y x :=
    ((leviCivitaConnection I M).torsion_eq_zero_iff.mp
      (isLeviCivitaConnection_leviCivitaConnection (I := I) (M := M)).torsion) hX hY
  rw [genTanakaWebsterConnection_apply, genTanakaWebsterConnection_apply, gtwTorsion_def, ← htor]
  abel

/-- On vector fields differentiable at `x`, the generalized Lie derivative equals the difference
`L^{(k)}_X Y = ∇̂^{(k)}_X Y - ∇̂^{(k)}_Y X`. -/
theorem genLieDeriv_eq_genTanakaWebster_sub (S : AlmostContactMetricStructure I M)
    (shp : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x) (k : ℝ)
    {X Y : Π x : M, TangentSpace I x} {x : M}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    S.genLieDeriv shp k X Y x =
      S.genTanakaWebsterConnection shp k Y x (X x) -
        S.genTanakaWebsterConnection shp k X x (Y x) := by
  rw [genLieDeriv_def, ← S.gtwTorsion_eq_genTanakaWebster_sub shp k hX hY]
  abel

end Connection

/-! ### 3. Commutator Operators and the Structure Lie Operator `L_ξ` -/

section CommutatorsAndLieOp

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The commutator `[A^{(k)}_u, B]` of the Cho operator with a `(1, 1)`-tensor field `B`:
`v ↦ A^{(k)}_u (B v) - B (A^{(k)}_u v)`. -/
@[expose] def choCommutator (S : AlmostContactMetricStructure I M)
    (shp B : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x) (k : ℝ) (x : M)
    (u v : TangentSpace I x) : TangentSpace I x :=
  S.choOperator shp k x u (B x v) - B x (S.choOperator shp k x u v)

/-- Unfolding lemma for `AlmostContactMetricStructure.choCommutator`. -/
theorem choCommutator_def (S : AlmostContactMetricStructure I M)
    (shp B : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x) (k : ℝ) (x : M)
    (u v : TangentSpace I x) :
    S.choCommutator shp B k x u v =
      S.choOperator shp k x u (B x v) - B x (S.choOperator shp k x u v) := rfl

/-- Evaluation formula for `AlmostContactMetricStructure.choCommutator`. -/
@[simp, grind =]
theorem choCommutator_apply (S : AlmostContactMetricStructure I M)
    (shp B : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x) (k : ℝ) (x : M)
    (u v : TangentSpace I x) :
    S.choCommutator shp B k x u v =
      S.choOperator shp k x u (B x v) - B x (S.choOperator shp k x u v) := rfl

/-- The commutator `[T^{(k)}_u, B]` of the generalized Tanaka–Webster torsion operator with a
`(1, 1)`-tensor field `B`: `v ↦ T^{(k)}(u, B v) - B (T^{(k)}(u, v))`. -/
@[expose] def torsionCommutator (S : AlmostContactMetricStructure I M)
    (shp B : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x) (k : ℝ) (x : M)
    (u v : TangentSpace I x) : TangentSpace I x :=
  S.gtwTorsionOperator shp k x u (B x v) - B x (S.gtwTorsionOperator shp k x u v)

/-- Unfolding lemma for `AlmostContactMetricStructure.torsionCommutator`. -/
theorem torsionCommutator_def (S : AlmostContactMetricStructure I M)
    (shp B : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x) (k : ℝ) (x : M)
    (u v : TangentSpace I x) :
    S.torsionCommutator shp B k x u v =
      S.gtwTorsionOperator shp k x u (B x v) - B x (S.gtwTorsionOperator shp k x u v) := rfl

/-- Evaluation formula for `AlmostContactMetricStructure.torsionCommutator`. -/
@[simp, grind =]
theorem torsionCommutator_apply (S : AlmostContactMetricStructure I M)
    (shp B : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x) (k : ℝ) (x : M)
    (u v : TangentSpace I x) :
    S.torsionCommutator shp B k x u v =
      S.gtwTorsionOperator shp k x u (B x v) - B x (S.gtwTorsionOperator shp k x u v) := rfl

/-- Difference of generalized and ordinary Lie derivatives of a `(1, 1)`-tensor field `B`:
`((L^{(k)}_X - L_X) B)(Y) = [T^{(k)}_X, B](Y)`. -/
theorem torsionCommutator_eq_genLieDeriv_sub (S : AlmostContactMetricStructure I M)
    (shp B : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x) (k : ℝ)
    (X Y : Π x : M, TangentSpace I x) (x : M) :
    (S.genLieDeriv shp k X (fun y ↦ B y (Y y)) x - B x (S.genLieDeriv shp k X Y x)) -
      (mlieBracket I X (fun y ↦ B y (Y y)) x - B x (mlieBracket I X Y x)) =
      S.torsionCommutator shp B k x (X x) (Y x) := by
  simp only [genLieDeriv_def, torsionCommutator_def, gtwTorsionOperator_apply, map_add]
  abel

/-- The **structure Lie operator** `L_ξ = [φ, shp] = φ ∘ shp - shp ∘ φ` at `x : M`. -/
@[expose] def structureLieOp (S : AlmostContactMetricStructure I M)
    (shp : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x) (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
  (S.φ x).comp (shp x) - (shp x).comp (S.φ x)

/-- Unfolding lemma for `AlmostContactMetricStructure.structureLieOp`. -/
theorem structureLieOp_def (S : AlmostContactMetricStructure I M)
    (shp : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x) (x : M) :
    S.structureLieOp shp x = (S.φ x).comp (shp x) - (shp x).comp (S.φ x) := rfl

/-- Pointwise evaluation formula for `AlmostContactMetricStructure.structureLieOp`. -/
@[simp, grind =]
theorem structureLieOp_apply (S : AlmostContactMetricStructure I M)
    (shp : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x) (x : M)
    (u : TangentSpace I x) :
    S.structureLieOp shp x u = S.φ x (shp x u) - shp x (S.φ x u) := rfl

/-- Evaluation of the structure Lie operator on the Reeb vector `ξ`: `L_ξ ξ = φ(shp ξ)`. -/
theorem structureLieOp_ξ (S : AlmostContactMetricStructure I M)
    (shp : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x) (x : M) :
    S.structureLieOp shp x (S.ξ x) = S.φ x (shp x (S.ξ x)) := by
  rw [structureLieOp_apply, S.φ_ξ, map_zero, sub_zero]

private theorem inner_φ_shp_add_inner_φ_shp (S : AlmostContactMetricStructure I M)
    (shp : ∀ y : M, TangentSpace I y →ₗ[ℝ] TangentSpace I y) {x : M}
    (hshp : ∀ u v : TangentSpace I x, inner ℝ (shp x u) v = inner ℝ u (shp x v))
    (u v : TangentSpace I x) :
    inner ℝ (S.φ x (shp x u)) v + inner ℝ u (S.φ x (shp x v)) =
      inner ℝ (S.structureLieOp shp x u) v := by
  rw [S.inner_φ_right x u (shp x v), ← hshp (S.φ x u) v, structureLieOp_apply, inner_sub_left]
  ring

/-- When `shp x` is symmetric with respect to the Riemannian inner product, `L_ξ` is also
symmetric: `⟪L_ξ u, v⟫ = ⟪u, L_ξ v⟫`. -/
theorem isSymm_structureLieOp (S : AlmostContactMetricStructure I M)
    (shp : ∀ y : M, TangentSpace I y →ₗ[ℝ] TangentSpace I y) {x : M}
    (hshp : ∀ u v : TangentSpace I x, inner ℝ (shp x u) v = inner ℝ u (shp x v))
    (u v : TangentSpace I x) :
    inner ℝ (S.structureLieOp shp x u) v = inner ℝ u (S.structureLieOp shp x v) := by
  rw [← S.inner_φ_shp_add_inner_φ_shp shp hshp u v, real_inner_comm v (S.φ x (shp x u)),
    real_inner_comm (S.φ x (shp x v)) u, add_comm,
    S.inner_φ_shp_add_inner_φ_shp shp hshp v u, real_inner_comm]

section ConnectionCommutators

variable
  [FiniteDimensional ℝ E]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Difference of generalized Tanaka–Webster and Levi-Civita covariant derivatives of a
`(1, 1)`-tensor field `B`: `((∇̂^{(k)}_X - ∇_X) B)(Y) = [A^{(k)}_X, B](Y)`. -/
theorem choCommutator_eq_genTanakaWebster_sub (S : AlmostContactMetricStructure I M)
    (shp B : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x) (k : ℝ)
    (X Y : Π x : M, TangentSpace I x) (x : M) :
    (S.genTanakaWebsterConnection shp k (fun y ↦ B y (Y y)) x (X x) -
        B x (S.genTanakaWebsterConnection shp k Y x (X x))) -
      (leviCivitaConnection I M (fun y ↦ B y (Y y)) x (X x) -
        B x (leviCivitaConnection I M Y x (X x))) =
      S.choCommutator shp B k x (X x) (Y x) := by
  simp only [genTanakaWebsterConnection_apply, choCommutator_def, map_add]
  abel

/-- On differentiable vector fields `X, Y`, when `shp x` is symmetric and `∇_u ξ = φ(shp u)`,
the Lie derivative of the metric along `ξ` equals `(𝓛_ξ g)(X, Y) = ⟪L_ξ X, Y⟫`. -/
theorem lieDerivMetric_ξ_eq_inner_structureLieOp (S : AlmostContactMetricStructure I M)
    (shp : ∀ y : M, TangentSpace I y →ₗ[ℝ] TangentSpace I y) {x : M}
    (hshp : ∀ u v : TangentSpace I x, inner ℝ (shp x u) v = inner ℝ u (shp x v))
    (hξ : ∀ u : TangentSpace I x, leviCivitaConnection I M S.ξ x u = S.φ x (shp x u))
    {X Y : Π y : M, TangentSpace I y} (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    mvfderiv I (fun y ↦ inner ℝ (X y) (Y y)) x (S.ξ x) -
        inner ℝ (mlieBracket I S.ξ X x) (Y x) -
        inner ℝ (X x) (mlieBracket I S.ξ Y x) =
      inner ℝ (S.structureLieOp shp x (X x)) (Y x) := by
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have ht := torsion_leviCivitaConnection_eq_zero (I := I) (M := M)
  rw [hmc.mvfderiv_inner_sub_inner_mlieBracket ht (S.mdifferentiableAt_ξ x) hX hY,
    hξ (X x), hξ (Y x)]
  exact S.inner_φ_shp_add_inner_φ_shp shp hshp (X x) (Y x)

/-- **Killing characterization via the structure Lie operator**: on a Hausdorff finite-dimensional
almost contact metric manifold where `shp` is symmetric and `∇_u ξ = φ(shp u)`, the Reeb vector
field `ξ` is a Killing vector field if and only if `L_ξ = [φ, shp] = 0` everywhere. -/
theorem isKillingField_ξ_iff_structureLieOp_eq_zero [T2Space M]
    (S : AlmostContactMetricStructure I M)
    (shp : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x)
    (hshp : ∀ (x : M) (u v : TangentSpace I x), inner ℝ (shp x u) v = inner ℝ u (shp x v))
    (hξ : ∀ (x : M) (u : TangentSpace I x),
      leviCivitaConnection I M S.ξ x u = S.φ x (shp x u)) :
    IsKillingField I S.ξ ↔ ∀ x : M, S.structureLieOp shp x = 0 := by
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have ht := torsion_leviCivitaConnection_eq_zero (I := I) (M := M)
  rw [hmc.isKillingField_iff ht]
  constructor
  · rintro ⟨_, hskew⟩ x
    ext u
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [LinearMap.zero_apply, inner_zero_left, ← S.inner_φ_shp_add_inner_φ_shp shp (hshp x) u v,
      ← hξ x u, ← hξ x v, hskew x u v, neg_add_cancel]
  · intro hL
    refine ⟨S.contMDiff_ξ, fun x u v ↦ ?_⟩
    have h0 := congrArg (fun T : TangentSpace I x →ₗ[ℝ] TangentSpace I x ↦ inner ℝ (T u) v) (hL x)
    rw [LinearMap.zero_apply, inner_zero_left, ← S.inner_φ_shp_add_inner_φ_shp shp (hshp x) u v,
      ← hξ x u, ← hξ x v] at h0
    linarith

end ConnectionCommutators

end CommutatorsAndLieOp

end AlmostContactMetricStructure

end TauCeti.Manifold

/-! ### 4. Concrete Witnesses on Flat `ℝ³` and Round `S³` -/

namespace GeneralizedTanakaWebster

section Witnesses

open TauCeti.Manifold

private theorem covDeriv_ξ_standardCosymplecticR3
    (x : EuclideanSpace ℝ (Fin 3))
    (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x) :
    leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
        standardCosymplecticR3.ξ x u =
      standardCosymplecticR3.φ x ((0 : ∀ y, TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y →ₗ[ℝ]
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y) x u) := by
  rw [isCosymplectic_standardCosymplecticR3.covDeriv_ξ x u]
  simp

/-- On flat cosymplectic `ℝ³` with `shp = 0`, the structure Lie operator vanishes identically. -/
theorem structureLieOp_standardCosymplecticR3_eq_zero :
    ∀ x : EuclideanSpace ℝ (Fin 3), standardCosymplecticR3.structureLieOp 0 x = 0 := fun x ↦ by
  ext u
  simp

/-- On flat cosymplectic `ℝ³`, the Reeb vector field `ξ` is a Killing vector field. -/
theorem isKillingField_ξ_standardCosymplecticR3 :
    IsKillingField 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) standardCosymplecticR3.ξ :=
  (standardCosymplecticR3.isKillingField_ξ_iff_structureLieOp_eq_zero 0
    (fun _ _ _ ↦ by simp) covDeriv_ξ_standardCosymplecticR3).mpr
    structureLieOp_standardCosymplecticR3_eq_zero

/-- On flat cosymplectic `ℝ³` with `shp = 0`, for any `k ≠ 0` and any `x`, there is a unit
horizontal vector `e₀` (`η e₀ = 0`) on which `T^{(k)}(ξ, e₀) ≠ 0`. -/
theorem gtwTorsion_standardCosymplecticR3_ne_zero {k : ℝ} (hk : k ≠ 0)
    (x : EuclideanSpace ℝ (Fin 3)) :
    ∃ e₀ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x,
      standardCosymplecticR3.η x e₀ = 0 ∧ ‖e₀‖ = 1 ∧
        standardCosymplecticR3.gtwTorsion 0 k x (standardCosymplecticR3.ξ x) e₀ ≠ 0 := by
  obtain ⟨b, hb2, -, -, -⟩ :=
    standardCosymplecticR3.exists_phiOrthonormalBasis (by rw [finrank_euclideanSpace_fin]) x
  have hb0_norm : ‖b 0‖ = 1 := b.orthonormal.norm_eq_one 0
  have hb0_η : standardCosymplecticR3.η x (b 0) = 0 := by
    rw [← standardCosymplecticR3.inner_ξ_right, ← hb2]
    exact b.orthonormal.inner_eq_zero (by decide : (0 : Fin 3) ≠ 2)
  have hb0_ne : b 0 ≠ 0 := fun h ↦ by simp [h] at hb0_norm
  exact ⟨b 0, hb0_η, hb0_norm, standardCosymplecticR3.gtwTorsion_zero_ξ_ne_zero hk x hb0_η hb0_ne⟩

/-- On flat cosymplectic `ℝ³`, there exists a symmetric `(1, 1)`-tensor field `shp` whose structure
Lie operator `L_ξ = [φ, shp]` is nonzero. -/
theorem exists_structureLieOp_ne_zero_standardCosymplecticR3 :
    ∃ shp : ∀ x : EuclideanSpace ℝ (Fin 3),
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x →ₗ[ℝ]
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x,
      (∀ (x : EuclideanSpace ℝ (Fin 3))
        (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x),
        inner ℝ (shp x u) v = inner ℝ u (shp x v)) ∧
      ∃ x : EuclideanSpace ℝ (Fin 3),
        standardCosymplecticR3.structureLieOp shp x ≠ 0 := by
  let x₀ : EuclideanSpace ℝ (Fin 3) := 0
  obtain ⟨b, -, hb01, -, -⟩ :=
    standardCosymplecticR3.exists_phiOrthonormalBasis (by rw [finrank_euclideanSpace_fin]) x₀
  let b₀ : EuclideanSpace ℝ (Fin 3) := tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x₀ (b 0)
  let b₀x : ∀ x : EuclideanSpace ℝ (Fin 3), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x :=
    fun x ↦ (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x).symm b₀
  let shp : ∀ x : EuclideanSpace ℝ (Fin 3),
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x →ₗ[ℝ]
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x :=
    fun x ↦ (innerₗ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x) (b₀x x)).smulRight (b₀x x)
  refine ⟨shp, fun x u v ↦ ?_, x₀, fun hL ↦ ?_⟩
  · simp only [shp, LinearMap.smulRight_apply, innerₗ_apply_apply, real_inner_smul_left,
      real_inner_smul_right, real_inner_comm (b₀x x) u]
    ring
  · have hb₀x₀ : b₀x x₀ = b 0 :=
      (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x₀).symm_apply_apply (b 0)
    have h0 := congrArg (fun T ↦ T (b 0)) hL
    simp only [AlmostContactMetricStructure.structureLieOp_apply, shp, hb₀x₀,
      LinearMap.smulRight_apply, innerₗ_apply_apply, b.inner_eq_one, one_smul, hb01,
      b.orthonormal.inner_eq_zero (by decide : (0 : Fin 3) ≠ 1), zero_smul, sub_zero,
      LinearMap.zero_apply] at h0
    have hnorm : ‖b 1‖ = 1 := b.orthonormal.norm_eq_one 1
    rw [h0, norm_zero] at hnorm
    exact zero_ne_one hnorm

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-- On the round Sasakian `3`-sphere `S³`, `∇_u ξ = φ((-id) u)`. -/
theorem covDeriv_ξ_stdSphere_eq_φ_neg_id
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * 1 + 2))) 1)
    (u : TangentSpace (𝓡 (2 * 1 + 1)) p) :
    leviCivitaConnection (𝓡 (2 * 1 + 1))
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * 1 + 2))) 1)
        (stdSphereSasakianStructure 1).ξ p u =
      (stdSphereSasakianStructure 1).φ p ((-LinearMap.id (R := ℝ)) u) := by
  simpa using covDeriv_ξ_stdSphereSasakianStructure 1 p u

/-- On the round Sasakian `3`-sphere `S³` with `shp = -id`, the structure Lie operator vanishes
identically. -/
theorem structureLieOp_stdSphere_eq_zero :
    ∀ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * 1 + 2))) 1,
      (stdSphereSasakianStructure 1).structureLieOp (fun _ ↦ -LinearMap.id) p = 0 := fun p ↦ by
  ext u
  simp

/-- On the round Sasakian `3`-sphere `S³`, the Reeb vector field `ξ` is a Killing vector field. -/
theorem isKillingField_ξ_stdSphere :
    IsKillingField (𝓡 (2 * 1 + 1)) (stdSphereSasakianStructure 1).ξ :=
  ((stdSphereSasakianStructure 1).isKillingField_ξ_iff_structureLieOp_eq_zero
    (fun _ ↦ -LinearMap.id)
    (fun _ u v ↦ by simp [inner_neg_left, inner_neg_right])
    covDeriv_ξ_stdSphere_eq_φ_neg_id).mpr structureLieOp_stdSphere_eq_zero

end Witnesses

end GeneralizedTanakaWebster

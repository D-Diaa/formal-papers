module

public import PaperLib.Geometry.HamiltonianCircle.MomentMap
public import TauCeti.AlgebraicTopology.Singular.BettiNumber
public import TauCeti.Geometry.Symplectic.Manifold.Volume

import PaperLib.Geometry.HamiltonianCircle.TrivialAction
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.AlgebraicTopology.Singular.Reduced
import TauCeti.AlgebraicTopology.Singular.Sphere
import TauCeti.Geometry.Manifold.DeRham.DegreeZero
import TauCeti.Geometry.Manifold.DeRham.Sphere
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Positivity

/-!
# Base Cases and Hypothesis-Sharpness Witnesses for Hamiltonian Circle Actions

Establishes unconditional base cases and sharpness counterexamples (under standard Lean axioms) for
de Rham comparison (also in `PaperLib.Geometry.Symplectic.HamiltonianCircle.DeRhamPoincare`),
Kirwan equivariant formality, Kirwan injectivity, and general Atiyah–Bott–Berline–Vergne
localization, without using any `megatheorem`:

1. **De Rham comparison base cases and non-compact sharpness**:
   - On the empty manifold `Empty` and on the unit two-sphere $S^2 \subset \mathbb{R}^3$,
     $\dim_{\mathbb{R}} H^k_{\mathrm{dR}} = b_k$ holds unconditionally in every degree $k$.
   - On the non-compact countable discrete $0$-manifold `ℕ`, $H^0_{\mathrm{dR}}(\mathbb{N})$ is
     infinite-dimensional over $\mathbb{R}$, showing compactness cannot be dropped.
2. **Trivial-action base cases (under standard Lean axioms)**:
   - On any compact Hausdorff boundaryless symplectic manifold `(M, σ)` with trivial
     `Circle`-action, Kirwan equivariant formality, Kirwan injectivity, and (when $M$ is connected
     and nonempty, modeled on $\mathbb{R}^{2n}$) the Atiyah–Bott–Berline–Vergne localization formula
     with a single component $F_0 = M$, $i_0 = \mathrm{id}_M$, $e_0 = 1$ all hold unconditionally in
     standard Lean axioms.
3. **Compact non-Hamiltonian symplectic two-torus sharpness counterexample**:
   - On $T^2 = S^1 \times S^1$ (`HamiltonianCircle.FreeCircleTorus`) equipped with the symplectic
     area form $\omega_{T^2} = \mathrm{pr}_1^*(d\theta) \wedge \mathrm{pr}_2^*(d\theta)$ and the
     free first-factor `Circle`-translation $g \cdot (z_1, z_2) = (g z_1, z_2)$:
     - $\omega_{T^2}$ is symplectic and globally `Circle`-invariant;
     - $M^{S^1} = \emptyset$, so no circle moment map exists;
     - $[1] \ne 0 \in H^0_{S^1,\mathrm{dR}}(T^2)$ (refuting Kirwan injectivity without a moment
       map);
     - $L_u([1]) = 0 \in H^2_{S^1,\mathrm{dR}}(T^2)$, hence Cartan equivariant formality fails;
     - $\int_{(T^2, o_{\omega_{T^2}})} \omega_{T^2} > 0$, while any localization sum over
       $M^{S^1} = \emptyset$ vanishes.

## Main declarations

- `HamiltonianCircle.finrank_deRhamCohomology_empty_eq_bettiNumber`,
  `HamiltonianCircle.finrank_deRhamCohomology_sphereTwo_eq_bettiNumber`,
  `HamiltonianCircle.not_finite_deRhamCohomology_zero_nat`.
- `HamiltonianCircle.kirwan_equivariant_formality_of_trivialAction`,
  `HamiltonianCircle.kirwan_injectivity_of_trivialAction`,
  `HamiltonianCircle.atiyahBott_berlineVergne_localization_of_trivialAction`.
- `HamiltonianCircle.FreeCircleTorus`, `HamiltonianCircle.FreeCircleTorus.toProd`,
  `HamiltonianCircle.FreeCircleTorus.fst`, `HamiltonianCircle.FreeCircleTorus.snd`,
  `HamiltonianCircle.contMDiff_freeCircleTorus_fst`,
  `HamiltonianCircle.contMDiff_freeCircleTorus_snd`,
  `HamiltonianCircle.instMulActionFreeCircleTorus`, `HamiltonianCircle.freeCircleTorus_smul_def`,
  `HamiltonianCircle.instContMDiffSMulFreeCircleTorus`,
  `HamiltonianCircle.torusAngularOneFormFst`, `HamiltonianCircle.torusAngularOneFormSnd`,
  `HamiltonianCircle.torusSymplecticForm`, `HamiltonianCircle.torusSymplecticForm_def`,
  `HamiltonianCircle.isSymplectic_torusSymplecticForm`,
  `HamiltonianCircle.mpullback_smul_torusSymplecticForm`,
  `HamiltonianCircle.fixedPoints_freeCircleTorus_eq_empty`,
  `HamiltonianCircle.not_exists_isCircleMomentMap_freeCircleTorus`,
  `HamiltonianCircle.cartanConst_one_freeCircleTorus_ne_zero`,
  `HamiltonianCircle.cartanMulU_cartanConst_one_freeCircleTorus_eq_zero`,
  `HamiltonianCircle.not_isEquivariantlyFormal_freeCircleTorus`,
  `HamiltonianCircle.integralTopForm_torusSymplecticForm_pos`.
-/

@[expose] public section

noncomputable section

open AlgebraicTopology CategoryTheory Function Manifold Metric Module Polynomial Set Topology
open scoped ContDiff DirectSum Manifold Polynomial TensorProduct Topology

namespace HamiltonianCircle

open TauCeti PaperLib.Geometry.Symplectic.HamiltonianCircle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-! ### 1. De Rham Comparison Base Cases (under standard Lean axioms) and Non-Compact Sharpness -/

section DeRhamBaseCases

attribute [local instance] ChartedSpace.ofDiscreteTopology

/-- Base case (under standard Lean axioms) of de Rham comparison on the empty $0$-manifold:
$\dim_{\mathbb{R}} H^k_{\mathrm{dR}}(\emptyset) = b_k(\emptyset; \mathbb{R}) = 0$ in every
degree $k \in \mathbb{N}$. -/
theorem finrank_deRhamCohomology_empty_eq_bettiNumber (k : ℕ) :
    Module.finrank ℝ (deRhamCohomology (𝓡 0) Empty k) = bettiNumber ℝ Empty k := by
  have hsing : Subsingleton
      (((singularHomologyFunctor (ModuleCat.{0} ℝ) k).obj (ModuleCat.of ℝ ℝ)).obj
        (TopCat.of Empty)) := by
    cases k with
    | zero =>
      exact ModuleCat.isZero_iff_subsingleton.mp
        (isZero_singularHomologyFunctor_zero_of_isEmpty (ModuleCat.of ℝ ℝ) (TopCat.of Empty))
    | succ m =>
      exact ModuleCat.isZero_iff_subsingleton.mp
        (isZero_singularHomologyFunctor_of_totallyDisconnectedSpace (ModuleCat.{0} ℝ) (m + 1)
          (ModuleCat.of ℝ ℝ) (TopCat.of Empty) (Nat.succ_ne_zero m))
  have hbetti : bettiNumber ℝ Empty k = 0 := by
    rw [bettiNumber_def]
    exact Module.finrank_zero_of_subsingleton
  rw [hbetti]
  cases k with
  | zero =>
    rw [finrank_deRhamCohomology_zero_of_discreteTopology]
    simp
  | succ m =>
    have : Subsingleton (deRhamCohomology (𝓡 0) Empty (m + 1)) :=
      subsingleton_deRhamCohomology_of_finrank_lt (𝓡 0) Empty
        (by rw [finrank_euclideanSpace_fin]; omega)
    exact Module.finrank_zero_of_subsingleton

/-- Base case (under standard Lean axioms) of de Rham comparison on the unit two-sphere $S^2 \subset
  \mathbb{R}^3$:
$\dim_{\mathbb{R}} H^k_{\mathrm{dR}}(S^2) = b_k(S^2; \mathbb{R})$ in every degree $k \in \mathbb{N}$
(both equal $1$ for $k \in \{0, 2\}$ and $0$ otherwise). -/
theorem finrank_deRhamCohomology_sphereTwo_eq_bettiNumber (k : ℕ) :
    Module.finrank ℝ
        (deRhamCohomology (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) k) =
      bettiNumber ℝ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) k := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨by rw [finrank_euclideanSpace_fin]⟩
  rw [finrank_deRhamCohomology_sphere (E := EuclideanSpace ℝ (Fin 3)) (n := 2) (by decide) k,
    bettiNumber_def,
    ModuleCat.finrank_singularHomology_sphere_of_finrank_eq_succ (M := ModuleCat.of ℝ ℝ)
      (E := EuclideanSpace ℝ (Fin 3)) (d := 2) (by rw [finrank_euclideanSpace_fin]) k]
  change (if k = 0 ∨ k = 2 then 1 else 0) =
    (if k = 2 then Module.finrank ℝ ℝ else 0) + if k = 0 then Module.finrank ℝ ℝ else 0
  rw [Module.finrank_self]
  by_cases hk0 : k = 0
  · subst hk0; simp
  · by_cases hk2 : k = 2
    · subst hk2; simp
    · simp [hk0, hk2]

local instance instIsManifoldNat : IsManifold (𝓡 0) 2 ℕ := IsManifold.of_discreteTopology 2

/-- **Non-compact sharpness witness for de Rham comparison**: on the countable discrete non-compact
$0$-manifold `ℕ`, $H^0_{\mathrm{dR}}(\mathbb{N}) \cong \mathbb{R}^{\mathbb{N}}$ is not a finite
`ℝ`-module. -/
theorem not_finite_deRhamCohomology_zero_nat :
    ¬ Module.Finite ℝ (deRhamCohomology (𝓡 0) ℕ 0) := by
  intro hfin
  have : Module.Finite ℝ (deRhamCohomology (𝓡 0) ℕ 0) := hfin
  have hcoe : Function.Bijective (LocallyConstant.coeFnₗ ℝ : LocallyConstant ℕ ℝ →ₗ[ℝ] ℕ → ℝ) :=
    ⟨DFunLike.coe_injective, fun f ↦ ⟨⟨f, .of_discrete f⟩, rfl⟩⟩
  let e : deRhamCohomology (𝓡 0) ℕ 0 ≃ₗ[ℝ] (ℕ → ℝ) :=
    deRhamCohomologyZeroEquiv (𝓡 0) ℕ ≪≫ₗ LinearEquiv.ofBijective _ hcoe
  have : Module.Finite ℝ (ℕ → ℝ) := Module.Finite.equiv e
  have hli : LinearIndependent ℝ (fun m : ℕ ↦ Pi.single m (1 : ℝ)) :=
    Pi.linearIndependent_single_one ℕ ℝ
  have : Finite ℕ := hli.finite
  exact _root_.not_finite ℕ

end DeRhamBaseCases

/-! ### 2. Trivial-Action Base Cases (under standard Lean axioms)-/

section TrivialActionBaseCases

/-- Standard Lean axioms trivial-action base case of Kirwan equivariant formality. -/
theorem kirwan_equivariant_formality_of_trivialAction
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [MulAction Circle M] [ContMDiffSMul (𝓡 1) I ∞ Circle M]
    (htriv : ∀ (g : Circle) (x : M), g • x = x) :
    AlgebraicTopology.IsEquivariantlyFormal (cartanMulU I M) (cartanFiberRestrict I M) :=
  isEquivariantlyFormal_of_trivialAction I M htriv

/-- Standard Lean axioms trivial-action base case of Kirwan injectivity: when `Circle` acts
  trivially on `M`
(modeled in `Type`), vanishing of pullbacks along all smooth maps from compact fixed-locus test
manifolds implies `α = 0` directly via `F = M` and `i = id`. -/
theorem kirwan_injectivity_of_trivialAction
    {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] [MulAction Circle M] [ContMDiffSMul (𝓡 1) I ∞ Circle M]
    (htriv : ∀ (g : Circle) (x : M), g • x = x)
    {k : ℕ} {α : cartanEquivCohomology I M k}
    (hvan : ∀ {E_F H_F F : Type} [NormedAddCommGroup E_F] [NormedSpace ℝ E_F]
      [FiniteDimensional ℝ E_F] [TopologicalSpace H_F] (I_F : ModelWithCorners ℝ E_F H_F)
      [I_F.Boundaryless] [TopologicalSpace F] [ChartedSpace H_F F] [IsManifold I_F ∞ F]
      [CompactSpace F] [T2Space F] [MulAction Circle F] [ContMDiffSMul (𝓡 1) I_F ∞ Circle F]
      (htrivF : ∀ (g : Circle) (y : F), g • y = y) (i : F → M) (hi : ContMDiff I_F I ∞ i)
      (hfix : ∀ y : F, i y ∈ MulAction.fixedPoints Circle M),
      cartanMapCartanCohomology i hi
        (equivariant_of_trivial_of_mapsTo_fixedPoints htrivF hfix) k α = 0) :
    α = 0 := by
  have h0 := hvan I htriv id contMDiff_id (fun y g ↦ htriv g y)
  rwa [cartanMap_id] at h0

/-- Helper for the single-component trivial-action ABBV localization calculation. -/
private theorem cartanLocalizedFiberIntegral_trivial_id_one
    {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (2 * n))) M] [IsManifold (𝓡 (2 * n)) ∞ M]
    [CompactSpace M] [T2Space M]
    [MulAction Circle M] [ContMDiffSMul (𝓡 1) (𝓡 (2 * n)) ∞ Circle M]
    (o : Manifold.Orientation (𝓡 (2 * n)) M (Fin (2 * n)))
    (heq : ∀ (g : Circle) (x : M), (id : M → M) (g • x) = g • (id : M → M) x)
    (α : CartanEvenEquivAlgebra (𝓡 (2 * n)) M) :
    cartanLocalizedFiberIntegral (𝓡 (2 * n)) M o
      (((1 : RatFunc ℝ) ⊗ₜ[ℝ[X]]
          cartanEvenMap (id : M → M) contMDiff_id heq α) *
        Ring.inverse ((1 : RatFunc ℝ) ⊗ₜ[ℝ[X]] (1 : CartanEvenEquivAlgebra (𝓡 (2 * n)) M))) =
      algebraMap ℝ[X] (RatFunc ℝ) (cartanFiberIntegralAlg (𝓡 (2 * n)) M o α) := by
  have hinv : Ring.inverse ((1 : RatFunc ℝ) ⊗ₜ[ℝ[X]] (1 : CartanEvenEquivAlgebra (𝓡 (2 * n)) M)) =
      (1 : RatFunc ℝ) ⊗ₜ[ℝ[X]] (1 : CartanEvenEquivAlgebra (𝓡 (2 * n)) M) := by
    change Ring.inverse (1 : RatFunc ℝ ⊗[ℝ[X]] CartanEvenEquivAlgebra (𝓡 (2 * n)) M) = 1
    exact Ring.inverse_one _
  rw [hinv, Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_one,
    cartanEvenMap_id, AlgHom.id_apply, cartanLocalizedFiberIntegral_tmul, one_mul]

/-- Standard Lean axioms trivial-action base case of Atiyah–Bott–Berline–Vergne localization: on a
compact connected Hausdorff boundaryless symplectic `2n`-manifold `M` modeled on
`EuclideanSpace ℝ (Fin (2 * n))` with trivial `Circle`-action, the single component
`r = 1`, `F 0 = M`, `i 0 = id`, `e 0 = 1` satisfies all conclusions of general ABBV localization
unconditionally. -/
theorem atiyahBott_berlineVergne_localization_of_trivialAction
    {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (2 * n))) M] [IsManifold (𝓡 (2 * n)) ∞ M]
    [CompactSpace M] [ConnectedSpace M] [T2Space M]
    [MulAction Circle M] [ContMDiffSMul (𝓡 1) (𝓡 (2 * n)) ∞ Circle M]
    (htriv : ∀ (g : Circle) (x : M), g • x = x)
    {σ : SmoothTwoForm (𝓡 (2 * n)) M} (hσ : σ.IsSymplectic) :
    let hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * n))) = 2 * n :=
      finrank_euclideanSpace_fin
    ∃ (r : ℕ) (d : Fin r → ℕ) (_ : ∀ c : Fin r, d c ≤ n) (F : Fin r → Type)
      (_ : ∀ c : Fin r, TopologicalSpace (F c))
      (_ : ∀ c : Fin r, ChartedSpace (EuclideanSpace ℝ (Fin (2 * d c))) (F c))
      (_ : ∀ c : Fin r, IsManifold (𝓡 (2 * d c)) ∞ (F c))
      (_ : ∀ c : Fin r, CompactSpace (F c))
      (_ : ∀ c : Fin r, ConnectedSpace (F c))
      (_ : ∀ c : Fin r, T2Space (F c))
      (_ : ∀ c : Fin r, MulAction Circle (F c))
      (_ : ∀ c : Fin r, ContMDiffSMul (𝓡 1) (𝓡 (2 * d c)) ∞ Circle (F c))
      (htrivF : ∀ (c : Fin r) (g : Circle) (x : F c), g • x = x)
      (i : ∀ c : Fin r, F c → M)
      (hi_smooth : ∀ c : Fin r, ContMDiff (𝓡 (2 * d c)) (𝓡 (2 * n)) ∞ (i c))
      (_ : ∀ c : Fin r, Topology.IsClosedEmbedding (i c))
      (e : ∀ c : Fin r, CartanEvenEquivAlgebra (𝓡 (2 * d c)) (F c)),
      (Pairwise fun c₁ c₂ : Fin r ↦ Disjoint (Set.range (i c₁)) (Set.range (i c₂))) ∧
      ∃ (hfix_union : (⋃ c : Fin r, Set.range (i c)) = MulAction.fixedPoints Circle M)
        (hσF : ∀ c : Fin r,
          SmoothTwoForm.IsSymplectic (SmoothForm.mpullback (i c) (hi_smooth c) σ)),
        (∀ c : Fin r, IsUnit ((1 : RatFunc ℝ) ⊗ₜ[ℝ[X]] e c)) ∧
        (∀ (c : Fin r) (x : F c),
          ∃ w : Fin (n - d c) → ℤ,
            (∀ j, w j ≠ 0) ∧
              cartanFixedPtRestrict (𝓡 (2 * d c)) (F c) ⟨x, fun g ↦ htrivF c g x⟩ (e c) =
                ∏ j : Fin (n - d c), ((w j : ℝ) • Polynomial.X)) ∧
        ∀ α : CartanEvenEquivAlgebra (𝓡 (2 * n)) M,
          algebraMap ℝ[X] (RatFunc ℝ)
              (cartanFiberIntegralAlg (𝓡 (2 * n)) M (hσ.isNondegenerate.volumeOrientation hdim) α) =
            ∑ c : Fin r,
              cartanLocalizedFiberIntegral (𝓡 (2 * d c)) (F c)
                ((hσF c).isNondegenerate.volumeOrientation
                  (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2 * d c)))
                (((1 : RatFunc ℝ) ⊗ₜ[ℝ[X]]
                    cartanEvenMap (i c) (hi_smooth c)
                      (equivariant_of_trivial_of_mapsTo_fixedPoints (htrivF c) fun x ↦
                        hfix_union ▸ Set.mem_iUnion.mpr ⟨c, Set.mem_range_self x⟩)
                      α) *
                  Ring.inverse ((1 : RatFunc ℝ) ⊗ₜ[ℝ[X]] e c)) := by
  intro hdim
  refine ⟨1, fun _ ↦ n, fun _ ↦ le_rfl, fun _ ↦ M, fun _ ↦ inferInstance,
    fun _ ↦ inferInstance, fun _ ↦ inferInstance, fun _ ↦ inferInstance, fun _ ↦ inferInstance,
    fun _ ↦ inferInstance, fun _ ↦ inferInstance, fun _ ↦ inferInstance, fun _ ↦ htriv,
    fun _ ↦ id, fun _ ↦ contMDiff_id, fun _ ↦ Topology.IsClosedEmbedding.id, fun _ ↦ 1, ?_, ?_⟩
  · intro c₁ c₂ hne
    exact absurd (Subsingleton.elim c₁ c₂) hne
  · have hfix : (⋃ _ : Fin 1, Set.range (id : M → M)) = MulAction.fixedPoints Circle M := by
      ext x
      simp only [Set.mem_iUnion, Set.range_id, Set.mem_univ, exists_const, true_iff]
      intro g
      exact htriv g x
    have hσF : ∀ _ : Fin 1, SmoothTwoForm.IsSymplectic
        (SmoothForm.mpullback (id : M → M) contMDiff_id σ) := fun _ ↦ by
      rw [SmoothForm.mpullback_id]
      exact hσ
    refine ⟨hfix, hσF, ?_, ?_, ?_⟩
    · intro _
      exact isUnit_one
    · intro _ x
      refine ⟨fun j ↦ (j.cast (Nat.sub_self n)).elim0,
        fun j ↦ (j.cast (Nat.sub_self n)).elim0, ?_⟩
      rw [map_one]
      have hemp : IsEmpty (Fin (n - n)) := by rw [Nat.sub_self]; infer_instance
      exact (Finset.prod_eq_one fun j _ ↦ hemp.elim j).symm
    · intro α
      rw [Finset.univ_unique, Finset.sum_singleton]
      dsimp only
      rw [cartanLocalizedFiberIntegral_trivial_id_one]
      have hmp : SmoothForm.mpullback (id : M → M) contMDiff_id σ = σ := by
        rw [SmoothForm.mpullback_id, LinearMap.id_apply]
      have ho : ((hσF 0).isNondegenerate.volumeOrientation
          (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2 * n))) =
          hσ.isNondegenerate.volumeOrientation hdim := by
        have : ∀ {τ : SmoothTwoForm (𝓡 (2 * n)) M} (hτ : τ.IsSymplectic) (heq : τ = σ),
            hτ.isNondegenerate.volumeOrientation
              (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2 * n)) =
              hσ.isNondegenerate.volumeOrientation hdim := by
          rintro τ hτ rfl
          rfl
        exact this (hσF 0) hmp
      rw [ho]

end TrivialActionBaseCases

/-! ### 3. Compact Non-Hamiltonian Symplectic Two-Torus Sharpness Counterexample -/

section FreeCircleTorusSharpness

/-- The smooth two-torus $T^2 = S^1 \times S^1$ equipped with the free first-factor `Circle`-action
$g \cdot (z_1, z_2) = (g z_1, z_2)$. -/
def FreeCircleTorus : Type := Circle × Circle

/-- Underlying pair in `Circle × Circle` of a point of `FreeCircleTorus`. -/
abbrev FreeCircleTorus.toProd (x : FreeCircleTorus) : Circle × Circle := x

/-- First projection $T^2 \to S^1$ on `FreeCircleTorus`. -/
abbrev FreeCircleTorus.fst (x : FreeCircleTorus) : Circle := x.toProd.1

/-- Second projection $T^2 \to S^1$ on `FreeCircleTorus`. -/
abbrev FreeCircleTorus.snd (x : FreeCircleTorus) : Circle := x.toProd.2

instance : TopologicalSpace FreeCircleTorus :=
  inferInstanceAs (TopologicalSpace (Circle × Circle))

instance : CompactSpace FreeCircleTorus :=
  inferInstanceAs (CompactSpace (Circle × Circle))

instance : T2Space FreeCircleTorus :=
  inferInstanceAs (T2Space (Circle × Circle))

instance : ConnectedSpace FreeCircleTorus :=
  inferInstanceAs (ConnectedSpace (Circle × Circle))

instance : Nonempty FreeCircleTorus := ⟨((1 : Circle), (1 : Circle))⟩

instance :
    ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))
      FreeCircleTorus :=
  inferInstanceAs
    (ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))
      (Circle × Circle))

instance : IsManifold ((𝓡 1).prod (𝓡 1)) ∞ FreeCircleTorus :=
  inferInstanceAs (IsManifold ((𝓡 1).prod (𝓡 1)) ∞ (Circle × Circle))

/-- Smoothness of the first projection `FreeCircleTorus.fst`. -/
theorem contMDiff_freeCircleTorus_fst :
    ContMDiff ((𝓡 1).prod (𝓡 1)) (𝓡 1) ∞ FreeCircleTorus.fst :=
  contMDiff_fst (I := 𝓡 1) (J := 𝓡 1) (M := Circle) (N := Circle)

/-- Smoothness of the second projection `FreeCircleTorus.snd`. -/
theorem contMDiff_freeCircleTorus_snd :
    ContMDiff ((𝓡 1).prod (𝓡 1)) (𝓡 1) ∞ FreeCircleTorus.snd :=
  contMDiff_snd (I := 𝓡 1) (J := 𝓡 1) (M := Circle) (N := Circle)

/-- Free left `Circle`-translation on the first factor of `FreeCircleTorus`:
`g • (z₁, z₂) = (g * z₁, z₂)`. -/
instance instMulActionFreeCircleTorus : MulAction Circle FreeCircleTorus where
  smul g x := (g * x.1, x.2)
  one_smul x := Prod.ext (one_mul x.1) rfl
  mul_smul g h x := Prod.ext (mul_assoc g h x.1) rfl

@[simp, grind =]
theorem freeCircleTorus_smul_def (g : Circle) (x : FreeCircleTorus) :
    g • x = (g * x.1, x.2) := rfl

/-- Joint smoothness ($C^\infty$) of the free first-factor `Circle`-translation on
`FreeCircleTorus`. -/
instance instContMDiffSMulFreeCircleTorus :
    ContMDiffSMul (𝓡 1) ((𝓡 1).prod (𝓡 1)) ∞ Circle FreeCircleTorus where
  contMDiff_smul :=
    (contMDiff_fst.mul (contMDiff_fst.comp contMDiff_snd)).prodMk
      (contMDiff_snd.comp contMDiff_snd)

/-- Pullback $\mathrm{pr}_1^*(d\theta) \in \Omega^1(T^2)$ of the angular one-form along the first
projection. -/
def torusAngularOneFormFst : SmoothForm ((𝓡 1).prod (𝓡 1)) FreeCircleTorus ℝ 1 :=
  SmoothForm.mpullback FreeCircleTorus.fst contMDiff_freeCircleTorus_fst circleAngularClosedForm.1

/-- Pullback $\mathrm{pr}_2^*(d\theta) \in \Omega^1(T^2)$ of the angular one-form along the second
projection. -/
def torusAngularOneFormSnd : SmoothForm ((𝓡 1).prod (𝓡 1)) FreeCircleTorus ℝ 1 :=
  SmoothForm.mpullback FreeCircleTorus.snd contMDiff_freeCircleTorus_snd circleAngularClosedForm.1

/-- Canonical symplectic area two-form $\omega_{T^2} = \mathrm{pr}_1^*(d\theta) \wedge
\mathrm{pr}_2^*(d\theta)$ on `FreeCircleTorus`. -/
def torusSymplecticForm : SmoothTwoForm ((𝓡 1).prod (𝓡 1)) FreeCircleTorus :=
  SmoothForm.wedge torusAngularOneFormFst torusAngularOneFormSnd

theorem torusSymplecticForm_def :
    torusSymplecticForm = SmoothForm.wedge torusAngularOneFormFst torusAngularOneFormSnd := rfl

/-- Tangent-space splitting of `FreeCircleTorus` into the two `Circle` tangent factors. -/
private def torusTangentEquiv (x : FreeCircleTorus) :
    TangentSpace ((𝓡 1).prod (𝓡 1)) x ≃L[ℝ]
      TangentSpace (𝓡 1) x.fst × TangentSpace (𝓡 1) x.snd :=
  Manifold.tangentSpaceProdEquiv (I := 𝓡 1) (J := 𝓡 1) x.toProd

private theorem mfderiv_freeCircleTorus_fst (x : FreeCircleTorus)
    (u : TangentSpace ((𝓡 1).prod (𝓡 1)) x) :
    mfderiv ((𝓡 1).prod (𝓡 1)) (𝓡 1) FreeCircleTorus.fst x u = (torusTangentEquiv x u).1 := by
  let u' : TangentSpace ((𝓡 1).prod (𝓡 1)) x.toProd := u
  have h1 : mfderiv ((𝓡 1).prod (𝓡 1)) (𝓡 1) Prod.fst x.toProd u' = u'.1 :=
    congrFun (congrArg DFunLike.coe (mfderiv_fst (I := 𝓡 1) (I' := 𝓡 1) (x := x.toProd))) u'
  have h2 : (Manifold.tangentSpaceProdEquiv (I := 𝓡 1) (J := 𝓡 1) x.toProd u').1 = u'.1 :=
    congrArg Prod.fst (Manifold.tangentSpaceProdEquiv_apply (I := 𝓡 1) (J := 𝓡 1) x.toProd u')
  exact h1.trans h2.symm

private theorem mfderiv_freeCircleTorus_snd (x : FreeCircleTorus)
    (u : TangentSpace ((𝓡 1).prod (𝓡 1)) x) :
    mfderiv ((𝓡 1).prod (𝓡 1)) (𝓡 1) FreeCircleTorus.snd x u = (torusTangentEquiv x u).2 := by
  let u' : TangentSpace ((𝓡 1).prod (𝓡 1)) x.toProd := u
  have h1 : mfderiv ((𝓡 1).prod (𝓡 1)) (𝓡 1) Prod.snd x.toProd u' = u'.2 :=
    congrFun (congrArg DFunLike.coe (mfderiv_snd (I := 𝓡 1) (I' := 𝓡 1) (x := x.toProd))) u'
  have h2 : (Manifold.tangentSpaceProdEquiv (I := 𝓡 1) (J := 𝓡 1) x.toProd u').2 = u'.2 :=
    congrArg Prod.snd (Manifold.tangentSpaceProdEquiv_apply (I := 𝓡 1) (J := 𝓡 1) x.toProd u')
  exact h1.trans h2.symm

/-- Evaluation of `circleAngularForm` on the radian fundamental vector field of `Circle` is
identically `1`. -/
private theorem circleAngularForm_apply_circleUnitVectorField' (z : Circle) :
    circleAngularForm z ![circleUnitVectorField (𝓡 1) Circle z] = 1 := by
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  have hshift : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ ↦ s + t) 0
      (ContinuousLinearMap.id ℝ ℝ) :=
    ((hasFDerivAt_id (0 : ℝ)).add_const t).hasMFDerivAt
  have hexp_vel : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (0 + t)
      ((1 : ℝ →L[ℝ] ℝ).smulRight (Manifold.curveVelocity (𝓡 1) Circle.exp (0 + t))) :=
    Manifold.hasMFDerivAt_curveVelocity
      ((contMDiff_circleExp (m := 1)).mdifferentiableAt one_ne_zero)
  have hclm : ((1 : ℝ →L[ℝ] ℝ).smulRight (Manifold.curveVelocity (𝓡 1) Circle.exp (0 + t))).comp
      (ContinuousLinearMap.id ℝ ℝ) =
      (1 : ℝ →L[ℝ] ℝ).smulRight (Manifold.curveVelocity (𝓡 1) Circle.exp (0 + t)) :=
    ContinuousLinearMap.ext fun _ ↦ rfl
  have hcomp : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 1) (fun s : ℝ ↦ Circle.exp (s + t)) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (Manifold.curveVelocity (𝓡 1) Circle.exp (0 + t))) :=
    (hexp_vel.comp (0 : ℝ) hshift).congr_mfderiv hclm
  have hunit (s : ℝ) :
      mulInvariantExp (I := 𝓡 1) (G := Circle) (s • circleUnitGenerator) = Circle.exp s := by
    have h := lieExp_circleExpGenerator s
    rw [lieExp_eq_mulInvariantExp, map_smul] at h
    exact h
  have hfun : (fun s : ℝ ↦ Circle.exp (s + t)) =
      fun s : ℝ ↦ mulInvariantExp (I := 𝓡 1) (s • circleUnitGenerator) • Circle.exp t := by
    funext s
    change Circle.exp (s + t) =
      mulInvariantExp (I := 𝓡 1) (s • circleUnitGenerator) * Circle.exp t
    rw [hunit, Circle.exp_add]
  have hint := isMIntegralCurve_mulInvariantExp_smul_smul (I := 𝓡 1) (I' := 𝓡 1)
    circleUnitGenerator (Circle.exp t) 0
  have hv1 : (Manifold.curveVelocityWithin (𝓡 1) (fun s : ℝ ↦ Circle.exp (s + t))
      Set.univ 0 : EuclideanSpace ℝ (Fin 1)) =
      Manifold.curveVelocity (𝓡 1) Circle.exp (0 + t) :=
    Manifold.curveVelocityWithin_eq_of_hasMFDerivWithinAt hcomp.hasMFDerivWithinAt
      uniqueDiffWithinAt_univ
  have hv2 : (Manifold.curveVelocityWithin (𝓡 1)
      (fun s : ℝ ↦ mulInvariantExp (I := 𝓡 1) (s • circleUnitGenerator) • Circle.exp t)
      Set.univ 0 : EuclideanSpace ℝ (Fin 1)) =
      fundamentalVectorField (𝓡 1) circleUnitGenerator
        (mulInvariantExp (I := 𝓡 1) ((0 : ℝ) • circleUnitGenerator) • Circle.exp t) :=
    Manifold.curveVelocityWithin_eq_of_hasMFDerivWithinAt hint.hasMFDerivWithinAt
      uniqueDiffWithinAt_univ
  have hv_lhs : (Manifold.curveVelocityWithin (𝓡 1) (fun s : ℝ ↦ Circle.exp (s + t))
      Set.univ 0 : EuclideanSpace ℝ (Fin 1)) =
      Manifold.curveVelocityWithin (𝓡 1)
        (fun s : ℝ ↦ mulInvariantExp (I := 𝓡 1) (s • circleUnitGenerator) • Circle.exp t)
        Set.univ 0 :=
    congrArg (fun γ : ℝ → Circle ↦
      (Manifold.curveVelocityWithin (𝓡 1) γ Set.univ 0 : EuclideanSpace ℝ (Fin 1))) hfun
  have hb1 : (fundamentalVectorField (𝓡 1) circleUnitGenerator
      (mulInvariantExp (I := 𝓡 1) ((0 : ℝ) • circleUnitGenerator) • Circle.exp t) :
        EuclideanSpace ℝ (Fin 1)) =
      circleUnitVectorField (𝓡 1) Circle (Circle.exp t) :=
    congrArg (fun w : Circle ↦ (fundamentalVectorField (𝓡 1) circleUnitGenerator w :
      EuclideanSpace ℝ (Fin 1))) (by simp)
  have hb2 : (Manifold.curveVelocity (𝓡 1) Circle.exp (0 + t) : EuclideanSpace ℝ (Fin 1)) =
      Manifold.curveVelocity (𝓡 1) Circle.exp t :=
    congrArg (fun u : ℝ ↦ (Manifold.curveVelocity (𝓡 1) Circle.exp u :
      EuclideanSpace ℝ (Fin 1))) (zero_add t)
  have heq_v : (circleUnitVectorField (𝓡 1) Circle (Circle.exp t) :
      TangentSpace (𝓡 1) (Circle.exp t)) =
      Manifold.curveVelocity (𝓡 1) Circle.exp t :=
    hb1.symm.trans (hv2.symm.trans (hv_lhs.symm.trans (hv1.trans hb2)))
  have htuple : (![circleUnitVectorField (𝓡 1) Circle (Circle.exp t)] :
      Fin 1 → TangentSpace (𝓡 1) (Circle.exp t)) =
      fun _ ↦ Manifold.curveVelocity (𝓡 1) Circle.exp t := by
    ext i; fin_cases i; exact heq_v
  rw [htuple, circleAngularForm_apply_curveVelocity_circleExp]

/-- Left multiplication by `g : Circle` preserves `circleAngularClosedForm.1`. -/
private theorem mpullback_mul_left_circleAngularClosedForm (g : Circle) :
    SmoothForm.mpullback (fun z : Circle ↦ g * z)
      (contMDiff_const.mul contMDiff_id) circleAngularClosedForm.1 =
      circleAngularClosedForm.1 := by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  apply Subtype.ext; funext z; ext v
  have hre_im : ((fun w : Circle ↦ (w : ℂ)) ∘ fun w : Circle ↦ g * w) =
      (ContinuousLinearMap.mul ℝ ℂ (g : ℂ)) ∘ (fun w : Circle ↦ (w : ℂ)) := by
    funext w; simp [ContinuousLinearMap.mul_apply']
  have hmd_mul : MDifferentiableAt (𝓡 1) (𝓡 1) (fun w : Circle ↦ g * w) z :=
    ((contMDiff_const (n := 1)).mul contMDiff_id).mdifferentiableAt one_ne_zero
  have hmd_coe_gz : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) (fun w : Circle ↦ (w : ℂ)) (g * z) :=
    (contMDiff_coe_sphere (m := 1)).mdifferentiableAt one_ne_zero
  have hmd_coe_z : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) (fun w : Circle ↦ (w : ℂ)) z :=
    (contMDiff_coe_sphere (m := 1)).mdifferentiableAt one_ne_zero
  have hmd_clm : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (ContinuousLinearMap.mul ℝ ℂ (g : ℂ)) (z : ℂ) :=
    ((ContinuousLinearMap.mul ℝ ℂ (g : ℂ)).contDiff (n := 1)).contMDiff.mdifferentiableAt
      one_ne_zero
  have h1 : mpullback (𝓡 1) (𝓡 1) (fun w : Circle ↦ g * w)
      (mpullback (𝓡 1) 𝓘(ℝ, ℂ) (fun w : Circle ↦ (w : ℂ)) planeAngularForm) z v =
      mpullback (𝓡 1) 𝓘(ℝ, ℂ) ((fun w : Circle ↦ (w : ℂ)) ∘ fun w : Circle ↦ g * w)
        planeAngularForm z v :=
    (congrFun (congrArg DFunLike.coe
      (mpullback_comp_at hmd_mul hmd_coe_gz planeAngularForm)) v).symm
  have h2 : mpullback (𝓡 1) 𝓘(ℝ, ℂ)
      ((ContinuousLinearMap.mul ℝ ℂ (g : ℂ)) ∘ fun w : Circle ↦ (w : ℂ))
        planeAngularForm z v =
      mpullback (𝓡 1) 𝓘(ℝ, ℂ) (fun w : Circle ↦ (w : ℂ))
        (mpullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (ContinuousLinearMap.mul ℝ ℂ (g : ℂ)) planeAngularForm) z v :=
    congrFun (congrArg DFunLike.coe
      (mpullback_comp_at hmd_coe_z hmd_clm planeAngularForm)) v
  rw [SmoothForm.coe_mpullback, coe_circleAngularClosedForm, circleAngularForm_def, h1, hre_im, h2]
  rw [mpullback_apply, mpullback_apply, mpullback_apply]
  have hder : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (ContinuousLinearMap.mul ℝ ℂ (g : ℂ)) (z : ℂ) =
      ContinuousLinearMap.mul ℝ ℂ (g : ℂ) := by
    rw [mfderiv_eq_fderiv]
    exact ContinuousLinearMap.fderiv _
  have hlhs := planeAngularForm_apply ((ContinuousLinearMap.mul ℝ ℂ (g : ℂ)) (z : ℂ))
    (fun i ↦ mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (ContinuousLinearMap.mul ℝ ℂ (g : ℂ)) (z : ℂ)
      (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun w : Circle ↦ (w : ℂ)) z (v i)))
  have hrhs := planeAngularForm_apply (z : ℂ)
    (fun i ↦ mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun w : Circle ↦ (w : ℂ)) z (v i))
  refine hlhs.trans (Eq.trans ?_ hrhs.symm)
  let dv : ℂ := mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun w : Circle ↦ (w : ℂ)) z (v 0)
  simp only [hder]
  change (((g : ℂ) * (z : ℂ)).re) * (((g : ℂ) * dv).im) -
      (((g : ℂ) * (z : ℂ)).im) * (((g : ℂ) * dv).re) =
    (z : ℂ).re * dv.im - (z : ℂ).im * dv.re
  simp only [Complex.mul_re, Complex.mul_im]
  have hg : (g : ℂ).re ^ 2 + (g : ℂ).im ^ 2 = 1 := by
    have hnorm : Complex.normSq (g : ℂ) = 1 := by
      rw [Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow]
    simpa [Complex.normSq_apply, sq] using hnorm
  set a := (g : ℂ).re
  set b := (g : ℂ).im
  set x := (z : ℂ).re
  set y := (z : ℂ).im
  set vx := dv.re
  set vy := dv.im
  calc (a * x - b * y) * (a * vy + b * vx) - (a * y + b * x) * (a * vx - b * vy)
      = (a ^ 2 + b ^ 2) * (x * vy - y * vx) := by ring
    _ = x * vy - y * vx := by rw [hg, one_mul]

/-- Pointwise evaluation formula for `torusSymplecticForm` in product tangent coordinates. -/
private theorem torusSymplecticForm_eval₂ (x : FreeCircleTorus)
    (v w : TangentSpace ((𝓡 1).prod (𝓡 1)) x) :
    (SmoothBundleForm.eval₂ torusSymplecticForm x v w : ℝ) =
      circleAngularForm x.fst ![(torusTangentEquiv x v).1] *
        circleAngularForm x.snd ![(torusTangentEquiv x w).2] -
      circleAngularForm x.fst ![(torusTangentEquiv x w).1] *
        circleAngularForm x.snd ![(torusTangentEquiv x v).2] := by
  rw [SmoothBundleForm.eval₂_apply, torusSymplecticForm_def, SmoothForm.coe_wedge,
    RoughForm.wedge_apply_one_one]
  have h1 : ∀ u : TangentSpace ((𝓡 1).prod (𝓡 1)) x,
      torusAngularOneFormFst.1 x ![u] =
        circleAngularForm x.fst ![(torusTangentEquiv x u).1] := fun u ↦ by
    rw [torusAngularOneFormFst, SmoothForm.coe_mpullback, coe_circleAngularClosedForm,
      mpullback_apply]
    congr 1
    ext i; fin_cases i
    exact mfderiv_freeCircleTorus_fst x u
  have h2 : ∀ u : TangentSpace ((𝓡 1).prod (𝓡 1)) x,
      torusAngularOneFormSnd.1 x ![u] =
        circleAngularForm x.snd ![(torusTangentEquiv x u).2] := fun u ↦ by
    rw [torusAngularOneFormSnd, SmoothForm.coe_mpullback, coe_circleAngularClosedForm,
      mpullback_apply]
    congr 1
    ext i; fin_cases i
    exact mfderiv_freeCircleTorus_snd x u
  rw [h1 v, h1 w, h2 v, h2 w]

/-- Any tangent vector on `Circle` annihilated by `circleAngularForm` is zero. -/
private theorem eq_zero_of_circleAngularForm_eq_zero (z : Circle)
    (w : TangentSpace (𝓡 1) z) (hw : circleAngularForm z ![w] = 0) : w = 0 := by
  let w₁ : EuclideanSpace ℝ (Fin 1) := w
  change w₁ = 0
  by_contra hne
  have hc0 : w₁ 0 ≠ 0 := fun h0 ↦ hne (by ext j; fin_cases j; exact h0)
  refine circleAngularForm_ne_zero z (ContinuousAlternatingMap.ext fun u ↦ ?_)
  let u₀ : EuclideanSpace ℝ (Fin 1) := u 0
  have hu : u = fun i ↦ ((u₀ 0) / (w₁ 0)) • ![w] i := by
    funext i; fin_cases i
    change u₀ = ((u₀ 0) / (w₁ 0)) • w₁
    ext j; fin_cases j
    simp [div_mul_cancel₀ _ hc0]
  have hsmul := (circleAngularForm z).map_smul_univ (fun _ : Fin 1 ↦ (u₀ 0) / (w₁ 0)) ![w]
  rw [hw, smul_zero] at hsmul
  change circleAngularForm z u = 0
  rw [hu]
  exact hsmul

/-- `torusSymplecticForm` is a smooth symplectic two-form on `FreeCircleTorus`. -/
theorem isSymplectic_torusSymplecticForm : torusSymplecticForm.IsSymplectic where
  isClosed := by
    rw [SmoothForm.isClosed_iff_mextDerivₗ_eq_zero, torusSymplecticForm_def]
    have hw := SmoothForm.mextDerivₗ_castDegree_wedge ((𝓡 1).prod (𝓡 1)) FreeCircleTorus
      (rfl : 1 + 1 = 2) torusAngularOneFormFst torusAngularOneFormSnd
    rw [SmoothForm.castDegree_self] at hw
    rw [hw]
    have hc : circleAngularClosedForm.1.IsClosed :=
      (SmoothForm.isClosed_iff_mextDerivₗ_eq_zero _).mpr
        ((mem_closedForms_iff_mextDerivₗ_eq_zero (𝓡 1) circleAngularClosedForm.1).mp
          circleAngularClosedForm.2)
    have h1 : mextDerivₗ ((𝓡 1).prod (𝓡 1)) 1 torusAngularOneFormFst = 0 :=
      (SmoothForm.isClosed_iff_mextDerivₗ_eq_zero _).mp
        (hc.mpullback FreeCircleTorus.fst contMDiff_freeCircleTorus_fst)
    have h2 : mextDerivₗ ((𝓡 1).prod (𝓡 1)) 1 torusAngularOneFormSnd = 0 :=
      (SmoothForm.isClosed_iff_mextDerivₗ_eq_zero _).mp
        (hc.mpullback FreeCircleTorus.snd contMDiff_freeCircleTorus_snd)
    rw [h1, h2, map_zero, LinearMap.zero_apply, map_zero, map_zero, map_zero, smul_zero, add_zero]
  isNondegenerate := by
    rw [SmoothTwoForm.isNondegenerate_iff_separatingLeft]
    intro x v hv
    let e := torusTangentEquiv x
    have hv1_eval : circleAngularForm x.fst ![(e v).1] = 0 := by
      let u₂ := circleUnitVectorField (𝓡 1) Circle x.snd
      let w01 : TangentSpace ((𝓡 1).prod (𝓡 1)) x := e.symm (0, u₂)
      have h1 : (SmoothBundleForm.eval₂ torusSymplecticForm x v w01 : ℝ) = 0 := hv w01
      have hw1 : (torusTangentEquiv x w01).1 = 0 :=
        congrArg Prod.fst (e.apply_symm_apply (0, u₂))
      have hw2 : (torusTangentEquiv x w01).2 = u₂ :=
        congrArg Prod.snd (e.apply_symm_apply (0, u₂))
      rw [torusSymplecticForm_eval₂, hw1, hw2,
        circleAngularForm_apply_circleUnitVectorField'] at h1
      have h0 : circleAngularForm x.fst ![0] = 0 :=
        (circleAngularForm x.fst).map_coord_zero (0 : Fin 1) rfl
      rw [h0] at h1
      change circleAngularForm x.fst ![(e v).1] * 1 -
        0 * circleAngularForm x.snd ![(e v).2] = 0 at h1
      linarith
    have hv2_eval : circleAngularForm x.snd ![(e v).2] = 0 := by
      let u₁ := circleUnitVectorField (𝓡 1) Circle x.fst
      let w10 : TangentSpace ((𝓡 1).prod (𝓡 1)) x := e.symm (u₁, 0)
      have h2 : (SmoothBundleForm.eval₂ torusSymplecticForm x v w10 : ℝ) = 0 := hv w10
      have hw1 : (torusTangentEquiv x w10).1 = u₁ :=
        congrArg Prod.fst (e.apply_symm_apply (u₁, 0))
      have hw2 : (torusTangentEquiv x w10).2 = 0 :=
        congrArg Prod.snd (e.apply_symm_apply (u₁, 0))
      rw [torusSymplecticForm_eval₂, hw1, hw2,
        circleAngularForm_apply_circleUnitVectorField'] at h2
      have h0 : circleAngularForm x.snd ![0] = 0 :=
        (circleAngularForm x.snd).map_coord_zero (0 : Fin 1) rfl
      rw [h0] at h2
      change circleAngularForm x.fst ![(e v).1] * 0 -
        1 * circleAngularForm x.snd ![(e v).2] = 0 at h2
      linarith
    exact e.injective (by
      rw [map_zero]
      exact Prod.ext
        (eq_zero_of_circleAngularForm_eq_zero x.fst (e v).1 hv1_eval)
        (eq_zero_of_circleAngularForm_eq_zero x.snd (e v).2 hv2_eval))

/-- Global `Circle`-invariance of `torusAngularOneFormFst`. -/
private theorem mpullback_smul_torusAngularOneFormFst (g : Circle) :
    SmoothForm.mpullback (fun x : FreeCircleTorus ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := 𝓡 1) g) torusAngularOneFormFst =
      torusAngularOneFormFst := by
  have hcomp : FreeCircleTorus.fst ∘ (fun x : FreeCircleTorus ↦ g • x) =
      (fun z : Circle ↦ g * z) ∘ FreeCircleTorus.fst := rfl
  rw [torusAngularOneFormFst,
    SmoothForm.mpullback_mpullback (fun x : FreeCircleTorus ↦ g • x) FreeCircleTorus.fst
      (ContMDiffSMul.contMDiff_const_smul (I := 𝓡 1) g) contMDiff_freeCircleTorus_fst]
  have hEq : SmoothForm.mpullback (FreeCircleTorus.fst ∘ fun x : FreeCircleTorus ↦ g • x)
      (contMDiff_freeCircleTorus_fst.comp (ContMDiffSMul.contMDiff_const_smul (I := 𝓡 1) g))
      circleAngularClosedForm.1 =
      SmoothForm.mpullback ((fun z : Circle ↦ g * z) ∘ FreeCircleTorus.fst)
        ((contMDiff_const.mul contMDiff_id).comp contMDiff_freeCircleTorus_fst)
        circleAngularClosedForm.1 := by
    apply Subtype.ext
    simp only [SmoothForm.coe_mpullback, hcomp]
  rw [hEq, ← SmoothForm.mpullback_mpullback FreeCircleTorus.fst (fun z : Circle ↦ g * z)
      contMDiff_freeCircleTorus_fst (contMDiff_const.mul contMDiff_id),
    mpullback_mul_left_circleAngularClosedForm g]

/-- Global `Circle`-invariance of `torusAngularOneFormSnd`. -/
private theorem mpullback_smul_torusAngularOneFormSnd (g : Circle) :
    SmoothForm.mpullback (fun x : FreeCircleTorus ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := 𝓡 1) g) torusAngularOneFormSnd =
      torusAngularOneFormSnd := by
  have hcomp : FreeCircleTorus.snd ∘ (fun x : FreeCircleTorus ↦ g • x) = FreeCircleTorus.snd := rfl
  rw [torusAngularOneFormSnd,
    SmoothForm.mpullback_mpullback (fun x : FreeCircleTorus ↦ g • x) FreeCircleTorus.snd
      (ContMDiffSMul.contMDiff_const_smul (I := 𝓡 1) g) contMDiff_freeCircleTorus_snd]
  apply Subtype.ext
  simp only [SmoothForm.coe_mpullback, hcomp]

/-- Global `Circle`-invariance of `torusSymplecticForm`: $(g \cdot)^* \omega_{T^2} = \omega_{T^2}$,
so the free first-factor `Circle`-action on `FreeCircleTorus` is symplectic. -/
theorem mpullback_smul_torusSymplecticForm (g : Circle) :
    SmoothForm.mpullback (fun x : FreeCircleTorus ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := 𝓡 1) g) torusSymplecticForm =
      torusSymplecticForm := by
  rw [torusSymplecticForm_def,
    SmoothForm.mpullback_wedge (fun x : FreeCircleTorus ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := 𝓡 1) g)
      torusAngularOneFormFst torusAngularOneFormSnd,
    mpullback_smul_torusAngularOneFormFst g, mpullback_smul_torusAngularOneFormSnd g]

/-- The free first-factor `Circle`-action on `FreeCircleTorus` has empty fixed-point set. -/
@[simp, grind =]
theorem fixedPoints_freeCircleTorus_eq_empty :
    MulAction.fixedPoints Circle FreeCircleTorus = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  have hfst : (-1 : Circle) * x.1 = x.1 := congrArg Prod.fst (hx (-1 : Circle))
  have hone : (-1 : Circle) = 1 := by
    calc (-1 : Circle) = (-1 * x.1) * x.1⁻¹ := by group
      _ = x.1 * x.1⁻¹ := by rw [hfst]
      _ = 1 := mul_inv_cancel x.1
  have hval : (-1 : ℂ) = 1 := congrArg Subtype.val hone
  norm_num at hval

/-- No Hamiltonian circle moment map exists for the free symplectic `Circle`-action on
`FreeCircleTorus` (any continuous function on compact nonempty `T²` attains a global minimum, which
would be a critical point and hence a fixed point, contradicting $M^{S^1} = \emptyset$). -/
theorem not_exists_isCircleMomentMap_freeCircleTorus :
    ¬ ∃ μ : FreeCircleTorus → ℝ,
      IsCircleMomentMap ((𝓡 1).prod (𝓡 1)) torusSymplecticForm μ := by
  rintro ⟨μ, hμ⟩
  obtain ⟨x₀, _, hx₀⟩ :=
    isCompact_univ.exists_isMinOn Set.univ_nonempty hμ.contMDiff.continuous.continuousOn
  have hmin : IsLocalMin μ x₀ := Filter.Eventually.of_forall fun y ↦ hx₀ trivial
  have hcrit : x₀ ∈ criticalPoints ((𝓡 1).prod (𝓡 1)) μ := hmin.mem_criticalPoints
  rw [hμ.criticalPoints_eq_fixedPoints isSymplectic_torusSymplecticForm.isNondegenerate,
    fixedPoints_freeCircleTorus_eq_empty] at hcrit
  exact hcrit

/-- **Non-Hamiltonian sharpness witness for Kirwan injectivity**: on the compact symplectic
`Circle`-manifold `FreeCircleTorus`, $M^{S^1} = \emptyset$ while the unit class
`cartanConst _ FreeCircleTorus 1` in $H^0_{S^1,\mathrm{dR}}(T^2)$ is nonzero. -/
theorem cartanConst_one_freeCircleTorus_ne_zero :
    cartanConst ((𝓡 1).prod (𝓡 1)) FreeCircleTorus 1 ≠ 0 :=
  cartanConst_one_ne_zero ((𝓡 1).prod (𝓡 1)) FreeCircleTorus

/-- Normalized invariant angular $1$-form $-(2\pi)^{-1} \mathrm{pr}_1^*(d\theta)$ on
`FreeCircleTorus`, serving as the Cartan primitive for $L_u([1])$. -/
private def torusCartanPrimitiveForm : SmoothForm ((𝓡 1).prod (𝓡 1)) FreeCircleTorus ℝ 1 :=
  (-(2 * Real.pi)⁻¹) • torusAngularOneFormFst

private theorem mextDerivₗ_torusCartanPrimitiveForm :
    mextDerivₗ ((𝓡 1).prod (𝓡 1)) 1 torusCartanPrimitiveForm = 0 := by
  have hc : circleAngularClosedForm.1.IsClosed :=
    (SmoothForm.isClosed_iff_mextDerivₗ_eq_zero _).mpr
      ((mem_closedForms_iff_mextDerivₗ_eq_zero (𝓡 1) circleAngularClosedForm.1).mp
        circleAngularClosedForm.2)
  have h1 : mextDerivₗ ((𝓡 1).prod (𝓡 1)) 1 torusAngularOneFormFst = 0 :=
    (SmoothForm.isClosed_iff_mextDerivₗ_eq_zero _).mp
      (hc.mpullback FreeCircleTorus.fst contMDiff_freeCircleTorus_fst)
  rw [torusCartanPrimitiveForm, map_smul, h1, smul_zero]

private theorem interior_torusCartanPrimitiveForm :
    torusCartanPrimitiveForm.interior
        (circleIntegralVectorField ((𝓡 1).prod (𝓡 1)) FreeCircleTorus) =
      -(cartanOneForm0 ((𝓡 1).prod (𝓡 1)) FreeCircleTorus) := by
  have : ContMDiffSMul (𝓡 1) ((𝓡 1).prod (𝓡 1)) 1 Circle FreeCircleTorus :=
    ContMDiffSMul.of_le (M := FreeCircleTorus) ENat.LEInfty.out
  apply Subtype.ext; funext x; ext v
  rw [SmoothForm.interior_apply, Submodule.coe_neg, Pi.neg_apply,
    ContinuousAlternatingMap.neg_apply, cartanOneForm0_eval]
  have hfst : (torusTangentEquiv x
      (circleIntegralVectorField ((𝓡 1).prod (𝓡 1)) FreeCircleTorus x)).1 =
      (2 * Real.pi) • circleUnitVectorField (𝓡 1) Circle x.fst := by
    have heq_fst : (torusTangentEquiv x
        (circleIntegralVectorField ((𝓡 1).prod (𝓡 1)) FreeCircleTorus x)).1 =
        mfderiv ((𝓡 1).prod (𝓡 1)) (𝓡 1) FreeCircleTorus.fst x
          (fundamentalVectorField ((𝓡 1).prod (𝓡 1)) circleIntegralGenerator x) :=
      (mfderiv_freeCircleTorus_fst x _).symm
    have hmap := mfderiv_fundamentalVectorField_of_map_smul
      (I := 𝓡 1) (I' := (𝓡 1).prod (𝓡 1)) (I'' := 𝓡 1)
      (G := Circle) (M := FreeCircleTorus) (N := Circle)
      (f := FreeCircleTorus.fst) (x := x)
      (contMDiff_freeCircleTorus_fst.mdifferentiableAt (by simp))
      (ContMDiffSMul.mdifferentiableAt_smul_const (I := 𝓡 1) (I' := (𝓡 1).prod (𝓡 1))
        (G := Circle) (M := FreeCircleTorus) x 1)
      (fun g ↦ rfl) circleIntegralGenerator
    rw [heq_fst, hmap, circleIntegralGenerator_def, fundamentalVectorField_smul]
    rfl
  have hvec : Matrix.vecCons (circleIntegralVectorField ((𝓡 1).prod (𝓡 1)) FreeCircleTorus x) v =
      ![circleIntegralVectorField ((𝓡 1).prod (𝓡 1)) FreeCircleTorus x] := by
    ext i; fin_cases i; rfl
  rw [hvec]
  change (-(2 * Real.pi)⁻¹) *
    (torusAngularOneFormFst.1 x
      ![circleIntegralVectorField ((𝓡 1).prod (𝓡 1)) FreeCircleTorus x]) = -1
  have ht1 : torusAngularOneFormFst.1 x
      ![circleIntegralVectorField ((𝓡 1).prod (𝓡 1)) FreeCircleTorus x] =
      circleAngularForm x.fst ![(torusTangentEquiv x
        (circleIntegralVectorField ((𝓡 1).prod (𝓡 1)) FreeCircleTorus x)).1] := by
    rw [torusAngularOneFormFst, SmoothForm.coe_mpullback, coe_circleAngularClosedForm,
      mpullback_apply]
    congr 1
    ext i; fin_cases i
    exact mfderiv_freeCircleTorus_fst x _
  rw [ht1, hfst]
  have hsmul_ang : circleAngularForm x.fst
      ![(2 * Real.pi) • circleUnitVectorField (𝓡 1) Circle x.fst] = 2 * Real.pi := by
    have h := (circleAngularForm x.fst).map_smul_univ (fun _ : Fin 1 ↦ 2 * Real.pi)
      ![circleUnitVectorField (𝓡 1) Circle x.fst]
    rw [circleAngularForm_apply_circleUnitVectorField', Finset.prod_const, Finset.card_fin,
      pow_one, smul_eq_mul, mul_one] at h
    have hv' : (fun i : Fin 1 ↦ (2 * Real.pi) •
        (![circleUnitVectorField (𝓡 1) Circle x.fst] : Fin 1 → _) i) =
        ![(2 * Real.pi) • circleUnitVectorField (𝓡 1) Circle x.fst] := by
      ext i; fin_cases i; rfl
    rwa [hv'] at h
  rw [hsmul_ang, neg_mul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero)]

/-- On `FreeCircleTorus`, the normalized angular $1$-form $(2\pi)^{-1} \mathrm{pr}_1^*(d\theta)$
is `Circle`-invariant, closed, and contracts with `circleIntegralVectorField` to the constant
`0`-form `1`, so $L_u([1]) = 0$ in $H^2_{S^1,\mathrm{dR}}(T^2)$. -/
theorem cartanMulU_cartanConst_one_freeCircleTorus_eq_zero :
    cartanMulU ((𝓡 1).prod (𝓡 1)) FreeCircleTorus 0
      (cartanConst ((𝓡 1).prod (𝓡 1)) FreeCircleTorus 1) = 0 := by
  have hη₁_inv : SmoothForm.lieDeriv (circleIntegralVectorField ((𝓡 1).prod (𝓡 1)) FreeCircleTorus)
      torusCartanPrimitiveForm = 0 := by
    rw [SmoothForm.lieDeriv_eq_mextDeriv_interior_of_isClosed _
      ((SmoothForm.isClosed_iff_mextDerivₗ_eq_zero _).mpr mextDerivₗ_torusCartanPrimitiveForm),
      interior_torusCartanPrimitiveForm, map_neg, mextDerivₗ_cartanOneForm0, neg_zero]
  let βFam : CartanFormFamily ((𝓡 1).prod (𝓡 1)) FreeCircleTorus
    | 1 => torusCartanPrimitiveForm
    | _ => 0
  have hβ_mem : βFam ∈ cartanCochains ((𝓡 1).prod (𝓡 1)) FreeCircleTorus 1 := by
    rw [mem_cartanCochains_iff]
    refine ⟨fun r hr ↦ ?_, fun r ↦ ?_⟩
    · rcases r with _ | _ | r'
      · rfl
      · exfalso; exact hr ⟨le_rfl, ⟨0, by omega⟩⟩
      · rfl
    · rcases r with _ | _ | r'
      · exact map_zero _
      · exact hη₁_inv
      · exact map_zero _
  rw [cartanConst_def, cartanMulU_mk, cartanEquivCohomology.mk_eq_zero_iff]
  refine ⟨⟨βFam, hβ_mem⟩, ?_⟩
  apply Subtype.ext; funext q
  change (cartanDiff ((𝓡 1).prod (𝓡 1)) FreeCircleTorus 1 ⟨βFam, hβ_mem⟩).1 q =
    (cartanCochainMulU ((𝓡 1).prod (𝓡 1)) FreeCircleTorus 0
      (cartanConstCocycle ((𝓡 1).prod (𝓡 1)) FreeCircleTorus 1).1).1 q
  rw [coe_cartanDiff, coe_cartanCochainMulU, coe_cartanConstCocycle_apply]
  rcases q with _ | _ | _ | r''
  · rw [cartanDiffRaw_zero, cartanConstRaw_zero]
    change -(torusCartanPrimitiveForm.interior
        (circleIntegralVectorField ((𝓡 1).prod (𝓡 1)) FreeCircleTorus)) =
      (1 : ℝ) • cartanOneForm0 ((𝓡 1).prod (𝓡 1)) FreeCircleTorus
    rw [interior_torusCartanPrimitiveForm, neg_neg, one_smul]
  · rw [cartanDiffRaw_succ, cartanConstRaw_succ]
    change mextDerivₗ ((𝓡 1).prod (𝓡 1)) 0 0 -
      (0 : SmoothForm ((𝓡 1).prod (𝓡 1)) FreeCircleTorus ℝ 2).interior _ = 0
    rw [map_zero, SmoothForm.interior_zero, sub_self]
  · rw [cartanDiffRaw_succ, cartanConstRaw_succ]
    change mextDerivₗ ((𝓡 1).prod (𝓡 1)) 1 torusCartanPrimitiveForm -
      (0 : SmoothForm ((𝓡 1).prod (𝓡 1)) FreeCircleTorus ℝ 3).interior _ = 0
    rw [mextDerivₗ_torusCartanPrimitiveForm, SmoothForm.interior_zero, sub_self]
  · rw [cartanDiffRaw_succ, cartanConstRaw_succ]
    change mextDerivₗ ((𝓡 1).prod (𝓡 1)) (r'' + 2) 0 -
      (0 : SmoothForm ((𝓡 1).prod (𝓡 1)) FreeCircleTorus ℝ (r'' + 4)).interior _ = 0
    rw [map_zero, SmoothForm.interior_zero, sub_self]

/-- **Non-Hamiltonian sharpness witness for Kirwan equivariant formality**: on the compact
symplectic `Circle`-manifold `FreeCircleTorus`, `cartanMulU` is not injective in degree `0`
(`L_u([1]) = 0` while `[1] ≠ 0`), so Cartan equivariant formality fails without a moment map. -/
theorem not_isEquivariantlyFormal_freeCircleTorus :
    ¬ AlgebraicTopology.IsEquivariantlyFormal
      (cartanMulU ((𝓡 1).prod (𝓡 1)) FreeCircleTorus)
      (cartanFiberRestrict ((𝓡 1).prod (𝓡 1)) FreeCircleTorus) := by
  intro hf
  have h1 := hf.mulU_injective 0
  have h0 : cartanConst ((𝓡 1).prod (𝓡 1)) FreeCircleTorus 1 = 0 := h1 (by
    rw [cartanMulU_cartanConst_one_freeCircleTorus_eq_zero, map_zero])
  exact cartanConst_one_freeCircleTorus_ne_zero h0

/-- **Non-Hamiltonian sharpness witness for ABBV localization**: on the compact symplectic
`Circle`-manifold `FreeCircleTorus`, the symplectic volume integral $\int_{T^2} \omega_{T^2}$ is
strictly positive, whereas any localization sum over the empty fixed-point set $M^{S^1} = \emptyset$
vanishes. -/
theorem integralTopForm_torusSymplecticForm_pos :
    let hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) = 2 * 1 := by
      rw [Module.finrank_prod, finrank_euclideanSpace_fin]
    0 < integralTopForm (I := (𝓡 1).prod (𝓡 1)) (M := FreeCircleTorus)
      (isSymplectic_torusSymplecticForm.isNondegenerate.volumeOrientation hdim)
      torusSymplecticForm.1 := by
  intro hdim
  have hnd := isSymplectic_torusSymplecticForm.isNondegenerate
  have hvol : (torusSymplecticForm.volumeForm 1).1 = torusSymplecticForm.1 := by
    ext x v
    rw [SmoothTwoForm.volumeForm_apply, Nat.factorial_one, Nat.cast_one, inv_one, one_smul,
      ContinuousAlternatingMap.wedgePow_succ, ContinuousAlternatingMap.pairedWedge_apply_zero_left,
      ContinuousAlternatingMap.wedgePow_zero_apply]
    simp only [ContinuousLinearMap.mul_apply', one_mul]
    congr 1
  rw [← hvol]
  refine integralTopForm_pos (I := (𝓡 1).prod (𝓡 1)) (M := FreeCircleTorus) (k := 2 * 1)
    (hnd.volumeOrientation hdim)
    ((torusSymplecticForm.volumeForm 1).isSmoothForm.of_le bot_le)
    (isClosed_tsupport _).isCompact
    (fun x c hc ↦ le_of_lt ((hnd.orientation_eq_orientationAt_volumeOrientation_iff hdim c).mp hc))
    ?_
  let x₀ : FreeCircleTorus := (1, 1)
  obtain ⟨b, hb⟩ :=
    (hnd.symplecticFormAt x₀).exists_isDarbouxBasis_of_finrank_eq
      (n := 1) (hdim.trans (Nat.mul_comm 2 1))
  let c₀ := b.reindex (finProdFinEquiv.trans (finCongr (Nat.mul_comm 1 2)))
  refine ⟨x₀, c₀, ?_, ?_⟩
  · rw [hnd.orientation_eq_orientationAt_volumeOrientation_iff hdim c₀,
      hnd.volumeForm_apply_reindex hb]
    exact one_pos
  · rw [hnd.volumeForm_apply_reindex hb]
    exact one_pos

end FreeCircleTorusSharpness

end HamiltonianCircle

end

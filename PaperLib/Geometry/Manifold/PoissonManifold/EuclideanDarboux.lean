module

public import PaperLib.Geometry.Manifold.PoissonManifold.Flow

import TauCeti.Geometry.Manifold.MFDeriv.Curve

/-!
# Coordinate Bivector Brackets, Jacobi PDE, and Canonical Darboux Brackets on Euclidean Space

For a finite coordinate index type `ι : Type*` (`[Fintype ι]`), this module develops smooth
coordinate bivector brackets on `EuclideanSpace ℝ ι` and the canonical arbitrary-dimensional
Darboux Poisson bracket on `EuclideanSpace ℝ (ι ⊕ ι)`:

1. **Smooth coordinate bivector brackets**: `EuclideanSpace.coordinateBivectorBracket P` defines
   `{f, g} = ∑ i j, P i j * (∂_i f) * (∂_j g)` for a smooth matrix `P` of functions on
   `EuclideanSpace ℝ ι`. Without pre-assuming skew-symmetry, satisfying the Jacobi identity for all
   smooth functions forces skew-symmetry `P j i = -P i j`, and characterizes `IsPoissonBracket`
   via `IsCoordinatePoissonMatrix P` (`skew ∧ Jacobi PDE`). A `1`-dimensional constant witness
   `P₀₀ = 1` shows the Jacobi PDE alone is insufficient without skew-symmetry
   (`exists_not_isPoissonBracket_coordinateBivectorBracket_pde`).
2. **Canonical Darboux bracket in arbitrary finite dimension**: `EuclideanSpace.darbouxBracket ι`
   equips `EuclideanSpace ℝ (ι ⊕ ι)` with
   `{F, G} = ∑ k, (∂_{q_k} F ∂_{p_k} G - ∂_{q_k} G ∂_{p_k} F)`, establishing `{q_i, q_j} = 0`,
   `{p_i, p_j} = 0`, `{q_i, p_j} = δ_{ij}`, `{q_i, H} = ∂_{p_i} H`, `{p_i, H} = -∂_{q_i} H`,
   Hamilton's equations, observable time evolution `d/dt F(γ t) = {F, H}(γ t)`, energy
   conservation, Poisson's theorem for constants of motion, `characteristicDist = ⊤`, constant
   Poisson center, and equivalence with `EuclideanSpace.darbouxPoissonBracket` on `ℝ²`.

## Main declarations

- `EuclideanSpace.coordinateBivectorBracket`, `EuclideanSpace.coordinateBivectorBracket_def`,
  `EuclideanSpace.coordinateBivectorBracket_apply`, `EuclideanSpace.IsCoordinatePoissonMatrix`,
  `EuclideanSpace.skew_of_jacobi_coordinateBivectorBracket`,
  `EuclideanSpace.jacobi_coordinateBivectorBracket_iff`,
  `EuclideanSpace.isPoissonBracket_coordinateBivectorBracket_iff`,
  `EuclideanSpace.isPoissonBracket_coordinateBivectorBracket_iff_of_skew`,
  `EuclideanSpace.exists_not_isPoissonBracket_coordinateBivectorBracket_pde`.
- `EuclideanSpace.darbouxBracket`, `EuclideanSpace.darbouxBracket_def`,
  `EuclideanSpace.darbouxBracket_apply`, `EuclideanSpace.isPoissonBracket_darbouxBracket`,
  `EuclideanSpace.hamiltonianVectorField_neg_darbouxBracket`,
  `EuclideanSpace.hasDerivAt_hamiltonEquations_iff`,
  `EuclideanSpace.isMIntegralCurve_neg_darbouxBracket_iff_hamiltonEquations`,
  `EuclideanSpace.hasDerivAt_comp_of_hamiltonEquations`,
  `EuclideanSpace.apply_eq_of_hamiltonEquations`,
  `EuclideanSpace.characteristicDist_darbouxBracket`,
  `EuclideanSpace.poissonCenter_darbouxBracket`,
  `EuclideanSpace.darbouxEquivFinTwo`, `EuclideanSpace.isPoissonSmoothMap_darbouxEquivFinTwo`.
- `LinearMap.IsPoissonBracket.apply_bracket_right_eq_zero`.
-/

public section

open Bundle Filter Manifold TauCeti
open scoped ContDiff Manifold Topology

/-! ### Poisson's theorem on algebraic Poisson brackets -/

namespace LinearMap

section PoissonTheorem

variable {R P : Type*} [CommRing R] [CommRing P] [Algebra R P] {B : P →ₗ[R] P →ₗ[R] P}

/-- **Poisson's theorem**: if `f` and `g` Poisson-commute with `h`, then `B f g` also
Poisson-commutes with `h`. -/
theorem IsPoissonBracket.apply_bracket_right_eq_zero (hB : B.IsPoissonBracket) {f g h : P}
    (hf : B f h = 0) (hg : B g h = 0) : B (B f g) h = 0 := by
  have hjac := hB.jacobi f g h
  rw [hB.skew h f, hg, hf, neg_zero, map_zero, map_zero, zero_add, zero_add] at hjac
  rw [hB.skew (B f g) h, hjac, neg_zero]

end PoissonTheorem

end LinearMap

/-! ### Smooth coordinate bivector brackets and the Jacobi PDE on Euclidean space -/

namespace EuclideanSpace

section CoordinateBivector

/-- Coordinate directional derivation `∂_i` along `EuclideanSpace.basisFun ι ℝ i` on
`C^∞⟮𝓘(ℝ, EuclideanSpace ℝ ι), EuclideanSpace ℝ ι; ℝ⟯`. -/
private noncomputable def coordDeriv (ι : Type*) [Fintype ι] (i : ι) :
    Derivation ℝ C^∞⟮𝓘(ℝ, EuclideanSpace ℝ ι), EuclideanSpace ℝ ι; ℝ⟯
      C^∞⟮𝓘(ℝ, EuclideanSpace ℝ ι), EuclideanSpace ℝ ι; ℝ⟯ :=
  lineDerivation ℝ ((EuclideanSpace.basisFun ι ℝ).toBasis i)

private lemma coordDeriv_apply_apply {ι : Type*} [Fintype ι] (i : ι)
    (f : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ ι), EuclideanSpace ℝ ι; ℝ⟯) (x : EuclideanSpace ℝ ι) :
    coordDeriv ι i f x = fderiv ℝ f x (EuclideanSpace.basisFun ι ℝ i) := by
  rw [coordDeriv, lineDerivation_apply_apply, OrthonormalBasis.coe_toBasis]

private lemma coordDeriv_smoothCoord {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    coordDeriv ι i ((EuclideanSpace.basisFun ι ℝ).toBasis.smoothCoord j) =
      if j = i then 1 else 0 :=
  (EuclideanSpace.basisFun ι ℝ).toBasis.lineDerivation_smoothCoord i j

private lemma coordDeriv_comm {ι : Type*} [Fintype ι] (i j : ι)
    (f : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ ι), EuclideanSpace ℝ ι; ℝ⟯) :
    coordDeriv ι i (coordDeriv ι j f) = coordDeriv ι j (coordDeriv ι i f) :=
  LinearMap.congr_fun
    (commute_lineDerivation ((EuclideanSpace.basisFun ι ℝ).toBasis i)
      ((EuclideanSpace.basisFun ι ℝ).toBasis j)) f

variable {ι : Type*} [Fintype ι]

/-- Smooth coordinate bivector bracket `{f, g} = ∑ i, ∑ j, P i j * (∂_i f) * (∂_j g)` on
`EuclideanSpace ℝ ι` for a smooth matrix `P` of coefficient functions. -/
noncomputable def coordinateBivectorBracket
    (P : ι → ι → C^∞⟮𝓘(ℝ, EuclideanSpace ℝ ι), EuclideanSpace ℝ ι; ℝ⟯) :
    C^∞⟮𝓘(ℝ, EuclideanSpace ℝ ι), EuclideanSpace ℝ ι; ℝ⟯ →ₗ[ℝ]
      C^∞⟮𝓘(ℝ, EuclideanSpace ℝ ι), EuclideanSpace ℝ ι; ℝ⟯ →ₗ[ℝ]
        C^∞⟮𝓘(ℝ, EuclideanSpace ℝ ι), EuclideanSpace ℝ ι; ℝ⟯ where
  toFun f :=
    { toFun := fun g ↦ ∑ i : ι, ∑ j : ι,
        P i j * (lineDerivation ℝ ((EuclideanSpace.basisFun ι ℝ).toBasis i) f *
          lineDerivation ℝ ((EuclideanSpace.basisFun ι ℝ).toBasis j) g)
      map_add' := fun g₁ g₂ ↦ by
        simp only [map_add, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r g ↦ by
        simp only [Derivation.map_smul, RingHom.id_apply, mul_smul_comm, Finset.smul_sum] }
  map_add' f₁ f₂ := by
    ext g x
    simp only [map_add, add_mul, mul_add, Finset.sum_add_distrib, LinearMap.coe_mk,
      AddHom.coe_mk, LinearMap.add_apply, ContMDiffMap.coe_sum, Finset.sum_apply,
      ContMDiffMap.coe_add, Pi.add_apply]
  map_smul' r f := by
    ext g
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Derivation.map_smul,
      smul_mul_assoc, mul_smul_comm, Finset.smul_sum, RingHom.id_apply]

/-- Expansion of `coordinateBivectorBracket P f g` in terms of `lineDerivation`. -/
theorem coordinateBivectorBracket_def
    (P : ι → ι → C^∞⟮𝓘(ℝ, EuclideanSpace ℝ ι), EuclideanSpace ℝ ι; ℝ⟯)
    (f g : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ ι), EuclideanSpace ℝ ι; ℝ⟯) :
    coordinateBivectorBracket P f g = ∑ i : ι, ∑ j : ι,
      P i j * (lineDerivation ℝ ((EuclideanSpace.basisFun ι ℝ).toBasis i) f *
        lineDerivation ℝ ((EuclideanSpace.basisFun ι ℝ).toBasis j) g) := by
  rfl

private lemma coordinateBivectorBracket_eq_sum
    (P : ι → ι → C^∞⟮𝓘(ℝ, EuclideanSpace ℝ ι), EuclideanSpace ℝ ι; ℝ⟯)
    (f g : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ ι), EuclideanSpace ℝ ι; ℝ⟯) :
    coordinateBivectorBracket P f g =
      ∑ i : ι, ∑ j : ι, P i j * (coordDeriv ι i f * coordDeriv ι j g) :=
  rfl

/-- Pointwise evaluation formula for `coordinateBivectorBracket P f g x` via Fréchet derivatives. -/
@[simp, grind =] theorem coordinateBivectorBracket_apply
    (P : ι → ι → C^∞⟮𝓘(ℝ, EuclideanSpace ℝ ι), EuclideanSpace ℝ ι; ℝ⟯)
    (f g : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ ι), EuclideanSpace ℝ ι; ℝ⟯)
    (x : EuclideanSpace ℝ ι) :
    coordinateBivectorBracket P f g x = ∑ i : ι, ∑ j : ι,
      P i j x * fderiv ℝ f x (EuclideanSpace.basisFun ι ℝ i) *
        fderiv ℝ g x (EuclideanSpace.basisFun ι ℝ j) := by
  rw [coordinateBivectorBracket_eq_sum]
  simp only [ContMDiffMap.coe_sum, Finset.sum_apply, ContMDiffMap.coe_mul, Pi.mul_apply,
    coordDeriv_apply_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Evaluating `coordinateBivectorBracket P` on smooth coordinate functions recovers `P i j`. -/
@[simp] theorem coordinateBivectorBracket_smoothCoord
    (P : ι → ι → C^∞⟮𝓘(ℝ, EuclideanSpace ℝ ι), EuclideanSpace ℝ ι; ℝ⟯) (i j : ι) :
    coordinateBivectorBracket P ((EuclideanSpace.basisFun ι ℝ).toBasis.smoothCoord i)
      ((EuclideanSpace.basisFun ι ℝ).toBasis.smoothCoord j) = P i j := by
  classical
  rw [coordinateBivectorBracket_eq_sum]
  simp [coordDeriv_smoothCoord]

private lemma coordinateBivectorBracket_smoothCoord_right
    (P : ι → ι → C^∞⟮𝓘(ℝ, EuclideanSpace ℝ ι), EuclideanSpace ℝ ι; ℝ⟯)
    (F : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ ι), EuclideanSpace ℝ ι; ℝ⟯) (k : ι) :
    coordinateBivectorBracket P F ((EuclideanSpace.basisFun ι ℝ).toBasis.smoothCoord k) =
      ∑ l : ι, P l k * coordDeriv ι l F := by
  classical
  rw [coordinateBivectorBracket_eq_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp [coordDeriv_smoothCoord]

private lemma coordinateBivectorBracket_smoothCoord_left
    (P : ι → ι → C^∞⟮𝓘(ℝ, EuclideanSpace ℝ ι), EuclideanSpace ℝ ι; ℝ⟯)
    (k : ι) (F : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ ι), EuclideanSpace ℝ ι; ℝ⟯) :
    coordinateBivectorBracket P ((EuclideanSpace.basisFun ι ℝ).toBasis.smoothCoord k) F =
      ∑ l : ι, P k l * coordDeriv ι l F := by
  classical
  rw [coordinateBivectorBracket_eq_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp [coordDeriv_smoothCoord]

/-- Right Leibniz rule for `coordinateBivectorBracket P` (holds for any smooth `P`). -/
theorem coordinateBivectorBracket_leibniz_right
    (P : ι → ι → C^∞⟮𝓘(ℝ, EuclideanSpace ℝ ι), EuclideanSpace ℝ ι; ℝ⟯)
    (f g h : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ ι), EuclideanSpace ℝ ι; ℝ⟯) :
    coordinateBivectorBracket P f (g * h) =
      coordinateBivectorBracket P f g * h + g * coordinateBivectorBracket P f h := by
  rw [coordinateBivectorBracket_eq_sum, coordinateBivectorBracket_eq_sum,
    coordinateBivectorBracket_eq_sum]
  simp only [Derivation.leibniz, smul_eq_mul, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Left Leibniz rule for `coordinateBivectorBracket P` (holds for any smooth `P`). -/
theorem coordinateBivectorBracket_leibniz_left
    (P : ι → ι → C^∞⟮𝓘(ℝ, EuclideanSpace ℝ ι), EuclideanSpace ℝ ι; ℝ⟯)
    (f g h : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ ι), EuclideanSpace ℝ ι; ℝ⟯) :
    coordinateBivectorBracket P (f * g) h =
      f * coordinateBivectorBracket P g h + coordinateBivectorBracket P f h * g := by
  rw [coordinateBivectorBracket_eq_sum, coordinateBivectorBracket_eq_sum,
    coordinateBivectorBracket_eq_sum]
  simp only [Derivation.leibniz, smul_eq_mul, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- `coordinateBivectorBracket P` is alternating iff `P` is skew-symmetric (`P j i = -P i j`). -/
theorem isAlternating_coordinateBivectorBracket_iff
    (P : ι → ι → C^∞⟮𝓘(ℝ, EuclideanSpace ℝ ι), EuclideanSpace ℝ ι; ℝ⟯) :
    (∀ f : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ ι), EuclideanSpace ℝ ι; ℝ⟯,
        coordinateBivectorBracket P f f = 0) ↔
      ∀ i j : ι, P j i = -P i j := by
  classical
  let b := (EuclideanSpace.basisFun ι ℝ).toBasis
  constructor
  · intro halt i j
    have hdiag (k : ι) : P k k = 0 := by
      have hk := halt (b.smoothCoord k)
      rwa [coordinateBivectorBracket_smoothCoord] at hk
    have hsum := halt (b.smoothCoord i + b.smoothCoord j)
    dsimp only [b] at hsum
    simp only [map_add, LinearMap.add_apply, coordinateBivectorBracket_smoothCoord,
      hdiag, zero_add, add_zero] at hsum
    exact eq_neg_of_add_eq_zero_left hsum
  · intro hskew f
    rw [coordinateBivectorBracket_eq_sum]
    have h2 : ∑ i : ι, ∑ j : ι, P i j * (coordDeriv ι i f * coordDeriv ι j f) =
        -(∑ i : ι, ∑ j : ι, P i j * (coordDeriv ι i f * coordDeriv ι j f)) := by
      conv_lhs => rw [Finset.sum_comm]
      simp_rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hskew j i]
      ring
    ext x
    have hx := congrArg (· x) h2
    simp only [ContMDiffMap.coe_neg, Pi.neg_apply, ContMDiffMap.coe_zero, Pi.zero_apply] at hx ⊢
    linarith

/-- Skew-symmetry plus the first-order Schouten–Jacobi PDE on a smooth bivector matrix `P` on
`EuclideanSpace ℝ ι`. -/
def IsCoordinatePoissonMatrix
    (P : ι → ι → C^∞⟮𝓘(ℝ, EuclideanSpace ℝ ι), EuclideanSpace ℝ ι; ℝ⟯) : Prop :=
  (∀ i j : ι, P j i = -P i j) ∧
    ∀ (i j k : ι) (x : EuclideanSpace ℝ ι),
      ∑ l : ι, (P l k x * fderiv ℝ (P i j) x (EuclideanSpace.basisFun ι ℝ l) +
        P l i x * fderiv ℝ (P j k) x (EuclideanSpace.basisFun ι ℝ l) +
        P l j x * fderiv ℝ (P k i) x (EuclideanSpace.basisFun ι ℝ l)) = 0

/-- Definitional unfolding of `IsCoordinatePoissonMatrix`. -/
theorem isCoordinatePoissonMatrix_def
    (P : ι → ι → C^∞⟮𝓘(ℝ, EuclideanSpace ℝ ι), EuclideanSpace ℝ ι; ℝ⟯) :
    IsCoordinatePoissonMatrix P =
      ((∀ i j : ι, P j i = -P i j) ∧
        ∀ (i j k : ι) (x : EuclideanSpace ℝ ι),
          ∑ l : ι, (P l k x * fderiv ℝ (P i j) x (EuclideanSpace.basisFun ι ℝ l) +
            P l i x * fderiv ℝ (P j k) x (EuclideanSpace.basisFun ι ℝ l) +
            P l j x * fderiv ℝ (P k i) x (EuclideanSpace.basisFun ι ℝ l)) = 0) := by
  rfl

/-- Characterization of `IsCoordinatePoissonMatrix`. -/
@[simp, grind =] theorem isCoordinatePoissonMatrix_iff
    (P : ι → ι → C^∞⟮𝓘(ℝ, EuclideanSpace ℝ ι), EuclideanSpace ℝ ι; ℝ⟯) :
    IsCoordinatePoissonMatrix P ↔
      (∀ i j : ι, P j i = -P i j) ∧
        ∀ (i j k : ι) (x : EuclideanSpace ℝ ι),
          ∑ l : ι, (P l k x * fderiv ℝ (P i j) x (EuclideanSpace.basisFun ι ℝ l) +
            P l i x * fderiv ℝ (P j k) x (EuclideanSpace.basisFun ι ℝ l) +
            P l j x * fderiv ℝ (P k i) x (EuclideanSpace.basisFun ι ℝ l)) = 0 :=
  Iff.rfl

private theorem isCoordinatePoissonMatrix_iff_coordDeriv
    (P : ι → ι → C^∞⟮𝓘(ℝ, EuclideanSpace ℝ ι), EuclideanSpace ℝ ι; ℝ⟯) :
    IsCoordinatePoissonMatrix P ↔
      (∀ i j : ι, P j i = -P i j) ∧
        ∀ i j k : ι, ∑ l : ι,
          (P l k * coordDeriv ι l (P i j) + P l i * coordDeriv ι l (P j k) +
            P l j * coordDeriv ι l (P k i)) = 0 := by
  rw [isCoordinatePoissonMatrix_iff]
  refine and_congr_right fun _ ↦ ?_
  simp only [ContMDiffMap.ext_iff, ContMDiffMap.coe_sum, Finset.sum_apply, ContMDiffMap.coe_add,
    ContMDiffMap.coe_mul, Pi.add_apply, Pi.mul_apply, ContMDiffMap.coe_zero, Pi.zero_apply,
    coordDeriv_apply_apply]

/-- **Jacobi implies skew-symmetry**: if `coordinateBivectorBracket P` satisfies the Jacobi identity
for all smooth functions on `EuclideanSpace ℝ ι`, then `P` is automatically skew-symmetric. -/
theorem skew_of_jacobi_coordinateBivectorBracket
    (P : ι → ι → C^∞⟮𝓘(ℝ, EuclideanSpace ℝ ι), EuclideanSpace ℝ ι; ℝ⟯)
    (hjac : ∀ f g h : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ ι), EuclideanSpace ℝ ι; ℝ⟯,
      coordinateBivectorBracket P (coordinateBivectorBracket P f g) h +
        coordinateBivectorBracket P (coordinateBivectorBracket P g h) f +
        coordinateBivectorBracket P (coordinateBivectorBracket P h f) g = 0) :
    ∀ i j : ι, P j i = -P i j := by
  classical
  let b := (EuclideanSpace.basisFun ι ℝ).toBasis
  have hu_deriv (x₀ : EuclideanSpace ℝ ι) (a l : ι) :
      coordDeriv ι l (b.smoothCoord a - algebraMap ℝ _ (x₀ a)) =
        if a = l then 1 else 0 := by
    rw [map_sub, Derivation.map_algebraMap, sub_zero, coordDeriv_smoothCoord]
  have hu_at (x₀ : EuclideanSpace ℝ ι) (a : ι) :
      (b.smoothCoord a - algebraMap ℝ _ (x₀ a)) x₀ = 0 := by
    change b.smoothCoord a x₀ - x₀ a = 0
    rw [b.smoothCoord_apply, b.coord_apply]
    simp [b]
  have hite_one_zero (x₀ : EuclideanSpace ℝ ι) (p : Prop) [Decidable p] :
      (if p then (1 : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ ι), EuclideanSpace ℝ ι; ℝ⟯) else 0) x₀ =
        if p then 1 else 0 := by
    split_ifs <;> rfl
  have hdiag (a : ι) (x₀ : EuclideanSpace ℝ ι) : P a a x₀ = 0 := by
    let u := b.smoothCoord a - algebraMap ℝ _ (x₀ a)
    have hduu : ∀ i : ι, coordDeriv ι i (u * u) = if a = i then (2 : ℝ) • u else 0 := fun i ↦ by
      rw [Derivation.leibniz, hu_deriv x₀ a i]
      split_ifs
      · simp [two_smul]
      · simp
    have hbr (k : ι) :
        coordinateBivectorBracket P (u * u) (b.smoothCoord k) = ((2 : ℝ) • P a k) * u := by
      rw [coordinateBivectorBracket_smoothCoord_right]
      simp_rw [hduu]
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        mul_smul_comm, smul_mul_assoc]
    have hbr' (k : ι) :
        coordinateBivectorBracket P (b.smoothCoord k) (u * u) = ((2 : ℝ) • P k a) * u := by
      rw [coordinateBivectorBracket_smoothCoord_left]
      simp_rw [hduu]
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        mul_smul_comm, smul_mul_assoc]
    have hj := congrArg (· x₀) (hjac (u * u) (b.smoothCoord a) (b.smoothCoord a))
    rw [ContMDiffMap.coe_add, ContMDiffMap.coe_add, Pi.add_apply, Pi.add_apply, hbr a, hbr' a]
      at hj
    have hd2 (l : ι) : (coordDeriv ι l (((2 : ℝ) • P a a) * u)) x₀ =
        if a = l then 2 * P a a x₀ else 0 := by
      rw [Derivation.leibniz, hu_deriv x₀ a l]
      have hu0 : u x₀ = 0 := hu_at x₀ a
      simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_mul, ContMDiffMap.coe_smul,
        Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, hu0, hite_one_zero]
      split_ifs <;> simp
    have hsq : coordinateBivectorBracket P (((2 : ℝ) • P a a) * u) (b.smoothCoord a) x₀ =
        2 * P a a x₀ * P a a x₀ := by
      rw [congrArg (· x₀) (coordinateBivectorBracket_smoothCoord_right P _ a)]
      simp only [ContMDiffMap.coe_sum, Finset.sum_apply, ContMDiffMap.coe_mul, Pi.mul_apply, hd2,
        mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      ring
    have hmid : coordinateBivectorBracket P
        (coordinateBivectorBracket P (b.smoothCoord a) (b.smoothCoord a)) (u * u) x₀ = 0 := by
      have hu0 : u x₀ = 0 := hu_at x₀ a
      have hd0 : ∀ j : ι, (coordDeriv ι j (u * u)) x₀ = 0 := fun j ↦ by
        rw [Derivation.leibniz]
        simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_mul, Pi.add_apply, Pi.mul_apply,
          smul_eq_mul, hu0, zero_mul, add_zero]
      rw [coordinateBivectorBracket_eq_sum]
      simp only [ContMDiffMap.coe_sum, Finset.sum_apply, ContMDiffMap.coe_mul, Pi.mul_apply, hd0,
        mul_zero, Finset.sum_const_zero]
    rw [hsq, hmid] at hj
    have h4 : (P a a x₀) ^ 2 = 0 := by
      simp only [ContMDiffMap.coe_zero, Pi.zero_apply] at hj; linarith
    exact sq_eq_zero_iff.mp h4
  have hprod : ∀ (a c : ι) (x₀ : EuclideanSpace ℝ ι),
      P c a x₀ * (P c a x₀ + P a c x₀) = 0 := fun a c x₀ ↦ by
    let ua := b.smoothCoord a - algebraMap ℝ _ (x₀ a)
    let uc := b.smoothCoord c - algebraMap ℝ _ (x₀ c)
    have hua0 : ua x₀ = 0 := hu_at x₀ a
    have huc0 : uc x₀ = 0 := hu_at x₀ c
    have hd_uac (j : ι) : coordDeriv ι j (ua * uc) =
        (if a = j then uc else 0) + (if c = j then ua else 0) := by
      rw [Derivation.leibniz, hu_deriv x₀ a j, hu_deriv x₀ c j]
      split_ifs <;> simp [smul_eq_mul, add_comm]
    have h1 : coordinateBivectorBracket P (b.smoothCoord c) (ua * uc) =
        P c a * uc + P c c * ua := by
      rw [coordinateBivectorBracket_smoothCoord_left]
      simp_rw [hd_uac]
      simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
    have h2 : coordinateBivectorBracket P (ua * uc) (b.smoothCoord a) =
        P a a * uc + P c a * ua := by
      rw [coordinateBivectorBracket_smoothCoord_right]
      simp_rw [hd_uac]
      simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
    have hj := congrArg (· x₀) (hjac (b.smoothCoord c) (ua * uc) (b.smoothCoord a))
    rw [ContMDiffMap.coe_add, ContMDiffMap.coe_add, Pi.add_apply, Pi.add_apply, h1, h2] at hj
    have hd_t1 (l : ι) : (coordDeriv ι l (P c a * uc + P c c * ua)) x₀ =
        (if c = l then P c a x₀ else 0) + (if a = l then P c c x₀ else 0) := by
      rw [map_add, Derivation.leibniz, Derivation.leibniz, hu_deriv x₀ c l, hu_deriv x₀ a l]
      simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_mul, Pi.add_apply, smul_eq_mul,
        Pi.mul_apply, hua0, huc0, hite_one_zero]
      split_ifs <;> simp
    have ht1 : coordinateBivectorBracket P (P c a * uc + P c c * ua) (b.smoothCoord a) x₀ =
        P c a x₀ * P c a x₀ := by
      rw [congrArg (· x₀) (coordinateBivectorBracket_smoothCoord_right P _ a)]
      simp only [ContMDiffMap.coe_sum, Finset.sum_apply, ContMDiffMap.coe_mul, Pi.mul_apply,
        hd_t1, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, hdiag a x₀]
      ring
    have hd_t2 (l : ι) : (coordDeriv ι l (P a a * uc + P c a * ua)) x₀ =
        (if c = l then P a a x₀ else 0) + (if a = l then P c a x₀ else 0) := by
      rw [map_add, Derivation.leibniz, Derivation.leibniz, hu_deriv x₀ c l, hu_deriv x₀ a l]
      simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_mul, Pi.add_apply, smul_eq_mul,
        Pi.mul_apply, hua0, huc0, hite_one_zero]
      split_ifs <;> simp
    have ht2 : coordinateBivectorBracket P (P a a * uc + P c a * ua) (b.smoothCoord c) x₀ =
        P c a x₀ * P a c x₀ := by
      rw [congrArg (· x₀) (coordinateBivectorBracket_smoothCoord_right P _ c)]
      simp only [ContMDiffMap.coe_sum, Finset.sum_apply, ContMDiffMap.coe_mul, Pi.mul_apply,
        hd_t2, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, hdiag a x₀, mul_zero, zero_add]
      ring
    have ht3 : coordinateBivectorBracket P
        (coordinateBivectorBracket P (b.smoothCoord a) (b.smoothCoord c)) (ua * uc) x₀ = 0 := by
      have hd0 : ∀ l : ι, (coordDeriv ι l (ua * uc)) x₀ = 0 := fun l ↦ by
        rw [Derivation.leibniz]
        simp [hua0, huc0]
      rw [coordinateBivectorBracket_eq_sum]
      simp only [ContMDiffMap.coe_sum, Finset.sum_apply, ContMDiffMap.coe_mul, Pi.mul_apply, hd0,
        mul_zero, Finset.sum_const_zero]
    rw [ht1, ht2, ht3, add_zero] at hj
    simp only [ContMDiffMap.coe_zero, Pi.zero_apply] at hj
    linarith
  intro i j
  ext x₀
  have h1 := hprod i j x₀
  have h2 := hprod j i x₀
  have hsq : (P i j x₀ + P j i x₀) ^ 2 = 0 := by nlinarith
  have hsum : P i j x₀ + P j i x₀ = 0 := sq_eq_zero_iff.mp hsq
  simp only [ContMDiffMap.coe_neg, Pi.neg_apply]
  linarith

private lemma sum_cycle3_left {α M : Type*} [Fintype α] [AddCommMonoid M] (f : α → α → α → M) :
    ∑ i : α, ∑ j : α, ∑ k : α, f i j k = ∑ i : α, ∑ j : α, ∑ k : α, f k i j := by
  calc ∑ i : α, ∑ j : α, ∑ k : α, f i j k
      = ∑ j : α, ∑ i : α, ∑ k : α, f i j k := Finset.sum_comm
    _ = ∑ j : α, ∑ k : α, ∑ i : α, f i j k := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private lemma sum_cycle3 {α M : Type*} [Fintype α] [AddCommMonoid M] (f : α → α → α → M) :
    ∑ i : α, ∑ j : α, ∑ k : α, f i j k = ∑ i : α, ∑ j : α, ∑ k : α, f j k i :=
  (sum_cycle3_left f).trans (sum_cycle3_left fun i j k ↦ f k i j)

private lemma sum_move4 {α M : Type*} [Fintype α] [AddCommMonoid M] (F : α → α → α → α → M) :
    ∑ l : α, ∑ k : α, ∑ i : α, ∑ j : α, F l k i j =
      ∑ l : α, ∑ k : α, ∑ i : α, ∑ j : α, F i j k l := by
  have m1 (x y : α) : ∑ i : α, ∑ j : α, F x y i j = ∑ j : α, ∑ i : α, F x y i j :=
    Finset.sum_comm
  have m2 (x : α) : ∑ k : α, ∑ j : α, ∑ i : α, F x k i j =
      ∑ j : α, ∑ k : α, ∑ i : α, F x k i j :=
    Finset.sum_comm
  simp_rw [m1, m2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have m3 (x : α) : ∑ k : α, ∑ i : α, F x k i j = ∑ i : α, ∑ k : α, F x k i j :=
    Finset.sum_comm
  simp_rw [m3]
  exact Finset.sum_comm

private lemma coordinateBivectorBracket_nested
    (P : ι → ι → C^∞⟮𝓘(ℝ, EuclideanSpace ℝ ι), EuclideanSpace ℝ ι; ℝ⟯)
    (f g h : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ ι), EuclideanSpace ℝ ι; ℝ⟯) :
    coordinateBivectorBracket P (coordinateBivectorBracket P f g) h =
      (∑ i : ι, ∑ j : ι, ∑ k : ι,
        (∑ l : ι, P l k * coordDeriv ι l (P i j)) *
          (coordDeriv ι i f * coordDeriv ι j g * coordDeriv ι k h)) +
      (∑ l : ι, ∑ k : ι, ∑ i : ι, ∑ j : ι,
        P l k * P i j * (coordDeriv ι l (coordDeriv ι i f) *
          coordDeriv ι j g * coordDeriv ι k h)) +
      (∑ l : ι, ∑ k : ι, ∑ i : ι, ∑ j : ι,
        P l k * P i j * (coordDeriv ι i f *
          coordDeriv ι l (coordDeriv ι j g) * coordDeriv ι k h)) := by
  rw [coordinateBivectorBracket_eq_sum, coordinateBivectorBracket_eq_sum]
  have hterm (l k i j : ι) :
      P l k * (coordDeriv ι l (P i j * (coordDeriv ι i f * coordDeriv ι j g)) *
          coordDeriv ι k h) =
        P l k * coordDeriv ι l (P i j) * (coordDeriv ι i f * coordDeriv ι j g * coordDeriv ι k h) +
        P l k * P i j * (coordDeriv ι l (coordDeriv ι i f) * coordDeriv ι j g * coordDeriv ι k h) +
        P l k * P i j *
          (coordDeriv ι i f * coordDeriv ι l (coordDeriv ι j g) * coordDeriv ι k h) := by
    simp only [Derivation.leibniz, smul_eq_mul]
    ring
  simp only [map_sum, Finset.sum_mul, Finset.mul_sum, hterm, Finset.sum_add_distrib]
  congr 2
  rw [sum_move4, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]

/-- **Jacobi PDE characterization**: `coordinateBivectorBracket P` satisfies the Jacobi identity iff
`P` is skew-symmetric and satisfies the first-order Schouten–Jacobi PDE
(`IsCoordinatePoissonMatrix P`). -/
theorem jacobi_coordinateBivectorBracket_iff
    (P : ι → ι → C^∞⟮𝓘(ℝ, EuclideanSpace ℝ ι), EuclideanSpace ℝ ι; ℝ⟯) :
    (∀ f g h : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ ι), EuclideanSpace ℝ ι; ℝ⟯,
        coordinateBivectorBracket P (coordinateBivectorBracket P f g) h +
          coordinateBivectorBracket P (coordinateBivectorBracket P g h) f +
          coordinateBivectorBracket P (coordinateBivectorBracket P h f) g = 0) ↔
      IsCoordinatePoissonMatrix P := by
  let b := (EuclideanSpace.basisFun ι ℝ).toBasis
  constructor
  · intro hjac
    have hskew := skew_of_jacobi_coordinateBivectorBracket P hjac
    refine (isCoordinatePoissonMatrix_iff_coordDeriv P).mpr ⟨hskew, fun i j k ↦ ?_⟩
    have hijk := hjac (b.smoothCoord i) (b.smoothCoord j) (b.smoothCoord k)
    dsimp only [b] at hijk
    simp only [coordinateBivectorBracket_smoothCoord] at hijk
    classical
    rw [coordinateBivectorBracket_smoothCoord_right P _ k,
      coordinateBivectorBracket_smoothCoord_right P _ i,
      coordinateBivectorBracket_smoothCoord_right P _ j,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib] at hijk
    simpa only [add_assoc] using hijk
  · intro hmat f g h
    obtain ⟨hskew, hpde⟩ := (isCoordinatePoissonMatrix_iff_coordDeriv P).mp hmat
    have hpair (A B C : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ ι), EuclideanSpace ℝ ι; ℝ⟯) :
        (∑ l : ι, ∑ k : ι, ∑ i : ι, ∑ j : ι,
          P l k * P i j * (coordDeriv ι l (coordDeriv ι i A) *
            coordDeriv ι j B * coordDeriv ι k C)) +
        (∑ l : ι, ∑ k : ι, ∑ i : ι, ∑ j : ι,
          P l k * P i j * (coordDeriv ι i C *
            coordDeriv ι l (coordDeriv ι j A) * coordDeriv ι k B)) = 0 := by
      have hreidx : (∑ l : ι, ∑ k : ι, ∑ i : ι, ∑ j : ι,
          P l k * P i j * (coordDeriv ι i C *
            coordDeriv ι l (coordDeriv ι j A) * coordDeriv ι k B)) =
          ∑ l : ι, ∑ k : ι, ∑ i : ι, ∑ j : ι,
            P i j * P k l * (coordDeriv ι l (coordDeriv ι i A) *
              coordDeriv ι j B * coordDeriv ι k C) := by
        rw [sum_move4]
        refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [coordDeriv_comm i l A]
        ring
      rw [hreidx, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [hskew l k]
      ring
    have hpdeSum :
        (∑ i : ι, ∑ j : ι, ∑ k : ι,
          (∑ l : ι, P l k * coordDeriv ι l (P i j)) *
            (coordDeriv ι i f * coordDeriv ι j g * coordDeriv ι k h)) +
        (∑ i : ι, ∑ j : ι, ∑ k : ι,
          (∑ l : ι, P l k * coordDeriv ι l (P i j)) *
            (coordDeriv ι i g * coordDeriv ι j h * coordDeriv ι k f)) +
        (∑ i : ι, ∑ j : ι, ∑ k : ι,
          (∑ l : ι, P l k * coordDeriv ι l (P i j)) *
            (coordDeriv ι i h * coordDeriv ι j f * coordDeriv ι k g)) = 0 := by
      have hr2 : (∑ i : ι, ∑ j : ι, ∑ k : ι,
          (∑ l : ι, P l k * coordDeriv ι l (P i j)) *
            (coordDeriv ι i g * coordDeriv ι j h * coordDeriv ι k f)) =
          ∑ i : ι, ∑ j : ι, ∑ k : ι,
            (∑ l : ι, P l i * coordDeriv ι l (P j k)) *
              (coordDeriv ι i f * coordDeriv ι j g * coordDeriv ι k h) := by
        rw [sum_cycle3]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
          Finset.sum_congr rfl fun k _ ↦ by ring
      have hr3 : (∑ i : ι, ∑ j : ι, ∑ k : ι,
          (∑ l : ι, P l k * coordDeriv ι l (P i j)) *
            (coordDeriv ι i h * coordDeriv ι j f * coordDeriv ι k g)) =
          ∑ i : ι, ∑ j : ι, ∑ k : ι,
            (∑ l : ι, P l j * coordDeriv ι l (P k i)) *
              (coordDeriv ι i f * coordDeriv ι j g * coordDeriv ι k h) := by
        rw [sum_cycle3_left]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
          Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hr2, hr3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hc : (∑ l : ι, P l k * coordDeriv ι l (P i j)) +
          (∑ l : ι, P l i * coordDeriv ι l (P j k)) +
          (∑ l : ι, P l j * coordDeriv ι l (P k i)) = 0 := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact hpde i j k
      calc
        (∑ l : ι, P l k * coordDeriv ι l (P i j)) *
            (coordDeriv ι i f * coordDeriv ι j g * coordDeriv ι k h) +
          (∑ l : ι, P l i * coordDeriv ι l (P j k)) *
            (coordDeriv ι i f * coordDeriv ι j g * coordDeriv ι k h) +
          (∑ l : ι, P l j * coordDeriv ι l (P k i)) *
            (coordDeriv ι i f * coordDeriv ι j g * coordDeriv ι k h)
            = ((∑ l : ι, P l k * coordDeriv ι l (P i j)) +
                (∑ l : ι, P l i * coordDeriv ι l (P j k)) +
                (∑ l : ι, P l j * coordDeriv ι l (P k i))) *
                (coordDeriv ι i f * coordDeriv ι j g * coordDeriv ι k h) := by ring
        _ = 0 := by rw [hc, zero_mul]
    rw [coordinateBivectorBracket_nested, coordinateBivectorBracket_nested,
      coordinateBivectorBracket_nested]
    have hA1 := hpair f g h
    have hA2 := hpair g h f
    have hA3 := hpair h f g
    abel_nf at hA1 hA2 hA3 hpdeSum ⊢
    linear_combination hpdeSum + hA1 + hA2 + hA3

/-- `coordinateBivectorBracket P` defines a Poisson bracket on
`C^∞⟮𝓘(ℝ, EuclideanSpace ℝ ι), EuclideanSpace ℝ ι; ℝ⟯` iff `P` satisfies
`IsCoordinatePoissonMatrix P`. -/
theorem isPoissonBracket_coordinateBivectorBracket_iff
    (P : ι → ι → C^∞⟮𝓘(ℝ, EuclideanSpace ℝ ι), EuclideanSpace ℝ ι; ℝ⟯) :
    (coordinateBivectorBracket P).IsPoissonBracket ↔ IsCoordinatePoissonMatrix P := by
  rw [LinearMap.isPoissonBracket_iff]
  have jac_iff {B : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ ι), EuclideanSpace ℝ ι; ℝ⟯ →ₗ[ℝ]
      C^∞⟮𝓘(ℝ, EuclideanSpace ℝ ι), EuclideanSpace ℝ ι; ℝ⟯ →ₗ[ℝ]
        C^∞⟮𝓘(ℝ, EuclideanSpace ℝ ι), EuclideanSpace ℝ ι; ℝ⟯}
      (halt : ∀ f, B f f = 0) :
      (∀ f g h, B f (B g h) + B g (B h f) + B h (B f g) = 0) ↔
        ∀ f g h, B (B f g) h + B (B g h) f + B (B h f) g = 0 := by
    have hskew (f g : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ ι), EuclideanSpace ℝ ι; ℝ⟯) : B g f = -B f g := by
      have hs := halt (f + g)
      simp only [map_add, LinearMap.add_apply, halt, zero_add, add_zero] at hs
      exact eq_neg_of_add_eq_zero_left hs
    constructor <;> intro h f g h'
    · have := h f g h'
      rw [hskew (B g h') f, hskew (B h' f) g, hskew (B f g) h'] at this
      linear_combination -this
    · have := h f g h'
      rw [hskew f (B g h'), hskew g (B h' f), hskew h' (B f g)] at this
      linear_combination -this
  constructor
  · rintro ⟨halt, hjac, _⟩
    exact (jacobi_coordinateBivectorBracket_iff P).mp ((jac_iff halt).mp hjac)
  · intro hmat
    have halt := (isAlternating_coordinateBivectorBracket_iff P).mpr hmat.1
    exact ⟨halt, (jac_iff halt).mpr ((jacobi_coordinateBivectorBracket_iff P).mpr hmat),
      coordinateBivectorBracket_leibniz_right P⟩

/-- Under skew-symmetry `P j i = -P i j`, `coordinateBivectorBracket P` defines a Poisson bracket
iff `P` satisfies the first-order Jacobi PDE. -/
theorem isPoissonBracket_coordinateBivectorBracket_iff_of_skew
    {P : ι → ι → C^∞⟮𝓘(ℝ, EuclideanSpace ℝ ι), EuclideanSpace ℝ ι; ℝ⟯}
    (hskew : ∀ i j : ι, P j i = -P i j) :
    (coordinateBivectorBracket P).IsPoissonBracket ↔
      ∀ (i j k : ι) (x : EuclideanSpace ℝ ι),
        ∑ l : ι, (P l k x * fderiv ℝ (P i j) x (EuclideanSpace.basisFun ι ℝ l) +
          P l i x * fderiv ℝ (P j k) x (EuclideanSpace.basisFun ι ℝ l) +
          P l j x * fderiv ℝ (P k i) x (EuclideanSpace.basisFun ι ℝ l)) = 0 := by
  rw [isPoissonBracket_coordinateBivectorBracket_iff, isCoordinatePoissonMatrix_iff]
  exact ⟨fun h ↦ h.2, fun hpde ↦ ⟨hskew, hpde⟩⟩

/-- **Sharpness of skew-symmetry in the coordinate Jacobi PDE**: on `EuclideanSpace ℝ (Fin 1)`,
the constant matrix `P₀₀ ≡ 1` satisfies the Jacobi PDE identically yet violates the Jacobi
identity (`{{x², x}, x} + {{x, x}, x²} + {{x, x²}, x} = 4 ≠ 0`) and fails alternating symmetry. -/
theorem exists_not_isPoissonBracket_coordinateBivectorBracket_pde :
    ∃ P : Fin 1 → Fin 1 → C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 1)), EuclideanSpace ℝ (Fin 1); ℝ⟯,
      (∀ (i j k : Fin 1) (x : EuclideanSpace ℝ (Fin 1)),
        ∑ l : Fin 1, (P l k x * fderiv ℝ (P i j) x (EuclideanSpace.basisFun (Fin 1) ℝ l) +
          P l i x * fderiv ℝ (P j k) x (EuclideanSpace.basisFun (Fin 1) ℝ l) +
          P l j x * fderiv ℝ (P k i) x (EuclideanSpace.basisFun (Fin 1) ℝ l)) = 0) ∧
      ¬ (∀ f g h, coordinateBivectorBracket P (coordinateBivectorBracket P f g) h +
          coordinateBivectorBracket P (coordinateBivectorBracket P g h) f +
          coordinateBivectorBracket P (coordinateBivectorBracket P h f) g = 0) ∧
      ¬ (coordinateBivectorBracket P).IsPoissonBracket := by
  let P : Fin 1 → Fin 1 → C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 1)), EuclideanSpace ℝ (Fin 1); ℝ⟯ :=
    fun _ _ ↦ 1
  refine ⟨P, fun i j k x ↦ ?_, fun hjac ↦ ?_, fun hB ↦ ?_⟩
  · have hc : ⇑(1 : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 1)), EuclideanSpace ℝ (Fin 1); ℝ⟯) =
        fun _ ↦ (1 : ℝ) := rfl
    simp [P, hc]
  · have hskew := skew_of_jacobi_coordinateBivectorBracket P hjac 0 0
    have h1 := congrArg (· (0 : EuclideanSpace ℝ (Fin 1))) hskew
    simp [P] at h1
    linarith
  · have hskew := (isPoissonBracket_coordinateBivectorBracket_iff P).mp hB |>.1 0 0
    have h1 := congrArg (· (0 : EuclideanSpace ℝ (Fin 1))) hskew
    simp [P] at h1
    linarith

end CoordinateBivector

/-! ### Canonical Darboux Poisson bracket in arbitrary finite dimension -/

section CanonicalDarboux

variable (ι : Type*) [Fintype ι]

/-- Canonical Darboux Poisson bracket on `EuclideanSpace ℝ (ι ⊕ ι)`, where `Sum.inl k`
indexes position `q_k` and `Sum.inr k` indexes momentum `p_k`:
`{F, G} = ∑ k, (∂_{q_k} F * ∂_{p_k} G - ∂_{q_k} G * ∂_{p_k} F)`. -/
noncomputable def darbouxBracket :
    C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (ι ⊕ ι)), EuclideanSpace ℝ (ι ⊕ ι); ℝ⟯ →ₗ[ℝ]
      C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (ι ⊕ ι)), EuclideanSpace ℝ (ι ⊕ ι); ℝ⟯ →ₗ[ℝ]
        C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (ι ⊕ ι)), EuclideanSpace ℝ (ι ⊕ ι); ℝ⟯ :=
  ∑ k : ι,
    (LinearMap.wedgeBiderivation
      (lineDerivation ℝ ((EuclideanSpace.basisFun (ι ⊕ ι) ℝ).toBasis (Sum.inr k)))
      (lineDerivation ℝ ((EuclideanSpace.basisFun (ι ⊕ ι) ℝ).toBasis (Sum.inl k)))).restrictScalars
      ℝ

/-- Expansion of `darbouxBracket ι f g` in terms of `lineDerivation`. -/
theorem darbouxBracket_def
    (f g : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (ι ⊕ ι)), EuclideanSpace ℝ (ι ⊕ ι); ℝ⟯) :
    darbouxBracket ι f g = ∑ k : ι,
      (lineDerivation ℝ ((EuclideanSpace.basisFun (ι ⊕ ι) ℝ).toBasis (Sum.inl k)) f *
        lineDerivation ℝ ((EuclideanSpace.basisFun (ι ⊕ ι) ℝ).toBasis (Sum.inr k)) g -
      lineDerivation ℝ ((EuclideanSpace.basisFun (ι ⊕ ι) ℝ).toBasis (Sum.inl k)) g *
        lineDerivation ℝ ((EuclideanSpace.basisFun (ι ⊕ ι) ℝ).toBasis (Sum.inr k)) f) := by
  simp only [darbouxBracket, LinearMap.coe_sum, Finset.sum_apply, LinearMap.restrictScalars_apply,
    LinearMap.wedgeBiderivation_apply]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

private lemma darbouxBracket_eq_coordDeriv
    (f g : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (ι ⊕ ι)), EuclideanSpace ℝ (ι ⊕ ι); ℝ⟯) :
    darbouxBracket ι f g = ∑ k : ι,
      (coordDeriv (ι ⊕ ι) (Sum.inl k) f * coordDeriv (ι ⊕ ι) (Sum.inr k) g -
        coordDeriv (ι ⊕ ι) (Sum.inl k) g * coordDeriv (ι ⊕ ι) (Sum.inr k) f) :=
  darbouxBracket_def ι f g

/-- Pointwise evaluation formula
`{F, G}(x) = ∑ k, (∂_{q_k} F * ∂_{p_k} G - ∂_{q_k} G * ∂_{p_k} F)`. -/
@[simp, grind =] theorem darbouxBracket_apply
    (f g : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (ι ⊕ ι)), EuclideanSpace ℝ (ι ⊕ ι); ℝ⟯)
    (x : EuclideanSpace ℝ (ι ⊕ ι)) :
    darbouxBracket ι f g x = ∑ k : ι,
      (fderiv ℝ f x (EuclideanSpace.basisFun (ι ⊕ ι) ℝ (Sum.inl k)) *
          fderiv ℝ g x (EuclideanSpace.basisFun (ι ⊕ ι) ℝ (Sum.inr k)) -
        fderiv ℝ g x (EuclideanSpace.basisFun (ι ⊕ ι) ℝ (Sum.inl k)) *
          fderiv ℝ f x (EuclideanSpace.basisFun (ι ⊕ ι) ℝ (Sum.inr k))) := by
  rw [darbouxBracket_eq_coordDeriv]
  simp only [ContMDiffMap.coe_sum, Finset.sum_apply, ContMDiffMap.coe_sub, ContMDiffMap.coe_mul,
    Pi.sub_apply, Pi.mul_apply, coordDeriv_apply_apply]

private noncomputable def darbouxMatrix :
    (ι ⊕ ι) → (ι ⊕ ι) →
      C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (ι ⊕ ι)), EuclideanSpace ℝ (ι ⊕ ι); ℝ⟯ :=
  fun s t ↦ by
    classical
    exact match s, t with
    | Sum.inl i, Sum.inr j => if i = j then 1 else 0
    | Sum.inr i, Sum.inl j => if i = j then -1 else 0
    | _, _ => 0

private lemma darbouxMatrix_skew (s t : ι ⊕ ι) :
    darbouxMatrix ι t s = -darbouxMatrix ι s t := by
  classical
  rcases s with i | i <;> rcases t with j | j <;> simp only [darbouxMatrix]
  · simp
  · split_ifs with h1 h2 h2 <;> simp_all
  · split_ifs with h1 h2 h2 <;> simp_all
  · simp

private lemma darbouxBracket_eq_coordinateBivectorBracket :
    darbouxBracket ι = coordinateBivectorBracket (darbouxMatrix ι) := by
  classical
  ext f g x
  rw [darbouxBracket_apply, coordinateBivectorBracket_apply]
  have hf (i : ι) :
      ∑ j : ι ⊕ ι,
        darbouxMatrix ι (Sum.inl i) j x *
          fderiv ℝ f x (EuclideanSpace.basisFun (ι ⊕ ι) ℝ (Sum.inl i)) *
          fderiv ℝ g x (EuclideanSpace.basisFun (ι ⊕ ι) ℝ j) =
        fderiv ℝ f x (EuclideanSpace.basisFun (ι ⊕ ι) ℝ (Sum.inl i)) *
          fderiv ℝ g x (EuclideanSpace.basisFun (ι ⊕ ι) ℝ (Sum.inr i)) := by
    rw [Fintype.sum_sum_type]
    have h1 (j : ι) : darbouxMatrix ι (Sum.inl i) (Sum.inl j) x = 0 := rfl
    have h2 (j : ι) (hj : j ≠ i) : darbouxMatrix ι (Sum.inl i) (Sum.inr j) x = 0 := by
      dsimp [darbouxMatrix]
      split_ifs with h
      · exact absurd h.symm hj
      · rfl
    have h2i : darbouxMatrix ι (Sum.inl i) (Sum.inr i) x = 1 := by
      dsimp [darbouxMatrix]
      split_ifs with h
      · rfl
      · exact absurd rfl h
    simp only [h1, zero_mul, Finset.sum_const_zero, zero_add]
    rw [Finset.sum_eq_single i]
    · simp [h2i]
    · intro j _ hj; simp [h2 j hj]
    · exact fun hi ↦ absurd (Finset.mem_univ i) hi
  have hg (i : ι) :
      ∑ j : ι ⊕ ι,
        darbouxMatrix ι (Sum.inr i) j x *
          fderiv ℝ f x (EuclideanSpace.basisFun (ι ⊕ ι) ℝ (Sum.inr i)) *
          fderiv ℝ g x (EuclideanSpace.basisFun (ι ⊕ ι) ℝ j) =
        -(fderiv ℝ g x (EuclideanSpace.basisFun (ι ⊕ ι) ℝ (Sum.inl i)) *
          fderiv ℝ f x (EuclideanSpace.basisFun (ι ⊕ ι) ℝ (Sum.inr i))) := by
    rw [Fintype.sum_sum_type]
    have h1 (j : ι) (hj : j ≠ i) : darbouxMatrix ι (Sum.inr i) (Sum.inl j) x = 0 := by
      dsimp [darbouxMatrix]
      split_ifs with h
      · exact absurd h.symm hj
      · rfl
    have h1i : darbouxMatrix ι (Sum.inr i) (Sum.inl i) x = -1 := by
      dsimp [darbouxMatrix]
      split_ifs with h
      · rfl
      · exact absurd rfl h
    have h2 (j : ι) : darbouxMatrix ι (Sum.inr i) (Sum.inr j) x = 0 := rfl
    simp only [h2, zero_mul, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_single i]
    · simp [h1i, mul_comm]
    · intro j _ hj; simp [h1 j hj]
    · exact fun hi ↦ absurd (Finset.mem_univ i) hi
  rw [Fintype.sum_sum_type]
  simp_rw [hf, hg, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- `darbouxBracket ι` is a Poisson bracket on
`C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (ι ⊕ ι)), EuclideanSpace ℝ (ι ⊕ ι); ℝ⟯`. -/
theorem isPoissonBracket_darbouxBracket : (darbouxBracket ι).IsPoissonBracket := by
  rw [darbouxBracket_eq_coordinateBivectorBracket,
    isPoissonBracket_coordinateBivectorBracket_iff_of_skew (darbouxMatrix_skew ι)]
  intro i j k x
  classical
  have hconst (a b : ι ⊕ ι) : fderiv ℝ (darbouxMatrix ι a b) x = 0 := by
    rcases a with a | a <;> rcases b with b | b <;> simp only [darbouxMatrix]
    · have h0 : ⇑(0 : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (ι ⊕ ι)), EuclideanSpace ℝ (ι ⊕ ι); ℝ⟯) =
          fun _ ↦ (0 : ℝ) := rfl
      simp [h0]
    · split_ifs
      · have h1 : ⇑(1 : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (ι ⊕ ι)), EuclideanSpace ℝ (ι ⊕ ι); ℝ⟯) =
            fun _ ↦ (1 : ℝ) := rfl
        simp [h1]
      · have h0 : ⇑(0 : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (ι ⊕ ι)), EuclideanSpace ℝ (ι ⊕ ι); ℝ⟯) =
            fun _ ↦ (0 : ℝ) := rfl
        simp [h0]
    · split_ifs
      · have hn : ⇑(-1 : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (ι ⊕ ι)), EuclideanSpace ℝ (ι ⊕ ι); ℝ⟯) =
            fun _ ↦ (-1 : ℝ) := rfl
        simp [hn]
      · have h0 : ⇑(0 : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (ι ⊕ ι)), EuclideanSpace ℝ (ι ⊕ ι); ℝ⟯) =
            fun _ ↦ (0 : ℝ) := rfl
        simp [h0]
    · have h0 : ⇑(0 : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (ι ⊕ ι)), EuclideanSpace ℝ (ι ⊕ ι); ℝ⟯) =
          fun _ ↦ (0 : ℝ) := rfl
      simp [h0]
  simp [hconst]

variable {ι}

/-- Canonical coordinate bracket `{q_i, q_j} = 0`. -/
@[simp] theorem darbouxBracket_smoothCoord_inl_inl (i j : ι) :
    darbouxBracket ι ((EuclideanSpace.basisFun (ι ⊕ ι) ℝ).toBasis.smoothCoord (Sum.inl i))
      ((EuclideanSpace.basisFun (ι ⊕ ι) ℝ).toBasis.smoothCoord (Sum.inl j)) = 0 := by
  classical
  rw [darbouxBracket_eq_coordDeriv]
  simp [coordDeriv_smoothCoord]

/-- Canonical coordinate bracket `{p_i, p_j} = 0`. -/
@[simp] theorem darbouxBracket_smoothCoord_inr_inr (i j : ι) :
    darbouxBracket ι ((EuclideanSpace.basisFun (ι ⊕ ι) ℝ).toBasis.smoothCoord (Sum.inr i))
      ((EuclideanSpace.basisFun (ι ⊕ ι) ℝ).toBasis.smoothCoord (Sum.inr j)) = 0 := by
  classical
  rw [darbouxBracket_eq_coordDeriv]
  simp [coordDeriv_smoothCoord]

/-- Canonical coordinate bracket `{q_i, p_j} = δ_{ij}`. -/
@[simp] theorem darbouxBracket_smoothCoord_inl_inr [DecidableEq ι] (i j : ι) :
    darbouxBracket ι ((EuclideanSpace.basisFun (ι ⊕ ι) ℝ).toBasis.smoothCoord (Sum.inl i))
      ((EuclideanSpace.basisFun (ι ⊕ ι) ℝ).toBasis.smoothCoord (Sum.inr j)) =
      if i = j then 1 else 0 := by
  rw [darbouxBracket_eq_coordDeriv]
  simp only [coordDeriv_smoothCoord, Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq, ↓reduceIte,
    mul_zero, sub_zero, mul_ite, mul_one]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

/-- Canonical coordinate bracket `{p_i, q_j} = -δ_{ij}`. -/
@[simp] theorem darbouxBracket_smoothCoord_inr_inl [DecidableEq ι] (i j : ι) :
    darbouxBracket ι ((EuclideanSpace.basisFun (ι ⊕ ι) ℝ).toBasis.smoothCoord (Sum.inr i))
      ((EuclideanSpace.basisFun (ι ⊕ ι) ℝ).toBasis.smoothCoord (Sum.inl j)) =
      if i = j then -1 else 0 := by
  rw [(isPoissonBracket_darbouxBracket ι).skew, darbouxBracket_smoothCoord_inl_inr]
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h]

/-- `{q_i, H} = ∂_{p_i} H` for any smooth Hamiltonian `H`. -/
theorem darbouxBracket_smoothCoord_inl_left (i : ι)
    (H : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (ι ⊕ ι)), EuclideanSpace ℝ (ι ⊕ ι); ℝ⟯) :
    darbouxBracket ι ((EuclideanSpace.basisFun (ι ⊕ ι) ℝ).toBasis.smoothCoord (Sum.inl i)) H =
      lineDerivation ℝ ((EuclideanSpace.basisFun (ι ⊕ ι) ℝ).toBasis (Sum.inr i)) H := by
  classical
  rw [darbouxBracket_eq_coordDeriv]
  simp_rw [coordDeriv_smoothCoord]
  simp [coordDeriv]

/-- `{p_i, H} = -∂_{q_i} H` for any smooth Hamiltonian `H`. -/
theorem darbouxBracket_smoothCoord_inr_left (i : ι)
    (H : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (ι ⊕ ι)), EuclideanSpace ℝ (ι ⊕ ι); ℝ⟯) :
    darbouxBracket ι ((EuclideanSpace.basisFun (ι ⊕ ι) ℝ).toBasis.smoothCoord (Sum.inr i)) H =
      -lineDerivation ℝ ((EuclideanSpace.basisFun (ι ⊕ ι) ℝ).toBasis (Sum.inl i)) H := by
  classical
  rw [darbouxBracket_eq_coordDeriv]
  simp_rw [coordDeriv_smoothCoord]
  simp [coordDeriv]

/-- Pointwise partial-derivative formula `{q_i, H}(x) = ∂_{p_i} H(x)`. -/
theorem darbouxBracket_smoothCoord_inl_left_apply (i : ι)
    (H : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (ι ⊕ ι)), EuclideanSpace ℝ (ι ⊕ ι); ℝ⟯)
    (x : EuclideanSpace ℝ (ι ⊕ ι)) :
    darbouxBracket ι ((EuclideanSpace.basisFun (ι ⊕ ι) ℝ).toBasis.smoothCoord (Sum.inl i)) H x =
      fderiv ℝ H x (EuclideanSpace.basisFun (ι ⊕ ι) ℝ (Sum.inr i)) := by
  rw [darbouxBracket_smoothCoord_inl_left, lineDerivation_apply_apply, OrthonormalBasis.coe_toBasis]

/-- Pointwise partial-derivative formula `{p_i, H}(x) = -∂_{q_i} H(x)`. -/
theorem darbouxBracket_smoothCoord_inr_left_apply (i : ι)
    (H : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (ι ⊕ ι)), EuclideanSpace ℝ (ι ⊕ ι); ℝ⟯)
    (x : EuclideanSpace ℝ (ι ⊕ ι)) :
    darbouxBracket ι ((EuclideanSpace.basisFun (ι ⊕ ι) ℝ).toBasis.smoothCoord (Sum.inr i)) H x =
      -fderiv ℝ H x (EuclideanSpace.basisFun (ι ⊕ ι) ℝ (Sum.inl i)) := by
  rw [darbouxBracket_smoothCoord_inr_left, ContMDiffMap.coe_neg, Pi.neg_apply,
    lineDerivation_apply_apply, OrthonormalBasis.coe_toBasis]

/-- On `EuclideanSpace ℝ (ι ⊕ ι)`, the negative Hamiltonian vector field
`-hD.hamiltonianVectorField H x = hD.hamiltonianVectorField (-H) x` equals
`∑ k, (∂_{p_k} H(x) • e_{q_k} - ∂_{q_k} H(x) • e_{p_k})`. -/
theorem hamiltonianVectorField_neg_darbouxBracket
    (H : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (ι ⊕ ι)), EuclideanSpace ℝ (ι ⊕ ι); ℝ⟯)
    (x : EuclideanSpace ℝ (ι ⊕ ι)) :
    (isPoissonBracket_darbouxBracket ι).hamiltonianVectorField (-H) x =
      ∑ k : ι,
        (fderiv ℝ H x (EuclideanSpace.basisFun (ι ⊕ ι) ℝ (Sum.inr k)) •
            EuclideanSpace.basisFun (ι ⊕ ι) ℝ (Sum.inl k) -
          fderiv ℝ H x (EuclideanSpace.basisFun (ι ⊕ ι) ℝ (Sum.inl k)) •
            EuclideanSpace.basisFun (ι ⊕ ι) ℝ (Sum.inr k)) := by
  let v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (ι ⊕ ι)) x :=
    ∑ k : ι,
      (fderiv ℝ H x (EuclideanSpace.basisFun (ι ⊕ ι) ℝ (Sum.inr k)) •
          EuclideanSpace.basisFun (ι ⊕ ι) ℝ (Sum.inl k) -
        fderiv ℝ H x (EuclideanSpace.basisFun (ι ⊕ ι) ℝ (Sum.inl k)) •
          EuclideanSpace.basisFun (ι ⊕ ι) ℝ (Sum.inr k))
  change _ = v
  apply tangentToPointDerivation_injective x
  ext (g : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (ι ⊕ ι)), EuclideanSpace ℝ (ι ⊕ ι); ℝ⟯)
  rw [tangentToPointDerivation_apply, tangentToPointDerivation_apply,
    (isPoissonBracket_darbouxBracket ι).mvfderiv_hamiltonianVectorField, mvfderiv_eq_fderiv_apply,
    map_neg, LinearMap.neg_apply, ContMDiffMap.coe_neg, Pi.neg_apply,
    (isPoissonBracket_darbouxBracket ι).skew H g, ContMDiffMap.coe_neg, Pi.neg_apply, neg_neg,
    darbouxBracket_apply]
  change _ = fderiv ℝ g x
    (∑ k : ι,
      (fderiv ℝ H x (EuclideanSpace.basisFun (ι ⊕ ι) ℝ (Sum.inr k)) •
          EuclideanSpace.basisFun (ι ⊕ ι) ℝ (Sum.inl k) -
        fderiv ℝ H x (EuclideanSpace.basisFun (ι ⊕ ι) ℝ (Sum.inl k)) •
          EuclideanSpace.basisFun (ι ⊕ ι) ℝ (Sum.inr k)))
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- **Hamilton's system and vector derivative**: a trajectory `γ : ℝ → EuclideanSpace ℝ (ι ⊕ ι)`
solves Hamilton's equations `\dot q_i = ∂_{p_i} H(γ t)`, `\dot p_i = -∂_{q_i} H(γ t)` at `t` iff
`HasDerivAt γ (∑ k, (∂_{p_k} H(γ t) • e_{q_k} - ∂_{q_k} H(γ t) • e_{p_k})) t`. -/
theorem hasDerivAt_hamiltonEquations_iff
    (H : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (ι ⊕ ι)), EuclideanSpace ℝ (ι ⊕ ι); ℝ⟯)
    (γ : ℝ → EuclideanSpace ℝ (ι ⊕ ι)) (t : ℝ) :
    (∀ i : ι,
        HasDerivAt (fun s ↦ γ s (Sum.inl i))
          (fderiv ℝ H (γ t) (EuclideanSpace.basisFun (ι ⊕ ι) ℝ (Sum.inr i))) t ∧
        HasDerivAt (fun s ↦ γ s (Sum.inr i))
          (-fderiv ℝ H (γ t) (EuclideanSpace.basisFun (ι ⊕ ι) ℝ (Sum.inl i))) t) ↔
      HasDerivAt γ
        (∑ k : ι,
          (fderiv ℝ H (γ t) (EuclideanSpace.basisFun (ι ⊕ ι) ℝ (Sum.inr k)) •
              EuclideanSpace.basisFun (ι ⊕ ι) ℝ (Sum.inl k) -
            fderiv ℝ H (γ t) (EuclideanSpace.basisFun (ι ⊕ ι) ℝ (Sum.inl k)) •
              EuclideanSpace.basisFun (ι ⊕ ι) ℝ (Sum.inr k))) t := by
  let b := (EuclideanSpace.basisFun (ι ⊕ ι) ℝ).toBasis
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ⊕ ι ↦ ℝ)
  let v : EuclideanSpace ℝ (ι ⊕ ι) :=
    ∑ k : ι,
      (fderiv ℝ H (γ t) (EuclideanSpace.basisFun (ι ⊕ ι) ℝ (Sum.inr k)) •
          EuclideanSpace.basisFun (ι ⊕ ι) ℝ (Sum.inl k) -
        fderiv ℝ H (γ t) (EuclideanSpace.basisFun (ι ⊕ ι) ℝ (Sum.inl k)) •
          EuclideanSpace.basisFun (ι ⊕ ι) ℝ (Sum.inr k))
  have hv_inl (i : ι) :
      v (Sum.inl i) = fderiv ℝ H (γ t) (EuclideanSpace.basisFun (ι ⊕ ι) ℝ (Sum.inr i)) := by
    classical
    simp [v, EuclideanSpace.basisFun_apply, Pi.single_apply]
  have hv_inr (i : ι) :
      v (Sum.inr i) = -fderiv ℝ H (γ t) (EuclideanSpace.basisFun (ι ⊕ ι) ℝ (Sum.inl i)) := by
    classical
    simp [v, EuclideanSpace.basisFun_apply, Pi.single_apply]
  have heq :
      HasDerivAt γ v t ↔ ∀ k : ι ⊕ ι, HasDerivAt (fun s ↦ γ s k) (v k) t := by
    constructor
    · intro h k
      exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ⊕ ι ↦ ℝ) k).comp
        e.toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt t h
    · intro h
      have hsum :
          HasDerivAt (fun s ↦ ∑ k : ι ⊕ ι, γ s k • EuclideanSpace.basisFun (ι ⊕ ι) ℝ k)
            (∑ k : ι ⊕ ι, v k • EuclideanSpace.basisFun (ι ⊕ ι) ℝ k) t :=
        HasDerivAt.fun_sum fun k _ ↦ (h k).smul_const (EuclideanSpace.basisFun (ι ⊕ ι) ℝ k)
      have hrepr (y : EuclideanSpace ℝ (ι ⊕ ι)) :
          (∑ k : ι ⊕ ι, y k • EuclideanSpace.basisFun (ι ⊕ ι) ℝ k) = y := by
        simpa [b, EuclideanSpace.basisFun_repr] using b.sum_repr y
      simpa only [hrepr] using hsum
  change _ ↔ HasDerivAt γ v t
  rw [heq]
  constructor
  · intro h k
    rcases k with i | i
    · rw [hv_inl i]; exact (h i).1
    · rw [hv_inr i]; exact (h i).2
  · intro h i
    exact ⟨hv_inl i ▸ h (Sum.inl i), hv_inr i ▸ h (Sum.inr i)⟩

/-- A global curve `γ : ℝ → EuclideanSpace ℝ (ι ⊕ ι)` is an integral curve of the negative
Hamiltonian vector field `hD.hamiltonianVectorField (-H)` iff it satisfies Hamilton's equations
at every `t : ℝ`. -/
theorem isMIntegralCurve_neg_darbouxBracket_iff_hamiltonEquations
    (H : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (ι ⊕ ι)), EuclideanSpace ℝ (ι ⊕ ι); ℝ⟯)
    (γ : ℝ → EuclideanSpace ℝ (ι ⊕ ι)) :
    IsMIntegralCurve γ ((isPoissonBracket_darbouxBracket ι).hamiltonianVectorField (-H)) ↔
      ∀ (t : ℝ) (i : ι),
        HasDerivAt (fun s ↦ γ s (Sum.inl i))
          (fderiv ℝ H (γ t) (EuclideanSpace.basisFun (ι ⊕ ι) ℝ (Sum.inr i))) t ∧
        HasDerivAt (fun s ↦ γ s (Sum.inr i))
          (-fderiv ℝ H (γ t) (EuclideanSpace.basisFun (ι ⊕ ι) ℝ (Sum.inl i))) t := by
  constructor
  · intro hγ t
    have hm : HasDerivAt γ
        ((isPoissonBracket_darbouxBracket ι).hamiltonianVectorField (-H) (γ t)) t := by
      have hm0 := TauCeti.Manifold.hasDerivAt_comp_curve
        (g := id) mdifferentiableAt_id (hγ t)
      rw [Function.id_comp, mvfderiv_eq_fderiv_apply, fderiv_id] at hm0
      exact hm0.congr_deriv rfl
    have hd :
        HasDerivAt γ
          (∑ k : ι,
            (fderiv ℝ H (γ t) (EuclideanSpace.basisFun (ι ⊕ ι) ℝ (Sum.inr k)) •
                EuclideanSpace.basisFun (ι ⊕ ι) ℝ (Sum.inl k) -
              fderiv ℝ H (γ t) (EuclideanSpace.basisFun (ι ⊕ ι) ℝ (Sum.inl k)) •
                EuclideanSpace.basisFun (ι ⊕ ι) ℝ (Sum.inr k))) t := by
      have hvec := hamiltonianVectorField_neg_darbouxBracket H (γ t)
      change HasDerivAt γ _ t
      exact hvec ▸ hm
    exact (hasDerivAt_hamiltonEquations_iff H γ t).mpr hd
  · intro hγ t
    have hd := (hasDerivAt_hamiltonEquations_iff H γ t).mp (hγ t)
    have hm := hd.congr_deriv (hamiltonianVectorField_neg_darbouxBracket H (γ t)).symm
    exact hm.hasFDerivAt.hasMFDerivAt

/-- **Observable time evolution `d/dt F(q(t), p(t)) = {F, H}(q(t), p(t))`**: along any curve
solving Hamilton's equations for `H`, every smooth observable `F` evolves by `{F, H}`. -/
theorem hasDerivAt_comp_of_hamiltonEquations
    (H F : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (ι ⊕ ι)), EuclideanSpace ℝ (ι ⊕ ι); ℝ⟯)
    {γ : ℝ → EuclideanSpace ℝ (ι ⊕ ι)} {t : ℝ}
    (hγ : ∀ i : ι,
      HasDerivAt (fun s ↦ γ s (Sum.inl i))
        (fderiv ℝ H (γ t) (EuclideanSpace.basisFun (ι ⊕ ι) ℝ (Sum.inr i))) t ∧
      HasDerivAt (fun s ↦ γ s (Sum.inr i))
        (-fderiv ℝ H (γ t) (EuclideanSpace.basisFun (ι ⊕ ι) ℝ (Sum.inl i))) t) :
    HasDerivAt (fun s ↦ F (γ s)) (darbouxBracket ι F H (γ t)) t := by
  have hd := (hasDerivAt_hamiltonEquations_iff H γ t).mp hγ
  have hF : HasFDerivAt F (fderiv ℝ F (γ t)) (γ t) :=
    (F.contMDiff.mdifferentiableAt (by simp)).differentiableAt.hasFDerivAt
  have hcomp := hF.comp_hasDerivAt t hd
  have hmv :
      fderiv ℝ F (γ t)
          (∑ k : ι,
            (fderiv ℝ H (γ t) (EuclideanSpace.basisFun (ι ⊕ ι) ℝ (Sum.inr k)) •
                EuclideanSpace.basisFun (ι ⊕ ι) ℝ (Sum.inl k) -
              fderiv ℝ H (γ t) (EuclideanSpace.basisFun (ι ⊕ ι) ℝ (Sum.inl k)) •
                EuclideanSpace.basisFun (ι ⊕ ι) ℝ (Sum.inr k))) =
        darbouxBracket ι F H (γ t) := by
    rw [darbouxBracket_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  exact hmv ▸ hcomp

/-- **Energy conservation along global solutions of Hamilton's equations**. -/
theorem apply_eq_of_hamiltonEquations
    (H : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (ι ⊕ ι)), EuclideanSpace ℝ (ι ⊕ ι); ℝ⟯)
    {γ : ℝ → EuclideanSpace ℝ (ι ⊕ ι)}
    (hγ : ∀ (t : ℝ) (i : ι),
      HasDerivAt (fun s ↦ γ s (Sum.inl i))
        (fderiv ℝ H (γ t) (EuclideanSpace.basisFun (ι ⊕ ι) ℝ (Sum.inr i))) t ∧
      HasDerivAt (fun s ↦ γ s (Sum.inr i))
        (-fderiv ℝ H (γ t) (EuclideanSpace.basisFun (ι ⊕ ι) ℝ (Sum.inl i))) t)
    (t s : ℝ) : H (γ t) = H (γ s) := by
  have hd (u : ℝ) : HasDerivAt (fun r ↦ H (γ r)) 0 u := by
    have hu := hasDerivAt_comp_of_hamiltonEquations H H (hγ u)
    rwa [(isPoissonBracket_darbouxBracket ι).apply_self H, ContMDiffMap.coe_zero,
      Pi.zero_apply] at hu
  exact is_const_of_deriv_eq_zero (fun u ↦ (hd u).differentiableAt) (fun u ↦ (hd u).deriv) t s

/-- For nonempty `ι`, `darbouxBracket ι` is nontrivial (`{q_i, p_i} = 1`). -/
theorem darbouxBracket_ne_zero [Nonempty ι] : darbouxBracket ι ≠ 0 := by
  classical
  intro h0
  obtain ⟨i⟩ := ‹Nonempty ι›
  let b := (EuclideanSpace.basisFun (ι ⊕ ι) ℝ).toBasis
  have hqp : darbouxBracket ι (b.smoothCoord (Sum.inl i)) (b.smoothCoord (Sum.inr i)) = 1 := by
    simp [b]
  rw [h0, LinearMap.zero_apply, LinearMap.zero_apply] at hqp
  have h1 := congrArg (· (0 : EuclideanSpace ℝ (ι ⊕ ι))) hqp
  simp at h1

/-- Characteristic distribution of `darbouxBracket ι` equals `⊤` at every point of `ℝ^{2|ι|}`. -/
theorem characteristicDist_darbouxBracket (x : EuclideanSpace ℝ (ι ⊕ ι)) :
    (isPoissonBracket_darbouxBracket ι).characteristicDist x = ⊤ := by
  classical
  rw [eq_top_iff]
  intro v _
  let b := (EuclideanSpace.basisFun (ι ⊕ ι) ℝ).toBasis
  let hD := isPoissonBracket_darbouxBracket ι
  let e (s : ι ⊕ ι) : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (ι ⊕ ι)) x := b s
  have hmem (s : ι ⊕ ι) : e s ∈ hD.characteristicDist x := by
    rw [hD.mem_characteristicDist_iff_exists_hamiltonianVectorField]
    rcases s with i | i
    · refine ⟨-b.smoothCoord (Sum.inr i), ?_⟩
      apply tangentToPointDerivation_injective x
      ext (g : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (ι ⊕ ι)), EuclideanSpace ℝ (ι ⊕ ι); ℝ⟯)
      rw [tangentToPointDerivation_apply, tangentToPointDerivation_apply,
        hD.mvfderiv_hamiltonianVectorField, mvfderiv_eq_fderiv_apply, map_neg,
        LinearMap.neg_apply, ContMDiffMap.coe_neg, Pi.neg_apply,
        darbouxBracket_smoothCoord_inr_left_apply, neg_neg]
      rfl
    · refine ⟨b.smoothCoord (Sum.inl i), ?_⟩
      apply tangentToPointDerivation_injective x
      ext (g : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (ι ⊕ ι)), EuclideanSpace ℝ (ι ⊕ ι); ℝ⟯)
      rw [tangentToPointDerivation_apply, tangentToPointDerivation_apply,
        hD.mvfderiv_hamiltonianVectorField, mvfderiv_eq_fderiv_apply,
        darbouxBracket_smoothCoord_inl_left_apply]
      rfl
  have hv : v = ∑ s : ι ⊕ ι, b.repr v s • e s := by
    change (v : EuclideanSpace ℝ (ι ⊕ ι)) = ∑ s : ι ⊕ ι, b.repr v s • b s
    exact (b.sum_repr v).symm
  rw [hv]
  exact Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ _ (hmem s)

/-- The Poisson center of `darbouxBracket ι` consists solely of constant functions. -/
theorem poissonCenter_darbouxBracket :
    ((isPoissonBracket_darbouxBracket ι).poissonCenter :
        Set C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (ι ⊕ ι)), EuclideanSpace ℝ (ι ⊕ ι); ℝ⟯) =
      Set.range (algebraMap ℝ _) := by
  ext f
  simp only [SetLike.mem_coe,
    (isPoissonBracket_darbouxBracket ι).mem_poissonCenter_iff_characteristicDist_le_ker,
    characteristicDist_darbouxBracket, top_le_iff]
  refine ⟨fun hf ↦ ⟨f 0, ContMDiffMap.ext fun x ↦ ?_⟩, ?_⟩
  · rw [ContMDiffMap.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
    refine (f.contMDiff.mdifferentiable (by simp)).apply_eq_of_mfderiv_eq_zero (fun y ↦ ?_) 0 x
    rw [← mvfderiv_eq_zero_iff]
    ext w
    exact LinearMap.congr_fun (LinearMap.ker_eq_top.mp (hf y)) w
  · rintro ⟨r, rfl⟩ x
    rw [LinearMap.ker_eq_top]
    ext w
    have hc : ⇑(algebraMap ℝ
        C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (ι ⊕ ι)), EuclideanSpace ℝ (ι ⊕ ι); ℝ⟯ r) = fun _ ↦ r := rfl
    simp [hc, mvfderiv_const]

/-- Canonical linear isometry equivalence identifying `EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)` with
`EuclideanSpace ℝ (Fin 2)` via `(q₀, p₀) ↦ ![q₀, p₀]`. -/
noncomputable def darbouxEquivFinTwo :
    EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let e : Fin 1 ⊕ Fin 1 ≃ Fin 2 :=
    { toFun := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
      invFun := fun k ↦ if k = 0 then Sum.inl 0 else Sum.inr 0
      left_inv := fun s ↦ by rcases s with i | i <;> fin_cases i <;> rfl
      right_inv := fun k ↦ by fin_cases k <;> rfl }
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e

/-- Smooth equivalence `(q₀, p₀) ↦ ![q₀, p₀]` as a `C^∞` map from `EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)`
to `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def darbouxEquivFinTwoContMDiff :
    C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)), EuclideanSpace ℝ (Fin 1 ⊕ Fin 1);
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), EuclideanSpace ℝ (Fin 2)⟯ :=
  ⟨darbouxEquivFinTwo, darbouxEquivFinTwo.toContinuousLinearEquiv.contDiff.contMDiff⟩

/-- Coordinate definition of `darbouxEquivFinTwo`. -/
theorem darbouxEquivFinTwo_def (x : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) (k : Fin 2) :
    darbouxEquivFinTwo x k = if k = 0 then x (Sum.inl 0) else x (Sum.inr 0) := by
  fin_cases k <;> simp [darbouxEquivFinTwo]

/-- Evaluating `darbouxEquivFinTwo` on `Sum.inl 0` and `Sum.inr 0` coordinates. -/
@[simp] theorem darbouxEquivFinTwo_apply (x : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) :
    darbouxEquivFinTwo x 0 = x (Sum.inl 0) ∧ darbouxEquivFinTwo x 1 = x (Sum.inr 0) := by
  simp [darbouxEquivFinTwo]

/-- Evaluating `darbouxEquivFinTwo.symm` on position and momentum coordinates. -/
@[simp] theorem darbouxEquivFinTwo_symm_apply (y : EuclideanSpace ℝ (Fin 2)) :
    darbouxEquivFinTwo.symm y (Sum.inl 0) = y 0 ∧
      darbouxEquivFinTwo.symm y (Sum.inr 0) = y 1 := by
  simp [darbouxEquivFinTwo]

/-- Definitional expansion of `darbouxEquivFinTwoContMDiff`. -/
theorem darbouxEquivFinTwoContMDiff_def :
    darbouxEquivFinTwoContMDiff =
      ⟨darbouxEquivFinTwo, darbouxEquivFinTwo.toContinuousLinearEquiv.contDiff.contMDiff⟩ := by
  rfl

/-- Pointwise evaluation of `darbouxEquivFinTwoContMDiff`. -/
@[simp] theorem darbouxEquivFinTwoContMDiff_apply (x : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) :
    darbouxEquivFinTwoContMDiff x = darbouxEquivFinTwo x := by
  rfl

/-- `darbouxEquivFinTwoContMDiff` intertwines `EuclideanSpace.darbouxPoissonBracket` (`ℝ²`) and
`darbouxBracket (Fin 1)` (`ℝ^(1+1)`). -/
theorem isPoissonSmoothMap_darbouxEquivFinTwo :
    LinearMap.IsPoissonSmoothMap darbouxPoissonBracket (darbouxBracket (Fin 1))
      darbouxEquivFinTwoContMDiff := by
  rw [LinearMap.isPoissonSmoothMap_iff]
  intro f g
  ext x
  have hder (k : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), EuclideanSpace ℝ (Fin 2); ℝ⟯)
      (v : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) :
      fderiv ℝ (k.comp darbouxEquivFinTwoContMDiff) x v =
        fderiv ℝ k (darbouxEquivFinTwo x) (darbouxEquivFinTwo v) := by
    have hk : DifferentiableAt ℝ k (darbouxEquivFinTwo x) :=
      (k.contMDiff.mdifferentiableAt (by simp)).differentiableAt
    have he : HasFDerivAt (darbouxEquivFinTwo :
          EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → EuclideanSpace ℝ (Fin 2))
        (darbouxEquivFinTwo.toContinuousLinearEquiv :
          EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2)) x :=
      darbouxEquivFinTwo.toContinuousLinearEquiv.hasFDerivAt
    have hcomp := (hk.hasFDerivAt.comp x he).fderiv
    have hfun : ⇑(k.comp darbouxEquivFinTwoContMDiff) = ⇑k ∘ ⇑darbouxEquivFinTwo := rfl
    rw [hfun, hcomp, ContinuousLinearMap.comp_apply]
    rfl
  have hb0 : darbouxEquivFinTwo (EuclideanSpace.basisFun (Fin 1 ⊕ Fin 1) ℝ (Sum.inl 0)) =
      EuclideanSpace.basisFun (Fin 2) ℝ 0 := by
    ext i; fin_cases i <;> simp [darbouxEquivFinTwo, EuclideanSpace.basisFun_apply]
  have hb1 : darbouxEquivFinTwo (EuclideanSpace.basisFun (Fin 1 ⊕ Fin 1) ℝ (Sum.inr 0)) =
      EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
    ext i; fin_cases i <;> simp [darbouxEquivFinTwo, EuclideanSpace.basisFun_apply]
  simp only [ContMDiffMap.comp_apply, darbouxBracket_apply, darbouxPoissonBracket_apply,
    Fin.sum_univ_one, hder, hb0, hb1, darbouxEquivFinTwoContMDiff_apply]
  ring

end CanonicalDarboux

end EuclideanSpace

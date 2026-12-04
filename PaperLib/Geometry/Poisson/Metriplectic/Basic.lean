module

public import PaperLib.Geometry.Manifold.PoissonManifold.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.IntegralCurve.Basic
public import TauCeti.LinearAlgebra.BilinearForm.KulkarniNomizu

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Geometry.Manifold.IntegralCurve.Monotone
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Algebraic Symmetric Biderivations, Metriplectic 4-Brackets, and Thermodynamic Laws

This module develops the foundational algebraic and manifold-level theory of metriplectic
brackets and metriplectic dynamical systems:

1. **Algebraic symmetric biderivations**: `PaperLib.Metriplectic.IsSymmBiderivation` over any
   commutative `R`-algebra `P`, with right/left Leibniz rules, vanishing on scalars, rank-one and
   symmetric rank-two constructors `PaperLib.Metriplectic.lineMulBiderivation` and
   `PaperLib.Metriplectic.symmMulBiderivation`, and closure under `0`, `+`, `-`, and `R`- and
   `P`-scalar multiplication.
2. **Algebraic metriplectic 4-brackets**: `PaperLib.Metriplectic.IsMetriplecticFourBracket`
   capturing the curvature-type algebraic symmetries (antisymmetry in each pair, pair exchange,
   first Bianchi identity) together with the first-slot Leibniz rule; axiom redundancy theorems
   showing that `(antisymm_first, swap_pairs, bianchi, leibniz_first)` implies the full axioms over
   any commutative ring while `(antisymm_first, antisymm_second, bianchi, leibniz_first)` implies
   the full axioms under `[Module ℚ R]` or `[Invertible (2 : R)]`; characteristic-free diagonal
   vanishing `M₄ f f g n = 0`; and `PaperLib.Metriplectic.IsNonnegMetriplecticFourBracket`.
3. **Covariant Kulkarni–Nomizu product of biderivations**:
   `PaperLib.Metriplectic.kulkarniNomizuBiderivation`, its metriplectic 4-bracket theorem from
   symmetric biderivations, pointwise comparison with `LinearMap.BilinForm.kulkarniNomizu`, general
   nonnegativity under positive semidefiniteness and Cauchy–Schwarz, and 3-dimensional Euclidean
   sharpness witnesses separating symmetrized nonnegativity (`+83 > 0`) from the unsymmetrized
   cross-pairing (`-35 < 0`) and indefinite factors (`-2 < 0`).
4. **Smooth metriplectic vector fields and thermodynamic laws**:
   `PaperLib.Metriplectic.metriplecticDerivation`, `PaperLib.Metriplectic.metriplecticVectorField`,
   the First Law (energy conservation along integral curves), the Second Law (monotone entropy
   production for Casimirs along integral curves), and an explicit nondegenerate Euclidean 3-space
   metriplectic flow witness.

## Main declarations

- `PaperLib.Metriplectic.IsSymmBiderivation`, `PaperLib.Metriplectic.isSymmBiderivation_iff`,
  `PaperLib.Metriplectic.lineMulBiderivation`,
  `PaperLib.Metriplectic.isSymmBiderivation_lineMulBiderivation`,
  `PaperLib.Metriplectic.symmMulBiderivation`,
  `PaperLib.Metriplectic.isSymmBiderivation_symmMulBiderivation`.
- `PaperLib.Metriplectic.IsMetriplecticFourBracket`,
  `PaperLib.Metriplectic.isMetriplecticFourBracket_iff`,
  `PaperLib.Metriplectic.isMetriplecticFourBracket_of_antisymm_first_swap_pairs`,
  `PaperLib.Metriplectic.isMetriplecticFourBracket_of_antisymm_first_antisymm_second`,
  `PaperLib.Metriplectic.IsNonnegMetriplecticFourBracket`,
  `PaperLib.Metriplectic.IsPointwiseNonnegMetriplecticFourBracket`.
- `PaperLib.Metriplectic.kulkarniNomizuBiderivation`,
  `PaperLib.Metriplectic.kulkarniNomizuBiderivation_comm`,
  `PaperLib.Metriplectic.IsSymmBiderivation.isMetriplecticFourBracket_kulkarniNomizuBiderivation`,
  `PaperLib.Metriplectic.BilinForm.kulkarniNomizu_eq_neg_biderivationForm`,
  `PaperLib.Metriplectic.IsSymmBiderivation`
    `.isNonnegMetriplecticFourBracket_kulkarniNomizuBiderivation_self`,
  `PaperLib.Metriplectic.IsSymmBiderivation`
    `.isNonnegMetriplecticFourBracket_kulkarniNomizuBiderivation`,
  `PaperLib.Metriplectic.IsSymmBiderivation.isPointwiseNonneg_kulkarniNomizuBiderivation`
    (and `.nonneg`).
- `PaperLib.Metriplectic.metriplecticDerivation`,
  `PaperLib.Metriplectic.metriplecticVectorField`,
  `PaperLib.Metriplectic.mvfderiv_metriplecticVectorField`,
  `PaperLib.Metriplectic.mvfderiv_self_metriplecticVectorField`,
  `PaperLib.Metriplectic.apply_eq_of_isMIntegralCurveOn_metriplecticVectorField`,
  `PaperLib.Metriplectic.mvfderiv_casimir_metriplecticVectorField`,
  `PaperLib.Metriplectic.monotoneOn_casimir_of_isMIntegralCurveOn_metriplecticVectorField`.
- `PaperLib.Metriplectic.Euclidean.coordDeriv3`,
  `PaperLib.Metriplectic.Euclidean.coordFun3`,
  `PaperLib.Metriplectic.Euclidean.coordDeriv3_coordFun3`,
  `PaperLib.Metriplectic.Euclidean.coordDeriv3_coordFun3_apply`,
  `PaperLib.Metriplectic.Euclidean.sharpWitnessBiderivA`,
  `PaperLib.Metriplectic.Euclidean.sharpWitnessBiderivB`,
  `PaperLib.Metriplectic.Euclidean.kulkarniNomizuBiderivation_sharpWitness_apply`,
  `PaperLib.Metriplectic.Euclidean.unsymmetrizedCross_sharpWitness_lt_zero`,
  `PaperLib.Metriplectic.Euclidean.exists_isMetriplecticFourBracket_not_isNonneg`,
  `PaperLib.Metriplectic.Euclidean.darbouxMetriplecticVectorField`.

## References

- Philip J. Morrison, *A paradigm for joined Hamiltonian and dissipative systems*, Physica D:
  Nonlinear Phenomena 18 (1986), no. 1–3, 410–419, DOI `10.1016/0167-2789(86)90209-5`.
- Miroslav Grmela, *Bracket formulation of dissipative fluid mechanics equations*, Physics Letters A
  102 (1984), no. 8, 355–358, DOI `10.1016/0375-9601(84)90297-4`.
- Partha Guha, *Metriplectic structure, Leibniz dynamics and dissipative systems*, Journal of
  Mathematical Analysis and Applications 326 (2006), no. 1, 121–136,
  DOI `10.1016/j.jmaa.2006.02.023`.
- Hans Christian Öttinger, *Beyond Equilibrium Thermodynamics*, Wiley, 2005,
  DOI `10.1002/0471727903`.
- John M. Lee, *Introduction to Smooth Manifolds*, Springer, 2012,
  DOI `10.1007/978-1-4419-9982-5`.
-/

public section

open Bundle Filter Manifold TauCeti
open scoped ContDiff Manifold Topology

/-! ### Algebraic symmetric biderivations -/

namespace PaperLib.Metriplectic

section SymmBiderivation
variable {R P : Type*} [CommRing R] [CommRing P] [Algebra R P]

/-- An `R`-bilinear map `σ : P →ₗ[R] P →ₗ[R] P` on a commutative `R`-algebra `P` is a symmetric
`R`-biderivation if `σ f g = σ g f` for all `f, g : P` and `g ↦ σ f g` satisfies the Leibniz rule
for every `f : P`. -/
def IsSymmBiderivation (σ : P →ₗ[R] P →ₗ[R] P) : Prop :=
  (∀ f g : P, σ f g = σ g f) ∧ ∀ f g h : P, σ f (g * h) = σ f g * h + g * σ f h

/-- Definitional unfolding of `PaperLib.Metriplectic.IsSymmBiderivation`. -/
theorem isSymmBiderivation_def (σ : P →ₗ[R] P →ₗ[R] P) :
    IsSymmBiderivation σ =
      ((∀ f g : P, σ f g = σ g f) ∧ ∀ f g h : P, σ f (g * h) = σ f g * h + g * σ f h) := by
  rfl

/-- Characterization of `PaperLib.Metriplectic.IsSymmBiderivation`. -/
@[grind =]
theorem isSymmBiderivation_iff (σ : P →ₗ[R] P →ₗ[R] P) :
    IsSymmBiderivation σ ↔
      (∀ f g : P, σ f g = σ g f) ∧ ∀ f g h : P, σ f (g * h) = σ f g * h + g * σ f h :=
  Iff.rfl

/-- Symmetry `σ f g = σ g f` of a symmetric biderivation. -/
theorem IsSymmBiderivation.symm {σ : P →ₗ[R] P →ₗ[R] P} (hσ : IsSymmBiderivation σ)
    (f g : P) : σ f g = σ g f :=
  hσ.1 f g

/-- Right Leibniz rule `σ f (g * h) = σ f g * h + g * σ f h` of a symmetric biderivation. -/
theorem IsSymmBiderivation.leibniz_right {σ : P →ₗ[R] P →ₗ[R] P} (hσ : IsSymmBiderivation σ)
    (f g h : P) : σ f (g * h) = σ f g * h + g * σ f h :=
  hσ.2 f g h

/-- Left Leibniz rule `σ (f * g) h = f * σ g h + σ f h * g` of a symmetric biderivation. -/
theorem IsSymmBiderivation.leibniz_left {σ : P →ₗ[R] P →ₗ[R] P} (hσ : IsSymmBiderivation σ)
    (f g h : P) : σ (f * g) h = f * σ g h + σ f h * g := by
  rw [hσ.symm (f * g) h, hσ.leibniz_right h f g, hσ.symm h f, hσ.symm h g]
  ring

/-- Right vanishing on `1` for a symmetric biderivation. -/
theorem IsSymmBiderivation.apply_one_right {σ : P →ₗ[R] P →ₗ[R] P} (hσ : IsSymmBiderivation σ)
    (f : P) : σ f 1 = 0 := by
  have h := hσ.leibniz_right f 1 1
  rw [mul_one, mul_one, one_mul] at h
  linear_combination -h

/-- Left vanishing on `1` for a symmetric biderivation. -/
theorem IsSymmBiderivation.apply_one_left {σ : P →ₗ[R] P →ₗ[R] P} (hσ : IsSymmBiderivation σ)
    (g : P) : σ 1 g = 0 := by
  rw [hσ.symm 1 g, hσ.apply_one_right g]

/-- Right vanishing on scalars `algebraMap R P r` for a symmetric biderivation. -/
theorem IsSymmBiderivation.apply_algebraMap_right {σ : P →ₗ[R] P →ₗ[R] P}
    (hσ : IsSymmBiderivation σ) (f : P) (r : R) : σ f (algebraMap R P r) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, hσ.apply_one_right, smul_zero]

/-- Left vanishing on scalars `algebraMap R P r` for a symmetric biderivation. -/
theorem IsSymmBiderivation.apply_algebraMap_left {σ : P →ₗ[R] P →ₗ[R] P}
    (hσ : IsSymmBiderivation σ) (r : R) (g : P) : σ (algebraMap R P r) g = 0 := by
  rw [hσ.symm, hσ.apply_algebraMap_right]

/-- Right `R`-derivation `g ↦ σ f g` induced by a symmetric biderivation `σ` and `f : P`. -/
def IsSymmBiderivation.rightDerivation {σ : P →ₗ[R] P →ₗ[R] P} (hσ : IsSymmBiderivation σ)
    (f : P) : Derivation R P P :=
  Derivation.mk' (σ f) fun g h ↦ by simp only [smul_eq_mul, hσ.leibniz_right]; ring

/-- Definitional linear map of `IsSymmBiderivation.rightDerivation`. -/
theorem IsSymmBiderivation.rightDerivation_def {σ : P →ₗ[R] P →ₗ[R] P}
    (hσ : IsSymmBiderivation σ) (f : P) : (hσ.rightDerivation f).toLinearMap = σ f := by
  rfl

/-- Evaluation of `IsSymmBiderivation.rightDerivation` on `g` returns `σ f g`. -/
@[simp, grind =]
theorem IsSymmBiderivation.rightDerivation_apply {σ : P →ₗ[R] P →ₗ[R] P}
    (hσ : IsSymmBiderivation σ) (f g : P) : hσ.rightDerivation f g = σ f g := by
  rfl

/-- The rank-one symmetric `R`-biderivation `(f, g) ↦ D f * D g` induced by a derivation `D`. -/
def lineMulBiderivation (D : Derivation R P P) : P →ₗ[R] P →ₗ[R] P where
  toFun f := D f • D.toLinearMap
  map_add' _ _ := by
    ext g
    simp only [map_add, LinearMap.add_apply, LinearMap.smul_apply, Derivation.coeFn_coe,
      smul_eq_mul]
    ring
  map_smul' _ _ := by
    ext g
    simp only [RingHom.id_apply, LinearMap.smul_apply, Derivation.coeFn_coe, Derivation.map_smul,
      smul_eq_mul]
    simp only [Algebra.smul_def]
    ring

/-- Definitional expansion of `PaperLib.Metriplectic.lineMulBiderivation`. -/
theorem lineMulBiderivation_def (D : Derivation R P P) (f : P) :
    lineMulBiderivation D f = D f • D.toLinearMap := by
  rfl

/-- Pointwise evaluation formula for `PaperLib.Metriplectic.lineMulBiderivation`. -/
@[simp, grind =]
theorem lineMulBiderivation_apply (D : Derivation R P P) (f g : P) :
    lineMulBiderivation D f g = D f * D g := by
  rfl

/-- For any derivation `D : Derivation R P P`, `lineMulBiderivation D` is a symmetric
`R`-biderivation. -/
theorem isSymmBiderivation_lineMulBiderivation (D : Derivation R P P) :
    IsSymmBiderivation (lineMulBiderivation D) := by
  refine ⟨fun f g ↦ by simp [mul_comm], fun f g h ↦ ?_⟩
  simp only [lineMulBiderivation_apply, Derivation.leibniz, smul_eq_mul]
  ring

/-- The symmetrized tensor-product `R`-biderivation `(f, g) ↦ D₁ f * D₂ g + D₂ f * D₁ g` spanned
by two derivations `D₁, D₂ : Derivation R P P`. -/
def symmMulBiderivation (D₁ D₂ : Derivation R P P) : P →ₗ[R] P →ₗ[R] P where
  toFun f := D₁ f • D₂.toLinearMap + D₂ f • D₁.toLinearMap
  map_add' _ _ := by
    ext g
    simp only [map_add, LinearMap.add_apply, LinearMap.smul_apply, Derivation.coeFn_coe,
      smul_eq_mul]
    ring
  map_smul' _ _ := by
    ext g
    simp only [RingHom.id_apply, LinearMap.add_apply, LinearMap.smul_apply, Derivation.coeFn_coe,
      Derivation.map_smul, smul_eq_mul]
    simp only [Algebra.smul_def]
    ring

/-- Evaluation formula for `PaperLib.Metriplectic.symmMulBiderivation`. -/
@[simp, grind =]
theorem symmMulBiderivation_apply (D₁ D₂ : Derivation R P P) (f g : P) :
    symmMulBiderivation D₁ D₂ f g = D₁ f * D₂ g + D₂ f * D₁ g := by
  rfl

/-- For any `D₁, D₂ : Derivation R P P`, `symmMulBiderivation D₁ D₂` is a symmetric
`R`-biderivation. -/
theorem isSymmBiderivation_symmMulBiderivation (D₁ D₂ : Derivation R P P) :
    IsSymmBiderivation (symmMulBiderivation D₁ D₂) := by
  refine ⟨fun f g ↦ by simp only [symmMulBiderivation_apply]; ring, fun f g h ↦ ?_⟩
  simp only [symmMulBiderivation_apply, Derivation.leibniz, smul_eq_mul]
  ring

/-- The zero bilinear map is a symmetric `R`-biderivation. -/
theorem isSymmBiderivation_zero : IsSymmBiderivation (0 : P →ₗ[R] P →ₗ[R] P) :=
  ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ by simp⟩

/-- The sum of two symmetric `R`-biderivations is a symmetric `R`-biderivation. -/
theorem IsSymmBiderivation.add {σ₁ σ₂ : P →ₗ[R] P →ₗ[R] P} (h₁ : IsSymmBiderivation σ₁)
    (h₂ : IsSymmBiderivation σ₂) : IsSymmBiderivation (σ₁ + σ₂) := by
  refine ⟨fun f g ↦ ?_, fun f g h ↦ ?_⟩
  · simp only [LinearMap.add_apply, h₁.symm f g, h₂.symm f g]
  · simp only [LinearMap.add_apply, h₁.leibniz_right, h₂.leibniz_right]
    ring

/-- Negating a symmetric `R`-biderivation yields a symmetric `R`-biderivation. -/
theorem IsSymmBiderivation.neg {σ : P →ₗ[R] P →ₗ[R] P} (hσ : IsSymmBiderivation σ) :
    IsSymmBiderivation (-σ) := by
  refine ⟨fun f g ↦ ?_, fun f g h ↦ ?_⟩
  · simp only [LinearMap.neg_apply, hσ.symm f g]
  · simp only [LinearMap.neg_apply, hσ.leibniz_right]
    ring

/-- The difference of two symmetric `R`-biderivations is a symmetric `R`-biderivation. -/
theorem IsSymmBiderivation.sub {σ₁ σ₂ : P →ₗ[R] P →ₗ[R] P} (h₁ : IsSymmBiderivation σ₁)
    (h₂ : IsSymmBiderivation σ₂) : IsSymmBiderivation (σ₁ - σ₂) := by
  refine ⟨fun f g ↦ ?_, fun f g h ↦ ?_⟩
  · simp only [LinearMap.sub_apply, h₁.symm f g, h₂.symm f g]
  · simp only [LinearMap.sub_apply, h₁.leibniz_right, h₂.leibniz_right]
    ring

/-- Scaling a symmetric `R`-biderivation by `r : R` yields a symmetric `R`-biderivation. -/
theorem IsSymmBiderivation.smul (r : R) {σ : P →ₗ[R] P →ₗ[R] P} (hσ : IsSymmBiderivation σ) :
    IsSymmBiderivation (r • σ) := by
  refine ⟨fun f g ↦ ?_, fun f g h ↦ ?_⟩
  · simp only [LinearMap.smul_apply, hσ.symm f g]
  · simp only [LinearMap.smul_apply]
    rw [hσ.leibniz_right, smul_add, smul_mul_assoc, mul_smul_comm]

/-- Scaling a symmetric `R`-biderivation by an algebra element `a : P` yields a symmetric
`R`-biderivation. -/
theorem IsSymmBiderivation.smul_algebra (a : P) {σ : P →ₗ[R] P →ₗ[R] P}
    (hσ : IsSymmBiderivation σ) : IsSymmBiderivation (a • σ) := by
  refine ⟨fun f g ↦ ?_, fun f g h ↦ ?_⟩
  · simp only [LinearMap.smul_apply, hσ.symm f g]
  · simp only [LinearMap.smul_apply, hσ.leibniz_right, smul_eq_mul]
    ring

end SymmBiderivation

/-! ### Algebraic metriplectic 4-brackets -/

section MetriplecticFourBracket
variable {R P : Type*} [CommRing R] [CommRing P] [Algebra R P]

/-- An `R`-quadrilinear map `M₄ : P →ₗ[R] P →ₗ[R] P →ₗ[R] P →ₗ[R] P` on a commutative
`R`-algebra `P` is an algebraic metriplectic 4-bracket if it satisfies antisymmetry in the first
and second pairs, pair-interchange symmetry, the algebraic first Bianchi identity, and the Leibniz
derivation rule in its first argument. -/
def IsMetriplecticFourBracket (M₄ : P →ₗ[R] P →ₗ[R] P →ₗ[R] P →ₗ[R] P) : Prop :=
  (∀ f k g n : P, M₄ f k g n = -M₄ k f g n) ∧
    (∀ f k g n : P, M₄ f k g n = -M₄ f k n g) ∧
    (∀ f k g n : P, M₄ f k g n = M₄ g n f k) ∧
    (∀ f k g n : P, M₄ f k g n + M₄ f g n k + M₄ f n k g = 0) ∧
    (∀ f h k g n : P, M₄ (f * h) k g n = f * M₄ h k g n + M₄ f k g n * h)

/-- Definitional unfolding of `PaperLib.Metriplectic.IsMetriplecticFourBracket`. -/
theorem isMetriplecticFourBracket_def (M₄ : P →ₗ[R] P →ₗ[R] P →ₗ[R] P →ₗ[R] P) :
    IsMetriplecticFourBracket M₄ =
      ((∀ f k g n : P, M₄ f k g n = -M₄ k f g n) ∧
        (∀ f k g n : P, M₄ f k g n = -M₄ f k n g) ∧
        (∀ f k g n : P, M₄ f k g n = M₄ g n f k) ∧
        (∀ f k g n : P, M₄ f k g n + M₄ f g n k + M₄ f n k g = 0) ∧
        (∀ f h k g n : P, M₄ (f * h) k g n = f * M₄ h k g n + M₄ f k g n * h)) := by
  rfl

/-- Characterization of `PaperLib.Metriplectic.IsMetriplecticFourBracket`. -/
@[grind =]
theorem isMetriplecticFourBracket_iff (M₄ : P →ₗ[R] P →ₗ[R] P →ₗ[R] P →ₗ[R] P) :
    IsMetriplecticFourBracket M₄ ↔
      (∀ f k g n : P, M₄ f k g n = -M₄ k f g n) ∧
        (∀ f k g n : P, M₄ f k g n = -M₄ f k n g) ∧
        (∀ f k g n : P, M₄ f k g n = M₄ g n f k) ∧
        (∀ f k g n : P, M₄ f k g n + M₄ f g n k + M₄ f n k g = 0) ∧
        (∀ f h k g n : P, M₄ (f * h) k g n = f * M₄ h k g n + M₄ f k g n * h) :=
  Iff.rfl

/-- Antisymmetry in the first pair of arguments of a metriplectic 4-bracket. -/
theorem IsMetriplecticFourBracket.antisymm_first {M₄ : P →ₗ[R] P →ₗ[R] P →ₗ[R] P →ₗ[R] P}
    (hM : IsMetriplecticFourBracket M₄) (f k g n : P) : M₄ f k g n = -M₄ k f g n :=
  hM.1 f k g n

/-- Antisymmetry in the second pair of arguments of a metriplectic 4-bracket. -/
theorem IsMetriplecticFourBracket.antisymm_second {M₄ : P →ₗ[R] P →ₗ[R] P →ₗ[R] P →ₗ[R] P}
    (hM : IsMetriplecticFourBracket M₄) (f k g n : P) : M₄ f k g n = -M₄ f k n g :=
  hM.2.1 f k g n

/-- Pair-interchange symmetry `M₄ f k g n = M₄ g n f k` of a metriplectic 4-bracket. -/
theorem IsMetriplecticFourBracket.swap_pairs {M₄ : P →ₗ[R] P →ₗ[R] P →ₗ[R] P →ₗ[R] P}
    (hM : IsMetriplecticFourBracket M₄) (f k g n : P) : M₄ f k g n = M₄ g n f k :=
  hM.2.2.1 f k g n

/-- Algebraic first Bianchi identity for a metriplectic 4-bracket. -/
theorem IsMetriplecticFourBracket.bianchi {M₄ : P →ₗ[R] P →ₗ[R] P →ₗ[R] P →ₗ[R] P}
    (hM : IsMetriplecticFourBracket M₄) (f k g n : P) :
    M₄ f k g n + M₄ f g n k + M₄ f n k g = 0 :=
  hM.2.2.2.1 f k g n

/-- First-slot Leibniz rule for a metriplectic 4-bracket. -/
theorem IsMetriplecticFourBracket.leibniz_first {M₄ : P →ₗ[R] P →ₗ[R] P →ₗ[R] P →ₗ[R] P}
    (hM : IsMetriplecticFourBracket M₄) (f h k g n : P) :
    M₄ (f * h) k g n = f * M₄ h k g n + M₄ f k g n * h :=
  hM.2.2.2.2 f h k g n

/-- Second-slot Leibniz rule for a metriplectic 4-bracket. -/
theorem IsMetriplecticFourBracket.leibniz_second {M₄ : P →ₗ[R] P →ₗ[R] P →ₗ[R] P →ₗ[R] P}
    (hM : IsMetriplecticFourBracket M₄) (f k h g n : P) :
    M₄ f (k * h) g n = k * M₄ f h g n + M₄ f k g n * h := by
  rw [hM.antisymm_first f (k * h), hM.leibniz_first, hM.antisymm_first k f, hM.antisymm_first h f]
  ring

/-- Third-slot Leibniz rule for a metriplectic 4-bracket. -/
theorem IsMetriplecticFourBracket.leibniz_third {M₄ : P →ₗ[R] P →ₗ[R] P →ₗ[R] P →ₗ[R] P}
    (hM : IsMetriplecticFourBracket M₄) (f k g h n : P) :
    M₄ f k (g * h) n = g * M₄ f k h n + M₄ f k g n * h := by
  rw [hM.swap_pairs, hM.leibniz_first, hM.swap_pairs h n f k, hM.swap_pairs g n f k]

/-- Fourth-slot Leibniz rule for a metriplectic 4-bracket. -/
theorem IsMetriplecticFourBracket.leibniz_fourth {M₄ : P →ₗ[R] P →ₗ[R] P →ₗ[R] P →ₗ[R] P}
    (hM : IsMetriplecticFourBracket M₄) (f k g n h : P) :
    M₄ f k g (n * h) = n * M₄ f k g h + M₄ f k g n * h := by
  rw [hM.swap_pairs, hM.leibniz_second, hM.swap_pairs f k g n, hM.swap_pairs f k g h]

/-- First-pair diagonal vanishing `M₄ f f g n = 0`, valid in arbitrary characteristic via
the Bianchi identity and pair symmetries. -/
theorem IsMetriplecticFourBracket.apply_self_first {M₄ : P →ₗ[R] P →ₗ[R] P →ₗ[R] P →ₗ[R] P}
    (hM : IsMetriplecticFourBracket M₄) (f g n : P) : M₄ f f g n = 0 := by
  have hb := hM.bianchi f f g n
  have hswap : M₄ f n f g = -M₄ f g n f := by
    rw [hM.swap_pairs f n f g, hM.antisymm_second f g f n]
  rw [hswap, add_neg_cancel_right] at hb
  exact hb

/-- Second-pair diagonal vanishing `M₄ f k g g = 0`, valid in arbitrary characteristic. -/
theorem IsMetriplecticFourBracket.apply_self_second {M₄ : P →ₗ[R] P →ₗ[R] P →ₗ[R] P →ₗ[R] P}
    (hM : IsMetriplecticFourBracket M₄) (f k g : P) : M₄ f k g g = 0 := by
  rw [hM.swap_pairs, hM.apply_self_first]

/-- Vanishing on `1` in the first argument of a metriplectic 4-bracket. -/
theorem IsMetriplecticFourBracket.apply_one_first {M₄ : P →ₗ[R] P →ₗ[R] P →ₗ[R] P →ₗ[R] P}
    (hM : IsMetriplecticFourBracket M₄) (k g n : P) : M₄ 1 k g n = 0 := by
  have h := hM.leibniz_first 1 1 k g n
  rw [one_mul, one_mul, mul_one] at h
  linear_combination -h

/-- Vanishing on `1` in the second argument of a metriplectic 4-bracket. -/
theorem IsMetriplecticFourBracket.apply_one_second {M₄ : P →ₗ[R] P →ₗ[R] P →ₗ[R] P →ₗ[R] P}
    (hM : IsMetriplecticFourBracket M₄) (f g n : P) : M₄ f 1 g n = 0 := by
  rw [hM.antisymm_first, hM.apply_one_first, neg_zero]

/-- Vanishing on `1` in the third argument of a metriplectic 4-bracket. -/
theorem IsMetriplecticFourBracket.apply_one_third {M₄ : P →ₗ[R] P →ₗ[R] P →ₗ[R] P →ₗ[R] P}
    (hM : IsMetriplecticFourBracket M₄) (f k n : P) : M₄ f k 1 n = 0 := by
  rw [hM.swap_pairs, hM.apply_one_first]

/-- Vanishing on `1` in the fourth argument of a metriplectic 4-bracket. -/
theorem IsMetriplecticFourBracket.apply_one_fourth {M₄ : P →ₗ[R] P →ₗ[R] P →ₗ[R] P →ₗ[R] P}
    (hM : IsMetriplecticFourBracket M₄) (f k g : P) : M₄ f k g 1 = 0 := by
  rw [hM.swap_pairs, hM.apply_one_second]

/-- Vanishing on scalars `algebraMap R P r` in the first argument. -/
theorem IsMetriplecticFourBracket.apply_algebraMap_first
    {M₄ : P →ₗ[R] P →ₗ[R] P →ₗ[R] P →ₗ[R] P} (hM : IsMetriplecticFourBracket M₄)
    (r : R) (k g n : P) : M₄ (algebraMap R P r) k g n = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, hM.apply_one_first, smul_zero]

/-- Vanishing on scalars `algebraMap R P r` in the second argument. -/
theorem IsMetriplecticFourBracket.apply_algebraMap_second
    {M₄ : P →ₗ[R] P →ₗ[R] P →ₗ[R] P →ₗ[R] P} (hM : IsMetriplecticFourBracket M₄)
    (f : P) (r : R) (g n : P) : M₄ f (algebraMap R P r) g n = 0 := by
  rw [hM.antisymm_first, hM.apply_algebraMap_first, neg_zero]

/-- Vanishing on scalars `algebraMap R P r` in the third argument. -/
theorem IsMetriplecticFourBracket.apply_algebraMap_third
    {M₄ : P →ₗ[R] P →ₗ[R] P →ₗ[R] P →ₗ[R] P} (hM : IsMetriplecticFourBracket M₄)
    (f k : P) (r : R) (n : P) : M₄ f k (algebraMap R P r) n = 0 := by
  rw [hM.swap_pairs, hM.apply_algebraMap_first]

/-- Vanishing on scalars `algebraMap R P r` in the fourth argument. -/
theorem IsMetriplecticFourBracket.apply_algebraMap_fourth
    {M₄ : P →ₗ[R] P →ₗ[R] P →ₗ[R] P →ₗ[R] P} (hM : IsMetriplecticFourBracket M₄)
    (f k g : P) (r : R) : M₄ f k g (algebraMap R P r) = 0 := by
  rw [hM.swap_pairs, hM.apply_algebraMap_second]

/-- The zero quadrilinear map is a metriplectic 4-bracket. -/
theorem isMetriplecticFourBracket_zero :
    IsMetriplecticFourBracket (0 : P →ₗ[R] P →ₗ[R] P →ₗ[R] P →ₗ[R] P) :=
  ⟨fun _ _ _ _ ↦ by simp, fun _ _ _ _ ↦ by simp, fun _ _ _ _ ↦ rfl,
    fun _ _ _ _ ↦ by simp, fun _ _ _ _ _ ↦ by simp⟩

/-- Negating a metriplectic 4-bracket yields a metriplectic 4-bracket. -/
theorem neg_isMetriplecticFourBracket {M₄ : P →ₗ[R] P →ₗ[R] P →ₗ[R] P →ₗ[R] P}
    (hM : IsMetriplecticFourBracket M₄) : IsMetriplecticFourBracket (-M₄) := by
  refine ⟨fun f k g n ↦ ?_, fun f k g n ↦ ?_, fun f k g n ↦ ?_, fun f k g n ↦ ?_,
    fun f h k g n ↦ ?_⟩
  · simp only [LinearMap.neg_apply, hM.antisymm_first f k g n]
  · simp only [LinearMap.neg_apply, hM.antisymm_second f k g n]
  · simp only [LinearMap.neg_apply, hM.swap_pairs f k g n]
  · simp only [LinearMap.neg_apply]
    linear_combination -hM.bianchi f k g n
  · simp only [LinearMap.neg_apply, hM.leibniz_first]
    ring

/-- Scaling a metriplectic 4-bracket by `r : R` yields a metriplectic 4-bracket. -/
theorem smul_isMetriplecticFourBracket (r : R) {M₄ : P →ₗ[R] P →ₗ[R] P →ₗ[R] P →ₗ[R] P}
    (hM : IsMetriplecticFourBracket M₄) : IsMetriplecticFourBracket (r • M₄) := by
  refine ⟨fun f k g n ↦ ?_, fun f k g n ↦ ?_, fun f k g n ↦ ?_, fun f k g n ↦ ?_,
    fun f h k g n ↦ ?_⟩
  · simp only [LinearMap.smul_apply, hM.antisymm_first f k g n, smul_neg]
  · simp only [LinearMap.smul_apply, hM.antisymm_second f k g n, smul_neg]
  · simp only [LinearMap.smul_apply, hM.swap_pairs f k g n]
  · simp only [LinearMap.smul_apply, ← smul_add, hM.bianchi f k g n, smul_zero]
  · simp only [LinearMap.smul_apply]
    rw [hM.leibniz_first, smul_add, smul_mul_assoc, mul_smul_comm]

/-- Scaling a metriplectic 4-bracket by an algebra element `a : P` yields a metriplectic
4-bracket. -/
theorem smul_algebra_isMetriplecticFourBracket (a : P)
    {M₄ : P →ₗ[R] P →ₗ[R] P →ₗ[R] P →ₗ[R] P} (hM : IsMetriplecticFourBracket M₄) :
    IsMetriplecticFourBracket (a • M₄) := by
  refine ⟨fun f k g n ↦ ?_, fun f k g n ↦ ?_, fun f k g n ↦ ?_, fun f k g n ↦ ?_,
    fun f h k g n ↦ ?_⟩
  · simp only [LinearMap.smul_apply, hM.antisymm_first f k g n, smul_neg]
  · simp only [LinearMap.smul_apply, hM.antisymm_second f k g n, smul_neg]
  · simp only [LinearMap.smul_apply, hM.swap_pairs f k g n]
  · simp only [LinearMap.smul_apply, ← smul_add, hM.bianchi f k g n, smul_zero]
  · simp only [LinearMap.smul_apply, hM.leibniz_first, smul_eq_mul]
    ring

/-- The sum of two metriplectic 4-brackets is a metriplectic 4-bracket. -/
theorem add_isMetriplecticFourBracket {M₁ M₂ : P →ₗ[R] P →ₗ[R] P →ₗ[R] P →ₗ[R] P}
    (h₁ : IsMetriplecticFourBracket M₁) (h₂ : IsMetriplecticFourBracket M₂) :
    IsMetriplecticFourBracket (M₁ + M₂) := by
  refine ⟨fun f k g n ↦ ?_, fun f k g n ↦ ?_, fun f k g n ↦ ?_, fun f k g n ↦ ?_,
    fun f h k g n ↦ ?_⟩
  · simp only [LinearMap.add_apply, h₁.antisymm_first f k g n, h₂.antisymm_first f k g n, neg_add]
  · simp only [LinearMap.add_apply, h₁.antisymm_second f k g n, h₂.antisymm_second f k g n, neg_add]
  · simp only [LinearMap.add_apply, h₁.swap_pairs f k g n, h₂.swap_pairs f k g n]
  · simp only [LinearMap.add_apply]
    linear_combination h₁.bianchi f k g n + h₂.bianchi f k g n
  · simp only [LinearMap.add_apply, h₁.leibniz_first, h₂.leibniz_first]
    ring

/-- Axiom redundancy over any commutative ring `R`: first-pair antisymmetry, pair exchange,
Bianchi identity, and first-slot Leibniz rule imply `IsMetriplecticFourBracket`. -/
theorem isMetriplecticFourBracket_of_antisymm_first_swap_pairs
    {M₄ : P →ₗ[R] P →ₗ[R] P →ₗ[R] P →ₗ[R] P}
    (h1 : ∀ f k g n : P, M₄ f k g n = -M₄ k f g n)
    (h3 : ∀ f k g n : P, M₄ f k g n = M₄ g n f k)
    (h4 : ∀ f k g n : P, M₄ f k g n + M₄ f g n k + M₄ f n k g = 0)
    (h5 : ∀ f h k g n : P, M₄ (f * h) k g n = f * M₄ h k g n + M₄ f k g n * h) :
    IsMetriplecticFourBracket M₄ :=
  ⟨h1, fun f k g n ↦ by rw [h3 f k g n, h1 g n f k, h3 n g f k], h3, h4, h5⟩

private lemma two_mul_sub_swap_pairs_eq_zero {M₄ : P →ₗ[R] P →ₗ[R] P →ₗ[R] P →ₗ[R] P}
    (h1 : ∀ f k g n : P, M₄ f k g n = -M₄ k f g n)
    (h2 : ∀ f k g n : P, M₄ f k g n = -M₄ f k n g)
    (h4 : ∀ f k g n : P, M₄ f k g n + M₄ f g n k + M₄ f n k g = 0) (f k g n : P) :
    (M₄ f k g n - M₄ g n f k) + (M₄ f k g n - M₄ g n f k) = 0 := by
  have hb1 := h4 f k g n
  have hb2 := h4 k f n g
  have hb3 := h4 g n f k
  have hb4 := h4 n g k f
  have e1 : M₄ k f n g = M₄ f k g n := by rw [h1 k f n g, h2 f k n g, neg_neg]
  have e2 : M₄ n g k f = M₄ g n f k := by rw [h1 n g k f, h2 g n k f, neg_neg]
  have e3 : M₄ f g n k = M₄ g f k n := by rw [h1 f g n k, h2 g f n k, neg_neg]
  have e4 : M₄ f n k g = M₄ n f g k := by rw [h1 f n k g, h2 n f k g, neg_neg]
  have e5 : M₄ k n g f = M₄ n k f g := by rw [h1 k n g f, h2 n k g f, neg_neg]
  have e6 : M₄ k g f n = M₄ g k n f := by rw [h1 k g f n, h2 g k f n, neg_neg]
  linear_combination hb1 + hb2 - hb3 - hb4 - e1 + e2 - e3 - e4 - e5 - e6

/-- Axiom redundancy under `[Module ℚ P]`: antisymmetry in both pairs, the Bianchi identity, and
first-slot Leibniz rule imply `IsMetriplecticFourBracket`. -/
theorem isMetriplecticFourBracket_of_antisymm_first_antisymm_second [Module ℚ P]
    {M₄ : P →ₗ[R] P →ₗ[R] P →ₗ[R] P →ₗ[R] P}
    (h1 : ∀ f k g n : P, M₄ f k g n = -M₄ k f g n)
    (h2 : ∀ f k g n : P, M₄ f k g n = -M₄ f k n g)
    (h4 : ∀ f k g n : P, M₄ f k g n + M₄ f g n k + M₄ f n k g = 0)
    (h5 : ∀ f h k g n : P, M₄ (f * h) k g n = f * M₄ h k g n + M₄ f k g n * h) :
    IsMetriplecticFourBracket M₄ := by
  refine ⟨h1, h2, fun f k g n ↦ ?_, h4, h5⟩
  have h2z := two_mul_sub_swap_pairs_eq_zero h1 h2 h4 f k g n
  let half : P := (1 / 2 : ℚ) • (1 : P)
  have hhalf : half + half = 1 := by
    dsimp [half]
    rw [← add_smul, show (1 / 2 : ℚ) + (1 / 2 : ℚ) = 1 by norm_num, one_smul]
  have hsub : M₄ f k g n - M₄ g n f k = 0 := by
    calc
      M₄ f k g n - M₄ g n f k = (1 : P) * (M₄ f k g n - M₄ g n f k) := (one_mul _).symm
      _ = (half + half) * (M₄ f k g n - M₄ g n f k) := by rw [hhalf]
      _ = half * ((M₄ f k g n - M₄ g n f k) + (M₄ f k g n - M₄ g n f k)) := by ring
      _ = 0 := by rw [h2z, mul_zero]
  exact sub_eq_zero.mp hsub

/-- Axiom redundancy under `[Invertible (2 : P)]`: antisymmetry in both pairs, the Bianchi
identity, and first-slot Leibniz rule imply `IsMetriplecticFourBracket`. -/
theorem isMetriplecticFourBracket_of_antisymm_first_antisymm_second_of_invertible
    [Invertible (2 : P)] {M₄ : P →ₗ[R] P →ₗ[R] P →ₗ[R] P →ₗ[R] P}
    (h1 : ∀ f k g n : P, M₄ f k g n = -M₄ k f g n)
    (h2 : ∀ f k g n : P, M₄ f k g n = -M₄ f k n g)
    (h4 : ∀ f k g n : P, M₄ f k g n + M₄ f g n k + M₄ f n k g = 0)
    (h5 : ∀ f h k g n : P, M₄ (f * h) k g n = f * M₄ h k g n + M₄ f k g n * h) :
    IsMetriplecticFourBracket M₄ := by
  refine ⟨h1, h2, fun f k g n ↦ ?_, h4, h5⟩
  have h2z := two_mul_sub_swap_pairs_eq_zero h1 h2 h4 f k g n
  have hsub : M₄ f k g n - M₄ g n f k = 0 := by
    calc
      M₄ f k g n - M₄ g n f k = (⅟(2 : P) * 2) * (M₄ f k g n - M₄ g n f k) := by
            rw [invOf_mul_self, one_mul]
      _ = ⅟(2 : P) * ((M₄ f k g n - M₄ g n f k) + (M₄ f k g n - M₄ g n f k)) := by
            rw [mul_assoc, two_mul]
      _ = 0 := by rw [h2z, mul_zero]
  exact sub_eq_zero.mp hsub

/-- A quadrilinear map `M₄` satisfies `IsNonnegMetriplecticFourBracket` when `0 ≤ M₄ f g f g`
for all `f, g : P`. -/
def IsNonnegMetriplecticFourBracket [LE P]
    (M₄ : P →ₗ[R] P →ₗ[R] P →ₗ[R] P →ₗ[R] P) : Prop :=
  ∀ f g : P, 0 ≤ M₄ f g f g

/-- Definitional unfolding of `PaperLib.Metriplectic.IsNonnegMetriplecticFourBracket`. -/
theorem isNonnegMetriplecticFourBracket_def [LE P]
    (M₄ : P →ₗ[R] P →ₗ[R] P →ₗ[R] P →ₗ[R] P) :
    IsNonnegMetriplecticFourBracket M₄ = (∀ f g : P, 0 ≤ M₄ f g f g) := by
  rfl

/-- Characterization of `PaperLib.Metriplectic.IsNonnegMetriplecticFourBracket`. -/
@[grind =]
theorem isNonnegMetriplecticFourBracket_iff [LE P]
    (M₄ : P →ₗ[R] P →ₗ[R] P →ₗ[R] P →ₗ[R] P) :
    IsNonnegMetriplecticFourBracket M₄ ↔ ∀ f g : P, 0 ≤ M₄ f g f g :=
  Iff.rfl

/-- Diagonal-pair nonnegativity `0 ≤ M₄ f g f g` for a nonnegative metriplectic 4-bracket. -/
theorem IsNonnegMetriplecticFourBracket.nonneg [LE P]
    {M₄ : P →ₗ[R] P →ₗ[R] P →ₗ[R] P →ₗ[R] P} (hM : IsNonnegMetriplecticFourBracket M₄)
    (f g : P) : 0 ≤ M₄ f g f g :=
  hM f g

/-- Pointwise diagonal-pair nonnegativity `∀ f g x, 0 ≤ M₄ f g f g x` on an algebra of scalar
functions `C^∞⟮I, M; ℝ⟯` (or any function space `[FunLike P X β]`). -/
def IsPointwiseNonnegMetriplecticFourBracket {X β : Type*} [Zero β] [LE β] [FunLike P X β]
    (M₄ : P →ₗ[R] P →ₗ[R] P →ₗ[R] P →ₗ[R] P) : Prop :=
  ∀ f g : P, ∀ x : X, 0 ≤ M₄ f g f g x

/-- Definitional unfolding of `PaperLib.Metriplectic.IsPointwiseNonnegMetriplecticFourBracket`. -/
theorem isPointwiseNonnegMetriplecticFourBracket_def {X β : Type*} [Zero β] [LE β]
    [FunLike P X β] (M₄ : P →ₗ[R] P →ₗ[R] P →ₗ[R] P →ₗ[R] P) :
    IsPointwiseNonnegMetriplecticFourBracket (X := X) (β := β) M₄ =
      (∀ f g : P, ∀ x : X, 0 ≤ M₄ f g f g x) := by
  rfl

/-- Characterization of `PaperLib.Metriplectic.IsPointwiseNonnegMetriplecticFourBracket`. -/
@[grind =]
theorem isPointwiseNonnegMetriplecticFourBracket_iff {X β : Type*} [Zero β] [LE β]
    [FunLike P X β] (M₄ : P →ₗ[R] P →ₗ[R] P →ₗ[R] P →ₗ[R] P) :
    IsPointwiseNonnegMetriplecticFourBracket (X := X) (β := β) M₄ ↔
      ∀ f g : P, ∀ x : X, 0 ≤ M₄ f g f g x :=
  Iff.rfl

/-- Pointwise diagonal-pair nonnegativity `0 ≤ M₄ f g f g x`. -/
theorem IsPointwiseNonnegMetriplecticFourBracket.nonneg {X β : Type*} [Zero β] [LE β]
    [FunLike P X β] {M₄ : P →ₗ[R] P →ₗ[R] P →ₗ[R] P →ₗ[R] P}
    (hM : IsPointwiseNonnegMetriplecticFourBracket (X := X) (β := β) M₄)
    (f g : P) (x : X) : 0 ≤ M₄ f g f g x :=
  hM f g x

end MetriplecticFourBracket

/-! ### Covariant Kulkarni–Nomizu product of biderivations -/

section KulkarniNomizuBiderivation
variable {R P : Type*} [CommRing R] [CommRing P] [Algebra R P]

/-- Covariant Kulkarni–Nomizu product of two `R`-bilinear maps `σ, μ : P →ₗ[R] P →ₗ[R] P`:
`(σ ⊙ μ)(f, k, g, n) = σ f g * μ k n - σ f n * μ k g + μ f g * σ k n - μ f n * σ k g`. -/
def kulkarniNomizuBiderivation (σ μ : P →ₗ[R] P →ₗ[R] P) :
    P →ₗ[R] P →ₗ[R] P →ₗ[R] P →ₗ[R] P :=
  LinearMap.mk₂ R
    (fun f k ↦ LinearMap.mk₂ R
      (fun g n ↦ σ f g * μ k n - σ f n * μ k g + μ f g * σ k n - μ f n * σ k g)
      (fun _ _ _ ↦ by simp only [map_add]; ring)
      (fun _ _ _ ↦ by
        simp only [map_smul]
        simp only [Algebra.smul_def]
        ring)
      (fun _ _ _ ↦ by simp only [map_add]; ring)
      (fun _ _ _ ↦ by
        simp only [map_smul]
        simp only [Algebra.smul_def]
        ring))
    (fun _ _ _ ↦ by ext; simp only [map_add, LinearMap.add_apply, LinearMap.mk₂_apply]; ring)
    (fun _ _ _ ↦ by
      ext
      simp only [map_smul, LinearMap.smul_apply, LinearMap.mk₂_apply]
      simp only [Algebra.smul_def]
      ring)
    (fun _ _ _ ↦ by ext; simp only [map_add, LinearMap.add_apply, LinearMap.mk₂_apply]; ring)
    (fun _ _ _ ↦ by
      ext
      simp only [map_smul, LinearMap.smul_apply, LinearMap.mk₂_apply]
      simp only [Algebra.smul_def]
      ring)

/-- Definitional formula for `PaperLib.Metriplectic.kulkarniNomizuBiderivation`. -/
theorem kulkarniNomizuBiderivation_def (σ μ : P →ₗ[R] P →ₗ[R] P) (f k g n : P) :
    kulkarniNomizuBiderivation σ μ f k g n =
      σ f g * μ k n - σ f n * μ k g + μ f g * σ k n - μ f n * σ k g := by
  rfl

/-- Evaluation formula for `PaperLib.Metriplectic.kulkarniNomizuBiderivation`. -/
@[simp, grind =]
theorem kulkarniNomizuBiderivation_apply (σ μ : P →ₗ[R] P →ₗ[R] P) (f k g n : P) :
    kulkarniNomizuBiderivation σ μ f k g n =
      σ f g * μ k n - σ f n * μ k g + μ f g * σ k n - μ f n * σ k g := by
  rfl

/-- Commutativity `kulkarniNomizuBiderivation σ μ = kulkarniNomizuBiderivation μ σ`. -/
theorem kulkarniNomizuBiderivation_comm (σ μ : P →ₗ[R] P →ₗ[R] P) :
    kulkarniNomizuBiderivation σ μ = kulkarniNomizuBiderivation μ σ := by
  ext f k g n
  simp only [kulkarniNomizuBiderivation_apply]
  ring

/-- The covariant Kulkarni–Nomizu product of two symmetric `R`-biderivations is a metriplectic
4-bracket. -/
theorem IsSymmBiderivation.isMetriplecticFourBracket_kulkarniNomizuBiderivation
    {σ μ : P →ₗ[R] P →ₗ[R] P} (hσ : IsSymmBiderivation σ) (hμ : IsSymmBiderivation μ) :
    IsMetriplecticFourBracket (kulkarniNomizuBiderivation σ μ) := by
  refine ⟨fun f k g n ↦ ?_, fun f k g n ↦ ?_, fun f k g n ↦ ?_, fun f k g n ↦ ?_,
    fun f h k g n ↦ ?_⟩
  · simp only [kulkarniNomizuBiderivation_apply]; ring
  · simp only [kulkarniNomizuBiderivation_apply]; ring
  · simp only [kulkarniNomizuBiderivation_apply]
    rw [hσ.symm g f, hσ.symm n k, hσ.symm g k, hσ.symm n f,
      hμ.symm n k, hμ.symm g f, hμ.symm n f, hμ.symm g k]
    ring
  · simp only [kulkarniNomizuBiderivation_apply]
    rw [hσ.symm f g, hσ.symm f n, hσ.symm f k, hσ.symm k g, hσ.symm k n, hσ.symm g n,
      hμ.symm f g, hμ.symm f n, hμ.symm f k, hμ.symm k g, hμ.symm k n, hμ.symm g n]
    ring
  · simp only [kulkarniNomizuBiderivation_apply, hσ.leibniz_left, hμ.leibniz_left]
    ring

/-- Pointwise sign comparison with `LinearMap.BilinForm.kulkarniNomizu`: our metriplectic
sign convention is `-kulkarniNomizu`. -/
theorem BilinForm.kulkarniNomizu_eq_neg_biderivationForm {V : Type*} [AddCommGroup V] [Module R V]
    (h k : LinearMap.BilinForm R V) (x y z w : V) :
    h x z * k y w - h x w * k y z + k x z * h y w - k x w * h y z =
      -LinearMap.BilinForm.kulkarniNomizu h k x y z w := by
  rw [LinearMap.BilinForm.kulkarniNomizu_apply]
  ring

/-- Pushing `kulkarniNomizuBiderivation σ μ` forward through an `R`-algebra character
`χ : P →ₐ[R] R` recovers `-LinearMap.BilinForm.kulkarniNomizu` of the induced scalar bilinear
forms. -/
theorem map_kulkarniNomizuBiderivation_eq_neg_kulkarniNomizu (χ : P →ₐ[R] R)
    (σ μ : P →ₗ[R] P →ₗ[R] P) (f k g n : P) :
    let h : LinearMap.BilinForm R P :=
      LinearMap.mk₂ R (fun a b ↦ χ (σ a b))
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    let l : LinearMap.BilinForm R P :=
      LinearMap.mk₂ R (fun a b ↦ χ (μ a b))
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    χ (kulkarniNomizuBiderivation σ μ f k g n) =
      -LinearMap.BilinForm.kulkarniNomizu h l f k g n := by
  simp only [kulkarniNomizuBiderivation_apply, LinearMap.BilinForm.kulkarniNomizu_apply,
    LinearMap.mk₂_apply, map_sub, map_add, map_mul]
  ring

/-- Self-product nonnegativity over any ordered commutative ring `P`: when `σ` is symmetric and
satisfies `(σ f g) ^ 2 ≤ σ f f * σ g g`, `kulkarniNomizuBiderivation σ σ` is nonnegative. -/
theorem IsSymmBiderivation.isNonnegMetriplecticFourBracket_kulkarniNomizuBiderivation_self
    [PartialOrder P] [IsOrderedRing P] {σ : P →ₗ[R] P →ₗ[R] P} (hσ : IsSymmBiderivation σ)
    (hcs : ∀ f g : P, (σ f g) ^ 2 ≤ σ f f * σ g g) :
    IsNonnegMetriplecticFourBracket (kulkarniNomizuBiderivation σ σ) := by
  intro f g
  have hval : kulkarniNomizuBiderivation σ σ f g f g = 2 * (σ f f * σ g g - (σ f g) ^ 2) := by
    rw [kulkarniNomizuBiderivation_apply, hσ.symm g f]
    ring
  rw [hval]
  exact mul_nonneg zero_le_two (sub_nonneg.mpr (hcs f g))

private lemma kulkarniNomizu_diag_nonneg_of_cs {A : Type*} [CommRing A] [LinearOrder A]
    [IsStrictOrderedRing A] {a b c p q r : A}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hp : 0 ≤ p) (hr : 0 ≤ r)
    (hcs1 : b ^ 2 ≤ a * c) (hcs2 : q ^ 2 ≤ p * r) :
    0 ≤ a * r + c * p - 2 * (b * q) := by
  rw [sub_nonneg]
  have hsum : 0 ≤ a * r + c * p := add_nonneg (mul_nonneg ha hr) (mul_nonneg hc hp)
  have hsq : (2 * (b * q)) ^ 2 ≤ (a * r + c * p) ^ 2 := by
    have hprod : 4 * b ^ 2 * q ^ 2 ≤ 4 * (a * c) * (p * r) := by
      have _hc1 : 0 ≤ 4 * b ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
      have _hc2 : 0 ≤ 4 * (p * r) := mul_nonneg (by norm_num) (mul_nonneg hp hr)
      nlinarith
    have hamgm : 4 * (a * c) * (p * r) ≤ (a * r + c * p) ^ 2 := by
      nlinarith [sq_nonneg (a * r - c * p)]
    calc
      (2 * (b * q)) ^ 2 = 4 * b ^ 2 * q ^ 2 := by ring
      _ ≤ 4 * (a * c) * (p * r) := hprod
      _ ≤ (a * r + c * p) ^ 2 := hamgm
  rcases le_total (2 * (b * q)) 0 with hneg | _hpos
  · exact hneg.trans hsum
  · nlinarith

/-- Two-factor nonnegativity over a linearly ordered strict ordered ring `P`: for any two
positive-semidefinite symmetric biderivations `σ, μ` satisfying Cauchy–Schwarz,
`kulkarniNomizuBiderivation σ μ` is nonnegative. -/
theorem IsSymmBiderivation.isNonnegMetriplecticFourBracket_kulkarniNomizuBiderivation
    [LinearOrder P] [IsStrictOrderedRing P] {σ μ : P →ₗ[R] P →ₗ[R] P}
    (hσ : IsSymmBiderivation σ) (hμ : IsSymmBiderivation μ)
    (hσ_nonneg : ∀ f : P, 0 ≤ σ f f) (hμ_nonneg : ∀ f : P, 0 ≤ μ f f)
    (hσ_cs : ∀ f g : P, (σ f g) ^ 2 ≤ σ f f * σ g g)
    (hμ_cs : ∀ f g : P, (μ f g) ^ 2 ≤ μ f f * μ g g) :
    IsNonnegMetriplecticFourBracket (kulkarniNomizuBiderivation σ μ) := by
  intro f g
  have hval : kulkarniNomizuBiderivation σ μ f g f g =
      σ f f * μ g g + σ g g * μ f f - 2 * (σ f g * μ f g) := by
    rw [kulkarniNomizuBiderivation_apply, hσ.symm g f, hμ.symm g f]
    ring
  rw [hval]
  exact kulkarniNomizu_diag_nonneg_of_cs (hσ_nonneg f) (hσ_nonneg g) (hμ_nonneg f)
    (hμ_nonneg g) (hσ_cs f g) (hμ_cs f g)

/-- Pointwise two-factor nonnegativity on an algebra of real-valued functions: for any two
pointwise positive-semidefinite symmetric biderivations `σ, μ` satisfying pointwise
Cauchy–Schwarz, `kulkarniNomizuBiderivation σ μ` is pointwise nonnegative. -/
theorem IsSymmBiderivation.isPointwiseNonneg_kulkarniNomizuBiderivation
    {X : Type*} [FunLike P X ℝ] {σ μ : P →ₗ[R] P →ₗ[R] P}
    (hσ : IsSymmBiderivation σ) (hμ : IsSymmBiderivation μ)
    (hσ_nonneg : ∀ f : P, ∀ x : X, 0 ≤ σ f f x)
    (hμ_nonneg : ∀ f : P, ∀ x : X, 0 ≤ μ f f x)
    (hσ_cs : ∀ f g : P, ∀ x : X, (σ f g x) ^ 2 ≤ σ f f x * σ g g x)
    (hμ_cs : ∀ f g : P, ∀ x : X, (μ f g x) ^ 2 ≤ μ f f x * μ g g x)
    (hmul : ∀ a b : P, ∀ x : X, (a * b) x = a x * b x)
    (hadd : ∀ a b : P, ∀ x : X, (a + b) x = a x + b x)
    (hsub : ∀ a b : P, ∀ x : X, (a - b) x = a x - b x) :
    IsPointwiseNonnegMetriplecticFourBracket (X := X) (β := ℝ)
      (kulkarniNomizuBiderivation σ μ) := by
  intro f g x
  have hval : kulkarniNomizuBiderivation σ μ f g f g x =
      σ f f x * μ g g x + σ g g x * μ f f x - 2 * (σ f g x * μ f g x) := by
    rw [kulkarniNomizuBiderivation_apply, hσ.symm g f, hμ.symm g f, hsub, hadd, hsub,
      hmul, hmul, hmul, hmul]
    ring
  rw [hval]
  exact kulkarniNomizu_diag_nonneg_of_cs (hσ_nonneg f x) (hσ_nonneg g x) (hμ_nonneg f x)
    (hμ_nonneg g x) (hσ_cs f g x) (hμ_cs f g x)

end KulkarniNomizuBiderivation

/-! ### Smooth metriplectic vector fields and thermodynamic laws -/

section MetriplecticFlow

/-- The algebraic metriplectic derivation `g ↦ B g H + M₄ g H S H` associated to a Poisson
bracket `B`, a metriplectic 4-bracket `M₄`, a Hamiltonian `H`, and an entropy `S`. -/
def metriplecticDerivation {R P : Type*} [CommRing R] [CommRing P] [Algebra R P]
    {B : P →ₗ[R] P →ₗ[R] P} {M₄ : P →ₗ[R] P →ₗ[R] P →ₗ[R] P →ₗ[R] P}
    (hB : B.IsPoissonBracket) (hM : IsMetriplecticFourBracket M₄) (H S : P) :
    Derivation R P P :=
  Derivation.mk'
    { toFun := fun g ↦ B g H + M₄ g H S H
      map_add' := fun g₁ g₂ ↦ by
        simp only [map_add, LinearMap.add_apply]
        abel
      map_smul' := fun r g ↦ by
        simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply, smul_add] }
    fun g₁ g₂ ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul, hB.leibniz_left, hM.leibniz_first]
      ring

/-- Definitional formula for `PaperLib.Metriplectic.metriplecticDerivation`. -/
theorem metriplecticDerivation_def {R P : Type*} [CommRing R] [CommRing P] [Algebra R P]
    {B : P →ₗ[R] P →ₗ[R] P} {M₄ : P →ₗ[R] P →ₗ[R] P →ₗ[R] P →ₗ[R] P}
    (hB : B.IsPoissonBracket) (hM : IsMetriplecticFourBracket M₄) (H S : P) :
    (metriplecticDerivation hB hM H S).toLinearMap =
      { toFun := fun g ↦ B g H + M₄ g H S H
        map_add' := fun g₁ g₂ ↦ by simp only [map_add, LinearMap.add_apply]; abel
        map_smul' := fun r g ↦ by
          simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply, smul_add] } := by
  rfl

/-- Pointwise evaluation formula for `PaperLib.Metriplectic.metriplecticDerivation`. -/
@[simp, grind =]
theorem metriplecticDerivation_apply {R P : Type*} [CommRing R] [CommRing P] [Algebra R P]
    {B : P →ₗ[R] P →ₗ[R] P} {M₄ : P →ₗ[R] P →ₗ[R] P →ₗ[R] P →ₗ[R] P}
    (hB : B.IsPoissonBracket) (hM : IsMetriplecticFourBracket M₄) (H S g : P) :
    metriplecticDerivation hB hM H S g = B g H + M₄ g H S H := by
  rfl

variable {E H₀ M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H₀] {I : ModelWithCorners ℝ E H₀} [TopologicalSpace M] [ChartedSpace H₀ M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {B : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯}
  {M₄ : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ]
    C^∞⟮I, M; ℝ⟯}

/-- The smooth metriplectic vector field on `M` induced by `metriplecticDerivation hB hM H S` via
`TauCeti.derivationEquivSmoothVectorField`. -/
noncomputable def metriplecticVectorField (hB : B.IsPoissonBracket)
    (hM : IsMetriplecticFourBracket M₄) (H S : C^∞⟮I, M; ℝ⟯) :
    Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
  derivationEquivSmoothVectorField (metriplecticDerivation hB hM H S)

/-- Definitional formula for `PaperLib.Metriplectic.metriplecticVectorField`. -/
theorem metriplecticVectorField_def (hB : B.IsPoissonBracket) (hM : IsMetriplecticFourBracket M₄)
    (H S : C^∞⟮I, M; ℝ⟯) :
    metriplecticVectorField hB hM H S =
      derivationEquivSmoothVectorField (metriplecticDerivation hB hM H S) := by
  rfl

/-- Differentiating a smooth observable `f` along `metriplecticVectorField hB hM H S` yields
`B f H x + M₄ f H S H x`. -/
@[grind =]
theorem mvfderiv_metriplecticVectorField (hB : B.IsPoissonBracket)
    (hM : IsMetriplecticFourBracket M₄) (H S f : C^∞⟮I, M; ℝ⟯) (x : M) :
    mvfderiv I f x (metriplecticVectorField hB hM H S x) = B f H x + M₄ f H S H x := by
  rw [metriplecticVectorField_def, Derivation.derivationEquivSmoothVectorField_apply_apply,
    Derivation.mvfderiv_vectorField, metriplecticDerivation_apply]
  rfl

/-- **First Law of Thermodynamics (pointwise)**: the Hamiltonian `H` has vanishing derivative along
its metriplectic vector field `metriplecticVectorField hB hM H S`. -/
theorem mvfderiv_self_metriplecticVectorField (hB : B.IsPoissonBracket)
    (hM : IsMetriplecticFourBracket M₄) (H S : C^∞⟮I, M; ℝ⟯) (x : M) :
    mvfderiv I H x (metriplecticVectorField hB hM H S x) = 0 := by
  rw [mvfderiv_metriplecticVectorField, hB.apply_self H, hM.apply_self_first H S H]
  simp

/-- **First Law of Thermodynamics (along integral curves)**: along any integral curve `γ` of
`metriplecticVectorField hB hM H S` on a preconnected time set `s`, the Hamiltonian `H` is
constant. -/
theorem apply_eq_of_isMIntegralCurveOn_metriplecticVectorField
    (hB : B.IsPoissonBracket) (hM : IsMetriplecticFourBracket M₄) (H S : C^∞⟮I, M; ℝ⟯)
    {γ : ℝ → M} {s : Set ℝ} (hs : IsPreconnected s)
    (hγ : IsMIntegralCurveOn γ (metriplecticVectorField hB hM H S) s) {t₀ t : ℝ}
    (ht₀ : t₀ ∈ s) (ht : t ∈ s) : H (γ t) = H (γ t₀) :=
  hγ.apply_eq_of_mvfderiv_apply_eq_zero hs
    (fun u _ ↦ H.contMDiff.mdifferentiableAt (by simp))
    (fun u _ ↦ mvfderiv_self_metriplecticVectorField hB hM H S (γ u)) ht₀ ht

/-- **First Law of Thermodynamics (global integral curves)**: along any global integral curve `γ`
of `metriplecticVectorField hB hM H S`, `H (γ t) = H (γ t₀)` for all `t₀, t : ℝ`. -/
theorem apply_eq_of_isMIntegralCurve_metriplecticVectorField
    (hB : B.IsPoissonBracket) (hM : IsMetriplecticFourBracket M₄) (H S : C^∞⟮I, M; ℝ⟯)
    {γ : ℝ → M} (hγ : IsMIntegralCurve γ (metriplecticVectorField hB hM H S)) (t₀ t : ℝ) :
    H (γ t) = H (γ t₀) :=
  apply_eq_of_isMIntegralCurveOn_metriplecticVectorField hB hM H S isPreconnected_univ
    (hγ.isMIntegralCurveOn Set.univ) (Set.mem_univ t₀) (Set.mem_univ t)

/-- **Second Law of Thermodynamics (entropy production formula)**: if `S ∈ hB.poissonCenter`, the
derivative of `S` along `metriplecticVectorField hB hM H S` equals `M₄ S H S H`. -/
theorem mvfderiv_casimir_metriplecticVectorField (hB : B.IsPoissonBracket)
    (hM : IsMetriplecticFourBracket M₄) (H : C^∞⟮I, M; ℝ⟯) {S : C^∞⟮I, M; ℝ⟯}
    (hS : S ∈ hB.poissonCenter) (x : M) :
    mvfderiv I S x (metriplecticVectorField hB hM H S x) = M₄ S H S H x := by
  rw [mvfderiv_metriplecticVectorField, hB.mem_poissonCenter_iff.mp hS H]
  simp

/-- **Second Law of Thermodynamics (pointwise nonnegativity)**: if `S ∈ hB.poissonCenter` and
`0 ≤ M₄ S H S H x`, then `0 ≤ mvfderiv I S x (metriplecticVectorField hB hM H S x)`. -/
theorem mvfderiv_casimir_metriplecticVectorField_nonneg (hB : B.IsPoissonBracket)
    (hM : IsMetriplecticFourBracket M₄) (H : C^∞⟮I, M; ℝ⟯) {S : C^∞⟮I, M; ℝ⟯}
    (hS : S ∈ hB.poissonCenter) {x : M} (hpos : 0 ≤ M₄ S H S H x) :
    0 ≤ mvfderiv I S x (metriplecticVectorField hB hM H S x) := by
  rwa [mvfderiv_casimir_metriplecticVectorField hB hM H hS x]

/-- **Second Law of Thermodynamics (monotonicity along integral curves)**: if `S ∈ hB.poissonCenter`
and `0 ≤ M₄ S H S H (γ t)` along an integral curve `γ` on a preconnected time set `s`, then `S ∘ γ`
is monotonically nondecreasing on `s`. -/
theorem monotoneOn_casimir_of_isMIntegralCurveOn_metriplecticVectorField
    (hB : B.IsPoissonBracket) (hM : IsMetriplecticFourBracket M₄) (H : C^∞⟮I, M; ℝ⟯)
    {S : C^∞⟮I, M; ℝ⟯} (hS : S ∈ hB.poissonCenter)
    {γ : ℝ → M} {s : Set ℝ} (hs : IsPreconnected s)
    (hγ : IsMIntegralCurveOn γ (metriplecticVectorField hB hM H S) s)
    (hpos : ∀ t ∈ s, 0 ≤ M₄ S H S H (γ t)) :
    MonotoneOn (S ∘ γ) s := by
  have hd : ∀ t ∈ s, HasDerivWithinAt (S ∘ γ) (M₄ S H S H (γ t)) s t := fun t ht ↦ by
    have hcurve := TauCeti.Manifold.hasDerivWithinAt_comp_curve
      (S.contMDiff.mdifferentiableAt (by simp)) (hγ t ht)
    rwa [mvfderiv_casimir_metriplecticVectorField hB hM H hS (γ t)] at hcurve
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t ↦ M₄ S H S H (γ t))
    (Real.convex_iff_isPreconnected.mpr hs)
    (fun t ht ↦ (hd t ht).continuousWithinAt) ?_ ?_
  · intro t ht
    exact (hd t (interior_subset ht)).mono interior_subset
  · intro t ht
    exact hpos t (interior_subset ht)

/-- **Second Law of Thermodynamics (nonnegative 4-bracket specialization)**: along any integral
curve on a preconnected time set `s`, a Casimir entropy `S ∈ hB.poissonCenter` is nondecreasing
whenever `IsPointwiseNonnegMetriplecticFourBracket M₄`. -/
theorem monotoneOn_casimir_of_isNonnegMetriplecticFourBracket
    (hB : B.IsPoissonBracket) (hM : IsMetriplecticFourBracket M₄)
    (hM_nonneg : IsPointwiseNonnegMetriplecticFourBracket M₄) (H : C^∞⟮I, M; ℝ⟯)
    {S : C^∞⟮I, M; ℝ⟯} (hS : S ∈ hB.poissonCenter)
    {γ : ℝ → M} {s : Set ℝ} (hs : IsPreconnected s)
    (hγ : IsMIntegralCurveOn γ (metriplecticVectorField hB hM H S) s) :
    MonotoneOn (S ∘ γ) s :=
  monotoneOn_casimir_of_isMIntegralCurveOn_metriplecticVectorField hB hM H hS hs hγ
    fun t _ ↦ hM_nonneg.nonneg S H (γ t)

/-- **Second Law of Thermodynamics (global integral curves)**: if `S ∈ hB.poissonCenter` and
`0 ≤ M₄ S H S H (γ t)` for all `t`, then `S ∘ γ` is globally monotone. -/
theorem monotone_casimir_of_isMIntegralCurve_metriplecticVectorField
    (hB : B.IsPoissonBracket) (hM : IsMetriplecticFourBracket M₄) (H : C^∞⟮I, M; ℝ⟯)
    {S : C^∞⟮I, M; ℝ⟯} (hS : S ∈ hB.poissonCenter) {γ : ℝ → M}
    (hγ : IsMIntegralCurve γ (metriplecticVectorField hB hM H S))
    (hpos : ∀ t, 0 ≤ M₄ S H S H (γ t)) : Monotone (S ∘ γ) :=
  monotone_iff_forall_lt.mpr fun _ _ hab ↦
    monotoneOn_casimir_of_isMIntegralCurveOn_metriplecticVectorField hB hM H hS isPreconnected_univ
      (hγ.isMIntegralCurveOn Set.univ) (fun t _ ↦ hpos t) (Set.mem_univ _) (Set.mem_univ _) hab.le

end MetriplecticFlow

end PaperLib.Metriplectic

/-! ### Sharpness and thermodynamic separation witnesses on Euclidean 3-space -/

namespace PaperLib.Metriplectic.Euclidean

section SeparationWitnesses

/-- The `i`-th coordinate partial derivative on `EuclideanSpace ℝ (Fin 3)` as an `ℝ`-derivation. -/
noncomputable def coordDeriv3 (i : Fin 3) :
    Derivation ℝ C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3); ℝ⟯
      C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3); ℝ⟯ :=
  lineDerivation ℝ ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i)

/-- Definitional formula for `PaperLib.Metriplectic.Euclidean.coordDeriv3`. -/
theorem coordDeriv3_def (i : Fin 3) :
    coordDeriv3 i = lineDerivation ℝ ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i) := by
  rfl

/-- Pointwise evaluation formula for `PaperLib.Metriplectic.Euclidean.coordDeriv3`. -/
theorem coordDeriv3_apply (i : Fin 3)
    (f : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3); ℝ⟯)
    (x : EuclideanSpace ℝ (Fin 3)) :
    coordDeriv3 i f x =
      lineDerivation ℝ ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i) f x := by
  rfl

/-- The `i`-th smooth coordinate function on `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def coordFun3 (i : Fin 3) :
    C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3); ℝ⟯ :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.smoothCoord i

/-- Definitional formula for `PaperLib.Metriplectic.Euclidean.coordFun3`. -/
theorem coordFun3_def (i : Fin 3) :
    coordFun3 i = (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.smoothCoord i := by
  rfl

/-- Pointwise evaluation formula for `PaperLib.Metriplectic.Euclidean.coordFun3`. -/
@[simp]
theorem coordFun3_apply (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    coordFun3 i x = x i := by
  rw [coordFun3_def, Module.Basis.smoothCoord_apply]
  rfl

/-- `coordDeriv3 i` applied to `coordFun3 j` equals the Kronecker delta. -/
@[simp]
theorem coordDeriv3_coordFun3 (i j : Fin 3) :
    coordDeriv3 i (coordFun3 j) = if j = i then 1 else 0 :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.lineDerivation_smoothCoord i j

/-- Pointwise evaluation of `coordDeriv3 i (coordFun3 j)` equals the Kronecker delta. -/
theorem coordDeriv3_coordFun3_apply (i j : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    coordDeriv3 i (coordFun3 j) x = if j = i then 1 else 0 := by
  rw [coordDeriv3_coordFun3]
  split_ifs <;> rfl

private lemma mvfderiv_eq_zero_of_forall_coordDeriv3_eq_zero
    {f : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3); ℝ⟯}
    {x : EuclideanSpace ℝ (Fin 3)} (h : ∀ i : Fin 3, coordDeriv3 i f x = 0) :
    mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) f x = 0 := by
  ext v
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let vE : EuclideanSpace ℝ (Fin 3) := v
  have hv : vE = ∑ i : Fin 3, b.repr vE i • b i := (b.sum_repr vE).symm
  rw [mvfderiv_eq_fderiv_apply]
  change fderiv ℝ f x vE = 0
  rw [hv, map_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul, ← lineDerivation_apply_apply (b i) f x]
  change b.repr vE i * coordDeriv3 i f x = 0
  rw [h i, mul_zero]

/-- Explicit positive-definite symmetric biderivation on `EuclideanSpace ℝ (Fin 3)`:
`σ = d₀ ⊗ d₀ + 10 d₁ ⊗ d₁ + 3(d₁ ⊗ d₂ + d₂ ⊗ d₁) + d₂ ⊗ d₂`. -/
noncomputable def sharpWitnessBiderivA :
    C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3); ℝ⟯ →ₗ[ℝ]
      C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3); ℝ⟯ →ₗ[ℝ]
        C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3); ℝ⟯ :=
  lineMulBiderivation (coordDeriv3 0) +
    (10 : ℝ) • lineMulBiderivation (coordDeriv3 1) +
    (3 : ℝ) • symmMulBiderivation (coordDeriv3 1) (coordDeriv3 2) +
    lineMulBiderivation (coordDeriv3 2)

/-- Explicit positive-definite symmetric biderivation on `EuclideanSpace ℝ (Fin 3)`:
`μ = d₀ ⊗ d₀ + d₁ ⊗ d₁ + 3(d₁ ⊗ d₂ + d₂ ⊗ d₁) + 10 d₂ ⊗ d₂`. -/
noncomputable def sharpWitnessBiderivB :
    C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3); ℝ⟯ →ₗ[ℝ]
      C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3); ℝ⟯ →ₗ[ℝ]
        C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3); ℝ⟯ :=
  lineMulBiderivation (coordDeriv3 0) +
    lineMulBiderivation (coordDeriv3 1) +
    (3 : ℝ) • symmMulBiderivation (coordDeriv3 1) (coordDeriv3 2) +
    (10 : ℝ) • lineMulBiderivation (coordDeriv3 2)

/-- Evaluation formula for `PaperLib.Metriplectic.Euclidean.sharpWitnessBiderivA`. -/
@[simp, grind =]
theorem sharpWitnessBiderivA_apply
    (f g : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3); ℝ⟯)
    (x : EuclideanSpace ℝ (Fin 3)) :
    sharpWitnessBiderivA f g x =
      coordDeriv3 0 f x * coordDeriv3 0 g x +
        10 * (coordDeriv3 1 f x * coordDeriv3 1 g x) +
        3 * (coordDeriv3 1 f x * coordDeriv3 2 g x + coordDeriv3 2 f x * coordDeriv3 1 g x) +
        coordDeriv3 2 f x * coordDeriv3 2 g x := by
  simp [sharpWitnessBiderivA]; ring

/-- Evaluation formula for `PaperLib.Metriplectic.Euclidean.sharpWitnessBiderivB`. -/
@[simp, grind =]
theorem sharpWitnessBiderivB_apply
    (f g : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3); ℝ⟯)
    (x : EuclideanSpace ℝ (Fin 3)) :
    sharpWitnessBiderivB f g x =
      coordDeriv3 0 f x * coordDeriv3 0 g x +
        coordDeriv3 1 f x * coordDeriv3 1 g x +
        3 * (coordDeriv3 1 f x * coordDeriv3 2 g x + coordDeriv3 2 f x * coordDeriv3 1 g x) +
        10 * (coordDeriv3 2 f x * coordDeriv3 2 g x) := by
  simp [sharpWitnessBiderivB]; ring

/-- `PaperLib.Metriplectic.Euclidean.sharpWitnessBiderivA` is a symmetric `ℝ`-biderivation. -/
theorem isSymmBiderivation_sharpWitnessBiderivA :
    IsSymmBiderivation sharpWitnessBiderivA :=
  (((isSymmBiderivation_lineMulBiderivation _).add
      ((isSymmBiderivation_lineMulBiderivation _).smul 10)).add
    ((isSymmBiderivation_symmMulBiderivation _ _).smul 3)).add
    (isSymmBiderivation_lineMulBiderivation _)

/-- `PaperLib.Metriplectic.Euclidean.sharpWitnessBiderivB` is a symmetric `ℝ`-biderivation. -/
theorem isSymmBiderivation_sharpWitnessBiderivB :
    IsSymmBiderivation sharpWitnessBiderivB :=
  (((isSymmBiderivation_lineMulBiderivation _).add
      (isSymmBiderivation_lineMulBiderivation _)).add
    ((isSymmBiderivation_symmMulBiderivation _ _).smul 3)).add
    ((isSymmBiderivation_lineMulBiderivation _).smul 10)

/-- `PaperLib.Metriplectic.Euclidean.sharpWitnessBiderivA` is positive semidefinite pointwise. -/
theorem sharpWitnessBiderivA_nonneg
    (f : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3); ℝ⟯)
    (x : EuclideanSpace ℝ (Fin 3)) : 0 ≤ sharpWitnessBiderivA f f x := by
  have hsq : sharpWitnessBiderivA f f x =
      (coordDeriv3 0 f x) ^ 2 + (coordDeriv3 1 f x) ^ 2 +
        (3 * coordDeriv3 1 f x + coordDeriv3 2 f x) ^ 2 := by
    rw [sharpWitnessBiderivA_apply]; ring
  rw [hsq]
  positivity

/-- `PaperLib.Metriplectic.Euclidean.sharpWitnessBiderivA` is strictly positive definite pointwise:
`sharpWitnessBiderivA f f x = 0 ↔ mvfderiv _ f x = 0`. -/
theorem sharpWitnessBiderivA_eq_zero_iff
    (f : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3); ℝ⟯)
    (x : EuclideanSpace ℝ (Fin 3)) :
    sharpWitnessBiderivA f f x = 0 ↔ mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) f x = 0 := by
  refine ⟨fun h0 ↦ mvfderiv_eq_zero_of_forall_coordDeriv3_eq_zero fun i ↦ ?_, fun h0 ↦ ?_⟩
  · have hsq : (coordDeriv3 0 f x) ^ 2 + (coordDeriv3 1 f x) ^ 2 +
        (3 * coordDeriv3 1 f x + coordDeriv3 2 f x) ^ 2 = 0 := by
      rw [← h0, sharpWitnessBiderivA_apply]; ring
    have ha : (coordDeriv3 0 f x) ^ 2 = 0 := by nlinarith
    have hb : (coordDeriv3 1 f x) ^ 2 = 0 := by nlinarith
    have hc : (3 * coordDeriv3 1 f x + coordDeriv3 2 f x) ^ 2 = 0 := by nlinarith
    have h0' : coordDeriv3 0 f x = 0 := sq_eq_zero_iff.mp ha
    have h1' : coordDeriv3 1 f x = 0 := sq_eq_zero_iff.mp hb
    have h2' : coordDeriv3 2 f x = 0 := by
      have hsum := sq_eq_zero_iff.mp hc
      linarith
    fin_cases i <;> assumption
  · have hc (i : Fin 3) : coordDeriv3 i f x = 0 := by
      have hm := congrArg (· ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm
        ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i))) h0
      rw [mvfderiv_eq_fderiv_apply, zero_apply, NormedSpace.fromTangentSpace_symm_apply] at hm
      exact (lineDerivation_apply_apply _ f x).trans hm
    rw [sharpWitnessBiderivA_apply, hc 0, hc 1, hc 2]
    ring

/-- `PaperLib.Metriplectic.Euclidean.sharpWitnessBiderivB` is positive semidefinite pointwise. -/
theorem sharpWitnessBiderivB_nonneg
    (f : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3); ℝ⟯)
    (x : EuclideanSpace ℝ (Fin 3)) : 0 ≤ sharpWitnessBiderivB f f x := by
  have hsq : sharpWitnessBiderivB f f x =
      (coordDeriv3 0 f x) ^ 2 + (coordDeriv3 1 f x + 3 * coordDeriv3 2 f x) ^ 2 +
        (coordDeriv3 2 f x) ^ 2 := by
    rw [sharpWitnessBiderivB_apply]; ring
  rw [hsq]
  positivity

/-- `PaperLib.Metriplectic.Euclidean.sharpWitnessBiderivB` is strictly positive definite pointwise:
`sharpWitnessBiderivB f f x = 0 ↔ mvfderiv _ f x = 0`. -/
theorem sharpWitnessBiderivB_eq_zero_iff
    (f : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3); ℝ⟯)
    (x : EuclideanSpace ℝ (Fin 3)) :
    sharpWitnessBiderivB f f x = 0 ↔ mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) f x = 0 := by
  refine ⟨fun h0 ↦ mvfderiv_eq_zero_of_forall_coordDeriv3_eq_zero fun i ↦ ?_, fun h0 ↦ ?_⟩
  · have hsq : (coordDeriv3 0 f x) ^ 2 + (coordDeriv3 1 f x + 3 * coordDeriv3 2 f x) ^ 2 +
        (coordDeriv3 2 f x) ^ 2 = 0 := by
      rw [← h0, sharpWitnessBiderivB_apply]; ring
    have ha : (coordDeriv3 0 f x) ^ 2 = 0 := by nlinarith
    have hb : (coordDeriv3 1 f x + 3 * coordDeriv3 2 f x) ^ 2 = 0 := by nlinarith
    have hc : (coordDeriv3 2 f x) ^ 2 = 0 := by nlinarith
    have h0' : coordDeriv3 0 f x = 0 := sq_eq_zero_iff.mp ha
    have h2' : coordDeriv3 2 f x = 0 := sq_eq_zero_iff.mp hc
    have h1' : coordDeriv3 1 f x = 0 := by
      have hsum := sq_eq_zero_iff.mp hb
      linarith
    fin_cases i <;> assumption
  · have hc (i : Fin 3) : coordDeriv3 i f x = 0 := by
      have hm := congrArg (· ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm
        ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i))) h0
      rw [mvfderiv_eq_fderiv_apply, zero_apply, NormedSpace.fromTangentSpace_symm_apply] at hm
      exact (lineDerivation_apply_apply _ f x).trans hm
    rw [sharpWitnessBiderivB_apply, hc 0, hc 1, hc 2]
    ring

/-- Explicit evaluation of `kulkarniNomizuBiderivation sharpWitnessBiderivA sharpWitnessBiderivB`
on `(x₂, x₁ + x₂, x₂, x₁ + x₂)` at `0`: the full symmetrized Kulkarni–Nomizu product equals
`83 > 0`, consistent with two-factor nonnegativity. -/
theorem kulkarniNomizuBiderivation_sharpWitness_apply :
    kulkarniNomizuBiderivation sharpWitnessBiderivA sharpWitnessBiderivB
      (coordFun3 2) (coordFun3 1 + coordFun3 2) (coordFun3 2) (coordFun3 1 + coordFun3 2) 0 =
      83 := by
  simp only [ContMDiffMap.coe_add, Pi.add_apply, map_add]
  norm_num

/-- Sharpness witness showing why full symmetrization in `kulkarniNomizuBiderivation` is needed
when `σ ≠ μ`: on the same strictly positive-definite biderivations and functions, the
unsymmetrized cross-pairing `σ f g * μ k n - σ f n * μ k g` evaluates to `-35 < 0`. -/
theorem unsymmetrizedCross_sharpWitness_lt_zero :
    let f := coordFun3 2
    let k := coordFun3 1 + coordFun3 2
    sharpWitnessBiderivA f f 0 * sharpWitnessBiderivB k k 0 -
        sharpWitnessBiderivA f k 0 * sharpWitnessBiderivB k f 0 = -35 ∧
      sharpWitnessBiderivA f f 0 * sharpWitnessBiderivB k k 0 -
        sharpWitnessBiderivA f k 0 * sharpWitnessBiderivB k f 0 < 0 := by
  dsimp only
  simp only [sharpWitnessBiderivA_apply, map_add, ContMDiffMap.coe_add, Pi.add_apply,
    coordDeriv3_coordFun3_apply]
  norm_num

/-- Indefinite symmetric biderivation sharpness witness: `IsMetriplecticFourBracket` does not
imply `IsPointwiseNonnegMetriplecticFourBracket`, and dropping positive semidefiniteness of the
second biderivation in `kulkarniNomizuBiderivation` yields negative diagonal-pair values
(`-2 < 0`). -/
theorem exists_isMetriplecticFourBracket_not_isNonneg :
    ∃ M₄ : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3); ℝ⟯ →ₗ[ℝ]
        C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3); ℝ⟯ →ₗ[ℝ]
          C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3); ℝ⟯ →ₗ[ℝ]
            C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3); ℝ⟯ →ₗ[ℝ]
              C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3); ℝ⟯,
      IsMetriplecticFourBracket M₄ ∧ ¬ IsPointwiseNonnegMetriplecticFourBracket M₄ := by
  let σ := lineMulBiderivation (coordDeriv3 0) +
    lineMulBiderivation (coordDeriv3 1) +
    lineMulBiderivation (coordDeriv3 2)
  have hσ : IsSymmBiderivation σ :=
    ((isSymmBiderivation_lineMulBiderivation _).add
      (isSymmBiderivation_lineMulBiderivation _)).add
      (isSymmBiderivation_lineMulBiderivation _)
  refine ⟨kulkarniNomizuBiderivation σ (-σ),
    hσ.isMetriplecticFourBracket_kulkarniNomizuBiderivation hσ.neg, fun hnonneg ↦ ?_⟩
  have h0 := hnonneg.nonneg (coordFun3 1) (coordFun3 2) (0 : EuclideanSpace ℝ (Fin 3))
  have hval : kulkarniNomizuBiderivation σ (-σ)
      (coordFun3 1) (coordFun3 2) (coordFun3 1) (coordFun3 2) 0 = -2 := by
    simp only [kulkarniNomizuBiderivation_apply, LinearMap.neg_apply,
      LinearMap.add_apply, lineMulBiderivation_apply, ContMDiffMap.coe_sub,
      ContMDiffMap.coe_add, ContMDiffMap.coe_neg, ContMDiffMap.coe_mul, Pi.sub_apply,
      Pi.add_apply, Pi.neg_apply, Pi.mul_apply, coordDeriv3_coordFun3_apply, σ]
    norm_num
  linarith

/-- Nondegenerate Darboux-on-`ℝ²` Poisson bracket on `EuclideanSpace ℝ (Fin 3)` having `coord 2`
as a Casimir invariant. -/
noncomputable def darboux3PoissonBracket :
    C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3); ℝ⟯ →ₗ[ℝ]
      C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3); ℝ⟯ →ₗ[ℝ]
        C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3); ℝ⟯ :=
  LinearMap.wedgeBiderivation (coordDeriv3 1) (coordDeriv3 0)

/-- Definitional formula for `PaperLib.Metriplectic.Euclidean.darboux3PoissonBracket`. -/
theorem darboux3PoissonBracket_def :
    darboux3PoissonBracket = LinearMap.wedgeBiderivation (coordDeriv3 1) (coordDeriv3 0) := by
  rfl

/-- Pointwise evaluation formula for `PaperLib.Metriplectic.Euclidean.darboux3PoissonBracket`. -/
@[simp]
theorem darboux3PoissonBracket_apply
    (f g : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3); ℝ⟯)
    (x : EuclideanSpace ℝ (Fin 3)) :
    darboux3PoissonBracket f g x =
      coordDeriv3 0 f x * coordDeriv3 1 g x - coordDeriv3 1 f x * coordDeriv3 0 g x := by
  rw [darboux3PoissonBracket_def, LinearMap.wedgeBiderivation_apply]
  rfl

/-- `PaperLib.Metriplectic.Euclidean.darboux3PoissonBracket` is a Poisson bracket on
`EuclideanSpace ℝ (Fin 3)`. -/
theorem isPoissonBracket_darboux3PoissonBracket : darboux3PoissonBracket.IsPoissonBracket :=
  LinearMap.isPoissonBracket_wedgeBiderivation _ _ (commute_lineDerivation _ _)

/-- The third coordinate `coordFun3 2` lies in the Poisson center of
`PaperLib.Metriplectic.Euclidean.darboux3PoissonBracket`. -/
theorem coordFun3_two_mem_poissonCenter_darboux3 :
    coordFun3 2 ∈ isPoissonBracket_darboux3PoissonBracket.poissonCenter := by
  rw [isPoissonBracket_darboux3PoissonBracket.mem_poissonCenter_iff]
  intro g
  change LinearMap.wedgeBiderivation (coordDeriv3 1) (coordDeriv3 0) (coordFun3 2) g = 0
  rw [LinearMap.wedgeBiderivation_apply, coordDeriv3_coordFun3 0 2,
    coordDeriv3_coordFun3 1 2]
  simp

/-- Rank-two Kulkarni–Nomizu metriplectic 4-bracket on `EuclideanSpace ℝ (Fin 3)` built from
`lineMulBiderivation (coordDeriv3 1)` and `lineMulBiderivation (coordDeriv3 2)`. -/
noncomputable def darboux3MetriplecticFourBracket :
    C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3); ℝ⟯ →ₗ[ℝ]
      C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3); ℝ⟯ →ₗ[ℝ]
        C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3); ℝ⟯ →ₗ[ℝ]
          C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3); ℝ⟯ →ₗ[ℝ]
            C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3); ℝ⟯ :=
  kulkarniNomizuBiderivation
    (lineMulBiderivation (coordDeriv3 1))
    (lineMulBiderivation (coordDeriv3 2))

/-- Definitional formula for `PaperLib.Metriplectic.Euclidean.darboux3MetriplecticFourBracket`. -/
theorem darboux3MetriplecticFourBracket_def :
    darboux3MetriplecticFourBracket =
      kulkarniNomizuBiderivation
        (lineMulBiderivation (coordDeriv3 1))
        (lineMulBiderivation (coordDeriv3 2)) := by
  rfl

/-- Pointwise evaluation formula for
`PaperLib.Metriplectic.Euclidean.darboux3MetriplecticFourBracket`. -/
@[simp]
theorem darboux3MetriplecticFourBracket_apply
    (f k g n : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3); ℝ⟯)
    (x : EuclideanSpace ℝ (Fin 3)) :
    darboux3MetriplecticFourBracket f k g n x =
      (coordDeriv3 1 f x * coordDeriv3 1 g x) * (coordDeriv3 2 k x * coordDeriv3 2 n x) -
        (coordDeriv3 1 f x * coordDeriv3 1 n x) * (coordDeriv3 2 k x * coordDeriv3 2 g x) +
        (coordDeriv3 2 f x * coordDeriv3 2 g x) * (coordDeriv3 1 k x * coordDeriv3 1 n x) -
        (coordDeriv3 2 f x * coordDeriv3 2 n x) * (coordDeriv3 1 k x * coordDeriv3 1 g x) := by
  rw [darboux3MetriplecticFourBracket_def, kulkarniNomizuBiderivation_apply]
  simp only [ContMDiffMap.coe_sub, ContMDiffMap.coe_add, ContMDiffMap.coe_mul, Pi.sub_apply,
    Pi.add_apply, Pi.mul_apply, lineMulBiderivation_apply]

/-- `PaperLib.Metriplectic.Euclidean.darboux3MetriplecticFourBracket` is a metriplectic
4-bracket. -/
theorem isMetriplecticFourBracket_darboux3 :
    IsMetriplecticFourBracket darboux3MetriplecticFourBracket :=
  (isSymmBiderivation_lineMulBiderivation
    _).isMetriplecticFourBracket_kulkarniNomizuBiderivation
    (isSymmBiderivation_lineMulBiderivation _)

/-- `PaperLib.Metriplectic.Euclidean.darboux3MetriplecticFourBracket` is nonnegative pointwise
(`0 ≤ M₄ f g f g x`). -/
theorem isNonnegMetriplecticFourBracket_darboux3 :
    IsPointwiseNonnegMetriplecticFourBracket darboux3MetriplecticFourBracket := by
  intro f g x
  have hval : darboux3MetriplecticFourBracket f g f g x =
      (coordDeriv3 1 f x * coordDeriv3 2 g x - coordDeriv3 2 f x * coordDeriv3 1 g x) ^ 2 := by
    change kulkarniNomizuBiderivation _ _ f g f g x = _
    simp only [kulkarniNomizuBiderivation_apply, lineMulBiderivation_apply,
      ContMDiffMap.coe_sub, ContMDiffMap.coe_add, ContMDiffMap.coe_mul, Pi.sub_apply,
      Pi.add_apply, Pi.mul_apply]
    ring
  rw [hval]
  exact sq_nonneg _

/-- Explicit smooth metriplectic vector field on `EuclideanSpace ℝ (Fin 3)` generated by the
Darboux-plus-Casimir Poisson bracket and `darboux3MetriplecticFourBracket`. -/
noncomputable def darbouxMetriplecticVectorField
    (H S : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3); ℝ⟯) :
    Cₛ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)); EuclideanSpace ℝ (Fin 3),
      (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) → Type _)⟯ :=
  metriplecticVectorField isPoissonBracket_darboux3PoissonBracket
    isMetriplecticFourBracket_darboux3 H S

/-- Definitional formula for `PaperLib.Metriplectic.Euclidean.darbouxMetriplecticVectorField`. -/
theorem darbouxMetriplecticVectorField_def
    (H S : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3); ℝ⟯) :
    darbouxMetriplecticVectorField H S =
      metriplecticVectorField isPoissonBracket_darboux3PoissonBracket
        isMetriplecticFourBracket_darboux3 H S := by
  rfl

/-- Concrete `[Nontrivial]` positive witness on `EuclideanSpace ℝ (Fin 3)`: with
`H = x₁ + x₂` and Casimir `S = x₂`, the metriplectic vector field is nonzero everywhere, conserves
`H` along its integral curve `γ t = t • (e₀ - e₁ + e₂)`, and has strictly positive entropy
production `S (γ 0) = 0 < 1 = S (γ 1)`. -/
theorem exists_nontrivial_darbouxMetriplecticVectorField :
    let H := coordFun3 1 + coordFun3 2
    let S := coordFun3 2
    let X := darbouxMetriplecticVectorField H S
    let γ : ℝ → EuclideanSpace ℝ (Fin 3) :=
      fun t ↦ t • (EuclideanSpace.basisFun (Fin 3) ℝ 0 -
        EuclideanSpace.basisFun (Fin 3) ℝ 1 + EuclideanSpace.basisFun (Fin 3) ℝ 2)
    X ≠ 0 ∧
      IsMIntegralCurve γ X ∧
      (∀ t, mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) H (γ t) (X (γ t)) = 0) ∧
      (∀ t, mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) S (γ t) (X (γ t)) = 1) ∧
      (∀ t, H (γ t) = H (γ 0)) ∧
      S (γ 0) < S (γ 1) := by
  let H := coordFun3 1 + coordFun3 2
  let S := coordFun3 2
  let X := darbouxMetriplecticVectorField H S
  let v : EuclideanSpace ℝ (Fin 3) :=
    EuclideanSpace.basisFun (Fin 3) ℝ 0 -
      EuclideanSpace.basisFun (Fin 3) ℝ 1 + EuclideanSpace.basisFun (Fin 3) ℝ 2
  let γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ t • v
  have hS_pos (x : EuclideanSpace ℝ (Fin 3)) :
      mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) S x (X x) = 1 := by
    change mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) S x
      (metriplecticVectorField isPoissonBracket_darboux3PoissonBracket
        isMetriplecticFourBracket_darboux3 H S x) = 1
    rw [mvfderiv_casimir_metriplecticVectorField isPoissonBracket_darboux3PoissonBracket
      isMetriplecticFourBracket_darboux3 H coordFun3_two_mem_poissonCenter_darboux3 x]
    change darboux3MetriplecticFourBracket (coordFun3 2) (coordFun3 1 + coordFun3 2)
      (coordFun3 2) (coordFun3 1 + coordFun3 2) x = 1
    simp only [darboux3MetriplecticFourBracket, map_add, ContMDiffMap.coe_add, Pi.add_apply]
    norm_num
  have hX_eq (x : EuclideanSpace ℝ (Fin 3)) : X x = v := by
    let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    have hc0 : mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (coordFun3 0) x (X x) = 1 := by
      change mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (coordFun3 0) x
        (metriplecticVectorField isPoissonBracket_darboux3PoissonBracket
          isMetriplecticFourBracket_darboux3 H S x) = 1
      rw [mvfderiv_metriplecticVectorField]
      change darboux3PoissonBracket (coordFun3 0) (coordFun3 1 + coordFun3 2) x +
        darboux3MetriplecticFourBracket (coordFun3 0) (coordFun3 1 + coordFun3 2)
          (coordFun3 2) (coordFun3 1 + coordFun3 2) x = 1
      simp only [darboux3PoissonBracket, darboux3MetriplecticFourBracket,
        LinearMap.wedgeBiderivation_apply, map_add, ContMDiffMap.coe_add, Pi.add_apply]
      norm_num
    have hc1 : mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (coordFun3 1) x (X x) = -1 := by
      change mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (coordFun3 1) x
        (metriplecticVectorField isPoissonBracket_darboux3PoissonBracket
          isMetriplecticFourBracket_darboux3 H S x) = -1
      rw [mvfderiv_metriplecticVectorField]
      change darboux3PoissonBracket (coordFun3 1) (coordFun3 1 + coordFun3 2) x +
        darboux3MetriplecticFourBracket (coordFun3 1) (coordFun3 1 + coordFun3 2)
          (coordFun3 2) (coordFun3 1 + coordFun3 2) x = -1
      simp only [darboux3PoissonBracket, darboux3MetriplecticFourBracket,
        LinearMap.wedgeBiderivation_apply, map_add, ContMDiffMap.coe_add, Pi.add_apply]
      norm_num
    have hc2 : mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (coordFun3 2) x (X x) = 1 := hS_pos x
    have hcoord (i : Fin 3) : b.repr (X x) i =
        mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (coordFun3 i) x (X x) := by
      have hf : fderiv ℝ (b.coord i) x = (b.coord i).toContinuousLinearMap :=
        (b.coord i).toContinuousLinearMap.fderiv
      have hfun : (⇑(coordFun3 i) : EuclideanSpace ℝ (Fin 3) → ℝ) = b.coord i :=
        funext fun y ↦ b.smoothCoord_apply i y
      rw [mvfderiv_eq_fderiv_apply, hfun, hf]
      rfl
    change (X x : EuclideanSpace ℝ (Fin 3)) = v
    rw [← b.sum_repr (X x)]
    rw [Fin.sum_univ_three, hcoord 0, hcoord 1, hcoord 2, hc0, hc1, hc2]
    simp only [b, OrthonormalBasis.coe_toBasis, one_smul, neg_one_smul, v]
    abel
  have hγ : IsMIntegralCurve γ X := fun t ↦ by
    have hfd : HasFDerivAt γ ((1 : ℝ →L[ℝ] ℝ).smulRight v) t :=
      ((1 : ℝ →L[ℝ] ℝ).smulRight v).hasFDerivAt
    rw [hX_eq (γ t)]
    exact hfd.hasMFDerivAt
  have hX_ne : X ≠ 0 := fun h0 ↦ by
    have hs1 := hS_pos 0
    rw [h0, ContMDiffSection.coe_zero, Pi.zero_apply, map_zero] at hs1
    exact zero_ne_one hs1
  have hH_const (t : ℝ) : H (γ t) = H (γ 0) :=
    apply_eq_of_isMIntegralCurve_metriplecticVectorField
      isPoissonBracket_darboux3PoissonBracket isMetriplecticFourBracket_darboux3 H S hγ 0 t
  have hS01 : S (γ 0) < S (γ 1) := by
    have h0 : S (γ 0) = 0 := by
      simp [S, coordFun3, γ, Module.Basis.smoothCoord_apply]
    have h1 : S (γ 1) = 1 := by
      simp [S, coordFun3, γ, Module.Basis.smoothCoord_apply, v, EuclideanSpace.basisFun_repr]
    linarith
  exact ⟨hX_ne, hγ, fun t ↦ mvfderiv_self_metriplecticVectorField
      isPoissonBracket_darboux3PoissonBracket isMetriplecticFourBracket_darboux3 H S (γ t),
    fun t ↦ hS_pos (γ t), hH_const, hS01⟩

end SeparationWitnesses

end PaperLib.Metriplectic.Euclidean

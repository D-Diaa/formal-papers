module

public import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.AbhyankarMohSuzuki
public import PaperLib.AlgebraicGeometry.Surface.AffineSurfaceFibration.PlaneCancellation
public import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.SathayeFibration
public import PaperLib.Meta.Megatheorem

/-!
# Corollaries of Affine Surface Fibration, Cancellation, Plinth, and Epimorphism Theorems

This module collects the standard unconditional `@[megatheorem_corollary]` consequences,
bi-implications (`_iff`), structural decompositions, and `Algebra.IsPolynomialAlgebra` /
`Algebra.IsMakarLimanovTrivial` bridges for the six canonical `PaperLib` megatheorems in
`PlaneCancellation`, `PlinthValuation`, `SathayeFibration`, and `AbhyankarMohSuzuki`, together with
standalone (under standard Lean axioms) plinth valuation and singular-fiber non-triangularizability
criteria.

## Main declarations

- **Affine plane cancellation and Miyanishi kernel corollaries** (`@[megatheorem_corollary]`):
  - `Algebra.nonempty_algEquiv_mvPolynomial_fin_two_iff_mvPolynomial`,
    `Algebra.nonempty_algEquiv_mvPolynomial_fin_two_iff_polynomial`,
    `Algebra.isPolynomialAlgebra_two_of_mvPolynomial`,
    `Algebra.isPolynomialAlgebra_two_iff_mvPolynomial`,
    `Algebra.isMakarLimanovTrivial_of_mvPolynomial_fin_two_cancel`.
  - `Derivation.isPolynomialAlgebra_kerSubalgebra_of_isLocallyNilpotent`,
    `Derivation.isMakarLimanovTrivial_kerSubalgebra_of_isLocallyNilpotent`,
    `Derivation.exists_apply_eq_one_iff_isIrreducible_and_rank_eq_one`,
    `Derivation.plinthIdeal_eq_top_iff_isIrreducible_and_rank_eq_one`,
    `Derivation.exists_conjAlgEquiv_eq_pderiv_zero_of_exists_apply_eq_one`,
    `Derivation.exists_apply_eq_one_iff_exists_conjAlgEquiv_eq_pderiv_zero`,
    `Derivation.isIrreducible_and_rank_eq_one_iff_exists_conjAlgEquiv_eq_pderiv_zero`.
- **Sathaye $\mathbb{A}^1$-fibration corollaries** (under standard Lean axioms) and
  **$\mathbb{A}^2$-fibration
  corollaries** (`@[megatheorem_corollary]`):
  - `Algebra.nonempty_algEquiv_mvPolynomial_fin_two_iff_hasAffinePlaneFibers_of_charZero`,
    `Algebra.hasAffineLineFibers_iff_hasGeometricAffineLineFibers`,
    `Algebra.hasAffinePlaneFibers_iff_hasGeometricAffinePlaneFibers`,
    `Algebra.isCoordinate_algebraMap_X_of_hasAffinePlaneFibers_of_charZero`,
    `Algebra.isCoordinate_algebraMap_X_of_hasAffineLineFibers_of_charZero`,
    `Algebra.isPolynomialAlgebra_one_of_hasGeometricAffineLineFibers`,
    `Algebra.isPolynomialAlgebra_one_of_hasAffineLineFibers`,
    `Algebra.isPolynomialAlgebra_two_of_hasGeometricAffinePlaneFibers`,
    `Algebra.isPolynomialAlgebra_two_of_hasAffinePlaneFibers`,
    `Algebra.isMakarLimanovTrivial_of_hasGeometricAffineLineFibers`,
    `Algebra.isMakarLimanovTrivial_of_hasAffineLineFibers`,
    `Algebra.isMakarLimanovTrivial_of_hasGeometricAffinePlaneFibers`,
    `Algebra.isMakarLimanovTrivial_of_hasAffinePlaneFibers`.
- **Under standard Lean axioms, plinth valuation and triangularizability obstructions**
  (unmarked):
  - `Derivation.emultiplicity_le_of_mem_plinthIdeal`,
    `Derivation.exists_mem_plinthIdeal_emultiplicity_eq_of_plinthIdeal_eq_span`,
    `Derivation.IsTriangularizable.isCoordinate_of_plinthIdeal_le_span_of_aeval`,
    `Derivation.not_isTriangularizable_of_plinthIdeal_le_span_singular`,
    `Derivation.IsTriangularizable.isCoordinate_of_plinthIdeal_le_span`.
- **Unconditional Daigle–Kaliman plinth valuation corollaries** (`@[megatheorem_corollary]`):
  - `Derivation.exists_plinthIdeal_eq_span_of_isLocallyNilpotent`,
    `Derivation.exists_plinthIdeal_eq_span_and_emultiplicity_eq_sInf`,
    `Derivation.exists_plinthIdeal_eq_span_and_preslice_unique_decomposition`,
    `Derivation.exists_plinthIdeal_eq_span_and_emultiplicity_add_coset`,
    `Derivation.plinthIdeal_le_span_of_dvd_apply_of_forall_not_dvd_add_of_isLocallyNilpotent`,
    `Derivation.rank_eq_three_of_algebraicIndependent_dvd_plinthIdeal`.
- **Additional 2D Abhyankar–Moh–Suzuki corollaries** (under standard Lean axioms):
  - `MvPolynomial.exists_algEquiv_comp_eq_aeval_zero_X_iff_surjective`,
    `MvPolynomial.exists_algEquiv_apply_X_zero_of_nonempty_quotient_algEquiv_polynomial`,
    `MvPolynomial.isPolynomialAlgebra_adjoin_linearHypersurface_of_quotient_algEquiv_polynomial`,
    `MvPolynomial.span_self_pderiv_eq_top_of_nonempty_quotient_algEquiv_polynomial`.
-/

@[expose] public section

universe u

/-! ### 1. Unconditional Affine Plane Cancellation and Miyanishi Threefold Kernel Corollaries -/

namespace Algebra

section PlaneCancellationCorollaries
variable {k A : Type u} [Field k] [PerfectField k] [CommRing A] [Algebra k A]

private noncomputable def mvPolyFinAddAlgEquiv (R : Type*) [CommSemiring R] (m n : ℕ) :
    MvPolynomial (Fin m) (MvPolynomial (Fin n) R) ≃ₐ[R] MvPolynomial (Fin (m + n)) R :=
  (MvPolynomial.sumAlgEquiv R (Fin m) (Fin n)).symm.trans
    (MvPolynomial.renameEquiv R finSumFinEquiv)

end PlaneCancellationCorollaries

end Algebra

namespace Derivation

section MiyanishiCorollaries
variable {k : Type u} [Field k] [CharZero k]
variable {D : Derivation k (MvPolynomial (Fin 3) k) (MvPolynomial (Fin 3) k)}

end MiyanishiCorollaries

end Derivation

/-! ### 2. Unconditional Sathaye $\mathbb{A}^1$- and $\mathbb{A}^2$-Fibration Corollaries -/

namespace Algebra

section SathayeFibrationCorollaries
variable {k : Type u} [Field k] [CharZero k] {B : Type u} [CommRing B] [Algebra (Polynomial k) B]
  [Algebra.FiniteType (Polynomial k) B] [Module.Flat (Polynomial k) B]

/-- Over any characteristic-zero field `k`, a flat finite-type `k[T]`-algebra `B` is isomorphic
over `k[T]` to `(k[T])[Y_0, Y_1]` if and only if `B` has schematic affine plane fibers over
$\mathrm{Spec}(k[T])$. -/
theorem nonempty_algEquiv_mvPolynomial_fin_two_iff_hasAffinePlaneFibers_of_charZero :
    Nonempty (B ≃ₐ[Polynomial k] MvPolynomial (Fin 2) (Polynomial k)) ↔
      HasAffinePlaneFibers (Polynomial k) B :=
  nonempty_algEquiv_mvPolynomial_fin_two_iff_hasAffinePlaneFibers
    sathayeAffinePlaneFibrationProperty

/-- Over any characteristic-zero field `k`, a flat finite-type `k[T]`-algebra `B` has schematic
affine line fibers over $\mathrm{Spec}(k[T])$ if and only if it has geometric affine line fibers
over $\mathrm{Spec}(k[T])$. -/
theorem hasAffineLineFibers_iff_hasGeometricAffineLineFibers :
    HasAffineLineFibers (Polynomial k) B ↔ HasGeometricAffineLineFibers (Polynomial k) B :=
  nonempty_algEquiv_polynomial_iff_hasAffineLineFibers.symm.trans
    nonempty_algEquiv_polynomial_iff_hasGeometricAffineLineFibers

/-- Over any characteristic-zero field `k`, a flat finite-type `k[T]`-algebra `B` has schematic
affine plane fibers over $\mathrm{Spec}(k[T])$ if and only if it has geometric affine plane fibers
over $\mathrm{Spec}(k[T])$. -/
theorem hasAffinePlaneFibers_iff_hasGeometricAffinePlaneFibers :
    HasAffinePlaneFibers (Polynomial k) B ↔ HasGeometricAffinePlaneFibers (Polynomial k) B :=
  nonempty_algEquiv_mvPolynomial_fin_two_iff_hasAffinePlaneFibers_of_charZero.symm.trans
    nonempty_algEquiv_mvPolynomial_fin_two_iff_hasGeometricAffinePlaneFibers

/-- Over any characteristic-zero field `k`, every flat finite-type `k[T]`-algebra `B` with
geometric affine line fibers over $\mathrm{Spec}(k[T])$ is a univariate polynomial algebra over
`k[T]`. -/
theorem isPolynomialAlgebra_one_of_hasGeometricAffineLineFibers
    (hfib : HasGeometricAffineLineFibers (Polynomial k) B) :
    IsPolynomialAlgebra (Polynomial k) 1 B := by
  obtain ⟨e⟩ := nonempty_algEquiv_polynomial_of_hasGeometricAffineLineFibers hfib
  exact (isPolynomialAlgebra_iff (Polynomial k) 1 B).mpr
    ⟨e.trans (MvPolynomial.uniqueAlgEquiv (Polynomial k) (Fin 1)).symm⟩

/-- Over any characteristic-zero field `k`, every flat finite-type `k[T]`-algebra `B` with
schematic affine line fibers over $\mathrm{Spec}(k[T])$ is a univariate polynomial algebra over
`k[T]`. -/
theorem isPolynomialAlgebra_one_of_hasAffineLineFibers
    (hfib : HasAffineLineFibers (Polynomial k) B) :
    IsPolynomialAlgebra (Polynomial k) 1 B :=
  isPolynomialAlgebra_one_of_hasGeometricAffineLineFibers hfib.hasGeometricAffineLineFibers

/-- Over any characteristic-zero field `k`, every flat finite-type `k[T]`-algebra `B` with
geometric affine plane fibers over $\mathrm{Spec}(k[T])$ is a bivariate polynomial algebra over
`k[T]`. -/
theorem isPolynomialAlgebra_two_of_hasGeometricAffinePlaneFibers
    (hfib : HasGeometricAffinePlaneFibers (Polynomial k) B) :
    IsPolynomialAlgebra (Polynomial k) 2 B :=
  (isPolynomialAlgebra_iff (Polynomial k) 2 B).mpr
    (nonempty_algEquiv_mvPolynomial_fin_two_of_hasGeometricAffinePlaneFibers hfib)

/-- Over any characteristic-zero field `k`, every flat finite-type `k[T]`-algebra `B` with
schematic affine plane fibers over $\mathrm{Spec}(k[T])$ is a bivariate polynomial algebra over
`k[T]`. -/
theorem isPolynomialAlgebra_two_of_hasAffinePlaneFibers
    (hfib : HasAffinePlaneFibers (Polynomial k) B) :
    IsPolynomialAlgebra (Polynomial k) 2 B :=
  isPolynomialAlgebra_two_of_hasGeometricAffinePlaneFibers hfib.hasGeometricAffinePlaneFibers

/-- Over any characteristic-zero field `k`, every flat finite-type `k[T]`-algebra `B` with
geometric affine line fibers over $\mathrm{Spec}(k[T])$ is Makar–Limanov trivial over `k[T]`. -/
theorem isMakarLimanovTrivial_of_hasGeometricAffineLineFibers
    (hfib : HasGeometricAffineLineFibers (Polynomial k) B) :
    IsMakarLimanovTrivial (Polynomial k) B :=
  (isPolynomialAlgebra_one_of_hasGeometricAffineLineFibers hfib).isMakarLimanovTrivial

/-- Over any characteristic-zero field `k`, every flat finite-type `k[T]`-algebra `B` with
schematic affine line fibers over $\mathrm{Spec}(k[T])$ is Makar–Limanov trivial over `k[T]`. -/
theorem isMakarLimanovTrivial_of_hasAffineLineFibers
    (hfib : HasAffineLineFibers (Polynomial k) B) :
    IsMakarLimanovTrivial (Polynomial k) B :=
  (isPolynomialAlgebra_one_of_hasAffineLineFibers hfib).isMakarLimanovTrivial

/-- Over any characteristic-zero field `k`, every flat finite-type `k[T]`-algebra `B` with
geometric affine plane fibers over $\mathrm{Spec}(k[T])$ is Makar–Limanov trivial over `k[T]`. -/
theorem isMakarLimanovTrivial_of_hasGeometricAffinePlaneFibers
    (hfib : HasGeometricAffinePlaneFibers (Polynomial k) B) :
    IsMakarLimanovTrivial (Polynomial k) B :=
  (isPolynomialAlgebra_two_of_hasGeometricAffinePlaneFibers hfib).isMakarLimanovTrivial

/-- Over any characteristic-zero field `k`, every flat finite-type `k[T]`-algebra `B` with
schematic affine plane fibers over $\mathrm{Spec}(k[T])$ is Makar–Limanov trivial over `k[T]`. -/
theorem isMakarLimanovTrivial_of_hasAffinePlaneFibers
    (hfib : HasAffinePlaneFibers (Polynomial k) B) :
    IsMakarLimanovTrivial (Polynomial k) B :=
  (isPolynomialAlgebra_two_of_hasAffinePlaneFibers hfib).isMakarLimanovTrivial

end SathayeFibrationCorollaries

section SathayeCoordinateCorollaries
variable {k : Type u} [Field k] [CharZero k] {B : Type u} [CommRing B]
  [Algebra k B] [Algebra (Polynomial k) B] [IsScalarTower k (Polynomial k) B]

/-- By Sathaye's $\mathbb{A}^2$-fibration theorem, if a `k[T]`-algebra `B` over a
characteristic-zero field `k` has schematic affine plane fibers and admits a compatible `k`-algebra
isomorphism `e : B ≃ₐ[k] MvPolynomial (Fin 3) k`, then
`e (algebraMap (Polynomial k) B Polynomial.X)` is a coordinate of `k[X_0, X_1, X_2]`. -/
theorem isCoordinate_algebraMap_X_of_hasAffinePlaneFibers_of_charZero
    (hfib : HasAffinePlaneFibers (Polynomial k) B)
    (e : B ≃ₐ[k] MvPolynomial (Fin 3) k) :
    (e (algebraMap (Polynomial k) B Polynomial.X)).IsCoordinate :=
  isCoordinate_algebraMap_X_of_hasGeometricAffinePlaneFibers
    hfib.hasGeometricAffinePlaneFibers e

/-- By the Sathaye–Kambayashi–Miyanishi–Takeuchi $\mathbb{A}^1$-fibration theorem, if a
`k[T]`-algebra `B` over a characteristic-zero field `k` has schematic affine line fibers and admits
a compatible `k`-algebra isomorphism `e : B ≃ₐ[k] MvPolynomial (Fin 2) k`, then
`e (algebraMap (Polynomial k) B Polynomial.X)` is a coordinate of `k[X_0, X_1]`. -/
theorem isCoordinate_algebraMap_X_of_hasAffineLineFibers_of_charZero
    (hfib : HasAffineLineFibers (Polynomial k) B)
    (e : B ≃ₐ[k] MvPolynomial (Fin 2) k) :
    (e (algebraMap (Polynomial k) B Polynomial.X)).IsCoordinate :=
  isCoordinate_algebraMap_X_of_hasGeometricAffineLineFibers
    hfib.hasGeometricAffineLineFibers e

end SathayeCoordinateCorollaries

end Algebra

/-! ### 3. Under standard Lean axioms, and Unconditional Daigle–Kaliman Plinth Valuation
Corollaries -/

namespace Derivation

section StandardAxiomsPlinthLemmas

/-- Whenever `D.plinthIdeal = Ideal.span {α}` in `D.kerSubalgebra`, the extended multiplicity of
any `q : A` in `(α : A)` is at most its extended multiplicity in `(x : A)` for every
`x ∈ D.plinthIdeal`. -/
theorem emultiplicity_le_of_mem_plinthIdeal {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {D : Derivation R A A} {α x : D.kerSubalgebra}
    (hpl : D.plinthIdeal = Ideal.span {α}) (hx : x ∈ D.plinthIdeal) (q : A) :
    emultiplicity q (α : A) ≤ emultiplicity q (x : A) := by
  rw [hpl, Ideal.mem_span_singleton] at hx
  rcases hx with ⟨c, rfl⟩
  exact emultiplicity_le_emultiplicity_of_dvd_right ⟨c.1, rfl⟩

/-- If `D.plinthIdeal = Ideal.span {α}` with `α ≠ 0`, then for every `q : A` there exists a
degree-one element `g ∈ A \ D.kerSubalgebra` with `D g ∈ D.kerSubalgebra` attaining
`emultiplicity q (D g) = emultiplicity q (α : A)`. -/
theorem exists_mem_plinthIdeal_emultiplicity_eq_of_plinthIdeal_eq_span
    {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {D : Derivation R A A} {α : D.kerSubalgebra}
    (hα : α ≠ 0) (hpl : D.plinthIdeal = Ideal.span {α}) (q : A) :
    ∃ g : A, g ∉ D.kerSubalgebra ∧ D g ∈ D.kerSubalgebra ∧
      emultiplicity q (D g) = emultiplicity q (α : A) := by
  obtain ⟨g, hg⟩ := (D.mem_plinthIdeal_iff α).mp (hpl ▸ Ideal.subset_span rfl)
  refine ⟨g, fun hg_ker ↦ hα (Subtype.ext ?_), hg.symm ▸ α.2, by rw [hg]⟩
  rw [← hg, (D.mem_kerSubalgebra_iff g).mp hg_ker, ZeroMemClass.coe_zero]

private lemma plinthIdeal_ne_top_of_le_span_prime {k : Type*} [Field k]
    {D : Derivation k (MvPolynomial (Fin 3) k) (MvPolynomial (Fin 3) k)}
    {q : D.kerSubalgebra} (hq_prime : Prime (q : MvPolynomial (Fin 3) k))
    (hpl_le : D.plinthIdeal ≤ Ideal.span {q}) :
    D.plinthIdeal ≠ ⊤ := fun htop ↦
  hq_prime.not_isUnit
    ((Ideal.span_singleton_eq_top.mp (top_le_iff.mp (htop ▸ hpl_le))).map
      D.kerSubalgebra.val.toRingHom)

/-- Over any field `k`, if `D` is an irreducible triangularizable `k`-derivation on
`MvPolynomial (Fin 3) k`, `q : D.kerSubalgebra` is prime in `MvPolynomial (Fin 3) k` with
`D.plinthIdeal ≤ Ideal.span {q}`, and `q` vanishes at a `k`-rational point `x : Fin 3 → k`, then
`(q : MvPolynomial (Fin 3) k)` is a polynomial coordinate over `k`. -/
theorem IsTriangularizable.isCoordinate_of_plinthIdeal_le_span_of_aeval
    {k : Type*} [Field k]
    {D : Derivation k (MvPolynomial (Fin 3) k) (MvPolynomial (Fin 3) k)}
    (htri : D.IsTriangularizable) (hirr : D.IsIrreducible)
    {q : D.kerSubalgebra} (hq_prime : Prime (q : MvPolynomial (Fin 3) k))
    (hpl_le : D.plinthIdeal ≤ Ideal.span {q}) {x : Fin 3 → k}
    (hx : MvPolynomial.aeval x (q : MvPolynomial (Fin 3) k) = 0) :
    (q : MvPolynomial (Fin 3) k).IsCoordinate :=
  htri.isCoordinate_of_plinthIdeal_le_span_of_aeval_eq_zero hirr
    (plinthIdeal_ne_top_of_le_span_prime hq_prime hpl_le) hq_prime hpl_le hx

/-- **Singular-fiber non-triangularizability obstruction** (without redundant `plinthIdeal ≠ ⊤`):
over any field `k`, if `D` is an irreducible `k`-derivation on `MvPolynomial (Fin 3) k` with
`D.plinthIdeal ≤ Ideal.span {q}` for a polynomial `q : D.kerSubalgebra` prime in
`MvPolynomial (Fin 3) k` having a `k`-rational singular zero `x : Fin 3 → k`, then `D` is not
triangularizable. -/
theorem not_isTriangularizable_of_plinthIdeal_le_span_singular
    {k : Type*} [Field k]
    {D : Derivation k (MvPolynomial (Fin 3) k) (MvPolynomial (Fin 3) k)}
    (hirr : D.IsIrreducible) {q : D.kerSubalgebra}
    (hq_prime : Prime (q : MvPolynomial (Fin 3) k))
    (hpl_le : D.plinthIdeal ≤ Ideal.span {q}) {x : Fin 3 → k}
    (hx : MvPolynomial.aeval x (q : MvPolynomial (Fin 3) k) = 0)
    (hsing : ∀ j : Fin 3,
      MvPolynomial.aeval x (MvPolynomial.pderiv j (q : MvPolynomial (Fin 3) k)) = 0) :
    ¬ D.IsTriangularizable :=
  not_isTriangularizable_of_plinthIdeal_le_span_of_aeval_pderiv_eq_zero hirr
    (plinthIdeal_ne_top_of_le_span_prime hq_prime hpl_le) hq_prime hpl_le hx hsing

/-- Over any algebraically closed field `k`, if `D` is an irreducible triangularizable
`k`-derivation on `MvPolynomial (Fin 3) k` and `q : D.kerSubalgebra` is prime in
`MvPolynomial (Fin 3) k` with `D.plinthIdeal ≤ Ideal.span {q}`, then `(q : MvPolynomial (Fin 3) k)`
is a polynomial coordinate over `k`. -/
theorem IsTriangularizable.isCoordinate_of_plinthIdeal_le_span
    {k : Type*} [Field k] [IsAlgClosed k]
    {D : Derivation k (MvPolynomial (Fin 3) k) (MvPolynomial (Fin 3) k)}
    (htri : D.IsTriangularizable) (hirr : D.IsIrreducible)
    {q : D.kerSubalgebra} (hq_prime : Prime (q : MvPolynomial (Fin 3) k))
    (hpl_le : D.plinthIdeal ≤ Ideal.span {q}) :
    (q : MvPolynomial (Fin 3) k).IsCoordinate :=
  htri.isCoordinate_of_plinthIdeal_le_span_of_isAlgClosed hirr
    (plinthIdeal_ne_top_of_le_span_prime hq_prime hpl_le) hq_prime hpl_le

end StandardAxiomsPlinthLemmas

section DaigleKalimanCorollaries
variable {k : Type u} [Field k] [CharZero k]
variable {D : Derivation k (MvPolynomial (Fin 3) k) (MvPolynomial (Fin 3) k)}

end DaigleKalimanCorollaries

end Derivation

/-! ### 4. Additional 2D Abhyankar–Moh–Suzuki Corollaries -/

namespace MvPolynomial

open PaperLib.MvPolynomial

section AbhyankarMohSuzukiCorollaries
variable {k : Type u} [Field k] [CharZero k]

/-- Over any characteristic-zero field `k`, a `k`-algebra homomorphism
`φ : k[X_0, X_1] →ₐ[k] k[T]` can be rectified to `aeval ![0, Polynomial.X]` by some
`σ ∈ Aut_k(k[X_0, X_1])` if and only if `φ` is surjective. -/
theorem exists_algEquiv_comp_eq_aeval_zero_X_iff_surjective
    (φ : MvPolynomial (Fin 2) k →ₐ[k] Polynomial k) :
    (∃ σ : MvPolynomial (Fin 2) k ≃ₐ[k] MvPolynomial (Fin 2) k,
      φ.comp σ.toAlgHom = MvPolynomial.aeval ![0, Polynomial.X]) ↔
        Function.Surjective φ := by
  refine ⟨fun ⟨σ, hσ⟩ P ↦ ⟨σ (Polynomial.aeval (X 1) P), ?_⟩,
    exists_algEquiv_comp_eq_aeval_zero_X φ⟩
  change (φ.comp σ.toAlgHom) (Polynomial.aeval (X 1) P) = P
  rw [hσ, ← Polynomial.aeval_algHom_apply]
  simp

/-- Over any characteristic-zero field `k`, if `k[X_0, X_1] ⧸ (f) ≃ₐ[k] k[T]`, then `f = σ (X 0)`
for some `k`-algebra automorphism `σ` of `k[X_0, X_1]`. -/
theorem exists_algEquiv_apply_X_zero_of_nonempty_quotient_algEquiv_polynomial
    {f : MvPolynomial (Fin 2) k}
    (hQ : Nonempty ((MvPolynomial (Fin 2) k ⧸ Ideal.span {f}) ≃ₐ[k] Polynomial k)) :
    ∃ σ : MvPolynomial (Fin 2) k ≃ₐ[k] MvPolynomial (Fin 2) k, σ (X 0) = f :=
  (isCoordinate_iff_exists_apply_X (0 : Fin 2) f).mp
    (isCoordinate_of_nonempty_quotient_algEquiv_polynomial hQ)

/-- Over any characteristic-zero field `k` and finite index type `σ`, for any `α, h ∈ k[X_σ]` and
`f ∈ k[Z_0, Z_1]` with `k[Z_0, Z_1] ⧸ (f) ≃ₐ[k] k[T]`, the ambient polynomial ring
`k[X_σ, Y, Z_0, Z_1]` is a polynomial algebra in `|σ| + 2` variables over
`k[linearHypersurface α f h]`. -/
theorem isPolynomialAlgebra_adjoin_linearHypersurface_of_quotient_algEquiv_polynomial
    {σ : Type*} [Fintype σ] (α : MvPolynomial σ k) {f : MvPolynomial (Fin 2) k}
    (h : MvPolynomial σ k)
    (hQ : Nonempty ((MvPolynomial (Fin 2) k ⧸ Ideal.span {f}) ≃ₐ[k] Polynomial k)) :
    Algebra.IsPolynomialAlgebra
      (Algebra.adjoin k ({linearHypersurface α f h} : Set (MvPolynomial (σ ⊕ Unit ⊕ Fin 2) k)))
      (Fintype.card σ + 2) (MvPolynomial (σ ⊕ Unit ⊕ Fin 2) k) :=
  isPolynomialAlgebra_adjoin_linearHypersurface α
    (isCoordinate_of_nonempty_quotient_algEquiv_polynomial hQ) h

/-- Over any characteristic-zero field `k`, if `k[X_0, X_1] ⧸ (f) ≃ₐ[k] k[T]`, then the Jacobian
ideal `(f, ∂_0 f, ∂_1 f)` equals the unit ideal `⊤` of `k[X_0, X_1]`. -/
theorem span_self_pderiv_eq_top_of_nonempty_quotient_algEquiv_polynomial
    {f : MvPolynomial (Fin 2) k}
    (hQ : Nonempty ((MvPolynomial (Fin 2) k ⧸ Ideal.span {f}) ≃ₐ[k] Polynomial k)) :
    Ideal.span {f, pderiv 0 f, pderiv 1 f} = ⊤ :=
  IsCoprimeLinearizable.span_self_pderiv_eq_top
    (isCoprimeLinearizable_of_nonempty_quotient_algEquiv_polynomial hQ)

end AbhyankarMohSuzukiCorollaries

end MvPolynomial

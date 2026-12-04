/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
public import TauCeti.RingTheory.Norm.Projective
public import TauCeti.RingTheory.WeilRestriction.Basic

/-!
# Affine Space, Closed Subscheme, and Principal Open Presentations of Weil Restrictions

Let `A` be a commutative ring, `B` a finite projective `A`-algebra, and `C` a commutative
`B`-algebra. Following Bosch--Lütkebohmert--Raynaud (*Néron Models*, §7.6), this module establishes
presentations for the Weil restriction `WeilRestriction A B C` of polynomial algebras, quotient
algebras (closed subschemes), and principal localizations (principal open subschemes), proved
unconditionally under standard Lean axioms:

1. **Coordinate-Free Affine Line and Basis Polynomial Presentations**:
   `PaperLib.WeilRestriction.universalCoefficientLinearMap A B c` extracts universal coefficients
   linearly in the dual; `PaperLib.WeilRestriction.symmetricDualAlgEquiv A B` gives
   `WeilRestriction A B (Polynomial B) ≃ₐ[A] SymmetricAlgebra A (Module.Dual A B)`; and for a
   finite `A`-basis `b` of `B`, `PaperLib.WeilRestriction.polynomialAlgEquiv b` and
   `PaperLib.WeilRestriction.mvPolynomialAlgEquiv σ b` identify
   `WeilRestriction A B (Polynomial B) ≃ₐ[A] MvPolynomial ι A` and
   `WeilRestriction A B (MvPolynomial σ B) ≃ₐ[A] MvPolynomial (σ × ι) A`.
2. **Closed Subschemes and Quotient Kernels**:
   For `J : Ideal C`, `PaperLib.WeilRestriction.quotientIdeal A B J` satisfies
   `PaperLib.WeilRestriction.quotientIdeal_le_ker_iff`, reduces to spanning sets and coordinate
   systems (`quotientIdeal_span`, `quotientIdeal_span_of_coords`, `quotientIdeal_span_of_basis`),
   preserves finite generation (`quotientIdeal_fg`), equals `ker (map A B (Ideal.Quotient.mkₐ B J))`
   (`ker_map_quotientMk`), and induces `PaperLib.WeilRestriction.quotientAlgEquiv`.
3. **Principal Open Subschemes and Universal Projective Norm**:
   `PaperLib.WeilRestriction.universalNorm A B` applies `Algebra.projectiveNorm` to the commuted
   universal point without freeness on `B`, commutes with base change (`map_universalNorm`),
   detects units (`isUnit_map_universalNorm_iff`), and identifies `WeilRestriction A B C_f` with
   localization away from `universalNorm A B f` (`localizationAwayAlgEquiv`,
   `isLocalizationAway_universalNorm`).
4. **Nontriviality and Separation over `ℤ × ℤ`**:
   Over `B = ℤ × ℤ` and `C = Polynomial B`, `universalNorm` separates `1` from `Polynomial.X`,
   and `quotientIdeal` of `Ideal.span {Polynomial.X}` is neither `⊤` nor `⊥`.

## Main definitions

* `PaperLib.WeilRestriction.universalCoefficientLinearMap`,
  `PaperLib.WeilRestriction.symmetricDualAlgEquiv`,
  `PaperLib.WeilRestriction.polynomialAlgEquiv`,
  `PaperLib.WeilRestriction.mvPolynomialAlgEquiv`: coordinate-free symmetric-algebra and basis
  polynomial presentations of Weil restrictions.
* `PaperLib.WeilRestriction.quotientIdeal`, `PaperLib.WeilRestriction.quotientAlgEquiv`:
  universal coefficient ideal and closed-subscheme quotient presentation.
* `PaperLib.WeilRestriction.universalNorm`, `PaperLib.WeilRestriction.universalNormMonoidHom`,
  `PaperLib.WeilRestriction.localizationAwayAlgEquiv`: universal projective norm and
  principal-open localization presentation.

## Main results

* `PaperLib.WeilRestriction.symmetricDualAlgEquiv_universalCoefficient_X`,
  `PaperLib.WeilRestriction.homEquiv_comp_symmetricDualAlgEquiv_X`,
  `PaperLib.WeilRestriction.homEquiv_comp_symmetricDualAlgEquiv_X_of_coords`,
  `PaperLib.WeilRestriction.polynomialAlgEquiv_universalCoefficient_X_of_dual`,
  `PaperLib.WeilRestriction.homEquiv_comp_polynomialAlgEquiv_X`,
  `PaperLib.WeilRestriction.homEquiv_comp_mvPolynomialAlgEquiv_X`: generator and `T`-point
  characterizations of the symmetric-algebra and polynomial presentations.
* `PaperLib.WeilRestriction.quotientIdeal_span`,
  `PaperLib.WeilRestriction.quotientIdeal_span_of_coords`,
  `PaperLib.WeilRestriction.quotientIdeal_span_of_basis`,
  `PaperLib.WeilRestriction.quotientIdeal_fg`,
  `PaperLib.WeilRestriction.quotientIdeal_le_ker_iff`,
  `PaperLib.WeilRestriction.ker_map_quotientMk`,
  `PaperLib.WeilRestriction.quotientAlgEquiv_mk`,
  `PaperLib.WeilRestriction.quotientAlgEquiv_symm_universalCoefficient`: spanning-set and
  coordinate reductions, finite generation, kernel adjunction, and quotient exactness.
* `PaperLib.WeilRestriction.universalNorm_algebraMap`,
  `PaperLib.WeilRestriction.universalNorm_eq_norm`,
  `PaperLib.WeilRestriction.map_universalNorm`,
  `PaperLib.WeilRestriction.isUnit_map_universalNorm_iff`,
  `PaperLib.WeilRestriction.isUnit_universalNorm_iff`,
  `PaperLib.WeilRestriction.isUnit_map_universalNorm_of_isLocalizationAway`,
  `PaperLib.WeilRestriction.localizationAwayAlgEquiv_comp_map`,
  `PaperLib.WeilRestriction.isLocalizationAway_universalNorm`: base-change compatibility,
  free-basis agreement, unit detection, and principal-open localization isomorphism.

## References

* S. Bosch, W. Lütkebohmert, and M. Raynaud, *Néron Models*, Ergebnisse der Mathematik und ihrer
  Grenzgebiete (3) 21, Springer-Verlag, Berlin (1990), §7.6, Prop. 2,
  doi:10.1007/978-3-642-51438-8.
* [A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique. I: Le langage des
  schémas*][grothendieck-1971] (1971), Springer-Verlag, Berlin-New York, ISBN 978-3-540-05113-8,
  Zbl 0203.23301.
* O. Goldman, *Determinants in Projective Modules*, Nagoya Math. J. 18 (1961), 27--36,
  doi:10.1017/s002776300000221x.
* M.-A. Knus, *Quadratic and Hermitian Forms over Rings*, Grundlehren der mathematischen
  Wissenschaften 294, Springer-Verlag, Berlin (1991), doi:10.1007/978-3-642-75401-2.
* B. Conrad, O. Gabber, and G. Prasad, *Pseudo-reductive Groups*, 2nd ed., New Mathematical
  Monographs 26, Cambridge University Press (2015), Prop. A.5.2.
* [The Stacks Project Authors, *Stacks Project*][stacks-project] (2018), Tag 05Y9 (Restriction of
  scalars).

## Tags

Weil restriction, symmetric algebra, projective norm, closed immersion, principal open localization
-/

public section

noncomputable section

open Algebra TensorProduct MvPolynomial
open scoped TensorProduct

namespace PaperLib.WeilRestriction

open TauCeti.Algebra
open TauCeti.Algebra.WeilRestriction

/-! ### 1. Coordinate-Free Affine Line and Multivariate Polynomial Presentations -/

section LinearHelpers

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]

private lemma comm_lTensor_eq_rTensor_comm {T T' : Type*} [CommRing T] [Algebra A T]
    [CommRing T'] [Algebra A T'] (g : T →ₐ[A] T') (z : B ⊗[A] T) :
    TensorProduct.comm A B T' (Algebra.TensorProduct.lTensor (S := B) B g z) =
      g.toLinearMap.rTensor B (TensorProduct.comm A B T z) := by
  induction z using TensorProduct.inductionOn with
  | tmul b t => simp
  | add x y hx hy => simp [hx, hy]

private lemma exists_dual_coords [Module.Finite A B] [Module.Projective A B] :
    ∃ (n : ℕ) (b : Fin n → B) (ψ : Fin n → Module.Dual A B),
      ∀ x : B, ∑ j, ψ j x • b j = x := by
  obtain ⟨n, p, q, -, -, hpq⟩ := Module.Finite.exists_comp_eq_id_of_projective A B
  refine ⟨n, fun j ↦ p (Pi.single j 1), fun j ↦ LinearMap.proj j ∘ₗ q, fun x ↦ ?_⟩
  simpa only [LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.id_apply, ← map_smul,
    ← map_sum, ← pi_eq_sum_univ'] using LinearMap.congr_fun hpq x

private lemma eq_zero_of_forall_tensorComponent_comm_eq_zero [Module.Finite A B]
    [Module.Projective A B] {T : Type*} [CommRing T] [Algebra A T] {z : B ⊗[A] T}
    (hz : ∀ φ : Module.Dual A B, LinearMap.tensorComponent φ (TensorProduct.comm A B T z) = 0) :
    z = 0 := by
  apply (TensorProduct.comm A B T).injective
  apply (LinearMap.tensorComponentEquiv (R := A) (M := T) (N := B)).injective
  ext φ
  simp [hz φ]

private lemma tensorComponent_comm_sum_basis_tmul {ι T : Type*} [Fintype ι] [CommRing T]
    [Algebra A T] (b : Module.Basis ι A B) (t : ι → T) (i : ι) :
    LinearMap.tensorComponent (b.coord i)
      (TensorProduct.comm A B T (∑ j, b j ⊗ₜ[A] t j)) = t i := by
  classical
  simp [map_sum, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]

end LinearHelpers

section UniversalCoefficientLinearMap

variable (A B : Type*) {C : Type*} [CommRing A] [CommRing B] [CommRing C]
  [Algebra A B] [Algebra B C] [Module.Finite A B] [Module.Projective A B]

/-- Evaluating universal coefficients at a fixed element `c : C` as an `A`-linear map from the
dual module `Module.Dual A B` to `WeilRestriction A B C`. -/
def universalCoefficientLinearMap (c : C) :
    Module.Dual A B →ₗ[A] WeilRestriction A B C where
  toFun φ := universalCoefficient φ c
  map_add' φ ψ := universalCoefficient_add_left φ ψ c
  map_smul' a φ := universalCoefficient_smul_left a φ c

variable {A B}

/-- Explicit formula for `universalCoefficientLinearMap`. -/
theorem universalCoefficientLinearMap_def (c : C) :
    universalCoefficientLinearMap A B c =
      { toFun := fun φ ↦ universalCoefficient φ c
        map_add' := fun φ ψ ↦ universalCoefficient_add_left φ ψ c
        map_smul' := fun a φ ↦ universalCoefficient_smul_left a φ c } := (rfl)

/-- Evaluating `universalCoefficientLinearMap A B c` at `φ` gives `universalCoefficient φ c`. -/
@[simp, grind =]
theorem universalCoefficientLinearMap_apply (c : C) (φ : Module.Dual A B) :
    universalCoefficientLinearMap A B c φ = universalCoefficient φ c := (rfl)

/-- `universalCoefficientLinearMap A B` vanishes at `0 : C`. -/
@[simp]
theorem universalCoefficientLinearMap_zero : universalCoefficientLinearMap A B (0 : C) = 0 := by
  ext φ; simp

/-- `universalCoefficientLinearMap A B` is additive in `c : C`. -/
@[simp]
theorem universalCoefficientLinearMap_add (c d : C) :
    universalCoefficientLinearMap A B (c + d) =
      universalCoefficientLinearMap A B c + universalCoefficientLinearMap A B d := by
  ext φ; simp

/-- Scaling `c : C` by `algebraMap A B a` scales `universalCoefficientLinearMap A B c` by `a`. -/
@[simp]
theorem universalCoefficientLinearMap_smul (a : A) (c : C) :
    universalCoefficientLinearMap A B (algebraMap A B a • c) =
      a • universalCoefficientLinearMap A B c := by
  ext φ; simp [universalCoefficient_smul_right]

end UniversalCoefficientLinearMap

section SymmetricDualPresentation

variable (A B : Type*) [CommRing A] [CommRing B] [Algebra A B]
  [Module.Finite A B] [Module.Projective A B]

-- Projective Casimir element in `B ⊗[A] SymmetricAlgebra A (Module.Dual A B)`.
private def symmetricDualCasimir : B ⊗[A] SymmetricAlgebra A (Module.Dual A B) :=
  TensorProduct.comm A (SymmetricAlgebra A (Module.Dual A B)) B
    ((LinearMap.tensorComponentEquiv (R := A)
      (M := SymmetricAlgebra A (Module.Dual A B)) (N := B)).symm
      (SymmetricAlgebra.ι A (Module.Dual A B)))

private lemma tensorComponent_comm_symmetricDualCasimir (φ : Module.Dual A B) :
    LinearMap.tensorComponent φ
      (TensorProduct.comm A B (SymmetricAlgebra A (Module.Dual A B))
        (symmetricDualCasimir A B)) =
      SymmetricAlgebra.ι A (Module.Dual A B) φ := by
  simp [symmetricDualCasimir, ← LinearMap.tensorComponentEquiv_apply]

private lemma lTensor_lift_symmetricDualCasimir :
    Algebra.TensorProduct.lTensor (S := B) B
      (SymmetricAlgebra.lift (universalCoefficientLinearMap A B (Polynomial.X : Polynomial B)))
      (symmetricDualCasimir A B) =
    universalPoint A B (Polynomial B) Polynomial.X := by
  apply (TensorProduct.comm A B (WeilRestriction A B (Polynomial B))).injective
  apply (LinearMap.tensorComponentEquiv (R := A)
    (M := WeilRestriction A B (Polynomial B)) (N := B)).injective
  ext φ
  rw [LinearMap.tensorComponentEquiv_apply, LinearMap.tensorComponentEquiv_apply,
    ← universalCoefficient_def, comm_lTensor_eq_rTensor_comm,
    LinearMap.tensorComponent_rTensor, tensorComponent_comm_symmetricDualCasimir]
  simp

/-- **Coordinate-free affine-line presentation of the Weil restriction.** For a finite projective
`A`-algebra `B` (with no freeness or basis assumption), the Weil restriction of `Polynomial B` is
canonically isomorphic as an `A`-algebra to `SymmetricAlgebra A (Module.Dual A B)`. -/
def symmetricDualAlgEquiv :
    WeilRestriction A B (Polynomial B) ≃ₐ[A] SymmetricAlgebra A (Module.Dual A B) :=
  AlgEquiv.ofAlgHom
    ((homEquiv A B (Polynomial B) (SymmetricAlgebra A (Module.Dual A B))).symm
      (Polynomial.aeval (symmetricDualCasimir A B)))
    (SymmetricAlgebra.lift (universalCoefficientLinearMap A B (Polynomial.X : Polynomial B)))
    (SymmetricAlgebra.algHom_ext <| LinearMap.ext fun φ ↦ by
      change (homEquiv A B (Polynomial B) (SymmetricAlgebra A (Module.Dual A B))).symm
        (Polynomial.aeval (symmetricDualCasimir A B))
        (SymmetricAlgebra.lift (universalCoefficientLinearMap A B (Polynomial.X : Polynomial B))
          (SymmetricAlgebra.ι A (Module.Dual A B) φ)) =
        SymmetricAlgebra.ι A (Module.Dual A B) φ
      rw [SymmetricAlgebra.lift_ι_apply, universalCoefficientLinearMap_apply,
        map_universalCoefficient, Equiv.apply_symm_apply, Polynomial.aeval_X,
        tensorComponent_comm_symmetricDualCasimir])
    ((homEquiv A B (Polynomial B) (WeilRestriction A B (Polynomial B))).injective <| by
      rw [homEquiv_comp, Equiv.apply_symm_apply, homEquiv_apply]
      exact Polynomial.algHom_ext <| by simp [lTensor_lift_symmetricDualCasimir])

variable {A B}

/-- The inverse of `symmetricDualAlgEquiv A B` as an `A`-algebra homomorphism is the universal
symmetric-algebra lift of `universalCoefficientLinearMap A B Polynomial.X`. -/
theorem symmetricDualAlgEquiv_def :
    (symmetricDualAlgEquiv A B).symm.toAlgHom =
      SymmetricAlgebra.lift (universalCoefficientLinearMap A B (Polynomial.X : Polynomial B)) :=
  (rfl)

/-- `symmetricDualAlgEquiv A B` sends `universalCoefficient φ Polynomial.X` to
`SymmetricAlgebra.ι A (Module.Dual A B) φ`. -/
@[simp, grind =]
theorem symmetricDualAlgEquiv_universalCoefficient_X (φ : Module.Dual A B) :
    symmetricDualAlgEquiv A B (universalCoefficient φ (Polynomial.X : Polynomial B)) =
      SymmetricAlgebra.ι A (Module.Dual A B) φ := by
  change (homEquiv A B (Polynomial B) (SymmetricAlgebra A (Module.Dual A B))).symm
    (Polynomial.aeval (symmetricDualCasimir A B))
    (universalCoefficient φ (Polynomial.X : Polynomial B)) = _
  rw [map_universalCoefficient, Equiv.apply_symm_apply, Polynomial.aeval_X,
    tensorComponent_comm_symmetricDualCasimir]

/-- The inverse of `symmetricDualAlgEquiv A B` sends `SymmetricAlgebra.ι A (Module.Dual A B) φ` to
`universalCoefficient φ Polynomial.X`. -/
@[simp, grind =]
theorem symmetricDualAlgEquiv_symm_ι (φ : Module.Dual A B) :
    (symmetricDualAlgEquiv A B).symm (SymmetricAlgebra.ι A (Module.Dual A B) φ) =
      universalCoefficient φ (Polynomial.X : Polynomial B) :=
  (symmetricDualAlgEquiv A B).symm_apply_eq.mpr
    (symmetricDualAlgEquiv_universalCoefficient_X φ).symm

/-- On `T`-points, precomposing `g : SymmetricAlgebra A (Module.Dual A B) →ₐ[A] T` with
`symmetricDualAlgEquiv A B` classifies the `B`-algebra map out of `Polynomial B` sending `X` to
the tensor in `B ⊗[A] T` whose dual contraction is `g ∘ SymmetricAlgebra.ι`. -/
theorem homEquiv_comp_symmetricDualAlgEquiv_X {T : Type*} [CommRing T] [Algebra A T]
    (g : SymmetricAlgebra A (Module.Dual A B) →ₐ[A] T) :
    homEquiv A B (Polynomial B) T (g.comp (symmetricDualAlgEquiv A B).toAlgHom) Polynomial.X =
      TensorProduct.comm A T B
        ((LinearMap.tensorComponentEquiv (R := A) (M := T) (N := B)).symm
          (g.toLinearMap ∘ₗ SymmetricAlgebra.ι A (Module.Dual A B))) := by
  have h1 : homEquiv A B (Polynomial B) _ (symmetricDualAlgEquiv A B).toAlgHom =
      Polynomial.aeval (symmetricDualCasimir A B) := Equiv.apply_symm_apply _ _
  rw [homEquiv_comp, AlgHom.comp_apply, h1, Polynomial.aeval_X]
  apply (TensorProduct.comm A B T).injective
  apply (LinearMap.tensorComponentEquiv (R := A) (M := T) (N := B)).injective
  ext φ
  rw [LinearMap.tensorComponentEquiv_apply, comm_lTensor_eq_rTensor_comm,
    LinearMap.tensorComponent_rTensor, tensorComponent_comm_symmetricDualCasimir]
  simp

/-- Given any finite projective coordinate expansion `x = ∑ j, ψ j x • b j` on `B`, the `T`-point
of `Polynomial B` classified by `g.comp (symmetricDualAlgEquiv A B)` sends `X` to the explicit
Casimir sum `∑ j, b j ⊗ₜ g (SymmetricAlgebra.ι A (Module.Dual A B) (ψ j))`. -/
theorem homEquiv_comp_symmetricDualAlgEquiv_X_of_coords {ι T : Type*} [Fintype ι] [CommRing T]
    [Algebra A T] (b : ι → B) (ψ : ι → Module.Dual A B) (hb : ∀ x : B, ∑ j, ψ j x • b j = x)
    (g : SymmetricAlgebra A (Module.Dual A B) →ₐ[A] T) :
    homEquiv A B (Polynomial B) T (g.comp (symmetricDualAlgEquiv A B).toAlgHom) Polynomial.X =
      ∑ j, b j ⊗ₜ[A] g (SymmetricAlgebra.ι A (Module.Dual A B) (ψ j)) := by
  rw [homEquiv_comp_symmetricDualAlgEquiv_X]
  apply (TensorProduct.comm A B T).injective
  have hcomm := TensorProduct.comm_symm A B T ▸
    (TensorProduct.comm A B T).apply_symm_apply
      ((LinearMap.tensorComponentEquiv (R := A) (M := T) (N := B)).symm
        (g.toLinearMap ∘ₗ SymmetricAlgebra.ι A (Module.Dual A B)))
  rw [hcomm, ← LinearMap.sum_tensorComponent_tmul b ψ hb
    ((LinearMap.tensorComponentEquiv (R := A) (M := T) (N := B)).symm
      (g.toLinearMap ∘ₗ SymmetricAlgebra.ι A (Module.Dual A B))), map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← LinearMap.tensorComponentEquiv_apply, LinearEquiv.apply_symm_apply, LinearMap.comp_apply,
    AlgHom.toLinearMap_apply, TensorProduct.comm_tmul]

end SymmetricDualPresentation

section BasisPolynomialPresentations

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
  [Module.Finite A B] [Module.Projective A B]

/-- **Univariate polynomial presentation in a basis.** Given a finite `A`-basis `b` of `B` indexed
by `ι`, the Weil restriction of `Polynomial B` is canonically isomorphic as an `A`-algebra to
`MvPolynomial ι A`, matching `universalCoefficient (b.coord i) Polynomial.X` with `X i`. -/
def polynomialAlgEquiv {ι : Type*} [Fintype ι] (b : Module.Basis ι A B) :
    WeilRestriction A B (Polynomial B) ≃ₐ[A] MvPolynomial ι A :=
  AlgEquiv.ofAlgHom
    ((homEquiv A B (Polynomial B) (MvPolynomial ι A)).symm
      (Polynomial.aeval (∑ i, b i ⊗ₜ[A] MvPolynomial.X i)))
    (MvPolynomial.aeval fun i ↦ universalCoefficient (b.coord i) (Polynomial.X : Polynomial B))
    (MvPolynomial.algHom_ext fun i ↦ by
      simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, AlgHom.id_apply]
      rw [map_universalCoefficient, Equiv.apply_symm_apply, Polynomial.aeval_X]
      exact tensorComponent_comm_sum_basis_tmul b MvPolynomial.X i)
    ((homEquiv A B (Polynomial B) (WeilRestriction A B (Polynomial B))).injective <| by
      rw [homEquiv_comp, Equiv.apply_symm_apply, homEquiv_apply]
      exact Polynomial.algHom_ext <| by simp [map_sum, b.sum_tmul_universalCoefficient])

/-- Explicit formula for the inverse of `polynomialAlgEquiv b` as evaluation at the basis
universal coefficients of `Polynomial.X`. -/
theorem polynomialAlgEquiv_def {ι : Type*} [Fintype ι] (b : Module.Basis ι A B) :
    (polynomialAlgEquiv b).symm.toAlgHom =
      MvPolynomial.aeval fun i ↦ universalCoefficient (b.coord i) (Polynomial.X : Polynomial B) :=
  (rfl)

/-- `polynomialAlgEquiv b` sends `universalCoefficient (b.coord i) Polynomial.X` to `X i`. -/
@[simp, grind =]
theorem polynomialAlgEquiv_universalCoefficient_X {ι : Type*} [Fintype ι]
    (b : Module.Basis ι A B) (i : ι) :
    polynomialAlgEquiv b (universalCoefficient (b.coord i) (Polynomial.X : Polynomial B)) =
      MvPolynomial.X i := by
  change (homEquiv A B (Polynomial B) (MvPolynomial ι A)).symm
    (Polynomial.aeval (∑ j, b j ⊗ₜ[A] MvPolynomial.X j))
    (universalCoefficient (b.coord i) (Polynomial.X : Polynomial B)) = MvPolynomial.X i
  rw [map_universalCoefficient, Equiv.apply_symm_apply, Polynomial.aeval_X]
  exact tensorComponent_comm_sum_basis_tmul b MvPolynomial.X i

/-- Under `polynomialAlgEquiv b`, the universal coefficient of `Polynomial.X` attached to any dual
functional `φ : Module.Dual A B` maps to `∑ i, φ (b i) • MvPolynomial.X i`. -/
theorem polynomialAlgEquiv_universalCoefficient_X_of_dual {ι : Type*} [Fintype ι]
    (b : Module.Basis ι A B) (φ : Module.Dual A B) :
    polynomialAlgEquiv b (universalCoefficient φ (Polynomial.X : Polynomial B)) =
      ∑ i, φ (b i) • MvPolynomial.X i := by
  have hφ : φ = ∑ i, φ (b i) • b.coord i := LinearMap.ext fun x ↦ by
    conv_lhs => rw [← b.sum_repr x]
    simp
  conv_lhs => rw [← universalCoefficientLinearMap_apply _ φ, hφ]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, map_smul, universalCoefficientLinearMap_apply,
    polynomialAlgEquiv_universalCoefficient_X]

/-- The inverse of `polynomialAlgEquiv b` sends `MvPolynomial.X i` to
`universalCoefficient (b.coord i) Polynomial.X`. -/
@[simp, grind =]
theorem polynomialAlgEquiv_symm_X {ι : Type*} [Fintype ι]
    (b : Module.Basis ι A B) (i : ι) :
    (polynomialAlgEquiv b).symm (MvPolynomial.X i) =
      universalCoefficient (b.coord i) (Polynomial.X : Polynomial B) :=
  (polynomialAlgEquiv b).symm_apply_eq.mpr (polynomialAlgEquiv_universalCoefficient_X b i).symm

/-- On `T`-points, precomposing `g : MvPolynomial ι A →ₐ[A] T` with `polynomialAlgEquiv b`
classifies the `B`-algebra map sending `Polynomial.X` to `∑ i, b i ⊗ₜ g (MvPolynomial.X i)`. -/
theorem homEquiv_comp_polynomialAlgEquiv_X {ι T : Type*} [Fintype ι] [CommRing T] [Algebra A T]
    (b : Module.Basis ι A B) (g : MvPolynomial ι A →ₐ[A] T) :
    homEquiv A B (Polynomial B) T (g.comp (polynomialAlgEquiv b).toAlgHom) Polynomial.X =
      ∑ i, b i ⊗ₜ[A] g (MvPolynomial.X i) := by
  have h1 : homEquiv A B (Polynomial B) (MvPolynomial ι A) (polynomialAlgEquiv b).toAlgHom =
      Polynomial.aeval (∑ i, b i ⊗ₜ[A] MvPolynomial.X i) := Equiv.apply_symm_apply _ _
  rw [homEquiv_comp, AlgHom.comp_apply, h1, Polynomial.aeval_X, map_sum]
  simp

/-- **Multivariate polynomial presentation in a basis.** For any variable index type `σ`
and finite `A`-basis `b` of `B` indexed by `ι`, the Weil restriction of `MvPolynomial σ B` is
canonically isomorphic as an `A`-algebra to `MvPolynomial (σ × ι) A`, matching
`universalCoefficient (b.coord i) (MvPolynomial.X s)` with `MvPolynomial.X (s, i)`. -/
def mvPolynomialAlgEquiv (σ : Type*) {ι : Type*} [Fintype ι]
    (b : Module.Basis ι A B) :
    WeilRestriction A B (MvPolynomial σ B) ≃ₐ[A] MvPolynomial (σ × ι) A :=
  AlgEquiv.ofAlgHom
    ((homEquiv A B (MvPolynomial σ B) (MvPolynomial (σ × ι) A)).symm
      (MvPolynomial.aeval fun s ↦ ∑ i, b i ⊗ₜ[A] MvPolynomial.X (s, i)))
    (MvPolynomial.aeval fun p : σ × ι ↦
      universalCoefficient (b.coord p.2) (MvPolynomial.X p.1 : MvPolynomial σ B))
    (MvPolynomial.algHom_ext fun ⟨s, i⟩ ↦ by
      simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, AlgHom.id_apply]
      rw [map_universalCoefficient, Equiv.apply_symm_apply, MvPolynomial.aeval_X]
      exact tensorComponent_comm_sum_basis_tmul b (fun j ↦ MvPolynomial.X (s, j)) i)
    ((homEquiv A B (MvPolynomial σ B) (WeilRestriction A B (MvPolynomial σ B))).injective <| by
      rw [homEquiv_comp, Equiv.apply_symm_apply, homEquiv_apply]
      exact MvPolynomial.algHom_ext fun s ↦ by simp [map_sum, b.sum_tmul_universalCoefficient])

/-- Explicit formula for the inverse of `mvPolynomialAlgEquiv σ b` as evaluation at the basis
universal coefficients of the generators `MvPolynomial.X s`. -/
theorem mvPolynomialAlgEquiv_def (σ : Type*) {ι : Type*} [Fintype ι]
    (b : Module.Basis ι A B) :
    (mvPolynomialAlgEquiv σ b).symm.toAlgHom = MvPolynomial.aeval fun p : σ × ι ↦
      universalCoefficient (b.coord p.2) (MvPolynomial.X p.1 : MvPolynomial σ B) := (rfl)

/-- `mvPolynomialAlgEquiv σ b` sends `universalCoefficient (b.coord i) (MvPolynomial.X s)` to
`MvPolynomial.X (s, i)`. -/
@[simp, grind =]
theorem mvPolynomialAlgEquiv_universalCoefficient_X (σ : Type*) {ι : Type*} [Fintype ι]
    (b : Module.Basis ι A B) (s : σ) (i : ι) :
    mvPolynomialAlgEquiv σ b
      (universalCoefficient (b.coord i) (MvPolynomial.X s : MvPolynomial σ B)) =
      MvPolynomial.X (s, i) := by
  change (homEquiv A B (MvPolynomial σ B) (MvPolynomial (σ × ι) A)).symm
    (MvPolynomial.aeval fun t ↦ ∑ j, b j ⊗ₜ[A] MvPolynomial.X (t, j))
    (universalCoefficient (b.coord i) (MvPolynomial.X s : MvPolynomial σ B)) = MvPolynomial.X (s, i)
  rw [map_universalCoefficient, Equiv.apply_symm_apply, MvPolynomial.aeval_X]
  exact tensorComponent_comm_sum_basis_tmul b (fun j ↦ MvPolynomial.X (s, j)) i

/-- The inverse of `mvPolynomialAlgEquiv σ b` sends `MvPolynomial.X (s, i)` to
`universalCoefficient (b.coord i) (MvPolynomial.X s)`. -/
@[simp, grind =]
theorem mvPolynomialAlgEquiv_symm_X (σ : Type*) {ι : Type*} [Fintype ι]
    (b : Module.Basis ι A B) (s : σ) (i : ι) :
    (mvPolynomialAlgEquiv σ b).symm (MvPolynomial.X (s, i)) =
      universalCoefficient (b.coord i) (MvPolynomial.X s : MvPolynomial σ B) :=
  (mvPolynomialAlgEquiv σ b).symm_apply_eq.mpr
    (mvPolynomialAlgEquiv_universalCoefficient_X σ b s i).symm

/-- On `T`-points, precomposing `g : MvPolynomial (σ × ι) A →ₐ[A] T` with
`mvPolynomialAlgEquiv σ b` classifies the `B`-algebra map sending `MvPolynomial.X s` to
`∑ i, b i ⊗ₜ g (MvPolynomial.X (s, i))`. -/
theorem homEquiv_comp_mvPolynomialAlgEquiv_X (σ : Type*) {ι T : Type*} [Fintype ι]
    [CommRing T] [Algebra A T] (b : Module.Basis ι A B)
    (g : MvPolynomial (σ × ι) A →ₐ[A] T) (s : σ) :
    homEquiv A B (MvPolynomial σ B) T (g.comp (mvPolynomialAlgEquiv σ b).toAlgHom)
      (MvPolynomial.X s) = ∑ i, b i ⊗ₜ[A] g (MvPolynomial.X (s, i)) := by
  have h1 : homEquiv A B (MvPolynomial σ B) (MvPolynomial (σ × ι) A)
      (mvPolynomialAlgEquiv σ b).toAlgHom =
      MvPolynomial.aeval fun t ↦ ∑ i, b i ⊗ₜ[A] MvPolynomial.X (t, i) := Equiv.apply_symm_apply _ _
  rw [homEquiv_comp, AlgHom.comp_apply, h1, MvPolynomial.aeval_X, map_sum]
  simp

end BasisPolynomialPresentations

/-! ### 2. Closed Subschemes and Quotient Kernels -/

section QuotientIdeal

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
  [Algebra A B] [Algebra B C] [Module.Finite A B] [Module.Projective A B]

variable (A B) in
/-- The ideal of `WeilRestriction A B C` defining the closed subscheme associated to `J : Ideal C`,
generated by all `universalCoefficient φ c` with `φ : Module.Dual A B` and `c ∈ J`. -/
def quotientIdeal (J : Ideal C) : Ideal (WeilRestriction A B C) :=
  Ideal.span { w | ∃ (φ : Module.Dual A B) (c : C), c ∈ J ∧ universalCoefficient φ c = w }

/-- Explicit spanning-set definition of `quotientIdeal A B J`. -/
theorem quotientIdeal_def (J : Ideal C) :
    quotientIdeal A B J =
      Ideal.span { w | ∃ (φ : Module.Dual A B) (c : C), c ∈ J ∧ universalCoefficient φ c = w } :=
  (rfl)

/-- Every universal coefficient of an element of `J` belongs to `quotientIdeal A B J`. -/
theorem universalCoefficient_mem_quotientIdeal {J : Ideal C} (φ : Module.Dual A B) {c : C}
    (hc : c ∈ J) : universalCoefficient φ c ∈ quotientIdeal A B J :=
  Ideal.subset_span ⟨φ, c, hc, rfl⟩

/-- `quotientIdeal A B J` is contained in `I` iff every `universalCoefficient φ c` (`c ∈ J`) lies
in `I`. -/
@[grind =]
theorem quotientIdeal_le_iff {J : Ideal C} {I : Ideal (WeilRestriction A B C)} :
    quotientIdeal A B J ≤ I ↔
      ∀ (φ : Module.Dual A B), ∀ c ∈ J, universalCoefficient φ c ∈ I := by
  rw [quotientIdeal_def, Ideal.span_le]
  exact ⟨fun h φ c hc ↦ h ⟨φ, c, hc, rfl⟩, fun h _ ⟨φ, c, hc, hw⟩ ↦ hw ▸ h φ c hc⟩

/-- The quotient ideal of the zero ideal `⊥ : Ideal C` is `⊥`. -/
@[simp]
theorem quotientIdeal_bot : quotientIdeal A B (⊥ : Ideal C) = ⊥ :=
  eq_bot_iff.mpr <| quotientIdeal_le_iff.mpr fun φ _ hc ↦ by simp [Ideal.mem_bot.mp hc]

/-- `quotientIdeal A B` is monotone with respect to ideal inclusion. -/
@[gcongr]
theorem quotientIdeal_mono {J₁ J₂ : Ideal C} (h : J₁ ≤ J₂) :
    quotientIdeal A B J₁ ≤ quotientIdeal A B J₂ :=
  quotientIdeal_le_iff.mpr fun φ _ hc ↦ universalCoefficient_mem_quotientIdeal φ (h hc)

/-- `quotientIdeal A B` preserves binary joins of ideals. -/
@[simp]
theorem quotientIdeal_sup (J₁ J₂ : Ideal C) :
    quotientIdeal A B (J₁ ⊔ J₂) = quotientIdeal A B J₁ ⊔ quotientIdeal A B J₂ := by
  refine le_antisymm ?_ (sup_le (quotientIdeal_mono le_sup_left) (quotientIdeal_mono le_sup_right))
  rw [quotientIdeal_le_iff]
  intro φ c hc
  obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := Submodule.mem_sup.mp hc
  rw [universalCoefficient_add_right]
  exact Submodule.add_mem_sup (universalCoefficient_mem_quotientIdeal φ hc₁)
    (universalCoefficient_mem_quotientIdeal φ hc₂)

private lemma universalCoefficient_mul_mem_of_forall_mem {I : Ideal (WeilRestriction A B C)}
    (r s : C) (hs : ∀ ψ : Module.Dual A B, universalCoefficient ψ s ∈ I)
    (φ : Module.Dual A B) : universalCoefficient φ (r * s) ∈ I := by
  obtain ⟨n, b, ψ, hb⟩ := exists_dual_coords (A := A) (B := B)
  have hus : universalPoint A B C s = ∑ k, b k ⊗ₜ[A] universalCoefficient (ψ k) s := by
    apply (TensorProduct.comm A B (WeilRestriction A B C)).injective
    simpa [universalCoefficient_def] using
      (LinearMap.sum_tensorComponent_tmul b ψ hb
        (TensorProduct.comm A B _ (universalPoint A B C s))).symm
  rw [universalCoefficient_def, map_mul, hus, Finset.mul_sum]
  simp only [map_sum]
  refine Ideal.sum_mem I fun k _ ↦ ?_
  induction universalPoint A B C r using TensorProduct.inductionOn with
  | tmul br wr =>
    simp only [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.comm_tmul,
      LinearMap.tensorComponent_tmul, Algebra.smul_def, ← mul_assoc]
    exact Ideal.mul_mem_left I _ (hs (ψ k))
  | add x y hx hy =>
    rw [add_mul, map_add, map_add]
    exact Ideal.add_mem I hx hy

/-- **Spanning-set reduction for `quotientIdeal`.** For any `S : Set C`,
`quotientIdeal A B (Ideal.span S)` is generated as an ideal of `WeilRestriction A B C` by the
universal coefficients of elements of `S` alone. -/
theorem quotientIdeal_span (S : Set C) :
    quotientIdeal A B (Ideal.span S) =
      Ideal.span { w | ∃ (φ : Module.Dual A B) (s : C), s ∈ S ∧ universalCoefficient φ s = w } := by
  refine le_antisymm ?_ (Ideal.span_le.mpr fun _ ⟨φ, _, hs, h⟩ ↦
    h ▸ universalCoefficient_mem_quotientIdeal φ (Ideal.subset_span hs))
  rw [quotientIdeal_le_iff]
  intro φ c hc
  refine Submodule.span_induction (p := fun c _ ↦ ∀ ψ : Module.Dual A B,
      universalCoefficient ψ c ∈ Ideal.span
        { w | ∃ (φ : Module.Dual A B) (s : C), s ∈ S ∧ universalCoefficient φ s = w })
    (fun s hs ψ ↦ Ideal.subset_span ⟨ψ, s, hs, rfl⟩) (fun ψ ↦ by simp)
    (fun x y _ _ hx hy ψ ↦ universalCoefficient_add_right ψ x y ▸ Ideal.add_mem _ (hx ψ) (hy ψ))
    (fun r s _ hs ψ ↦ universalCoefficient_mul_mem_of_forall_mem r s hs ψ) hc φ

/-- **Coordinate-system reduction for `quotientIdeal`.** Given any finite projective coordinate
expansion `∀ x : B, ∑ j, ψ j x • b j = x`, `quotientIdeal A B (Ideal.span S)` is generated by
`universalCoefficient (ψ j) s` for `j : ι` and `s ∈ S`. -/
theorem quotientIdeal_span_of_coords {ι : Type*} [Fintype ι] (b : ι → B)
    (ψ : ι → Module.Dual A B) (hb : ∀ x : B, ∑ j, ψ j x • b j = x) (S : Set C) :
    quotientIdeal A B (Ideal.span S) =
      Ideal.span { w | ∃ (j : ι) (s : C), s ∈ S ∧ universalCoefficient (ψ j) s = w } := by
  let I : Ideal (WeilRestriction A B C) :=
    Ideal.span { w | ∃ (j : ι) (s : C), s ∈ S ∧ universalCoefficient (ψ j) s = w }
  rw [quotientIdeal_span]
  refine le_antisymm ?_ (Ideal.span_le.mpr fun _ ⟨j, s, hs, h⟩ ↦
    h ▸ Ideal.subset_span ⟨ψ j, s, hs, rfl⟩)
  rw [Ideal.span_le]
  rintro _ ⟨φ, s, hs, rfl⟩
  have hφ : φ = ∑ j, φ (b j) • ψ j := LinearMap.ext fun x ↦ by
    conv_lhs => rw [← hb x]
    simp [mul_comm]
  rw [← universalCoefficientLinearMap_apply s φ, hφ, map_sum]
  refine Ideal.sum_mem I fun j _ ↦ ?_
  rw [map_smul, universalCoefficientLinearMap_apply, Algebra.smul_def]
  exact Ideal.mul_mem_left I _ (Ideal.subset_span ⟨j, s, hs, rfl⟩)

/-- **Basis-coordinate reduction for `quotientIdeal`.** When `B` has a finite `A`-basis `b`,
`quotientIdeal A B (Ideal.span S)` is generated by `universalCoefficient (b.coord i) s` for
`i : ι` and `s ∈ S`. -/
theorem quotientIdeal_span_of_basis {ι : Type*} [Finite ι] (b : Module.Basis ι A B) (S : Set C) :
    quotientIdeal A B (Ideal.span S) =
      Ideal.span { w | ∃ (i : ι) (s : C), s ∈ S ∧ universalCoefficient (b.coord i) s = w } := by
  cases nonempty_fintype ι
  exact quotientIdeal_span_of_coords b b.coord (fun x ↦ by simp) S

/-- If `J : Ideal C` is finitely generated, then `quotientIdeal A B J` is finitely generated. -/
theorem quotientIdeal_fg {J : Ideal C} (hJ : J.FG) : (quotientIdeal A B J).FG := by
  obtain ⟨S, hS⟩ := hJ
  obtain ⟨n, b, ψ, hb⟩ := exists_dual_coords (A := A) (B := B)
  classical
  refine ⟨(Finset.univ ×ˢ S).image fun js : Fin n × C ↦ universalCoefficient (ψ js.1) js.2, ?_⟩
  rw [← hS, quotientIdeal_span_of_coords b ψ hb]
  congr 1
  ext w
  simp

/-- **Kernel adjunction for `quotientIdeal`.** An `A`-algebra homomorphism `g` out of
`WeilRestriction A B C` annihilates `quotientIdeal A B J` if and only if the `B`-algebra point
`homEquiv A B C T g` it classifies annihilates `J`. -/
theorem quotientIdeal_le_ker_iff {T : Type*} [CommRing T] [Algebra A T]
    (J : Ideal C) (g : WeilRestriction A B C →ₐ[A] T) :
    quotientIdeal A B J ≤ RingHom.ker g.toRingHom ↔
      J ≤ RingHom.ker (homEquiv A B C T g).toRingHom := by
  rw [quotientIdeal_le_iff]
  refine ⟨fun h c hc ↦ ?_, fun h φ c hc ↦ ?_⟩
  · change homEquiv A B C T g c = 0
    exact eq_zero_of_forall_tensorComponent_comm_eq_zero fun φ ↦
      map_universalCoefficient g φ c ▸ h φ c hc
  · change g (universalCoefficient φ c) = 0
    have hc0 : homEquiv A B C T g c = 0 := h hc
    rw [map_universalCoefficient, hc0, map_zero, map_zero]

private def quotientInvPoint (J : Ideal C) :
    C ⧸ J →ₐ[B] B ⊗[A] (WeilRestriction A B C ⧸ quotientIdeal A B J) :=
  Ideal.Quotient.liftₐ J
    (homEquiv A B C _ (Ideal.Quotient.mkₐ A (quotientIdeal A B J)))
    fun _ hc ↦ (quotientIdeal_le_ker_iff J (Ideal.Quotient.mkₐ A (quotientIdeal A B J))).mp
      (fun _ hx ↦ Ideal.Quotient.eq_zero_iff_mem.mpr hx) hc

/-- **Exact kernel of a restricted quotient map.** For any ideal `J : Ideal C`,
the kernel of `map A B (Ideal.Quotient.mkₐ B J)` on Weil restrictions is `quotientIdeal A B J`. -/
theorem ker_map_quotientMk (J : Ideal C) :
    RingHom.ker (map A B (Ideal.Quotient.mkₐ B J)).toRingHom = quotientIdeal A B J := by
  refine le_antisymm ?_ ?_
  · let ψ : WeilRestriction A B (C ⧸ J) →ₐ[A] WeilRestriction A B C ⧸ quotientIdeal A B J :=
      (homEquiv A B (C ⧸ J) _).symm (quotientInvPoint J)
    have hcomp : ψ.comp (map A B (Ideal.Quotient.mkₐ B J)) =
        Ideal.Quotient.mkₐ A (quotientIdeal A B J) := by
      apply (homEquiv A B C _).injective
      rw [homEquiv_comp_map, Equiv.apply_symm_apply]
      ext c; rfl
    intro x hx
    have hx' : map A B (Ideal.Quotient.mkₐ B J) x = 0 := hx
    have hx0 : Ideal.Quotient.mkₐ A (quotientIdeal A B J) x = 0 := by
      rw [← hcomp, AlgHom.comp_apply, hx', map_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mp hx0
  · rw [quotientIdeal_le_ker_iff, homEquiv_map]
    intro c hc
    change universalPoint A B (C ⧸ J) (Ideal.Quotient.mkₐ B J c) = 0
    rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.mpr hc, map_zero]

private def quotientToFun (J : Ideal C) :
    (WeilRestriction A B C ⧸ quotientIdeal A B J) →ₐ[A] WeilRestriction A B (C ⧸ J) :=
  Ideal.Quotient.liftₐ (quotientIdeal A B J) (map A B (Ideal.Quotient.mkₐ B J)) fun x hx ↦ by
    have hx' : x ∈ RingHom.ker (map A B (Ideal.Quotient.mkₐ B J)).toRingHom := by
      rwa [ker_map_quotientMk (A := A) (B := B) J]
    exact hx'

private def quotientInvFun (J : Ideal C) :
    WeilRestriction A B (C ⧸ J) →ₐ[A] (WeilRestriction A B C ⧸ quotientIdeal A B J) :=
  (homEquiv A B (C ⧸ J) (WeilRestriction A B C ⧸ quotientIdeal A B J)).symm (quotientInvPoint J)

/-- **Closed-subscheme presentation of the Weil restriction.** For any ideal `J : Ideal C`,
the quotient of `WeilRestriction A B C` by `quotientIdeal A B J` is canonically
isomorphic as an `A`-algebra to `WeilRestriction A B (C ⧸ J)`. -/
def quotientAlgEquiv (J : Ideal C) :
    (WeilRestriction A B C ⧸ quotientIdeal A B J) ≃ₐ[A] WeilRestriction A B (C ⧸ J) :=
  have hinv : homEquiv A B (C ⧸ J) _ (quotientInvFun J) = quotientInvPoint J :=
    Equiv.apply_symm_apply _ _
  have h2 : (quotientToFun J).comp (Ideal.Quotient.mkₐ A (quotientIdeal A B J)) =
      map A B (Ideal.Quotient.mkₐ B J) := Ideal.Quotient.liftₐ_comp _ _ _
  AlgEquiv.ofAlgHom (quotientToFun J) (quotientInvFun J)
    ((homEquiv A B (C ⧸ J) (WeilRestriction A B (C ⧸ J))).injective <| by
      rw [homEquiv_comp, hinv, homEquiv_apply]
      refine Ideal.Quotient.algHom_ext B <| AlgHom.ext fun c ↦ ?_
      change Algebra.TensorProduct.lTensor (S := B) B (quotientToFun J)
          (homEquiv A B C _ (Ideal.Quotient.mkₐ A (quotientIdeal A B J)) c) =
        Algebra.TensorProduct.lTensor (S := B) B (AlgHom.id A _)
          (universalPoint A B (C ⧸ J) (Ideal.Quotient.mkₐ B J c))
      have h1 : Algebra.TensorProduct.lTensor (S := B) B (quotientToFun J)
          (homEquiv A B C _ (Ideal.Quotient.mkₐ A (quotientIdeal A B J)) c) =
          homEquiv A B C _ ((quotientToFun J).comp
            (Ideal.Quotient.mkₐ A (quotientIdeal A B J))) c := by
        rw [homEquiv_comp, AlgHom.comp_apply]
      rw [h1, h2, homEquiv_map]; simp)
    (Ideal.Quotient.algHom_ext A <| (homEquiv A B C _).injective <| by
      rw [AlgHom.comp_assoc, h2, homEquiv_comp_map, hinv, AlgHom.id_comp]; ext c; rfl)

/-- Explicit characterization of the forward map of `quotientAlgEquiv J` via composition with
the quotient map `Ideal.Quotient.mkₐ A (quotientIdeal A B J)`. -/
theorem quotientAlgEquiv_def (J : Ideal C) :
    (quotientAlgEquiv J).toAlgHom.comp (Ideal.Quotient.mkₐ A (quotientIdeal A B J)) =
      map A B (Ideal.Quotient.mkₐ B J) := by
  change (quotientToFun J).comp (Ideal.Quotient.mkₐ A (quotientIdeal A B J)) = _
  exact Ideal.Quotient.liftₐ_comp _ _ _

/-- Applying `quotientAlgEquiv J` to a coset `Ideal.Quotient.mk _ x` evaluates
`map A B (Ideal.Quotient.mkₐ B J) x`. -/
@[simp, grind =]
theorem quotientAlgEquiv_mk (J : Ideal C) (x : WeilRestriction A B C) :
    quotientAlgEquiv J (Ideal.Quotient.mk (quotientIdeal A B J) x) =
      map A B (Ideal.Quotient.mkₐ B J) x := (rfl)

/-- The inverse of `quotientAlgEquiv J` sends `universalCoefficient φ (Ideal.Quotient.mk J c)`
to the coset of `universalCoefficient φ c`. -/
@[simp, grind =]
theorem quotientAlgEquiv_symm_universalCoefficient (J : Ideal C)
    (φ : Module.Dual A B) (c : C) :
    (quotientAlgEquiv J).symm (universalCoefficient φ (Ideal.Quotient.mk J c)) =
      Ideal.Quotient.mk (quotientIdeal A B J) (universalCoefficient φ c) := by
  apply (quotientAlgEquiv J).injective
  rw [AlgEquiv.apply_symm_apply, quotientAlgEquiv_mk, map_universalCoefficient, homEquiv_map,
    AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, ← universalCoefficient_def]

end QuotientIdeal

/-! ### 3. Principal Open Subschemes and Universal Projective Norm -/

section UniversalNorm

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
  [Algebra A B] [Algebra B C] [Module.Finite A B] [Module.Projective A B]

variable (A B) in
/-- The **universal projective norm** of `f : C` in `WeilRestriction A B C`, defined as
`Algebra.projectiveNorm` over `WeilRestriction A B C` of the commuted universal point
`universalPoint A B C f` in `WeilRestriction A B C ⊗[A] B` (requiring no freeness of `B`). -/
def universalNorm (f : C) : WeilRestriction A B C :=
  Algebra.projectiveNorm (WeilRestriction A B C)
    (Algebra.TensorProduct.comm A B (WeilRestriction A B C) (universalPoint A B C f))

/-- Explicit definition of `universalNorm A B f` via `Algebra.projectiveNorm`. -/
theorem universalNorm_def (f : C) :
    universalNorm A B f = Algebra.projectiveNorm (WeilRestriction A B C)
      (Algebra.TensorProduct.comm A B (WeilRestriction A B C) (universalPoint A B C f)) := (rfl)

variable (A B C) in
/-- `universalNorm A B` bundled as a multiplicative monoid homomorphism
`C →* WeilRestriction A B C`. -/
def universalNormMonoidHom : C →* WeilRestriction A B C where
  toFun := universalNorm A B
  map_one' := by simp [universalNorm_def]
  map_mul' f g := by simp [universalNorm_def]

/-- Evaluating `universalNormMonoidHom A B C` at `f` gives `universalNorm A B f`. -/
@[simp, grind =]
theorem universalNormMonoidHom_apply (f : C) :
    universalNormMonoidHom A B C f = universalNorm A B f := (rfl)

/-- The universal projective norm of `1 : C` is `1`. -/
@[simp]
theorem universalNorm_one : universalNorm A B (1 : C) = 1 := (universalNormMonoidHom A B C).map_one

/-- `universalNorm A B` is multiplicative. -/
@[simp]
theorem universalNorm_mul (f g : C) :
    universalNorm A B (f * g) = universalNorm A B f * universalNorm A B g :=
  (universalNormMonoidHom A B C).map_mul f g

/-- `universalNorm A B` commutes with natural-number powers. -/
@[simp]
theorem universalNorm_pow (f : C) (n : ℕ) : universalNorm A B (f ^ n) = universalNorm A B f ^ n :=
  (universalNormMonoidHom A B C).map_pow f n

/-- On scalars `b : B` coming from the base `B`, `universalNorm A B (algebraMap B C b)` is the
image in `WeilRestriction A B C` of `Algebra.projectiveNorm A b`. -/
theorem universalNorm_algebraMap (b : B) :
    universalNorm A B (algebraMap B C b) =
      algebraMap A (WeilRestriction A B C) (Algebra.projectiveNorm A b) := by
  rw [universalNorm_def, AlgHom.commutes, Algebra.TensorProduct.algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply, Algebra.TensorProduct.comm_tmul,
    Algebra.projectiveNorm_baseChange_tmul]

end UniversalNorm

section UniversalNormFree

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
  [Algebra A B] [Algebra B C] [Module.Finite A B] [Module.Free A B]

/-- When `B` is finite free over `A`, `universalNorm A B f` agrees with `Algebra.norm` of the
commuted universal point. -/
theorem universalNorm_eq_norm (f : C) :
    universalNorm A B f =
      Algebra.norm (WeilRestriction A B C)
        (Algebra.TensorProduct.comm A B (WeilRestriction A B C) (universalPoint A B C f)) := by
  rw [universalNorm_def, Algebra.projectiveNorm_eq_norm]

end UniversalNormFree

section UniversalNormBaseChange

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
  [Algebra A B] [Algebra B C] [Module.Finite A B] [Module.Projective A B]

/-- **Base-change compatibility of `universalNorm`.** Applying `g : WeilRestriction A B C →ₐ[A] T`
to `universalNorm A B f` computes `Algebra.projectiveNorm T` of the commuted value
`homEquiv A B C T g f` in `T ⊗[A] B`. -/
theorem map_universalNorm {T : Type*} [CommRing T] [Algebra A T]
    (g : WeilRestriction A B C →ₐ[A] T) (f : C) :
    g (universalNorm A B f) =
      Algebra.projectiveNorm T (Algebra.TensorProduct.comm A B T (homEquiv A B C T g f)) := by
  rw [universalNorm_def, ← Algebra.projectiveNorm_rTensor g]
  congr 1
  rw [homEquiv_apply, AlgHom.comp_apply]
  exact (comm_lTensor_eq_rTensor_comm g (universalPoint A B C f)).symm

/-- Applying `g : WeilRestriction A B C →ₐ[A] T` to `universalNorm A B f` yields a unit in `T` if
and only if `homEquiv A B C T g f` is a unit in `B ⊗[A] T`. -/
@[simp, grind =]
theorem isUnit_map_universalNorm_iff {T : Type*} [CommRing T] [Algebra A T]
    (g : WeilRestriction A B C →ₐ[A] T) (f : C) :
    IsUnit (g (universalNorm A B f)) ↔ IsUnit (homEquiv A B C T g f) := by
  rw [map_universalNorm, Algebra.isUnit_projectiveNorm_iff]
  exact MulEquiv.isUnit_map (Algebra.TensorProduct.comm A B T).toMulEquiv

/-- `universalNorm A B f` is a unit in `WeilRestriction A B C` if and only if
`universalPoint A B C f` is a unit in `B ⊗[A] WeilRestriction A B C`. -/
theorem isUnit_universalNorm_iff (f : C) :
    IsUnit (universalNorm A B f) ↔ IsUnit (universalPoint A B C f) := by
  simpa using isUnit_map_universalNorm_iff (AlgHom.id A (WeilRestriction A B C)) f

section LocalizationAway

variable (f : C) (C_f : Type*) [CommRing C_f] [Algebra B C_f] [Algebra C C_f]
  [IsScalarTower B C C_f] [IsLocalization.Away f C_f]

/-- Under `map A B (IsScalarTower.toAlgHom B C C_f)` for a localization `C_f` away from `f : C`,
`universalNorm A B f` maps to a unit in `WeilRestriction A B C_f`. -/
theorem isUnit_map_universalNorm_of_isLocalizationAway :
    IsUnit (map A B (IsScalarTower.toAlgHom B C C_f) (universalNorm A B f)) := by
  rw [isUnit_map_universalNorm_iff, homEquiv_map, AlgHom.comp_apply, IsScalarTower.toAlgHom_apply]
  exact (IsLocalization.Away.algebraMap_isUnit (S := C_f) f).map (universalPoint A B C_f)

section GeneralLocalizationTarget

variable (L : Type*) [CommRing L] [Algebra A L] [Algebra (WeilRestriction A B C) L]
  [IsScalarTower A (WeilRestriction A B C) L] [IsLocalization.Away (universalNorm A B f) L]

private lemma isUnit_homEquiv_toAlgHom_localizationAway :
    IsUnit (homEquiv A B C L (IsScalarTower.toAlgHom A (WeilRestriction A B C) L) f) := by
  rw [← isUnit_map_universalNorm_iff, IsScalarTower.toAlgHom_apply]
  exact IsLocalization.Away.algebraMap_isUnit (S := L) (universalNorm A B f)

variable (A B) in
private def localizationAwayPoint : C_f →ₐ[B] B ⊗[A] L :=
  IsLocalization.Away.liftAlgHom (S := C_f) f
    (isUnit_homEquiv_toAlgHom_localizationAway (A := A) (B := B) f L)

variable (A B) in
private def localizationAwayToFun : WeilRestriction A B C_f →ₐ[A] L :=
  (homEquiv A B C_f L).symm (localizationAwayPoint A B f C_f L)

variable (A B) in
private def localizationAwayInvFun : L →ₐ[A] WeilRestriction A B C_f :=
  IsLocalization.Away.liftAlgHom (S := L) (universalNorm A B f)
    (isUnit_map_universalNorm_of_isLocalizationAway f C_f)

private lemma localizationAwayToFun_comp_map :
    (localizationAwayToFun A B f C_f L).comp (map A B (IsScalarTower.toAlgHom B C C_f)) =
      IsScalarTower.toAlgHom A (WeilRestriction A B C) L := by
  apply (homEquiv A B C L).injective
  have h1 : homEquiv A B C_f L (localizationAwayToFun A B f C_f L) =
      localizationAwayPoint A B f C_f L := Equiv.apply_symm_apply _ _
  rw [homEquiv_comp_map, h1]
  exact AlgHom.ext fun c ↦ IsLocalization.Away.lift_eq (S := C_f) f
    (isUnit_homEquiv_toAlgHom_localizationAway (A := A) (B := B) f L) c

private lemma localizationAwayInvFun_comp_toAlgHom :
    (localizationAwayInvFun A B f C_f L).comp
      (IsScalarTower.toAlgHom A (WeilRestriction A B C) L) =
      map A B (IsScalarTower.toAlgHom B C C_f) :=
  AlgHom.ext fun w ↦ IsLocalization.Away.lift_eq (S := L) (universalNorm A B f)
    (isUnit_map_universalNorm_of_isLocalizationAway f C_f) w

/-- **Principal-open presentation of the Weil restriction.** Let `C_f` be any localization of `C`
away from `f : C`, and let `L` be any localization of `WeilRestriction A B C` away from
`universalNorm A B f`. Then `WeilRestriction A B C_f` is canonically isomorphic as an `A`-algebra
to `L`, intertwining `map A B (IsScalarTower.toAlgHom B C C_f)` with `algebraMap _ L`. -/
def localizationAwayAlgEquiv : WeilRestriction A B C_f ≃ₐ[A] L :=
  AlgEquiv.ofAlgHom (localizationAwayToFun A B f C_f L) (localizationAwayInvFun A B f C_f L)
    (AlgHom.ext fun x ↦ RingHom.congr_fun
      (IsLocalization.ringHom_ext (R := WeilRestriction A B C)
        (Submonoid.powers (universalNorm A B f)) <| by
        ext w
        change ((localizationAwayToFun A B f C_f L).comp
          ((localizationAwayInvFun A B f C_f L).comp (IsScalarTower.toAlgHom A _ L))) w =
          IsScalarTower.toAlgHom A _ L w
        rw [localizationAwayInvFun_comp_toAlgHom f C_f L, localizationAwayToFun_comp_map f C_f L])
      x)
    ((homEquiv A B C_f (WeilRestriction A B C_f)).injective <| by
      have h1 : homEquiv A B C_f L (localizationAwayToFun A B f C_f L) =
          localizationAwayPoint A B f C_f L := Equiv.apply_symm_apply _ _
      rw [homEquiv_comp, h1, homEquiv_apply]
      refine AlgHom.ext fun z ↦ RingHom.congr_fun
        (IsLocalization.ringHom_ext (R := C) (Submonoid.powers f) ?_) z
      ext c
      change Algebra.TensorProduct.lTensor (S := B) B (localizationAwayInvFun A B f C_f L)
          (localizationAwayPoint A B f C_f L (algebraMap C C_f c)) =
        Algebra.TensorProduct.lTensor (S := B) B (AlgHom.id A _)
          (universalPoint A B C_f (IsScalarTower.toAlgHom B C C_f c))
      have hpt : localizationAwayPoint A B f C_f L (algebraMap C C_f c) =
          homEquiv A B C L (IsScalarTower.toAlgHom A _ L) c :=
        IsLocalization.Away.lift_eq (S := C_f) f
          (isUnit_homEquiv_toAlgHom_localizationAway (A := A) (B := B) f L) c
      have h2 : Algebra.TensorProduct.lTensor (S := B) B (localizationAwayInvFun A B f C_f L)
          (homEquiv A B C L (IsScalarTower.toAlgHom A _ L) c) =
          homEquiv A B C _ ((localizationAwayInvFun A B f C_f L).comp
            (IsScalarTower.toAlgHom A _ L)) c := by
        rw [homEquiv_comp, AlgHom.comp_apply]
      rw [hpt, h2, localizationAwayInvFun_comp_toAlgHom f C_f L, homEquiv_map]; simp)

/-- Explicit characterization of `(localizationAwayAlgEquiv f C_f L).symm` via
`IsLocalization.Away.liftAlgHom` away from `universalNorm A B f`. -/
theorem localizationAwayAlgEquiv_def :
    (localizationAwayAlgEquiv f C_f L).symm.toAlgHom =
      IsLocalization.Away.liftAlgHom (S := L)
        (f := map A B (IsScalarTower.toAlgHom B C C_f))
        (universalNorm A B f) (isUnit_map_universalNorm_of_isLocalizationAway f C_f) := (rfl)

/-- `localizationAwayAlgEquiv f C_f L` intertwines `map` of the localization map `C → C_f` with
`IsScalarTower.toAlgHom A (WeilRestriction A B C) L`. -/
@[simp, grind =]
theorem localizationAwayAlgEquiv_comp_map :
    (localizationAwayAlgEquiv f C_f L).toAlgHom.comp
      (map A B (IsScalarTower.toAlgHom B C C_f)) =
      IsScalarTower.toAlgHom A (WeilRestriction A B C) L :=
  localizationAwayToFun_comp_map f C_f L

/-- Applying `localizationAwayAlgEquiv f C_f L` to the image of `w : WeilRestriction A B C` under
`map` yields `algebraMap (WeilRestriction A B C) L w`. -/
@[simp, grind =]
theorem localizationAwayAlgEquiv_map_apply (w : WeilRestriction A B C) :
    localizationAwayAlgEquiv f C_f L
      (map A B (IsScalarTower.toAlgHom B C C_f) w) =
      algebraMap (WeilRestriction A B C) L w :=
  AlgHom.congr_fun (localizationAwayAlgEquiv_comp_map f C_f L) w

/-- The inverse of `localizationAwayAlgEquiv f C_f L` sends `algebraMap _ L w` to
`map A B (IsScalarTower.toAlgHom B C C_f) w`. -/
@[simp, grind =]
theorem localizationAwayAlgEquiv_symm_algebraMap (w : WeilRestriction A B C) :
    (localizationAwayAlgEquiv f C_f L).symm (algebraMap (WeilRestriction A B C) L w) =
      map A B (IsScalarTower.toAlgHom B C C_f) w := by
  change (localizationAwayInvFun A B f C_f L).comp
    (IsScalarTower.toAlgHom A (WeilRestriction A B C) L) w = _
  exact AlgHom.congr_fun (localizationAwayInvFun_comp_toAlgHom f C_f L) w

end GeneralLocalizationTarget

/-- **Weil restriction of a principal open subscheme is a principal open subscheme.** Endowing
`WeilRestriction A B C_f` with the `WeilRestriction A B C`-algebra structure induced by
`map A B (IsScalarTower.toAlgHom B C C_f)`, it is a localization of `WeilRestriction A B C` away
from `universalNorm A B f`. -/
theorem isLocalizationAway_universalNorm :
    @IsLocalization.Away _ _ (universalNorm A B f) (WeilRestriction A B C_f) _
      (map A B (IsScalarTower.toAlgHom B C C_f)).toRingHom.toAlgebra := by
  let _ : Algebra (WeilRestriction A B C) (WeilRestriction A B C_f) :=
    (map A B (IsScalarTower.toAlgHom B C C_f)).toRingHom.toAlgebra
  let eA := localizationAwayAlgEquiv (A := A) (B := B) f C_f
    (Localization.Away (universalNorm A B f))
  let eW : Localization.Away (universalNorm A B f) ≃ₐ[WeilRestriction A B C]
      WeilRestriction A B C_f :=
    { eA.symm.toRingEquiv with
      commutes' w := localizationAwayAlgEquiv_symm_algebraMap f C_f
        (Localization.Away (universalNorm A B f)) w }
  exact IsLocalization.isLocalization_of_algEquiv (Submonoid.powers (universalNorm A B f)) eW

end LocalizationAway

end UniversalNormBaseChange

/-! ### 4. Domain-Authentic Nontrivial Witnesses over `ℤ` -/

section Witnesses

private def intProdPoint (z : (ℤ × ℤ) ⊗[ℤ] ℤ) :
    WeilRestriction ℤ (ℤ × ℤ) (Polynomial (ℤ × ℤ)) →ₐ[ℤ] ℤ :=
  (homEquiv ℤ (ℤ × ℤ) (Polynomial (ℤ × ℤ)) ℤ).symm (Polynomial.aeval z)

/-- Over `A = ℤ`, `B = ℤ × ℤ`, and `C = Polynomial (ℤ × ℤ)`, `universalNorm` sends `1` to a unit
in `WeilRestriction ℤ (ℤ × ℤ) (Polynomial (ℤ × ℤ))`. -/
theorem isUnit_universalNorm_int_prod_one :
    IsUnit (universalNorm ℤ (ℤ × ℤ) (1 : Polynomial (ℤ × ℤ))) :=
  universalNorm_one (A := ℤ) (B := ℤ × ℤ) (C := Polynomial (ℤ × ℤ)) ▸ isUnit_one

/-- Over `A = ℤ`, `B = ℤ × ℤ`, and `C = Polynomial (ℤ × ℤ)`, `universalNorm` sends the
indeterminate `Polynomial.X` to a non-unit in `WeilRestriction ℤ (ℤ × ℤ) (Polynomial (ℤ × ℤ))`. -/
theorem not_isUnit_universalNorm_int_prod_X :
    ¬ IsUnit (universalNorm ℤ (ℤ × ℤ) (Polynomial.X : Polynomial (ℤ × ℤ))) := by
  intro hu
  have hgu : IsUnit (intProdPoint 0 (universalNorm ℤ (ℤ × ℤ) Polynomial.X)) :=
    hu.map (intProdPoint 0)
  rw [intProdPoint, isUnit_map_universalNorm_iff, Equiv.apply_symm_apply, Polynomial.aeval_X] at hgu
  have : Nontrivial ((ℤ × ℤ) ⊗[ℤ] ℤ) :=
    (Algebra.TensorProduct.rid ℤ ℤ (ℤ × ℤ)).toEquiv.nontrivial
  exact not_isUnit_zero hgu

/-- Over `A = ℤ`, `B = ℤ × ℤ`, and `C = Polynomial (ℤ × ℤ)`, the quotient ideal attached to `(X)`
is a proper ideal of `WeilRestriction ℤ (ℤ × ℤ) (Polynomial (ℤ × ℤ))`. -/
theorem quotientIdeal_int_prod_span_X_ne_top :
    quotientIdeal ℤ (ℤ × ℤ) (Ideal.span {(Polynomial.X : Polynomial (ℤ × ℤ))}) ≠ ⊤ := by
  intro htop
  have hle : quotientIdeal ℤ (ℤ × ℤ) (Ideal.span {(Polynomial.X : Polynomial (ℤ × ℤ))}) ≤
      RingHom.ker (intProdPoint 0).toRingHom := by
    rw [intProdPoint, quotientIdeal_le_ker_iff, Equiv.apply_symm_apply,
      Ideal.span_singleton_le_iff_mem]
    exact Polynomial.aeval_X 0
  have h1 : intProdPoint 0 1 = 0 := (htop ▸ hle) Submodule.mem_top
  exact one_ne_zero (map_one (intProdPoint 0) ▸ h1)

/-- Over `A = ℤ`, `B = ℤ × ℤ`, and `C = Polynomial (ℤ × ℤ)`, the quotient ideal attached to `(X)`
is nonzero in `WeilRestriction ℤ (ℤ × ℤ) (Polynomial (ℤ × ℤ))`. -/
theorem quotientIdeal_int_prod_span_X_ne_bot :
    quotientIdeal ℤ (ℤ × ℤ) (Ideal.span {(Polynomial.X : Polynomial (ℤ × ℤ))}) ≠ ⊥ := by
  intro hbot
  have hle : quotientIdeal ℤ (ℤ × ℤ) (Ideal.span {(Polynomial.X : Polynomial (ℤ × ℤ))}) ≤
      RingHom.ker (intProdPoint 1).toRingHom := hbot ▸ bot_le
  rw [intProdPoint, quotientIdeal_le_ker_iff, Equiv.apply_symm_apply,
    Ideal.span_singleton_le_iff_mem] at hle
  change (Polynomial.aeval (1 : (ℤ × ℤ) ⊗[ℤ] ℤ)) Polynomial.X = 0 at hle
  rw [Polynomial.aeval_X] at hle
  have : Nontrivial ((ℤ × ℤ) ⊗[ℤ] ℤ) :=
    (Algebra.TensorProduct.rid ℤ ℤ (ℤ × ℤ)).toEquiv.nontrivial
  exact one_ne_zero hle

end Witnesses

end PaperLib.WeilRestriction

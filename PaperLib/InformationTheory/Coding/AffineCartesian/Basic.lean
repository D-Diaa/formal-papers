module

public import PaperLib.InformationTheory.Coding.ReedMuller.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.Elementary.Operations

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.RingTheory.MvPolynomial.Groebner
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Affine Cartesian Codes: Grids, Vanishing Ideals, Interpolation, and Dimension

General **affine Cartesian codes** $\mathrm{AC}_q(u, \mathcal{A})$ over arbitrary fields $F$,
attached to a finite Cartesian grid $\mathcal{A} = \prod_{i=0}^{m-1} A_i \subseteq F^m$ and degree
threshold $u \in \mathbb{Z}$: reduced exponent boxes, monomial evaluation functions, coordinatewise
complement involution, grid evaluation linear map, reduced polynomial submodules and bases,
vanishing ideal via Combinatorial Nullstellensatz, Lagrange interpolation, degree-nonincreasing
polynomial reduction, encoding isomorphism, and the López–Rentería-Márquez–Villarreal alternating
binomial dimension formula.

## Main declarations

* `InformationTheory.cartesianGrid`, `InformationTheory.gridReducedExponents`,
  `InformationTheory.gridReducedExponentsLE`, `InformationTheory.gridMonomialFun`,
  `InformationTheory.gridComplementExponent`, `InformationTheory.gridComplementExponentEquiv`,
  `InformationTheory.card_gridReducedExponentsLE_add_compl`: grid, exponents, monomials, and
  complements.
* `InformationTheory.gridEvalLinearMap`, `InformationTheory.gridReducedMvPolySubmodule`,
  `InformationTheory.gridReducedMvPolyBasis`, `InformationTheory.gridReducedMvPolyDegLE`,
  `InformationTheory.gridReducedMvPolyDegLEBasis`, `InformationTheory.gridUnivariateVanishingPoly`,
  `InformationTheory.gridVanishingPoly`, `InformationTheory.gridVanishingIdeal`,
  `InformationTheory.gridVanishingIdeal_eq_span`, `InformationTheory.gridLagrangeIndicator`,
  `InformationTheory.gridReducedMvPolyEvalEquiv`, `InformationTheory.gridMonomialFunBasis`,
  `InformationTheory.gridReducePoly`, `InformationTheory.totalDegree_gridReducePoly_le`:
  evaluation, reduced bases, vanishing ideal, Lagrange interpolation, and polynomial reduction.
* `InformationTheory.affineCartesianCode`, `InformationTheory.affineCartesianEncodingEquiv`,
  `InformationTheory.finrank_affineCartesianCode`, `InformationTheory.affineCartesianCode_zero`,
  `InformationTheory.affineCartesianCode_eq_top_of_le`,
  `InformationTheory.eval_mem_affineCartesianCode_of_totalDegree_le`,
  `InformationTheory.affineCartesianDim`,
  `InformationTheory.intCast_finrank_affineCartesianCode_eq_affineCartesianDim`: codes and
  López dimension formula.
-/

namespace InformationTheory

public section

noncomputable section

open Finset MvPolynomial Submodule TauCeti
open scoped BigOperators MonomialOrder

/-! ### 1. Cartesian grids, reduced exponents, monomial functions, and complements -/

section GridAndExponents

/-- The Cartesian evaluation grid $\mathcal{A} = \prod_{i=0}^{m-1} A_i \subseteq F^m$. -/
def cartesianGrid {F : Type*} {m : ℕ} (A : Fin m → Finset F) : Finset (Fin m → F) :=
  Fintype.piFinset A

/-- Definitional `Fintype.piFinset` formula for `InformationTheory.cartesianGrid`. -/
theorem cartesianGrid_def {F : Type*} {m : ℕ} (A : Fin m → Finset F) :
    cartesianGrid A = Fintype.piFinset A := (rfl)

/-- Membership in `cartesianGrid A` is coordinatewise membership in `A i`. -/
@[simp, grind =] theorem mem_cartesianGrid_iff {F : Type*} {m : ℕ} {A : Fin m → Finset F}
    {x : Fin m → F} : x ∈ cartesianGrid A ↔ ∀ i, x i ∈ A i := by simp [cartesianGrid]

/-- The cardinality of `cartesianGrid A` is `∏ i, #(A i)`. -/
@[simp] theorem card_cartesianGrid {F : Type*} {m : ℕ} (A : Fin m → Finset F) :
    #(cartesianGrid A) = ∏ i, #(A i) := by simp [cartesianGrid]

/-- `cartesianGrid A` is nonempty iff every alphabet `A i` is nonempty. -/
@[simp] theorem nonempty_cartesianGrid_iff {F : Type*} {m : ℕ} (A : Fin m → Finset F) :
    (cartesianGrid A).Nonempty ↔ ∀ i, (A i).Nonempty :=
  ⟨fun ⟨x, hx⟩ i ↦ ⟨x i, (mem_cartesianGrid_iff.mp hx) i⟩,
   fun hA ↦ by choose f hf using hA; exact ⟨f, mem_cartesianGrid_iff.mpr hf⟩⟩

/-- Reduced exponent tuples `d : Fin m → ℕ` with `d i < #(A i)` for every `i`. -/
def gridReducedExponents {F : Type*} {m : ℕ} (A : Fin m → Finset F) : Finset (Fin m → ℕ) :=
  Fintype.piFinset fun i ↦ Finset.range #(A i)

/-- Definitional `Fintype.piFinset` formula for `InformationTheory.gridReducedExponents`. -/
theorem gridReducedExponents_def {F : Type*} {m : ℕ} (A : Fin m → Finset F) :
    gridReducedExponents A = Fintype.piFinset fun i ↦ Finset.range #(A i) := (rfl)

/-- Membership in `gridReducedExponents A` means `∀ i, d i < #(A i)`. -/
@[simp, grind =] theorem mem_gridReducedExponents_iff {F : Type*} {m : ℕ} {A : Fin m → Finset F}
    {d : Fin m → ℕ} : d ∈ gridReducedExponents A ↔ ∀ i, d i < #(A i) := by
  simp [gridReducedExponents]

/-- The cardinality of `gridReducedExponents A` is `∏ i, #(A i)`. -/
@[simp] theorem card_gridReducedExponents {F : Type*} {m : ℕ} (A : Fin m → Finset F) :
    #(gridReducedExponents A) = ∏ i, #(A i) := by simp [gridReducedExponents]

/-- Reduced exponent tuples `d ∈ gridReducedExponents A` with `(∑ i, d i : ℤ) ≤ u`. -/
def gridReducedExponentsLE {F : Type*} {m : ℕ} (A : Fin m → Finset F) (u : ℤ) :
    Finset (Fin m → ℕ) := (gridReducedExponents A).filter fun d ↦ (∑ i, d i : ℤ) ≤ u

/-- Definitional filter formula for `InformationTheory.gridReducedExponentsLE`. -/
theorem gridReducedExponentsLE_def {F : Type*} {m : ℕ} (A : Fin m → Finset F) (u : ℤ) :
    gridReducedExponentsLE A u = (gridReducedExponents A).filter fun d ↦ (∑ i, d i : ℤ) ≤ u :=
  (rfl)

/-- Membership in `gridReducedExponentsLE A u`. -/
@[simp, grind =] theorem mem_gridReducedExponentsLE_iff {F : Type*} {m : ℕ} {A : Fin m → Finset F}
    {u : ℤ} {d : Fin m → ℕ} :
    d ∈ gridReducedExponentsLE A u ↔ (∀ i, d i < #(A i)) ∧ (∑ i, d i : ℤ) ≤ u := by
  simp [gridReducedExponentsLE]

/-- For `u < 0`, `gridReducedExponentsLE A u` is empty. -/
theorem gridReducedExponentsLE_of_neg {F : Type*} {m : ℕ} (A : Fin m → Finset F) {u : ℤ}
    (hu : u < 0) : gridReducedExponentsLE A u = ∅ := by
  ext d; simp only [mem_gridReducedExponentsLE_iff, Finset.notMem_empty, iff_false, not_and]
  intro _ hle; have h0 : (0 : ℤ) ≤ ∑ i, (d i : ℤ) := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  omega

/-- `gridReducedExponentsLE A u` is monotone in `u : ℤ`. -/
@[gcongr] theorem gridReducedExponentsLE_mono {F : Type*} {m : ℕ} (A : Fin m → Finset F)
    {u₁ u₂ : ℤ} (hu : u₁ ≤ u₂) : gridReducedExponentsLE A u₁ ⊆ gridReducedExponentsLE A u₂ :=
  fun _ hd ↦ mem_gridReducedExponentsLE_iff.mpr
    ⟨(mem_gridReducedExponentsLE_iff.mp hd).1, (mem_gridReducedExponentsLE_iff.mp hd).2.trans hu⟩

/-- Monomial evaluation function `x ↦ monomialFun F d x.1` restricted to `cartesianGrid A`. -/
def gridMonomialFun (F : Type*) [Semiring F] {m : ℕ} (A : Fin m → Finset F) (d : Fin m → ℕ) :
    ↥(cartesianGrid A) → F := fun x ↦ monomialFun F d x.1

/-- Definitional formula for `InformationTheory.gridMonomialFun`. -/
theorem gridMonomialFun_def (F : Type*) [Semiring F] {m : ℕ} (A : Fin m → Finset F)
    (d : Fin m → ℕ) : gridMonomialFun F A d = fun x ↦ monomialFun F d x.1 := (rfl)

/-- Over a commutative semiring, `gridMonomialFun F A d x = ∏ i : Fin m, x.1 i ^ d i`. -/
@[simp, grind =] theorem gridMonomialFun_apply (F : Type*) [CommSemiring F] {m : ℕ}
    (A : Fin m → Finset F) (d : Fin m → ℕ) (x : ↥(cartesianGrid A)) :
    gridMonomialFun F A d x = ∏ i : Fin m, x.1 i ^ d i := by
  simp [gridMonomialFun, monomialFun_apply]

/-- At `0`, `gridMonomialFun F A 0 = 1`. -/
@[simp] theorem gridMonomialFun_zero (F : Type*) [Semiring F] {m : ℕ} (A : Fin m → Finset F) :
    gridMonomialFun F A 0 = 1 := by ext x; simp [gridMonomialFun, monomialFun_zero]

/-- `gridMonomialFun` sends exponent addition to pointwise product. -/
theorem gridMonomialFun_add (F : Type*) [CommSemiring F] {m : ℕ} (A : Fin m → Finset F)
    (d₁ d₂ : Fin m → ℕ) :
    gridMonomialFun F A (d₁ + d₂) = gridMonomialFun F A d₁ * gridMonomialFun F A d₂ := by
  ext x; exact congrFun (monomialFun_add F d₁ d₂) x.1

/-- Coordinatewise complement `i ↦ #(A i) - 1 - d i` of `d : Fin m → ℕ`. -/
def gridComplementExponent {F : Type*} {m : ℕ} (A : Fin m → Finset F) (d : Fin m → ℕ) :
    Fin m → ℕ := fun i ↦ #(A i) - 1 - d i

/-- Definitional formula for `InformationTheory.gridComplementExponent`. -/
theorem gridComplementExponent_def {F : Type*} {m : ℕ} (A : Fin m → Finset F) (d : Fin m → ℕ) :
    gridComplementExponent A d = fun i ↦ #(A i) - 1 - d i := (rfl)

/-- Pointwise evaluation of `gridComplementExponent A d`. -/
@[simp, grind =] theorem gridComplementExponent_apply {F : Type*} {m : ℕ} (A : Fin m → Finset F)
    (d : Fin m → ℕ) (i : Fin m) : gridComplementExponent A d i = #(A i) - 1 - d i := (rfl)

/-- When `∀ i, 1 ≤ #(A i)`, `gridComplementExponent A d ∈ gridReducedExponents A`. -/
theorem gridComplementExponent_mem {F : Type*} {m : ℕ} {A : Fin m → Finset F}
    (hA : ∀ i, 1 ≤ #(A i)) (d : Fin m → ℕ) :
    gridComplementExponent A d ∈ gridReducedExponents A :=
  mem_gridReducedExponents_iff.mpr fun i ↦ by
    have hi := hA i; rw [gridComplementExponent_apply]; omega

/-- `gridComplementExponent A` is an involution on `gridReducedExponents A`. -/
@[simp] theorem gridComplementExponent_gridComplementExponent {F : Type*} {m : ℕ}
    {A : Fin m → Finset F} {d : Fin m → ℕ} (hd : d ∈ gridReducedExponents A) :
    gridComplementExponent A (gridComplementExponent A d) = d := by
  ext i; have hi := mem_gridReducedExponents_iff.mp hd i
  simp only [gridComplementExponent_apply]; omega

private lemma sum_gridComplementExponent_add {F : Type*} {m : ℕ} {A : Fin m → Finset F}
    (hA : ∀ i, 1 ≤ #(A i)) {d : Fin m → ℕ} (hd : d ∈ gridReducedExponents A) :
    (∑ i : Fin m, (gridComplementExponent A d i : ℤ)) + ∑ i : Fin m, (d i : ℤ) =
      (∑ i : Fin m, (#(A i) - 1) : ℤ) := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by
    have hi := mem_gridReducedExponents_iff.mp hd i; have hi1 := hA i
    rw [gridComplementExponent_apply]; omega

/-- Explicit bijection between reduced exponents outside `gridReducedExponentsLE A u` and
`gridReducedExponentsLE A ((∑ i, (#(A i) - 1) : ℤ) - 1 - u)`. -/
def gridComplementExponentEquiv {F : Type*} {m : ℕ} {A : Fin m → Finset F}
    (hA : ∀ i, 1 ≤ #(A i)) (u : ℤ) :
    {d // d ∈ gridReducedExponents A \ gridReducedExponentsLE A u} ≃
      {d // d ∈ gridReducedExponentsLE A ((∑ i, (#(A i) - 1) : ℤ) - 1 - u)} where
  toFun d := ⟨gridComplementExponent A d.1, by
    have hm := Finset.mem_sdiff.mp d.2
    have hgt : ¬ (∑ i, d.1 i : ℤ) ≤ u := fun hle ↦
      hm.2 (mem_gridReducedExponentsLE_iff.mpr ⟨mem_gridReducedExponents_iff.mp hm.1, hle⟩)
    have hsum := sum_gridComplementExponent_add hA hm.1
    exact mem_gridReducedExponentsLE_iff.mpr
      ⟨mem_gridReducedExponents_iff.mp (gridComplementExponent_mem hA d.1), by omega⟩⟩
  invFun d := ⟨gridComplementExponent A d.1, by
    rcases mem_gridReducedExponentsLE_iff.mp d.2 with ⟨hlt, hle⟩
    have hsum := sum_gridComplementExponent_add hA (mem_gridReducedExponents_iff.mpr hlt)
    refine Finset.mem_sdiff.mpr ⟨gridComplementExponent_mem hA d.1, fun hle_u ↦ ?_⟩
    have hle' := (mem_gridReducedExponentsLE_iff.mp hle_u).2; omega⟩
  left_inv d := Subtype.ext <|
    gridComplementExponent_gridComplementExponent (Finset.mem_sdiff.mp d.2).1
  right_inv d := Subtype.ext <|
    gridComplementExponent_gridComplementExponent
      (mem_gridReducedExponents_iff.mpr (mem_gridReducedExponentsLE_iff.mp d.2).1)

/-- Complementary cardinality identity for `gridReducedExponentsLE`. -/
theorem card_gridReducedExponentsLE_add_compl {F : Type*} {m : ℕ} {A : Fin m → Finset F}
    (hA : ∀ i, 1 ≤ #(A i)) (u : ℤ) :
    #(gridReducedExponentsLE A u) +
        #(gridReducedExponentsLE A ((∑ i, (#(A i) - 1) : ℤ) - 1 - u)) =
      #(gridReducedExponents A) := by
  have hsdiff : #(gridReducedExponents A \ gridReducedExponentsLE A u) =
      #(gridReducedExponentsLE A ((∑ i, (#(A i) - 1) : ℤ) - 1 - u)) := by
    simpa only [Fintype.card_coe] using Fintype.card_congr (gridComplementExponentEquiv hA u)
  rw [← hsdiff, add_comm]; exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)

end GridAndExponents

/-! ### 2. Grid evaluation, reduced submodules, vanishing ideal, and Lagrange interpolation -/

section EvaluationAndVanishing

/-- Multivariate polynomial evaluation on `cartesianGrid A` as an `F`-linear map. -/
def gridEvalLinearMap (F : Type*) [CommSemiring F] {m : ℕ} (A : Fin m → Finset F) :
    MvPolynomial (Fin m) F →ₗ[F] (↥(cartesianGrid A) → F) where
  toFun f x := MvPolynomial.eval x.1 f
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp [MvPolynomial.smul_eval]

/-- Definitional formula for `InformationTheory.gridEvalLinearMap`. -/
theorem gridEvalLinearMap_def (F : Type*) [CommSemiring F] {m : ℕ} (A : Fin m → Finset F) :
    gridEvalLinearMap F A =
      { toFun := fun f x ↦ MvPolynomial.eval x.1 f
        map_add' := fun _ _ ↦ by ext; simp
        map_smul' := fun _ _ ↦ by ext; simp [MvPolynomial.smul_eval] } := (rfl)

/-- Pointwise evaluation formula for `gridEvalLinearMap F A`. -/
@[simp, grind =] theorem gridEvalLinearMap_apply (F : Type*) [CommSemiring F] {m : ℕ}
    (A : Fin m → Finset F) (f : MvPolynomial (Fin m) F) (x : ↥(cartesianGrid A)) :
    gridEvalLinearMap F A f x = MvPolynomial.eval x.1 f := (rfl)

/-- Evaluating `MvPolynomial.monomial d 1` on `cartesianGrid A` yields `gridMonomialFun F A d`. -/
theorem gridEvalLinearMap_monomial_one (F : Type*) [CommSemiring F] {m : ℕ}
    (A : Fin m → Finset F) (d : Fin m →₀ ℕ) :
    gridEvalLinearMap F A (MvPolynomial.monomial d 1) = gridMonomialFun F A d := by
  ext x; rw [gridEvalLinearMap_apply, MvPolynomial.eval_monomial, one_mul, gridMonomialFun_apply]
  exact Finsupp.prod_fintype d (fun i e ↦ x.1 i ^ e) (fun _ ↦ pow_zero _)

/-- Reduced multivariate polynomials relative to `A : Fin m → Finset F`. -/
def gridReducedMvPolySubmodule (F : Type*) [CommSemiring F] {m : ℕ} (A : Fin m → Finset F) :
    Submodule F (MvPolynomial (Fin m) F) where
  carrier := {f | ∀ d ∈ f.support, ∀ i : Fin m, d i < #(A i)}
  zero_mem' := by simp
  add_mem' {f g} hf hg d hd i := by
    classical
    exact (Finset.mem_union.mp (MvPolynomial.support_add hd)).elim
      (fun h ↦ hf d h i) (fun h ↦ hg d h i)
  smul_mem' _ {_} hf d hd i := hf d (MvPolynomial.support_smul hd) i

/-- Definitional carrier formula for `InformationTheory.gridReducedMvPolySubmodule`. -/
theorem gridReducedMvPolySubmodule_def (F : Type*) [CommSemiring F] {m : ℕ}
    (A : Fin m → Finset F) : (gridReducedMvPolySubmodule F A : Set (MvPolynomial (Fin m) F)) =
      {f | ∀ d ∈ f.support, ∀ i : Fin m, d i < #(A i)} := (rfl)

/-- Membership in `gridReducedMvPolySubmodule F A`. -/
@[simp, grind =] theorem mem_gridReducedMvPolySubmodule_iff {F : Type*} [CommSemiring F] {m : ℕ}
    {A : Fin m → Finset F} {f : MvPolynomial (Fin m) F} :
    f ∈ gridReducedMvPolySubmodule F A ↔ ∀ d ∈ f.support, ∀ i : Fin m, d i < #(A i) := (Iff.rfl)

/-- Coordinatewise `degreeOf` characterization when `∀ i, 0 < #(A i)`. -/
theorem mem_gridReducedMvPolySubmodule_iff_degreeOf_lt {F : Type*} [CommSemiring F] {m : ℕ}
    {A : Fin m → Finset F} (hA : ∀ i, 0 < #(A i)) {f : MvPolynomial (Fin m) F} :
    f ∈ gridReducedMvPolySubmodule F A ↔ ∀ i : Fin m, f.degreeOf i < #(A i) :=
  ⟨fun hf i ↦ (MvPolynomial.degreeOf_lt_iff (hA i)).mpr fun d hd ↦ hf d hd i,
   fun hf d hd i ↦ (MvPolynomial.degreeOf_lt_iff (hA i)).mp (hf i) d hd⟩

private def monicMonomialSubmoduleBasis {F : Type*} [CommSemiring F] {m : ℕ}
    (S : Submodule F (MvPolynomial (Fin m) F)) (E : Finset (Fin m → ℕ))
    (hmem : ∀ d ∈ E, ∀ c : F, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm d) c ∈ S)
    (hsupp : ∀ f ∈ S, ∀ d ∈ f.support, (d : Fin m → ℕ) ∈ E) :
    Module.Basis {d // d ∈ E} F S :=
  Module.Basis.ofRepr
    { toFun := fun f ↦ Finsupp.equivFunOnFinite.symm fun d ↦
        f.1.coeff (Finsupp.equivFunOnFinite.symm d.1)
      invFun := fun c ↦ ⟨∑ d : {d // d ∈ E},
          c d • MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm d.1) (1 : F),
        Submodule.sum_mem _ fun d _ ↦ by
          rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]; exact hmem d.1 d.2 (c d)⟩
      map_add' := fun _ _ ↦ by ext _; simp
      map_smul' := fun _ _ ↦ by ext _; simp
      left_inv := fun f ↦ by
        ext d; classical
        simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial,
          smul_eq_mul, mul_ite, mul_one, mul_zero, Finsupp.equivFunOnFinite_symm_apply_apply]
        by_cases hd : (d : Fin m → ℕ) ∈ E
        · rw [Fintype.sum_eq_single (⟨d, hd⟩ : {d // d ∈ E})]
          · simp [show Finsupp.equivFunOnFinite.symm (d : Fin m → ℕ) = d from by ext i; rfl]
          · intro d' hne; simp [show Finsupp.equivFunOnFinite.symm d'.1 ≠ d from fun h ↦
              hne (Subtype.ext (funext fun i ↦ DFunLike.congr_fun h i))]
        · rw [MvPolynomial.notMem_support_iff.mp (fun hm ↦ hd (hsupp f.1 f.2 d hm))]
          exact Finset.sum_eq_zero fun d' _ ↦ ite_eq_right_iff.mpr fun h ↦
            False.elim (hd ((funext fun i ↦ DFunLike.congr_fun h i) ▸ d'.2))
      right_inv := fun c ↦ by
        ext d; classical
        change (∑ x : {d // d ∈ E}, c x •
            MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm x.1) (1 : F)).coeff
              (Finsupp.equivFunOnFinite.symm d.1) = c d
        simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial,
          smul_eq_mul, mul_ite, mul_one, mul_zero]
        rw [Fintype.sum_eq_single d]
        · simp
        · intro d' hne; simp [show Finsupp.equivFunOnFinite.symm d'.1 ≠
            Finsupp.equivFunOnFinite.symm d.1 from fun h ↦
              hne (Subtype.ext (Finsupp.equivFunOnFinite.symm.injective h))] }

private lemma coe_monicMonomialSubmoduleBasis_apply {F : Type*} [CommSemiring F] {m : ℕ}
    (S : Submodule F (MvPolynomial (Fin m) F)) (E : Finset (Fin m → ℕ))
    (hmem : ∀ d ∈ E, ∀ c : F, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm d) c ∈ S)
    (hsupp : ∀ f ∈ S, ∀ d ∈ f.support, (d : Fin m → ℕ) ∈ E) (d : {d // d ∈ E}) :
    ((monicMonomialSubmoduleBasis S E hmem hsupp d : S) : MvPolynomial (Fin m) F) =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm d.1) 1 := by
  classical
  change ∑ d' : {d // d ∈ E}, (Finsupp.single d (1 : F)) d' •
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm d'.1) (1 : F) = _
  rw [Fintype.sum_eq_single d fun d' hne ↦ by rw [Finsupp.single_eq_of_ne hne, zero_smul]]; simp

/-- Monomial basis of `gridReducedMvPolySubmodule F A` indexed by `gridReducedExponents A`. -/
def gridReducedMvPolyBasis (F : Type*) [CommSemiring F] {m : ℕ} (A : Fin m → Finset F) :
    Module.Basis {d // d ∈ gridReducedExponents A} F (gridReducedMvPolySubmodule F A) :=
  monicMonomialSubmoduleBasis (gridReducedMvPolySubmodule F A) (gridReducedExponents A)
    (fun _ hd _ _ hf i ↦ by
      have hf' := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hf)
      subst hf'; simpa using mem_gridReducedExponents_iff.mp hd i)
    (fun _ hf _ hd ↦ mem_gridReducedExponents_iff.mpr (hf _ hd))

/-- Evaluation of `gridReducedMvPolyBasis F A` as a monic multivariate monomial. -/
@[simp] theorem coe_gridReducedMvPolyBasis_apply (F : Type*) [CommSemiring F] {m : ℕ}
    (A : Fin m → Finset F) (d : {d // d ∈ gridReducedExponents A}) :
    ((gridReducedMvPolyBasis F A d : gridReducedMvPolySubmodule F A) : MvPolynomial (Fin m) F) =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm d.1) 1 :=
  coe_monicMonomialSubmoduleBasis_apply _ _ _ _ d

/-- `gridReducedMvPolySubmodule F A` is finite-dimensional over `F`. -/
instance instFiniteGridReducedMvPolySubmodule (F : Type*) [Field F] {m : ℕ}
    (A : Fin m → Finset F) : Module.Finite F (gridReducedMvPolySubmodule F A) :=
  Module.Finite.of_basis (gridReducedMvPolyBasis F A)

/-- The dimension of `gridReducedMvPolySubmodule F A` over `F` is `∏ i, #(A i)`. -/
@[simp] theorem finrank_gridReducedMvPolySubmodule (F : Type*) [Field F] {m : ℕ}
    (A : Fin m → Finset F) : Module.finrank F (gridReducedMvPolySubmodule F A) = ∏ i, #(A i) := by
  rw [Module.finrank_eq_card_basis (gridReducedMvPolyBasis F A), Fintype.card_coe,
    card_gridReducedExponents]

/-- Reduced multivariate polynomials relative to `A` of integer-cast total degree at most `u`. -/
def gridReducedMvPolyDegLE (F : Type*) [CommSemiring F] (u : ℤ) {m : ℕ} (A : Fin m → Finset F) :
    Submodule F (MvPolynomial (Fin m) F) where
  carrier := {f | ∀ d ∈ f.support, (∀ i : Fin m, d i < #(A i)) ∧ (∑ i, d i : ℤ) ≤ u}
  zero_mem' := by simp
  add_mem' {f g} hf hg d hd := by
    classical
    exact (Finset.mem_union.mp (MvPolynomial.support_add hd)).elim (fun h ↦ hf d h) (fun h ↦ hg d h)
  smul_mem' _ {_} hf d hd := hf d (MvPolynomial.support_smul hd)

/-- Definitional carrier formula for `InformationTheory.gridReducedMvPolyDegLE`. -/
theorem gridReducedMvPolyDegLE_def (F : Type*) [CommSemiring F] (u : ℤ) {m : ℕ}
    (A : Fin m → Finset F) : (gridReducedMvPolyDegLE F u A : Set (MvPolynomial (Fin m) F)) =
      {f | ∀ d ∈ f.support, (∀ i : Fin m, d i < #(A i)) ∧ (∑ i, d i : ℤ) ≤ u} := (rfl)

/-- Membership characterization for `gridReducedMvPolyDegLE F u A`. -/
@[simp, grind =] theorem mem_gridReducedMvPolyDegLE_iff {F : Type*} [CommSemiring F] {u : ℤ}
    {m : ℕ} {A : Fin m → Finset F} {f : MvPolynomial (Fin m) F} :
    f ∈ gridReducedMvPolyDegLE F u A ↔
      ∀ d ∈ f.support, (∀ i : Fin m, d i < #(A i)) ∧ (∑ i, d i : ℤ) ≤ u := (Iff.rfl)

/-- Every degree-bounded reduced polynomial belongs to `gridReducedMvPolySubmodule F A`. -/
theorem gridReducedMvPolyDegLE_le_gridReducedMvPolySubmodule (F : Type*) [CommSemiring F]
    (u : ℤ) {m : ℕ} (A : Fin m → Finset F) :
    gridReducedMvPolyDegLE F u A ≤ gridReducedMvPolySubmodule F A :=
  fun _ hf d hd i ↦ (hf d hd).1 i

/-- When `u < 0`, `gridReducedMvPolyDegLE F u A = ⊥`. -/
theorem gridReducedMvPolyDegLE_of_neg (F : Type*) [CommSemiring F] {u : ℤ} (hu : u < 0) {m : ℕ}
    (A : Fin m → Finset F) : gridReducedMvPolyDegLE F u A = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun f hf ↦ ?_; by_contra hf0
  obtain ⟨d, hd⟩ := MvPolynomial.support_nonempty.mpr hf0
  have hle := (mem_gridReducedMvPolyDegLE_iff.mp hf d hd).2
  have h0 : (0 : ℤ) ≤ ∑ i, (d i : ℤ) := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  omega

/-- `gridReducedMvPolyDegLE F u A` is monotone in `u : ℤ`. -/
@[gcongr] theorem gridReducedMvPolyDegLE_mono (F : Type*) [CommSemiring F] {u₁ u₂ : ℤ}
    (hu : u₁ ≤ u₂) {m : ℕ} (A : Fin m → Finset F) :
    gridReducedMvPolyDegLE F u₁ A ≤ gridReducedMvPolyDegLE F u₂ A :=
  fun _ hf d hd ↦ ⟨(hf d hd).1, (hf d hd).2.trans hu⟩

/-- Total-degree characterization of `gridReducedMvPolyDegLE F (u : ℤ) A` for `u : ℕ`. -/
theorem mem_gridReducedMvPolyDegLE_iff_totalDegree_le {F : Type*} [CommSemiring F] {u m : ℕ}
    {A : Fin m → Finset F} {f : MvPolynomial (Fin m) F} :
    f ∈ gridReducedMvPolyDegLE F (u : ℤ) A ↔
      f ∈ gridReducedMvPolySubmodule F A ∧ f.totalDegree ≤ u := by
  rw [mem_gridReducedMvPolyDegLE_iff, mem_gridReducedMvPolySubmodule_iff,
    MvPolynomial.totalDegree, Finset.sup_le_iff]
  refine ⟨fun hf ↦ ⟨fun d hd i ↦ (hf d hd).1 i, fun d hd ↦ ?_⟩, fun ⟨hred, hdeg⟩ d hd ↦ ?_⟩
  · have hsum : (d.sum fun _ e ↦ e) = ∑ i : Fin m, d i :=
      Finsupp.sum_fintype d (fun _ e ↦ e) (fun _ ↦ rfl)
    have hle := (hf d hd).2; rw [← Nat.cast_sum] at hle; exact hsum.symm ▸ Nat.cast_le.mp hle
  · have hsum : (d.sum fun _ e ↦ e) = ∑ i : Fin m, d i :=
      Finsupp.sum_fintype d (fun _ e ↦ e) (fun _ ↦ rfl)
    rw [← Nat.cast_sum]; exact ⟨hred d hd, Nat.cast_le.mpr (hsum ▸ hdeg d hd)⟩

/-- Monomial basis of `gridReducedMvPolyDegLE F u A` indexed by `gridReducedExponentsLE A u`. -/
def gridReducedMvPolyDegLEBasis (F : Type*) [CommSemiring F] (u : ℤ) {m : ℕ}
    (A : Fin m → Finset F) :
    Module.Basis {d // d ∈ gridReducedExponentsLE A u} F (gridReducedMvPolyDegLE F u A) :=
  monicMonomialSubmoduleBasis (gridReducedMvPolyDegLE F u A) (gridReducedExponentsLE A u)
    (fun _ hd _ _ hf ↦ by
      have hf' := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hf)
      subst hf'; simpa using mem_gridReducedExponentsLE_iff.mp hd)
    (fun _ hf _ hd ↦ mem_gridReducedExponentsLE_iff.mpr (hf _ hd))

/-- Evaluation of `gridReducedMvPolyDegLEBasis F u A` as a monic multivariate monomial. -/
@[simp] theorem coe_gridReducedMvPolyDegLEBasis_apply (F : Type*) [CommSemiring F] (u : ℤ) {m : ℕ}
    (A : Fin m → Finset F) (d : {d // d ∈ gridReducedExponentsLE A u}) :
    ((gridReducedMvPolyDegLEBasis F u A d : gridReducedMvPolyDegLE F u A) :
        MvPolynomial (Fin m) F) = MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm d.1) 1 :=
  coe_monicMonomialSubmoduleBasis_apply _ _ _ _ d

/-- `gridReducedMvPolyDegLE F u A` has dimension `#(gridReducedExponentsLE A u)`. -/
@[simp] theorem finrank_gridReducedMvPolyDegLE (F : Type*) [Field F] (u : ℤ) {m : ℕ}
    (A : Fin m → Finset F) :
    Module.finrank F (gridReducedMvPolyDegLE F u A) = #(gridReducedExponentsLE A u) := by
  rw [Module.finrank_eq_card_basis (gridReducedMvPolyDegLEBasis F u A), Fintype.card_coe]

/-- Univariate vanishing polynomial `∏ γ ∈ S, (X - C γ)` attached to `S : Finset F`. -/
def gridUnivariateVanishingPoly (F : Type*) [CommRing F] (S : Finset F) : Polynomial F :=
  ∏ γ ∈ S, (Polynomial.X - Polynomial.C γ)

/-- Definitional product formula for `InformationTheory.gridUnivariateVanishingPoly`. -/
theorem gridUnivariateVanishingPoly_def (F : Type*) [CommRing F] (S : Finset F) :
    gridUnivariateVanishingPoly F S = ∏ γ ∈ S, (Polynomial.X - Polynomial.C γ) := (rfl)

/-- The `i`-th coordinate vanishing polynomial `∏ γ ∈ A i, (X i - C γ)`. -/
def gridVanishingPoly (F : Type*) [CommRing F] {m : ℕ} (A : Fin m → Finset F) (i : Fin m) :
    MvPolynomial (Fin m) F := ∏ γ ∈ A i, (MvPolynomial.X i - MvPolynomial.C γ)

/-- Definitional product formula for `InformationTheory.gridVanishingPoly`. -/
theorem gridVanishingPoly_def (F : Type*) [CommRing F] {m : ℕ} (A : Fin m → Finset F)
    (i : Fin m) : gridVanishingPoly F A i = ∏ γ ∈ A i, (MvPolynomial.X i - MvPolynomial.C γ) :=
  (rfl)

/-- The vanishing ideal of `cartesianGrid A` in `MvPolynomial (Fin m) F`. -/
def gridVanishingIdeal (F : Type*) [CommSemiring F] {m : ℕ} (A : Fin m → Finset F) :
    Ideal (MvPolynomial (Fin m) F) :=
  RingHom.ker (MvPolynomial.aeval (R := F) (S₁ := ↥(cartesianGrid A) → F) fun i x ↦ x.1 i).toRingHom

private lemma aeval_cartesianGrid_apply {F : Type*} [CommSemiring F] {m : ℕ}
    (A : Fin m → Finset F) (f : MvPolynomial (Fin m) F) (x : ↥(cartesianGrid A)) :
    MvPolynomial.aeval (R := F) (S₁ := ↥(cartesianGrid A) → F) (fun i x ↦ x.1 i) f x =
      MvPolynomial.eval x.1 f := by
  induction f using MvPolynomial.induction_on <;> simp [*]

/-- A polynomial belongs to `gridVanishingIdeal F A` iff it vanishes on `cartesianGrid A`. -/
@[simp, grind =] theorem mem_gridVanishingIdeal_iff {F : Type*} [CommSemiring F] {m : ℕ}
    {A : Fin m → Finset F} {f : MvPolynomial (Fin m) F} :
    f ∈ gridVanishingIdeal F A ↔ ∀ x ∈ cartesianGrid A, MvPolynomial.eval x f = 0 := by
  rw [gridVanishingIdeal, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, funext_iff]
  exact ⟨fun h x hx ↦ by simpa [aeval_cartesianGrid_apply] using h ⟨x, hx⟩,
    fun h x ↦ by rw [aeval_cartesianGrid_apply]; exact h x.1 x.2⟩

/-- **Vanishing ideal of a Cartesian grid**: over any field `F`, `gridVanishingIdeal F A` is
generated by `gridVanishingPoly F A i` for `i : Fin m`. -/
theorem gridVanishingIdeal_eq_span (F : Type*) [Field F] {m : ℕ} (A : Fin m → Finset F) :
    gridVanishingIdeal F A = Ideal.span (Set.range (gridVanishingPoly F A)) := by
  by_cases hA : ∀ i, (A i).Nonempty
  · refine le_antisymm ?_ (Ideal.span_le.mpr ?_)
    · intro f hf
      obtain ⟨h, -, hcomb⟩ := MvPolynomial.combinatorial_nullstellensatz_exists_linearCombination
        A hA f fun x hx ↦ (mem_gridVanishingIdeal_iff.mp hf) x (mem_cartesianGrid_iff.mpr hx)
      rw [hcomb, Finsupp.linearCombination_apply]
      exact Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
    · rintro _ ⟨i, rfl⟩; rw [SetLike.mem_coe, mem_gridVanishingIdeal_iff]; intro x hx
      rw [gridVanishingPoly_def, MvPolynomial.eval_prod]
      exact Finset.prod_eq_zero ((mem_cartesianGrid_iff.mp hx) i) (by simp)
  · push Not at hA; obtain ⟨i₀, hi₀_empty⟩ := hA
    have h1 : gridVanishingIdeal F A = ⊤ := (Ideal.eq_top_iff_one _).mpr <|
      mem_gridVanishingIdeal_iff.mpr fun x hx ↦
        absurd ((mem_cartesianGrid_iff.mp hx) i₀) (by simp [hi₀_empty])
    have h2 : Ideal.span (Set.range (gridVanishingPoly F A)) = ⊤ :=
      (Ideal.eq_top_iff_one _).mpr <| Ideal.subset_span
        ⟨i₀, by simp [gridVanishingPoly_def, hi₀_empty]⟩
    rw [h1, h2]

/-- The Lagrange indicator polynomial at `a : ↥(cartesianGrid A)`. -/
def gridLagrangeIndicator (F : Type*) [Field F] {m : ℕ} (A : Fin m → Finset F)
    (a : ↥(cartesianGrid A)) : MvPolynomial (Fin m) F :=
  let _ := Classical.decEq F
  ∏ i : Fin m, ∏ γ ∈ (A i).erase (a.1 i),
    MvPolynomial.C (a.1 i - γ)⁻¹ * (MvPolynomial.X i - MvPolynomial.C γ)

/-- Product formula for `InformationTheory.gridLagrangeIndicator`. -/
theorem gridLagrangeIndicator_def (F : Type*) [Field F] [DecidableEq F] {m : ℕ}
    (A : Fin m → Finset F) (a : ↥(cartesianGrid A)) :
    gridLagrangeIndicator F A a = ∏ i : Fin m, ∏ γ ∈ (A i).erase (a.1 i),
        MvPolynomial.C (a.1 i - γ)⁻¹ * (MvPolynomial.X i - MvPolynomial.C γ) := by
  change (let _ := Classical.decEq F; _) = _
  exact Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr (by ext; simp) fun _ _ ↦ rfl

private lemma degreeOf_sub_le {R σ : Type*} [CommRing R] (k : σ) (p q : MvPolynomial σ R) :
    (p - q).degreeOf k ≤ max (p.degreeOf k) (q.degreeOf k) := by
  rw [MvPolynomial.degreeOf_le_iff]; intro d hd
  classical
  rw [sub_eq_add_neg] at hd
  exact (Finset.mem_union.mp (MvPolynomial.support_add hd)).elim
    (fun h ↦ le_max_of_le_left (MvPolynomial.degreeOf_le_iff.mp le_rfl d h))
    (fun h ↦ le_max_of_le_right (MvPolynomial.degreeOf_le_iff.mp le_rfl d (by simpa using h)))

private lemma degreeOf_prod_le_sum {R σ ι : Type*} [CommRing R] (k : σ)
    (s : Finset ι) (f : ι → MvPolynomial σ R) :
    (∏ i ∈ s, f i).degreeOf k ≤ ∑ i ∈ s, (f i).degreeOf k := by
  classical
  rw [MvPolynomial.degreeOf_def]
  refine (Multiset.count_le_of_le k MvPolynomial.degrees_prod_le).trans ?_
  rw [Multiset.count_sum']
  exact le_of_eq (Finset.sum_congr rfl fun i _ ↦ (MvPolynomial.degreeOf_def k (f i)).symm)

private lemma degreeOf_X_sub_C_le {R : Type*} [CommRing R] {m : ℕ} (k i : Fin m) (γ : R) :
    (MvPolynomial.X i - MvPolynomial.C γ).degreeOf k ≤ if i = k then 1 else 0 := by
  refine (degreeOf_sub_le k (MvPolynomial.X i) (MvPolynomial.C γ)).trans ?_
  rw [MvPolynomial.degreeOf_C, Nat.max_zero, MvPolynomial.degreeOf_le_iff]
  intro d hd
  have hsub := Finset.mem_singleton.mp
    (MvPolynomial.support_monomial_subset (s := Finsupp.single i 1) (a := (1 : R)) hd)
  subst hsub; split_ifs with hik
  · subst hik; simp
  · simp [Finsupp.single_eq_of_ne (Ne.symm hik)]

/-- Every Lagrange indicator polynomial belongs to `gridReducedMvPolySubmodule F A`. -/
theorem gridLagrangeIndicator_mem_gridReducedMvPolySubmodule (F : Type*) [Field F] {m : ℕ}
    (A : Fin m → Finset F) (a : ↥(cartesianGrid A)) :
    gridLagrangeIndicator F A a ∈ gridReducedMvPolySubmodule F A := by
  classical
  have hpos : ∀ i, 0 < #(A i) := fun i ↦
    Finset.card_pos.mpr ⟨a.1 i, (mem_cartesianGrid_iff.mp a.2) i⟩
  rw [mem_gridReducedMvPolySubmodule_iff_degreeOf_lt hpos, gridLagrangeIndicator_def]
  intro k
  refine (degreeOf_prod_le_sum k Finset.univ _).trans_lt ?_
  have hfac : ∀ i : Fin m, (∏ γ ∈ (A i).erase (a.1 i),
        MvPolynomial.C (a.1 i - γ)⁻¹ * (MvPolynomial.X i - MvPolynomial.C γ)).degreeOf k ≤
        if i = k then #(A k) - 1 else 0 := fun i ↦ (degreeOf_prod_le_sum k _ _).trans <|
    (Finset.sum_le_sum (g := fun _ ↦ if i = k then 1 else 0) fun γ _ ↦ by
      have hm := MvPolynomial.degreeOf_mul_le k (MvPolynomial.C (a.1 i - γ)⁻¹)
        (MvPolynomial.X i - MvPolynomial.C γ)
      rw [MvPolynomial.degreeOf_C, zero_add] at hm
      exact hm.trans (degreeOf_X_sub_C_le k i γ)).trans <| by
    split_ifs with hik
    · subst hik; simp [Finset.card_erase_of_mem ((mem_cartesianGrid_iff.mp a.2) i)]
    · simp
  refine (Finset.sum_le_sum fun i _ ↦ hfac i).trans_lt ?_
  have hk := hpos k; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; omega

/-- Evaluating `gridLagrangeIndicator F A a` at `a` yields `1`. -/
@[simp] theorem eval_gridLagrangeIndicator_self (F : Type*) [Field F] {m : ℕ}
    (A : Fin m → Finset F) (a : ↥(cartesianGrid A)) :
    MvPolynomial.eval a.1 (gridLagrangeIndicator F A a) = 1 := by
  classical
  rw [gridLagrangeIndicator_def, MvPolynomial.eval_prod]
  refine Finset.prod_eq_one fun i _ ↦ ?_; rw [MvPolynomial.eval_prod]
  exact Finset.prod_eq_one fun γ hγ ↦ by
    simp [inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm (Finset.mem_erase.mp hγ).1))]

/-- Evaluating `gridLagrangeIndicator F A a` at `x ≠ a` yields `0`. -/
theorem eval_gridLagrangeIndicator_of_ne (F : Type*) [Field F] {m : ℕ} (A : Fin m → Finset F)
    {a x : ↥(cartesianGrid A)} (hxa : x ≠ a) :
    MvPolynomial.eval x.1 (gridLagrangeIndicator F A a) = 0 := by
  classical
  have hex : ∃ i : Fin m, x.1 i ≠ a.1 i := by
    by_contra hall; push Not at hall; exact hxa (Subtype.ext (funext hall))
  rcases hex with ⟨i₀, hi₀⟩
  rw [gridLagrangeIndicator_def, MvPolynomial.eval_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_; rw [MvPolynomial.eval_prod]
  exact Finset.prod_eq_zero
    (Finset.mem_erase.mpr ⟨hi₀, (mem_cartesianGrid_iff.mp x.2) i₀⟩) (by simp)

/-- Kronecker-delta evaluation formula for `gridLagrangeIndicator F A a`. -/
@[simp] theorem eval_gridLagrangeIndicator (F : Type*) [Field F] [DecidableEq F] {m : ℕ}
    (A : Fin m → Finset F) (a x : ↥(cartesianGrid A)) :
    MvPolynomial.eval x.1 (gridLagrangeIndicator F A a) = if x = a then 1 else 0 := by
  by_cases hxa : x = a
  · subst hxa; simp
  · rw [ite_eq_right hxa]; exact eval_gridLagrangeIndicator_of_ne F A hxa

/-- Restricting `gridEvalLinearMap F A` to `gridReducedMvPolySubmodule F A` is surjective. -/
theorem surjective_gridEvalLinearMap_domRestrict (F : Type*) [Field F] {m : ℕ}
    (A : Fin m → Finset F) :
    Function.Surjective ((gridEvalLinearMap F A).domRestrict (gridReducedMvPolySubmodule F A)) := by
  classical
  intro g
  refine ⟨∑ a : ↥(cartesianGrid A), g a • ⟨gridLagrangeIndicator F A a,
      gridLagrangeIndicator_mem_gridReducedMvPolySubmodule F A a⟩, ?_⟩
  ext x; simp only [LinearMap.domRestrict_apply, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply,
    gridEvalLinearMap_apply, smul_eq_mul]
  rw [Fintype.sum_eq_single x]
  · rw [eval_gridLagrangeIndicator_self, mul_one]
  · intro a hne; rw [eval_gridLagrangeIndicator_of_ne F A (Ne.symm hne), mul_zero]

/-- `F`-linear equivalence `gridReducedMvPolySubmodule F A ≃ₗ[F] (↥(cartesianGrid A) → F)`. -/
def gridReducedMvPolyEvalEquiv (F : Type*) [Field F] {m : ℕ} (A : Fin m → Finset F) :
    gridReducedMvPolySubmodule F A ≃ₗ[F] (↥(cartesianGrid A) → F) :=
  LinearEquiv.ofBijective ((gridEvalLinearMap F A).domRestrict (gridReducedMvPolySubmodule F A))
    ⟨by
      have hfin : Module.finrank F (gridReducedMvPolySubmodule F A) =
          Module.finrank F (↥(cartesianGrid A) → F) := by
        rw [finrank_gridReducedMvPolySubmodule, Module.finrank_fintype_fun_eq_card,
          Fintype.card_coe, card_cartesianGrid]
      exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mpr
        (surjective_gridEvalLinearMap_domRestrict F A),
      surjective_gridEvalLinearMap_domRestrict F A⟩

/-- Application formula for `gridReducedMvPolyEvalEquiv`. -/
@[simp] theorem gridReducedMvPolyEvalEquiv_apply (F : Type*) [Field F] {m : ℕ}
    (A : Fin m → Finset F) (f : gridReducedMvPolySubmodule F A) (x : ↥(cartesianGrid A)) :
    gridReducedMvPolyEvalEquiv F A f x = MvPolynomial.eval x.1 f.1 := (rfl)

/-- Evaluating `(gridReducedMvPolyEvalEquiv F A).symm g` recovers `g`. -/
@[simp] theorem eval_gridReducedMvPolyEvalEquiv_symm (F : Type*) [Field F] {m : ℕ}
    (A : Fin m → Finset F) (g : ↥(cartesianGrid A) → F) (x : ↥(cartesianGrid A)) :
    MvPolynomial.eval x.1 ((gridReducedMvPolyEvalEquiv F A).symm g).1 = g x := by
  change gridReducedMvPolyEvalEquiv F A ((gridReducedMvPolyEvalEquiv F A).symm g) x = g x
  rw [LinearEquiv.apply_symm_apply]

/-- Basis of `↥(cartesianGrid A) → F` given by reduced monomial functions. -/
def gridMonomialFunBasis (F : Type*) [Field F] {m : ℕ} (A : Fin m → Finset F) :
    Module.Basis {d // d ∈ gridReducedExponents A} F (↥(cartesianGrid A) → F) :=
  (gridReducedMvPolyBasis F A).map (gridReducedMvPolyEvalEquiv F A)

/-- Value of `gridMonomialFunBasis F A` at a reduced exponent `d`. -/
@[simp, grind =] theorem gridMonomialFunBasis_apply (F : Type*) [Field F] {m : ℕ}
    (A : Fin m → Finset F) (d : {d // d ∈ gridReducedExponents A}) :
    gridMonomialFunBasis F A d = gridMonomialFun F A d.1 := by
  ext x; rw [gridMonomialFunBasis, Module.Basis.map_apply, gridReducedMvPolyEvalEquiv_apply,
    coe_gridReducedMvPolyBasis_apply]
  simpa using congrFun (gridEvalLinearMap_monomial_one F A (Finsupp.equivFunOnFinite.symm d.1)) x

/-- Canonical `F`-linear grid reduction map modulo `gridVanishingIdeal F A`. -/
def gridReducePoly (F : Type*) [Field F] {m : ℕ} (A : Fin m → Finset F) :
    MvPolynomial (Fin m) F →ₗ[F] gridReducedMvPolySubmodule F A :=
  (gridReducedMvPolyEvalEquiv F A).symm.toLinearMap.comp (gridEvalLinearMap F A)

/-- Definitional composition formula for `InformationTheory.gridReducePoly`. -/
theorem gridReducePoly_def (F : Type*) [Field F] {m : ℕ} (A : Fin m → Finset F) :
    gridReducePoly F A =
      (gridReducedMvPolyEvalEquiv F A).symm.toLinearMap.comp (gridEvalLinearMap F A) := (rfl)

/-- Evaluating `gridReducePoly F A f` on `cartesianGrid A` agrees with `f`. -/
@[simp] theorem eval_gridReducePoly (F : Type*) [Field F] {m : ℕ} (A : Fin m → Finset F)
    (f : MvPolynomial (Fin m) F) (x : ↥(cartesianGrid A)) :
    MvPolynomial.eval x.1 (gridReducePoly F A f).1 = MvPolynomial.eval x.1 f := by
  rw [gridReducePoly_def, LinearMap.comp_apply, LinearEquiv.coe_coe,
    eval_gridReducedMvPolyEvalEquiv_symm, gridEvalLinearMap_apply]

/-- `gridReducePoly F A` fixes every polynomial in `gridReducedMvPolySubmodule F A`. -/
@[simp] theorem gridReducePoly_of_mem (F : Type*) [Field F] {m : ℕ} (A : Fin m → Finset F)
    {f : MvPolynomial (Fin m) F} (hf : f ∈ gridReducedMvPolySubmodule F A) :
    (gridReducePoly F A f).1 = f :=
  congrArg Subtype.val ((gridReducedMvPolyEvalEquiv F A).injective (by ext x; simp) :
    gridReducePoly F A f = ⟨f, hf⟩)

/-- Reducing a multivariate polynomial via `gridReducePoly` never increases its total degree. -/
theorem totalDegree_gridReducePoly_le (F : Type*) [Field F] {m : ℕ} (A : Fin m → Finset F)
    (f : MvPolynomial (Fin m) F) : (gridReducePoly F A f).1.totalDegree ≤ f.totalDegree := by
  classical
  have hmonic : ∀ i, MonomialOrder.degLex.Monic (gridVanishingPoly F A i) := fun i ↦
    MonomialOrder.Monic.prod fun γ _ ↦ MonomialOrder.degLex.monic_X_sub_C i γ
  have hdeg : ∀ i, MonomialOrder.degLex.degree (gridVanishingPoly F A i) =
      Finsupp.single i #(A i) := fun i ↦ by
    rw [gridVanishingPoly_def, MonomialOrder.degree_prod_of_regular fun γ _ ↦ by
      rw [(MonomialOrder.degLex.monic_X_sub_C i γ).leadingCoeff_eq_one]; exact isRegular_one]
    simp [MonomialOrder.degLex.degree_X_sub_C]
  obtain ⟨g, r, hf, hg, hr⟩ := MonomialOrder.degLex.div (b := gridVanishingPoly F A)
    (fun i ↦ by rw [(hmonic i).leadingCoeff_eq_one]; exact isUnit_one) f
  have hr_mem : r ∈ gridReducedMvPolySubmodule F A := fun c hc i ↦ by
    have hnot := hr c hc i; rw [hdeg i, Finsupp.single_le_iff] at hnot; omega
  have hr_eval : gridReducePoly F A f = ⟨r, hr_mem⟩ := (gridReducedMvPolyEvalEquiv F A).injective <|
    by ext x; simp only [gridReducedMvPolyEvalEquiv_apply, eval_gridReducePoly]
       rw [hf, map_add, Finsupp.linearCombination_apply, Finsupp.sum, map_sum,
         Finset.sum_eq_zero (fun i _ ↦ by
           rw [smul_eq_mul, map_mul, gridVanishingPoly_def, MvPolynomial.eval_prod,
             Finset.prod_eq_zero ((mem_cartesianGrid_iff.mp x.2) i) (by simp), mul_zero]),
         zero_add]
  have hle_degLex : MonomialOrder.degLex.degree r ≼[MonomialOrder.degLex]
      MonomialOrder.degLex.degree f := by
    rw [eq_sub_of_add_eq' hf.symm]
    refine MonomialOrder.degLex.degree_sub_le.trans (sup_le le_rfl ?_)
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    exact MonomialOrder.degLex.degree_sum_le.trans (Finset.sup_le fun i _ ↦ by
      simpa [smul_eq_mul, mul_comm] using hg i)
  rw [hr_eval]; exact MvPolynomial.degLex_totalDegree_monotone hle_degLex

end EvaluationAndVanishing

/-! ### 3. Affine Cartesian codes, basic parameters, and López dimension formula -/

section AffineCartesianCode

/-- The **affine Cartesian code** $\mathrm{AC}_q(u, \mathcal{A}) \le \mathcal{A} \to F$. -/
def affineCartesianCode (F : Type*) [Field F] (u : ℤ) {m : ℕ} (A : Fin m → Finset F) :
    LinearCode F ↥(cartesianGrid A) :=
  Submodule.map (gridEvalLinearMap F A) (gridReducedMvPolyDegLE F u A)

/-- Definitional `Submodule.map` formula for `InformationTheory.affineCartesianCode`. -/
theorem affineCartesianCode_def (F : Type*) [Field F] (u : ℤ) {m : ℕ} (A : Fin m → Finset F) :
    affineCartesianCode F u A =
      Submodule.map (gridEvalLinearMap F A) (gridReducedMvPolyDegLE F u A) := (rfl)

/-- Membership in `affineCartesianCode F u A`. -/
@[simp, grind =] theorem mem_affineCartesianCode_iff {F : Type*} [Field F] {u : ℤ} {m : ℕ}
    {A : Fin m → Finset F} {x : ↥(cartesianGrid A) → F} :
    x ∈ affineCartesianCode F u A ↔
      ∃ f ∈ gridReducedMvPolyDegLE F u A, gridEvalLinearMap F A f = x := by
  rw [affineCartesianCode_def, Submodule.mem_map]

/-- Span presentation of `affineCartesianCode F u A` in terms of `gridMonomialFun`. -/
theorem affineCartesianCode_eq_span_gridMonomialFun (F : Type*) [Field F] (u : ℤ) {m : ℕ}
    (A : Fin m → Finset F) : affineCartesianCode F u A = Submodule.span F
      ((gridMonomialFun F A) '' (gridReducedExponentsLE A u : Set (Fin m → ℕ))) := by
  have hmap := congrArg (Submodule.map (gridReducedMvPolyDegLE F u A).subtype)
    (gridReducedMvPolyDegLEBasis F u A).span_eq
  rw [Submodule.map_top, Submodule.range_subtype, Submodule.map_span] at hmap
  rw [affineCartesianCode_def, ← hmap, Submodule.map_span, ← Set.range_comp, ← Set.range_comp]
  congr 1; ext y; simp only [Set.mem_range, Set.mem_image, Finset.mem_coe, Subtype.exists]
  refine exists_congr fun d ↦ ?_
  constructor
  · rintro ⟨hd, heq⟩; refine ⟨hd, ?_⟩
    simpa [Function.comp_apply, coe_gridReducedMvPolyDegLEBasis_apply,
      gridEvalLinearMap_monomial_one] using heq
  · rintro ⟨hd, heq⟩; refine ⟨hd, ?_⟩
    simpa [Function.comp_apply, coe_gridReducedMvPolyDegLEBasis_apply,
      gridEvalLinearMap_monomial_one] using heq

/-- Bundled `F`-linear encoding isomorphism `gridReducedMvPolyDegLE F u A ≃ₗ[F]
affineCartesianCode F u A`. -/
def affineCartesianEncodingEquiv (F : Type*) [Field F] (u : ℤ) {m : ℕ}
    (A : Fin m → Finset F) : gridReducedMvPolyDegLE F u A ≃ₗ[F] affineCartesianCode F u A :=
  LinearEquiv.ofBijective
    ((gridEvalLinearMap F A).restrict (fun f hf ↦ mem_affineCartesianCode_iff.mpr ⟨f, hf, rfl⟩))
    ⟨fun f₁ f₂ h ↦ by
      have hev : gridReducedMvPolyEvalEquiv F A
          ⟨f₁.1, gridReducedMvPolyDegLE_le_gridReducedMvPolySubmodule F u A f₁.2⟩ =
          gridReducedMvPolyEvalEquiv F A
          ⟨f₂.1, gridReducedMvPolyDegLE_le_gridReducedMvPolySubmodule F u A f₂.2⟩ := by
        ext x; exact congrFun (congrArg Subtype.val h) x
      exact Subtype.ext (congrArg (fun p : gridReducedMvPolySubmodule F A ↦ p.1)
        ((gridReducedMvPolyEvalEquiv F A).injective hev)),
    fun ⟨_, hx⟩ ↦ by obtain ⟨f, hf, rfl⟩ := mem_affineCartesianCode_iff.mp hx; exact ⟨⟨f, hf⟩, rfl⟩⟩

/-- Coercion formula for `affineCartesianEncodingEquiv`. -/
@[simp] theorem coe_affineCartesianEncodingEquiv_apply (F : Type*) [Field F] (u : ℤ) {m : ℕ}
    (A : Fin m → Finset F) (f : gridReducedMvPolyDegLE F u A) :
    (affineCartesianEncodingEquiv F u A f : ↥(cartesianGrid A) → F) =
      gridEvalLinearMap F A f.1 := (rfl)

/-- Exact dimension of `affineCartesianCode F u A`: `#(gridReducedExponentsLE A u)`. -/
@[simp] theorem finrank_affineCartesianCode (F : Type*) [Field F] (u : ℤ) {m : ℕ}
    (A : Fin m → Finset F) :
    Module.finrank F (affineCartesianCode F u A) = #(gridReducedExponentsLE A u) := by
  rw [← (affineCartesianEncodingEquiv F u A).finrank_eq, finrank_gridReducedMvPolyDegLE]

/-- For `u < 0`, `affineCartesianCode F u A = ⊥`. -/
theorem affineCartesianCode_of_neg (F : Type*) [Field F] {u : ℤ} (hu : u < 0) {m : ℕ}
    (A : Fin m → Finset F) : affineCartesianCode F u A = ⊥ := by
  rw [affineCartesianCode_def, gridReducedMvPolyDegLE_of_neg F hu A, Submodule.map_bot]

/-- At `-1`, `affineCartesianCode F (-1) A = ⊥`. -/
@[simp] theorem affineCartesianCode_neg_one (F : Type*) [Field F] {m : ℕ} (A : Fin m → Finset F) :
    affineCartesianCode F (-1) A = ⊥ := affineCartesianCode_of_neg F (by omega) A

/-- `affineCartesianCode F u A` is monotone in `u : ℤ`. -/
@[gcongr] theorem affineCartesianCode_mono (F : Type*) [Field F] {u₁ u₂ : ℤ} (hu : u₁ ≤ u₂)
    {m : ℕ} (A : Fin m → Finset F) : affineCartesianCode F u₁ A ≤ affineCartesianCode F u₂ A :=
  Submodule.map_mono (gridReducedMvPolyDegLE_mono F hu A)

/-- When `∀ i, (A i).Nonempty`, `affineCartesianCode F 0 A =
repetitionCode F ↥(cartesianGrid A)`. -/
theorem affineCartesianCode_zero (F : Type*) [Field F] {m : ℕ} {A : Fin m → Finset F}
    (hA : ∀ i, (A i).Nonempty) :
    affineCartesianCode F 0 A = repetitionCode F ↥(cartesianGrid A) := by
  have hexp : gridReducedExponentsLE A 0 = {0} := by
    ext d; simp only [mem_gridReducedExponentsLE_iff, Finset.mem_singleton]
    refine ⟨fun ⟨_, hsum⟩ ↦ funext fun i ↦ ?_,
      fun h ↦ h ▸ ⟨fun i ↦ Finset.card_pos.mpr (hA i), by simp⟩⟩
    rw [← Nat.cast_sum] at hsum
    exact Finset.sum_eq_zero_iff.mp (show ∑ j : Fin m, d j = 0 by omega) i (Finset.mem_univ i)
  rw [affineCartesianCode_eq_span_gridMonomialFun, hexp, Finset.coe_singleton, Set.image_singleton,
    gridMonomialFun_zero]
  ext x; rw [Submodule.mem_span_singleton, mem_repetitionCode]
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, by rw [← ha]; ext; simp⟩, fun ⟨a, ha⟩ ↦ ⟨a, by rw [← ha]; ext; simp⟩⟩

/-- When `∑ i, (#(A i) - 1 : ℤ) ≤ u`, `affineCartesianCode F u A = ⊤`. -/
theorem affineCartesianCode_eq_top_of_le (F : Type*) [Field F] {u : ℤ} {m : ℕ}
    {A : Fin m → Finset F} (hu : ∑ i, (#(A i) - 1 : ℤ) ≤ u) :
    affineCartesianCode F u A = ⊤ := by
  by_cases hA : ∀ i, (A i).Nonempty
  · refine top_unique fun g _ ↦ ?_; rw [← (gridMonomialFunBasis F A).sum_repr g]
    refine Submodule.sum_mem _ fun d _ ↦ Submodule.smul_mem _ _ ?_
    rw [gridMonomialFunBasis_apply, affineCartesianCode_eq_span_gridMonomialFun]
    refine Submodule.subset_span ⟨d.1, mem_gridReducedExponentsLE_iff.mpr
      ⟨mem_gridReducedExponents_iff.mp d.2, le_trans (Finset.sum_le_sum fun i _ ↦ ?_) hu⟩, rfl⟩
    have := mem_gridReducedExponents_iff.mp d.2 i; omega
  · push Not at hA; obtain ⟨i₀, hi₀_empty⟩ := hA
    have : IsEmpty ↥(cartesianGrid A) :=
      ⟨fun x ↦ (by simp [hi₀_empty] : x.1 i₀ ∉ A i₀) ((mem_cartesianGrid_iff.mp x.2) i₀)⟩
    exact Subsingleton.elim _ _

/-- Every polynomial `f` with `f.totalDegree ≤ u` evaluates into
`affineCartesianCode F (u : ℤ) A`. -/
theorem eval_mem_affineCartesianCode_of_totalDegree_le (F : Type*) [Field F] {u m : ℕ}
    (A : Fin m → Finset F) {f : MvPolynomial (Fin m) F} (hf : f.totalDegree ≤ u) :
    gridEvalLinearMap F A f ∈ affineCartesianCode F (u : ℤ) A := by
  let r := gridReducePoly F A f
  refine mem_affineCartesianCode_iff.mpr ⟨r.1, mem_gridReducedMvPolyDegLE_iff_totalDegree_le.mpr
    ⟨r.2, (totalDegree_gridReducePoly_le F A f).trans hf⟩, ?_⟩
  ext x; simp [r]

/-- **López–Rentería-Márquez–Villarreal dimension formula** (alternating binomial sum). -/
def affineCartesianDim (m : ℕ) (d : Fin m → ℕ) (u : ℕ) : ℤ :=
  ∑ S : Finset (Fin m), (-1 : ℤ) ^ S.card *
    if ∑ i ∈ S, d i ≤ u then (((m + u - ∑ i ∈ S, d i).choose (u - ∑ i ∈ S, d i)) : ℤ) else 0

/-- Definitional alternating-sum formula for `InformationTheory.affineCartesianDim`. -/
theorem affineCartesianDim_def (m : ℕ) (d : Fin m → ℕ) (u : ℕ) :
    affineCartesianDim m d u = ∑ S : Finset (Fin m), (-1 : ℤ) ^ S.card *
      if ∑ i ∈ S, d i ≤ u then (((m + u - ∑ i ∈ S, d i).choose (u - ∑ i ∈ S, d i)) : ℤ) else 0 :=
  (rfl)

private def weakCompLE (m u : ℕ) : Finset (Fin m → ℕ) :=
  (Fintype.piFinset fun _ : Fin m ↦ Finset.range (u + 1)).filter fun e ↦ ∑ i, e i ≤ u

private lemma mem_weakCompLE_iff {m u : ℕ} {e : Fin m → ℕ} :
    e ∈ weakCompLE m u ↔ ∑ i, e i ≤ u := by
  simp only [weakCompLE, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun i ↦ by
    have := Finset.single_le_sum (f := e) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i); omega, h⟩⟩

private lemma card_weakCompLE (m u : ℕ) : #(weakCompLE m u) = (m + u).choose u := by
  have hbij : #(weakCompLE m u) = #((Finset.univ : Finset (Fin (m + 1))).finsuppAntidiag u) :=
    Finset.card_bij (fun e _ ↦ Finsupp.equivFunOnFinite.symm (Fin.snoc e (u - ∑ i, e i)))
      (fun e he ↦ Finset.mem_finsuppAntidiag.mpr ⟨by
        have hsum := mem_weakCompLE_iff.mp he
        simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
        rw [Fin.sum_univ_castSucc]; simp; omega, fun _ _ ↦ Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ funext fun i ↦ by simpa using DFunLike.congr_fun h i.castSucc)
      (fun f hf ↦ by
        rw [Finset.mem_finsuppAntidiag] at hf
        have hfsum := hf.1; rw [Fin.sum_univ_castSucc] at hfsum
        refine ⟨fun i ↦ f i.castSucc, mem_weakCompLE_iff.mpr (by omega), ?_⟩
        ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;>
          simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
        · rw [Fin.snoc_last]; omega
        · rw [Fin.snoc_castSucc])
  rw [hbij, Finset.card_finsuppAntidiag_nat_eq_choose, Finset.card_univ, Fintype.card_fin,
    show m + 1 + u - 1 = m + u by omega]

/-- Inclusion–exclusion count for `#(gridReducedExponentsLE A (u : ℤ))` (`u : ℕ`). -/
theorem intCast_card_gridReducedExponentsLE_eq_affineCartesianDim {F : Type*} {m : ℕ}
    (A : Fin m → Finset F) (u : ℕ) :
    (#(gridReducedExponentsLE A (u : ℤ)) : ℤ) = affineCartesianDim m (fun i ↦ #(A i)) u := by
  classical
  let B (i : Fin m) : Finset ↥(weakCompLE m u) := Finset.univ.filter fun e ↦ #(A i) ≤ e.1 i
  have hmatch : #(gridReducedExponentsLE A (u : ℤ)) =
      #((Finset.univ : Finset (Fin m)).inf fun i ↦ (B i)ᶜ) :=
    Finset.card_bij (fun e he ↦ ⟨e, mem_weakCompLE_iff.mpr <| by
        have hle := (mem_gridReducedExponentsLE_iff.mp he).2
        rw [← Nat.cast_sum] at hle; exact Nat.cast_le.mp hle⟩)
      (fun e he ↦ Finset.mem_inf.mpr fun i _ ↦ by
        simp [B, (mem_gridReducedExponentsLE_iff.mp he).1 i])
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun e he ↦ ⟨e.1, mem_gridReducedExponentsLE_iff.mpr ⟨fun i ↦ by
          simpa [B] using (Finset.mem_inf.mp he) i (Finset.mem_univ i), by
          rw [← Nat.cast_sum]; exact Nat.cast_le.mpr (mem_weakCompLE_iff.mp e.2)⟩,
        Subtype.ext rfl⟩)
  rw [hmatch, Finset.inclusion_exclusion_card_inf_compl Finset.univ B, Finset.powerset_univ,
    affineCartesianDim_def]
  refine Finset.sum_congr rfl fun S _ ↦ congrArg _ ?_
  by_cases hS_le : ∑ i ∈ S, #(A i) ≤ u
  · rw [ite_eq_left hS_le]
    have hbij : #(S.inf B) = #(weakCompLE m (u - ∑ i ∈ S, #(A i))) :=
      Finset.card_bij (fun e _ i ↦ if i ∈ S then e.1 i - #(A i) else e.1 i)
        (fun e he ↦ mem_weakCompLE_iff.mpr <| by
          have hge : ∀ i ∈ S, #(A i) ≤ e.1 i := fun i hi ↦ by
            simpa [B] using (Finset.mem_inf.mp he) i hi
          have hS' : ∑ i ∈ S, #(A i) = ∑ i : Fin m, if i ∈ S then #(A i) else 0 := by
            simp [Finset.sum_ite_mem]
          have hadd : (∑ i : Fin m, if i ∈ S then e.1 i - #(A i) else e.1 i) +
              ∑ i ∈ S, #(A i) = ∑ i : Fin m, e.1 i := by
            rw [hS', ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            by_cases hi : i ∈ S
            · simp [hi, Nat.sub_add_cancel (hge i hi)]
            · simp [hi]
          have hsum_e := mem_weakCompLE_iff.mp e.2; omega)
        (fun e₁ he₁ e₂ he₂ h ↦ Subtype.ext <| funext fun i ↦ by
          have hi := congrFun h i
          by_cases hiS : i ∈ S
          · have h1 : #(A i) ≤ e₁.1 i := by simpa [B] using (Finset.mem_inf.mp he₁) i hiS
            have h2 : #(A i) ≤ e₂.1 i := by simpa [B] using (Finset.mem_inf.mp he₂) i hiS
            simp only [hiS, ↓reduceIte] at hi; omega
          · simpa [hiS] using hi)
        (fun e' he' ↦ by
          have hsum_e' := mem_weakCompLE_iff.mp he'
          have hS' : ∑ i ∈ S, #(A i) = ∑ i : Fin m, if i ∈ S then #(A i) else 0 := by
            simp [Finset.sum_ite_mem]
          have hadd : ∑ i : Fin m, (if i ∈ S then e' i + #(A i) else e' i) =
              (∑ i : Fin m, e' i) + ∑ i ∈ S, #(A i) := by
            rw [hS', ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : i ∈ S <;> simp [hi]
          exact ⟨⟨fun i ↦ if i ∈ S then e' i + #(A i) else e' i, mem_weakCompLE_iff.mpr (by omega)⟩,
            Finset.mem_inf.mpr fun i hi ↦ by simp [B, hi], by
            ext i; by_cases hiS : i ∈ S <;> simp [hiS]⟩)
    rw [hbij, card_weakCompLE, show m + (u - ∑ i ∈ S, #(A i)) = m + u - ∑ i ∈ S, #(A i) by omega]
  · rw [ite_eq_right hS_le]
    have hemp : S.inf B = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ by
      have h1 : ∑ i ∈ S, #(A i) ≤ ∑ i ∈ S, e.1 i :=
        Finset.sum_le_sum fun i hi ↦ by simpa [B] using (Finset.mem_inf.mp he) i hi
      have h2 := Finset.sum_le_univ_sum_of_nonneg (s := S) (f := e.1) fun _ ↦ Nat.zero_le _
      have h3 := mem_weakCompLE_iff.mp e.2; omega
    rw [hemp, Finset.card_empty, Nat.cast_zero]

/-- **López–Rentería-Márquez–Villarreal dimension theorem**. -/
theorem intCast_finrank_affineCartesianCode_eq_affineCartesianDim (F : Type*) [Field F]
    {m : ℕ} (A : Fin m → Finset F) (u : ℕ) :
    (Module.finrank F (affineCartesianCode F (u : ℤ) A) : ℤ) =
      affineCartesianDim m (fun i ↦ #(A i)) u := by
  rw [finrank_affineCartesianCode, intCast_card_gridReducedExponentsLE_eq_affineCartesianDim]

end AffineCartesianCode

end

end

end InformationTheory

module

public import PaperLib.Algebra.TransposedPoisson.Gerstenhaber
public import PaperLib.RepresentationTheory.FusionQuiver.HochschildCochains
public import PaperLib.RepresentationTheory.FusionQuiver.HochschildTwoBrace
public import Mathlib.Algebra.DirectSum.Algebra
public import Mathlib.Algebra.Module.PUnit
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Matrix.Basis
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import TauCeti.Algebra.DirectSum.Internal

import Mathlib.Algebra.Polynomial.Derivative

/-!
# Gerstenhaber Algebra Structure on Algebra Hochschild Cohomology

For any commutative ring `R` and associative unital `R`-algebra `A`, this module descends the
cochain cup product and Koszul-normalized Gerstenhaber bracket from
`PaperLib.RepresentationTheory.FusionQuiver.HochschildCochains` and
`PaperLib.RepresentationTheory.FusionQuiver.HochschildTwoBrace` to algebraic Hochschild
cohomology `PaperLib.HochschildCohomology.BimoduleCohomology R A A p`, constructs the `ℤ`-graded
cohomology algebra `HH^*(A, A) = ⨁_{n : ℤ} HH^n(A, A)`, establishes its Koszul graded-commutative
Gerstenhaber algebra structure (`TauCeti.IsGradedCommutative`, `TauCeti.IsGerstenhaberAlgebra`),
and provides non-degenerate polynomial and matrix witnesses under standard Lean axioms.

## Main declarations

* `Hochschild.hochschildCup_mem_cocycles`,
  `Hochschild.koszulGerstenhaberBracket_mem_cocycles`.
* `Hochschild.algebraHochschildCupUnit`,
  `Hochschild.algebraHochschildCup`,
  `Hochschild.algebraHochschildCup_assoc`,
  `Hochschild.algebraHochschildCup_one_left`,
  `Hochschild.algebraHochschildCup_one_right`,
  `Hochschild.algebraHochschildCup_comm_koszul`.
* `Hochschild.algebraHochschildKoszulBracket`,
  `Hochschild.algebraHochschildKoszulBracket_skew`,
  `Hochschild.algebraHochschildKoszulBracket_jacobi`,
  `Hochschild.algebraHochschildKoszulBracket_cup_right`,
  `Hochschild.algebraHochschildKoszulBracket_derivation_center`.
* `Hochschild.intAlgebraHochschildCohomology`,
  `Hochschild.gradedHochschildCohomology`,
  `Hochschild.gradedHochschildCohomologyGrading`,
  `Hochschild.gradedHochschildGerstenhaberBracket`,
  `Hochschild.instGradedAlgebraGradedHochschildCohomology`,
  `Hochschild.instIsGradedCommutativeGradedHochschildCohomology`,
  `Hochschild.instIsGerstenhaberAlgebraGradedHochschildCohomology`.
* Concrete witnesses: `Hochschild.gradedHochschildGerstenhaberBracket_polynomial_ne_zero`,
  `Hochschild.innerDerivation_matrix_ne_zero`.
-/

public section
noncomputable section

open PaperLib.HochschildCohomology TauCeti
open scoped BigOperators DirectSum Polynomial

namespace Hochschild
universe u v

/-! ### 1. Cohomology cup product and Koszul Gerstenhaber bracket -/

section AlgebraHochschild
variable {R : Type u} {A : Type v} [CommRing R] [Ring A] [Algebra R A]

private theorem negOnePow_eq_of_even {a b : ℤ} (k : ℤ) (h : a - b = 2 * k) :
    a.negOnePow = b.negOnePow := by rw [Int.negOnePow_eq_iff]; exact ⟨k, by omega⟩

private theorem koszulGerstenhaberBracket_zero_left {p q : ℕ}
    (g : algebraHochschildCochains R A q) :
    koszulGerstenhaberBracket (0 : algebraHochschildCochains R A p) g = 0 := by
  simp only [koszulGerstenhaberBracket_def, hochschildGerstenhaberBracket_def,
    zero_hochschildCircle, hochschildCircle_zero, map_zero, smul_zero, sub_self]

private theorem koszulGerstenhaberBracket_zero_right {p q : ℕ}
    (f : algebraHochschildCochains R A p) :
    koszulGerstenhaberBracket f (0 : algebraHochschildCochains R A q) = 0 := by
  simp only [koszulGerstenhaberBracket_def, hochschildGerstenhaberBracket_def,
    zero_hochschildCircle, hochschildCircle_zero, map_zero, smul_zero, sub_self]

private theorem koszulGerstenhaberBracket_add_left {p q : ℕ}
    (f₁ f₂ : algebraHochschildCochains R A p) (g : algebraHochschildCochains R A q) :
    koszulGerstenhaberBracket (f₁ + f₂) g =
      koszulGerstenhaberBracket f₁ g + koszulGerstenhaberBracket f₂ g := by
  simp only [koszulGerstenhaberBracket_def, hochschildGerstenhaberBracket_def,
    ← hochschildCircleLinear_apply, map_add, LinearMap.add_apply, smul_sub, smul_add]
  abel

private theorem koszulGerstenhaberBracket_smul_left {p q : ℕ} (r : R)
    (f : algebraHochschildCochains R A p) (g : algebraHochschildCochains R A q) :
    koszulGerstenhaberBracket (r • f) g = r • koszulGerstenhaberBracket f g := by
  simp only [koszulGerstenhaberBracket_def, hochschildGerstenhaberBracket_def,
    ← hochschildCircleLinear_apply, map_smul, LinearMap.smul_apply, smul_sub, smul_comm _ r]

private theorem koszulGerstenhaberBracket_add_right {p q : ℕ}
    (f : algebraHochschildCochains R A p) (g₁ g₂ : algebraHochschildCochains R A q) :
    koszulGerstenhaberBracket f (g₁ + g₂) =
      koszulGerstenhaberBracket f g₁ + koszulGerstenhaberBracket f g₂ := by
  simp only [koszulGerstenhaberBracket_def, hochschildGerstenhaberBracket_def,
    ← hochschildCircleLinear_apply, map_add, LinearMap.add_apply, smul_sub, smul_add]
  abel

private theorem koszulGerstenhaberBracket_smul_right {p q : ℕ} (r : R)
    (f : algebraHochschildCochains R A p) (g : algebraHochschildCochains R A q) :
    koszulGerstenhaberBracket f (r • g) = r • koszulGerstenhaberBracket f g := by
  simp only [koszulGerstenhaberBracket_def, hochschildGerstenhaberBracket_def,
    ← hochschildCircleLinear_apply, map_smul, LinearMap.smul_apply, smul_sub, smul_comm _ r]

private theorem koszulGerstenhaberBracket_eq_circle_sub {p q : ℕ}
    (f : algebraHochschildCochains R A p) (g : algebraHochschildCochains R A q) :
    koszulGerstenhaberBracket f g =
      (((p : ℤ) - 1) * ((q : ℤ) - 1)).negOnePow • hochschildCircle f g -
        algebraHochschildCast R A (by omega) (hochschildCircle g f) := by
  simp only [koszulGerstenhaberBracket_def, hochschildGerstenhaberBracket_def, smul_sub, smul_smul,
    Int.units_mul_self, one_smul]

/-- Cup product of Hochschild cocycles is a cocycle. -/
theorem hochschildCup_mem_cocycles {p q : ℕ} {f : algebraHochschildCochains R A p}
    {g : algebraHochschildCochains R A q} (hf : f ∈ BimoduleCocycles R A A p)
    (hg : g ∈ BimoduleCocycles R A A q) :
    hochschildCup f g ∈ BimoduleCocycles R A A (p + q) := by
  rw [mem_bimoduleCocycles_iff, ← algebraHochschildCoboundary_def] at hf hg ⊢
  rw [algebraHochschildCoboundary_hochschildCup, hf, hg, zero_hochschildCup, hochschildCup_zero,
    map_zero, map_zero, smul_zero, add_zero]

/-- Koszul Gerstenhaber bracket of Hochschild cocycles is a cocycle for `1 ≤ p + q`. -/
theorem koszulGerstenhaberBracket_mem_cocycles {p q : ℕ} (hpq : 1 ≤ p + q)
    {f : algebraHochschildCochains R A p} {g : algebraHochschildCochains R A q}
    (hf : f ∈ BimoduleCocycles R A A p) (hg : g ∈ BimoduleCocycles R A A q) :
    koszulGerstenhaberBracket f g ∈ BimoduleCocycles R A A (p + q - 1) := by
  rw [mem_bimoduleCocycles_iff, ← algebraHochschildCoboundary_def] at hf hg ⊢
  apply (algebraHochschildCast R A (by omega : p + q - 1 + 1 = p + q)).injective
  rw [algebraHochschildCoboundary_koszulGerstenhaberBracket hpq f g, hf, hg,
    koszulGerstenhaberBracket_zero_left, koszulGerstenhaberBracket_zero_right,
    map_zero, map_zero, map_zero, smul_zero, add_zero]

variable (R A) in
/-- Unit cohomology class `1 ∈ HH^0(A, A)`. -/
def algebraHochschildCupUnit : BimoduleCohomology R A A 0 :=
  BimoduleCohomology.mk R A A 0 ⟨hochschildCupUnit R A, hochschildCupUnit_mem_cocycles R A⟩

variable (R A) in
theorem algebraHochschildCupUnit_def :
    algebraHochschildCupUnit R A =
      BimoduleCohomology.mk R A A 0 ⟨hochschildCupUnit R A, hochschildCupUnit_mem_cocycles R A⟩ :=
  (rfl)

private theorem cup_mem_coboundaries_right {p q : ℕ} (z₁ : BimoduleCocycles R A A p)
    (z₂ : BimoduleCocycles R A A q) (hz₂ : z₂.1 ∈ BimoduleCoboundaries R A A q) :
    hochschildCup z₁.1 z₂.1 ∈ BimoduleCoboundaries R A A (p + q) := by
  cases q with
  | zero =>
    rw [bimoduleCoboundaries_zero, Submodule.mem_bot] at hz₂
    rw [hz₂, hochschildCup_zero]; exact zero_mem _
  | succ q' =>
    rcases mem_bimoduleCoboundaries_succ_iff.1 hz₂ with ⟨h, hh⟩
    rw [← algebraHochschildCoboundary_def] at hh
    refine mem_bimoduleCoboundaries_succ_iff.2
      ⟨(p : ℤ).negOnePow • hochschildCup z₁.1 h, ?_⟩
    have hc := algebraHochschildCoboundary_hochschildCup z₁.1 h
    have hz1' : algebraHochschildCoboundary R A p z₁.1 = 0 := by
      rw [algebraHochschildCoboundary_def]; exact mem_bimoduleCocycles_iff.1 z₁.2
    rw [hz1', hh, zero_hochschildCup, map_zero, zero_add] at hc
    rw [← algebraHochschildCoboundary_def]
    change algebraHochschildCoboundary R A (p + q')
        ((p : ℤ).negOnePow • hochschildCup z₁.1 h) = hochschildCup z₁.1 z₂.1
    rw [LinearMap.map_smul_of_tower, hc, algebraHochschildCast_refl, smul_smul,
      Int.units_mul_self, one_smul]

private theorem cup_mem_coboundaries_left {p q : ℕ} (z₁ : BimoduleCocycles R A A p)
    (hz₁ : z₁.1 ∈ BimoduleCoboundaries R A A p) (z₂ : BimoduleCocycles R A A q) :
    hochschildCup z₁.1 z₂.1 ∈ BimoduleCoboundaries R A A (p + q) := by
  cases p with
  | zero =>
    rw [bimoduleCoboundaries_zero, Submodule.mem_bot] at hz₁
    rw [hz₁, zero_hochschildCup]; exact zero_mem _
  | succ p' =>
    rcases mem_bimoduleCoboundaries_succ_iff.1 hz₁ with ⟨g, hg⟩
    rw [← algebraHochschildCoboundary_def] at hg
    have hc := algebraHochschildCoboundary_hochschildCup g z₂.1
    have hz2' : algebraHochschildCoboundary R A q z₂.1 = 0 := by
      rw [algebraHochschildCoboundary_def]; exact mem_bimoduleCocycles_iff.1 z₂.2
    rw [hz2', hg, hochschildCup_zero, map_zero, smul_zero, add_zero] at hc
    have hmem : algebraHochschildCast R A (by omega : p' + 1 + q = p' + q + 1)
        (hochschildCup z₁.1 z₂.1) ∈ BimoduleCoboundaries R A A (p' + q + 1) :=
      mem_bimoduleCoboundaries_succ_iff.2
        ⟨hochschildCup g z₂.1, by rw [← algebraHochschildCoboundary_def]; exact hc⟩
    have hback :=
      algebraHochschildCast_mem_bimoduleCoboundaries R A (by omega : p' + q + 1 = p' + 1 + q) hmem
    simpa [algebraHochschildCast_trans, algebraHochschildCast_refl] using hback

private def cupCocycle {p q : ℕ} (z₁ : BimoduleCocycles R A A p) :
    BimoduleCocycles R A A q →ₗ[R] BimoduleCohomology R A A (p + q) where
  toFun z₂ := BimoduleCohomology.mk R A A (p + q)
    ⟨hochschildCup z₁.1 z₂.1, hochschildCup_mem_cocycles z₁.2 z₂.2⟩
  map_add' _ _ := by rw [← map_add]; congr 1; apply Subtype.ext; ext a; simp [mul_add]
  map_smul' _ _ := by rw [RingHom.id_apply, ← map_smul]; congr 1; apply Subtype.ext; ext a; simp

variable (R A) in
/-- Bilinear cup product `HH^p(A, A) →ₗ[R] HH^q(A, A) →ₗ[R] HH^{p+q}(A, A)`. -/
def algebraHochschildCup {p q : ℕ} : BimoduleCohomology R A A p →ₗ[R]
    BimoduleCohomology R A A q →ₗ[R] BimoduleCohomology R A A (p + q) :=
  BimoduleCohomology.desc p
    { toFun := fun z₁ ↦ BimoduleCohomology.desc q (cupCocycle z₁) fun z₂ hz₂ ↦
        (BimoduleCohomology.mk_eq_zero_iff R A A (p + q) _).2
          (cup_mem_coboundaries_right z₁ z₂ hz₂)
      map_add' := fun _ _ ↦ LinearMap.ext fun y ↦ by
        rcases BimoduleCohomology.mk_surjective R A A q y with ⟨z₂, rfl⟩
        simp only [LinearMap.add_apply, BimoduleCohomology.desc_mk, cupCocycle, LinearMap.coe_mk,
          AddHom.coe_mk, ← map_add]
        congr 1; apply Subtype.ext; ext a; simp [add_mul]
      map_smul' := fun _ _ ↦ LinearMap.ext fun y ↦ by
        rcases BimoduleCohomology.mk_surjective R A A q y with ⟨z₂, rfl⟩
        simp only [RingHom.id_apply, LinearMap.smul_apply, BimoduleCohomology.desc_mk, cupCocycle,
          LinearMap.coe_mk, AddHom.coe_mk, ← map_smul]
        congr 1; apply Subtype.ext; ext a; simp }
    (fun z₁ hz₁ ↦ LinearMap.ext fun y ↦ by
      rcases BimoduleCohomology.mk_surjective R A A q y with ⟨z₂, rfl⟩
      simp only [LinearMap.coe_mk, AddHom.coe_mk, BimoduleCohomology.desc_mk, cupCocycle,
        LinearMap.zero_apply, BimoduleCohomology.mk_eq_zero_iff]
      exact cup_mem_coboundaries_left z₁ hz₁ z₂)

@[simp, grind =] theorem algebraHochschildCup_mk {p q : ℕ} (z₁ : BimoduleCocycles R A A p)
    (z₂ : BimoduleCocycles R A A q) :
    algebraHochschildCup R A (BimoduleCohomology.mk R A A p z₁)
        (BimoduleCohomology.mk R A A q z₂) =
      BimoduleCohomology.mk R A A (p + q)
        ⟨hochschildCup z₁.1 z₂.1, hochschildCup_mem_cocycles z₁.2 z₂.2⟩ := by
  simp only [algebraHochschildCup, BimoduleCohomology.desc_mk, LinearMap.coe_mk, AddHom.coe_mk,
    cupCocycle]

/-- Associativity of the cohomology cup product. -/
theorem algebraHochschildCup_assoc {p q r : ℕ} (x : BimoduleCohomology R A A p)
    (y : BimoduleCohomology R A A q) (z : BimoduleCohomology R A A r) :
    algebraHochschildCup R A (algebraHochschildCup R A x y) z =
      bimoduleCohomologyCast R A (Nat.add_assoc p q r).symm
        (algebraHochschildCup R A x (algebraHochschildCup R A y z)) := by
  rcases BimoduleCohomology.mk_surjective R A A p x with ⟨z₁, rfl⟩
  rcases BimoduleCohomology.mk_surjective R A A q y with ⟨z₂, rfl⟩
  rcases BimoduleCohomology.mk_surjective R A A r z with ⟨z₃, rfl⟩
  rw [algebraHochschildCup_mk, algebraHochschildCup_mk, algebraHochschildCup_mk,
    algebraHochschildCup_mk, bimoduleCohomologyCast_mk]
  congr 1; apply Subtype.ext; exact hochschildCup_assoc z₁.1 z₂.1 z₃.1

/-- Left unit law `1 ⌣ x = x` on Hochschild cohomology. -/
theorem algebraHochschildCup_one_left {p : ℕ} (x : BimoduleCohomology R A A p) :
    bimoduleCohomologyCast R A (Nat.zero_add p)
        (algebraHochschildCup R A (algebraHochschildCupUnit R A) x) = x := by
  rcases BimoduleCohomology.mk_surjective R A A p x with ⟨z, rfl⟩
  rw [algebraHochschildCupUnit, algebraHochschildCup_mk, bimoduleCohomologyCast_mk]
  congr 1; apply Subtype.ext; exact hochschildCup_one_left z.1

/-- Right unit law `x ⌣ 1 = x` on Hochschild cohomology. -/
theorem algebraHochschildCup_one_right {p : ℕ} (x : BimoduleCohomology R A A p) :
    bimoduleCohomologyCast R A (Nat.add_zero p)
        (algebraHochschildCup R A x (algebraHochschildCupUnit R A)) = x := by
  rcases BimoduleCohomology.mk_surjective R A A p x with ⟨z, rfl⟩
  rw [algebraHochschildCupUnit, algebraHochschildCup_mk, bimoduleCohomologyCast_mk]
  congr 1; apply Subtype.ext; exact hochschildCup_one_right z.1

/-- **Koszul graded commutativity of the Hochschild cohomology cup product**:
`x ⌣ y = (-1)^(pq) • y ⌣ x` in `HH^{p+q}(A, A)` for all `p, q : ℕ`. -/
theorem algebraHochschildCup_comm_koszul {p q : ℕ} (x : BimoduleCohomology R A A p)
    (y : BimoduleCohomology R A A q) :
    algebraHochschildCup R A x y =
      ((p : ℤ) * (q : ℤ)).negOnePow •
        bimoduleCohomologyCast R A (Nat.add_comm q p) (algebraHochschildCup R A y x) := by
  rcases BimoduleCohomology.mk_surjective R A A p x with ⟨z₁, rfl⟩
  rcases BimoduleCohomology.mk_surjective R A A q y with ⟨z₂, rfl⟩
  rw [algebraHochschildCup_mk, algebraHochschildCup_mk, bimoduleCohomologyCast_mk]
  by_cases hpq : p + q = 0
  · obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := ⟨by omega, by omega⟩
    simp only [Nat.cast_zero, mul_zero, Int.negOnePow_zero, one_smul]
    congr 1; apply Subtype.ext; ext a
    have hc := (Subalgebra.mem_center_iff.1
      ((BimoduleCohomology.zeroEquiv R A (BimoduleCohomology.mk R A A 0 z₁)).2)) (z₂.1 default)
    rw [BimoduleCohomology.zeroEquiv_mk, Subsingleton.elim (0 : Fin 0 → A) default] at hc
    simp only [algebraHochschildCast_refl, hochschildCup_apply]
    rw [Subsingleton.elim (fun i : Fin 0 ↦ a (Fin.castAdd 0 i)) default,
      Subsingleton.elim (fun j : Fin 0 ↦ a (Fin.natAdd 0 j)) default]
    exact hc.symm
  · have hpos : 1 ≤ p + q := by omega
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hpq
    rw [← sub_eq_zero, Units.smul_def, ← map_zsmul, ← map_sub,
      BimoduleCohomology.mk_eq_zero_iff]
    have hcirc := algebraHochschildCoboundary_hochschildCircle hpos z₁.1 z₂.1
    have hz1' : algebraHochschildCoboundary R A p z₁.1 = 0 := by
      rw [algebraHochschildCoboundary_def]; exact mem_bimoduleCocycles_iff.1 z₁.2
    have hz2' : algebraHochschildCoboundary R A q z₂.1 = 0 := by
      rw [algebraHochschildCoboundary_def]; exact mem_bimoduleCocycles_iff.1 z₂.2
    rw [hz1', hz2', zero_hochschildCircle, hochschildCircle_zero,
      map_zero, map_zero, smul_zero, sub_zero, sub_zero] at hcirc
    have hmul := congrArg ((((p : ℤ) + 1) * (q : ℤ) - 1).negOnePow • ·) hcirc
    simp only [smul_smul, Int.units_mul_self, one_smul] at hmul
    have hd : algebraHochschildCast R A hn
        (hochschildCup z₁.1 z₂.1 - ((p : ℤ) * (q : ℤ)).negOnePow •
          algebraHochschildCast R A (Nat.add_comm q p) (hochschildCup z₂.1 z₁.1)) =
        algebraHochschildCoboundary R A n
          ((((p : ℤ) + 1) * (q : ℤ) - 1).negOnePow •
            algebraHochschildCast R A (by omega : p + q - 1 = n)
              (hochschildCircle z₁.1 z₂.1)) := by
      rw [LinearMap.map_smul_of_tower, ← algebraHochschildCast_coboundary R A
        (by omega : p + q - 1 = n), ← hmul, algebraHochschildCast_units_smul,
        algebraHochschildCast_trans]
    have hmem : algebraHochschildCast R A hn
        (hochschildCup z₁.1 z₂.1 - ((p : ℤ) * (q : ℤ)).negOnePow •
          algebraHochschildCast R A (Nat.add_comm q p) (hochschildCup z₂.1 z₁.1)) ∈
        BimoduleCoboundaries R A A (n + 1) :=
      mem_bimoduleCoboundaries_succ_iff.2
        ⟨_, by rw [← algebraHochschildCoboundary_def]; exact hd.symm⟩
    have hback := algebraHochschildCast_mem_bimoduleCoboundaries R A hn.symm hmem
    simpa [algebraHochschildCast_trans, algebraHochschildCast_refl, Units.smul_def] using hback

private theorem koszulBracket_mem_coboundaries_left {p q : ℕ} (hpq : 1 ≤ p + q)
    (z₁ : BimoduleCocycles R A A p) (hz₁ : z₁.1 ∈ BimoduleCoboundaries R A A p)
    (z₂ : BimoduleCocycles R A A q) :
    koszulGerstenhaberBracket z₁.1 z₂.1 ∈ BimoduleCoboundaries R A A (p + q - 1) := by
  cases p with
  | zero =>
    rw [bimoduleCoboundaries_zero, Submodule.mem_bot] at hz₁
    rw [hz₁, koszulGerstenhaberBracket_zero_left]; exact zero_mem _
  | succ p' =>
    rcases mem_bimoduleCoboundaries_succ_iff.1 hz₁ with ⟨g, hg⟩
    rw [← algebraHochschildCoboundary_def] at hg
    by_cases h0 : p' + q = 0
    · obtain ⟨rfl, rfl⟩ : p' = 0 ∧ q = 0 := ⟨by omega, by omega⟩
      have hzero : koszulGerstenhaberBracket z₁.1 z₂.1 = 0 := by
        ext a
        have hc := (Subalgebra.mem_center_iff.1
          ((BimoduleCohomology.zeroEquiv R A (BimoduleCohomology.mk R A A 0 z₂)).2)) (g default)
        rw [BimoduleCohomology.zeroEquiv_mk, Subsingleton.elim (0 : Fin 0 → A) default] at hc
        have hdg : z₁.1 (fun _ ↦ z₂.1 default) =
            z₂.1 default * g default - g default * z₂.1 default :=
          (DFunLike.congr_fun hg (fun _ ↦ z₂.1 default)).symm.trans
            (algebraHochschildCoboundary_zero_apply R A g (fun _ ↦ z₂.1 default))
        change koszulGerstenhaberBracket (p := 1) (q := 0) z₁.1 z₂.1 a = 0
        rw [koszulGerstenhaberBracket_one_left, hochschildGerstenhaberBracket_def,
          hochschildCircle_zero_left, map_zero, smul_zero, sub_zero, hochschildCircle_def]
        simp only [Fin.sum_univ_one, Fin.val_zero, Nat.cast_zero, zero_mul, Int.negOnePow_zero,
          one_smul, hochschildBraceAt_apply]
        have harg : hochschildBraceTuple (0 : Fin 1)
            (z₂.1 (hochschildBraceSlice (0 : Fin 1) 0 a)) a = fun _ ↦ z₂.1 default :=
          funext fun i ↦ by
            have hi : i = (0 : Fin 1) := Subsingleton.elim i 0
            subst hi
            rw [hochschildBraceTuple_apply_of_eq (0 : Fin 1) (0 : Fin 1) rfl]
            exact congrArg z₂.1 (Subsingleton.elim _ _)
        rw [harg, hdg, hc, sub_self]
      rw [hzero]; exact zero_mem _
    · have hpos : 1 ≤ p' + q := by omega
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p' + 1 + q - 1 ≠ 0)
      have hc := algebraHochschildCoboundary_koszulGerstenhaberBracket hpos g z₂.1
      have hz2' : algebraHochschildCoboundary R A q z₂.1 = 0 := by
        rw [algebraHochschildCoboundary_def]; exact mem_bimoduleCocycles_iff.1 z₂.2
      rw [hz2', hg, koszulGerstenhaberBracket_zero_right, map_zero, smul_zero, add_zero] at hc
      have hd : algebraHochschildCast R A hn (koszulGerstenhaberBracket z₁.1 z₂.1) =
          algebraHochschildCoboundary R A n
            (algebraHochschildCast R A (by omega : p' + q - 1 = n)
              (koszulGerstenhaberBracket g z₂.1)) := by
        rw [← algebraHochschildCast_coboundary R A (by omega : p' + q - 1 = n),
          ← algebraHochschildCast_trans R A (by omega : p' + q - 1 + 1 = p' + q)
            (by omega : p' + q = n + 1),
          hc, algebraHochschildCast_trans]
      have hmem : algebraHochschildCast R A hn (koszulGerstenhaberBracket z₁.1 z₂.1) ∈
          BimoduleCoboundaries R A A (n + 1) :=
        mem_bimoduleCoboundaries_succ_iff.2
          ⟨algebraHochschildCast R A (by omega : p' + q - 1 = n) (koszulGerstenhaberBracket g z₂.1),
            by rw [← algebraHochschildCoboundary_def]; exact hd.symm⟩
      have hback := algebraHochschildCast_mem_bimoduleCoboundaries R A hn.symm hmem
      simpa [algebraHochschildCast_trans, algebraHochschildCast_refl] using hback

private theorem koszulBracket_mem_coboundaries_right {p q : ℕ} (hpq : 1 ≤ p + q)
    (z₁ : BimoduleCocycles R A A p) (z₂ : BimoduleCocycles R A A q)
    (hz₂ : z₂.1 ∈ BimoduleCoboundaries R A A q) :
    koszulGerstenhaberBracket z₁.1 z₂.1 ∈ BimoduleCoboundaries R A A (p + q - 1) := by
  have hL := koszulBracket_mem_coboundaries_left (by omega : 1 ≤ q + p) z₂ hz₂ z₁
  have hcast :=
    algebraHochschildCast_mem_bimoduleCoboundaries R A (by omega : q + p - 1 = p + q - 1) hL
  have hsk : koszulGerstenhaberBracket z₁.1 z₂.1 =
      -((((p : ℤ) - 1) * ((q : ℤ) - 1)).negOnePow •
        algebraHochschildCast R A (by omega : q + p - 1 = p + q - 1)
          (koszulGerstenhaberBracket z₂.1 z₁.1)) := by
    rw [koszulGerstenhaberBracket_skew, smul_neg, neg_neg, smul_smul, Int.units_mul_self, one_smul]
  rw [hsk, Units.smul_def]
  rcases Int.units_eq_one_or (((p : ℤ) - 1) * ((q : ℤ) - 1)).negOnePow with hs | hs <;>
    rw [hs]
  · simpa using Submodule.neg_mem _ hcast
  · simpa using hcast

private def koszulBracketCocycle {p q : ℕ} (hpq : 1 ≤ p + q)
    (z₁ : BimoduleCocycles R A A p) :
    BimoduleCocycles R A A q →ₗ[R] BimoduleCohomology R A A (p + q - 1) where
  toFun z₂ := BimoduleCohomology.mk R A A (p + q - 1)
    ⟨koszulGerstenhaberBracket z₁.1 z₂.1,
      koszulGerstenhaberBracket_mem_cocycles hpq z₁.2 z₂.2⟩
  map_add' _ _ := by
    rw [← map_add]; congr 1; apply Subtype.ext; exact koszulGerstenhaberBracket_add_right _ _ _
  map_smul' _ _ := by
    rw [RingHom.id_apply, ← map_smul]; congr 1; apply Subtype.ext
    exact koszulGerstenhaberBracket_smul_right _ _ _

variable (R A) in
/-- Bilinear Koszul Gerstenhaber bracket
`HH^p(A, A) →ₗ[R] HH^q(A, A) →ₗ[R] HH^{p+q-1}(A, A)` for `1 ≤ p + q`. -/
def algebraHochschildKoszulBracket {p q : ℕ} (hpq : 1 ≤ p + q) :
    BimoduleCohomology R A A p →ₗ[R]
      BimoduleCohomology R A A q →ₗ[R] BimoduleCohomology R A A (p + q - 1) :=
  BimoduleCohomology.desc p
    { toFun := fun z₁ ↦ BimoduleCohomology.desc q (koszulBracketCocycle hpq z₁) fun z₂ hz₂ ↦
        (BimoduleCohomology.mk_eq_zero_iff R A A (p + q - 1) _).2
          (koszulBracket_mem_coboundaries_right hpq z₁ z₂ hz₂)
      map_add' := fun _ _ ↦ LinearMap.ext fun y ↦ by
        rcases BimoduleCohomology.mk_surjective R A A q y with ⟨z₂, rfl⟩
        simp only [LinearMap.add_apply, BimoduleCohomology.desc_mk, koszulBracketCocycle,
          LinearMap.coe_mk, AddHom.coe_mk, ← map_add]
        congr 1; apply Subtype.ext; exact koszulGerstenhaberBracket_add_left _ _ _
      map_smul' := fun _ _ ↦ LinearMap.ext fun y ↦ by
        rcases BimoduleCohomology.mk_surjective R A A q y with ⟨z₂, rfl⟩
        simp only [RingHom.id_apply, LinearMap.smul_apply, BimoduleCohomology.desc_mk,
          koszulBracketCocycle, LinearMap.coe_mk, AddHom.coe_mk, ← map_smul]
        congr 1; apply Subtype.ext; exact koszulGerstenhaberBracket_smul_left _ _ _ }
    (fun z₁ hz₁ ↦ LinearMap.ext fun y ↦ by
      rcases BimoduleCohomology.mk_surjective R A A q y with ⟨z₂, rfl⟩
      simp only [LinearMap.coe_mk, AddHom.coe_mk, BimoduleCohomology.desc_mk,
        koszulBracketCocycle, LinearMap.zero_apply, BimoduleCohomology.mk_eq_zero_iff]
      exact koszulBracket_mem_coboundaries_left hpq z₁ hz₁ z₂)

@[simp, grind =] theorem algebraHochschildKoszulBracket_mk {p q : ℕ} (hpq : 1 ≤ p + q)
    (z₁ : BimoduleCocycles R A A p) (z₂ : BimoduleCocycles R A A q) :
    algebraHochschildKoszulBracket R A hpq (BimoduleCohomology.mk R A A p z₁)
        (BimoduleCohomology.mk R A A q z₂) =
      BimoduleCohomology.mk R A A (p + q - 1)
        ⟨koszulGerstenhaberBracket z₁.1 z₂.1,
          koszulGerstenhaberBracket_mem_cocycles hpq z₁.2 z₂.2⟩ := by
  simp only [algebraHochschildKoszulBracket, BimoduleCohomology.desc_mk, LinearMap.coe_mk,
    AddHom.coe_mk, koszulBracketCocycle]

/-- Graded skew-symmetry of the cohomology Koszul Gerstenhaber bracket. -/
theorem algebraHochschildKoszulBracket_skew {p q : ℕ} (hpq : 1 ≤ p + q)
    (x : BimoduleCohomology R A A p) (y : BimoduleCohomology R A A q) :
    bimoduleCohomologyCast R A (by omega : q + p - 1 = p + q - 1)
        (algebraHochschildKoszulBracket R A (by omega) y x) =
      -((((p : ℤ) - 1) * ((q : ℤ) - 1)).negOnePow •
        algebraHochschildKoszulBracket R A hpq x y) := by
  rcases BimoduleCohomology.mk_surjective R A A p x with ⟨z₁, rfl⟩
  rcases BimoduleCohomology.mk_surjective R A A q y with ⟨z₂, rfl⟩
  rw [algebraHochschildKoszulBracket_mk, algebraHochschildKoszulBracket_mk,
    bimoduleCohomologyCast_mk, Units.smul_def, ← map_zsmul, ← map_neg]
  congr 1; apply Subtype.ext; exact koszulGerstenhaberBracket_skew z₁.1 z₂.1

/-- Graded Jacobi identity for the cohomology Koszul Gerstenhaber bracket. -/
theorem algebraHochschildKoszulBracket_jacobi {p q r : ℕ}
    (hpq : 1 ≤ p + q) (hqr : 1 ≤ q + r) (hpr : 1 ≤ p + r)
    (x : BimoduleCohomology R A A p) (y : BimoduleCohomology R A A q)
    (z : BimoduleCohomology R A A r) :
    bimoduleCohomologyCast R A (by omega : p + (q + r - 1) - 1 = p + q - 1 + r - 1)
        (algebraHochschildKoszulBracket R A (by omega) x
          (algebraHochschildKoszulBracket R A hqr y z)) =
      algebraHochschildKoszulBracket R A (by omega)
          (algebraHochschildKoszulBracket R A hpq x y) z +
        (((p : ℤ) - 1) * ((q : ℤ) - 1)).negOnePow •
          bimoduleCohomologyCast R A (by omega : q + (p + r - 1) - 1 = p + q - 1 + r - 1)
            (algebraHochschildKoszulBracket R A (by omega) y
              (algebraHochschildKoszulBracket R A hpr x z)) := by
  rcases BimoduleCohomology.mk_surjective R A A p x with ⟨z₁, rfl⟩
  rcases BimoduleCohomology.mk_surjective R A A q y with ⟨z₂, rfl⟩
  rcases BimoduleCohomology.mk_surjective R A A r z with ⟨z₃, rfl⟩
  simp only [algebraHochschildKoszulBracket_mk, bimoduleCohomologyCast_mk, Units.smul_def,
    ← map_zsmul, ← map_add]
  congr 1; apply Subtype.ext; exact koszulGerstenhaberBracket_jacobi hpq hqr hpr z₁.1 z₂.1 z₃.1

private theorem koszulBracket_zero_zero_jacobi {p : ℕ} (hp : 2 ≤ p)
    (x : BimoduleCohomology R A A p) (y z : BimoduleCohomology R A A 0) :
    algebraHochschildKoszulBracket R A (by omega)
        (algebraHochschildKoszulBracket R A (by omega) x y) z +
      (((p : ℤ) - 1) * (-1 : ℤ)).negOnePow •
        bimoduleCohomologyCast R A (by omega : 0 + (p + 0 - 1) - 1 = p + 0 - 1 + 0 - 1)
          (algebraHochschildKoszulBracket R A (by omega) y
            (algebraHochschildKoszulBracket R A (by omega) x z)) = 0 := by
  rcases BimoduleCohomology.mk_surjective R A A p x with ⟨z₁, rfl⟩
  rcases BimoduleCohomology.mk_surjective R A A 0 y with ⟨z₂, rfl⟩
  rcases BimoduleCohomology.mk_surjective R A A 0 z with ⟨z₃, rfl⟩
  simp only [algebraHochschildKoszulBracket_mk, bimoduleCohomologyCast_mk, Units.smul_def,
    ← map_zsmul, ← map_add]
  rw [BimoduleCohomology.mk_eq_zero_iff]
  have hzero : koszulGerstenhaberBracket (koszulGerstenhaberBracket z₁.1 z₂.1) z₃.1 +
      (((p : ℤ) - 1) * (-1 : ℤ)).negOnePow •
        algebraHochschildCast R A (by omega : 0 + (p + 0 - 1) - 1 = p + 0 - 1 + 0 - 1)
          (koszulGerstenhaberBracket z₂.1 (koszulGerstenhaberBracket z₁.1 z₃.1)) = 0 := by
    simp only [koszulGerstenhaberBracket_eq_circle_sub, hochschildCircle_zero_left, smul_zero,
      zero_sub, sub_zero, map_zero, Nat.cast_zero]
    simp only [hochschildCircle_units_smul_left, map_neg, algebraHochschildCast_units_smul,
      smul_neg, smul_smul, ← Int.negOnePow_add]
    have hs1 : ((((p + 0 - 1 : ℕ) : ℤ) - 1) * (-1 : ℤ) +
        ((p : ℤ) - 1) * (-1 : ℤ)).negOnePow = (-1 : ℤˣ) := by
      rw [← Int.negOnePow_one]
      have hp1 : ((p + 0 - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
      exact negOnePow_eq_of_even (-(p : ℤ) + 1) (by rw [hp1]; ring)
    have hs2 : (((p : ℤ) - 1) * (-1 : ℤ) + ((p : ℤ) - 1) * (-1 : ℤ)).negOnePow = 1 := by
      rw [← Int.negOnePow_zero]; exact negOnePow_eq_of_even (-((p : ℤ) - 1)) (by ring)
    rw [hs1, hs2]
    simp only [Units.neg_smul, one_smul, algebraHochschildCast_trans, algebraHochschildCast_refl]
    rw [← neg_add, hochschildCircle_zero_zero_anticomm z₁.1 z₂.1 z₃.1, neg_zero]
  have heq0 : (koszulGerstenhaberBracket (koszulGerstenhaberBracket z₁.1 z₂.1) z₃.1 +
      ((((p : ℤ) - 1) * (-1 : ℤ)).negOnePow : ℤ) •
        algebraHochschildCast R A (by omega : 0 + (p + 0 - 1) - 1 = p + 0 - 1 + 0 - 1)
          (koszulGerstenhaberBracket z₂.1 (koszulGerstenhaberBracket z₁.1 z₃.1))) = 0 := by
    simpa [Units.smul_def] using hzero
  simp only [Submodule.coe_add, AddSubgroupClass.coe_zsmul, heq0]
  exact zero_mem _

/-- **Graded right Leibniz rule for the cohomology Koszul Gerstenhaber bracket**:
`{x, y ⌣ z}_G = {x, y}_G ⌣ z + (-1)^((p-1)q) • y ⌣ {x, z}_G` whenever `1 ≤ p + q` and
`1 ≤ p + r`. -/
theorem algebraHochschildKoszulBracket_cup_right {p q r : ℕ}
    (hpq : 1 ≤ p + q) (hpr : 1 ≤ p + r)
    (x : BimoduleCohomology R A A p) (y : BimoduleCohomology R A A q)
    (z : BimoduleCohomology R A A r) :
    algebraHochschildKoszulBracket R A (by omega) x (algebraHochschildCup R A y z) =
      bimoduleCohomologyCast R A (by omega : p + q - 1 + r = p + (q + r) - 1)
          (algebraHochschildCup R A (algebraHochschildKoszulBracket R A hpq x y) z) +
        (((p : ℤ) - 1) * (q : ℤ)).negOnePow •
          bimoduleCohomologyCast R A (by omega : q + (p + r - 1) = p + (q + r) - 1)
            (algebraHochschildCup R A y (algebraHochschildKoszulBracket R A hpr x z)) := by
  rcases BimoduleCohomology.mk_surjective R A A p x with ⟨z₁, rfl⟩
  rcases BimoduleCohomology.mk_surjective R A A q y with ⟨z₂, rfl⟩
  rcases BimoduleCohomology.mk_surjective R A A r z with ⟨z₃, rfl⟩
  simp only [algebraHochschildCup_mk, algebraHochschildKoszulBracket_mk,
    bimoduleCohomologyCast_mk, Units.smul_def, ← map_zsmul, ← map_add]
  have hcup_smul_l : ∀ {a b : ℕ} (c : ℤˣ) (u : algebraHochschildCochains R A a)
      (v : algebraHochschildCochains R A b), hochschildCup (c • u) v = c • hochschildCup u v :=
    fun _ _ _ ↦ by
      simp only [Units.smul_def, ← hochschildCupLinear_apply, map_zsmul, LinearMap.smul_apply]
  have hcup_smul_r : ∀ {a b : ℕ} (c : ℤˣ) (u : algebraHochschildCochains R A a)
      (v : algebraHochschildCochains R A b), hochschildCup u (c • v) = c • hochschildCup u v :=
    fun _ _ _ ↦ by simp only [Units.smul_def, ← hochschildCupLinear_apply, map_zsmul]
  have hcup_sub_l : ∀ {a b : ℕ} (u₁ u₂ : algebraHochschildCochains R A a)
      (v : algebraHochschildCochains R A b),
      hochschildCup (u₁ - u₂) v = hochschildCup u₁ v - hochschildCup u₂ v :=
    fun _ _ _ ↦ by ext w; simp [sub_mul]
  have hcup_sub_r : ∀ {a b : ℕ} (u : algebraHochschildCochains R A a)
      (v₁ v₂ : algebraHochschildCochains R A b),
      hochschildCup u (v₁ - v₂) = hochschildCup u v₁ - hochschildCup u v₂ :=
    fun _ _ _ ↦ by ext w; simp [mul_sub]
  have hcup_cast_l : ∀ {a a' b : ℕ} (ha : a = a') (u : algebraHochschildCochains R A a)
      (v : algebraHochschildCochains R A b),
      hochschildCup (algebraHochschildCast R A ha u) v =
        algebraHochschildCast R A (by omega : a + b = a' + b) (hochschildCup u v) := by
    intro _ _ _ ha _ _; subst ha; simp
  have hcup_cast_r : ∀ {a b b' : ℕ} (hb : b = b') (u : algebraHochschildCochains R A a)
      (v : algebraHochschildCochains R A b),
      hochschildCup u (algebraHochschildCast R A hb v) =
        algebraHochschildCast R A (by omega : a + b = a + b') (hochschildCup u v) := by
    intro _ _ _ hb _ _; subst hb; simp
  have hR := congrArg (algebraHochschildCast R A (by omega : q + r + p - 1 = p + (q + r) - 1))
    (hochschildCup_circle_right (by omega : 1 ≤ q + p) (by omega : 1 ≤ r + p) z₁.1 z₂.1 z₃.1)
  simp only [map_add, algebraHochschildCast_units_smul, algebraHochschildCast_trans] at hR
  by_cases hp0 : p = 0
  · subst hp0; congr 1; apply Subtype.ext
    change koszulGerstenhaberBracket z₁.1 (hochschildCup z₂.1 z₃.1) = _
    rw [Submodule.coe_add, AddSubgroupClass.coe_zsmul]
    simp only [koszulGerstenhaberBracket_eq_circle_sub, hochschildCircle_zero_left, smul_zero,
      zero_sub, hR]
    have hcup_neg_l : ∀ {a b : ℕ} (u : algebraHochschildCochains R A a)
        (v : algebraHochschildCochains R A b), hochschildCup (-u) v = -hochschildCup u v :=
      fun u v ↦ by ext w; simp [neg_mul]
    have hcup_neg_r : ∀ {a b : ℕ} (u : algebraHochschildCochains R A a)
        (v : algebraHochschildCochains R A b), hochschildCup u (-v) = -hochschildCup u v :=
      fun u v ↦ by ext w; simp [mul_neg]
    simp only [hcup_neg_l, hcup_neg_r, hcup_cast_l, hcup_cast_r, map_neg,
      algebraHochschildCast_trans, ← Units.smul_def, smul_neg]
    rw [show (((0 : ℕ) : ℤ) - 1) * (q : ℤ) = (q : ℤ) * (((0 : ℕ) : ℤ) - 1) by ring]; abel
  · by_cases hp1 : p = 1
    · subst hp1; congr 1; apply Subtype.ext
      change koszulGerstenhaberBracket z₁.1 (hochschildCup z₂.1 z₃.1) = _
      rw [Submodule.coe_add]
      have hder : hochschildCircle z₁.1 (hochschildCup z₂.1 z₃.1) =
          algebraHochschildCast R A (by omega : 1 + q - 1 + r = 1 + (q + r) - 1)
            (hochschildCup (hochschildCircle z₁.1 z₂.1) z₃.1) +
          algebraHochschildCast R A (by omega : q + (1 + r - 1) = 1 + (q + r) - 1)
            (hochschildCup z₂.1 (hochschildCircle z₁.1 z₃.1)) := by
        have hleib :=
          derivationLieAlgebra.leibniz (cocycleOneToDerivation R A z₁)
        ext a
        simp only [hochschildCircle_def, Fin.sum_univ_one, Fin.val_zero, Nat.cast_zero, zero_mul,
          Int.negOnePow_zero, one_smul, add_apply, algebraHochschildCast_apply,
          hochschildBraceAt_apply, hochschildCup_apply]
        have h1 : ∀ {m : ℕ} (v : A) (b : Fin (1 + m - 1) → A),
            z₁.1 (hochschildBraceTuple (0 : Fin 1) v b) =
            ((cocycleOneToDerivation R A z₁ : derivationLieAlgebra R A) :
              Module.End R A) v := fun v b ↦ by
          rw [cocycleOneToDerivation_apply]
          exact congrArg z₁.1 (funext fun i ↦ by
            fin_cases i; exact hochschildBraceTuple_apply_of_eq 0 0 rfl v b)
        rw [h1, h1, h1, hleib]
        refine congrArg₂ (· + ·)
          (congrArg₂ (· * ·) (congrArg _ (congrArg z₂.1 (funext fun _ ↦ by
            simp only [hochschildBraceSlice_apply]; exact congrArg a (Fin.ext (by simp)))))
            (congrArg z₃.1 (funext fun _ ↦ by
              simp only [hochschildBraceSlice_apply]
              exact congrArg a (Fin.ext (by simp)))))
          (congrArg₂ (· * ·) (congrArg z₂.1 (funext fun _ ↦ by
            simp only [hochschildBraceSlice_apply]
            exact congrArg a (Fin.ext (by simp))))
            (congrArg _ (congrArg z₃.1 (funext fun _ ↦ by
              simp only [hochschildBraceSlice_apply]; exact congrArg a (Fin.ext (by simp))))))
      simp only [koszulGerstenhaberBracket_eq_circle_sub, Nat.cast_one, sub_self, zero_mul,
        Int.negOnePow_zero, one_smul, hcup_sub_l, hcup_sub_r, hcup_cast_l, hcup_cast_r,
        map_sub, algebraHochschildCast_trans, ← Units.smul_def]
      rw [hder, hR]; simp only [Nat.cast_one, sub_self, mul_zero, Int.negOnePow_zero, one_smul]
      abel
    · have hp2 : 2 ≤ p := by omega
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p + (q + r) - 1 ≠ 0)
      rw [← sub_eq_zero, ← map_sub, BimoduleCohomology.mk_eq_zero_iff]
      have h2b := algebraHochschildCoboundary_hochschildTwoBrace hp2 z₁.1 z₂.1 z₃.1
      have hz1' : algebraHochschildCoboundary R A p z₁.1 = 0 := by
        rw [algebraHochschildCoboundary_def]; exact mem_bimoduleCocycles_iff.1 z₁.2
      have hz2' : algebraHochschildCoboundary R A q z₂.1 = 0 := by
        rw [algebraHochschildCoboundary_def]; exact mem_bimoduleCocycles_iff.1 z₂.2
      have hz3' : algebraHochschildCoboundary R A r z₃.1 = 0 := by
        rw [algebraHochschildCoboundary_def]; exact mem_bimoduleCocycles_iff.1 z₃.2
      rw [hz1', hz2', hz3', zero_hochschildTwoBrace, hochschildTwoBrace_zero_mid,
        hochschildTwoBrace_zero_right, map_zero, map_zero, map_zero, smul_zero, smul_zero,
        sub_zero, sub_zero, sub_zero] at h2b
      let α : ℤˣ := (((p : ℤ) - 1) * ((q : ℤ) + (r : ℤ) - 1) + ((q : ℤ) + 1) * (r : ℤ)).negOnePow
      have hdefect : koszulGerstenhaberBracket z₁.1 (hochschildCup z₂.1 z₃.1) -
          (algebraHochschildCast R A (by omega : p + q - 1 + r = p + (q + r) - 1)
              (hochschildCup (koszulGerstenhaberBracket z₁.1 z₂.1) z₃.1) +
            (((p : ℤ) - 1) * (q : ℤ)).negOnePow •
              algebraHochschildCast R A (by omega : q + (p + r - 1) = p + (q + r) - 1)
                (hochschildCup z₂.1 (koszulGerstenhaberBracket z₁.1 z₃.1))) =
          α • algebraHochschildCast R A (by omega : p + q - 1 + r - 1 + 1 = p + (q + r) - 1)
            (algebraHochschildCoboundary R A (p + q - 1 + r - 1)
              (hochschildTwoBrace z₁.1 z₂.1 z₃.1)) := by
        have h2b' := congrArg (α • ·)
          (congrArg (algebraHochschildCast R A (by omega : p + q + r - 1 = p + (q + r) - 1)) h2b)
        simp only [algebraHochschildCast_units_smul, map_sub, algebraHochschildCast_trans,
          algebraHochschildCast_refl, smul_sub, smul_smul, ← Int.negOnePow_add] at h2b'
        rw [h2b']
        simp only [koszulGerstenhaberBracket_eq_circle_sub, hcup_sub_l, hcup_sub_r, hcup_smul_l,
          hcup_smul_r, hcup_cast_l, hcup_cast_r, map_sub, algebraHochschildCast_units_smul,
          algebraHochschildCast_trans, smul_sub, smul_smul, ← Int.negOnePow_add, hR]
        dsimp only [α]
        simp only [← Int.negOnePow_add]
        have hs1 : (((p : ℤ) - 1) * ((q : ℤ) + (r : ℤ) - 1) + ((q : ℤ) + 1) * (r : ℤ) +
            ((q : ℤ) + 1) * (r : ℤ)).negOnePow =
            (((p : ℤ) - 1) * (((q + r : ℕ) : ℤ) - 1)).negOnePow :=
          negOnePow_eq_of_even (((q : ℤ) + 1) * (r : ℤ)) (by push_cast; ring)
        have hs2 : (((p : ℤ) - 1) * ((q : ℤ) + (r : ℤ) - 1) + ((q : ℤ) + 1) * (r : ℤ) +
            (((q : ℤ) + 1) * (r : ℤ) + ((p : ℤ) - 1) * (r : ℤ))).negOnePow =
            (((p : ℤ) - 1) * ((q : ℤ) - 1)).negOnePow :=
          negOnePow_eq_of_even (((q : ℤ) + 1) * (r : ℤ) + ((p : ℤ) - 1) * (r : ℤ)) (by ring)
        have hs3 : (((p : ℤ) - 1) * ((q : ℤ) + (r : ℤ) - 1) + ((q : ℤ) + 1) * (r : ℤ) +
            ((q : ℤ) + 1) * (r : ℤ)).negOnePow =
            (((p : ℤ) - 1) * (q : ℤ) + ((p : ℤ) - 1) * ((r : ℤ) - 1)).negOnePow :=
          negOnePow_eq_of_even (((q : ℤ) + 1) * (r : ℤ)) (by ring)
        have hs4 : (((p : ℤ) - 1) * (q : ℤ)).negOnePow = ((q : ℤ) * ((p : ℤ) - 1)).negOnePow := by
          rw [mul_comm]
        rw [← hs2, ← hs3, hs1, hs4]; abel
      have hd : algebraHochschildCast R A hn
          (koszulGerstenhaberBracket z₁.1 (hochschildCup z₂.1 z₃.1) -
            (algebraHochschildCast R A (by omega : p + q - 1 + r = p + (q + r) - 1)
                (hochschildCup (koszulGerstenhaberBracket z₁.1 z₂.1) z₃.1) +
              (((p : ℤ) - 1) * (q : ℤ)).negOnePow •
                algebraHochschildCast R A (by omega : q + (p + r - 1) = p + (q + r) - 1)
                  (hochschildCup z₂.1 (koszulGerstenhaberBracket z₁.1 z₃.1)))) =
          algebraHochschildCoboundary R A n
            (α • algebraHochschildCast R A (by omega : p + q - 1 + r - 1 = n)
              (hochschildTwoBrace z₁.1 z₂.1 z₃.1)) := by
        rw [hdefect, algebraHochschildCast_units_smul, algebraHochschildCast_trans,
          LinearMap.map_smul_of_tower,
          ← algebraHochschildCast_coboundary R A (by omega : p + q - 1 + r - 1 = n)]
      have hmem : algebraHochschildCast R A hn
          (koszulGerstenhaberBracket z₁.1 (hochschildCup z₂.1 z₃.1) -
            (algebraHochschildCast R A (by omega : p + q - 1 + r = p + (q + r) - 1)
                (hochschildCup (koszulGerstenhaberBracket z₁.1 z₂.1) z₃.1) +
              (((p : ℤ) - 1) * (q : ℤ)).negOnePow •
                algebraHochschildCast R A (by omega : q + (p + r - 1) = p + (q + r) - 1)
                  (hochschildCup z₂.1 (koszulGerstenhaberBracket z₁.1 z₃.1)))) ∈
          BimoduleCoboundaries R A A (n + 1) :=
        mem_bimoduleCoboundaries_succ_iff.2
          ⟨α • algebraHochschildCast R A (by omega : p + q - 1 + r - 1 = n)
            (hochschildTwoBrace z₁.1 z₂.1 z₃.1),
            by rw [← algebraHochschildCoboundary_def]; exact hd.symm⟩
      have hback := algebraHochschildCast_mem_bimoduleCoboundaries R A hn.symm hmem
      simpa [algebraHochschildCast_trans, algebraHochschildCast_refl, Units.smul_def] using hback

private theorem koszulBracket_zero_cup_zero_right {r : ℕ} (hr : 1 ≤ r)
    (x y : BimoduleCohomology R A A 0) (z : BimoduleCohomology R A A r) :
    algebraHochschildKoszulBracket R A (by omega) x (algebraHochschildCup R A y z) =
      bimoduleCohomologyCast R A (by omega : 0 + (0 + r - 1) = 0 + (0 + r) - 1)
        (algebraHochschildCup R A y (algebraHochschildKoszulBracket R A (by omega) x z)) := by
  rcases BimoduleCohomology.mk_surjective R A A 0 x with ⟨z₁, rfl⟩
  rcases BimoduleCohomology.mk_surjective R A A 0 y with ⟨z₂, rfl⟩
  rcases BimoduleCohomology.mk_surjective R A A r z with ⟨z₃, rfl⟩
  simp only [algebraHochschildCup_mk, algebraHochschildKoszulBracket_mk, bimoduleCohomologyCast_mk]
  congr 1; apply Subtype.ext
  change koszulGerstenhaberBracket z₁.1 (hochschildCup z₂.1 z₃.1) = _
  simp only [koszulGerstenhaberBracket_eq_circle_sub, hochschildCircle_zero_left, smul_zero,
    zero_sub]
  ext a
  simp only [neg_apply, algebraHochschildCast_apply, hochschildCup_apply,
    hochschildCircle_def, sum_apply, smul_apply, hochschildBraceAt_apply, Finset.mul_sum, mul_neg]
  rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
  let e : Fin (0 + r) ≃ Fin r := finCongr (Nat.zero_add r)
  rw [← Equiv.sum_comp e.symm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_smul_comm, show ((e.symm j : ℕ) : ℤ) = (j : ℤ) by simp [e]]; congr 2
  refine congrArg₂ (· * ·) (congrArg z₂.1 (Subsingleton.elim _ _))
    (congrArg z₃.1 (funext fun k ↦ ?_))
  rcases lt_trichotomy k j with hlt | rfl | hgt
  · rw [hochschildBraceTuple_apply_of_lt (e.symm j) (Fin.natAdd 0 k) (by simpa [e] using hlt),
      hochschildBraceTuple_apply_of_lt j k hlt]; exact congrArg a (Fin.ext (by simp))
  · rw [hochschildBraceTuple_apply_of_eq (e.symm k) (Fin.natAdd 0 k) (by simp [e]),
      hochschildBraceTuple_apply_of_eq k k rfl]
    exact congrArg z₁.1 (Subsingleton.elim _ _)
  · rw [hochschildBraceTuple_apply_of_gt (e.symm j) (Fin.natAdd 0 k) (by simpa [e] using hgt),
      hochschildBraceTuple_apply_of_gt j k hgt]; exact congrArg a (Fin.ext (by simp))

private theorem koszulBracket_zero_cup_right_zero {q : ℕ} (hq : 1 ≤ q)
    (x z : BimoduleCohomology R A A 0) (y : BimoduleCohomology R A A q) :
    algebraHochschildKoszulBracket R A (by omega) x (algebraHochschildCup R A y z) =
      bimoduleCohomologyCast R A (by omega : 0 + q - 1 + 0 = 0 + (q + 0) - 1)
        (algebraHochschildCup R A (algebraHochschildKoszulBracket R A (by omega) x y) z) := by
  rcases BimoduleCohomology.mk_surjective R A A 0 x with ⟨z₁, rfl⟩
  rcases BimoduleCohomology.mk_surjective R A A q y with ⟨z₂, rfl⟩
  rcases BimoduleCohomology.mk_surjective R A A 0 z with ⟨z₃, rfl⟩
  simp only [algebraHochschildCup_mk, algebraHochschildKoszulBracket_mk, bimoduleCohomologyCast_mk]
  congr 1; apply Subtype.ext
  change koszulGerstenhaberBracket z₁.1 (hochschildCup z₂.1 z₃.1) = _
  simp only [koszulGerstenhaberBracket_eq_circle_sub, hochschildCircle_zero_left, smul_zero,
    zero_sub]
  ext a
  simp only [algebraHochschildCast_apply, hochschildCup_apply, neg_apply, hochschildCircle_def,
    sum_apply, smul_apply, hochschildBraceAt_apply, Finset.sum_mul, neg_mul]
  rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
  let e : Fin (q + 0) ≃ Fin q := finCongr (Nat.add_zero q)
  rw [← Equiv.sum_comp e.symm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_mul_assoc, show ((e.symm i : ℕ) : ℤ) = (i : ℤ) by simp [e]]; congr 2
  refine congrArg₂ (· * ·) (congrArg z₂.1 (funext fun k ↦ ?_))
    (congrArg z₃.1 (Subsingleton.elim _ _))
  rcases lt_trichotomy k i with hlt | rfl | hgt
  · rw [hochschildBraceTuple_apply_of_lt (e.symm i) (Fin.castAdd 0 k) (by simpa [e] using hlt),
      hochschildBraceTuple_apply_of_lt i k hlt]; exact congrArg a (Fin.ext (by simp))
  · rw [hochschildBraceTuple_apply_of_eq (e.symm k) (Fin.castAdd 0 k) (by simp [e]),
      hochschildBraceTuple_apply_of_eq k k rfl]
    exact congrArg z₁.1 (Subsingleton.elim _ _)
  · rw [hochschildBraceTuple_apply_of_gt (e.symm i) (Fin.castAdd 0 k) (by simpa [e] using hgt),
      hochschildBraceTuple_apply_of_gt i k hgt]; exact congrArg a (Fin.ext (by simp))

/-- Action of a derivation `D ∈ Der_R(A, A)` on a central element `c ∈ Z(A)` via the
Koszul Gerstenhaber bracket `HH^1 × HH^0 → HH^0`: `{[D], [c]}_G = [D(c)]`. -/
theorem algebraHochschildKoszulBracket_derivation_center (D : derivationLieAlgebra R A)
    (c : Subalgebra.center R A) :
    ((BimoduleCohomology.zeroEquiv R A
        (algebraHochschildKoszulBracket R A (by decide : 1 ≤ 1 + 0)
          (BimoduleCohomology.mk R A A 1 (derivationCocyclesEquiv R A D))
          ((BimoduleCohomology.zeroEquiv R A).symm c)) :
      Subalgebra.center R A) : A) = (D : Module.End R A) c.1 := by
  have hc' : (BimoduleCohomology.zeroEquiv R A).symm c =
      BimoduleCohomology.mk R A A 0
        ⟨(algebraHochschildCochainsZeroEquiv R A).symm c.1,
          algebraHochschildCochainsZeroEquiv_symm_mem_cocycles R A c⟩ := by
    apply (BimoduleCohomology.zeroEquiv R A).injective
    rw [LinearEquiv.apply_symm_apply]
    apply Subtype.ext
    rw [BimoduleCohomology.zeroEquiv_mk, Subsingleton.elim (0 : Fin 0 → A) Fin.elim0,
      algebraHochschildCochainsZeroEquiv_symm_apply]
  rw [hc', algebraHochschildKoszulBracket_mk, BimoduleCohomology.zeroEquiv_mk]
  have hval0 : (⟨koszulGerstenhaberBracket (derivationCocyclesEquiv R A D).1
      ((algebraHochschildCochainsZeroEquiv R A).symm c.1),
      koszulGerstenhaberBracket_mem_cocycles (by decide : 1 ≤ 1 + 0)
        (derivationCocyclesEquiv R A D).2
        (algebraHochschildCochainsZeroEquiv_symm_mem_cocycles R A c)⟩ :
      BimoduleCocycles R A A (1 + 0 - 1)).1 (0 : Fin 0 → A) =
      (koszulGerstenhaberBracket (derivationCocyclesEquiv R A D).1
        ((algebraHochschildCochainsZeroEquiv R A).symm c.1))
        (Fin.elim0 : Fin (1 + 0 - 1) → A) :=
    congrArg _ (Subsingleton.elim (0 : Fin 0 → A) Fin.elim0)
  rw [hval0, koszulGerstenhaberBracket_one_left, hochschildGerstenhaberBracket_def,
    hochschildCircle_zero_left, map_zero, smul_zero, sub_zero, hochschildCircle_def]
  simp only [Fin.sum_univ_one, Fin.val_zero, Nat.cast_zero, zero_mul, Int.negOnePow_zero, one_smul,
    hochschildBraceAt_apply, algebraHochschildCochainsZeroEquiv_symm_apply]
  have h1 : (derivationCocyclesEquiv R A D).1
      (hochschildBraceTuple (p := 1) (q := 0) (0 : Fin 1) c.1 Fin.elim0) =
      (derivationCocyclesEquiv R A D).val (fun _ ↦ c.1) := by
    congr 1; ext i; fin_cases i
    exact hochschildBraceTuple_apply_of_eq (p := 1) (q := 0) 0 0 rfl c.1 Fin.elim0
  rw [h1, derivationCocyclesEquiv_apply_val]

/-! ### 2. Graded Gerstenhaber algebra structure on `HH^*(A, A)` -/

variable (R A) in
/-- `ℤ`-indexed family of algebra Hochschild cohomology modules (concentrated in degrees `≥ 0`). -/
abbrev intAlgebraHochschildCohomology (n : ℤ) : Type v :=
  Int.casesOn n (fun p ↦ BimoduleCohomology R A A p) (fun _ ↦ PUnit.{v + 1})

instance instAddCommGroupIntAlgebraHochschildCohomology (n : ℤ) :
    AddCommGroup (intAlgebraHochschildCohomology R A n) :=
  Int.casesOn n (fun p ↦ inferInstanceAs (AddCommGroup (BimoduleCohomology R A A p)))
    (fun _ ↦ inferInstanceAs (AddCommGroup PUnit.{v + 1}))

instance instModuleIntAlgebraHochschildCohomology (n : ℤ) :
    Module R (intAlgebraHochschildCohomology R A n) :=
  Int.casesOn n (fun p ↦ inferInstanceAs (Module R (BimoduleCohomology R A A p)))
    (fun _ ↦ inferInstanceAs (Module R PUnit.{v + 1}))

private theorem gradedMonoid_mk_cast {m n : ℕ} (h : m = n)
    (x : BimoduleCohomology R A A m) :
    GradedMonoid.mk (A := intAlgebraHochschildCohomology R A) (Int.ofNat n)
      (bimoduleCohomologyCast R A h x) = GradedMonoid.mk (Int.ofNat m) x := by
  subst h; simp

private theorem gradedMonoid_mk_zero {i j : ℤ} (h : i = j) :
    GradedMonoid.mk (A := intAlgebraHochschildCohomology R A) i 0 = GradedMonoid.mk j 0 := by
  subst h; rfl

private theorem gmk_negSucc_eq {i j : ℤ} (h : i = j)
    {x : intAlgebraHochschildCohomology R A i} {y : intAlgebraHochschildCohomology R A j}
    (hk : ∃ k : ℕ, j = Int.negSucc k) :
    GradedMonoid.mk (A := intAlgebraHochschildCohomology R A) i x = GradedMonoid.mk j y := by
  subst h; rcases hk with ⟨k, rfl⟩
  exact congrArg (GradedMonoid.mk _) (Subsingleton.elim (α := PUnit.{v + 1}) x y)

/-- Graded unit `1 ∈ HH^0(A, A)` for `intAlgebraHochschildCohomology R A`. -/
instance instGOneIntAlgebraHochschildCohomology :
    GradedMonoid.GOne (intAlgebraHochschildCohomology R A) where
  one := algebraHochschildCupUnit R A

/-- Graded cup multiplication on `intAlgebraHochschildCohomology R A`. -/
instance instGMulIntAlgebraHochschildCohomology :
    GradedMonoid.GMul (intAlgebraHochschildCohomology R A) where
  mul {i j} x y := match i, j, x, y with
    | Int.ofNat _, Int.ofNat _, x, y => algebraHochschildCup R A x y
    | Int.ofNat _, Int.negSucc _, _, _ => 0
    | Int.negSucc _, _, _, _ => 0

private theorem gmul_zero_l {i j : ℤ} (y : intAlgebraHochschildCohomology R A j) :
    GradedMonoid.GMul.mul (0 : intAlgebraHochschildCohomology R A i) y = 0 := by
  cases i <;> cases j <;> simp [GradedMonoid.GMul.mul]

private theorem gmul_zero_r {i j : ℤ} (x : intAlgebraHochschildCohomology R A i) :
    GradedMonoid.GMul.mul x (0 : intAlgebraHochschildCohomology R A j) = 0 := by
  cases i <;> cases j <;> simp [GradedMonoid.GMul.mul]

/-- `GradedMonoid.GMonoid` instance on `intAlgebraHochschildCohomology R A`. -/
instance instGMonoidIntAlgebraHochschildCohomology :
    GradedMonoid.GMonoid (intAlgebraHochschildCohomology R A) :=
  { instGOneIntAlgebraHochschildCohomology (R := R) (A := A),
    instGMulIntAlgebraHochschildCohomology (R := R) (A := A) with
    one_mul := fun ⟨i, x⟩ ↦ by
      cases i with
      | ofNat p =>
        change GradedMonoid.mk (Int.ofNat (0 + p))
          (algebraHochschildCup R A (algebraHochschildCupUnit R A) x) =
          GradedMonoid.mk (Int.ofNat p) x
        rw [← gradedMonoid_mk_cast (Nat.zero_add p), algebraHochschildCup_one_left]
      | negSucc k => exact gmk_negSucc_eq (zero_add _) ⟨k, rfl⟩
    mul_one := fun ⟨i, x⟩ ↦ by
      cases i with
      | ofNat p =>
        change GradedMonoid.mk (Int.ofNat (p + 0))
          (algebraHochschildCup R A x (algebraHochschildCupUnit R A)) =
          GradedMonoid.mk (Int.ofNat p) x
        rw [← gradedMonoid_mk_cast (Nat.add_zero p), algebraHochschildCup_one_right]
      | negSucc k => exact gmk_negSucc_eq (add_zero _) ⟨k, rfl⟩
    mul_assoc := fun ⟨i, x⟩ ⟨j, y⟩ ⟨k, z⟩ ↦ by
      cases i with
      | negSucc a =>
        change GradedMonoid.mk ((Int.negSucc a + j) + k)
          (GradedMonoid.GMul.mul (0 : intAlgebraHochschildCohomology R A _) z) =
          GradedMonoid.mk (Int.negSucc a + (j + k)) 0
        rw [gmul_zero_l]; exact gradedMonoid_mk_zero (add_assoc _ _ _)
      | ofNat p =>
        cases j with
        | negSucc b =>
          change GradedMonoid.mk ((Int.ofNat p + Int.negSucc b) + k)
            (GradedMonoid.GMul.mul (0 : intAlgebraHochschildCohomology R A _) z) =
            GradedMonoid.mk (Int.ofNat p + (Int.negSucc b + k))
              (GradedMonoid.GMul.mul x (0 : intAlgebraHochschildCohomology R A _))
          rw [gmul_zero_l, gmul_zero_r]; exact gradedMonoid_mk_zero (add_assoc _ _ _)
        | ofNat q =>
          cases k with
          | negSucc c =>
            change GradedMonoid.mk ((Int.ofNat p + Int.ofNat q) + Int.negSucc c) 0 =
              GradedMonoid.mk (Int.ofNat p + (Int.ofNat q + Int.negSucc c))
                (GradedMonoid.GMul.mul x (0 : intAlgebraHochschildCohomology R A _))
            rw [gmul_zero_r]; exact gradedMonoid_mk_zero (add_assoc _ _ _)
          | ofNat r =>
            change GradedMonoid.mk (A := intAlgebraHochschildCohomology R A) (Int.ofNat (p + q + r))
              (algebraHochschildCup R A (algebraHochschildCup R A x y) z) =
              GradedMonoid.mk (A := intAlgebraHochschildCohomology R A) (Int.ofNat (p + (q + r)))
                (algebraHochschildCup R A x (algebraHochschildCup R A y z))
            rw [algebraHochschildCup_assoc, gradedMonoid_mk_cast] }

/-- `DirectSum.GRing` instance on `intAlgebraHochschildCohomology R A`. -/
instance instGRingIntAlgebraHochschildCohomology :
    DirectSum.GRing (intAlgebraHochschildCohomology R A) :=
  { instGMonoidIntAlgebraHochschildCohomology (R := R) (A := A) with
    mul_zero := fun {i j} x ↦ by cases i <;> cases j <;> simp [GradedMonoid.GMul.mul]
    zero_mul := fun {i j} y ↦ by cases i <;> cases j <;> simp [GradedMonoid.GMul.mul]
    mul_add := fun {i j} x y z ↦ by cases i <;> cases j <;> simp [GradedMonoid.GMul.mul]
    add_mul := fun {i j} x y z ↦ by cases i <;> cases j <;> simp [GradedMonoid.GMul.mul]
    natCast := fun n ↦ n • algebraHochschildCupUnit R A
    natCast_zero := zero_smul _ _
    natCast_succ := fun n ↦ succ_nsmul _ n
    intCast := fun n ↦ n • algebraHochschildCupUnit R A
    intCast_ofNat := fun n ↦ natCast_zsmul _ n
    intCast_negSucc_ofNat := fun n ↦ negSucc_zsmul _ n }

/-- `DirectSum.GAlgebra` instance on `intAlgebraHochschildCohomology R A`. -/
instance instGAlgebraIntAlgebraHochschildCohomology :
    DirectSum.GAlgebra R (intAlgebraHochschildCohomology R A) where
  toFun := (LinearMap.toSpanSingleton R _ (algebraHochschildCupUnit R A)).toAddMonoidHom
  map_one := one_smul R (algebraHochschildCupUnit R A)
  map_mul r s := by
    change GradedMonoid.mk (A := intAlgebraHochschildCohomology R A) (Int.ofNat 0)
        ((r * s) • algebraHochschildCupUnit R A) =
      GradedMonoid.mk (A := intAlgebraHochschildCohomology R A) (Int.ofNat (0 + 0))
        (algebraHochschildCup R A
          (r • algebraHochschildCupUnit R A)
          (s • algebraHochschildCupUnit R A))
    simp only [map_smul, LinearMap.smul_apply, smul_smul]
    have h1 := algebraHochschildCup_one_left (algebraHochschildCupUnit R A)
    simp only [bimoduleCohomologyCast_refl] at h1
    rw [h1, mul_comm s r]
  commutes r x := by
    rcases x with ⟨i, x⟩
    cases i with
    | ofNat p =>
      change GradedMonoid.mk (A := intAlgebraHochschildCohomology R A) (Int.ofNat (0 + p))
          (algebraHochschildCup R A (r • algebraHochschildCupUnit R A) x) =
        GradedMonoid.mk (A := intAlgebraHochschildCohomology R A) (Int.ofNat (p + 0))
          (algebraHochschildCup R A x (r • algebraHochschildCupUnit R A))
      simp only [map_smul, LinearMap.smul_apply]
      rw [← gradedMonoid_mk_cast (Nat.zero_add p), ← gradedMonoid_mk_cast (Nat.add_zero p),
        map_smul, map_smul, algebraHochschildCup_one_left,
        algebraHochschildCup_one_right]
    | negSucc k => exact gmk_negSucc_eq (add_comm _ _) ⟨k, add_zero _⟩
  smul_def r x := by
    rcases x with ⟨i, x⟩
    cases i with
    | ofNat p =>
      change GradedMonoid.mk (A := intAlgebraHochschildCohomology R A) (Int.ofNat p) (r • x) =
        GradedMonoid.mk (A := intAlgebraHochschildCohomology R A) (Int.ofNat (0 + p))
          (algebraHochschildCup R A (r • algebraHochschildCupUnit R A) x)
      simp only [map_smul, LinearMap.smul_apply]
      rw [← gradedMonoid_mk_cast (Nat.zero_add p), map_smul,
        algebraHochschildCup_one_left]
    | negSucc k => exact gmk_negSucc_eq (zero_add _).symm ⟨k, zero_add _⟩

variable (R A) in
/-- Total `ℤ`-graded Hochschild cohomology algebra `HH^*(A, A) = ⨁_{n : ℤ} HH^n(A, A)`. -/
abbrev gradedHochschildCohomology : Type v := ⨁ n : ℤ, intAlgebraHochschildCohomology R A n

variable (R A) in
/-- The `ℤ`-grading of `gradedHochschildCohomology R A` by degree-`n` cohomology summands. -/
abbrev gradedHochschildCohomologyGrading (n : ℤ) :
    Submodule R (gradedHochschildCohomology R A) :=
  DirectSum.summand R (intAlgebraHochschildCohomology R A) n

/-- `SetLike.GradedMonoid` instance for `gradedHochschildCohomologyGrading R A`. -/
instance instGradedMonoidGradedHochschildCohomology :
    SetLike.GradedMonoid (gradedHochschildCohomologyGrading R A) where
  one_mem := DirectSum.lof_mem_summand (R := R) (M := intAlgebraHochschildCohomology R A) 0
    (algebraHochschildCupUnit R A)
  mul_mem := by
    rintro i j _ _ hi hj
    rcases DirectSum.mem_summand.1 hi with ⟨x, rfl⟩
    rcases DirectSum.mem_summand.1 hj with ⟨y, rfl⟩
    rw [DirectSum.of_mul_of, ← DirectSum.lof_eq_of (R := R)]
    exact DirectSum.lof_mem_summand (i + j) _

/-- `GradedAlgebra` instance on `gradedHochschildCohomology R A`. -/
instance instGradedAlgebraGradedHochschildCohomology :
    GradedAlgebra (gradedHochschildCohomologyGrading R A) :=
  DirectSum.IsInternal.gradedAlgebra (M := gradedHochschildCohomologyGrading R A)
    DirectSum.isInternal_summand

private theorem lof_cast_eq {m n : ℕ} (h : m = n) (x : BimoduleCohomology R A A m) :
    DirectSum.lof R ℤ (intAlgebraHochschildCohomology R A) (Int.ofNat n)
        (bimoduleCohomologyCast R A h x) =
      DirectSum.lof R ℤ (intAlgebraHochschildCohomology R A) (Int.ofNat m) x := by
  subst h; simp

private theorem lof_mul_lof_ofNat {p q : ℕ}
    (x : intAlgebraHochschildCohomology R A (Int.ofNat p))
    (y : intAlgebraHochschildCohomology R A (Int.ofNat q)) :
    DirectSum.lof R ℤ (intAlgebraHochschildCohomology R A) (Int.ofNat p) x *
        DirectSum.lof R ℤ (intAlgebraHochschildCohomology R A) (Int.ofNat q) y =
      DirectSum.lof R ℤ (intAlgebraHochschildCohomology R A) (Int.ofNat (p + q))
        (algebraHochschildCup R A x y) := by
  rw [DirectSum.lof_eq_of, DirectSum.lof_eq_of, DirectSum.of_mul_of,
    ← DirectSum.lof_eq_of (R := R)]
  rfl

private theorem lof_mul_lof_neg_left {k : ℕ} {j : ℤ}
    (x : intAlgebraHochschildCohomology R A (Int.negSucc k))
    (y : intAlgebraHochschildCohomology R A j) :
    DirectSum.lof R ℤ (intAlgebraHochschildCohomology R A) (Int.negSucc k) x *
        DirectSum.lof R ℤ (intAlgebraHochschildCohomology R A) j y = 0 := by
  rw [DirectSum.lof_eq_of, DirectSum.lof_eq_of, DirectSum.of_mul_of]
  have h : GradedMonoid.GMul.mul x y = 0 := by cases j <;> rfl
  rw [h, map_zero]

private theorem lof_mul_lof_neg_right {i : ℤ} {k : ℕ}
    (x : intAlgebraHochschildCohomology R A i)
    (y : intAlgebraHochschildCohomology R A (Int.negSucc k)) :
    DirectSum.lof R ℤ (intAlgebraHochschildCohomology R A) i x *
        DirectSum.lof R ℤ (intAlgebraHochschildCohomology R A) (Int.negSucc k) y = 0 := by
  rw [DirectSum.lof_eq_of, DirectSum.lof_eq_of, DirectSum.of_mul_of]
  have h : GradedMonoid.GMul.mul x y = 0 := by cases i <;> rfl
  rw [h, map_zero]

/-- **Koszul graded commutativity of `HH^*(A, A)`**: `gradedHochschildCohomology R A` is a
Koszul graded-commutative `R`-algebra. -/
instance instIsGradedCommutativeGradedHochschildCohomology :
    IsGradedCommutative (gradedHochschildCohomologyGrading R A) where
  mul_comm_koszul := by
    intro p q a b ha hb
    rcases DirectSum.mem_summand.1 ha with ⟨x, rfl⟩
    rcases DirectSum.mem_summand.1 hb with ⟨y, rfl⟩
    simp only [← DirectSum.lof_eq_of (R := R)]
    cases p with
    | negSucc i => rw [lof_mul_lof_neg_left, lof_mul_lof_neg_right, smul_zero]
    | ofNat p =>
      cases q with
      | negSucc j => rw [lof_mul_lof_neg_right, lof_mul_lof_neg_left, smul_zero]
      | ofNat q =>
        rw [lof_mul_lof_ofNat, lof_mul_lof_ofNat, algebraHochschildCup_comm_koszul x y,
          Units.smul_def, map_zsmul, lof_cast_eq, ← Units.smul_def]; rfl

private def intCohomologyBracket (i j : ℤ) :
    intAlgebraHochschildCohomology R A i →ₗ[R]
      intAlgebraHochschildCohomology R A j →ₗ[R] gradedHochschildCohomology R A :=
  match i, j with
  | Int.ofNat p, Int.ofNat q =>
    if h : 1 ≤ p + q then
      (algebraHochschildKoszulBracket R A h).compr₂
        (DirectSum.lof R ℤ (intAlgebraHochschildCohomology R A) (Int.ofNat (p + q - 1)))
    else 0
  | Int.ofNat _, Int.negSucc _ => 0
  | Int.negSucc _, _ => 0

variable (R A) in
/-- Bilinear Koszul Gerstenhaber bracket on the total graded Hochschild cohomology
`HH^*(A, A) = ⨁_{n : ℤ} HH^n(A, A)`. -/
def gradedHochschildGerstenhaberBracket :
    gradedHochschildCohomology R A →ₗ[R]
      gradedHochschildCohomology R A →ₗ[R] gradedHochschildCohomology R A :=
  DirectSum.toModule R ℤ (gradedHochschildCohomology R A →ₗ[R] gradedHochschildCohomology R A)
    fun i ↦ (DirectSum.toModule R ℤ
      (intAlgebraHochschildCohomology R A i →ₗ[R] gradedHochschildCohomology R A)
      fun j ↦ (intCohomologyBracket i j).flip).flip

theorem gradedHochschildGerstenhaberBracket_lof_ofNat {p q : ℕ} (hpq : 1 ≤ p + q)
    (x : BimoduleCohomology R A A p) (y : BimoduleCohomology R A A q) :
    gradedHochschildGerstenhaberBracket R A
        (DirectSum.lof R ℤ (intAlgebraHochschildCohomology R A) (Int.ofNat p) x)
        (DirectSum.lof R ℤ (intAlgebraHochschildCohomology R A) (Int.ofNat q) y) =
      DirectSum.lof R ℤ (intAlgebraHochschildCohomology R A) (Int.ofNat (p + q - 1))
        (algebraHochschildKoszulBracket R A hpq x y) := by
  simp only [gradedHochschildGerstenhaberBracket, DirectSum.toModule_lof, LinearMap.flip_apply,
    intCohomologyBracket]
  split_ifs; rfl

private theorem gradedBracket_lof_neg_left {k : ℕ} {j : ℤ}
    (x : intAlgebraHochschildCohomology R A (Int.negSucc k))
    (y : intAlgebraHochschildCohomology R A j) :
    gradedHochschildGerstenhaberBracket R A
      (DirectSum.lof R ℤ (intAlgebraHochschildCohomology R A) (Int.negSucc k) x)
      (DirectSum.lof R ℤ (intAlgebraHochschildCohomology R A) j y) = 0 := by
  simp [gradedHochschildGerstenhaberBracket, intCohomologyBracket]

private theorem gradedBracket_lof_neg_right {i : ℤ} {k : ℕ}
    (x : intAlgebraHochschildCohomology R A i)
    (y : intAlgebraHochschildCohomology R A (Int.negSucc k)) :
    gradedHochschildGerstenhaberBracket R A
      (DirectSum.lof R ℤ (intAlgebraHochschildCohomology R A) i x)
      (DirectSum.lof R ℤ (intAlgebraHochschildCohomology R A) (Int.negSucc k) y) = 0 := by
  cases i <;> simp [gradedHochschildGerstenhaberBracket, intCohomologyBracket]

private theorem gradedBracket_lof_zero_zero
    (x y : intAlgebraHochschildCohomology R A (Int.ofNat 0)) :
    gradedHochschildGerstenhaberBracket R A
      (DirectSum.lof R ℤ (intAlgebraHochschildCohomology R A) (Int.ofNat 0) x)
      (DirectSum.lof R ℤ (intAlgebraHochschildCohomology R A) (Int.ofNat 0) y) = 0 := by
  simp [gradedHochschildGerstenhaberBracket, intCohomologyBracket]

private theorem gradedBracket_skew_aux {i j : ℤ} {a b : gradedHochschildCohomology R A}
    (ha : a ∈ gradedHochschildCohomologyGrading R A i)
    (hb : b ∈ gradedHochschildCohomologyGrading R A j) :
    gradedHochschildGerstenhaberBracket R A b a =
      -(((i + -1) * (j + -1)).negOnePow • gradedHochschildGerstenhaberBracket R A a b) := by
  rcases DirectSum.mem_summand.1 ha with ⟨x, rfl⟩
  rcases DirectSum.mem_summand.1 hb with ⟨y, rfl⟩
  simp only [← DirectSum.lof_eq_of (R := R)]
  cases i with
  | negSucc k => rw [gradedBracket_lof_neg_left, gradedBracket_lof_neg_right, smul_zero, neg_zero]
  | ofNat p =>
    cases j with
    | negSucc l =>
      rw [gradedBracket_lof_neg_left, gradedBracket_lof_neg_right, smul_zero, neg_zero]
    | ofNat q =>
      by_cases hpq : 1 ≤ p + q
      · rw [gradedHochschildGerstenhaberBracket_lof_ofNat (by omega : 1 ≤ q + p),
          gradedHochschildGerstenhaberBracket_lof_ofNat hpq,
          ← lof_cast_eq (by omega : q + p - 1 = p + q - 1),
          algebraHochschildKoszulBracket_skew hpq x y, map_neg, Units.smul_def,
          map_zsmul, ← Units.smul_def]; rfl
      · obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := ⟨by omega, by omega⟩
        rw [gradedBracket_lof_zero_zero, gradedBracket_lof_zero_zero, smul_zero, neg_zero]

private theorem gradedBracket_lof_ofNat_mem {p q : ℕ} (hpq : 1 ≤ p + q)
    (x : BimoduleCohomology R A A p) (y : BimoduleCohomology R A A q) :
    gradedHochschildGerstenhaberBracket R A
        (DirectSum.lof R ℤ (intAlgebraHochschildCohomology R A) (Int.ofNat p) x)
        (DirectSum.lof R ℤ (intAlgebraHochschildCohomology R A) (Int.ofNat q) y) ∈
      gradedHochschildCohomologyGrading R A (Int.ofNat p + Int.ofNat q + -1) := by
  rw [gradedHochschildGerstenhaberBracket_lof_ofNat hpq,
    show Int.ofNat p + Int.ofNat q + -1 = Int.ofNat (p + q - 1) by
      simp only [Int.ofNat_eq_natCast]; omega]
  exact DirectSum.lof_mem_summand _ _

private theorem gradedBracket_zero_zero_jacobi {p : ℕ} (hp2 : 2 ≤ p)
    (x : BimoduleCohomology R A A p) (y z : BimoduleCohomology R A A 0) :
    gradedHochschildGerstenhaberBracket R A
        (gradedHochschildGerstenhaberBracket R A
          (DirectSum.lof R ℤ (intAlgebraHochschildCohomology R A) (Int.ofNat p) x)
          (DirectSum.lof R ℤ (intAlgebraHochschildCohomology R A) (Int.ofNat 0) y))
        (DirectSum.lof R ℤ (intAlgebraHochschildCohomology R A) (Int.ofNat 0) z) +
      ((Int.ofNat p + -1) * (Int.ofNat 0 + -1)).negOnePow •
        gradedHochschildGerstenhaberBracket R A
          (DirectSum.lof R ℤ (intAlgebraHochschildCohomology R A) (Int.ofNat 0) y)
          (gradedHochschildGerstenhaberBracket R A
            (DirectSum.lof R ℤ (intAlgebraHochschildCohomology R A) (Int.ofNat p) x)
            (DirectSum.lof R ℤ (intAlgebraHochschildCohomology R A) (Int.ofNat 0) z)) = 0 := by
  rw [gradedHochschildGerstenhaberBracket_lof_ofNat (by omega),
    gradedHochschildGerstenhaberBracket_lof_ofNat (by omega),
    gradedHochschildGerstenhaberBracket_lof_ofNat (by omega),
    gradedHochschildGerstenhaberBracket_lof_ofNat (by omega),
    ← lof_cast_eq (by omega : 0 + (p + 0 - 1) - 1 = p + 0 - 1 + 0 - 1),
    Units.smul_def, ← map_zsmul, ← map_add, ← Units.smul_def,
    show (Int.ofNat p + -1) * (Int.ofNat 0 + -1) = ((p : ℤ) - 1) * (-1 : ℤ) by
      simp [sub_eq_add_neg],
    koszulBracket_zero_zero_jacobi hp2 x y z, map_zero]

private theorem gradedBracket_lof_neg_left_any {k : ℕ}
    (x : intAlgebraHochschildCohomology R A (Int.negSucc k)) (b : gradedHochschildCohomology R A) :
    gradedHochschildGerstenhaberBracket R A
      (DirectSum.lof R ℤ (intAlgebraHochschildCohomology R A) (Int.negSucc k) x) b = 0 := by
  induction b using DirectSum.induction_on with
  | zero => simp
  | add u v ihu ihv => simp [map_add, ihu, ihv]
  | of j y => rw [← DirectSum.lof_eq_of (R := R), gradedBracket_lof_neg_left]

private theorem gradedBracket_lof_neg_right_any {k : ℕ} (a : gradedHochschildCohomology R A)
    (y : intAlgebraHochschildCohomology R A (Int.negSucc k)) :
    gradedHochschildGerstenhaberBracket R A a
      (DirectSum.lof R ℤ (intAlgebraHochschildCohomology R A) (Int.negSucc k) y) = 0 := by
  induction a using DirectSum.induction_on with
  | zero => simp
  | add u v ihu ihv => simp [map_add, ihu, ihv]
  | of i x => rw [← DirectSum.lof_eq_of (R := R), gradedBracket_lof_neg_right]

/-- **Gerstenhaber's theorem on Hochschild cohomology**: `HH^*(A, A)` equipped with the cup
product and Koszul Gerstenhaber bracket is a `ℤ`-graded Gerstenhaber algebra over `R`
(`TauCeti.IsGerstenhaberAlgebra`). -/
instance instIsGerstenhaberAlgebraGradedHochschildCohomology :
    IsGerstenhaberAlgebra (gradedHochschildCohomologyGrading R A)
      (gradedHochschildGerstenhaberBracket R A) where
  bracket_mem := by
    intro i j a b ha hb
    rcases DirectSum.mem_summand.1 ha with ⟨x, rfl⟩
    rcases DirectSum.mem_summand.1 hb with ⟨y, rfl⟩
    simp only [← DirectSum.lof_eq_of (R := R)]
    cases i with
    | negSucc k => rw [gradedBracket_lof_neg_left]; exact zero_mem _
    | ofNat p =>
      cases j with
      | negSucc l => rw [gradedBracket_lof_neg_right]; exact zero_mem _
      | ofNat q =>
        by_cases hpq : 1 ≤ p + q
        · exact gradedBracket_lof_ofNat_mem hpq x y
        · obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := ⟨by omega, by omega⟩
          rw [gradedBracket_lof_zero_zero]; exact zero_mem _
  skew := fun _ _ _ _ ha hb ↦ gradedBracket_skew_aux ha hb
  jacobi := by
    intro i j k a b c ha hb hc
    rcases DirectSum.mem_summand.1 ha with ⟨x, rfl⟩
    rcases DirectSum.mem_summand.1 hb with ⟨y, rfl⟩
    rcases DirectSum.mem_summand.1 hc with ⟨z, rfl⟩
    simp only [← DirectSum.lof_eq_of (R := R)]
    cases i with
    | negSucc p =>
      rw [gradedBracket_lof_neg_left_any, gradedBracket_lof_neg_left_any,
        gradedBracket_lof_neg_left_any, map_zero, LinearMap.zero_apply, map_zero, smul_zero,
        add_zero]
    | ofNat p =>
      cases j with
      | negSucc q =>
        rw [gradedBracket_lof_neg_left_any, gradedBracket_lof_neg_right_any,
          gradedBracket_lof_neg_left_any, map_zero, map_zero, LinearMap.zero_apply,
          smul_zero, add_zero]
      | ofNat q =>
        cases k with
        | negSucc r =>
          rw [gradedBracket_lof_neg_right_any, gradedBracket_lof_neg_right_any,
            gradedBracket_lof_neg_right_any, map_zero, map_zero, smul_zero, add_zero]
        | ofNat r =>
          by_cases h1 : 1 ≤ p + q ∧ 1 ≤ q + r ∧ 1 ≤ p + r
          · rcases h1 with ⟨hpq, hqr, hpr⟩
            rw [gradedHochschildGerstenhaberBracket_lof_ofNat hqr,
              gradedHochschildGerstenhaberBracket_lof_ofNat (by omega),
              gradedHochschildGerstenhaberBracket_lof_ofNat hpq,
              gradedHochschildGerstenhaberBracket_lof_ofNat (by omega),
              gradedHochschildGerstenhaberBracket_lof_ofNat hpr,
              gradedHochschildGerstenhaberBracket_lof_ofNat (by omega),
              ← lof_cast_eq (by omega : p + (q + r - 1) - 1 = p + q - 1 + r - 1),
              ← lof_cast_eq (by omega : q + (p + r - 1) - 1 = p + q - 1 + r - 1),
              algebraHochschildKoszulBracket_jacobi hpq hqr hpr x y z,
              map_add, Units.smul_def, map_zsmul, ← Units.smul_def]; rfl
          · by_cases htot : p + q + r < 2
            · have hcase : (p = 0 ∧ q = 0 ∧ r = 0) ∨ (p = 1 ∧ q = 0 ∧ r = 0) ∨
                  (p = 0 ∧ q = 1 ∧ r = 0) ∨ (p = 0 ∧ q = 0 ∧ r = 1) := by omega
              rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
                ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
              · rw [gradedBracket_lof_zero_zero, gradedBracket_lof_zero_zero,
                  gradedBracket_lof_zero_zero, map_zero, map_zero, LinearMap.zero_apply, map_zero,
                  smul_zero, add_zero]
              · rw [gradedBracket_lof_zero_zero, map_zero,
                  gradedHochschildGerstenhaberBracket_lof_ofNat (by decide : 1 ≤ 1 + 0),
                  gradedHochschildGerstenhaberBracket_lof_ofNat (by decide : 1 ≤ 1 + 0),
                  gradedBracket_lof_zero_zero, gradedBracket_lof_zero_zero, smul_zero, add_zero]
              · rw [gradedHochschildGerstenhaberBracket_lof_ofNat (by decide : 1 ≤ 1 + 0),
                  gradedHochschildGerstenhaberBracket_lof_ofNat (by decide : 1 ≤ 0 + 1),
                  gradedBracket_lof_zero_zero, gradedBracket_lof_zero_zero,
                  gradedBracket_lof_zero_zero, map_zero, smul_zero, add_zero]
              · rw [gradedHochschildGerstenhaberBracket_lof_ofNat (by decide : 1 ≤ 0 + 1),
                  gradedHochschildGerstenhaberBracket_lof_ofNat (by decide : 1 ≤ 0 + 1),
                  gradedBracket_lof_zero_zero, gradedBracket_lof_zero_zero,
                  gradedBracket_lof_zero_zero, map_zero, LinearMap.zero_apply,
                  smul_zero, add_zero]
            · have h2 : (2 ≤ p ∧ q = 0 ∧ r = 0) ∨ (p = 0 ∧ 2 ≤ q ∧ r = 0) ∨
                  (p = 0 ∧ q = 0 ∧ 2 ≤ r) := by omega
              rcases h2 with ⟨hp2, rfl, rfl⟩ | ⟨rfl, hq2, rfl⟩ | ⟨rfl, rfl, hr2⟩
              · rw [gradedBracket_lof_zero_zero, map_zero]
                exact (gradedBracket_zero_zero_jacobi hp2 x y z).symm
              · have hzz := gradedBracket_zero_zero_jacobi hq2 y x z
                have hsk := gradedBracket_skew_aux
                  (DirectSum.lof_mem_summand (Int.ofNat q) y)
                  (DirectSum.lof_mem_summand (Int.ofNat 0) x)
                rw [gradedBracket_lof_zero_zero, map_zero, smul_zero, add_zero, hsk]
                simp only [Units.smul_def, map_neg, LinearMap.neg_apply, map_zsmul,
                  LinearMap.smul_apply]
                rw [← Units.smul_def,
                  show ((Int.ofNat q + -1) * (Int.ofNat 0 + -1)).negOnePow =
                    ((Int.ofNat 0 + -1) * (Int.ofNat q + -1)).negOnePow by ring_nf]
                have hzz' := congrArg (((Int.ofNat 0 + -1) * (Int.ofNat q + -1)).negOnePow • ·) hzz
                rw [smul_add, smul_smul, show ((Int.ofNat 0 + -1) * (Int.ofNat q + -1)).negOnePow *
                  ((Int.ofNat q + -1) * (Int.ofNat 0 + -1)).negOnePow = 1 by
                    rw [show (Int.ofNat 0 + -1) * (Int.ofNat q + -1) =
                      (Int.ofNat q + -1) * (Int.ofNat 0 + -1) by ring, Int.units_mul_self],
                  one_smul, smul_zero] at hzz'
                exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg, neg_neg, add_comm]; exact hzz')
              · have hzz := gradedBracket_zero_zero_jacobi hr2 z x y
                have hsk1 := gradedBracket_skew_aux
                  (DirectSum.lof_mem_summand (Int.ofNat r) z)
                  (DirectSum.lof_mem_summand (Int.ofNat 0) y)
                have hsk2 := gradedBracket_skew_aux
                  (DirectSum.lof_mem_summand (Int.ofNat r) z)
                  (DirectSum.lof_mem_summand (Int.ofNat 0) x)
                have hsk3 := gradedBracket_skew_aux
                  (gradedBracket_lof_ofNat_mem (by omega : 1 ≤ r + 0) z x)
                  (DirectSum.lof_mem_summand (Int.ofNat 0) y)
                have hs0 : ((Int.ofNat 0 + -1) * (Int.ofNat 0 + -1)).negOnePow = -1 := by decide
                have hsr : ((Int.ofNat r + -1) * (Int.ofNat 0 + -1)).negOnePow *
                    ((Int.ofNat r + Int.ofNat 0 + -1 + -1) * (Int.ofNat 0 + -1)).negOnePow =
                    -1 := by
                  rw [← Int.negOnePow_add, ← Int.negOnePow_one]
                  refine negOnePow_eq_of_even (-(r : ℤ) + 1) ?_
                  simp only [Int.ofNat_eq_natCast]; ring
                rw [gradedBracket_lof_zero_zero, map_zero, LinearMap.zero_apply, zero_add, hsk1,
                  hsk2]
                simp only [Units.smul_def, map_neg, map_zsmul]
                rw [hsk3]
                simp only [Units.smul_def, smul_neg, neg_neg, smul_smul, hs0, Units.val_neg,
                  Units.val_one]
                rw [← Units.val_mul, hsr, Units.val_neg, Units.val_one, neg_mul, one_mul, neg_neg,
                  one_smul, ← Units.smul_def]
                exact (eq_neg_of_add_eq_zero_left hzz).symm
  leibniz_right := by
    intro i j a b c ha hb
    rcases DirectSum.mem_summand.1 ha with ⟨x, rfl⟩
    rcases DirectSum.mem_summand.1 hb with ⟨y, rfl⟩
    simp only [← DirectSum.lof_eq_of (R := R)]
    induction c using DirectSum.induction_on with
    | zero => simp
    | add u v ihu ihv => simp only [mul_add, map_add, smul_add, ihu, ihv]; abel
    | of k z =>
      rw [← DirectSum.lof_eq_of (R := R)]
      cases i with
      | negSucc p =>
        rw [gradedBracket_lof_neg_left_any, gradedBracket_lof_neg_left, zero_mul, zero_add,
          gradedBracket_lof_neg_left, mul_zero, smul_zero]
      | ofNat p =>
        cases j with
        | negSucc q =>
          rw [gradedBracket_lof_neg_right, zero_mul, zero_add, lof_mul_lof_neg_left, map_zero]
          cases k with
          | negSucc r =>
            rw [gradedBracket_lof_neg_right, mul_zero, smul_zero]
          | ofNat r =>
            by_cases hpr : 1 ≤ p + r
            · rw [gradedHochschildGerstenhaberBracket_lof_ofNat hpr, lof_mul_lof_neg_left,
                smul_zero]
            · obtain ⟨rfl, rfl⟩ : p = 0 ∧ r = 0 := ⟨by omega, by omega⟩
              rw [gradedBracket_lof_zero_zero, mul_zero, smul_zero]
        | ofNat q =>
          cases k with
          | negSucc r =>
            rw [gradedBracket_lof_neg_right, mul_zero, smul_zero, add_zero, lof_mul_lof_neg_right,
              map_zero]
            by_cases hpq : 1 ≤ p + q
            · rw [gradedHochschildGerstenhaberBracket_lof_ofNat hpq, lof_mul_lof_neg_right]
            · obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := ⟨by omega, by omega⟩
              rw [gradedBracket_lof_zero_zero, zero_mul]
          | ofNat r =>
            rw [lof_mul_lof_ofNat]
            by_cases h1 : 1 ≤ p + q ∧ 1 ≤ p + r
            · rcases h1 with ⟨hpq, hpr⟩
              rw [gradedHochschildGerstenhaberBracket_lof_ofNat (by omega : 1 ≤ p + (q + r)),
                gradedHochschildGerstenhaberBracket_lof_ofNat hpq,
                gradedHochschildGerstenhaberBracket_lof_ofNat hpr,
                lof_mul_lof_ofNat, lof_mul_lof_ofNat,
                algebraHochschildKoszulBracket_cup_right hpq hpr x y z,
                map_add, Units.smul_def, map_zsmul, lof_cast_eq, lof_cast_eq, ← Units.smul_def]; rfl
            · have hcase : (p = 0 ∧ q = 0 ∧ r = 0) ∨ (p = 0 ∧ q = 0 ∧ 1 ≤ r) ∨
                  (p = 0 ∧ 1 ≤ q ∧ r = 0) := by omega
              rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, hr⟩ | ⟨rfl, hq, rfl⟩
              · rw [gradedBracket_lof_zero_zero, gradedBracket_lof_zero_zero,
                  gradedBracket_lof_zero_zero, zero_mul, mul_zero, smul_zero, add_zero]
              · rw [gradedBracket_lof_zero_zero, zero_mul,
                  gradedHochschildGerstenhaberBracket_lof_ofNat (by omega),
                  gradedHochschildGerstenhaberBracket_lof_ofNat (by omega), lof_mul_lof_ofNat,
                  koszulBracket_zero_cup_zero_right hr x y z,
                  lof_cast_eq, show (0 : gradedHochschildCohomology R A) + _ = _ from zero_add _]
                simp
              · rw [gradedBracket_lof_zero_zero, mul_zero, smul_zero,
                  gradedHochschildGerstenhaberBracket_lof_ofNat (by omega),
                  gradedHochschildGerstenhaberBracket_lof_ofNat (by omega), lof_mul_lof_ofNat,
                  koszulBracket_zero_cup_right_zero hq x z y,
                  lof_cast_eq, show _ + (0 : gradedHochschildCohomology R A) = _ from add_zero _]

end AlgebraHochschild

/-! ### 3. Concrete intended-domain witnesses -/

/-- On `R[X]` over any nontrivial commutative ring `R`, the derivation `d/dX ∈ HH^1(R[X])` and
the central coordinate `X ∈ HH^0(R[X])` have nonzero Gerstenhaber bracket `{[d/dX], [X]}_G = 1 ≠ 0`
in `gradedHochschildCohomology R R[X]`. -/
theorem gradedHochschildGerstenhaberBracket_polynomial_ne_zero (R : Type u) [CommRing R]
    [Nontrivial R] :
    ∃ x y : gradedHochschildCohomology R R[X],
      x ∈ gradedHochschildCohomologyGrading R R[X] 1 ∧
      y ∈ gradedHochschildCohomologyGrading R R[X] 0 ∧
      gradedHochschildGerstenhaberBracket R R[X] x y ≠ 0 := by
  let D : derivationLieAlgebra R R[X] :=
    ⟨Polynomial.derivative, mem_derivationLieAlgebra.2 fun f g ↦ by
      simp [Polynomial.derivative_mul, mul_comm]⟩
  let x₀ : BimoduleCohomology R R[X] R[X] 1 :=
    BimoduleCohomology.mk R R[X] R[X] 1 (derivationCocyclesEquiv R R[X] D)
  let cX : Subalgebra.center R R[X] :=
    ⟨Polynomial.X, Subalgebra.mem_center_iff.2 fun _ ↦ mul_comm _ _⟩
  let y₀ : BimoduleCohomology R R[X] R[X] 0 :=
    (BimoduleCohomology.zeroEquiv R R[X]).symm cX
  refine ⟨DirectSum.lof R ℤ (intAlgebraHochschildCohomology R R[X]) (Int.ofNat 1) x₀,
    DirectSum.lof R ℤ (intAlgebraHochschildCohomology R R[X]) (Int.ofNat 0) y₀,
    DirectSum.lof_mem_summand (M := intAlgebraHochschildCohomology R R[X]) 1 x₀,
    DirectSum.lof_mem_summand (M := intAlgebraHochschildCohomology R R[X]) 0 y₀, ?_⟩
  intro h0
  rw [gradedHochschildGerstenhaberBracket_lof_ofNat (by decide : 1 ≤ 1 + 0)] at h0
  have h1 : algebraHochschildKoszulBracket R R[X] (by decide : 1 ≤ 1 + 0) x₀ y₀ = 0 := by
    apply DirectSum.of_injective (β := intAlgebraHochschildCohomology R R[X]) (Int.ofNat 0)
    simpa [DirectSum.lof_eq_of] using h0
  have hval := algebraHochschildKoszulBracket_derivation_center D cX
  rw [h1, map_zero] at hval
  change (0 : R[X]) = Polynomial.derivative (Polynomial.X : R[X]) at hval
  rw [Polynomial.derivative_X] at hval
  exact zero_ne_one hval

/-- On the noncommutative matrix algebra `M_2(R)` over any nontrivial commutative ring `R`, the
inner derivation `ad_{E_{00}}` is nonzero, witnessing non-vanishing coboundaries in
`B^1(M_2(R), M_2(R))`. -/
theorem innerDerivation_matrix_ne_zero (R : Type u) [CommRing R] [Nontrivial R] :
    innerDerivation R (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : R)) ≠ 0 := by
  intro h0
  have h1 := congrArg (fun d : derivationLieAlgebra R (Matrix (Fin 2) (Fin 2) R) ↦
    ((d : Module.End R (Matrix (Fin 2) (Fin 2) R))
      (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : R))) 0 1) h0
  simp only [coe_innerDerivation, LieAlgebra.ad_apply, Ring.lie_def, ZeroMemClass.coe_zero,
    LinearMap.zero_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.zero_apply, Fin.sum_univ_two,
    Matrix.single] at h1
  norm_num at h1

end Hochschild

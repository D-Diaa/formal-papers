module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Quotient.Basic
public import TauCeti.RingTheory.HochschildCohomology.Coboundary

/-!
# Hochschild Bimodule Cohomology, Cup Product, and Gerstenhaber Graded Commutativity

For an associative algebra `A` over a commutative ring `R` and an `A`-bimodule `M`, this module
builds the Hochschild bimodule cohomology groups `Hⁿ(A, M)` on top of
`TauCeti.hochschildBimoduleCoboundary`, connects `TauCeti.BimoduleDerivation R A M` to `H¹(A, M)`,
and equips `H*(A, A)` (for an associative ring `A` over `R`, not assumed commutative) with its
associative graded-commutative cup product via Gerstenhaber's circle product homotopy.

## Main declarations

* `Hochschild.hochschildBimoduleCocycles`, `Hochschild.hochschildBimoduleCoboundaries`,
  `Hochschild.hochschildBimoduleCoboundaries_le_cocycles`: cocycles and coboundaries of the
  Hochschild bimodule cochain complex.
* `Hochschild.hochschildBimoduleCohomology`, `Hochschild.hochschildBimoduleCohomology.mk`,
  `Hochschild.hochschildBimoduleCohomology.desc`, `Hochschild.hochschildBimoduleCohomology.cast`:
  the cohomology modules `Hⁿ(A, M)`, quotient projection, universal property, and degree casts.
* `TauCeti.BimoduleDerivation.toHochschildCocycle`,
  `TauCeti.BimoduleDerivation.toHochschildCohomology`: canonical maps from bimodule derivations
  into degree-`1` cocycles and `H¹(A, M)`.
* `Hochschild.hochschildCupProd`, `Hochschild.hochschildBimoduleCoboundary_hochschildCupProd`,
  `Hochschild.hochschildBimoduleCohomology.cupProd`,
  `Hochschild.hochschildBimoduleCohomology.cupProd_assoc`: the chain-level cup product, its graded
  Leibniz rule, and the induced associative cup product on `H*(A, A)`.
* `Hochschild.gerstenhaberCompSlot`, `Hochschild.gerstenhaberCircle`,
  `Hochschild.hochschildBimoduleCoboundary_gerstenhaberCircle`,
  `Hochschild.hochschildCupProd_sub_comm_eq_coboundary_gerstenhaberCircle`: Gerstenhaber's circle
  product and chain-level coboundary homotopy.
* `Hochschild.hochschildBimoduleCohomology.cupProd_comm`,
  `Hochschild.hochschildBimoduleCohomology.cupProd_one_one_comm`,
  `Hochschild.hochschildBimoduleCohomology.cupProd_one_two_swap`: graded commutativity of the cup
  product on `H*(A, A)` in all degrees.
* `Hochschild.hochschildBimoduleCohomology.nontrivial_rat_zero`,
  `Hochschild.hochschildBimoduleCohomology.nontrivial_polynomial_rat_one`,
  `Hochschild.hochschildBimoduleCohomology.nontrivial_mvPolynomial_rat_two`: concrete nontriviality
  witnesses in degrees `0`, `1`, and `2`.

## Source correspondence

* Classical literature: G. Hochschild, Ann. of Math. 46 (1945), 58–67; M. Gerstenhaber, Ann. of
  Math. 78 (1963), 267–288, §7.
-/

public section
noncomputable section
open MulOpposite TauCeti

namespace Hochschild

private lemma domDomCongr_finCongr_rfl {R A M : Type*} [CommSemiring R] [AddCommMonoid A]
    [AddCommMonoid M] [Module R A] [Module R M] {n : ℕ}
    (φ : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) M) : φ.domDomCongr (finCongr rfl) = φ :=
  MultilinearMap.ext fun _ ↦ rfl

private lemma domDomCongr_finCongr_comp {R A M : Type*} [CommSemiring R] [AddCommMonoid A]
    [AddCommMonoid M] [Module R A] [Module R M] {l m n : ℕ} (h₁ : l = m) (h₂ : m = n)
    (φ : MultilinearMap (RingHom.id R) (fun _ : Fin l ↦ A) M) :
    (φ.domDomCongr (finCongr h₁)).domDomCongr (finCongr h₂) =
      φ.domDomCongr (finCongr (h₁.trans h₂)) :=
  MultilinearMap.ext fun a ↦ congrArg φ (funext fun _ ↦ congrArg a (Fin.ext rfl))

private lemma neg_one_pow_eq_of_mod_two {a b : ℕ} (h : a % 2 = b % 2) :
    (-1 : ℤ) ^ a = (-1 : ℤ) ^ b := by
  rw [neg_one_pow_eq_pow_mod_two a, neg_one_pow_eq_pow_mod_two b, h]

private lemma neg_neg_one_pow_eq_of_mod_two {a b : ℕ} (h : (a + 1) % 2 = b % 2) :
    -((-1 : ℤ) ^ a) = (-1 : ℤ) ^ b := by
  rw [← neg_one_mul, ← pow_succ', neg_one_pow_eq_of_mod_two h]

/-! ### Cocycles, coboundaries, and bimodule cohomology -/

section Cocycles

variable (R A M : Type*) [CommSemiring R] [Semiring A] [Algebra R A] [AddCommGroup M]
  [Module R M] [Module A M] [Module Aᵐᵒᵖ M] [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M]

/-- The submodule of Hochschild `n`-cocycles of `A` with coefficients in the `A`-bimodule `M`,
defined as the kernel of `TauCeti.hochschildBimoduleCoboundary R A M n`. -/
def hochschildBimoduleCocycles (n : ℕ) :
    Submodule R (MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) M) :=
  LinearMap.ker (hochschildBimoduleCoboundary R A M n)

/-- Explicit definition of `TauCeti.hochschildBimoduleCocycles`. -/
theorem hochschildBimoduleCocycles_def (n : ℕ) :
    hochschildBimoduleCocycles R A M n = LinearMap.ker (hochschildBimoduleCoboundary R A M n) :=
  (rfl)

variable {R A M} in
/-- A cochain is a Hochschild bimodule cocycle if and only if its coboundary vanishes. -/
@[simp, grind =]
theorem mem_hochschildBimoduleCocycles_iff {n : ℕ}
    {φ : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) M} :
    φ ∈ hochschildBimoduleCocycles R A M n ↔ hochschildBimoduleCoboundary R A M n φ = 0 :=
  LinearMap.mem_ker

/-- The submodule of Hochschild `n`-coboundaries of `A` with coefficients in `M`: `⊥` in degree
`0`, and the range of `TauCeti.hochschildBimoduleCoboundary R A M n` in degree `n + 1`. -/
def hochschildBimoduleCoboundaries :
    (n : ℕ) → Submodule R (MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) M)
  | 0 => ⊥
  | n + 1 => LinearMap.range (hochschildBimoduleCoboundary R A M n)

/-- There are no nonzero Hochschild bimodule coboundaries in degree `0`. -/
@[simp]
theorem hochschildBimoduleCoboundaries_zero : hochschildBimoduleCoboundaries R A M 0 = ⊥ := (rfl)

/-- In positive degree, Hochschild bimodule coboundaries are the range of the coboundary map. -/
theorem hochschildBimoduleCoboundaries_succ (n : ℕ) :
    hochschildBimoduleCoboundaries R A M (n + 1) =
      LinearMap.range (hochschildBimoduleCoboundary R A M n) := (rfl)

variable {R A M} in
/-- An `(n + 1)`-cochain is a Hochschild coboundary iff it is the coboundary of an `n`-cochain. -/
@[simp, grind =]
theorem mem_hochschildBimoduleCoboundaries_succ_iff {n : ℕ}
    {φ : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) M} :
    φ ∈ hochschildBimoduleCoboundaries R A M (n + 1) ↔
      ∃ ψ, hochschildBimoduleCoboundary R A M n ψ = φ := LinearMap.mem_range

variable {R A M} in
/-- Membership in `TauCeti.hochschildBimoduleCoboundaries` transported along `m + 1 = n`. -/
theorem mem_hochschildBimoduleCoboundaries_of_eq {m n : ℕ} (h : m + 1 = n)
    {φ : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) M}
    (ψ : MultilinearMap (RingHom.id R) (fun _ : Fin m ↦ A) M)
    (hψ : (hochschildBimoduleCoboundary R A M m ψ).domDomCongr (finCongr h) = φ) :
    φ ∈ hochschildBimoduleCoboundaries R A M n := by
  subst h; rw [domDomCongr_finCongr_rfl] at hψ
  exact (mem_hochschildBimoduleCoboundaries_succ_iff).2 ⟨ψ, hψ⟩

variable {R A M} in
/-- Every Hochschild bimodule coboundary `δ ψ` is a cocycle. -/
theorem hochschildBimoduleCoboundary_mem_cocycles [SMulCommClass A Aᵐᵒᵖ M] {n : ℕ}
    (ψ : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) M) :
    hochschildBimoduleCoboundary R A M n ψ ∈ hochschildBimoduleCocycles R A M (n + 1) := by
  rw [mem_hochschildBimoduleCocycles_iff]
  exact hochschildBimoduleCoboundary_hochschildBimoduleCoboundary ψ

/-- Every Hochschild bimodule coboundary is a cocycle. -/
theorem hochschildBimoduleCoboundaries_le_cocycles [SMulCommClass A Aᵐᵒᵖ M] (n : ℕ) :
    hochschildBimoduleCoboundaries R A M n ≤ hochschildBimoduleCocycles R A M n := by
  cases n with
  | zero => exact bot_le
  | succ n => rintro _ ⟨ψ, rfl⟩; exact hochschildBimoduleCoboundary_mem_cocycles ψ

variable {R A M} in
/-- Reindexing cochains along `finCongr` commutes with the Hochschild bimodule coboundary. -/
theorem hochschildBimoduleCoboundary_domDomCongr {m n : ℕ} (h : m = n)
    (φ : MultilinearMap (RingHom.id R) (fun _ : Fin m ↦ A) M) :
    hochschildBimoduleCoboundary R A M n (φ.domDomCongr (finCongr h)) =
      (hochschildBimoduleCoboundary R A M m φ).domDomCongr (finCongr (congrArg (· + 1) h)) := by
  subst h; rw [domDomCongr_finCongr_rfl, domDomCongr_finCongr_rfl]

variable {R A M} in
/-- Reindexing along `finCongr` preserves Hochschild bimodule cocycles. -/
theorem domDomCongr_mem_hochschildBimoduleCocycles {m n : ℕ} (h : m = n)
    {φ : MultilinearMap (RingHom.id R) (fun _ : Fin m ↦ A) M}
    (hφ : φ ∈ hochschildBimoduleCocycles R A M m) :
    φ.domDomCongr (finCongr h) ∈ hochschildBimoduleCocycles R A M n := by
  subst h; rwa [domDomCongr_finCongr_rfl]

variable {R A M} in
/-- Reindexing along `finCongr` preserves Hochschild bimodule coboundaries. -/
theorem domDomCongr_mem_hochschildBimoduleCoboundaries {m n : ℕ} (h : m = n)
    {φ : MultilinearMap (RingHom.id R) (fun _ : Fin m ↦ A) M}
    (hφ : φ ∈ hochschildBimoduleCoboundaries R A M m) :
    φ.domDomCongr (finCongr h) ∈ hochschildBimoduleCoboundaries R A M n := by
  subst h; rwa [domDomCongr_finCongr_rfl]
end Cocycles
end Hochschild

namespace TauCeti.BimoduleDerivation
open Hochschild
section Cocycle
variable {R A M : Type*} [CommRing R] [Semiring A] [Algebra R A] [AddCommGroup M]
  [Module R M] [Module A M] [Module Aᵐᵒᵖ M] [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M]

/-- View a bimodule derivation `D : BimoduleDerivation R A M` as a degree-`1` Hochschild
cocycle via `MultilinearMap.ofSubsingleton`. -/
def toHochschildCocycle (D : BimoduleDerivation R A M) : hochschildBimoduleCocycles R A M 1 :=
  ⟨MultilinearMap.ofSubsingleton (RingHom.id R) A M (0 : Fin 1) D.toLinearMap,
    (mem_hochschildBimoduleCocycles_iff).2 D.hochschildBimoduleCoboundary_ofSubsingleton_eq_zero⟩

/-- Explicit definition of `TauCeti.BimoduleDerivation.toHochschildCocycle`. -/
theorem toHochschildCocycle_def (D : BimoduleDerivation R A M) :
    (D.toHochschildCocycle : MultilinearMap (RingHom.id R) (fun _ : Fin 1 ↦ A) M) =
      MultilinearMap.ofSubsingleton (RingHom.id R) A M (0 : Fin 1) D.toLinearMap := (rfl)

/-- Evaluation of `TauCeti.BimoduleDerivation.toHochschildCocycle` on a `1`-tuple. -/
@[simp, grind =]
theorem coe_toHochschildCocycle_apply (D : BimoduleDerivation R A M) (a : Fin 1 → A) :
    (D.toHochschildCocycle : MultilinearMap (RingHom.id R) (fun _ : Fin 1 ↦ A) M) a = D (a 0) :=
  (rfl)
end Cocycle
end TauCeti.BimoduleDerivation

namespace Hochschild
section Cohomology

variable (R A M : Type*) [CommRing R] [Semiring A] [Algebra R A] [AddCommGroup M]
  [Module R M] [Module A M] [Module Aᵐᵒᵖ M] [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M]

/-- The `n`-th Hochschild cohomology `Hⁿ(A, M)` of `A` with coefficients in the `A`-bimodule `M`,
constructed as the quotient of `n`-cocycles by `n`-coboundaries. -/
abbrev hochschildBimoduleCohomology (n : ℕ) :=
  hochschildBimoduleCocycles R A M n ⧸
    (hochschildBimoduleCoboundaries R A M n).comap (hochschildBimoduleCocycles R A M n).subtype

namespace hochschildBimoduleCohomology

variable {R A M}

/-- The quotient linear map sending a Hochschild `n`-cocycle to its cohomology class in
`Hⁿ(A, M)`. -/
def mk {n : ℕ} : hochschildBimoduleCocycles R A M n →ₗ[R] hochschildBimoduleCohomology R A M n :=
  ((hochschildBimoduleCoboundaries R A M n).comap
    (hochschildBimoduleCocycles R A M n).subtype).mkQ

/-- Explicit quotient-projection formula for `hochschildBimoduleCohomology.mk`. -/
theorem mk_def {n : ℕ} (φ : hochschildBimoduleCocycles R A M n) :
    mk (R := R) (A := A) (M := M) φ = Submodule.Quotient.mk φ := (rfl)

/-- Every Hochschild cohomology class is represented by a cocycle. -/
theorem mk_surjective {n : ℕ} : Function.Surjective (mk (R := R) (A := A) (M := M) (n := n)) :=
  Submodule.Quotient.mk_surjective _

/-- A Hochschild cocycle represents `0` in `Hⁿ(A, M)` iff it is a coboundary. -/
@[simp, grind =]
theorem mk_eq_zero_iff {n : ℕ} (φ : hochschildBimoduleCocycles R A M n) :
    mk (R := R) (A := A) (M := M) φ = 0 ↔
      (φ : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) M) ∈
        hochschildBimoduleCoboundaries R A M n := by
  rw [mk_def, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype]

/-- Two Hochschild cocycles represent the same cohomology class iff their difference is a
coboundary. -/
@[grind =]
theorem mk_eq_mk_iff {n : ℕ} (φ ψ : hochschildBimoduleCocycles R A M n) :
    mk (R := R) (A := A) (M := M) φ = mk (R := R) (A := A) (M := M) ψ ↔
      (φ : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) M) - ψ ∈
        hochschildBimoduleCoboundaries R A M n := by
  rw [← sub_eq_zero, ← map_sub, mk_eq_zero_iff, Submodule.coe_sub]

/-- Every Hochschild coboundary vanishes in cohomology. -/
theorem mk_coboundary_eq_zero [SMulCommClass A Aᵐᵒᵖ M] {n : ℕ}
    (ψ : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) M) :
    mk (R := R) (A := A) (M := M) ⟨hochschildBimoduleCoboundary R A M n ψ,
      hochschildBimoduleCoboundary_mem_cocycles ψ⟩ = 0 := by
  rw [mk_eq_zero_iff, mem_hochschildBimoduleCoboundaries_succ_iff]; exact ⟨ψ, rfl⟩

/-- Two linear maps out of `Hⁿ(A, M)` agree once they agree on all cocycle classes. -/
theorem linearMap_ext {n : ℕ} {N : Type*} [AddCommGroup N] [Module R N]
    {f g : hochschildBimoduleCohomology R A M n →ₗ[R] N} (h : f ∘ₗ mk = g ∘ₗ mk) : f = g :=
  LinearMap.ext fun x ↦ by
    obtain ⟨φ, rfl⟩ := mk_surjective x; exact LinearMap.congr_fun h φ

/-- Universal property of `hochschildBimoduleCohomology`: a linear map on `n`-cocycles that
vanishes on `n`-coboundaries descends to `Hⁿ(A, M)`. -/
def desc {n : ℕ} {N : Type*} [AddCommGroup N] [Module R N]
    (f : hochschildBimoduleCocycles R A M n →ₗ[R] N)
    (hf : ∀ φ : hochschildBimoduleCocycles R A M n,
      (φ : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) M) ∈
        hochschildBimoduleCoboundaries R A M n → f φ = 0) :
    hochschildBimoduleCohomology R A M n →ₗ[R] N :=
  ((hochschildBimoduleCoboundaries R A M n).comap
    (hochschildBimoduleCocycles R A M n).subtype).liftQ f fun φ hφ ↦ LinearMap.mem_ker.2 (hf φ hφ)

/-- Explicit `liftQ` definition of `hochschildBimoduleCohomology.desc`. -/
theorem desc_def {n : ℕ} {N : Type*} [AddCommGroup N] [Module R N]
    (f : hochschildBimoduleCocycles R A M n →ₗ[R] N)
    (hf : ∀ φ : hochschildBimoduleCocycles R A M n,
      (φ : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) M) ∈
        hochschildBimoduleCoboundaries R A M n → f φ = 0) :
    desc f hf = ((hochschildBimoduleCoboundaries R A M n).comap
      (hochschildBimoduleCocycles R A M n).subtype).liftQ f fun φ hφ ↦
        LinearMap.mem_ker.2 (hf φ hφ) := (rfl)

/-- Evaluation of `hochschildBimoduleCohomology.desc` on a cocycle class. -/
@[simp, grind =]
theorem desc_mk {n : ℕ} {N : Type*} [AddCommGroup N] [Module R N]
    (f : hochschildBimoduleCocycles R A M n →ₗ[R] N)
    (hf : ∀ φ : hochschildBimoduleCocycles R A M n,
      (φ : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) M) ∈
        hochschildBimoduleCoboundaries R A M n → f φ = 0)
    (φ : hochschildBimoduleCocycles R A M n) :
    desc f hf (mk (R := R) (A := A) (M := M) φ) = f φ := (rfl)

/-- Composing `desc` with `mk` recovers the underlying map on cocycles. -/
@[simp]
theorem desc_comp_mk {n : ℕ} {N : Type*} [AddCommGroup N] [Module R N]
    (f : hochschildBimoduleCocycles R A M n →ₗ[R] N)
    (hf : ∀ φ : hochschildBimoduleCocycles R A M n,
      (φ : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) M) ∈
        hochschildBimoduleCoboundaries R A M n → f φ = 0) :
    desc f hf ∘ₗ mk = f := LinearMap.ext (desc_mk f hf)

private def castLinearMap {m n : ℕ} (h : m = n) :
    hochschildBimoduleCohomology R A M m →ₗ[R] hochschildBimoduleCohomology R A M n :=
  desc
    { toFun := fun φ ↦ mk (R := R) (A := A) (M := M) ⟨φ.1.domDomCongr (finCongr h),
        domDomCongr_mem_hochschildBimoduleCocycles h φ.2⟩
      map_add' := fun _ _ ↦ by
        rw [← map_add]; exact congrArg (mk (R := R) (A := A) (M := M))
          (Subtype.ext (MultilinearMap.ext fun _ ↦ rfl))
      map_smul' := fun _ _ ↦ by
        rw [RingHom.id_apply, ← map_smul]; exact congrArg (mk (R := R) (A := A) (M := M))
          (Subtype.ext (MultilinearMap.ext fun _ ↦ rfl)) }
    fun φ hφ ↦ (mk_eq_zero_iff _).2 (domDomCongr_mem_hochschildBimoduleCoboundaries h hφ)

/-- Reindexing linear equivalence `Hᵐ(A, M) ≃ₗ[R] Hⁿ(A, M)` induced by `finCongr h` on cochains. -/
def cast {m n : ℕ} (h : m = n) :
    hochschildBimoduleCohomology R A M m ≃ₗ[R] hochschildBimoduleCohomology R A M n :=
  LinearEquiv.ofLinearMap (castLinearMap h) (castLinearMap h.symm)
    (linearMap_ext (LinearMap.ext fun _ ↦
      congrArg (mk (R := R) (A := A) (M := M)) (Subtype.ext (MultilinearMap.ext fun _ ↦ rfl))))
    (linearMap_ext (LinearMap.ext fun _ ↦
      congrArg (mk (R := R) (A := A) (M := M)) (Subtype.ext (MultilinearMap.ext fun _ ↦ rfl))))

/-- Action of `hochschildBimoduleCohomology.cast` on a cocycle class. -/
@[simp, grind =]
theorem cast_mk {m n : ℕ} (h : m = n) (φ : hochschildBimoduleCocycles R A M m) :
    cast (R := R) (A := A) (M := M) h (mk (R := R) (A := A) (M := M) φ) =
      mk (R := R) (A := A) (M := M) ⟨φ.1.domDomCongr (finCongr h),
        domDomCongr_mem_hochschildBimoduleCocycles h φ.2⟩ := (rfl)

/-- Casting along `rfl` is the identity. -/
@[simp]
theorem cast_rfl {n : ℕ} (x : hochschildBimoduleCohomology R A M n) :
    cast (R := R) (A := A) (M := M) rfl x = x := by
  obtain ⟨φ, rfl⟩ := mk_surjective x; rw [cast_mk]
  exact congrArg (mk (R := R) (A := A) (M := M)) (Subtype.ext (domDomCongr_finCongr_rfl φ.1))

/-- The inverse of `cast h` is `cast h.symm`. -/
@[simp]
theorem cast_symm {m n : ℕ} (h : m = n) :
    (cast (R := R) (A := A) (M := M) h).symm = cast h.symm := (rfl)

/-- Successive casts compose into a single cast. -/
@[simp]
theorem cast_cast {l m n : ℕ} (h₁ : l = m) (h₂ : m = n)
    (x : hochschildBimoduleCohomology R A M l) :
    cast (R := R) (A := A) (M := M) h₂ (cast (R := R) (A := A) (M := M) h₁ x) =
      cast (R := R) (A := A) (M := M) (h₁.trans h₂) x := by
  obtain ⟨φ, rfl⟩ := mk_surjective x; simp only [cast_mk]
  exact congrArg (mk (R := R) (A := A) (M := M))
    (Subtype.ext (domDomCongr_finCongr_comp h₁ h₂ φ.1))

/-- Composition of `cast` linear equivalences. -/
@[simp]
theorem cast_trans {l m n : ℕ} (h₁ : l = m) (h₂ : m = n) :
    (cast (R := R) (A := A) (M := M) h₁).trans (cast h₂) = cast (h₁.trans h₂) :=
  LinearEquiv.ext (cast_cast h₁ h₂)

end hochschildBimoduleCohomology
end Cohomology
end Hochschild

namespace TauCeti.BimoduleDerivation
open Hochschild
section CohomologyClass
variable {R A M : Type*} [CommRing R] [Semiring A] [Algebra R A] [AddCommGroup M]
  [Module R M] [Module A M] [Module Aᵐᵒᵖ M] [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M]
/-- The class of a bimodule derivation `D` in the first Hochschild cohomology `H¹(A, M)`. -/
def toHochschildCohomology (D : BimoduleDerivation R A M) : hochschildBimoduleCohomology R A M 1 :=
  hochschildBimoduleCohomology.mk (R := R) (A := A) (M := M) D.toHochschildCocycle

/-- Explicit definition of `TauCeti.BimoduleDerivation.toHochschildCohomology`. -/
theorem toHochschildCohomology_def (D : BimoduleDerivation R A M) :
    D.toHochschildCohomology =
      hochschildBimoduleCohomology.mk (R := R) (A := A) (M := M) D.toHochschildCocycle := (rfl)
end CohomologyClass
end TauCeti.BimoduleDerivation

namespace Hochschild
/-! ### Chain-level and cohomological cup product -/
section ChainCupProduct
private lemma update_castAdd_of_lt {A : Type*} {i j : ℕ} [DecidableEq (Fin (i + j))]
    (a : Fin (i + j) → A) {p : Fin (i + j)} (hp : p.1 < i) (z : A) :
    (fun k : Fin i ↦ Function.update a p z (Fin.castAdd j k)) =
      Function.update (fun k : Fin i ↦ a (Fin.castAdd j k)) ⟨p.1, hp⟩ z := by
  funext k; simp only [Function.update_apply]
  split_ifs <;> simp only [Fin.ext_iff, Fin.val_castAdd] at * <;> omega

private lemma update_natAdd_of_lt {A : Type*} {i j : ℕ} [DecidableEq (Fin (i + j))]
    (a : Fin (i + j) → A) {p : Fin (i + j)} (hp : p.1 < i) (z : A) :
    (fun l : Fin j ↦ Function.update a p z (Fin.natAdd i l)) = fun l ↦ a (Fin.natAdd i l) :=
  funext fun _ ↦ Function.update_of_ne
    (fun h ↦ by have := congrArg Fin.val h; simp at this; omega) _ _

private lemma update_castAdd_of_not_lt {A : Type*} {i j : ℕ} [DecidableEq (Fin (i + j))]
    (a : Fin (i + j) → A) {p : Fin (i + j)} (hp : ¬ p.1 < i) (z : A) :
    (fun k : Fin i ↦ Function.update a p z (Fin.castAdd j k)) = fun k ↦ a (Fin.castAdd j k) :=
  funext fun _ ↦ Function.update_of_ne
    (fun h ↦ by have := congrArg Fin.val h; simp at this; omega) _ _

private lemma update_natAdd_of_not_lt {A : Type*} {i j : ℕ} [DecidableEq (Fin (i + j))]
    (a : Fin (i + j) → A) {p : Fin (i + j)} (hp : ¬ p.1 < i) (z : A) :
    (fun l : Fin j ↦ Function.update a p z (Fin.natAdd i l)) =
      Function.update (fun l : Fin j ↦ a (Fin.natAdd i l)) ⟨p.1 - i, by omega⟩ z := by
  funext l; simp only [Function.update_apply]
  split_ifs <;> simp only [Fin.ext_iff, Fin.val_natAdd] at * <;> omega
variable {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A]

private def hochschildCupProdAux (i j : ℕ)
    (φ : (Fin i → A) →ₘₗ[R] A) (ψ : (Fin j → A) →ₘₗ[R] A) : (Fin (i + j) → A) →ₘₗ[R] A where
  toFun a := φ (fun k ↦ a (Fin.castAdd j k)) * ψ (fun l ↦ a (Fin.natAdd i l))
  map_update_add' a p x y := by
    by_cases hp : p.1 < i
    · simp only [update_castAdd_of_lt a hp, update_natAdd_of_lt a hp, φ.map_update_add, add_mul]
    · simp only [update_castAdd_of_not_lt a hp, update_natAdd_of_not_lt a hp, ψ.map_update_add,
        mul_add]
  map_update_smul' a p r x := by
    by_cases hp : p.1 < i
    · simp only [update_castAdd_of_lt a hp, update_natAdd_of_lt a hp, φ.map_update_smul,
        smul_mul_assoc]
    · simp only [update_castAdd_of_not_lt a hp, update_natAdd_of_not_lt a hp, ψ.map_update_smul,
        mul_smul_comm]

/-- The chain-level Hochschild cup product on regular-bimodule cochains `Cⁱ(A, A) × Cʲ(A, A) →
Cⁱ⁺ʲ(A, A)`, defined by `(φ ⌣ ψ)(a₀, …, aᵢ₊ⱼ₋₁) = φ(a₀, …, aᵢ₋₁) * ψ(aᵢ, …, aᵢ₊ⱼ₋₁)`. -/
def hochschildCupProd (i j : ℕ) :
    MultilinearMap (RingHom.id R) (fun _ : Fin i ↦ A) A →ₗ[R]
      MultilinearMap (RingHom.id R) (fun _ : Fin j ↦ A) A →ₗ[R]
        MultilinearMap (RingHom.id R) (fun _ : Fin (i + j) ↦ A) A :=
  LinearMap.mk₂ R (hochschildCupProdAux i j)
    (fun _ _ _ ↦ MultilinearMap.ext fun _ ↦ add_mul _ _ _)
    (fun _ _ _ ↦ MultilinearMap.ext fun _ ↦ smul_mul_assoc _ _ _)
    (fun _ _ _ ↦ MultilinearMap.ext fun _ ↦ mul_add _ _ _)
    (fun _ _ _ ↦ MultilinearMap.ext fun _ ↦ mul_smul_comm _ _ _)

/-- Explicit formula for `TauCeti.hochschildCupProd`. -/
theorem hochschildCupProd_def (i j : ℕ) (φ : MultilinearMap (RingHom.id R) (fun _ : Fin i ↦ A) A)
    (ψ : MultilinearMap (RingHom.id R) (fun _ : Fin j ↦ A) A) (a : Fin (i + j) → A) :
    hochschildCupProd i j φ ψ a =
      φ (fun k ↦ a (Fin.castAdd j k)) * ψ (fun l ↦ a (Fin.natAdd i l)) := (rfl)

/-- Evaluation of `TauCeti.hochschildCupProd` on a tuple. -/
@[simp, grind =]
theorem hochschildCupProd_apply (i j : ℕ) (φ : MultilinearMap (RingHom.id R) (fun _ : Fin i ↦ A) A)
    (ψ : MultilinearMap (RingHom.id R) (fun _ : Fin j ↦ A) A) (a : Fin (i + j) → A) :
    hochschildCupProd i j φ ψ a =
      φ (fun k ↦ a (Fin.castAdd j k)) * ψ (fun l ↦ a (Fin.natAdd i l)) := (rfl)

/-- Chain-level associativity of the Hochschild cup product up to
`finCongr (Nat.add_assoc i j k)`. -/
theorem hochschildCupProd_assoc (i j k : ℕ)
    (φ : MultilinearMap (RingHom.id R) (fun _ : Fin i ↦ A) A)
    (ψ : MultilinearMap (RingHom.id R) (fun _ : Fin j ↦ A) A)
    (χ : MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ A) A) :
    (hochschildCupProd (i + j) k (hochschildCupProd i j φ ψ) χ).domDomCongr
        (finCongr (Nat.add_assoc i j k)) =
      hochschildCupProd i (j + k) φ (hochschildCupProd j k ψ χ) := by
  ext a; simp only [MultilinearMap.domDomCongr_apply, hochschildCupProd_apply, mul_assoc]
  exact congrArg₂ (· * ·) (congrArg φ (funext fun _ ↦ congrArg a (Fin.ext rfl)))
    (congrArg₂ (· * ·) (congrArg ψ (funext fun _ ↦ congrArg a (Fin.ext rfl)))
      (congrArg χ (funext fun _ ↦ congrArg a (Fin.ext (by simp [Nat.add_assoc])))))

private lemma cupProd_contract_left {i j : ℕ} (k : Fin i) (a : Fin (i + j + 1) → A) :
    (fun r : Fin i ↦ Fin.contractNth (Fin.castAdd j k).castSucc (· * ·) a (Fin.castAdd j r)) =
      Fin.contractNth k.castSucc (· * ·) (fun r : Fin (i + 1) ↦ a ⟨r.1, by omega⟩) := by
  funext r; dsimp only [Fin.contractNth]
  split_ifs <;> simp only [Fin.val_castAdd, Fin.val_castSucc] at * <;> try omega
  · exact congrArg a (Fin.ext rfl)
  · rfl
  · exact congrArg a (Fin.ext rfl)

private lemma cupProd_contract_right {i j : ℕ} (l : Fin j) (a : Fin (i + j + 1) → A) :
    (fun s : Fin j ↦ Fin.contractNth (Fin.natAdd i l).castSucc (· * ·) a (Fin.natAdd i s)) =
      Fin.contractNth l.castSucc (· * ·) (fun s : Fin (j + 1) ↦ a ⟨i + s.1, by omega⟩) := by
  funext s; dsimp only [Fin.contractNth]
  split_ifs <;> simp only [Fin.val_natAdd, Fin.val_castSucc] at * <;> try omega
  · exact congrArg a (Fin.ext rfl)
  · exact congrArg (a ⟨i + s.1, _⟩ * ·) (congrArg a (Fin.ext (by simp; omega)))
  · exact congrArg a (Fin.ext (by simp; omega))

/-- The graded Leibniz rule for the Hochschild coboundary and the chain-level cup product:
`δ(φ ⌣ ψ) = (δφ ⌣ ψ) + (-1)ⁱ • (φ ⌣ δψ)`. -/
theorem hochschildBimoduleCoboundary_hochschildCupProd (i j : ℕ)
    (φ : MultilinearMap (RingHom.id R) (fun _ : Fin i ↦ A) A)
    (ψ : MultilinearMap (RingHom.id R) (fun _ : Fin j ↦ A) A) :
    hochschildBimoduleCoboundary R A A (i + j) (hochschildCupProd i j φ ψ) =
      (hochschildCupProd (i + 1) j (hochschildBimoduleCoboundary R A A i φ) ψ).domDomCongr
          (finCongr (by omega)) +
        (-1 : ℤ) ^ i • hochschildCupProd i (j + 1) φ (hochschildBimoduleCoboundary R A A j ψ) := by
  ext a
  let aL : Fin (i + 1) → A := fun r ↦ a ⟨r.1, by omega⟩
  let aR : Fin (j + 1) → A := fun s ↦ a ⟨i + s.1, by omega⟩
  let fL : Fin i → A := fun k ↦ a ⟨k.1, by omega⟩
  let fR : Fin j → A := fun l ↦ a ⟨i + 1 + l.1, by omega⟩
  let gR : Fin j → A := fun l ↦ a ⟨i + l.1, by omega⟩
  have hL : hochschildBimoduleCoboundary R A A (i + j) (hochschildCupProd i j φ ψ) a =
      a 0 * (φ (fun k ↦ a (Fin.castAdd j k).succ) * ψ (fun l ↦ a (Fin.natAdd i l).succ)) +
        (∑ k : Fin i, (-1 : ℤ) ^ ((k : ℕ) + 1) •
            (φ (Fin.contractNth k.castSucc (· * ·) aL) * ψ fR) +
          ∑ l : Fin j, (-1 : ℤ) ^ (i + (l : ℕ) + 1) •
            (φ fL * ψ (Fin.contractNth l.castSucc (· * ·) aR))) +
        (-1 : ℤ) ^ (i + j + 1) • (φ fL * ψ gR * a (Fin.last (i + j))) := by
    rw [hochschildBimoduleCoboundary_apply_eq_add_sum_add]
    simp only [hochschildCupProd_apply, smul_eq_mul, op_smul_eq_mul, Fin.tail_def, Fin.init_def]
    rw [Fin.sum_univ_add]; congr 1; congr 1; congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Fin.val_castAdd]; congr 1; rw [cupProd_contract_left k a]; congr 1
      refine congrArg ψ (funext fun l ↦ ?_)
      rw [Fin.contractNth_apply_of_gt _ _ _ _ (by simp; omega)]
      exact congrArg a (Fin.ext (by simp; omega))
    · refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp only [Fin.val_natAdd]; congr 1; rw [cupProd_contract_right l a]; congr 1
      refine congrArg φ (funext fun k ↦ ?_)
      rw [Fin.contractNth_apply_of_lt _ _ _ _ (by simp; omega)]
      exact congrArg a (Fin.ext rfl)
  have hR1 : (hochschildCupProd (i + 1) j (hochschildBimoduleCoboundary R A A i φ) ψ).domDomCongr
        (finCongr (by omega)) a =
      a 0 * (φ (fun k ↦ a (Fin.castAdd j k).succ) * ψ (fun l ↦ a (Fin.natAdd i l).succ)) +
        ∑ k : Fin i, (-1 : ℤ) ^ ((k : ℕ) + 1) •
          (φ (Fin.contractNth k.castSucc (· * ·) aL) * ψ fR) +
        (-1 : ℤ) ^ (i + 1) • (φ fL * a ⟨i, by omega⟩ * ψ fR) := by
    simp only [MultilinearMap.domDomCongr_apply, hochschildCupProd_apply,
      hochschildBimoduleCoboundary_apply_eq_add_sum_add, smul_eq_mul, op_smul_eq_mul,
      add_mul, Finset.sum_mul, smul_mul_assoc, mul_assoc, Fin.tail_def, Fin.init_def]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun _ _ ↦ ?_)) ?_
    · exact congrArg₂ (· * ·) (congrArg a (Fin.ext rfl))
        (congrArg₂ (· * ·) (congrArg φ (funext fun _ ↦ congrArg a (Fin.ext rfl)))
          (congrArg ψ (funext fun _ ↦ congrArg a (Fin.ext (by simp; omega)))))
    · exact congrArg _ (congrArg₂ (· * ·)
        (congrArg φ (congrArg _ (funext fun _ ↦ congrArg a (Fin.ext rfl))))
        (congrArg ψ (funext fun _ ↦ congrArg a (Fin.ext rfl))))
    · exact congrArg _ (congrArg₂ (· * ·) (congrArg φ (funext fun _ ↦ congrArg a (Fin.ext rfl)))
        (congrArg₂ (· * ·) (congrArg a (Fin.ext rfl))
          (congrArg ψ (funext fun _ ↦ congrArg a (Fin.ext rfl)))))
  have hR2 : ((-1 : ℤ) ^ i •
        hochschildCupProd i (j + 1) φ (hochschildBimoduleCoboundary R A A j ψ)) a =
      (-1 : ℤ) ^ i • (φ fL * a ⟨i, by omega⟩ * ψ fR) +
        ∑ l : Fin j, (-1 : ℤ) ^ (i + (l : ℕ) + 1) •
          (φ fL * ψ (Fin.contractNth l.castSucc (· * ·) aR)) +
        (-1 : ℤ) ^ (i + j + 1) • (φ fL * ψ gR * a (Fin.last (i + j))) := by
    simp only [smul_apply, hochschildCupProd_apply,
      hochschildBimoduleCoboundary_apply_eq_add_sum_add, smul_eq_mul, op_smul_eq_mul,
      mul_add, Finset.mul_sum, mul_smul_comm, smul_add, Finset.smul_sum, smul_smul, ← pow_add,
      mul_assoc, Fin.tail_def, Fin.init_def]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun l _ ↦ ?_)) ?_
    · exact congrArg _ (congrArg₂ (· * ·) (congrArg φ (funext fun _ ↦ congrArg a (Fin.ext rfl)))
        (congrArg₂ (· * ·) (congrArg a (Fin.ext (by simp)))
          (congrArg ψ (funext fun _ ↦ congrArg a (Fin.ext (by simp; omega))))))
    · rw [show i + ((l : ℕ) + 1) = i + (l : ℕ) + 1 by omega]
      exact congrArg _ (congrArg₂ (· * ·) (congrArg φ (funext fun _ ↦ congrArg a (Fin.ext rfl)))
        (congrArg ψ (congrArg _ (funext fun _ ↦ congrArg a (Fin.ext rfl)))))
    · rw [show i + (j + 1) = i + j + 1 by omega]
      exact congrArg _ (congrArg₂ (· * ·) (congrArg φ (funext fun _ ↦ congrArg a (Fin.ext rfl)))
        (congrArg₂ (· * ·) (congrArg ψ (funext fun _ ↦ congrArg a (Fin.ext rfl)))
          (congrArg a (Fin.ext (by simp)))))
  rw [add_apply, hL, hR1, hR2]
  have hcancel : (-1 : ℤ) ^ (i + 1) • (φ fL * a ⟨i, by omega⟩ * ψ fR) +
      (-1 : ℤ) ^ i • (φ fL * a ⟨i, by omega⟩ * ψ fR) = 0 := by
    rw [pow_succ, mul_neg_one, neg_smul, neg_add_cancel]
  have hmain : ∀ x y z w u v : A, u + v = 0 →
      x + (y + z) + w = (x + y + u) + (v + z + w) := fun x y z w u v h ↦ by
    calc x + (y + z) + w = x + y + (u + v) + z + w := by rw [h]; abel
      _ = (x + y + u) + (v + z + w) := by abel
  exact hmain _ _ _ _ _ _ hcancel

/-- The cup product of two Hochschild cocycles is a Hochschild cocycle. -/
theorem hochschildCupProd_mem_cocycles {i j : ℕ}
    {φ : MultilinearMap (RingHom.id R) (fun _ : Fin i ↦ A) A}
    {ψ : MultilinearMap (RingHom.id R) (fun _ : Fin j ↦ A) A}
    (hφ : φ ∈ hochschildBimoduleCocycles R A A i) (hψ : ψ ∈ hochschildBimoduleCocycles R A A j) :
    hochschildCupProd i j φ ψ ∈ hochschildBimoduleCocycles R A A (i + j) := by
  rw [mem_hochschildBimoduleCocycles_iff] at hφ hψ ⊢
  rw [hochschildBimoduleCoboundary_hochschildCupProd, hφ, hψ, map_zero, LinearMap.zero_apply,
    map_zero, smul_zero, add_zero]; ext a; simp

/-- The cup product of a coboundary on the left with a cocycle on the right is a coboundary. -/
theorem hochschildCupProd_mem_coboundaries_left {i j : ℕ}
    {φ : MultilinearMap (RingHom.id R) (fun _ : Fin i ↦ A) A}
    {ψ : MultilinearMap (RingHom.id R) (fun _ : Fin j ↦ A) A}
    (hφ : φ ∈ hochschildBimoduleCoboundaries R A A i)
    (hψ : ψ ∈ hochschildBimoduleCocycles R A A j) :
    hochschildCupProd i j φ ψ ∈ hochschildBimoduleCoboundaries R A A (i + j) := by
  cases i with
  | zero => rw [hochschildBimoduleCoboundaries_zero, Submodule.mem_bot] at hφ; subst hφ; simp
  | succ m =>
    obtain ⟨α, rfl⟩ := (mem_hochschildBimoduleCoboundaries_succ_iff).1 hφ
    rw [mem_hochschildBimoduleCocycles_iff] at hψ
    refine mem_hochschildBimoduleCoboundaries_of_eq (by omega : m + j + 1 = (m + 1) + j)
      (hochschildCupProd m j α ψ) ?_
    rw [hochschildBimoduleCoboundary_hochschildCupProd, hψ, map_zero, smul_zero, add_zero,
      domDomCongr_finCongr_comp, domDomCongr_finCongr_rfl]

/-- The cup product of a cocycle on the left with a coboundary on the right is a coboundary. -/
theorem hochschildCupProd_mem_coboundaries_right {i j : ℕ}
    {φ : MultilinearMap (RingHom.id R) (fun _ : Fin i ↦ A) A}
    {ψ : MultilinearMap (RingHom.id R) (fun _ : Fin j ↦ A) A}
    (hφ : φ ∈ hochschildBimoduleCocycles R A A i)
    (hψ : ψ ∈ hochschildBimoduleCoboundaries R A A j) :
    hochschildCupProd i j φ ψ ∈ hochschildBimoduleCoboundaries R A A (i + j) := by
  cases j with
  | zero => rw [hochschildBimoduleCoboundaries_zero, Submodule.mem_bot] at hψ; subst hψ; simp
  | succ m =>
    obtain ⟨β, rfl⟩ := (mem_hochschildBimoduleCoboundaries_succ_iff).1 hψ
    rw [mem_hochschildBimoduleCocycles_iff] at hφ
    refine (mem_hochschildBimoduleCoboundaries_succ_iff).2
      ⟨(-1 : ℤ) ^ i • hochschildCupProd i m φ β, ?_⟩
    rw [map_zsmul]
    change (-1 : ℤ) ^ i • hochschildBimoduleCoboundary R A A (i + m) (hochschildCupProd i m φ β) = _
    rw [hochschildBimoduleCoboundary_hochschildCupProd, hφ, map_zero, LinearMap.zero_apply]
    have hzero : (0 : MultilinearMap (RingHom.id R) (fun _ : Fin ((i + 1) + m) ↦ A) A).domDomCongr
        (finCongr (by omega : (i + 1) + m = i + m + 1)) = 0 := MultilinearMap.ext fun _ ↦ rfl
    rw [hzero, zero_add, smul_smul, ← pow_add, ← two_mul,
      neg_one_pow_eq_of_mod_two (b := 0) (by omega), pow_zero, one_smul]

/-- A degree-`0` cocycle (central element of `A`) commutes on the nose under the chain-level cup
product with any `j`-cochain. -/
theorem hochschildCupProd_zero_left_comm {j : ℕ}
    {φ : MultilinearMap (RingHom.id R) (fun _ : Fin 0 ↦ A) A}
    (hφ : φ ∈ hochschildBimoduleCocycles R A A 0)
    (ψ : MultilinearMap (RingHom.id R) (fun _ : Fin j ↦ A) A) :
    hochschildCupProd 0 j φ ψ =
      (hochschildCupProd j 0 ψ φ).domDomCongr (finCongr (Nat.add_comm j 0)) := by
  have hconst : φ =
      MultilinearMap.constOfIsEmpty (RingHom.id R) (fun _ : Fin 0 ↦ A) (φ Fin.elim0) :=
    MultilinearMap.ext fun a ↦ by simp [Subsingleton.elim a Fin.elim0]
  rw [mem_hochschildBimoduleCocycles_iff, hconst,
    hochschildBimoduleCoboundary_constOfIsEmpty_eq_zero_iff] at hφ
  ext a; simp only [MultilinearMap.domDomCongr_apply, hochschildCupProd_apply]
  have hcomm := (hφ (ψ (fun l ↦ a (Fin.natAdd 0 l)))).symm
  simp only [smul_eq_mul, op_smul_eq_mul] at hcomm
  rw [Subsingleton.elim (fun k : Fin 0 ↦ a (Fin.castAdd j k)) Fin.elim0,
    Subsingleton.elim (fun l : Fin 0 ↦ a (finCongr (Nat.add_comm j 0) (Fin.natAdd j l))) Fin.elim0,
    hcomm]
  exact congrArg (· * φ Fin.elim0) (congrArg ψ (funext fun _ ↦ congrArg a (Fin.ext (by simp))))

/-- A degree-`0` cocycle on the right commutes on the nose under the chain-level cup product with
any `i`-cochain. -/
theorem hochschildCupProd_zero_right_comm {i : ℕ}
    (φ : MultilinearMap (RingHom.id R) (fun _ : Fin i ↦ A) A)
    {ψ : MultilinearMap (RingHom.id R) (fun _ : Fin 0 ↦ A) A}
    (hψ : ψ ∈ hochschildBimoduleCocycles R A A 0) :
    hochschildCupProd i 0 φ ψ =
      (hochschildCupProd 0 i ψ φ).domDomCongr (finCongr (Nat.add_comm 0 i)) := by
  have h := congrArg (fun f ↦ f.domDomCongr (finCongr (Nat.add_comm 0 i)))
    (hochschildCupProd_zero_left_comm hψ φ)
  rw [domDomCongr_finCongr_comp, domDomCongr_finCongr_rfl] at h; exact h.symm

end ChainCupProduct
section CohomologyCupProduct
variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
namespace hochschildBimoduleCohomology

private def cupProdCocycles (i j : ℕ) :
    hochschildBimoduleCocycles R A A i →ₗ[R]
      hochschildBimoduleCocycles R A A j →ₗ[R] hochschildBimoduleCohomology R A A (i + j) :=
  LinearMap.mk₂ R
    (fun φ ψ ↦ mk (R := R) (A := A) (M := A)
      ⟨hochschildCupProd i j φ.1 ψ.1, hochschildCupProd_mem_cocycles φ.2 ψ.2⟩)
    (fun _ _ _ ↦ (congrArg (mk (R := R) (A := A) (M := A))
      (Subtype.ext (MultilinearMap.ext fun _ ↦ add_mul _ _ _))).trans (map_add _ _ _))
    (fun _ _ _ ↦ (congrArg (mk (R := R) (A := A) (M := A))
      (Subtype.ext (MultilinearMap.ext fun _ ↦ smul_mul_assoc _ _ _))).trans (map_smul _ _ _))
    (fun _ _ _ ↦ (congrArg (mk (R := R) (A := A) (M := A))
      (Subtype.ext (MultilinearMap.ext fun _ ↦ mul_add _ _ _))).trans (map_add _ _ _))
    (fun _ _ _ ↦ (congrArg (mk (R := R) (A := A) (M := A))
      (Subtype.ext (MultilinearMap.ext fun _ ↦ mul_smul_comm _ _ _))).trans (map_smul _ _ _))

/-- The cup product `Hⁱ(A, A) →ₗ[R] Hʲ(A, A) →ₗ[R] Hⁱ⁺ʲ(A, A)` on Hochschild cohomology with
coefficients in the regular bimodule `A`. -/
def cupProd (i j : ℕ) :
    hochschildBimoduleCohomology R A A i →ₗ[R]
      hochschildBimoduleCohomology R A A j →ₗ[R] hochschildBimoduleCohomology R A A (i + j) :=
  desc
    { toFun := fun φ ↦
        desc (cupProdCocycles i j φ) fun ψ hψ ↦
          (mk_eq_zero_iff _).2 (hochschildCupProd_mem_coboundaries_right φ.2 hψ)
      map_add' := fun φ₁ φ₂ ↦ linearMap_ext (LinearMap.ext fun ψ ↦ by
        change cupProdCocycles i j (φ₁ + φ₂) ψ =
          cupProdCocycles i j φ₁ ψ + cupProdCocycles i j φ₂ ψ
        rw [map_add, LinearMap.add_apply])
      map_smul' := fun r φ ↦ linearMap_ext (LinearMap.ext fun ψ ↦ by
        change cupProdCocycles i j (r • φ) ψ = r • cupProdCocycles i j φ ψ
        rw [map_smul, LinearMap.smul_apply]) }
    fun φ hφ ↦ linearMap_ext (LinearMap.ext fun ψ ↦ by
      simp only [LinearMap.comp_apply, LinearMap.zero_apply, LinearMap.coe_mk, AddHom.coe_mk,
        desc_mk, cupProdCocycles, LinearMap.mk₂_apply, mk_eq_zero_iff]
      exact hochschildCupProd_mem_coboundaries_left hφ ψ.2)

/-- Explicit formula for `hochschildBimoduleCohomology.cupProd` on cocycle classes. -/
theorem cupProd_def (i j : ℕ) (φ : hochschildBimoduleCocycles R A A i)
    (ψ : hochschildBimoduleCocycles R A A j) :
    cupProd (R := R) (A := A) i j
        (mk (R := R) (A := A) (M := A) φ) (mk (R := R) (A := A) (M := A) ψ) =
      mk (R := R) (A := A) (M := A)
        ⟨hochschildCupProd i j φ.1 ψ.1, hochschildCupProd_mem_cocycles φ.2 ψ.2⟩ := (rfl)

/-- The cup product of two cocycle classes is the class of their chain-level cup product. -/
@[simp, grind =]
theorem cupProd_mk_mk (i j : ℕ) (φ : hochschildBimoduleCocycles R A A i)
    (ψ : hochschildBimoduleCocycles R A A j) :
    cupProd (R := R) (A := A) i j
        (mk (R := R) (A := A) (M := A) φ) (mk (R := R) (A := A) (M := A) ψ) =
      mk (R := R) (A := A) (M := A)
        ⟨hochschildCupProd i j φ.1 ψ.1, hochschildCupProd_mem_cocycles φ.2 ψ.2⟩ := (rfl)

/-- Associativity of the cup product on Hochschild cohomology `H*(A, A)`. -/
theorem cupProd_assoc (i j k : ℕ) (x : hochschildBimoduleCohomology R A A i)
    (y : hochschildBimoduleCohomology R A A j) (z : hochschildBimoduleCohomology R A A k) :
    cast (R := R) (A := A) (M := A) (Nat.add_assoc i j k)
        (cupProd (R := R) (A := A) (i + j) k (cupProd (R := R) (A := A) i j x y) z) =
      cupProd (R := R) (A := A) i (j + k) x (cupProd (R := R) (A := A) j k y z) := by
  obtain ⟨φ, rfl⟩ := mk_surjective x; obtain ⟨ψ, rfl⟩ := mk_surjective y
  obtain ⟨χ, rfl⟩ := mk_surjective z; simp only [cupProd_mk_mk, cast_mk]
  exact congrArg (mk (R := R) (A := A) (M := A))
    (Subtype.ext (hochschildCupProd_assoc i j k φ.1 ψ.1 χ.1))

end hochschildBimoduleCohomology

end CohomologyCupProduct

/-! ### Gerstenhaber circle product, homotopy, and graded commutativity -/

section GerstenhaberHelpers

private def gerstenhaberInner {A : Type*} {i j : ℕ} (r : Fin (i + 1))
    (a : Fin ((i + 1) + j) → A) : Fin (j + 1) → A :=
  fun s ↦ a ⟨r.1 + s.1, by omega⟩

private def gerstenhaberOuter {A : Type*} {i j : ℕ} (r : Fin (i + 1))
    (a : Fin ((i + 1) + j) → A) (x : A) : Fin (i + 1) → A :=
  fun k ↦ if k < r then a (Fin.castAdd j k) else if k = r then x else a (Fin.addNat k j)

private lemma gerstenhaberInner_update_of_lt {A : Type*} {i j : ℕ}
    [DecidableEq (Fin ((i + 1) + j))] (r : Fin (i + 1)) (a : Fin ((i + 1) + j) → A)
    {p : Fin ((i + 1) + j)} (hp : p.1 < r.1) (z : A) :
    gerstenhaberInner r (Function.update a p z) = gerstenhaberInner r a :=
  funext fun _ ↦
    Function.update_of_ne (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega) _ _

private lemma gerstenhaberOuter_update_of_lt {A : Type*} {i j : ℕ}
    [DecidableEq (Fin ((i + 1) + j))] (r : Fin (i + 1)) (a : Fin ((i + 1) + j) → A)
    {p : Fin ((i + 1) + j)} (hp : p.1 < r.1) (w z : A) :
    gerstenhaberOuter r (Function.update a p z) w =
      Function.update (gerstenhaberOuter r a w) ⟨p.1, by omega⟩ z := by
  funext k; simp only [gerstenhaberOuter, Function.update_apply]
  split_ifs <;> simp only [Fin.ext_iff, Fin.lt_def, Fin.val_castAdd, Fin.val_addNat] at * <;> omega

private lemma gerstenhaberInner_update_of_mid {A : Type*} {i j : ℕ}
    [DecidableEq (Fin ((i + 1) + j))] (r : Fin (i + 1)) (a : Fin ((i + 1) + j) → A)
    {p : Fin ((i + 1) + j)} (h1 : ¬ p.1 < r.1) (h2 : p.1 ≤ r.1 + j) (z : A) :
    gerstenhaberInner r (Function.update a p z) =
      Function.update (gerstenhaberInner r a) ⟨p.1 - r.1, by omega⟩ z := by
  funext s; simp only [gerstenhaberInner, Function.update_apply]
  split_ifs <;> simp only [Fin.ext_iff] at * <;> omega

private lemma gerstenhaberOuter_update_of_mid {A : Type*} {i j : ℕ}
    [DecidableEq (Fin ((i + 1) + j))] (r : Fin (i + 1)) (a : Fin ((i + 1) + j) → A)
    {p : Fin ((i + 1) + j)} (h1 : ¬ p.1 < r.1) (h2 : p.1 ≤ r.1 + j) (z w w₀ : A) :
    gerstenhaberOuter r (Function.update a p z) w =
      Function.update (gerstenhaberOuter r a w₀) r w := by
  funext k; simp only [gerstenhaberOuter, Function.update_apply]
  split_ifs <;> simp only [Fin.ext_iff, Fin.lt_def, Fin.val_castAdd, Fin.val_addNat] at * <;> omega

private lemma gerstenhaberInner_update_of_gt {A : Type*} {i j : ℕ}
    [DecidableEq (Fin ((i + 1) + j))] (r : Fin (i + 1)) (a : Fin ((i + 1) + j) → A)
    {p : Fin ((i + 1) + j)} (h2 : ¬ p.1 ≤ r.1 + j) (z : A) :
    gerstenhaberInner r (Function.update a p z) = gerstenhaberInner r a :=
  funext fun _ ↦
    Function.update_of_ne (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega) _ _

private lemma gerstenhaberOuter_update_of_gt {A : Type*} {i j : ℕ}
    [DecidableEq (Fin ((i + 1) + j))] (r : Fin (i + 1)) (a : Fin ((i + 1) + j) → A)
    {p : Fin ((i + 1) + j)} (h2 : ¬ p.1 ≤ r.1 + j) (w z : A) :
    gerstenhaberOuter r (Function.update a p z) w =
      Function.update (gerstenhaberOuter r a w) ⟨p.1 - j, by omega⟩ z := by
  funext k; simp only [gerstenhaberOuter, Function.update_apply]
  split_ifs <;> simp only [Fin.ext_iff, Fin.lt_def, Fin.val_castAdd, Fin.val_addNat] at * <;> omega

private lemma gerstenhaberOuter_eq_update {A : Type*} {i j : ℕ} (r : Fin (i + 1))
    (a : Fin ((i + 1) + j) → A) (x y : A) :
    gerstenhaberOuter r a x = Function.update (gerstenhaberOuter r a y) r x := by
  funext k; simp only [gerstenhaberOuter, Function.update_apply]
  split_ifs with h1 h2
  · simp only [Fin.ext_iff, Fin.lt_def] at h1 h2; omega
  · rfl
  · rfl
  · rfl

private def gerstenhaberSplitEquiv (i j : ℕ) (r : Fin (i + 1)) :
    Fin i ⊕ Fin (j + 1) ≃ Fin ((i + 1) + j) where
  toFun
    | Sum.inl m => if m.1 < r.1 then ⟨m.1, by omega⟩ else ⟨m.1 + j + 1, by omega⟩
    | Sum.inr s => ⟨r.1 + s.1, by omega⟩
  invFun k :=
    if h1 : k.1 < r.1 then Sum.inl ⟨k.1, by omega⟩
    else if h2 : k.1 ≤ r.1 + j then Sum.inr ⟨k.1 - r.1, by omega⟩
    else Sum.inl ⟨k.1 - (j + 1), by omega⟩
  left_inv
    | Sum.inl m => by
      by_cases hm : m.1 < r.1
      · simp [hm]
      · have h1 : ¬ m.1 + j + 1 < r.1 := by omega
        have h2 : ¬ m.1 + j + 1 ≤ r.1 + j := by omega
        simp only [hm, ↓reduceIte, h1, ↓reduceDIte, h2]
        exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
    | Sum.inr s => by
      have h1 : ¬ r.1 + s.1 < r.1 := by omega
      have h2 : r.1 + s.1 ≤ r.1 + j := by omega
      simp only [h1, ↓reduceDIte, h2]; exact congrArg Sum.inr (Fin.ext (by dsimp; omega))
  right_inv k := by
    by_cases h1 : k.1 < r.1
    · simp [h1]
    · by_cases h2 : k.1 ≤ r.1 + j
      · simp only [h1, ↓reduceDIte, h2]; exact Fin.ext (by dsimp; omega)
      · have h3 : ¬ k.1 - (j + 1) < r.1 := by omega
        simp only [h1, ↓reduceDIte, h2, h3, ↓reduceIte]; exact Fin.ext (by dsimp; omega)

private def gerstenhaberDoubleEquiv (i : ℕ) :
    (Fin (i + 1) × Fin i) ⊕ Fin (i + 1) ⊕ Fin (i + 1) ≃ Fin (i + 2) × Fin (i + 1) where
  toFun
    | Sum.inl (r, m) => if m.1 < r.1 then (r.succ, m.castSucc) else (r.castSucc, m.succ)
    | Sum.inr (Sum.inl r) => (r.succ, r)
    | Sum.inr (Sum.inr r) => (r.castSucc, r)
  invFun p :=
    if h1 : p.1.1 < p.2.1 then Sum.inl (⟨p.1.1, by omega⟩, ⟨p.2.1 - 1, by omega⟩)
    else if h2 : p.1.1 = p.2.1 then Sum.inr (Sum.inr p.2)
    else if h3 : p.1.1 = p.2.1 + 1 then Sum.inr (Sum.inl p.2)
    else Sum.inl (⟨p.1.1 - 1, by omega⟩, ⟨p.2.1, by omega⟩)
  left_inv
    | Sum.inl (r, m) => by
      by_cases hm : m.1 < r.1
      · have h1 : ¬ r.succ.1 < m.castSucc.1 := by simp; omega
        have h2 : ¬ r.succ.1 = m.castSucc.1 := by simp; omega
        have h3 : ¬ r.succ.1 = m.castSucc.1 + 1 := by simp; omega
        simp only [hm, ↓reduceIte, h1, ↓reduceDIte, h2, h3]
        exact congrArg Sum.inl (Prod.ext (Fin.ext (by simp)) (Fin.ext (by simp)))
      · have h1 : r.castSucc.1 < m.succ.1 := by simp; omega
        simp only [hm, ↓reduceIte, h1, ↓reduceDIte]
        exact congrArg Sum.inl (Prod.ext (Fin.ext (by simp)) (Fin.ext (by simp)))
    | Sum.inr (Sum.inl _) => by simp
    | Sum.inr (Sum.inr _) => by simp
  right_inv
    | (u, c) => by
      dsimp only; by_cases h1 : u.1 < c.1
      · rw [dite_eq_left h1]; have hm : ¬ c.1 - 1 < u.1 := by omega
        simp only [hm, ↓reduceIte]; exact Prod.ext (Fin.ext (by simp)) (Fin.ext (by simp; omega))
      · rw [dite_eq_right h1]; by_cases h2 : u.1 = c.1
        · rw [dite_eq_left h2]; exact Prod.ext (Fin.ext (by simp [h2])) rfl
        · rw [dite_eq_right h2]; by_cases h3 : u.1 = c.1 + 1
          · rw [dite_eq_left h3]; exact Prod.ext (Fin.ext (by simp [h3])) rfl
          · rw [dite_eq_right h3]; have hm : c.1 < u.1 - 1 := by omega
            simp only [hm, ↓reduceIte]
            exact Prod.ext (Fin.ext (by simp; omega)) (Fin.ext (by simp))

end GerstenhaberHelpers

section Gerstenhaber

variable {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A]

private def gerstenhaberCompSlotAux (i j : ℕ) (r : Fin (i + 1))
    (φ : MultilinearMap (RingHom.id R) (fun _ : Fin (i + 1) ↦ A) A)
    (ψ : MultilinearMap (RingHom.id R) (fun _ : Fin (j + 1) ↦ A) A) :
    MultilinearMap (RingHom.id R) (fun _ : Fin ((i + 1) + j) ↦ A) A where
  toFun a := φ (gerstenhaberOuter r a (ψ (gerstenhaberInner r a)))
  map_update_add' a p x y := by
    by_cases h1 : p.1 < r.1
    · simp only [gerstenhaberInner_update_of_lt r a h1, gerstenhaberOuter_update_of_lt r a h1,
        φ.map_update_add]
    · by_cases h2 : p.1 ≤ r.1 + j
      · simp only [gerstenhaberInner_update_of_mid r a h1 h2, ψ.map_update_add,
          gerstenhaberOuter_update_of_mid r a h1 h2 _ _ (ψ (gerstenhaberInner r a)),
          φ.map_update_add]
      · simp only [gerstenhaberInner_update_of_gt r a h2, gerstenhaberOuter_update_of_gt r a h2,
          φ.map_update_add]
  map_update_smul' a p c x := by
    by_cases h1 : p.1 < r.1
    · simp only [gerstenhaberInner_update_of_lt r a h1, gerstenhaberOuter_update_of_lt r a h1,
        φ.map_update_smul]
    · by_cases h2 : p.1 ≤ r.1 + j
      · simp only [gerstenhaberInner_update_of_mid r a h1 h2, ψ.map_update_smul,
          gerstenhaberOuter_update_of_mid r a h1 h2 _ _ (ψ (gerstenhaberInner r a)),
          φ.map_update_smul, RingHom.id_apply]
      · simp only [gerstenhaberInner_update_of_gt r a h2, gerstenhaberOuter_update_of_gt r a h2,
          φ.map_update_smul]

/-- The partial Gerstenhaber composition `φ ∘ᵣ ψ` inserting a `(j + 1)`-cochain `ψ` into slot
`r : Fin (i + 1)` of an `(i + 1)`-cochain `φ`. -/
def gerstenhaberCompSlot (i j : ℕ) (r : Fin (i + 1)) :
    MultilinearMap (RingHom.id R) (fun _ : Fin (i + 1) ↦ A) A →ₗ[R]
      MultilinearMap (RingHom.id R) (fun _ : Fin (j + 1) ↦ A) A →ₗ[R]
        MultilinearMap (RingHom.id R) (fun _ : Fin ((i + 1) + j) ↦ A) A :=
  LinearMap.mk₂ R (gerstenhaberCompSlotAux i j r)
    (fun _ _ _ ↦ MultilinearMap.ext fun _ ↦ rfl) (fun _ _ _ ↦ MultilinearMap.ext fun _ ↦ rfl)
    (fun φ ψ₁ ψ₂ ↦ by
      ext a
      change φ (gerstenhaberOuter r a (ψ₁ _ + ψ₂ _)) =
        φ (gerstenhaberOuter r a (ψ₁ _)) + φ (gerstenhaberOuter r a (ψ₂ _))
      rw [gerstenhaberOuter_eq_update r a (ψ₁ _ + ψ₂ _) 0, φ.map_update_add,
        ← gerstenhaberOuter_eq_update r a (ψ₁ _) 0, ← gerstenhaberOuter_eq_update r a (ψ₂ _) 0])
    (fun c φ ψ ↦ by
      ext a
      change φ (gerstenhaberOuter r a (c • ψ _)) = c • φ (gerstenhaberOuter r a (ψ _))
      rw [gerstenhaberOuter_eq_update r a (c • ψ _) 0, φ.map_update_smul,
        ← gerstenhaberOuter_eq_update r a (ψ _) 0]; rfl)

/-- Explicit formula for `TauCeti.gerstenhaberCompSlot`. -/
theorem gerstenhaberCompSlot_def (i j : ℕ) (r : Fin (i + 1))
    (φ : MultilinearMap (RingHom.id R) (fun _ : Fin (i + 1) ↦ A) A)
    (ψ : MultilinearMap (RingHom.id R) (fun _ : Fin (j + 1) ↦ A) A) (a : Fin ((i + 1) + j) → A) :
    gerstenhaberCompSlot i j r φ ψ a =
      φ (fun k : Fin (i + 1) ↦ if k < r then a (Fin.castAdd j k)
        else if k = r then ψ (fun s : Fin (j + 1) ↦ a ⟨r.1 + s.1, by omega⟩)
        else a (Fin.addNat k j)) := (rfl)

/-- Evaluation of `TauCeti.gerstenhaberCompSlot` on a tuple. -/
@[simp, grind =]
theorem gerstenhaberCompSlot_apply (i j : ℕ) (r : Fin (i + 1))
    (φ : MultilinearMap (RingHom.id R) (fun _ : Fin (i + 1) ↦ A) A)
    (ψ : MultilinearMap (RingHom.id R) (fun _ : Fin (j + 1) ↦ A) A) (a : Fin ((i + 1) + j) → A) :
    gerstenhaberCompSlot i j r φ ψ a =
      φ (fun k : Fin (i + 1) ↦ if k < r then a (Fin.castAdd j k)
        else if k = r then ψ (fun s : Fin (j + 1) ↦ a ⟨r.1 + s.1, by omega⟩)
        else a (Fin.addNat k j)) := (rfl)

/-- Gerstenhaber's circle product `φ ∘ ψ = ∑_{r : Fin (i + 1)} (-1)^(r * j) • (φ ∘ᵣ ψ)` on
positive-degree Hochschild cochains. -/
def gerstenhaberCircle (i j : ℕ) :
    MultilinearMap (RingHom.id R) (fun _ : Fin (i + 1) ↦ A) A →ₗ[R]
      MultilinearMap (RingHom.id R) (fun _ : Fin (j + 1) ↦ A) A →ₗ[R]
        MultilinearMap (RingHom.id R) (fun _ : Fin ((i + 1) + j) ↦ A) A :=
  ∑ r : Fin (i + 1), (-1 : ℤ) ^ ((r : ℕ) * j) • gerstenhaberCompSlot i j r

/-- Explicit sum definition of `TauCeti.gerstenhaberCircle`. -/
theorem gerstenhaberCircle_def (i j : ℕ) :
    gerstenhaberCircle (R := R) (A := A) i j =
      ∑ r : Fin (i + 1), (-1 : ℤ) ^ ((r : ℕ) * j) • gerstenhaberCompSlot i j r := (rfl)

/-- Evaluation of `TauCeti.gerstenhaberCircle` on cochains and a tuple. -/
@[simp, grind =]
theorem gerstenhaberCircle_apply (i j : ℕ)
    (φ : MultilinearMap (RingHom.id R) (fun _ : Fin (i + 1) ↦ A) A)
    (ψ : MultilinearMap (RingHom.id R) (fun _ : Fin (j + 1) ↦ A) A) (a : Fin ((i + 1) + j) → A) :
    gerstenhaberCircle i j φ ψ a =
      ∑ r : Fin (i + 1), (-1 : ℤ) ^ ((r : ℕ) * j) • gerstenhaberCompSlot i j r φ ψ a := by
  simp [gerstenhaberCircle_def]

private def gerstLeft {i j : ℕ} (φ : (Fin (i + 1) → A) →ₘₗ[R] A)
    (ψ : (Fin (j + 1) → A) →ₘₗ[R] A) (a : Fin ((i + 1) + (j + 1)) → A) : A :=
  ∑ r : Fin (i + 1), (-1 : ℤ) ^ ((r : ℕ) * j) • (a 0 * gerstenhaberCompSlot i j r φ ψ (Fin.tail a))

private def gerstRight {i j : ℕ} (φ : (Fin (i + 1) → A) →ₘₗ[R] A)
    (ψ : (Fin (j + 1) → A) →ₘₗ[R] A) (a : Fin ((i + 1) + (j + 1)) → A) : A :=
  ∑ r : Fin (i + 1), (-1 : ℤ) ^ ((r : ℕ) * j + (i + 1) + j + 1) •
    (gerstenhaberCompSlot i j r φ ψ (Fin.init a) * a (Fin.last ((i + 1) + j)))

private def gerstOffdiag {i j : ℕ} (φ : (Fin (i + 1) → A) →ₘₗ[R] A)
    (ψ : (Fin (j + 1) → A) →ₘₗ[R] A) (a : Fin ((i + 1) + (j + 1)) → A) : A :=
  ∑ p : Fin (i + 1) × Fin i, (-1 : ℤ) ^ ((p.1 : ℕ) * j +
      ((if (p.2 : ℕ) < (p.1 : ℕ) then (p.2 : ℕ) else (p.2 : ℕ) + j + 1) + 1)) •
    gerstenhaberCompSlot i j p.1 φ ψ (Fin.contractNth
      (if (p.2 : ℕ) < (p.1 : ℕ) then ⟨(p.2 : ℕ), by omega⟩
        else ⟨(p.2 : ℕ) + j + 1, by omega⟩ : Fin ((i + 1) + j)).castSucc (· * ·) a)

private def gerstInnerSum {i j : ℕ} (φ : (Fin (i + 1) → A) →ₘₗ[R] A)
    (ψ : (Fin (j + 1) → A) →ₘₗ[R] A) (a : Fin ((i + 1) + (j + 1)) → A) : A :=
  ∑ r : Fin (i + 1), ∑ s : Fin (j + 1), (-1 : ℤ) ^ ((r : ℕ) * (j + 1) + ((s : ℕ) + 1)) •
    φ (gerstenhaberOuter (j := j + 1) r a
      (ψ (Fin.contractNth s.castSucc (· * ·) (gerstenhaberInner (j := j + 1) r a))))

private def gerstEdgeL {i j : ℕ} (φ : (Fin (i + 1) → A) →ₘₗ[R] A)
    (ψ : (Fin (j + 1) → A) →ₘₗ[R] A) (a : Fin ((i + 1) + (j + 1)) → A) : A :=
  ∑ r : Fin (i + 1), (-1 : ℤ) ^ ((r : ℕ) * (j + 1)) • φ (gerstenhaberOuter (j := j + 1) r a
    (gerstenhaberInner (j := j + 1) r a 0 * ψ (Fin.tail (gerstenhaberInner (j := j + 1) r a))))

private def gerstEdgeR {i j : ℕ} (φ : (Fin (i + 1) → A) →ₘₗ[R] A)
    (ψ : (Fin (j + 1) → A) →ₘₗ[R] A) (a : Fin ((i + 1) + (j + 1)) → A) : A :=
  ∑ r : Fin (i + 1), (-1 : ℤ) ^ ((r : ℕ) * (j + 1) + (j + 2)) •
    φ (gerstenhaberOuter (j := j + 1) r a (ψ (Fin.init (gerstenhaberInner (j := j + 1) r a)) *
      gerstenhaberInner (j := j + 1) r a (Fin.last (j + 1))))

private lemma gerstenhaber_tail_eq {i j : ℕ} (r : Fin (i + 1))
    (ψ : (Fin (j + 1) → A) →ₘₗ[R] A) (a : Fin ((i + 1) + (j + 1)) → A) :
    let a' : Fin ((i + 2) + j) → A := a ∘ finCongr (by omega)
    Fin.tail (gerstenhaberOuter r.succ a' (ψ (gerstenhaberInner r.succ a'))) =
      gerstenhaberOuter r (Fin.tail a) (ψ (gerstenhaberInner r (Fin.tail a))) := by
  intro a'
  have hi : gerstenhaberInner r.succ a' = gerstenhaberInner r (Fin.tail a) :=
    funext fun _ ↦ congrArg a (Fin.ext (by simp; omega))
  funext k; dsimp [Fin.tail, gerstenhaberOuter, a']; rw [hi]
  split_ifs <;> simp only [Fin.lt_def, Fin.ext_iff, Fin.val_succ] at * <;> try omega
  · exact congrArg a (Fin.ext rfl)
  · exact congrArg a (Fin.ext (by simp; omega))

private lemma gerstenhaber_init_eq {i j : ℕ} (r : Fin (i + 1))
    (ψ : (Fin (j + 1) → A) →ₘₗ[R] A) (a : Fin ((i + 1) + (j + 1)) → A) :
    let a' : Fin ((i + 2) + j) → A := a ∘ finCongr (by omega)
    Fin.init (gerstenhaberOuter r.castSucc a' (ψ (gerstenhaberInner r.castSucc a'))) =
      gerstenhaberOuter r (Fin.init a) (ψ (gerstenhaberInner r (Fin.init a))) := by
  intro a'
  have hi : gerstenhaberInner r.castSucc a' = gerstenhaberInner r (Fin.init a) :=
    funext fun _ ↦ congrArg a (Fin.ext (by simp))
  funext k; dsimp [Fin.init, gerstenhaberOuter, a']; rw [hi]
  split_ifs <;> simp only [Fin.lt_def, Fin.ext_iff, Fin.val_castSucc] at * <;> try omega
  · exact congrArg a (Fin.ext rfl)
  · exact congrArg a (Fin.ext rfl)

private lemma gerstenhaber_contract_before {i j : ℕ} (r : Fin (i + 1)) (m : Fin i)
    (hmr : m.1 < r.1) (ψ : MultilinearMap (RingHom.id R) (fun _ : Fin (j + 1) ↦ A) A)
    (a : Fin ((i + 1) + (j + 1)) → A) :
    let a' : Fin ((i + 2) + j) → A := a ∘ finCongr (by omega)
    let b : Fin ((i + 1) + j) → A :=
      Fin.contractNth (⟨m.1, by omega⟩ : Fin ((i + 1) + j)).castSucc (· * ·) a
    Fin.contractNth m.castSucc.castSucc (· * ·)
        (gerstenhaberOuter r.succ a' (ψ (gerstenhaberInner r.succ a'))) =
      gerstenhaberOuter r b (ψ (gerstenhaberInner r b)) := by
  intro a' b
  have hi : gerstenhaberInner r.succ a' = gerstenhaberInner r b := funext fun _ ↦ by
    dsimp [gerstenhaberInner, a', b]; rw [Fin.contractNth_apply_of_gt _ _ _ _ (by simp; omega)]
    exact congrArg a (Fin.ext (by simp; omega))
  funext k; rw [← hi]; dsimp [gerstenhaberOuter, Fin.contractNth, a', b]
  split_ifs <;> simp only [Fin.lt_def, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at * <;>
    try omega
  · exact congrArg a (Fin.ext rfl)
  · rfl
  · exact congrArg a (Fin.ext rfl)
  · exact congrArg a (Fin.ext (by simp; omega))

private lemma gerstenhaber_contract_after {i j : ℕ} (r : Fin (i + 1)) (m : Fin i)
    (hrm : r.1 ≤ m.1) (ψ : MultilinearMap (RingHom.id R) (fun _ : Fin (j + 1) ↦ A) A)
    (a : Fin ((i + 1) + (j + 1)) → A) :
    let a' : Fin ((i + 2) + j) → A := a ∘ finCongr (by omega)
    let b : Fin ((i + 1) + j) → A :=
      Fin.contractNth (⟨m.1 + j + 1, by omega⟩ : Fin ((i + 1) + j)).castSucc (· * ·) a
    Fin.contractNth m.succ.castSucc (· * ·)
        (gerstenhaberOuter r.castSucc a' (ψ (gerstenhaberInner r.castSucc a'))) =
      gerstenhaberOuter r b (ψ (gerstenhaberInner r b)) := by
  intro a' b
  have hi : gerstenhaberInner r.castSucc a' = gerstenhaberInner r b := funext fun _ ↦ by
    dsimp [gerstenhaberInner, a', b]; rw [Fin.contractNth_apply_of_lt _ _ _ _ (by simp; omega)]
    exact congrArg a (Fin.ext rfl)
  funext k; rw [← hi]; dsimp [gerstenhaberOuter, Fin.contractNth, a', b]
  split_ifs <;> simp only [Fin.lt_def, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at * <;>
    try omega
  · exact congrArg a (Fin.ext rfl)
  · exact congrArg a (Fin.ext rfl)
  · exact congrArg₂ (· * ·) (congrArg a (Fin.ext (by simp))) (congrArg a (Fin.ext (by simp; omega)))
  · exact congrArg a (Fin.ext (by simp; omega))

private lemma gerstenhaber_contract_left_edge {i j : ℕ} (r : Fin (i + 1))
    (ψ : (Fin (j + 1) → A) →ₘₗ[R] A) (a : Fin ((i + 1) + (j + 1)) → A) :
    let a' : Fin ((i + 2) + j) → A := a ∘ finCongr (by omega)
    Fin.contractNth r.castSucc (· * ·)
        (gerstenhaberOuter r.succ a' (ψ (gerstenhaberInner r.succ a'))) =
      gerstenhaberOuter (j := j + 1) r a (gerstenhaberInner (j := j + 1) r a 0 *
        ψ (Fin.tail (gerstenhaberInner (j := j + 1) r a))) := by
  intro a'
  have hi : gerstenhaberInner r.succ a' = Fin.tail (gerstenhaberInner (j := j + 1) r a) :=
    funext fun _ ↦ congrArg a (Fin.ext (by simp; omega))
  funext k; rw [hi]; dsimp [gerstenhaberOuter, Fin.contractNth, a']
  split_ifs <;> simp only [Fin.lt_def, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at * <;>
    try omega
  · exact congrArg a (Fin.ext rfl)
  · exact congrArg (· * _) (congrArg a (Fin.ext (by simp; omega)))
  · exact congrArg a (Fin.ext (by simp; omega))

private lemma gerstenhaber_contract_right_edge {i j : ℕ} (r : Fin (i + 1))
    (ψ : (Fin (j + 1) → A) →ₘₗ[R] A) (a : Fin ((i + 1) + (j + 1)) → A) :
    let a' : Fin ((i + 2) + j) → A := a ∘ finCongr (by omega)
    Fin.contractNth r.castSucc (· * ·)
        (gerstenhaberOuter r.castSucc a' (ψ (gerstenhaberInner r.castSucc a'))) =
      gerstenhaberOuter (j := j + 1) r a (ψ (Fin.init (gerstenhaberInner (j := j + 1) r a)) *
        gerstenhaberInner (j := j + 1) r a (Fin.last (j + 1))) := by
  intro a'
  have hi : gerstenhaberInner r.castSucc a' = Fin.init (gerstenhaberInner (j := j + 1) r a) :=
    funext fun _ ↦ congrArg a (Fin.ext (by simp))
  funext k; rw [hi]; dsimp [gerstenhaberOuter, Fin.contractNth, a']
  split_ifs <;> simp only [Fin.lt_def, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at * <;>
    try omega
  · exact congrArg a (Fin.ext rfl)
  · exact congrArg (_ * ·) (congrArg a (Fin.ext (by simp; omega)))
  · exact congrArg a (Fin.ext (by simp; omega))

private lemma gerstenhaber_contract_inside {i j : ℕ} (r : Fin (i + 1)) (s : Fin (j + 1))
    (ψ : (Fin (j + 1) → A) →ₘₗ[R] A) (a : Fin ((i + 1) + (j + 1)) → A) :
    let b : Fin ((i + 1) + j) → A :=
      Fin.contractNth (⟨r.1 + s.1, by omega⟩ : Fin ((i + 1) + j)).castSucc (· * ·) a
    gerstenhaberOuter r b (ψ (gerstenhaberInner r b)) = gerstenhaberOuter (j := j + 1) r a
      (ψ (Fin.contractNth s.castSucc (· * ·) (gerstenhaberInner (j := j + 1) r a))) := by
  intro b
  have hi : gerstenhaberInner r b =
      Fin.contractNth s.castSucc (· * ·) (gerstenhaberInner (j := j + 1) r a) := by
    funext t; dsimp [gerstenhaberInner, b, Fin.contractNth]; split_ifs <;> try omega
    · exact congrArg a (Fin.ext rfl)
    · exact congrArg (a ⟨r.1 + t.1, _⟩ * ·) (congrArg a (Fin.ext (by simp; omega)))
    · exact congrArg a (Fin.ext (by simp; omega))
  funext k; rw [hi]; dsimp [gerstenhaberOuter, b]
  split_ifs with h1 h2
  · rw [Fin.contractNth_apply_of_lt _ _ _ _ (by simp; omega)]; exact congrArg a (Fin.ext rfl)
  · rfl
  · rw [Fin.contractNth_apply_of_gt _ _ _ _ (by
      have : r.1 < k.1 := lt_of_le_of_ne (not_lt.1 h1) (Ne.symm (by simpa [Fin.ext_iff] using h2))
      simp; omega)]
    exact congrArg a (Fin.ext (by simp; omega))

private lemma gerstenhaber_circle_coboundary_right {i j : ℕ} (φ : (Fin (i + 1) → A) →ₘₗ[R] A)
    (ψ : (Fin (j + 1) → A) →ₘₗ[R] A) (a : Fin ((i + 1) + (j + 1)) → A) :
    gerstenhaberCircle i (j + 1) φ (hochschildBimoduleCoboundary R A A (j + 1) ψ) a =
      gerstEdgeL φ ψ a + gerstInnerSum φ ψ a + gerstEdgeR φ ψ a := by
  rw [gerstenhaberCircle_apply]
  have hslot (r : Fin (i + 1)) :
      gerstenhaberCompSlot i (j + 1) r φ (hochschildBimoduleCoboundary R A A (j + 1) ψ) a =
        φ (gerstenhaberOuter (j := j + 1) r a (gerstenhaberInner (j := j + 1) r a 0 *
          ψ (Fin.tail (gerstenhaberInner (j := j + 1) r a)))) +
        (∑ s : Fin (j + 1), (-1 : ℤ) ^ ((s : ℕ) + 1) • φ (gerstenhaberOuter (j := j + 1) r a
          (ψ (Fin.contractNth s.castSucc (· * ·) (gerstenhaberInner (j := j + 1) r a))))) +
        (-1 : ℤ) ^ (j + 2) • φ (gerstenhaberOuter (j := j + 1) r a
          (ψ (Fin.init (gerstenhaberInner (j := j + 1) r a)) *
            gerstenhaberInner (j := j + 1) r a (Fin.last (j + 1)))) := by
    change φ (gerstenhaberOuter (j := j + 1) r a
      (hochschildBimoduleCoboundary R A A (j + 1) ψ (gerstenhaberInner (j := j + 1) r a))) = _
    rw [hochschildBimoduleCoboundary_apply_eq_add_sum_add]; simp only [smul_eq_mul, op_smul_eq_mul]
    let g : A →+ A :=
      { toFun := fun x ↦ φ (gerstenhaberOuter (j := j + 1) r a x)
        map_zero' := by rw [gerstenhaberOuter_eq_update (j := j + 1) r a 0 0, φ.map_update_zero]
        map_add' := fun x y ↦ by
          rw [gerstenhaberOuter_eq_update (j := j + 1) r a (x + y) 0, φ.map_update_add,
            ← gerstenhaberOuter_eq_update (j := j + 1) r a x 0,
            ← gerstenhaberOuter_eq_update (j := j + 1) r a y 0] }
    change g _ = _; rw [map_add, map_add, map_sum, map_zsmul]
    simp only [map_zsmul, g, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  simp_rw [hslot, smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_smul, ← pow_add]; rfl

private lemma gerstenhaber_coboundary_circle_lhs {i j : ℕ} (φ : (Fin (i + 1) → A) →ₘₗ[R] A)
    (ψ : (Fin (j + 1) → A) →ₘₗ[R] A) (a : Fin ((i + 1) + (j + 1)) → A) :
    hochschildBimoduleCoboundary R A A ((i + 1) + j) (gerstenhaberCircle i j φ ψ) a =
      gerstLeft φ ψ a + gerstOffdiag φ ψ a + gerstInnerSum φ ψ a + gerstRight φ ψ a := by
  have hcirc : gerstenhaberCircle i j φ ψ =
      ∑ r : Fin (i + 1), (-1 : ℤ) ^ ((r : ℕ) * j) • gerstenhaberCompSlot i j r φ ψ :=
    MultilinearMap.ext fun _ ↦ by simp [gerstenhaberCircle_apply]
  rw [hcirc, map_sum]
  simp only [map_zsmul, sum_apply, smul_apply, hochschildBimoduleCoboundary_apply_eq_add_sum_add,
    smul_eq_mul, op_smul_eq_mul, smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_smul,
    ← pow_add]
  have hsplit (r : Fin (i + 1)) :
      ∑ k : Fin ((i + 1) + j), (-1 : ℤ) ^ ((r : ℕ) * j + ((k : ℕ) + 1)) •
          gerstenhaberCompSlot i j r φ ψ (Fin.contractNth k.castSucc (· * ·) a) =
      (∑ m : Fin i, (-1 : ℤ) ^ ((r : ℕ) * j +
            ((if (m : ℕ) < (r : ℕ) then (m : ℕ) else (m : ℕ) + j + 1) + 1)) •
          gerstenhaberCompSlot i j r φ ψ (Fin.contractNth
            (if (m : ℕ) < (r : ℕ) then ⟨(m : ℕ), by omega⟩
              else ⟨(m : ℕ) + j + 1, by omega⟩ : Fin ((i + 1) + j)).castSucc (· * ·) a)) +
      ∑ s : Fin (j + 1), (-1 : ℤ) ^ ((r : ℕ) * (j + 1) + ((s : ℕ) + 1)) •
        φ (gerstenhaberOuter (j := j + 1) r a
          (ψ (Fin.contractNth s.castSucc (· * ·) (gerstenhaberInner (j := j + 1) r a)))) := by
    rw [← Fintype.sum_equiv (gerstenhaberSplitEquiv i j r) _ _ (fun _ ↦ rfl), Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl fun m _ ↦ ?_; dsimp [gerstenhaberSplitEquiv]; split_ifs <;> rfl
    · refine Finset.sum_congr rfl fun s _ ↦ ?_; dsimp [gerstenhaberSplitEquiv]
      rw [show (r : ℕ) * j + ((r : ℕ) + (s : ℕ) + 1) = (r : ℕ) * (j + 1) + ((s : ℕ) + 1) by ring,
        gerstenhaberCompSlot_apply]
      exact congrArg _ (congrArg φ (gerstenhaber_contract_inside r s ψ a))
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hpair : ∑ r : Fin (i + 1), ∑ m : Fin i, (-1 : ℤ) ^ ((r : ℕ) * j +
        ((if (m : ℕ) < (r : ℕ) then (m : ℕ) else (m : ℕ) + j + 1) + 1)) •
      gerstenhaberCompSlot i j r φ ψ (Fin.contractNth
        (if (m : ℕ) < (r : ℕ) then ⟨(m : ℕ), by omega⟩
          else ⟨(m : ℕ) + j + 1, by omega⟩ : Fin ((i + 1) + j)).castSucc (· * ·) a) =
      gerstOffdiag φ ψ a := by rw [gerstOffdiag, Fintype.sum_prod_type]
  have hright : ∑ r : Fin (i + 1), (-1 : ℤ) ^ ((r : ℕ) * j + ((i + 1) + j + 1)) •
      (gerstenhaberCompSlot i j r φ ψ (Fin.init a) * a (Fin.last ((i + 1) + j))) =
      gerstRight φ ψ a := Finset.sum_congr rfl fun r _ ↦ by
    rw [show (r : ℕ) * j + ((i + 1) + j + 1) = (r : ℕ) * j + (i + 1) + j + 1 by omega]
  rw [hpair, hright]
  change gerstLeft φ ψ a + (gerstOffdiag φ ψ a + gerstInnerSum φ ψ a) + gerstRight φ ψ a = _
  abel

private lemma gerstenhaber_circle_coboundary_left_head {i j : ℕ} (φ : (Fin (i + 1) → A) →ₘₗ[R] A)
    (ψ : (Fin (j + 1) → A) →ₘₗ[R] A) (a : Fin ((i + 1) + (j + 1)) → A) :
    let a' : Fin ((i + 2) + j) → A := a ∘ finCongr (by omega)
    ∑ u : Fin (i + 2), (-1 : ℤ) ^ (j + (u : ℕ) * j) •
        (gerstenhaberOuter u a' (ψ (gerstenhaberInner u a')) 0 *
          φ (Fin.tail (gerstenhaberOuter u a' (ψ (gerstenhaberInner u a'))))) =
      (-1 : ℤ) ^ j • (hochschildCupProd (j + 1) (i + 1) ψ φ).domDomCongr
        (finCongr (Nat.add_comm (j + 1) (i + 1))) a + gerstLeft φ ψ a := by
  intro a'; rw [Fin.sum_univ_succ]; congr 1
  · simp only [Fin.val_zero, zero_mul, add_zero, MultilinearMap.domDomCongr_apply,
      hochschildCupProd_apply]
    refine congrArg _ (congrArg₂ (· * ·) ?_ (congrArg φ (funext fun k ↦ ?_)))
    · rw [gerstenhaberOuter]; simp only [lt_self_iff_false, ↓reduceIte]
      exact congrArg ψ (funext fun _ ↦ congrArg a (Fin.ext (by simp)))
    · rw [Fin.tail, gerstenhaberOuter]
      have h1 : ¬ k.succ < (0 : Fin (i + 2)) := not_lt.2 (Fin.zero_le _)
      have h2 : k.succ ≠ (0 : Fin (i + 2)) := Fin.succ_ne_zero k
      simp only [h1, h2, ↓reduceIte]; exact congrArg a (Fin.ext (by simp; omega))
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hsign : (-1 : ℤ) ^ (j + (r.succ : ℕ) * j) = (-1 : ℤ) ^ ((r : ℕ) * j) := by
      apply neg_one_pow_eq_of_mod_two; simp only [Fin.val_succ, add_mul, one_mul]; omega
    rw [hsign, gerstenhaber_tail_eq r ψ a]
    have h0 : gerstenhaberOuter r.succ a' (ψ (gerstenhaberInner r.succ a')) 0 = a 0 := by
      rw [gerstenhaberOuter]; have hpos : (0 : Fin (i + 2)) < r.succ := Fin.succ_pos r
      simp only [hpos, ↓reduceIte]; exact congrArg a (Fin.ext rfl)
    rw [h0]; rfl

private lemma gerstenhaber_circle_coboundary_left_last {i j : ℕ} (φ : (Fin (i + 1) → A) →ₘₗ[R] A)
    (ψ : (Fin (j + 1) → A) →ₘₗ[R] A) (a : Fin ((i + 1) + (j + 1)) → A) :
    let a' : Fin ((i + 2) + j) → A := a ∘ finCongr (by omega)
    ∑ u : Fin (i + 2), (-1 : ℤ) ^ (j + (u : ℕ) * j + (i + 2)) •
        (φ (Fin.init (gerstenhaberOuter u a' (ψ (gerstenhaberInner u a')))) *
          gerstenhaberOuter u a' (ψ (gerstenhaberInner u a')) (Fin.last (i + 1))) =
      gerstRight φ ψ a + (-1 : ℤ) ^ (i * (j + 1)) • hochschildCupProd (i + 1) (j + 1) φ ψ a := by
  intro a'; rw [Fin.sum_univ_castSucc]; congr 1
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hsign : (-1 : ℤ) ^ (j + (r.castSucc : ℕ) * j + (i + 2)) =
        (-1 : ℤ) ^ ((r : ℕ) * j + (i + 1) + j + 1) := by
      apply neg_one_pow_eq_of_mod_two; simp only [Fin.val_castSucc]; omega
    rw [hsign, gerstenhaber_init_eq r ψ a]
    have hlast : gerstenhaberOuter r.castSucc a' (ψ (gerstenhaberInner r.castSucc a'))
        (Fin.last (i + 1)) = a (Fin.last ((i + 1) + j)) := by
      rw [gerstenhaberOuter]
      have h1 : ¬ Fin.last (i + 1) < r.castSucc := not_lt.2 (Fin.le_last r.castSucc)
      have h2 : Fin.last (i + 1) ≠ r.castSucc := (Fin.castSucc_lt_last r).ne'
      simp only [h1, h2, ↓reduceIte]; exact congrArg a (Fin.ext (by simp))
    rw [hlast]; rfl
  · have hsign : (-1 : ℤ) ^ (j + ((Fin.last (i + 1) : Fin (i + 2)) : ℕ) * j + (i + 2)) =
        (-1 : ℤ) ^ (i * (j + 1)) := by
      apply neg_one_pow_eq_of_mod_two
      simp only [Fin.val_last, add_mul, mul_add, one_mul, mul_one]; omega
    rw [hsign, hochschildCupProd_apply]
    refine congrArg _ (congrArg₂ (· * ·) (congrArg φ (funext fun k ↦ ?_)) ?_)
    · rw [Fin.init, gerstenhaberOuter]
      have hlt : k.castSucc < Fin.last (i + 1) := Fin.castSucc_lt_last k
      simp only [hlt, ↓reduceIte]; exact congrArg a (Fin.ext rfl)
    · rw [gerstenhaberOuter]; simp only [lt_self_iff_false, ↓reduceIte]
      exact congrArg ψ (funext fun _ ↦ congrArg a (Fin.ext rfl))

private lemma gerstenhaber_circle_coboundary_left_inner {i j : ℕ} (φ : (Fin (i + 1) → A) →ₘₗ[R] A)
    (ψ : (Fin (j + 1) → A) →ₘₗ[R] A) (a : Fin ((i + 1) + (j + 1)) → A) :
    let a' : Fin ((i + 2) + j) → A := a ∘ finCongr (by omega)
    ∑ u : Fin (i + 2), ∑ c : Fin (i + 1), (-1 : ℤ) ^ (j + (u : ℕ) * j + ((c : ℕ) + 1)) •
        φ (Fin.contractNth c.castSucc (· * ·)
          (gerstenhaberOuter u a' (ψ (gerstenhaberInner u a')))) =
      gerstOffdiag φ ψ a - gerstEdgeL φ ψ a - gerstEdgeR φ ψ a := by
  intro a'
  let F : Fin (i + 2) × Fin (i + 1) → A := fun p ↦
    (-1 : ℤ) ^ (j + (p.1 : ℕ) * j + ((p.2 : ℕ) + 1)) •
      φ (Fin.contractNth p.2.castSucc (· * ·)
        (gerstenhaberOuter p.1 a' (ψ (gerstenhaberInner p.1 a'))))
  change ∑ u : Fin (i + 2), ∑ c : Fin (i + 1), F (u, c) = _
  rw [← Fintype.sum_prod_type', ← Fintype.sum_equiv (gerstenhaberDoubleEquiv i) _ _ (fun _ ↦ rfl),
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  have h1 : ∑ p : Fin (i + 1) × Fin i, F (gerstenhaberDoubleEquiv i (Sum.inl p)) =
      gerstOffdiag φ ψ a := Finset.sum_congr rfl fun ⟨r, m⟩ _ ↦ by
    dsimp [F, gerstenhaberDoubleEquiv]; by_cases hmr : (m : ℕ) < (r : ℕ)
    · simp only [hmr, ↓reduceIte]
      have hsign : (-1 : ℤ) ^ (j + ((r : ℕ) + 1) * j + ((m : ℕ) + 1)) =
          (-1 : ℤ) ^ ((r : ℕ) * j + ((m : ℕ) + 1)) := by
        apply neg_one_pow_eq_of_mod_two; rw [add_mul, one_mul]; omega
      rw [Fin.val_succ, Fin.val_castSucc, hsign, gerstenhaber_contract_before r m hmr ψ a]; rfl
    · simp only [hmr, ↓reduceIte]
      have hsign : (-1 : ℤ) ^ (j + (r : ℕ) * j + ((m : ℕ) + 1 + 1)) =
          (-1 : ℤ) ^ ((r : ℕ) * j + ((m : ℕ) + j + 1 + 1)) := by
        apply neg_one_pow_eq_of_mod_two; omega
      rw [Fin.val_castSucc, Fin.val_succ, hsign,
        gerstenhaber_contract_after r m (not_lt.1 hmr) ψ a]; rfl
  have h2 : ∑ r : Fin (i + 1), F (gerstenhaberDoubleEquiv i (Sum.inr (Sum.inl r))) =
      -gerstEdgeL φ ψ a := by
    rw [gerstEdgeL, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_; dsimp [F, gerstenhaberDoubleEquiv]
    have hsign : (-1 : ℤ) ^ (j + ((r : ℕ) + 1) * j + ((r : ℕ) + 1)) =
        -((-1 : ℤ) ^ ((r : ℕ) * (j + 1))) := by
      symm; apply neg_neg_one_pow_eq_of_mod_two; rw [add_mul, mul_add, one_mul, mul_one]; omega
    rw [hsign, neg_smul, gerstenhaber_contract_left_edge r ψ a]
  have h3 : ∑ r : Fin (i + 1), F (gerstenhaberDoubleEquiv i (Sum.inr (Sum.inr r))) =
      -gerstEdgeR φ ψ a := by
    rw [gerstEdgeR, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_; dsimp [F, gerstenhaberDoubleEquiv]
    have hsign : (-1 : ℤ) ^ (j + (r : ℕ) * j + ((r : ℕ) + 1)) =
        -((-1 : ℤ) ^ ((r : ℕ) * (j + 1) + (j + 2))) := by
      symm; apply neg_neg_one_pow_eq_of_mod_two; rw [mul_add, mul_one]; omega
    rw [hsign, neg_smul, gerstenhaber_contract_right_edge r ψ a]
  rw [h1, h2, h3]; abel

private lemma gerstenhaber_circle_coboundary_left {i j : ℕ} (φ : (Fin (i + 1) → A) →ₘₗ[R] A)
    (ψ : (Fin (j + 1) → A) →ₘₗ[R] A) (a : Fin ((i + 1) + (j + 1)) → A) :
    (-1 : ℤ) ^ j • ((gerstenhaberCircle (i + 1) j
        (hochschildBimoduleCoboundary R A A (i + 1) φ) ψ).domDomCongr (finCongr (by omega))) a =
      (-1 : ℤ) ^ j • (hochschildCupProd (j + 1) (i + 1) ψ φ).domDomCongr
        (finCongr (Nat.add_comm (j + 1) (i + 1))) a +
      gerstLeft φ ψ a + gerstOffdiag φ ψ a - gerstEdgeL φ ψ a - gerstEdgeR φ ψ a +
      gerstRight φ ψ a + (-1 : ℤ) ^ (i * (j + 1)) • hochschildCupProd (i + 1) (j + 1) φ ψ a := by
  let a' : Fin ((i + 2) + j) → A := a ∘ finCongr (by omega)
  have hcomp (u : Fin (i + 2)) :
      gerstenhaberCompSlot (i + 1) j u (hochschildBimoduleCoboundary R A A (i + 1) φ) ψ a' =
        gerstenhaberOuter u a' (ψ (gerstenhaberInner u a')) 0 *
          φ (Fin.tail (gerstenhaberOuter u a' (ψ (gerstenhaberInner u a')))) +
        ∑ c : Fin (i + 1), (-1 : ℤ) ^ ((c : ℕ) + 1) •
          φ (Fin.contractNth c.castSucc (· * ·)
            (gerstenhaberOuter u a' (ψ (gerstenhaberInner u a')))) +
        (-1 : ℤ) ^ (i + 2) •
          (φ (Fin.init (gerstenhaberOuter u a' (ψ (gerstenhaberInner u a')))) *
            gerstenhaberOuter u a' (ψ (gerstenhaberInner u a')) (Fin.last (i + 1))) := by
    change hochschildBimoduleCoboundary R A A (i + 1) φ
      (gerstenhaberOuter u a' (ψ (gerstenhaberInner u a'))) = _
    rw [hochschildBimoduleCoboundary_apply_eq_add_sum_add]; simp only [smul_eq_mul, op_smul_eq_mul]
  rw [MultilinearMap.domDomCongr_apply, gerstenhaberCircle_apply, Finset.smul_sum]
  simp_rw [smul_smul, ← pow_add]
  change ∑ u : Fin (i + 2), (-1 : ℤ) ^ (j + (u : ℕ) * j) •
      gerstenhaberCompSlot (i + 1) j u
        (hochschildBimoduleCoboundary R A A (i + 1) φ) ψ a' = _
  simp_rw [hcomp, smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_smul, ← pow_add]
  rw [gerstenhaber_circle_coboundary_left_head, gerstenhaber_circle_coboundary_left_inner,
    gerstenhaber_circle_coboundary_left_last]; abel

/-- Gerstenhaber's chain-level coboundary identity for the circle product:
`δ(φ ∘ ψ) = φ ∘ δψ + (-1)ʲ • (δφ ∘ ψ) - (-1)^(i * (j + 1)) • (φ ⌣ ψ) - (-1)ʲ • (ψ ⌣ φ)`. -/
theorem hochschildBimoduleCoboundary_gerstenhaberCircle (i j : ℕ)
    (φ : MultilinearMap (RingHom.id R) (fun _ : Fin (i + 1) ↦ A) A)
    (ψ : MultilinearMap (RingHom.id R) (fun _ : Fin (j + 1) ↦ A) A) :
    hochschildBimoduleCoboundary R A A ((i + 1) + j) (gerstenhaberCircle i j φ ψ) =
      gerstenhaberCircle i (j + 1) φ (hochschildBimoduleCoboundary R A A (j + 1) ψ) +
        (-1 : ℤ) ^ j • (gerstenhaberCircle (i + 1) j
            (hochschildBimoduleCoboundary R A A (i + 1) φ) ψ).domDomCongr (finCongr (by omega)) -
        (-1 : ℤ) ^ (i * (j + 1)) • hochschildCupProd (i + 1) (j + 1) φ ψ -
        (-1 : ℤ) ^ j • (hochschildCupProd (j + 1) (i + 1) ψ φ).domDomCongr
          (finCongr (Nat.add_comm (j + 1) (i + 1))) := by
  ext a; simp only [sub_apply, add_apply, smul_apply]
  rw [gerstenhaber_coboundary_circle_lhs, gerstenhaber_circle_coboundary_right,
    gerstenhaber_circle_coboundary_left]
  abel

/-- Gerstenhaber's homotopy on positive-degree cocycles: the graded commutator of the cup product
of two cocycles `φ ∈ Zⁱ⁺¹(A, A)` and `ψ ∈ Zʲ⁺¹(A, A)` is the Hochschild coboundary of
`(-1)^(i * (j + 1) + 1) • (φ ∘ ψ)`. -/
theorem hochschildCupProd_sub_comm_eq_coboundary_gerstenhaberCircle (i j : ℕ)
    {φ : MultilinearMap (RingHom.id R) (fun _ : Fin (i + 1) ↦ A) A}
    {ψ : MultilinearMap (RingHom.id R) (fun _ : Fin (j + 1) ↦ A) A}
    (hφ : hochschildBimoduleCoboundary R A A (i + 1) φ = 0)
    (hψ : hochschildBimoduleCoboundary R A A (j + 1) ψ = 0) :
    hochschildCupProd (i + 1) (j + 1) φ ψ -
        (-1 : ℤ) ^ ((i + 1) * (j + 1)) • (hochschildCupProd (j + 1) (i + 1) ψ φ).domDomCongr
          (finCongr (Nat.add_comm (j + 1) (i + 1))) =
      hochschildBimoduleCoboundary R A A ((i + 1) + j)
        ((-1 : ℤ) ^ (i * (j + 1) + 1) • gerstenhaberCircle i j φ ψ) := by
  rw [map_zsmul, hochschildBimoduleCoboundary_gerstenhaberCircle, hφ, hψ, map_zero, map_zero,
    LinearMap.zero_apply]
  have hzero : (0 : MultilinearMap (RingHom.id R) (fun _ : Fin ((i + 2) + j) ↦ A) A).domDomCongr
      (finCongr (by omega : (i + 2) + j = (i + 1) + (j + 1))) = 0 := MultilinearMap.ext fun _ ↦ rfl
  rw [hzero, smul_zero, add_zero, zero_sub, smul_sub, smul_neg, smul_smul, smul_smul,
    ← pow_add, ← pow_add]
  have hs1 : (-1 : ℤ) ^ (i * (j + 1) + 1 + i * (j + 1)) = -1 := by
    rw [neg_one_pow_eq_of_mod_two (b := 1) (by omega), pow_one]
  have hs2 : (-1 : ℤ) ^ (i * (j + 1) + 1 + j) = (-1 : ℤ) ^ ((i + 1) * (j + 1)) := by
    apply neg_one_pow_eq_of_mod_two; have : (i + 1) * (j + 1) = i * (j + 1) + j + 1 := by ring
    omega
  rw [hs1, hs2, neg_one_smul, neg_neg]

end Gerstenhaber

section GradedCommutativity

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

namespace hochschildBimoduleCohomology

/-- Graded commutativity of the cup product on Hochschild cohomology `H*(A, A)` in all degrees:
`[φ] ⌣ [ψ] = (-1)^(i * j) • cast ([ψ] ⌣ [φ])`. -/
theorem cupProd_comm (i j : ℕ) (x : hochschildBimoduleCohomology R A A i)
    (y : hochschildBimoduleCohomology R A A j) :
    cupProd (R := R) (A := A) i j x y =
      (-1 : ℤ) ^ (i * j) •
        cast (R := R) (A := A) (M := A) (Nat.add_comm j i) (cupProd (R := R) (A := A) j i y x) := by
  obtain ⟨φ, rfl⟩ := mk_surjective x; obtain ⟨ψ, rfl⟩ := mk_surjective y
  cases i with
  | zero =>
    simp only [zero_mul, pow_zero, one_smul, cupProd_mk_mk, cast_mk]
    exact congrArg (mk (R := R) (A := A) (M := A))
      (Subtype.ext (hochschildCupProd_zero_left_comm φ.2 ψ.1))
  | succ i =>
    cases j with
    | zero =>
      simp only [mul_zero, pow_zero, one_smul, cupProd_mk_mk, cast_mk]
      exact congrArg (mk (R := R) (A := A) (M := A))
        (Subtype.ext (hochschildCupProd_zero_right_comm φ.1 ψ.2))
    | succ j =>
      simp only [cupProd_mk_mk, cast_mk, ← map_zsmul]; rw [mk_eq_mk_iff]
      have hhom := hochschildCupProd_sub_comm_eq_coboundary_gerstenhaberCircle i j
        ((mem_hochschildBimoduleCocycles_iff).1 φ.2) ((mem_hochschildBimoduleCocycles_iff).1 ψ.2)
      exact (mem_hochschildBimoduleCoboundaries_succ_iff).2
        ⟨(-1 : ℤ) ^ (i * (j + 1) + 1) • gerstenhaberCircle i j φ.1 ψ.1, hhom.symm⟩

/-- Graded anticommutativity of the cup product on `H¹(A, A)`: `x ⌣ y = -(y ⌣ x)`. -/
theorem cupProd_one_one_comm (x y : hochschildBimoduleCohomology R A A 1) :
    cupProd (R := R) (A := A) 1 1 x y = -cupProd (R := R) (A := A) 1 1 y x := by
  simpa using cupProd_comm 1 1 x y

/-- Swapping the two degree-`1` factors inside `cupProd 1 2 x (cupProd 1 1 z y)` negates the
result. -/
theorem cupProd_one_two_swap (x y z : hochschildBimoduleCohomology R A A 1) :
    cupProd (R := R) (A := A) 1 2 x (cupProd (R := R) (A := A) 1 1 z y) =
      -cupProd (R := R) (A := A) 1 2 x (cupProd (R := R) (A := A) 1 1 y z) := by
  rw [cupProd_one_one_comm z y, map_neg]

end hochschildBimoduleCohomology
end GradedCommutativity

/-! ### Concrete nontriviality witnesses -/

section Nontrivial
namespace hochschildBimoduleCohomology

/-- For any nontrivial commutative `R`-algebra `A`, `H⁰(A, A)` is nontrivial. -/
theorem nontrivial_zero_of_comm {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [Nontrivial A] : Nontrivial (hochschildBimoduleCohomology R A A 0) := by
  let c := MultilinearMap.constOfIsEmpty (RingHom.id R) (fun _ : Fin 0 ↦ A) (1 : A)
  have hc : c ∈ hochschildBimoduleCocycles R A A 0 := by
    rw [mem_hochschildBimoduleCocycles_iff, hochschildBimoduleCoboundary_constOfIsEmpty_eq_zero_iff]
    intro x; simp [smul_eq_mul, mul_comm]
  refine ⟨⟨mk (R := R) (A := A) (M := A) ⟨c, hc⟩, 0, fun h ↦ ?_⟩⟩
  rw [mk_eq_zero_iff, hochschildBimoduleCoboundaries_zero, Submodule.mem_bot] at h
  have h0 := DFunLike.congr_fun h Fin.elim0; simp [c] at h0

/-- Concrete witness: `H⁰(ℚ, ℚ)` is nontrivial. -/
theorem nontrivial_rat_zero : Nontrivial (hochschildBimoduleCohomology ℚ ℚ ℚ 0) :=
  nontrivial_zero_of_comm

/-- Concrete witness: `H¹(ℚ[X], ℚ[X])` is nontrivial, witnessed by `Polynomial.derivative`. -/
theorem nontrivial_polynomial_rat_one :
    Nontrivial (hochschildBimoduleCohomology ℚ (Polynomial ℚ) (Polynomial ℚ) 1) := by
  let D : BimoduleDerivation ℚ (Polynomial ℚ) (Polynomial ℚ) :=
    { toLinearMap := Polynomial.derivative, map_one_eq_zero' := Polynomial.derivative_one
      leibniz' := fun p q ↦ by
        simp only [Polynomial.derivative_mul, smul_eq_mul, op_smul_eq_mul]; ring }
  refine ⟨⟨D.toHochschildCohomology, 0, fun h ↦ ?_⟩⟩
  rw [BimoduleDerivation.toHochschildCohomology_def, mk_eq_zero_iff,
    mem_hochschildBimoduleCoboundaries_succ_iff] at h
  obtain ⟨ψ, hψ⟩ := h
  have hconst : ψ = MultilinearMap.constOfIsEmpty (RingHom.id ℚ)
      (fun _ : Fin 0 ↦ Polynomial ℚ) (ψ Fin.elim0) :=
    MultilinearMap.ext fun a ↦ by simp [Subsingleton.elim a Fin.elim0]
  have hX := DFunLike.congr_fun hψ (fun _ : Fin 1 ↦ Polynomial.X)
  rw [hconst, hochschildBimoduleCoboundary_constOfIsEmpty,
    BimoduleDerivation.coe_toHochschildCocycle_apply] at hX
  simp only [smul_eq_mul, op_smul_eq_mul, mul_comm (Polynomial.X : Polynomial ℚ), sub_self] at hX
  exact zero_ne_one (hX.trans Polynomial.derivative_X)

/-- Concrete witness: `H²(ℚ[X₀, X₁], ℚ[X₀, X₁])` is nontrivial, witnessed by the cup product
`[∂/∂X₀] ⌣ [∂/∂X₁] ≠ 0`. -/
theorem nontrivial_mvPolynomial_rat_two :
    Nontrivial
      (hochschildBimoduleCohomology ℚ (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ) 2) := by
  let mkDer (i : Fin 2) :
      BimoduleDerivation ℚ (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ) :=
    { toLinearMap := (MvPolynomial.pderiv (R := ℚ) i).toLinearMap
      map_one_eq_zero' := Derivation.map_one_eq_zero _
      leibniz' := fun p q ↦ by
        simp only [Derivation.coeFn_coe, Derivation.leibniz, smul_eq_mul, op_smul_eq_mul]; ring }
  let D₀ := mkDer 0; let D₁ := mkDer 1
  refine ⟨⟨cupProd (R := ℚ) (A := MvPolynomial (Fin 2) ℚ) 1 1
    D₀.toHochschildCohomology D₁.toHochschildCohomology, 0, fun h ↦ ?_⟩⟩
  rw [BimoduleDerivation.toHochschildCohomology_def, BimoduleDerivation.toHochschildCohomology_def,
    cupProd_mk_mk, mk_eq_zero_iff, mem_hochschildBimoduleCoboundaries_succ_iff] at h
  obtain ⟨ψ, hψ⟩ := h
  let e := MultilinearMap.ofSubsingleton (RingHom.id ℚ)
    (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ) (0 : Fin 1)
  let f := e.symm ψ; have hf : e f = ψ := e.apply_symm_apply ψ
  let X0 : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0
  let X1 : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 1
  have h01 := DFunLike.congr_fun hψ ![X0, X1]; have h10 := DFunLike.congr_fun hψ ![X1, X0]
  rw [← hf] at h01 h10; rw [hochschildBimoduleCoboundary_ofSubsingleton] at h01 h10
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, op_smul_eq_mul] at h01 h10
  have hsym : X0 * f X1 - f (X0 * X1) + f X0 * X1 = X1 * f X0 - f (X1 * X0) + f X1 * X0 := by
    rw [mul_comm X0 X1]; ring
  have hEq :
      D₀ (![X0, X1] (Fin.castAdd 1 (0 : Fin 1))) * D₁ (![X0, X1] (Fin.natAdd 1 (0 : Fin 1))) =
      D₀ (![X1, X0] (Fin.castAdd 1 (0 : Fin 1))) * D₁ (![X1, X0] (Fin.natAdd 1 (0 : Fin 1))) :=
    h01.symm.trans (hsym.trans h10)
  have hv0 : D₀ X0 = 1 := MvPolynomial.pderiv_X_self 0
  have hv1 : D₁ X1 = 1 := MvPolynomial.pderiv_X_self 1
  have hv01 : D₀ X1 = 0 := MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)
  rw [show (Fin.castAdd 1 (0 : Fin 1) : Fin 2) = 0 from rfl,
    show (Fin.natAdd 1 (0 : Fin 1) : Fin 2) = 1 from rfl] at hEq
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hv0, hv1, hv01, mul_one, zero_mul] at hEq
  exact one_ne_zero hEq

end hochschildBimoduleCohomology
end Nontrivial
end Hochschild

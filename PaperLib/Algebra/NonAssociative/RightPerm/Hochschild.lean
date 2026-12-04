module

public import PaperLib.Algebra.NonAssociative.RightPerm.Basic
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import TauCeti.Algebra.Homology.ModuleCat.Basic
public import TauCeti.RingTheory.HochschildCohomology.Coboundary
import Mathlib.Tactic.Abel
import TauCeti.Algebra.BigOperators.AlternatingSum
import TauCeti.Data.Fin.Tuple.Basic

/-!
# Non-Unital Bimodules and Hochschild Cohomology

This module develops non-unital bimodules and Hochschild cohomology for arbitrary associative
non-unital `R`-algebras over a commutative ring `R`:

1. **Non-unital bimodules (`NonUnitalBimodule`)**:
   an `R`-module `M` equipped with `R`-bilinear left and right actions `(lact, ract)` over a
   non-unital associative `R`-algebra `E` satisfying `(a * b) · m = a · (b · m)`,
   `m · (a * b) = (m · a) · b`, and `a · (m · b) = (a · m) · b`, together with the regular bimodule
   `NonUnitalBimodule.self` and the forgetful functor `RightPermBimodule.toNonUnitalBimodule`.
2. **Non-unital Hochschild cochain complex and cohomology**:
   the coface operators `nonUnitalHochschildCoface`, the coboundary `nonUnitalHochschildCoboundary`,
   the cosimplicial identities and square-zero theorem
   `nonUnitalHochschildCoboundary_comp_nonUnitalHochschildCoboundary`, the categorical cochain
   complex `nonUnitalHochschildCochainComplex`, and cohomology `nonUnitalHochschildCohomology` with
   `nonUnitalHochschildCohomology.mk`, `mk_surjective`, and `mk_eq_zero_iff`.

## Main declarations

- `NonUnitalBimodule`, `NonUnitalBimodule.self`, `RightPermBimodule.toNonUnitalBimodule`:
  non-unital associative bimodules and canonical instances.
- `nonUnitalHochschildCoface`, `nonUnitalHochschildCoboundary`,
  `nonUnitalHochschildCoboundary_apply`,
  `nonUnitalHochschildCoboundary_comp_nonUnitalHochschildCoboundary`:
  Hochschild cofaces, coboundary, and square-zero identity in the non-unital bimodule setting.
- `nonUnitalHochschildCochainComplex`, `nonUnitalHochschildCocycles`,
  `nonUnitalHochschildCoboundaries`, `nonUnitalHochschildCohomology`,
  `nonUnitalHochschildCohomology.mk`, `nonUnitalHochschildCohomology.mk_surjective`,
  `nonUnitalHochschildCohomology.mk_eq_zero_iff`:
  categorical complex and concrete cocycle/coboundary presentation of non-unital Hochschild
  cohomology.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u v w

/-! ### Non-unital bimodules and Hochschild cohomology -/

/-- A bimodule over a non-unital associative `R`-algebra `E` is an `R`-module `M` equipped with
`R`-bilinear left and right actions `lact : E →ₗ[R] M →ₗ[R] M` and `ract : M →ₗ[R] E →ₗ[R] M`
satisfying `(a * b) · m = a · (b · m)`, `m · (a * b) = (m · a) · b`, and
`a · (m · b) = (a · m) · b`. -/
@[ext]
structure NonUnitalBimodule (R : Type u) (E : Type v) (M : Type w) [CommRing R] [NonUnitalRing E]
    [Module R E] [IsScalarTower R E E] [SMulCommClass R E E] [AddCommGroup M] [Module R M] where
  /-- Left `R`-bilinear action `E × M → M`. -/
  lact : E →ₗ[R] M →ₗ[R] M
  /-- Right `R`-bilinear action `M × E → M`. -/
  ract : M →ₗ[R] E →ₗ[R] M
  /-- Left associativity: `(a * b) · m = a · (b · m)`. -/
  mul_lact (a b : E) (m : M) : lact (a * b) m = lact a (lact b m)
  /-- Right associativity: `m · (a * b) = (m · a) · b`. -/
  ract_mul (m : M) (a b : E) : ract m (a * b) = ract (ract m a) b
  /-- Middle associativity: `a · (m · b) = (a · m) · b`. -/
  lact_ract (a : E) (m : M) (b : E) : lact a (ract m b) = ract (lact a m) b

namespace NonUnitalBimodule

variable (R : Type u) (E : Type v) [CommRing R] [NonUnitalRing E] [Module R E]
  [IsScalarTower R E E] [SMulCommClass R E E]

/-- Every non-unital associative `R`-algebra `E` is a bimodule over itself via multiplication. -/
def self : NonUnitalBimodule R E E where
  lact := LinearMap.mul R E
  ract := LinearMap.mul R E
  mul_lact a b m := mul_assoc a b m
  ract_mul m a b := (mul_assoc m a b).symm
  lact_ract a m b := (mul_assoc a m b).symm

@[simp, grind =]
theorem self_lact_apply (a b : E) : (self R E).lact a b = a * b := rfl

@[simp, grind =]
theorem self_ract_apply (a b : E) : (self R E).ract a b = a * b := rfl

end NonUnitalBimodule

namespace RightPermBimodule

variable {R : Type u} {A : Type v} {M : Type w} [CommRing R] [RightPermRing A]
  [RightPermModule R A] [AddCommGroup M] [Module R M]

/-- Forget the right-commutativity axioms of a right Perm bimodule to view it as a bimodule
over the underlying non-unital associative algebra. -/
def toNonUnitalBimodule (B : RightPermBimodule R A M) : NonUnitalBimodule R A M where
  lact := B.lact
  ract := B.ract
  mul_lact := B.mul_lact
  ract_mul m a b := (B.ract_mul m a b).symm
  lact_ract a m b := (B.lact_ract a m b).symm

@[simp, grind =]
theorem toNonUnitalBimodule_lact (B : RightPermBimodule R A M) :
    B.toNonUnitalBimodule.lact = B.lact := rfl

@[simp, grind =]
theorem toNonUnitalBimodule_ract (B : RightPermBimodule R A M) :
    B.toNonUnitalBimodule.ract = B.ract := rfl

end RightPermBimodule

section NonUnitalHochschild

variable (R : Type u) (E : Type v) (M : Type w) [CommRing R] [NonUnitalRing E] [Module R E]
  [IsScalarTower R E E] [SMulCommClass R E E] [AddCommGroup M] [Module R M]

/-- The `i`-th Hochschild coface map on `n`-cochains of a non-unital associative `R`-algebra `E`
with coefficients in a `NonUnitalBimodule R E M`. -/
def nonUnitalHochschildCoface (B : NonUnitalBimodule R E M) (n : ℕ) (i : Fin (n + 2)) :
    MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ E) M →ₗ[R]
      MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ E) M :=
  Fin.cases
    ({ toFun := fun ψ ↦
        { toFun := fun a ↦ B.lact (a 0) (ψ (Fin.tail a))
          map_update_add' := fun a k x y ↦ by
            cases k using Fin.cases with
            | zero =>
              have hx : Fin.tail (Function.update a 0 (x + y)) = Fin.tail a := by
                ext j; simp [Fin.tail]
              have hy : Fin.tail (Function.update a 0 x) = Fin.tail a := by
                ext j; simp [Fin.tail]
              have hz : Fin.tail (Function.update a 0 y) = Fin.tail a := by
                ext j; simp [Fin.tail]
              simp [hx, hy, hz]
            | succ k =>
              have ht (z : E) :
                  Fin.tail (Function.update a k.succ z) = Function.update (Fin.tail a) k z := by
                ext j; simp [Fin.tail, Function.update_apply]
              simp [Function.update_of_ne (Fin.succ_ne_zero k).symm, ht]
          map_update_smul' := fun a k r x ↦ by
            cases k using Fin.cases with
            | zero =>
              have hx : Fin.tail (Function.update a 0 (r • x)) = Fin.tail a := by
                ext j; simp [Fin.tail]
              have hy : Fin.tail (Function.update a 0 x) = Fin.tail a := by
                ext j; simp [Fin.tail]
              simp [hx, hy]
            | succ k =>
              have ht (z : E) :
                  Fin.tail (Function.update a k.succ z) = Function.update (Fin.tail a) k z := by
                ext j; simp [Fin.tail, Function.update_apply]
              simp [Function.update_of_ne (Fin.succ_ne_zero k).symm, ht] }
       map_add' := fun ψ₁ ψ₂ ↦ by ext a; simp
       map_smul' := fun r ψ ↦ by ext a; simp })
    (Fin.lastCases
      ({ toFun := fun ψ ↦
          { toFun := fun a ↦ B.ract (ψ (Fin.init a)) (a (Fin.last n))
            map_update_add' := fun a k x y ↦ by
              cases k using Fin.lastCases with
              | last =>
                have hi (z : E) : Fin.init (Function.update a (Fin.last n) z) = Fin.init a := by
                  ext j; simp [Fin.init]
                simp [hi]
              | cast k =>
                have hi (z : E) :
                    Fin.init (Function.update a k.castSucc z) =
                      Function.update (Fin.init a) k z := by
                  ext j; simp [Fin.init, Function.update_apply]
                simp [Function.update_of_ne k.castSucc_lt_last.ne', hi]
            map_update_smul' := fun a k r x ↦ by
              cases k using Fin.lastCases with
              | last =>
                have hi (z : E) : Fin.init (Function.update a (Fin.last n) z) = Fin.init a := by
                  ext j; simp [Fin.init]
                simp [hi]
              | cast k =>
                have hi (z : E) :
                    Fin.init (Function.update a k.castSucc z) =
                      Function.update (Fin.init a) k z := by
                  ext j; simp [Fin.init, Function.update_apply]
                simp [Function.update_of_ne k.castSucc_lt_last.ne', hi] }
         map_add' := fun ψ₁ ψ₂ ↦ by ext a; simp
         map_smul' := fun r ψ ↦ by ext a; simp })
      (match n with
      | 0 => fun j ↦ j.elim0
      | _ + 1 => fun j ↦ TauCeti.hochschildCoface R E M j.castSucc))
    i

variable {R E M}

@[simp]
theorem nonUnitalHochschildCoface_zero_apply (B : NonUnitalBimodule R E M) {n : ℕ}
    (ψ : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ E) M) (a : Fin (n + 1) → E) :
    nonUnitalHochschildCoface R E M B n 0 ψ a = B.lact (a 0) (ψ (Fin.tail a)) := rfl

@[simp]
theorem nonUnitalHochschildCoface_last_apply (B : NonUnitalBimodule R E M) {n : ℕ}
    (ψ : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ E) M) (a : Fin (n + 1) → E) :
    nonUnitalHochschildCoface R E M B n (Fin.last (n + 1)) ψ a =
      B.ract (ψ (Fin.init a)) (a (Fin.last n)) := by
  rw [nonUnitalHochschildCoface.eq_def, ← Fin.succ_last, Fin.cases_succ, Fin.lastCases_last]; rfl

@[simp]
theorem nonUnitalHochschildCoface_castSucc_succ_apply (B : NonUnitalBimodule R E M) {n : ℕ}
    (j : Fin n) (ψ : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ E) M) (a : Fin (n + 1) → E) :
    nonUnitalHochschildCoface R E M B n j.castSucc.succ ψ a =
      ψ (Fin.contractNth j.castSucc (· * ·) a) := by
  cases n with
  | zero => exact j.elim0
  | succ n =>
    rw [nonUnitalHochschildCoface.eq_def, Fin.cases_succ, Fin.lastCases_castSucc]
    simp

private theorem coe_nonUnitalHochschildCoface (B : NonUnitalBimodule R E M) {n : ℕ}
    (i : Fin (n + 2)) (ψ : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ E) M) :
    ⇑(nonUnitalHochschildCoface R E M B n i ψ) =
      TauCeti.hochschildBimoduleCofaceFun (fun e m ↦ B.lact e m)
        (fun e m ↦ B.ract m e) ψ i := by
  funext a
  induction i using Fin.cases with
  | zero => simp
  | succ i =>
    induction i using Fin.lastCases with
    | last =>
      rw [Fin.succ_last, nonUnitalHochschildCoface_last_apply,
        TauCeti.hochschildBimoduleCofaceFun_last]
    | cast j =>
      rw [nonUnitalHochschildCoface_castSucc_succ_apply,
        TauCeti.hochschildBimoduleCofaceFun_castSucc_succ]

/-- Cosimplicial identity `∂_{j+1} ∘ ∂ᵢ = ∂ᵢ ∘ ∂_j` for `i ≤ j` in non-unital bimodule
Hochschild cohomology. -/
theorem nonUnitalHochschildCoface_nonUnitalHochschildCoface (B : NonUnitalBimodule R E M)
    {n : ℕ} {i j : Fin (n + 2)} (hij : i ≤ j)
    (ψ : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ E) M) :
    nonUnitalHochschildCoface R E M B (n + 1) j.succ
        (nonUnitalHochschildCoface R E M B n i ψ) =
      nonUnitalHochschildCoface R E M B (n + 1) i.castSucc
        (nonUnitalHochschildCoface R E M B n j ψ) :=
  MultilinearMap.coe_injective <| by
    simp only [coe_nonUnitalHochschildCoface]
    exact TauCeti.hochschildBimoduleCofaceFun_hochschildBimoduleCofaceFun ψ
      (fun a b m ↦ B.mul_lact a b m) (fun a b m ↦ B.ract_mul m a b)
      (fun a b m ↦ B.lact_ract a m b) hij

variable (R E M)

/-- The degree-`n` Hochschild coboundary `δⁿ : Cⁿ(E, M) →ₗ[R] Cⁿ⁺¹(E, M)` for a non-unital
associative `R`-algebra `E` with coefficients in a `NonUnitalBimodule R E M`. -/
def nonUnitalHochschildCoboundary (B : NonUnitalBimodule R E M) (n : ℕ) :
    MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ E) M →ₗ[R]
      MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ E) M :=
  ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • nonUnitalHochschildCoface R E M B n i

variable {R E M}

@[simp]
theorem nonUnitalHochschildCoboundary_apply (B : NonUnitalBimodule R E M) {n : ℕ}
    (ψ : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ E) M) (a : Fin (n + 1) → E) :
    nonUnitalHochschildCoboundary R E M B n ψ a =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • nonUnitalHochschildCoface R E M B n i ψ a := by
  simp [nonUnitalHochschildCoboundary]

/-- Explicit expansion of `nonUnitalHochschildCoboundary` as left action, alternating inner
contractions, and right action. -/
theorem nonUnitalHochschildCoboundary_apply_eq (B : NonUnitalBimodule R E M) {n : ℕ}
    (ψ : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ E) M) (a : Fin (n + 1) → E) :
    nonUnitalHochschildCoboundary R E M B n ψ a =
      B.lact (a 0) (ψ (Fin.tail a)) +
        ∑ j : Fin n, (-1 : ℤ) ^ ((j : ℕ) + 1) •
          ψ (Fin.contractNth j.castSucc (· * ·) a) +
        (-1 : ℤ) ^ (n + 1) • B.ract (ψ (Fin.init a)) (a (Fin.last n)) := by
  rw [nonUnitalHochschildCoboundary_apply, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp [add_assoc]

/-- The non-unital bimodule Hochschild coboundary squares to zero in every degree. -/
@[simp]
theorem nonUnitalHochschildCoboundary_nonUnitalHochschildCoboundary (B : NonUnitalBimodule R E M)
    (n : ℕ) (ψ : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ E) M) :
    nonUnitalHochschildCoboundary R E M B (n + 1)
      (nonUnitalHochschildCoboundary R E M B n ψ) = 0 := by
  ext a
  have h : nonUnitalHochschildCoboundary R E M B n ψ =
      ∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) • nonUnitalHochschildCoface R E M B n j ψ := by
    simp [nonUnitalHochschildCoboundary]
  rw [nonUnitalHochschildCoboundary_apply, zero_apply, h]
  simp only [map_sum, map_zsmul, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply]
  exact TauCeti.sum_neg_one_pow_smul_sum_neg_one_pow_smul_eq_zero
    (fun i j ↦ nonUnitalHochschildCoface R E M B (n + 1) i
      (nonUnitalHochschildCoface R E M B n j ψ) a)
    fun i j hij ↦ by simp only [nonUnitalHochschildCoface_nonUnitalHochschildCoface B hij]

theorem nonUnitalHochschildCoboundary_comp_nonUnitalHochschildCoboundary
    (B : NonUnitalBimodule R E M) (n : ℕ) :
    (nonUnitalHochschildCoboundary R E M B (n + 1)).comp
      (nonUnitalHochschildCoboundary R E M B n) = 0 :=
  LinearMap.ext (nonUnitalHochschildCoboundary_nonUnitalHochschildCoboundary B n)

variable (R E M)

/-- The non-unital bimodule Hochschild cochain complex `C⁰ → C¹ → C² → ⋯` in `ModuleCat R`. -/
def nonUnitalHochschildCochainComplex (B : NonUnitalBimodule R E M) :
    CochainComplex (ModuleCat.{max v w} R) ℕ :=
  CochainComplex.of
    (fun n ↦ ModuleCat.of R (MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ E) M))
    (fun n ↦ ModuleCat.ofHom (nonUnitalHochschildCoboundary R E M B n))
    (fun n ↦ ModuleCat.hom_ext
      (nonUnitalHochschildCoboundary_comp_nonUnitalHochschildCoboundary B n))

/-- Identification of the degree-`n` object of `nonUnitalHochschildCochainComplex`. -/
def nonUnitalHochschildCochainComplexXIso (B : NonUnitalBimodule R E M) (n : ℕ) :
    (nonUnitalHochschildCochainComplex R E M B).X n ≅
      ModuleCat.of R (MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ E) M) :=
  Iso.refl _

@[reassoc, elementwise]
theorem nonUnitalHochschildCochainComplex_d (B : NonUnitalBimodule R E M) (n : ℕ) :
    (nonUnitalHochschildCochainComplex R E M B).d n (n + 1) ≫
        (nonUnitalHochschildCochainComplexXIso R E M B (n + 1)).hom =
      (nonUnitalHochschildCochainComplexXIso R E M B n).hom ≫
        ModuleCat.ofHom (nonUnitalHochschildCoboundary R E M B n) := by
  simp [nonUnitalHochschildCochainComplex, nonUnitalHochschildCochainComplexXIso]

/-- Direct differential identity for `nonUnitalHochschildCochainComplex`. -/
theorem nonUnitalHochschildCochainComplex_d_eq (B : NonUnitalBimodule R E M) (n : ℕ) :
    (nonUnitalHochschildCochainComplex R E M B).d n (n + 1) =
      ModuleCat.ofHom (nonUnitalHochschildCoboundary R E M B n) := by
  simp [nonUnitalHochschildCochainComplex]

/-- Degree-`n` non-unital Hochschild cocycles `Zⁿ(E, M) := ker δⁿ`. -/
def nonUnitalHochschildCocycles (B : NonUnitalBimodule R E M) (n : ℕ) :
    Submodule R (MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ E) M) :=
  LinearMap.ker (nonUnitalHochschildCoboundary R E M B n)

variable {R E M} in
@[simp, grind =]
theorem mem_nonUnitalHochschildCocycles_iff (B : NonUnitalBimodule R E M) {n : ℕ}
    (ψ : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ E) M) :
    ψ ∈ nonUnitalHochschildCocycles R E M B n ↔
      nonUnitalHochschildCoboundary R E M B n ψ = 0 :=
  LinearMap.mem_ker

/-- Degree-`n` non-unital Hochschild coboundaries (`⊥` in degree `0`, `range δⁿ` in degree
`n + 1`). -/
def nonUnitalHochschildCoboundaries (B : NonUnitalBimodule R E M) :
    (n : ℕ) → Submodule R (MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ E) M)
  | 0 => ⊥
  | n + 1 => LinearMap.range (nonUnitalHochschildCoboundary R E M B n)

@[simp]
theorem nonUnitalHochschildCoboundaries_zero (B : NonUnitalBimodule R E M) :
    nonUnitalHochschildCoboundaries R E M B 0 = ⊥ := rfl

@[simp]
theorem nonUnitalHochschildCoboundaries_succ (B : NonUnitalBimodule R E M) (n : ℕ) :
    nonUnitalHochschildCoboundaries R E M B (n + 1) =
      LinearMap.range (nonUnitalHochschildCoboundary R E M B n) := rfl

/-- Degree-`n` non-unital bimodule Hochschild cohomology `HHⁿ(E, M)`. -/
abbrev nonUnitalHochschildCohomology (B : NonUnitalBimodule R E M) (n : ℕ) :
    ModuleCat.{max v w} R :=
  (nonUnitalHochschildCochainComplex R E M B).homology n

theorem mem_nonUnitalHochschildCocycles_iff_complex (B : NonUnitalBimodule R E M) (n : ℕ)
    (ψ : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ E) M) :
    ψ ∈ nonUnitalHochschildCocycles R E M B n ↔
      (nonUnitalHochschildCochainComplex R E M B).d n (n + 1)
        ((nonUnitalHochschildCochainComplexXIso R E M B n).inv ψ) = 0 := by
  rw [mem_nonUnitalHochschildCocycles_iff,
    (nonUnitalHochschildCochainComplex R E M B).moduleCat_d_inv_eq_zero_iff
      (nonUnitalHochschildCoboundary R E M B)
      (nonUnitalHochschildCochainComplex_d R E M B)]

theorem mem_nonUnitalHochschildCoboundaries_iff_complex (B : NonUnitalBimodule R E M)
    (n : ℕ) (ψ : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ E) M) :
    ψ ∈ nonUnitalHochschildCoboundaries R E M B n ↔
      ∃ y : (nonUnitalHochschildCochainComplex R E M B).X ((ComplexShape.up ℕ).prev n),
        (nonUnitalHochschildCochainComplex R E M B).d ((ComplexShape.up ℕ).prev n) n y =
          (nonUnitalHochschildCochainComplexXIso R E M B n).inv ψ :=
  (nonUnitalHochschildCochainComplex R E M B).moduleCat_mem_iff_exists_d_eq_inv
    (nonUnitalHochschildCoboundaries R E M B)
    (nonUnitalHochschildCoboundary R E M B)
    (nonUnitalHochschildCochainComplex_d R E M B)
    (nonUnitalHochschildCoboundaries_zero R E M B)
    (nonUnitalHochschildCoboundaries_succ R E M B) n ψ

namespace nonUnitalHochschildCohomology

/-- The cohomology class of a non-unital Hochschild cocycle. -/
def mk (B : NonUnitalBimodule R E M) (n : ℕ) :
    nonUnitalHochschildCocycles R E M B n →ₗ[R]
      nonUnitalHochschildCohomology R E M B n :=
  (nonUnitalHochschildCochainComplex R E M B).moduleCatCohomologyClassOfIso
    (fun n ↦ MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ E) M)
    (nonUnitalHochschildCocycles R E M B)
    (nonUnitalHochschildCochainComplexXIso R E M B)
    (mem_nonUnitalHochschildCocycles_iff_complex R E M B) n

theorem mk_surjective (B : NonUnitalBimodule R E M) (n : ℕ) :
    Function.Surjective (mk R E M B n) :=
  (nonUnitalHochschildCochainComplex R E M B).moduleCatCohomologyClassOfIso_surjective
    (fun n ↦ MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ E) M)
    (nonUnitalHochschildCocycles R E M B)
    (nonUnitalHochschildCochainComplexXIso R E M B)
    (mem_nonUnitalHochschildCocycles_iff_complex R E M B) n

@[simp]
theorem mk_eq_zero_iff (B : NonUnitalBimodule R E M) (n : ℕ)
    (ψ : nonUnitalHochschildCocycles R E M B n) :
    mk R E M B n ψ = 0 ↔
      (ψ : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ E) M) ∈
        nonUnitalHochschildCoboundaries R E M B n :=
  (nonUnitalHochschildCochainComplex R E M B).moduleCatCohomologyClassOfIso_eq_zero_iff
    (fun n ↦ MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ E) M)
    (nonUnitalHochschildCocycles R E M B)
    (nonUnitalHochschildCoboundaries R E M B)
    (nonUnitalHochschildCochainComplexXIso R E M B)
    (mem_nonUnitalHochschildCocycles_iff_complex R E M B)
    (mem_nonUnitalHochschildCoboundaries_iff_complex R E M B) n ψ

theorem mk_eq_mk_iff (B : NonUnitalBimodule R E M) (n : ℕ)
    (ψ₁ ψ₂ : nonUnitalHochschildCocycles R E M B n) :
    mk R E M B n ψ₁ = mk R E M B n ψ₂ ↔
      (ψ₁ : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ E) M) - ψ₂ ∈
        nonUnitalHochschildCoboundaries R E M B n :=
  (nonUnitalHochschildCochainComplex R E M B).moduleCatCohomologyClassOfIso_eq_iff
    (fun n ↦ MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ E) M)
    (nonUnitalHochschildCocycles R E M B)
    (nonUnitalHochschildCoboundaries R E M B)
    (nonUnitalHochschildCochainComplexXIso R E M B)
    (mem_nonUnitalHochschildCocycles_iff_complex R E M B)
    (mem_nonUnitalHochschildCoboundaries_iff_complex R E M B) n ψ₁ ψ₂

end nonUnitalHochschildCohomology

end NonUnitalHochschild

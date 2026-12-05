module

public import PaperLib.RepresentationTheory.HeckeAlgebra.QuiverHecke.DividedDifference
public import Mathlib.Algebra.RingQuot

import TauCeti.Algebra.RingQuot
import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient

/-!
# The Kostant–Kumar Nil-Hecke Algebra, Polynomial Faithfulness, and Free Basis

This module constructs the Kostant–Kumar nil-Hecke algebra $\mathrm{NH}_n(R)$
(`PaperLib.NilHeckeAlgebra R n`) over an arbitrary commutative ring $R$ by generators and
relations, equips it with its canonical internal $\mathbb{Z}$-grading (`deg x_i = 2`,
`deg t_r = -2`) and reversal anti-involution, proves its commutation calculus and faithful
polynomial representation on `MvPolynomial (Fin n) R`, and establishes the Kostant–Kumar free basis
theorems over $R$ and over $R[X_0, \dots, X_{n-1}]$. All results are proved under standard Lean
axioms.

## Main definitions

* `PaperLib.NilHeckeAlgebra.Gen`, `PaperLib.NilHeckeAlgebra.Rel`, `PaperLib.NilHeckeAlgebra`,
  `PaperLib.NilHeckeAlgebra.mkAlgHom`, `PaperLib.NilHeckeAlgebra.x`, `PaperLib.NilHeckeAlgebra.t`,
  `PaperLib.NilHeckeAlgebra.lift`: generator-and-relation presentation and universal property of
  $\mathrm{NH}_n(R)$.
* `PaperLib.NilHeckeAlgebra.Gen.deg`, `PaperLib.NilHeckeAlgebra.freeGrade`,
  `PaperLib.NilHeckeAlgebra.grading`, `PaperLib.NilHeckeAlgebra.instGradedAlgebraGrading`,
  `PaperLib.NilHeckeAlgebra.reverseHom`, `PaperLib.NilHeckeAlgebra.reverse`: canonical internal
  $\mathbb{Z}$-grading and involutive multiplication-reversal isomorphism.
* `PaperLib.NilHeckeAlgebra.dotSubalgebra`, `PaperLib.NilHeckeAlgebra.polyHom`,
  `PaperLib.NilHeckeAlgebra.tw`, `PaperLib.NilHeckeAlgebra.polyRep`: polynomial subalgebra
  homomorphism, Matsumoto reduced-word crossings $t_w$, and polynomial representation.
* `PaperLib.NilHeckeAlgebra.basisElem`, `PaperLib.NilHeckeAlgebra.basisMonomialTw`,
  `PaperLib.NilHeckeAlgebra.polyDecompEquiv`, `PaperLib.NilHeckeAlgebra.basisTw`: Kostant–Kumar
  free bases over $R$ and over $R[X_0, \dots, X_{n-1}]$.

## Main results

* `PaperLib.NilHeckeAlgebra.hom_ext`, `PaperLib.NilHeckeAlgebra.ringHom_ext`: uniqueness of
  algebra and ring homomorphisms out of `PaperLib.NilHeckeAlgebra R n`.
* `PaperLib.NilHeckeAlgebra.isInternal_grading`: internal $\mathbb{Z}$-grading decomposition of
  `PaperLib.NilHeckeAlgebra R n`.
* `PaperLib.NilHeckeAlgebra.t_mul_polyHom`, `PaperLib.NilHeckeAlgebra.tw_mul_of_length_add`,
  `PaperLib.NilHeckeAlgebra.tw_mul_eq_zero_of_length_lt`: nil-Hecke dot-crossing commutation and
  Matsumoto crossing multiplication rules.
* `PaperLib.NilHeckeAlgebra.linearIndependent_basisElem`,
  `PaperLib.NilHeckeAlgebra.polyRep_injective`, `PaperLib.NilHeckeAlgebra.polyHom_injective`,
  `PaperLib.NilHeckeAlgebra.existsUnique_polyDecomp`,
  `PaperLib.NilHeckeAlgebra.finrank_polyModule`: faithfulness of the polynomial representation and
  the Kostant–Kumar free basis theorems.

## References

* Bertram Kostant and Shrawan Kumar, *The nil Hecke ring and cohomology of G/P for a Kac–Moody
  group G*, Adv. Math. 62 (1986), no. 3, 187–237, `doi:10.1016/0001-8708(86)90101-5`.
* Mikhail Khovanov and Aaron D. Lauda, *A diagrammatic approach to categorification of quantum
  groups I*, Represent. Theory 13 (2009), 309–347, `doi:10.1090/s1088-4165-09-00346-x`.
* Raphaël Rouquier, *2-Kac–Moody algebras*, preprint (2008), `arXiv:0812.5023`.

## Tags

nil-Hecke algebra, divided-difference operator, Kostant–Kumar, Khovanov–Lauda, quiver Hecke
-/

public section

namespace PaperLib

open scoped DirectSum IsMulCommutative
open TauCeti TauCeti.BraidGroup CoxeterSystem MulOpposite PaperLib.MvPolynomial

namespace NilHeckeAlgebra

/-! ### 1. Generator Alphabet, Defining Relations & Quotient Algebra -/

/-- Generator alphabet of $\mathrm{NH}_n(R)$: dots `x i` (`i : Fin n`) and crossings `t r`
(`r : Fin (n - 1)`). -/
inductive Gen (n : ℕ) : Type
  /-- Polynomial dot generator on strand `i`. -/
  | x (i : Fin n)
  /-- Divided-difference crossing generator between strands `r` and `r + 1`. -/
  | t (r : Fin (n - 1))

/-- Explicit decidable equality on `NilHeckeAlgebra.Gen n`. -/
@[instance_reducible, instance] def instDecidableEqGen (n : ℕ) : DecidableEq (Gen n)
  | .x i, .x j => match decEq i j with
    | isTrue h => isTrue (congrArg Gen.x h)
    | isFalse h => isFalse fun heq ↦ h (by injection heq)
  | .t r, .t s => match decEq r s with
    | isTrue h => isTrue (congrArg Gen.t h)
    | isFalse h => isFalse fun heq ↦ h (by injection heq)
  | .x _, .t _ => isFalse fun h ↦ by injection h
  | .t _, .x _ => isFalse fun h ↦ by injection h

/-- Internal $\mathbb{Z}$-degree on generators of $\mathrm{NH}_n(R)$ (`deg x = 2`, `deg t = -2`). -/
def Gen.deg {n : ℕ} : Gen n → ℤ
  | .x _ => 2
  | .t _ => -2

/-- Every dot generator `Gen.x i` has internal degree `2`. -/
@[simp, grind =] lemma Gen.deg_x {n : ℕ} (i : Fin n) : (Gen.x i).deg = 2 := (rfl)

/-- Every crossing generator `Gen.t r` has internal degree `-2`. -/
@[simp, grind =] lemma Gen.deg_t {n : ℕ} (r : Fin (n - 1)) : (Gen.t r).deg = -2 := (rfl)

/-- Defining relations of $\mathrm{NH}_n(R)$ on `FreeAlgebra R (Gen n)`. -/
inductive Rel (R : Type*) [CommRing R] (n : ℕ) :
    FreeAlgebra R (Gen n) → FreeAlgebra R (Gen n) → Prop
  /-- Polynomial dots pairwise commute: `x_i x_j = x_j x_i`. -/
  | x_comm (i j : Fin n) :
      Rel R n (FreeAlgebra.ι R (Gen.x i) * FreeAlgebra.ι R (Gen.x j))
        (FreeAlgebra.ι R (Gen.x j) * FreeAlgebra.ι R (Gen.x i))
  /-- Crossings square to zero: `t_r^2 = 0`. -/
  | t_sq (r : Fin (n - 1)) : Rel R n (FreeAlgebra.ι R (Gen.t r) * FreeAlgebra.ι R (Gen.t r)) 0
  /-- Type-$A_{n-1}$ Coxeter braid relations on crossings `t_r`. -/
  | t_braid (r s : Fin (n - 1)) :
      Rel R n (((braidWord (CoxeterMatrix.A (n - 1)) r s).map (fun u ↦
          FreeAlgebra.ι R (Gen.t u))).prod)
        (((braidWord (CoxeterMatrix.A (n - 1)) s r).map (fun u ↦
          FreeAlgebra.ι R (Gen.t u))).prod)
  /-- First dot-crossing commutator relation `t_r x_r - x_{r+1} t_r = 1`. -/
  | t_x_strand (r : Fin (n - 1)) :
      Rel R n (FreeAlgebra.ι R (Gen.t r) * FreeAlgebra.ι R (Gen.x (strand r)) -
        FreeAlgebra.ι R (Gen.x (strandSucc r)) * FreeAlgebra.ι R (Gen.t r)) 1
  /-- Second dot-crossing commutator relation `x_r t_r - t_r x_{r+1} = 1`. -/
  | x_strand_t (r : Fin (n - 1)) :
      Rel R n (FreeAlgebra.ι R (Gen.x (strand r)) * FreeAlgebra.ι R (Gen.t r) -
        FreeAlgebra.ι R (Gen.t r) * FreeAlgebra.ι R (Gen.x (strandSucc r))) 1
  /-- Distant dot-crossing commutation `t_r x_i = x_i t_r` for `i ∉ {r, r + 1}`. -/
  | t_x_of_ne (r : Fin (n - 1)) (i : Fin n) (hi₁ : i ≠ strand r) (hi₂ : i ≠ strandSucc r) :
      Rel R n (FreeAlgebra.ι R (Gen.t r) * FreeAlgebra.ι R (Gen.x i))
        (FreeAlgebra.ι R (Gen.x i) * FreeAlgebra.ι R (Gen.t r))

end NilHeckeAlgebra

/-- The Kostant–Kumar nil-Hecke algebra $\mathrm{NH}_n(R)$ of degree `n` over a commutative ring
`R`, defined as `RingQuot (NilHeckeAlgebra.Rel R n)`. -/
@[expose] def NilHeckeAlgebra (R : Type*) [CommRing R] (n : ℕ) : Type _ :=
  RingQuot (NilHeckeAlgebra.Rel R n)

namespace NilHeckeAlgebra

section Instances

/-- Ring structure on `NilHeckeAlgebra R n`. -/
instance instRing {R : Type*} [CommRing R] {n : ℕ} : Ring (NilHeckeAlgebra R n) :=
  inferInstanceAs (Ring (RingQuot (Rel R n)))

/-- Inhabited instance on `NilHeckeAlgebra R n`. -/
instance instInhabited {R : Type*} [CommRing R] {n : ℕ} : Inhabited (NilHeckeAlgebra R n) :=
  inferInstanceAs (Inhabited (RingQuot (Rel R n)))

/-- Algebra structure on `NilHeckeAlgebra R n` over any commutative semiring `S` under `R`,
registered at lower priority `900` to avoid `Algebra R (NilHeckeAlgebra R n)` diamonds with
`instAlgebra`. -/
instance (priority := 900) instAlgebra' {R S : Type*} [CommRing R] [CommSemiring S] [Algebra S R]
    {n : ℕ} : Algebra S (NilHeckeAlgebra R n) := inferInstanceAs (Algebra S (RingQuot (Rel R n)))

/-- Canonical `R`-algebra structure on `NilHeckeAlgebra R n`. -/
instance instAlgebra {R : Type*} [CommRing R] {n : ℕ} : Algebra R (NilHeckeAlgebra R n) :=
  inferInstance

/-- Scalar tower compatibility for `NilHeckeAlgebra R n`. -/
instance instIsScalarTower {R S T : Type*} [CommRing R] [CommSemiring S] [CommSemiring T]
    [SMul S T] [Algebra S R] [Algebra T R] [IsScalarTower S T R] {n : ℕ} :
    IsScalarTower S T (NilHeckeAlgebra R n) :=
  inferInstanceAs (IsScalarTower S T (RingQuot (Rel R n)))

/-- Commuting scalar actions on `NilHeckeAlgebra R n`. -/
instance instSMulCommClass {R S T : Type*} [CommRing R] [CommSemiring S] [CommSemiring T]
    [Algebra S R] [Algebra T R] {n : ℕ} : SMulCommClass S T (NilHeckeAlgebra R n) :=
  inferInstanceAs (SMulCommClass S T (RingQuot (Rel R n)))

end Instances

section Presentation

/-- Canonical quotient `R`-algebra homomorphism onto `NilHeckeAlgebra R n`. -/
def mkAlgHom (R : Type*) [CommRing R] (n : ℕ) :
    FreeAlgebra R (Gen n) →ₐ[R] NilHeckeAlgebra R n := RingQuot.mkAlgHom R (Rel R n)

/-- Definitional unfolding of `NilHeckeAlgebra.mkAlgHom R n`. -/
lemma mkAlgHom_def (R : Type*) [CommRing R] (n : ℕ) :
    mkAlgHom R n = RingQuot.mkAlgHom R (Rel R n) := (rfl)

/-- Polynomial dot generator $x_i \in \mathrm{NH}_n(R)$ at strand `i : Fin n`. -/
def x (R : Type*) [CommRing R] {n : ℕ} (i : Fin n) : NilHeckeAlgebra R n :=
  mkAlgHom R n (FreeAlgebra.ι R (Gen.x i))

/-- Definitional unfolding of `NilHeckeAlgebra.x R i`. -/
lemma x_def (R : Type*) [CommRing R] {n : ℕ} (i : Fin n) :
    x R i = mkAlgHom R n (FreeAlgebra.ι R (Gen.x i)) := (rfl)

/-- Divided-difference crossing generator $t_r \in \mathrm{NH}_n(R)$ at `r : Fin (n - 1)`. -/
def t (R : Type*) [CommRing R] {n : ℕ} (r : Fin (n - 1)) : NilHeckeAlgebra R n :=
  mkAlgHom R n (FreeAlgebra.ι R (Gen.t r))

/-- Definitional unfolding of `NilHeckeAlgebra.t R r`. -/
lemma t_def (R : Type*) [CommRing R] {n : ℕ} (r : Fin (n - 1)) :
    t R r = mkAlgHom R n (FreeAlgebra.ι R (Gen.t r)) := (rfl)
variable {R : Type*} [CommRing R] {n : ℕ}
/-- `mkAlgHom R n` sends the free dot generator `Gen.x i` to `x R i`. -/
@[simp, grind =] theorem mkAlgHom_ι_x (i : Fin n) :
    mkAlgHom R n (FreeAlgebra.ι R (Gen.x i)) = x R i := (rfl)

/-- `mkAlgHom R n` sends the free crossing generator `Gen.t r` to `t R r`. -/
@[simp, grind =] theorem mkAlgHom_ι_t (r : Fin (n - 1)) :
    mkAlgHom R n (FreeAlgebra.ι R (Gen.t r)) = t R r := (rfl)

variable (R n) in
/-- `mkAlgHom R n` is surjective. -/
theorem mkAlgHom_surjective : Function.Surjective (mkAlgHom R n) :=
  RingQuot.mkAlgHom_surjective R (Rel R n)

/-- Elements related by `Rel R n` have equal images under `mkAlgHom R n`. -/
theorem mkAlgHom_rel {a b : FreeAlgebra R (Gen n)} (h : Rel R n a b) :
    mkAlgHom R n a = mkAlgHom R n b := RingQuot.mkAlgHom_rel R h

/-- Dot commutativity $x_i x_j = x_j x_i$ in `NilHeckeAlgebra R n`. -/
theorem x_mul_x (i j : Fin n) : x R i * x R j = x R j * x R i := by
  simpa only [map_mul, mkAlgHom_ι_x] using mkAlgHom_rel (Rel.x_comm (R := R) i j)

/-- Crossing nilpotency $t_r^2 = 0$ in `NilHeckeAlgebra R n`. -/
@[simp, grind =] theorem t_mul_self (r : Fin (n - 1)) : t R r * t R r = 0 := by
  simpa only [map_mul, map_zero, mkAlgHom_ι_t] using mkAlgHom_rel (Rel.t_sq (R := R) r)

/-- Defining type-$A_{n-1}$ braid relation along `CoxeterSystem.braidWord`. -/
theorem prod_map_t_braidWord (r s : Fin (n - 1)) :
    ((braidWord (CoxeterMatrix.A (n - 1)) r s).map (t R)).prod =
      ((braidWord (CoxeterMatrix.A (n - 1)) s r).map (t R)).prod := by
  simpa only [map_list_prod, List.map_map, Function.comp_def, mkAlgHom_ι_t] using
    mkAlgHom_rel (Rel.t_braid (R := R) r s)

/-- Distant crossings (`|r - s| ≥ 2`) commute in `NilHeckeAlgebra R n`. -/
theorem t_comm {r s : Fin (n - 1)} (h : (r : ℕ) + 2 ≤ s ∨ (s : ℕ) + 2 ≤ r) :
    t R r * t R s = t R s * t R r := by
  have hb := prod_map_t_braidWord (R := R) r s
  rwa [braidWord, coxeterMatrixA_eq_two h, braidWord, coxeterMatrixA_eq_two h.symm,
    prod_map_alternatingWord_two, prod_map_alternatingWord_two] at hb

/-- Neighbouring crossings (`|r - s| = 1`) satisfy $t_r t_s t_r = t_s t_r t_s$. -/
theorem t_braid {r s : Fin (n - 1)} (h : (r : ℕ) + 1 = s ∨ (s : ℕ) + 1 = r) :
    t R r * t R s * t R r = t R s * t R r * t R s := by
  have hb := prod_map_t_braidWord (R := R) r s
  rw [braidWord, coxeterMatrixA_eq_three h, braidWord, coxeterMatrixA_eq_three h.symm,
    prod_map_alternatingWord_three, prod_map_alternatingWord_three] at hb
  exact hb.symm

/-- First nil-Hecke dot-crossing relation $t_r x_r - x_{r+1} t_r = 1$. -/
@[simp, grind =] theorem t_mul_x_strand_sub (r : Fin (n - 1)) :
    t R r * x R (strand r) - x R (strandSucc r) * t R r = 1 := by
  simpa only [map_sub, map_mul, map_one, mkAlgHom_ι_x, mkAlgHom_ι_t] using
    mkAlgHom_rel (Rel.t_x_strand (R := R) r)

/-- Second nil-Hecke dot-crossing relation $x_r t_r - t_r x_{r+1} = 1$. -/
@[simp, grind =] theorem x_strand_mul_t_sub (r : Fin (n - 1)) :
    x R (strand r) * t R r - t R r * x R (strandSucc r) = 1 := by
  simpa only [map_sub, map_mul, map_one, mkAlgHom_ι_x, mkAlgHom_ι_t] using
    mkAlgHom_rel (Rel.x_strand_t (R := R) r)

/-- Rewritten dot-crossing identity $t_r x_r = x_{r+1} t_r + 1$. -/
theorem t_mul_x_strand (r : Fin (n - 1)) :
    t R r * x R (strand r) = x R (strandSucc r) * t R r + 1 :=
  sub_eq_iff_eq_add'.mp (t_mul_x_strand_sub r)

/-- Rewritten dot-crossing identity $t_r x_{r+1} = x_r t_r - 1$. -/
theorem t_mul_x_strandSucc (r : Fin (n - 1)) :
    t R r * x R (strandSucc r) = x R (strand r) * t R r - 1 := by
  rw [← x_strand_mul_t_sub (R := R) r, sub_sub_cancel]

/-- Distant dot-crossing commutation $t_r x_i = x_i t_r$ for $i \notin \{r, r + 1\}$. -/
theorem t_mul_x_of_ne (r : Fin (n - 1)) {i : Fin n} (hi₁ : i ≠ strand r)
    (hi₂ : i ≠ strandSucc r) : t R r * x R i = x R i * t R r := by
  simpa only [map_mul, mkAlgHom_ι_x, mkAlgHom_ι_t] using
    mkAlgHom_rel (Rel.t_x_of_ne (R := R) r i hi₁ hi₂)

end Presentation

section Lift

variable {R : Type*} [CommRing R] {n : ℕ} {A : Type*} [Ring A] [Algebra R A]
/-- Universal property of `NilHeckeAlgebra R n`: families `fx : Fin n → A` and
`ft : Fin (n - 1) → A` satisfying the defining relations lift uniquely to
`NilHeckeAlgebra R n →ₐ[R] A`. -/
def lift (fx : Fin n → A) (ft : Fin (n - 1) → A)
    (hx_comm : ∀ i j, fx i * fx j = fx j * fx i) (ht_sq : ∀ r, ft r * ft r = 0)
    (ht_braid : ∀ r s, ((braidWord (CoxeterMatrix.A (n - 1)) r s).map ft).prod =
      ((braidWord (CoxeterMatrix.A (n - 1)) s r).map ft).prod)
    (ht_x_strand : ∀ r, ft r * fx (strand r) - fx (strandSucc r) * ft r = 1)
    (hx_strand_t : ∀ r, fx (strand r) * ft r - ft r * fx (strandSucc r) = 1)
    (ht_x_of_ne : ∀ r i, i ≠ strand r → i ≠ strandSucc r → ft r * fx i = fx i * ft r) :
    NilHeckeAlgebra R n →ₐ[R] A :=
  let f : Gen n → A := fun | .x i => fx i | .t r => ft r
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R f, by
    rintro a b hrel; cases hrel with
    | x_comm i j => simpa only [map_mul, FreeAlgebra.lift_ι_apply, f] using hx_comm i j
    | t_sq r => simpa only [map_mul, map_zero, FreeAlgebra.lift_ι_apply, f] using ht_sq r
    | t_braid r s =>
      have hcomp : (fun u ↦ FreeAlgebra.lift R f (FreeAlgebra.ι R (Gen.t u))) = ft :=
        funext fun u ↦ FreeAlgebra.lift_ι_apply f (Gen.t u)
      simpa only [map_list_prod, List.map_map, Function.comp_def, hcomp] using ht_braid r s
    | t_x_strand r =>
      simpa only [map_sub, map_mul, map_one, FreeAlgebra.lift_ι_apply, f] using ht_x_strand r
    | x_strand_t r =>
      simpa only [map_sub, map_mul, map_one, FreeAlgebra.lift_ι_apply, f] using hx_strand_t r
    | t_x_of_ne r i hi₁ hi₂ =>
      simpa only [map_mul, FreeAlgebra.lift_ι_apply, f] using ht_x_of_ne r i hi₁ hi₂⟩

/-- Evaluation of `NilHeckeAlgebra.lift` on a dot generator `x R i`. -/
@[simp, grind =] theorem lift_x (fx : Fin n → A) (ft : Fin (n - 1) → A)
    (hx_comm : ∀ i j, fx i * fx j = fx j * fx i) (ht_sq : ∀ r, ft r * ft r = 0)
    (ht_braid : ∀ r s, ((braidWord (CoxeterMatrix.A (n - 1)) r s).map ft).prod =
      ((braidWord (CoxeterMatrix.A (n - 1)) s r).map ft).prod)
    (ht_x_strand : ∀ r, ft r * fx (strand r) - fx (strandSucc r) * ft r = 1)
    (hx_strand_t : ∀ r, fx (strand r) * ft r - ft r * fx (strandSucc r) = 1)
    (ht_x_of_ne : ∀ r i, i ≠ strand r → i ≠ strandSucc r → ft r * fx i = fx i * ft r) (i : Fin n) :
    lift fx ft hx_comm ht_sq ht_braid ht_x_strand hx_strand_t ht_x_of_ne (x R i) = fx i :=
  (RingQuot.liftAlgHom_mkAlgHom_apply R _ _ _).trans (FreeAlgebra.lift_ι_apply _ (Gen.x i))

/-- Evaluation of `NilHeckeAlgebra.lift` on a crossing generator `t R r`. -/
@[simp, grind =] theorem lift_t (fx : Fin n → A) (ft : Fin (n - 1) → A)
    (hx_comm : ∀ i j, fx i * fx j = fx j * fx i) (ht_sq : ∀ r, ft r * ft r = 0)
    (ht_braid : ∀ r s, ((braidWord (CoxeterMatrix.A (n - 1)) r s).map ft).prod =
      ((braidWord (CoxeterMatrix.A (n - 1)) s r).map ft).prod)
    (ht_x_strand : ∀ r, ft r * fx (strand r) - fx (strandSucc r) * ft r = 1)
    (hx_strand_t : ∀ r, fx (strand r) * ft r - ft r * fx (strandSucc r) = 1)
    (ht_x_of_ne : ∀ r i, i ≠ strand r → i ≠ strandSucc r → ft r * fx i = fx i * ft r)
    (r : Fin (n - 1)) :
    lift fx ft hx_comm ht_sq ht_braid ht_x_strand hx_strand_t ht_x_of_ne (t R r) = ft r :=
  (RingQuot.liftAlgHom_mkAlgHom_apply R _ _ _).trans (FreeAlgebra.lift_ι_apply _ (Gen.t r))

/-- Two `R`-algebra homomorphisms out of `NilHeckeAlgebra R n` agreeing on all `x R i` and `t R r`
are equal. -/
@[ext high] theorem hom_ext {F G : NilHeckeAlgebra R n →ₐ[R] A}
    (hx : ∀ i, F (x R i) = G (x R i)) (ht : ∀ r, F (t R r) = G (t R r)) : F = G :=
  RingQuot.ringQuot_ext' R F G <| FreeAlgebra.hom_ext <| funext fun | .x i => hx i | .t r => ht r

variable (R n) in
/-- The generators `x R i` and `t R r` generate `NilHeckeAlgebra R n` as an `R`-algebra. -/
theorem adjoin_range_x_union_t :
    Algebra.adjoin R (Set.range (x R : Fin n → NilHeckeAlgebra R n) ∪
      Set.range (t R : Fin (n - 1) → NilHeckeAlgebra R n)) = ⊤ := by
  have hset : Set.range (x R : Fin n → NilHeckeAlgebra R n) ∪
      Set.range (t R : Fin (n - 1) → NilHeckeAlgebra R n) =
      mkAlgHom R n '' Set.range (FreeAlgebra.ι R (X := Gen n)) := by
    ext a; constructor
    · rintro (⟨i, rfl⟩ | ⟨r, rfl⟩)
      · exact ⟨FreeAlgebra.ι R (Gen.x i), ⟨Gen.x i, rfl⟩, rfl⟩
      · exact ⟨FreeAlgebra.ι R (Gen.t r), ⟨Gen.t r, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
      cases g with | x i => exact Or.inl ⟨i, rfl⟩ | t r => exact Or.inr ⟨r, rfl⟩
  rw [hset, ← AlgHom.map_adjoin, FreeAlgebra.adjoin_range_ι, Algebra.map_top]
  exact (AlgHom.range_eq_top _).2 (mkAlgHom_surjective R n)

/-- Two ring homomorphisms out of `NilHeckeAlgebra R n` agreeing on scalars, all `x R i`, and all
`t R r` are equal. -/
theorem ringHom_ext {D : Type*} [Ring D] {F G : NilHeckeAlgebra R n →+* D}
    (hR : ∀ c : R, F (algebraMap R (NilHeckeAlgebra R n) c) =
      G (algebraMap R (NilHeckeAlgebra R n) c))
    (hx : ∀ i : Fin n, F (x R i) = G (x R i)) (ht : ∀ r : Fin (n - 1), F (t R r) = G (t R r)) :
    F = G := by
  ext a
  have ha : a ∈ Algebra.adjoin R (Set.range (x R : Fin n → NilHeckeAlgebra R n) ∪
      Set.range (t R : Fin (n - 1) → NilHeckeAlgebra R n)) := by
    rw [adjoin_range_x_union_t]; trivial
  induction ha using Algebra.adjoin_induction with
  | mem _ hy => rcases hy with ⟨i, rfl⟩ | ⟨r, rfl⟩ <;> [exact hx i; exact ht r]
  | algebraMap c => exact hR c
  | add _ _ _ _ hu hv => simp only [map_add, hu, hv]
  | mul _ _ _ _ hu hv => simp only [map_mul, hu, hv]

end Lift

/-! ### 2. Internal `ℤ`-Grading & Reversal Anti-Involution -/

section Grading

/-- Degree-`d` homogeneous piece of `FreeAlgebra R (Gen n)`, spanned over `R` by generator word
products `(w.map (FreeAlgebra.ι R)).prod` whose generator degrees sum to `d`. -/
def freeGrade (R : Type*) [CommRing R] (n : ℕ) (d : ℤ) : Submodule R (FreeAlgebra R (Gen n)) :=
  Submodule.span R {a | ∃ w : List (Gen n), (w.map Gen.deg).sum = d ∧
    (w.map (FreeAlgebra.ι R)).prod = a}

/-- Definitional unfolding of `NilHeckeAlgebra.freeGrade R n d`. -/
lemma freeGrade_def (R : Type*) [CommRing R] (n : ℕ) (d : ℤ) :
    freeGrade R n d = Submodule.span R {a | ∃ w : List (Gen n), (w.map Gen.deg).sum = d ∧
      (w.map (FreeAlgebra.ι R)).prod = a} := (rfl)

/-- Every generator word product belongs to `freeGrade R n` at the sum of its generator degrees. -/
theorem prod_mem_freeGrade {R : Type*} [CommRing R] {n : ℕ} (w : List (Gen n)) :
    (w.map (FreeAlgebra.ι R)).prod ∈ freeGrade R n (w.map Gen.deg).sum :=
  Submodule.subset_span ⟨w, rfl, rfl⟩

/-- Every single generator `FreeAlgebra.ι R g` belongs to `freeGrade R n g.deg`. -/
theorem ι_mem_freeGrade {R : Type*} [CommRing R] {n : ℕ} (g : Gen n) :
    FreeAlgebra.ι R g ∈ freeGrade R n g.deg := by simpa using prod_mem_freeGrade (R := R) [g]

/-- Multiplicative graded-monoid structure on `freeGrade R n`. -/
instance instSetLikeGradedMonoidFreeGrade (R : Type*) [CommRing R] (n : ℕ) :
    SetLike.GradedMonoid (freeGrade R n) where
  one_mem := Submodule.subset_span ⟨[], by simp, by simp⟩
  mul_mem d₁ d₂ a₁ a₂ ha₁ ha₂ := by
    have hmul : freeGrade R n d₁ * freeGrade R n d₂ ≤ freeGrade R n (d₁ + d₂) := by
      rw [freeGrade_def, freeGrade_def, Submodule.span_mul_span, Submodule.span_le]
      rintro _ ⟨_, ⟨w₁, rfl, rfl⟩, _, ⟨w₂, rfl, rfl⟩, rfl⟩
      simpa [List.map_append, List.sum_append, List.prod_append] using
        prod_mem_freeGrade (R := R) (w₁ ++ w₂)
    exact hmul (Submodule.mul_mem_mul ha₁ ha₂)

private noncomputable def freeDecompose (R : Type*) [CommRing R] (n : ℕ) :
    FreeAlgebra R (Gen n) →ₐ[R] ⨁ d : ℤ, freeGrade R n d :=
  FreeAlgebra.lift R fun g ↦
    DirectSum.of (fun d : ℤ ↦ ↥(freeGrade R n d)) g.deg ⟨FreeAlgebra.ι R g, ι_mem_freeGrade g⟩

private lemma freeDecompose_ι {R : Type*} [CommRing R] {n : ℕ} (g : Gen n) :
    freeDecompose R n (FreeAlgebra.ι R g) =
      DirectSum.of (fun d : ℤ ↦ ↥(freeGrade R n d)) g.deg ⟨FreeAlgebra.ι R g, ι_mem_freeGrade g⟩ :=
  FreeAlgebra.lift_ι_apply _ g

private lemma freeDecompose_prod {R : Type*} [CommRing R] {n : ℕ} (w : List (Gen n)) :
    freeDecompose R n ((w.map (FreeAlgebra.ι R)).prod) =
      DirectSum.of (fun d : ℤ ↦ ↥(freeGrade R n d)) (w.map Gen.deg).sum
        ⟨(w.map (FreeAlgebra.ι R)).prod, prod_mem_freeGrade w⟩ := by
  induction w with
  | nil => simp only [List.map_nil, List.prod_nil, map_one, DirectSum.one_def]; rfl
  | cons g w ih =>
    simp only [List.map_cons, List.prod_cons, map_mul, freeDecompose_ι, ih, DirectSum.of_mul_of]
    rfl

private lemma freeDecompose_apply {R : Type*} [CommRing R] {n : ℕ} (d : ℤ)
    (a : freeGrade R n d) :
    freeDecompose R n (a : FreeAlgebra R (Gen n)) =
      DirectSum.of (fun d : ℤ ↦ ↥(freeGrade R n d)) d a := by
  obtain ⟨a, ha⟩ := a
  induction ha using Submodule.span_induction with
  | mem a ha => obtain ⟨w, rfl, rfl⟩ := ha; exact freeDecompose_prod w
  | zero => rw [map_zero]; exact (map_zero _).symm
  | add _ _ _ _ ihu ihv => rw [map_add, ihu, ihv, ← map_add]; rfl
  | smul _ _ _ ihu => rw [map_smul, ihu, ← DirectSum.of_smul]; rfl

/-- The weighted pieces `freeGrade R n` form an internal direct sum in `FreeAlgebra R (Gen n)`. -/
theorem isInternal_freeGrade (R : Type*) [CommRing R] (n : ℕ) :
    DirectSum.IsInternal (freeGrade R n) := by
  let _ : GradedAlgebra (freeGrade R n) :=
    GradedAlgebra.ofAlgHom (freeGrade R n) (freeDecompose R n)
      (FreeAlgebra.hom_ext <| funext fun g ↦ by
        simp only [Function.comp_apply, AlgHom.comp_apply, AlgHom.id_apply, freeDecompose_ι,
          DirectSum.coeAlgHom_of])
      fun d a ↦ freeDecompose_apply d a
  exact DirectSum.Decomposition.isInternal (freeGrade R n)

/-- Weighted `ℤ`-graded `R`-algebra instance on `FreeAlgebra R (Gen n)`. -/
noncomputable instance instGradedAlgebraFreeGrade (R : Type*) [CommRing R] (n : ℕ) :
    GradedAlgebra (freeGrade R n) := (isInternal_freeGrade R n).gradedAlgebra

private lemma prod_map_t_mem_freeGrade {R : Type*} [CommRing R] {n : ℕ}
    (ω : List (Fin (n - 1))) :
    (ω.map (fun u ↦ FreeAlgebra.ι R (Gen.t u))).prod ∈ freeGrade R n (-2 * (ω.length : ℤ)) := by
  have h := prod_mem_freeGrade (R := R) (ω.map Gen.t)
  have hdeg : ((ω.map Gen.t).map Gen.deg).sum = -2 * (ω.length : ℤ) := by
    rw [List.map_map, show (Gen.deg ∘ @Gen.t n) = fun _ ↦ (-2 : ℤ) from rfl,
      List.map_const', List.sum_replicate, nsmul_eq_mul, mul_comm]
  rw [hdeg] at h; simpa only [List.map_map, Function.comp_def] using h

/-- Every defining relator `a - b` of `NilHeckeAlgebra.Rel R n` is homogeneous with respect to
`freeGrade R n`. -/
theorem isHomogeneous_rel_sub {R : Type*} [CommRing R] {n : ℕ} {a b : FreeAlgebra R (Gen n)}
    (h : Rel R n a b) : SetLike.IsHomogeneousElem (freeGrade R n) (a - b) := by
  cases h with
  | x_comm i j =>
    refine ⟨4, Submodule.sub_mem _ ?_ ?_⟩ <;>
      simpa [Gen.deg] using prod_mem_freeGrade (R := R) [Gen.x _, Gen.x _]
  | t_sq r =>
    refine ⟨-4, ?_⟩; rw [sub_zero]
    simpa [Gen.deg] using prod_mem_freeGrade (R := R) [Gen.t r, Gen.t r]
  | t_braid r s =>
    refine ⟨-2 * ((CoxeterMatrix.A (n - 1) r s : ℕ) : ℤ), Submodule.sub_mem _ ?_ ?_⟩
    · simpa only [braidWord, length_alternatingWord] using
        prod_map_t_mem_freeGrade (R := R) (braidWord (CoxeterMatrix.A (n - 1)) r s)
    · simpa only [braidWord, length_alternatingWord, (CoxeterMatrix.A (n - 1)).symmetric s r] using
        prod_map_t_mem_freeGrade (R := R) (braidWord (CoxeterMatrix.A (n - 1)) s r)
  | t_x_strand r =>
    refine ⟨0, Submodule.sub_mem _ (Submodule.sub_mem _ ?_ ?_) SetLike.GradedOne.one_mem⟩
    · simpa [Gen.deg] using prod_mem_freeGrade (R := R) [Gen.t r, Gen.x (strand r)]
    · simpa [Gen.deg] using prod_mem_freeGrade (R := R) [Gen.x (strandSucc r), Gen.t r]
  | x_strand_t r =>
    refine ⟨0, Submodule.sub_mem _ (Submodule.sub_mem _ ?_ ?_) SetLike.GradedOne.one_mem⟩
    · simpa [Gen.deg] using prod_mem_freeGrade (R := R) [Gen.x (strand r), Gen.t r]
    · simpa [Gen.deg] using prod_mem_freeGrade (R := R) [Gen.t r, Gen.x (strandSucc r)]
  | t_x_of_ne r i _ _ =>
    refine ⟨0, Submodule.sub_mem _ ?_ ?_⟩
    · simpa [Gen.deg] using prod_mem_freeGrade (R := R) [Gen.t r, Gen.x i]
    · simpa [Gen.deg] using prod_mem_freeGrade (R := R) [Gen.x i, Gen.t r]

/-- Canonical internal `ℤ`-grading on `NilHeckeAlgebra R n`, defined as the image of
`freeGrade R n d` under `mkAlgHom R n`. -/
def grading (R : Type*) [CommRing R] (n : ℕ) (d : ℤ) : Submodule R (NilHeckeAlgebra R n) :=
  (freeGrade R n d).map (mkAlgHom R n).toLinearMap

/-- Definitional unfolding of `NilHeckeAlgebra.grading R n d`. -/
lemma grading_def (R : Type*) [CommRing R] (n : ℕ) (d : ℤ) :
    grading R n d = (freeGrade R n d).map (mkAlgHom R n).toLinearMap := (rfl)

/-- The descended pieces `grading R n` form an internal direct sum decomposition of
`NilHeckeAlgebra R n`. -/
theorem isInternal_grading (R : Type*) [CommRing R] (n : ℕ) :
    DirectSum.IsInternal (grading R n) :=
  TauCeti.GradedAlgebra.isInternal_map (freeGrade R n) (mkAlgHom R n) (mkAlgHom_surjective R n)
    (RingQuot.isHomogeneous_ker_mkAlgHom (freeGrade R n) (Rel R n) fun _ _ ↦ isHomogeneous_rel_sub)

/-- Multiplicative graded-monoid structure on `NilHeckeAlgebra.grading R n`. -/
instance instSetLikeGradedMonoidGrading (R : Type*) [CommRing R] (n : ℕ) :
    SetLike.GradedMonoid (grading R n) where
  one_mem := ⟨1, SetLike.GradedOne.one_mem, map_one (mkAlgHom R n)⟩
  mul_mem := by
    rintro d₁ d₂ _ _ ⟨a₁, ha₁, rfl⟩ ⟨a₂, ha₂, rfl⟩
    exact ⟨a₁ * a₂, SetLike.GradedMul.mul_mem ha₁ ha₂, map_mul (mkAlgHom R n) a₁ a₂⟩

/-- Canonical `ℤ`-graded `R`-algebra structure on `NilHeckeAlgebra R n`. -/
noncomputable instance instGradedAlgebraGrading (R : Type*) [CommRing R] (n : ℕ) :
    GradedAlgebra (grading R n) := (isInternal_grading R n).gradedAlgebra

/-- Every dot generator `x R i` has homogeneous degree `2` in `NilHeckeAlgebra R n`. -/
theorem x_mem_grading (R : Type*) [CommRing R] {n : ℕ} (i : Fin n) : x R i ∈ grading R n 2 :=
  ⟨FreeAlgebra.ι R (Gen.x i), ι_mem_freeGrade (Gen.x i), rfl⟩

/-- Every crossing generator `t R r` has homogeneous degree `-2` in `NilHeckeAlgebra R n`. -/
theorem t_mem_grading (R : Type*) [CommRing R] {n : ℕ} (r : Fin (n - 1)) :
    t R r ∈ grading R n (-2) := ⟨FreeAlgebra.ι R (Gen.t r), ι_mem_freeGrade (Gen.t r), rfl⟩

end Grading

section Reverse

/-- Reversal `R`-algebra homomorphism from `NilHeckeAlgebra R n` to `(NilHeckeAlgebra R n)ᵐᵒᵖ`
fixing every generator `x R i` and `t R r`. -/
def reverseHom (R : Type*) [CommRing R] (n : ℕ) :
    NilHeckeAlgebra R n →ₐ[R] (NilHeckeAlgebra R n)ᵐᵒᵖ :=
  lift (fun i ↦ op (x R i)) (fun r ↦ op (t R r))
    (fun i j ↦ unop_injective <| by simpa only [unop_mul, unop_op] using (x_mul_x i j).symm)
    (fun _ ↦ unop_injective <| by simp)
    (fun r s ↦ unop_injective <| by
      have hrev (a b : Fin (n - 1)) (m : ℕ) :
          unop (((alternatingWord a b m).map (fun u ↦ op (t R u))).prod) =
            (((alternatingWord a b m).reverse.map (t R)).prod) := by
        rw [unop_list_prod, List.map_reverse, List.map_map]; rfl
      have hb := prod_map_t_braidWord (R := R) r s
      simp only [braidWord, (CoxeterMatrix.A (n - 1)).symmetric s r] at hb ⊢
      rw [hrev, hrev, TauCeti.reverse_alternatingWord, TauCeti.reverse_alternatingWord]
      by_cases hm : Even (CoxeterMatrix.A (n - 1) r s) <;> simp only [hm, ↓reduceIte]
      · exact hb.symm
      · exact hb)
    (fun r ↦ unop_injective <| by
      simpa only [unop_sub, unop_mul, unop_op, unop_one] using x_strand_mul_t_sub (R := R) r)
    (fun r ↦ unop_injective <| by
      simpa only [unop_sub, unop_mul, unop_op, unop_one] using t_mul_x_strand_sub (R := R) r)
    (fun r _ hi₁ hi₂ ↦ unop_injective <| by
      simpa only [unop_mul, unop_op] using (t_mul_x_of_ne (R := R) r hi₁ hi₂).symm)

/-- `reverseHom R n` sends each dot generator `x R i` to `op (x R i)`. -/
@[simp, grind =] theorem reverseHom_x {R : Type*} [CommRing R] {n : ℕ} (i : Fin n) :
    reverseHom R n (x R i) = op (x R i) := lift_x _ _ _ _ _ _ _ _ i

/-- `reverseHom R n` sends each crossing generator `t R r` to `op (t R r)`. -/
@[simp, grind =] theorem reverseHom_t {R : Type*} [CommRing R] {n : ℕ} (r : Fin (n - 1)) :
    reverseHom R n (t R r) = op (t R r) := lift_t _ _ _ _ _ _ _ _ r

private lemma opComm_reverseHom_comp_reverseHom (R : Type*) [CommRing R] (n : ℕ) :
    (AlgHom.opComm (reverseHom R n)).comp (reverseHom R n) = AlgHom.id R (NilHeckeAlgebra R n) :=
  hom_ext (fun _ ↦ by simp [AlgHom.opComm]) (fun _ ↦ by simp [AlgHom.opComm])

/-- The involutive reversal `R`-algebra isomorphism
`reverse R n : NilHeckeAlgebra R n ≃ₐ[R] (NilHeckeAlgebra R n)ᵐᵒᵖ` fixing dots and crossings. -/
def reverse (R : Type*) [CommRing R] (n : ℕ) :
    NilHeckeAlgebra R n ≃ₐ[R] (NilHeckeAlgebra R n)ᵐᵒᵖ :=
  AlgEquiv.ofAlgHom (reverseHom R n) (AlgHom.opComm (reverseHom R n))
    (AlgHom.ext fun a ↦ by
      rcases a with ⟨a⟩
      exact congrArg op (AlgHom.congr_fun (opComm_reverseHom_comp_reverseHom R n) a))
    (opComm_reverseHom_comp_reverseHom R n)

/-- The underlying algebra homomorphism of `reverse R n` is `reverseHom R n`. -/
lemma reverse_toAlgHom (R : Type*) [CommRing R] (n : ℕ) :
    (reverse R n).toAlgHom = reverseHom R n := (rfl)

/-- Pointwise agreement between `reverse R n` and `reverseHom R n`. -/
theorem reverse_apply_eq_reverseHom {R : Type*} [CommRing R] {n : ℕ}
    (a : NilHeckeAlgebra R n) : reverse R n a = reverseHom R n a := (rfl)

/-- `reverse R n` sends each dot generator `x R i` to `op (x R i)`. -/
@[simp, grind =] theorem reverse_x {R : Type*} [CommRing R] {n : ℕ} (i : Fin n) :
    reverse R n (x R i) = op (x R i) := reverseHom_x i

/-- `reverse R n` sends each crossing generator `t R r` to `op (t R r)`. -/
@[simp, grind =] theorem reverse_t {R : Type*} [CommRing R] {n : ℕ} (r : Fin (n - 1)) :
    reverse R n (t R r) = op (t R r) := reverseHom_t r

/-- Inverse of `reverse R n` on `op a` is `unop (reverse R n a)`. -/
@[simp, grind =] theorem reverse_symm_op {R : Type*} [CommRing R] {n : ℕ}
    (a : NilHeckeAlgebra R n) : (reverse R n).symm (op a) = unop (reverse R n a) := (rfl)

/-- Involutivity of multiplication reversal on `NilHeckeAlgebra R n`. -/
@[grind =] theorem unop_reverse_unop_reverse {R : Type*} [CommRing R] {n : ℕ}
    (a : NilHeckeAlgebra R n) : unop (reverse R n (unop (reverse R n a))) = a :=
  AlgHom.congr_fun (opComm_reverseHom_comp_reverseHom R n) a

/-- Equivalent involutivity form `reverse R n (unop (reverse R n a)) = op a`. -/
@[simp, grind =] theorem reverse_symm_op_reverse {R : Type*} [CommRing R] {n : ℕ}
    (a : NilHeckeAlgebra R n) : reverse R n (unop (reverse R n a)) = op a :=
  congrArg op (unop_reverse_unop_reverse a)

end Reverse

/-! ### 3. Polynomial Inclusion `polyHom`, Matsumoto Crossings `tw`, Commutation & `polyRep` -/

section PolyAndMatsumoto

/-- Commutative dot subalgebra of `NilHeckeAlgebra R n` generated by `{x R i | i : Fin n}`. -/
def dotSubalgebra (R : Type*) [CommRing R] (n : ℕ) : Subalgebra R (NilHeckeAlgebra R n) :=
  Algebra.adjoin R (Set.range (x R : Fin n → NilHeckeAlgebra R n))

/-- Definitional unfolding of `NilHeckeAlgebra.dotSubalgebra R n`. -/
lemma dotSubalgebra_def (R : Type*) [CommRing R] (n : ℕ) :
    dotSubalgebra R n = Algebra.adjoin R (Set.range (x R : Fin n → NilHeckeAlgebra R n)) := (rfl)

/-- Every generator `x R i` lies in `dotSubalgebra R n`. -/
theorem x_mem_dotSubalgebra (R : Type*) [CommRing R] {n : ℕ} (i : Fin n) :
    x R i ∈ dotSubalgebra R n := Algebra.subset_adjoin ⟨i, rfl⟩

/-- `dotSubalgebra R n` is multiplicatively commutative by `x_mul_x`. -/
instance instIsMulCommutativeDotSubalgebra (R : Type*) [CommRing R] (n : ℕ) :
    IsMulCommutative (dotSubalgebra R n) := by
  refine Algebra.isMulCommutative_adjoin R ?_
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ -; exact x_mul_x i j

/-- Canonical `R`-algebra homomorphism `polyHom R n : MvPolynomial (Fin n) R →ₐ[R]
NilHeckeAlgebra R n` sending `X i ↦ x R i`. -/
noncomputable def polyHom (R : Type*) [CommRing R] (n : ℕ) :
    MvPolynomial (Fin n) R →ₐ[R] NilHeckeAlgebra R n :=
  (dotSubalgebra R n).val.comp
    (MvPolynomial.aeval fun i : Fin n ↦ (⟨x R i, x_mem_dotSubalgebra R i⟩ : dotSubalgebra R n))

/-- Definitional unfolding of `NilHeckeAlgebra.polyHom R n`. -/
lemma polyHom_def (R : Type*) [CommRing R] (n : ℕ) :
    polyHom R n = (dotSubalgebra R n).val.comp (MvPolynomial.aeval fun i : Fin n ↦
      (⟨x R i, x_mem_dotSubalgebra R i⟩ : dotSubalgebra R n)) := (rfl)

/-- `polyHom R n` sends `MvPolynomial.X i` to `x R i`. -/
@[simp, grind =] theorem polyHom_X (R : Type*) [CommRing R] {n : ℕ} (i : Fin n) :
    polyHom R n (MvPolynomial.X i) = x R i := by
  change (dotSubalgebra R n).val (MvPolynomial.aeval _ (MvPolynomial.X i)) = x R i
  rw [MvPolynomial.aeval_X]; rfl

/-- `polyHom R n` sends a constant polynomial `MvPolynomial.C c` to `algebraMap R _ c`. -/
@[grind =] theorem polyHom_C (R : Type*) [CommRing R] (n : ℕ) (c : R) :
    polyHom R n (MvPolynomial.C c) = algebraMap R (NilHeckeAlgebra R n) c := by
  change (dotSubalgebra R n).val (MvPolynomial.aeval _ (MvPolynomial.C c)) = _
  rw [MvPolynomial.aeval_C]; rfl

/-- Uniqueness of `polyHom R n` on polynomial coordinate generators. -/
theorem polyHom_unique {R : Type*} [CommRing R] {n : ℕ}
    (φ : MvPolynomial (Fin n) R →ₐ[R] NilHeckeAlgebra R n)
    (hX : ∀ i : Fin n, φ (MvPolynomial.X i) = x R i) : φ = polyHom R n :=
  MvPolynomial.algHom_ext fun i ↦ (hX i).trans (polyHom_X R i).symm

/-- Matsumoto reduced-word crossing element $t_w \in \mathrm{NH}_n(R)$ attached to
`w : Equiv.Perm (Fin n)`. -/
noncomputable def tw (R : Type*) [CommRing R] {n : ℕ} (w : Equiv.Perm (Fin n)) :
    NilHeckeAlgebra R n :=
  (existsUnique_reducedWordLift (permCoxeterSystem n) (t R)
    (fun r s ↦ prod_map_t_braidWord (R := R) r s)).exists.choose w

/-- Definitional unfolding of `NilHeckeAlgebra.tw R w`. -/
lemma tw_def (R : Type*) [CommRing R] {n : ℕ} (w : Equiv.Perm (Fin n)) :
    tw R w = (existsUnique_reducedWordLift (permCoxeterSystem n) (t R)
      (fun r s ↦ prod_map_t_braidWord (R := R) r s)).exists.choose w := (rfl)
variable {R : Type*} [CommRing R] {n : ℕ}
/-- On any reduced word `ω`, `tw R` evaluates to `(ω.map (t R)).prod`. -/
theorem tw_wordProd {ω : List (Fin (n - 1))} (hω : (permCoxeterSystem n).IsReduced ω) :
    tw R ((permCoxeterSystem n).wordProd ω) = (ω.map (t R)).prod :=
  (existsUnique_reducedWordLift (permCoxeterSystem n) (t R)
    (fun r s ↦ prod_map_t_braidWord (R := R) r s)).exists.choose_spec ω hω

/-- At the identity permutation `1`, `tw R 1 = 1`. -/
@[simp, grind =] theorem tw_one : tw R (1 : Equiv.Perm (Fin n)) = 1 := by
  simpa using tw_wordProd (R := R) (n := n) (ω := []) (by simp [CoxeterSystem.IsReduced])

/-- At an adjacent transposition `transposition r`, `tw R (transposition r) = t R r`. -/
@[simp, grind =] theorem tw_transposition (r : Fin (n - 1)) :
    tw R (transposition r) = t R r := by
  have hred : (permCoxeterSystem n).IsReduced [r] := by
    rw [CoxeterSystem.IsReduced, wordProd_singleton, length_simple, List.length_singleton]
  simpa only [wordProd_singleton, permCoxeterSystem_simple, List.map_singleton,
    List.prod_singleton] using tw_wordProd (R := R) hred

/-- Length-additive multiplicativity `tw R u * tw R v = tw R (u * v)` when
`ℓ(u * v) = ℓ(u) + ℓ(v)`. -/
theorem tw_mul_of_length_add {u v : Equiv.Perm (Fin n)}
    (h : (permCoxeterSystem n).length (u * v) =
      (permCoxeterSystem n).length u + (permCoxeterSystem n).length v) :
    tw R u * tw R v = tw R (u * v) := by
  obtain ⟨ω₁, hω₁, rfl⟩ := (permCoxeterSystem n).exists_isReduced u
  obtain ⟨ω₂, hω₂, rfl⟩ := (permCoxeterSystem n).exists_isReduced v
  have hred : (permCoxeterSystem n).IsReduced (ω₁ ++ ω₂) := by
    rw [CoxeterSystem.IsReduced, wordProd_append, h, hω₁.eq, hω₂.eq, List.length_append]
  rw [← wordProd_append, tw_wordProd hω₁, tw_wordProd hω₂, tw_wordProd hred,
    List.map_append, List.prod_append]

variable (R) in
/-- Each Matsumoto element `tw R w` is homogeneous of degree `-2 * ℓ(w)` in `grading R n`. -/
theorem tw_mem_grading (w : Equiv.Perm (Fin n)) :
    tw R w ∈ grading R n (-2 * ((permCoxeterSystem n).length w : ℤ)) := by
  obtain ⟨ω, hω, rfl⟩ := (permCoxeterSystem n).exists_isReduced w
  rw [tw_wordProd hω, hω.eq]
  refine ⟨(ω.map (fun u ↦ FreeAlgebra.ι R (Gen.t u))).prod, prod_map_t_mem_freeGrade ω, ?_⟩
  simp only [AlgHom.toLinearMap_apply, map_list_prod, List.map_map, Function.comp_def, mkAlgHom_ι_t]

/-- Reversal sends `tw R w` to `op (tw R w⁻¹)`. -/
@[simp, grind =] theorem reverse_tw (w : Equiv.Perm (Fin n)) :
    reverse R n (tw R w) = op (tw R w⁻¹) := by
  obtain ⟨ω, hω, rfl⟩ := (permCoxeterSystem n).exists_isReduced w
  rw [tw_wordProd hω, ← (permCoxeterSystem n).wordProd_reverse, tw_wordProd hω.reverse]
  apply unop_injective; rw [unop_op, reverse_apply_eq_reverseHom, unop_map_list_prod]
  have hcomp : (fun u ↦ unop (reverseHom R n (t R u))) = t R := funext fun u ↦ by simp
  rw [List.map_reverse, List.map_map]
  exact congrArg (fun l : List (NilHeckeAlgebra R n) ↦ l.reverse.prod)
    (by simpa only [Function.comp_def] using congrArg (fun f ↦ ω.map f) hcomp)

private lemma t_mul_x_eq (r : Fin (n - 1)) (i : Fin n) :
    t R r * x R i = x R (transposition r i) * t R r +
      polyHom R n (MvPolynomial.adjDividedDiff R r (MvPolynomial.X i)) := by
  rw [MvPolynomial.adjDividedDiff_apply, transposition_eq_swap]
  by_cases hi₁ : i = strand r
  · subst hi₁
    rw [Equiv.swap_apply_left, MvPolynomial.swapDividedDiff_X_left, map_one, t_mul_x_strand]
  · by_cases hi₂ : i = strandSucc r
    · subst hi₂; rw [Equiv.swap_apply_right, MvPolynomial.swapDividedDiff_X_right, map_neg, map_one,
        t_mul_x_strandSucc, sub_eq_add_neg]
    · rw [Equiv.swap_apply_of_ne_of_ne hi₁ hi₂,
        MvPolynomial.swapDividedDiff_X_of_ne (strand_ne_strandSucc r) hi₁ hi₂,
        map_zero, add_zero, t_mul_x_of_ne r hi₁ hi₂]

/-- Internal nil-Hecke commutation identity:
`t_r * polyHom f = polyHom (s_r f) * t_r + polyHom (∂_r f)`. -/
theorem t_mul_polyHom (r : Fin (n - 1)) (f : MvPolynomial (Fin n) R) :
    t R r * polyHom R n f =
      polyHom R n (MvPolynomial.rename (transposition r) f) * t R r +
        polyHom R n (MvPolynomial.adjDividedDiff R r f) := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.rename_C, MvPolynomial.adjDividedDiff_apply, MvPolynomial.swapDividedDiff_C,
      map_zero, add_zero, polyHom_C, Algebra.commutes]
  | add _ _ hp hq =>
    rw [map_add, mul_add, hp, hq, map_add, map_add, add_mul, map_add, map_add]; abel
  | mul_X p i hp =>
    rw [map_mul, polyHom_X, ← mul_assoc, hp, add_mul, mul_assoc, t_mul_x_eq, mul_add, ← mul_assoc,
      ← map_mul, ← polyHom_X R (transposition r i), ← map_mul, ← MvPolynomial.rename_X, ← map_mul,
      add_assoc, ← polyHom_X R i, ← map_mul, ← map_add, MvPolynomial.adjDividedDiff_apply,
      MvPolynomial.adjDividedDiff_apply, MvPolynomial.adjDividedDiff_apply, transposition_eq_swap,
      MvPolynomial.swapDividedDiff_mul, add_comm (MvPolynomial.swapDividedDiff _ p * _)]

variable (R n) in
/-- Canonical polynomial representation
`polyRep R n : NilHeckeAlgebra R n →ₐ[R] Module.End R (MvPolynomial (Fin n) R)` sending
`x R i ↦ Algebra.lmul R _ (X i)` and `t R r ↦ MvPolynomial.adjDividedDiff R r`. -/
noncomputable def polyRep :
    NilHeckeAlgebra R n →ₐ[R] Module.End R (MvPolynomial (Fin n) R) :=
  lift (fun i ↦ Algebra.lmul R (MvPolynomial (Fin n) R) (MvPolynomial.X i))
    (MvPolynomial.adjDividedDiff R) (fun _ _ ↦ by rw [← map_mul, ← map_mul, mul_comm])
    MvPolynomial.adjDividedDiff_sq MvPolynomial.prod_map_adjDividedDiff_braidWord
    MvPolynomial.adjDividedDiff_mul_lmul_X_strand_sub
    MvPolynomial.lmul_X_strand_mul_adjDividedDiff_sub
    fun r _ hi₁ hi₂ ↦ MvPolynomial.adjDividedDiff_mul_lmul_X_of_ne r hi₁ hi₂

variable (R n) in
/-- Definitional unfolding of `NilHeckeAlgebra.polyRep R n`. -/
lemma polyRep_def :
    polyRep R n = lift (fun i ↦ Algebra.lmul R (MvPolynomial (Fin n) R) (MvPolynomial.X i))
      (MvPolynomial.adjDividedDiff R) (fun _ _ ↦ by rw [← map_mul, ← map_mul, mul_comm])
      MvPolynomial.adjDividedDiff_sq MvPolynomial.prod_map_adjDividedDiff_braidWord
      MvPolynomial.adjDividedDiff_mul_lmul_X_strand_sub
      MvPolynomial.lmul_X_strand_mul_adjDividedDiff_sub
      fun r _ hi₁ hi₂ ↦ MvPolynomial.adjDividedDiff_mul_lmul_X_of_ne r hi₁ hi₂ := (rfl)

/-- `polyRep R n` sends each dot generator `x R i` to multiplication by `MvPolynomial.X i`. -/
@[simp, grind =] theorem polyRep_x (i : Fin n) :
    polyRep R n (x R i) = Algebra.lmul R (MvPolynomial (Fin n) R) (MvPolynomial.X i) :=
  lift_x _ _ _ _ _ _ _ _ i

/-- `polyRep R n` sends each crossing generator `t R r` to `MvPolynomial.adjDividedDiff R r`. -/
@[simp, grind =] theorem polyRep_t (r : Fin (n - 1)) :
    polyRep R n (t R r) = MvPolynomial.adjDividedDiff R r := lift_t _ _ _ _ _ _ _ _ r

/-- `polyRep R n` sends `polyHom R n f` to left multiplication by `f`. -/
@[simp, grind =] theorem polyRep_polyHom (f : MvPolynomial (Fin n) R) :
    polyRep R n (polyHom R n f) = Algebra.lmul R (MvPolynomial (Fin n) R) f := by
  have h : (polyRep R n).comp (polyHom R n) = Algebra.lmul R (MvPolynomial (Fin n) R) :=
    MvPolynomial.algHom_ext fun _ ↦ by simp
  exact AlgHom.congr_fun h f

/-- `polyRep R n` sends each Matsumoto element `tw R w` to `MvPolynomial.permDividedDiff R w`. -/
@[simp, grind =] theorem polyRep_tw (w : Equiv.Perm (Fin n)) :
    polyRep R n (tw R w) = MvPolynomial.permDividedDiff R w := by
  obtain ⟨ω, hω, rfl⟩ := (permCoxeterSystem n).exists_isReduced w
  have hcomp : (fun r ↦ polyRep R n (t R r)) = MvPolynomial.adjDividedDiff R := funext polyRep_t
  rw [tw_wordProd hω, MvPolynomial.permDividedDiff_wordProd hω, map_list_prod, List.map_map]
  exact congrArg List.prod
    (by simpa only [Function.comp_def] using congrArg (fun f ↦ ω.map f) hcomp)

/-- Left multiplication of `t R r` on `tw R w` vanishes when `r` is a left descent of `w`. -/
theorem t_mul_tw_of_isLeftDescent {w : Equiv.Perm (Fin n)} {r : Fin (n - 1)}
    (hd : (permCoxeterSystem n).IsLeftDescent w r) : t R r * tw R w = 0 := by
  have hw : w = transposition r * (transposition r * w) := by
    rw [← permCoxeterSystem_simple, simple_mul_simple_cancel_left]
  have hadd : (permCoxeterSystem n).length w =
      (permCoxeterSystem n).length (transposition r) +
        (permCoxeterSystem n).length (transposition r * w) := by
    have hdesc := ((permCoxeterSystem n).isLeftDescent_iff.mp hd).symm
    rw [permCoxeterSystem_simple] at hdesc
    have h1 : (permCoxeterSystem n).length (transposition r) = 1 := by
      rw [← permCoxeterSystem_simple, length_simple]
    omega
  conv_lhs => rw [hw]
  rw [← tw_mul_of_length_add (hw ▸ hadd), tw_transposition, ← mul_assoc, t_mul_self, zero_mul]

/-- Left multiplication of `t R r` on `tw R w` equals `tw R (transposition r * w)` when `r` is not
a left descent of `w`. -/
theorem t_mul_tw_of_not_isLeftDescent {w : Equiv.Perm (Fin n)} {r : Fin (n - 1)}
    (hd : ¬(permCoxeterSystem n).IsLeftDescent w r) :
    t R r * tw R w = tw R (transposition r * w) := by
  have hdesc := (permCoxeterSystem n).not_isLeftDescent_iff.mp hd
  rw [permCoxeterSystem_simple] at hdesc
  have h1 : (permCoxeterSystem n).length (transposition r) = 1 := by
    rw [← permCoxeterSystem_simple, length_simple]
  rw [← tw_transposition, tw_mul_of_length_add (by omega)]

end PolyAndMatsumoto

/-! ### 4. Kostant–Kumar Free Basis & Faithfulness -/

section BasisAndFaithfulness

/-- Monomial-crossing basis element $b_{m, w} = \iota_{\mathrm{poly}}(X^m)\, t_w$ in
`NilHeckeAlgebra R n`. -/
noncomputable def basisElem (R : Type*) [CommRing R] {n : ℕ}
    (p : (Fin n →₀ ℕ) × Equiv.Perm (Fin n)) : NilHeckeAlgebra R n :=
  polyHom R n (MvPolynomial.monomial p.1 1) * tw R p.2

/-- Definitional unfolding of `NilHeckeAlgebra.basisElem R p`. -/
lemma basisElem_def (R : Type*) [CommRing R] {n : ℕ}
    (p : (Fin n →₀ ℕ) × Equiv.Perm (Fin n)) :
    basisElem R p = polyHom R n (MvPolynomial.monomial p.1 1) * tw R p.2 := (rfl)

private lemma polyHom_mul_tw_mem_span_basisElem {R : Type*} [CommRing R] {n : ℕ}
    (f : MvPolynomial (Fin n) R) (w : Equiv.Perm (Fin n)) :
    polyHom R n f * tw R w ∈ Submodule.span R (Set.range (basisElem R (n := n))) := by
  induction f using MvPolynomial.induction_on' with
  | monomial m c =>
    have hm : MvPolynomial.monomial m c =
        c • (MvPolynomial.monomial m 1 : MvPolynomial (Fin n) R) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hm, map_smul, smul_mul_assoc]
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨(m, w), rfl⟩)
  | add _ _ hp hq => rw [map_add, add_mul]; exact add_mem hp hq

private lemma t_mul_tw_mem_span_basisElem {R : Type*} [CommRing R] {n : ℕ} (r : Fin (n - 1))
    (f : MvPolynomial (Fin n) R) (w : Equiv.Perm (Fin n)) :
    t R r * (polyHom R n f * tw R w) ∈ Submodule.span R (Set.range (basisElem R (n := n))) := by
  rw [← mul_assoc, t_mul_polyHom, add_mul, mul_assoc]
  refine add_mem ?_ (polyHom_mul_tw_mem_span_basisElem _ _)
  by_cases hd : (permCoxeterSystem n).IsLeftDescent w r
  · rw [t_mul_tw_of_isLeftDescent hd, mul_zero]; exact Submodule.zero_mem _
  · rw [t_mul_tw_of_not_isLeftDescent hd]; exact polyHom_mul_tw_mem_span_basisElem _ _

/-- The family `basisElem R` spans `NilHeckeAlgebra R n` as an `R`-module. -/
theorem span_range_basisElem (R : Type*) [CommRing R] (n : ℕ) :
    Submodule.span R (Set.range (basisElem R (n := n))) = ⊤ := by
  set M := Submodule.span R (Set.range (basisElem R (n := n)))
  let S : Subalgebra R (NilHeckeAlgebra R n) :=
    { carrier := {a | ∀ y ∈ M, a * y ∈ M}
      mul_mem' {u v} hu hv y hy := by rw [mul_assoc]; exact hu _ (hv y hy)
      one_mem' y hy := by rwa [one_mul]
      add_mem' {u v} hu hv y hy := by rw [add_mul]; exact add_mem (hu y hy) (hv y hy)
      zero_mem' y _ := by rw [zero_mul]; exact Submodule.zero_mem M
      algebraMap_mem' c y hy := by
        rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
        exact Submodule.smul_mem M c hy }
  have hS : S = ⊤ := eq_top_iff.mpr <| adjoin_range_x_union_t R n ▸ Algebra.adjoin_le fun a ha ↦ by
    rcases ha with ⟨i, rfl⟩ | ⟨r, rfl⟩
    · intro y hy; induction hy using Submodule.span_induction with
      | mem _ hz =>
        obtain ⟨⟨m, w⟩, rfl⟩ := hz
        rw [basisElem_def, ← polyHom_X, ← mul_assoc, ← map_mul]
        exact polyHom_mul_tw_mem_span_basisElem _ _
      | zero => simp
      | add _ _ _ _ hu hv => simpa only [mul_add] using add_mem hu hv
      | smul c _ _ hu => simpa only [mul_smul_comm] using Submodule.smul_mem M c hu
    · intro y hy; induction hy using Submodule.span_induction with
      | mem _ hz => obtain ⟨⟨m, w⟩, rfl⟩ := hz; exact t_mul_tw_mem_span_basisElem r _ w
      | zero => simp
      | add _ _ _ _ hu hv => simpa only [mul_add] using add_mem hu hv
      | smul c _ _ hu => simpa only [mul_smul_comm] using Submodule.smul_mem M c hu
  refine eq_top_iff.mpr fun a _ ↦ ?_
  have h1 : (1 : NilHeckeAlgebra R n) ∈ M := by
    simpa only [map_one, tw_one, mul_one] using
      polyHom_mul_tw_mem_span_basisElem (R := R) (1 : MvPolynomial (Fin n) R) 1
  have haS : a ∈ S := hS ▸ Algebra.mem_top
  simpa only [mul_one] using haS 1 h1

/-- The images `(polyRep R n ∘ basisElem R)` in `Module.End R (MvPolynomial (Fin n) R)` are
`R`-linearly independent. -/
theorem linearIndependent_polyRep_basisElem (R : Type*) [CommRing R] (n : ℕ) :
    LinearIndependent R (polyRep R n ∘ basisElem R (n := n)) := by
  rw [linearIndependent_iff']; intro s c hsum p hp; classical
  let P : Equiv.Perm (Fin n) → MvPolynomial (Fin n) R := fun w ↦
    ∑ m ∈ s.image Prod.fst, if (m, w) ∈ s then MvPolynomial.monomial m (c (m, w)) else 0
  have hsum_op : (∑ w : Equiv.Perm (Fin n),
      Algebra.lmul R (MvPolynomial (Fin n) R) (P w) * MvPolynomial.permDividedDiff R w) = 0 := by
    refine (?_ : _ = ∑ q ∈ s, c q • (polyRep R n ∘ basisElem R) q).trans hsum
    simp only [P, map_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    have hsub : s ⊆ s.image Prod.fst ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin n))) :=
      fun q hq ↦ Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hq, Finset.mem_univ _⟩
    rw [← Finset.sum_product', ← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun ⟨m, w⟩ hmw ↦ ?_
      have hmon : MvPolynomial.monomial m (c (m, w)) =
          c (m, w) • (MvPolynomial.monomial m 1 : MvPolynomial (Fin n) R) := by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      simp only [hmw, ↓reduceIte, hmon, Function.comp_apply, basisElem_def, map_mul,
        polyRep_polyHom, polyRep_tw, map_smul, smul_mul_assoc]
    · intro ⟨m, w⟩ _ hmw; simp [hmw]
  have hcoeff := congrArg (MvPolynomial.lcoeff R p.1)
    (MvPolynomial.eq_zero_of_sum_lmul_comp_permDividedDiff_eq_zero hsum_op p.2)
  rw [map_zero, map_sum] at hcoeff
  have hterm : ∀ m ∈ s.image Prod.fst,
      MvPolynomial.lcoeff R p.1
        (if (m, p.2) ∈ s then MvPolynomial.monomial m (c (m, p.2)) else 0) =
        if m = p.1 then c p else 0 := fun m _ ↦ by
    by_cases hmp : m = p.1
    · subst hmp; rcases p with ⟨m, w⟩; simp [hp]
    · split_ifs <;> simp [MvPolynomial.coeff_monomial, hmp]
  have hp_mem : p.1 ∈ s.image Prod.fst := Finset.mem_image_of_mem Prod.fst hp
  simp only [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', hp_mem, ↓reduceIte] at hcoeff
  exact hcoeff

/-- The monomial-crossing family `basisElem R` is `R`-linearly independent in
`NilHeckeAlgebra R n`. -/
theorem linearIndependent_basisElem (R : Type*) [CommRing R] (n : ℕ) :
    LinearIndependent R (basisElem R (n := n)) :=
  LinearIndependent.of_comp (polyRep R n).toLinearMap (linearIndependent_polyRep_basisElem R n)

/-- Kostant–Kumar `R`-module basis `(b_{m, w})_{(m, w)}` of `NilHeckeAlgebra R n`. -/
noncomputable def basisMonomialTw (R : Type*) [CommRing R] (n : ℕ) :
    Module.Basis ((Fin n →₀ ℕ) × Equiv.Perm (Fin n)) R (NilHeckeAlgebra R n) :=
  Module.Basis.mk (linearIndependent_basisElem R n) (span_range_basisElem R n).ge

/-- Definitional unfolding of `NilHeckeAlgebra.basisMonomialTw R n`. -/
lemma basisMonomialTw_def (R : Type*) [CommRing R] (n : ℕ) :
    basisMonomialTw R n =
      Module.Basis.mk (linearIndependent_basisElem R n) (span_range_basisElem R n).ge := (rfl)

/-- Evaluation of `basisMonomialTw R n` at index `p` is `basisElem R p`. -/
@[simp, grind =] theorem basisMonomialTw_apply {R : Type*} [CommRing R] {n : ℕ}
    (p : (Fin n →₀ ℕ) × Equiv.Perm (Fin n)) :
    basisMonomialTw R n p = basisElem R p := Module.Basis.mk_apply _ _ p

/-- Faithfulness of the polynomial representation `polyRep R n`. -/
theorem polyRep_injective (R : Type*) [CommRing R] (n : ℕ) :
    Function.Injective (polyRep R n) := by
  change Function.Injective (polyRep R n).toLinearMap
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro a ha; apply (basisMonomialTw R n).repr.injective; rw [map_zero]
  have hli : LinearIndependent R ((polyRep R n).toLinearMap ∘ basisMonomialTw R n) := by
    simpa only [Function.comp_def, AlgHom.toLinearMap_apply, basisMonomialTw_apply] using
      linearIndependent_polyRep_basisElem R n
  refine (linearIndependent_iff.mp hli) ((basisMonomialTw R n).repr a) ?_
  rw [← (polyRep R n).toLinearMap.map_finsupp_linearCombination,
    (basisMonomialTw R n).linearCombination_repr, ha]

/-- Non-reduced vanishing `tw R u * tw R v = 0` when `ℓ(u * v) < ℓ(u) + ℓ(v)`. -/
theorem tw_mul_eq_zero_of_length_lt {R : Type*} [CommRing R] {n : ℕ} {u v : Equiv.Perm (Fin n)}
    (h : (permCoxeterSystem n).length (u * v) <
      (permCoxeterSystem n).length u + (permCoxeterSystem n).length v) :
    tw R u * tw R v = 0 :=
  polyRep_injective R n <| by
    rw [map_mul, map_zero, polyRep_tw, polyRep_tw,
      MvPolynomial.permDividedDiff_mul_eq_zero_of_length_lt h]

/-- Injectivity of the polynomial subalgebra inclusion `polyHom R n`. -/
theorem polyHom_injective (R : Type*) [CommRing R] (n : ℕ) :
    Function.Injective (polyHom R n) := fun f g hfg ↦ by
  have h := LinearMap.congr_fun (congrArg (polyRep R n) hfg) 1
  rw [polyRep_polyHom, polyRep_polyHom] at h
  change f * 1 = g * 1 at h; simpa only [mul_one] using h

/-- Left `MvPolynomial (Fin n) R`-linear independence of `(tw R w)_{w ∈ S_n}` inside
`NilHeckeAlgebra R n`: `∑ w, polyHom R n (P w) * tw R w = 0 ↔ ∀ w, P w = 0`. -/
theorem sum_polyHom_mul_tw_eq_zero_iff {R : Type*} [CommRing R] {n : ℕ}
    {P : Equiv.Perm (Fin n) → MvPolynomial (Fin n) R} :
    (∑ w : Equiv.Perm (Fin n), polyHom R n (P w) * tw R w) = 0 ↔
      ∀ w : Equiv.Perm (Fin n), P w = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ Finset.sum_eq_zero fun w _ ↦ by rw [h w, map_zero, zero_mul]⟩
  have hop := congrArg (polyRep R n) h
  simp only [map_sum, map_mul, polyRep_polyHom, polyRep_tw, map_zero] at hop
  exact MvPolynomial.eq_zero_of_sum_lmul_comp_permDividedDiff_eq_zero hop

private noncomputable def polyDecompMap (R : Type*) [CommRing R] (n : ℕ) :
    (Equiv.Perm (Fin n) → MvPolynomial (Fin n) R) →ₗ[R] NilHeckeAlgebra R n where
  toFun P := ∑ w : Equiv.Perm (Fin n), polyHom R n (P w) * tw R w
  map_add' P Q := by simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' c P := by
    simp only [Pi.smul_apply, map_smul, smul_mul_assoc, Finset.smul_sum, RingHom.id_apply]

private lemma polyDecompMap_apply {R : Type*} [CommRing R] {n : ℕ}
    (P : Equiv.Perm (Fin n) → MvPolynomial (Fin n) R) :
    polyDecompMap R n P = ∑ w : Equiv.Perm (Fin n), polyHom R n (P w) * tw R w := (rfl)

private lemma polyDecompMap_bijective (R : Type*) [CommRing R] (n : ℕ) :
    Function.Bijective (polyDecompMap R n) := by
  refine ⟨?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact fun P hP ↦ funext (sum_polyHom_mul_tw_eq_zero_iff.mp hP)
  · rw [← LinearMap.range_eq_top, eq_top_iff, ← span_range_basisElem R n, Submodule.span_le]
    rintro _ ⟨⟨m, w₀⟩, rfl⟩; classical
    refine ⟨Pi.single w₀ (MvPolynomial.monomial m 1), ?_⟩
    rw [polyDecompMap_apply, Finset.sum_eq_single w₀]
    · rw [Pi.single_eq_same, basisElem_def]
    · intro w _ hw; rw [Pi.single_eq_of_ne hw, map_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ w₀) h

/-- Explicit `R`-linear isomorphism
`(Equiv.Perm (Fin n) → MvPolynomial (Fin n) R) ≃ₗ[R] NilHeckeAlgebra R n` sending
`P ↦ ∑ w, polyHom R n (P w) * tw R w`. -/
noncomputable def polyDecompEquiv (R : Type*) [CommRing R] (n : ℕ) :
    (Equiv.Perm (Fin n) → MvPolynomial (Fin n) R) ≃ₗ[R] NilHeckeAlgebra R n :=
  LinearEquiv.ofBijective (polyDecompMap R n) (polyDecompMap_bijective R n)

/-- Evaluation of `polyDecompEquiv R n` on a coefficient family `P`. -/
@[simp, grind =] theorem polyDecompEquiv_apply {R : Type*} [CommRing R] {n : ℕ}
    (P : Equiv.Perm (Fin n) → MvPolynomial (Fin n) R) :
    polyDecompEquiv R n P = ∑ w : Equiv.Perm (Fin n), polyHom R n (P w) * tw R w := (rfl)

/-- Left `MvPolynomial (Fin n) R`-linearity of `polyDecompEquiv R n`. -/
@[grind =] theorem polyHom_mul_polyDecompEquiv {R : Type*} [CommRing R] {n : ℕ}
    (f : MvPolynomial (Fin n) R) (P : Equiv.Perm (Fin n) → MvPolynomial (Fin n) R) :
    polyHom R n f * polyDecompEquiv R n P = polyDecompEquiv R n (fun w ↦ f * P w) := by
  simp only [polyDecompEquiv_apply, Finset.mul_sum, ← mul_assoc, ← map_mul]

/-- Unique polynomial-crossing decomposition of every element of `NilHeckeAlgebra R n`. -/
theorem existsUnique_polyDecomp {R : Type*} [CommRing R] {n : ℕ} (h : NilHeckeAlgebra R n) :
    ∃! P : Equiv.Perm (Fin n) → MvPolynomial (Fin n) R,
      h = ∑ w : Equiv.Perm (Fin n), polyHom R n (P w) * tw R w :=
  ⟨(polyDecompEquiv R n).symm h, ((polyDecompEquiv R n).apply_symm_apply h).symm, fun _ hP ↦
    (polyDecompEquiv R n).injective
      (hP.symm.trans ((polyDecompEquiv R n).apply_symm_apply h).symm)⟩

/-- Kostant–Kumar free left `MvPolynomial (Fin n) R`-module basis `(tw R w)_{w ∈ S_n}` of
`NilHeckeAlgebra R n` under the scalar action induced by `(polyHom R n).toRingHom`. -/
noncomputable def basisTw (R : Type*) [CommRing R] (n : ℕ) :
    let _ : Module (MvPolynomial (Fin n) R) (NilHeckeAlgebra R n) :=
      (polyHom R n).toRingHom.toModule
    Module.Basis (Equiv.Perm (Fin n)) (MvPolynomial (Fin n) R) (NilHeckeAlgebra R n) := by
  let _ : Module (MvPolynomial (Fin n) R) (NilHeckeAlgebra R n) :=
    (polyHom R n).toRingHom.toModule
  let e : (Equiv.Perm (Fin n) → MvPolynomial (Fin n) R) ≃ₗ[MvPolynomial (Fin n) R]
      NilHeckeAlgebra R n :=
    { (polyDecompEquiv R n).toAddEquiv with
      map_smul' f P := (polyHom_mul_polyDecompEquiv f P).symm }
  exact Module.Basis.ofRepr (e.symm.trans
    (Finsupp.linearEquivFunOnFinite (MvPolynomial (Fin n) R)
      (MvPolynomial (Fin n) R) (Equiv.Perm (Fin n))).symm)

/-- Evaluation of the left polynomial basis `basisTw R n` at `w` is `tw R w`. -/
@[simp, grind =] theorem basisTw_apply {R : Type*} [CommRing R] {n : ℕ}
    (w : Equiv.Perm (Fin n)) :
    (let _ : Module (MvPolynomial (Fin n) R) (NilHeckeAlgebra R n) :=
      (polyHom R n).toRingHom.toModule
    basisTw R n w) = tw R w := by
  classical
  change ∑ u : Equiv.Perm (Fin n), polyHom R n (Finsupp.single w 1 u) * tw R u = tw R w
  rw [Finset.sum_eq_single w]
  · rw [Finsupp.single_eq_same, map_one, one_mul]
  · intro u _ hu; rw [Finsupp.single_eq_of_ne hu, map_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ w) h

/-- Over `[Nontrivial R]`, `NilHeckeAlgebra R n` is free of finite rank `n!` as a left
`MvPolynomial (Fin n) R`-module via `(polyHom R n).toRingHom`. -/
theorem finrank_polyModule (R : Type*) [CommRing R] [Nontrivial R] (n : ℕ) :
    let _ : Module (MvPolynomial (Fin n) R) (NilHeckeAlgebra R n) :=
      (polyHom R n).toRingHom.toModule
    Module.Free (MvPolynomial (Fin n) R) (NilHeckeAlgebra R n) ∧
      Module.Finite (MvPolynomial (Fin n) R) (NilHeckeAlgebra R n) ∧
      Module.finrank (MvPolynomial (Fin n) R) (NilHeckeAlgebra R n) = n.factorial := by
  let _ : Module (MvPolynomial (Fin n) R) (NilHeckeAlgebra R n) :=
    (polyHom R n).toRingHom.toModule
  refine ⟨Module.Free.of_basis (basisTw R n), Module.Finite.of_basis (basisTw R n), ?_⟩
  rw [Module.finrank_eq_card_basis (basisTw R n), Fintype.card_perm, Fintype.card_fin]

/-- Over `[Nontrivial R]`, every crossing generator `t R r` in `NilHeckeAlgebra R n` is nonzero. -/
theorem t_ne_zero {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ} (r : Fin (n - 1)) :
    t R r ≠ 0 := fun h0 ↦ by
  have h := LinearMap.congr_fun (congrArg (polyRep R n) h0) (MvPolynomial.X (strand r))
  simp only [polyRep_t, MvPolynomial.adjDividedDiff_apply, MvPolynomial.swapDividedDiff_X_left,
    map_zero, LinearMap.zero_apply, one_ne_zero] at h

/-- Concrete witness over `ℤ` at `n = 2`: the crossing generator `t ℤ 0` is nonzero. -/
theorem t_int_zero_ne_zero : t ℤ (0 : Fin (2 - 1)) ≠ 0 := t_ne_zero (0 : Fin (2 - 1))

/-- Over `[Nontrivial R]`, `t R r` and `x R (strand r)` do not commute in `NilHeckeAlgebra R n`. -/
theorem t_mul_x_strand_ne_x_strand_mul_t {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ}
    (r : Fin (n - 1)) : t R r * x R (strand r) ≠ x R (strand r) * t R r := fun hcomm ↦ by
  have h := LinearMap.congr_fun (congrArg (polyRep R n) hcomm) 1
  rw [map_mul, map_mul, polyRep_t, polyRep_x] at h
  have hlhs : (MvPolynomial.adjDividedDiff R r *
      Algebra.lmul R (MvPolynomial (Fin n) R) (MvPolynomial.X (strand r))) 1 = 1 := by
    rw [mul_apply_eq_comp]
    have hmul1 : Algebra.lmul R (MvPolynomial (Fin n) R) (MvPolynomial.X (strand r)) 1 =
        MvPolynomial.X (strand r) := mul_one _
    rw [hmul1, MvPolynomial.adjDividedDiff_apply, MvPolynomial.swapDividedDiff_X_left]
  have hrhs : (Algebra.lmul R (MvPolynomial (Fin n) R) (MvPolynomial.X (strand r)) *
      MvPolynomial.adjDividedDiff R r) 1 = 0 := by
    rw [mul_apply_eq_comp, MvPolynomial.adjDividedDiff_apply, MvPolynomial.swapDividedDiff_one,
      map_zero]
  rw [hlhs, hrhs] at h; exact one_ne_zero h

/-- Concrete witness over `ℤ` at `n = 2`: `t ℤ 0 * x ℤ 0 ≠ x ℤ 0 * t ℤ 0`. -/
theorem t_int_zero_not_comm_x_zero :
    t ℤ (0 : Fin (2 - 1)) * x ℤ (0 : Fin 2) ≠ x ℤ (0 : Fin 2) * t ℤ (0 : Fin (2 - 1)) := by
  have hs0 : strand (n := 2) (0 : Fin (2 - 1)) = 0 := Fin.ext (by simp)
  simpa only [hs0] using t_mul_x_strand_ne_x_strand_mul_t (R := ℤ) (0 : Fin (2 - 1))

end BasisAndFaithfulness

end NilHeckeAlgebra

end PaperLib

module

public import TauCeti.Algebra.Module.GradedModule.Shift
public import TauCeti.Algebra.Module.GradedModule.Trivial
public import TauCeti.LinearAlgebra.ExteriorAlgebra.IntegerGrading
public import TauCeti.LinearAlgebra.SignedSymmetricAlgebra.Grading
public import TauCeti.LinearAlgebra.SignedSymmetricAlgebra.WordLength
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Homogeneous

import PaperLib.LinearAlgebra.SymmetricAlgebra.SignedPresentation
import TauCeti.Algebra.CharP.Invertible
import TauCeti.LinearAlgebra.SignedSymmetricAlgebra.Supercommutativity

/-!
# Concentrated Internal Gradings, Symmetric/Exterior Comparisons, and Characteristic-2 Sharpness

This module develops (proved unconditionally under standard Lean axioms) degree-`d` concentrated
internal gradings, canonical symmetric and exterior algebra comparisons for `TauCeti.SignedSym G`,
and the characteristic-`2` odd non-injectivity obstruction over arbitrary commutative rings:

1. **Concentrated internal gradings**: `PaperLib.InternalGrading.concentrated R V d`, placing `V`
   in degree `d` via `(TauCeti.InternalGrading.ofDecomposition (trivialGrading R V)).shift (-d)`.
2. **Purely even symmetric comparison**: when `∀ p : ℤ, Odd p → G.piece p = ⊥`, `SignedSym G` is
   commutative and isomorphic via `PaperLib.SignedSym.equivSymmetricAlgebra` to
   `SymmetricAlgebra R V` in all characteristics, identifying word-length pieces with
   `TauCeti.SymmetricAlgebra.homogeneousSubmodule`.
3. **Purely odd exterior comparison**: when `∀ p : ℤ, Even p → G.piece p = ⊥`,
   `PaperLib.SignedSym.toExteriorAlgebra` is always surjective with word-length image `⋀[R]^n V`,
   upgrading to `PaperLib.SignedSym.equivExteriorAlgebra` under `Invertible (2 : R)` (and a graded
   isomorphism at `concentrated R V 1` against `TauCeti.ExteriorAlgebra.integerGrading`).
4. **Characteristic-`2` odd obstruction**: over `ZMod 2`,
   `PaperLib.SignedSym.zmodTwoConcentratedOneEquivPolynomial` identifies
   `SignedSym (concentrated (ZMod 2) (ZMod 2) 1)` with `Polynomial (ZMod 2)`, witnessing
   `generator _ 1 ^ 2 ≠ 0` and `PaperLib.SignedSym.not_injective_toExteriorAlgebra_zmodTwo`.

## Main definitions

* `PaperLib.InternalGrading.concentrated`: degree-`d` concentrated internal `ℤ`-grading on `V`.
* `PaperLib.SignedSym.toSymmetricAlgebra`, `PaperLib.SignedSym.ofSymmetricAlgebra`,
  `PaperLib.SignedSym.equivSymmetricAlgebra`,
  `PaperLib.SignedSym.concentratedEvenEquivSymmetricAlgebra`: symmetric algebra comparison for
  purely even gradings.
* `PaperLib.SignedSym.toExteriorAlgebra`, `PaperLib.SignedSym.ofExteriorAlgebra`,
  `PaperLib.SignedSym.equivExteriorAlgebra`,
  `PaperLib.SignedSym.concentratedOddEquivExteriorAlgebra`,
  `PaperLib.SignedSym.concentratedOneGradedToExterior`,
  `PaperLib.SignedSym.concentratedOneGradedOfExterior`: exterior algebra comparisons for purely
  odd gradings.
* `PaperLib.SignedSym.zmodTwoConcentratedOneToPoly`,
  `PaperLib.SignedSym.zmodTwoConcentratedOneEquivPolynomial`: polynomial equivalence over `ZMod 2`.

## Main results

* `PaperLib.InternalGrading.concentrated_piece_self`,
  `PaperLib.InternalGrading.concentrated_piece_of_ne`,
  `PaperLib.InternalGrading.mem_concentrated_piece_iff`,
  `PaperLib.InternalGrading.concentrated_zero`, `PaperLib.InternalGrading.concentrated_shift`.
* `PaperLib.SignedSym.signedSymPiece_eq_bot_of_odd_piece_eq_bot`,
  `PaperLib.SignedSym.mul_comm_of_odd_piece_eq_bot`,
  `PaperLib.SignedSym.map_equivSymmetricAlgebra_lengthPiece`.
* `PaperLib.SignedSym.toExteriorAlgebra_surjective`,
  `PaperLib.SignedSym.map_toExteriorAlgebra_lengthPiece`,
  `PaperLib.SignedSym.generator_sq_eq_zero_of_even_eq_bot`,
  `PaperLib.SignedSym.map_toExteriorAlgebra_concentrated_one_piece`,
  `PaperLib.SignedSym.concentratedOneEquivExterior_mem_iff`.
* `PaperLib.SignedSym.generator_zmodTwo_concentrated_one_sq_ne_zero`,
  `PaperLib.SignedSym.not_injective_toExteriorAlgebra_zmodTwo`.

## References

* [N. Bourbaki, *Algebra. I. Chapters 1–3*][bourbaki1989] (1998), Springer-Verlag, Berlin, Ch. III,
  ISBN 3-540-64243-9.
* [D. Eisenbud, *Commutative Algebra*][Eisenbud1995] (1995), Springer, New York,
  doi:10.1007/978-1-4612-5350-1.

## Tags

signed symmetric algebra, concentrated grading, symmetric algebra, exterior algebra,
characteristic two
-/

public section

namespace PaperLib

open TauCeti

/-! ### 1. Degree-`d` concentrated internal gradings -/

namespace InternalGrading

open TauCeti.InternalGrading

section Concentrated

variable (R V : Type*) [Semiring R] [AddCommMonoid V] [Module R V]

/-- The degree-`d` concentrated internal `ℤ`-grading on an `R`-module `V`, placing `V` in degree
`d` and `⊥` in every degree `p ≠ d` via `(ofDecomposition (trivialGrading R V)).shift (-d)`. -/
noncomputable def concentrated (d : ℤ) : InternalGrading R V ℤ :=
  (ofDecomposition (trivialGrading R V)).shift (-d)

/-- Explicit definition of `PaperLib.InternalGrading.concentrated` via `shift (-d)`. -/
theorem concentrated_def (d : ℤ) :
    concentrated R V d = (ofDecomposition (trivialGrading R V)).shift (-d) := (rfl)

/-- Explicit piece formula for `PaperLib.InternalGrading.concentrated R V d`. -/
theorem concentrated_piece (d p : ℤ) :
    (concentrated R V d).piece p = if p = d then ⊤ else ⊥ := by
  rw [concentrated_def, shift_piece, ofDecomposition_piece]
  by_cases hp : p = d
  · subst hp; simp
  · rw [ite_eq_right hp, trivialGrading_eq_bot R V (by omega)]

/-- The degree-`d` piece of `concentrated R V d` is the whole module `⊤`. -/
@[simp, grind =]
theorem concentrated_piece_self (d : ℤ) : (concentrated R V d).piece d = ⊤ := by
  simp [concentrated_piece]

/-- Every piece of `concentrated R V d` in degree `p ≠ d` is `⊥`. -/
theorem concentrated_piece_of_ne {d p : ℤ} (hp : p ≠ d) :
    (concentrated R V d).piece p = ⊥ := by
  simp [concentrated_piece, hp]

variable {R V} in
/-- An element `v : V` lies in `(concentrated R V d).piece p` if and only if `p = d` or `v = 0`. -/
@[simp, grind =]
theorem mem_concentrated_piece_iff {d p : ℤ} {v : V} :
    v ∈ (concentrated R V d).piece p ↔ p = d ∨ v = 0 := by
  rw [concentrated_piece]; by_cases hp : p = d <;> simp [hp]

/-- The degree-`0` concentrated grading coincides with `ofDecomposition (trivialGrading R V)`. -/
@[simp]
theorem concentrated_zero :
    concentrated R V 0 = InternalGrading.ofDecomposition (trivialGrading R V) := by
  rw [concentrated_def, neg_zero, shift_zero]

/-- Shifting `concentrated R V d` by `c` yields `concentrated R V (d - c)`. -/
@[simp]
theorem concentrated_shift (d c : ℤ) :
    (concentrated R V d).shift c = concentrated R V (d - c) := by
  ext p; simp only [shift_piece, concentrated_piece]
  by_cases h : p + c = d
  · rw [ite_eq_left h, ite_eq_left (by omega)]
  · rw [ite_eq_right h, ite_eq_right (by omega)]

/-- A grading concentrated in an even degree `2 * k` vanishes in all odd degrees. -/
theorem concentrated_even_odd_piece_eq_bot (k : ℤ) {p : ℤ} (hp : Odd p) :
    (concentrated R V (2 * k)).piece p = ⊥ := by
  obtain ⟨m, rfl⟩ := hp; exact concentrated_piece_of_ne R V (by omega)

/-- A grading concentrated in an odd degree `2 * k + 1` vanishes in all even degrees. -/
theorem concentrated_odd_even_piece_eq_bot (k : ℤ) {p : ℤ} (hp : Even p) :
    (concentrated R V (2 * k + 1)).piece p = ⊥ := by
  obtain ⟨m, rfl⟩ := hp; exact concentrated_piece_of_ne R V (by omega)

/-- The degree-`1` concentrated grading vanishes in all even degrees. -/
theorem concentrated_one_even_piece_eq_bot {p : ℤ} (hp : Even p) :
    (concentrated R V 1).piece p = ⊥ := by
  simpa using concentrated_odd_even_piece_eq_bot R V 0 hp

end Concentrated

end InternalGrading

/-! ### 2. Purely even gradings and comparison with the symmetric algebra -/

namespace SignedSym

open TauCeti.SignedSym
open PaperLib.InternalGrading

section EvenComparison

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

private theorem map_range_pow_eq {A B M : Type*} [Semiring A] [Semiring B]
    [Algebra R A] [Algebra R B] [AddCommMonoid M] [Module R M]
    (ιA : M →ₗ[R] A) (ιB : M →ₗ[R] B) (φ : A →ₐ[R] B) (hφ : ∀ m, φ (ιA m) = ιB m) (n : ℕ) :
    ((LinearMap.range ιA) ^ n).map φ.toLinearMap = (LinearMap.range ιB) ^ n := by
  rw [Submodule.map_pow, ← LinearMap.range_comp]
  congr 2
  exact LinearMap.ext hφ

/-- When `G` is supported purely in even degrees (`G.piece p = ⊥` for all odd `p`), every odd
input-degree piece `signedSymPiece G p` vanishes as well. -/
theorem signedSymPiece_eq_bot_of_odd_piece_eq_bot (G : InternalGrading R V ℤ)
    (heven : ∀ p : ℤ, Odd p → G.piece p = ⊥) {p : ℤ} (hp : Odd p) :
    signedSymPiece G p = ⊥ := by
  rw [signedSymPiece_eq_span, Submodule.span_eq_bot]
  rintro a ⟨n, d, x, hx, rfl, rfl⟩
  have hex : ∃ i, Odd (d i) := by
    by_contra! hnot
    have hsum_ev : Even (∑ i : Fin n, d i) :=
      Finset.sum_induction d Even (fun _ _ ha hb ↦ ha.add hb) ⟨0, rfl⟩ fun i _ ↦ hnot i
    exact (Int.not_odd_iff_even.mpr hsum_ev) hp
  obtain ⟨i, hi⟩ := hex
  have hxi : x i = 0 := (Submodule.eq_bot_iff _).mp (heven (d i) hi) (x i) (hx i)
  exact List.prod_eq_zero (List.mem_ofFn.mpr ⟨i, by simp [hxi]⟩)

/-- When `G` is supported purely in even degrees (`G.piece p = ⊥` for all odd `p`), multiplication
in `SignedSym G` is commutative over any commutative ring `R`. -/
theorem mul_comm_of_odd_piece_eq_bot (G : InternalGrading R V ℤ)
    (heven : ∀ p : ℤ, Odd p → G.piece p = ⊥) (a b : SignedSym G) :
    a * b = b * a :=
  (forall_mul_comm_iff_generator_odd G).mpr (fun p _ hp _ x hx _ _ ↦ by
    simp [(Submodule.eq_bot_iff _).mp (heven p hp) x hx]) a b

/-- The canonical `R`-algebra comparison morphism `SignedSym G →ₐ[R] SymmetricAlgebra R V` for any
internal grading `G` supported in even degrees, sending `generator G v` to
`SymmetricAlgebra.ι R V v`. -/
def toSymmetricAlgebra (G : InternalGrading R V ℤ)
    (heven : ∀ p : ℤ, Odd p → G.piece p = ⊥) : SignedSym G →ₐ[R] SymmetricAlgebra R V :=
  lift G (SymmetricAlgebra.ι R V) fun p q x y hx _ ↦ by
    rcases Int.even_or_odd p with hp | hp
    · rw [← Int.negOnePow_def, Int.negOnePow_even _ (hp.mul_right q), one_smul, mul_comm]
    · simp [(Submodule.eq_bot_iff _).mp (heven p hp) x hx]

/-- Explicit definition of `PaperLib.SignedSym.toSymmetricAlgebra`. -/
theorem toSymmetricAlgebra_def (G : InternalGrading R V ℤ)
    (heven : ∀ p : ℤ, Odd p → G.piece p = ⊥) :
    toSymmetricAlgebra G heven =
      lift G (SymmetricAlgebra.ι R V) fun p q x y hx _ ↦ by
        rcases Int.even_or_odd p with hp | hp
        · rw [← Int.negOnePow_def, Int.negOnePow_even _ (hp.mul_right q), one_smul, mul_comm]
        · simp [(Submodule.eq_bot_iff _).mp (heven p hp) x hx] := (rfl)

/-- `toSymmetricAlgebra G heven` sends `generator G v` to `SymmetricAlgebra.ι R V v`. -/
@[simp, grind =]
theorem toSymmetricAlgebra_generator (G : InternalGrading R V ℤ)
    (heven : ∀ p : ℤ, Odd p → G.piece p = ⊥) (v : V) :
    toSymmetricAlgebra G heven (generator G v) = SymmetricAlgebra.ι R V v :=
  lift_generator G _ _ v

/-- The inverse `R`-algebra morphism `SymmetricAlgebra R V →ₐ[R] SignedSym G` for any internal
grading `G` supported in even degrees, sending `SymmetricAlgebra.ι R V v` to `generator G v`. -/
def ofSymmetricAlgebra (G : InternalGrading R V ℤ)
    (heven : ∀ p : ℤ, Odd p → G.piece p = ⊥) : SymmetricAlgebra R V →ₐ[R] SignedSym G :=
  let _ : CommRing (SignedSym G) :=
    { (inferInstance : Ring (SignedSym G)) with mul_comm := mul_comm_of_odd_piece_eq_bot G heven }
  SymmetricAlgebra.lift (generator G)

/-- Explicit definition of `PaperLib.SignedSym.ofSymmetricAlgebra`. -/
theorem ofSymmetricAlgebra_def (G : InternalGrading R V ℤ)
    (heven : ∀ p : ℤ, Odd p → G.piece p = ⊥) :
    ofSymmetricAlgebra G heven =
      let _ : CommRing (SignedSym G) :=
        { (inferInstance : Ring (SignedSym G)) with
          mul_comm := mul_comm_of_odd_piece_eq_bot G heven }
      SymmetricAlgebra.lift (generator G) := (rfl)

/-- `ofSymmetricAlgebra G heven` sends `SymmetricAlgebra.ι R V v` to `generator G v`. -/
@[simp, grind =]
theorem ofSymmetricAlgebra_ι (G : InternalGrading R V ℤ)
    (heven : ∀ p : ℤ, Odd p → G.piece p = ⊥) (v : V) :
    ofSymmetricAlgebra G heven (SymmetricAlgebra.ι R V v) = generator G v := by
  let _ : CommRing (SignedSym G) :=
    { (inferInstance : Ring (SignedSym G)) with mul_comm := mul_comm_of_odd_piece_eq_bot G heven }
  exact SymmetricAlgebra.lift_ι_apply (generator G) v

/-- **Purely Even Symmetric Isomorphism**: when `G` is supported purely in even degrees,
`SignedSym G` is canonically isomorphic as an `R`-algebra to `SymmetricAlgebra R V` in all
characteristics. -/
def equivSymmetricAlgebra (G : InternalGrading R V ℤ)
    (heven : ∀ p : ℤ, Odd p → G.piece p = ⊥) : SignedSym G ≃ₐ[R] SymmetricAlgebra R V :=
  AlgEquiv.ofAlgHom (toSymmetricAlgebra G heven) (ofSymmetricAlgebra G heven)
    (SymmetricAlgebra.algHom_ext <| LinearMap.ext fun v ↦ by
      change toSymmetricAlgebra G heven (ofSymmetricAlgebra G heven (SymmetricAlgebra.ι R V v)) = _
      simp)
    (hom_ext G fun v ↦ by simp)

/-- Explicit definition of `(PaperLib.SignedSym.equivSymmetricAlgebra G heven).toAlgHom`. -/
theorem equivSymmetricAlgebra_def (G : InternalGrading R V ℤ)
    (heven : ∀ p : ℤ, Odd p → G.piece p = ⊥) :
    (equivSymmetricAlgebra G heven).toAlgHom = toSymmetricAlgebra G heven := (rfl)

/-- Evaluating `equivSymmetricAlgebra G heven` agrees with `toSymmetricAlgebra G heven`. -/
@[simp, grind =]
theorem equivSymmetricAlgebra_apply (G : InternalGrading R V ℤ)
    (heven : ∀ p : ℤ, Odd p → G.piece p = ⊥) (a : SignedSym G) :
    equivSymmetricAlgebra G heven a = toSymmetricAlgebra G heven a := (rfl)

/-- Evaluating `(equivSymmetricAlgebra G heven).symm` agrees with `ofSymmetricAlgebra G heven`. -/
@[simp, grind =]
theorem equivSymmetricAlgebra_symm_apply (G : InternalGrading R V ℤ)
    (heven : ∀ p : ℤ, Odd p → G.piece p = ⊥) (s : SymmetricAlgebra R V) :
    (equivSymmetricAlgebra G heven).symm s = ofSymmetricAlgebra G heven s := (rfl)

/-- `equivSymmetricAlgebra G heven` sends `generator G v` to `SymmetricAlgebra.ι R V v`. -/
theorem equivSymmetricAlgebra_generator (G : InternalGrading R V ℤ)
    (heven : ∀ p : ℤ, Odd p → G.piece p = ⊥) (v : V) :
    equivSymmetricAlgebra G heven (generator G v) = SymmetricAlgebra.ι R V v :=
  toSymmetricAlgebra_generator G heven v

/-- `(equivSymmetricAlgebra G heven).symm` sends `SymmetricAlgebra.ι R V v` to `generator G v`. -/
theorem equivSymmetricAlgebra_symm_ι (G : InternalGrading R V ℤ)
    (heven : ∀ p : ℤ, Odd p → G.piece p = ⊥) (v : V) :
    (equivSymmetricAlgebra G heven).symm (SymmetricAlgebra.ι R V v) = generator G v :=
  ofSymmetricAlgebra_ι G heven v

/-- Under `equivSymmetricAlgebra`, the word-length-`n` submodule `lengthPiece G n` maps onto the
degree-`n` homogeneous submodule `TauCeti.SymmetricAlgebra.homogeneousSubmodule R V n`. -/
theorem map_equivSymmetricAlgebra_lengthPiece (G : InternalGrading R V ℤ)
    (heven : ∀ p : ℤ, Odd p → G.piece p = ⊥) (n : ℕ) :
    (lengthPiece G n).map (equivSymmetricAlgebra G heven).toLinearMap =
      TauCeti.SymmetricAlgebra.homogeneousSubmodule R V n := by
  have hlin : (equivSymmetricAlgebra G heven).toLinearMap =
      (toSymmetricAlgebra G heven).toLinearMap :=
    LinearMap.ext (equivSymmetricAlgebra_apply G heven)
  rw [hlin, lengthPiece_def]
  exact map_range_pow_eq (generator G) (SymmetricAlgebra.ι R V) (toSymmetricAlgebra G heven)
    (toSymmetricAlgebra_generator G heven) n

/-- Specialization of `equivSymmetricAlgebra` to a module concentrated in an even degree `2 * k`. -/
noncomputable def concentratedEvenEquivSymmetricAlgebra (k : ℤ) :
    SignedSym (InternalGrading.concentrated R V (2 * k)) ≃ₐ[R] SymmetricAlgebra R V :=
  equivSymmetricAlgebra (InternalGrading.concentrated R V (2 * k)) fun _ hp ↦
    InternalGrading.concentrated_even_odd_piece_eq_bot R V k hp

/-- Explicit definition of `PaperLib.SignedSym.concentratedEvenEquivSymmetricAlgebra`. -/
theorem concentratedEvenEquivSymmetricAlgebra_def (k : ℤ) :
    concentratedEvenEquivSymmetricAlgebra (R := R) (V := V) k =
      equivSymmetricAlgebra (InternalGrading.concentrated R V (2 * k)) (fun _ hp ↦
        InternalGrading.concentrated_even_odd_piece_eq_bot R V k hp) := (rfl)

/-- `concentratedEvenEquivSymmetricAlgebra k` sends `generator _ v` to
`SymmetricAlgebra.ι R V v`. -/
@[simp, grind =]
theorem concentratedEvenEquivSymmetricAlgebra_generator (k : ℤ) (v : V) :
    concentratedEvenEquivSymmetricAlgebra k
      (generator (InternalGrading.concentrated R V (2 * k)) v) = SymmetricAlgebra.ι R V v := by
  rw [concentratedEvenEquivSymmetricAlgebra_def, equivSymmetricAlgebra_generator]

/-- `(concentratedEvenEquivSymmetricAlgebra k).symm` sends `SymmetricAlgebra.ι R V v` to
`generator (InternalGrading.concentrated R V (2 * k)) v`. -/
@[simp, grind =]
theorem concentratedEvenEquivSymmetricAlgebra_symm_ι (k : ℤ) (v : V) :
    (concentratedEvenEquivSymmetricAlgebra (R := R) (V := V) k).symm
      (SymmetricAlgebra.ι R V v) =
      generator (InternalGrading.concentrated R V (2 * k)) v := by
  rw [concentratedEvenEquivSymmetricAlgebra_def, equivSymmetricAlgebra_symm_ι]

end EvenComparison

/-! ### 3. Purely odd gradings and comparison with the exterior algebra -/

section OddComparison

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- The canonical `R`-algebra comparison morphism `SignedSym G →ₐ[R] ExteriorAlgebra R V` for any
internal grading `G` supported in odd degrees (`G.piece p = ⊥` for all even `p`), valid over any
commutative ring `R` without characteristic restrictions. -/
def toExteriorAlgebra (G : InternalGrading R V ℤ)
    (hodd : ∀ p : ℤ, Even p → G.piece p = ⊥) : SignedSym G →ₐ[R] ExteriorAlgebra R V :=
  lift G (ExteriorAlgebra.ι R) fun p q x y hx hy ↦ by
    rcases Int.even_or_odd p with hp | hp
    · simp [(Submodule.eq_bot_iff _).mp (hodd p hp) x hx]
    · rcases Int.even_or_odd q with hq | hq
      · simp [(Submodule.eq_bot_iff _).mp (hodd q hq) y hy]
      · rw [← Int.negOnePow_def, Int.negOnePow_odd _ (hp.mul hq), Units.smul_def, Units.val_neg,
          Units.val_one, neg_one_smul]
        exact eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap x y)

/-- Explicit definition of `PaperLib.SignedSym.toExteriorAlgebra`. -/
theorem toExteriorAlgebra_def (G : InternalGrading R V ℤ)
    (hodd : ∀ p : ℤ, Even p → G.piece p = ⊥) :
    toExteriorAlgebra G hodd =
      lift G (ExteriorAlgebra.ι R) fun p q x y hx hy ↦ by
        rcases Int.even_or_odd p with hp | hp
        · simp [(Submodule.eq_bot_iff _).mp (hodd p hp) x hx]
        · rcases Int.even_or_odd q with hq | hq
          · simp [(Submodule.eq_bot_iff _).mp (hodd q hq) y hy]
          · rw [← Int.negOnePow_def, Int.negOnePow_odd _ (hp.mul hq), Units.smul_def,
              Units.val_neg, Units.val_one, neg_one_smul]
            exact eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap x y) := (rfl)

/-- `toExteriorAlgebra G hodd` sends `generator G v` to `ExteriorAlgebra.ι R v`. -/
@[simp, grind =]
theorem toExteriorAlgebra_generator (G : InternalGrading R V ℤ)
    (hodd : ∀ p : ℤ, Even p → G.piece p = ⊥) (v : V) :
    toExteriorAlgebra G hodd (generator G v) = ExteriorAlgebra.ι R v :=
  lift_generator G _ _ v

/-- `toExteriorAlgebra G hodd` is surjective in every characteristic. -/
theorem toExteriorAlgebra_surjective (G : InternalGrading R V ℤ)
    (hodd : ∀ p : ℤ, Even p → G.piece p = ⊥) :
    Function.Surjective (toExteriorAlgebra G hodd) := by
  intro z
  induction z using ExteriorAlgebra.induction with
  | algebraMap r => exact ⟨algebraMap R (SignedSym G) r, AlgHom.commutes _ r⟩
  | ι v => exact ⟨generator G v, toExteriorAlgebra_generator G hodd v⟩
  | mul a b ha hb =>
    obtain ⟨a', rfl⟩ := ha; obtain ⟨b', rfl⟩ := hb; exact ⟨a' * b', map_mul _ _ _⟩
  | add a b ha hb =>
    obtain ⟨a', rfl⟩ := ha; obtain ⟨b', rfl⟩ := hb; exact ⟨a' + b', map_add _ _ _⟩

/-- In every characteristic, `toExteriorAlgebra G hodd` maps the word-length-`n` submodule
`lengthPiece G n` onto the `n`-th exterior power `⋀[R]^n V`. -/
theorem map_toExteriorAlgebra_lengthPiece (G : InternalGrading R V ℤ)
    (hodd : ∀ p : ℤ, Even p → G.piece p = ⊥) (n : ℕ) :
    (lengthPiece G n).map (toExteriorAlgebra G hodd).toLinearMap = ⋀[R]^n V := by
  rw [lengthPiece_def, ExteriorAlgebra.exteriorPower]
  exact map_range_pow_eq (generator G) (ExteriorAlgebra.ι R) (toExteriorAlgebra G hodd)
    (toExteriorAlgebra_generator G hodd) n

/-- When `G` is supported purely in odd degrees and `2` is invertible in `R`, every generator
`generator G v` (not only homogeneous ones) squares to zero in `SignedSym G`. -/
theorem generator_sq_eq_zero_of_even_eq_bot (G : InternalGrading R V ℤ)
    (hodd : ∀ p : ℤ, Even p → G.piece p = ⊥) [Invertible (2 : R)] (v : V) :
    generator G v * generator G v = 0 := by
  have hmem : generator G v ∈ parityGrading (signedSymPiece G) 1 := by
    induction v using DirectSum.Decomposition.inductionOn G.piece with
    | zero => simp
    | @homogeneous p x =>
      rcases Int.even_or_odd p with hp | hp
      · simp [(Submodule.eq_bot_iff _).mp (hodd p hp) x x.2]
      · obtain ⟨k, hk⟩ := hp
        have hp1 : (p : ZMod 2) = 1 := by rw [hk]; push_cast; simp [CharP.ofNat_eq_zero]
        simpa [hp1] using mem_parityGrading_of_mem (generator_mem_signedSymPiece G x.2)
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
  simpa only [pow_two] using sq_eq_zero_of_mem_parityGrading_one G hmem

/-- When `G` is supported in odd degrees and `Invertible (2 : R)`, the universal property of
`ExteriorAlgebra R V` yields the inverse `R`-algebra morphism
`ExteriorAlgebra R V →ₐ[R] SignedSym G` sending `ExteriorAlgebra.ι R v` to `generator G v`. -/
def ofExteriorAlgebra (G : InternalGrading R V ℤ)
    (hodd : ∀ p : ℤ, Even p → G.piece p = ⊥) [Invertible (2 : R)] :
    ExteriorAlgebra R V →ₐ[R] SignedSym G :=
  ExteriorAlgebra.lift R ⟨generator G, generator_sq_eq_zero_of_even_eq_bot G hodd⟩

/-- Explicit definition of `PaperLib.SignedSym.ofExteriorAlgebra`. -/
theorem ofExteriorAlgebra_def (G : InternalGrading R V ℤ)
    (hodd : ∀ p : ℤ, Even p → G.piece p = ⊥) [Invertible (2 : R)] :
    ofExteriorAlgebra G hodd =
      ExteriorAlgebra.lift R ⟨generator G, generator_sq_eq_zero_of_even_eq_bot G hodd⟩ := (rfl)

/-- `ofExteriorAlgebra G hodd` sends `ExteriorAlgebra.ι R v` to `generator G v`. -/
@[simp, grind =]
theorem ofExteriorAlgebra_ι (G : InternalGrading R V ℤ)
    (hodd : ∀ p : ℤ, Even p → G.piece p = ⊥) [Invertible (2 : R)] (v : V) :
    ofExteriorAlgebra G hodd (ExteriorAlgebra.ι R v) = generator G v :=
  ExteriorAlgebra.lift_ι_apply R (generator G) (generator_sq_eq_zero_of_even_eq_bot G hodd) v

/-- **Purely Odd Exterior Isomorphism (`2 ∈ Rˣ`)**: when `G` is supported purely in odd degrees and
`2` is invertible in `R`, `SignedSym G` is canonically isomorphic to `ExteriorAlgebra R V`. -/
def equivExteriorAlgebra (G : InternalGrading R V ℤ)
    (hodd : ∀ p : ℤ, Even p → G.piece p = ⊥) [Invertible (2 : R)] :
    SignedSym G ≃ₐ[R] ExteriorAlgebra R V :=
  AlgEquiv.ofAlgHom (toExteriorAlgebra G hodd) (ofExteriorAlgebra G hodd)
    (ExteriorAlgebra.hom_ext <| LinearMap.ext fun v ↦ by
      change toExteriorAlgebra G hodd (ofExteriorAlgebra G hodd (ExteriorAlgebra.ι R v)) = _
      simp)
    (hom_ext G fun v ↦ by simp)

/-- Explicit definition of `(PaperLib.SignedSym.equivExteriorAlgebra G hodd).toAlgHom`. -/
theorem equivExteriorAlgebra_def (G : InternalGrading R V ℤ)
    (hodd : ∀ p : ℤ, Even p → G.piece p = ⊥) [Invertible (2 : R)] :
    (equivExteriorAlgebra G hodd).toAlgHom = toExteriorAlgebra G hodd := (rfl)

/-- Evaluating `equivExteriorAlgebra G hodd` agrees with `toExteriorAlgebra G hodd`. -/
@[simp, grind =]
theorem equivExteriorAlgebra_apply (G : InternalGrading R V ℤ)
    (hodd : ∀ p : ℤ, Even p → G.piece p = ⊥) [Invertible (2 : R)] (a : SignedSym G) :
    equivExteriorAlgebra G hodd a = toExteriorAlgebra G hodd a := (rfl)

/-- Evaluating `(equivExteriorAlgebra G hodd).symm` agrees with `ofExteriorAlgebra G hodd`. -/
@[simp, grind =]
theorem equivExteriorAlgebra_symm_apply (G : InternalGrading R V ℤ)
    (hodd : ∀ p : ℤ, Even p → G.piece p = ⊥) [Invertible (2 : R)] (z : ExteriorAlgebra R V) :
    (equivExteriorAlgebra G hodd).symm z = ofExteriorAlgebra G hodd z := (rfl)

/-- `equivExteriorAlgebra G hodd` sends `generator G v` to `ExteriorAlgebra.ι R v`. -/
theorem equivExteriorAlgebra_generator (G : InternalGrading R V ℤ)
    (hodd : ∀ p : ℤ, Even p → G.piece p = ⊥) [Invertible (2 : R)] (v : V) :
    equivExteriorAlgebra G hodd (generator G v) = ExteriorAlgebra.ι R v :=
  toExteriorAlgebra_generator G hodd v

/-- `(equivExteriorAlgebra G hodd).symm` sends `ExteriorAlgebra.ι R v` to `generator G v`. -/
theorem equivExteriorAlgebra_symm_ι (G : InternalGrading R V ℤ)
    (hodd : ∀ p : ℤ, Even p → G.piece p = ⊥) [Invertible (2 : R)] (v : V) :
    (equivExteriorAlgebra G hodd).symm (ExteriorAlgebra.ι R v) = generator G v :=
  ofExteriorAlgebra_ι G hodd v

/-- Specialization of `equivExteriorAlgebra` to a module concentrated in an odd degree `2 * k + 1`
when `Invertible (2 : R)`. -/
noncomputable def concentratedOddEquivExteriorAlgebra (k : ℤ) [Invertible (2 : R)] :
    SignedSym (InternalGrading.concentrated R V (2 * k + 1)) ≃ₐ[R] ExteriorAlgebra R V :=
  equivExteriorAlgebra (InternalGrading.concentrated R V (2 * k + 1)) fun _ hp ↦
    InternalGrading.concentrated_odd_even_piece_eq_bot R V k hp

/-- Explicit definition of `PaperLib.SignedSym.concentratedOddEquivExteriorAlgebra`. -/
theorem concentratedOddEquivExteriorAlgebra_def (k : ℤ) [Invertible (2 : R)] :
    concentratedOddEquivExteriorAlgebra (R := R) (V := V) k =
      equivExteriorAlgebra (InternalGrading.concentrated R V (2 * k + 1)) (fun _ hp ↦
        InternalGrading.concentrated_odd_even_piece_eq_bot R V k hp) := (rfl)

/-- `concentratedOddEquivExteriorAlgebra k` sends `generator _ v` to `ExteriorAlgebra.ι R v`. -/
@[simp, grind =]
theorem concentratedOddEquivExteriorAlgebra_generator (k : ℤ) [Invertible (2 : R)] (v : V) :
    concentratedOddEquivExteriorAlgebra k
      (generator (InternalGrading.concentrated R V (2 * k + 1)) v) = ExteriorAlgebra.ι R v := by
  rw [concentratedOddEquivExteriorAlgebra_def, equivExteriorAlgebra_generator]

/-- `(concentratedOddEquivExteriorAlgebra k).symm` sends `ExteriorAlgebra.ι R v` to
`generator (InternalGrading.concentrated R V (2 * k + 1)) v`. -/
@[simp, grind =]
theorem concentratedOddEquivExteriorAlgebra_symm_ι (k : ℤ) [Invertible (2 : R)] (v : V) :
    (concentratedOddEquivExteriorAlgebra (R := R) (V := V) k).symm (ExteriorAlgebra.ι R v) =
      generator (InternalGrading.concentrated R V (2 * k + 1)) v := by
  rw [concentratedOddEquivExteriorAlgebra_def, equivExteriorAlgebra_symm_ι]

/-- At `G = InternalGrading.concentrated R V 1`, every nonnegative input-degree piece
`signedSymPiece G (n : ℤ)` coincides with the word-length-`n` submodule `lengthPiece G n`. -/
theorem signedSymPiece_concentrated_one_natCast (n : ℕ) :
    signedSymPiece (InternalGrading.concentrated R V 1) (n : ℤ) =
      lengthPiece (InternalGrading.concentrated R V 1) n := by
  let G₁ := InternalGrading.concentrated R V 1
  refine le_antisymm ?_ ?_
  · rw [signedSymPiece_eq_span, Submodule.span_le]
    rintro a ⟨m, d, x, hx, hd, rfl⟩
    by_cases hzero : ∃ i, x i = 0
    · obtain ⟨i, hi⟩ := hzero
      rw [List.prod_eq_zero (List.mem_ofFn.mpr ⟨i, by simp [hi]⟩)]
      exact zero_mem _
    · push Not at hzero
      have hd1 : ∀ j, d j = 1 := fun j ↦
        (InternalGrading.mem_concentrated_piece_iff.mp (hx j)).resolve_right (hzero j)
      have hmn : m = n := by
        have hsum : ∑ j : Fin m, d j = (m : ℤ) := by simp [hd1]
        omega
      subst hmn; exact word_mem_lengthPiece G₁ x
  · rw [lengthPiece_eq_span, Submodule.span_le]
    rintro a ⟨x, rfl⟩; rw [signedSymPiece_eq_span]
    exact Submodule.subset_span ⟨n, fun _ ↦ 1, x, fun _ ↦ by simp, by simp, rfl⟩

/-- At `G = InternalGrading.concentrated R V 1`, every negative input-degree piece vanishes. -/
theorem signedSymPiece_concentrated_one_of_neg {p : ℤ} (hp : p < 0) :
    signedSymPiece (InternalGrading.concentrated R V 1) p = ⊥ := by
  rw [signedSymPiece_eq_span, Submodule.span_eq_bot]
  rintro a ⟨m, d, x, hx, rfl, rfl⟩
  by_cases hzero : ∃ i, x i = 0
  · obtain ⟨i, hi⟩ := hzero; exact List.prod_eq_zero (List.mem_ofFn.mpr ⟨i, by simp [hi]⟩)
  · push Not at hzero
    have hd1 : ∀ j, d j = 1 := fun j ↦
      (InternalGrading.mem_concentrated_piece_iff.mp (hx j)).resolve_right (hzero j)
    have : ∑ j : Fin m, d j = (m : ℤ) := by simp [hd1]
    omega

/-- At `G = InternalGrading.concentrated R V 1`, `toExteriorAlgebra` maps each input-degree piece
`signedSymPiece G p` onto `TauCeti.ExteriorAlgebra.integerGrading R V p` in all characteristics. -/
theorem map_toExteriorAlgebra_concentrated_one_piece (p : ℤ) :
    (signedSymPiece (InternalGrading.concentrated R V 1) p).map
        (toExteriorAlgebra (InternalGrading.concentrated R V 1)
          (fun _ hp ↦ InternalGrading.concentrated_one_even_piece_eq_bot R V hp)).toLinearMap =
      TauCeti.ExteriorAlgebra.integerGrading R V p := by
  rcases lt_or_ge p 0 with hp | hp
  · rw [signedSymPiece_concentrated_one_of_neg hp,
      TauCeti.ExteriorAlgebra.integerGrading_of_neg hp, Submodule.map_bot]
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hp
    rw [signedSymPiece_concentrated_one_natCast, TauCeti.ExteriorAlgebra.integerGrading_natCast]
    exact map_toExteriorAlgebra_lengthPiece _ _ n

/-- Graded `R`-algebra comparison morphism from `SignedSym (concentrated R V 1)` to
`ExteriorAlgebra R V` equipped with `TauCeti.ExteriorAlgebra.integerGrading R V`. -/
noncomputable def concentratedOneGradedToExterior :
    signedSymPiece (InternalGrading.concentrated R V 1) →ₐᵍ[R]
      TauCeti.ExteriorAlgebra.integerGrading R V where
  toAlgHom := toExteriorAlgebra (InternalGrading.concentrated R V 1)
    fun _ hp ↦ InternalGrading.concentrated_one_even_piece_eq_bot R V hp
  map_mem {p _} ha := by
    rw [← map_toExteriorAlgebra_concentrated_one_piece p]
    exact Submodule.mem_map_of_mem ha

/-- Evaluating `concentratedOneGradedToExterior` agrees with `toExteriorAlgebra`. -/
@[simp, grind =]
theorem concentratedOneGradedToExterior_apply (a : SignedSym (InternalGrading.concentrated R V 1)) :
    concentratedOneGradedToExterior a =
      toExteriorAlgebra (InternalGrading.concentrated R V 1)
        (fun _ hp ↦ InternalGrading.concentrated_one_even_piece_eq_bot R V hp) a := (rfl)

/-- When `Invertible (2 : R)`, `ofExteriorAlgebra` at `G = concentrated R V 1` upgrades to the
inverse graded `R`-algebra morphism from `TauCeti.ExteriorAlgebra.integerGrading R V`. -/
noncomputable def concentratedOneGradedOfExterior [Invertible (2 : R)] :
    TauCeti.ExteriorAlgebra.integerGrading R V →ₐᵍ[R]
      signedSymPiece (InternalGrading.concentrated R V 1) where
  toAlgHom := ofExteriorAlgebra (InternalGrading.concentrated R V 1)
    fun _ hp ↦ InternalGrading.concentrated_one_even_piece_eq_bot R V hp
  map_mem {p z} hz := by
    let G₁ := InternalGrading.concentrated R V 1
    let hodd : ∀ q : ℤ, Even q → G₁.piece q = ⊥ :=
      fun _ hq ↦ InternalGrading.concentrated_one_even_piece_eq_bot R V hq
    rcases lt_or_ge p 0 with hp | hp
    · rw [TauCeti.ExteriorAlgebra.integerGrading_of_neg hp, Submodule.mem_bot] at hz; simp [hz]
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hp
      rw [TauCeti.ExteriorAlgebra.integerGrading_natCast] at hz
      rw [signedSymPiece_concentrated_one_natCast]
      have hmap : (⋀[R]^n V).map (ofExteriorAlgebra G₁ hodd).toLinearMap = lengthPiece G₁ n := by
        rw [ExteriorAlgebra.exteriorPower, lengthPiece_def]
        exact map_range_pow_eq (ExteriorAlgebra.ι R) (generator G₁) (ofExteriorAlgebra G₁ hodd)
          (ofExteriorAlgebra_ι G₁ hodd) n
      rw [← hmap]; exact Submodule.mem_map_of_mem hz

/-- Evaluating `concentratedOneGradedOfExterior` agrees with `ofExteriorAlgebra`. -/
@[simp, grind =]
theorem concentratedOneGradedOfExterior_apply [Invertible (2 : R)] (z : ExteriorAlgebra R V) :
    concentratedOneGradedOfExterior z =
      ofExteriorAlgebra (InternalGrading.concentrated R V 1)
        (fun _ hp ↦ InternalGrading.concentrated_one_even_piece_eq_bot R V hp) z := (rfl)

/-- Composing `concentratedOneGradedToExterior` with `concentratedOneGradedOfExterior` gives the
identity graded `R`-algebra homomorphism on `ExteriorAlgebra.integerGrading R V`. -/
@[simp]
theorem concentratedOneGradedToExterior_comp_ofExterior [Invertible (2 : R)] :
    (concentratedOneGradedToExterior (R := R) (V := V)).comp concentratedOneGradedOfExterior =
      GradedAlgHom.id R (TauCeti.ExteriorAlgebra.integerGrading R V) := by
  apply GradedAlgHom.coe_toAlgHom_injective
  refine ExteriorAlgebra.hom_ext <| LinearMap.ext fun v ↦ ?_
  change concentratedOneGradedToExterior (concentratedOneGradedOfExterior (ExteriorAlgebra.ι R v)) =
    ExteriorAlgebra.ι R v
  simp

/-- Composing `concentratedOneGradedOfExterior` with `concentratedOneGradedToExterior` gives the
identity graded `R`-algebra homomorphism on `signedSymPiece (concentrated R V 1)`. -/
@[simp]
theorem concentratedOneGradedOfExterior_comp_toExterior [Invertible (2 : R)] :
    (concentratedOneGradedOfExterior (R := R) (V := V)).comp concentratedOneGradedToExterior =
      GradedAlgHom.id R (signedSymPiece (InternalGrading.concentrated R V 1)) := by
  ext v; simp

/-- At `G = concentrated R V 1` with `Invertible (2 : R)`, `equivExteriorAlgebra` preserves all
homogeneous input/exterior degrees. -/
theorem concentratedOneEquivExterior_mem_iff [Invertible (2 : R)] {p : ℤ}
    {a : SignedSym (InternalGrading.concentrated R V 1)} :
    equivExteriorAlgebra (InternalGrading.concentrated R V 1)
        (fun _ hp ↦ InternalGrading.concentrated_one_even_piece_eq_bot R V hp) a ∈
        TauCeti.ExteriorAlgebra.integerGrading R V p ↔
      a ∈ signedSymPiece (InternalGrading.concentrated R V 1) p := by
  refine ⟨fun h ↦ ?_, fun h ↦ concentratedOneGradedToExterior.map_mem h⟩
  have hmem := GradedFunLike.map_mem concentratedOneGradedOfExterior h
  have h1 : concentratedOneGradedOfExterior
      (equivExteriorAlgebra (InternalGrading.concentrated R V 1)
        (fun _ hp ↦ InternalGrading.concentrated_one_even_piece_eq_bot R V hp) a) = a := by
    rw [equivExteriorAlgebra_apply, ← concentratedOneGradedToExterior_apply]
    exact GradedAlgHom.congr_fun concentratedOneGradedOfExterior_comp_toExterior a
  rwa [h1] at hmem

end OddComparison

/-! ### 4. Characteristic-`2` odd obstruction over `ZMod 2` -/

section CharTwoObstruction

/-- Forward `(ZMod 2)`-algebra morphism sending `generator _ c` to `c • Polynomial.X`. -/
noncomputable def zmodTwoConcentratedOneToPoly :
    SignedSym (InternalGrading.concentrated (ZMod 2) (ZMod 2) 1) →ₐ[ZMod 2]
      Polynomial (ZMod 2) :=
  lift (InternalGrading.concentrated (ZMod 2) (ZMod 2) 1)
    ((LinearMap.id : ZMod 2 →ₗ[ZMod 2] ZMod 2).smulRight Polynomial.X) fun p q _ _ _ _ ↦ by
      rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ (p * q)) with hs | hs
      · rw [hs, one_smul, mul_comm]
      · rw [hs, Units.smul_def, Units.val_neg, Units.val_one, neg_one_smul, mul_comm,
          CharTwo.neg_eq]

/-- Explicit definition of `PaperLib.SignedSym.zmodTwoConcentratedOneToPoly`. -/
theorem zmodTwoConcentratedOneToPoly_def :
    zmodTwoConcentratedOneToPoly =
      lift (InternalGrading.concentrated (ZMod 2) (ZMod 2) 1)
        ((LinearMap.id : ZMod 2 →ₗ[ZMod 2] ZMod 2).smulRight Polynomial.X)
        fun p q _ _ _ _ ↦ by
          rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ (p * q)) with hs | hs
          · rw [hs, one_smul, mul_comm]
          · rw [hs, Units.smul_def, Units.val_neg, Units.val_one, neg_one_smul, mul_comm,
              CharTwo.neg_eq] := (rfl)

/-- `zmodTwoConcentratedOneToPoly` sends `generator _ c` to `c • Polynomial.X`. -/
@[simp, grind =]
theorem zmodTwoConcentratedOneToPoly_generator (c : ZMod 2) :
    zmodTwoConcentratedOneToPoly
      (generator (InternalGrading.concentrated (ZMod 2) (ZMod 2) 1) c) = c • Polynomial.X :=
  lift_generator _ _ _ c

/-- **Characteristic-`2` Odd Polynomial Isomorphism**: over `ZMod 2`, the signed symmetric algebra
of `ZMod 2` concentrated in odd degree `1` is isomorphic to `Polynomial (ZMod 2)` via
`generator _ 1 ↦ Polynomial.X`. -/
noncomputable def zmodTwoConcentratedOneEquivPolynomial :
    SignedSym (InternalGrading.concentrated (ZMod 2) (ZMod 2) 1) ≃ₐ[ZMod 2]
      Polynomial (ZMod 2) :=
  AlgEquiv.ofAlgHom zmodTwoConcentratedOneToPoly
    (Polynomial.aeval (generator (InternalGrading.concentrated (ZMod 2) (ZMod 2) 1) 1))
    (Polynomial.algHom_ext <| by simp)
    (hom_ext _ fun c ↦ by
      change Polynomial.aeval (generator _ 1) (zmodTwoConcentratedOneToPoly (generator _ c)) =
        generator _ c
      rw [zmodTwoConcentratedOneToPoly_generator, map_smul, Polynomial.aeval_X,
        ← map_smul, smul_eq_mul, mul_one])

/-- Explicit definition of `PaperLib.SignedSym.zmodTwoConcentratedOneEquivPolynomial.toAlgHom`. -/
theorem zmodTwoConcentratedOneEquivPolynomial_def :
    zmodTwoConcentratedOneEquivPolynomial.toAlgHom = zmodTwoConcentratedOneToPoly := (rfl)

/-- `zmodTwoConcentratedOneEquivPolynomial` sends `generator _ c` to `c • Polynomial.X`. -/
@[simp, grind =]
theorem zmodTwoConcentratedOneEquivPolynomial_generator (c : ZMod 2) :
    zmodTwoConcentratedOneEquivPolynomial
      (generator (InternalGrading.concentrated (ZMod 2) (ZMod 2) 1) c) = c • Polynomial.X :=
  zmodTwoConcentratedOneToPoly_generator c

/-- `zmodTwoConcentratedOneEquivPolynomial` sends `generator _ 1` to `Polynomial.X`. -/
@[grind =]
theorem zmodTwoConcentratedOneEquivPolynomial_generator_one :
    zmodTwoConcentratedOneEquivPolynomial
      (generator (InternalGrading.concentrated (ZMod 2) (ZMod 2) 1) 1) = Polynomial.X := by
  simp

/-- The inverse `zmodTwoConcentratedOneEquivPolynomial.symm` evaluates a polynomial at
`generator _ 1`. -/
@[simp]
theorem zmodTwoConcentratedOneEquivPolynomial_symm_apply (f : Polynomial (ZMod 2)) :
    zmodTwoConcentratedOneEquivPolynomial.symm f =
      Polynomial.aeval (generator (InternalGrading.concentrated (ZMod 2) (ZMod 2) 1) 1) f := (rfl)

/-- The inverse `zmodTwoConcentratedOneEquivPolynomial.symm` sends `Polynomial.X` to
`generator _ 1`. -/
@[grind =]
theorem zmodTwoConcentratedOneEquivPolynomial_symm_X :
    zmodTwoConcentratedOneEquivPolynomial.symm Polynomial.X =
      generator (InternalGrading.concentrated (ZMod 2) (ZMod 2) 1) 1 := by
  simp

/-- Over `ZMod 2` in odd degree `1`, `generator _ 1 ^ 2 ≠ 0` in `SignedSym`, demonstrating
sharpness of `Invertible (2 : R)` in `generator_sq_eq_zero_of_even_eq_bot`. -/
theorem generator_zmodTwo_concentrated_one_sq_ne_zero :
    generator (InternalGrading.concentrated (ZMod 2) (ZMod 2) 1) 1 ^ 2 ≠ 0 := by
  intro hsq
  have hX : (Polynomial.X : Polynomial (ZMod 2)) ^ 2 = 0 := by
    simpa using congrArg zmodTwoConcentratedOneEquivPolynomial hsq
  have hcoeff := congrArg (fun p : Polynomial (ZMod 2) ↦ p.coeff 2) hX
  simp only [Polynomial.coeff_X_pow, ite_true, Polynomial.coeff_zero] at hcoeff
  exact one_ne_zero hcoeff

/-- Over `ZMod 2` in odd degree `1`, the canonical exterior comparison morphism `toExteriorAlgebra`
is *not* injective (`generator _ 1 ^ 2 ≠ 0` maps to `ExteriorAlgebra.ι (ZMod 2) 1 ^ 2 = 0`). -/
theorem not_injective_toExteriorAlgebra_zmodTwo :
    ¬ Function.Injective
      (toExteriorAlgebra (InternalGrading.concentrated (ZMod 2) (ZMod 2) 1) fun _ hp ↦
        InternalGrading.concentrated_one_even_piece_eq_bot (ZMod 2) (ZMod 2) hp) := by
  intro hinj
  let G₁ := InternalGrading.concentrated (ZMod 2) (ZMod 2) 1
  let hodd : ∀ p : ℤ, Even p → G₁.piece p = ⊥ :=
    fun _ hp ↦ InternalGrading.concentrated_one_even_piece_eq_bot (ZMod 2) (ZMod 2) hp
  have himg : toExteriorAlgebra G₁ hodd (generator G₁ 1 ^ 2) = toExteriorAlgebra G₁ hodd 0 := by
    rw [pow_two, map_mul, toExteriorAlgebra_generator, ExteriorAlgebra.ι_sq_zero, map_zero]
  exact generator_zmodTwo_concentrated_one_sq_ne_zero (hinj himg)

end CharTwoObstruction

end SignedSym

end PaperLib

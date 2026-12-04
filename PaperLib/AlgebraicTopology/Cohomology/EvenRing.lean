/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.Cohomology.ModTwoRing

import TauCeti.AlgebraicTopology.Cohomology.GradedCommutativity

/-!
# Even-Degree Singular Cohomology Ring

This module equips the even-degree external direct sum
`TopCat.EvenSingularCohomologyRing X K = ⨁ k : ℕ, H^{2k}(X; K)` over any commutative ring `K`
with its canonical `ℕ`-graded commutative `K`-algebra structure induced by the Alexander--Whitney
cup product `TopCat.singularCup` and unit `TopCat.singularCohomologyOne`, all unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Because every element
lies in even cohomological degree `2k`, Koszul signs `(-1)^{(2p)(2q)}` collapse to `+1` over an
arbitrary commutative ring `K` (`DirectSum.GCommRing`), yielding a strictly commutative `K`-algebra
together with its canonical injective `K`-algebra embedding into `X.SingularCohomologyRing K`,
contravariant functoriality, and sphere, nonempty-space, and empty-space witnesses.

## Main definitions

* `TopCat.EvenSingularCohomologyGrade`, `TopCat.instGOneEvenSingularCohomology`,
  `TopCat.instGMulEvenSingularCohomology`, `TopCat.instGRingEvenSingularCohomology`,
  `TopCat.instGCommRingEvenSingularCohomology`, `TopCat.instGAlgebraEvenSingularCohomology`:
  the even-degree singular cohomology family `k ↦ H^{2k}(X; K)` and its externally graded
  commutative ring and `K`-algebra instances.
* `TopCat.EvenSingularCohomologyRing`, `TopCat.evenToSingularCohomologyRing`,
  `TopCat.evenSingularCohomologyRingMap`:
  the commutative even-degree singular cohomology `K`-algebra, its canonical `K`-algebra inclusion
  `H^{2*}(X; K) →ₐ[K] H^*(X; K)`, and contravariant `K`-algebra pullback maps.

## Main results

* `TopCat.evenSingularCohomologyRing_one`, `TopCat.evenSingularCohomologyRing_of_mul_of`,
  `TopCat.algebraMap_evenSingularCohomologyRing`:
  unit, cup-product multiplication, and structure-map formulas in `X.EvenSingularCohomologyRing K`.
* `TopCat.evenToSingularCohomologyRing_of`, `TopCat.evenToSingularCohomologyRing_apply_two_mul`,
  `TopCat.evenToSingularCohomologyRing_injective`:
  evaluation and injectivity of `evenToSingularCohomologyRing`.
* `TopCat.evenSingularCohomologyRingMap_of`, `TopCat.evenSingularCohomologyRingMap_id`,
  `TopCat.evenSingularCohomologyRingMap_comp`, `TopCat.evenToSingularCohomologyRing_comp_map`:
  contravariant functoriality and naturality with respect to `TopCat.singularCohomologyRingMap`.
* `TopCat.subsingleton_evenSingularCohomologyRing_of_isEmpty`,
  `TopCat.of_singularCohomologyTopCatSphereGenerator_ne_zero`,
  `TopCat.of_evenSphereGenerator_ne_zero`,
  `TopCat.nontrivial_evenSingularCohomologyRing_evenSphere`,
  `TopCat.nontrivial_evenSingularCohomologyRing_of_nonempty`:
  empty-space subsingleton, non-vanishing sphere generators in `SingularCohomologyRing` and
  `EvenSingularCohomologyRing`, and nontriviality results.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, Cambridge, 2002, §3.2,
  ISBN 0-521-79540-0.
* E. H. Spanier, *Algebraic Topology*, Springer, New York, 1981 (orig. 1966), §5.6,
  doi:10.1007/978-1-4684-9322-1.
* G. E. Bredon, *Topology and Geometry*, Graduate Texts in Mathematics 139, Springer, New York,
  1993, Ch. VI, §4, doi:10.1007/978-1-4757-6848-0.

## Tags

singular cohomology, even-degree cohomology ring, graded-commutative algebra, cup product
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped DirectSum

universe u

namespace TopCat

section EvenSingularCohomologyRing

variable (X : TopCat.{u}) (K : Type u) [CommRing K]

private lemma evenCast_singularCup_eq {p q n₁ n₂ : ℕ} (h₁ : p + q = n₁) (h₂ : p + q = n₂)
    (a : X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) p)
    (b : X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) q) :
    HEq (X.singularCup K (λ_ (𝟙_ (ModuleCat.{u} K))).inv (λ_ (𝟙_ (ModuleCat.{u} K))).hom
        p q n₁ h₁ a b)
      (X.singularCup K (λ_ (𝟙_ (ModuleCat.{u} K))).inv (λ_ (𝟙_ (ModuleCat.{u} K))).hom
        p q n₂ h₂ a b) := by
  subst h₁; subst h₂; rfl

private lemma evenSingularCup_unit_coassoc :
    (λ_ (𝟙_ (ModuleCat.{u} K))).inv ≫
        (λ_ (𝟙_ (ModuleCat.{u} K))).inv ▷ 𝟙_ (ModuleCat.{u} K) ≫
        (α_ (𝟙_ (ModuleCat.{u} K)) (𝟙_ (ModuleCat.{u} K)) (𝟙_ (ModuleCat.{u} K))).hom =
      (λ_ (𝟙_ (ModuleCat.{u} K))).inv ≫
        𝟙_ (ModuleCat.{u} K) ◁ (λ_ (𝟙_ (ModuleCat.{u} K))).inv := by
  monoidal

private lemma evenSingularCup_unit_assoc :
    (λ_ (𝟙_ (ModuleCat.{u} K))).hom ▷ 𝟙_ (ModuleCat.{u} K) ≫
        (λ_ (𝟙_ (ModuleCat.{u} K))).hom =
      (α_ (𝟙_ (ModuleCat.{u} K)) (𝟙_ (ModuleCat.{u} K)) (𝟙_ (ModuleCat.{u} K))).hom ≫
        𝟙_ (ModuleCat.{u} K) ◁ (λ_ (𝟙_ (ModuleCat.{u} K))).hom ≫
        (λ_ (𝟙_ (ModuleCat.{u} K))).hom := by
  monoidal

private lemma evenSingularCup_unit_comm :
    (β_ (𝟙_ (ModuleCat.{u} K)) (𝟙_ (ModuleCat.{u} K))).hom ≫ (λ_ (𝟙_ (ModuleCat.{u} K))).hom =
      (λ_ (𝟙_ (ModuleCat.{u} K))).hom := by
  rw [braiding_tensorUnit_left, ← unitors_inv_equal, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

private lemma evenSingularCup_smul_one_left (k : ℕ) (r : K)
    (a : X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) (2 * k)) :
    X.singularCup K (λ_ (𝟙_ (ModuleCat.{u} K))).inv (λ_ (𝟙_ (ModuleCat.{u} K))).hom
        0 (2 * k) (2 * k) (Nat.zero_add (2 * k)) (r • X.singularCohomologyOne K) a =
      r • a := by
  rw [LinearMap.map_smul₂, X.singularCup_singularCohomologyOne_left K (Nat.zero_add (2 * k))]

/-- The `k`-th even-degree singular cohomology module `H^{2k}(X; K)` of a topological space `X`
over a commutative ring `K`. -/
abbrev EvenSingularCohomologyGrade (k : ℕ) : Type u :=
  X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) (2 * k)

/-- Degree-zero graded identity `X.singularCohomologyOne K` for the even-degree singular cohomology
ring `k ↦ H^{2k}(X; K)`. -/
instance instGOneEvenSingularCohomology :
    GradedMonoid.GOne fun k : ℕ ↦
      (X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) (2 * k) : Type u) where
  one := X.singularCohomologyOne K

/-- Graded multiplication on `k ↦ H^{2k}(X; K)` induced by the Alexander--Whitney cup product
`TopCat.singularCup`. -/
instance instGMulEvenSingularCohomology :
    GradedMonoid.GMul fun k : ℕ ↦
      (X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) (2 * k) : Type u) where
  mul {p q} a b :=
    X.singularCup K (λ_ (𝟙_ (ModuleCat.{u} K))).inv (λ_ (𝟙_ (ModuleCat.{u} K))).hom
      (2 * p) (2 * q) (2 * (p + q)) (Nat.mul_add 2 p q).symm a b

/-- Externally graded ring structure (`DirectSum.GRing`) on `k ↦ H^{2k}(X; K)`. -/
instance instGRingEvenSingularCohomology :
    DirectSum.GRing fun k : ℕ ↦
      (X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) (2 * k) : Type u) where
  one_mul := fun ⟨k, a⟩ ↦ by
    refine Sigma.ext (Nat.zero_add k) ?_
    exact (evenCast_singularCup_eq X K (Nat.mul_add 2 0 k).symm (Nat.zero_add (2 * k)) _ a).trans
      (heq_of_eq (X.singularCup_singularCohomologyOne_left K (Nat.zero_add (2 * k)) a))
  mul_one := fun ⟨k, a⟩ ↦ by
    refine Sigma.ext (Nat.add_zero k) ?_
    have hr := X.singularCup_singularCohomologyOne_right K (Nat.add_zero (2 * k)) a
    rw [eqToHom_refl, ModuleCat.id_apply] at hr
    exact (evenCast_singularCup_eq X K (Nat.mul_add 2 k 0).symm (Nat.add_zero (2 * k)) a _).trans
      (heq_of_eq hr)
  mul_assoc := fun ⟨p, a⟩ ⟨q, b⟩ ⟨r, c⟩ ↦ by
    refine Sigma.ext (Nat.add_assoc p q r) ?_
    have hpqr' : 2 * p + 2 * (q + r) = 2 * (p + q + r) :=
      (Nat.mul_add 2 p (q + r)).symm.trans (congrArg (2 * ·) (Nat.add_assoc p q r).symm)
    have hassoc := TopCat.singularCup_assoc X K (evenSingularCup_unit_coassoc K)
      (evenSingularCup_unit_assoc K) (Nat.mul_add 2 p q).symm
      (Nat.mul_add 2 (p + q) r).symm (Nat.mul_add 2 q r).symm hpqr' a b c
    exact (heq_of_eq hassoc).trans
      (evenCast_singularCup_eq X K hpqr' (Nat.mul_add 2 p (q + r)).symm a _)
  mul_zero {p q} a :=
    (X.singularCup K (λ_ (𝟙_ (ModuleCat.{u} K))).inv (λ_ (𝟙_ (ModuleCat.{u} K))).hom
      (2 * p) (2 * q) (2 * (p + q)) (Nat.mul_add 2 p q).symm a).map_zero
  zero_mul {p q} b :=
    LinearMap.congr_fun
      (map_zero (X.singularCup K (λ_ (𝟙_ (ModuleCat.{u} K))).inv (λ_ (𝟙_ (ModuleCat.{u} K))).hom
        (2 * p) (2 * q) (2 * (p + q)) (Nat.mul_add 2 p q).symm)) b
  mul_add {p q} a b₁ b₂ :=
    (X.singularCup K (λ_ (𝟙_ (ModuleCat.{u} K))).inv (λ_ (𝟙_ (ModuleCat.{u} K))).hom
      (2 * p) (2 * q) (2 * (p + q)) (Nat.mul_add 2 p q).symm a).map_add b₁ b₂
  add_mul {p q} a₁ a₂ b :=
    LinearMap.congr_fun
      ((X.singularCup K (λ_ (𝟙_ (ModuleCat.{u} K))).inv (λ_ (𝟙_ (ModuleCat.{u} K))).hom
        (2 * p) (2 * q) (2 * (p + q)) (Nat.mul_add 2 p q).symm).map_add a₁ a₂) b
  natCast n := (n : K) • X.singularCohomologyOne K
  natCast_zero := by simp
  natCast_succ n := by
    change ((n + 1 : ℕ) : K) • X.singularCohomologyOne K =
      (n : K) • X.singularCohomologyOne K + X.singularCohomologyOne K
    rw [Nat.cast_succ, add_smul, one_smul]
  intCast n := (n : K) • X.singularCohomologyOne K
  intCast_ofNat n := by simp
  intCast_negSucc_ofNat n := by
    change (Int.negSucc n : K) • X.singularCohomologyOne K =
      -(((n + 1 : ℕ) : K) • X.singularCohomologyOne K)
    rw [Int.cast_negSucc, neg_smul]

/-- Since all summands lie in even cohomological degrees `2k`, Koszul signs `(-1)^{(2p)(2q)}`
equal `+1` over any commutative ring `K`, equipping `k ↦ H^{2k}(X; K)` with a commutative graded
ring structure `DirectSum.GCommRing`. -/
instance instGCommRingEvenSingularCohomology :
    DirectSum.GCommRing fun k : ℕ ↦
      (X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) (2 * k) : Type u) :=
  { instGRingEvenSingularCohomology X K with
    mul_comm := fun ⟨p, a⟩ ⟨q, b⟩ ↦ by
      refine Sigma.ext (Nat.add_comm p q) ?_
      have hcomm := TopCat.singularCup_gradedComm_tensorUnit X K (evenSingularCup_unit_comm K)
        (Nat.add_comm (2 * p) (2 * q)) a b
      have hexp : (2 * p) * (2 * q) = 2 * (2 * p * q) := by ring
      have hsign : ((-1 : ℤ) ^ ((2 * p) * (2 * q))) = 1 := by
        rw [hexp, pow_mul]
        norm_num
      rw [hsign, one_zsmul] at hcomm
      have h1 := evenCast_singularCup_eq X K (Nat.mul_add 2 p q).symm
        (Nat.add_comm (2 * p) (2 * q)) a b
      have h2 := heq_of_eq hcomm
      have h3 := evenCast_singularCup_eq X K rfl (Nat.mul_add 2 q p).symm b a
      exact (h1.trans h2.symm).trans h3 }

/-- Externally graded `K`-algebra structure (`DirectSum.GAlgebra`) on `k ↦ H^{2k}(X; K)`. -/
instance instGAlgebraEvenSingularCohomology :
    DirectSum.GAlgebra K fun k : ℕ ↦
      (X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) (2 * k) : Type u) where
  toFun := (LinearMap.toSpanSingleton K _ (X.singularCohomologyOne K)).toAddMonoidHom
  map_one := one_smul K _
  map_mul r s := by
    refine Sigma.ext rfl (heq_of_eq ?_)
    change (r * s) • X.singularCohomologyOne K =
      X.singularCup K (λ_ (𝟙_ (ModuleCat.{u} K))).inv (λ_ (𝟙_ (ModuleCat.{u} K))).hom
        0 0 0 rfl (r • X.singularCohomologyOne K) (s • X.singularCohomologyOne K)
    rw [LinearMap.map_smul₂, map_smul, X.singularCup_singularCohomologyOne_left K rfl, smul_smul]
  commutes r := fun ⟨k, a⟩ ↦ by
    refine Sigma.ext ((Nat.zero_add k).trans (Nat.add_zero k).symm) ?_
    have hL := evenSingularCup_smul_one_left X K k r a
    have hR : X.singularCup K (λ_ (𝟙_ (ModuleCat.{u} K))).inv (λ_ (𝟙_ (ModuleCat.{u} K))).hom
        (2 * k) 0 (2 * k) (Nat.add_zero (2 * k)) a (r • X.singularCohomologyOne K) = r • a := by
      rw [map_smul, X.singularCup_singularCohomologyOne_right K (Nat.add_zero (2 * k)),
        eqToHom_refl, ModuleCat.id_apply]
    exact (evenCast_singularCup_eq X K (Nat.mul_add 2 0 k).symm (Nat.zero_add (2 * k)) _ a).trans
      ((heq_of_eq (hL.trans hR.symm)).trans
        (evenCast_singularCup_eq X K (Nat.add_zero (2 * k)) (Nat.mul_add 2 k 0).symm a _))
  smul_def r := fun ⟨k, a⟩ ↦ by
    refine Sigma.ext (Nat.zero_add k).symm ?_
    exact (heq_of_eq (evenSingularCup_smul_one_left X K k r a).symm).trans
      (evenCast_singularCup_eq X K (Nat.zero_add (2 * k)) (Nat.mul_add 2 0 k).symm _ a)

/-- The commutative even-degree singular cohomology `K`-algebra `⨁ k : ℕ, H^{2k}(X; K)` of a
topological space `X` over a commutative ring `K`. Carries canonical `CommRing` and `Algebra K`
instances via `DirectSum.GCommRing` and `DirectSum.GAlgebra`. -/
abbrev EvenSingularCohomologyRing : Type u :=
  ⨁ k : ℕ, (X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) (2 * k) : Type u)

/-- The multiplicative identity of `X.EvenSingularCohomologyRing K` is `DirectSum.of _ 0` applied
to `X.singularCohomologyOne K`. -/
theorem evenSingularCohomologyRing_one :
    (1 : X.EvenSingularCohomologyRing K) =
      DirectSum.of (fun k : ℕ ↦
          (X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) (2 * k) : Type u)) 0
        (X.singularCohomologyOne K) :=
  rfl

/-- Multiplication of homogeneous classes in `X.EvenSingularCohomologyRing K` is given by
`TopCat.singularCup`. -/
theorem evenSingularCohomologyRing_of_mul_of (p q : ℕ)
    (a : X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) (2 * p))
    (b : X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) (2 * q)) :
    DirectSum.of (fun k : ℕ ↦
        (X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) (2 * k) : Type u)) p a *
      DirectSum.of (fun k : ℕ ↦
        (X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) (2 * k) : Type u)) q b =
      DirectSum.of (fun k : ℕ ↦
        (X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) (2 * k) : Type u)) (p + q)
        (X.singularCup K (λ_ (𝟙_ (ModuleCat.{u} K))).inv (λ_ (𝟙_ (ModuleCat.{u} K))).hom
          (2 * p) (2 * q) (2 * (p + q)) (Nat.mul_add 2 p q).symm a b) :=
  DirectSum.of_mul_of (A := fun k : ℕ ↦
    (X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) (2 * k) : Type u)) a b

/-- The `K`-algebra structure map `algebraMap K (X.EvenSingularCohomologyRing K)` sends `r` to
`DirectSum.of _ 0 (r • X.singularCohomologyOne K)`. -/
theorem algebraMap_evenSingularCohomologyRing (r : K) :
    algebraMap K (X.EvenSingularCohomologyRing K) r =
      DirectSum.of (fun k : ℕ ↦
          (X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) (2 * k) : Type u)) 0
        (r • X.singularCohomologyOne K) :=
  DirectSum.algebraMap_apply (R := K) (A := fun k : ℕ ↦
    (X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) (2 * k) : Type u)) r

/-- Canonical `K`-algebra inclusion `H^{2*}(X; K) →ₐ[K] H^*(X; K)` sending each degree-`k`
even cohomology class to degree `2 * k` in `X.SingularCohomologyRing K`. -/
@[expose] def evenToSingularCohomologyRing :
    X.EvenSingularCohomologyRing K →ₐ[K] X.SingularCohomologyRing K :=
  DirectSum.toAlgebra K
    (fun k ↦ (X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) (2 * k) : Type u))
    (fun k ↦ DirectSum.lof K ℕ
      (fun n ↦ (X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n : Type u)) (2 * k))
    (by
      change DirectSum.of (fun n ↦
          (X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n : Type u)) 0
          (X.singularCohomologyOne K) = 1
      rfl)
    (fun {p q} a b ↦ by
      change DirectSum.of (fun n ↦
          (X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n : Type u))
          (2 * (p + q))
          (X.singularCup K (λ_ (𝟙_ (ModuleCat.{u} K))).inv (λ_ (𝟙_ (ModuleCat.{u} K))).hom
            (2 * p) (2 * q) (2 * (p + q)) (Nat.mul_add 2 p q).symm a b) =
        DirectSum.of (fun n ↦
          (X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n : Type u)) (2 * p) a *
        DirectSum.of (fun n ↦
          (X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n : Type u)) (2 * q) b
      rw [singularCohomologyRing_of_mul_of]
      exact DirectSum.of_eq_of_gradedMonoid_eq
        (Sigma.ext (Nat.mul_add 2 p q)
          (evenCast_singularCup_eq X K (Nat.mul_add 2 p q).symm rfl a b)))

/-- Definitional unfolding of `TopCat.evenToSingularCohomologyRing`. -/
theorem evenToSingularCohomologyRing_def :
    evenToSingularCohomologyRing X K =
      DirectSum.toAlgebra K
        (fun k ↦ (X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) (2 * k) : Type u))
        (fun k ↦ DirectSum.lof K ℕ
          (fun n ↦ (X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n : Type u))
          (2 * k))
        rfl
        (fun {p q} a b ↦ by
          change DirectSum.of (fun n ↦
              (X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n : Type u))
              (2 * (p + q))
              (X.singularCup K (λ_ (𝟙_ (ModuleCat.{u} K))).inv (λ_ (𝟙_ (ModuleCat.{u} K))).hom
                (2 * p) (2 * q) (2 * (p + q)) (Nat.mul_add 2 p q).symm a b) =
            DirectSum.of (fun n ↦
              (X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n : Type u))
              (2 * p) a *
            DirectSum.of (fun n ↦
              (X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n : Type u))
              (2 * q) b
          rw [singularCohomologyRing_of_mul_of]
          exact DirectSum.of_eq_of_gradedMonoid_eq
            (Sigma.ext (Nat.mul_add 2 p q)
              (evenCast_singularCup_eq X K (Nat.mul_add 2 p q).symm rfl a b))) :=
  rfl

/-- Evaluation of `evenToSingularCohomologyRing X K` on a homogeneous class `DirectSum.of _ k a`. -/
@[simp, grind =]
theorem evenToSingularCohomologyRing_of (k : ℕ)
    (a : X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) (2 * k)) :
    evenToSingularCohomologyRing X K
        (DirectSum.of (fun j : ℕ ↦
          (X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) (2 * j) : Type u)) k a) =
      DirectSum.of (fun n : ℕ ↦
        (X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n : Type u)) (2 * k) a := by
  simp only [evenToSingularCohomologyRing, DirectSum.toAlgebra_apply]
  exact DirectSum.toSemiring_of
    (fun j ↦ (DirectSum.lof K ℕ
      (fun n ↦ (X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n : Type u))
      (2 * j)).toAddMonoidHom) _ _ k a

/-- Extracting the degree-`2 * k` component of `evenToSingularCohomologyRing X K x` recovers the
degree-`k` component `x k`. -/
@[simp, grind =]
theorem evenToSingularCohomologyRing_apply_two_mul
    (x : X.EvenSingularCohomologyRing K) (k : ℕ) :
    evenToSingularCohomologyRing X K x (2 * k) = x k := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of j a =>
    rw [evenToSingularCohomologyRing_of]
    by_cases hjk : j = k
    · subst hjk
      simp only [DirectSum.of_eq_same]
    · have h2 : 2 * j ≠ 2 * k := by omega
      simp [DirectSum.of_apply, h2, hjk]
  | add x y hx hy =>
    simp only [map_add, DirectSum.add_apply, hx, hy]

/-- The canonical `K`-algebra map `evenToSingularCohomologyRing X K` is injective. -/
theorem evenToSingularCohomologyRing_injective :
    Function.Injective (evenToSingularCohomologyRing X K) := by
  intro x y hxy
  ext k
  have hk : evenToSingularCohomologyRing X K x (2 * k) =
      evenToSingularCohomologyRing X K y (2 * k) := DFunLike.congr_fun hxy (2 * k)
  simpa only [evenToSingularCohomologyRing_apply_two_mul] using hk

variable {X}

/-- Contravariant `K`-algebra homomorphism
`f^* : Y.EvenSingularCohomologyRing K →ₐ[K] X.EvenSingularCohomologyRing K` induced by a
continuous map `f : X ⟶ Y`. -/
@[expose] def evenSingularCohomologyRingMap {Y : TopCat.{u}} (f : X ⟶ Y) :
    Y.EvenSingularCohomologyRing K →ₐ[K] X.EvenSingularCohomologyRing K :=
  DirectSum.toAlgebra K
    (fun k ↦ (Y.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) (2 * k) : Type u))
    (fun k ↦ (DirectSum.lof K ℕ
      (fun j ↦ (X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) (2 * j) : Type u))
      k).comp (TopCat.singularCohomologyMap f (2 * k)).hom)
    (by
      change DirectSum.of (fun k ↦
          (X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) (2 * k) : Type u)) 0
          (TopCat.singularCohomologyMap f 0 (Y.singularCohomologyOne K)) =
        DirectSum.of (fun k ↦
          (X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) (2 * k) : Type u)) 0
          (X.singularCohomologyOne K)
      rw [TopCat.singularCohomologyMap_singularCohomologyOne])
    (fun {p q} a b ↦ by
      change DirectSum.of (fun k ↦
          (X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) (2 * k) : Type u)) (p + q)
          (TopCat.singularCohomologyMap f (2 * (p + q))
            (Y.singularCup K (λ_ (𝟙_ (ModuleCat.{u} K))).inv (λ_ (𝟙_ (ModuleCat.{u} K))).hom
              (2 * p) (2 * q) (2 * (p + q)) (Nat.mul_add 2 p q).symm a b)) =
        DirectSum.of (fun k ↦
          (X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) (2 * k) : Type u)) p
          (TopCat.singularCohomologyMap f (2 * p) a) *
        DirectSum.of (fun k ↦
          (X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) (2 * k) : Type u)) q
          (TopCat.singularCohomologyMap f (2 * q) b)
      rw [evenSingularCohomologyRing_of_mul_of]
      exact congrArg (DirectSum.of (fun k ↦
          (X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) (2 * k) : Type u)) (p + q))
        (TopCat.singularCup_naturality f K (λ_ (𝟙_ (ModuleCat.{u} K))).inv
          (λ_ (𝟙_ (ModuleCat.{u} K))).hom (2 * p) (2 * q) (2 * (p + q))
          (Nat.mul_add 2 p q).symm a b).symm)

/-- Definitional unfolding of `TopCat.evenSingularCohomologyRingMap`. -/
theorem evenSingularCohomologyRingMap_def {Y : TopCat.{u}} (f : X ⟶ Y) :
    evenSingularCohomologyRingMap K f =
      DirectSum.toAlgebra K
        (fun k ↦ (Y.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) (2 * k) : Type u))
        (fun k ↦ (DirectSum.lof K ℕ
          (fun j ↦
            (X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) (2 * j) : Type u))
          k).comp (TopCat.singularCohomologyMap f (2 * k)).hom)
        (by
          change DirectSum.of (fun k ↦
              (X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) (2 * k) : Type u)) 0
              (TopCat.singularCohomologyMap f 0 (Y.singularCohomologyOne K)) =
            DirectSum.of (fun k ↦
              (X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) (2 * k) : Type u)) 0
              (X.singularCohomologyOne K)
          rw [TopCat.singularCohomologyMap_singularCohomologyOne])
        (fun {p q} a b ↦ by
          change DirectSum.of (fun k ↦
              (X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) (2 * k) : Type u))
              (p + q)
              (TopCat.singularCohomologyMap f (2 * (p + q))
                (Y.singularCup K (λ_ (𝟙_ (ModuleCat.{u} K))).inv (λ_ (𝟙_ (ModuleCat.{u} K))).hom
                  (2 * p) (2 * q) (2 * (p + q)) (Nat.mul_add 2 p q).symm a b)) =
            DirectSum.of (fun k ↦
              (X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) (2 * k) : Type u)) p
              (TopCat.singularCohomologyMap f (2 * p) a) *
            DirectSum.of (fun k ↦
              (X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) (2 * k) : Type u)) q
              (TopCat.singularCohomologyMap f (2 * q) b)
          rw [evenSingularCohomologyRing_of_mul_of]
          exact congrArg (DirectSum.of (fun k ↦
              (X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) (2 * k) : Type u))
              (p + q))
            (TopCat.singularCup_naturality f K (λ_ (𝟙_ (ModuleCat.{u} K))).inv
              (λ_ (𝟙_ (ModuleCat.{u} K))).hom (2 * p) (2 * q) (2 * (p + q))
              (Nat.mul_add 2 p q).symm a b).symm) :=
  rfl

/-- Evaluation of `evenSingularCohomologyRingMap K f` on a homogeneous class
`DirectSum.of _ k a`. -/
@[simp, grind =]
theorem evenSingularCohomologyRingMap_of {Y : TopCat.{u}} (f : X ⟶ Y) (k : ℕ)
    (a : Y.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) (2 * k)) :
    evenSingularCohomologyRingMap K f
        (DirectSum.of (fun j : ℕ ↦
          (Y.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) (2 * j) : Type u)) k a) =
      DirectSum.of (fun j : ℕ ↦
          (X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) (2 * j) : Type u)) k
        (TopCat.singularCohomologyMap f (2 * k) a) := by
  simp only [evenSingularCohomologyRingMap, DirectSum.toAlgebra_apply]
  exact DirectSum.toSemiring_of
    (fun j ↦ ((DirectSum.lof K ℕ
      (fun l ↦ (X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) (2 * l) : Type u))
      j).comp (TopCat.singularCohomologyMap f (2 * j)).hom).toAddMonoidHom) _ _ k a

/-- Pullback along `𝟙 X` is the identity `K`-algebra homomorphism on
`X.EvenSingularCohomologyRing K`. -/
@[simp, grind =]
theorem evenSingularCohomologyRingMap_id (X : TopCat.{u}) :
    evenSingularCohomologyRingMap K (𝟙 X) = AlgHom.id K (X.EvenSingularCohomologyRing K) := by
  apply DirectSum.algHom_ext
  intro k a
  rw [evenSingularCohomologyRingMap_of, TopCat.singularCohomologyMap_id]
  rfl

/-- Contravariant functoriality `(f ≫ g)^* = f^* ∘ g^*` for `evenSingularCohomologyRingMap`. -/
theorem evenSingularCohomologyRingMap_comp {Y Z : TopCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    evenSingularCohomologyRingMap K (f ≫ g) =
      (evenSingularCohomologyRingMap K f).comp (evenSingularCohomologyRingMap K g) := by
  apply DirectSum.algHom_ext
  intro k a
  rw [AlgHom.comp_apply, evenSingularCohomologyRingMap_of, evenSingularCohomologyRingMap_of,
    evenSingularCohomologyRingMap_of, TopCat.singularCohomologyMap_comp,
    ConcreteCategory.comp_apply]

/-- The canonical inclusion `evenToSingularCohomologyRing` commutes with contravariant pullback
maps `evenSingularCohomologyRingMap` and `singularCohomologyRingMap`. -/
theorem evenToSingularCohomologyRing_comp_map {Y : TopCat.{u}} (f : X ⟶ Y) :
    (evenToSingularCohomologyRing X K).comp (evenSingularCohomologyRingMap K f) =
      (singularCohomologyRingMap K f).comp (evenToSingularCohomologyRing Y K) := by
  apply DirectSum.algHom_ext
  intro k a
  simp only [AlgHom.comp_apply, evenSingularCohomologyRingMap_of, evenToSingularCohomologyRing_of,
    singularCohomologyRingMap_of]

/-- For every empty topological space `X`, `X.EvenSingularCohomologyRing K` is a subsingleton. -/
theorem subsingleton_evenSingularCohomologyRing_of_isEmpty (X : TopCat.{u}) [IsEmpty X] :
    Subsingleton (X.EvenSingularCohomologyRing K) := by
  have _hsub := subsingleton_singularCohomologyRing_of_isEmpty K X
  exact (evenToSingularCohomologyRing_injective X K).subsingleton

end EvenSingularCohomologyRing

section EvenSingularCohomologyWitnesses

/-- Over any nontrivial commutative ring `K`, the homogeneous sphere generator in
`(TopCat.sphere (n + 1)).SingularCohomologyRing K` is nonzero. -/
theorem of_singularCohomologyTopCatSphereGenerator_ne_zero
    (K : Type u) [CommRing K] [Nontrivial K] (n : ℕ) :
    DirectSum.of (fun m : ℕ ↦
      ((TopCat.sphere.{u} (n + 1)).singularCohomology (ModuleCat.of K K) K
        (ModuleCat.of K K) m : Type u)) (n + 1)
      (TauCeti.singularCohomologyTopCatSphereGenerator K n) ≠ 0 := by
  intro h0
  have hgen : TauCeti.singularCohomologyTopCatSphereGenerator K n = 0 := by
    have hcomp := congrArg (fun f : (TopCat.sphere.{u} (n + 1)).SingularCohomologyRing K ↦
      f (n + 1)) h0
    simpa only [DirectSum.of_eq_same, DirectSum.zero_apply] using hcomp
  have hpair := TauCeti.singularKronecker_singularCohomologyTopCatSphereGenerator K n
  rw [hgen, map_zero] at hpair
  exact zero_ne_one hpair

/-- Over any nontrivial commutative ring `K`, the homogeneous sphere generator in
`(TopCat.sphere (2 * (k + 1))).EvenSingularCohomologyRing K` is nonzero. -/
theorem of_evenSphereGenerator_ne_zero
    (K : Type u) [CommRing K] [Nontrivial K] (k : ℕ) :
    DirectSum.of (fun j : ℕ ↦
      ((TopCat.sphere.{u} (2 * (k + 1))).singularCohomology (ModuleCat.of K K) K
        (ModuleCat.of K K) (2 * j) : Type u)) (k + 1)
      (TauCeti.singularCohomologyTopCatSphereGenerator K (2 * k + 1)) ≠ 0 := by
  intro h0
  apply of_singularCohomologyTopCatSphereGenerator_ne_zero K (2 * k + 1)
  have happ := congrArg (evenToSingularCohomologyRing (TopCat.sphere.{u} (2 * (k + 1))) K) h0
  rw [evenToSingularCohomologyRing_of, map_zero] at happ
  exact happ

/-- For every `k : ℕ` and nontrivial commutative ring `K`, the even-degree singular cohomology ring
`(TopCat.sphere (2 * (k + 1))).EvenSingularCohomologyRing K` is nontrivial. -/
theorem nontrivial_evenSingularCohomologyRing_evenSphere
    (K : Type u) [CommRing K] [Nontrivial K] (k : ℕ) :
    Nontrivial ((TopCat.sphere.{u} (2 * (k + 1))).EvenSingularCohomologyRing K) :=
  nontrivial_of_ne _ 0 (of_evenSphereGenerator_ne_zero K k)

/-- For every nonempty topological space `X` and nontrivial commutative ring `K`,
`X.EvenSingularCohomologyRing K` is nontrivial (`(1 : X.EvenSingularCohomologyRing K) ≠ 0`). -/
theorem nontrivial_evenSingularCohomologyRing_of_nonempty (X : TopCat.{u}) [Nonempty X]
    (K : Type u) [CommRing K] [Nontrivial K] :
    Nontrivial (X.EvenSingularCohomologyRing K) := by
  have _hnt := nontrivial_singularCohomologyRing_of_nonempty K X
  refine nontrivial_of_ne (1 : X.EvenSingularCohomologyRing K) 0 fun h10 ↦ ?_
  have h1 := congrArg (evenToSingularCohomologyRing X K) h10
  rw [map_one, map_zero] at h1
  exact one_ne_zero h1

end EvenSingularCohomologyWitnesses

end TopCat

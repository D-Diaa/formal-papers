/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Blueprint.F1pm

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Monomial Ordered Blueprints of Rings and Idempotent Semirings

This module constructs Lorscheid's monomial ordered blueprints associated to rings and idempotent
commutative semirings:

1. **Monomial ordered blueprints of rings (`ringMon`, `ringMonHullEquiv`)**:
   $R^{\mathrm{mon}} = R^\bullet \sslash \langle 1 \cdot b \le \sum 1 \cdot a_i \mid
   b = \sum a_i \rangle$, its $\mathbb{F}_1^\pm$-algebra structure ($\epsilon = -1$), injectivity
   of `ringMonMk`, multiplicative equivalence `ringMonBulletEquiv : R ≃* (ringMon R).bullet`,
   the ring isomorphism `ringMonHullEquiv : (ringMon R).hull.Plus ≃+* R`, and the exact sum
   criterion `zero_le_sum_ringMon_iff`.
2. **Monomial ordered blueprints of idempotent semirings (`idempSemiringMon`,
   `idempSemiringMonIdemEquiv`)**:
   $S^{\mathrm{mon}} = S^\bullet \sslash \Omega_S$, its $\mathbb{F}_1^\pm$-algebra structure
   ($\epsilon = 1$), the downward-closed three-valued bend preorder proving injectivity of
   `idempSemiringMonMk` and `zero_le_sum_idempSemiringMon_iff`, multiplicative equivalence
   `idempSemiringMonBulletEquiv : S ≃* (idempSemiringMon S).bullet`, and the semiring isomorphism
   `idempSemiringMonIdemEquiv : (idempSemiringMon S).idem.Plus ≃+* S`.

## Main declarations

- `Blueprint.ringMon`, `Blueprint.ringMonMk`, `Blueprint.ringMonEval`,
  `Blueprint.ringMonBulletEquiv`, `Blueprint.ringMonHullEquiv`, `Blueprint.zero_le_sum_ringMon_iff`
- `Blueprint.idempRel`, `Blueprint.idempSemiringMon`, `Blueprint.idempSemiringMonMk`,
  `Blueprint.idempEval`, `Blueprint.idempSemiringMonBulletEquiv`,
  `Blueprint.idempSemiringMonIdemEquiv`, `Blueprint.zero_le_sum_idempSemiringMon_iff`
-/

open Function

universe u

namespace Blueprint

section Helpers

private lemma add_idem_mon {S : Type*} [Add S] [Std.IdempotentOp ((· + ·) : S → S → S)]
    (x : S) : x + x = x :=
  Std.IdempotentOp.idempotent x

private lemma erase_fin2_zero : Finset.univ.erase (0 : Fin 2) = {1} := by decide

private lemma erase_fin2_one : Finset.univ.erase (1 : Fin 2) = {0} := by decide

private lemma ofMonoidQuot_quotMk_zero {D : Type u} [MonoidWithZero D]
    (H : PointedMonoidAlgebra D → PointedMonoidAlgebra D → Prop) :
    OrderedBlueprint.ofMonoidQuot.quotMk D H (0 : PointedMonoidAlgebra D) = 0 :=
  (OrderedBlueprint.ofMonoidQuot.quotMk D H).map_zero

private lemma ofMonoidQuot_quotMk_add {D : Type u} [MonoidWithZero D]
    (H : PointedMonoidAlgebra D → PointedMonoidAlgebra D → Prop)
    (x y : PointedMonoidAlgebra D) :
    OrderedBlueprint.ofMonoidQuot.quotMk D H (x + y) =
      OrderedBlueprint.ofMonoidQuot.quotMk D H x +
        OrderedBlueprint.ofMonoidQuot.quotMk D H y :=
  (OrderedBlueprint.ofMonoidQuot.quotMk D H).map_add x y

private lemma ofMonoidQuot_le_of_rel {D : Type u} [MonoidWithZero D]
    {H : PointedMonoidAlgebra D → PointedMonoidAlgebra D → Prop}
    {u v : PointedMonoidAlgebra D} (h : H u v) :
    OrderedBlueprint.ofMonoidQuot.quotMk D H u ≤
      OrderedBlueprint.ofMonoidQuot.quotMk D H v :=
  OrderedBlueprint.ofMonoidQuot.le_of_rel D h

private lemma ofMonoidQuot_quotMk_sum {D : Type u} [MonoidWithZero D]
    {H : PointedMonoidAlgebra D → PointedMonoidAlgebra D → Prop}
    {ι : Type*} (s : Finset ι) (f : ι → D) :
    OrderedBlueprint.ofMonoidQuot.quotMk D H (∑ i ∈ s, PointedMonoidAlgebra.of (f i)) =
      ∑ i ∈ s, OrderedBlueprint.ofMonoidQuot.mk D H (f i) := by
  let q : PointedMonoidAlgebra D →+* (OrderedBlueprint.ofMonoidQuot D H).Plus :=
    (OrderedBlueprint.ofMonoidQuot.quotMk D H).toOrderRingHom.toRingHom
  change q (∑ i ∈ s, PointedMonoidAlgebra.of (f i)) = _
  rw [map_sum q]
  rfl

private lemma ofMonoidQuot_zero_le_sum_of_rel {D : Type u} [MonoidWithZero D]
    {H : PointedMonoidAlgebra D → PointedMonoidAlgebra D → Prop}
    {ι : Type*} (s : Finset ι) (f : ι → D)
    (hrel : H (0 : PointedMonoidAlgebra D) (∑ i ∈ s, PointedMonoidAlgebra.of (f i))) :
    (0 : (OrderedBlueprint.ofMonoidQuot D H).Plus) ≤
      ∑ i ∈ s, OrderedBlueprint.ofMonoidQuot.mk D H (f i) := by
  have hz := ofMonoidQuot_quotMk_zero (D := D) H
  have hs := ofMonoidQuot_quotMk_sum (D := D) (H := H) s f
  have hle := OrderedBlueprint.ofMonoidQuot.le_of_rel D hrel
  exact hz ▸ hs ▸ hle

end Helpers

/-! ### 1. Monomial Ordered Blueprint of a Ring ($R^{\mathrm{mon}}$) -/

section RingMonDefs

@[expose] public noncomputable section

/-- Generating relations `1 · b ≤ ∑ 1 · a_i` for `b = ∑ a_i` in a ring `R`. -/
def ringMonRel (R : Type u) [Ring R] :
    PointedMonoidAlgebra R → PointedMonoidAlgebra R → Prop :=
  fun u v ↦ ∃ (b : R) (m : ℕ) (a : Fin m → R),
    u = PointedMonoidAlgebra.of b ∧
    v = ∑ i : Fin m, PointedMonoidAlgebra.of (a i) ∧
    b = ∑ i : Fin m, a i

/-- The monomial ordered blueprint $R^{\mathrm{mon}} = R^\bullet \sslash \langle 1 \cdot b \le
\sum 1 \cdot a_i \mid b = \sum a_i \rangle$ of a ring `R`. -/
def ringMon (R : Type u) [Ring R] : OrderedBlueprint.{u} :=
  OrderedBlueprint.ofMonoidQuot R (ringMonRel R)

instance instIsCommRingMon (R : Type u) [CommRing R] : (ringMon R).IsComm :=
  OrderedBlueprint.instIsCommOfMonoidQuot R (ringMonRel R)

/-- Canonical pointed monoid map `R →*₀ (ringMon R).Plus`. -/
def ringMonMk (R : Type u) [Ring R] : R →*₀ (ringMon R).Plus :=
  OrderedBlueprint.ofMonoidQuot.mk R (ringMonRel R)

/-- Every `ringMonMk R r` lies in `(ringMon R).bullet`. -/
theorem ringMonMk_mem_bullet (R : Type u) [Ring R] (r : R) :
    ringMonMk R r ∈ (ringMon R).bullet :=
  OrderedBlueprint.ofMonoidQuot.mk_mem_bullet R (ringMonRel R) r

/-- Membership in `(ringMon R).bullet`. -/
@[simp, grind =]
theorem mem_ringMon_bullet_iff (R : Type u) [Ring R] (x : (ringMon R).Plus) :
    x ∈ (ringMon R).bullet ↔ ∃ r : R, ringMonMk R r = x :=
  OrderedBlueprint.ofMonoidQuot.mem_bullet_iff R (ringMonRel R) x

private lemma ringMonRel_pair {R : Type u} [Ring R] {b a₁ a₂ : R} (h : b = a₁ + a₂) :
    ringMonRel R (PointedMonoidAlgebra.of b)
      (PointedMonoidAlgebra.of a₁ + PointedMonoidAlgebra.of a₂) :=
  ⟨b, 2, fun i ↦ if i = 0 then a₁ else a₂, rfl, by simp [Fin.sum_univ_two],
    by simpa [Fin.sum_univ_two] using h⟩

instance instF1pmAlgebraRingMon (R : Type u) [Ring R] : F1pmAlgebra (ringMon R) where
  eps := ringMonMk R (-1)
  eps_mem_bullet' := ringMonMk_mem_bullet R (-1)
  eps_mul_eps' := by
    change ringMonMk R (-1) * ringMonMk R (-1) = ringMonMk R 1
    rw [← map_mul, neg_one_mul, neg_neg]
  zero_le_one_add_eps' := by
    have hle := ofMonoidQuot_le_of_rel (ringMonRel_pair (add_neg_cancel (1 : R)).symm)
    rw [PointedMonoidAlgebra.of.map_zero, ofMonoidQuot_quotMk_zero, ofMonoidQuot_quotMk_add,
      OrderedBlueprint.ofMonoidQuot.quotMk_of, OrderedBlueprint.ofMonoidQuot.quotMk_of] at hle
    exact hle

@[simp]
theorem eps_ringMon (R : Type u) [Ring R] :
    F1pmAlgebra.eps (B := ringMon R) = ringMonMk R (-1) := rfl

private lemma ringMonEvalAux_eq_of_le (R : Type u) [Ring R]
    {u v : PointedMonoidAlgebra R}
    (huv : (OrderedBlueprint.ofMonoid R).preorderGen (ringMonRel R) u v) :
    PointedMonoidAlgebra.lift (MonoidWithZeroHom.id R) u =
      PointedMonoidAlgebra.lift (MonoidWithZeroHom.id R) v := by
  let f := PointedMonoidAlgebra.lift (MonoidWithZeroHom.id R)
  let eqPre : SemiringPreorder (PointedMonoidAlgebra R) :=
    { le := fun a b ↦ f a = f b
      refl' := fun _ ↦ rfl
      trans' := Eq.trans
      add_left' := fun c {_ _} h ↦ by simp only [map_add, h]
      add_right' := fun {_ _} c h ↦ by simp only [map_add, h]
      mul_left' := fun c {_ _} h ↦ by simp only [map_mul, h]
      mul_right' := fun {_ _} c h ↦ by simp only [map_mul, h] }
  have hle : (OrderedBlueprint.ofMonoid R).preorderGen (ringMonRel R) ≤ eqPre := by
    refine semiringPreorderGen_le.mpr ?_
    rintro _ _ (h | ⟨b, m, a, rfl, rfl, hb⟩)
    · exact congrArg f h
    · change f (PointedMonoidAlgebra.of b) = f (∑ i, PointedMonoidAlgebra.of (a i))
      simp [f, map_sum, PointedMonoidAlgebra.lift_of, hb]
  exact hle huv

end

end RingMonDefs

section RingMonApi

public noncomputable section

/-- Canonical evaluation semiring homomorphism `(ringMon R).Plus →+* R`. -/
def ringMonEval (R : Type u) [Ring R] : (ringMon R).Plus →+* R where
  toFun x := @Quotient.liftOn _ _
    ((OrderedBlueprint.ofMonoid R).preorderGen (ringMonRel R)).equivCon.toSetoid x
    (PointedMonoidAlgebra.lift (MonoidWithZeroHom.id R))
    fun _ _ hab ↦ ringMonEvalAux_eq_of_le R hab.1
  map_zero' := (PointedMonoidAlgebra.lift (MonoidWithZeroHom.id R)).map_zero
  map_one' := (PointedMonoidAlgebra.lift (MonoidWithZeroHom.id R)).map_one
  map_add' := ((OrderedBlueprint.ofMonoid R).preorderGen (ringMonRel R)).quotient_ind₂
    fun a b ↦ (PointedMonoidAlgebra.lift (MonoidWithZeroHom.id R)).map_add a b
  map_mul' := ((OrderedBlueprint.ofMonoid R).preorderGen (ringMonRel R)).quotient_ind₂
    fun a b ↦ (PointedMonoidAlgebra.lift (MonoidWithZeroHom.id R)).map_mul a b

/-- Evaluating `ringMonEval R` on `ringMonMk R r`. -/
@[simp, grind =]
theorem ringMonEval_mk (R : Type u) [Ring R] (r : R) :
    ringMonEval R (ringMonMk R r) = r :=
  PointedMonoidAlgebra.lift_of (MonoidWithZeroHom.id R) r

/-- Order inequalities in `(ringMon R).Plus` map to equalities under `ringMonEval R`. -/
theorem ringMonEval_eq_of_le (R : Type u) [Ring R] {x y : (ringMon R).Plus} (h : x ≤ y) :
    ringMonEval R x = ringMonEval R y := by
  obtain ⟨u, rfl⟩ := (OrderedBlueprint.ofMonoid R).quotGenMk_surjective (ringMonRel R) x
  obtain ⟨v, rfl⟩ := (OrderedBlueprint.ofMonoid R).quotGenMk_surjective (ringMonRel R) y
  exact ringMonEvalAux_eq_of_le R (((OrderedBlueprint.ofMonoid R).quotMk_le_iff
    ((OrderedBlueprint.ofMonoid R).preorderGen (ringMonRel R))
    ((OrderedBlueprint.ofMonoid R).le_preorderGen (ringMonRel R)) u v).mp h)

/-- `ringMonMk R` is injective (`R` embeds into `(ringMon R).Plus`). -/
theorem ringMonMk_injective (R : Type u) [Ring R] : Function.Injective (ringMonMk R) := by
  intro a b hab
  simpa using congrArg (ringMonEval R) hab

/-- `ringMonMk R a = ringMonMk R b ↔ a = b`. -/
@[simp, grind =]
theorem ringMonMk_inj (R : Type u) [Ring R] {a b : R} :
    ringMonMk R a = ringMonMk R b ↔ a = b :=
  (ringMonMk_injective R).eq_iff

/-- Canonical multiplicative isomorphism `R ≃* (ringMon R).bullet`. -/
def ringMonBulletEquiv (R : Type u) [Ring R] : R ≃* (ringMon R).bullet where
  toFun r := ⟨ringMonMk R r, ringMonMk_mem_bullet R r⟩
  invFun x := ringMonEval R x.1
  left_inv r := ringMonEval_mk R r
  right_inv x := by
    obtain ⟨r, hr⟩ := (mem_ringMon_bullet_iff R x.1).mp x.2
    exact Subtype.ext (by dsimp only; rw [← hr, ringMonEval_mk])
  map_mul' a b := Subtype.ext (map_mul (ringMonMk R) a b)

@[simp, grind =]
theorem coe_ringMonBulletEquiv (R : Type u) [Ring R] (r : R) :
    ((ringMonBulletEquiv R r : (ringMon R).bullet) : (ringMon R).Plus) = ringMonMk R r := by
  rfl

/-- Characterization of `0 ≤ ∑ i ∈ s, ringMonMk R (c i)` in `(ringMon R).Plus`:
holds iff `∑ i ∈ s, c i = 0` in `R`. -/
theorem zero_le_sum_ringMon_iff {R : Type u} [Ring R] {ι : Type*}
    (s : Finset ι) (c : ι → R) :
    (0 : (ringMon R).Plus) ≤ ∑ i ∈ s, ringMonMk R (c i) ↔ ∑ i ∈ s, c i = 0 := by
  constructor
  · intro h
    have heq := ringMonEval_eq_of_le R h
    simp only [map_zero, map_sum, ringMonEval_mk] at heq
    exact heq.symm
  · intro hsum
    classical
    let e := s.equivFin
    let a : Fin s.card → R := fun j ↦ c (e.symm j).1
    have hsum' : (0 : R) = ∑ j : Fin s.card, a j := by
      symm
      change ∑ j : Fin s.card, c (e.symm j).1 = 0
      rw [Fintype.sum_equiv e.symm (fun j ↦ c (e.symm j).1)
        (fun x : {x // x ∈ s} ↦ c x.1) fun _ ↦ rfl, Finset.sum_coe_sort s c]
      exact hsum
    have hrel : ringMonRel R (0 : PointedMonoidAlgebra R)
        (∑ j : Fin s.card, PointedMonoidAlgebra.of (a j)) :=
      ⟨0, s.card, a, (PointedMonoidAlgebra.of.map_zero).symm, rfl, hsum'⟩
    have hle := ofMonoidQuot_zero_le_sum_of_rel Finset.univ a hrel
    have hrhs : ∑ j : Fin s.card, ringMonMk R (a j) =
        ∑ i ∈ s, ringMonMk R (c i) := by
      rw [← Finset.sum_attach s (fun i ↦ ringMonMk R (c i))]
      exact Fintype.sum_equiv e.symm (fun j ↦ ringMonMk R (a j))
        (fun x : {x // x ∈ s} ↦ ringMonMk R (c x.1)) fun _ ↦ rfl
    exact hrhs ▸ hle

/-- Canonical ring isomorphism `(ringMon R).hull.Plus ≃+* R`. -/
def ringMonHullEquiv (R : Type u) [Ring R] : (ringMon R).hull.Plus ≃+* R := by
  let fwd : (ringMon R).hull.Plus →+* R :=
    (ringMon R).hullLiftRingHom (ringMonEval R) fun _ _ h ↦ ringMonEval_eq_of_le R h
  let bwd : R →+* (ringMon R).hull.Plus :=
    { toFun := fun r ↦ (ringMon R).hullMk (ringMonMk R r)
      map_zero' := by
        rw [map_zero (ringMonMk R)]
        exact (ringMon R).hullMk.map_zero
      map_one' := by
        rw [map_one (ringMonMk R)]
        exact (ringMon R).hullMk.map_one
      map_add' := fun a b ↦ by
        have hle := ofMonoidQuot_le_of_rel (ringMonRel_pair (rfl : a + b = a + b))
        rw [ofMonoidQuot_quotMk_add, OrderedBlueprint.ofMonoidQuot.quotMk_of,
          OrderedBlueprint.ofMonoidQuot.quotMk_of, OrderedBlueprint.ofMonoidQuot.quotMk_of] at hle
        change (ringMon R).hullMk (ringMonMk R (a + b)) =
          (ringMon R).hullMk (ringMonMk R a) + (ringMon R).hullMk (ringMonMk R b)
        rw [← (ringMon R).hullMk.map_add]
        exact (ringMon R).hullMk_eq_of_le hle
      map_mul' := fun a b ↦ by
        change (ringMon R).hullMk (ringMonMk R (a * b)) =
          (ringMon R).hullMk (ringMonMk R a) * (ringMon R).hullMk (ringMonMk R b)
        rw [map_mul (ringMonMk R), (ringMon R).hullMk.map_mul] }
  refine RingEquiv.ofRingHom fwd bwd ?_ ?_
  · ext r
    change fwd (bwd r) = r
    simp [fwd, bwd]
  · apply OrderedBlueprint.hull_ringHom_ext
    apply RingHom.ext
    intro x
    let g₁ : OrderedBlueprint.Hom (ringMon R) (ringMon R).hull :=
      { toOrderRingHom :=
          { toRingHom := ((bwd.comp fwd).comp
              ((ringMon R).hullMk.toOrderRingHom.toRingHom))
            monotone' := fun u v huv ↦ by
              change bwd (fwd ((ringMon R).hullMk u)) ≤ bwd (fwd ((ringMon R).hullMk v))
              rw [OrderedBlueprint.hullMk_eq_of_le (B := ringMon R) huv] }
        map_mem_bullet' := by
          rintro y hy
          obtain ⟨r, rfl⟩ := (mem_ringMon_bullet_iff R y).mp hy
          change bwd (fwd ((ringMon R).hullMk (ringMonMk R r))) ∈ (ringMon R).hull.bullet
          have hr : bwd (fwd ((ringMon R).hullMk (ringMonMk R r))) =
              (ringMon R).hullMk (ringMonMk R r) := by
            simp [fwd, bwd]
          rw [hr]
          exact (ringMon R).hullMk.map_mem_bullet (ringMonMk_mem_bullet R r) }
    have hhom : g₁ = (ringMon R).hullMk := by
      apply OrderedBlueprint.ofMonoidQuot.hom_ext
      intro r
      change bwd (fwd ((ringMon R).hullMk (ringMonMk R r))) =
        (ringMon R).hullMk (ringMonMk R r)
      simp [fwd, bwd]
    exact DFunLike.congr_fun hhom x

@[simp, grind =]
theorem ringMonHullEquiv_hullMk_mk (R : Type u) [Ring R] (r : R) :
    ringMonHullEquiv R ((ringMon R).hullMk (ringMonMk R r)) = r := by
  simp [ringMonHullEquiv]

@[simp, grind =]
theorem ringMonHullEquiv_symm_apply (R : Type u) [Ring R] (r : R) :
    (ringMonHullEquiv R).symm r = (ringMon R).hullMk (ringMonMk R r) := by
  rfl

end

end RingMonApi

/-! ### 2. Monomial Ordered Blueprint of an Idempotent Semiring ($S^{\mathrm{mon}}$) -/

section IdempSemiringMonDefs

@[expose] public noncomputable section

/-- The bend relation $\Omega_S$ on `PointedMonoidAlgebra S` for an idempotent commutative semiring
`S`: `1 · b ≤ ∑ 1 · a_i` whenever `b + ∑ a_i = ∑ a_i` and `∑ a_i = b + ∑_{i ≠ k} a_i` for every
`k`. (Including `b + ∑ a_i = ∑ a_i` covers the `m = 0` empty-sum boundary case, forcing `b = 0`.) -/
def idempRel (S : Type u) [CommSemiring S] :
    PointedMonoidAlgebra S → PointedMonoidAlgebra S → Prop :=
  fun u v ↦ ∃ (b : S) (m : ℕ) (a : Fin m → S),
    u = PointedMonoidAlgebra.of b ∧
    v = ∑ i : Fin m, PointedMonoidAlgebra.of (a i) ∧
    b + ∑ i : Fin m, a i = ∑ i : Fin m, a i ∧
    ∀ k : Fin m, ∑ i : Fin m, a i = b + ∑ i ∈ Finset.univ.erase k, a i

/-- The monomial ordered blueprint $S^{\mathrm{mon}} = S^\bullet \sslash \Omega_S$ of an
additively idempotent commutative semiring `S`. -/
def idempSemiringMon (S : Type u) [CommSemiring S] : OrderedBlueprint.{u} :=
  OrderedBlueprint.ofMonoidQuot S (idempRel S)

instance instIsCommIdempSemiringMon (S : Type u) [CommSemiring S] :
    (idempSemiringMon S).IsComm :=
  OrderedBlueprint.instIsCommOfMonoidQuot S (idempRel S)

/-- Canonical pointed monoid map `S →*₀ (idempSemiringMon S).Plus`. -/
def idempSemiringMonMk (S : Type u) [CommSemiring S] : S →*₀ (idempSemiringMon S).Plus :=
  OrderedBlueprint.ofMonoidQuot.mk S (idempRel S)

/-- Every `idempSemiringMonMk S s` lies in `(idempSemiringMon S).bullet`. -/
theorem idempSemiringMonMk_mem_bullet (S : Type u) [CommSemiring S] (s : S) :
    idempSemiringMonMk S s ∈ (idempSemiringMon S).bullet :=
  OrderedBlueprint.ofMonoidQuot.mk_mem_bullet S (idempRel S) s

/-- Membership in `(idempSemiringMon S).bullet`. -/
@[simp, grind =]
theorem mem_idempSemiringMon_bullet_iff (S : Type u) [CommSemiring S]
    (x : (idempSemiringMon S).Plus) :
    x ∈ (idempSemiringMon S).bullet ↔ ∃ s : S, idempSemiringMonMk S s = x :=
  OrderedBlueprint.ofMonoidQuot.mem_bullet_iff S (idempRel S) x

private lemma idempSemiringMonMk_le_pair {S : Type u} [CommSemiring S] {b a₁ a₂ : S}
    (hadd : b + (a₁ + a₂) = a₁ + a₂) (h0 : a₁ + a₂ = b + a₂) (h1 : a₁ + a₂ = b + a₁) :
    idempSemiringMonMk S b ≤ idempSemiringMonMk S a₁ + idempSemiringMonMk S a₂ := by
  have hrel : idempRel S (PointedMonoidAlgebra.of b)
      (PointedMonoidAlgebra.of a₁ + PointedMonoidAlgebra.of a₂) := by
    refine ⟨b, 2, fun i ↦ if i = 0 then a₁ else a₂, rfl, by simp [Fin.sum_univ_two],
      by simpa [Fin.sum_univ_two] using hadd, fun k ↦ ?_⟩
    fin_cases k
    · simp [Fin.sum_univ_two, erase_fin2_zero, h0]
    · simp [Fin.sum_univ_two, erase_fin2_one, h1]
  have hle := ofMonoidQuot_le_of_rel hrel
  rwa [ofMonoidQuot_quotMk_add, OrderedBlueprint.ofMonoidQuot.quotMk_of,
    OrderedBlueprint.ofMonoidQuot.quotMk_of, OrderedBlueprint.ofMonoidQuot.quotMk_of] at hle

instance instF1pmAlgebraIdempSemiringMon (S : Type u) [CommSemiring S]
    [Std.IdempotentOp ((· + ·) : S → S → S)] :
    F1pmAlgebra (idempSemiringMon S) where
  eps := 1
  eps_mem_bullet' := (idempSemiringMon S).one_mem_bullet
  eps_mul_eps' := one_mul 1
  zero_le_one_add_eps' := by
    have h12 : (1 : S) + 1 = 0 + 1 := (add_idem_mon (1 : S)).trans (zero_add 1).symm
    simpa only [map_zero, map_one] using
      idempSemiringMonMk_le_pair (S := S) (b := 0) (a₁ := 1) (a₂ := 1) (zero_add _) h12 h12

@[simp]
theorem eps_idempSemiringMon (S : Type u) [CommSemiring S]
    [Std.IdempotentOp ((· + ·) : S → S → S)] :
    F1pmAlgebra.eps (B := idempSemiringMon S) = 1 := rfl

private lemma idempEvalAux_add_eq_of_le (S : Type u) [CommSemiring S]
    [Std.IdempotentOp ((· + ·) : S → S → S)]
    {u v : PointedMonoidAlgebra S}
    (huv : (OrderedBlueprint.ofMonoid S).preorderGen (idempRel S) u v) :
    PointedMonoidAlgebra.lift (MonoidWithZeroHom.id S) u +
        PointedMonoidAlgebra.lift (MonoidWithZeroHom.id S) v =
      PointedMonoidAlgebra.lift (MonoidWithZeroHom.id S) v := by
  let f := PointedMonoidAlgebra.lift (MonoidWithZeroHom.id S)
  let idemPre : SemiringPreorder (PointedMonoidAlgebra S) :=
    { le := fun a b ↦ f a + f b = f b
      refl' := fun a ↦ add_idem_mon (f a)
      trans' := fun {a b c} hab hbc ↦ by
        calc f a + f c = f a + (f b + f c) := by rw [hbc]
          _ = (f a + f b) + f c := (add_assoc _ _ _).symm
          _ = f b + f c := by rw [hab]
          _ = f c := hbc
      add_left' := fun c {a b} hab ↦ by
        simp only [map_add]
        calc (f c + f a) + (f c + f b) = (f c + f c) + (f a + f b) := add_add_add_comm _ _ _ _
          _ = f c + f b := by rw [add_idem_mon (f c), hab]
      add_right' := fun {a b} c hab ↦ by
        simp only [map_add]
        calc (f a + f c) + (f b + f c) = (f a + f b) + (f c + f c) := add_add_add_comm _ _ _ _
          _ = f b + f c := by rw [hab, add_idem_mon (f c)]
      mul_left' := fun c {a b} hab ↦ by simp only [map_mul, ← mul_add, hab]
      mul_right' := fun {a b} c hab ↦ by simp only [map_mul, ← add_mul, hab] }
  have hle : (OrderedBlueprint.ofMonoid S).preorderGen (idempRel S) ≤ idemPre := by
    refine semiringPreorderGen_le.mpr ?_
    rintro _ _ (h | ⟨b, m, a, rfl, rfl, hb, _⟩)
    · subst h; exact add_idem_mon _
    · change f (PointedMonoidAlgebra.of b) + f (∑ i, PointedMonoidAlgebra.of (a i)) =
        f (∑ i, PointedMonoidAlgebra.of (a i))
      simp [f, map_sum, PointedMonoidAlgebra.lift_of, hb]
  exact hle huv

end

end IdempSemiringMonDefs

section IdempSemiringMonApi

public noncomputable section

/-- Canonical evaluation semiring homomorphism `(idempSemiringMon S).Plus →+* S`. -/
def idempEval (S : Type u) [CommSemiring S] [Std.IdempotentOp ((· + ·) : S → S → S)] :
    (idempSemiringMon S).Plus →+* S where
  toFun x := @Quotient.liftOn _ _
    ((OrderedBlueprint.ofMonoid S).preorderGen (idempRel S)).equivCon.toSetoid x
    (PointedMonoidAlgebra.lift (MonoidWithZeroHom.id S)) fun _ _ hab ↦ by
      have h₁ := idempEvalAux_add_eq_of_le S hab.1
      have h₂ := idempEvalAux_add_eq_of_le S hab.2
      rw [← h₂, add_comm, h₁]
  map_zero' := (PointedMonoidAlgebra.lift (MonoidWithZeroHom.id S)).map_zero
  map_one' := (PointedMonoidAlgebra.lift (MonoidWithZeroHom.id S)).map_one
  map_add' := ((OrderedBlueprint.ofMonoid S).preorderGen (idempRel S)).quotient_ind₂
    fun a b ↦ (PointedMonoidAlgebra.lift (MonoidWithZeroHom.id S)).map_add a b
  map_mul' := ((OrderedBlueprint.ofMonoid S).preorderGen (idempRel S)).quotient_ind₂
    fun a b ↦ (PointedMonoidAlgebra.lift (MonoidWithZeroHom.id S)).map_mul a b

@[simp, grind =]
theorem idempEval_mk (S : Type u) [CommSemiring S] [Std.IdempotentOp ((· + ·) : S → S → S)]
    (s : S) :
    idempEval S (idempSemiringMonMk S s) = s :=
  PointedMonoidAlgebra.lift_of (MonoidWithZeroHom.id S) s

/-- Order inequalities in `(idempSemiringMon S).Plus` map to natural inequalities `x + y = y` in
`S`. -/
theorem idempEval_add_eq_of_le (S : Type u) [CommSemiring S]
    [Std.IdempotentOp ((· + ·) : S → S → S)]
    {x y : (idempSemiringMon S).Plus} (h : x ≤ y) :
    idempEval S x + idempEval S y = idempEval S y := by
  obtain ⟨u, rfl⟩ := (OrderedBlueprint.ofMonoid S).quotGenMk_surjective (idempRel S) x
  obtain ⟨v, rfl⟩ := (OrderedBlueprint.ofMonoid S).quotGenMk_surjective (idempRel S) y
  exact idempEvalAux_add_eq_of_le S (((OrderedBlueprint.ofMonoid S).quotMk_le_iff
    ((OrderedBlueprint.ofMonoid S).preorderGen (idempRel S))
    ((OrderedBlueprint.ofMonoid S).le_preorderGen (idempRel S)) u v).mp h)

/-! #### Downward-Closed Three-Valued Bend Preorder -/

/-- Multiplicative counts capped at two (`0`, `1`, `≥ 2`), used to prove injectivity and the
bend characterization of `0 ≤ ∑ mk (c i)` in `idempSemiringMon S`. -/
private inductive TruncCount3 : Type
  | zero
  | one
  | more
  deriving DecidableEq

private def truncCount3Add : TruncCount3 → TruncCount3 → TruncCount3
  | .zero, y => y
  | x, .zero => x
  | .one, .one => .more
  | .more, _ => .more
  | _, .more => .more

private def truncCount3Le : TruncCount3 → TruncCount3 → Prop
  | .zero, .zero => True
  | .zero, .more => True
  | .one, .one => True
  | .one, .more => True
  | .more, .more => True
  | _, _ => False

private lemma truncCount3Le_refl (x : TruncCount3) : truncCount3Le x x := by
  cases x <;> trivial

private lemma truncCount3Le_trans {x y z : TruncCount3}
    (hxy : truncCount3Le x y) (hyz : truncCount3Le y z) : truncCount3Le x z := by
  cases x <;> cases y <;> cases z <;>
    first | exact trivial | exact False.elim hxy | exact False.elim hyz

private lemma truncCount3Le_add {x x' y y' : TruncCount3}
    (hx : truncCount3Le x x') (hy : truncCount3Le y y') :
    truncCount3Le (truncCount3Add x y) (truncCount3Add x' y') := by
  cases x <;> cases x' <;> cases y <;> cases y' <;>
    first | exact trivial | exact False.elim hx | exact False.elim hy

private def truncNat : ℕ → TruncCount3
  | 0 => .zero
  | 1 => .one
  | _ + 2 => .more

private lemma truncNat_add (m n : ℕ) :
    truncNat (m + n) = truncCount3Add (truncNat m) (truncNat n) := by
  rcases m with _ | _ | m <;> rcases n with _ | _ | n <;> rfl

/-- Downward-closed predicate for an additive submonoid `I : AddSubmonoid S`. -/
private def IsDownwardClosed (S : Type u) [AddZeroClass S] (I : AddSubmonoid S) : Prop :=
  ∀ ⦃x y : S⦄, x + y = y → y ∈ I → x ∈ I

private lemma isDownwardClosed_comapMul {S : Type u} [CommSemiring S]
    (s : S) {I : AddSubmonoid S} (hI : IsDownwardClosed S I) :
    IsDownwardClosed S (I.comap (AddMonoidHom.mulLeft s)) := by
  intro x y hxy hy
  apply hI (y := s * y)
  · change s * x + s * y = s * y
    rw [← mul_add, hxy]
  · exact hy

private noncomputable def countNotIn {S : Type u} [AddZeroClass S]
    (u : PointedMonoidAlgebra S) (I : AddSubmonoid S) : TruncCount3 := by
  classical
  exact truncNat (∑ d ∈ u.toFinsupp.support, if d.1 ∈ I then 0 else u.toFinsupp d)

private lemma countNotIn_zero {S : Type u} [AddZeroClass S] (I : AddSubmonoid S) :
    countNotIn (0 : PointedMonoidAlgebra S) I = .zero := by
  classical
  simp only [countNotIn, PointedMonoidAlgebra.toFinsupp_zero, Finsupp.support_zero,
    Finset.sum_empty]
  rfl

private lemma countNotIn_add {S : Type u} [AddZeroClass S]
    (u v : PointedMonoidAlgebra S) (I : AddSubmonoid S) :
    countNotIn (u + v) I = truncCount3Add (countNotIn u I) (countNotIn v I) := by
  classical
  simp only [countNotIn, ← truncNat_add]
  congr 1
  let s := u.toFinsupp.support ∪ v.toFinsupp.support
  have hsub : ∀ (w : PointedMonoidAlgebra S) (hs : w.toFinsupp.support ⊆ s),
      (∑ d ∈ w.toFinsupp.support, if d.1 ∈ I then 0 else w.toFinsupp d) =
        ∑ d ∈ s, if d.1 ∈ I then 0 else w.toFinsupp d := by
    intro w hs
    exact Finset.sum_subset hs fun d _ hd ↦ by
      rw [Finsupp.notMem_support_iff.mp hd]
      split_ifs <;> rfl
  have huv_sub : (u + v).toFinsupp.support ⊆ s := by
    rw [PointedMonoidAlgebra.toFinsupp_add]
    exact Finsupp.support_add
  rw [hsub (u + v) huv_sub, hsub u Finset.subset_union_left,
    hsub v Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [PointedMonoidAlgebra.toFinsupp_add, Finsupp.add_apply]
  split_ifs <;> simp

private lemma countNotIn_of_mem {S : Type u} [CommSemiring S] {x : S} {I : AddSubmonoid S}
    (hx : x ∈ I) :
    countNotIn (PointedMonoidAlgebra.of x) I = .zero := by
  classical
  by_cases hx0 : x = 0
  · subst hx0; rw [PointedMonoidAlgebra.of.map_zero, countNotIn_zero]
  · simp only [countNotIn, PointedMonoidAlgebra.toFinsupp_of_ne_zero hx0,
      Finsupp.support_single _ Nat.one_ne_zero, Finset.sum_singleton, hx, ↓reduceIte]
    rfl

private lemma countNotIn_of_notMem {S : Type u} [CommSemiring S] {x : S} {I : AddSubmonoid S}
    (hx : x ∉ I) :
    countNotIn (PointedMonoidAlgebra.of x) I = .one := by
  classical
  have hx0 : x ≠ 0 := fun h ↦ hx (h ▸ I.zero_mem)
  simp only [countNotIn, PointedMonoidAlgebra.toFinsupp_of_ne_zero hx0,
    Finsupp.support_single _ Nat.one_ne_zero, Finset.sum_singleton,
    Finsupp.single_eq_same, hx, ↓reduceIte]
  rfl

private lemma countNotIn_of_mul {S : Type u} [CommSemiring S] (s : S)
    (u : PointedMonoidAlgebra S) (I : AddSubmonoid S) :
    countNotIn (PointedMonoidAlgebra.of s * u) I =
      countNotIn u (I.comap (AddMonoidHom.mulLeft s)) := by
  induction u using PointedMonoidAlgebra.induction_of with
  | zero => simp [mul_zero, countNotIn_zero]
  | add_of d u' _ ih =>
    rw [mul_add, ← map_mul PointedMonoidAlgebra.of, countNotIn_add, countNotIn_add, ih]
    congr 1
    by_cases h : s * d ∈ I
    · rw [countNotIn_of_mem h, countNotIn_of_mem (show d ∈ I.comap (AddMonoidHom.mulLeft s) from h)]
    · rw [countNotIn_of_notMem h,
        countNotIn_of_notMem (show d ∉ I.comap (AddMonoidHom.mulLeft s) from h)]

private lemma countNotIn_sum_eq_zero {S : Type u} [CommSemiring S]
    {ι : Type*} (t : Finset ι) {f : ι → S} {I : AddSubmonoid S} (ht : ∀ i ∈ t, f i ∈ I) :
    countNotIn (∑ i ∈ t, PointedMonoidAlgebra.of (f i)) I = .zero := by
  classical
  induction t using Finset.induction with
  | empty => simp [countNotIn_zero]
  | @insert a t' hat ih =>
    rw [Finset.sum_insert hat, countNotIn_add,
      countNotIn_of_mem (ht a (Finset.mem_insert_self a t')),
      ih fun i hi ↦ ht i (Finset.mem_insert_of_mem hi)]
    rfl

private lemma bendPreorder_mul_left {S : Type u} [CommSemiring S] (c : PointedMonoidAlgebra S)
    {a b : PointedMonoidAlgebra S}
    (h : ∀ I : AddSubmonoid S, IsDownwardClosed S I →
      truncCount3Le (countNotIn a I) (countNotIn b I)) :
    ∀ I : AddSubmonoid S, IsDownwardClosed S I →
      truncCount3Le (countNotIn (c * a) I) (countNotIn (c * b) I) := by
  induction c using PointedMonoidAlgebra.induction_of with
  | zero =>
    intro I _
    simp only [zero_mul]
    exact truncCount3Le_refl _
  | add_of s c' _ ih =>
    intro I hI
    rw [add_mul, add_mul, countNotIn_add, countNotIn_add]
    refine truncCount3Le_add ?_ (ih I hI)
    rw [countNotIn_of_mul, countNotIn_of_mul]
    exact h (I.comap (AddMonoidHom.mulLeft s)) (isDownwardClosed_comapMul s hI)

private def bendPreorder (S : Type u) [CommSemiring S] :
    SemiringPreorder (PointedMonoidAlgebra S) where
  le u v := ∀ (I : AddSubmonoid S), IsDownwardClosed S I →
    truncCount3Le (countNotIn u I) (countNotIn v I)
  refl' u I _ := truncCount3Le_refl (countNotIn u I)
  trans' h₁ h₂ I hI := truncCount3Le_trans (h₁ I hI) (h₂ I hI)
  add_left' c _ _ h I hI := by
    rw [countNotIn_add, countNotIn_add]
    exact truncCount3Le_add (truncCount3Le_refl _) (h I hI)
  add_right' c h I hI := by
    rw [countNotIn_add, countNotIn_add]
    exact truncCount3Le_add (h I hI) (truncCount3Le_refl _)
  mul_left' c {_ _} h := bendPreorder_mul_left c h
  mul_right' {a b} c h := by
    rw [mul_comm a c, mul_comm b c]
    exact bendPreorder_mul_left c h

private lemma idempRel_le_bendPreorder (S : Type u) [CommSemiring S]
    [Std.IdempotentOp ((· + ·) : S → S → S)] :
    (OrderedBlueprint.ofMonoid S).preorderGen (idempRel S) ≤ bendPreorder S := by
  refine semiringPreorderGen_le.mpr ?_
  rintro _ _ (rfl | ⟨b, m, a, rfl, rfl, hb, hbend⟩)
  · exact (bendPreorder S).refl _
  · intro I hI
    have htwo : ∀ k₁ k₂ : Fin m, k₁ ≠ k₂ → a k₁ ∉ I → a k₂ ∉ I →
        countNotIn (∑ i : Fin m, PointedMonoidAlgebra.of (a i)) I = .more := by
      intro k₁ k₂ hne hk₁ hk₂
      classical
      have h1 : ∑ i : Fin m, PointedMonoidAlgebra.of (a i) =
          PointedMonoidAlgebra.of (a k₁) +
            ∑ i ∈ Finset.univ.erase k₁, PointedMonoidAlgebra.of (a i) :=
        (Finset.add_sum_erase Finset.univ (fun i ↦ PointedMonoidAlgebra.of (a i))
          (Finset.mem_univ k₁)).symm
      have hk₂_mem : k₂ ∈ Finset.univ.erase k₁ :=
        Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ k₂⟩
      have h2 : ∑ i ∈ Finset.univ.erase k₁, PointedMonoidAlgebra.of (a i) =
          PointedMonoidAlgebra.of (a k₂) +
            ∑ i ∈ (Finset.univ.erase k₁).erase k₂, PointedMonoidAlgebra.of (a i) :=
        (Finset.add_sum_erase (Finset.univ.erase k₁)
          (fun i ↦ PointedMonoidAlgebra.of (a i)) hk₂_mem).symm
      rw [h1, h2, countNotIn_add, countNotIn_add, countNotIn_of_notMem hk₁,
        countNotIn_of_notMem hk₂]
      cases countNotIn (∑ i ∈ (Finset.univ.erase k₁).erase k₂, PointedMonoidAlgebra.of (a i)) I <;>
        rfl
    by_cases hbI : b ∈ I
    · rw [countNotIn_of_mem hbI]
      by_cases hnone : ∀ i : Fin m, a i ∈ I
      · rw [countNotIn_sum_eq_zero Finset.univ fun i _ ↦ hnone i]
        trivial
      · push Not at hnone
        obtain ⟨k₁, hk₁⟩ := hnone
        have hexists2 : ∃ k₂ : Fin m, k₁ ≠ k₂ ∧ a k₂ ∉ I := by
          by_contra hno
          push Not at hno
          have hrestI : ∑ i ∈ Finset.univ.erase k₁, a i ∈ I :=
            I.sum_mem fun i hi ↦ hno i (Finset.ne_of_mem_erase hi).symm
          have hsumI : ∑ i : Fin m, a i ∈ I := by
            rw [hbend k₁]
            exact I.add_mem hbI hrestI
          have hak_le : a k₁ + ∑ i : Fin m, a i = ∑ i : Fin m, a i := by
            have hsp := (Finset.add_sum_erase Finset.univ a (Finset.mem_univ k₁)).symm
            calc a k₁ + ∑ i : Fin m, a i
                = a k₁ + (a k₁ + ∑ i ∈ Finset.univ.erase k₁, a i) := by rw [← hsp]
              _ = (a k₁ + a k₁) + ∑ i ∈ Finset.univ.erase k₁, a i := (add_assoc _ _ _).symm
              _ = a k₁ + ∑ i ∈ Finset.univ.erase k₁, a i := by rw [add_idem_mon (a k₁)]
              _ = ∑ i : Fin m, a i := hsp.symm
          exact hk₁ (hI hak_le hsumI)
        obtain ⟨k₂, hne, hk₂⟩ := hexists2
        rw [htwo k₁ k₂ hne hk₁ hk₂]
        trivial
    · rw [countNotIn_of_notMem hbI]
      have hsome : ∃ i : Fin m, a i ∉ I := by
        by_contra hno
        push Not at hno
        exact hbI (hI hb (I.sum_mem fun i _ ↦ hno i))
      obtain ⟨k₁, hk₁⟩ := hsome
      by_cases hother : ∀ i : Fin m, i ≠ k₁ → a i ∈ I
      · have hsplit : ∑ i : Fin m, PointedMonoidAlgebra.of (a i) =
            PointedMonoidAlgebra.of (a k₁) +
              ∑ i ∈ Finset.univ.erase k₁, PointedMonoidAlgebra.of (a i) :=
          (Finset.add_sum_erase Finset.univ (fun i ↦ PointedMonoidAlgebra.of (a i))
            (Finset.mem_univ k₁)).symm
        rw [hsplit, countNotIn_add, countNotIn_of_notMem hk₁,
          countNotIn_sum_eq_zero (Finset.univ.erase k₁)
            fun i hi ↦ hother i (Finset.ne_of_mem_erase hi)]
        trivial
      · push Not at hother
        obtain ⟨k₂, hne, hk₂⟩ := hother
        rw [htwo k₁ k₂ hne.symm hk₁ hk₂]
        trivial

private def idealLeAddSubmonoid {S : Type u} [CommSemiring S] (B : S) : AddSubmonoid S where
  carrier := {x : S | x + B = B}
  zero_mem' := zero_add B
  add_mem' {x y} hx hy := by
    change (x + y) + B = B
    rw [add_assoc, hy, hx]

private lemma isDownwardClosed_idealLe {S : Type u} [CommSemiring S] (B : S) :
    IsDownwardClosed S (idealLeAddSubmonoid B) := by
  intro x y hxy hy
  change x + B = B
  change y + B = B at hy
  calc x + B = x + (y + B) := by rw [hy]
    _ = (x + y) + B := (add_assoc _ _ _).symm
    _ = y + B := by rw [hxy]
    _ = B := hy

/-- Injectivity of `idempSemiringMonMk S` for any additively idempotent commutative semiring
`S`. -/
theorem idempSemiringMonMk_injective (S : Type u) [CommSemiring S]
    [Std.IdempotentOp ((· + ·) : S → S → S)] :
    Function.Injective (idempSemiringMonMk S) := by
  intro a b hab
  change (OrderedBlueprint.ofMonoid S).quotGenMk (idempRel S) (PointedMonoidAlgebra.of a) =
    (OrderedBlueprint.ofMonoid S).quotGenMk (idempRel S) (PointedMonoidAlgebra.of b) at hab
  have hpair := ((OrderedBlueprint.ofMonoid S).quotMk_eq_iff
    ((OrderedBlueprint.ofMonoid S).preorderGen (idempRel S))
    ((OrderedBlueprint.ofMonoid S).le_preorderGen (idempRel S))
    (PointedMonoidAlgebra.of a) (PointedMonoidAlgebra.of b)).mp hab
  have h1 := idempRel_le_bendPreorder S hpair.1
    (idealLeAddSubmonoid a) (isDownwardClosed_idealLe a)
  have h2 := idempRel_le_bendPreorder S hpair.2
    (idealLeAddSubmonoid b) (isDownwardClosed_idealLe b)
  rw [countNotIn_of_mem (add_idem_mon a)] at h1
  rw [countNotIn_of_mem (add_idem_mon b)] at h2
  have hb_in_a : b ∈ idealLeAddSubmonoid a := by
    by_contra hnot
    rw [countNotIn_of_notMem hnot] at h1
    exact h1
  have ha_in_b : a ∈ idealLeAddSubmonoid b := by
    by_contra hnot
    rw [countNotIn_of_notMem hnot] at h2
    exact h2
  change b + a = a at hb_in_a
  change a + b = b at ha_in_b
  rw [← ha_in_b, add_comm, hb_in_a]

@[simp, grind =]
theorem idempSemiringMonMk_inj (S : Type u) [CommSemiring S]
    [Std.IdempotentOp ((· + ·) : S → S → S)] {a b : S} :
    idempSemiringMonMk S a = idempSemiringMonMk S b ↔ a = b :=
  (idempSemiringMonMk_injective S).eq_iff

/-- Canonical multiplicative isomorphism `S ≃* (idempSemiringMon S).bullet`. -/
def idempSemiringMonBulletEquiv (S : Type u) [CommSemiring S]
    [Std.IdempotentOp ((· + ·) : S → S → S)] :
    S ≃* (idempSemiringMon S).bullet where
  toFun s := ⟨idempSemiringMonMk S s, idempSemiringMonMk_mem_bullet S s⟩
  invFun x := idempEval S x.1
  left_inv s := idempEval_mk S s
  right_inv x := by
    obtain ⟨s, hs⟩ := (mem_idempSemiringMon_bullet_iff S x.1).mp x.2
    exact Subtype.ext (by dsimp only; rw [← hs, idempEval_mk])
  map_mul' a b := Subtype.ext (map_mul (idempSemiringMonMk S) a b)

@[simp, grind =]
theorem coe_idempSemiringMonBulletEquiv (S : Type u) [CommSemiring S]
    [Std.IdempotentOp ((· + ·) : S → S → S)] (s : S) :
    ((idempSemiringMonBulletEquiv S s : (idempSemiringMon S).bullet) :
      (idempSemiringMon S).Plus) = idempSemiringMonMk S s := by
  rfl

/-- Exact bend characterization of `0 ≤ ∑ i ∈ s, idempSemiringMonMk S (c i)` in
`(idempSemiringMon S).Plus`: holds iff for every `k ∈ s`, dropping the `k`-th term leaves the sum
unchanged (`∑ i ∈ s, c i = ∑ i ∈ s.erase k, c i`). -/
theorem zero_le_sum_idempSemiringMon_iff {S : Type u} [CommSemiring S]
    [Std.IdempotentOp ((· + ·) : S → S → S)] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (c : ι → S) :
    (0 : (idempSemiringMon S).Plus) ≤ ∑ i ∈ s, idempSemiringMonMk S (c i) ↔
      ∀ k ∈ s, ∑ i ∈ s, c i = ∑ i ∈ s.erase k, c i := by
  constructor
  · intro hle k hk
    have hsum : OrderedBlueprint.ofMonoidQuot.quotMk S (idempRel S)
        (∑ i ∈ s, PointedMonoidAlgebra.of (c i)) =
        ∑ i ∈ s, idempSemiringMonMk S (c i) :=
      ofMonoidQuot_quotMk_sum s c
    have hz : OrderedBlueprint.ofMonoidQuot.quotMk S (idempRel S)
        (0 : PointedMonoidAlgebra S) = (0 : (idempSemiringMon S).Plus) :=
      ofMonoidQuot_quotMk_zero (idempRel S)
    have hmk : OrderedBlueprint.ofMonoidQuot.quotMk S (idempRel S)
        (0 : PointedMonoidAlgebra S) ≤
        OrderedBlueprint.ofMonoidQuot.quotMk S (idempRel S)
          (∑ i ∈ s, PointedMonoidAlgebra.of (c i)) :=
      hz ▸ hsum ▸ hle
    let u : PointedMonoidAlgebra S := ∑ i ∈ s, PointedMonoidAlgebra.of (c i)
    have hpre : (OrderedBlueprint.ofMonoid S).preorderGen (idempRel S)
        (0 : PointedMonoidAlgebra S) u :=
      ((OrderedBlueprint.ofMonoid S).quotMk_le_iff
        ((OrderedBlueprint.ofMonoid S).preorderGen (idempRel S))
        ((OrderedBlueprint.ofMonoid S).le_preorderGen (idempRel S))
        (0 : PointedMonoidAlgebra S) u).mp hmk
    let B := ∑ i ∈ s.erase k, c i
    let I := idealLeAddSubmonoid B
    have hcnt := idempRel_le_bendPreorder S hpre I (isDownwardClosed_idealLe B)
    rw [countNotIn_zero] at hcnt
    have hk_mem : c k ∈ I := by
      by_contra hnot
      have hsplit : u = PointedMonoidAlgebra.of (c k) +
            ∑ i ∈ s.erase k, PointedMonoidAlgebra.of (c i) :=
        (Finset.add_sum_erase s (fun i ↦ PointedMonoidAlgebra.of (c i)) hk).symm
      have hrest_mem : ∀ i ∈ s.erase k, c i ∈ I := by
        intro i hi
        change c i + B = B
        have hspB := (Finset.add_sum_erase (s.erase k) c hi).symm
        calc c i + B = c i + (c i + ∑ j ∈ (s.erase k).erase i, c j) := by rw [← hspB]
          _ = (c i + c i) + ∑ j ∈ (s.erase k).erase i, c j := (add_assoc _ _ _).symm
          _ = c i + ∑ j ∈ (s.erase k).erase i, c j := by rw [add_idem_mon (c i)]
          _ = B := hspB.symm
      rw [hsplit, countNotIn_add, countNotIn_of_notMem hnot,
        countNotIn_sum_eq_zero (s.erase k) hrest_mem] at hcnt
      exact hcnt
    change c k + B = B at hk_mem
    calc ∑ i ∈ s, c i = c k + ∑ i ∈ s.erase k, c i := (Finset.add_sum_erase s c hk).symm
      _ = ∑ i ∈ s.erase k, c i := hk_mem
  · intro hdrop
    classical
    let e := s.equivFin
    let a : Fin s.card → S := fun j ↦ c (e.symm j).1
    have hsum_a : ∑ j : Fin s.card, a j = ∑ i ∈ s, c i := by
      rw [← Finset.sum_attach s c]
      exact Fintype.sum_equiv e.symm _ (fun x : {x // x ∈ s} ↦ c x.1) fun _ ↦ rfl
    have hrel : idempRel S 0 (∑ j : Fin s.card, PointedMonoidAlgebra.of (a j)) := by
      refine ⟨0, s.card, a, (PointedMonoidAlgebra.of.map_zero).symm, rfl, zero_add _, fun j ↦ ?_⟩
      rw [zero_add, hsum_a, hdrop (e.symm j).1 (e.symm j).2]
      symm
      refine Finset.sum_bij (fun i _ ↦ (e.symm i).1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro i hi
        rw [Finset.mem_erase] at hi ⊢
        exact ⟨fun h ↦ hi.1 (e.symm.injective (Subtype.ext h)), (e.symm i).2⟩
      · intro i₁ _ i₂ _ h
        exact e.symm.injective (Subtype.ext h)
      · intro i hi
        rw [Finset.mem_erase] at hi
        refine ⟨e ⟨i, hi.2⟩, Finset.mem_erase.mpr ⟨fun h ↦ hi.1 ?_, Finset.mem_univ _⟩, ?_⟩
        · have hsub := congrArg (fun k : Fin s.card ↦ (e.symm k).1) h
          simpa using hsub
        · exact congrArg Subtype.val (e.symm_apply_apply ⟨i, hi.2⟩)
    have hle := ofMonoidQuot_zero_le_sum_of_rel Finset.univ a hrel
    have hrhs : ∑ j : Fin s.card, idempSemiringMonMk S (a j) =
        ∑ i ∈ s, idempSemiringMonMk S (c i) := by
      rw [← Finset.sum_attach s (fun i ↦ idempSemiringMonMk S (c i))]
      exact Fintype.sum_equiv e.symm (fun j ↦ idempSemiringMonMk S (a j))
        (fun x : {x // x ∈ s} ↦ idempSemiringMonMk S (c x.1)) fun _ ↦ rfl
    exact hrhs ▸ hle

/-- Canonical semiring isomorphism `(idempSemiringMon S).idem.Plus ≃+* S` for any additively
idempotent commutative semiring `S`. -/
def idempSemiringMonIdemEquiv (S : Type u) [CommSemiring S]
    [Std.IdempotentOp ((· + ·) : S → S → S)] :
    (idempSemiringMon S).idem.Plus ≃+* S := by
  let fwd : (idempSemiringMon S).idem.Plus →+* S :=
    (idempSemiringMon S).idemLiftRingHom (idempEval S)
      fun _ _ h ↦ idempEval_add_eq_of_le S h
  have hle_idem : ∀ x y : S, x + y = y →
      (idempSemiringMon S).idemMk (idempSemiringMonMk S x) ≤
        (idempSemiringMon S).idemMk (idempSemiringMonMk S y) := by
    intro x y hxy
    have hcc : x + (y + y) = y + y := by rw [add_idem_mon y, hxy]
    have hyx : y + y = x + y := by rw [add_idem_mon y, hxy]
    have hrel := idempSemiringMonMk_le_pair (S := S) (b := x) (a₁ := y) (a₂ := y)
      hcc hyx hyx
    have h := (idempSemiringMon S).idemMk.mono hrel
    change (idempSemiringMon S).idemMk (idempSemiringMonMk S x) ≤
      (idempSemiringMon S).idemMk (idempSemiringMonMk S y + idempSemiringMonMk S y) at h
    rwa [(idempSemiringMon S).idemMk.map_add, OrderedBlueprint.idem_add_self] at h
  let bwd : S →+* (idempSemiringMon S).idem.Plus :=
    { toFun := fun s ↦ (idempSemiringMon S).idemMk (idempSemiringMonMk S s)
      map_zero' := by
        change (idempSemiringMon S).idemMk (idempSemiringMonMk S 0) = 0
        rw [map_zero (idempSemiringMonMk S), (idempSemiringMon S).idemMk.map_zero]
      map_one' := by
        change (idempSemiringMon S).idemMk (idempSemiringMonMk S 1) = 1
        rw [map_one (idempSemiringMonMk S), (idempSemiringMon S).idemMk.map_one]
      map_add' := fun a b ↦ by
        let c := a + b
        have hca : c + a = c := by dsimp [c]; rw [add_right_comm, add_idem_mon a]
        have hcb : c + b = c := by dsimp [c]; rw [add_assoc, add_idem_mon b]
        have h1 := (idempSemiringMon S).idemMk.mono <|
          idempSemiringMonMk_le_pair (S := S) (b := c) (a₁ := a) (a₂ := b)
            (by dsimp [c]; rw [add_idem_mon]) hcb.symm hca.symm
        change (idempSemiringMon S).idemMk (idempSemiringMonMk S c) ≤
          (idempSemiringMon S).idemMk (idempSemiringMonMk S a + idempSemiringMonMk S b) at h1
        rw [(idempSemiringMon S).idemMk.map_add] at h1
        have h2 : (idempSemiringMon S).idemMk (idempSemiringMonMk S a) +
              (idempSemiringMon S).idemMk (idempSemiringMonMk S b) ≤
            (idempSemiringMon S).idemMk (idempSemiringMonMk S c) :=
          calc (idempSemiringMon S).idemMk (idempSemiringMonMk S a) +
                (idempSemiringMon S).idemMk (idempSemiringMonMk S b)
              ≤ (idempSemiringMon S).idemMk (idempSemiringMonMk S c) +
                  (idempSemiringMon S).idemMk (idempSemiringMonMk S c) :=
                add_le_add (hle_idem a c (by rw [add_comm, hca]))
                  (hle_idem b c (by rw [add_comm, hcb]))
            _ = (idempSemiringMon S).idemMk (idempSemiringMonMk S c) :=
                OrderedBlueprint.idem_add_self _ _
        exact le_antisymm h1 h2
      map_mul' := fun a b ↦ by
        change (idempSemiringMon S).idemMk (idempSemiringMonMk S (a * b)) =
          (idempSemiringMon S).idemMk (idempSemiringMonMk S a) *
            (idempSemiringMon S).idemMk (idempSemiringMonMk S b)
        rw [map_mul (idempSemiringMonMk S), (idempSemiringMon S).idemMk.map_mul] }
  refine RingEquiv.ofRingHom fwd bwd ?_ ?_
  · ext s
    change fwd (bwd s) = s
    simp [fwd, bwd]
  · apply OrderedBlueprint.idem_ringHom_ext
    apply RingHom.ext
    intro x
    change bwd (fwd ((idempSemiringMon S).idemMk x)) = (idempSemiringMon S).idemMk x
    induction x using (idempSemiringMon S).plus_induction with
    | zero =>
      rw [(idempSemiringMon S).idemMk.map_zero, map_zero, map_zero]
    | mem b hb =>
      obtain ⟨s, rfl⟩ := (mem_idempSemiringMon_bullet_iff S b).mp hb
      simp [fwd, bwd]
    | add u v ihu ihv =>
      rw [(idempSemiringMon S).idemMk.map_add, map_add, map_add, ihu, ihv]

@[simp, grind =]
theorem idempSemiringMonIdemEquiv_idemMk_mk (S : Type u) [CommSemiring S]
    [Std.IdempotentOp ((· + ·) : S → S → S)] (s : S) :
    idempSemiringMonIdemEquiv S ((idempSemiringMon S).idemMk (idempSemiringMonMk S s)) = s := by
  simp [idempSemiringMonIdemEquiv]

@[simp, grind =]
theorem idempSemiringMonIdemEquiv_symm_apply (S : Type u) [CommSemiring S]
    [Std.IdempotentOp ((· + ·) : S → S → S)] (s : S) :
    (idempSemiringMonIdemEquiv S).symm s =
      (idempSemiringMon S).idemMk (idempSemiringMonMk S s) := by
  rfl

end

end IdempSemiringMonApi

end Blueprint

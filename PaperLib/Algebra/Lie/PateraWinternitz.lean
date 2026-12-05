/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Lie.Nilpotent

/-!
# Patera–Winternitz Five-Dimensional Solvable Lie Algebras

This module constructs the canonical 5-dimensional solvable Lie algebras $A_{5,19}^{ab}$
(`LieAlgebra.PateraWinternitzA519`) and $A_{5,23}^b$ (`LieAlgebra.PateraWinternitzA523`) from
the Patera–Winternitz classification over an arbitrary commutative ring `R`, together with their
free rank-5 bases, solvability of derived length at most `3`, non-abelianness, non-nilpotency,
and second derived-series dimension bounds (`dim g^((2)) ≤ 1`).

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `LieAlgebra.PateraWinternitzA519`, `LieAlgebra.PateraWinternitzA519.e1`–`e5`,
  `LieAlgebra.PateraWinternitzA519.toFunLinearEquiv`, `LieAlgebra.PateraWinternitzA519.basis`:
  the 5-dimensional solvable Lie algebra $A_{5,19}^{ab}(R)$ with nilradical
  $\mathfrak{h}_3 \oplus R$, standard basis vectors, and coordinate linear equivalence.
* `LieAlgebra.PateraWinternitzA523`, `LieAlgebra.PateraWinternitzA523.e1`–`e5`,
  `LieAlgebra.PateraWinternitzA523.toFunLinearEquiv`, `LieAlgebra.PateraWinternitzA523.basis`:
  the 5-dimensional solvable Lie algebra $A_{5,23}^b(R)$ with nilradical
  $\mathfrak{h}_3 \oplus R$, standard basis vectors, and coordinate linear equivalence.

## Main results

* `LieAlgebra.PateraWinternitzA519.finrank_eq_five`,
  `LieAlgebra.PateraWinternitzA519.derivedSeries_two_le_span`,
  `LieAlgebra.PateraWinternitzA519.derivedSeries_three_eq_bot`,
  `LieAlgebra.PateraWinternitzA519.instIsSolvable`,
  `LieAlgebra.PateraWinternitzA519.not_isLieAbelian`,
  `LieAlgebra.PateraWinternitzA519.not_isNilpotent`,
  `LieAlgebra.PateraWinternitzA519.finrank_derivedSeries_two_le_one`: rank, derived-series
  inclusion and vanishing, solvability, non-commutativity, non-nilpotency, and field dimension
  bound for $A_{5,19}^{ab}$.
* `LieAlgebra.PateraWinternitzA523.finrank_eq_five`,
  `LieAlgebra.PateraWinternitzA523.derivedSeries_two_le_span`,
  `LieAlgebra.PateraWinternitzA523.derivedSeries_three_eq_bot`,
  `LieAlgebra.PateraWinternitzA523.instIsSolvable`,
  `LieAlgebra.PateraWinternitzA523.not_isLieAbelian`,
  `LieAlgebra.PateraWinternitzA523.not_isNilpotent`,
  `LieAlgebra.PateraWinternitzA523.finrank_derivedSeries_two_le_one`: rank, derived-series
  inclusion and vanishing, solvability, non-commutativity, non-nilpotency, and field dimension
  bound for $A_{5,23}^b$.

## References

* J. Patera, R. T. Sharp, P. Winternitz, and H. Zassenhaus, *"Invariants of real low dimension
  Lie algebras"*, *J. Math. Phys.* 17 (1976), 986.
* J. Patera and P. Winternitz, *"Subalgebras of real three- and four-dimensional Lie algebras"*,
  *J. Math. Phys.* 18 (1977), 1449.
* [N. Bourbaki, *Lie Groups and Lie Algebras. Chapters 1–3*][bourbaki1975], Elements of
  Mathematics, Springer-Verlag, Berlin, 1998, ISBN 3-540-64242-0, MR1728312.
* [J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*][humphreys1972],
  Graduate Texts in Mathematics, Vol. 9, Springer-Verlag, New York–Berlin, 1972, MR323842.

## Tags

Lie algebra, solvable Lie algebra, Patera-Winternitz classification, derived series
-/

public section

namespace LieAlgebra

section SharedHelpers

private lemma forall_mem_derivedSeries_one {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (P : L → Prop) (h0 : P 0) (hadd : ∀ u v, P u → P v → P (u + v))
    (hsmul : ∀ (r : R) u, P u → P (r • u)) (hbr : ∀ u v : L, P ⁅u, v⁆) :
    ∀ y ∈ LieAlgebra.derivedSeries R L 1, P y := by
  intro y hy
  rw [← LieSubmodule.mem_toSubmodule, LieAlgebra.derivedSeries_def,
    LieAlgebra.derivedSeriesOfIdeal_succ, LieAlgebra.derivedSeriesOfIdeal_zero,
    LieSubmodule.lieIdeal_oper_eq_linear_span'] at hy
  refine Submodule.span_induction (p := fun z _ ↦ P z) ?_ h0 (fun u v _ _ ↦ hadd u v)
    (fun r u _ ↦ hsmul r u) hy
  rintro _ ⟨u, -, v, -, rfl⟩
  exact hbr u v

private lemma forall_mem_derivedSeries_two {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (P₁ P₂ : L → Prop) (hP₁ : ∀ y ∈ LieAlgebra.derivedSeries R L 1, P₁ y)
    (h0 : P₂ 0) (hadd : ∀ u v, P₂ u → P₂ v → P₂ (u + v))
    (hsmul : ∀ (r : R) u, P₂ u → P₂ (r • u))
    (hbr : ∀ u v : L, P₁ u → P₁ v → P₂ ⁅u, v⁆) :
    ∀ x ∈ LieAlgebra.derivedSeries R L 2, P₂ x := by
  intro x hx
  have hx' : x ∈ (LieAlgebra.derivedSeries R L 2 : LieSubmodule R L L) := hx
  rw [← LieSubmodule.mem_toSubmodule, LieAlgebra.derivedSeries_def,
    LieAlgebra.derivedSeriesOfIdeal_succ, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hx'
  refine Submodule.span_induction (p := fun z _ ↦ P₂ z) ?_ h0 (fun u v _ _ ↦ hadd u v)
    (fun r u _ ↦ hsmul r u) hx'
  rintro _ ⟨u, hu, v, hv, rfl⟩
  exact hbr u v (hP₁ u hu) (hP₁ v hv)

private lemma derivedSeries_three_eq_bot_of_two_le_span {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] (e : L)
    (h : (LieAlgebra.derivedSeries R L 2).toSubmodule ≤ Submodule.span R {e}) :
    LieAlgebra.derivedSeries R L 3 = ⊥ := by
  rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
    LieSubmodule.lie_eq_bot_iff]
  intro x hx y hy
  obtain ⟨rx, hrx⟩ := Submodule.mem_span_singleton.mp (h hx)
  obtain ⟨ry, hry⟩ := Submodule.mem_span_singleton.mp (h hy)
  rw [← hrx, ← hry, smul_lie, lie_smul, lie_self, smul_zero, smul_zero]

private lemma not_isNilpotent_of_bracket_eq_self {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] {x y : L} (hbr : ⁅x, y⁆ = y) (hy : y ≠ 0) :
    ¬ LieRing.IsNilpotent L := by
  intro hnil
  have hmem : ∀ n : ℕ, y ∈ LieModule.lowerCentralSeries R L L n := by
    intro n
    induction n with
    | zero => trivial
    | succ n ih =>
      rw [LieModule.lowerCentralSeries_succ, ← hbr]
      exact LieSubmodule.lie_mem_lie trivial ih
  obtain ⟨n, hn⟩ := (LieModule.isNilpotent_iff R _ _).mp hnil
  have hbot := hmem n
  rw [hn, LieSubmodule.mem_bot] at hbot
  exact hy hbot

private lemma finrank_derivedSeries_two_le_one_of_le_span {K L : Type*} [Field K] [LieRing L]
    [LieAlgebra K L] (e : L)
    (h : (LieAlgebra.derivedSeries K L 2).toSubmodule ≤ Submodule.span K {e}) :
    Module.finrank K (LieAlgebra.derivedSeries K L 2) ≤ 1 := by
  let eEquiv : LieAlgebra.derivedSeries K L 2 ≃ₗ[K]
      (LieAlgebra.derivedSeries K L 2).toSubmodule :=
    { toFun := fun x ↦ ⟨x.1, by rw [LieSubmodule.mem_toSubmodule]; exact x.2⟩
      invFun := fun x ↦ ⟨x.1, by rw [← LieSubmodule.mem_toSubmodule]; exact x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rw [eEquiv.finrank_eq]
  have hcard : ({e} : Set L).toFinset.card ≤ 1 := by
    rw [Set.toFinset_singleton, Finset.card_singleton]
  exact (Submodule.finrank_mono h).trans ((finrank_span_le_card ({e} : Set _)).trans hcard)

end SharedHelpers

/-! ### 1. The 5-dimensional solvable Lie algebra `A₅.₁₉ᵃᵇ` -/

/-- The 5-dimensional solvable Patera–Winternitz Lie algebra $A_{5,19}^{ab}$ over a commutative
ring `R`: nilradical $\mathfrak{h}_3 \oplus R$ (`[e2, e3] = e1`) with scaling `[e1, e5] = a e1`,
`[e2, e5] = e2`, `[e3, e5] = (a - 1) e3`, `[e4, e5] = b e4`. -/
@[ext]
structure PateraWinternitzA519 (R : Type*) (a b : R) where
  /-- Coordinate along `e1`. -/
  c1 : R
  /-- Coordinate along `e2`. -/
  c2 : R
  /-- Coordinate along `e3`. -/
  c3 : R
  /-- Coordinate along `e4`. -/
  c4 : R
  /-- Coordinate along `e5`. -/
  c5 : R

namespace PateraWinternitzA519

section ModuleStructure

/-- Componentwise scalar multiplication on `PateraWinternitzA519 R a b`. -/
instance {S R : Type*} [SMul S R] {a b : R} :
    SMul S (PateraWinternitzA519 R a b) :=
  ⟨fun s x ↦ ⟨s • x.c1, s • x.c2, s • x.c3, s • x.c4, s • x.c5⟩⟩

@[simp, grind =] theorem smul_c1 {S R : Type*} [SMul S R] {a b : R}
    (s : S) (x : PateraWinternitzA519 R a b) : (s • x).c1 = s • x.c1 := rfl

@[simp, grind =] theorem smul_c2 {S R : Type*} [SMul S R] {a b : R}
    (s : S) (x : PateraWinternitzA519 R a b) : (s • x).c2 = s • x.c2 := rfl

@[simp, grind =] theorem smul_c3 {S R : Type*} [SMul S R] {a b : R}
    (s : S) (x : PateraWinternitzA519 R a b) : (s • x).c3 = s • x.c3 := rfl

@[simp, grind =] theorem smul_c4 {S R : Type*} [SMul S R] {a b : R}
    (s : S) (x : PateraWinternitzA519 R a b) : (s • x).c4 = s • x.c4 := rfl

@[simp, grind =] theorem smul_c5 {S R : Type*} [SMul S R] {a b : R}
    (s : S) (x : PateraWinternitzA519 R a b) : (s • x).c5 = s • x.c5 := rfl

variable {R : Type*} [AddCommGroup R] {a b : R}

/-- Zero element of `PateraWinternitzA519 R a b`. -/
instance : Zero (PateraWinternitzA519 R a b) := ⟨⟨0, 0, 0, 0, 0⟩⟩

/-- Componentwise addition on `PateraWinternitzA519 R a b`. -/
instance : Add (PateraWinternitzA519 R a b) :=
  ⟨fun x y ↦ ⟨x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3, x.c4 + y.c4, x.c5 + y.c5⟩⟩

/-- Componentwise negation on `PateraWinternitzA519 R a b`. -/
instance : Neg (PateraWinternitzA519 R a b) :=
  ⟨fun x ↦ ⟨-x.c1, -x.c2, -x.c3, -x.c4, -x.c5⟩⟩

/-- Componentwise subtraction on `PateraWinternitzA519 R a b`. -/
instance : Sub (PateraWinternitzA519 R a b) :=
  ⟨fun x y ↦ ⟨x.c1 - y.c1, x.c2 - y.c2, x.c3 - y.c3, x.c4 - y.c4, x.c5 - y.c5⟩⟩

@[simp, grind =] theorem zero_c1 : (0 : PateraWinternitzA519 R a b).c1 = 0 := rfl

@[simp, grind =] theorem zero_c2 : (0 : PateraWinternitzA519 R a b).c2 = 0 := rfl

@[simp, grind =] theorem zero_c3 : (0 : PateraWinternitzA519 R a b).c3 = 0 := rfl

@[simp, grind =] theorem zero_c4 : (0 : PateraWinternitzA519 R a b).c4 = 0 := rfl

@[simp, grind =] theorem zero_c5 : (0 : PateraWinternitzA519 R a b).c5 = 0 := rfl

@[simp, grind =] theorem add_c1 (x y : PateraWinternitzA519 R a b) :
    (x + y).c1 = x.c1 + y.c1 := rfl

@[simp, grind =] theorem add_c2 (x y : PateraWinternitzA519 R a b) :
    (x + y).c2 = x.c2 + y.c2 := rfl

@[simp, grind =] theorem add_c3 (x y : PateraWinternitzA519 R a b) :
    (x + y).c3 = x.c3 + y.c3 := rfl

@[simp, grind =] theorem add_c4 (x y : PateraWinternitzA519 R a b) :
    (x + y).c4 = x.c4 + y.c4 := rfl

@[simp, grind =] theorem add_c5 (x y : PateraWinternitzA519 R a b) :
    (x + y).c5 = x.c5 + y.c5 := rfl

@[simp, grind =] theorem neg_c1 (x : PateraWinternitzA519 R a b) : (-x).c1 = -x.c1 := rfl

@[simp, grind =] theorem neg_c2 (x : PateraWinternitzA519 R a b) : (-x).c2 = -x.c2 := rfl

@[simp, grind =] theorem neg_c3 (x : PateraWinternitzA519 R a b) : (-x).c3 = -x.c3 := rfl

@[simp, grind =] theorem neg_c4 (x : PateraWinternitzA519 R a b) : (-x).c4 = -x.c4 := rfl

@[simp, grind =] theorem neg_c5 (x : PateraWinternitzA519 R a b) : (-x).c5 = -x.c5 := rfl

@[simp, grind =] theorem sub_c1 (x y : PateraWinternitzA519 R a b) :
    (x - y).c1 = x.c1 - y.c1 := rfl

@[simp, grind =] theorem sub_c2 (x y : PateraWinternitzA519 R a b) :
    (x - y).c2 = x.c2 - y.c2 := rfl

@[simp, grind =] theorem sub_c3 (x y : PateraWinternitzA519 R a b) :
    (x - y).c3 = x.c3 - y.c3 := rfl

@[simp, grind =] theorem sub_c4 (x y : PateraWinternitzA519 R a b) :
    (x - y).c4 = x.c4 - y.c4 := rfl

@[simp, grind =] theorem sub_c5 (x y : PateraWinternitzA519 R a b) :
    (x - y).c5 = x.c5 - y.c5 := rfl

/-- Componentwise additive commutative group structure on `PateraWinternitzA519 R a b`. -/
instance : AddCommGroup (PateraWinternitzA519 R a b) where
  add_assoc x y z := by ext <;> simp [add_assoc]
  zero_add x := by ext <;> simp
  add_zero x := by ext <;> simp
  nsmul := (· • ·)
  nsmul_zero x := by ext <;> simp
  nsmul_succ n x := by ext <;> simp [succ_nsmul]
  neg_add_cancel x := by ext <;> simp
  add_comm x y := by ext <;> simp [add_comm]
  sub_eq_add_neg x y := by ext <;> simp [sub_eq_add_neg]
  zsmul := (· • ·)
  zsmul_zero' x := by ext <;> simp
  zsmul_succ' n x := by ext <;> exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n x := by ext <;> exact SubNegMonoid.zsmul_neg' n _

/-- Componentwise `S`-module structure on `PateraWinternitzA519 R a b`. -/
instance {S : Type*} [Semiring S] [Module S R] :
    Module S (PateraWinternitzA519 R a b) where
  one_smul x := by ext <;> simp
  mul_smul r s x := by ext <;> simp [mul_smul]
  smul_zero r := by ext <;> simp
  smul_add r x y := by ext <;> simp [smul_add]
  add_smul r s x := by ext <;> simp [add_smul]
  zero_smul x := by ext <;> simp

end ModuleStructure

section LieStructure

variable {R : Type*} [CommRing R] {a b : R}

/-- The Lie bracket on `PateraWinternitzA519 R a b`. -/
instance : Bracket (PateraWinternitzA519 R a b) (PateraWinternitzA519 R a b) where
  bracket x y :=
    { c1 := (x.c2 * y.c3 - y.c2 * x.c3) + a * (x.c1 * y.c5 - y.c1 * x.c5)
      c2 := x.c2 * y.c5 - y.c2 * x.c5
      c3 := (a - 1) * (x.c3 * y.c5 - y.c3 * x.c5)
      c4 := b * (x.c4 * y.c5 - y.c4 * x.c5)
      c5 := 0 }

@[simp, grind =] theorem lie_c1 (x y : PateraWinternitzA519 R a b) :
    ⁅x, y⁆.c1 = (x.c2 * y.c3 - y.c2 * x.c3) + a * (x.c1 * y.c5 - y.c1 * x.c5) := rfl

@[simp, grind =] theorem lie_c2 (x y : PateraWinternitzA519 R a b) :
    ⁅x, y⁆.c2 = x.c2 * y.c5 - y.c2 * x.c5 := rfl

@[simp, grind =] theorem lie_c3 (x y : PateraWinternitzA519 R a b) :
    ⁅x, y⁆.c3 = (a - 1) * (x.c3 * y.c5 - y.c3 * x.c5) := rfl

@[simp, grind =] theorem lie_c4 (x y : PateraWinternitzA519 R a b) :
    ⁅x, y⁆.c4 = b * (x.c4 * y.c5 - y.c4 * x.c5) := rfl

@[simp, grind =] theorem lie_c5 (x y : PateraWinternitzA519 R a b) : ⁅x, y⁆.c5 = 0 := rfl

/-- Lie ring structure on `PateraWinternitzA519 R a b`. -/
instance : LieRing (PateraWinternitzA519 R a b) where
  add_lie x y z := by ext <;> simp <;> ring
  lie_add x y z := by ext <;> simp <;> ring
  lie_self x := by ext <;> simp
  leibniz_lie x y z := by ext <;> simp <;> ring

/-- `R`-Lie algebra structure on `PateraWinternitzA519 R a b`. -/
instance : LieAlgebra R (PateraWinternitzA519 R a b) where
  lie_smul r x y := by ext <;> simp <;> ring

variable (R a b)

/-- First standard basis vector `e1` of `PateraWinternitzA519 R a b`. -/
@[expose] def e1 : PateraWinternitzA519 R a b := ⟨1, 0, 0, 0, 0⟩

/-- Second standard basis vector `e2` of `PateraWinternitzA519 R a b`. -/
@[expose] def e2 : PateraWinternitzA519 R a b := ⟨0, 1, 0, 0, 0⟩

/-- Third standard basis vector `e3` of `PateraWinternitzA519 R a b`. -/
@[expose] def e3 : PateraWinternitzA519 R a b := ⟨0, 0, 1, 0, 0⟩

/-- Fourth standard basis vector `e4` of `PateraWinternitzA519 R a b`. -/
@[expose] def e4 : PateraWinternitzA519 R a b := ⟨0, 0, 0, 1, 0⟩

/-- Fifth standard basis vector `e5` of `PateraWinternitzA519 R a b`. -/
@[expose] def e5 : PateraWinternitzA519 R a b := ⟨0, 0, 0, 0, 1⟩

/-- Definitional expansion of `e1` in `PateraWinternitzA519 R a b`. -/
theorem e1_def : e1 R a b = ⟨1, 0, 0, 0, 0⟩ := rfl

/-- Definitional expansion of `e2` in `PateraWinternitzA519 R a b`. -/
theorem e2_def : e2 R a b = ⟨0, 1, 0, 0, 0⟩ := rfl

/-- Definitional expansion of `e3` in `PateraWinternitzA519 R a b`. -/
theorem e3_def : e3 R a b = ⟨0, 0, 1, 0, 0⟩ := rfl

/-- Definitional expansion of `e4` in `PateraWinternitzA519 R a b`. -/
theorem e4_def : e4 R a b = ⟨0, 0, 0, 1, 0⟩ := rfl

/-- Definitional expansion of `e5` in `PateraWinternitzA519 R a b`. -/
theorem e5_def : e5 R a b = ⟨0, 0, 0, 0, 1⟩ := rfl

/-- In `PateraWinternitzA519 R a b`, `⁅e2, e3⁆ = e1`. -/
theorem lie_e2_e3 : ⁅e2 R a b, e3 R a b⁆ = e1 R a b := by
  ext <;> simp [e1_def, e2_def, e3_def]

/-- In `PateraWinternitzA519 R a b`, `⁅e1, e5⁆ = a • e1`. -/
theorem lie_e1_e5 : ⁅e1 R a b, e5 R a b⁆ = a • e1 R a b := by
  ext <;> simp [e1_def, e5_def, smul_eq_mul]

/-- In `PateraWinternitzA519 R a b`, `⁅e2, e5⁆ = e2`. -/
theorem lie_e2_e5 : ⁅e2 R a b, e5 R a b⁆ = e2 R a b := by
  ext <;> simp [e2_def, e5_def]

/-- In `PateraWinternitzA519 R a b`, `⁅e3, e5⁆ = (a - 1) • e3`. -/
theorem lie_e3_e5 : ⁅e3 R a b, e5 R a b⁆ = (a - 1) • e3 R a b := by
  ext <;> simp [e3_def, e5_def, smul_eq_mul]

/-- In `PateraWinternitzA519 R a b`, `⁅e4, e5⁆ = b • e4`. -/
theorem lie_e4_e5 : ⁅e4 R a b, e5 R a b⁆ = b • e4 R a b := by
  ext <;> simp [e4_def, e5_def, smul_eq_mul]

/-- Coordinate `R`-linear isomorphism `PateraWinternitzA519 R a b ≃ₗ[R] (Fin 5 → R)`. -/
@[expose] def toFunLinearEquiv : PateraWinternitzA519 R a b ≃ₗ[R] (Fin 5 → R) where
  toFun x := ![x.c1, x.c2, x.c3, x.c4, x.c5]
  invFun v := ⟨v 0, v 1, v 2, v 3, v 4⟩
  left_inv x := by ext <;> rfl
  right_inv v := by ext i; fin_cases i <;> rfl
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl

/-- Standard `R`-module basis of `PateraWinternitzA519 R a b`. -/
@[expose] noncomputable def basis : Module.Basis (Fin 5) R (PateraWinternitzA519 R a b) :=
  Module.Basis.ofEquivFun (toFunLinearEquiv R a b)

instance : Module.Free R (PateraWinternitzA519 R a b) :=
  Module.Free.of_equiv (toFunLinearEquiv R a b).symm

instance : Module.Finite R (PateraWinternitzA519 R a b) :=
  Module.Finite.equiv (toFunLinearEquiv R a b).symm

instance [Nontrivial R] : Nontrivial (PateraWinternitzA519 R a b) :=
  (toFunLinearEquiv R a b).symm.injective.nontrivial

/-- `PateraWinternitzA519 R a b` has rank `5` over any commutative ring `R` with strong rank
condition. -/
theorem finrank_eq_five [StrongRankCondition R] :
    Module.finrank R (PateraWinternitzA519 R a b) = 5 := by
  rw [(toFunLinearEquiv R a b).finrank_eq, Module.finrank_fin_fun]

/-- Every element of `derivedSeries R (PateraWinternitzA519 R a b) 2` lies in `R • e1`. -/
theorem derivedSeries_two_le_span :
    (LieAlgebra.derivedSeries R (PateraWinternitzA519 R a b) 2).toSubmodule ≤
      Submodule.span R {e1 R a b} := by
  intro x hx
  have hx1 : ∀ y ∈ LieAlgebra.derivedSeries R (PateraWinternitzA519 R a b) 1, y.c5 = 0 :=
    forall_mem_derivedSeries_one (fun z : PateraWinternitzA519 R a b ↦ z.c5 = 0) rfl
      (fun _ _ hu hv ↦ by simp [hu, hv]) (fun _ _ hu ↦ by simp [hu]) (fun _ _ ↦ rfl)
  have hx2 : x.c2 = 0 ∧ x.c3 = 0 ∧ x.c4 = 0 ∧ x.c5 = 0 :=
    forall_mem_derivedSeries_two
      (fun z : PateraWinternitzA519 R a b ↦ z.c5 = 0)
      (fun z : PateraWinternitzA519 R a b ↦ z.c2 = 0 ∧ z.c3 = 0 ∧ z.c4 = 0 ∧ z.c5 = 0)
      hx1 ⟨rfl, rfl, rfl, rfl⟩
      (fun _ _ hu hv ↦ by
        simp [hu.1, hu.2.1, hu.2.2.1, hu.2.2.2, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2])
      (fun _ _ hu ↦ by simp [hu.1, hu.2.1, hu.2.2.1, hu.2.2.2])
      (fun _ _ hu hv ↦ by simp [hu, hv]) x hx
  have hx_eq : x = x.c1 • e1 R a b := by
    ext <;> simp [e1_def, smul_eq_mul, hx2.1, hx2.2.1, hx2.2.2.1, hx2.2.2.2]
  rw [hx_eq]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))

/-- The third derived ideal of `PateraWinternitzA519 R a b` vanishes. -/
theorem derivedSeries_three_eq_bot :
    LieAlgebra.derivedSeries R (PateraWinternitzA519 R a b) 3 = ⊥ :=
  derivedSeries_three_eq_bot_of_two_le_span (e1 R a b) (derivedSeries_two_le_span R a b)

/-- `PateraWinternitzA519 R a b` is solvable (of derived length at most `3`). -/
instance instIsSolvable : LieAlgebra.IsSolvable (PateraWinternitzA519 R a b) :=
  LieAlgebra.IsSolvable.mk (R := R) (derivedSeries_three_eq_bot R a b)

/-- Over a nontrivial commutative ring, `PateraWinternitzA519 R a b` is non-abelian. -/
theorem not_isLieAbelian [Nontrivial R] : ¬ IsLieAbelian (PateraWinternitzA519 R a b) := fun h ↦
  one_ne_zero (congrArg c1 ((lie_e2_e3 R a b).symm.trans (h.trivial (e2 R a b) (e3 R a b))))

/-- Over a nontrivial commutative ring, `PateraWinternitzA519 R a b` is not nilpotent because
`(ad (-e5))^n (e2) = e2`. -/
theorem not_isNilpotent [Nontrivial R] :
    ¬ LieRing.IsNilpotent (PateraWinternitzA519 R a b) :=
  not_isNilpotent_of_bracket_eq_self (R := R)
    (x := -(e5 R a b)) (y := e2 R a b) (by ext <;> simp [e2_def, e5_def])
    (fun h ↦ one_ne_zero (congrArg c2 h))

/-- In `PateraWinternitzA519 K a b` over any field `K`, `dim (g^((2))) ≤ 1`. -/
theorem finrank_derivedSeries_two_le_one (K : Type*) [Field K] (a b : K) :
    Module.finrank K (LieAlgebra.derivedSeries K (PateraWinternitzA519 K a b) 2) ≤ 1 :=
  finrank_derivedSeries_two_le_one_of_le_span (e1 K a b) (derivedSeries_two_le_span K a b)

end LieStructure

end PateraWinternitzA519

/-! ### 2. The 5-dimensional solvable Lie algebra `A₅.₂₃ᵇ` -/

/-- The 5-dimensional solvable Patera–Winternitz Lie algebra $A_{5,23}^b$ over a commutative ring
`R`: nilradical $\mathfrak{h}_3 \oplus R$ (`[e2, e3] = e1`) with scaling `[e1, e5] = 2 e1`,
`[e2, e5] = e2 + e3`, `[e3, e5] = e3`, `[e4, e5] = b e4`. -/
@[ext]
structure PateraWinternitzA523 (R : Type*) (b : R) where
  /-- Coordinate along `e1`. -/
  c1 : R
  /-- Coordinate along `e2`. -/
  c2 : R
  /-- Coordinate along `e3`. -/
  c3 : R
  /-- Coordinate along `e4`. -/
  c4 : R
  /-- Coordinate along `e5`. -/
  c5 : R

namespace PateraWinternitzA523

section ModuleStructure

/-- Componentwise scalar multiplication on `PateraWinternitzA523 R b`. -/
instance {S R : Type*} [SMul S R] {b : R} : SMul S (PateraWinternitzA523 R b) :=
  ⟨fun s x ↦ ⟨s • x.c1, s • x.c2, s • x.c3, s • x.c4, s • x.c5⟩⟩

@[simp, grind =] theorem smul_c1 {S R : Type*} [SMul S R] {b : R}
    (s : S) (x : PateraWinternitzA523 R b) : (s • x).c1 = s • x.c1 := rfl

@[simp, grind =] theorem smul_c2 {S R : Type*} [SMul S R] {b : R}
    (s : S) (x : PateraWinternitzA523 R b) : (s • x).c2 = s • x.c2 := rfl

@[simp, grind =] theorem smul_c3 {S R : Type*} [SMul S R] {b : R}
    (s : S) (x : PateraWinternitzA523 R b) : (s • x).c3 = s • x.c3 := rfl

@[simp, grind =] theorem smul_c4 {S R : Type*} [SMul S R] {b : R}
    (s : S) (x : PateraWinternitzA523 R b) : (s • x).c4 = s • x.c4 := rfl

@[simp, grind =] theorem smul_c5 {S R : Type*} [SMul S R] {b : R}
    (s : S) (x : PateraWinternitzA523 R b) : (s • x).c5 = s • x.c5 := rfl

variable {R : Type*} [AddCommGroup R] {b : R}

/-- Zero element of `PateraWinternitzA523 R b`. -/
instance : Zero (PateraWinternitzA523 R b) := ⟨⟨0, 0, 0, 0, 0⟩⟩

/-- Componentwise addition on `PateraWinternitzA523 R b`. -/
instance : Add (PateraWinternitzA523 R b) :=
  ⟨fun x y ↦ ⟨x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3, x.c4 + y.c4, x.c5 + y.c5⟩⟩

/-- Componentwise negation on `PateraWinternitzA523 R b`. -/
instance : Neg (PateraWinternitzA523 R b) :=
  ⟨fun x ↦ ⟨-x.c1, -x.c2, -x.c3, -x.c4, -x.c5⟩⟩

/-- Componentwise subtraction on `PateraWinternitzA523 R b`. -/
instance : Sub (PateraWinternitzA523 R b) :=
  ⟨fun x y ↦ ⟨x.c1 - y.c1, x.c2 - y.c2, x.c3 - y.c3, x.c4 - y.c4, x.c5 - y.c5⟩⟩

@[simp, grind =] theorem zero_c1 : (0 : PateraWinternitzA523 R b).c1 = 0 := rfl

@[simp, grind =] theorem zero_c2 : (0 : PateraWinternitzA523 R b).c2 = 0 := rfl

@[simp, grind =] theorem zero_c3 : (0 : PateraWinternitzA523 R b).c3 = 0 := rfl

@[simp, grind =] theorem zero_c4 : (0 : PateraWinternitzA523 R b).c4 = 0 := rfl

@[simp, grind =] theorem zero_c5 : (0 : PateraWinternitzA523 R b).c5 = 0 := rfl

@[simp, grind =] theorem add_c1 (x y : PateraWinternitzA523 R b) :
    (x + y).c1 = x.c1 + y.c1 := rfl

@[simp, grind =] theorem add_c2 (x y : PateraWinternitzA523 R b) :
    (x + y).c2 = x.c2 + y.c2 := rfl

@[simp, grind =] theorem add_c3 (x y : PateraWinternitzA523 R b) :
    (x + y).c3 = x.c3 + y.c3 := rfl

@[simp, grind =] theorem add_c4 (x y : PateraWinternitzA523 R b) :
    (x + y).c4 = x.c4 + y.c4 := rfl

@[simp, grind =] theorem add_c5 (x y : PateraWinternitzA523 R b) :
    (x + y).c5 = x.c5 + y.c5 := rfl

@[simp, grind =] theorem neg_c1 (x : PateraWinternitzA523 R b) : (-x).c1 = -x.c1 := rfl

@[simp, grind =] theorem neg_c2 (x : PateraWinternitzA523 R b) : (-x).c2 = -x.c2 := rfl

@[simp, grind =] theorem neg_c3 (x : PateraWinternitzA523 R b) : (-x).c3 = -x.c3 := rfl

@[simp, grind =] theorem neg_c4 (x : PateraWinternitzA523 R b) : (-x).c4 = -x.c4 := rfl

@[simp, grind =] theorem neg_c5 (x : PateraWinternitzA523 R b) : (-x).c5 = -x.c5 := rfl

@[simp, grind =] theorem sub_c1 (x y : PateraWinternitzA523 R b) :
    (x - y).c1 = x.c1 - y.c1 := rfl

@[simp, grind =] theorem sub_c2 (x y : PateraWinternitzA523 R b) :
    (x - y).c2 = x.c2 - y.c2 := rfl

@[simp, grind =] theorem sub_c3 (x y : PateraWinternitzA523 R b) :
    (x - y).c3 = x.c3 - y.c3 := rfl

@[simp, grind =] theorem sub_c4 (x y : PateraWinternitzA523 R b) :
    (x - y).c4 = x.c4 - y.c4 := rfl

@[simp, grind =] theorem sub_c5 (x y : PateraWinternitzA523 R b) :
    (x - y).c5 = x.c5 - y.c5 := rfl

/-- Componentwise additive commutative group structure on `PateraWinternitzA523 R b`. -/
instance : AddCommGroup (PateraWinternitzA523 R b) where
  add_assoc x y z := by ext <;> simp [add_assoc]
  zero_add x := by ext <;> simp
  add_zero x := by ext <;> simp
  nsmul := (· • ·)
  nsmul_zero x := by ext <;> simp
  nsmul_succ n x := by ext <;> simp [succ_nsmul]
  neg_add_cancel x := by ext <;> simp
  add_comm x y := by ext <;> simp [add_comm]
  sub_eq_add_neg x y := by ext <;> simp [sub_eq_add_neg]
  zsmul := (· • ·)
  zsmul_zero' x := by ext <;> simp
  zsmul_succ' n x := by ext <;> exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n x := by ext <;> exact SubNegMonoid.zsmul_neg' n _

/-- Componentwise `S`-module structure on `PateraWinternitzA523 R b`. -/
instance {S : Type*} [Semiring S] [Module S R] :
    Module S (PateraWinternitzA523 R b) where
  one_smul x := by ext <;> simp
  mul_smul r s x := by ext <;> simp [mul_smul]
  smul_zero r := by ext <;> simp
  smul_add r x y := by ext <;> simp [smul_add]
  add_smul r s x := by ext <;> simp [add_smul]
  zero_smul x := by ext <;> simp

end ModuleStructure

section LieStructure

variable {R : Type*} [CommRing R] {b : R}

/-- The Lie bracket on `PateraWinternitzA523 R b`. -/
instance : Bracket (PateraWinternitzA523 R b) (PateraWinternitzA523 R b) where
  bracket x y :=
    { c1 := (x.c2 * y.c3 - y.c2 * x.c3) + 2 * (x.c1 * y.c5 - y.c1 * x.c5)
      c2 := x.c2 * y.c5 - y.c2 * x.c5
      c3 := (x.c2 * y.c5 - y.c2 * x.c5) + (x.c3 * y.c5 - y.c3 * x.c5)
      c4 := b * (x.c4 * y.c5 - y.c4 * x.c5)
      c5 := 0 }

@[simp, grind =] theorem lie_c1 (x y : PateraWinternitzA523 R b) :
    ⁅x, y⁆.c1 = (x.c2 * y.c3 - y.c2 * x.c3) + 2 * (x.c1 * y.c5 - y.c1 * x.c5) := rfl

@[simp, grind =] theorem lie_c2 (x y : PateraWinternitzA523 R b) :
    ⁅x, y⁆.c2 = x.c2 * y.c5 - y.c2 * x.c5 := rfl

@[simp, grind =] theorem lie_c3 (x y : PateraWinternitzA523 R b) :
    ⁅x, y⁆.c3 = (x.c2 * y.c5 - y.c2 * x.c5) + (x.c3 * y.c5 - y.c3 * x.c5) := rfl

@[simp, grind =] theorem lie_c4 (x y : PateraWinternitzA523 R b) :
    ⁅x, y⁆.c4 = b * (x.c4 * y.c5 - y.c4 * x.c5) := rfl

@[simp, grind =] theorem lie_c5 (x y : PateraWinternitzA523 R b) : ⁅x, y⁆.c5 = 0 := rfl

/-- Lie ring structure on `PateraWinternitzA523 R b`. -/
instance : LieRing (PateraWinternitzA523 R b) where
  add_lie x y z := by ext <;> simp <;> ring
  lie_add x y z := by ext <;> simp <;> ring
  lie_self x := by ext <;> simp
  leibniz_lie x y z := by ext <;> simp <;> ring

/-- `R`-Lie algebra structure on `PateraWinternitzA523 R b`. -/
instance : LieAlgebra R (PateraWinternitzA523 R b) where
  lie_smul r x y := by ext <;> simp <;> ring

variable (R b)

/-- First standard basis vector `e1` of `PateraWinternitzA523 R b`. -/
@[expose] def e1 : PateraWinternitzA523 R b := ⟨1, 0, 0, 0, 0⟩

/-- Second standard basis vector `e2` of `PateraWinternitzA523 R b`. -/
@[expose] def e2 : PateraWinternitzA523 R b := ⟨0, 1, 0, 0, 0⟩

/-- Third standard basis vector `e3` of `PateraWinternitzA523 R b`. -/
@[expose] def e3 : PateraWinternitzA523 R b := ⟨0, 0, 1, 0, 0⟩

/-- Fourth standard basis vector `e4` of `PateraWinternitzA523 R b`. -/
@[expose] def e4 : PateraWinternitzA523 R b := ⟨0, 0, 0, 1, 0⟩

/-- Fifth standard basis vector `e5` of `PateraWinternitzA523 R b`. -/
@[expose] def e5 : PateraWinternitzA523 R b := ⟨0, 0, 0, 0, 1⟩

/-- Definitional expansion of `e1` in `PateraWinternitzA523 R b`. -/
theorem e1_def : e1 R b = ⟨1, 0, 0, 0, 0⟩ := rfl

/-- Definitional expansion of `e2` in `PateraWinternitzA523 R b`. -/
theorem e2_def : e2 R b = ⟨0, 1, 0, 0, 0⟩ := rfl

/-- Definitional expansion of `e3` in `PateraWinternitzA523 R b`. -/
theorem e3_def : e3 R b = ⟨0, 0, 1, 0, 0⟩ := rfl

/-- Definitional expansion of `e4` in `PateraWinternitzA523 R b`. -/
theorem e4_def : e4 R b = ⟨0, 0, 0, 1, 0⟩ := rfl

/-- Definitional expansion of `e5` in `PateraWinternitzA523 R b`. -/
theorem e5_def : e5 R b = ⟨0, 0, 0, 0, 1⟩ := rfl

/-- In `PateraWinternitzA523 R b`, `⁅e2, e3⁆ = e1`. -/
theorem lie_e2_e3 : ⁅e2 R b, e3 R b⁆ = e1 R b := by
  ext <;> simp [e1_def, e2_def, e3_def]

/-- In `PateraWinternitzA523 R b`, `⁅e1, e5⁆ = (2 : R) • e1`. -/
theorem lie_e1_e5 : ⁅e1 R b, e5 R b⁆ = (2 : R) • e1 R b := by
  ext <;> simp [e1_def, e5_def, two_smul, one_add_one_eq_two]

/-- In `PateraWinternitzA523 R b`, `⁅e2, e5⁆ = e2 + e3`. -/
theorem lie_e2_e5 : ⁅e2 R b, e5 R b⁆ = e2 R b + e3 R b := by
  ext <;> simp [e2_def, e3_def, e5_def]

/-- In `PateraWinternitzA523 R b`, `⁅e3, e5⁆ = e3`. -/
theorem lie_e3_e5 : ⁅e3 R b, e5 R b⁆ = e3 R b := by
  ext <;> simp [e3_def, e5_def]

/-- In `PateraWinternitzA523 R b`, `⁅e4, e5⁆ = b • e4`. -/
theorem lie_e4_e5 : ⁅e4 R b, e5 R b⁆ = b • e4 R b := by
  ext <;> simp [e4_def, e5_def, smul_eq_mul]

/-- Coordinate `R`-linear isomorphism `PateraWinternitzA523 R b ≃ₗ[R] (Fin 5 → R)`. -/
@[expose] def toFunLinearEquiv : PateraWinternitzA523 R b ≃ₗ[R] (Fin 5 → R) where
  toFun x := ![x.c1, x.c2, x.c3, x.c4, x.c5]
  invFun v := ⟨v 0, v 1, v 2, v 3, v 4⟩
  left_inv x := by ext <;> rfl
  right_inv v := by ext i; fin_cases i <;> rfl
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl

/-- Standard `R`-module basis of `PateraWinternitzA523 R b`. -/
@[expose] noncomputable def basis : Module.Basis (Fin 5) R (PateraWinternitzA523 R b) :=
  Module.Basis.ofEquivFun (toFunLinearEquiv R b)

instance : Module.Free R (PateraWinternitzA523 R b) :=
  Module.Free.of_equiv (toFunLinearEquiv R b).symm

instance : Module.Finite R (PateraWinternitzA523 R b) :=
  Module.Finite.equiv (toFunLinearEquiv R b).symm

instance [Nontrivial R] : Nontrivial (PateraWinternitzA523 R b) :=
  (toFunLinearEquiv R b).symm.injective.nontrivial

/-- `PateraWinternitzA523 R b` has rank `5` over any commutative ring `R` with strong rank
condition. -/
theorem finrank_eq_five [StrongRankCondition R] :
    Module.finrank R (PateraWinternitzA523 R b) = 5 := by
  rw [(toFunLinearEquiv R b).finrank_eq, Module.finrank_fin_fun]

/-- Every element of `derivedSeries R (PateraWinternitzA523 R b) 2` lies in `R • e1`. -/
theorem derivedSeries_two_le_span :
    (LieAlgebra.derivedSeries R (PateraWinternitzA523 R b) 2).toSubmodule ≤
      Submodule.span R {e1 R b} := by
  intro x hx
  have hx1 : ∀ y ∈ LieAlgebra.derivedSeries R (PateraWinternitzA523 R b) 1, y.c5 = 0 :=
    forall_mem_derivedSeries_one (fun z : PateraWinternitzA523 R b ↦ z.c5 = 0) rfl
      (fun _ _ hu hv ↦ by simp [hu, hv]) (fun _ _ hu ↦ by simp [hu]) (fun _ _ ↦ rfl)
  have hx2 : x.c2 = 0 ∧ x.c3 = 0 ∧ x.c4 = 0 ∧ x.c5 = 0 :=
    forall_mem_derivedSeries_two
      (fun z : PateraWinternitzA523 R b ↦ z.c5 = 0)
      (fun z : PateraWinternitzA523 R b ↦ z.c2 = 0 ∧ z.c3 = 0 ∧ z.c4 = 0 ∧ z.c5 = 0)
      hx1 ⟨rfl, rfl, rfl, rfl⟩
      (fun _ _ hu hv ↦ by
        simp [hu.1, hu.2.1, hu.2.2.1, hu.2.2.2, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2])
      (fun _ _ hu ↦ by simp [hu.1, hu.2.1, hu.2.2.1, hu.2.2.2])
      (fun _ _ hu hv ↦ by simp [hu, hv]) x hx
  have hx_eq : x = x.c1 • e1 R b := by
    ext <;> simp [e1_def, smul_eq_mul, hx2.1, hx2.2.1, hx2.2.2.1, hx2.2.2.2]
  rw [hx_eq]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))

/-- The third derived ideal of `PateraWinternitzA523 R b` vanishes. -/
theorem derivedSeries_three_eq_bot :
    LieAlgebra.derivedSeries R (PateraWinternitzA523 R b) 3 = ⊥ :=
  derivedSeries_three_eq_bot_of_two_le_span (e1 R b) (derivedSeries_two_le_span R b)

/-- `PateraWinternitzA523 R b` is solvable (of derived length at most `3`). -/
instance instIsSolvable : LieAlgebra.IsSolvable (PateraWinternitzA523 R b) :=
  LieAlgebra.IsSolvable.mk (R := R) (derivedSeries_three_eq_bot R b)

/-- Over a nontrivial commutative ring, `PateraWinternitzA523 R b` is non-abelian. -/
theorem not_isLieAbelian [Nontrivial R] : ¬ IsLieAbelian (PateraWinternitzA523 R b) := fun h ↦
  one_ne_zero (congrArg c1 ((lie_e2_e3 R b).symm.trans (h.trivial (e2 R b) (e3 R b))))

/-- Over a nontrivial commutative ring, `PateraWinternitzA523 R b` is not nilpotent because
`(ad (-e5))^n (e3) = e3`. -/
theorem not_isNilpotent [Nontrivial R] :
    ¬ LieRing.IsNilpotent (PateraWinternitzA523 R b) :=
  not_isNilpotent_of_bracket_eq_self (R := R)
    (x := -(e5 R b)) (y := e3 R b) (by ext <;> simp [e3_def, e5_def])
    (fun h ↦ one_ne_zero (congrArg c3 h))

/-- In `PateraWinternitzA523 K b` over any field `K`, `dim (g^((2))) ≤ 1`. -/
theorem finrank_derivedSeries_two_le_one (K : Type*) [Field K] (b : K) :
    Module.finrank K (LieAlgebra.derivedSeries K (PateraWinternitzA523 K b) 2) ≤ 1 :=
  finrank_derivedSeries_two_le_one_of_le_span (e1 K b) (derivedSeries_two_le_span K b)

end LieStructure

end PateraWinternitzA523

section Examples

example : Module.Free ℤ (PateraWinternitzA519 ℤ 2 3) := inferInstance

example : Module.Finite ℤ (PateraWinternitzA519 ℤ 2 3) := inferInstance

example : Module.finrank ℤ (PateraWinternitzA519 ℤ 2 3) = 5 :=
  PateraWinternitzA519.finrank_eq_five ℤ 2 3

example : (LieAlgebra.derivedSeries ℤ (PateraWinternitzA519 ℤ 2 3) 2).toSubmodule ≤
    Submodule.span ℤ {PateraWinternitzA519.e1 ℤ 2 3} :=
  PateraWinternitzA519.derivedSeries_two_le_span ℤ 2 3

example : LieAlgebra.derivedSeries ℤ (PateraWinternitzA519 ℤ 2 3) 3 = ⊥ :=
  PateraWinternitzA519.derivedSeries_three_eq_bot ℤ 2 3

example : LieAlgebra.IsSolvable (PateraWinternitzA519 ℤ 2 3) := inferInstance

example : ¬ IsLieAbelian (PateraWinternitzA519 ℤ 2 3) := PateraWinternitzA519.not_isLieAbelian ℤ 2 3

example : ¬ LieRing.IsNilpotent (PateraWinternitzA519 ℤ 2 3) :=
  PateraWinternitzA519.not_isNilpotent ℤ 2 3

example : ¬ LieRing.IsNilpotent (PateraWinternitzA519 ℚ 2 3) :=
  PateraWinternitzA519.not_isNilpotent ℚ 2 3

example : Module.finrank ℚ (PateraWinternitzA519 ℚ 2 3) = 5 :=
  PateraWinternitzA519.finrank_eq_five ℚ 2 3

example : Module.finrank ℚ (LieAlgebra.derivedSeries ℚ (PateraWinternitzA519 ℚ 2 3) 2) ≤ 1 :=
  PateraWinternitzA519.finrank_derivedSeries_two_le_one ℚ 2 3

example (n : ℕ) (x : PateraWinternitzA519 ℤ 2 3) : (n • x).c1 = n • x.c1 := by simp

example (k : ℤ) (x : PateraWinternitzA519 ℤ 2 3) : (k • x).c1 = k • x.c1 := by simp

example (k : ℤ) (x : PateraWinternitzA519 ℤ 2 3) :
    (PateraWinternitzA519.toFunLinearEquiv ℤ 2 3) (k • x) =
      k • (PateraWinternitzA519.toFunLinearEquiv ℤ 2 3 x) := map_smul _ _ _

example (x : PateraWinternitzA519 ℤ 2 3) :
    (PateraWinternitzA519.basis ℤ 2 3).repr x 0 = x.c1 := by
  simp [PateraWinternitzA519.basis, PateraWinternitzA519.toFunLinearEquiv]

example : Module.Free ℤ (PateraWinternitzA523 ℤ 3) := inferInstance

example : Module.Finite ℤ (PateraWinternitzA523 ℤ 3) := inferInstance

example : Module.finrank ℤ (PateraWinternitzA523 ℤ 3) = 5 :=
  PateraWinternitzA523.finrank_eq_five ℤ 3

example : (LieAlgebra.derivedSeries ℤ (PateraWinternitzA523 ℤ 3) 2).toSubmodule ≤
    Submodule.span ℤ {PateraWinternitzA523.e1 ℤ 3} :=
  PateraWinternitzA523.derivedSeries_two_le_span ℤ 3

example : LieAlgebra.derivedSeries ℤ (PateraWinternitzA523 ℤ 3) 3 = ⊥ :=
  PateraWinternitzA523.derivedSeries_three_eq_bot ℤ 3

example : LieAlgebra.IsSolvable (PateraWinternitzA523 ℤ 3) := inferInstance

example : ¬ IsLieAbelian (PateraWinternitzA523 ℤ 3) := PateraWinternitzA523.not_isLieAbelian ℤ 3

example : ¬ LieRing.IsNilpotent (PateraWinternitzA523 ℤ 3) :=
  PateraWinternitzA523.not_isNilpotent ℤ 3

example : ¬ LieRing.IsNilpotent (PateraWinternitzA523 ℚ 3) :=
  PateraWinternitzA523.not_isNilpotent ℚ 3

example : Module.finrank ℚ (PateraWinternitzA523 ℚ 3) = 5 :=
  PateraWinternitzA523.finrank_eq_five ℚ 3

example : Module.finrank ℚ (LieAlgebra.derivedSeries ℚ (PateraWinternitzA523 ℚ 3) 2) ≤ 1 :=
  PateraWinternitzA523.finrank_derivedSeries_two_le_one ℚ 3

example (n : ℕ) (x : PateraWinternitzA523 ℤ 3) : (n • x).c1 = n • x.c1 := by simp

example (k : ℤ) (x : PateraWinternitzA523 ℤ 3) : (k • x).c1 = k • x.c1 := by simp

example (k : ℤ) (x : PateraWinternitzA523 ℤ 3) :
    (PateraWinternitzA523.toFunLinearEquiv ℤ 3) (k • x) =
      k • (PateraWinternitzA523.toFunLinearEquiv ℤ 3 x) := map_smul _ _ _

example (x : PateraWinternitzA523 ℤ 3) :
    (PateraWinternitzA523.basis ℤ 3).repr x 0 = x.c1 := by
  simp [PateraWinternitzA523.basis, PateraWinternitzA523.toFunLinearEquiv]

end Examples

end LieAlgebra

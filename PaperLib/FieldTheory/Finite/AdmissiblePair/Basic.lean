/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Admissible Pairs and Arithmetic-Geometric Mean Iteration over Finite Fields

This module develops the foundational theory of admissible pairs and the arithmetic-geometric
mean (AGM) iteration over fields in which `-1` is not a square (in particular, finite fields of
cardinality `q ≡ 3 (mod 4)`):

1. **Field lemmas when `-1` is not a square**:
   characteristic `≠ 2` (`PaperLib.FiniteField.two_ne_zero_of_not_isSquare_neg_one`,
   `PaperLib.FiniteField.not_isSquare_neg_one_of_card_mod_four`,
   `PaperLib.FiniteField.two_ne_zero_of_card_mod_four`) and the opposite-squareness dichotomy
   between `x` and `-x` for nonzero `x` (`PaperLib.FiniteField.not_isSquare_neg_of_isSquare`,
   `PaperLib.FiniteField.isSquare_neg_iff_not_isSquare_of_not_isSquare`).
2. **Admissible pairs**:
   pairs `(a, b) ∈ (Fˣ)²` with `a ≠ ±b` and `a * b` a square in `F`
   (`PaperLib.FiniteField.AdmissiblePair`), equipped with product embedding `toProd`, coordinate
   involution `swap`, multiplicative scaling `scale` by `Fˣ`, associated Legendre parameter
   `legendreParam` (`λ = b² / a² ∈ Fˣ² \ {1}`), and the set of square Legendre parameters
   `PaperLib.FiniteField.squareParams`.
3. **Finite-field AGM iteration and swarm graph**:
   existence and uniqueness of the sign choice `b'` for the geometric mean `√(a * b)` such that
   `((a + b) / 2) * b'` is a square (`PaperLib.FiniteField.existsUnique_agm_geom`), the AGM step
   `PaperLib.FiniteField.agmStep` with equivariance under scaling and invariance under swapping,
   the undirected loopless AGM graph `PaperLib.FiniteField.agmGraph`, and its connected components
   `PaperLib.FiniteField.Jellyfish` (following the jellyfish swarm terminology of Griffin, Ono,
   Saikia, and Tsai and of Ono, Saad, and Saikia) with positive vertex cardinality
   `PaperLib.FiniteField.jellyfishSize`.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.FiniteField.AdmissiblePair`, `PaperLib.FiniteField.AdmissiblePair.toProd`,
  `PaperLib.FiniteField.AdmissiblePair.swap`, `PaperLib.FiniteField.AdmissiblePair.scale`,
  `PaperLib.FiniteField.AdmissiblePair.legendreParam`, `PaperLib.FiniteField.squareParams`:
  admissible pairs, symmetries, and square Legendre parameters.
* `PaperLib.FiniteField.agmStep`, `PaperLib.FiniteField.agmGraph`,
  `PaperLib.FiniteField.Jellyfish`, `PaperLib.FiniteField.jellyfishSize`:
  the finite-field AGM step, the AGM swarm graph, its connected components, and their sizes.

## Main results

* `PaperLib.FiniteField.two_ne_zero_of_not_isSquare_neg_one`,
  `PaperLib.FiniteField.not_isSquare_neg_one_of_card_mod_four`,
  `PaperLib.FiniteField.two_ne_zero_of_card_mod_four`,
  `PaperLib.FiniteField.not_isSquare_neg_of_isSquare`,
  `PaperLib.FiniteField.isSquare_neg_iff_not_isSquare_of_not_isSquare`: basic characteristic and
  squareness lemmas when `-1` is not a square.
* `PaperLib.FiniteField.AdmissiblePair.toProd_injective`,
  `PaperLib.FiniteField.AdmissiblePair.swap_swap`,
  `PaperLib.FiniteField.AdmissiblePair.swap_ne_self`,
  `PaperLib.FiniteField.AdmissiblePair.scale_one`,
  `PaperLib.FiniteField.AdmissiblePair.scale_mul`,
  `PaperLib.FiniteField.AdmissiblePair.scale_swap`,
  `PaperLib.FiniteField.AdmissiblePair.legendreParam_scale`,
  `PaperLib.FiniteField.AdmissiblePair.legendreParam_swap`,
  `PaperLib.FiniteField.AdmissiblePair.legendreParam_mem_squareParams`: structural properties of
  admissible pairs and Legendre parameters.
* `PaperLib.FiniteField.existsUnique_agm_geom`, `PaperLib.FiniteField.agmStep_a`,
  `PaperLib.FiniteField.agmStep_b_sq`, `PaperLib.FiniteField.agmStep_eq_iff`,
  `PaperLib.FiniteField.agmStep_ne_self`, `PaperLib.FiniteField.agmStep_swap`,
  `PaperLib.FiniteField.agmStep_scale`, `PaperLib.FiniteField.agmGraph_adj`,
  `PaperLib.FiniteField.jellyfishSize_pos`: characterization, invariance, equivariance, and
  graph positivity of the finite-field AGM step.

## References

* [K. Ireland and M. Rosen, *A classical introduction to modern number theory*][IrelandRosen1990]
  (1990), Graduate Texts in Mathematics 84, Ch. 5 & Ch. 7, doi:10.1007/978-1-4757-2103-4, ISBN
  0-387-97329-X.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Graduate Texts in Mathematics, Ch. V--VI,
  doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.
* [R. Diestel, *Graph Theory*][diestel2025] (2025), Graduate Texts in Mathematics 173, Ch. 1 (The
  Basics), doi:10.1007/978-3-662-70107-2.
* M. Griffin, K. Ono, N. Saikia, and W.-L. Tsai, *AGM and jellyfish swarms of elliptic curves*,
  Amer. Math. Monthly 130 (2023), no. 4, 355--369.
* K. Ono, H. Saad, and N. Saikia, *Distribution of values of Gaussian hypergeometric functions*,
  Pure Appl. Math. Q. 19 (2023), no. 1, 371--407.

## Tags

finite field, admissible pair, arithmetic-geometric mean, quadratic residue, legendre parameter
-/

public section

namespace PaperLib.FiniteField

/-! ### 1. Basic field lemmas when `-1` is not a square -/

section FieldSquareness

/-- In any field where `-1` is not a square, `2 ≠ 0`. -/
theorem two_ne_zero_of_not_isSquare_neg_one {F : Type*} [Field F] (hnsq : ¬ IsSquare (-1 : F)) :
    (2 : F) ≠ 0 := by
  intro h2
  apply hnsq
  refine ⟨1, ?_⟩
  have h11 : (1 : F) + 1 = 0 := by rwa [← two_mul, mul_one]
  have h : (-1 : F) = 1 := (eq_neg_of_add_eq_zero_left h11).symm
  rw [h, mul_one]

/-- In a finite field of cardinality `q ≡ 3 (mod 4)`, `-1` is not a square. -/
theorem not_isSquare_neg_one_of_card_mod_four {F : Type*} [Field F] [Finite F]
    (hq : Nat.card F % 4 = 3) : ¬ IsSquare (-1 : F) := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card] at hq
  rw [_root_.FiniteField.isSquare_neg_one_iff]
  omega

/-- In a finite field of cardinality `q ≡ 3 (mod 4)`, `2 ≠ 0`. -/
theorem two_ne_zero_of_card_mod_four {F : Type*} [Field F] [Finite F]
    (hq : Nat.card F % 4 = 3) : (2 : F) ≠ 0 :=
  two_ne_zero_of_not_isSquare_neg_one (not_isSquare_neg_one_of_card_mod_four hq)

/-- If `-1` is not a square in `F`, then for any nonzero `x : F`, `x` and `-x` cannot both be
squares. -/
theorem not_isSquare_neg_of_isSquare {F : Type*} [Field F] (hnsq : ¬ IsSquare (-1 : F))
    {x : F} (hx0 : x ≠ 0) (hx : IsSquare x) : ¬ IsSquare (-x) := by
  rintro ⟨r, hr⟩
  rcases hx with ⟨s, hs⟩
  have hs0 : s ≠ 0 := fun h0 ↦ hx0 (by rw [hs, h0, mul_zero])
  apply hnsq
  refine ⟨r / s, ?_⟩
  have h1 : r * r = -(s * s) := by rw [← hr, ← hs]
  field_simp [hs0]
  rw [sq, sq]
  exact h1.symm

/-- If `-1` is not a square in a finite field `F`, then for any nonzero `x : F`, exactly one of
`x` and `-x` is a square. -/
theorem isSquare_neg_iff_not_isSquare_of_not_isSquare {F : Type*} [Field F] [Finite F]
    (hnsq : ¬ IsSquare (-1 : F)) {x : F} (hx0 : x ≠ 0) :
    IsSquare (-x) ↔ ¬ IsSquare x := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  refine ⟨fun hneg hpos ↦ not_isSquare_neg_of_isSquare hnsq hx0 hpos hneg, fun hnot ↦ ?_⟩
  have hq1 : quadraticChar F (-1) = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr hnsq
  have hqx : quadraticChar F x = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr hnot
  have hqneg : quadraticChar F (-x) = 1 := by
    rw [show (-x : F) = (-1) * x by ring, map_mul, hq1, hqx]
    norm_num
  exact (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr hx0)).mp hqneg

end FieldSquareness

/-! ### 2. Admissible pairs and square Legendre parameters -/

/-- An admissible pair `(a, b)` over `F`: nonzero elements `a, b ∈ F` with `a ≠ ±b` and `a * b` a
square in `F`. -/
@[ext]
structure AdmissiblePair (F : Type*) [Field F] where
  /-- First coordinate `a ∈ Fˣ`. -/
  a : F
  /-- Second coordinate `b ∈ Fˣ`. -/
  b : F
  /-- `a` is nonzero. -/
  ha : a ≠ 0
  /-- `b` is nonzero. -/
  hb : b ≠ 0
  /-- `a ≠ b`. -/
  hne : a ≠ b
  /-- `a ≠ -b`. -/
  hne_neg : a ≠ -b
  /-- `a * b` is a square in `F`. -/
  hsq : IsSquare (a * b)

namespace AdmissiblePair

section Basic

variable {F : Type*} [Field F]

/-- The underlying ordered pair `(v.a, v.b) ∈ F × F`. -/
def toProd (v : AdmissiblePair F) : F × F := (v.a, v.b)

/-- First coordinate of `AdmissiblePair.toProd`. -/
@[simp]
theorem toProd_fst (v : AdmissiblePair F) : v.toProd.1 = v.a := by rfl

/-- Second coordinate of `AdmissiblePair.toProd`. -/
@[simp]
theorem toProd_snd (v : AdmissiblePair F) : v.toProd.2 = v.b := by rfl

/-- The embedding `AdmissiblePair.toProd` into `F × F` is injective. -/
theorem toProd_injective : Function.Injective (toProd (F := F)) := by
  intro u v h
  ext
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

/-- Over a finite field `F`, `AdmissiblePair F` is finite. -/
instance instFinite [Finite F] : Finite (AdmissiblePair F) :=
  Finite.of_injective toProd toProd_injective

/-- Decidable equality on `AdmissiblePair F` induced by decidable equality on `F`. -/
instance instDecidableEq [DecidableEq F] : DecidableEq (AdmissiblePair F) :=
  Function.Injective.decidableEq toProd_injective

/-- Swap the two coordinates `(a, b) ↦ (b, a)` of an admissible pair. -/
def swap (v : AdmissiblePair F) : AdmissiblePair F where
  a := v.b
  b := v.a
  ha := v.hb
  hb := v.ha
  hne := v.hne.symm
  hne_neg := fun h ↦ v.hne_neg (neg_eq_iff_eq_neg.mp h.symm)
  hsq := by rw [mul_comm]; exact v.hsq

/-- First coordinate of `AdmissiblePair.swap`. -/
@[simp]
theorem swap_a (v : AdmissiblePair F) : v.swap.a = v.b := by rfl

/-- Second coordinate of `AdmissiblePair.swap`. -/
@[simp]
theorem swap_b (v : AdmissiblePair F) : v.swap.b = v.a := by rfl

/-- Coordinate swap is an involution on `AdmissiblePair F`. -/
@[simp]
theorem swap_swap (v : AdmissiblePair F) : v.swap.swap = v := by
  ext <;> rfl

/-- Coordinate swap has no fixed points on `AdmissiblePair F`. -/
theorem swap_ne_self (v : AdmissiblePair F) : v.swap ≠ v :=
  fun h ↦ v.hne (congrArg AdmissiblePair.a h).symm

/-- Scaling an admissible pair `(a, b)` by `k ∈ Fˣ` produces `(k * a, k * b)`. -/
def scale (k : Fˣ) (v : AdmissiblePair F) : AdmissiblePair F where
  a := (k : F) * v.a
  b := (k : F) * v.b
  ha := mul_ne_zero k.ne_zero v.ha
  hb := mul_ne_zero k.ne_zero v.hb
  hne := fun h ↦ v.hne (mul_left_cancel₀ k.ne_zero h)
  hne_neg := fun h ↦ v.hne_neg (mul_left_cancel₀ k.ne_zero (by linear_combination h))
  hsq := by
    rcases v.hsq with ⟨r, hr⟩
    refine ⟨(k : F) * r, ?_⟩
    linear_combination (k : F) ^ 2 * hr

/-- First coordinate of `AdmissiblePair.scale`. -/
@[simp]
theorem scale_a (k : Fˣ) (v : AdmissiblePair F) : (v.scale k).a = (k : F) * v.a := by rfl

/-- Second coordinate of `AdmissiblePair.scale`. -/
@[simp]
theorem scale_b (k : Fˣ) (v : AdmissiblePair F) : (v.scale k).b = (k : F) * v.b := by rfl

/-- Scaling an admissible pair by `1 : Fˣ` is the identity. -/
@[simp]
theorem scale_one (v : AdmissiblePair F) : v.scale 1 = v := by
  ext <;> simp

/-- Diagonal scaling defines a left action of `Fˣ` on `AdmissiblePair F`. -/
@[simp]
theorem scale_mul (k₁ k₂ : Fˣ) (v : AdmissiblePair F) :
    v.scale (k₁ * k₂) = (v.scale k₂).scale k₁ := by
  ext <;> simp [mul_assoc]

/-- Diagonal scaling commutes with coordinate swap on `AdmissiblePair F`. -/
theorem scale_swap (k : Fˣ) (v : AdmissiblePair F) : (v.scale k).swap = v.swap.scale k := by
  ext <;> simp

/-- The Legendre parameter `λ = b² / a²` associated to an admissible pair `(a, b)`. -/
def legendreParam (v : AdmissiblePair F) : F := v.b ^ 2 / v.a ^ 2

/-- Definitional expansion of `AdmissiblePair.legendreParam`. -/
theorem legendreParam_def (v : AdmissiblePair F) :
    v.legendreParam = v.b ^ 2 / v.a ^ 2 := by rfl

/-- Diagonal scaling by `k ∈ Fˣ` preserves the Legendre parameter. -/
@[simp]
theorem legendreParam_scale (k : Fˣ) (v : AdmissiblePair F) :
    (v.scale k).legendreParam = v.legendreParam := by
  simp only [legendreParam, scale_a, scale_b, mul_pow]
  field_simp [k.ne_zero, v.ha]

/-- Swapping coordinates inverts the Legendre parameter. -/
@[simp]
theorem legendreParam_swap (v : AdmissiblePair F) :
    v.swap.legendreParam = v.legendreParam⁻¹ := by
  rw [legendreParam, swap_a, swap_b, legendreParam, inv_div]

/-- The Legendre parameter of an admissible pair is a square in `F`. -/
theorem legendreParam_isSquare (v : AdmissiblePair F) : IsSquare v.legendreParam :=
  ⟨v.b / v.a, by rw [legendreParam]; field_simp [v.ha]⟩

/-- The Legendre parameter of an admissible pair is nonzero. -/
theorem legendreParam_ne_zero (v : AdmissiblePair F) : v.legendreParam ≠ 0 :=
  div_ne_zero (pow_ne_zero 2 v.hb) (pow_ne_zero 2 v.ha)

/-- The Legendre parameter of an admissible pair is not equal to `1`. -/
theorem legendreParam_ne_one (v : AdmissiblePair F) : v.legendreParam ≠ 1 := by
  intro h
  have hsq : v.b ^ 2 = v.a ^ 2 := (div_eq_one_iff_eq (pow_ne_zero 2 v.ha)).mp h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h1 | h2
  · exact v.hne h1.symm
  · exact v.hne_neg (neg_eq_iff_eq_neg.mp h2.symm)

end Basic

end AdmissiblePair

/-- The set of square Legendre parameters `Fˣ² \ {1}` (`IsSquare lam ∧ lam ≠ 0 ∧ lam ≠ 1`). -/
def squareParams (F : Type*) [Field F] : Set F :=
  { lam : F | IsSquare lam ∧ lam ≠ 0 ∧ lam ≠ 1 }

/-- Membership characterization for `PaperLib.FiniteField.squareParams`. -/
@[simp]
theorem mem_squareParams {F : Type*} [Field F] {lam : F} :
    lam ∈ squareParams F ↔ IsSquare lam ∧ lam ≠ 0 ∧ lam ≠ 1 := by rfl

/-- The Legendre parameter of any admissible pair belongs to `PaperLib.FiniteField.squareParams`. -/
theorem AdmissiblePair.legendreParam_mem_squareParams {F : Type*} [Field F]
    (v : AdmissiblePair F) : v.legendreParam ∈ squareParams F :=
  ⟨v.legendreParam_isSquare, v.legendreParam_ne_zero, v.legendreParam_ne_one⟩

/-! ### 3. The finite-field AGM step and jellyfish swarm graph -/

section FiniteFieldAGM

private lemma half_add_ne_zero {F : Type*} [Field F] (hnsq : ¬ IsSquare (-1 : F))
    (v : AdmissiblePair F) : (v.a + v.b) / 2 ≠ 0 :=
  div_ne_zero (fun h ↦ v.hne_neg (eq_neg_of_add_eq_zero_left h))
    (two_ne_zero_of_not_isSquare_neg_one hnsq)

private lemma agm_geom_unique {F : Type*} [Field F] (hnsq : ¬ IsSquare (-1 : F))
    {a b : F} (hab : a * b ≠ 0) (ha' : (a + b) / 2 ≠ 0) {b₁ b₂ : F}
    (h₁ : b₁ ^ 2 = a * b) (hs₁ : IsSquare (((a + b) / 2) * b₁))
    (h₂ : b₂ ^ 2 = a * b) (hs₂ : IsSquare (((a + b) / 2) * b₂)) : b₁ = b₂ := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (h₁.trans h₂.symm) with rfl | h
  · rfl
  · exfalso
    have hb₂0 : b₂ ≠ 0 := fun h0 ↦ hab (by rw [← h₂, h0, zero_pow two_ne_zero])
    have hneg : IsSquare (-(((a + b) / 2) * b₂)) := by
      rw [← mul_neg, ← h]
      exact hs₁
    exact not_isSquare_neg_of_isSquare hnsq (mul_ne_zero ha' hb₂0) hs₂ hneg

/-- Existence and uniqueness of the geometric mean `b'` in one AGM step over a finite field where
`-1` is not a square. -/
theorem existsUnique_agm_geom {F : Type*} [Field F] [Finite F]
    (hnsq : ¬ IsSquare (-1 : F)) (v : AdmissiblePair F) :
    ∃! b' : F, b' ^ 2 = v.a * v.b ∧ IsSquare (((v.a + v.b) / 2) * b') := by
  have ha' : (v.a + v.b) / 2 ≠ 0 := half_add_ne_zero hnsq v
  rcases v.hsq with ⟨s, hs⟩
  have hab : v.a * v.b ≠ 0 := mul_ne_zero v.ha v.hb
  have hs0 : s ≠ 0 := fun h0 ↦ hab (by rw [hs, h0, mul_zero])
  have hs_sq : s ^ 2 = v.a * v.b := (sq s).trans hs.symm
  by_cases hpos : IsSquare (((v.a + v.b) / 2) * s)
  · exact ⟨s, ⟨hs_sq, hpos⟩, fun b' hb' ↦
      agm_geom_unique hnsq hab ha' hb'.1 hb'.2 hs_sq hpos⟩
  · have hneg : IsSquare (((v.a + v.b) / 2) * (-s)) := by
      rw [mul_neg]
      exact (isSquare_neg_iff_not_isSquare_of_not_isSquare hnsq (mul_ne_zero ha' hs0)).mpr hpos
    exact ⟨-s, ⟨by rw [neg_sq, hs_sq], hneg⟩, fun b' hb' ↦
      agm_geom_unique hnsq hab ha' hb'.1 hb'.2 (by rw [neg_sq, hs_sq]) hneg⟩

/-- The finite-field arithmetic-geometric mean step `(a, b) ↦ (a', b')`, where
`a' = (a + b) / 2` and `b'` is the unique square root of `a * b` such that `a' * b'` is a square.
-/
noncomputable def agmStep {F : Type*} [Field F] [Finite F]
    (hnsq : ¬ IsSquare (-1 : F)) (v : AdmissiblePair F) : AdmissiblePair F := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_not_isSquare_neg_one hnsq
  let a' : F := (v.a + v.b) / 2
  have hex := existsUnique_agm_geom hnsq v
  let b' : F := Classical.choose hex.exists
  have hb' : b' ^ 2 = v.a * v.b ∧ IsSquare (a' * b') := Classical.choose_spec hex.exists
  have ha'0 : a' ≠ 0 := half_add_ne_zero hnsq v
  have hb'0 : b' ≠ 0 :=
    fun h0 ↦ mul_ne_zero v.ha v.hb (by rw [← hb'.1, h0, zero_pow two_ne_zero])
  have hsq_ne : a' ^ 2 ≠ b' ^ 2 := by
    intro heq
    have hdiff : (v.a - v.b) ^ 2 = 0 := by
      have : ((v.a + v.b) / 2) ^ 2 = v.a * v.b := by rwa [← hb'.1]
      field_simp [h2] at this
      calc
        (v.a - v.b) ^ 2 = (v.a + v.b) ^ 2 - v.a * v.b * 2 ^ 2 := by ring
        _ = (v.a + v.b) ^ 2 - (v.a + v.b) ^ 2 := by rw [← this]
        _ = 0 := sub_self _
    exact v.hne (sub_eq_zero.mp (sq_eq_zero_iff.mp hdiff))
  exact
    { a := a'
      b := b'
      ha := ha'0
      hb := hb'0
      hne := fun h ↦ hsq_ne (by rw [h])
      hne_neg := fun h ↦ hsq_ne (by rw [h, neg_sq])
      hsq := hb'.2 }

/-- First coordinate of `PaperLib.FiniteField.agmStep` is the arithmetic mean `(v.a + v.b) / 2`. -/
@[simp]
theorem agmStep_a {F : Type*} [Field F] [Finite F]
    (hnsq : ¬ IsSquare (-1 : F)) (v : AdmissiblePair F) :
    (agmStep hnsq v).a = (v.a + v.b) / 2 := by rfl

/-- Second coordinate of `PaperLib.FiniteField.agmStep` squares to `v.a * v.b`. -/
theorem agmStep_b_sq {F : Type*} [Field F] [Finite F]
    (hnsq : ¬ IsSquare (-1 : F)) (v : AdmissiblePair F) :
    (agmStep hnsq v).b ^ 2 = v.a * v.b :=
  (Classical.choose_spec (existsUnique_agm_geom hnsq v).exists).1

/-- Characterization of `PaperLib.FiniteField.agmStep hnsq v = w` by the arithmetic mean and
squared geometric mean equations. -/
theorem agmStep_eq_iff {F : Type*} [Field F] [Finite F]
    (hnsq : ¬ IsSquare (-1 : F)) (v w : AdmissiblePair F) :
    agmStep hnsq v = w ↔ w.a = (v.a + v.b) / 2 ∧ w.b ^ 2 = v.a * v.b := by
  constructor
  · rintro rfl
    exact ⟨rfl, agmStep_b_sq hnsq v⟩
  · rintro ⟨ha, hb⟩
    ext
    · exact ha.symm
    · exact (existsUnique_agm_geom hnsq v).unique
        (Classical.choose_spec (existsUnique_agm_geom hnsq v).exists)
        ⟨hb, ha ▸ w.hsq⟩

/-- The finite-field AGM step has no fixed points. -/
theorem agmStep_ne_self {F : Type*} [Field F] [Finite F]
    (hnsq : ¬ IsSquare (-1 : F)) (v : AdmissiblePair F) :
    agmStep hnsq v ≠ v := by
  intro h
  have ha : (v.a + v.b) / 2 = v.a := congrArg AdmissiblePair.a h
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_not_isSquare_neg_one hnsq
  field_simp [h2] at ha
  exact v.hne (by linear_combination -ha)

/-- The finite-field AGM step is invariant under swapping coordinates. -/
@[simp]
theorem agmStep_swap {F : Type*} [Field F] [Finite F]
    (hnsq : ¬ IsSquare (-1 : F)) (v : AdmissiblePair F) :
    agmStep hnsq v.swap = agmStep hnsq v := by
  rw [agmStep_eq_iff]
  refine ⟨?_, ?_⟩
  · rw [agmStep_a, AdmissiblePair.swap_a, AdmissiblePair.swap_b, add_comm]
  · rw [agmStep_b_sq, AdmissiblePair.swap_a, AdmissiblePair.swap_b, mul_comm]

/-- The finite-field AGM step is equivariant under diagonal scaling by `Fˣ`. -/
@[simp]
theorem agmStep_scale {F : Type*} [Field F] [Finite F]
    (hnsq : ¬ IsSquare (-1 : F)) (k : Fˣ) (v : AdmissiblePair F) :
    agmStep hnsq (v.scale k) = (agmStep hnsq v).scale k := by
  rw [agmStep_eq_iff]
  refine ⟨?_, ?_⟩
  · simp only [AdmissiblePair.scale_a, AdmissiblePair.scale_b, agmStep_a]
    ring
  · simp only [AdmissiblePair.scale_b, AdmissiblePair.scale_a, mul_pow, agmStep_b_sq]
    ring

/-- The underlying undirected graph of the AGM jellyfish swarm on admissible pairs over `F`: two
distinct admissible pairs are adjacent when one is the AGM image of the other. -/
noncomputable def agmGraph {F : Type*} [Field F] [Finite F] (hnsq : ¬ IsSquare (-1 : F)) :
    SimpleGraph (AdmissiblePair F) where
  Adj u v := agmStep hnsq u = v ∨ agmStep hnsq v = u
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun v h ↦ h.elim (agmStep_ne_self hnsq v) (agmStep_ne_self hnsq v)⟩

/-- Adjacency characterization in `PaperLib.FiniteField.agmGraph`. -/
@[simp]
theorem agmGraph_adj {F : Type*} [Field F] [Finite F] (hnsq : ¬ IsSquare (-1 : F))
    (u v : AdmissiblePair F) :
    (agmGraph hnsq).Adj u v ↔ agmStep hnsq u = v ∨ agmStep hnsq v = u := by rfl

/-- A jellyfish in the AGM swarm graph is a connected component of `agmGraph hnsq`. -/
abbrev Jellyfish {F : Type*} [Field F] [Finite F] (hnsq : ¬ IsSquare (-1 : F)) : Type _ :=
  (agmGraph hnsq).ConnectedComponent

/-- The number of vertices in a jellyfish `J`. -/
noncomputable def jellyfishSize {F : Type*} [Field F] [Finite F] {hnsq : ¬ IsSquare (-1 : F)}
    (J : Jellyfish hnsq) : ℕ :=
  J.supp.ncard

/-- Definitional formula for `PaperLib.FiniteField.jellyfishSize`. -/
theorem jellyfishSize_def {F : Type*} [Field F] [Finite F] {hnsq : ¬ IsSquare (-1 : F)}
    (J : Jellyfish hnsq) : jellyfishSize J = J.supp.ncard := by rfl

/-- Every jellyfish connected component contains at least one admissible pair, so its size is
strictly positive. -/
theorem jellyfishSize_pos {F : Type*} [Field F] [Finite F] {hnsq : ¬ IsSquare (-1 : F)}
    (J : Jellyfish hnsq) : 0 < jellyfishSize J :=
  (J.nonempty_supp.ncard_pos (Set.toFinite J.supp))

end FiniteFieldAGM

/-! ### 4. Intended-domain non-vacuity and boundary sanity checks -/

section NonVacuity

example :
    ∃ (hnsq : ¬ IsSquare (-1 : ZMod 7)),
      let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
      ∃ v : AdmissiblePair (ZMod 7),
        (agmStep hnsq v).a = 5 ∧ (agmStep hnsq v).b = 3 := by
  have h10 : (1 : ZMod 7) ≠ 0 := by decide
  have h20 : (2 : ZMod 7) ≠ 0 := by decide
  have h12 : (1 : ZMod 7) ≠ 2 := by decide
  have h1n2 : (1 : ZMod 7) ≠ -2 := by decide
  have h12sq : (1 : ZMod 7) * 2 = 3 * 3 := by decide
  have h50 : (5 : ZMod 7) ≠ 0 := by decide
  have h30 : (3 : ZMod 7) ≠ 0 := by decide
  have h53 : (5 : ZMod 7) ≠ 3 := by decide
  have h5n3 : (5 : ZMod 7) ≠ -3 := by decide
  have h53sq : (5 : ZMod 7) * 3 = 1 * 1 := by decide
  have hmean : (1 : ZMod 7) + 2 = 5 * 2 := by decide
  have h3sq : (3 : ZMod 7) ^ 2 = 1 * 2 := by decide
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hnsq : ¬ IsSquare (-1 : ZMod 7) :=
    not_isSquare_neg_one_of_card_mod_four (by rw [Nat.card_zmod])
  let v : AdmissiblePair (ZMod 7) := ⟨1, 2, h10, h20, h12, h1n2, ⟨3, h12sq⟩⟩
  let w : AdmissiblePair (ZMod 7) := ⟨5, 3, h50, h30, h53, h5n3, ⟨1, h53sq⟩⟩
  refine ⟨hnsq, v, ?_⟩
  have hstep : agmStep hnsq v = w :=
    (agmStep_eq_iff hnsq v w).mpr ⟨(div_eq_iff h20).mpr hmean |>.symm, h3sq⟩
  rw [hstep]
  exact ⟨rfl, rfl⟩

example :
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    IsEmpty (AdmissiblePair (ZMod 3)) := by
  have hcases : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  have h1eq : (1 : ZMod 3) = -2 := by decide
  have h2eq : (2 : ZMod 3) = -1 := by decide
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  refine ⟨fun v ↦ ?_⟩
  rcases hcases v.a with ha0 | ha1 | ha2
  · exact v.ha ha0
  · rcases hcases v.b with hb0 | hb1 | hb2
    · exact v.hb hb0
    · exact v.hne (ha1.trans hb1.symm)
    · exact v.hne_neg (by rw [ha1, hb2]; exact h1eq)
  · rcases hcases v.b with hb0 | hb1 | hb2
    · exact v.hb hb0
    · exact v.hne_neg (by rw [ha2, hb1]; exact h2eq)
    · exact v.hne (ha2.trans hb2.symm)

end NonVacuity

end PaperLib.FiniteField

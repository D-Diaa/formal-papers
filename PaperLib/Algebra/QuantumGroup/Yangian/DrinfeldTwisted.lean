/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Lie.QuasiSplitPair
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.RingQuot
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Quasi-Split Twisted Yangians in Drinfeld's Presentation

This module formalizes the quasi-split twisted Yangian `Yangian.DrinfeldTwisted.TwistedYangian`
over an arbitrary commutative `ℚ`-algebra `R` with deformation parameter `ℏ : R`, associated to
an integer matrix `C : Matrix ι ι ℤ` and a permutation `τ : Equiv.Perm ι`, via Drinfeld's
current presentation on Cartan generators `h_{i, r}` and symmetric-pair generators `b_{i, r}`.

## Main declarations

* `Yangian.DrinfeldTwisted.Gen`, `Yangian.DrinfeldTwisted.Rel`,
  `Yangian.DrinfeldTwisted.TwistedYangian`: generators, defining relations, and quotient algebra.
* `Yangian.DrinfeldTwisted.hGen`, `Yangian.DrinfeldTwisted.bGen`,
  `Yangian.DrinfeldTwisted.hSeries`, `Yangian.DrinfeldTwisted.bSeries`,
  `Yangian.DrinfeldTwisted.hCircSeries`: generators and generating formal power series.
* `Yangian.DrinfeldTwisted.lift`, `Yangian.DrinfeldTwisted.hom_ext`,
  `Yangian.DrinfeldTwisted.induction`: universal property and induction principle.
* `Yangian.DrinfeldTwisted.hGen_tau`, `Yangian.DrinfeldTwisted.hGen_even_eq_zero_of_fixed`,
  `Yangian.DrinfeldTwisted.counit`, `Yangian.DrinfeldTwisted.scalingEquiv`: symmetry of Cartan
  generators, fixed-node vanishing, counit, and parameter scaling isomorphism.
* `Yangian.DrinfeldTwisted.nontrivial_twistedYangian`,
  `Yangian.DrinfeldTwisted.hGen_zero_ne_zero_of_ne_tau`,
  `Yangian.DrinfeldTwisted.hGen_zero_ne_zero_of_orth_pair`: general positive and negative
  non-degeneracy witnesses under standard Lean axioms.
-/

public section

namespace Yangian.DrinfeldTwisted

/-- Generator labels for Drinfeld's presentation of the quasi-split twisted Yangian:
Cartan modes `h i r` and twisted root modes `b i r`. -/
inductive Gen (ι : Type*)
  | h (i : ι) (r : ℕ)
  | b (i : ι) (r : ℕ)
  deriving DecidableEq

/-- Free-algebra Cartan generator `h_{i, r}` in `FreeAlgebra R (Gen ι)`. -/
abbrev hFree {R : Type*} [CommRing R] {ι : Type*} (i : ι) (r : ℕ) :
    FreeAlgebra R (Gen ι) :=
  FreeAlgebra.ι R (Gen.h i r)

/-- Free-algebra twisted root generator `b_{i, r}` in `FreeAlgebra R (Gen ι)`. -/
abbrev bFree {R : Type*} [CommRing R] {ι : Type*} (i : ι) (r : ℕ) :
    FreeAlgebra R (Gen ι) :=
  FreeAlgebra.ι R (Gen.b i r)

/-- Associative commutator `[x, y] = x * y - y * x`. -/
abbrev comm {A : Type*} [NonUnitalNonAssocRing A] (x y : A) : A := x * y - y * x

/-- Unfolding lemma for `comm`. -/
@[simp]
theorem comm_def {A : Type*} [NonUnitalNonAssocRing A] (x y : A) :
    comm x y = x * y - y * x := rfl

/-- Associative anticommutator `{x, y} = x * y + y * x`. -/
abbrev anticomm {A : Type*} [Add A] [Mul A] (x y : A) : A := x * y + y * x

/-- Unfolding lemma for `anticomm`. -/
@[simp]
theorem anticomm_def {A : Type*} [Add A] [Mul A] (x y : A) :
    anticomm x y = x * y + y * x := rfl

/-- Defining relations of the quasi-split twisted Yangian on `FreeAlgebra R (Gen ι)`. -/
inductive Rel (R : Type*) [CommRing R] [Algebra ℚ R] {ι : Type*} [DecidableEq ι]
    (C : Matrix ι ι ℤ) (τ : Equiv.Perm ι) (ℏ : R) :
    FreeAlgebra R (Gen ι) → FreeAlgebra R (Gen ι) → Prop
  | hh_comm (i j : ι) (r s : ℕ) :
      Rel R C τ ℏ (comm (hFree i r) (hFree j s)) 0
  | h_zero_tau (i : ι) :
      Rel R C τ ℏ (hFree (τ i) 0) (-hFree i 0)
  | h_zero_b (i j : ι) (r : ℕ) :
      Rel R C τ ℏ (comm (hFree i 0) (bFree j r))
        (((C i j - C (τ i) j : ℤ) : R) • bFree j r)
  | h_one_b (i j : ι) (r : ℕ) :
      Rel R C τ ℏ (comm (hFree i 1) (bFree j r))
        (((C i j + C (τ i) j : ℤ) : R) • bFree j (r + 1) +
          (algebraMap ℚ R (1 / 2) * ℏ * ((C i j - C (τ i) j : ℤ) : R)) •
            anticomm (hFree i 0) (bFree j r))
  | h_b_rec (i j : ι) (r s : ℕ) :
      Rel R C τ ℏ (comm (hFree i (r + 2)) (bFree j s) - comm (hFree i r) (bFree j (s + 2)))
        ((algebraMap ℚ R (1 / 2) * ((C i j - C (τ i) j : ℤ) : R) * ℏ) •
            anticomm (hFree i (r + 1)) (bFree j s) +
          (algebraMap ℚ R (1 / 2) * ((C i j + C (τ i) j : ℤ) : R) * ℏ) •
            anticomm (hFree i r) (bFree j (s + 1)) +
          (algebraMap ℚ R (1 / 4) * ((C i j * C (τ i) j : ℤ) : R) * ℏ ^ 2) •
            comm (hFree i r) (bFree j s))
  | b_b_rec (i j : ι) (r s : ℕ) :
      Rel R C τ ℏ (comm (bFree i (r + 1)) (bFree j s) - comm (bFree i r) (bFree j (s + 1)))
        ((algebraMap ℚ R (1 / 2) * (C i j : R) * ℏ) • anticomm (bFree i r) (bFree j s) -
          (if τ i = j then (2 : R) * (-1 : R) ^ r else 0) • hFree j (r + s + 1))
  | b_b_zero (i j : ι) (r s : ℕ) (hC : C i j = 0) :
      Rel R C τ ℏ (comm (bFree i r) (bFree j s))
        ((if τ i = j then (-1 : R) ^ r else 0) • hFree j (r + s))
  | serre_nonfixed (i j : ι) (k₁ k₂ r : ℕ) (hC : C i j = -1)
      (hj : j ≠ τ i) (hi : τ i ≠ i) :
      Rel R C τ ℏ
        (comm (bFree i k₁) (comm (bFree i k₂) (bFree j r)) +
          comm (bFree i k₂) (comm (bFree i k₁) (bFree j r))) 0
  | serre_fixed (i j : ι) (k₁ k₂ r : ℕ) (hC : C i j = -1) (hi : τ i = i) :
      Rel R C τ ℏ
        (comm (bFree i k₁) (comm (bFree i k₂) (bFree j r)) +
          comm (bFree i k₂) (comm (bFree i k₁) (bFree j r)))
        ((-1 : R) ^ k₁ • ∑ p ∈ Finset.range ((k₁ + k₂ + 1) / 2),
          (algebraMap ℚ R ((1 / 2 : ℚ) ^ (2 * p)) * ℏ ^ (2 * p)) •
            (comm (hFree i (k₁ + k₂ - 2 * p - 1)) (bFree j (r + 1)) -
              ℏ • anticomm (hFree i (k₁ + k₂ - 2 * p - 1)) (bFree j r)) -
          (if Even (k₁ + k₂) then
            ((2 : R) * (-1 : R) ^ k₁ * algebraMap ℚ R ((1 / 2 : ℚ) ^ (k₁ + k₂)) *
              ℏ ^ (k₁ + k₂)) • bFree j r
          else 0))
  | serre_connected_tau (i : ι) (k₁ k₂ r : ℕ) (hC : C i (τ i) = -1) :
      Rel R C τ ℏ
        (comm (bFree i k₁) (comm (bFree i k₂) (bFree (τ i) r)) +
          comm (bFree i k₂) (comm (bFree i k₁) (bFree (τ i) r)))
        (algebraMap ℚ R (4 / 3) •
          ((-1 : R) ^ k₁ • ∑ p ∈ Finset.range (k₁ + r + 1),
              algebraMap ℚ R ((1 / 3 : ℚ) ^ p) •
                comm (bFree i (k₂ + p)) (hFree (τ i) (k₁ + r - p)) +
            (-1 : R) ^ k₂ • ∑ p ∈ Finset.range (k₂ + r + 1),
              algebraMap ℚ R ((1 / 3 : ℚ) ^ p) •
                comm (bFree i (k₁ + p)) (hFree (τ i) (k₂ + r - p))))

/-- The quasi-split twisted Yangian associated to a commutative `ℚ`-algebra `R`, matrix `C`,
permutation `τ`, and deformation parameter `ℏ`. -/
@[expose]
def TwistedYangian (R : Type*) [CommRing R] [Algebra ℚ R] {ι : Type*} [DecidableEq ι]
    (C : Matrix ι ι ℤ) (τ : Equiv.Perm ι) (ℏ : R) : Type _ :=
  RingQuot (Rel R C τ ℏ)

instance instRingTwistedYangian (R : Type*) [CommRing R] [Algebra ℚ R] {ι : Type*}
    [DecidableEq ι] (C : Matrix ι ι ℤ) (τ : Equiv.Perm ι) (ℏ : R) :
    Ring (TwistedYangian R C τ ℏ) :=
  inferInstanceAs (Ring (RingQuot (Rel R C τ ℏ)))

instance instAlgebraTwistedYangian (R : Type*) [CommRing R] [Algebra ℚ R] {ι : Type*}
    [DecidableEq ι] (C : Matrix ι ι ℤ) (τ : Equiv.Perm ι) (ℏ : R) :
    Algebra R (TwistedYangian R C τ ℏ) :=
  inferInstanceAs (Algebra R (RingQuot (Rel R C τ ℏ)))

/-- Canonical quotient homomorphism from `FreeAlgebra R (Gen ι)` to `TwistedYangian R C τ ℏ`. -/
@[expose]
def mkAlgHom (R : Type*) [CommRing R] [Algebra ℚ R] {ι : Type*} [DecidableEq ι]
    (C : Matrix ι ι ℤ) (τ : Equiv.Perm ι) (ℏ : R) :
    FreeAlgebra R (Gen ι) →ₐ[R] TwistedYangian R C τ ℏ :=
  RingQuot.mkAlgHom R (Rel R C τ ℏ)

section Presentation

variable {R : Type*} [CommRing R] [Algebra ℚ R] {ι : Type*} [DecidableEq ι]
variable {C : Matrix ι ι ℤ} {τ : Equiv.Perm ι} {ℏ : R}

/-- Image of a generator label `g : Gen ι` in `TwistedYangian R C τ ℏ`. -/
@[expose]
def generator (g : Gen ι) : TwistedYangian R C τ ℏ :=
  mkAlgHom R C τ ℏ (FreeAlgebra.ι R g)

/-- Unfolding lemma for `mkAlgHom` on generators. -/
@[simp]
theorem mkAlgHom_ι (g : Gen ι) :
    mkAlgHom R C τ ℏ (FreeAlgebra.ι R g) = generator (R := R) (C := C) (τ := τ) (ℏ := ℏ) g :=
  rfl

/-- The Cartan generator `h_{i, r}` in `TwistedYangian R C τ ℏ`. -/
@[expose]
def hGen (i : ι) (r : ℕ) : TwistedYangian R C τ ℏ :=
  generator (Gen.h i r)

/-- The twisted root generator `b_{i, r}` in `TwistedYangian R C τ ℏ`. -/
@[expose]
def bGen (i : ι) (r : ℕ) : TwistedYangian R C τ ℏ :=
  generator (Gen.b i r)

/-- Unfolding lemma for `hGen`. -/
theorem hGen_def :
    (hGen (R := R) (C := C) (τ := τ) (ℏ := ℏ)) = fun i r => generator (Gen.h i r) := rfl

/-- Unfolding lemma for `bGen`. -/
theorem bGen_def :
    (bGen (R := R) (C := C) (τ := τ) (ℏ := ℏ)) = fun i r => generator (Gen.b i r) := rfl

/-- Application unfolding for `hGen`. -/
theorem hGen_apply (i : ι) (r : ℕ) :
    hGen (R := R) (C := C) (τ := τ) (ℏ := ℏ) i r = generator (Gen.h i r) := rfl

/-- Application unfolding for `bGen`. -/
theorem bGen_apply (i : ι) (r : ℕ) :
    bGen (R := R) (C := C) (τ := τ) (ℏ := ℏ) i r = generator (Gen.b i r) := rfl

/-- Generating formal power series `h_i(u) = 1 + ℏ ∑_{r ≥ 0} h_{i, r} X^{r + 1}`. -/
@[expose]
noncomputable def hSeries (i : ι) : PowerSeries (TwistedYangian R C τ ℏ) :=
  PowerSeries.mk fun n => match n with
    | 0 => 1
    | r + 1 => ℏ • hGen i r

/-- Generating formal power series `b_i(u) = ℏ ∑_{r ≥ 0} b_{i, r} X^{r + 1}`. -/
@[expose]
noncomputable def bSeries (i : ι) : PowerSeries (TwistedYangian R C τ ℏ) :=
  PowerSeries.mk fun n => match n with
    | 0 => 0
    | r + 1 => ℏ • bGen i r

/-- Shifted Cartan generating series `h_i(u) - 1`. -/
@[expose]
noncomputable def hCircSeries (i : ι) : PowerSeries (TwistedYangian R C τ ℏ) :=
  hSeries i - 1

/-- Unfolding lemma for `hSeries`. -/
theorem hSeries_def (i : ι) :
    hSeries (R := R) (C := C) (τ := τ) (ℏ := ℏ) i =
      PowerSeries.mk fun n => match n with | 0 => 1 | r + 1 => ℏ • hGen i r := rfl

/-- Unfolding lemma for `bSeries`. -/
theorem bSeries_def (i : ι) :
    bSeries (R := R) (C := C) (τ := τ) (ℏ := ℏ) i =
      PowerSeries.mk fun n => match n with | 0 => 0 | r + 1 => ℏ • bGen i r := rfl

/-- Unfolding lemma for `hCircSeries`. -/
theorem hCircSeries_def (i : ι) :
    hCircSeries (R := R) (C := C) (τ := τ) (ℏ := ℏ) i = hSeries i - 1 := rfl

/-- Constant coefficient of `hSeries i`. -/
@[simp]
theorem coeff_hSeries_zero (i : ι) :
    PowerSeries.coeff 0 (hSeries (R := R) (C := C) (τ := τ) (ℏ := ℏ) i) = 1 :=
  PowerSeries.coeff_mk 0 _

/-- Positive-degree coefficients of `hSeries i`. -/
@[simp]
theorem coeff_hSeries_succ (i : ι) (r : ℕ) :
    PowerSeries.coeff (r + 1) (hSeries (R := R) (C := C) (τ := τ) (ℏ := ℏ) i) = ℏ • hGen i r :=
  PowerSeries.coeff_mk (r + 1) _

/-- Constant coefficient of `bSeries i`. -/
@[simp]
theorem coeff_bSeries_zero (i : ι) :
    PowerSeries.coeff 0 (bSeries (R := R) (C := C) (τ := τ) (ℏ := ℏ) i) = 0 :=
  PowerSeries.coeff_mk 0 _

/-- Positive-degree coefficients of `bSeries i`. -/
@[simp]
theorem coeff_bSeries_succ (i : ι) (r : ℕ) :
    PowerSeries.coeff (r + 1) (bSeries (R := R) (C := C) (τ := τ) (ℏ := ℏ) i) = ℏ • bGen i r :=
  PowerSeries.coeff_mk (r + 1) _

/-- Constant coefficient of `hCircSeries i`. -/
@[simp]
theorem coeff_hCircSeries_zero (i : ι) :
    PowerSeries.coeff 0 (hCircSeries (R := R) (C := C) (τ := τ) (ℏ := ℏ) i) = 0 := by
  rw [hCircSeries, map_sub, coeff_hSeries_zero, PowerSeries.coeff_one]
  simp

/-- Positive-degree coefficients of `hCircSeries i`. -/
@[simp]
theorem coeff_hCircSeries_succ (i : ι) (r : ℕ) :
    PowerSeries.coeff (r + 1) (hCircSeries (R := R) (C := C) (τ := τ) (ℏ := ℏ) i) =
      ℏ • hGen i r := by
  simp [hCircSeries, PowerSeries.coeff_one]

private theorem mkAlgHom_rel_apply {x y : FreeAlgebra R (Gen ι)} (h : Rel R C τ ℏ x y) :
    mkAlgHom R C τ ℏ x = mkAlgHom R C τ ℏ y :=
  RingQuot.mkAlgHom_rel R h

/-- Defining relation: Cartan generators `h_{i, r}` commute pairwise. -/
theorem hGen_comm (i j : ι) (r s : ℕ) :
    comm (hGen (R := R) (C := C) (τ := τ) (ℏ := ℏ) i r) (hGen j s) = 0 := by
  have h := mkAlgHom_rel_apply (Rel.hh_comm (R := R) (C := C) (τ := τ) (ℏ := ℏ) i j r s)
  simpa only [comm, map_sub, map_mul, map_zero, mkAlgHom_ι, hGen_apply] using h

/-- Defining relation: `h_{τ i, 0} = -h_{i, 0}`. -/
theorem hGen_zero_tau (i : ι) :
    hGen (R := R) (C := C) (τ := τ) (ℏ := ℏ) (τ i) 0 = -hGen i 0 := by
  have h := mkAlgHom_rel_apply (Rel.h_zero_tau (R := R) (C := C) (τ := τ) (ℏ := ℏ) i)
  simpa only [map_neg, mkAlgHom_ι, hGen_apply] using h

/-- Defining relation: degree-zero Cartan action on `b_{j, r}`. -/
theorem hGen_zero_bGen (i j : ι) (r : ℕ) :
    comm (hGen (R := R) (C := C) (τ := τ) (ℏ := ℏ) i 0) (bGen j r) =
      ((C i j - C (τ i) j : ℤ) : R) • bGen j r := by
  have h := mkAlgHom_rel_apply (Rel.h_zero_b (R := R) (C := C) (τ := τ) (ℏ := ℏ) i j r)
  simpa only [comm, map_sub, map_mul, map_smul, mkAlgHom_ι, hGen_apply, bGen_apply] using h

/-- Defining relation: degree-one Cartan action on `b_{j, r}`. -/
theorem hGen_one_bGen (i j : ι) (r : ℕ) :
    comm (hGen (R := R) (C := C) (τ := τ) (ℏ := ℏ) i 1) (bGen j r) =
      ((C i j + C (τ i) j : ℤ) : R) • bGen j (r + 1) +
        (algebraMap ℚ R (1 / 2) * ℏ * ((C i j - C (τ i) j : ℤ) : R)) •
          anticomm (hGen i 0) (bGen j r) := by
  have h := mkAlgHom_rel_apply (Rel.h_one_b (R := R) (C := C) (τ := τ) (ℏ := ℏ) i j r)
  simpa only [comm, anticomm, map_sub, map_add, map_mul, map_smul, mkAlgHom_ι,
    hGen_apply, bGen_apply] using h

/-- Defining relation: recursion between `h_{i, r}` and `b_{j, s}`. -/
theorem hGen_bGen_rec (i j : ι) (r s : ℕ) :
    comm (hGen (R := R) (C := C) (τ := τ) (ℏ := ℏ) i (r + 2)) (bGen j s) -
        comm (hGen i r) (bGen j (s + 2)) =
      (algebraMap ℚ R (1 / 2) * ((C i j - C (τ i) j : ℤ) : R) * ℏ) •
          anticomm (hGen i (r + 1)) (bGen j s) +
        (algebraMap ℚ R (1 / 2) * ((C i j + C (τ i) j : ℤ) : R) * ℏ) •
          anticomm (hGen i r) (bGen j (s + 1)) +
        (algebraMap ℚ R (1 / 4) * ((C i j * C (τ i) j : ℤ) : R) * ℏ ^ 2) •
          comm (hGen i r) (bGen j s) := by
  have h := mkAlgHom_rel_apply (Rel.h_b_rec (R := R) (C := C) (τ := τ) (ℏ := ℏ) i j r s)
  simpa only [comm, anticomm, map_sub, map_add, map_mul, map_smul, mkAlgHom_ι,
    hGen_apply, bGen_apply] using h

/-- Defining relation: recursion between `b_{i, r}` and `b_{j, s}`. -/
theorem bGen_bGen_rec (i j : ι) (r s : ℕ) :
    comm (bGen (R := R) (C := C) (τ := τ) (ℏ := ℏ) i (r + 1)) (bGen j s) -
        comm (bGen i r) (bGen j (s + 1)) =
      (algebraMap ℚ R (1 / 2) * (C i j : R) * ℏ) • anticomm (bGen i r) (bGen j s) -
        (if τ i = j then (2 : R) * (-1 : R) ^ r else 0) • hGen j (r + s + 1) := by
  have h := mkAlgHom_rel_apply (Rel.b_b_rec (R := R) (C := C) (τ := τ) (ℏ := ℏ) i j r s)
  simpa only [comm, anticomm, map_sub, map_add, map_mul, map_smul, mkAlgHom_ι,
    hGen_apply, bGen_apply] using h

/-- Defining relation: commutator `[b_{i, r}, b_{j, s}]` when `C i j = 0`. -/
theorem bGen_bGen_zero (i j : ι) (r s : ℕ) (hC : C i j = 0) :
    comm (bGen (R := R) (C := C) (τ := τ) (ℏ := ℏ) i r) (bGen j s) =
      (if τ i = j then (-1 : R) ^ r else 0) • hGen j (r + s) := by
  have h := mkAlgHom_rel_apply (Rel.b_b_zero (R := R) (C := C) (τ := τ) (ℏ := ℏ) i j r s hC)
  simpa only [comm, map_sub, map_mul, map_smul, mkAlgHom_ι, hGen_apply, bGen_apply] using h

/-- Defining relation: Serre relation at a non-fixed node with `j ≠ τ i`. -/
theorem serre_nonfixed (i j : ι) (k₁ k₂ r : ℕ) (hC : C i j = -1)
    (hj : j ≠ τ i) (hi : τ i ≠ i) :
    comm (bGen (R := R) (C := C) (τ := τ) (ℏ := ℏ) i k₁) (comm (bGen i k₂) (bGen j r)) +
      comm (bGen i k₂) (comm (bGen i k₁) (bGen j r)) = 0 := by
  have h := mkAlgHom_rel_apply
    (Rel.serre_nonfixed (R := R) (C := C) (τ := τ) (ℏ := ℏ) i j k₁ k₂ r hC hj hi)
  simpa only [comm, map_sub, map_add, map_mul, map_zero, mkAlgHom_ι, bGen_apply] using h

/-- Defining relation: Serre relation at a fixed node `τ i = i`. -/
theorem serre_fixed (i j : ι) (k₁ k₂ r : ℕ) (hC : C i j = -1) (hi : τ i = i) :
    comm (bGen (R := R) (C := C) (τ := τ) (ℏ := ℏ) i k₁) (comm (bGen i k₂) (bGen j r)) +
        comm (bGen i k₂) (comm (bGen i k₁) (bGen j r)) =
      (-1 : R) ^ k₁ • ∑ p ∈ Finset.range ((k₁ + k₂ + 1) / 2),
        (algebraMap ℚ R ((1 / 2 : ℚ) ^ (2 * p)) * ℏ ^ (2 * p)) •
          (comm (hGen i (k₁ + k₂ - 2 * p - 1)) (bGen j (r + 1)) -
            ℏ • anticomm (hGen i (k₁ + k₂ - 2 * p - 1)) (bGen j r)) -
        (if Even (k₁ + k₂) then
          ((2 : R) * (-1 : R) ^ k₁ * algebraMap ℚ R ((1 / 2 : ℚ) ^ (k₁ + k₂)) *
            ℏ ^ (k₁ + k₂)) • bGen j r
        else 0) := by
  have h := mkAlgHom_rel_apply
    (Rel.serre_fixed (R := R) (C := C) (τ := τ) (ℏ := ℏ) i j k₁ k₂ r hC hi)
  simpa only [comm, anticomm, map_sub, map_add, map_mul, map_smul, map_sum, apply_ite,
    map_zero, mkAlgHom_ι, hGen_apply, bGen_apply] using h

/-- Defining relation: Serre relation for an adjacent pair `(i, τ i)` with `C i (τ i) = -1`. -/
theorem serre_connected_tau (i : ι) (k₁ k₂ r : ℕ) (hC : C i (τ i) = -1) :
    comm (bGen (R := R) (C := C) (τ := τ) (ℏ := ℏ) i k₁)
          (comm (bGen i k₂) (bGen (τ i) r)) +
        comm (bGen i k₂) (comm (bGen i k₁) (bGen (τ i) r)) =
      algebraMap ℚ R (4 / 3) •
        ((-1 : R) ^ k₁ • ∑ p ∈ Finset.range (k₁ + r + 1),
            algebraMap ℚ R ((1 / 3 : ℚ) ^ p) •
              comm (bGen i (k₂ + p)) (hGen (τ i) (k₁ + r - p)) +
          (-1 : R) ^ k₂ • ∑ p ∈ Finset.range (k₂ + r + 1),
            algebraMap ℚ R ((1 / 3 : ℚ) ^ p) •
              comm (bGen i (k₁ + p)) (hGen (τ i) (k₂ + r - p))) := by
  have h := mkAlgHom_rel_apply
    (Rel.serre_connected_tau (R := R) (C := C) (τ := τ) (ℏ := ℏ) i k₁ k₂ r hC)
  simpa only [comm, map_sub, map_add, map_mul, map_smul, map_sum, mkAlgHom_ι,
    hGen_apply, bGen_apply] using h

/-- Generating power series `hSeries i` commute pairwise. -/
theorem hSeries_comm (i j : ι) :
    hSeries (R := R) (C := C) (τ := τ) (ℏ := ℏ) i * hSeries j = hSeries j * hSeries i := by
  ext n
  simp only [PowerSeries.coeff_mul]
  refine Finset.sum_equiv (Equiv.prodComm ℕ ℕ) ?_ ?_
  · rintro ⟨a, b⟩
    simp [Finset.mem_antidiagonal, add_comm]
  · rintro ⟨a, b⟩ _
    rcases a with _ | a <;> rcases b with _ | b
    · simp
    · simp [Algebra.mul_smul_comm]
    · simp
    · simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap,
        coeff_hSeries_succ, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
      congr 2
      exact sub_eq_zero.mp (hGen_comm i j a b)

private def genFun {B : Type*} (hg bg : ι → ℕ → B) : Gen ι → B
  | .h i r => hg i r
  | .b i r => bg i r

/-- Universal property of `TwistedYangian R C τ ℏ`. -/
def lift {B : Type*} [Ring B] [Algebra R B]
    (hg bg : ι → ℕ → B)
    (hh : ∀ i j r s, comm (hg i r) (hg j s) = 0)
    (h0tau : ∀ i, hg (τ i) 0 = -hg i 0)
    (h0b : ∀ i j r, comm (hg i 0) (bg j r) = ((C i j - C (τ i) j : ℤ) : R) • bg j r)
    (h1b : ∀ i j r, comm (hg i 1) (bg j r) =
      ((C i j + C (τ i) j : ℤ) : R) • bg j (r + 1) +
        (algebraMap ℚ R (1 / 2) * ℏ * ((C i j - C (τ i) j : ℤ) : R)) •
          anticomm (hg i 0) (bg j r))
    (hbr : ∀ i j r s,
      comm (hg i (r + 2)) (bg j s) - comm (hg i r) (bg j (s + 2)) =
        (algebraMap ℚ R (1 / 2) * ((C i j - C (τ i) j : ℤ) : R) * ℏ) •
            anticomm (hg i (r + 1)) (bg j s) +
          (algebraMap ℚ R (1 / 2) * ((C i j + C (τ i) j : ℤ) : R) * ℏ) •
            anticomm (hg i r) (bg j (s + 1)) +
          (algebraMap ℚ R (1 / 4) * ((C i j * C (τ i) j : ℤ) : R) * ℏ ^ 2) •
            comm (hg i r) (bg j s))
    (bbr : ∀ i j r s,
      comm (bg i (r + 1)) (bg j s) - comm (bg i r) (bg j (s + 1)) =
        (algebraMap ℚ R (1 / 2) * (C i j : R) * ℏ) • anticomm (bg i r) (bg j s) -
          (if τ i = j then (2 : R) * (-1 : R) ^ r else 0) • hg j (r + s + 1))
    (bb0 : ∀ i j r s, C i j = 0 →
      comm (bg i r) (bg j s) = (if τ i = j then (-1 : R) ^ r else 0) • hg j (r + s))
    (hsnf : ∀ i j k₁ k₂ r, C i j = -1 → j ≠ τ i → τ i ≠ i →
      comm (bg i k₁) (comm (bg i k₂) (bg j r)) +
        comm (bg i k₂) (comm (bg i k₁) (bg j r)) = 0)
    (hsf : ∀ i j k₁ k₂ r, C i j = -1 → τ i = i →
      comm (bg i k₁) (comm (bg i k₂) (bg j r)) +
          comm (bg i k₂) (comm (bg i k₁) (bg j r)) =
        (-1 : R) ^ k₁ • ∑ p ∈ Finset.range ((k₁ + k₂ + 1) / 2),
          (algebraMap ℚ R ((1 / 2 : ℚ) ^ (2 * p)) * ℏ ^ (2 * p)) •
            (comm (hg i (k₁ + k₂ - 2 * p - 1)) (bg j (r + 1)) -
              ℏ • anticomm (hg i (k₁ + k₂ - 2 * p - 1)) (bg j r)) -
          (if Even (k₁ + k₂) then
            ((2 : R) * (-1 : R) ^ k₁ * algebraMap ℚ R ((1 / 2 : ℚ) ^ (k₁ + k₂)) *
              ℏ ^ (k₁ + k₂)) • bg j r
          else 0))
    (hsct : ∀ i k₁ k₂ r, C i (τ i) = -1 →
      comm (bg i k₁) (comm (bg i k₂) (bg (τ i) r)) +
          comm (bg i k₂) (comm (bg i k₁) (bg (τ i) r)) =
        algebraMap ℚ R (4 / 3) •
          ((-1 : R) ^ k₁ • ∑ p ∈ Finset.range (k₁ + r + 1),
              algebraMap ℚ R ((1 / 3 : ℚ) ^ p) •
                comm (bg i (k₂ + p)) (hg (τ i) (k₁ + r - p)) +
            (-1 : R) ^ k₂ • ∑ p ∈ Finset.range (k₂ + r + 1),
              algebraMap ℚ R ((1 / 3 : ℚ) ^ p) •
                comm (bg i (k₁ + p)) (hg (τ i) (k₂ + r - p)))) :
    TwistedYangian R C τ ℏ →ₐ[R] B :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R (genFun hg bg), by
    rintro _ _ h
    cases h with
    | hh_comm i j r s =>
      simpa only [comm, map_sub, map_mul, map_zero, FreeAlgebra.lift_ι_apply, genFun] using
        hh i j r s
    | h_zero_tau i =>
      simpa only [map_neg, FreeAlgebra.lift_ι_apply, genFun] using h0tau i
    | h_zero_b i j r =>
      simpa only [comm, map_sub, map_mul, map_smul, FreeAlgebra.lift_ι_apply, genFun] using
        h0b i j r
    | h_one_b i j r =>
      simpa only [comm, anticomm, map_sub, map_add, map_mul, map_smul,
        FreeAlgebra.lift_ι_apply, genFun] using h1b i j r
    | h_b_rec i j r s =>
      simpa only [comm, anticomm, map_sub, map_add, map_mul, map_smul,
        FreeAlgebra.lift_ι_apply, genFun] using hbr i j r s
    | b_b_rec i j r s =>
      simpa only [comm, anticomm, map_sub, map_add, map_mul, map_smul,
        FreeAlgebra.lift_ι_apply, genFun] using bbr i j r s
    | b_b_zero i j r s hC =>
      simpa only [comm, map_sub, map_mul, map_smul, FreeAlgebra.lift_ι_apply, genFun] using
        bb0 i j r s hC
    | serre_nonfixed i j k₁ k₂ r hC hj hi =>
      simpa only [comm, map_sub, map_add, map_mul, map_zero,
        FreeAlgebra.lift_ι_apply, genFun] using hsnf i j k₁ k₂ r hC hj hi
    | serre_fixed i j k₁ k₂ r hC hi =>
      simpa only [comm, anticomm, map_sub, map_add, map_mul, map_smul, map_sum, apply_ite,
        map_zero, FreeAlgebra.lift_ι_apply, genFun] using hsf i j k₁ k₂ r hC hi
    | serre_connected_tau i k₁ k₂ r hC =>
      simpa only [comm, map_sub, map_add, map_mul, map_smul, map_sum,
        FreeAlgebra.lift_ι_apply, genFun] using hsct i k₁ k₂ r hC⟩

variable {B : Type*} [Ring B] [Algebra R B]

/-- Value of `lift` on Cartan generators `hGen i r`. -/
@[simp]
theorem lift_hGen (hg bg : ι → ℕ → B) (hh h0tau h0b h1b hbr bbr bb0 hsnf hsf hsct)
    (i : ι) (r : ℕ) :
    lift (R := R) (C := C) (τ := τ) (ℏ := ℏ)
        hg bg hh h0tau h0b h1b hbr bbr bb0 hsnf hsf hsct (hGen i r) = hg i r :=
  (RingQuot.liftAlgHom_mkAlgHom_apply R _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

/-- Value of `lift` on twisted root generators `bGen i r`. -/
@[simp]
theorem lift_bGen (hg bg : ι → ℕ → B) (hh h0tau h0b h1b hbr bbr bb0 hsnf hsf hsct)
    (i : ι) (r : ℕ) :
    lift (R := R) (C := C) (τ := τ) (ℏ := ℏ)
        hg bg hh h0tau h0b h1b hbr bbr bb0 hsnf hsf hsct (bGen i r) = bg i r :=
  (RingQuot.liftAlgHom_mkAlgHom_apply R _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

/-- Two `R`-algebra homomorphisms from `TwistedYangian R C τ ℏ` agreeing on all `hGen` and `bGen`
are equal. -/
@[ext]
theorem hom_ext {F G : TwistedYangian R C τ ℏ →ₐ[R] B}
    (hh : ∀ i r, F (hGen i r) = G (hGen i r))
    (hb : ∀ i r, F (bGen i r) = G (bGen i r)) : F = G := by
  apply RingQuot.ringQuot_ext' R F G
  apply FreeAlgebra.hom_ext
  funext g
  cases g with
  | h i r => exact hh i r
  | b i r => exact hb i r

/-- The generators `hGen` and `bGen` generate `TwistedYangian R C τ ℏ` as an `R`-algebra. -/
theorem adjoin_range_generator :
    Algebra.adjoin R (Set.range (generator (R := R) (C := C) (τ := τ) (ℏ := ℏ))) = ⊤ := by
  rw [Algebra.adjoin_range_eq_range_freeAlgebra_lift]
  have h : FreeAlgebra.lift R (generator (R := R) (C := C) (τ := τ) (ℏ := ℏ)) =
      mkAlgHom R C τ ℏ := by
    apply FreeAlgebra.hom_ext; funext g; simp
  rw [h, AlgHom.range_eq_top]
  exact RingQuot.mkAlgHom_surjective R (Rel R C τ ℏ)

/-- Algebra induction principle for `TwistedYangian R C τ ℏ`. -/
theorem induction {P : TwistedYangian R C τ ℏ → Prop}
    (algebraMap : ∀ c, P (algebraMap R (TwistedYangian R C τ ℏ) c))
    (hGen : ∀ i r, P (hGen i r)) (bGen : ∀ i r, P (bGen i r))
    (mul : ∀ a b, P a → P b → P (a * b)) (add : ∀ a b, P a → P b → P (a + b))
    (a : TwistedYangian R C τ ℏ) : P a := by
  have ha : a ∈ Algebra.adjoin R
      (Set.range (generator (R := R) (C := C) (τ := τ) (ℏ := ℏ))) := by
    rw [adjoin_range_generator]; exact Algebra.mem_top
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨g, rfl⟩ := hx
    cases g with
    | h i r => exact hGen i r
    | b i r => exact bGen i r
  | algebraMap c => exact algebraMap c
  | add x y _ _ hx hy => exact add x y hx hy
  | mul x y _ _ hx hy => exact mul x y hx hy

end Presentation

section StructureAndSymmetry

variable {R : Type*} [CommRing R] [Algebra ℚ R] {ι : Type*} [DecidableEq ι]
variable {C : Matrix ι ι ℤ} {τ : Equiv.Perm ι} {ℏ : R}

private lemma smul_two_cancel {M : Type*} [AddCommGroup M] [Module R M]
    {x y : M} (h : (2 : R) • x = (2 : R) • y) : x = y := by
  have h1 : algebraMap ℚ R (1 / 2) * (2 : R) = 1 := by
    rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]
    norm_num
  calc
    x = (algebraMap ℚ R (1 / 2) * (2 : R)) • x := by rw [h1, one_smul]
    _ = algebraMap ℚ R (1 / 2) • ((2 : R) • x) := mul_smul _ _ _
    _ = algebraMap ℚ R (1 / 2) • ((2 : R) • y) := by rw [h]
    _ = (algebraMap ℚ R (1 / 2) * (2 : R)) • y := (mul_smul _ _ _).symm
    _ = y := by rw [h1, one_smul]

/-- Symmetry of Cartan generators under a diagram involution:
`h_{τ i, r} = (-1)^{r + 1} h_{i, r}`. -/
theorem hGen_tau (hτ : LieAlgebra.IsDiagramInvolution C τ) (i : ι) (r : ℕ) :
    hGen (R := R) (C := C) (τ := τ) (ℏ := ℏ) (τ i) r = (-1 : R) ^ (r + 1) • hGen i r := by
  rcases r with _ | r
  · simp [hGen_zero_tau]
  · have h1 := bGen_bGen_rec (R := R) (C := C) (τ := τ) (ℏ := ℏ) i (τ i) r 0
    have h2 := bGen_bGen_rec (R := R) (C := C) (τ := τ) (ℏ := ℏ) (τ i) i 0 r
    have hlhs :
        comm (bGen (R := R) (C := C) (τ := τ) (ℏ := ℏ) i (r + 1)) (bGen (τ i) 0) -
          comm (bGen i r) (bGen (τ i) 1) =
        comm (bGen (R := R) (C := C) (τ := τ) (ℏ := ℏ) (τ i) 1) (bGen i r) -
          comm (bGen (τ i) 0) (bGen i (r + 1)) := by
      simp only [comm]; abel
    rw [hlhs, h2] at h1
    rw [hτ.tau_apply_tau] at h1
    simp only [↓reduceIte, zero_add, pow_zero, mul_one] at h1
    have hC : C (τ i) i = C i (τ i) := hτ.cartan_tau_left i i
    have hanti :
        anticomm (bGen (R := R) (C := C) (τ := τ) (ℏ := ℏ) (τ i) 0) (bGen i r) =
          anticomm (bGen i r) (bGen (τ i) 0) := by
      simp only [anticomm]; abel
    rw [hC, hanti, r.add_zero] at h1
    have h2h : ((2 : R) * (-1 : R) ^ r) •
          hGen (R := R) (C := C) (τ := τ) (ℏ := ℏ) (τ i) (r + 1) =
        (2 : R) • hGen i (r + 1) := (sub_right_inj.mp h1).symm
    have hmul : (-1 : R) ^ r • hGen (R := R) (C := C) (τ := τ) (ℏ := ℏ) (τ i) (r + 1) =
        hGen i (r + 1) := by
      apply smul_two_cancel (R := R)
      simpa only [smul_smul] using h2h
    calc
      hGen (R := R) (C := C) (τ := τ) (ℏ := ℏ) (τ i) (r + 1) =
          ((-1 : R) ^ r * (-1 : R) ^ r) • hGen (τ i) (r + 1) := by
        rw [← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
      _ = (-1 : R) ^ r • ((-1 : R) ^ r • hGen (τ i) (r + 1)) := mul_smul _ _ _
      _ = (-1 : R) ^ r • hGen i (r + 1) := by rw [hmul]
      _ = (-1 : R) ^ (r + 1 + 1) • hGen i (r + 1) := by
        rw [show r + 1 + 1 = r + 2 by rfl, pow_add, neg_one_sq, mul_one]

/-- Even-degree Cartan generators vanish at a fixed node `τ i = i`. -/
theorem hGen_even_eq_zero_of_fixed (hτ : LieAlgebra.IsDiagramInvolution C τ)
    {i : ι} (hi : τ i = i) (k : ℕ) :
    hGen (R := R) (C := C) (τ := τ) (ℏ := ℏ) i (2 * k) = 0 := by
  have h := hGen_tau (R := R) (C := C) (τ := τ) (ℏ := ℏ) hτ i (2 * k)
  rw [hi, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, neg_one_smul] at h
  apply smul_two_cancel (R := R) (x := hGen i (2 * k)) (y := 0)
  calc
    (2 : R) • hGen i (2 * k) = hGen i (2 * k) + hGen i (2 * k) := two_smul R _
    _ = -hGen i (2 * k) + hGen i (2 * k) := by conv_lhs => arg 1; rw [h]
    _ = 0 := neg_add_cancel _
    _ = (2 : R) • (0 : TwistedYangian R C τ ℏ) := (smul_zero _).symm

/-- The counit `TwistedYangian R C τ ℏ →ₐ[R] R` sending every generator `h_{i, r}` and `b_{i, r}`
to `0`. -/
def counit : TwistedYangian R C τ ℏ →ₐ[R] R :=
  lift (fun _ _ => (0 : R)) (fun _ _ => (0 : R))
    (fun _ _ _ _ => by simp [comm])
    (fun _ => by simp)
    (fun _ _ _ => by simp [comm])
    (fun _ _ _ => by simp [comm, anticomm])
    (fun _ _ _ _ => by simp [comm, anticomm])
    (fun _ _ _ _ => by simp [comm, anticomm])
    (fun _ _ _ _ _ => by simp [comm])
    (fun _ _ _ _ _ _ _ _ => by simp [comm])
    (fun _ _ _ _ _ _ _ => by simp [comm, anticomm])
    (fun _ _ _ _ _ => by simp [comm])

/-- Action of `counit` on `hGen i r`. -/
@[simp]
theorem counit_hGen (i : ι) (r : ℕ) :
    counit (R := R) (C := C) (τ := τ) (ℏ := ℏ) (hGen i r) = 0 :=
  lift_hGen _ _ _ _ _ _ _ _ _ _ _ _ i r

/-- Action of `counit` on `bGen i r`. -/
@[simp]
theorem counit_bGen (i : ι) (r : ℕ) :
    counit (R := R) (C := C) (τ := τ) (ℏ := ℏ) (bGen i r) = 0 :=
  lift_bGen _ _ _ _ _ _ _ _ _ _ _ _ i r

omit [Algebra ℚ R] in
private lemma comm_smul_left {A : Type*} [Ring A] [Algebra R A] (c : R) (x y : A) :
    comm (c • x) y = c • comm x y := by
  simp only [comm, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_sub]

omit [Algebra ℚ R] in
private lemma comm_smul_right {A : Type*} [Ring A] [Algebra R A] (c : R) (x y : A) :
    comm x (c • y) = c • comm x y := by
  simp only [comm, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_sub]

omit [Algebra ℚ R] in
private lemma anticomm_smul_left {A : Type*} [Ring A] [Algebra R A] (c : R) (x y : A) :
    anticomm (c • x) y = c • anticomm x y := by
  simp only [anticomm, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_add]

omit [Algebra ℚ R] in
private lemma anticomm_smul_right {A : Type*} [Ring A] [Algebra R A] (c : R) (x y : A) :
    anticomm x (c • y) = c • anticomm x y := by
  simp only [anticomm, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_add]

private def scalingHom (u : Rˣ) {ℏ₁ ℏ₂ : R} (hu : ℏ₁ = u • ℏ₂) :
    TwistedYangian R C τ ℏ₁ →ₐ[R] TwistedYangian R C τ ℏ₂ :=
  lift (fun i r => (u : R) ^ r • hGen i r) (fun i r => (u : R) ^ r • bGen i r)
    (fun i j r s => by
      rw [comm_smul_left, comm_smul_right, hGen_comm, smul_zero, smul_zero])
    (fun i => by simp [hGen_zero_tau])
    (fun i j r => by
      rw [pow_zero, one_smul, comm_smul_right, hGen_zero_bGen, smul_comm])
    (fun i j r => by
      rw [pow_one, comm_smul_left, comm_smul_right, smul_smul, ← pow_succ',
        hGen_one_bGen, smul_add, hu, Units.smul_def, pow_zero, one_smul, anticomm_smul_right]
      simp only [smul_smul]
      congr 1
      · congr 1; ring
      · congr 1; ring)
    (fun i j r s => by
      have hL1 : comm ((u : R) ^ (r + 2) • hGen (R := R) (C := C) (τ := τ) (ℏ := ℏ₂) i (r + 2))
          ((u : R) ^ s • bGen j s) =
          (u : R) ^ (r + s + 2) • comm (hGen i (r + 2)) (bGen j s) := by
        rw [comm_smul_left, comm_smul_right, smul_smul, ← pow_add]; congr 2; omega
      have hL2 : comm ((u : R) ^ r • hGen (R := R) (C := C) (τ := τ) (ℏ := ℏ₂) i r)
          ((u : R) ^ (s + 2) • bGen j (s + 2)) =
          (u : R) ^ (r + s + 2) • comm (hGen i r) (bGen j (s + 2)) := by
        rw [comm_smul_left, comm_smul_right, smul_smul, ← pow_add, ← add_assoc]
      rw [hL1, hL2, ← smul_sub, hGen_bGen_rec, smul_add, smul_add, anticomm_smul_left,
        anticomm_smul_right, anticomm_smul_left, anticomm_smul_right,
        comm_smul_left, comm_smul_right, hu, Units.smul_def]
      simp only [smul_smul]
      congr 1
      · congr 1
        · congr 1; ring
        · congr 1; ring
      · congr 1; ring)
    (fun i j r s => by
      have hL1 : comm ((u : R) ^ (r + 1) • bGen (R := R) (C := C) (τ := τ) (ℏ := ℏ₂) i (r + 1))
          ((u : R) ^ s • bGen j s) =
          (u : R) ^ (r + s + 1) • comm (bGen i (r + 1)) (bGen j s) := by
        rw [comm_smul_left, comm_smul_right, smul_smul, ← pow_add]; congr 2; omega
      have hL2 : comm ((u : R) ^ r • bGen (R := R) (C := C) (τ := τ) (ℏ := ℏ₂) i r)
          ((u : R) ^ (s + 1) • bGen j (s + 1)) =
          (u : R) ^ (r + s + 1) • comm (bGen i r) (bGen j (s + 1)) := by
        rw [comm_smul_left, comm_smul_right, smul_smul, ← pow_add, ← add_assoc]
      rw [hL1, hL2, ← smul_sub, bGen_bGen_rec, smul_sub, anticomm_smul_left, anticomm_smul_right,
        hu, Units.smul_def]
      simp only [smul_smul]
      congr 1
      · congr 1; ring
      · congr 1; ring)
    (fun i j r s hC => by
      rw [comm_smul_left, comm_smul_right, smul_smul, ← pow_add, bGen_bGen_zero i j r s hC,
        smul_comm])
    (fun i j k₁ k₂ r hC hj hi => by
      have h1 : comm ((u : R) ^ k₁ • bGen (R := R) (C := C) (τ := τ) (ℏ := ℏ₂) i k₁)
          (comm ((u : R) ^ k₂ • bGen i k₂) ((u : R) ^ r • bGen j r)) =
          (u : R) ^ (k₁ + k₂ + r) • comm (bGen i k₁) (comm (bGen i k₂) (bGen j r)) := by
        simp only [comm_smul_left, comm_smul_right, smul_smul, ← pow_add]
        congr 2; omega
      have h2 : comm ((u : R) ^ k₂ • bGen (R := R) (C := C) (τ := τ) (ℏ := ℏ₂) i k₂)
          (comm ((u : R) ^ k₁ • bGen i k₁) ((u : R) ^ r • bGen j r)) =
          (u : R) ^ (k₁ + k₂ + r) • comm (bGen i k₂) (comm (bGen i k₁) (bGen j r)) := by
        simp only [comm_smul_left, comm_smul_right, smul_smul, ← pow_add]
        congr 2; omega
      rw [h1, h2, ← smul_add, serre_nonfixed i j k₁ k₂ r hC hj hi, smul_zero])
    (fun i j k₁ k₂ r hC hi => by
      have h1 : comm ((u : R) ^ k₁ • bGen (R := R) (C := C) (τ := τ) (ℏ := ℏ₂) i k₁)
          (comm ((u : R) ^ k₂ • bGen i k₂) ((u : R) ^ r • bGen j r)) =
          (u : R) ^ (k₁ + k₂ + r) • comm (bGen i k₁) (comm (bGen i k₂) (bGen j r)) := by
        simp only [comm_smul_left, comm_smul_right, smul_smul, ← pow_add]
        congr 2; omega
      have h2 : comm ((u : R) ^ k₂ • bGen (R := R) (C := C) (τ := τ) (ℏ := ℏ₂) i k₂)
          (comm ((u : R) ^ k₁ • bGen i k₁) ((u : R) ^ r • bGen j r)) =
          (u : R) ^ (k₁ + k₂ + r) • comm (bGen i k₂) (comm (bGen i k₁) (bGen j r)) := by
        simp only [comm_smul_left, comm_smul_right, smul_smul, ← pow_add]
        congr 2; omega
      have h1u : ℏ₁ = (u : R) * ℏ₂ := hu.trans (Units.smul_def u ℏ₂)
      rw [h1, h2, ← smul_add, serre_fixed i j k₁ k₂ r hC hi, smul_sub]
      congr 1
      · rw [smul_comm ((u : R) ^ (k₁ + k₂ + r)) ((-1 : R) ^ k₁)]
        congr 1
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hp_lt : 2 * p + 1 ≤ k₁ + k₂ := by
          rw [Finset.mem_range] at hp
          omega
        rw [comm_smul_left, comm_smul_right, anticomm_smul_left, anticomm_smul_right, h1u]
        simp only [comm, anticomm, smul_sub, smul_add, smul_smul]
        have hexp1 : 2 * p + (k₁ + k₂ - 2 * p - 1) + (r + 1) = k₁ + k₂ + r := by omega
        have hexp2 : 2 * p + 1 + (k₁ + k₂ - 2 * p - 1) + r = k₁ + k₂ + r := by omega
        congr 1
        · congr 1
          · congr 1; rw [← hexp1, pow_add, pow_add, mul_pow]; ring
          · congr 1; rw [← hexp1, pow_add, pow_add, mul_pow]; ring
        · congr 1
          · congr 1; rw [← hexp2, pow_add, pow_add, pow_add, pow_one, mul_pow]; ring
          · congr 1; rw [← hexp2, pow_add, pow_add, pow_add, pow_one, mul_pow]; ring
      · by_cases hev : Even (k₁ + k₂)
        · simp only [hev, ↓reduceIte, smul_smul, h1u]
          congr 1
          rw [show k₁ + k₂ + r = (k₁ + k₂) + r by rfl, pow_add, mul_pow]
          ring
        · simp only [hev, ↓reduceIte, smul_zero])
    (fun i k₁ k₂ r hC => by
      have h1 : comm ((u : R) ^ k₁ • bGen (R := R) (C := C) (τ := τ) (ℏ := ℏ₂) i k₁)
          (comm ((u : R) ^ k₂ • bGen i k₂) ((u : R) ^ r • bGen (τ i) r)) =
          (u : R) ^ (k₁ + k₂ + r) • comm (bGen i k₁) (comm (bGen i k₂) (bGen (τ i) r)) := by
        simp only [comm_smul_left, comm_smul_right, smul_smul, ← pow_add]
        congr 2; omega
      have h2 : comm ((u : R) ^ k₂ • bGen (R := R) (C := C) (τ := τ) (ℏ := ℏ₂) i k₂)
          (comm ((u : R) ^ k₁ • bGen i k₁) ((u : R) ^ r • bGen (τ i) r)) =
          (u : R) ^ (k₁ + k₂ + r) • comm (bGen i k₂) (comm (bGen i k₁) (bGen (τ i) r)) := by
        simp only [comm_smul_left, comm_smul_right, smul_smul, ← pow_add]
        congr 2; omega
      rw [h1, h2, ← smul_add, serre_connected_tau i k₁ k₂ r hC, smul_comm, smul_add]
      congr 1; congr 1
      · rw [smul_comm ((u : R) ^ (k₁ + k₂ + r)) ((-1 : R) ^ k₁)]
        congr 1
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [Finset.mem_range] at hp
        have hexp : k₂ + p + (k₁ + r - p) = k₁ + k₂ + r := by omega
        rw [comm_smul_left, comm_smul_right]
        simp only [smul_smul]
        congr 1
        rw [← hexp, pow_add]; ring
      · rw [smul_comm ((u : R) ^ (k₁ + k₂ + r)) ((-1 : R) ^ k₂)]
        congr 1
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [Finset.mem_range] at hp
        have hexp : k₁ + p + (k₂ + r - p) = k₁ + k₂ + r := by omega
        rw [comm_smul_left, comm_smul_right]
        simp only [smul_smul]
        congr 1
        rw [← hexp, pow_add]; ring)

/-- Scaling isomorphism `TwistedYangian R C τ (u • ℏ) ≃ₐ[R] TwistedYangian R C τ ℏ` for a unit
`u : Rˣ`, mapping `h_{i, r} ↦ u^r h_{i, r}` and `b_{i, r} ↦ u^r b_{i, r}`. -/
def scalingEquiv (u : Rˣ) :
    TwistedYangian R C τ (u • ℏ) ≃ₐ[R] TwistedYangian R C τ ℏ :=
  AlgEquiv.ofAlgHom (scalingHom u rfl) (scalingHom u⁻¹ (inv_smul_smul u ℏ).symm)
    (by
      ext i r
      · simp [scalingHom, smul_smul, ← mul_pow]
      · simp [scalingHom, smul_smul, ← mul_pow])
    (by
      ext i r
      · simp [scalingHom, smul_smul, ← mul_pow]
      · simp [scalingHom, smul_smul, ← mul_pow])

/-- Action of `scalingEquiv u` on `hGen i r`. -/
@[simp]
theorem scalingEquiv_hGen (u : Rˣ) (i : ι) (r : ℕ) :
    scalingEquiv (R := R) (C := C) (τ := τ) (ℏ := ℏ) u (hGen i r) = (u : R) ^ r • hGen i r := by
  simp [scalingEquiv, scalingHom]

/-- Action of `scalingEquiv u` on `bGen i r`. -/
@[simp]
theorem scalingEquiv_bGen (u : Rˣ) (i : ι) (r : ℕ) :
    scalingEquiv (R := R) (C := C) (τ := τ) (ℏ := ℏ) u (bGen i r) = (u : R) ^ r • bGen i r := by
  simp [scalingEquiv, scalingHom]

/-- Action of `(scalingEquiv u).symm` on `hGen i r`. -/
@[simp]
theorem scalingEquiv_symm_hGen (u : Rˣ) (i : ι) (r : ℕ) :
    (scalingEquiv (R := R) (C := C) (τ := τ) (ℏ := ℏ) u).symm (hGen i r) =
      ((u⁻¹ : Rˣ) : R) ^ r • hGen i r := by
  simp [scalingEquiv, scalingHom]

/-- Action of `(scalingEquiv u).symm` on `bGen i r`. -/
@[simp]
theorem scalingEquiv_symm_bGen (u : Rˣ) (i : ι) (r : ℕ) :
    (scalingEquiv (R := R) (C := C) (τ := τ) (ℏ := ℏ) u).symm (bGen i r) =
      ((u⁻¹ : Rˣ) : R) ^ r • bGen i r := by
  simp [scalingEquiv, scalingHom]

end StructureAndSymmetry

private def sl2HMat (R : Type*) [Ring R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun a b => if a = b then (if a = 0 then 1 else -1) else 0

private def sl2EMat (R : Type*) [Ring R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun a b => if a = 0 ∧ b = 1 then 1 else 0

private def sl2FMat (R : Type*) [Ring R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun a b => if a = 1 ∧ b = 0 then 1 else 0

private lemma sl2HMat_comm_sl2EMat (R : Type*) [CommRing R] :
    comm (sl2HMat R) (sl2EMat R) = (2 : R) • sl2EMat R := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [comm, sl2HMat, sl2EMat, Matrix.mul_apply, one_add_one_eq_two]

private lemma sl2HMat_anticomm_sl2EMat (R : Type*) [CommRing R] :
    anticomm (sl2HMat R) (sl2EMat R) = 0 := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [anticomm, sl2HMat, sl2EMat, Matrix.mul_apply]

private lemma sl2HMat_comm_sl2FMat (R : Type*) [CommRing R] :
    comm (sl2HMat R) (sl2FMat R) = -(2 : R) • sl2FMat R := by
  ext a b; fin_cases a <;> fin_cases b
  · simp [comm, sl2HMat, sl2FMat, Matrix.mul_apply]
  · simp [comm, sl2HMat, sl2FMat, Matrix.mul_apply]
  · suffices (-1 - 1 : R) = -2 by
      simpa [comm, sl2HMat, sl2FMat, Matrix.mul_apply] using this
    rw [sub_eq_add_neg, ← neg_add, one_add_one_eq_two]
  · simp [comm, sl2HMat, sl2FMat, Matrix.mul_apply]

private lemma sl2HMat_anticomm_sl2FMat (R : Type*) [CommRing R] :
    anticomm (sl2HMat R) (sl2FMat R) = 0 := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [anticomm, sl2HMat, sl2FMat, Matrix.mul_apply]

private lemma sl2EMat_comm_sl2FMat (R : Type*) [CommRing R] :
    comm (sl2EMat R) (sl2FMat R) = sl2HMat R := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [comm, sl2EMat, sl2FMat, sl2HMat, Matrix.mul_apply]

private lemma sl2FMat_comm_sl2EMat (R : Type*) [CommRing R] :
    comm (sl2FMat R) (sl2EMat R) = -sl2HMat R := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [comm, sl2EMat, sl2FMat, sl2HMat, Matrix.mul_apply]

private lemma sl2EMat_anticomm_self (R : Type*) [CommRing R] :
    anticomm (sl2EMat R) (sl2EMat R) = 0 := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [anticomm, sl2EMat, Matrix.mul_apply]

private lemma sl2FMat_anticomm_self (R : Type*) [CommRing R] :
    anticomm (sl2FMat R) (sl2FMat R) = 0 := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [anticomm, sl2FMat, Matrix.mul_apply]

private lemma smul_half_two_eq_one (R : Type*) [CommRing R] [Algebra ℚ R] :
    algebraMap ℚ R (1 / 2) * (2 : R) = 1 := by
  rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]
  norm_num

section Witnesses

variable {R : Type*} [CommRing R] [Algebra ℚ R] {ι : Type*} [DecidableEq ι]
variable {C : Matrix ι ι ℤ} {τ : Equiv.Perm ι} {ℏ : R}

/-- Positive witness: `TwistedYangian R C τ ℏ` is nontrivial whenever `R` is nontrivial. -/
theorem nontrivial_twistedYangian [Nontrivial R] :
    Nontrivial (TwistedYangian R C τ ℏ) :=
  (counit (R := R) (C := C) (τ := τ) (ℏ := ℏ)).domain_nontrivial

/-- Non-vanishing of `hGen i₀ 0` when `τ i₀ ≠ i₀` and `C i₀ (τ i₀) ≠ 0`, witnessed by a
1-dimensional character sending `b_{j, r} ↦ 0`. -/
theorem hGen_zero_ne_zero_of_ne_tau [Nontrivial R]
    (hτ : LieAlgebra.IsDiagramInvolution C τ) {i₀ : ι} (hi₀ : τ i₀ ≠ i₀)
    (hC : C i₀ (τ i₀) ≠ 0) :
    hGen (R := R) (C := C) (τ := τ) (ℏ := ℏ) i₀ 0 ≠ 0 := by
  let hg : ι → ℕ → R := fun i r => match r with
    | 0 => if i = i₀ then 1 else if i = τ i₀ then -1 else 0
    | _ + 1 => 0
  let φ : TwistedYangian R C τ ℏ →ₐ[R] R :=
    lift hg (fun _ _ => 0)
      (fun i j r s => by simp [comm, mul_comm])
      (fun i => by
        dsimp only [hg]
        by_cases h1 : i = i₀
        · subst h1; simp [hi₀]
        · by_cases h2 : i = τ i₀
          · subst h2; simp [hi₀, hτ.tau_apply_tau]
          · have ht1 : τ i ≠ i₀ := fun h => h2 (by rw [← h, hτ.tau_apply_tau])
            have ht2 : τ i ≠ τ i₀ := fun h => h1 (τ.injective h)
            simp [h1, h2, ht1, ht2])
      (fun _ _ _ => by simp [comm])
      (fun _ _ _ => by simp [comm, anticomm])
      (fun _ _ _ _ => by simp [comm, anticomm])
      (fun _ _ _ _ => by simp [comm, anticomm, hg])
      (fun i j r s hCij => by
        rcases r with _ | r <;> rcases s with _ | s
        · split_ifs with hτij
          · subst hτij
            dsimp only [hg]
            have h1 : τ i ≠ i₀ := by
              intro h
              have : i = τ i₀ := by rw [← h, hτ.tau_apply_tau]
              subst this
              exact hC (by simpa only [← hτ.cartan_tau_left, hτ.tau_apply_tau] using hCij)
            have h2 : τ i ≠ τ i₀ := fun h => hC (by rwa [τ.injective h] at hCij)
            simp [comm, h1, h2]
          · simp [comm]
        · simp [comm, hg]
        · simp [comm, hg]
        · simp [comm, hg])
      (fun _ _ _ _ _ _ _ _ => by simp [comm])
      (fun _ _ _ _ _ _ _ => by split_ifs <;> simp [comm, anticomm])
      (fun _ _ _ _ _ => by simp [comm])
  intro hzero
  have hmap := congrArg φ hzero
  rw [map_zero] at hmap
  have hval : φ (hGen i₀ 0) = 1 := by simp [φ, hg]
  rw [hval] at hmap
  exact one_ne_zero hmap

/-- Non-vanishing of `hGen i₀ 0` when `τ i₀ ≠ i₀`, `C i₀ (τ i₀) = 0`, `C i₀ i₀ ≠ 0`, every
`i ∉ {i₀, τ i₀}` satisfies `C i i₀ = C (τ i) i₀`, and no fixed node is adjacent to `i₀`
(`∀ i, τ i = i → C i i₀ ≠ -1`), witnessed by a 2×2 `sl₂` matrix representation. -/
theorem hGen_zero_ne_zero_of_orth_pair [Nontrivial R]
    (hτ : LieAlgebra.IsDiagramInvolution C τ) {i₀ : ι} (hi₀ : τ i₀ ≠ i₀)
    (hC0 : C i₀ (τ i₀) = 0) (hCdiag : C i₀ i₀ ≠ 0)
    (hCorth : ∀ i, i ≠ i₀ → i ≠ τ i₀ → C i i₀ = C (τ i) i₀)
    (hCfix : ∀ i, τ i = i → C i i₀ ≠ -1) :
    hGen (R := R) (C := C) (τ := τ) (ℏ := ℏ) i₀ 0 ≠ 0 := by
  let α : ι → R := fun i => ((C i i₀ - C (τ i) i₀ : ℤ) : R)
  let a : R := (C i₀ i₀ : R)
  let half : R := algebraMap ℚ R (1 / 2)
  have hα_tau : ∀ i, α (τ i) = -α i := fun i => by
    simp only [α, hτ.tau_apply_tau, Int.cast_sub, neg_sub]
  have hα_orth : ∀ i, i ≠ i₀ → i ≠ τ i₀ → α i = 0 := fun i h1 h2 => by
    simp only [α, hCorth i h1 h2, sub_self, Int.cast_zero]
  have hCi0 : C (τ i₀) i₀ = 0 := by rw [hτ.cartan_tau_left, hC0]
  have hα_i0 : α i₀ = a := by simp [α, a, hCi0]
  have hα_ti0 : α (τ i₀) = -a := by rw [hα_tau, hα_i0]
  have h2half : half * (2 : R) = 1 := smul_half_two_eq_one R
  let hg : ι → ℕ → Matrix (Fin 2) (Fin 2) R := fun i r => match r with
    | 0 => (half * α i) • sl2HMat R
    | _ + 1 => 0
  let bg : ι → ℕ → Matrix (Fin 2) (Fin 2) R := fun i r => match r with
    | 0 => if i = i₀ then sl2EMat R else if i = τ i₀ then -(half * a) • sl2FMat R else 0
    | _ + 1 => 0
  have hhg_zero : ∀ x m, x ≠ i₀ → x ≠ τ i₀ → hg x m = 0 := fun x m hx1 hx2 => by
    rcases m with _ | m
    · simp [hg, hα_orth x hx1 hx2]
    · simp [hg]
  have hbg_zero : ∀ x m, x ≠ i₀ → x ≠ τ i₀ → bg x m = 0 := fun x m hx1 hx2 => by
    rcases m with _ | m
    · simp [bg, hx1, hx2]
    · simp [bg]
  have hEF : comm (sl2EMat R) (-(half * a) • sl2FMat R) = -(half * a) • sl2HMat R := by
    rw [comm_smul_right, sl2EMat_comm_sl2FMat]
  have hFE : comm (-(half * a) • sl2FMat R) (sl2EMat R) = (half * a) • sl2HMat R := by
    rw [comm_smul_left, sl2FMat_comm_sl2EMat, smul_neg, neg_smul, neg_neg]
  let φ : TwistedYangian R C τ ℏ →ₐ[R] Matrix (Fin 2) (Fin 2) R :=
    lift hg bg
      (fun i j r s => by
        rcases r with _ | r <;> rcases s with _ | s
        · simp [hg, comm, smul_smul, mul_comm]
        · simp [hg, comm]
        · simp [hg, comm]
        · simp [hg, comm])
      (fun i => by simp [hg, hα_tau, neg_smul])
      (fun i j r => by
        rcases r with _ | r
        · dsimp only [hg, bg]
          split_ifs with h1 h2
          · subst h1
            rw [comm_smul_left, sl2HMat_comm_sl2EMat, smul_smul,
              show half * α i * 2 = α i by
                rw [mul_assoc, mul_comm (α i) 2, ← mul_assoc, h2half, one_mul]]
          · subst h2
            rw [comm_smul_left, comm_smul_right, sl2HMat_comm_sl2FMat]
            simp only [smul_smul]
            congr 1
            rw [← hτ.cartan_tau_left, hτ.cartan_tau_apply]
            simp only [α, Int.cast_sub]
            calc
              half * (↑(C i i₀) - ↑(C (τ i) i₀)) * (-(half * a) * -(2 : R)) =
                  (half * (2 : R)) * (↑(C i i₀) - ↑(C (τ i) i₀)) * (half * a) := by ring
              _ = (↑(C i i₀) - ↑(C (τ i) i₀)) * (half * a) := by rw [h2half, one_mul]
              _ = (↑(C (τ i) i₀) - ↑(C i i₀)) * -(half * a) := by ring
          · simp [comm]
        · simp [comm, bg])
      (fun i j r => by
        have hanti : anticomm (hg i 0) (bg j r) = 0 := by
          rcases r with _ | r
          · dsimp only [hg, bg]
            split_ifs
            · rw [anticomm_smul_left, sl2HMat_anticomm_sl2EMat, smul_zero]
            · rw [anticomm_smul_left, anticomm_smul_right, sl2HMat_anticomm_sl2FMat,
                smul_zero, smul_zero]
            · simp [anticomm]
          · simp [anticomm, bg]
        have hlhs : comm (hg i 1) (bg j r) = 0 := by simp [hg, comm]
        have hrhs : bg j (r + 1) = 0 := by simp [bg]
        rw [hlhs, hrhs, hanti, smul_zero, smul_zero, add_zero])
      (fun i j r s => by
        have h3 : ((C i j * C (τ i) j : ℤ) : R) • comm (hg i r) (bg j s) = 0 := by
          rcases r with _ | r <;> rcases s with _ | s
          · by_cases hj1 : j = i₀
            · rw [hj1]
              by_cases hi1 : i = i₀
              · simp [hi1, hCi0]
              · by_cases hi2 : i = τ i₀
                · simp [hi2, hCi0]
                · simp [hg, hα_orth i hi1 hi2, comm]
            · by_cases hj2 : j = τ i₀
              · rw [hj2]
                by_cases hi1 : i = i₀
                · simp [hi1, hC0]
                · by_cases hi2 : i = τ i₀
                  · simp [hi2, hτ.tau_apply_tau, hC0]
                  · simp [hg, hα_orth i hi1 hi2, comm]
              · rw [hbg_zero j 0 hj1 hj2]; simp [comm]
          · simp [comm, bg]
          · simp [comm, hg]
          · simp [comm, hg]
        have h3' : (algebraMap ℚ R (1 / 4) * ((C i j * C (τ i) j : ℤ) : R) * ℏ ^ 2) •
            comm (hg i r) (bg j s) = 0 := by
          rw [show algebraMap ℚ R (1 / 4) * ((C i j * C (τ i) j : ℤ) : R) * ℏ ^ 2 =
            (algebraMap ℚ R (1 / 4) * ℏ ^ 2) * ((C i j * C (τ i) j : ℤ) : R) by ring,
            mul_smul, h3, smul_zero]
        simpa [hg, bg, comm, anticomm] using h3'.symm)
      (fun i j r s => by
        have hanti : (C i j : R) • anticomm (bg i r) (bg j s) = 0 := by
          rcases r with _ | r <;> rcases s with _ | s
          · by_cases hi1 : i = i₀
            · by_cases hj1 : j = i₀
              · rw [hi1, hj1]
                simp only [bg, ↓reduceIte, sl2EMat_anticomm_self, smul_zero]
              · by_cases hj2 : j = τ i₀
                · simp [hi1, hj2, hC0]
                · rw [hbg_zero j 0 hj1 hj2]; simp [anticomm]
            · by_cases hi2 : i = τ i₀
              · by_cases hj1 : j = i₀
                · simp [hi2, hj1, hCi0]
                · by_cases hj2 : j = τ i₀
                  · rw [hi2, hj2]
                    simp only [bg, hi₀, ↓reduceIte, anticomm_smul_left, anticomm_smul_right,
                      sl2FMat_anticomm_self, smul_zero]
                  · simp [bg, hj1, hj2, anticomm]
              · simp [bg, hi1, hi2, anticomm]
          · simp [anticomm, bg]
          · simp [anticomm, bg]
          · simp [anticomm, bg]
        have h1 : (algebraMap ℚ R (1 / 2) * (C i j : R) * ℏ) • anticomm (bg i r) (bg j s) =
            0 := by
          rw [show algebraMap ℚ R (1 / 2) * (C i j : R) * ℏ =
            (algebraMap ℚ R (1 / 2) * ℏ) * (C i j : R) by ring, mul_smul, hanti, smul_zero]
        rw [h1, zero_sub]
        have hlhs : comm (bg i (r + 1)) (bg j s) - comm (bg i r) (bg j (s + 1)) = 0 := by
          simp [bg, comm]
        have hrhs : hg j (r + s + 1) = 0 := by simp [hg]
        rw [hlhs, hrhs, smul_zero, neg_zero])
      (fun i j r s _ => by
        rcases r with _ | r <;> rcases s with _ | s
        · by_cases hτij : τ i = j
          · rw [← hτij]
            by_cases hi1 : i = i₀
            · rw [hi1]
              simp only [bg, hg, ↓reduceIte, hi₀, pow_zero, one_smul]
              rw [hEF, hα_ti0, mul_neg, neg_smul]
            · by_cases hi2 : i = τ i₀
              · rw [hi2, hτ.tau_apply_tau]
                simp only [bg, hg, hi₀, ↓reduceIte, pow_zero, one_smul, hFE, hα_i0]
              · have hti1 : τ i ≠ i₀ := fun h => hi2 (by rw [← h, hτ.tau_apply_tau])
                have hti2 : τ i ≠ τ i₀ := fun h => hi1 (τ.injective h)
                rw [hbg_zero i 0 hi1 hi2, hbg_zero (τ i) 0 hti1 hti2,
                  hhg_zero (τ i) 0 hti1 hti2]
                simp [comm]
          · simp only [ite_eq_right_iff.mpr fun h => absurd h hτij, zero_smul]
            by_cases hi1 : i = i₀
            · by_cases hj1 : j = i₀
              · simp [bg, hi1, hj1, comm]
              · have hj2 : j ≠ τ i₀ := fun h => hτij (by rw [hi1, h])
                simp [bg, hj1, hj2, comm]
            · by_cases hi2 : i = τ i₀
              · by_cases hj2 : j = τ i₀
                · simp [bg, hi2, hj2, comm]
                · have hj1 : j ≠ i₀ := fun h => hτij (by rw [hi2, hτ.tau_apply_tau, h])
                  simp [bg, hj1, hj2, comm]
              · simp [bg, hi1, hi2, comm]
        · simp [comm, bg, hg]
        · simp [comm, bg, hg]
        · simp [comm, bg, hg])
      (fun i j k₁ k₂ r _ hj _ => by
        rcases k₁ with _ | k₁ <;> rcases k₂ with _ | k₂ <;> rcases r with _ | r
        · by_cases hi1 : i = i₀
          · have hj2 : j ≠ τ i₀ := by rwa [← hi1]
            by_cases hj1 : j = i₀
            · simp [bg, hi1, hj1, comm]
            · simp [bg, hj1, hj2, comm]
          · by_cases hi2 : i = τ i₀
            · have hj1 : j ≠ i₀ := fun h => hj (by rw [h, hi2, hτ.tau_apply_tau])
              by_cases hj2 : j = τ i₀
              · simp [bg, hi2, hj2, comm]
              · simp [bg, hj1, hj2, comm]
            · simp [bg, hi1, hi2, comm]
        · simp [comm, bg]
        · simp [comm, bg]
        · simp [comm, bg]
        · simp [comm, bg]
        · simp [comm, bg]
        · simp [comm, bg]
        · simp [comm, bg])
      (fun i j k₁ k₂ r hC hi => by
        have hi1 : i ≠ i₀ := fun h => hi₀ (by rw [← h, hi])
        have hi2 : i ≠ τ i₀ := fun h => hi₀ (by
          have hti : τ i = i := hi
          rw [h, hτ.tau_apply_tau] at hti
          exact hti.symm)
        have hj1 : j ≠ i₀ := fun h => hCfix i hi (by rwa [← h])
        have hj2 : j ≠ τ i₀ := fun h => by
          have hC' : C i (τ i₀) = C i i₀ := by
            conv_lhs => rw [← hi, hτ.cartan_tau_apply]
          exact hCfix i hi (by rw [← hC', ← h, hC])
        simp only [hbg_zero i k₁ hi1 hi2, hbg_zero i k₂ hi1 hi2, hbg_zero j r hj1 hj2,
          comm, mul_zero, sub_zero, add_zero, smul_zero, ite_self]
        symm
        apply smul_eq_zero_of_right
        apply Finset.sum_eq_zero
        intro p _
        simp [hhg_zero i _ hi1 hi2])
      (fun i k₁ k₂ r hCτ => by
        have hi1 : i ≠ i₀ := fun h => by rw [h, hC0] at hCτ; exact absurd hCτ (by decide)
        have hi2 : i ≠ τ i₀ := fun h => by
          have hCτ' : C (τ i₀) i₀ = -1 := by simpa [h, hτ.tau_apply_tau] using hCτ
          omega
        have hti1 : τ i ≠ i₀ := fun h => hi2 (by rw [← h, hτ.tau_apply_tau])
        have hti2 : τ i ≠ τ i₀ := fun h => hi1 (τ.injective h)
        simp only [hbg_zero i k₁ hi1 hi2, hbg_zero i k₂ hi1 hi2, hbg_zero (τ i) r hti1 hti2,
          comm, mul_zero, sub_zero, add_zero]
        have hs1 : ∑ p ∈ Finset.range (k₁ + r + 1),
            algebraMap ℚ R ((1 / 3 : ℚ) ^ p) •
              (bg i (k₂ + p) * hg (τ i) (k₁ + r - p) -
                hg (τ i) (k₁ + r - p) * bg i (k₂ + p)) = 0 :=
          Finset.sum_eq_zero fun p _ => by simp [hhg_zero (τ i) _ hti1 hti2]
        have hs2 : ∑ p ∈ Finset.range (k₂ + r + 1),
            algebraMap ℚ R ((1 / 3 : ℚ) ^ p) •
              (bg i (k₁ + p) * hg (τ i) (k₂ + r - p) -
                hg (τ i) (k₂ + r - p) * bg i (k₁ + p)) = 0 :=
          Finset.sum_eq_zero fun p _ => by simp [hhg_zero (τ i) _ hti1 hti2]
        rw [hs1, hs2, smul_zero, smul_zero, add_zero, smul_zero])
  intro hzero
  have hmap := congrArg φ hzero
  rw [map_zero] at hmap
  have hval : φ (hGen i₀ 0) = (half * a) • sl2HMat R := by simp [φ, hg, hα_i0]
  rw [hval] at hmap
  have hne : (half * a) • sl2HMat R ≠ 0 := by
    intro hz
    have h00 := congrFun (congrFun hz 0) 0
    simp only [sl2HMat, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      Matrix.zero_apply, ↓reduceIte, mul_one] at h00
    have ha0 : a = 0 := by
      calc
        a = (2 : R) * (half * a) := by
          rw [← mul_assoc, mul_comm (2 : R) half, h2half, one_mul]
        _ = 0 := by rw [h00, mul_zero]
    have hq : (C i₀ i₀ : ℚ) = 0 :=
      (algebraMap ℚ R).injective (by simpa [a] using ha0)
    exact hCdiag (Int.cast_eq_zero.mp hq)
  exact hne hmap

end Witnesses

end Yangian.DrinfeldTwisted

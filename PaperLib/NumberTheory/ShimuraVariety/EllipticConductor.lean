/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import Mathlib.FieldTheory.Finite.Basic

/-!
# Local Elliptic Conductors, Ordinary Inertia, and Inertia Image Arguments

This module formalizes local reduction types, tame elliptic and Artin conductor exponents,
Kraus's tame conductor defect, Serre's local conductor exponent, upper-triangular inertia
representations, ordinary characteristic-$p$ order and quotient laws, and inertia image
cardinality non-isomorphism arguments, all proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

- **Local reduction types and conductor exponents** (`PaperLib.EllipticGaloisRep.ReductionType`):
  `tameEllipticConductorExp`, `tameArtinConductorExp` ($2 - \dim(V^{I_v})$), the signed
  `ℤ`-valued `krausConductorDefect` avoiding truncated subtraction, and Serre's local conductor
  exponent `serreConductorExp`, together with upper bounds, vanishing characterizations, and
  general prime-shift divisibility laws.
- **Upper-triangular inertia representations**
  (`PaperLib.EllipticGaloisRep.IsUpperTriangularInertiaRep`): the unipotent transvection
  homomorphism `upperTriangularTransvection`, matrix-entry power formulas, Fermat's little theorem
  for diagonal characters over $\mathbb{Z}/p\mathbb{Z}$, factorization of $\ker(\psi)$ through
  transvections (`IsUpperTriangularInertiaRep.kerCharHom`), exact order $p$ for nonsplit
  unipotent elements in prime characteristic $p$, and quotient non-triviality/cardinality bounds.
- **Inertia image equivalences and divisibility obstructions**
  (`PaperLib.EllipticGaloisRep.inertiaRangeMulEquiv`): preservation of `Nat.card` under
  intertwining group isomorphisms (`inertia_range_natCard_eq`), divisibility non-isomorphism
  criteria against local potential-good-reduction bounds dividing $24$, and direct ordinary
  characteristic-$p$ non-isomorphism theorems.

## Main declarations

- `PaperLib.EllipticGaloisRep.ReductionType`,
  `PaperLib.EllipticGaloisRep.tameEllipticConductorExp`,
  `PaperLib.EllipticGaloisRep.tameArtinConductorExp`,
  `PaperLib.EllipticGaloisRep.krausConductorDefect`,
  `PaperLib.EllipticGaloisRep.krausConductorDefect_eq_zero_iff`
- `PaperLib.EllipticGaloisRep.serreConductorExp`,
  `PaperLib.EllipticGaloisRep.serreConductorExp_le_two`,
  `PaperLib.EllipticGaloisRep.serreConductorExp_eq_zero_iff`,
  `PaperLib.EllipticGaloisRep.serreConductorExp_additive_of_pos_of_lt`,
  `PaperLib.EllipticGaloisRep.prime_dvd_mul_add_prime_mul_iff`,
  `PaperLib.EllipticGaloisRep.serreConductorExp_multiplicative_mul_add_prime`
- `PaperLib.EllipticGaloisRep.IsUpperTriangularInertiaRep`,
  `PaperLib.EllipticGaloisRep.upperTriangularTransvection`,
  `PaperLib.EllipticGaloisRep.IsUpperTriangularInertiaRep.char_left_eq_one_of_pow_prime_eq_one`,
  `PaperLib.EllipticGaloisRep.IsUpperTriangularInertiaRep.char_right_eq_one_of_pow_prime_eq_one`,
  `PaperLib.EllipticGaloisRep.IsUpperTriangularInertiaRep.char_left_eq_one_of_card_range`,
  `PaperLib.EllipticGaloisRep.IsUpperTriangularInertiaRep.pow_char_eq_one_of_char_eq_one`,
  `PaperLib.EllipticGaloisRep.IsUpperTriangularInertiaRep.kerCharHom`,
  `PaperLib.EllipticGaloisRep.IsUpperTriangularInertiaRep.orderOf_eq_prime_of_char_eq_one`,
  `PaperLib.EllipticGaloisRep.IsUpperTriangularInertiaRep.prime_dvd_natCard_range_of_nonsplit`,
  `PaperLib.EllipticGaloisRep.IsUpperTriangularInertiaRep.one_lt_card_quotient_of_ker_le`
- `PaperLib.EllipticGaloisRep.not_dvd_two_pow_mul_three_pow_of_prime_ge_five`,
  `PaperLib.EllipticGaloisRep.not_dvd_24_of_prime_ge_five`,
  `PaperLib.EllipticGaloisRep.inertiaRangeMulEquiv`,
  `PaperLib.EllipticGaloisRep.inertia_range_natCard_eq`,
  `PaperLib.EllipticGaloisRep.not_isomorphic_of_inertia_dvd_of_not_dvd`,
  `PaperLib.EllipticGaloisRep.not_isomorphic_of_inertia_prime_dvd_of_dvd_24`,
  `PaperLib.EllipticGaloisRep.not_isomorphic_of_ordinary_nonsplit_of_dvd_24`

## References

- J.-P. Serre, *Sur les représentations modulaires de degré 2 de $\mathrm{Gal}(\bar{\mathbb{Q}}/
  \mathbb{Q})$*, Duke Math. J. 54 (1987), no. 1, 179–230. DOI: `10.1215/s0012-7094-87-05413-5`.
- A. Kraus, *Sur le défaut de semi-stabilité des courbes elliptiques à réduction additive*,
  Manuscripta Math. 69 (1990), no. 4, 353–385.
- N. Freitas, B. V. Le Hung, and S. Siksek, *Elliptic curves over real quadratic fields are
  modular*, Invent. Math. 201 (2015), no. 1, 159–206. DOI: `10.1007/s00222-014-0550-z`.
- J. H. Silverman, *The Arithmetic of Elliptic Curves*, Graduate Texts in Mathematics 106,
  Springer, New York, 2009. DOI: `10.1007/978-0-387-09494-6`.
- F. Diamond and J. Shurman, *A First Course in Modular Forms*, Graduate Texts in Mathematics 228,
  Springer, New York, 2005. DOI: `10.1007/978-0-387-27226-9`.
-/

public section

namespace PaperLib.EllipticGaloisRep

section ReductionAndConductor

/-- Local reduction type of an elliptic curve at a non-archimedean place. -/
inductive ReductionType : Type
  /-- Good reduction of the elliptic curve at the non-archimedean place. -/
  | good : ReductionType
  /-- Multiplicative (split or non-split) reduction of the elliptic curve at the place. -/
  | multiplicative : ReductionType
  /-- Additive (potentially good or potentially multiplicative) reduction at the place. -/
  | additive : ReductionType
  deriving DecidableEq

/-- Default local reduction type (`PaperLib.EllipticGaloisRep.ReductionType.good`) witnessing
`Inhabited`. -/
instance instInhabitedReductionType : Inhabited ReductionType := ⟨.good⟩

/-- There are at least two distinct local reduction types
(`PaperLib.EllipticGaloisRep.ReductionType.good` and `.multiplicative`). -/
instance instNontrivialReductionType : Nontrivial ReductionType :=
  ⟨⟨.good, .multiplicative, nofun⟩⟩

/-- Tame local conductor exponent of an elliptic curve with reduction type `red`: $0$ for good
reduction, $1$ for multiplicative reduction, and $2$ for additive reduction. -/
@[expose]
def tameEllipticConductorExp (red : ReductionType) : ℕ :=
  match red with
  | .good => 0
  | .multiplicative => 1
  | .additive => 2

/-- Definitional unfolding of `PaperLib.EllipticGaloisRep.tameEllipticConductorExp`. -/
theorem tameEllipticConductorExp_def (red : ReductionType) :
    tameEllipticConductorExp red =
      match red with
      | .good => 0
      | .multiplicative => 1
      | .additive => 2 :=
  rfl

/-- At a place of good reduction, the tame elliptic conductor exponent is $0$. -/
@[simp, grind =]
lemma tameEllipticConductorExp_good : tameEllipticConductorExp .good = 0 :=
  rfl

/-- At a place of multiplicative reduction, the tame elliptic conductor exponent is $1$. -/
@[simp, grind =]
lemma tameEllipticConductorExp_multiplicative : tameEllipticConductorExp .multiplicative = 1 :=
  rfl

/-- At a place of additive reduction, the tame elliptic conductor exponent is $2$. -/
@[simp, grind =]
lemma tameEllipticConductorExp_additive : tameEllipticConductorExp .additive = 2 :=
  rfl

/-- The tame elliptic conductor exponent is at most $2$. -/
theorem tameEllipticConductorExp_le_two (red : ReductionType) :
    tameEllipticConductorExp red ≤ 2 := by
  cases red <;> decide

/-- The tame elliptic conductor exponent vanishes if and only if the reduction is good. -/
theorem tameEllipticConductorExp_eq_zero_iff (red : ReductionType) :
    tameEllipticConductorExp red = 0 ↔ red = .good := by
  cases red <;> decide

/-- Tame Artin conductor exponent $\mathrm{codim}(V^{I_v}) = 2 - \dim(V^{I_v})$ of a
two-dimensional Galois representation with inertia-invariant subspace dimension
`invDim` $\in \{0, 1, 2\}$. -/
@[expose]
def tameArtinConductorExp (invDim : ℕ) : ℕ :=
  2 - invDim

/-- Definitional unfolding of `PaperLib.EllipticGaloisRep.tameArtinConductorExp`. -/
theorem tameArtinConductorExp_def (invDim : ℕ) :
    tameArtinConductorExp invDim = 2 - invDim :=
  rfl

/-- When inertia acts trivially ($\dim(V^{I_v}) = 2$), the tame Artin conductor exponent is $0$. -/
@[simp, grind =]
lemma tameArtinConductorExp_two : tameArtinConductorExp 2 = 0 :=
  rfl

/-- When $\dim(V^{I_v}) = 1$ (tamely ramified Steinberg case), the tame Artin conductor exponent
is $1$. -/
@[simp, grind =]
lemma tameArtinConductorExp_one : tameArtinConductorExp 1 = 1 :=
  rfl

/-- When $V^{I_v} = 0$ ($\dim(V^{I_v}) = 0$), the tame Artin conductor exponent is $2$. -/
@[simp, grind =]
lemma tameArtinConductorExp_zero : tameArtinConductorExp 0 = 2 :=
  rfl

/-- The tame Artin conductor exponent of a two-dimensional representation is at most $2$. -/
theorem tameArtinConductorExp_le_two (invDim : ℕ) :
    tameArtinConductorExp invDim ≤ 2 := by
  simp only [tameArtinConductorExp_def]
  omega

/-- The tame Artin conductor exponent $2 - d$ vanishes if and only if $2 \le d$. -/
theorem tameArtinConductorExp_eq_zero_iff_two_le (invDim : ℕ) :
    tameArtinConductorExp invDim = 0 ↔ 2 ≤ invDim := by
  simp only [tameArtinConductorExp_def]
  omega

/-- For an invariant-subspace dimension $d \le 2$, the tame Artin conductor exponent vanishes if
and only if $d = 2$ (unramified representation). -/
theorem tameArtinConductorExp_eq_zero_iff {invDim : ℕ} (hinv : invDim ≤ 2) :
    tameArtinConductorExp invDim = 0 ↔ invDim = 2 := by
  simp only [tameArtinConductorExp_def]
  omega

/-- The tame Artin conductor exponent equals $1$ if and only if $\dim(V^{I_v}) = 1$. -/
theorem tameArtinConductorExp_eq_one_iff (invDim : ℕ) :
    tameArtinConductorExp invDim = 1 ↔ invDim = 1 := by
  simp only [tameArtinConductorExp_def]
  omega

/-- Signed tame Kraus conductor defect $\delta_{\mathrm{Kr}}(\mathrm{red}, d) =
f_{\mathrm{ell}}(\mathrm{red}) - f_{\mathrm{Artin}}(d) \in \mathbb{Z}$ comparing the tame
elliptic conductor exponent with the tame Artin conductor exponent $2 - d$ of a two-dimensional
residual representation having inertia-invariant dimension $d = \dim(V^{I_v})$. -/
@[expose]
def krausConductorDefect (red : ReductionType) (invDim : ℕ) : ℤ :=
  (tameEllipticConductorExp red : ℤ) - (tameArtinConductorExp invDim : ℤ)

/-- Definitional unfolding of `PaperLib.EllipticGaloisRep.krausConductorDefect`. -/
theorem krausConductorDefect_def (red : ReductionType) (invDim : ℕ) :
    krausConductorDefect red invDim =
      (tameEllipticConductorExp red : ℤ) - (tameArtinConductorExp invDim : ℤ) :=
  rfl

/-- For good reduction, the Kraus conductor defect equals
$-f_{\mathrm{Artin}}(d_{\mathrm{inv}})$. -/
@[simp, grind =]
lemma krausConductorDefect_good (invDim : ℕ) :
    krausConductorDefect .good invDim = -(tameArtinConductorExp invDim : ℤ) := by
  simp [krausConductorDefect_def]

/-- For good reduction with unramified residual representation ($d_{\mathrm{inv}} = 2$), the Kraus
conductor defect is $0$. -/
theorem krausConductorDefect_good_two :
    krausConductorDefect .good 2 = 0 := by
  simp

/-- For multiplicative reduction, the Kraus conductor defect equals
$1 - f_{\mathrm{Artin}}(d_{\mathrm{inv}})$ (so $0$ when ramified with $d_{\mathrm{inv}} = 1$, and
$1$ when level-lowered unramified with $d_{\mathrm{inv}} = 2$). -/
@[simp, grind =]
lemma krausConductorDefect_multiplicative (invDim : ℕ) :
    krausConductorDefect .multiplicative invDim = 1 - (tameArtinConductorExp invDim : ℤ) :=
  rfl

/-- For additive reduction, the Kraus conductor defect equals
$2 - f_{\mathrm{Artin}}(d_{\mathrm{inv}})$. -/
@[simp, grind =]
lemma krausConductorDefect_additive (invDim : ℕ) :
    krausConductorDefect .additive invDim = 2 - (tameArtinConductorExp invDim : ℤ) :=
  rfl

/-- Unconditional integer decomposition of the tame elliptic conductor exponent into the tame Artin
conductor exponent plus the Kraus conductor defect. -/
theorem tameEllipticConductorExp_eq_artin_add_defect (red : ReductionType) (invDim : ℕ) :
    (tameEllipticConductorExp red : ℤ) =
      (tameArtinConductorExp invDim : ℤ) + krausConductorDefect red invDim := by
  simp only [krausConductorDefect_def]
  omega

/-- For every reduction type `red` and invariant dimension $d \in \mathbb{N}$, the Kraus conductor
defect satisfies $\delta_{\mathrm{Kr}}(\mathrm{red}, d) \le 2$. -/
theorem krausConductorDefect_le_two (red : ReductionType) (invDim : ℕ) :
    krausConductorDefect red invDim ≤ 2 := by
  have h1 := tameEllipticConductorExp_le_two red
  simp only [krausConductorDefect_def]
  omega

/-- For multiplicative reduction with $1 \le d_{\mathrm{inv}}$, the Kraus conductor defect is
nonnegative. -/
theorem krausConductorDefect_multiplicative_nonneg {invDim : ℕ} (hinv : 1 ≤ invDim) :
    0 ≤ krausConductorDefect .multiplicative invDim := by
  simp only [krausConductorDefect_multiplicative, tameArtinConductorExp_def]
  omega

/-- For additive reduction, the Kraus conductor defect is nonnegative for every
$d_{\mathrm{inv}} \in \mathbb{N}$. -/
theorem krausConductorDefect_additive_nonneg (invDim : ℕ) :
    0 ≤ krausConductorDefect .additive invDim := by
  have h := tameArtinConductorExp_le_two invDim
  simp only [krausConductorDefect_additive]
  omega

/-- For multiplicative reduction and $d_{\mathrm{inv}} \le 2$, the Kraus conductor defect equals
$1$ (level lowering) if and only if $d_{\mathrm{inv}} = 2$. -/
theorem krausConductorDefect_multiplicative_eq_one_iff {invDim : ℕ} (hinv : invDim ≤ 2) :
    krausConductorDefect .multiplicative invDim = 1 ↔ invDim = 2 := by
  simp only [krausConductorDefect_multiplicative, tameArtinConductorExp_def]
  omega

/-- For multiplicative reduction and $d_{\mathrm{inv}} \le 2$, the Kraus conductor defect equals
$0$ (no level drop) if and only if $d_{\mathrm{inv}} = 1$. -/
theorem krausConductorDefect_multiplicative_eq_zero_iff {invDim : ℕ} (hinv : invDim ≤ 2) :
    krausConductorDefect .multiplicative invDim = 0 ↔ invDim = 1 := by
  simp only [krausConductorDefect_multiplicative, tameArtinConductorExp_def]
  omega

/-- For $d_{\mathrm{inv}} \le 2$, the Kraus conductor defect $\delta_{\mathrm{Kr}}(\mathrm{red},
d_{\mathrm{inv}})$ vanishes if and only if `red = .good` with $d_{\mathrm{inv}} = 2$,
`red = .multiplicative` with $d_{\mathrm{inv}} = 1$, or `red = .additive` with
$d_{\mathrm{inv}} = 0$. -/
theorem krausConductorDefect_eq_zero_iff (red : ReductionType) {invDim : ℕ}
    (hinv : invDim ≤ 2) :
    krausConductorDefect red invDim = 0 ↔
      (red = .good ∧ invDim = 2) ∨
        (red = .multiplicative ∧ invDim = 1) ∨
        (red = .additive ∧ invDim = 0) := by
  cases red <;> simp only [krausConductorDefect_good, krausConductorDefect_multiplicative,
    krausConductorDefect_additive, tameArtinConductorExp_def, reduceCtorEq, false_and, true_and,
    or_false, false_or] <;> omega

/-- Serre's local conductor exponent $f(\mathrm{red}, \ell, m)$ in terms of the reduction type
`red`, prime parameter $\ell \in \mathbb{N}$, and local parameter $m \in \mathbb{N}$: $0$ for
good reduction, $0$ if $\ell \mid m$ and $1$ otherwise for multiplicative reduction, and $1$ if
$\ell \mid m$ and $2$ otherwise for tame additive reduction. -/
@[expose]
def serreConductorExp (red : ReductionType) (ell m : ℕ) : ℕ :=
  match red with
  | .good => 0
  | .multiplicative => if ell ∣ m then 0 else 1
  | .additive => if ell ∣ m then 1 else 2

/-- Definitional unfolding of `PaperLib.EllipticGaloisRep.serreConductorExp`. -/
theorem serreConductorExp_def (red : ReductionType) (ell m : ℕ) :
    serreConductorExp red ell m =
      match red with
      | .good => 0
      | .multiplicative => if ell ∣ m then 0 else 1
      | .additive => if ell ∣ m then 1 else 2 :=
  rfl

/-- At a place of good reduction, the Serre local conductor exponent is $0$. -/
@[simp, grind =]
lemma serreConductorExp_good (ell m : ℕ) :
    serreConductorExp .good ell m = 0 :=
  rfl

/-- At a place of multiplicative reduction, the Serre local conductor exponent is $0$ if
$\ell \mid m$ and $1$ otherwise. -/
@[simp, grind =]
lemma serreConductorExp_multiplicative (ell m : ℕ) :
    serreConductorExp .multiplicative ell m = if ell ∣ m then 0 else 1 :=
  rfl

/-- At a place of additive reduction, the Serre local conductor exponent is $1$ if $\ell \mid m$
and $2$ otherwise. -/
@[simp, grind =]
lemma serreConductorExp_additive (ell m : ℕ) :
    serreConductorExp .additive ell m = if ell ∣ m then 1 else 2 :=
  rfl

/-- Serre's local conductor exponent never exceeds the tame elliptic conductor exponent. -/
theorem serreConductorExp_le_tameEllipticConductorExp (red : ReductionType) (ell m : ℕ) :
    serreConductorExp red ell m ≤ tameEllipticConductorExp red := by
  cases red
  · simp
  · simp only [serreConductorExp_multiplicative, tameEllipticConductorExp_multiplicative]
    split_ifs <;> decide
  · simp only [serreConductorExp_additive, tameEllipticConductorExp_additive]
    split_ifs <;> decide

/-- For any reduction type `red` and parameters $\ell, m \in \mathbb{N}$, the Serre local
conductor exponent satisfies $f(\mathrm{red}, \ell, m) \le 2$. -/
theorem serreConductorExp_le_two (red : ReductionType) (ell m : ℕ) :
    serreConductorExp red ell m ≤ 2 :=
  (serreConductorExp_le_tameEllipticConductorExp red ell m).trans
    (tameEllipticConductorExp_le_two red)

/-- The Serre local conductor exponent $f(\mathrm{red}, \ell, m)$ equals $0$ if and only if
`red = .good`, or `red = .multiplicative` and $\ell \mid m$. -/
theorem serreConductorExp_eq_zero_iff (red : ReductionType) (ell m : ℕ) :
    serreConductorExp red ell m = 0 ↔
      red = .good ∨ (red = .multiplicative ∧ ell ∣ m) := by
  cases red
  · simp only [serreConductorExp_good, reduceCtorEq, false_and, or_false]
  · simp only [serreConductorExp_multiplicative, reduceCtorEq, true_and, false_or, ite_eq_left_iff,
      one_ne_zero, imp_false, Decidable.not_not]
  · simp only [serreConductorExp_additive, reduceCtorEq, false_and, or_self, iff_false]
    split_ifs <;> decide

/-- Whenever $0 < m < \ell$, $\ell \nmid m$ and hence the Serre local conductor exponent at an
additive place equals $2$. -/
theorem serreConductorExp_additive_of_pos_of_lt {ell m : ℕ} (hm : 0 < m) (hml : m < ell) :
    serreConductorExp .additive ell m = 2 := by
  simp only [serreConductorExp_additive, ite_eq_right_iff]
  intro hdvd
  exact absurd (Nat.le_of_dvd hm hdvd) (not_le_of_gt hml)

/-- Whenever $0 < m < \ell$, $\ell \nmid m$ and hence the Serre local conductor exponent at a
multiplicative place equals $1$. -/
theorem serreConductorExp_multiplicative_of_pos_of_lt {ell m : ℕ} (hm : 0 < m) (hml : m < ell) :
    serreConductorExp .multiplicative ell m = 1 := by
  simp only [serreConductorExp_multiplicative, ite_eq_right_iff]
  intro hdvd
  exact absurd (Nat.le_of_dvd hm hdvd) (not_le_of_gt hml)

/-- For any prime $p$ and $a, r, k \in \mathbb{N}$ with $p \nmid a$, we have
$p \mid a r + p k \iff p \mid r$. -/
theorem prime_dvd_mul_add_prime_mul_iff {p a r k : ℕ} (hp : p.Prime) (hpa : ¬ p ∣ a) :
    p ∣ a * r + p * k ↔ p ∣ r := by
  rw [Nat.dvd_add_left (dvd_mul_right p k)]
  refine ⟨fun h ↦ ?_, fun h ↦ dvd_mul_of_dvd_right h a⟩
  exact (hp.dvd_mul.mp h).resolve_left hpa

/-- For any prime $p$ and $a, r, k \in \mathbb{N}$ with $p \nmid a$, the Serre local conductor
exponent for multiplicative reduction with parameter $a r + p k$ is $0$ if $p \mid r$ and $1$
otherwise. -/
theorem serreConductorExp_multiplicative_mul_add_prime {p a r k : ℕ} (hp : p.Prime)
    (hpa : ¬ p ∣ a) :
    serreConductorExp .multiplicative p (a * r + p * k) = if p ∣ r then 0 else 1 := by
  simp only [serreConductorExp_multiplicative, prime_dvd_mul_add_prime_mul_iff hp hpa]

end ReductionAndConductor

section UpperTriangularInertia

/-- A group homomorphism $\rho : I \to \mathrm{GL}_2(R)$ is an upper-triangular inertia
representation with diagonal characters $\chi_1, \chi_2 : I \to R^\times$ if
$\rho(g)_{0,0} = \chi_1(g)$, $\rho(g)_{1,1} = \chi_2(g)$, and $\rho(g)_{1,0} = 0$ for all
$g \in I$. -/
@[expose]
def IsUpperTriangularInertiaRep {I R : Type*} [Group I] [CommRing R]
    (ρ : I →* Matrix.GeneralLinearGroup (Fin 2) R) (χ₁ χ₂ : I →* Rˣ) : Prop :=
  ∀ g : I, (ρ g).1 0 0 = ↑(χ₁ g) ∧ (ρ g).1 1 1 = ↑(χ₂ g) ∧ (ρ g).1 1 0 = 0

/-- Definitional characterization of `PaperLib.EllipticGaloisRep.IsUpperTriangularInertiaRep`. -/
lemma isUpperTriangularInertiaRep_iff {I R : Type*} [Group I] [CommRing R]
    {ρ : I →* Matrix.GeneralLinearGroup (Fin 2) R} {χ₁ χ₂ : I →* Rˣ} :
    IsUpperTriangularInertiaRep ρ χ₁ χ₂ ↔
      ∀ g : I, (ρ g).1 0 0 = ↑(χ₁ g) ∧ (ρ g).1 1 1 = ↑(χ₂ g) ∧ (ρ g).1 1 0 = 0 :=
  Iff.rfl

/-- Unipotent upper-triangular transvection homomorphism
$\mathrm{Multiplicative}(R) \to \mathrm{GL}_2(R)$ sending $x$ to
$\begin{pmatrix} 1 & x \\ 0 & 1 \end{pmatrix}$. -/
@[expose]
def upperTriangularTransvection {R : Type*} [CommRing R] :
    Multiplicative R →* Matrix.GeneralLinearGroup (Fin 2) R where
  toFun x :=
    { val := Matrix.of fun | 0, 0 => 1 | 0, 1 => x.toAdd | 1, 0 => 0 | 1, 1 => 1
      inv := Matrix.of fun | 0, 0 => 1 | 0, 1 => -x.toAdd | 1, 0 => 0 | 1, 1 => 1
      val_inv := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      inv_val := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] }
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  map_mul' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, toAdd_mul, add_comm]

/-- Explicit matrix formula for the underlying $2 \times 2$ matrix of
`PaperLib.EllipticGaloisRep.upperTriangularTransvection`. -/
theorem upperTriangularTransvection_def {R : Type*} [CommRing R] (x : Multiplicative R) :
    (upperTriangularTransvection x).1 =
      Matrix.of fun | 0, 0 => 1 | 0, 1 => x.toAdd | 1, 0 => 0 | 1, 1 => 1 :=
  rfl

/-- The $(0, 0)$ entry of `PaperLib.EllipticGaloisRep.upperTriangularTransvection` at $x$ is
$1$. -/
@[simp, grind =]
lemma upperTriangularTransvection_apply_zero_zero {R : Type*} [CommRing R]
    (x : Multiplicative R) :
    (upperTriangularTransvection x).1 0 0 = 1 :=
  rfl

/-- The $(0, 1)$ entry of `PaperLib.EllipticGaloisRep.upperTriangularTransvection` at $x$ is
`Multiplicative.toAdd` of $x$. -/
@[simp, grind =]
lemma upperTriangularTransvection_apply_zero_one {R : Type*} [CommRing R]
    (x : Multiplicative R) :
    (upperTriangularTransvection x).1 0 1 = x.toAdd :=
  rfl

/-- The $(1, 0)$ entry of `PaperLib.EllipticGaloisRep.upperTriangularTransvection` at $x$ is
$0$. -/
@[simp, grind =]
lemma upperTriangularTransvection_apply_one_zero {R : Type*} [CommRing R]
    (x : Multiplicative R) :
    (upperTriangularTransvection x).1 1 0 = 0 :=
  rfl

/-- The $(1, 1)$ entry of `PaperLib.EllipticGaloisRep.upperTriangularTransvection` at $x$ is
$1$. -/
@[simp, grind =]
lemma upperTriangularTransvection_apply_one_one {R : Type*} [CommRing R]
    (x : Multiplicative R) :
    (upperTriangularTransvection x).1 1 1 = 1 :=
  rfl

/-- The unipotent transvection homomorphism `upperTriangularTransvection` is injective. -/
theorem upperTriangularTransvection_injective {R : Type*} [CommRing R] :
    Function.Injective (@upperTriangularTransvection R _) := by
  intro x y h
  apply Multiplicative.toAdd.injective
  simpa using congrArg (fun g : Matrix.GeneralLinearGroup (Fin 2) R ↦ g.1 0 1) h

/-- Over any commutative ring $R$, the unipotent transvection homomorphism
`PaperLib.EllipticGaloisRep.upperTriangularTransvection` is an upper-triangular inertia
representation with trivial diagonal characters $(1, 1)$. -/
theorem isUpperTriangularInertiaRep_upperTriangularTransvection {R : Type*} [CommRing R] :
    IsUpperTriangularInertiaRep (@upperTriangularTransvection R _) 1 1 :=
  fun _ ↦ ⟨rfl, rfl, rfl⟩

/-- For an upper-triangular inertia representation $\rho : I \to \mathrm{GL}_2(R)$, the underlying
$2 \times 2$ matrix of every image $\rho(g)$ satisfies `Matrix.IsUpperTriangular`. -/
lemma IsUpperTriangularInertiaRep.isUpperTriangular {I R : Type*} [Group I] [CommRing R]
    {ρ : I →* Matrix.GeneralLinearGroup (Fin 2) R} {χ₁ χ₂ : I →* Rˣ}
    (hρ : IsUpperTriangularInertiaRep ρ χ₁ χ₂) (g : I) :
    (ρ g).1.IsUpperTriangular := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact (lt_irrefl _ hij).elim
  · exact (not_lt_of_gt (by decide : (0 : Fin 2) < 1) hij).elim
  · exact (hρ g).2.2
  · exact (lt_irrefl _ hij).elim

/-- The $(1, 0)$ entry of $\rho(g)^n$ vanishes for an upper-triangular inertia representation. -/
lemma IsUpperTriangularInertiaRep.pow_apply_one_zero {I R : Type*} [Group I] [CommRing R]
    {ρ : I →* Matrix.GeneralLinearGroup (Fin 2) R} {χ₁ χ₂ : I →* Rˣ}
    (hρ : IsUpperTriangularInertiaRep ρ χ₁ χ₂) (g : I) (n : ℕ) :
    ((ρ g) ^ n).1 1 0 = 0 := by
  rw [← map_pow]
  exact (hρ (g ^ n)).2.2

/-- The $(0, 0)$ entry of $\rho(g)^n$ equals $\chi_1(g)^n$ for an upper-triangular inertia
representation. -/
lemma IsUpperTriangularInertiaRep.pow_apply_zero_zero {I R : Type*} [Group I] [CommRing R]
    {ρ : I →* Matrix.GeneralLinearGroup (Fin 2) R} {χ₁ χ₂ : I →* Rˣ}
    (hρ : IsUpperTriangularInertiaRep ρ χ₁ χ₂) (g : I) (n : ℕ) :
    ((ρ g) ^ n).1 0 0 = ((χ₁ g ^ n : Rˣ) : R) := by
  rw [← map_pow, (hρ (g ^ n)).1, map_pow]

/-- The $(1, 1)$ entry of $\rho(g)^n$ equals $\chi_2(g)^n$ for an upper-triangular inertia
representation. -/
lemma IsUpperTriangularInertiaRep.pow_apply_one_one {I R : Type*} [Group I] [CommRing R]
    {ρ : I →* Matrix.GeneralLinearGroup (Fin 2) R} {χ₁ χ₂ : I →* Rˣ}
    (hρ : IsUpperTriangularInertiaRep ρ χ₁ χ₂) (g : I) (n : ℕ) :
    ((ρ g) ^ n).1 1 1 = ((χ₂ g ^ n : Rˣ) : R) := by
  rw [← map_pow, (hρ (g ^ n)).2.1, map_pow]

/-- For an upper-triangular inertia representation over a commutative ring $R$, if $\rho(g)^n = 1$,
then $\chi_1(g)^n = 1$. -/
theorem IsUpperTriangularInertiaRep.char_left_pow_eq_one_of_pow_eq_one
    {I R : Type*} [Group I] [CommRing R]
    {ρ : I →* Matrix.GeneralLinearGroup (Fin 2) R} {χ₁ χ₂ : I →* Rˣ}
    (hρ : IsUpperTriangularInertiaRep ρ χ₁ χ₂) {g : I} {n : ℕ} (hpow : (ρ g) ^ n = 1) :
    χ₁ g ^ n = 1 := by
  apply Units.ext
  rw [← hρ.pow_apply_zero_zero g n, hpow]
  rfl

/-- For an upper-triangular inertia representation over a commutative ring $R$, if $\rho(g)^n = 1$,
then $\chi_2(g)^n = 1$. -/
theorem IsUpperTriangularInertiaRep.char_right_pow_eq_one_of_pow_eq_one
    {I R : Type*} [Group I] [CommRing R]
    {ρ : I →* Matrix.GeneralLinearGroup (Fin 2) R} {χ₁ χ₂ : I →* Rˣ}
    (hρ : IsUpperTriangularInertiaRep ρ χ₁ χ₂) {g : I} {n : ℕ} (hpow : (ρ g) ^ n = 1) :
    χ₂ g ^ n = 1 := by
  apply Units.ext
  rw [← hρ.pow_apply_one_one g n, hpow]
  rfl

private lemma unit_zmod_eq_one_of_pow_prime_eq_one {p : ℕ} [Fact p.Prime] {u : (ZMod p)ˣ}
    (hu : u ^ p = 1) : u = 1 := by
  apply Units.ext
  calc
    (u : ZMod p) = (u : ZMod p) ^ p := (ZMod.pow_card _).symm
    _ = ((u ^ p : (ZMod p)ˣ) : ZMod p) := (Units.val_pow_eq_pow_val u p).symm
    _ = 1 := congr_arg Units.val hu

private lemma pow_eq_one_of_range_natCard_eq_one_or {I G : Type*} [Group I] [Group G] {p : ℕ}
    {ρ : I →* G} (hcard : Nat.card ρ.range = 1 ∨ Nat.card ρ.range = p) (g : I) :
    (ρ g) ^ p = 1 := by
  let x : ρ.range := ⟨ρ g, g, rfl⟩
  obtain ⟨k, hk⟩ := orderOf_dvd_natCard (x := x)
  have hx : x ^ Nat.card ρ.range = 1 := by
    rw [hk, pow_mul, pow_orderOf_eq_one, one_pow]
  rcases hcard with h1 | hp
  · rw [h1, pow_one] at hx
    have hg : ρ g = 1 := congr_arg Subtype.val hx
    rw [hg, one_pow]
  · rw [hp] at hx
    exact congr_arg Subtype.val hx

/-- Fermat's little theorem for the upper-left character of an upper-triangular inertia
representation over $\mathbb{Z}/p\mathbb{Z}$: if $\rho(g)^p = 1$, then $\chi_1(g) = 1$. -/
theorem IsUpperTriangularInertiaRep.char_left_eq_one_of_pow_prime_eq_one {I : Type*} [Group I]
    {p : ℕ} [Fact p.Prime] {ρ : I →* Matrix.GeneralLinearGroup (Fin 2) (ZMod p)}
    {χ₁ χ₂ : I →* (ZMod p)ˣ} (hρ : IsUpperTriangularInertiaRep ρ χ₁ χ₂)
    {g : I} (hpow : (ρ g) ^ p = 1) : χ₁ g = 1 :=
  unit_zmod_eq_one_of_pow_prime_eq_one (hρ.char_left_pow_eq_one_of_pow_eq_one hpow)

/-- Fermat's little theorem for the lower-right character of an upper-triangular inertia
representation over $\mathbb{Z}/p\mathbb{Z}$: if $\rho(g)^p = 1$, then $\chi_2(g) = 1$. -/
theorem IsUpperTriangularInertiaRep.char_right_eq_one_of_pow_prime_eq_one {I : Type*} [Group I]
    {p : ℕ} [Fact p.Prime] {ρ : I →* Matrix.GeneralLinearGroup (Fin 2) (ZMod p)}
    {χ₁ χ₂ : I →* (ZMod p)ˣ} (hρ : IsUpperTriangularInertiaRep ρ χ₁ χ₂)
    {g : I} (hpow : (ρ g) ^ p = 1) : χ₂ g = 1 :=
  unit_zmod_eq_one_of_pow_prime_eq_one (hρ.char_right_pow_eq_one_of_pow_eq_one hpow)

/-- If $\rho : I \to \mathrm{GL}_2(\mathbb{Z}/p\mathbb{Z})$ is upper-triangular with diagonal
characters $\chi_1, \chi_2$ and $|\rho(I)| \in \{1, p\}$, then $\chi_1(g) = 1$ for all
$g \in I$. -/
theorem IsUpperTriangularInertiaRep.char_left_eq_one_of_card_range {I : Type*} [Group I]
    {p : ℕ} [Fact p.Prime] {ρ : I →* Matrix.GeneralLinearGroup (Fin 2) (ZMod p)}
    {χ₁ χ₂ : I →* (ZMod p)ˣ} (hρ : IsUpperTriangularInertiaRep ρ χ₁ χ₂)
    (hcard : Nat.card ρ.range = 1 ∨ Nat.card ρ.range = p) (g : I) : χ₁ g = 1 :=
  hρ.char_left_eq_one_of_pow_prime_eq_one (pow_eq_one_of_range_natCard_eq_one_or hcard g)

/-- If $\rho : I \to \mathrm{GL}_2(\mathbb{Z}/p\mathbb{Z})$ is upper-triangular with diagonal
characters $\chi_1, \chi_2$ and $|\rho(I)| \in \{1, p\}$, then $\chi_2(g) = 1$ for all
$g \in I$. -/
theorem IsUpperTriangularInertiaRep.char_right_eq_one_of_card_range {I : Type*} [Group I]
    {p : ℕ} [Fact p.Prime] {ρ : I →* Matrix.GeneralLinearGroup (Fin 2) (ZMod p)}
    {χ₁ χ₂ : I →* (ZMod p)ˣ} (hρ : IsUpperTriangularInertiaRep ρ χ₁ χ₂)
    (hcard : Nat.card ρ.range = 1 ∨ Nat.card ρ.range = p) (g : I) : χ₂ g = 1 :=
  hρ.char_right_eq_one_of_pow_prime_eq_one (pow_eq_one_of_range_natCard_eq_one_or hcard g)

/-- For an ordinary upper-triangular inertia representation $\rho$ with diagonal characters
$(\psi, 1)$, if $\psi(g_1) = 1$, then the upper-right entry of $\rho(g_1 g_2)$ is additive:
$\rho(g_1 g_2)_{0, 1} = \rho(g_1)_{0, 1} + \rho(g_2)_{0, 1}$. -/
theorem IsUpperTriangularInertiaRep.mul_apply_zero_one_of_char_eq_one
    {I R : Type*} [Group I] [CommRing R]
    {ρ : I →* Matrix.GeneralLinearGroup (Fin 2) R} {ψ : I →* Rˣ}
    (hρ : IsUpperTriangularInertiaRep ρ ψ 1) {g₁ : I} (h₁ : ψ g₁ = 1) (g₂ : I) :
    (ρ (g₁ * g₂)).1 0 1 = (ρ g₁).1 0 1 + (ρ g₂).1 0 1 := by
  rw [map_mul, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
  rw [(hρ g₁).1, h₁, Units.val_one, one_mul, (hρ g₂).2.1, MonoidHom.one_apply, Units.val_one,
    mul_one]
  exact add_comm _ _

/-- For an ordinary upper-triangular inertia representation $\rho$ with diagonal characters
$(\psi, 1)$, if $\psi(g) = 1$, then the upper-right entry of $\rho(g)^n$ equals
$n \cdot \rho(g)_{0, 1}$ for every $n \in \mathbb{N}$. -/
theorem IsUpperTriangularInertiaRep.pow_apply_zero_one_of_char_eq_one
    {I R : Type*} [Group I] [CommRing R]
    {ρ : I →* Matrix.GeneralLinearGroup (Fin 2) R} {ψ : I →* Rˣ}
    (hρ : IsUpperTriangularInertiaRep ρ ψ 1) {g : I} (hg : ψ g = 1) (n : ℕ) :
    ((ρ g) ^ n).1 0 1 = n • (ρ g).1 0 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← map_pow, ← map_mul, hρ.mul_apply_zero_one_of_char_eq_one hg (g ^ k),
      map_pow, ih, succ_nsmul']

/-- If the upper-right entry $\rho(g)_{0, 1}$ of $\rho(g) \in \mathrm{GL}_2(R)$ is nonzero, then
$\rho(g) \ne 1$. -/
theorem IsUpperTriangularInertiaRep.ne_one_of_apply_zero_one_ne_zero
    {I R : Type*} [Group I] [CommRing R]
    {ρ : I →* Matrix.GeneralLinearGroup (Fin 2) R} {g : I} (hne : (ρ g).1 0 1 ≠ 0) :
    ρ g ≠ 1 := by
  intro h1
  apply hne
  rw [h1]
  rfl

/-- Over a commutative ring $R$ of characteristic $p$, if $\rho$ is an upper-triangular inertia
representation with diagonal characters $(\psi, 1)$ and $\psi(g) = 1$, then $\rho(g)^p = 1$. -/
theorem IsUpperTriangularInertiaRep.pow_char_eq_one_of_char_eq_one
    {I R : Type*} [Group I] [CommRing R] (p : ℕ) [CharP R p]
    {ρ : I →* Matrix.GeneralLinearGroup (Fin 2) R} {ψ : I →* Rˣ}
    (hρ : IsUpperTriangularInertiaRep ρ ψ 1) {g : I} (hg : ψ g = 1) :
    (ρ g) ^ p = 1 := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j
  · simp [hρ.pow_apply_zero_zero g p, hg]
  · simp [hρ.pow_apply_zero_one_of_char_eq_one hg p, CharP.cast_eq_zero]
  · simp [hρ.pow_apply_one_zero g p]
  · simp [hρ.pow_apply_one_one g p]

/-- For an ordinary upper-triangular inertia representation $\rho$ with diagonal characters
$(\psi, 1)$, any $g \in \ker(\psi)$ maps to the unipotent transvection
`upperTriangularTransvection` at $\rho(g)_{0, 1}$. -/
theorem IsUpperTriangularInertiaRep.eq_transvection_of_char_eq_one
    {I R : Type*} [Group I] [CommRing R]
    {ρ : I →* Matrix.GeneralLinearGroup (Fin 2) R} {ψ : I →* Rˣ}
    (hρ : IsUpperTriangularInertiaRep ρ ψ 1) {g : I} (hg : ψ g = 1) :
    ρ g = upperTriangularTransvection (Multiplicative.ofAdd ((ρ g).1 0 1)) := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j
  · simp [(hρ g).1, hg]
  · simp
  · simp [(hρ g).2.2]
  · simp [(hρ g).2.1]

/-- For an ordinary upper-triangular inertia representation $\rho$ with diagonal characters
$(\psi, 1)$, the upper-right entry restricts on $\ker(\psi)$ to a group homomorphism
$\ker(\psi) \to^* \mathrm{Multiplicative}(R)$. -/
@[expose]
def IsUpperTriangularInertiaRep.kerCharHom
    {I R : Type*} [Group I] [CommRing R]
    {ρ : I →* Matrix.GeneralLinearGroup (Fin 2) R} {ψ : I →* Rˣ}
    (hρ : IsUpperTriangularInertiaRep ρ ψ 1) : ψ.ker →* Multiplicative R where
  toFun g := Multiplicative.ofAdd ((ρ g.1).1 0 1)
  map_one' := by
    apply Multiplicative.toAdd.injective
    simp
  map_mul' g₁ g₂ := by
    apply Multiplicative.toAdd.injective
    change (ρ (g₁.1 * g₂.1)).1 0 1 = (ρ g₁.1).1 0 1 + (ρ g₂.1).1 0 1
    exact hρ.mul_apply_zero_one_of_char_eq_one g₁.2 g₂.1

/-- Evaluating `IsUpperTriangularInertiaRep.kerCharHom` at `g ∈ ψ.ker` extracts
$\rho(g)_{0, 1}$. -/
@[simp, grind =]
lemma IsUpperTriangularInertiaRep.kerCharHom_apply
    {I R : Type*} [Group I] [CommRing R]
    {ρ : I →* Matrix.GeneralLinearGroup (Fin 2) R} {ψ : I →* Rˣ}
    (hρ : IsUpperTriangularInertiaRep ρ ψ 1) (g : ψ.ker) :
    (hρ.kerCharHom g).toAdd = (ρ g.1).1 0 1 :=
  rfl

/-- On $\ker(\psi)$, an ordinary upper-triangular inertia representation $\rho$ factors through the
unipotent transvection homomorphism via `IsUpperTriangularInertiaRep.kerCharHom`. -/
theorem IsUpperTriangularInertiaRep.comp_ker_subtype_eq_transvection
    {I R : Type*} [Group I] [CommRing R]
    {ρ : I →* Matrix.GeneralLinearGroup (Fin 2) R} {ψ : I →* Rˣ}
    (hρ : IsUpperTriangularInertiaRep ρ ψ 1) :
    ρ.comp ψ.ker.subtype = upperTriangularTransvection.comp hρ.kerCharHom := by
  ext g i j
  exact congrArg (fun m : Matrix.GeneralLinearGroup (Fin 2) R ↦ m.1 i j)
    (hρ.eq_transvection_of_char_eq_one g.2)

/-- Over a commutative ring $R$ of prime characteristic $p$, any $g \in I$ with $\psi(g) = 1$ and
$\rho(g)_{0, 1} \ne 0$ under an ordinary upper-triangular inertia representation satisfies
$\mathrm{orderOf}(\rho(g)) = p$. -/
theorem IsUpperTriangularInertiaRep.orderOf_eq_prime_of_char_eq_one
    {I R : Type*} [Group I] [CommRing R] {p : ℕ} [CharP R p] (hp : p.Prime)
    {ρ : I →* Matrix.GeneralLinearGroup (Fin 2) R} {ψ : I →* Rˣ}
    (hρ : IsUpperTriangularInertiaRep ρ ψ 1) {g : I} (hg : ψ g = 1) (hne : (ρ g).1 0 1 ≠ 0) :
    orderOf (ρ g) = p := by
  have hdvd : orderOf (ρ g) ∣ p :=
    orderOf_dvd_of_pow_eq_one (hρ.pow_char_eq_one_of_char_eq_one p hg)
  refine (hp.eq_one_or_self_of_dvd _ hdvd).resolve_left ?_
  intro h1
  exact IsUpperTriangularInertiaRep.ne_one_of_apply_zero_one_ne_zero hne (orderOf_eq_one_iff.mp h1)

/-- Over a commutative ring $R$ of prime characteristic $p$, if an ordinary upper-triangular
inertia representation $\rho : I \to \mathrm{GL}_2(R)$ with diagonal characters $(\psi, 1)$ is
nonsplit on $\ker(\psi)$ (there exists $g \in I$ with $\psi(g) = 1$ and $\rho(g)_{0, 1} \ne 0$),
then $p \mid |\rho(I)|$. -/
theorem IsUpperTriangularInertiaRep.prime_dvd_natCard_range_of_nonsplit
    {I R : Type*} [Group I] [CommRing R] {p : ℕ} [CharP R p] (hp : p.Prime)
    {ρ : I →* Matrix.GeneralLinearGroup (Fin 2) R} {ψ : I →* Rˣ}
    (hρ : IsUpperTriangularInertiaRep ρ ψ 1)
    (hns : ∃ g : I, ψ g = 1 ∧ (ρ g).1 0 1 ≠ 0) :
    p ∣ Nat.card ρ.range := by
  obtain ⟨g, hg, hne⟩ := hns
  let x : ρ.range := ⟨ρ g, g, rfl⟩
  have hord : orderOf x = p := by
    simpa [x] using (orderOf_injective ρ.range.subtype Subtype.val_injective x).symm.trans
      (hρ.orderOf_eq_prime_of_char_eq_one hp hg hne)
  simpa [hord] using orderOf_dvd_natCard (x := x)

/-- If $\rho : I \to \mathrm{GL}_2(R)$ factors through $\pi : I \to^* Q$ (i.e., $\ker(\pi) \le
\ker(\rho)$), then every $g \in I$ with $\rho(g)_{0, 1} \ne 0$ satisfies $\pi(g) \ne 1$. -/
theorem IsUpperTriangularInertiaRep.quotient_ne_one_of_ker_le
    {I Q R : Type*} [Group I] [Group Q] [CommRing R]
    {ρ : I →* Matrix.GeneralLinearGroup (Fin 2) R} {π : I →* Q}
    (hker : π.ker ≤ ρ.ker) {g : I} (hne : (ρ g).1 0 1 ≠ 0) :
    π g ≠ 1 := by
  intro hπ
  exact IsUpperTriangularInertiaRep.ne_one_of_apply_zero_one_ne_zero hne (hker hπ)

/-- If an ordinary upper-triangular inertia representation $\rho$ in prime characteristic $p$
factors through $\pi : I \to^* Q$ ($\ker(\pi) \le \ker(\rho)$), then any $g \in I$ with
$\psi(g) = 1$ and $\rho(g)_{0, 1} \ne 0$ satisfies $p \mid \mathrm{orderOf}(\pi(g))$. -/
theorem IsUpperTriangularInertiaRep.prime_dvd_orderOf_quotient_of_ker_le
    {I Q R : Type*} [Group I] [Group Q] [CommRing R] {p : ℕ} [CharP R p] (hp : p.Prime)
    {ρ : I →* Matrix.GeneralLinearGroup (Fin 2) R} {ψ : I →* Rˣ} {π : I →* Q}
    (hρ : IsUpperTriangularInertiaRep ρ ψ 1) (hker : π.ker ≤ ρ.ker)
    {g : I} (hg : ψ g = 1) (hne : (ρ g).1 0 1 ≠ 0) :
    p ∣ orderOf (π g) := by
  have hpow : (ρ g) ^ orderOf (π g) = 1 := by
    rw [← map_pow]
    apply hker
    rw [MonoidHom.mem_ker, map_pow, pow_orderOf_eq_one]
  rw [← hρ.orderOf_eq_prime_of_char_eq_one hp hg hne]
  exact orderOf_dvd_of_pow_eq_one hpow

/-- Under an ordinary upper-triangular inertia representation $\rho$ in prime characteristic $p$
that is nonsplit on $\ker(\psi)$ and factors through $\pi : I \to^* Q$ ($\ker(\pi) \le \ker(\rho)$),
we have $p \mid \mathrm{Nat.card}(Q)$. -/
theorem IsUpperTriangularInertiaRep.prime_dvd_natCard_quotient_of_ker_le
    {I Q R : Type*} [Group I] [Group Q] [CommRing R] {p : ℕ} [CharP R p] (hp : p.Prime)
    {ρ : I →* Matrix.GeneralLinearGroup (Fin 2) R} {ψ : I →* Rˣ} {π : I →* Q}
    (hρ : IsUpperTriangularInertiaRep ρ ψ 1) (hker : π.ker ≤ ρ.ker)
    (hns : ∃ g : I, ψ g = 1 ∧ (ρ g).1 0 1 ≠ 0) :
    p ∣ Nat.card Q := by
  obtain ⟨g, hg, hne⟩ := hns
  exact (hρ.prime_dvd_orderOf_quotient_of_ker_le hp hker hg hne).trans
    (orderOf_dvd_natCard (x := π g))

/-- Under an ordinary upper-triangular inertia representation $\rho$ in prime characteristic $p$
that is nonsplit on $\ker(\psi)$ and factors through a finite group $Q$ via $\pi : I \to^* Q$,
we have $1 < |Q|$. -/
theorem IsUpperTriangularInertiaRep.one_lt_card_quotient_of_ker_le
    {I Q R : Type*} [Group I] [Group Q] [Fintype Q] [CommRing R] {p : ℕ} [CharP R p]
    (hp : p.Prime) {ρ : I →* Matrix.GeneralLinearGroup (Fin 2) R} {ψ : I →* Rˣ} {π : I →* Q}
    (hρ : IsUpperTriangularInertiaRep ρ ψ 1) (hker : π.ker ≤ ρ.ker)
    (hns : ∃ g : I, ψ g = 1 ∧ (ρ g).1 0 1 ≠ 0) :
    1 < Fintype.card Q := by
  have hdvd : p ∣ Fintype.card Q := by
    simpa [Nat.card_eq_fintype_card] using hρ.prime_dvd_natCard_quotient_of_ker_le hp hker hns
  have hle : p ≤ Fintype.card Q := Nat.le_of_dvd Fintype.card_pos hdvd
  exact lt_of_lt_of_le hp.one_lt hle

end UpperTriangularInertia

section InertiaArgument

/-- For any prime $p \ge 5$ and exponents $a, b \in \mathbb{N}$, $p$ does not divide
$2^a \cdot 3^b$. -/
theorem not_dvd_two_pow_mul_three_pow_of_prime_ge_five {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (a b : ℕ) : ¬ p ∣ 2 ^ a * 3 ^ b := by
  intro hdvd
  rcases hp.dvd_mul.mp hdvd with h2 | h3
  · have hle : p ≤ 2 := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h2)
    omega
  · have hle : p ≤ 3 := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h3)
    omega

/-- For any prime $p \ge 5$, $p$ does not divide $24$. -/
theorem not_dvd_24_of_prime_ge_five {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) : ¬ (p ∣ 24) := by
  simpa using not_dvd_two_pow_mul_three_pow_of_prime_ge_five hp hp5 3 1

/-- If $d \mid n_1$, $n_2 \mid m$, and $d \nmid m$, then $n_1 \ne n_2$. -/
theorem ne_of_dvd_of_dvd_of_not_dvd {d m n₁ n₂ : ℕ} (h₁ : d ∣ n₁) (h₂ : n₂ ∣ m)
    (hndvd : ¬ d ∣ m) : n₁ ≠ n₂ := by
  rintro rfl
  exact hndvd (dvd_trans h₁ h₂)

/-- For any prime $p \ge 5$, if $p \mid n_1$ and $n_2 \mid 24$, then $n_1 \ne n_2$. -/
theorem ne_of_prime_dvd_of_dvd_24 {p n₁ n₂ : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (h₁ : p ∣ n₁) (h₂ : n₂ ∣ 24) : n₁ ≠ n₂ :=
  ne_of_dvd_of_dvd_of_not_dvd h₁ h₂ (not_dvd_24_of_prime_ge_five hp hp5)

/-- For integers $d, c, k \in \mathbb{Z}$, if $d \nmid c$, then $d \nmid c - d k$. -/
theorem not_dvd_sub_mul_of_not_dvd {d c k : ℤ} (hdc : ¬ d ∣ c) : ¬ d ∣ c - d * k := by
  intro hdvd
  apply hdc
  simpa using dvd_add hdvd (dvd_mul_right d k)

/-- For any odd prime $p \ne 2$, $a \in \mathbb{N}$, and $k \in \mathbb{Z}$,
$(p : \mathbb{Z}) \nmid 2^a - p k$. -/
theorem not_prime_dvd_two_pow_sub_mul_prime {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (k : ℤ) :
    ¬ ((p : ℤ) ∣ (2 ^ a : ℤ) - (p : ℤ) * k) := by
  refine not_dvd_sub_mul_of_not_dvd ?_
  intro hdvd
  norm_cast at hdvd
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hdvd)
  have hge : 2 ≤ p := hp.two_le
  omega

/-- Any group isomorphism $\phi : H_1 \simeq^* H_2$ intertwining two group homomorphisms
$\rho_1 : G \to H_1$ and $\rho_2 : G \to H_2$ on a subgroup $I \le G$ restricts to a canonical
multiplicative isomorphism between the restricted images $(\rho_1|_I)(I)$ and $(\rho_2|_I)(I)$. -/
@[expose]
def inertiaRangeMulEquiv {G H₁ H₂ : Type*} [Group G] [Group H₁] [Group H₂]
    (I : Subgroup G) (ρ₁ : G →* H₁) (ρ₂ : G →* H₂) (ϕ : H₁ ≃* H₂)
    (hϕ : ∀ σ ∈ I, ϕ (ρ₁ σ) = ρ₂ σ) :
    (ρ₁.comp I.subtype).range ≃* (ρ₂.comp I.subtype).range where
  toFun x := ⟨ϕ x.1, by
    rcases x.2 with ⟨⟨σ, hσ⟩, hx⟩
    exact ⟨⟨σ, hσ⟩, by simpa [← hx] using (hϕ σ hσ).symm⟩⟩
  invFun y := ⟨ϕ.symm y.1, by
    rcases y.2 with ⟨⟨σ, hσ⟩, hy⟩
    exact ⟨⟨σ, hσ⟩, ϕ.injective (by simpa [← hy] using hϕ σ hσ)⟩⟩
  left_inv x := Subtype.ext (ϕ.symm_apply_apply x.1)
  right_inv y := Subtype.ext (ϕ.apply_symm_apply y.1)
  map_mul' x₁ x₂ := Subtype.ext (map_mul ϕ x₁.1 x₂.1)

/-- Explicit subtype characterization of `PaperLib.EllipticGaloisRep.inertiaRangeMulEquiv`. -/
theorem inertiaRangeMulEquiv_def {G H₁ H₂ : Type*} [Group G] [Group H₁] [Group H₂]
    (I : Subgroup G) (ρ₁ : G →* H₁) (ρ₂ : G →* H₂) (ϕ : H₁ ≃* H₂)
    (hϕ : ∀ σ ∈ I, ϕ (ρ₁ σ) = ρ₂ σ) (x : (ρ₁.comp I.subtype).range) :
    inertiaRangeMulEquiv I ρ₁ ρ₂ ϕ hϕ x =
      ⟨ϕ x.1, by
        rcases x.2 with ⟨⟨σ, hσ⟩, hx⟩
        exact ⟨⟨σ, hσ⟩, by simpa [← hx] using (hϕ σ hσ).symm⟩⟩ :=
  rfl

/-- Applying `PaperLib.EllipticGaloisRep.inertiaRangeMulEquiv` acts on the underlying element via
$\phi$. -/
@[simp, grind =]
lemma inertiaRangeMulEquiv_apply {G H₁ H₂ : Type*} [Group G] [Group H₁] [Group H₂]
    (I : Subgroup G) (ρ₁ : G →* H₁) (ρ₂ : G →* H₂) (ϕ : H₁ ≃* H₂)
    (hϕ : ∀ σ ∈ I, ϕ (ρ₁ σ) = ρ₂ σ) (x : (ρ₁.comp I.subtype).range) :
    (inertiaRangeMulEquiv I ρ₁ ρ₂ ϕ hϕ x : H₂) = ϕ x.1 :=
  rfl

/-- Applying the inverse of `PaperLib.EllipticGaloisRep.inertiaRangeMulEquiv` acts via
$\phi^{-1}$. -/
@[simp, grind =]
lemma inertiaRangeMulEquiv_symm_apply {G H₁ H₂ : Type*} [Group G] [Group H₁] [Group H₂]
    (I : Subgroup G) (ρ₁ : G →* H₁) (ρ₂ : G →* H₂) (ϕ : H₁ ≃* H₂)
    (hϕ : ∀ σ ∈ I, ϕ (ρ₁ σ) = ρ₂ σ) (y : (ρ₂.comp I.subtype).range) :
    ((inertiaRangeMulEquiv I ρ₁ ρ₂ ϕ hϕ).symm y : H₁) = ϕ.symm y.1 :=
  rfl

/-- Any group isomorphism $\phi : H_1 \simeq^* H_2$ intertwining $\rho_1$ and $\rho_2$ on $I \le G$
preserves the `Nat.card` of the restricted image. -/
theorem inertia_range_natCard_eq {G H₁ H₂ : Type*} [Group G] [Group H₁] [Group H₂]
    (I : Subgroup G) (ρ₁ : G →* H₁) (ρ₂ : G →* H₂) (ϕ : H₁ ≃* H₂)
    (hϕ : ∀ σ ∈ I, ϕ (ρ₁ σ) = ρ₂ σ) :
    Nat.card (ρ₁.comp I.subtype).range = Nat.card (ρ₂.comp I.subtype).range :=
  Nat.card_congr (inertiaRangeMulEquiv I ρ₁ ρ₂ ϕ hϕ).toEquiv

/-- Inertia image cardinality non-equality: if $p \ge 5$ is prime, $p \mid |\rho_1(I)|$, and
$|\rho_2(I)| \mid 24$, then $|\rho_1(I)| \ne |\rho_2(I)|$. -/
theorem inertia_card_ne_of_prime_dvd_of_dvd_24 {G H₁ H₂ : Type*} [Group G] [Group H₁] [Group H₂]
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (I : Subgroup G) (ρ₁ : G →* H₁) (ρ₂ : G →* H₂)
    (h₁ : p ∣ Nat.card (ρ₁.comp I.subtype).range)
    (h₂ : Nat.card (ρ₂.comp I.subtype).range ∣ 24) :
    Nat.card (ρ₁.comp I.subtype).range ≠ Nat.card (ρ₂.comp I.subtype).range :=
  ne_of_prime_dvd_of_dvd_24 hp hp5 h₁ h₂

/-- General inertia divisibility obstruction to representation isomorphism: if
$d \mid |\rho_1(I)|$, $|\rho_2(I)| \mid m$, and $d \nmid m$, then there is no group isomorphism
$\phi : H_1 \simeq^* H_2$ intertwining $\rho_1$ and $\rho_2$ on $I$. -/
theorem not_isomorphic_of_inertia_dvd_of_not_dvd {G H₁ H₂ : Type*}
    [Group G] [Group H₁] [Group H₂] {d m : ℕ} (I : Subgroup G) (ρ₁ : G →* H₁) (ρ₂ : G →* H₂)
    (h₁ : d ∣ Nat.card (ρ₁.comp I.subtype).range)
    (h₂ : Nat.card (ρ₂.comp I.subtype).range ∣ m) (hndvd : ¬ d ∣ m) :
    ¬ ∃ ϕ : H₁ ≃* H₂, ∀ σ ∈ I, ϕ (ρ₁ σ) = ρ₂ σ := by
  rintro ⟨ϕ, hϕ⟩
  rw [inertia_range_natCard_eq I ρ₁ ρ₂ ϕ hϕ] at h₁
  exact hndvd (dvd_trans h₁ h₂)

/-- Inertia argument against representation isomorphism: if $p \ge 5$ is prime,
$p \mid |\rho_1(I)|$, and $|\rho_2(I)| \mid 24$, then no group isomorphism $\phi : H_1 \simeq^* H_2$
satisfies $\phi(\rho_1(\sigma)) = \rho_2(\sigma)$ for all $\sigma \in I$. -/
theorem not_isomorphic_of_inertia_prime_dvd_of_dvd_24 {G H₁ H₂ : Type*}
    [Group G] [Group H₁] [Group H₂] {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (I : Subgroup G)
    (ρ₁ : G →* H₁) (ρ₂ : G →* H₂)
    (h₁ : p ∣ Nat.card (ρ₁.comp I.subtype).range)
    (h₂ : Nat.card (ρ₂.comp I.subtype).range ∣ 24) :
    ¬ ∃ ϕ : H₁ ≃* H₂, ∀ σ ∈ I, ϕ (ρ₁ σ) = ρ₂ σ :=
  not_isomorphic_of_inertia_dvd_of_not_dvd I ρ₁ ρ₂ h₁ h₂ (not_dvd_24_of_prime_ge_five hp hp5)

/-- Non-isomorphism criterion combining ordinary characteristic-$p$ upper-triangular inertia with
a potential-good-reduction bound dividing $24$: for prime $p \ge 5$ and a commutative ring $R$ of
characteristic $p$, if $\rho_1|_I$ is ordinary upper-triangular with diagonal $(\psi, 1)$ and
nonsplit on $\ker(\psi)$, while $|\rho_2(I)| \mid 24$, then no group isomorphism
$\phi : \mathrm{GL}_2(R) \simeq^* H_2$ intertwines $\rho_1$ and $\rho_2$ on $I$. -/
theorem not_isomorphic_of_ordinary_nonsplit_of_dvd_24 {G H₂ R : Type*}
    [Group G] [Group H₂] [CommRing R] {p : ℕ} [CharP R p] (hp : p.Prime) (hp5 : 5 ≤ p)
    (I : Subgroup G) (ρ₁ : G →* Matrix.GeneralLinearGroup (Fin 2) R) (ρ₂ : G →* H₂)
    (ψ : I →* Rˣ) (hρ₁ : IsUpperTriangularInertiaRep (ρ₁.comp I.subtype) ψ 1)
    (hns : ∃ σ : I, ψ σ = 1 ∧ (ρ₁ σ.1).1 0 1 ≠ 0)
    (h₂ : Nat.card (ρ₂.comp I.subtype).range ∣ 24) :
    ¬ ∃ ϕ : Matrix.GeneralLinearGroup (Fin 2) R ≃* H₂, ∀ σ ∈ I, ϕ (ρ₁ σ) = ρ₂ σ := by
  have h₁ : p ∣ Nat.card (ρ₁.comp I.subtype).range :=
    hρ₁.prime_dvd_natCard_range_of_nonsplit hp hns
  exact not_isomorphic_of_inertia_prime_dvd_of_dvd_24 hp hp5 I ρ₁ ρ₂ h₁ h₂

end InertiaArgument

end PaperLib.EllipticGaloisRep

section Witnesses

open PaperLib.EllipticGaloisRep

example :
    krausConductorDefect .good 2 = 0 ∧
      krausConductorDefect .multiplicative 1 = 0 ∧
      krausConductorDefect .multiplicative 2 = 1 ∧
      krausConductorDefect .multiplicative 0 = -1 ∧
      krausConductorDefect .additive 0 = 0 := by
  decide

example :
    krausConductorDefect .good 2 = 0 :=
  (krausConductorDefect_eq_zero_iff .good (invDim := 2) (by decide)).mpr (Or.inl ⟨rfl, rfl⟩)

example :
    krausConductorDefect .multiplicative 1 = 0 :=
  (krausConductorDefect_eq_zero_iff .multiplicative (invDim := 1) (by decide)).mpr
    (Or.inr (Or.inl ⟨rfl, rfl⟩))

example :
    krausConductorDefect .additive 0 = 0 :=
  (krausConductorDefect_eq_zero_iff .additive (invDim := 0) (by decide)).mpr
    (Or.inr (Or.inr ⟨rfl, rfl⟩))

example :
    serreConductorExp .good 5 4 = 0 ∧
      serreConductorExp .multiplicative 5 10 = 0 ∧
      serreConductorExp .multiplicative 5 4 = 1 :=
  ⟨(serreConductorExp_eq_zero_iff .good 5 4).mpr (Or.inl rfl),
   (serreConductorExp_eq_zero_iff .multiplicative 5 10).mpr (Or.inr ⟨rfl, ⟨2, rfl⟩⟩),
   by decide⟩

example :
    IsUpperTriangularInertiaRep (upperTriangularTransvection (R := ZMod 2)) 1 1 ∧
      orderOf (upperTriangularTransvection (R := ZMod 2) (Multiplicative.ofAdd 1)) = 2 ∧
      2 ∣ Nat.card (upperTriangularTransvection (R := ZMod 2)).range := by
  refine ⟨isUpperTriangularInertiaRep_upperTriangularTransvection, ?_, ?_⟩
  · exact isUpperTriangularInertiaRep_upperTriangularTransvection.orderOf_eq_prime_of_char_eq_one
      Nat.prime_two rfl (by simp)
  · exact
      isUpperTriangularInertiaRep_upperTriangularTransvection.prime_dvd_natCard_range_of_nonsplit
        Nat.prime_two ⟨Multiplicative.ofAdd 1, rfl, by simp⟩

example :
    ¬ IsUpperTriangularInertiaRep
      (1 : ℤˣ →* Matrix.GeneralLinearGroup (Fin 2) ℤ) (MonoidHom.id ℤˣ) 1 := by
  intro h
  exact absurd (h (-1)).1 (by decide)

example :
    ¬ ∃ ϕ : Matrix.GeneralLinearGroup (Fin 2) (ZMod 5) ≃* Multiplicative Unit,
        ∀ σ ∈ (⊤ : Subgroup (Multiplicative (ZMod 5))),
          ϕ (upperTriangularTransvection (R := ZMod 5) σ) =
            (1 : Multiplicative (ZMod 5) →* Multiplicative Unit) σ := by
  refine not_isomorphic_of_ordinary_nonsplit_of_dvd_24 (by decide : Nat.Prime 5) (by decide)
    (⊤ : Subgroup (Multiplicative (ZMod 5))) (upperTriangularTransvection (R := ZMod 5))
    (1 : Multiplicative (ZMod 5) →* Multiplicative Unit) 1 ?_ ?_ ?_
  · intro σ
    exact isUpperTriangularInertiaRep_upperTriangularTransvection σ.1
  · exact ⟨⟨Multiplicative.ofAdd 1, trivial⟩, rfl, by decide⟩
  · have h1 : Nat.card ((1 : Multiplicative (ZMod 5) →* Multiplicative Unit).comp
        (⊤ : Subgroup _).subtype).range = 1 :=
      Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, ⟨⟨1, OneMemClass.one_mem _⟩⟩⟩
    rw [h1]
    exact one_dvd 24

end Witnesses

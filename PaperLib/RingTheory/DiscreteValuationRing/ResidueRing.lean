/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.FieldTheory.Separable
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.Unramified.Basic

import Mathlib.RingTheory.Unramified.LocalRing

/-!
# Truncated Residue Rings and Unramified Maximal Ideals

This module develops the projective system of truncated residue rings
$\mathrm{Res}(R, k) = R / \mathfrak{m}_R^k$ of a commutative local ring $R$, their local principal
ideal ring structure, and the classification of all ideals of $\mathrm{Res}(R, k)$ over a discrete
valuation ring by powers of a uniformizer up to exponent $k$. It further introduces the
unramified-maximal-ideal condition $\mathfrak{m}_R S = \mathfrak{m}_S$
(`PaperLib.IsLocalRing.HasUnramifiedMaximalIdeal`) for algebras of commutative local rings, bridges
it with `Algebra.FormallyUnramified`, proves base change and free-module basis reduction to
$\mathrm{Res}(S, k)$ and $\overline{S}$ together with ideal contraction
$\varphi^{-1}(\mathfrak{m}_S^k) = \mathfrak{m}_R^k$, and evaluates these constructions on
$\mathbb{Z}_p$ and $F\llbracket X \rrbracket$.

All results in this module are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.IsLocalRing.ResidueRing`, `PaperLib.IsLocalRing.toResidueRing`,
  `PaperLib.IsLocalRing.ResidueRing.castLE`,
  `PaperLib.IsLocalRing.ResidueRing.equivResidueField`: the $k$-th residue ring
  $\mathrm{Res}(R, k) = R / \mathfrak{m}_R^k$, quotient projection, transition homomorphisms, and
  level-$1$ isomorphism with `IsLocalRing.ResidueField R`.
* `PaperLib.IsLocalRing.ResidueRing.residueFieldEquivBase`,
  `PaperLib.IsLocalRing.ResidueRing.idealExp`: canonical residue-field identification
  $\overline{\mathrm{Res}(R, k)} \simeq \overline{R}$ ($k \ge 1$) and the unique generator
  exponent $0 \le j \le k$ of an ideal $I \le \mathrm{Res}(R, k)$ over a discrete valuation ring.
* `PaperLib.IsLocalRing.HasUnramifiedMaximalIdeal`: typeclass asserting that an algebra $R \to S$
  of commutative local rings satisfies $\mathfrak{m}_R S = \mathfrak{m}_S$.
* `PaperLib.IsLocalRing.HasUnramifiedMaximalIdeal.tensorEquivResidueRing`,
  `PaperLib.IsLocalRing.HasUnramifiedMaximalIdeal.basisResidueRing`,
  `PaperLib.IsLocalRing.HasUnramifiedMaximalIdeal.tensorEquivResidueField`,
  `PaperLib.IsLocalRing.HasUnramifiedMaximalIdeal.basisResidueField`: base-change isomorphisms and
  reduced bases over $\mathrm{Res}(R, k)$ and $\overline{R}$.
* `PaperLib.PadicInt.residueRingEquivZModPow`, `PaperLib.PowerSeries.residueRingOneEquiv`:
  concrete residue-ring identifications for $\mathbb{Z}_p$ and $F\llbracket X \rrbracket$.

## Main results

* `PaperLib.IsLocalRing.maximalIdeal_pow_ne_top`,
  `PaperLib.IsLocalRing.ResidueRing.isUnit_toResidueRing_iff`,
  `PaperLib.IsLocalRing.ResidueRing.maximalIdeal_eq`,
  `PaperLib.IsLocalRing.ResidueRing.residueFieldEquivBase_map_castLE`,
  `PaperLib.IsLocalRing.ResidueRing.ker_castLE`,
  `PaperLib.IsLocalRing.ResidueRing.ker_castLE_of_irreducible`,
  `PaperLib.IsLocalRing.ResidueRing.existsUnique_eq_span_pow`: local principal ideal ring
  structure, unit criterion, residue-field compatibility, transition kernels, and ideal
  classification $I = (\pi_k(\varpi)^j)$ ($0 \le j \le k$) over a discrete valuation ring.
* `PaperLib.IsLocalRing.HasUnramifiedMaximalIdeal.of_formallyUnramified`,
  `PaperLib.IsLocalRing.HasUnramifiedMaximalIdeal.formallyUnramified_of_isSeparable`,
  `PaperLib.PowerSeries.hasUnramifiedMaximalIdeal`,
  `PaperLib.PowerSeries.not_hasUnramifiedMaximalIdeal`: bridges with formal unramifiedness and
  formal power series positive/negative benchmarks.
* `PaperLib.IsLocalRing.HasUnramifiedMaximalIdeal.mem_maximalIdeal_pow_iff_repr`,
  `PaperLib.IsLocalRing.HasUnramifiedMaximalIdeal.comap_maximalIdeal_pow`,
  `PaperLib.IsLocalRing.HasUnramifiedMaximalIdeal.algebraMap_residueRing_injective`: coordinatewise
  characterization of $\mathfrak{m}_S^k$, ideal contraction
  $\varphi^{-1}(\mathfrak{m}_S^k) = \mathfrak{m}_R^k$, and injectivity of
  $\mathrm{Res}(R, k) \to \mathrm{Res}(S, k)$.
* `PaperLib.PadicInt.card_residueRing`, `PaperLib.PadicInt.residueField_residue`,
  `PaperLib.PadicInt.residueField_symm_toZMod`: explicit cardinality and residue-field formulas on
  $\mathbb{Z}_p$.

## References

* [J.-P. Serre, *Corps locaux*][serre1968] (1968), Hermann, Paris No. VIII, Ch. I, §§1--7 & Ch. III,
  MR354618.
* [H. Matsumura, *Commutative Ring Theory*][matsumura1987] (1987), Cambridge University Press, Ch. 4
  & Ch. 9, §§11, 25, doi:10.1017/cbo9781139171762, ISBN 978-1-139-17176-2.
* [N. Bourbaki, *Commutative algebra. Chapters 1--7*][bourbaki1989b] (1989), Springer-Verlag,
  Berlin, Ch. VI, §3, ISBN 3-540-19371-5.

## Tags

local ring, discrete valuation ring, residue ring, unramified maximal ideal, basis reduction
-/

public section

open scoped TensorProduct

namespace PaperLib

/-! ### 1. Truncated residue rings and projective transition maps -/

namespace IsLocalRing

section ResidueRings

variable (R : Type*) [CommRing R] [_root_.IsLocalRing R]

/-- The $k$-th truncated residue ring $\mathrm{Res}(R, k) := R / \mathfrak{m}_R^k$ of a commutative
local ring $R$. -/
@[expose]
def ResidueRing (k : ℕ) : Type _ :=
  R ⧸ (_root_.IsLocalRing.maximalIdeal R) ^ k
deriving CommRing, Inhabited

/-- The canonical quotient ring homomorphism $\pi_k : R \to \mathrm{Res}(R, k)$. -/
@[expose]
def toResidueRing (k : ℕ) : R →+* ResidueRing R k :=
  Ideal.Quotient.mk ((_root_.IsLocalRing.maximalIdeal R) ^ k)

/-- Definitional unfolding of `PaperLib.IsLocalRing.toResidueRing` as the quotient map modulo
$\mathfrak{m}_R^k$. -/
theorem toResidueRing_def (k : ℕ) :
    toResidueRing R k = Ideal.Quotient.mk ((_root_.IsLocalRing.maximalIdeal R) ^ k) := rfl

/-- Canonical $R_0$-algebra structure on $\mathrm{Res}(R, k)$ induced by `[Algebra R₀ R]`. -/
instance ResidueRing.instAlgebra {R₀ : Type*} [CommRing R₀] [Algebra R₀ R] (k : ℕ) :
    Algebra R₀ (ResidueRing R k) :=
  inferInstanceAs <| Algebra R₀ (R ⧸ (_root_.IsLocalRing.maximalIdeal R) ^ k)

/-- Scalar tower compatibility $R_1 \to R_2 \to \mathrm{Res}(R, k)$ induced by
$R_1 \to R_2 \to R$. -/
instance ResidueRing.instIsScalarTower {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]
    [Algebra R₁ R₂] [Algebra R₁ R] [Algebra R₂ R] [IsScalarTower R₁ R₂ R] (k : ℕ) :
    IsScalarTower R₁ R₂ (ResidueRing R k) :=
  inferInstanceAs <| IsScalarTower R₁ R₂ (R ⧸ (_root_.IsLocalRing.maximalIdeal R) ^ k)

/-- The canonical algebra map $R \to \mathrm{Res}(R, k)$ coincides with `toResidueRing R k`. -/
@[simp]
theorem ResidueRing.algebraMap_eq (k : ℕ) : algebraMap R (ResidueRing R k) = toResidueRing R k :=
  rfl

/-- The canonical quotient ring homomorphism $\pi_k : R \to \mathrm{Res}(R, k)$ is surjective. -/
theorem ResidueRing.toResidueRing_surjective (k : ℕ) : Function.Surjective (toResidueRing R k) :=
  Ideal.Quotient.mk_surjective

/-- An element $x \in R$ maps to $0$ in $\mathrm{Res}(R, k)$ iff $x \in \mathfrak{m}_R^k$. -/
@[simp, grind =]
theorem ResidueRing.toResidueRing_eq_zero_iff (k : ℕ) (x : R) :
    toResidueRing R k x = 0 ↔ x ∈ (_root_.IsLocalRing.maximalIdeal R) ^ k :=
  Ideal.Quotient.eq_zero_iff_mem

variable {R}

/-- Two elements $x, y \in R$ have equal images in $\mathrm{Res}(R, k)$ iff
$x - y \in \mathfrak{m}_R^k$. -/
theorem ResidueRing.toResidueRing_eq_iff (k : ℕ) {x y : R} :
    toResidueRing R k x = toResidueRing R k y ↔ x - y ∈ (_root_.IsLocalRing.maximalIdeal R) ^ k :=
  Ideal.Quotient.eq

variable (R) in
/-- The kernel of $\pi_k : R \to \mathrm{Res}(R, k)$ is $\mathfrak{m}_R^k$. -/
@[simp]
theorem ResidueRing.ker_toResidueRing (k : ℕ) :
    RingHom.ker (toResidueRing R k) = (_root_.IsLocalRing.maximalIdeal R) ^ k :=
  Ideal.mk_ker

/-- For $k \le m$, the transition ring homomorphism
$\pi_{m, k} : \mathrm{Res}(R, m) \to \mathrm{Res}(R, k)$. -/
@[expose]
def ResidueRing.castLE {k m : ℕ} (hkm : k ≤ m) : ResidueRing R m →+* ResidueRing R k :=
  Ideal.Quotient.factor (Ideal.pow_le_pow_right hkm)

/-- Definitional unfolding of `PaperLib.IsLocalRing.ResidueRing.castLE` via
`Ideal.Quotient.factor`. -/
theorem ResidueRing.castLE_def {k m : ℕ} (hkm : k ≤ m) :
    ResidueRing.castLE (R := R) hkm = Ideal.Quotient.factor (Ideal.pow_le_pow_right hkm) := rfl

/-- For $k \le m$, $\pi_{m, k}$ maps $\pi_m(x)$ to $\pi_k(x)$. -/
@[simp, grind =]
theorem ResidueRing.castLE_mk {k m : ℕ} (hkm : k ≤ m) (x : R) :
    ResidueRing.castLE hkm (toResidueRing R m x) = toResidueRing R k x :=
  Ideal.Quotient.factor_mk (Ideal.pow_le_pow_right hkm) x

/-- At $m = k$, the transition homomorphism $\pi_{k, k}$ is the identity on $\mathrm{Res}(R, k)$. -/
@[simp]
theorem ResidueRing.castLE_rfl (k : ℕ) :
    ResidueRing.castLE (R := R) (le_refl k) = RingHom.id (ResidueRing R k) := by
  ext z
  obtain ⟨x, rfl⟩ := ResidueRing.toResidueRing_surjective R k z
  rfl

/-- For $k \le m \le n$, composing $\pi_{m, k}$ and $\pi_{n, m}$ yields $\pi_{n, k}$. -/
@[simp]
theorem ResidueRing.castLE_comp_castLE {k m n : ℕ} (hkm : k ≤ m) (hmn : m ≤ n) :
    (ResidueRing.castLE (R := R) hkm).comp (ResidueRing.castLE (R := R) hmn) =
      ResidueRing.castLE (R := R) (hkm.trans hmn) := by
  ext z
  obtain ⟨x, rfl⟩ := ResidueRing.toResidueRing_surjective R n z
  rfl

/-- For $k \le m$, the transition homomorphism $\pi_{m, k}$ is surjective. -/
theorem ResidueRing.castLE_surjective {k m : ℕ} (hkm : k ≤ m) :
    Function.Surjective (ResidueRing.castLE (R := R) hkm) :=
  Ideal.Quotient.factor_surjective (Ideal.pow_le_pow_right hkm)

variable (R) in
/-- Canonical ring isomorphism $\mathrm{Res}(R, 1) \simeq \overline{R} = R / \mathfrak{m}_R$. -/
@[expose]
def ResidueRing.equivResidueField : ResidueRing R 1 ≃+* _root_.IsLocalRing.ResidueField R :=
  Ideal.quotEquivOfEq (pow_one (_root_.IsLocalRing.maximalIdeal R))

variable (R) in
/-- Definitional unfolding of `PaperLib.IsLocalRing.ResidueRing.equivResidueField`. -/
theorem ResidueRing.equivResidueField_def :
    ResidueRing.equivResidueField R =
      Ideal.quotEquivOfEq (pow_one (_root_.IsLocalRing.maximalIdeal R)) :=
  rfl

/-- The canonical isomorphism $\mathrm{Res}(R, 1) \simeq \overline{R}$ maps $\pi_1(x)$ to
$\overline{x}$. -/
@[simp, grind =]
theorem ResidueRing.equivResidueField_mk (x : R) :
    ResidueRing.equivResidueField R (toResidueRing R 1 x) = _root_.IsLocalRing.residue R x := rfl

/-- The inverse isomorphism $\overline{R} \simeq \mathrm{Res}(R, 1)$ maps $\overline{x}$ to
$\pi_1(x)$. -/
@[simp, grind =]
theorem ResidueRing.equivResidueField_symm_mk (x : R) :
    (ResidueRing.equivResidueField R).symm (_root_.IsLocalRing.residue R x) =
      toResidueRing R 1 x :=
  rfl

/-! ### 2. Local principal ideal ring structure and ideal classification -/

/-- For $k \ge 1$, $\mathfrak{m}_R^k \ne \top$ in any commutative local ring $R$. -/
theorem maximalIdeal_pow_ne_top (k : ℕ) [NeZero k] :
    (_root_.IsLocalRing.maximalIdeal R) ^ k ≠ ⊤ := by
  intro htop
  apply Ideal.IsMaximal.ne_top (_root_.IsLocalRing.maximalIdeal.isMaximal R)
  exact top_unique (htop ▸ Ideal.pow_le_self (NeZero.ne k))

/-- For $k \ge 1$, the residue ring $\mathrm{Res}(R, k)$ of a commutative local ring is
nontrivial. -/
instance ResidueRing.instNontrivial (k : ℕ) [NeZero k] : Nontrivial (ResidueRing R k) :=
  Ideal.Quotient.nontrivial_iff.mpr (maximalIdeal_pow_ne_top k)

/-- For $k \ge 1$, the residue ring $\mathrm{Res}(R, k)$ of a commutative local ring is local. -/
instance ResidueRing.instIsLocalRing (k : ℕ) [NeZero k] :
    _root_.IsLocalRing (ResidueRing R k) :=
  _root_.IsLocalRing.of_surjective' (toResidueRing R k) (ResidueRing.toResidueRing_surjective R k)

/-- The residue ring $\mathrm{Res}(R, k)$ of a principal ideal local ring is a principal ideal
ring. -/
instance ResidueRing.instIsPrincipalIdealRing [IsPrincipalIdealRing R] (k : ℕ) :
    IsPrincipalIdealRing (ResidueRing R k) :=
  IsPrincipalIdealRing.of_surjective (toResidueRing R k)
    (ResidueRing.toResidueRing_surjective R k)

/-- For $k \ge 1$, $\pi_k(x) \in \mathrm{Res}(R, k)$ is a unit iff $x \in R$ is a unit. -/
@[simp, grind =]
theorem ResidueRing.isUnit_toResidueRing_iff (k : ℕ) [NeZero k] (x : R) :
    IsUnit (toResidueRing R k x) ↔ IsUnit x := by
  have : IsLocalHom (toResidueRing R k) :=
    IsLocalHom.of_surjective (toResidueRing R k) (ResidueRing.toResidueRing_surjective R k)
  exact isUnit_map_iff (toResidueRing R k) x

/-- For $k \ge 1$, the maximal ideal of $\mathrm{Res}(R, k)$ is $\pi_k(\mathfrak{m}_R)$. -/
theorem ResidueRing.maximalIdeal_eq (k : ℕ) [NeZero k] :
    _root_.IsLocalRing.maximalIdeal (ResidueRing R k) =
      Ideal.map (toResidueRing R k) (_root_.IsLocalRing.maximalIdeal R) :=
  (_root_.IsLocalRing.map_maximalIdeal_of_surjective (toResidueRing R k)
    (ResidueRing.toResidueRing_surjective R k)).symm

/-- For $k \ge 1$, canonical ring isomorphism $\overline{\mathrm{Res}(R, k)} \simeq \overline{R}$
from the third isomorphism theorem
$(R / \mathfrak{m}_R^k) / (\mathfrak{m}_R / \mathfrak{m}_R^k) \simeq R / \mathfrak{m}_R$. -/
@[expose]
noncomputable def ResidueRing.residueFieldEquivBase (k : ℕ) [NeZero k] :
    _root_.IsLocalRing.ResidueField (ResidueRing R k) ≃+* _root_.IsLocalRing.ResidueField R :=
  (Ideal.quotEquivOfEq (ResidueRing.maximalIdeal_eq k)).trans
    (DoubleQuot.quotQuotEquivQuotOfLE (Ideal.pow_le_self (NeZero.ne k)))

/-- Definitional unfolding of `PaperLib.IsLocalRing.ResidueRing.residueFieldEquivBase`. -/
theorem ResidueRing.residueFieldEquivBase_def (k : ℕ) [NeZero k] :
    ResidueRing.residueFieldEquivBase (R := R) k =
      (Ideal.quotEquivOfEq (ResidueRing.maximalIdeal_eq k)).trans
        (DoubleQuot.quotQuotEquivQuotOfLE (Ideal.pow_le_self (NeZero.ne k))) := rfl

/-- For $k \ge 1$, $\overline{\mathrm{Res}(R, k)} \simeq \overline{R}$ maps the residue class of
$\pi_k(x)$ to $\overline{x}$. -/
@[simp, grind =]
theorem ResidueRing.residueFieldEquivBase_residue_mk (k : ℕ) [NeZero k] (x : R) :
    ResidueRing.residueFieldEquivBase k
      (_root_.IsLocalRing.residue (ResidueRing R k) (toResidueRing R k x)) =
        _root_.IsLocalRing.residue R x :=
  rfl

/-- For $k \ge 1$, the inverse isomorphism $\overline{R} \simeq \overline{\mathrm{Res}(R, k)}$ maps
$\overline{x}$ to the residue class of $\pi_k(x)$. -/
@[simp, grind =]
theorem ResidueRing.residueFieldEquivBase_symm_residue (k : ℕ) [NeZero k] (x : R) :
    (ResidueRing.residueFieldEquivBase k).symm (_root_.IsLocalRing.residue R x) =
      _root_.IsLocalRing.residue (ResidueRing R k) (toResidueRing R k x) := rfl

/-- At truncation level $k = 1$, `ResidueRing.residueFieldEquivBase 1` agrees with the direct
level-$1$ isomorphism `ResidueRing.equivResidueField`. -/
@[simp]
theorem ResidueRing.residueFieldEquivBase_one_residue (z : ResidueRing R 1) :
    ResidueRing.residueFieldEquivBase 1 (_root_.IsLocalRing.residue (ResidueRing R 1) z) =
      ResidueRing.equivResidueField R z := by
  obtain ⟨x, rfl⟩ := ResidueRing.toResidueRing_surjective R 1 z
  rfl

/-- For $1 \le k \le m$, the transition homomorphism
$\pi_{m, k} : \mathrm{Res}(R, m) \to \mathrm{Res}(R, k)$ is a local ring homomorphism. -/
instance ResidueRing.instIsLocalHom_castLE {k m : ℕ} [NeZero k] [NeZero m] (hkm : k ≤ m) :
    IsLocalHom (ResidueRing.castLE (R := R) hkm) :=
  IsLocalHom.of_surjective (ResidueRing.castLE (R := R) hkm) (ResidueRing.castLE_surjective hkm)

/-- For $1 \le k \le m$, the canonical residue-field identifications
$\overline{\mathrm{Res}(R, k)} \simeq \overline{R}$ are compatible with the residue-field map
induced by $\pi_{m, k} : \mathrm{Res}(R, m) \to \mathrm{Res}(R, k)$. -/
@[simp]
theorem ResidueRing.residueFieldEquivBase_map_castLE {k m : ℕ} [NeZero k] [NeZero m]
    (hkm : k ≤ m) (z : _root_.IsLocalRing.ResidueField (ResidueRing R m)) :
    ResidueRing.residueFieldEquivBase k
        (_root_.IsLocalRing.ResidueField.map (ResidueRing.castLE (R := R) hkm) z) =
      ResidueRing.residueFieldEquivBase m z := by
  obtain ⟨y, rfl⟩ := _root_.IsLocalRing.residue_surjective z
  obtain ⟨x, rfl⟩ := ResidueRing.toResidueRing_surjective R m y
  rw [_root_.IsLocalRing.ResidueField.map_residue, ResidueRing.castLE_mk,
    ResidueRing.residueFieldEquivBase_residue_mk,
    ResidueRing.residueFieldEquivBase_residue_mk]

/-- For $k \le m$, the kernel of $\pi_{m, k} : \mathrm{Res}(R, m) \to \mathrm{Res}(R, k)$ is
$\pi_m(\mathfrak{m}_R^k)$. -/
theorem ResidueRing.ker_castLE {k m : ℕ} (hkm : k ≤ m) :
    RingHom.ker (ResidueRing.castLE (R := R) hkm) =
      Ideal.map (toResidueRing R m) ((_root_.IsLocalRing.maximalIdeal R) ^ k) := by
  have hcomap : Ideal.comap (toResidueRing R m) (RingHom.ker (ResidueRing.castLE (R := R) hkm)) =
      (_root_.IsLocalRing.maximalIdeal R) ^ k := by
    ext x
    simp
  rw [← hcomap, Ideal.map_comap_of_surjective (toResidueRing R m)
    (ResidueRing.toResidueRing_surjective R m)]

end ResidueRings

section DVRIdealClassification

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

private theorem comap_span_toResidueRing_pow {ϖ : R} (hϖ : Irreducible ϖ) {k m : ℕ}
    (hm : m ≤ k) :
    Ideal.comap (toResidueRing R k) (Ideal.span {toResidueRing R k ϖ ^ m}) =
      Ideal.span {ϖ ^ m} := by
  rw [← map_pow, ← Set.image_singleton, ← Ideal.map_span,
    Ideal.comap_map_of_surjective (toResidueRing R k)
      (ResidueRing.toResidueRing_surjective R k),
    ← RingHom.ker_eq_comap_bot, ResidueRing.ker_toResidueRing, hϖ.maximalIdeal_eq,
    Ideal.span_singleton_pow, sup_eq_left, Ideal.span_singleton_le_span_singleton]
  exact pow_dvd_pow ϖ hm

/-- Over a discrete valuation ring $R$ with irreducible uniformizer $\varpi$, the kernel of
$\pi_{m, k}$ ($k \le m$) is $(\pi_m(\varpi)^k)$. -/
theorem ResidueRing.ker_castLE_of_irreducible {ϖ : R} (hϖ : Irreducible ϖ) {k m : ℕ}
    (hkm : k ≤ m) :
    RingHom.ker (ResidueRing.castLE (R := R) hkm) = Ideal.span {toResidueRing R m ϖ ^ k} := by
  have hpow : (_root_.IsLocalRing.maximalIdeal R) ^ k = Ideal.span {ϖ ^ k} := by
    rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow]
  rw [ResidueRing.ker_castLE hkm, hpow, Ideal.map_span, Set.image_singleton, map_pow]

/-- Over a discrete valuation ring $R$ with irreducible uniformizer $\varpi$, every ideal
$I \le \mathrm{Res}(R, k)$ equals $(\pi_k(\varpi)^j)$ for a unique $0 \le j \le k$. -/
theorem ResidueRing.existsUnique_eq_span_pow
    {ϖ : R} (hϖ : Irreducible ϖ) (k : ℕ) (I : Ideal (ResidueRing R k)) :
    ∃! j, j ≤ k ∧ I = Ideal.span {toResidueRing R k ϖ ^ j} := by
  let J : Ideal R := Ideal.comap (toResidueRing R k) I
  have hle : (_root_.IsLocalRing.maximalIdeal R) ^ k ≤ J := fun x hx ↦ by
    rw [Ideal.mem_comap, (ResidueRing.toResidueRing_eq_zero_iff R k x).mpr hx]
    exact Ideal.zero_mem I
  have hJ : J ≠ ⊥ := fun hbot ↦ by
    have hpow : ϖ ^ k ∈ (_root_.IsLocalRing.maximalIdeal R) ^ k := by
      rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow]
      exact Ideal.mem_span_singleton_self (ϖ ^ k)
    exact pow_ne_zero k hϖ.ne_zero (Ideal.mem_bot.mp (hbot ▸ hle hpow))
  obtain ⟨j, hj⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hJ hϖ
  have hjk : j ≤ k := by
    rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow, hj,
      Ideal.span_singleton_le_span_singleton, ← IsDiscreteValuationRing.addVal_le_iff_dvd,
      hϖ.addVal_pow, hϖ.addVal_pow] at hle
    exact WithTop.coe_le_coe.mp hle
  have hI : I = Ideal.map (toResidueRing R k) J :=
    (Ideal.map_comap_of_surjective (toResidueRing R k)
      (ResidueRing.toResidueRing_surjective R k) I).symm
  have hI_eq : I = Ideal.span {toResidueRing R k ϖ ^ j} := by
    rw [hI, hj, Ideal.map_span, Set.image_singleton, map_pow]
  refine ⟨j, ⟨hjk, hI_eq⟩, fun j' ⟨hj'k, hj'⟩ ↦ ?_⟩
  have hval : IsDiscreteValuationRing.addVal R (ϖ ^ j') =
      IsDiscreteValuationRing.addVal R (ϖ ^ j) := by
    rw [IsDiscreteValuationRing.addVal_eq_iff_associated, ← Ideal.span_singleton_eq_span_singleton,
      ← comap_span_toResidueRing_pow hϖ hj'k, ← hj', hI_eq, comap_span_toResidueRing_pow hϖ hjk]
  rw [hϖ.addVal_pow, hϖ.addVal_pow] at hval
  exact WithTop.coe_inj.mp hval

/-- Over a discrete valuation ring $R$ with irreducible uniformizer $\varpi$, the unique exponent
$j \in \{0, \dots, k\}$ such that $I = (\pi_k(\varpi)^j)$. -/
@[expose]
noncomputable def ResidueRing.idealExp {ϖ : R} (hϖ : Irreducible ϖ) {k : ℕ}
    (I : Ideal (ResidueRing R k)) : ℕ :=
  (ResidueRing.existsUnique_eq_span_pow hϖ k I).exists.choose

/-- Definitional unfolding of `PaperLib.IsLocalRing.ResidueRing.idealExp`. -/
theorem ResidueRing.idealExp_def {ϖ : R} (hϖ : Irreducible ϖ) {k : ℕ}
    (I : Ideal (ResidueRing R k)) :
    ResidueRing.idealExp hϖ I = (ResidueRing.existsUnique_eq_span_pow hϖ k I).exists.choose := rfl

/-- For any ideal $I \le \mathrm{Res}(R, k)$, its generator exponent satisfies $j \le k$. -/
theorem ResidueRing.idealExp_le {ϖ : R} (hϖ : Irreducible ϖ) {k : ℕ}
    (I : Ideal (ResidueRing R k)) : ResidueRing.idealExp hϖ I ≤ k :=
  (ResidueRing.existsUnique_eq_span_pow hϖ k I).exists.choose_spec.1

/-- Every ideal $I \le \mathrm{Res}(R, k)$ is generated by $\pi_k(\varpi)^{\mathrm{idealExp}(I)}$.
-/
theorem ResidueRing.eq_span_pow_idealExp {ϖ : R} (hϖ : Irreducible ϖ) {k : ℕ}
    (I : Ideal (ResidueRing R k)) :
    I = Ideal.span {toResidueRing R k ϖ ^ ResidueRing.idealExp hϖ I} :=
  (ResidueRing.existsUnique_eq_span_pow hϖ k I).exists.choose_spec.2

/-- If $0 \le j \le k$ and $I = (\pi_k(\varpi)^j)$, then $j = \mathrm{idealExp}(I)$. -/
theorem ResidueRing.eq_idealExp_of_eq_span_pow {ϖ : R} (hϖ : Irreducible ϖ) {k : ℕ}
    {I : Ideal (ResidueRing R k)} {j : ℕ} (hjk : j ≤ k)
    (hI : I = Ideal.span {toResidueRing R k ϖ ^ j}) : j = ResidueRing.idealExp hϖ I :=
  (ResidueRing.existsUnique_eq_span_pow hϖ k I).unique ⟨hjk, hI⟩
    ⟨ResidueRing.idealExp_le hϖ I, ResidueRing.eq_span_pow_idealExp hϖ I⟩

end DVRIdealClassification

/-! ### 3. Unramified maximal ideals and formal unramifiedness -/

/-- An algebra $R \to S$ of commutative local rings has an *unramified maximal ideal* if
$\mathfrak{m}_R S = \mathfrak{m}_S$. -/
class HasUnramifiedMaximalIdeal (R S : Type*) [CommRing R] [_root_.IsLocalRing R]
    [CommRing S] [_root_.IsLocalRing S] [Algebra R S] : Prop where
  /-- The extended ideal of the maximal ideal of $R$ in $S$ equals the maximal ideal of $S$. -/
  map_maximalIdeal_eq :
    Ideal.map (algebraMap R S) (_root_.IsLocalRing.maximalIdeal R) =
      _root_.IsLocalRing.maximalIdeal S

/-- Characterization of unramified maximal ideals: $\mathfrak{m}_R S = \mathfrak{m}_S$. -/
theorem hasUnramifiedMaximalIdeal_iff (R S : Type*) [CommRing R] [_root_.IsLocalRing R]
    [CommRing S] [_root_.IsLocalRing S] [Algebra R S] :
    HasUnramifiedMaximalIdeal R S ↔
      Ideal.map (algebraMap R S) (_root_.IsLocalRing.maximalIdeal R) =
        _root_.IsLocalRing.maximalIdeal S :=
  ⟨fun h ↦ h.map_maximalIdeal_eq, fun h ↦ ⟨h⟩⟩

/-- Every commutative local ring $R$ has unramified maximal ideal over itself. -/
instance HasUnramifiedMaximalIdeal.instSelf (R : Type*) [CommRing R] [_root_.IsLocalRing R] :
    HasUnramifiedMaximalIdeal R R where
  map_maximalIdeal_eq := Ideal.map_id (_root_.IsLocalRing.maximalIdeal R)

/-- Any algebra $R \to S$ of commutative local rings with unramified maximal ideal is a local ring
homomorphism. -/
instance HasUnramifiedMaximalIdeal.instIsLocalHom {R S : Type*} [CommRing R] [_root_.IsLocalRing R]
    [CommRing S] [_root_.IsLocalRing S] [Algebra R S] [HasUnramifiedMaximalIdeal R S] :
    IsLocalHom (algebraMap R S) :=
  ((_root_.IsLocalRing.local_hom_tfae (algebraMap R S)).out 1 3).mpr
    (HasUnramifiedMaximalIdeal.map_maximalIdeal_eq (R := R) (S := S)).le

/-- Any local algebra of commutative local rings that is essentially of finite type and formally
unramified has unramified maximal ideal. -/
theorem HasUnramifiedMaximalIdeal.of_formallyUnramified (R S : Type*) [CommRing R]
    [_root_.IsLocalRing R] [CommRing S] [_root_.IsLocalRing S] [Algebra R S]
    [IsLocalHom (algebraMap R S)] [Algebra.EssFiniteType R S] [Algebra.FormallyUnramified R S] :
    HasUnramifiedMaximalIdeal R S :=
  ⟨Algebra.FormallyUnramified.map_maximalIdeal⟩

/-- Conversely, an essentially-of-finite-type algebra $R \to S$ of commutative local rings with
unramified maximal ideal and separable residue-field extension $\overline{S} / \overline{R}$ is
formally unramified. -/
theorem HasUnramifiedMaximalIdeal.formallyUnramified_of_isSeparable (R S : Type*)
    [CommRing R] [_root_.IsLocalRing R] [CommRing S] [_root_.IsLocalRing S] [Algebra R S]
    [Algebra.EssFiniteType R S] [HasUnramifiedMaximalIdeal R S]
    [Algebra.IsSeparable (_root_.IsLocalRing.ResidueField R)
      (_root_.IsLocalRing.ResidueField S)] :
    Algebra.FormallyUnramified R S :=
  Algebra.FormallyUnramified.of_map_maximalIdeal
    (HasUnramifiedMaximalIdeal.map_maximalIdeal_eq (R := R) (S := S))

end IsLocalRing

namespace PowerSeries

/-- For any extension of fields $F \to E$, the coefficientwise power series extension
$F\llbracket X \rrbracket \to E\llbracket X \rrbracket$ has unramified maximal ideal. -/
theorem hasUnramifiedMaximalIdeal (F E : Type*) [Field F] [Field E] [Algebra F E] :
    IsLocalRing.HasUnramifiedMaximalIdeal (_root_.PowerSeries F) (_root_.PowerSeries E) := by
  refine ⟨?_⟩
  have halg : algebraMap (_root_.PowerSeries F) (_root_.PowerSeries E) =
      _root_.PowerSeries.map (algebraMap F E) :=
    RingHom.ext (_root_.PowerSeries.algebraMap_apply'' E)
  rw [halg, _root_.PowerSeries.maximalIdeal_eq_span_X, _root_.PowerSeries.maximalIdeal_eq_span_X,
    Ideal.map_span, Set.image_singleton, _root_.PowerSeries.map_X]

/-- Over any field $F$, the constant-series algebra $F \to F\llbracket X \rrbracket$ does not have
unramified maximal ideal. -/
theorem not_hasUnramifiedMaximalIdeal (F : Type*) [Field F] :
    ¬ IsLocalRing.HasUnramifiedMaximalIdeal F (_root_.PowerSeries F) := by
  rw [IsLocalRing.hasUnramifiedMaximalIdeal_iff, _root_.IsLocalRing.maximalIdeal_eq_bot,
    Ideal.map_bot]
  exact Ne.symm (IsDiscreteValuationRing.not_a_field (_root_.PowerSeries F))

end PowerSeries

namespace IsLocalRing

/-! ### 4. Basis reduction and ideal contraction in extensions with unramified maximal ideal -/

section BasisReduction

variable {R S : Type*} [CommRing R] [_root_.IsLocalRing R] [CommRing S] [_root_.IsLocalRing S]
  [Algebra R S] [HasUnramifiedMaximalIdeal R S]

/-- In an extension $R \to S$ with unramified maximal ideal, $\mathfrak{m}_S^k = \mathfrak{m}_R^k S$
for every $k \in \mathbb{N}$. -/
theorem HasUnramifiedMaximalIdeal.maximalIdeal_pow_eq (k : ℕ) :
    (_root_.IsLocalRing.maximalIdeal S) ^ k =
      Ideal.map (algebraMap R S) ((_root_.IsLocalRing.maximalIdeal R) ^ k) := by
  rw [Ideal.map_pow, HasUnramifiedMaximalIdeal.map_maximalIdeal_eq (R := R) (S := S)]

/-- In an extension $R \to S$ with unramified maximal ideal, $\mathfrak{m}_R^k$ maps into
$\mathfrak{m}_S^k$. -/
theorem HasUnramifiedMaximalIdeal.le_comap_maximalIdeal_pow (k : ℕ) :
    (_root_.IsLocalRing.maximalIdeal R) ^ k ≤
      Ideal.comap (algebraMap R S) ((_root_.IsLocalRing.maximalIdeal S) ^ k) := by
  rw [HasUnramifiedMaximalIdeal.maximalIdeal_pow_eq (R := R) (S := S) k]
  exact Ideal.le_comap_map

/-- For an extension $R \to S$ with unramified maximal ideal, $\mathrm{Res}(S, k)$ is canonically a
$\mathrm{Res}(R, k)$-algebra. -/
instance HasUnramifiedMaximalIdeal.instAlgebraResidueRing (k : ℕ) :
    Algebra (ResidueRing R k) (ResidueRing S k) :=
  Ideal.Quotient.algebraQuotientOfLEComap
    (HasUnramifiedMaximalIdeal.le_comap_maximalIdeal_pow (R := R) (S := S) k)

/-- The induced algebra map $\mathrm{Res}(R, k) \to \mathrm{Res}(S, k)$ sends $\pi_k(r)$ to
$\pi_k(\varphi(r))$. -/
@[simp]
theorem HasUnramifiedMaximalIdeal.algebraMap_toResidueRing (k : ℕ) (r : R) :
    algebraMap (ResidueRing R k) (ResidueRing S k) (toResidueRing R k r) =
      toResidueRing S k (algebraMap R S r) := rfl

/-- Scalar tower compatibility $R \to \mathrm{Res}(R, k) \to \mathrm{Res}(S, k)$ for an extension
with unramified maximal ideal. -/
instance HasUnramifiedMaximalIdeal.instIsScalarTowerResidueRing (k : ℕ) :
    IsScalarTower R (ResidueRing R k) (ResidueRing S k) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

/-- Canonical $\mathrm{Res}(R, k)$-linear isomorphism
$\mathrm{Res}(R, k) \otimes_R S \simeq \mathrm{Res}(S, k)$. -/
@[expose]
noncomputable def HasUnramifiedMaximalIdeal.tensorEquivResidueRing (k : ℕ) :
    (ResidueRing R k ⊗[R] S) ≃ₗ[ResidueRing R k] ResidueRing S k := by
  let eR : (ResidueRing R k ⊗[R] S) ≃ₗ[R] ResidueRing S k :=
    (TensorProduct.quotTensorEquivQuotSMul S ((_root_.IsLocalRing.maximalIdeal R) ^ k)).trans
      ((Submodule.quotEquivOfEq _ _ (by
        rw [Ideal.smul_top_eq_map,
          ← HasUnramifiedMaximalIdeal.maximalIdeal_pow_eq (R := R) (S := S) k])).trans
        (Submodule.Quotient.restrictScalarsEquiv R ((_root_.IsLocalRing.maximalIdeal S) ^ k)))
  exact
    { eR with
      map_smul' := by
        rintro r x
        obtain ⟨r, rfl⟩ := ResidueRing.toResidueRing_surjective R k r
        dsimp only [RingHom.id_apply]
        rw [← ResidueRing.algebraMap_eq, algebraMap_smul, algebraMap_smul]
        exact eR.map_smul r x }

/-- The inverse of $\mathrm{Res}(R, k) \otimes_R S \simeq \mathrm{Res}(S, k)$ maps $\pi_k(x)$ to
$1 \otimes x$. -/
@[simp, grind =]
theorem HasUnramifiedMaximalIdeal.tensorEquivResidueRing_symm_mk (k : ℕ) (x : S) :
    (HasUnramifiedMaximalIdeal.tensorEquivResidueRing (R := R) (S := S) k).symm
      (toResidueRing S k x) = 1 ⊗ₜ[R] x := rfl

/-- The canonical isomorphism $\mathrm{Res}(R, k) \otimes_R S \simeq \mathrm{Res}(S, k)$ maps
$1 \otimes x$ to $\pi_k(x)$. -/
@[simp, grind =]
theorem HasUnramifiedMaximalIdeal.tensorEquivResidueRing_one_tmul (k : ℕ) (x : S) :
    HasUnramifiedMaximalIdeal.tensorEquivResidueRing (R := R) (S := S) k (1 ⊗ₜ[R] x) =
      toResidueRing S k x := by
  rw [← HasUnramifiedMaximalIdeal.tensorEquivResidueRing_symm_mk (R := R) (S := S) k x,
    LinearEquiv.apply_symm_apply]

/-- Reduction of an $R$-basis $b : \iota \to S$ modulo $\mathfrak{m}_S^k$ to a
$\mathrm{Res}(R, k)$-basis of $\mathrm{Res}(S, k)$. -/
noncomputable def HasUnramifiedMaximalIdeal.basisResidueRing {ι : Type*}
    (b : Module.Basis ι R S) (k : ℕ) :
    Module.Basis ι (ResidueRing R k) (ResidueRing S k) :=
  (b.baseChange (ResidueRing R k)).map
    (HasUnramifiedMaximalIdeal.tensorEquivResidueRing (R := R) (S := S) k)

/-- The reduced $\mathrm{Res}(R, k)$-basis of $\mathrm{Res}(S, k)$ maps $i \mapsto \pi_k(b_i)$. -/
@[simp, grind =]
theorem HasUnramifiedMaximalIdeal.basisResidueRing_apply {ι : Type*}
    (b : Module.Basis ι R S) (k : ℕ) (i : ι) :
    HasUnramifiedMaximalIdeal.basisResidueRing b k i = toResidueRing S k (b i) := by
  simp [HasUnramifiedMaximalIdeal.basisResidueRing]

/-- The $i$-th coordinate of $\pi_k(x) \in \mathrm{Res}(S, k)$ in the reduced basis equals
$\pi_k(c_i(x))$. -/
@[simp, grind =]
theorem HasUnramifiedMaximalIdeal.basisResidueRing_repr_mk {ι : Type*}
    (b : Module.Basis ι R S) (k : ℕ) (x : S) (i : ι) :
    (HasUnramifiedMaximalIdeal.basisResidueRing b k).repr (toResidueRing S k x) i =
      toResidueRing R k (b.repr x i) := by
  simp only [HasUnramifiedMaximalIdeal.basisResidueRing, Module.Basis.map_repr,
    LinearEquiv.trans_apply, HasUnramifiedMaximalIdeal.tensorEquivResidueRing_symm_mk,
    Module.Basis.baseChange_repr_tmul]
  exact (Algebra.smul_def (b.repr x i) (1 : ResidueRing R k)).trans
    (by rw [mul_one, ResidueRing.algebraMap_eq])

/-- Canonical $\overline{R}$-linear isomorphism $\overline{R} \otimes_R S \simeq \overline{S}$. -/
@[expose]
noncomputable def HasUnramifiedMaximalIdeal.tensorEquivResidueField :
    (_root_.IsLocalRing.ResidueField R ⊗[R] S) ≃ₗ[_root_.IsLocalRing.ResidueField R]
      _root_.IsLocalRing.ResidueField S := by
  let eR : (_root_.IsLocalRing.ResidueField R ⊗[R] S) ≃ₗ[R]
      _root_.IsLocalRing.ResidueField S :=
    (TensorProduct.quotTensorEquivQuotSMul S (_root_.IsLocalRing.maximalIdeal R)).trans
      ((Submodule.quotEquivOfEq _ _ (by
        rw [Ideal.smul_top_eq_map,
          HasUnramifiedMaximalIdeal.map_maximalIdeal_eq (R := R) (S := S)])).trans
        (Submodule.Quotient.restrictScalarsEquiv R (_root_.IsLocalRing.maximalIdeal S)))
  exact
    { eR with
      map_smul' := by
        rintro r x
        obtain ⟨r, rfl⟩ := _root_.IsLocalRing.residue_surjective r
        dsimp only [RingHom.id_apply]
        rw [← _root_.IsLocalRing.ResidueField.algebraMap_eq, algebraMap_smul, algebraMap_smul]
        exact eR.map_smul r x }

/-- The inverse of $\overline{R} \otimes_R S \simeq \overline{S}$ maps $\overline{x}$ to
$1 \otimes x$. -/
@[simp, grind =]
theorem HasUnramifiedMaximalIdeal.tensorEquivResidueField_symm_residue (x : S) :
    (HasUnramifiedMaximalIdeal.tensorEquivResidueField (R := R) (S := S)).symm
      (_root_.IsLocalRing.residue S x) = 1 ⊗ₜ[R] x := rfl

/-- The canonical isomorphism $\overline{R} \otimes_R S \simeq \overline{S}$ maps $1 \otimes x$ to
$\overline{x}$. -/
@[simp, grind =]
theorem HasUnramifiedMaximalIdeal.tensorEquivResidueField_one_tmul (x : S) :
    HasUnramifiedMaximalIdeal.tensorEquivResidueField (R := R) (S := S) (1 ⊗ₜ[R] x) =
      _root_.IsLocalRing.residue S x := by
  rw [← HasUnramifiedMaximalIdeal.tensorEquivResidueField_symm_residue (R := R) (S := S) x,
    LinearEquiv.apply_symm_apply]

/-- Reduction of an $R$-basis $b : \iota \to S$ modulo $\mathfrak{m}_S$ to an $\overline{R}$-basis
of $\overline{S}$. -/
noncomputable def HasUnramifiedMaximalIdeal.basisResidueField {ι : Type*}
    (b : Module.Basis ι R S) :
    Module.Basis ι (_root_.IsLocalRing.ResidueField R) (_root_.IsLocalRing.ResidueField S) :=
  (b.baseChange (_root_.IsLocalRing.ResidueField R)).map
    (HasUnramifiedMaximalIdeal.tensorEquivResidueField (R := R) (S := S))

/-- The reduced $\overline{R}$-basis of $\overline{S}$ maps $i \mapsto \overline{b_i}$. -/
@[simp, grind =]
theorem HasUnramifiedMaximalIdeal.basisResidueField_apply {ι : Type*}
    (b : Module.Basis ι R S) (i : ι) :
    HasUnramifiedMaximalIdeal.basisResidueField b i = _root_.IsLocalRing.residue S (b i) := by
  simp [HasUnramifiedMaximalIdeal.basisResidueField]

/-- The $i$-th coordinate of $\overline{x} \in \overline{S}$ in the reduced basis equals
$\overline{c_i(x)}$. -/
@[simp, grind =]
theorem HasUnramifiedMaximalIdeal.basisResidueField_repr_residue {ι : Type*}
    (b : Module.Basis ι R S) (x : S) (i : ι) :
    (HasUnramifiedMaximalIdeal.basisResidueField b).repr (_root_.IsLocalRing.residue S x) i =
      _root_.IsLocalRing.residue R (b.repr x i) := by
  simp only [HasUnramifiedMaximalIdeal.basisResidueField, Module.Basis.map_repr,
    LinearEquiv.trans_apply, HasUnramifiedMaximalIdeal.tensorEquivResidueField_symm_residue,
    Module.Basis.baseChange_repr_tmul]
  exact (Algebra.smul_def (b.repr x i) (1 : _root_.IsLocalRing.ResidueField R)).trans
    (mul_one _)

/-- With respect to an $R$-basis $b : \iota \to S$, $x \in \mathfrak{m}_S^k$ iff all coordinates
$b.\mathrm{repr}(x)(i)$ lie in $\mathfrak{m}_R^k$. -/
theorem HasUnramifiedMaximalIdeal.mem_maximalIdeal_pow_iff_repr {ι : Type*}
    (b : Module.Basis ι R S) (k : ℕ) (x : S) :
    x ∈ (_root_.IsLocalRing.maximalIdeal S) ^ k ↔
      ∀ i, b.repr x i ∈ (_root_.IsLocalRing.maximalIdeal R) ^ k := by
  rw [← ResidueRing.toResidueRing_eq_zero_iff S k x,
    ← (HasUnramifiedMaximalIdeal.basisResidueRing b k).repr.map_eq_zero_iff, Finsupp.ext_iff]
  simp

/-- In an extension $R \to S$ with unramified maximal ideal and an $R$-basis $b : \iota \to S$, the
contraction of $\mathfrak{m}_S^k$ to $R$ equals $\mathfrak{m}_R^k$. -/
theorem HasUnramifiedMaximalIdeal.comap_maximalIdeal_pow {ι : Type*}
    (b : Module.Basis ι R S) (k : ℕ) :
    Ideal.comap (algebraMap R S) ((_root_.IsLocalRing.maximalIdeal S) ^ k) =
      (_root_.IsLocalRing.maximalIdeal R) ^ k := by
  refine le_antisymm ?_ (HasUnramifiedMaximalIdeal.le_comap_maximalIdeal_pow (R := R) (S := S) k)
  intro r hr
  rw [Ideal.mem_comap, HasUnramifiedMaximalIdeal.mem_maximalIdeal_pow_iff_repr b k] at hr
  have hone_not_mem : (1 : S) ∉ (_root_.IsLocalRing.maximalIdeal S) ^ 1 := by
    rw [pow_one]
    exact Ideal.IsMaximal.ne_top (_root_.IsLocalRing.maximalIdeal.isMaximal S) ∘
      (Ideal.eq_top_iff_one _).mpr
  rw [HasUnramifiedMaximalIdeal.mem_maximalIdeal_pow_iff_repr b 1, not_forall] at hone_not_mem
  rcases hone_not_mem with ⟨i₀, hi₀⟩
  rw [pow_one, _root_.IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not] at hi₀
  rcases hi₀ with ⟨u, hu⟩
  have hri₀ : r * b.repr 1 i₀ ∈ (_root_.IsLocalRing.maximalIdeal R) ^ k := by
    have := hr i₀
    rwa [Algebra.algebraMap_eq_smul_one, map_smul, Finsupp.smul_apply, smul_eq_mul] at this
  have hmul := Ideal.mul_mem_right (↑u⁻¹ : R) _ hri₀
  rwa [← hu, mul_assoc, Units.mul_inv, mul_one] at hmul

/-- In an extension $R \to S$ with unramified maximal ideal and an $R$-basis $b : \iota \to S$, the
induced algebra map $\mathrm{Res}(R, k) \to \mathrm{Res}(S, k)$ is injective. -/
theorem HasUnramifiedMaximalIdeal.algebraMap_residueRing_injective {ι : Type*}
    (b : Module.Basis ι R S) (k : ℕ) :
    Function.Injective (algebraMap (ResidueRing R k) (ResidueRing S k)) := by
  rw [RingHom.injective_iff_ker_eq_bot, Ideal.ext_iff]
  intro z
  obtain ⟨r, rfl⟩ := ResidueRing.toResidueRing_surjective R k z
  rw [RingHom.mem_ker, Ideal.mem_bot, HasUnramifiedMaximalIdeal.algebraMap_toResidueRing,
    ResidueRing.toResidueRing_eq_zero_iff, ResidueRing.toResidueRing_eq_zero_iff,
    ← HasUnramifiedMaximalIdeal.comap_maximalIdeal_pow b k, Ideal.mem_comap]

end BasisReduction

end IsLocalRing

/-! ### 5. Standard discrete valuation ring models: $p$-adic integers and formal power series -/

namespace PadicInt

/-- Canonical ring isomorphism $\mathrm{Res}(\mathbb{Z}_p, k) \simeq \mathbb{Z} / p^k \mathbb{Z}$.
-/
@[expose]
noncomputable def residueRingEquivZModPow (p : ℕ) [Fact (Nat.Prime p)] (k : ℕ) :
    IsLocalRing.ResidueRing ℤ_[p] k ≃+* ZMod (p ^ k) :=
  (Ideal.quotEquivOfEq (by
    rw [_root_.PadicInt.ker_toZModPow, _root_.PadicInt.maximalIdeal_eq_span_p,
      Ideal.span_singleton_pow])).trans
    (RingHom.quotientKerEquivOfSurjective (ZMod.ringHom_surjective (_root_.PadicInt.toZModPow k)))

/-- Definitional unfolding of `PaperLib.PadicInt.residueRingEquivZModPow`. -/
theorem residueRingEquivZModPow_def (p : ℕ) [Fact (Nat.Prime p)] (k : ℕ) :
    residueRingEquivZModPow p k =
      (Ideal.quotEquivOfEq (by
        rw [_root_.PadicInt.ker_toZModPow, _root_.PadicInt.maximalIdeal_eq_span_p,
          Ideal.span_singleton_pow])).trans
        (RingHom.quotientKerEquivOfSurjective
          (ZMod.ringHom_surjective (_root_.PadicInt.toZModPow k))) :=
  rfl

/-- The canonical isomorphism $\mathrm{Res}(\mathbb{Z}_p, k) \simeq \mathbb{Z} / p^k \mathbb{Z}$
maps $\pi_k(x)$ to `PadicInt.toZModPow k x`. -/
@[simp, grind =]
theorem residueRingEquivZModPow_mk (p : ℕ) [Fact (Nat.Prime p)] (k : ℕ) (x : ℤ_[p]) :
    residueRingEquivZModPow p k (IsLocalRing.toResidueRing ℤ_[p] k x) =
      _root_.PadicInt.toZModPow k x := rfl

/-- The inverse isomorphism $\mathbb{Z} / p^k \mathbb{Z} \simeq \mathrm{Res}(\mathbb{Z}_p, k)$ maps
`PadicInt.toZModPow k x` to $\pi_k(x)$. -/
@[simp, grind =]
theorem residueRingEquivZModPow_symm_toZModPow
    (p : ℕ) [Fact (Nat.Prime p)] (k : ℕ) (x : ℤ_[p]) :
    (residueRingEquivZModPow p k).symm (_root_.PadicInt.toZModPow k x) =
      IsLocalRing.toResidueRing ℤ_[p] k x :=
  (residueRingEquivZModPow p k).symm_apply_apply (IsLocalRing.toResidueRing ℤ_[p] k x)

/-- For any prime $p$ and $k \in \mathbb{N}$, $\mathrm{Res}(\mathbb{Z}_p, k)$ is finite. -/
instance finite_residueRing {p : ℕ} [hp : Fact (Nat.Prime p)] (k : ℕ) :
    Finite (IsLocalRing.ResidueRing ℤ_[p] k) := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.out.ne_zero⟩
  exact Finite.of_equiv _ (residueRingEquivZModPow p k).symm.toEquiv

/-- For any prime $p$ and $k \in \mathbb{N}$, $\mathrm{Res}(\mathbb{Z}_p, k)$ has cardinality
$p^k$. -/
@[simp]
theorem card_residueRing (p : ℕ) [Fact (Nat.Prime p)] (k : ℕ) :
    Nat.card (IsLocalRing.ResidueRing ℤ_[p] k) = p ^ k := by
  rw [Nat.card_congr (residueRingEquivZModPow p k).toEquiv, Nat.card_zmod]

/-- The residue-field isomorphism of $\mathbb{Z}_p$ sends $\overline{x}$ to `PadicInt.toZMod x`. -/
theorem residueField_residue {p : ℕ} [Fact (Nat.Prime p)] (x : ℤ_[p]) :
    _root_.PadicInt.residueField (_root_.IsLocalRing.residue ℤ_[p] x) =
      _root_.PadicInt.toZMod x := rfl

/-- The inverse residue-field isomorphism of $\mathbb{Z}_p$ sends `PadicInt.toZMod x` to
$\overline{x}$. -/
theorem residueField_symm_toZMod {p : ℕ} [Fact (Nat.Prime p)] (x : ℤ_[p]) :
    (_root_.PadicInt.residueField (p := p)).symm (_root_.PadicInt.toZMod x) =
      _root_.IsLocalRing.residue ℤ_[p] x :=
  (_root_.PadicInt.residueField (p := p)).symm_apply_apply (_root_.IsLocalRing.residue ℤ_[p] x)

scoped[PaperLib.PadicInt] attribute [simp, grind =]
  PaperLib.PadicInt.residueField_residue
  PaperLib.PadicInt.residueField_symm_toZMod

end PadicInt

namespace PowerSeries

/-- Canonical ring isomorphism $\mathrm{Res}(F\llbracket X \rrbracket, 1) \simeq F$. -/
@[expose]
noncomputable def residueRingOneEquiv (F : Type*) [Field F] :
    IsLocalRing.ResidueRing (_root_.PowerSeries F) 1 ≃+* F :=
  (IsLocalRing.ResidueRing.equivResidueField (_root_.PowerSeries F)).trans
    (_root_.PowerSeries.residueFieldOfPowerSeries (k := F))

/-- Definitional unfolding of `PaperLib.PowerSeries.residueRingOneEquiv`. -/
theorem residueRingOneEquiv_def (F : Type*) [Field F] :
    residueRingOneEquiv F =
      (IsLocalRing.ResidueRing.equivResidueField (_root_.PowerSeries F)).trans
        (_root_.PowerSeries.residueFieldOfPowerSeries (k := F)) := rfl

/-- The canonical isomorphism $\mathrm{Res}(F\llbracket X \rrbracket, 1) \simeq F$ maps $\pi_1(f)$
to the constant coefficient of $f$. -/
@[simp, grind =]
theorem residueRingOneEquiv_mk (F : Type*) [Field F] (f : _root_.PowerSeries F) :
    residueRingOneEquiv F (IsLocalRing.toResidueRing (_root_.PowerSeries F) 1 f) =
      _root_.PowerSeries.constantCoeff f := rfl

/-- The inverse isomorphism $F \simeq \mathrm{Res}(F\llbracket X \rrbracket, 1)$ maps $c \in F$ to
$\pi_1(c)$. -/
@[simp, grind =]
theorem residueRingOneEquiv_symm_apply (F : Type*) [Field F] (c : F) :
    (residueRingOneEquiv F).symm c =
      IsLocalRing.toResidueRing (_root_.PowerSeries F) 1 (_root_.PowerSeries.C c) := by
  apply (residueRingOneEquiv F).injective
  rw [RingEquiv.apply_symm_apply, residueRingOneEquiv_mk, _root_.PowerSeries.constantCoeff_C]

end PowerSeries

end PaperLib

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.FieldTheory.KummerExtension.Pairing
public import PaperLib.FieldTheory.KummerExtension.Correspondence

import PaperLib.FieldTheory.KummerExtension.Capelli
import PaperLib.FieldTheory.KummerExtension.Subgroup
import Mathlib.Algebra.CharP.Defs
import Mathlib.FieldTheory.Galois.Abelian
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.KummerExtension
import Mathlib.GroupTheory.Exponent
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90
import Mathlib.RingTheory.Norm.Basic
import Mathlib.RingTheory.RootsOfUnity.Basic
import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.NormNum.IsSquare
import TauCeti.FieldTheory.IntermediateField.Adjoin.Defs
import TauCeti.FieldTheory.IntermediateField.Quadratic
import TauCeti.FieldTheory.Kummer.Cyclic
import TauCeti.FieldTheory.Kummer.Degree
import TauCeti.RingTheory.RootsOfUnity.Basic

/-!
# Abelian Kummer Theory, Pontryagin Duality, and Galois Correspondence

This module develops the unified theory of Kummer pairings, multiplicative Hilbert's Theorem 90,
cyclic radical extensions, Pontryagin character duality for finite abelian extensions of exponent
dividing `n`, and the order-preserving correspondence between finite subgroups of the base
power-class quotient `Kˣ ⧸ (Kˣ)ⁿ` and finite abelian subextensions of exponent dividing `n`.

## Main results

* `PaperLib.FieldTheory.KummerKrullRadical.primRoot_hasEnoughRootsOfUnity`,
  `PaperLib.FieldTheory.KummerKrullRadical.primRoot_natCast_ne_zero`: bridge from
  `IsPrimitiveRoot ζ n` to `HasEnoughRootsOfUnity K n` and `(n : K) ≠ 0` (so `¬ ringChar K ∣ n` in
  positive characteristic).
* `PaperLib.FieldTheory.KummerKrullRadical.kummerPairing`,
  `PaperLib.FieldTheory.KummerKrullRadical.kummerDualPairing`,
  `PaperLib.FieldTheory.KummerKrullRadical.kummerPairing_nondegenerate`: the base-valued Kummer
  pairing and dual pairing for arbitrary extensions `L / K` in which `Δ` admits `n`-th roots, with
  root-independence, Galois-action characterization, bimultiplicativity, and two-sided
  nondegeneracy (with explicit left and right kernel characterizations).
* `PaperLib.FieldTheory.KummerKrullRadical.hilbert90_cyclic_norm_eq_one_iff`,
  `PaperLib.FieldTheory.KummerKrullRadical.cyclicExtension_iff_radical_of_primRoot`: multiplicative
  Hilbert's Theorem 90 in a finite cyclic Galois extension and the radical characterization of
  cyclic Galois extensions of degree `d ∣ n` (and without fixed degree).
* `PaperLib.FieldTheory.KummerKrullRadical.kummerExponentGaloisDualIso`,
  `PaperLib.FieldTheory.KummerKrullRadical.kummerExponentRadicandDualIso`: perfect Pontryagin
  duality group isomorphisms for any finite abelian Galois extension `L / K` of exponent dividing
  `n`.
* `PaperLib.FieldTheory.KummerKrullRadical.kummerFiniteSubgroupOrderIsoAbelianExtension`:
  order-preserving lattice bijection between finite subgroups of `Kˣ ⧸ (Kˣ)ⁿ` and finite abelian
  subextensions of exponent dividing `n`, with degree formula and preservation of `≤`, `⊔`, and `⊓`.
* Concrete non-vacuity witnesses over `ℚ` for `ℚ(√2) / ℚ` and biquadratic `ℚ(√2, √3) / ℚ`.

## References

* [S. Lang, *Algebra*][serge_lang_algebra], 3rd ed., Graduate Texts in Mathematics 211, Springer,
  New York, 2002, Chapter VI, §8, doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.
* [J. Neukirch, *Algebraic Number Theory*][Neukirch1992], Grundlehren der mathematischen
  Wissenschaften 322, Springer-Verlag, Berlin, 1999, doi:10.1007/978-3-662-03983-0,
  ISBN 3-540-65399-6.
* J. Neukirch, A. Schmidt, and K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Grundlehren der
  mathematischen Wissenschaften 323, Springer, 2008, doi:10.1007/978-3-540-37889-1.
* S. A. Morris, *Pontryagin Duality and the Structure of Locally Compact Abelian Groups*, London
  Mathematical Society Lecture Note Series, Cambridge University Press, 1977,
  doi:10.1017/cbo9780511600722, ISBN 978-0-521-21543-5.
* W. Rudin, *Fourier Analysis on Groups*, Wiley, 1990, doi:10.1002/9781118165621,
  ISBN 978-0-471-52364-2.
-/

public section

namespace PaperLib.FieldTheory.KummerKrullRadical

open _root_.IntermediateField _root_.Module _root_.Polynomial

/-! ### 1. Primitive Roots, Characteristic Non-Divisibility, and Enough Roots of Unity -/

section PrimitiveRootBridge

variable {K : Type*} [Field K] {n : ℕ} {ζ : K}

/-- Any field `K` containing a primitive `n`-th root of unity `ζ` (`n ≠ 0`) satisfies
`HasEnoughRootsOfUnity K n`. -/
theorem primRoot_hasEnoughRootsOfUnity [NeZero n] (hζ : IsPrimitiveRoot ζ n) :
    HasEnoughRootsOfUnity K n where
  prim := ⟨ζ, hζ⟩
  cyc := inferInstance

/-- If `K` contains a primitive `n`-th root of unity (`n ≠ 0`), then `(n : K) ≠ 0`. -/
theorem primRoot_natCast_ne_zero [NeZero n] (hζ : IsPrimitiveRoot ζ n) :
    (n : K) ≠ 0 :=
  hζ.neZero'.out

/-- In positive characteristic (`ringChar K ≠ 0`), existence of a primitive `n`-th root of unity
(`n ≠ 0`) forces `Nat.Prime (ringChar K)` and `¬ (ringChar K ∣ n)`. -/
theorem primRoot_not_ringChar_dvd [NeZero n] (hζ : IsPrimitiveRoot ζ n)
    (hchar : ringChar K ≠ 0) : ¬ ringChar K ∣ n := by
  have _ : Nat.Prime (ringChar K) := CharP.char_prime_of_ne_zero K hchar
  intro hdvd
  have hn0 : (n : K) = 0 := (ringChar.spec K n).mpr hdvd
  exact primRoot_natCast_ne_zero hζ hn0

/-- Combined characteristic criterion from `IsPrimitiveRoot ζ n` (`n ≠ 0`): `(n : K) ≠ 0`, and if
`ringChar K ≠ 0` then `¬ ringChar K ∣ n`. -/
theorem primRoot_natCast_ne_zero_and_not_dvd [NeZero n] (hζ : IsPrimitiveRoot ζ n) :
    (n : K) ≠ 0 ∧ (ringChar K ≠ 0 → ¬ ringChar K ∣ n) :=
  ⟨primRoot_natCast_ne_zero hζ, primRoot_not_ringChar_dvd hζ⟩

end PrimitiveRootBridge

/-! ### 2. The Kummer Pairing for Arbitrary Field Extensions `L / K` -/

section ArbitraryExtensionPairing

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ} [NeZero n]

private noncomputable def kummerElementPairing [HasEnoughRootsOfUnity K n]
    {Δ : Subgroup Kˣ} (hroots : ∀ a ∈ Δ, ∃ x : L, x ^ n = algebraMap K L a)
    (σ : Gal(L/K)) (a : Δ) : rootsOfUnity n K :=
  let α := (hroots a a.2).choose
  let hα : α ^ n = algebraMap K L (a : Kˣ) := (hroots a a.2).choose_spec
  let hα0 : α ≠ 0 := TauCeti.ne_zero_of_pow_eq_algebraMap hα
  let hpow : (σ α / α) ^ n = 1 := TauCeti.apply_div_pow_eq_one hα0 (by rw [hα, σ.commutes])
  (PaperLib.Algebra.rootsOfUnityMapEquiv K L n).symm (rootsOfUnity.mkOfPowEq (σ α / α) hpow)

private theorem algebraMap_kummerElementPairing [HasEnoughRootsOfUnity K n]
    {Δ : Subgroup Kˣ} (hroots : ∀ a ∈ Δ, ∃ x : L, x ^ n = algebraMap K L a)
    (σ : Gal(L/K)) (a : Δ) :
    algebraMap K L ((kummerElementPairing hroots σ a : Kˣ) : K) =
      σ (hroots a a.2).choose / (hroots a a.2).choose := by
  rw [kummerElementPairing, PaperLib.Algebra.algebraMap_rootsOfUnityMapEquiv_symm_apply,
    rootsOfUnity.coe_mkOfPowEq]

/-- The unit-level Kummer pairing `Gal(L/K) →* (Δ →* rootsOfUnity n K)` for an arbitrary field
extension `L / K` in which every unit in `Δ ≤ Kˣ` admits an `n`-th root. -/
noncomputable def kummerUnitPairing [HasEnoughRootsOfUnity K n]
    {Δ : Subgroup Kˣ} (hroots : ∀ a ∈ Δ, ∃ x : L, x ^ n = algebraMap K L a) :
    Gal(L/K) →* (Δ →* rootsOfUnity n K) where
  toFun σ :=
    { toFun := kummerElementPairing hroots σ
      map_one' := Subtype.ext <| Units.ext <| (algebraMap K L).injective <| by
        have h_one : algebraMap K L (((1 : rootsOfUnity n K) : Kˣ) : K) = 1 := by simp
        change algebraMap K L ((kummerElementPairing hroots σ 1 : Kˣ) : K) =
          algebraMap K L (((1 : rootsOfUnity n K) : Kˣ) : K)
        rw [algebraMap_kummerElementPairing, h_one]
        have h1 : (hroots (1 : Δ) (1 : Δ).2).choose ^ n = algebraMap K L ((1 : Kˣ) ^ n) := by
          have h1' := (hroots (1 : Δ) (1 : Δ).2).choose_spec
          simpa using h1'
        exact σ.apply_div_self_eq_one_of_pow_eq (K := K) (n := n) (c := 1) h1
      map_mul' a b := Subtype.ext <| Units.ext <| (algebraMap K L).injective <| by
        rw [Subgroup.coe_mul, Units.val_mul, map_mul, algebraMap_kummerElementPairing,
          algebraMap_kummerElementPairing, algebraMap_kummerElementPairing]
        have hab : (hroots (a * b) (a * b).2).choose ^ n =
            ((hroots a a.2).choose * (hroots b b.2).choose) ^ n := by
          have h_ab := (hroots (a * b) (a * b).2).choose_spec
          have h_a := (hroots a a.2).choose_spec
          have h_b := (hroots b b.2).choose_spec
          rw [mul_pow, h_a, h_b, h_ab]
          simp
        exact σ.apply_div_self_eq_mul_of_pow_eq (K := K) (n := n) hab }
  map_one' := MonoidHom.ext fun a ↦ Subtype.ext <| Units.ext <| (algebraMap K L).injective <| by
    change algebraMap K L ((kummerElementPairing hroots 1 a : Kˣ) : K) =
      algebraMap K L (((1 : rootsOfUnity n K) : Kˣ) : K)
    rw [algebraMap_kummerElementPairing, OneMemClass.coe_one, Units.val_one, map_one,
      AlgEquiv.one_apply]
    exact div_self (TauCeti.ne_zero_of_pow_eq_algebraMap (hroots a a.2).choose_spec)
  map_mul' σ τ := MonoidHom.ext fun a ↦ Subtype.ext <| Units.ext <|
    (algebraMap K L).injective <| by
      change algebraMap K L ((kummerElementPairing hroots (σ * τ) a : Kˣ) : K) =
        algebraMap K L
          (((kummerElementPairing hroots σ a *
              kummerElementPairing hroots τ a : rootsOfUnity n K) : Kˣ) : K)
      rw [Subgroup.coe_mul, Units.val_mul, map_mul, algebraMap_kummerElementPairing,
        algebraMap_kummerElementPairing, algebraMap_kummerElementPairing]
      exact σ.mul_apply_div_self_of_pow_eq τ (hroots a a.2).choose_spec

/-- Elements in `Δ ∩ (Kˣ)ⁿ` lie in the kernel of `kummerUnitPairing`. -/
theorem kummerUnitPairing_eq_one_of_mem_pow [HasEnoughRootsOfUnity K n]
    {Δ : Subgroup Kˣ} (hroots : ∀ a ∈ Δ, ∃ x : L, x ^ n = algebraMap K L a)
    (σ : Gal(L/K)) {a : Δ}
    (ha : a ∈ (powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ) :
    kummerUnitPairing hroots σ a = 1 := by
  obtain ⟨c, hc⟩ := Subgroup.mem_subgroupOf.mp ha
  apply Subtype.ext <| Units.ext <| (algebraMap K L).injective <| ?_
  change algebraMap K L ((kummerElementPairing hroots σ a : Kˣ) : K) = _
  rw [algebraMap_kummerElementPairing, OneMemClass.coe_one, Units.val_one, map_one]
  have hc' : (hroots a a.2).choose ^ n = algebraMap K L (c ^ n) := by
    rw [(hroots a a.2).choose_spec, ← hc]
    simp
  exact σ.apply_div_self_eq_one_of_pow_eq (K := K) (n := n) (c := c) hc'

/-- **The base-valued Kummer pairing** for an arbitrary field extension `L / K` in which every
unit of `Δ ≤ Kˣ` admits an `n`-th root:
`Gal(L/K) →* (Δ ⧸ (Δ ∩ (Kˣ)ⁿ) →* rootsOfUnity n K)`,
sending `(σ, ā)` to the unique `ζ ∈ rootsOfUnity n K` such that `σ α = ζ • α` whenever
`α ^ n = algebraMap K L a`. -/
noncomputable def kummerPairing [HasEnoughRootsOfUnity K n]
    {Δ : Subgroup Kˣ} (hroots : ∀ a ∈ Δ, ∃ x : L, x ^ n = algebraMap K L a) :
    Gal(L/K) →*
      (Δ ⧸ ((powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ) →* rootsOfUnity n K) where
  toFun σ := QuotientGroup.lift ((powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ)
    (kummerUnitPairing hroots σ) fun _ ha ↦
      MonoidHom.mem_ker.mpr (kummerUnitPairing_eq_one_of_mem_pow hroots σ ha)
  map_one' := MonoidHom.ext fun d ↦ by
    induction d using QuotientGroup.induction_on with | H a => ?_
    change kummerUnitPairing hroots 1 a = 1
    rw [map_one, MonoidHom.one_apply]
  map_mul' σ τ := MonoidHom.ext fun d ↦ by
    induction d using QuotientGroup.induction_on with | H a => ?_
    change kummerUnitPairing hroots (σ * τ) a =
      kummerUnitPairing hroots σ a * kummerUnitPairing hroots τ a
    rw [map_mul, MonoidHom.mul_apply]

/-- Definitional unfolding of `kummerPairing`. -/
theorem kummerPairing_def [HasEnoughRootsOfUnity K n]
    {Δ : Subgroup Kˣ} (hroots : ∀ a ∈ Δ, ∃ x : L, x ^ n = algebraMap K L a)
    (σ : Gal(L/K)) :
    kummerPairing hroots σ =
      QuotientGroup.lift ((powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ)
        (kummerUnitPairing hroots σ) fun _ ha ↦
          MonoidHom.mem_ker.mpr (kummerUnitPairing_eq_one_of_mem_pow hroots σ ha) :=
  (rfl)

/-- Evaluation of `kummerPairing` on a quotient coset `QuotientGroup.mk a` reduces to
`kummerUnitPairing`. -/
@[simp, grind =]
theorem kummerPairing_mk_apply [HasEnoughRootsOfUnity K n]
    {Δ : Subgroup Kˣ} (hroots : ∀ a ∈ Δ, ∃ x : L, x ^ n = algebraMap K L a)
    (σ : Gal(L/K)) (a : Δ) :
    kummerPairing hroots σ (QuotientGroup.mk a) = kummerUnitPairing hroots σ a :=
  (rfl)

/-- Convenience constructor for `kummerPairing` from an explicit primitive `n`-th root of unity
`ζ : K`. -/
noncomputable def kummerPairingOfPrimRoot {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    {Δ : Subgroup Kˣ} (hroots : ∀ a ∈ Δ, ∃ x : L, x ^ n = algebraMap K L a) :
    let := primRoot_hasEnoughRootsOfUnity hζ
    Gal(L/K) →*
      (Δ ⧸ ((powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ) →* rootsOfUnity n K) :=
  let := primRoot_hasEnoughRootsOfUnity hζ
  kummerPairing hroots

/-- Root-independent ratio formula: for any `α : L` with `α ^ n = algebraMap K L a`, the image of
`kummerPairing hroots σ (QuotientGroup.mk a)` in `L` equals `σ α / α`. -/
theorem kummerPairing_apply_of_pow_eq [HasEnoughRootsOfUnity K n]
    {Δ : Subgroup Kˣ} (hroots : ∀ a ∈ Δ, ∃ x : L, x ^ n = algebraMap K L a)
    (σ : Gal(L/K)) {a : Δ} {α : L} (hα : α ^ n = algebraMap K L (a : Kˣ)) :
    algebraMap K L ((kummerPairing hroots σ (QuotientGroup.mk a) : Kˣ) : K) = σ α / α := by
  change algebraMap K L ((kummerElementPairing hroots σ a : Kˣ) : K) = σ α / α
  rw [algebraMap_kummerElementPairing]
  exact σ.apply_div_self_eq_of_pow_eq (K := K) ((hroots a a.2).choose_spec.trans hα.symm)

/-- Galois-action characterization: for any `α : L` with `α ^ n = algebraMap K L a`,
`σ α = ((kummerPairing hroots σ (QuotientGroup.mk a) : Kˣ) : K) • α`. -/
theorem kummerPairing_smul_of_pow_eq [HasEnoughRootsOfUnity K n]
    {Δ : Subgroup Kˣ} (hroots : ∀ a ∈ Δ, ∃ x : L, x ^ n = algebraMap K L a)
    (σ : Gal(L/K)) {a : Δ} {α : L} (hα : α ^ n = algebraMap K L (a : Kˣ)) :
    σ α = ((kummerPairing hroots σ (QuotientGroup.mk a) : Kˣ) : K) • α := by
  rw [Algebra.smul_def, kummerPairing_apply_of_pow_eq hroots σ hα,
    div_mul_cancel₀ _ (TauCeti.ne_zero_of_pow_eq_algebraMap hα)]

/-- Triviality equivalence on a radical: `kummerPairing hroots σ (QuotientGroup.mk a) = 1` if and
only if `σ α = α` for any (equivalently every) `n`-th root `α` of `a` in `L`. -/
theorem kummerPairing_eq_one_iff [HasEnoughRootsOfUnity K n]
    {Δ : Subgroup Kˣ} (hroots : ∀ a ∈ Δ, ∃ x : L, x ^ n = algebraMap K L a)
    (σ : Gal(L/K)) {a : Δ} {α : L} (hα : α ^ n = algebraMap K L (a : Kˣ)) :
    kummerPairing hroots σ (QuotientGroup.mk a) = 1 ↔ σ α = α := by
  constructor
  · intro h
    rw [kummerPairing_smul_of_pow_eq hroots σ hα, h, OneMemClass.coe_one, Units.val_one, one_smul]
  · intro hfix
    apply Subtype.ext <| Units.ext <| (algebraMap K L).injective <| ?_
    rw [kummerPairing_apply_of_pow_eq hroots σ hα, hfix,
      div_self (TauCeti.ne_zero_of_pow_eq_algebraMap hα), OneMemClass.coe_one, Units.val_one,
      map_one]

/-- Multiplicativity of `kummerPairing` in the first (Galois) argument. -/
theorem kummerPairing_mul_left [HasEnoughRootsOfUnity K n]
    {Δ : Subgroup Kˣ} (hroots : ∀ a ∈ Δ, ∃ x : L, x ^ n = algebraMap K L a)
    (σ τ : Gal(L/K))
    (d : Δ ⧸ ((powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ)) :
    kummerPairing hroots (σ * τ) d = kummerPairing hroots σ d * kummerPairing hroots τ d := by
  rw [map_mul, MonoidHom.mul_apply]

/-- Multiplicativity of `kummerPairing` in the second (power-class) argument. -/
@[simp]
theorem kummerPairing_mul_right [HasEnoughRootsOfUnity K n]
    {Δ : Subgroup Kˣ} (hroots : ∀ a ∈ Δ, ∃ x : L, x ^ n = algebraMap K L a)
    (σ : Gal(L/K))
    (d₁ d₂ : Δ ⧸ ((powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ)) :
    kummerPairing hroots σ (d₁ * d₂) = kummerPairing hroots σ d₁ * kummerPairing hroots σ d₂ :=
  map_mul (kummerPairing hroots σ) d₁ d₂

/-- Evaluating `kummerPairing` at `1` in the Galois argument gives `1`. -/
theorem kummerPairing_one_left [HasEnoughRootsOfUnity K n]
    {Δ : Subgroup Kˣ} (hroots : ∀ a ∈ Δ, ∃ x : L, x ^ n = algebraMap K L a)
    (d : Δ ⧸ ((powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ)) :
    kummerPairing hroots 1 d = 1 := by
  rw [map_one, MonoidHom.one_apply]

/-- Evaluating `kummerPairing` at `1` in the power-class argument gives `1`. -/
@[simp]
theorem kummerPairing_one_right [HasEnoughRootsOfUnity K n]
    {Δ : Subgroup Kˣ} (hroots : ∀ a ∈ Δ, ∃ x : L, x ^ n = algebraMap K L a)
    (σ : Gal(L/K)) :
    kummerPairing hroots σ 1 = 1 :=
  map_one (kummerPairing hroots σ)

/-- **The dual Kummer pairing** obtained by flipping `kummerPairing`:
`Δ ⧸ (Δ ∩ (Kˣ)ⁿ) →* (Gal(L/K) →* rootsOfUnity n K)`. -/
noncomputable def kummerDualPairing [HasEnoughRootsOfUnity K n]
    {Δ : Subgroup Kˣ} (hroots : ∀ a ∈ Δ, ∃ x : L, x ^ n = algebraMap K L a) :
    Δ ⧸ ((powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ) →*
      (Gal(L/K) →* rootsOfUnity n K) :=
  (kummerPairing hroots).flip

/-- Definitional unfolding of `kummerDualPairing`. -/
theorem kummerDualPairing_def [HasEnoughRootsOfUnity K n]
    {Δ : Subgroup Kˣ} (hroots : ∀ a ∈ Δ, ∃ x : L, x ^ n = algebraMap K L a) :
    kummerDualPairing hroots = (kummerPairing hroots).flip :=
  (rfl)

/-- Forward evaluation of `kummerDualPairing` agrees with `kummerPairing`. -/
@[simp, grind =]
theorem kummerDualPairing_apply [HasEnoughRootsOfUnity K n]
    {Δ : Subgroup Kˣ} (hroots : ∀ a ∈ Δ, ∃ x : L, x ^ n = algebraMap K L a)
    (d : Δ ⧸ ((powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ)) (σ : Gal(L/K)) :
    kummerDualPairing hroots d σ = kummerPairing hroots σ d :=
  (rfl)

/-- Convenience constructor for `kummerDualPairing` from a primitive `n`-th root of unity. -/
noncomputable def kummerDualPairingOfPrimRoot {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    {Δ : Subgroup Kˣ} (hroots : ∀ a ∈ Δ, ∃ x : L, x ^ n = algebraMap K L a) :
    let := primRoot_hasEnoughRootsOfUnity hζ
    Δ ⧸ ((powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ) →*
      (Gal(L/K) →* rootsOfUnity n K) :=
  let := primRoot_hasEnoughRootsOfUnity hζ
  kummerDualPairing hroots

/-! ### 3. Two-Sided Nondegeneracy and Kernel Characterizations -/

/-- **Left kernel characterization:** when `L` is generated over `K` by the `n`-th roots of
elements of `Δ` (without even assuming Galois), an automorphism `σ : Gal(L/K)` pairs trivially with
every coset in `Δ ⧸ (Δ ∩ (Kˣ)ⁿ)` if and only if `σ = 1`. -/
theorem kummerPairing_left_ker_iff [HasEnoughRootsOfUnity K n]
    {Δ : Subgroup Kˣ} (hroots : ∀ a ∈ Δ, ∃ x : L, x ^ n = algebraMap K L a)
    (hgen : IntermediateField.adjoin K {x : L | ∃ a ∈ Δ, x ^ n = algebraMap K L a} = ⊤)
    (σ : Gal(L/K)) :
    (∀ d : Δ ⧸ ((powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ),
      kummerPairing hroots σ d = 1) ↔ σ = 1 := by
  refine ⟨fun h ↦ ?_, fun h d ↦ by rw [h, kummerPairing_one_left]⟩
  apply AlgEquiv.coe_toAlgHom_injective
  have hS : (⊤ : IntermediateField K L) =
      IntermediateField.adjoin K {x : L | ∃ a ∈ Δ, x ^ n = algebraMap K L a} :=
    hgen.symm
  have heq : (σ : L →ₐ[K] L).comp (⊤ : IntermediateField K L).val =
      ((1 : Gal(L/K)) : L →ₐ[K] L).comp (⊤ : IntermediateField K L).val := by
    refine IntermediateField.algHom_ext_of_eq_adjoin K hS fun x hx ↦ ?_
    rcases hx with ⟨a, ha, hx⟩
    exact (kummerPairing_eq_one_iff hroots σ (a := ⟨a, ha⟩) hx).mp
      (h (QuotientGroup.mk ⟨a, ha⟩))
  ext x
  exact AlgHom.congr_fun heq ⟨x, IntermediateField.mem_top⟩

/-- **Right kernel characterization:** when `L / K` is Galois, a coset
`d : Δ ⧸ (Δ ∩ (Kˣ)ⁿ)` pairs trivially with every `σ : Gal(L/K)` if and only if `d = 1`. -/
theorem kummerPairing_right_ker_iff [HasEnoughRootsOfUnity K n] [IsGalois K L]
    {Δ : Subgroup Kˣ} (hroots : ∀ a ∈ Δ, ∃ x : L, x ^ n = algebraMap K L a)
    (d : Δ ⧸ ((powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ)) :
    (∀ σ : Gal(L/K), kummerPairing hroots σ d = 1) ↔ d = 1 := by
  refine ⟨fun h ↦ ?_, fun h σ ↦ by rw [h, kummerPairing_one_right]⟩
  induction d using QuotientGroup.induction_on with | H a => ?_
  rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
  set α := (hroots a a.2).choose
  have hα : α ^ n = algebraMap K L (a : Kˣ) := (hroots a a.2).choose_spec
  have hfix : ∀ σ : Gal(L/K), σ α = α := fun σ ↦
    (kummerPairing_eq_one_iff hroots σ hα).mp (h σ)
  obtain ⟨c, hc⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed α).mpr hfix
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact TauCeti.ne_zero_of_pow_eq_algebraMap hα (by rw [← hc, map_zero])
  refine ⟨Units.mk0 c hc0, Units.ext ((algebraMap K L).injective ?_)⟩
  rw [powMonoidHom_apply, Units.val_pow_eq_pow_val, Units.val_mk0, map_pow, hc, hα]

/-- **Two-sided nondegeneracy of the Kummer pairing:** when `IsGalois K L` and `L` is generated over
`K` by the `n`-th roots of elements of `Δ`, both `kummerPairing hroots` and
`kummerDualPairing hroots` are injective. -/
theorem kummerPairing_nondegenerate [HasEnoughRootsOfUnity K n] [IsGalois K L]
    {Δ : Subgroup Kˣ} (hroots : ∀ a ∈ Δ, ∃ x : L, x ^ n = algebraMap K L a)
    (hgen : IntermediateField.adjoin K {x : L | ∃ a ∈ Δ, x ^ n = algebraMap K L a} = ⊤) :
    Function.Injective (kummerPairing hroots) ∧
      Function.Injective (kummerDualPairing hroots) := by
  refine ⟨(injective_iff_map_eq_one _).mpr fun σ hσ ↦ ?_,
    (injective_iff_map_eq_one _).mpr fun d hd ↦ ?_⟩
  · exact (kummerPairing_left_ker_iff hroots hgen σ).mp fun d ↦ DFunLike.congr_fun hσ d
  · exact (kummerPairing_right_ker_iff hroots d).mp fun σ ↦ DFunLike.congr_fun hd σ

/-- **Two-sided nondegeneracy for `L = TauCeti.kummerField E n Δ`:** both
`kummerPairing` and `kummerDualPairing` on `Gal(TauCeti.kummerField E n Δ / K)` are injective
without any finiteness assumption on `Δ`. -/
theorem kummerPairing_nondegenerate_kummerField {E : Type*} [Field E] [Algebra K E]
    [HasEnoughRootsOfUnity K n] {Δ : Subgroup Kˣ}
    (hroots : ∀ a ∈ Δ, ∃ x : E, x ^ n = algebraMap K E a) :
    let hL : ∀ a ∈ Δ, ∃ x : TauCeti.kummerField E n Δ,
        x ^ n = algebraMap K (TauCeti.kummerField E n Δ) a :=
      TauCeti.exists_pow_eq_kummerField hroots
    Function.Injective (kummerPairing hL) ∧
      Function.Injective (kummerDualPairing hL) := by
  intro hL
  exact kummerPairing_nondegenerate hL TauCeti.adjoin_pow_eq_algebraMap_kummerField_eq_top

/-- Compatibility of `kummerPairing` on `TauCeti.kummerField E n Δ` with
`PaperLib.KummerExtension.kummerPairing`. -/
theorem kummerPairing_eq_tauCeti_kummerPairing {E : Type*} [Field E] [Algebra K E]
    [HasEnoughRootsOfUnity K n] {Δ : Subgroup Kˣ}
    (hroots : ∀ a ∈ Δ, ∃ x : E, x ^ n = algebraMap K E a) :
    kummerPairing (TauCeti.exists_pow_eq_kummerField hroots) =
      PaperLib.KummerExtension.kummerPairing hroots := by
  refine MonoidHom.ext fun σ ↦ MonoidHom.ext fun d ↦ ?_
  induction d using QuotientGroup.induction_on with | H a => ?_
  obtain ⟨y, hy⟩ := TauCeti.exists_pow_eq_kummerField hroots a a.2
  rw [PaperLib.KummerExtension.kummerPairing_mk_apply]
  apply (PaperLib.KummerExtension.eq_kummerUnitPairing_iff hroots σ hy _).mpr
  exact kummerPairing_smul_of_pow_eq (TauCeti.exists_pow_eq_kummerField hroots) σ hy

end ArbitraryExtensionPairing

/-! ### 4. Multiplicative Hilbert's Theorem 90 and Cyclic Radical Extensions -/

section Hilbert90AndCyclic

section Hilbert90

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- **Multiplicative Hilbert's Theorem 90 (if and only if):** for a finite cyclic Galois extension
`L / K` with generator `σ` of `Gal(L/K)`, a unit `u : Lˣ` has `Algebra.norm K (u : L) = 1` if and
only if there exists `v : Lˣ` with `(u : L) = (v : L) / σ v`. -/
theorem hilbert90_cyclic_norm_eq_one_iff [FiniteDimensional K L] [IsGalois K L]
    {σ : Gal(L/K)} (hσ : ∀ τ : Gal(L/K), τ ∈ Subgroup.zpowers σ) (u : Lˣ) :
    Algebra.norm K (u : L) = 1 ↔ ∃ v : Lˣ, (u : L) = (v : L) / σ v := by
  constructor
  · intro hnorm
    let n : ℕ := orderOf σ
    have hcard : n = Fintype.card Gal(L/K) := by
      simp only [n, orderOf_eq_card_of_forall_mem_zpowers hσ, Fintype.card_eq_nat_card]
    have hn_pos : 0 < n := by
      rw [hcard]
      exact Fintype.card_pos
    let c : ℕ → L := fun k => ∏ i ∈ Finset.range k, (σ ^ i) (u : L)
    have hc_zero : c 0 = 1 := by simp [c]
    have hc_succ : ∀ k, (u : L) * σ (c k) = c (k + 1) := by
      intro k
      simp only [c, map_prod, Finset.prod_range_succ', pow_zero, AlgEquiv.one_apply]
      rw [mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [pow_succ', AlgEquiv.mul_apply]
    have hinj : Function.Injective (fun i : Fin n => σ ^ (i : ℕ)) := by
      intro i j hij
      have hmod : (i : ℕ) ≡ (j : ℕ) [MOD orderOf σ] := pow_eq_pow_iff_modEq.mp hij
      exact Fin.ext (by rwa [Nat.ModEq, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at hmod)
    let e : Fin n ≃ Gal(L/K) :=
      Equiv.ofBijective (fun i : Fin n => σ ^ (i : ℕ))
        ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by rw [Fintype.card_fin, hcard]⟩)
    have hc_n : c n = 1 := by
      have h1 : c n = ∏ i : Fin n, (σ ^ (i : ℕ)) (u : L) :=
        (Fin.prod_univ_eq_prod_range (fun k => (σ ^ k) (u : L)) n).symm
      rw [h1, show (∏ i : Fin n, (σ ^ (i : ℕ)) (u : L)) = ∏ τ : Gal(L/K), τ (u : L) from
        Fintype.prod_equiv e _ _ (fun _ => rfl)]
      rw [← Algebra.norm_eq_prod_automorphisms K (u : L), hnorm, map_one]
    have hlin : LinearIndependent L (fun i : Fin n => (σ ^ (i : ℕ)).toAlgHom.toLinearMap) :=
      (linearIndependent_algHom_toLinearMap K L L).comp (fun i : Fin n => (σ ^ (i : ℕ)).toAlgHom)
        (fun i j hij => hinj (AlgEquiv.coe_toAlgHom_injective hij))
    have hsum_ne :
        ∑ i : Fin n, c i • (σ ^ (i : ℕ)).toAlgHom.toLinearMap ≠ 0 := by
      intro hzero
      have h0 := Fintype.linearIndependent_iff.mp hlin (fun i : Fin n => c i) hzero ⟨0, hn_pos⟩
      simp [hc_zero] at h0
    have hex_w : ∃ w : L, (∑ i : Fin n, c i • (σ ^ (i : ℕ)).toAlgHom.toLinearMap) w ≠ 0 := by
      by_contra h
      push Not at h
      exact hsum_ne (LinearMap.ext h)
    obtain ⟨w, hw⟩ := hex_w
    let v : L := ∑ k ∈ Finset.range n, c k * (σ ^ k) w
    have hv_ne : v ≠ 0 := by
      have hveq : v = (∑ i : Fin n, c i • (σ ^ (i : ℕ)).toAlgHom.toLinearMap) w := by
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
          AlgHom.toLinearMap_apply, AlgEquiv.coe_toAlgHom]
        exact (Fin.sum_univ_eq_sum_range (fun k => c k * (σ ^ k) w) n).symm
      rw [hveq]
      exact hw
    have huv : (u : L) * σ v = v := by
      have hshift :
          (u : L) * σ v = ∑ k ∈ Finset.range n, c (k + 1) * (σ ^ (k + 1)) w := by
        simp only [v, map_sum, Finset.mul_sum, map_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← mul_assoc, hc_succ k, pow_succ', AlgEquiv.mul_apply]
      rw [hshift]
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
      have hm' : m + 1 = n := hm.symm
      dsimp only [v]
      rw [← hm', Finset.sum_range_succ, Finset.sum_range_succ']
      have hlast : c (m + 1) * (σ ^ (m + 1)) w = c 0 * (σ ^ 0) w := by
        have hpow : σ ^ (m + 1) = 1 := by
          rw [hm']
          exact pow_orderOf_eq_one σ
        rw [hm', hc_n, hc_zero, ← hm', hpow, pow_zero]
      rw [hlast, add_comm]
    refine ⟨Units.mk0 v hv_ne, ?_⟩
    have hσv_ne : σ v ≠ 0 := (map_ne_zero_iff σ (AlgEquiv.injective σ)).mpr hv_ne
    exact eq_div_iff hσv_ne |>.mpr huv
  · rintro ⟨v, hv⟩
    have hnorm_sv : Algebra.norm K (σ v : L) = Algebra.norm K (v : L) :=
      Algebra.norm_eq_of_algEquiv σ (v : L)
    have hne : Algebra.norm K (v : L) ≠ 0 := Algebra.norm_ne_zero_iff.mpr v.ne_zero
    rw [hv, div_eq_mul_inv, map_mul, Algebra.norm_inv, hnorm_sv, mul_inv_cancel₀ hne]

/-- **Multiplicative Hilbert's Theorem 90 (ratio `σ v / v` form):** for a finite cyclic Galois
extension `L / K` with generator `σ` of `Gal(L/K)`, `Algebra.norm K (u : L) = 1` if and only if
there exists `v : Lˣ` with `(u : L) = σ v / (v : L)`. -/
theorem hilbert90_cyclic_norm_eq_one_iff_apply_div [FiniteDimensional K L] [IsGalois K L]
    {σ : Gal(L/K)} (hσ : ∀ τ : Gal(L/K), τ ∈ Subgroup.zpowers σ) (u : Lˣ) :
    Algebra.norm K (u : L) = 1 ↔ ∃ v : Lˣ, (u : L) = σ v / (v : L) := by
  rw [hilbert90_cyclic_norm_eq_one_iff hσ u]
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨v⁻¹, ?_⟩
    simp only [Units.val_inv_eq_inv_val, map_inv₀] at hv ⊢
    rw [hv, inv_div_inv]
  · rintro ⟨v, hv⟩
    refine ⟨v⁻¹, ?_⟩
    simp only [Units.val_inv_eq_inv_val, map_inv₀]
    rw [hv, inv_div_inv]

end Hilbert90

section CyclicRadical

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

private theorem cyclic_finrank_eq_imp_exists_irreducible_radical
    [FiniteDimensional K L] {n d : ℕ} [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (hdn : d ∣ n) [NeZero d] (hfin : Module.finrank K L = d)
    (hgal : IsGalois K L) (hcyc : IsCyclic Gal(L/K)) :
    ∃ (a : K) (α : L),
      Irreducible (X ^ d - C a) ∧ α ^ d = algebraMap K L a ∧ K⟮α⟯ = ⊤ := by
  obtain ⟨k, hk⟩ := hdn
  have hζd : IsPrimitiveRoot (ζ ^ k) d := hζ.pow (NeZero.pos n) (mul_comm d k ▸ hk)
  have hKd : (primitiveRoots d K).Nonempty := ⟨ζ ^ k, (mem_primitiveRoots (NeZero.pos d)).mpr hζd⟩
  have hKfin : (primitiveRoots (Module.finrank K L) K).Nonempty := hfin.symm ▸ hKd
  obtain ⟨α, ⟨a, ha⟩, hgen⟩ := exists_root_adjoin_eq_top_of_isCyclic K L hKfin
  have ha' : α ^ d = algebraMap K L a := hfin.symm ▸ ha.symm
  have hirr : Irreducible (X ^ d - C a) :=
    hfin.symm ▸ irreducible_X_pow_sub_C_of_root_adjoin_eq_top ha.symm hgen
  exact ⟨a, α, hirr, ha', hgen⟩

private theorem exists_irreducible_radical_imp_cyclic_finrank_eq
    {n d : ℕ} [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n) (hdn : d ∣ n) [NeZero d]
    (a : K) (α : L) (hirr : Irreducible (X ^ d - C a))
    (hα : α ^ d = algebraMap K L a) (hgen : K⟮α⟯ = ⊤) :
    IsGalois K L ∧ IsCyclic Gal(L/K) ∧ Module.finrank K L = d := by
  obtain ⟨k, hk⟩ := hdn
  have hζd : IsPrimitiveRoot (ζ ^ k) d := hζ.pow (NeZero.pos n) (mul_comm d k ▸ hk)
  have hgal : IsGalois K L := TauCeti.isGalois_of_pow_eq_of_adjoin_eq_top hζd hα hgen
  have hcyc : IsCyclic Gal(L/K) := TauCeti.isCyclic_of_pow_eq_of_adjoin_eq_top hζd hα hgen
  have hspl := TauCeti.isSplittingField_X_pow_sub_C_of_adjoin_eq_top hζd hα hgen
  have hKd : (primitiveRoots d K).Nonempty := ⟨ζ ^ k, (mem_primitiveRoots (NeZero.pos d)).mpr hζd⟩
  have hfin : Module.finrank K L = d := finrank_of_isSplittingField_X_pow_sub_C hKd hirr L
  exact ⟨hgal, hcyc, hfin⟩

/-- **Characterization of cyclic Galois extensions of fixed degree `d ∣ n`:** given a primitive
`n`-th root of unity `ζ : K`, `d ∣ n` with `d ≠ 0`, and a finite extension `L / K` of degree
`Module.finrank K L = d`, `L / K` is cyclic Galois if and only if `L = K⟮α⟯` where `α ^ d = a` for
some `a : K` with `X ^ d - C a` irreducible. -/
theorem cyclicExtension_iff_radical_of_primRoot [FiniteDimensional K L]
    {n d : ℕ} [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n) (hdn : d ∣ n) [NeZero d]
    (hfin : Module.finrank K L = d) :
    (IsGalois K L ∧ IsCyclic Gal(L/K)) ↔
      ∃ (a : K) (α : L),
        Irreducible (X ^ d - C a) ∧ α ^ d = algebraMap K L a ∧ K⟮α⟯ = ⊤ := by
  constructor
  · rintro ⟨hgal, hcyc⟩
    exact cyclic_finrank_eq_imp_exists_irreducible_radical hζ hdn hfin hgal hcyc
  · rintro ⟨a, α, hirr, hα, hgen⟩
    obtain ⟨hgal, hcyc, -⟩ :=
      exists_irreducible_radical_imp_cyclic_finrank_eq hζ hdn a α hirr hα hgen
    exact ⟨hgal, hcyc⟩

/-- **Characterization of cyclic Galois extensions of degree dividing `n` (without fixing `finrank`
a priori):** given a primitive `n`-th root of unity `ζ : K` (`n ≠ 0`) and a finite extension
`L / K`, `L / K` is cyclic Galois of degree dividing `n` if and only if there exist `a : K` and
`α : L` with `α ^ n = algebraMap K L a` and `K⟮α⟯ = ⊤` (equivalently, `d ∣ n`, `d ≠ 0`, and
`X ^ d - C a` irreducible with `α ^ d = a` and `K⟮α⟯ = ⊤`). -/
theorem cyclicExtension_dvd_iff_radical_of_primRoot [FiniteDimensional K L]
    {n : ℕ} [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n) :
    (IsGalois K L ∧ IsCyclic Gal(L/K) ∧ Module.finrank K L ∣ n) ↔
      ∃ (a : K) (α : L), α ^ n = algebraMap K L a ∧ K⟮α⟯ = ⊤ := by
  have hK : (primitiveRoots n K).Nonempty := ⟨ζ, (mem_primitiveRoots (NeZero.pos n)).mpr hζ⟩
  have hiff :=
    PaperLib.IsGalois.isGalois_and_isCyclic_and_finrank_dvd_iff_exists_pow_eq (L := L) hK
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ hiff.mp ⟨inferInstance, h1, h2, h3⟩,
    fun h ↦ let ⟨_, h1, h2, h3⟩ := hiff.mpr h; ⟨h1, h2, h3⟩⟩

/-- **Irreducible-divisor form of `cyclicExtension_dvd_iff_radical_of_primRoot`:** without fixing
`finrank K L` in advance, `IsGalois K L ∧ IsCyclic Gal(L/K) ∧ Module.finrank K L ∣ n` is equivalent
to the existence of a divisor `d ∣ n` (`d ≠ 0`), `a : K`, and `α : L` such that `X ^ d - C a` is
irreducible, `α ^ d = algebraMap K L a`, and `K⟮α⟯ = ⊤`. -/
theorem cyclicExtension_dvd_iff_exists_dvd_irreducible_of_primRoot [FiniteDimensional K L]
    {n : ℕ} [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n) :
    (IsGalois K L ∧ IsCyclic Gal(L/K) ∧ Module.finrank K L ∣ n) ↔
      ∃ (d : ℕ), d ∣ n ∧ d ≠ 0 ∧ ∃ (a : K) (α : L),
        Irreducible (X ^ d - C a) ∧ α ^ d = algebraMap K L a ∧ K⟮α⟯ = ⊤ := by
  constructor
  · rintro ⟨hgal, hcyc, hdvd⟩
    have hd0 : Module.finrank K L ≠ 0 := Module.finrank_pos.ne'
    have : NeZero (Module.finrank K L) := ⟨hd0⟩
    refine ⟨Module.finrank K L, hdvd, hd0, ?_⟩
    exact cyclic_finrank_eq_imp_exists_irreducible_radical hζ hdvd rfl hgal hcyc
  · rintro ⟨d, hdn, hd0, a, α, hirr, hα, hgen⟩
    have : NeZero d := ⟨hd0⟩
    obtain ⟨hgal, hcyc, hfin⟩ :=
      exists_irreducible_radical_imp_cyclic_finrank_eq hζ hdn a α hirr hα hgen
    exact ⟨hgal, hcyc, hfin ▸ hdn⟩

end CyclicRadical

end Hilbert90AndCyclic

/-! ### 5. Perfect Pontryagin Duality for Finite Abelian Extensions of Exponent Dividing `n` -/

section ExponentPontryaginDuality

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ} [NeZero n]

private theorem kummerExponent_radicand_aux [FiniteDimensional K L] [IsAbelianGalois K L]
    (hexp : Monoid.exponent Gal(L/K) ∣ n) [HasEnoughRootsOfUnity K n] :
    (∀ a ∈ PaperLib.Algebra.kummerRadicandSubgroup K L n, ∃ x : L, x ^ n = algebraMap K L a) ∧
      IntermediateField.adjoin K
        {x : L | ∃ a ∈ PaperLib.Algebra.kummerRadicandSubgroup K L n,
          x ^ n = algebraMap K L a} = ⊤ ∧
      (powMonoidHom n : Kˣ →* Kˣ).range.relIndex
          (PaperLib.Algebra.kummerRadicandSubgroup K L n) =
        Module.finrank K L := by
  have h1 : ∀ a ∈ PaperLib.Algebra.kummerRadicandSubgroup K L n,
      ∃ x : L, x ^ n = algebraMap K L a :=
    fun _ ha ↦ PaperLib.Algebra.mem_kummerRadicandSubgroup_iff_exists_eq.mp ha
  obtain ⟨htop, hidx⟩ :=
    (PaperLib.Algebra.isAbelianGalois_and_exponent_dvd_iff_kummerRadicandSubgroup
      (K := K) (L := L) (n := n)).mp ⟨inferInstance, hexp⟩
  rw [TauCeti.kummerField_def] at htop
  exact ⟨h1, htop, hidx⟩

/-- **Canonical perfect Pontryagin duality isomorphism for `Gal(L/K)`:** for any finite abelian
Galois extension `L / K` with `Monoid.exponent Gal(L/K) ∣ n` (`n ≠ 0`) and
`[HasEnoughRootsOfUnity K n]`, letting `Δ = PaperLib.Algebra.kummerRadicandSubgroup K L n`, the
Kummer pairing induces a group isomorphism
`Gal(L/K) ≃* (Δ ⧸ ((powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ) →* rootsOfUnity n K)`. -/
noncomputable def kummerExponentGaloisDualIso [FiniteDimensional K L] [IsAbelianGalois K L]
    (hexp : Monoid.exponent Gal(L/K) ∣ n) [HasEnoughRootsOfUnity K n] :
    let Δ := PaperLib.Algebra.kummerRadicandSubgroup K L n
    Gal(L/K) ≃*
      (Δ ⧸ ((powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ) →* rootsOfUnity n K) := by
  intro Δ
  have haux := kummerExponent_radicand_aux (K := K) (L := L) hexp
  have hroots : ∀ a ∈ Δ, ∃ x : L, x ^ n = algebraMap K L a := haux.1
  have hgen : IntermediateField.adjoin K {x : L | ∃ a ∈ Δ, x ^ n = algebraMap K L a} = ⊤ := haux.2.1
  have hidx : (powMonoidHom n : Kˣ →* Kˣ).range.relIndex Δ = Module.finrank K L := haux.2.2
  have hinj : Function.Injective (kummerPairing hroots) :=
    (kummerPairing_nondegenerate hroots hgen).1
  have hfinIdx : (powMonoidHom n : Kˣ →* Kˣ).range.IsFiniteRelIndex Δ :=
    ⟨by rw [hidx]; exact Module.finrank_pos.ne'⟩
  have : ((powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ).FiniteIndex :=
    ⟨Subgroup.relIndex_ne_zero⟩
  let _ : CommGroup (Δ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ) :=
    QuotientGroup.Quotient.commGroup _
  have hexpQ : Monoid.exponent (Δ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ) ∣ n := by
    refine Monoid.exponent_dvd_of_forall_pow_eq_one fun d ↦ ?_
    induction d using QuotientGroup.induction_on with | H a => ?_
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
    exact ⟨(a : Kˣ), by simp⟩
  have hcard : Nat.card Gal(L/K) =
      Nat.card (Δ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ →* rootsOfUnity n K) := by
    rw [PaperLib.CommGroup.card_monoidHom_rootsOfUnity_eq_card
        (G := Δ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ) (M := K) hexpQ,
      IsGalois.card_aut_eq_finrank, ← hidx, Subgroup.relIndex, Subgroup.index]
  have : Finite (Δ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ →* rootsOfUnity n K) :=
    Finite.of_injective _ DFunLike.coe_injective
  exact MulEquiv.ofBijective (kummerPairing hroots)
    ((Nat.bijective_iff_injective_and_card (kummerPairing hroots)).mpr ⟨hinj, hcard⟩)

/-- Definitional unfolding of `kummerExponentGaloisDualIso`. -/
theorem kummerExponentGaloisDualIso_def [FiniteDimensional K L] [IsAbelianGalois K L]
    (hexp : Monoid.exponent Gal(L/K) ∣ n) [HasEnoughRootsOfUnity K n] :
    ∀ σ : Gal(L/K),
      kummerExponentGaloisDualIso hexp σ =
        kummerPairing
          (fun _ ha ↦ PaperLib.Algebra.mem_kummerRadicandSubgroup_iff_exists_eq.mp ha) σ :=
  fun _ ↦ (rfl)

/-- Forward evaluation of `kummerExponentGaloisDualIso` agrees with `kummerPairing`. -/
@[simp, grind =]
theorem kummerExponentGaloisDualIso_apply [FiniteDimensional K L] [IsAbelianGalois K L]
    (hexp : Monoid.exponent Gal(L/K) ∣ n) [HasEnoughRootsOfUnity K n]
    (σ : Gal(L/K)) :
    kummerExponentGaloisDualIso hexp σ =
      kummerPairing
        (fun _ ha ↦ PaperLib.Algebra.mem_kummerRadicandSubgroup_iff_exists_eq.mp ha) σ :=
  (rfl)

/-- Applying `kummerPairing` to `(kummerExponentGaloisDualIso hexp).symm χ` recovers `χ`. -/
@[simp, grind =]
theorem kummerPairing_kummerExponentGaloisDualIso_symm_apply
    [FiniteDimensional K L] [IsAbelianGalois K L]
    (hexp : Monoid.exponent Gal(L/K) ∣ n) [HasEnoughRootsOfUnity K n]
    (χ : PaperLib.Algebra.kummerRadicandSubgroup K L n ⧸
        ((powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf
          (PaperLib.Algebra.kummerRadicandSubgroup K L n)) →* rootsOfUnity n K) :
    kummerPairing (fun _ ha ↦ PaperLib.Algebra.mem_kummerRadicandSubgroup_iff_exists_eq.mp ha)
      ((kummerExponentGaloisDualIso hexp).symm χ) = χ :=
  (kummerExponentGaloisDualIso hexp).apply_symm_apply χ

/-- Characterization of `(kummerExponentGaloisDualIso hexp).symm χ = σ` in terms of
`kummerPairing`. -/
theorem kummerExponentGaloisDualIso_symm_apply_eq_iff
    [FiniteDimensional K L] [IsAbelianGalois K L]
    (hexp : Monoid.exponent Gal(L/K) ∣ n) [HasEnoughRootsOfUnity K n]
    (χ : PaperLib.Algebra.kummerRadicandSubgroup K L n ⧸
        ((powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf
          (PaperLib.Algebra.kummerRadicandSubgroup K L n)) →* rootsOfUnity n K)
    (σ : Gal(L/K)) :
    (kummerExponentGaloisDualIso hexp).symm χ = σ ↔
      kummerPairing (fun _ ha ↦ PaperLib.Algebra.mem_kummerRadicandSubgroup_iff_exists_eq.mp ha) σ =
        χ := by
  rw [(kummerExponentGaloisDualIso hexp).symm_apply_eq,
    kummerExponentGaloisDualIso_apply, eq_comm]

/-- **Canonical dual Pontryagin isomorphism for `Δ ⧸ (Δ ∩ (Kˣ)ⁿ)`:** under the same hypotheses,
the dual Kummer pairing induces a group isomorphism
`(Δ ⧸ ((powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ)) ≃* (Gal(L/K) →* rootsOfUnity n K)`. -/
noncomputable def kummerExponentRadicandDualIso [FiniteDimensional K L] [IsAbelianGalois K L]
    (hexp : Monoid.exponent Gal(L/K) ∣ n) [HasEnoughRootsOfUnity K n] :
    let Δ := PaperLib.Algebra.kummerRadicandSubgroup K L n
    (Δ ⧸ ((powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ)) ≃*
      (Gal(L/K) →* rootsOfUnity n K) := by
  intro Δ
  have haux := kummerExponent_radicand_aux (K := K) (L := L) hexp
  have hroots : ∀ a ∈ Δ, ∃ x : L, x ^ n = algebraMap K L a := haux.1
  have hgen : IntermediateField.adjoin K {x : L | ∃ a ∈ Δ, x ^ n = algebraMap K L a} = ⊤ := haux.2.1
  have hidx : (powMonoidHom n : Kˣ →* Kˣ).range.relIndex Δ = Module.finrank K L := haux.2.2
  have hinj : Function.Injective (kummerDualPairing hroots) :=
    (kummerPairing_nondegenerate hroots hgen).2
  have hfinIdx : (powMonoidHom n : Kˣ →* Kˣ).range.IsFiniteRelIndex Δ :=
    ⟨by rw [hidx]; exact Module.finrank_pos.ne'⟩
  have : ((powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ).FiniteIndex :=
    ⟨Subgroup.relIndex_ne_zero⟩
  let hG : Group Gal(L/K) := inferInstance
  let _ : CommGroup Gal(L/K) := { hG with mul_comm := IsMulCommutative.is_comm.comm }
  have hcard : Nat.card (Δ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ) =
      Nat.card (Gal(L/K) →* rootsOfUnity n K) := by
    rw [PaperLib.CommGroup.card_monoidHom_rootsOfUnity_eq_card (G := Gal(L/K)) (M := K) hexp,
      IsGalois.card_aut_eq_finrank, ← hidx, Subgroup.relIndex, Subgroup.index]
  have : Finite (Gal(L/K) →* rootsOfUnity n K) := Finite.of_injective _ DFunLike.coe_injective
  exact MulEquiv.ofBijective (kummerDualPairing hroots)
    ((Nat.bijective_iff_injective_and_card (kummerDualPairing hroots)).mpr ⟨hinj, hcard⟩)

/-- Definitional unfolding of `kummerExponentRadicandDualIso`. -/
theorem kummerExponentRadicandDualIso_def [FiniteDimensional K L] [IsAbelianGalois K L]
    (hexp : Monoid.exponent Gal(L/K) ∣ n) [HasEnoughRootsOfUnity K n] :
    ∀ d : PaperLib.Algebra.kummerRadicandSubgroup K L n ⧸
        ((powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf
          (PaperLib.Algebra.kummerRadicandSubgroup K L n)),
      kummerExponentRadicandDualIso hexp d =
        kummerDualPairing
          (fun _ ha ↦ PaperLib.Algebra.mem_kummerRadicandSubgroup_iff_exists_eq.mp ha) d :=
  fun _ ↦ (rfl)

/-- Forward evaluation of `kummerExponentRadicandDualIso` agrees with `kummerDualPairing`. -/
@[simp, grind =]
theorem kummerExponentRadicandDualIso_apply [FiniteDimensional K L] [IsAbelianGalois K L]
    (hexp : Monoid.exponent Gal(L/K) ∣ n) [HasEnoughRootsOfUnity K n]
    (d : PaperLib.Algebra.kummerRadicandSubgroup K L n ⧸
        ((powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf
          (PaperLib.Algebra.kummerRadicandSubgroup K L n))) :
    kummerExponentRadicandDualIso hexp d =
      kummerDualPairing
        (fun _ ha ↦ PaperLib.Algebra.mem_kummerRadicandSubgroup_iff_exists_eq.mp ha) d :=
  (rfl)

/-- Applying `kummerDualPairing` to `(kummerExponentRadicandDualIso hexp).symm ψ` recovers `ψ`. -/
@[simp, grind =]
theorem kummerDualPairing_kummerExponentRadicandDualIso_symm_apply
    [FiniteDimensional K L] [IsAbelianGalois K L]
    (hexp : Monoid.exponent Gal(L/K) ∣ n) [HasEnoughRootsOfUnity K n]
    (ψ : Gal(L/K) →* rootsOfUnity n K) :
    kummerDualPairing
      (fun _ ha ↦ PaperLib.Algebra.mem_kummerRadicandSubgroup_iff_exists_eq.mp ha)
      ((kummerExponentRadicandDualIso hexp).symm ψ) = ψ :=
  (kummerExponentRadicandDualIso hexp).apply_symm_apply ψ

/-- Characterization of `(kummerExponentRadicandDualIso hexp).symm ψ = d` in terms of
`kummerDualPairing`. -/
theorem kummerExponentRadicandDualIso_symm_apply_eq_iff
    [FiniteDimensional K L] [IsAbelianGalois K L]
    (hexp : Monoid.exponent Gal(L/K) ∣ n) [HasEnoughRootsOfUnity K n]
    (ψ : Gal(L/K) →* rootsOfUnity n K)
    (d : PaperLib.Algebra.kummerRadicandSubgroup K L n ⧸
        ((powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf
          (PaperLib.Algebra.kummerRadicandSubgroup K L n))) :
    (kummerExponentRadicandDualIso hexp).symm ψ = d ↔
      kummerDualPairing
        (fun _ ha ↦ PaperLib.Algebra.mem_kummerRadicandSubgroup_iff_exists_eq.mp ha) d = ψ := by
  rw [(kummerExponentRadicandDualIso hexp).symm_apply_eq,
    kummerExponentRadicandDualIso_apply, eq_comm]

/-- Convenience constructor for `kummerExponentGaloisDualIso` from a primitive `n`-th root of unity
`ζ : K`. -/
noncomputable def kummerExponentGaloisDualIsoOfPrimRoot [FiniteDimensional K L]
    [IsAbelianGalois K L] {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (hexp : Monoid.exponent Gal(L/K) ∣ n) :
    let := primRoot_hasEnoughRootsOfUnity hζ
    let Δ := PaperLib.Algebra.kummerRadicandSubgroup K L n
    Gal(L/K) ≃*
      (Δ ⧸ ((powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ) →* rootsOfUnity n K) :=
  let := primRoot_hasEnoughRootsOfUnity hζ
  kummerExponentGaloisDualIso hexp

/-- Cardinality equality between the Galois group `Gal(L/K)` and the radicand power-class
quotient `Δ ⧸ (Δ ∩ (Kˣ)ⁿ)` for any finite abelian Galois extension of exponent dividing `n`. -/
theorem kummerExponent_card_gal_eq_card_radicandQuotient
    [FiniteDimensional K L] [IsAbelianGalois K L]
    (hexp : Monoid.exponent Gal(L/K) ∣ n) [HasEnoughRootsOfUnity K n] :
    Nat.card Gal(L/K) =
      Nat.card (PaperLib.Algebra.kummerRadicandSubgroup K L n ⧸
        ((powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf
          (PaperLib.Algebra.kummerRadicandSubgroup K L n))) := by
  have haux := kummerExponent_radicand_aux (K := K) (L := L) hexp
  rw [IsGalois.card_aut_eq_finrank, ← haux.2.2, Subgroup.relIndex, Subgroup.index]

end ExponentPontryaginDuality

/-! ### 6. Finite Subgroups of `Kˣ ⧸ (Kˣ)ⁿ` vs. Finite Abelian Extensions of Exponent Div. `n` -/

section FiniteSubgroupBijection

variable {K E : Type*} [Field K] [Field E] [Algebra K E] {n : ℕ}

private lemma natCard_eq_relIndex_comap_mk'
    (S : Subgroup (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range)) :
    Nat.card S =
      (powMonoidHom n : Kˣ →* Kˣ).range.relIndex
        (S.comap (QuotientGroup.mk' (powMonoidHom n : Kˣ →* Kˣ).range)) := by
  let P := (powMonoidHom n : Kˣ →* Kˣ).range
  let q := QuotientGroup.mk' P
  have hmap : (S.comap q).map q = S := Subgroup.map_comap_eq_self <| by
    rw [MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective _)]
    exact le_top
  have hker := Subgroup.relIndex_ker (S.comap q) q
  rw [QuotientGroup.ker_mk' P, hmap] at hker
  exact hker.symm

private lemma finite_subgroup_quotient_iff_isFiniteRelIndex
    (S : Subgroup (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range)) :
    Finite S ↔
      (powMonoidHom n : Kˣ →* Kˣ).range.IsFiniteRelIndex
        (S.comap (QuotientGroup.mk' (powMonoidHom n : Kˣ →* Kˣ).range)) := by
  rw [Subgroup.isFiniteRelIndex_iff_relIndex_ne_zero, ← natCard_eq_relIndex_comap_mk', ne_eq,
    Nat.card_eq_zero, not_or, not_infinite_iff_finite]
  exact ⟨fun h ↦ ⟨fun he ↦ he.false ⟨1, one_mem _⟩, h⟩, fun h ↦ h.2⟩

/-- Order isomorphism between finite subgroups of `Kˣ ⧸ (Kˣ)ⁿ` and subgroups of `Kˣ` containing
`(Kˣ)ⁿ` with finite relative index. -/
noncomputable def powerClassFiniteSubgroupOrderIso :
    {S : Subgroup (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) // Finite S} ≃o
      {Δ : Subgroup Kˣ // TauCeti.powerSubgroup Kˣ n ≤ Δ ∧
        (powMonoidHom n : Kˣ →* Kˣ).range.IsFiniteRelIndex Δ} where
  toFun S :=
    ⟨S.1.comap (QuotientGroup.mk' (powMonoidHom n : Kˣ →* Kˣ).range),
      by
        rw [TauCeti.powerSubgroup_eq_range_powMonoidHom Kˣ n]
        exact QuotientGroup.le_comap_mk' _ S.1,
      (finite_subgroup_quotient_iff_isFiniteRelIndex S.1).mp S.2⟩
  invFun Δ :=
    ⟨Δ.1.map (QuotientGroup.mk' (powMonoidHom n : Kˣ →* Kˣ).range), by
      have hle : (powMonoidHom n : Kˣ →* Kˣ).range ≤ Δ.1 :=
        (TauCeti.powerSubgroup_eq_range_powMonoidHom Kˣ n).symm.trans_le Δ.2.1
      have hcomap :
          (Δ.1.map (QuotientGroup.mk' (powMonoidHom n : Kˣ →* Kˣ).range)).comap
            (QuotientGroup.mk' (powMonoidHom n : Kˣ →* Kˣ).range) = Δ.1 := by
        rw [QuotientGroup.comap_map_mk', sup_eq_right.mpr hle]
      rw [finite_subgroup_quotient_iff_isFiniteRelIndex, hcomap]
      exact Δ.2.2⟩
  left_inv S := Subtype.ext <| Subgroup.map_comap_eq_self <| by
    rw [MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective _)]
    exact le_top
  right_inv Δ := Subtype.ext <| by
    dsimp only
    have hle : (powMonoidHom n : Kˣ →* Kˣ).range ≤ Δ.1 :=
      (TauCeti.powerSubgroup_eq_range_powMonoidHom Kˣ n).symm.trans_le Δ.2.1
    rw [QuotientGroup.comap_map_mk', sup_eq_right.mpr hle]
  map_rel_iff' {S₁ S₂} :=
    Subgroup.comap_le_comap_of_surjective (QuotientGroup.mk'_surjective _)

/-- Finiteness of the join of two finite subgroups in `Kˣ ⧸ (Kˣ)ⁿ`. -/
theorem finite_sup_quotient_powerClass
    (S₁ S₂ : {S : Subgroup (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) // Finite S}) :
    Finite (S₁.1 ⊔ S₂.1 : Subgroup (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range)) := by
  have : (powMonoidHom n : Kˣ →* Kˣ).range.IsFiniteRelIndex
      (S₁.1.comap (QuotientGroup.mk' (powMonoidHom n : Kˣ →* Kˣ).range)) :=
    (finite_subgroup_quotient_iff_isFiniteRelIndex S₁.1).mp S₁.2
  have : (powMonoidHom n : Kˣ →* Kˣ).range.IsFiniteRelIndex
      (S₂.1.comap (QuotientGroup.mk' (powMonoidHom n : Kˣ →* Kˣ).range)) :=
    (finite_subgroup_quotient_iff_isFiniteRelIndex S₂.1).mp S₂.2
  have hsup_fin :=
    PaperLib.Subgroup.isFiniteRelIndex_sup (P := (powMonoidHom n : Kˣ →* Kˣ).range)
      (A := S₁.1.comap (QuotientGroup.mk' (powMonoidHom n : Kˣ →* Kˣ).range))
      (B := S₂.1.comap (QuotientGroup.mk' (powMonoidHom n : Kˣ →* Kˣ).range))
  have hcomap_sup :
      (S₁.1 ⊔ S₂.1).comap (QuotientGroup.mk' (powMonoidHom n : Kˣ →* Kˣ).range) =
        S₁.1.comap (QuotientGroup.mk' (powMonoidHom n : Kˣ →* Kˣ).range) ⊔
          S₂.1.comap (QuotientGroup.mk' (powMonoidHom n : Kˣ →* Kˣ).range) :=
    (Subgroup.comap_sup_eq (QuotientGroup.mk' (powMonoidHom n : Kˣ →* Kˣ).range)
      S₁.1 S₂.1 (QuotientGroup.mk'_surjective _)).symm
  exact (finite_subgroup_quotient_iff_isFiniteRelIndex (S₁.1 ⊔ S₂.1)).mpr
    (hcomap_sup ▸ hsup_fin)

variable [NeZero n] [HasEnoughRootsOfUnity K n]

/-- **Order-preserving lattice bijection** between finite subgroups of the power-class quotient
`Kˣ ⧸ (Kˣ)ⁿ` and finite abelian Galois subextensions of `E / K` of exponent dividing `n`, assuming
every unit of `Kˣ` admits an `n`-th root in `E`. -/
noncomputable def kummerFiniteSubgroupOrderIsoAbelianExtension
    (hroots : ∀ a : Kˣ, ∃ x : E, x ^ n = algebraMap K E a) :
    {S : Subgroup (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) // Finite S} ≃o
      {L : IntermediateField K E //
        FiniteDimensional K L ∧ IsAbelianGalois K L ∧ Monoid.exponent Gal(L/K) ∣ n} :=
  powerClassFiniteSubgroupOrderIso.trans
    (PaperLib.IntermediateField.kummerFiniteAbelianOrderIso hroots)

/-- Forward evaluation of `kummerFiniteSubgroupOrderIsoAbelianExtension`: maps `S` to
`TauCeti.kummerField E n (S.1.comap (QuotientGroup.mk' (powMonoidHom n : Kˣ →* Kˣ).range))`. -/
@[simp, grind =]
theorem coe_kummerFiniteSubgroupOrderIsoAbelianExtension_apply
    (hroots : ∀ a : Kˣ, ∃ x : E, x ^ n = algebraMap K E a)
    (S : {S : Subgroup (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) // Finite S}) :
    (kummerFiniteSubgroupOrderIsoAbelianExtension hroots S : IntermediateField K E) =
      TauCeti.kummerField E n
        (S.1.comap (QuotientGroup.mk' (powMonoidHom n : Kˣ →* Kˣ).range)) := by
  rw [kummerFiniteSubgroupOrderIsoAbelianExtension, OrderIso.trans_apply,
    PaperLib.IntermediateField.coe_kummerFiniteAbelianOrderIso_apply]
  rfl

/-- Inverse evaluation of `kummerFiniteSubgroupOrderIsoAbelianExtension`: maps `L` to the image
of `PaperLib.IntermediateField.radicandSubgroup n L.1` in `Kˣ ⧸ (Kˣ)ⁿ`. -/
@[simp, grind =]
theorem coe_kummerFiniteSubgroupOrderIsoAbelianExtension_symm_apply
    (hroots : ∀ a : Kˣ, ∃ x : E, x ^ n = algebraMap K E a)
    (L : {L : IntermediateField K E //
      FiniteDimensional K L ∧ IsAbelianGalois K L ∧ Monoid.exponent Gal(L/K) ∣ n}) :
    ((kummerFiniteSubgroupOrderIsoAbelianExtension hroots).symm L :
        Subgroup (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range)) =
      (PaperLib.IntermediateField.radicandSubgroup n L.1).map
        (QuotientGroup.mk' (powMonoidHom n : Kˣ →* Kˣ).range) := by
  rw [kummerFiniteSubgroupOrderIsoAbelianExtension, OrderIso.symm_trans_apply]
  dsimp [powerClassFiniteSubgroupOrderIso]
  rw [PaperLib.IntermediateField.coe_kummerFiniteAbelianOrderIso_symm_apply]

/-- **Degree formula** for `kummerFiniteSubgroupOrderIsoAbelianExtension`:
`Module.finrank K (kummerFiniteSubgroupOrderIsoAbelianExtension hroots S).1 = Nat.card S.1`. -/
theorem finrank_kummerFiniteSubgroupOrderIsoAbelianExtension
    (hroots : ∀ a : Kˣ, ∃ x : E, x ^ n = algebraMap K E a)
    (S : {S : Subgroup (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) // Finite S}) :
    Module.finrank K (kummerFiniteSubgroupOrderIsoAbelianExtension hroots S).1 =
      Nat.card S.1 := by
  have : (powMonoidHom n : Kˣ →* Kˣ).range.IsFiniteRelIndex
      (S.1.comap (QuotientGroup.mk' (powMonoidHom n : Kˣ →* Kˣ).range)) :=
    (finite_subgroup_quotient_iff_isFiniteRelIndex S.1).mp S.2
  rw [coe_kummerFiniteSubgroupOrderIsoAbelianExtension_apply,
    TauCeti.finrank_kummerField fun a _ ↦ hroots a, natCard_eq_relIndex_comap_mk']

/-- Order preservation (`≤`) of `kummerFiniteSubgroupOrderIsoAbelianExtension`. -/
theorem kummerFiniteSubgroupOrderIsoAbelianExtension_le_iff
    (hroots : ∀ a : Kˣ, ∃ x : E, x ^ n = algebraMap K E a)
    (S₁ S₂ : {S : Subgroup (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) // Finite S}) :
    (kummerFiniteSubgroupOrderIsoAbelianExtension hroots S₁ : IntermediateField K E) ≤
      (kummerFiniteSubgroupOrderIsoAbelianExtension hroots S₂ : IntermediateField K E) ↔
        S₁.1 ≤ S₂.1 :=
  (kummerFiniteSubgroupOrderIsoAbelianExtension hroots).le_iff_le

/-- Join preservation (`⊔`, compositum) of `kummerFiniteSubgroupOrderIsoAbelianExtension`. -/
theorem kummerFiniteSubgroupOrderIsoAbelianExtension_sup
    (hroots : ∀ a : Kˣ, ∃ x : E, x ^ n = algebraMap K E a)
    (S₁ S₂ : {S : Subgroup (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) // Finite S}) :
    (kummerFiniteSubgroupOrderIsoAbelianExtension hroots
        ⟨S₁.1 ⊔ S₂.1, finite_sup_quotient_powerClass S₁ S₂⟩ : IntermediateField K E) =
      (kummerFiniteSubgroupOrderIsoAbelianExtension hroots S₁ : IntermediateField K E) ⊔
        (kummerFiniteSubgroupOrderIsoAbelianExtension hroots S₂ : IntermediateField K E) := by
  simp only [coe_kummerFiniteSubgroupOrderIsoAbelianExtension_apply]
  rw [← Subgroup.comap_sup_eq (QuotientGroup.mk' (powMonoidHom n : Kˣ →* Kˣ).range)
      S₁.1 S₂.1 (QuotientGroup.mk'_surjective _),
    PaperLib.IntermediateField.kummerField_sup (fun a _ ↦ hroots a) (fun a _ ↦ hroots a)]

/-- Meet preservation (`⊓`, intersection) of `kummerFiniteSubgroupOrderIsoAbelianExtension`. -/
theorem kummerFiniteSubgroupOrderIsoAbelianExtension_inf
    (hroots : ∀ a : Kˣ, ∃ x : E, x ^ n = algebraMap K E a)
    (S₁ S₂ : {S : Subgroup (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) // Finite S}) :
    (kummerFiniteSubgroupOrderIsoAbelianExtension hroots
        ⟨S₁.1 ⊓ S₂.1, @Finite.of_injective _ _ S₁.2 (Subgroup.inclusion inf_le_left)
          (Subgroup.inclusion_injective inf_le_left)⟩ : IntermediateField K E) =
      (kummerFiniteSubgroupOrderIsoAbelianExtension hroots S₁ : IntermediateField K E) ⊓
        (kummerFiniteSubgroupOrderIsoAbelianExtension hroots S₂ : IntermediateField K E) := by
  have : (powMonoidHom n : Kˣ →* Kˣ).range.IsFiniteRelIndex
      (S₁.1.comap (QuotientGroup.mk' (powMonoidHom n : Kˣ →* Kˣ).range)) :=
    (finite_subgroup_quotient_iff_isFiniteRelIndex S₁.1).mp S₁.2
  have : (powMonoidHom n : Kˣ →* Kˣ).range.IsFiniteRelIndex
      (S₂.1.comap (QuotientGroup.mk' (powMonoidHom n : Kˣ →* Kˣ).range)) :=
    (finite_subgroup_quotient_iff_isFiniteRelIndex S₂.1).mp S₂.2
  have hle₁ : TauCeti.powerSubgroup Kˣ n ≤
      S₁.1.comap (QuotientGroup.mk' (powMonoidHom n : Kˣ →* Kˣ).range) := by
    rw [TauCeti.powerSubgroup_eq_range_powMonoidHom Kˣ n]
    exact QuotientGroup.le_comap_mk' _ S₁.1
  have hle₂ : TauCeti.powerSubgroup Kˣ n ≤
      S₂.1.comap (QuotientGroup.mk' (powMonoidHom n : Kˣ →* Kˣ).range) := by
    rw [TauCeti.powerSubgroup_eq_range_powMonoidHom Kˣ n]
    exact QuotientGroup.le_comap_mk' _ S₂.1
  simp only [coe_kummerFiniteSubgroupOrderIsoAbelianExtension_apply]
  rw [Subgroup.comap_inf,
    PaperLib.IntermediateField.kummerField_inf hle₁ hle₂ (fun a _ ↦ hroots a)
      (fun a _ ↦ hroots a)]

/-- **Separably closed specialization of `kummerFiniteSubgroupOrderIsoAbelianExtension`:** when
`[IsSepClosed E]`, every base unit automatically admits an `n`-th root in `E`. -/
noncomputable def kummerFiniteSubgroupOrderIsoAbelianExtensionOfIsSepClosed [IsSepClosed E] :
    {S : Subgroup (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) // Finite S} ≃o
      {L : IntermediateField K E //
        FiniteDimensional K L ∧ IsAbelianGalois K L ∧ Monoid.exponent Gal(L/K) ∣ n} :=
  kummerFiniteSubgroupOrderIsoAbelianExtension fun a ↦ by
    obtain ⟨_, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (M := K) n
    have : NeZero (n : K) := hζ.neZero'
    have : NeZero (n : E) := .nat_of_injective (algebraMap K E).injective
    exact IsSepClosed.exists_pow_nat_eq (algebraMap K E a) n

/-- Forward evaluation of `kummerFiniteSubgroupOrderIsoAbelianExtensionOfIsSepClosed`. -/
@[simp, grind =]
theorem coe_kummerFiniteSubgroupOrderIsoAbelianExtensionOfIsSepClosed_apply [IsSepClosed E]
    (S : {S : Subgroup (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) // Finite S}) :
    (kummerFiniteSubgroupOrderIsoAbelianExtensionOfIsSepClosed (K := K) (E := E) (n := n) S :
        IntermediateField K E) =
      TauCeti.kummerField E n
        (S.1.comap (QuotientGroup.mk' (powMonoidHom n : Kˣ →* Kˣ).range)) :=
  coe_kummerFiniteSubgroupOrderIsoAbelianExtension_apply
    (K := K) (E := E) (n := n) _ S

/-- Inverse evaluation of `kummerFiniteSubgroupOrderIsoAbelianExtensionOfIsSepClosed`. -/
@[simp, grind =]
theorem coe_kummerFiniteSubgroupOrderIsoAbelianExtensionOfIsSepClosed_symm_apply [IsSepClosed E]
    (L : {L : IntermediateField K E //
      FiniteDimensional K L ∧ IsAbelianGalois K L ∧ Monoid.exponent Gal(L/K) ∣ n}) :
    ((kummerFiniteSubgroupOrderIsoAbelianExtensionOfIsSepClosed (K := K) (E := E) (n := n)).symm
        L : Subgroup (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range)) =
      (PaperLib.IntermediateField.radicandSubgroup n L.1).map
        (QuotientGroup.mk' (powMonoidHom n : Kˣ →* Kˣ).range) :=
  coe_kummerFiniteSubgroupOrderIsoAbelianExtension_symm_apply
    (K := K) (E := E) (n := n) _ L

/-- Degree formula for `kummerFiniteSubgroupOrderIsoAbelianExtensionOfIsSepClosed`. -/
theorem finrank_kummerFiniteSubgroupOrderIsoAbelianExtensionOfIsSepClosed [IsSepClosed E]
    (S : {S : Subgroup (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) // Finite S}) :
    Module.finrank K
      (kummerFiniteSubgroupOrderIsoAbelianExtensionOfIsSepClosed (K := K) (E := E) (n := n) S).1 =
      Nat.card S.1 :=
  finrank_kummerFiniteSubgroupOrderIsoAbelianExtension (K := K) (E := E) (n := n) _ S

end FiniteSubgroupBijection

/-! ### 7. Concrete Non-Vacuity Witnesses over `ℚ` -/

section ConcreteWitnesses

/-- **Concrete quadratic witness over `ℚ` (`n = 2`, `ζ = -1`):** inside `AlgebraicClosure ℚ`, let
`r2` satisfy `r2 ^ 2 = 2` and `Δ = ⟨2⟩ ≤ ℚˣ`. Then `-1` is a primitive square root of unity in `ℚ`,
`ℚ(r2) / ℚ` is cyclic Galois of degree `2` with `X ^ 2 - C 2` irreducible, there exists a Galois
automorphism pairing with `QuotientGroup.mk 2` to the nontrivial square root of unity `-1`, and the
finite-subgroup bijection realizes `ℚ(r2)` as the image of a subgroup of order `2` in
`ℚˣ ⧸ (ℚˣ)²`. -/
theorem kummer_quadratic_sqrt_two_witness_rat :
    ∃ (ζ : ℚ) (hζ : IsPrimitiveRoot ζ 2)
      (r2 : AlgebraicClosure ℚ) (hr2 : r2 ^ 2 = algebraMap ℚ (AlgebraicClosure ℚ) 2),
      let u2 : ℚˣ := Units.mk0 (2 : ℚ) (by norm_num)
      let Δ : Subgroup ℚˣ := Subgroup.zpowers u2
      let L := TauCeti.kummerField (AlgebraicClosure ℚ) 2 Δ
      let hroots : ∀ a ∈ Δ, ∃ x : L, x ^ 2 = algebraMap ℚ L a :=
        TauCeti.exists_pow_eq_kummerField fun a _ ↦
          IsAlgClosed.exists_pow_nat_eq (algebraMap ℚ (AlgebraicClosure ℚ) a) (by norm_num)
      (∃ σ : Gal(L/ℚ),
          ((@kummerPairing ℚ L _ _ _ 2 _ (primRoot_hasEnoughRootsOfUnity hζ) Δ hroots σ
              (QuotientGroup.mk ⟨u2, Subgroup.mem_zpowers u2⟩) : ℚˣ) : ℚ) = -1) ∧
      (IsGalois ℚ ℚ⟮r2⟯ ∧ IsCyclic Gal(ℚ⟮r2⟯/ℚ) ∧
        Irreducible ((X : ℚ[X]) ^ 2 - C 2) ∧ Module.finrank ℚ ℚ⟮r2⟯ = 2) ∧
      (∃ S : {S : Subgroup (ℚˣ ⧸ (powMonoidHom 2 : ℚˣ →* ℚˣ).range) // Finite S},
        (@kummerFiniteSubgroupOrderIsoAbelianExtension ℚ (AlgebraicClosure ℚ) _ _ _ 2 _
            (primRoot_hasEnoughRootsOfUnity hζ)
            (fun a ↦ IsAlgClosed.exists_pow_nat_eq (algebraMap ℚ (AlgebraicClosure ℚ) a)
              (by norm_num)) S : IntermediateField ℚ (AlgebraicClosure ℚ)) = L ∧
          Nat.card S.1 = 2) := by
  have hζ : IsPrimitiveRoot (-1 : ℚ) 2 := IsPrimitiveRoot.neg_one_of_two_ne_zero (by norm_num)
  let : HasEnoughRootsOfUnity ℚ 2 := primRoot_hasEnoughRootsOfUnity hζ
  obtain ⟨r2, hr2⟩ := IsSepClosed.exists_pow_nat_eq (2 : AlgebraicClosure ℚ) 2
  have hr2' : r2 ^ 2 = algebraMap ℚ (AlgebraicClosure ℚ) 2 := by simpa using hr2
  refine ⟨-1, hζ, r2, hr2', ?_⟩
  let u2 : ℚˣ := Units.mk0 (2 : ℚ) (by norm_num)
  let Δ : Subgroup ℚˣ := Subgroup.zpowers u2
  let L := TauCeti.kummerField (AlgebraicClosure ℚ) 2 Δ
  let hroots : ∀ a ∈ Δ, ∃ x : L, x ^ 2 = algebraMap ℚ L a :=
    TauCeti.exists_pow_eq_kummerField fun a _ ↦
      IsAlgClosed.exists_pow_nat_eq (algebraMap ℚ (AlgebraicClosure ℚ) a) (by norm_num)
  have hnot2 : ¬ IsSquare (2 : ℚ) := by norm_num
  have hirr2 : Irreducible ((X : ℚ[X]) ^ 2 - C 2) :=
    (irreducible_X_pow_sub_C_iff_of_prime Nat.prime_two).mpr fun b hb ↦
      hnot2 ⟨b, by rw [← sq, hb]⟩
  have hfin_r2 : Module.finrank ℚ ℚ⟮r2⟯ = 2 :=
    TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare hr2' hnot2
  have hint_r2 : IsIntegral ℚ r2 := IsAlgebraic.isIntegral
    ⟨X ^ 2 - C 2, Polynomial.X_pow_sub_C_ne_zero (by decide) 2, by simp [hr2]⟩
  have hfd_r2 : FiniteDimensional ℚ ℚ⟮r2⟯ := IntermediateField.adjoin.finiteDimensional hint_r2
  have hcyc_r2 : IsGalois ℚ ℚ⟮r2⟯ ∧ IsCyclic Gal(ℚ⟮r2⟯/ℚ) := by
    have hpow_gen : (IntermediateField.AdjoinSimple.gen ℚ r2) ^ 2 = algebraMap ℚ ℚ⟮r2⟯ 2 := by
      apply Subtype.ext
      rw [SubmonoidClass.coe_pow, IntermediateField.AdjoinSimple.coe_gen, hr2']
      rfl
    exact (cyclicExtension_iff_radical_of_primRoot hζ dvd_rfl hfin_r2).mpr
      ⟨2, IntermediateField.AdjoinSimple.gen ℚ r2, hirr2, hpow_gen,
        IntermediateField.adjoin_adjoinSimple_gen_eq_top r2⟩
  have hpair : ∃ σ : Gal(L/ℚ),
      ((kummerPairing hroots σ (QuotientGroup.mk ⟨u2, Subgroup.mem_zpowers u2⟩) : ℚˣ) : ℚ) =
        -1 := by
    have hu2_not : u2 ∉ (powMonoidHom 2 : ℚˣ →* ℚˣ).range := by
      rintro ⟨v, hv⟩
      exact hnot2 ⟨(v : ℚ), by
        have hval : (v : ℚ) ^ 2 = 2 := by simpa [u2] using congrArg Units.val hv
        rw [sq] at hval
        exact hval.symm⟩
    have hd_ne : (QuotientGroup.mk ⟨u2, Subgroup.mem_zpowers u2⟩ :
        Δ ⧸ ((powMonoidHom 2 : ℚˣ →* ℚˣ).range.subgroupOf Δ)) ≠ 1 := by
      rw [ne_eq, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
      exact hu2_not
    have hnot_all : ¬ ∀ σ : Gal(L/ℚ),
        kummerPairing hroots σ (QuotientGroup.mk ⟨u2, Subgroup.mem_zpowers u2⟩) = 1 := by
      intro hall
      exact hd_ne ((kummerPairing_right_ker_iff hroots _).mp hall)
    push Not at hnot_all
    obtain ⟨σ, hσ⟩ := hnot_all
    refine ⟨σ, ?_⟩
    rcases rootsOfUnity.eq_one_or_eq_negOneRootsOfUnity
        (kummerPairing hroots σ (QuotientGroup.mk ⟨u2, Subgroup.mem_zpowers u2⟩)) with
      h1 | hneg
    · exact (hσ h1).elim
    · have hc := congrArg (Units.val : ℚˣ → ℚ)
        (congrArg Subtype.val hneg |>.trans TauCeti.coe_negOneRootsOfUnity)
      simpa using hc
  have hL_bi :
      ∃ S : {S : Subgroup (ℚˣ ⧸ (powMonoidHom 2 : ℚˣ →* ℚˣ).range) // Finite S},
        (@kummerFiniteSubgroupOrderIsoAbelianExtension ℚ (AlgebraicClosure ℚ) _ _ _ 2 _
            (primRoot_hasEnoughRootsOfUnity hζ)
            (fun a ↦ IsAlgClosed.exists_pow_nat_eq (algebraMap ℚ (AlgebraicClosure ℚ) a)
              (by norm_num)) S : IntermediateField ℚ (AlgebraicClosure ℚ)) = L ∧
          Nat.card S.1 = 2 := by
    let q := QuotientGroup.mk' (powMonoidHom 2 : ℚˣ →* ℚˣ).range
    let S₀ : Subgroup (ℚˣ ⧸ (powMonoidHom 2 : ℚˣ →* ℚˣ).range) :=
      Subgroup.zpowers (q u2)
    have hq2 : q u2 ^ 2 = 1 := by
      rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      exact ⟨u2, by simp [powMonoidHom_apply, sq]⟩
    have hfin_S₀ : Finite S₀ := by
      refine Finite.of_surjective (fun k : Fin 2 ↦ (⟨q u2 ^ (k : ℕ), ⟨k, by simp⟩⟩ : S₀)) ?_
      rintro ⟨x, k, rfl⟩
      rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · refine ⟨0, Subtype.ext ?_⟩
        change q u2 ^ (0 : ℕ) = q u2 ^ (m + m)
        rw [pow_zero, show m + m = 2 * m by ring, zpow_mul, zpow_two, ← sq, hq2, one_zpow]
      · refine ⟨1, Subtype.ext ?_⟩
        change q u2 ^ (1 : ℕ) = q u2 ^ (2 * m + 1)
        rw [pow_one, zpow_add, zpow_one, zpow_mul, zpow_two, ← sq, hq2, one_zpow, one_mul]
    have hmap_Δ : Δ.map q = S₀ := MonoidHom.map_zpowers q u2
    have hcomap : S₀.comap q = Δ ⊔ TauCeti.powerSubgroup ℚˣ 2 := by
      rw [← hmap_Δ, QuotientGroup.comap_map_mk', sup_comm,
        TauCeti.powerSubgroup_eq_range_powMonoidHom]
    have hKL_eq :
        (@kummerFiniteSubgroupOrderIsoAbelianExtension ℚ (AlgebraicClosure ℚ) _ _ _ 2 _
            (primRoot_hasEnoughRootsOfUnity hζ)
            (fun a ↦ IsAlgClosed.exists_pow_nat_eq (algebraMap ℚ (AlgebraicClosure ℚ) a)
              (by norm_num)) ⟨S₀, hfin_S₀⟩ : IntermediateField ℚ (AlgebraicClosure ℚ)) = L := by
      rw [coe_kummerFiniteSubgroupOrderIsoAbelianExtension_apply]
      change TauCeti.kummerField (AlgebraicClosure ℚ) 2 (S₀.comap q) = L
      rw [hcomap, PaperLib.IntermediateField.kummerField_sup_powerSubgroup]
    refine ⟨⟨S₀, hfin_S₀⟩, hKL_eq, ?_⟩
    rw [← finrank_kummerFiniteSubgroupOrderIsoAbelianExtension
      (hroots := fun a ↦ IsAlgClosed.exists_pow_nat_eq (algebraMap ℚ (AlgebraicClosure ℚ) a)
        (by norm_num)) ⟨S₀, hfin_S₀⟩, hKL_eq]
    have hidx : (powMonoidHom 2 : ℚˣ →* ℚˣ).range.relIndex Δ = 2 := by
      have hcard_L : Nat.card Gal(L/ℚ) = 2 :=
        PaperLib.KummerExtension.natCard_gal_kummerField_zpowers_two_rat
      have hfin_Δ : (powMonoidHom 2 : ℚˣ →* ℚˣ).range.IsFiniteRelIndex Δ := by
        rw [Subgroup.isFiniteRelIndex_iff_relIndex_ne_zero]
        have h1 : (powMonoidHom 2 : ℚˣ →* ℚˣ).range.relIndex Δ =
            Nat.card (Δ.map q) := by
          rw [← Subgroup.relIndex_ker Δ q]
          simp [q, QuotientGroup.ker_mk']
        rw [h1, hmap_Δ]
        exact Nat.card_ne_zero.mpr ⟨⟨1, one_mem _⟩, hfin_S₀⟩
      have := TauCeti.finrank_kummerField (E := AlgebraicClosure ℚ) (n := 2) (Δ := Δ)
        (fun a _ ↦ IsAlgClosed.exists_pow_nat_eq (algebraMap ℚ (AlgebraicClosure ℚ) a)
          (by norm_num))
      rw [← IsGalois.card_aut_eq_finrank, hcard_L] at this
      exact this.symm
    have : (powMonoidHom 2 : ℚˣ →* ℚˣ).range.IsFiniteRelIndex Δ := ⟨by omega⟩
    rw [TauCeti.finrank_kummerField (fun a _ ↦
      IsAlgClosed.exists_pow_nat_eq (algebraMap ℚ (AlgebraicClosure ℚ) a) (by norm_num)), hidx]
  exact ⟨hpair, ⟨hcyc_r2.1, hcyc_r2.2, hirr2, hfin_r2⟩, hL_bi⟩

/-- **Concrete biquadratic witness over `ℚ`:** `ℚ(√2, √3) / ℚ` inside `AlgebraicClosure ℚ` is an
abelian Galois extension of degree `4` whose Galois group has exponent dividing `2` (in fact equal
to `2`), realized by a subgroup of order `4` in `ℚˣ ⧸ (ℚˣ)²`. -/
theorem kummer_biquadratic_degree_four_witness_rat :
    let u2 : ℚˣ := Units.mk0 (2 : ℚ) (by norm_num)
    let u3 : ℚˣ := Units.mk0 (3 : ℚ) (by norm_num)
    let Δ : Subgroup ℚˣ :=
      (Subgroup.zpowers u2 ⊔ Subgroup.zpowers u3) ⊔ TauCeti.powerSubgroup ℚˣ 2
    let L := TauCeti.kummerField (AlgebraicClosure ℚ) 2 Δ
    FiniteDimensional ℚ L ∧ IsAbelianGalois ℚ L ∧
      Module.finrank ℚ L = 4 ∧ Monoid.exponent Gal(L/ℚ) = 2 := by
  intro u2 u3 Δ L
  have hbi := PaperLib.IntermediateField.linearDisjoint_and_finrank_biquadratic_kummerField_rat
  have hΔ_eq : Δ = (Subgroup.zpowers u2 ⊔ TauCeti.powerSubgroup ℚˣ 2) ⊔
      (Subgroup.zpowers u3 ⊔ TauCeti.powerSubgroup ℚˣ 2) := by
    dsimp [Δ]
    ac_rfl
  have hfin1 : (powMonoidHom 2 : ℚˣ →* ℚˣ).range.IsFiniteRelIndex
      (Subgroup.zpowers u2 ⊔ TauCeti.powerSubgroup ℚˣ 2) := by
    let q := QuotientGroup.mk' (powMonoidHom 2 : ℚˣ →* ℚˣ).range
    have hP : (⊥ : Subgroup _).comap q = (powMonoidHom 2 : ℚˣ →* ℚˣ).range := by
      ext x
      simp [q]
    rw [← hP, Subgroup.isFiniteRelIndex_comap_iff, Subgroup.isFiniteRelIndex_iff_finiteIndex,
      Subgroup.bot_subgroupOf, Subgroup.finiteIndex_bot_iff, Subgroup.map_sup]
    have hq2 : q u2 ^ 2 = 1 := by
      rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      exact ⟨u2, by simp [powMonoidHom_apply, sq]⟩
    have hmapP : (TauCeti.powerSubgroup ℚˣ 2).map q = ⊥ := by
      rw [TauCeti.powerSubgroup_eq_range_powMonoidHom, Subgroup.map_eq_bot_iff]
      simp [q, QuotientGroup.ker_mk']
    rw [hmapP, sup_bot_eq, MonoidHom.map_zpowers]
    refine Finite.of_surjective
      (fun k : Fin 2 ↦ (⟨q u2 ^ (k : ℕ), ⟨k, by simp⟩⟩ : Subgroup.zpowers (q u2))) ?_
    rintro ⟨x, k, rfl⟩
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · refine ⟨0, Subtype.ext ?_⟩
      change q u2 ^ (0 : ℕ) = q u2 ^ (m + m)
      rw [pow_zero, show m + m = 2 * m by ring, zpow_mul, zpow_two, ← sq, hq2, one_zpow]
    · refine ⟨1, Subtype.ext ?_⟩
      change q u2 ^ (1 : ℕ) = q u2 ^ (2 * m + 1)
      rw [pow_one, zpow_add, zpow_one, zpow_mul, zpow_two, ← sq, hq2, one_zpow, one_mul]
  have hfin2 : (powMonoidHom 2 : ℚˣ →* ℚˣ).range.IsFiniteRelIndex
      (Subgroup.zpowers u3 ⊔ TauCeti.powerSubgroup ℚˣ 2) := by
    let q := QuotientGroup.mk' (powMonoidHom 2 : ℚˣ →* ℚˣ).range
    have hP : (⊥ : Subgroup _).comap q = (powMonoidHom 2 : ℚˣ →* ℚˣ).range := by
      ext x
      simp [q]
    rw [← hP, Subgroup.isFiniteRelIndex_comap_iff, Subgroup.isFiniteRelIndex_iff_finiteIndex,
      Subgroup.bot_subgroupOf, Subgroup.finiteIndex_bot_iff, Subgroup.map_sup]
    have hq3 : q u3 ^ 2 = 1 := by
      rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      exact ⟨u3, by simp [powMonoidHom_apply, sq]⟩
    have hmapP : (TauCeti.powerSubgroup ℚˣ 2).map q = ⊥ := by
      rw [TauCeti.powerSubgroup_eq_range_powMonoidHom, Subgroup.map_eq_bot_iff]
      simp [q, QuotientGroup.ker_mk']
    rw [hmapP, sup_bot_eq, MonoidHom.map_zpowers]
    refine Finite.of_surjective
      (fun k : Fin 2 ↦ (⟨q u3 ^ (k : ℕ), ⟨k, by simp⟩⟩ : Subgroup.zpowers (q u3))) ?_
    rintro ⟨x, k, rfl⟩
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · refine ⟨0, Subtype.ext ?_⟩
      change q u3 ^ (0 : ℕ) = q u3 ^ (m + m)
      rw [pow_zero, show m + m = 2 * m by ring, zpow_mul, zpow_two, ← sq, hq3, one_zpow]
    · refine ⟨1, Subtype.ext ?_⟩
      change q u3 ^ (1 : ℕ) = q u3 ^ (2 * m + 1)
      rw [pow_one, zpow_add, zpow_one, zpow_mul, zpow_two, ← sq, hq3, one_zpow, one_mul]
  have hfin_Δ : (powMonoidHom 2 : ℚˣ →* ℚˣ).range.IsFiniteRelIndex Δ := by
    rw [hΔ_eq]
    exact PaperLib.Subgroup.isFiniteRelIndex_sup
  have _ : HasEnoughRootsOfUnity ℚ 2 := PaperLib.HasEnoughRootsOfUnity.of_neZero_two
  have hfd : FiniteDimensional ℚ L := inferInstance
  have hab : IsAbelianGalois ℚ L := inferInstance
  have hdeg : Module.finrank ℚ L = 4 := by
    rw [show L = TauCeti.kummerField (AlgebraicClosure ℚ) 2
      ((Subgroup.zpowers u2 ⊔ TauCeti.powerSubgroup ℚˣ 2) ⊔
        (Subgroup.zpowers u3 ⊔ TauCeti.powerSubgroup ℚˣ 2)) by rw [← hΔ_eq]]
    exact hbi.2.1
  have hexp_dvd : Monoid.exponent Gal(L/ℚ) ∣ 2 := TauCeti.exponent_algEquiv_kummerField_dvd
  have hcard4 : Nat.card Gal(L/ℚ) = 4 := by
    rw [IsGalois.card_aut_eq_finrank, hdeg]
  have hexp_ne_one : Monoid.exponent Gal(L/ℚ) ≠ 1 := by
    intro h1
    have hsub : Subsingleton Gal(L/ℚ) := ⟨fun σ τ ↦ by
      have s1 := Monoid.pow_exponent_eq_one σ
      have t1 := Monoid.pow_exponent_eq_one τ
      rw [h1, pow_one] at s1 t1
      exact s1.trans t1.symm⟩
    have : Nat.card Gal(L/ℚ) = 1 := Nat.card_unique
    omega
  have hexp_eq_2 : Monoid.exponent Gal(L/ℚ) = 2 := by
    rcases (Nat.dvd_prime Nat.prime_two).mp hexp_dvd with h1 | h2
    · exact (hexp_ne_one h1).elim
    · exact h2
  exact ⟨hfd, hab, hdeg, hexp_eq_2⟩

end ConcreteWitnesses

end PaperLib.FieldTheory.KummerKrullRadical

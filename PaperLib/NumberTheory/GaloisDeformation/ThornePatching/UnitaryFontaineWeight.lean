/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import PaperLib.NumberTheory.Automorphic.ConjugateDualBc3
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.AlgebraicModularForms
public import PaperLib.NumberTheory.FontaineTheory.IntegralCrystallineEquivalence
public import PaperLib.NumberTheory.GaloisDeformation.CrysSubspaceU3
public import PaperLib.NumberTheory.GaloisDeformation.FontaineLaffLift
public import PaperLib.NumberTheory.GaloisDeformation.FontaineLaffaille.CrystallineTangentDim
public import PaperLib.NumberTheory.GaloisDeformation.FontaineLaffaille.FilteredPhiModule
public import PaperLib.NumberTheory.GaloisDeformation.FontaineLiftDim3
public import PaperLib.NumberTheory.GaloisDeformation.ThornePatching.RogawskiSatakeBound
public import PaperLib.NumberTheory.GaloisRepresentations.RamanujanWeightPurity.NewtonHodgePurity

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Rev
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Fontaine–Laffaille Weight Shifting, Definite `U(3)` Weights, and Inertial Compatibility

Textbook theory of regular Hodge–Tate weights ($a > b > c$) in the Fontaine–Laffaille range,
weight shifting of filtered $\varphi$-modules and Galois-stable lattices, the algebraic modular
form weight-to-Hodge–Tate dictionary for definite $U(3)$, rank-$3$ crystalline Newton–Hodge
polygon inequalities, and tame inertial-weight compatibility for $3$-dimensional
conjugate-self-dual representations, proved strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Regular Hodge–Tate Weights ($a > b > c$) & Fontaine–Laffaille Weight Shifting**:
   exact descending-to-ascending bridge across `ConjugateDualBc3`, `FontaineLiftDim3`,
   `CrysSubspaceU3`, and `FontaineLaffLift`; forced prime bound $p \ge 5$; canonical weight
   shifting $M \mapsto M(-c)$ into $[0, p - 2]$ preserving strictness, regularity, `endFil`,
   `adjPhi`, `defCoboundary`, and crystalline tangent dimensions $H^1_f$, $H^1_f(\mathrm{ad}^0)$;
   and integral character-twist invariance of `GaloisStableLattice`.
2. **Definite `U(3)` Algebraic Modular Form Weight-to-Hodge–Tate Dictionary**:
   exact Young-column bijection `algWeightOfYoung3` / `youngColOfDominant3` matching
   `PaperLib.Weight` jumps, `hodgeTateShift3`, and `weylDim3`; the $p - 4$ Fontaine–Laffaille
   algebraic width bound and forced $p \ge 7$ CAP-excluding threshold; Weyl dimension cubic
   upper bound; and Petersson-isometric determinant-character weight shifting on `AlgModFormSpace`.
3. **Rank-$3$ Crystalline Newton–Hodge Polygon Inequalities**:
   cubic characteristic-polynomial divisibility and valuation inequalities for
   `StronglyDivisibleLattice p 3`, crystalline weight shifting `shiftStronglyDivisible`,
   shift-invariance of ordinarity, bridge to `NewtonHodgePurity.MazurAdmissible`, and complete
   polarized rank-$3$ Newton–Hodge classification pinning the middle slope $\nu_1 = b$.
4. **Conjugate-Self-Dual Inertial-Weight Compatibility**:
   fundamental tame inertia characters of levels $1, 2, 3$, Frobenius-orbit cycling, determinant
   congruences, carry-free Fontaine–Laffaille digit recovery in $[0, p - 2]$, $(1, 1, 1)$
   weight-symmetry rigidity, $(2, 1)$ outer-pairing rigidity, and the odd-order $C_3$-obstruction
   to single-place self-dual irreducible $(3)$ tame inertia versus split-place compatibility.
5. **Ground Realizations & Sharpness Counterexamples**:
   explicit $p = 5$ trivial-weight and $p = 7$ strictly regular CAP-excluding realizations
   (including a non-diagonal polarized supersingular `StronglyDivisibleLattice 7 3`), plus five
   sharpness counterexamples.

## References

* J.-M. Fontaine and G. Laffaille, *Construction de représentations $p$-adiques*, Ann. Sci.
  École Norm. Sup. (4) **15** (1982), 547–608.
* B. Mazur, *Frobenius and the Hodge filtration*, Bull. Amer. Math. Soc. **78** (1972), 653–667.
* L. Clozel, M. Harris, and R. Taylor, *Automorphy for some $\ell$-adic lifts of automorphic
  mod $\ell$ Galois representations*, Publ. Math. IHÉS **108** (2008), 1–181, §2.4.1.
* J. Thorne, *On the automorphy of $\ell$-adic Galois representations with small residual image*,
  J. Inst. Math. Jussieu **11** (2012), 855–920.
* J. Bellaïche and G. Chenevier, *Families of Galois representations and Selmer groups*,
  Astérisque **324**, SMF, Paris, 2009, Ch. 6.
* F. Herzig, *The weight in a Serre-type conjecture for tame $n$-dimensional Galois
  representations*, Duke Math. J. **149** (2009), 37–116.
-/

public section

noncomputable section

open Matrix Polynomial
open scoped BigOperators InnerProductSpace
open NumberTheory.Automorphic.ConjugateDualBc3
open NumberTheory.GaloisDeformation.FontaineLiftDim3
open NumberTheory.GaloisDeformation.CrysSubspaceU3
open NumberTheory.GaloisDeformation.FontaineLaffLift
open PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange
open PaperLib.NumberTheory.GaloisDeformation.FontaineLaffaille
open PaperLib.NumberTheory.GaloisDeformation.ThornePatching.RogawskiSatakeBound
open GaloisRepresentations.RamanujanWeightPurity.NewtonHodgePurity
open FontaineTheory.IntegralCrystallineEquivalence

namespace PaperLib.NumberTheory.GaloisDeformation.ThornePatching.UnitaryFontaineWeight

/-! ### Section 1: Regular Hodge–Tate Weights (`a > b > c`) & Weight Shifting -/

section RegularHodgeTateAndShifting

/-- Order-reversing conversion from descending Hodge–Tate weights `(a, b, c)` (`a > b > c`) to
ascending Hodge–Tate weights `(c, b, a)` (`c < b < a`). -/
@[expose] def htAscOfDesc (ht : Fin 3 → ℤ) : Fin 3 → ℤ := fun i ↦ ht (Fin.rev i)
/-- Uniform additive weight shift `ht ↦ (ht 0 + r, ht 1 + r, ht 2 + r)` by `r : ℤ`. -/
@[expose] def htShift3 (ht : Fin 3 → ℤ) (r : ℤ) : Fin 3 → ℤ := fun i ↦ ht i + r
/-- Canonical normalization shifting `ht 2` to `0`: `(a, b, c) ↦ (a - c, b - c, 0)`. -/
@[expose] def htNormalize3 (ht : Fin 3 → ℤ) : Fin 3 → ℤ := htShift3 ht (-ht 2)
/-- Polarized Hodge–Tate reflection `i ↦ w - ht (Fin.rev i)` of multiplier weight `w : ℤ`. -/
@[expose] def htPolarReflect3 (w : ℤ) (ht : Fin 3 → ℤ) : Fin 3 → ℤ := fun i ↦ w - ht (Fin.rev i)
/-- Regular descending rank-`3` Hodge–Tate weights `a > b > c` in the Fontaine–Laffaille range
(`5 ≤ p`, `ht 2 < ht 1 < ht 0`, and `ht 0 - ht 2 ≤ p - 2`). -/
@[expose] def IsRegularFLDesc3 (p : ℕ) (ht : Fin 3 → ℤ) : Prop :=
  5 ≤ p ∧ IsRegularHTWeight3 ht ∧ ht 0 - ht 2 ≤ (p : ℤ) - 2
/-- Regular descending rank-`3` Hodge–Tate weights lying inside the canonical Fontaine–Laffaille
window `[0, p - 2]` (`0 ≤ c < b < a ≤ p - 2` and `5 ≤ p`). -/
@[expose] def IsRegularFLWindow3 (p : ℕ) (ht : Fin 3 → ℤ) : Prop :=
  IsRegularFLDesc3 p ht ∧ 0 ≤ ht 2 ∧ ht 0 ≤ (p : ℤ) - 2
/-- Pointwise evaluation of `htAscOfDesc`. -/
@[simp] theorem htAscOfDesc_apply (ht : Fin 3 → ℤ) (i : Fin 3) :
    htAscOfDesc ht i = ht (Fin.rev i) := rfl
/-- `htAscOfDesc` is an involution on `Fin 3 → ℤ`. -/
@[simp] theorem htAscOfDesc_involutive (ht : Fin 3 → ℤ) :
    htAscOfDesc (htAscOfDesc ht) = ht := by
  ext i; simp [htAscOfDesc, Fin.rev_rev]
/-- Pointwise evaluation of `htShift3`. -/
@[simp] theorem htShift3_apply (ht : Fin 3 → ℤ) (r : ℤ) (i : Fin 3) :
    htShift3 ht r i = ht i + r := rfl
/-- Pointwise evaluation of `htNormalize3`. -/
theorem htNormalize3_apply (ht : Fin 3 → ℤ) (i : Fin 3) :
    htNormalize3 ht i = ht i - ht 2 := by
  simp [htNormalize3, htShift3, sub_eq_add_neg]
/-- The bottom weight of `htNormalize3 ht` is always `0`. -/
@[simp] theorem htNormalize3_two (ht : Fin 3 → ℤ) : htNormalize3 ht 2 = 0 := by
  rw [htNormalize3_apply, sub_self]
/-- Pointwise evaluation of `htPolarReflect3`. -/
@[simp] theorem htPolarReflect3_apply (w : ℤ) (ht : Fin 3 → ℤ) (i : Fin 3) :
    htPolarReflect3 w ht i = w - ht (Fin.rev i) := rfl
/-- `htPolarReflect3 w` is an involution for every `w : ℤ`. -/
@[simp] theorem htPolarReflect3_involutive (w : ℤ) (ht : Fin 3 → ℤ) :
    htPolarReflect3 w (htPolarReflect3 w ht) = ht := by
  ext i; simp [htPolarReflect3, Fin.rev_rev]
/-- **Descending-to-Ascending Fontaine–Laffaille Bridge**: `IsRegularFLDesc3 p ht` is equivalent
to `FontaineLiftDim3.IsFontaineLaffailleRange3 p (htAscOfDesc ht)`. -/
theorem isRegularFLDesc3_iff_flRange3_asc (p : ℕ) (ht : Fin 3 → ℤ) :
    IsRegularFLDesc3 p ht ↔ IsFontaineLaffailleRange3 p (htAscOfDesc ht) := by
  have hmono : StrictMono (htAscOfDesc ht) ↔ ht 2 < ht 1 ∧ ht 1 < ht 0 :=
    isRegularHodgeTriple3_iff (htAscOfDesc ht)
  exact ⟨fun ⟨hp5, ⟨h21, h10⟩, hspan⟩ ↦ ⟨hp5, hmono.mpr ⟨h21, h10⟩, hspan⟩,
    fun ⟨hp5, hst, hspan⟩ ↦ ⟨hp5, hmono.mp hst, hspan⟩⟩
/-- **Forced Prime Threshold `p ≥ 5`**: any prime `p` admitting regular rank-`3` Hodge–Tate
weights `a > b > c` with span `a - c ≤ p - 2` satisfies `5 ≤ p` and `IsRegularFLDesc3 p ht`. -/
theorem isRegularFLDesc3_of_prime_width {p : ℕ} (hp : p.Prime) {ht : Fin 3 → ℤ}
    (hreg : IsRegularHTWeight3 ht) (hspan : ht 0 - ht 2 ≤ (p : ℤ) - 2) :
    IsRegularFLDesc3 p ht := by
  have hp4 : 4 ≤ p := by rcases hreg with ⟨h21, h10⟩; omega
  have hp5 : 5 ≤ p := by
    by_contra hlt
    have hp_eq : p = 4 := by omega
    subst hp_eq; exact absurd hp (by decide)
  exact ⟨hp5, hreg, hspan⟩
/-- Uniform integer shifts preserve and reflect `IsRegularFLDesc3`. -/
theorem isRegularFLDesc3_shift_iff (p : ℕ) (ht : Fin 3 → ℤ) (r : ℤ) :
    IsRegularFLDesc3 p (htShift3 ht r) ↔ IsRegularFLDesc3 p ht :=
  ⟨fun ⟨hp5, ⟨h21, h10⟩, hs⟩ ↦ by
    simp only [htShift3_apply] at h21 h10 hs
    exact ⟨hp5, ⟨by omega, by omega⟩, by omega⟩,
  fun ⟨hp5, ⟨h21, h10⟩, hs⟩ ↦
    ⟨hp5, ⟨by rw [htShift3_apply, htShift3_apply]; omega,
      by rw [htShift3_apply, htShift3_apply]; omega⟩,
    by rw [htShift3_apply, htShift3_apply]; omega⟩⟩
/-- Polarized reflection `i ↦ w - ht (Fin.rev i)` preserves and reflects `IsRegularFLDesc3`. -/
theorem isRegularFLDesc3_polarReflect_iff (p : ℕ) (w : ℤ) (ht : Fin 3 → ℤ) :
    IsRegularFLDesc3 p (htPolarReflect3 w ht) ↔ IsRegularFLDesc3 p ht := by
  change 5 ≤ p ∧ (w - ht 0 < w - ht 1 ∧ w - ht 1 < w - ht 2) ∧
      (w - ht 2) - (w - ht 0) ≤ (p : ℤ) - 2 ↔
    5 ≤ p ∧ (ht 2 < ht 1 ∧ ht 1 < ht 0) ∧ ht 0 - ht 2 ≤ (p : ℤ) - 2
  omega
/-- **Canonical Weight Normalization into `[0, p - 2]`**: if `IsRegularFLDesc3 p ht`, then
`htNormalize3 ht` lies in `IsRegularFLWindow3 p` and its natural-number coordinates satisfy
`CrysSubspaceU3.IsFontaineLaffailleRegular p`. -/
theorem htNormalize3_flWindow_and_crysRegular {p : ℕ} {ht : Fin 3 → ℤ}
    (hfl : IsRegularFLDesc3 p ht) :
    IsRegularFLWindow3 p (htNormalize3 ht) ∧
      IsFontaineLaffailleRegular p (htNormalize3 ht 2).toNat
        (htNormalize3 ht 1).toNat (htNormalize3 ht 0).toNat := by
  have hfl_norm : IsRegularFLDesc3 p (htNormalize3 ht) :=
    (isRegularFLDesc3_shift_iff p ht (-ht 2)).mpr hfl
  rcases hfl_norm with ⟨hp5, ⟨h21, h10⟩, hspan⟩
  have h2 : htNormalize3 ht 2 = 0 := htNormalize3_two ht
  refine ⟨⟨⟨hp5, ⟨h21, h10⟩, hspan⟩, by omega, by omega⟩, ⟨hp5, ?_, ?_, ?_⟩⟩ <;> omega
/-- If `ht` lies in `IsRegularFLWindow3 p`, then `htPolarReflect3 (ht 0 + ht 2) ht` preserves the
exact bounding endpoints `[ht 2, ht 0]` and stays inside `IsRegularFLWindow3 p`. -/
theorem htPolarReflect3_window_preserved {p : ℕ} {ht : Fin 3 → ℤ}
    (hw : IsRegularFLWindow3 p ht) :
    IsRegularFLWindow3 p (htPolarReflect3 (ht 0 + ht 2) ht) ∧
      htPolarReflect3 (ht 0 + ht 2) ht 0 = ht 0 ∧
      htPolarReflect3 (ht 0 + ht 2) ht 2 = ht 2 := by
  have hfl := (isRegularFLDesc3_polarReflect_iff p (ht 0 + ht 2) ht).mpr hw.1
  have h0 : htPolarReflect3 (ht 0 + ht 2) ht 0 = ht 0 := by
    change (ht 0 + ht 2) - ht 2 = ht 0; omega
  have h2 : htPolarReflect3 (ht 0 + ht 2) ht 2 = ht 2 := by
    change (ht 0 + ht 2) - ht 0 = ht 2; omega
  exact ⟨⟨hfl, h2.symm ▸ hw.2.1, h0.symm ▸ hw.2.2⟩, h0, h2⟩
/-- Functorial Tate weight shift of a `FilteredPhiHom` by `r : ℤ`. -/
@[expose] def twistFilteredPhiHom {R : Type*} [CommRing R] {p : ℕ} {A B : Type*}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    {M₁ : FilteredPhiMod R p A} {M₂ : FilteredPhiMod R p B}
    (f : FilteredPhiHom M₁ M₂) (r : ℤ) : FilteredPhiHom (M₁.twist r) (M₂.twist r) where
  toLinearMap := f.toLinearMap
  map_fil i := f.map_fil (i - r)
  map_phi i x := f.map_phi (i - r) x
/-- Underlying linear map of `twistFilteredPhiHom f r` equals `f.toLinearMap`. -/
@[simp] theorem twistFilteredPhiHom_toLinearMap {R : Type*} [CommRing R] {p : ℕ} {A B : Type*}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    {M₁ : FilteredPhiMod R p A} {M₂ : FilteredPhiMod R p B}
    (f : FilteredPhiHom M₁ M₂) (r : ℤ) :
    (twistFilteredPhiHom f r).toLinearMap = f.toLinearMap := rfl
/-- Strictness of a filtered map is invariant under Tate weight shifting `M ↦ M.twist r`. -/
theorem isStrictFilteredMap_twist_iff {R : Type*} [CommRing R] {p : ℕ} {A B : Type*}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (M₁ : FilteredPhiMod R p A) (M₂ : FilteredPhiMod R p B) (r : ℤ) (f : A →ₗ[R] B) :
    IsStrictFilteredMap (M₁.twist r).toDecreasingFiltration
        (M₂.twist r).toDecreasingFiltration f ↔
      IsStrictFilteredMap M₁.toDecreasingFiltration M₂.toDecreasingFiltration f :=
  ⟨fun h i ↦ by simpa only [FilteredPhiMod.twist_fil, add_sub_cancel_right] using h (i + r),
    fun h i ↦ h (i - r)⟩
/-- **Fontaine–Laffaille Weight-Shifting Theorem into `[0, p - 2]`**: any filtered `φ`-module `M`
bounded on `[c, a]` with `a - c ≤ p - 2` (`2 ≤ p`) shifts via `M.twist (-c)` into `[0, p - 2]`. -/
theorem twist_neg_inFontaineLaffailleRange {R : Type*} [CommRing R] {p : ℕ} {A : Type*}
    [AddCommGroup A] [Module R A] (M : FilteredPhiMod R p A) {c a : ℤ}
    (hb : M.HasWeightBounds c a) (hp : 2 ≤ p) (hspan : a - c ≤ (p : ℤ) - 2) :
    (M.twist (-c)).InFontaineLaffailleRange p := by
  have htw := M.twist_hasWeightBounds hb (-c)
  rw [add_neg_cancel] at htw
  exact ⟨hp, htw.2.1, (M.twist (-c)).fil_eq_bot_of_ge htw.2.2 (by omega)⟩
/-- Regularity (`∀ i, h_i ≤ 1`) of a filtered `φ`-module is strictly invariant under twists. -/
theorem twist_isRegular_iff {k : Type*} [Field k] {p : ℕ} {V : Type*}
    [AddCommGroup V] [Module k V] (M : FilteredPhiMod k p V) (r : ℤ) :
    (M.twist r).IsRegular ↔ M.IsRegular := by
  refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
  · have hi := h (i + r)
    rwa [M.twist_hodgeMult r (i + r), add_sub_cancel_right] at hi
  · rw [M.twist_hodgeMult r i]; exact h (i - r)
/-- Weight shifting `M ↦ M.twist (-c)` shifts the Hodge number of a `3`-dimensional filtered
`φ`-module by `-3 * c`. -/
theorem twist_neg_hodgeNumber_dim3 {k : Type*} [Field k] {p : ℕ} {V : Type*}
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (M : FilteredPhiMod k p V) (hdim : Module.finrank k V = 3)
    {c a : ℤ} (hb : M.HasWeightBounds c a) :
    (M.twist (-c)).hodgeNumber 0 (a - c) = M.hodgeNumber c a - 3 * c := by
  have h := M.twist_hodgeNumber hb (-c)
  rw [add_neg_cancel, ← sub_eq_add_neg, hdim] at h
  push_cast at h
  linarith
/-- **Twisted-Dual Window Preservation**: for a char-`p` filtered `φ`-module `M` bounded on
`[c, a]`, the twisted dual `M^∨(a + c)` preserves `[c, a]`, reflects multiplicities
`h_i(M^∨(a+c)) = h_{a+c-i}(M)`, preserves regularity, and stays in `[0, p - 2]`. -/
theorem twistedDual_weight_window_and_regular {k : Type*} [Field k] {p : ℕ} [CharP k p]
    {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (M : FilteredPhiMod k p V) {c a : ℤ} (hb : M.HasWeightBounds c a) :
    (M.twistedDual (a + c)).HasWeightBounds c a ∧
      (∀ i : ℤ, (M.twistedDual (a + c)).hodgeMult i = M.hodgeMult (a + c - i)) ∧
      ((M.twistedDual (a + c)).IsRegular ↔ M.IsRegular) ∧
      (2 ≤ p → 0 ≤ c → a ≤ (p : ℤ) - 2 →
        (M.twistedDual (a + c)).InFontaineLaffailleRange p) := by
  have htw_b := M.dual.twist_hasWeightBounds
    (M.toDecreasingFiltration.dualFiltration_hasWeightBounds hb) (a + c)
  have hb_eq : (M.twistedDual (a + c)).HasWeightBounds c a := by
    change (M.dual.twist (a + c)).HasWeightBounds c a
    rwa [show -a + (a + c) = c by omega, show -c + (a + c) = a by omega] at htw_b
  have hmult : ∀ i : ℤ,
      (M.twistedDual (a + c)).hodgeMult i = M.hodgeMult (a + c - i) := fun i ↦ by
    change (M.dual.twist (a + c)).hodgeMult i = _
    rw [M.dual.twist_hodgeMult (a + c) i, M.dual_hodgeMult,
      show -(i - (a + c)) = a + c - i by omega]
  have hreg : (M.twistedDual (a + c)).IsRegular ↔ M.IsRegular := by
    refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
    · have hi := h (a + c - i)
      rwa [hmult, show a + c - (a + c - i) = i by omega] at hi
    · rw [hmult]; exact h (a + c - i)
  refine ⟨hb_eq, hmult, hreg, fun hp hc ha ↦ ⟨hp, ?_, ?_⟩⟩
  · exact (M.twistedDual (a + c)).fil_eq_top_of_le hb_eq.2.1 hc
  · exact (M.twistedDual (a + c)).fil_eq_bot_of_ge hb_eq.2.2 (by omega)
/-- **Exact Adjoint-Filtration Invariance under Weight Shifting**:
`Fil^m End(M(r)) = Fil^m End(M)` for every shift `r : ℤ` and filtration step `m : ℤ`. -/
theorem endFil_twist_eq {R : Type*} [CommRing R] {p : ℕ} {A : Type*}
    [AddCommGroup A] [Module R A] (M : FilteredPhiMod R p A) (r m : ℤ) :
    endFil (M.twist r).toDecreasingFiltration m = endFil M.toDecreasingFiltration m := by
  ext f
  simp only [mem_endFil_iff, FilteredPhiMod.twist_fil]
  exact ⟨fun h j ↦ by
      simpa only [add_sub_cancel_right, show j + r + m - r = j + m by omega] using h (j + r),
    fun h j ↦ by simpa only [show j + m - r = j - r + m by omega] using h (j - r)⟩
/-- **Exact `H^0` Invariance under Weight Shifting**: `End_{FL}(M(r)) = End_{FL}(M)`. -/
theorem filteredPhiHom_submodule_twist_eq {R : Type*} [CommRing R] {p : ℕ} {A : Type*}
    [AddCommGroup A] [Module R A] (M : FilteredPhiMod R p A) (r : ℤ) :
    FilteredPhiHom.submodule (M.twist r) (M.twist r) = FilteredPhiHom.submodule M M := by
  ext f
  constructor
  · rintro ⟨hf, hphi⟩
    refine ⟨fun i ↦ by
        simpa only [FilteredPhiMod.twist_fil, add_sub_cancel_right] using hf (i + r),
      fun i x ↦ ?_⟩
    have hp := hphi (i + r) ⟨x.1, M.mem_of_eq (by omega) x.2⟩
    change f (M.phi (i + r - r) ⟨x.1, _⟩) = M.phi (i + r - r) ⟨f x.1, _⟩ at hp
    rw [M.phi_congr (show i + r - r = i by omega),
      M.phi_congr (show i + r - r = i by omega)] at hp
    exact hp
  · rintro ⟨hf, hphi⟩; exact ⟨fun i ↦ hf (i - r), fun i x ↦ hphi (i - r) x⟩
/-- **Exact Adjoint-Frobenius and Coboundary Invariance under Weight Shifting**:
`adjPhi (M.twist r)` and `defCoboundary (M.twist r)` coincide pointwise with `adjPhi M` and
`defCoboundary M`. -/
theorem adjPhi_and_defCoboundary_twist {k : Type*} [Field k] {p : ℕ} [CharP k p] {V : Type*}
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (M : FilteredPhiMod k p V) (r : ℤ) (f : endFil M.toDecreasingFiltration 0) :
    let f' : endFil (M.twist r).toDecreasingFiltration 0 :=
      ⟨f.1, (endFil_twist_eq M r 0).symm ▸ f.2⟩
    adjPhi (M.twist r) f' = adjPhi M f ∧
      defCoboundary (M.twist r) f' = defCoboundary M f := by
  intro f'
  have hadj : adjPhi (M.twist r) f' = adjPhi M f := by
    refine (M.twist r).eq_of_comp_phi fun i x ↦ ?_
    rw [adjPhi_apply_phi (M.twist r) f' i x]
    change M.phi (i - r) (filteredRestrict f.1 ((mem_endFil_zero_iff _ _).mp f.2) (i - r) x) =
      adjPhi M f (M.phi (i - r) x)
    exact (adjPhi_apply_phi M f (i - r) x).symm
  refine ⟨hadj, ?_⟩
  change f'.1 - adjPhi (M.twist r) f' = f.1 - adjPhi M f
  rw [hadj]
/-- **Crystalline Tangent Space Invariance under Fontaine–Laffaille Weight Shifting**:
shifting `M` by any `r : ℤ` preserves `dim(End / Fil^0)`, `dim H^1_f(M)`, and
`dim H^1_f(ad^0 M)`. For regular rank-`3` modules, the local adjoint quotient dimension is `3`. -/
theorem finrank_crystalline_tangent_twist_invariant {k : Type*} [Field k] {p : ℕ} [CharP k p]
    {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (M : FilteredPhiMod k p V) (r : ℤ) :
    Module.finrank k (adQuot (M.twist r).toDecreasingFiltration) =
        Module.finrank k (adQuot M.toDecreasingFiltration) ∧
      Module.finrank k (H1f (M.twist r)) = Module.finrank k (H1f M) ∧
      Module.finrank k (H1fZero (M.twist r)) = Module.finrank k (H1fZero M) ∧
      (M.IsRegular → Module.finrank k V = 3 →
        Module.finrank k (adQuot (M.twist r).toDecreasingFiltration) = 3 ∧
        Module.finrank k (H1f (M.twist r)) =
          Module.finrank k (FilteredPhiHom.submodule M M) + 3 ∧
        Module.finrank k (H1fZero (M.twist r)) = Module.finrank k (H0Zero M) + 3) := by
  have had : Module.finrank k (adQuot (M.twist r).toDecreasingFiltration) =
      Module.finrank k (adQuot M.toDecreasingFiltration) :=
    (Submodule.quotEquivOfEq _ _ (endFil_twist_eq M r 0)).finrank_eq
  have hh0 : Module.finrank k (FilteredPhiHom.submodule (M.twist r) (M.twist r)) =
      Module.finrank k (FilteredPhiHom.submodule M M) := by
    rw [filteredPhiHom_submodule_twist_eq]
  have hh0z : Module.finrank k (H0Zero (M.twist r)) = Module.finrank k (H0Zero M) := by
    have hsub : H0Zero (M.twist r) = H0Zero M := by
      change (FilteredPhiHom.submodule (M.twist r) (M.twist r)).comap (slEnd k V).subtype =
        (FilteredPhiHom.submodule M M).comap (slEnd k V).subtype
      rw [filteredPhiHom_submodule_twist_eq]
    rw [hsub]
  have hh1 : Module.finrank k (H1f (M.twist r)) = Module.finrank k (H1f M) := by
    rw [finrank_H1f, finrank_H1f, hh0, had]
  have hh1z : Module.finrank k (H1fZero (M.twist r)) = Module.finrank k (H1fZero M) := by
    rw [finrank_H1fZero, finrank_H1fZero, hh0z, had]
  refine ⟨had, hh1, hh1z, fun hreg hdim ↦ ?_⟩
  have h3 : Module.finrank k (adQuot M.toDecreasingFiltration) = 3 := by
    rw [finrank_end_quot_filZero_of_regular _ hreg, hdim]
  exact ⟨had.trans h3, by rw [hh1, finrank_H1f, h3], by rw [hh1z, finrank_H1fZero, h3]⟩
/-- Canonical conversion of a bounded `DecreasingFiltration` to `FontaineLaffLift.FilteredModule`.
-/
@[expose] def toLaffLiftFiltered {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (F : DecreasingFiltration R M) (c a : ℤ) : FilteredModule R M where
  fil := F.fil
  minWeight := c
  maxWeight := a
/-- Bridge from `FilteredPhiMod` bounded on `[c, a]` with `a - c ≤ p - 2` (`3 ≤ p`) to
`FontaineLaffLift.IsShortFiltered`, intertwining `F.twist r` with `shiftFiltered · (-r)`. -/
theorem toLaffLiftFiltered_isShortFiltered_and_shift {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {p : ℕ} (F : FilteredPhiMod R p M) {c a : ℤ}
    (hb : F.HasWeightBounds c a) (hp : 3 ≤ p) (hspan : a - c ≤ (p : ℤ) - 2) (r : ℤ) :
    IsShortFiltered p (toLaffLiftFiltered F.toDecreasingFiltration c a) ∧
      toLaffLiftFiltered (F.twist r).toDecreasingFiltration (c + r) (a + r) =
        shiftFiltered (toLaffLiftFiltered F.toDecreasingFiltration c a) (-r) := by
  refine ⟨⟨⟨hb.1, fun i ↦ F.antitone (by omega), hb.2.1, hb.2.2⟩, hp, hspan⟩, ?_⟩
  apply filteredModule_ext
  · funext i; change F.fil (i - r) = F.fil (i + -r); rw [sub_eq_add_neg]
  · change c + r = c - -r; omega
  · change a + r = a - -r; omega
/-- Character twist `ρ ⊗ χ` of a `K₀`-linear representation `ρ` by an integral character
`χ : G →* Aˣ` (modeling integral cyclotomic Tate twists `ρ(r)`). -/
@[expose] def twistRepByIntegralChar {A K₀ G V : Type*} [CommRing A] [Field K₀] [Algebra A K₀]
    [Group G] [AddCommGroup V] [Module K₀ V]
    (ρ : Representation K₀ G V) (χ : G →* Aˣ) : Representation K₀ G V where
  toFun g := (algebraMap A K₀ (χ g : A)) • ρ g
  map_one' := by simp only [map_one, Units.val_one, one_smul]
  map_mul' g₁ g₂ := by
    ext v
    rw [map_mul, map_mul, Units.val_mul, map_mul]
    change (algebraMap A K₀ (χ g₁ : A) * algebraMap A K₀ (χ g₂ : A)) • ρ g₁ (ρ g₂ v) =
      (algebraMap A K₀ (χ g₁ : A)) • ρ g₁ ((algebraMap A K₀ (χ g₂ : A)) • ρ g₂ v)
    rw [map_smul, smul_smul]
/-- **Galois-Stable Lattice Invariance under Integral Tate Twists** (building on
`IntegralCrystallineEquivalence`): twisting `ρ` by `χ : G →* Aˣ` preserves every
`GaloisStableLattice A ρ` identically as an `A`-submodule, scaling `inducedLatticeRep` by `χ g`. -/
@[expose] def twistGaloisStableLattice {A K₀ G V : Type*} [CommRing A] [Field K₀]
    [Algebra A K₀] [Group G] [AddCommGroup V] [Module K₀ V] [Module A V] [IsScalarTower A K₀ V]
    {ρ : Representation K₀ G V} (T : GaloisStableLattice A ρ) (χ : G →* Aˣ) :
    GaloisStableLattice A (twistRepByIntegralChar ρ χ) where
  submodule := T.submodule
  free := T.free
  finite := T.finite
  orbit_le := (galoisOrbitSpan_le_iff _ _).mpr fun g x hx ↦ by
    change (algebraMap A K₀ (χ g : A)) • ρ g x ∈ T.submodule
    rw [algebraMap_smul]
    exact T.submodule.smul_mem (χ g : A) (galois_mem_of_mem T g hx)
  span_eq_top := T.span_eq_top
/-- Exact action of `inducedLatticeRep` on `twistGaloisStableLattice T χ`: scales by `χ g`. -/
theorem inducedLatticeRep_twistGaloisStableLattice {A K₀ G V : Type*} [CommRing A] [Field K₀]
    [Algebra A K₀] [Group G] [AddCommGroup V] [Module K₀ V] [Module A V]
    [IsScalarTower A K₀ V] {ρ : Representation K₀ G V} (T : GaloisStableLattice A ρ)
    (χ : G →* Aˣ) (g : G) (x : T.submodule) :
    (inducedLatticeRep (twistGaloisStableLattice T χ) g x : V) =
      (χ g : A) • (inducedLatticeRep T g x : V) := by
  change (algebraMap A K₀ (χ g : A)) • ρ g x = (χ g : A) • ρ g x
  rw [algebraMap_smul]

end RegularHodgeTateAndShifting

/-! ### Section 2: Algebraic Modular Form Weight-to-Hodge–Tate Dictionary for Definite `U(3)` -/

section DefiniteU3WeightDictionary
/-- Dominant algebraic highest weight `λ : Fin 3 → ℤ` extracted from Young-diagram column counts
`col : ℕ → ℕ` and determinant exponent `detExp : ℤ`, matching `PaperLib.Weight`:
`λ_j = detExp + ∑_{j < h < 3} col h`. -/
@[expose] def algWeightOfYoung3 (col : ℕ → ℕ) (detExp : ℤ) : Fin 3 → ℤ :=
  fun j ↦ detExp + ∑ h ∈ Finset.Ioo (j : ℕ) 3, (col h : ℤ)
/-- Inverse dictionary from a dominant rank-`3` algebraic weight `wt : Fin 3 → ℤ` to Young
column counts `(col 1 = wt 0 - wt 1, col 2 = wt 1 - wt 2)` and determinant exponent `wt 2`. -/
@[expose] def youngColOfDominant3 (wt : Fin 3 → ℤ) : (ℕ → ℕ) × ℤ :=
  (fun h ↦ if h = 1 then (wt 0 - wt 1).toNat else if h = 2 then (wt 1 - wt 2).toNat else 0, wt 2)
/-- Exact rank-`3` CM-place Hodge–Tate jump triple attached to `(col, detExp)` at an embedding in
the CM type (`inCMType = true`, giving `2 - (λ_j + 2 - j)`) or its conjugate (`inCMType = false`,
giving `λ_j + 2 - j`), matching `PaperLib.jumps` for `N = 3`. -/
@[expose] def cmPlaceJumps3 (col : ℕ → ℕ) (detExp : ℤ) (inCMType : Bool) : Fin 3 → ℤ :=
  fun j ↦
    let u : ℤ := hodgeTateShift3 (algWeightOfYoung3 col detExp) j
    if inCMType then 2 - u else u
/-- Explicit coordinate evaluation of `algWeightOfYoung3 col detExp`. -/
theorem algWeightOfYoung3_coords (col : ℕ → ℕ) (detExp : ℤ) :
    algWeightOfYoung3 col detExp 0 = detExp + col 1 + col 2 ∧
      algWeightOfYoung3 col detExp 1 = detExp + col 2 ∧
      algWeightOfYoung3 col detExp 2 = detExp := by
  have hI0 : Finset.Ioo 0 3 = {1, 2} := by decide
  have hI1 : Finset.Ioo 1 3 = {2} := by decide
  have hI2 : Finset.Ioo 2 3 = ∅ := by decide
  refine ⟨?_, ?_, ?_⟩
  · simp only [algWeightOfYoung3, Fin.val_zero, hI0, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
    ring
  · simp only [algWeightOfYoung3, Fin.val_one, hI1, Finset.sum_singleton]
  · simp only [algWeightOfYoung3, Fin.val_two, hI2, Finset.sum_empty, add_zero]
/-- Every Young-column datum `(col, detExp)` yields a dominant algebraic weight on `U(3)` and a
strictly regular descending Hodge–Tate triple `hodgeTateShift3 (algWeightOfYoung3 col detExp)`. -/
theorem algWeightOfYoung3_isDominant_and_regularHT (col : ℕ → ℕ) (detExp : ℤ) :
    IsDominantWeight3 (algWeightOfYoung3 col detExp) ∧
      IsRegularHTWeight3 (hodgeTateShift3 (algWeightOfYoung3 col detExp)) := by
  have hc := algWeightOfYoung3_coords col detExp
  have hdom : IsDominantWeight3 (algWeightOfYoung3 col detExp) :=
    ⟨by rw [hc.2.2, hc.2.1]; omega, by rw [hc.2.1, hc.1]; omega⟩
  exact ⟨hdom, (isDominantWeight3_iff_isRegularHTWeight3 _).mp hdom⟩
/-- **Exact Round-Trip Bijection** between dominant `U(3)` weights and Young-column data. -/
theorem algWeightOfYoung3_youngColOfDominant3 {wt : Fin 3 → ℤ} (hdom : IsDominantWeight3 wt) :
    algWeightOfYoung3 (youngColOfDominant3 wt).1 (youngColOfDominant3 wt).2 = wt := by
  have hc := algWeightOfYoung3_coords (youngColOfDominant3 wt).1 (youngColOfDominant3 wt).2
  rcases hdom with ⟨h21, h10⟩
  ext j
  fin_cases j
  · change algWeightOfYoung3 _ _ 0 = wt 0; rw [hc.1]; simp [youngColOfDominant3]; omega
  · change algWeightOfYoung3 _ _ 1 = wt 1; rw [hc.2.1]; simp [youngColOfDominant3]; omega
  · change algWeightOfYoung3 _ _ 2 = wt 2; rw [hc.2.2]; rfl
/-- Explicit Hodge–Tate dictionary evaluation for `algWeightOfYoung3 col detExp`:
`(detExp + col 1 + col 2 + 2, detExp + col 2 + 1, detExp)`. -/
theorem hodgeTateShift3_algWeightOfYoung3_coords (col : ℕ → ℕ) (detExp : ℤ) :
    hodgeTateShift3 (algWeightOfYoung3 col detExp) 0 = detExp + col 1 + col 2 + 2 ∧
      hodgeTateShift3 (algWeightOfYoung3 col detExp) 1 = detExp + col 2 + 1 ∧
      hodgeTateShift3 (algWeightOfYoung3 col detExp) 2 = detExp := by
  have hc := algWeightOfYoung3_coords col detExp
  exact ⟨by rw [hodgeTateShift3_zero, hc.1], by rw [hodgeTateShift3_one, hc.2.1],
    by rw [hodgeTateShift3_two, hc.2.2]⟩
/-- **CM-Place Jump Reflection Law**: CM-type and conjugate jumps sum to `2` and match
`ConjugateDualBc3.dualWeight3`. -/
theorem cmPlaceJumps3_conjugate_duality (col : ℕ → ℕ) (detExp : ℤ) (j : Fin 3) :
    cmPlaceJumps3 col detExp true j + cmPlaceJumps3 col detExp false j = 2 ∧
      cmPlaceJumps3 col detExp true j =
        hodgeTateShift3 (dualWeight3 (algWeightOfYoung3 col detExp)) (Fin.rev j) := by
  simp only [cmPlaceJumps3, ↓reduceIte, Bool.false_eq_true]
  refine ⟨by ring, ?_⟩
  have hsum := hodgeTateShift3_dualWeight3_sum (algWeightOfYoung3 col detExp) (Fin.rev j)
  rw [Fin.rev_rev] at hsum; omega
/-- **Fontaine–Laffaille Algebraic Weight Width Criterion for Definite `U(3)`**:
a dominant algebraic weight `wt` has shifted Hodge–Tate weights in the Fontaine–Laffaille range
for `p` iff `5 ≤ p` and `wt 0 - wt 2 ≤ p - 4` (since the `ρ`-shift `(2, 1, 0)` consumes `2`). -/
theorem isRegularFLDesc3_hodgeTateShift3_iff (p : ℕ) {wt : Fin 3 → ℤ}
    (hdom : IsDominantWeight3 wt) :
    IsRegularFLDesc3 p (hodgeTateShift3 wt) ↔ 5 ≤ p ∧ wt 0 - wt 2 ≤ (p : ℤ) - 4 := by
  have hreg := (isDominantWeight3_iff_isRegularHTWeight3 wt).mp hdom
  simp only [IsRegularFLDesc3, hodgeTateShift3_zero, hodgeTateShift3_two]
  exact ⟨fun ⟨hp5, _, hs⟩ ↦ ⟨hp5, by omega⟩, fun ⟨hp5, hw⟩ ↦ ⟨hp5, hreg, by omega⟩⟩
/-- Young-column specialization of the Fontaine–Laffaille width criterion:
`IsRegularFLDesc3 p (hodgeTateShift3 (algWeightOfYoung3 col detExp))` iff
`5 ≤ p ∧ col 1 + col 2 ≤ p - 4`. -/
theorem isRegularFLDesc3_algWeightOfYoung3_iff (p : ℕ) (col : ℕ → ℕ) (detExp : ℤ) :
    IsRegularFLDesc3 p (hodgeTateShift3 (algWeightOfYoung3 col detExp)) ↔
      5 ≤ p ∧ (col 1 : ℤ) + (col 2 : ℤ) ≤ (p : ℤ) - 4 := by
  have hdom := (algWeightOfYoung3_isDominant_and_regularHT col detExp).1
  rw [isRegularFLDesc3_hodgeTateShift3_iff p hdom]
  have hc := algWeightOfYoung3_coords col detExp
  rw [hc.1, hc.2.2]; omega
/-- **Simultaneous CAP-Excluding Strict Regularity and Fontaine–Laffaille Range Forces `p ≥ 7`**:
if `wt` is strictly regular (excluding all CAP packets via `RogawskiSatakeBound`) and its
Hodge–Tate triple lies in `IsRegularFLDesc3 p` for a prime `p`, then `7 ≤ p` and `8 ≤ weylDim3 wt`.
-/
theorem seven_le_prime_of_strictlyRegular_flDesc3 {p : ℕ} (hp : p.Prime) {wt : Fin 3 → ℤ}
    (hsreg : IsStrictlyRegularWeight3 wt) (hfl : IsRegularFLDesc3 p (hodgeTateShift3 wt)) :
    7 ≤ p ∧ 8 ≤ weylDim3 wt := by
  have hdom : IsDominantWeight3 wt := ⟨hsreg.1.le, hsreg.2.le⟩
  have hwidth := ((isRegularFLDesc3_hodgeTateShift3_iff p hdom).mp hfl).2
  rcases hsreg with ⟨h21, h10⟩
  have hp6 : 6 ≤ p := by omega
  have hp7 : 7 ≤ p := by
    by_contra hlt
    have hp_eq : p = 6 := by omega
    subst hp_eq; exact absurd hp (by decide)
  exact ⟨hp7, eight_le_weylDim3_of_strictlyRegular ⟨h21, h10⟩⟩
private theorem weylDim3_htShift3 (wt : Fin 3 → ℤ) (r : ℤ) :
    weylDim3 (htShift3 wt r) = weylDim3 wt := by
  have h1 := two_mul_weylDim3 (htShift3 wt r)
  have h2 := two_mul_weylDim3 wt
  simp only [htShift3_apply] at h1
  have hnum : (wt 0 + r - (wt 1 + r) + 1) * (wt 1 + r - (wt 2 + r) + 1) *
      (wt 0 + r - (wt 2 + r) + 2) =
      (wt 0 - wt 1 + 1) * (wt 1 - wt 2 + 1) * (wt 0 - wt 2 + 2) := by ring
  linarith
/-- **Exact Weyl Dimension Formula in Young Coordinates & Determinant-Shift Invariance**:
`weylDim3 (algWeightOfYoung3 col detExp)` depends only on `(col 1, col 2)` and is invariant under
determinant shifts `wt ↦ htShift3 wt r`, while `hodgeTateShift3` and `hcParam3` shift by `+r`. -/
theorem weylDim3_algWeightOfYoung3_and_shift (col : ℕ → ℕ) (detExp r : ℤ) :
    weylDim3 (algWeightOfYoung3 col detExp) =
        (((col 1 : ℤ) + 1) * ((col 2 : ℤ) + 1) * ((col 1 : ℤ) + (col 2 : ℤ) + 2)) / 2 ∧
      weylDim3 (htShift3 (algWeightOfYoung3 col detExp) r) =
        weylDim3 (algWeightOfYoung3 col detExp) ∧
      hodgeTateShift3 (htShift3 (algWeightOfYoung3 col detExp) r) =
        htShift3 (hodgeTateShift3 (algWeightOfYoung3 col detExp)) r ∧
      hcParam3 (htShift3 (algWeightOfYoung3 col detExp) r) =
        htShift3 (hcParam3 (algWeightOfYoung3 col detExp)) r := by
  have hc := algWeightOfYoung3_coords col detExp
  have h3 : hodgeTateShift3 (htShift3 (algWeightOfYoung3 col detExp) r) =
      htShift3 (hodgeTateShift3 (algWeightOfYoung3 col detExp)) r := by
    ext j; fin_cases j
    · change hodgeTateShift3 (htShift3 _ r) 0 = htShift3 (hodgeTateShift3 _) r 0
      rw [hodgeTateShift3_zero, htShift3_apply, htShift3_apply, hodgeTateShift3_zero]; ring
    · change hodgeTateShift3 (htShift3 _ r) 1 = htShift3 (hodgeTateShift3 _) r 1
      rw [hodgeTateShift3_one, htShift3_apply, htShift3_apply, hodgeTateShift3_one]; ring
    · change hodgeTateShift3 (htShift3 _ r) 2 = htShift3 (hodgeTateShift3 _) r 2
      rw [hodgeTateShift3_two, htShift3_apply, htShift3_apply, hodgeTateShift3_two]
  refine ⟨?_, weylDim3_htShift3 _ r, h3, ?_⟩
  · have h2 := two_mul_weylDim3 (algWeightOfYoung3 col detExp)
    have hdvd := two_dvd_weylDim3_num (algWeightOfYoung3 col detExp)
    rw [hc.1, hc.2.1, hc.2.2] at h2 hdvd
    have heq : (detExp + ↑(col 1) + ↑(col 2) - (detExp + ↑(col 2)) + 1) *
        (detExp + ↑(col 2) - detExp + 1) * (detExp + ↑(col 1) + ↑(col 2) - detExp + 2) =
        ((col 1 : ℤ) + 1) * ((col 2 : ℤ) + 1) * ((col 1 : ℤ) + (col 2 : ℤ) + 2) := by ring
    rw [heq] at h2 hdvd
    have hdiv := Int.mul_ediv_cancel' hdvd
    omega
  · ext j
    have ha := hcParam3_add_one_eq_hodgeTateShift3 (htShift3 (algWeightOfYoung3 col detExp) r) j
    have hb := hcParam3_add_one_eq_hodgeTateShift3 (algWeightOfYoung3 col detExp) j
    have h3j := congrFun h3 j
    rw [htShift3_apply] at h3j ⊢
    omega
/-- **Fontaine–Laffaille Weyl Dimension Upper Bound**: if a dominant weight `wt` on `U(3)` lies
in the Fontaine–Laffaille range for `p`, then `8 * weylDim3 wt ≤ (p - 2) ^ 3`. -/
theorem eight_mul_weylDim3_le_cube_of_flDesc3 {p : ℕ} {wt : Fin 3 → ℤ}
    (hdom : IsDominantWeight3 wt) (hfl : IsRegularFLDesc3 p (hodgeTateShift3 wt)) :
    8 * weylDim3 wt ≤ ((p : ℤ) - 2) ^ 3 := by
  have hwidth := ((isRegularFLDesc3_hodgeTateShift3_iff p hdom).mp hfl).2
  have h2 := two_mul_weylDim3 wt
  set x : ℤ := wt 0 - wt 1 + 1
  set y : ℤ := wt 1 - wt 2 + 1
  have hxy : x + y = wt 0 - wt 2 + 2 := by dsimp [x, y]; ring
  have hxy_le : x + y ≤ (p : ℤ) - 2 := by omega
  have hxy_pos : 0 ≤ x + y := by rcases hdom with ⟨h21, h10⟩; dsimp [x, y]; omega
  have hamgm : 4 * (x * y) ≤ (x + y) ^ 2 := by nlinarith [sq_nonneg (x - y)]
  have hprod : 4 * (x * y * (x + y)) ≤ (x + y) ^ 3 := by
    have := mul_le_mul_of_nonneg_right hamgm hxy_pos; linarith
  have hcube : (x + y) ^ 3 ≤ ((p : ℤ) - 2) ^ 3 := pow_le_pow_left₀ hxy_pos hxy_le 3
  have h2' : 2 * weylDim3 wt = x * y * (x + y) := by rw [h2, ← hxy]
  linarith
/-- Determinant/central character twist `g ↦ χ(g) • π(g)` of a complex stabilizer representation
`π : G →* (V →ₗ[ℂ] V)` by a scalar character `χ : G →* ℂˣ`. -/
@[expose] def charTwistStabRep {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (χ : G →* ℂˣ) (π : G →* (V →ₗ[ℂ] V)) : G →* (V →ₗ[ℂ] V) where
  toFun g := (χ g : ℂ) • π g
  map_one' := by simp
  map_mul' g₁ g₂ := by
    ext v
    rw [map_mul, map_mul, Units.val_mul]
    change ((χ g₁ : ℂ) * (χ g₂ : ℂ)) • π g₁ (π g₂ v) =
      (χ g₁ : ℂ) • π g₁ ((χ g₂ : ℂ) • π g₂ v)
    rw [map_smul, smul_smul]
/-- Twisting an inner-product-preserving stabilizer representation by a unitary character
(`‖χ g‖ = 1`) preserves inner products and satisfies the unitary adjoint law. -/
theorem charTwistStabRep_unitary_inner {G V : Type*} [Group G] [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] {χ : G →* ℂˣ} (hχ : ∀ g : G, ‖(χ g : ℂ)‖ = 1)
    {π : G →* (V →ₗ[ℂ] V)} (hπ : ∀ (g : G) (x y : V), ⟪π g x, π g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (g : G) (x y : V) :
    ⟪charTwistStabRep χ π g x, charTwistStabRep χ π g y⟫_ℂ = ⟪x, y⟫_ℂ := by
  change ⟪(χ g : ℂ) • π g x, (χ g : ℂ) • π g y⟫_ℂ = ⟪x, y⟫_ℂ
  rw [inner_smul_left, inner_smul_right, hπ g x y, ← mul_assoc]
  have hnorm : (starRingEnd ℂ) (χ g : ℂ) * (χ g : ℂ) = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hχ g]; norm_num
  rw [hnorm, one_mul]
/-- **Determinant-Twist Isometry on `AlgModFormSpace`**: whenever the determinant-shift character
`χ i : Γ i →* ℂˣ` is trivial on each finite stabilizer `Γ i`, twisting `ρ` by `χ` induces a
canonical `ℂ`-linear isomorphism preserving the Petersson inner product pointwise. -/
@[expose] def algModFormSpaceTwistEquiv {I : Type*} {Γ : I → Type*} [∀ i, Group (Γ i)]
    {V : Type*} [AddCommGroup V] [Module ℂ V] {ρ : ∀ i, Γ i →* (V →ₗ[ℂ] V)}
    {χ : ∀ i, Γ i →* ℂˣ} (hχ : ∀ (i : I) (γ : Γ i), χ i γ = 1) :
    AlgModFormSpace I Γ ρ ≃ₗ[ℂ]
      AlgModFormSpace I Γ (fun i ↦ charTwistStabRep (χ i) (ρ i)) where
  toFun f :=
    { toFun := f.toFun
      invariant := fun i γ ↦ by
        change (χ i γ : ℂ) • ρ i γ (f.toFun i) = f.toFun i
        rw [hχ i γ, Units.val_one, one_smul]; exact f.invariant i γ }
  invFun f :=
    { toFun := f.toFun
      invariant := fun i γ ↦ by
        have h := f.invariant i γ
        change (χ i γ : ℂ) • ρ i γ (f.toFun i) = f.toFun i at h
        rwa [hχ i γ, Units.val_one, one_smul] at h }
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
/-- At any neat level (`IsNeatStabilizer I Γ`), every stabilizer character `χ i : Γ i →* ℂˣ` is
trivial, so determinant weight shifting gives an unconditional Petersson isometry of
`AlgModFormSpace` with rank `|I| * dim V` and arithmetic mass `|I|`. -/
theorem algModFormSpace_neat_weightShift_isometry {I : Type*} [Fintype I] {Γ : I → Type*}
    [∀ i, Group (Γ i)] [∀ i, Fintype (Γ i)] {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (ρ : ∀ i, Γ i →* (V →ₗ[ℂ] V)) (χ : ∀ i, Γ i →* ℂˣ)
    (hneat : IsNeatStabilizer I Γ) :
    have htriv : ∀ (i : I) (γ : Γ i), χ i γ = 1 := fun i γ ↦ by
      have : Subsingleton (Γ i) := (isNeatStabilizer_iff_subsingleton.mp hneat) i
      rw [Subsingleton.elim γ 1, map_one]
    let e := algModFormSpaceTwistEquiv (ρ := ρ) htriv
    (∀ f g : AlgModFormSpace I Γ ρ, ⟪e f, e g⟫_ℂ = ⟪f, g⟫_ℂ) ∧
      Module.finrank ℂ (AlgModFormSpace I Γ (fun i ↦ charTwistStabRep (χ i) (ρ i))) =
        Fintype.card I * Module.finrank ℂ V ∧
      classSetMass I Γ = Fintype.card I := by
  intro htriv e
  exact ⟨fun _ _ ↦ rfl, finrank_algModFormSpace_of_neat hneat, classSetMass_of_neat hneat⟩
/-- Exact rank of a neat-level `U(3)` algebraic modular form space with Weyl coefficient
dimension `weylDim3 wt` equals `|I| * weylDim3 wt` and is invariant under shifts `htShift3 wt r`.
-/
theorem algModFormSpace_u3_weyl_finrank_shift_invariant {I : Type*} [Fintype I] {Γ : I → Type*}
    [∀ i, Group (Γ i)] [∀ i, Fintype (Γ i)] {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {ρ : ∀ i, Γ i →* (V →ₗ[ℂ] V)}
    (hneat : IsNeatStabilizer I Γ) {wt : Fin 3 → ℤ} (hdom : IsDominantWeight3 wt)
    (hV : (Module.finrank ℂ V : ℤ) = weylDim3 wt) (r : ℤ) :
    (Module.finrank ℂ (AlgModFormSpace I Γ ρ) : ℤ) =
        (Fintype.card I : ℤ) * weylDim3 (htShift3 wt r) ∧
      1 ≤ weylDim3 (htShift3 wt r) := by
  have hshift : weylDim3 (htShift3 wt r) = weylDim3 wt := weylDim3_htShift3 wt r
  have hfin := finrank_algModFormSpace_of_neat (ρ := ρ) hneat
  refine ⟨?_, hshift.symm ▸ (weylDim3_pos_and_eq_one_iff hdom).1⟩
  rw [hshift, hfin, Nat.cast_mul, hV]

end DefiniteU3WeightDictionary

/-! ### Section 3: Crystalline Newton–Hodge Polygon Inequalities for Rank-`3` Lattices -/

section Rank3NewtonHodge
private theorem hodgePolygon_zero_eq {d : ℕ} (w : Fin d → ℕ) : hodgePolygon w 0 = 0 := by
  change ∑ j ∈ (Finset.univ : Finset (Fin d)).filter (fun j ↦ j.1 < 0), w j = 0
  simp
/-- Explicit evaluation of `FontaineLaffaille.hodgePolygon` at `k = 0, 1, 2, 3` for rank `3`. -/
theorem hodgePolygon_rank3_values (w : Fin 3 → ℕ) :
    hodgePolygon w 0 = 0 ∧ hodgePolygon w 1 = w 0 ∧
      hodgePolygon w 2 = w 0 + w 1 ∧ hodgePolygon w 3 = w 0 + w 1 + w 2 := by
  have h0 : hodgePolygon w 0 = 0 := hodgePolygon_zero_eq w
  have h1 : hodgePolygon w 1 = w 0 := by rw [hodgePolygon_succ w (by decide), h0, zero_add]; rfl
  have h2 : hodgePolygon w 2 = w 0 + w 1 := by rw [hodgePolygon_succ w (by decide), h1]; rfl
  have h3 : hodgePolygon w 3 = w 0 + w 1 + w 2 := by rw [hodgePolygon_succ w (by decide), h2]; rfl
  exact ⟨h0, h1, h2, h3⟩
/-- **Crystalline Weight Shifting on `StronglyDivisibleLattice`**: shifts every Hodge–Tate weight
by `r : ℕ`, scaling the Frobenius matrix by `p^r` while preserving the unit matrix and strong
divisibility. -/
@[expose] def shiftStronglyDivisible {p : ℕ} [Fact p.Prime] {d : ℕ}
    (L : StronglyDivisibleLattice p d) (r : ℕ) : StronglyDivisibleLattice p d where
  weights i := L.weights i + r
  weights_mono _ _ hij := Nat.add_le_add_right (L.weights_mono hij) r
  unitMatrix := L.unitMatrix
  isUnit_det := L.isUnit_det
/-- Weights of `shiftStronglyDivisible L r` equal `L.weights i + r`. -/
@[simp] theorem shiftStronglyDivisible_weights {p : ℕ} [Fact p.Prime] {d : ℕ}
    (L : StronglyDivisibleLattice p d) (r : ℕ) (i : Fin d) :
    (shiftStronglyDivisible L r).weights i = L.weights i + r := rfl
/-- Under `shiftStronglyDivisible L r`, the Frobenius matrix scales by `(p : ℤ_[p]) ^ r`. -/
theorem shiftStronglyDivisible_frobMatrix {p : ℕ} [Fact p.Prime] {d : ℕ}
    (L : StronglyDivisibleLattice p d) (r : ℕ) :
    (shiftStronglyDivisible L r).frobMatrix = ((p : ℤ_[p]) ^ r) • L.frobMatrix := by
  refine Matrix.ext fun i j ↦ ?_
  change (L.unitMatrix * Matrix.diagonal (fun k ↦ (p : ℤ_[p]) ^ (L.weights k + r))) i j =
    ((p : ℤ_[p]) ^ r) * (L.unitMatrix * Matrix.diagonal (fun k ↦ (p : ℤ_[p]) ^ L.weights k)) i j
  simp only [Matrix.mul_diagonal, pow_add]; ring
/-- Under `shiftStronglyDivisible L r`, the `k`-th Hodge polygon vertex shifts by `k * r`. -/
theorem hodgePolygon_shiftNat {d : ℕ} (w : Fin d → ℕ) (r : ℕ) {k : ℕ} (hk : k ≤ d) :
    hodgePolygon (fun i ↦ w i + r) k = hodgePolygon w k + k * r := by
  induction k with
  | zero => simp [hodgePolygon_zero_eq]
  | succ m ih =>
    have hmd : m < d := by omega
    rw [hodgePolygon_succ _ hmd, hodgePolygon_succ _ hmd, ih (Nat.le_of_lt hmd)]; ring
/-- Under `shiftStronglyDivisible L r`, the `(d - k)`-th characteristic polynomial coefficient
scales by `p^{k r}`, and its `p`-adic valuation shifts by `+ k * r` whenever nonzero. -/
theorem shiftStronglyDivisible_charpoly_coeff_and_valuation {p : ℕ} [Fact p.Prime] {d : ℕ}
    (L : StronglyDivisibleLattice p d) (r : ℕ) {k : ℕ} (hk : k ≤ d) :
    (shiftStronglyDivisible L r).frobMatrix.charpoly.coeff (d - k) =
        (p : ℤ_[p]) ^ (k * r) * L.frobMatrix.charpoly.coeff (d - k) ∧
      (L.frobMatrix.charpoly.coeff (d - k) ≠ 0 →
        ((shiftStronglyDivisible L r).frobMatrix.charpoly.coeff (d - k)).valuation =
          (L.frobMatrix.charpoly.coeff (d - k)).valuation + k * r) := by
  have hcoeff : (shiftStronglyDivisible L r).frobMatrix.charpoly.coeff (d - k) =
      (p : ℤ_[p]) ^ (k * r) * L.frobMatrix.charpoly.coeff (d - k) := by
    have h1 := Matrix.charpoly_coeff_eq_sum_minors (shiftStronglyDivisible L r).frobMatrix k
      (by simpa using hk)
    have h2 := Matrix.charpoly_coeff_eq_sum_minors L.frobMatrix k (by simpa using hk)
    simp only [Fintype.card_fin] at h1 h2
    rw [h1, h2, shiftStronglyDivisible_frobMatrix]
    have hminor : ∀ s ∈ Finset.powersetCard k (Finset.univ : Finset (Fin d)),
        ((((p : ℤ_[p]) ^ r) • L.frobMatrix).submatrix
          (Subtype.val : s → Fin d) (Subtype.val : s → Fin d)).det =
        (p : ℤ_[p]) ^ (k * r) *
          (L.frobMatrix.submatrix (Subtype.val : s → Fin d) (Subtype.val : s → Fin d)).det := by
      intro s hs
      have hsc : s.card = k := (Finset.mem_powersetCard.mp hs).2
      have hsub : (((p : ℤ_[p]) ^ r) • L.frobMatrix).submatrix
            (Subtype.val : s → Fin d) (Subtype.val : s → Fin d) =
          ((p : ℤ_[p]) ^ r) •
            (L.frobMatrix.submatrix (Subtype.val : s → Fin d) (Subtype.val : s → Fin d)) := rfl
      rw [hsub, Matrix.det_smul, Fintype.card_coe, hsc, ← pow_mul, mul_comm r k]
    rw [Finset.sum_congr rfl hminor, ← Finset.mul_sum]; ring
  refine ⟨hcoeff, fun hne ↦ ?_⟩
  rw [hcoeff, PadicInt.valuation_p_pow_mul _ _ hne, add_comm]
private theorem padicInt_valuation_neg {p : ℕ} [Fact p.Prime] (x : ℤ_[p]) :
    (-x).valuation = x.valuation := by
  by_cases hx : x = 0
  · simp [hx]
  · have h1 := PadicInt.norm_eq_zpow_neg_valuation hx
    have h2 := PadicInt.norm_eq_zpow_neg_valuation (neg_ne_zero.mpr hx)
    rw [norm_neg] at h2
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
    have hinj := (zpow_right_strictMono₀ hp1).injective (h1.symm.trans h2)
    omega

/-- **Explicit Rank-`3` Cubic Characteristic Polynomial Identities**:
`coeff 2 = -trace M` and `coeff 0 = -det M` for any `3 × 3` matrix over a commutative ring. -/
theorem charpoly_coeff_two_and_zero_fin3 {R : Type*} [CommRing R] (M : Matrix (Fin 3) (Fin 3) R) :
    M.charpoly.coeff 2 = -M.trace ∧ M.charpoly.coeff 0 = -M.det := by
  have h1 := Matrix.charpoly_coeff_eq_sum_minors M 1 (by decide)
  have h3 := Matrix.charpoly_coeff_eq_sum_minors M 3 (by decide)
  simp only [Fintype.card_fin] at h1 h3
  refine ⟨?_, ?_⟩
  · rw [h1]
    have hpow : Finset.powersetCard 1 (Finset.univ : Finset (Fin 3)) =
        {{(0 : Fin 3)}, {(1 : Fin 3)}, {(2 : Fin 3)}} := by decide
    rw [hpow]
    simp only [pow_one,
      Finset.sum_insert (by decide : ({(0 : Fin 3)} : Finset (Fin 3)) ∉ ({{1}, {2}} : Finset _)),
      Finset.sum_insert (by decide : ({(1 : Fin 3)} : Finset (Fin 3)) ∉ ({{2}} : Finset _)),
      Finset.sum_singleton]
    have hdet1 : ∀ i : Fin 3,
        (M.submatrix (Subtype.val : ({i} : Finset (Fin 3)) → Fin 3)
          (Subtype.val : ({i} : Finset (Fin 3)) → Fin 3)).det = M i i := fun i ↦ by
      let e : ({i} : Finset (Fin 3)) ≃ Fin 1 :=
        ⟨fun _ ↦ 0, fun _ ↦ ⟨i, Finset.mem_singleton_self i⟩,
          fun ⟨_, hx⟩ ↦ Subtype.ext (Finset.mem_singleton.mp hx).symm,
          fun x ↦ (Fin.eq_zero x).symm⟩
      rw [← Matrix.det_reindex_self e, Matrix.det_fin_one]; rfl
    rw [hdet1 0, hdet1 1, hdet1 2, Matrix.trace, Fin.sum_univ_three]
    simp only [Matrix.diag_apply, neg_one_mul, neg_add_rev]
    ring
  · let u : Finset (Fin 3) := Finset.univ
    have hpow3 : Finset.powersetCard 3 (Finset.univ : Finset (Fin 3)) = {u} := by decide
    rw [h3, hpow3, Finset.sum_singleton]
    have hdet3 : (M.submatrix (Subtype.val : u → Fin 3)
        (Subtype.val : u → Fin 3)).det = M.det := by
      let e : u ≃ Fin 3 :=
        ⟨Subtype.val, fun i ↦ ⟨i, Finset.mem_univ i⟩, fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩
      rw [← Matrix.det_reindex_self e]; rfl
    rw [hdet3]; ring

/-- **Rank-`3` Crystalline Mazur Divisibility, Valuation Bounds, and Endpoint Equality**:
for any `L : StronglyDivisibleLattice p 3`, `p^{w_0} ∣ coeff 2`, `p^{w_0 + w_1} ∣ coeff 1`,
`w_0 ≤ v_p(coeff 2)` and `w_0 + w_1 ≤ v_p(coeff 1)` when nonzero, and
`v_p(coeff 0) = w_0 + w_1 + w_2` (`t_N = t_H`). -/
theorem rank3_crystalline_newton_hodge_bounds {p : ℕ} [Fact p.Prime]
    (L : StronglyDivisibleLattice p 3) :
    (p : ℤ_[p]) ^ (L.weights 0) ∣ L.frobMatrix.charpoly.coeff 2 ∧
      (L.frobMatrix.charpoly.coeff 2 ≠ 0 →
        L.weights 0 ≤ (L.frobMatrix.charpoly.coeff 2).valuation) ∧
      (p : ℤ_[p]) ^ (L.weights 0 + L.weights 1) ∣ L.frobMatrix.charpoly.coeff 1 ∧
      (L.frobMatrix.charpoly.coeff 1 ≠ 0 →
        L.weights 0 + L.weights 1 ≤ (L.frobMatrix.charpoly.coeff 1).valuation) ∧
      L.frobMatrix.charpoly.coeff 0 ≠ 0 ∧
      (L.frobMatrix.charpoly.coeff 0).valuation = L.weights 0 + L.weights 1 + L.weights 2 := by
  have hpv := hodgePolygon_rank3_values L.weights
  have hd1 := pow_hodgePolygon_dvd_charpoly_coeff L.weights_mono L.unitMatrix (k := 1) (by decide)
  have hd2 := pow_hodgePolygon_dvd_charpoly_coeff L.weights_mono L.unitMatrix (k := 2) (by decide)
  rw [hpv.2.1] at hd1; rw [hpv.2.2.1] at hd2
  have hdet_ne : L.frobMatrix.det ≠ 0 := by
    rw [det_frobMatrixOf L.weights L.unitMatrix]
    exact mul_ne_zero L.isUnit_det.ne_zero
      (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))
  have hc0 := (charpoly_coeff_two_and_zero_fin3 L.frobMatrix).2
  refine ⟨hd1, fun hne ↦ ?_, hd2, fun hne ↦ ?_, by rw [hc0]; exact neg_ne_zero.mpr hdet_ne, ?_⟩
  · have hv := hodgePolygon_le_valuation_charpoly_coeff L.weights_mono L.unitMatrix
      (k := 1) (by decide) hne
    rwa [hpv.2.1] at hv
  · have hv := hodgePolygon_le_valuation_charpoly_coeff L.weights_mono L.unitMatrix
      (k := 2) (by decide) hne
    rwa [hpv.2.2.1] at hv
  · rw [hc0, padicInt_valuation_neg, L.valuation_det_eq_hodgeNumber, hpv.2.2.2]

/-- **Explicit Rank-`3` Newton Chord Inequalities** via `hodgePolygon_le_newtonChord`. -/
theorem rank3_newton_chord_inequalities {p : ℕ} [Fact p.Prime]
    (L : StronglyDivisibleLattice p 3) :
    (L.frobMatrix.charpoly.coeff 2 ≠ 0 →
      2 * (L.weights 0 + L.weights 1) ≤
        (L.frobMatrix.charpoly.coeff 2).valuation + (L.weights 0 + L.weights 1 + L.weights 2)) ∧
      (L.frobMatrix.charpoly.coeff 1 ≠ 0 →
        2 * L.weights 0 ≤ (L.frobMatrix.charpoly.coeff 1).valuation) := by
  have hpv := hodgePolygon_rank3_values L.weights
  have hrb := rank3_crystalline_newton_hodge_bounds L
  refine ⟨fun hne2 ↦ ?_, fun hne1 ↦ ?_⟩
  · have hc := hodgePolygon_le_newtonChord L.weights_mono L.unitMatrix
      (j₁ := 1) (k := 2) (j₂ := 3) (by decide) (by decide) (by decide) hne2 hrb.2.2.2.2.1
    rw [hpv.2.2.1, hrb.2.2.2.2.2] at hc
    simpa only [show 3 - 1 = 2 by rfl, show 3 - 2 = 1 by rfl, show 2 - 1 = 1 by rfl, one_mul]
      using hc
  · have hmonic : L.frobMatrix.charpoly.coeff 3 = 1 := by
      have hm := Matrix.charpoly_monic L.frobMatrix
      have hdeg := Matrix.charpoly_natDegree_eq_dim L.frobMatrix
      simp only [Fintype.card_fin] at hdeg
      simpa only [Polynomial.Monic, Polynomial.leadingCoeff, hdeg] using hm
    have hc := hodgePolygon_le_newtonChord L.weights_mono L.unitMatrix
      (j₁ := 0) (k := 1) (j₂ := 2) (by decide) (by decide) (by decide)
      (by rw [hmonic]; exact one_ne_zero) hne1
    rw [hpv.2.1, hmonic, PadicInt.valuation_one] at hc
    simpa only [show 2 - 0 = 2 by rfl, show 2 - 1 = 1 by rfl, show 1 - 0 = 1 by rfl, one_mul,
      mul_zero, zero_add] using hc

/-- **Ordinarity Predicate for Rank-`3` Strongly Divisible Lattices**: the Frobenius Newton
polygon coincides with the Hodge polygon (`v_p(a_1) = w_0` and `v_p(a_2) = w_0 + w_1`). -/
@[expose] def IsOrdinaryLattice3 {p : ℕ} [Fact p.Prime] (L : StronglyDivisibleLattice p 3) :
    Prop :=
  L.frobMatrix.charpoly.coeff 2 ≠ 0 ∧ (L.frobMatrix.charpoly.coeff 2).valuation = L.weights 0 ∧
    L.frobMatrix.charpoly.coeff 1 ≠ 0 ∧
    (L.frobMatrix.charpoly.coeff 1).valuation = L.weights 0 + L.weights 1

/-- **Shift Invariance of Ordinarity**: `shiftStronglyDivisible L r` is ordinary iff `L` is. -/
theorem isOrdinaryLattice3_shiftStronglyDivisible_iff {p : ℕ} [Fact p.Prime]
    (L : StronglyDivisibleLattice p 3) (r : ℕ) :
    IsOrdinaryLattice3 (shiftStronglyDivisible L r) ↔ IsOrdinaryLattice3 L := by
  have h1 := shiftStronglyDivisible_charpoly_coeff_and_valuation L r (k := 1) (by decide)
  have h2 := shiftStronglyDivisible_charpoly_coeff_and_valuation L r (k := 2) (by decide)
  rw [show (3 - 1 : ℕ) = 2 from rfl] at h1
  rw [show (3 - 2 : ℕ) = 1 from rfl] at h2
  have hp_ne : ∀ m : ℕ, (p : ℤ_[p]) ^ m ≠ 0 := fun m ↦
    pow_ne_zero m (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have hne1 : (shiftStronglyDivisible L r).frobMatrix.charpoly.coeff 2 ≠ 0 ↔
      L.frobMatrix.charpoly.coeff 2 ≠ 0 := by
    rw [h1.1, mul_ne_zero_iff]; exact and_iff_right (hp_ne (1 * r))
  have hne2 : (shiftStronglyDivisible L r).frobMatrix.charpoly.coeff 1 ≠ 0 ↔
      L.frobMatrix.charpoly.coeff 1 ≠ 0 := by
    rw [h2.1, mul_ne_zero_iff]; exact and_iff_right (hp_ne (2 * r))
  simp only [IsOrdinaryLattice3, shiftStronglyDivisible_weights]
  constructor
  · rintro ⟨ha, hva, hb, hvb⟩
    have ha' := hne1.mp ha; have hb' := hne2.mp hb
    rw [h1.2 ha'] at hva; rw [h2.2 hb'] at hvb
    exact ⟨ha', by omega, hb', by omega⟩
  · rintro ⟨ha, hva, hb, hvb⟩
    refine ⟨hne1.mpr ha, ?_, hne2.mpr hb, ?_⟩
    · rw [h1.2 ha, hva]; ring
    · rw [h2.2 hb, hvb]; ring

/-- Conversion of a natural Hodge–Tate weight vector `w : Fin 3 → ℕ` to a rational Hodge slope
tuple `Fin 3 → ℚ` for `NewtonHodgePurity.MazurAdmissible`. -/
@[expose] def hodgeSlopeRat3 (w : Fin 3 → ℕ) : Fin 3 → ℚ := fun i ↦ (w i : ℚ)

/-- Exact identification between `FontaineLaffaille.hodgePolygon w k` and
`NewtonHodgePurity.prefixSlope k (hodgeSlopeRat3 w)`. -/
theorem prefixSlope_hodgeSlopeRat3 (w : Fin 3 → ℕ) (k : ℕ) :
    prefixSlope k (hodgeSlopeRat3 w) = (hodgePolygon w k : ℚ) := by
  simp only [prefixSlope_def, hodgePolygon, hodgeSlopeRat3, Nat.cast_sum]

/-- Uniform rational slope shifts preserve and reflect `MazurAdmissible` and `PolarizedSlope`. -/
theorem mazurAdmissible_and_polarized_shiftRat_iff {n : ℕ} (μ ν : Fin n → ℚ) (w r : ℚ) :
    (MazurAdmissible (fun i ↦ μ i + r) (fun i ↦ ν i + r) ↔ MazurAdmissible μ ν) ∧
      (PolarizedSlope (w + 2 * r) (fun i ↦ ν i + r) ↔ PolarizedSlope w ν) := by
  have hps : ∀ (f : Fin n → ℚ) (k : ℕ), k ≤ n →
      prefixSlope k (fun i ↦ f i + r) = prefixSlope k f + (k : ℚ) * r := fun f k hk ↦ by
    have hadd := prefixSlope_add k f (fun _ ↦ r)
    rwa [prefixSlope_const hk r] at hadd
  refine ⟨?_, ?_⟩
  · simp only [mazurAdmissible_def]
    refine ⟨fun ⟨hmon, hle, hend⟩ ↦ ⟨fun i j hij ↦ by linarith [hmon hij], fun k hk ↦ ?_, ?_⟩,
      fun ⟨hmon, hle, hend⟩ ↦ ⟨fun i j hij ↦ by linarith [hmon hij], fun k hk ↦ ?_, ?_⟩⟩
    · have h := hle k hk; rw [hps μ k hk, hps ν k hk] at h; linarith
    · rw [hps μ n le_rfl, hps ν n le_rfl] at hend; linarith
    · rw [hps μ k hk, hps ν k hk]; linarith [hle k hk]
    · rw [hps μ n le_rfl, hps ν n le_rfl, hend]
  · simp only [polarizedSlope_def]
    exact ⟨fun h i ↦ by linarith [h i], fun h i ↦ by linarith [h i]⟩

/-- **Complete Polarized Rank-`3` Newton–Hodge Slope Classification**:
for any polarized monotone Hodge slope tuple `μ = (c, b, a)` with `a + c = 2 b`, every polarized
Mazur-admissible Newton slope tuple `ν : Fin 3 → ℚ` pins the middle slope `ν 1 = b`, confines
`c ≤ ν 0 ≤ b ≤ ν 2 ≤ a`, satisfies `ν = μ ↔ ν 0 = c` (ordinary) and
`ν = basicSlope 3 (2 * b) ↔ ν 0 = b` (basic/supersingular), and lies below `basicSlope 3 (2*b)`. -/
theorem rank3_polarized_newton_hodge_classification {c b a : ℚ}
    (hpol : a + c = 2 * b) {ν : Fin 3 → ℚ}
    (hadm : MazurAdmissible ![c, b, a] ν) (hνpol : PolarizedSlope (2 * b) ν) :
    ν 1 = b ∧ (c ≤ ν 0 ∧ ν 0 ≤ b ∧ b ≤ ν 2 ∧ ν 2 ≤ a ∧ ν 0 + ν 2 = 2 * b) ∧
      (ν = ![c, b, a] ↔ ν 0 = c) ∧
      (ν = basicSlope 3 (2 * b) ↔ ν 0 = b) ∧
      MazurAdmissible ν (basicSlope 3 (2 * b)) := by
  have hmid : ν 1 = b := by have h1 := hνpol 1; change ν 1 + ν 1 = 2 * b at h1; linarith
  have h02 : ν 0 + ν 2 = 2 * b := hνpol 0
  have hbounds0 := mazurAdmissible_slope_bounds (n := 3) (by decide) hadm 0
  have hbounds2 := mazurAdmissible_slope_bounds (n := 3) (by decide) hadm 2
  have hmon01 : ν 0 ≤ ν 1 := hadm.1 (by decide : (0 : Fin 3) ≤ 1)
  have hmon12 : ν 1 ≤ ν 2 := hadm.1 (by decide : (1 : Fin 3) ≤ 2)
  have hμpol : PolarizedSlope (2 * b) ![c, b, a] := fun i ↦ by
    fin_cases i
    · change c + a = 2 * b; linarith
    · change b + b = 2 * b; linarith
    · change a + c = 2 * b; linarith
  have hord : ν = ![c, b, a] ↔ ν 0 = c := by
    refine ⟨fun h ↦ by rw [h]; rfl, fun h0 ↦ ?_⟩
    ext i; fin_cases i
    · exact h0
    · exact hmid
    · change ν 2 = a; linarith
  have hbasic : ν = basicSlope 3 (2 * b) ↔ ν 0 = b := by
    refine ⟨fun h ↦ by rw [h, basicSlope_apply]; ring, fun h0 ↦ ?_⟩
    ext i; fin_cases i
    · change ν 0 = basicSlope 3 (2 * b) 0; rw [basicSlope_apply]; linarith
    · change ν 1 = basicSlope 3 (2 * b) 1; rw [basicSlope_apply]; linarith
    · change ν 2 = basicSlope 3 (2 * b) 2; rw [basicSlope_apply]; linarith
  exact ⟨hmid, ⟨hbounds0.1, hmid ▸ hmon01, hmid ▸ hmon12, hbounds2.2, h02⟩, hord, hbasic,
    mazurAdmissible_to_basicSlope hμpol hadm⟩

end Rank3NewtonHodge

/-! ### Section 4: Inertial-Weight Compatibility for `3`-Dimensional Modules -/

section InertialWeightCompatibility

/-- Jordan–Hölder tame inertia partition type of a `3`-dimensional mod-`p` representation. -/
inductive InertialType3 : Type
  /-- Completely reducible tame inertia `ω₁^a ⊕ ω₁^b ⊕ ω₁^c`. -/
  | split111
  /-- Mixed tame inertia `Ind(ω₂^{i + p j}) ⊕ ω₁^k`. -/
  | mixed21
  /-- Irreducible tame inertia `Ind(ω₃^{i + p j + p² k})`. -/
  | irred3
  deriving DecidableEq, Repr

/-- Level-`1` fundamental tame inertia character exponent in `ZMod (p - 1)`. -/
@[expose] def level1Exp (p a : ℕ) : ZMod (p - 1) := (a : ZMod (p - 1))
/-- Level-`2` fundamental tame inertia character exponent `a + p b` in `ZMod (p² - 1)`. -/
@[expose] def level2Exp (p a b : ℕ) : ZMod (p ^ 2 - 1) := ((a + p * b : ℕ) : ZMod (p ^ 2 - 1))
/-- Level-`3` fundamental tame inertia character exponent `a + p b + p² c` in `ZMod (p³ - 1)`. -/
@[expose] def level3Exp (p a b c : ℕ) : ZMod (p ^ 3 - 1) :=
  ((a + p * b + p ^ 2 * c : ℕ) : ZMod (p ^ 3 - 1))

/-- Frobenius conjugation on `ω₂` multiplies exponents by `p` mod `p² - 1`, swapping `(a, b)`. -/
theorem p_mul_level2Exp {p : ℕ} (hp : 1 ≤ p) (a b : ℕ) :
    (p : ZMod (p ^ 2 - 1)) * level2Exp p a b = level2Exp p b a := by
  have hp2 : 1 ≤ p ^ 2 := by nlinarith
  have hnat : p * (a + p * b) = (b + p * a) + (p ^ 2 - 1) * b := by zify [hp2]; ring
  rw [level2Exp, level2Exp, ← Nat.cast_mul, hnat, Nat.cast_add, Nat.cast_mul,
    ZMod.natCast_self, zero_mul, add_zero]

/-- Frobenius conjugation on `ω₃` multiplies exponents by `p` mod `p³ - 1`, cycling `(a,b,c)`. -/
theorem p_mul_level3Exp {p : ℕ} (hp : 1 ≤ p) (a b c : ℕ) :
    (p : ZMod (p ^ 3 - 1)) * level3Exp p a b c = level3Exp p c a b := by
  have hp3 : 1 ≤ p ^ 3 := by nlinarith [sq_nonneg p]
  have hnat : p * (a + p * b + p ^ 2 * c) = (c + p * a + p ^ 2 * b) + (p ^ 3 - 1) * c := by
    zify [hp3]; ring
  rw [level3Exp, level3Exp, ← Nat.cast_mul, hnat, Nat.cast_add, Nat.cast_mul,
    ZMod.natCast_self, zero_mul, add_zero]

/-- Iterated Frobenius conjugation `p² * level3Exp p a b c = level3Exp p b c a`. -/
theorem p_sq_mul_level3Exp {p : ℕ} (hp : 1 ≤ p) (a b c : ℕ) :
    (p : ZMod (p ^ 3 - 1)) ^ 2 * level3Exp p a b c = level3Exp p b c a := by
  rw [sq, mul_assoc, p_mul_level3Exp hp a b c, p_mul_level3Exp hp c a b]

/-- **Determinant-Weight Congruences**: reducing `level2Exp` and `level3Exp` modulo `p - 1`
recovers the digit sums `a + b` and `a + b + c`. -/
theorem det_level2_level3_congr {p : ℕ} (hp : 1 ≤ p) (a b c : ℕ) :
    ((a + p * b : ℕ) : ZMod (p - 1)) = level1Exp p (a + b) ∧
      ((a + p * b + p ^ 2 * c : ℕ) : ZMod (p - 1)) = level1Exp p (a + b + c) := by
  have hp1 : (p : ZMod (p - 1)) = 1 := by
    have h := ZMod.natCast_self (p - 1)
    rw [Nat.cast_sub hp, Nat.cast_one, sub_eq_zero] at h
    exact h
  exact ⟨by simp [level1Exp, hp1], by simp [level1Exp, hp1]⟩

/-- **Tate Weight-Shift Formula on Tame Inertia Characters**: shifting digits by `r` adds `r`,
`r (p + 1)`, and `r (p² + p + 1)` at levels `1, 2, 3` (twisting by `ω₁^r`). -/
theorem tameInertia_shift_formulas (p a b c r : ℕ) :
    level1Exp p (a + r) = level1Exp p a + (r : ZMod (p - 1)) ∧
      level2Exp p (a + r) (b + r) = level2Exp p a b + ((r * (p + 1) : ℕ) : ZMod (p ^ 2 - 1)) ∧
      level3Exp p (a + r) (b + r) (c + r) =
        level3Exp p a b c + ((r * (p ^ 2 + p + 1) : ℕ) : ZMod (p ^ 3 - 1)) := by
  refine ⟨by simp [level1Exp], ?_, ?_⟩
  · simp only [level2Exp, ← Nat.cast_add]; congr 1; ring
  · simp only [level3Exp, ← Nat.cast_add]; congr 1; ring

/-- **Polarized Dual Sum Identities** for level-`2` and level-`3` tame inertia characters. -/
theorem tameInertia_polarDual_sums {p w a b c : ℕ} (ha : a ≤ w) (hb : b ≤ w) (hc : c ≤ w) :
    level2Exp p (w - a) (w - b) + level2Exp p a b = ((w * (p + 1) : ℕ) : ZMod (p ^ 2 - 1)) ∧
      level3Exp p (w - a) (w - b) (w - c) + level3Exp p a b c =
        ((w * (p ^ 2 + p + 1) : ℕ) : ZMod (p ^ 3 - 1)) := by
  refine ⟨?_, ?_⟩
  · simp only [level2Exp, ← Nat.cast_add]; congr 1; zify [ha, hb]; ring
  · simp only [level3Exp, ← Nat.cast_add]; congr 1; zify [ha, hb, hc]; ring

/-- **Level-`1` Fontaine–Laffaille Digit Recovery**: for `x, y ≤ p - 2` (`2 ≤ p`),
`level1Exp p x = level1Exp p y ↔ x = y`. -/
theorem level1Exp_eq_iff_of_flRange {p x y : ℕ} (hp : 2 ≤ p)
    (hx : x ≤ p - 2) (hy : y ≤ p - 2) : level1Exp p x = level1Exp p y ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have hmod := (ZMod.natCast_eq_natCast_iff' x y (p - 1)).mp h
  rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod

/-- **Level-`2` Carry-Free Digit Recovery**: for `x₀, x₁, y₀, y₁ ≤ p - 2` (`2 ≤ p`),
`level2Exp p x₀ x₁ = level2Exp p y₀ y₁ ↔ x₀ = y₀ ∧ x₁ = y₁`. -/
theorem level2Exp_eq_iff_of_flRange {p x₀ x₁ y₀ y₁ : ℕ} (hp : 2 ≤ p)
    (hx₀ : x₀ ≤ p - 2) (hx₁ : x₁ ≤ p - 2)
    (hy₀ : y₀ ≤ p - 2) (hy₁ : y₁ ≤ p - 2) :
    level2Exp p x₀ x₁ = level2Exp p y₀ y₁ ↔ x₀ = y₀ ∧ x₁ = y₁ := by
  refine ⟨fun h ↦ ?_, fun ⟨h0, h1⟩ ↦ by rw [h0, h1]⟩
  have hmod := (ZMod.natCast_eq_natCast_iff' (x₀ + p * x₁) (y₀ + p * y₁) (p ^ 2 - 1)).mp h
  have hlt_x : x₀ + p * x₁ < p ^ 2 - 1 := by
    have h1 : x₀ + p * x₁ ≤ (p - 2) + p * (p - 2) :=
      Nat.add_le_add hx₀ (Nat.mul_le_mul_left p hx₁)
    zify [hp, show 1 ≤ p ^ 2 by nlinarith] at h1 ⊢; nlinarith
  have hlt_y : y₀ + p * y₁ < p ^ 2 - 1 := by
    have h1 : y₀ + p * y₁ ≤ (p - 2) + p * (p - 2) :=
      Nat.add_le_add hy₀ (Nat.mul_le_mul_left p hy₁)
    zify [hp, show 1 ≤ p ^ 2 by nlinarith] at h1 ⊢; nlinarith
  rw [Nat.mod_eq_of_lt hlt_x, Nat.mod_eq_of_lt hlt_y] at hmod
  have hx0p : x₀ < p := by omega
  have hy0p : y₀ < p := by omega
  have h1 : x₁ = y₁ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
  exact ⟨by nlinarith, h1⟩

/-- **Level-`2` Frobenius-Orbit Recovery & Irreducibility** in `[0, p - 2]`. -/
theorem level2Exp_frobOrbit_and_irred {p x₀ x₁ y₀ y₁ : ℕ} (hp : 2 ≤ p)
    (hx₀ : x₀ ≤ p - 2) (hx₁ : x₁ ≤ p - 2)
    (hy₀ : y₀ ≤ p - 2) (hy₁ : y₁ ≤ p - 2) :
    ((level2Exp p x₀ x₁ = level2Exp p y₀ y₁ ∨
        level2Exp p x₀ x₁ = (p : ZMod (p ^ 2 - 1)) * level2Exp p y₀ y₁) ↔
      (x₀ = y₀ ∧ x₁ = y₁) ∨ (x₀ = y₁ ∧ x₁ = y₀)) ∧
    (x₀ ≠ x₁ → (p : ZMod (p ^ 2 - 1)) * level2Exp p x₀ x₁ ≠ level2Exp p x₀ x₁) := by
  have hp1 : 1 ≤ p := by omega
  rw [p_mul_level2Exp hp1 y₀ y₁, p_mul_level2Exp hp1 x₀ x₁]
  refine ⟨?_, fun hne hEq ↦
    hne ((level2Exp_eq_iff_of_flRange hp hx₁ hx₀ hx₀ hx₁).mp hEq).2⟩
  rw [level2Exp_eq_iff_of_flRange hp hx₀ hx₁ hy₀ hy₁,
    level2Exp_eq_iff_of_flRange hp hx₀ hx₁ hy₁ hy₀]

/-- **Level-`3` Carry-Free Digit Recovery**: for `x₀, x₁, x₂, y₀, y₁, y₂ ≤ p - 2` (`2 ≤ p`),
`level3Exp p x₀ x₁ x₂ = level3Exp p y₀ y₁ y₂ ↔ x₀ = y₀ ∧ x₁ = y₁ ∧ x₂ = y₂`. -/
theorem level3Exp_eq_iff_of_flRange {p x₀ x₁ x₂ y₀ y₁ y₂ : ℕ} (hp : 2 ≤ p)
    (hx₀ : x₀ ≤ p - 2) (hx₁ : x₁ ≤ p - 2) (hx₂ : x₂ ≤ p - 2)
    (hy₀ : y₀ ≤ p - 2) (hy₁ : y₁ ≤ p - 2) (hy₂ : y₂ ≤ p - 2) :
    level3Exp p x₀ x₁ x₂ = level3Exp p y₀ y₁ y₂ ↔ x₀ = y₀ ∧ x₁ = y₁ ∧ x₂ = y₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨h0, h1, h2⟩ ↦ by rw [h0, h1, h2]⟩
  have hmod := (ZMod.natCast_eq_natCast_iff' (x₀ + p * x₁ + p ^ 2 * x₂)
    (y₀ + p * y₁ + p ^ 2 * y₂) (p ^ 3 - 1)).mp h
  have hlt_x : x₀ + p * x₁ + p ^ 2 * x₂ < p ^ 3 - 1 := by
    have h1 : x₀ + p * x₁ + p ^ 2 * x₂ ≤ (p - 2) + p * (p - 2) + p ^ 2 * (p - 2) :=
      Nat.add_le_add (Nat.add_le_add hx₀ (Nat.mul_le_mul_left p hx₁))
        (Nat.mul_le_mul_left (p ^ 2) hx₂)
    zify [hp, show 1 ≤ p ^ 3 by nlinarith [sq_nonneg p]] at h1 ⊢
    nlinarith [sq_nonneg ((p : ℤ) - 2)]
  have hlt_y : y₀ + p * y₁ + p ^ 2 * y₂ < p ^ 3 - 1 := by
    have h1 : y₀ + p * y₁ + p ^ 2 * y₂ ≤ (p - 2) + p * (p - 2) + p ^ 2 * (p - 2) :=
      Nat.add_le_add (Nat.add_le_add hy₀ (Nat.mul_le_mul_left p hy₁))
        (Nat.mul_le_mul_left (p ^ 2) hy₂)
    zify [hp, show 1 ≤ p ^ 3 by nlinarith [sq_nonneg p]] at h1 ⊢
    nlinarith [sq_nonneg ((p : ℤ) - 2)]
  rw [Nat.mod_eq_of_lt hlt_x, Nat.mod_eq_of_lt hlt_y] at hmod
  have hx0p : x₀ < p := by omega
  have hx1p : x₁ < p := by omega
  have hy0p : y₀ < p := by omega
  have hy1p : y₁ < p := by omega
  have hlow_x : x₀ + p * x₁ < p ^ 2 := by nlinarith
  have hlow_y : y₀ + p * y₁ < p ^ 2 := by nlinarith
  have h2 : x₂ = y₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
  have hlow_eq : x₀ + p * x₁ = y₀ + p * y₁ := by rw [h2] at hmod; omega
  have h1 : x₁ = y₁ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
  exact ⟨by nlinarith, h1, h2⟩

/-- **Level-`3` Frobenius-Orbit Recovery & Irreducibility**: for digits in `[0, p - 2]`,
membership in `{e, p e, p² e}` recovers `(x₀, x₁, x₂)` up to cyclic permutation, and `x₀ ≠ x₁`
forces a genuine orbit of size `3` (`p e ≠ e` and `p² e ≠ e`). -/
theorem level3Exp_frobOrbit_and_irred {p x₀ x₁ x₂ y₀ y₁ y₂ : ℕ} (hp : 2 ≤ p)
    (hx₀ : x₀ ≤ p - 2) (hx₁ : x₁ ≤ p - 2) (hx₂ : x₂ ≤ p - 2)
    (hy₀ : y₀ ≤ p - 2) (hy₁ : y₁ ≤ p - 2) (hy₂ : y₂ ≤ p - 2) :
    ((level3Exp p x₀ x₁ x₂ = level3Exp p y₀ y₁ y₂ ∨
        level3Exp p x₀ x₁ x₂ = (p : ZMod (p ^ 3 - 1)) * level3Exp p y₀ y₁ y₂ ∨
        level3Exp p x₀ x₁ x₂ = (p : ZMod (p ^ 3 - 1)) ^ 2 * level3Exp p y₀ y₁ y₂) ↔
      (x₀ = y₀ ∧ x₁ = y₁ ∧ x₂ = y₂) ∨
      (x₀ = y₂ ∧ x₁ = y₀ ∧ x₂ = y₁) ∨
      (x₀ = y₁ ∧ x₁ = y₂ ∧ x₂ = y₀)) ∧
    (x₀ ≠ x₁ →
      (p : ZMod (p ^ 3 - 1)) * level3Exp p x₀ x₁ x₂ ≠ level3Exp p x₀ x₁ x₂ ∧
      (p : ZMod (p ^ 3 - 1)) ^ 2 * level3Exp p x₀ x₁ x₂ ≠ level3Exp p x₀ x₁ x₂) := by
  have hp1 : 1 ≤ p := by omega
  rw [p_mul_level3Exp hp1 y₀ y₁ y₂, p_sq_mul_level3Exp hp1 y₀ y₁ y₂,
    p_mul_level3Exp hp1 x₀ x₁ x₂, p_sq_mul_level3Exp hp1 x₀ x₁ x₂]
  refine ⟨?_, fun hne ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · rw [level3Exp_eq_iff_of_flRange hp hx₀ hx₁ hx₂ hy₀ hy₁ hy₂,
      level3Exp_eq_iff_of_flRange hp hx₀ hx₁ hx₂ hy₂ hy₀ hy₁,
      level3Exp_eq_iff_of_flRange hp hx₀ hx₁ hx₂ hy₁ hy₂ hy₀]
  · exact hne ((level3Exp_eq_iff_of_flRange hp hx₂ hx₀ hx₁ hx₀ hx₁ hx₂).mp h).2.1
  · exact hne ((level3Exp_eq_iff_of_flRange hp hx₁ hx₂ hx₀ hx₀ hx₁ hx₂).mp h).1.symm

/-- **Conjugate-Self-Dual `(1, 1, 1)` Inertial Rigidity**:
if `{ω₁^a, ω₁^b, ω₁^c}` (`c < b < a ≤ p - 2`, `5 ≤ p`) is self-dual under `x ↦ w - x (mod p-1)`
with `a ≤ w` and `w - c ≤ p - 2`, then `a + c = w`, `2 * b = w`, and `a - b = b - c`. -/
theorem csd_split111_inertial_rigidity {p a b c w : ℕ} (hp : 5 ≤ p)
    (hcb : c < b) (hba : b < a) (ha : a ≤ p - 2) (haw : a ≤ w) (hwc : w - c ≤ p - 2)
    (hsd : ∀ x : ℕ, (x = a ∨ x = b ∨ x = c) →
      level1Exp p (w - x) = level1Exp p a ∨
      level1Exp p (w - x) = level1Exp p b ∨
      level1Exp p (w - x) = level1Exp p c) :
    a + c = w ∧ 2 * b = w ∧ a - b = b - c := by
  have hp2 : 2 ≤ p := by omega
  have hb : b ≤ p - 2 := by omega
  have hc : c ≤ p - 2 := by omega
  have recov : ∀ x : ℕ, w - x ≤ p - 2 →
      (level1Exp p (w - x) = level1Exp p a ∨
        level1Exp p (w - x) = level1Exp p b ∨
        level1Exp p (w - x) = level1Exp p c) →
      w - x = a ∨ w - x = b ∨ w - x = c := fun x hwx h ↦ by
    rcases h with h1 | h2 | h3
    · exact Or.inl ((level1Exp_eq_iff_of_flRange hp2 hwx ha).mp h1)
    · exact Or.inr (Or.inl ((level1Exp_eq_iff_of_flRange hp2 hwx hb).mp h2))
    · exact Or.inr (Or.inr ((level1Exp_eq_iff_of_flRange hp2 hwx hc).mp h3))
  have ra := recov a (by omega) (hsd a (Or.inl rfl))
  have rb := recov b (by omega) (hsd b (Or.inr (Or.inl rfl)))
  have rc := recov c hwc (hsd c (Or.inr (Or.inr rfl)))
  exact ⟨by omega, by omega, by omega⟩

private theorem perm_fin3_ne_of_strict {a b c i j k : ℕ} (hcb : c < b) (hba : b < a)
    {σ : Equiv.Perm (Fin 3)} (hσ : ![i, j, k] = ![a, b, c] ∘ σ) :
    i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  have hinj_abc : Function.Injective ![a, b, c] := fun u v huv ↦ by
    fin_cases u <;> fin_cases v <;> simp at huv <;> first | rfl | omega
  have hinj : Function.Injective ![i, j, k] := hσ ▸ hinj_abc.comp σ.injective
  exact ⟨fun h ↦ (by decide : (0 : Fin 3) ≠ 1) (hinj h),
    fun h ↦ (by decide : (0 : Fin 3) ≠ 2) (hinj h),
    fun h ↦ (by decide : (1 : Fin 3) ≠ 2) (hinj h)⟩

/-- **Conjugate-Self-Dual `(2, 1)` Inertial Outer-Pairing Theorem**:
for regular Fontaine–Laffaille weights `c < b < a ≤ p - 2` (`5 ≤ p`), if a `(2, 1)` tame inertia
representation `Ind(ω₂^{i + p j}) ⊕ ω₁^k` with `{i, j, k} = {a, b, c}` is self-dual of weight `w`
(`a ≤ w`, `w - c ≤ p - 2`), then `k = b`, `2 * b = a + c = w`, and `{i, j} = {a, c}` (the
`2`-dimensional supersingular block pairs the outer weights while `ω₁^b` splits off). -/
theorem csd_mixed21_outer_pairing {p a b c i j k w : ℕ} (hp : 5 ≤ p)
    (hcb : c < b) (hba : b < a) (ha : a ≤ p - 2) (haw : a ≤ w) (hwc : w - c ≤ p - 2)
    (hperm : ∃ σ : Equiv.Perm (Fin 3), ![i, j, k] = ![a, b, c] ∘ σ)
    (hk_sd : level1Exp p (w - k) = level1Exp p k)
    (hij_sd : level2Exp p (w - i) (w - j) = level2Exp p i j ∨
      level2Exp p (w - i) (w - j) = (p : ZMod (p ^ 2 - 1)) * level2Exp p i j) :
    k = b ∧ ((i = a ∧ j = c) ∨ (i = c ∧ j = a)) ∧ a + c = w ∧ 2 * b = w := by
  have hp2 : 2 ≤ p := by omega
  rcases hperm with ⟨σ, hσ⟩
  obtain ⟨hne_ij, hne_ik, hne_jk⟩ := perm_fin3_ne_of_strict hcb hba hσ
  have hmem : ∀ x : Fin 3, ![i, j, k] x = a ∨ ![i, j, k] x = b ∨ ![i, j, k] x = c := fun x ↦ by
    rw [hσ, Function.comp_apply]
    match σ x with
    | 0 => exact Or.inl rfl
    | 1 => exact Or.inr (Or.inl rfl)
    | 2 => exact Or.inr (Or.inr rfl)
  have hi_mem : i = a ∨ i = b ∨ i = c := hmem 0
  have hj_mem : j = a ∨ j = b ∨ j = c := hmem 1
  have hk_mem : k = a ∨ k = b ∨ k = c := hmem 2
  have hk_eq : w - k = k := (level1Exp_eq_iff_of_flRange hp2 (by omega) (by omega)).mp hk_sd
  have hij_eq := (level2Exp_frobOrbit_and_irred hp2 (by omega) (by omega)
    (by omega) (by omega)).1.mp hij_sd
  have hij_sum : i + j = w := by
    rcases hij_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exfalso; exact hne_ij (by omega)
    · omega
  have hkb : k = b := by
    rcases hk_mem with rfl | rfl | rfl
    · exfalso; rcases hi_mem with rfl | rfl | rfl <;> rcases hj_mem with rfl | rfl | rfl <;> omega
    · rfl
    · exfalso; rcases hi_mem with rfl | rfl | rfl <;> rcases hj_mem with rfl | rfl | rfl <;> omega
  subst hkb
  have hij_ac : (i = a ∧ j = c) ∨ (i = c ∧ j = a) := by
    rcases hi_mem with rfl | rfl | rfl <;> rcases hj_mem with rfl | rfl | rfl <;>
      first | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩ | omega
  refine ⟨rfl, hij_ac, ?_, by omega⟩
  rcases hij_ac with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

/-- **Odd-Order `C₃`-Obstruction to Single-Place Self-Dual `irred3` Inertial Type**:
for any non-constant triple `¬ (x₀ = x₁ ∧ x₁ = x₂)` with Fontaine–Laffaille digits in `[0, p - 2]`
(`2 ≤ p`) and `w - x_i ∈ [0, p - 2]`, `level3Exp p (w - x₀) (w - x₁) (w - x₂)` never lies in the
`C₃`-Frobenius orbit of `level3Exp p x₀ x₁ x₂`. -/
theorem irred3_not_singlePlace_selfDual_of_nonconst {p x₀ x₁ x₂ w : ℕ} (hp : 2 ≤ p)
    (hnc : ¬ (x₀ = x₁ ∧ x₁ = x₂))
    (hx₀ : x₀ ≤ p - 2) (hx₁ : x₁ ≤ p - 2) (hx₂ : x₂ ≤ p - 2)
    (hw₀ : x₀ ≤ w) (hw₁ : x₁ ≤ w) (hw₂ : x₂ ≤ w)
    (hwy₀ : w - x₀ ≤ p - 2) (hwy₁ : w - x₁ ≤ p - 2) (hwy₂ : w - x₂ ≤ p - 2) :
    level3Exp p (w - x₀) (w - x₁) (w - x₂) ≠ level3Exp p x₀ x₁ x₂ ∧
      level3Exp p (w - x₀) (w - x₁) (w - x₂) ≠
        (p : ZMod (p ^ 3 - 1)) * level3Exp p x₀ x₁ x₂ ∧
      level3Exp p (w - x₀) (w - x₁) (w - x₂) ≠
        (p : ZMod (p ^ 3 - 1)) ^ 2 * level3Exp p x₀ x₁ x₂ := by
  have horb := (level3Exp_frobOrbit_and_irred hp hwy₀ hwy₁ hwy₂ hx₀ hx₁ hx₂).1
  have hnot : ¬ (level3Exp p (w - x₀) (w - x₁) (w - x₂) = level3Exp p x₀ x₁ x₂ ∨
      level3Exp p (w - x₀) (w - x₁) (w - x₂) =
        (p : ZMod (p ^ 3 - 1)) * level3Exp p x₀ x₁ x₂ ∨
      level3Exp p (w - x₀) (w - x₁) (w - x₂) =
        (p : ZMod (p ^ 3 - 1)) ^ 2 * level3Exp p x₀ x₁ x₂) := by
    intro h
    rcases horb.mp h with ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ <;>
      exact hnc ⟨by omega, by omega⟩
  exact ⟨fun h ↦ hnot (Or.inl h), fun h ↦ hnot (Or.inr (Or.inl h)),
    fun h ↦ hnot (Or.inr (Or.inr h))⟩

/-- **Split-Place Conjugate-Self-Dual Compatibility for `irred3`**: across a split pair `(v, v̄)`
above `p`, `(w - x₀, w - x₁, w - x₂)` remains pairwise distinct, has irreducible `C₃`-orbit,
complements `level3Exp` to `w (p² + p + 1)`, and satisfies `det_v + det_{v̄} = 3 w (mod p - 1)`. -/
theorem irred3_split_conjDual_compatible {p x₀ x₁ x₂ w : ℕ} (hp : 2 ≤ p)
    (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂) (h12 : x₁ ≠ x₂)
    (hw₀ : x₀ ≤ w) (hw₁ : x₁ ≤ w) (hw₂ : x₂ ≤ w)
    (hwy₀ : w - x₀ ≤ p - 2) (hwy₁ : w - x₁ ≤ p - 2) (hwy₂ : w - x₂ ≤ p - 2) :
    (w - x₀ ≠ w - x₁ ∧ w - x₀ ≠ w - x₂ ∧ w - x₁ ≠ w - x₂) ∧
      (p : ZMod (p ^ 3 - 1)) * level3Exp p (w - x₀) (w - x₁) (w - x₂) ≠
        level3Exp p (w - x₀) (w - x₁) (w - x₂) ∧
      level3Exp p (w - x₀) (w - x₁) (w - x₂) + level3Exp p x₀ x₁ x₂ =
        ((w * (p ^ 2 + p + 1) : ℕ) : ZMod (p ^ 3 - 1)) ∧
      level1Exp p ((w - x₀) + (w - x₁) + (w - x₂)) + level1Exp p (x₀ + x₁ + x₂) =
        level1Exp p (3 * w) := by
  have hne01 : w - x₀ ≠ w - x₁ := by omega
  have hirr := (level3Exp_frobOrbit_and_irred hp hwy₀ hwy₁ hwy₂ hwy₀ hwy₁ hwy₂).2 hne01
  have hsum := (tameInertia_polarDual_sums (p := p) hw₀ hw₁ hw₂).2
  refine ⟨⟨hne01, by omega, by omega⟩, hirr.1, hsum, ?_⟩
  simp only [level1Exp, ← Nat.cast_add]; congr 1; omega

end InertialWeightCompatibility

/-! ### Section 5: Closed Ground Realizations & Sharpness Counterexamples -/

section RealizationsAndSharpness

/-- **Ground Realization 1 (`p = 5`, trivial algebraic weight `(0, 0, 0)`)**:
Hodge–Tate weights `(2, 1, 0)` lie in the minimal regular window `[0, 3]` with `weylDim3 = 1`,
ordinary strongly divisible `ℤ_[5]`-lattice (`t_N = t_H = 3`), basic Newton polygon
`MazurAdmissible`, and self-dual `(2, 1)` inertial complementarity at `w = 2`. -/
theorem ground_p5_minimal_regular_u3_realization :
    have h5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    let col : ℕ → ℕ := fun _ ↦ 0
    let wt := algWeightOfYoung3 col 0
    let ht := hodgeTateShift3 wt
    let L5 : StronglyDivisibleLattice 5 3 :=
      ⟨![0, 1, 2], fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all, 1, by simp⟩
    IsRegularFLWindow3 5 ht ∧ weylDim3 wt = 1 ∧ IsFontaineLaffailleRegular 5 0 1 2 ∧
      L5.frobMatrix.charpoly.coeff 0 ≠ 0 ∧ (L5.frobMatrix.charpoly.coeff 0).valuation = 3 ∧
      MazurAdmissible ![0, 1, 2] (basicSlope 3 2) ∧
      level2Exp 5 0 2 + level2Exp 5 2 0 = ((2 * (5 + 1) : ℕ) : ZMod (5 ^ 2 - 1)) := by
  intro h5 col wt ht L5
  have hht : ht = ![2, 1, 0] := by
    have hc := hodgeTateShift3_algWeightOfYoung3_coords col 0
    ext i; fin_cases i
    · simpa [ht, wt, col] using hc.1
    · simpa [ht, wt, col] using hc.2.1
    · simpa [ht, wt, col] using hc.2.2
  have hfl : IsRegularFLDesc3 5 ht :=
    (isRegularFLDesc3_algWeightOfYoung3_iff 5 col 0).mpr ⟨by omega, by simp [col]⟩
  have hrb := rank3_crystalline_newton_hodge_bounds L5
  have hbas : MazurAdmissible ![0, 1, 2] (basicSlope 3 2) :=
    mazurAdmissible_basicSlope (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all)
      (fun i ↦ by fin_cases i <;> norm_num)
  refine ⟨⟨hfl, by rw [hht]; decide, by rw [hht]; decide⟩, ?_,
    ⟨by omega, by omega, by omega, by omega⟩, hrb.2.2.2.2.1, hrb.2.2.2.2.2, hbas, ?_⟩
  · rw [(weylDim3_algWeightOfYoung3_and_shift col 0 0).1]; simp [col]
  · simpa using (tameInertia_polarDual_sums (p := 5) (w := 2) (a := 2) (b := 0) (c := 0)
      (by omega) (by omega) (by omega)).1

/-- **Ground Realization 2 (`p = 7`, strictly regular CAP-excluding weight `(3, 2, 1)` and
non-diagonal polarized supersingular strongly divisible `ℤ_[7]`-lattice)**:
verifies `weylDim3 = 8`, excludes all CAP packets, shifts `(5, 3, 1)` into `[0, 5]` with
`dim(adQuot) = 3` and `hodgeNumber` shifting `9 ↦ 6`, and constructs a non-diagonal polarized
supersingular `StronglyDivisibleLattice 7 3` (`U = antiDiagJ3 ℤ_[7]`) with Frobenius valuations
`v_7(a_1) = 2 > 0`, `v_7(a_2) = 4 > 2`, and `v_7(a_3) = 6`. -/
theorem ground_p7_strictlyRegular_supersingular_u3_realization :
    have h7 : Fact (Nat.Prime 7) := ⟨by norm_num⟩
    let col : ℕ → ℕ := fun h ↦ if h = 1 ∨ h = 2 then 1 else 0
    let wt := algWeightOfYoung3 col 1
    let ht := hodgeTateShift3 wt
    let M7 := mkMatrixFilteredPhiMod (ZMod 7) 7 ![1, 3, 5] (1 : Matrix (Fin 3) (Fin 3) (ZMod 7))
      (by simp)
    let Lss : StronglyDivisibleLattice 7 3 :=
      ⟨![0, 2, 4], fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all,
        antiDiagJ3 ℤ_[7], by rw [det_antiDiagJ3]; exact isUnit_one.neg⟩
    IsStrictlyRegularWeight3 wt ∧ weylDim3 wt = 8 ∧
      ¬ IsWeightCompatiblePacket wt .endoscopicCAP ∧ ¬ IsWeightCompatiblePacket wt .trivialCAP ∧
      IsRegularFLWindow3 7 (htNormalize3 ht) ∧ (M7.twist (-1)).InFontaineLaffailleRange 7 ∧
      Module.finrank (ZMod 7) (adQuot (M7.twist (-1)).toDecreasingFiltration) = 3 ∧
      (M7.twist (-1)).hodgeNumber 0 4 = 6 ∧
      (Lss.frobMatrix.charpoly.coeff 2).valuation = 2 ∧
      (Lss.frobMatrix.charpoly.coeff 1).valuation = 4 ∧
      (Lss.frobMatrix.charpoly.coeff 0).valuation = 6 ∧ ¬ IsOrdinaryLattice3 Lss := by
  intro h7 col wt ht M7 Lss
  have hc := algWeightOfYoung3_coords col 1
  have hwt0 : wt 0 = 3 := by simpa [wt, col] using hc.1
  have hwt1 : wt 1 = 2 := by simpa [wt, col] using hc.2.1
  have hwt2 : wt 2 = 1 := by simpa [wt, col] using hc.2.2
  have hsreg : IsStrictlyRegularWeight3 wt := ⟨by omega, by omega⟩
  have hcap := strictlyRegular_excludes_all_CAP_packets hsreg
  have hfl : IsRegularFLDesc3 7 ht :=
    (isRegularFLDesc3_algWeightOfYoung3_iff 7 col 1).mpr ⟨by omega, by simp [col]⟩
  have hM7_b : M7.HasWeightBounds 1 5 :=
    coordWeightFiltration_hasWeightBounds (ZMod 7) ![1, 3, 5] (by omega)
      (fun j ↦ by fin_cases j <;> decide)
  have hM7_reg : M7.IsRegular :=
    coordWeightFiltration_isRegular_of_injective (ZMod 7)
      (fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all)
  have hM7_dim : Module.finrank (ZMod 7) (Fin 3 → ZMod 7) = 3 := by simp
  have hM7_hnum : M7.hodgeNumber 1 5 = 9 := by
    rw [show M7.hodgeNumber 1 5 = _ from
      coordWeightFiltration_hodgeNumber (ZMod 7) ![1, 3, 5] (fun j ↦ by fin_cases j <;> decide)]
    decide
  have hM7_tw_hnum : (M7.twist (-1)).hodgeNumber 0 4 = 6 := by
    have h := twist_neg_hodgeNumber_dim3 M7 hM7_dim hM7_b
    rw [hM7_hnum] at h; simpa using h
  have hM7_tan := (finrank_crystalline_tangent_twist_invariant M7 (-1)).2.2.2 hM7_reg hM7_dim
  have hrb := rank3_crystalline_newton_hodge_bounds Lss
  have hLss_entry : ∀ i j : Fin 3, Lss.frobMatrix i j =
      (if j = Fin.rev i then (1 : ℤ_[7]) else 0) *
        ((7 : ℕ) : ℤ_[7]) ^ (![0, 2, 4] : Fin 3 → ℕ) j := by
    intro i j
    change (Matrix.of (fun a b : Fin 3 ↦ if b = Fin.rev a then (1 : ℤ_[7]) else 0) *
      Matrix.diagonal (fun k : Fin 3 ↦ ((7 : ℕ) : ℤ_[7]) ^ (![0, 2, 4] : Fin 3 → ℕ) k)) i j = _
    rw [Matrix.mul_diagonal]; rfl
  have hc2 : Lss.frobMatrix.charpoly.coeff 2 = -(((7 : ℕ) : ℤ_[7]) ^ 2) := by
    rw [(charpoly_coeff_two_and_zero_fin3 Lss.frobMatrix).1, Matrix.trace, Fin.sum_univ_three]
    simp only [Matrix.diag_apply, hLss_entry]; simp
  have hv2 : (Lss.frobMatrix.charpoly.coeff 2).valuation = 2 := by
    rw [hc2, padicInt_valuation_neg, ← mul_one (((7 : ℕ) : ℤ_[7]) ^ 2),
      PadicInt.valuation_p_pow_mul _ _ one_ne_zero, PadicInt.valuation_one, add_zero]
  have hc1 : Lss.frobMatrix.charpoly.coeff 1 = -(((7 : ℕ) : ℤ_[7]) ^ 4) := by
    have h := Matrix.charpoly_coeff_eq_sum_minors Lss.frobMatrix 2 (by decide)
    simp only [Fintype.card_fin] at h
    rw [h]
    have hpow : Finset.powersetCard 2 (Finset.univ : Finset (Fin 3)) =
        {{(0 : Fin 3), 1}, {(0 : Fin 3), 2}, {(1 : Fin 3), 2}} := by decide
    rw [hpow]
    have h01_n : ({(0 : Fin 3), 1} : Finset (Fin 3)) ∉ ({{0, 2}, {1, 2}} : Finset _) := by decide
    have h02_n : ({(0 : Fin 3), 2} : Finset (Fin 3)) ∉ ({{1, 2}} : Finset _) := by decide
    simp only [Finset.sum_insert h01_n, Finset.sum_insert h02_n, Finset.sum_singleton]
    have hdet2 : ∀ (i j : Fin 3) (hij : i ≠ j),
        (Lss.frobMatrix.submatrix (Subtype.val : ({i, j} : Finset (Fin 3)) → Fin 3)
          (Subtype.val : ({i, j} : Finset (Fin 3)) → Fin 3)).det =
        Lss.frobMatrix i i * Lss.frobMatrix j j -
          Lss.frobMatrix i j * Lss.frobMatrix j i := fun i j hij ↦ by
      let e : ({i, j} : Finset (Fin 3)) ≃ Fin 2 :=
        ⟨fun x ↦ if x.1 = i then 0 else 1, fun k ↦ if k = 0 then ⟨i, by simp⟩ else ⟨j, by simp⟩,
          fun ⟨x, hx⟩ ↦ by
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · simp
            · have hxj : x = j := Finset.mem_singleton.mp hx'; subst hxj; simp [hij.symm],
          fun k ↦ by fin_cases k <;> simp [hij.symm]⟩
      rw [← Matrix.det_reindex_self e, Matrix.det_fin_two]; simp [e]
    rw [hdet2 0 1 (by decide), hdet2 0 2 (by decide), hdet2 1 2 (by decide)]
    simp only [hLss_entry]; simp
  have hv1 : (Lss.frobMatrix.charpoly.coeff 1).valuation = 4 := by
    rw [hc1, padicInt_valuation_neg, ← mul_one (((7 : ℕ) : ℤ_[7]) ^ 4),
      PadicInt.valuation_p_pow_mul _ _ one_ne_zero, PadicInt.valuation_one, add_zero]
  have hnot_ord : ¬ IsOrdinaryLattice3 Lss := fun hord ↦ by
    have h := hord.2.1; rw [hv2] at h; exact (by decide : (2 : ℕ) ≠ 0) h
  refine ⟨hsreg, ?_, hcap.2.1, hcap.2.2.1, (htNormalize3_flWindow_and_crysRegular hfl).1,
    twist_neg_inFontaineLaffailleRange M7 hM7_b (by decide) (by omega),
    hM7_tan.1, hM7_tw_hnum, hv2, hv1, hrb.2.2.2.2.2, hnot_ord⟩
  rw [(weylDim3_algWeightOfYoung3_and_shift col 1 0).1]; simp [col]

/-- **Sharpness 1 (`p ≥ 5` is sharp for regular rank-`3` Fontaine–Laffaille)**: at `p = 3`, no
regular rank-`3` Hodge–Tate triple satisfies `a - c ≤ 3 - 2`. -/
theorem sharpness_no_regular_fl3_at_p3 (ht : Fin 3 → ℤ) (hreg : IsRegularHTWeight3 ht) :
    ¬ ht 0 - ht 2 ≤ (3 : ℤ) - 2 := by
  rcases hreg with ⟨h21, h10⟩; omega

/-- **Sharpness 2 (`p ≥ 7` is sharp for strictly regular CAP-excluding Fontaine–Laffaille)**:
at `p = 5`, no strictly regular `U(3)` weight lies in the Fontaine–Laffaille range. -/
theorem sharpness_no_strictlyRegular_fl3_at_p5 (wt : Fin 3 → ℤ)
    (hsreg : IsStrictlyRegularWeight3 wt) :
    ¬ IsRegularFLDesc3 5 (hodgeTateShift3 wt) := fun hfl ↦ by
  have h := seven_le_prime_of_strictlyRegular_flDesc3 (by norm_num) hsreg hfl; omega

/-- **Sharpness 3 (Carry Collision Outside `[0, p - 2]`)**: at `p = 5`, digit `p - 1 = 4` breaks
both level-`1` and level-`2` tame inertia weight recovery (`4 ≡ 0 [MOD 4]`, `24 ≡ 0 [MOD 24]`). -/
theorem sharpness_tame_inertia_carry_collision_p5 :
    level1Exp 5 4 = level1Exp 5 0 ∧ level2Exp 5 4 4 = level2Exp 5 0 0 ∧ (4 : ℕ) ≠ 0 :=
  ⟨by decide, by decide, by decide⟩

/-- **Sharpness 4 (Failure of Self-Dual Inertial Compatibility Without Weight Symmetry)**:
for `(a, b, c) = (3, 1, 0)` at `p = 7` (`3 + 0 ≠ 2 · 1`), no `w ∈ [3, 5]` makes
`{ω₁^3, ω₁^1, ω₁^0}` self-dual. -/
theorem sharpness_asymmetric_weights_fail_csd_inertia (w : ℕ) (h3 : 3 ≤ w) (hw : w ≤ 5) :
    ¬ (∀ x : ℕ, (x = 3 ∨ x = 1 ∨ x = 0) →
      level1Exp 7 (w - x) = level1Exp 7 3 ∨
      level1Exp 7 (w - x) = level1Exp 7 1 ∨
      level1Exp 7 (w - x) = level1Exp 7 0) := fun hsd ↦ by
  have h := csd_split111_inertial_rigidity (p := 7) (a := 3) (b := 1) (c := 0) (w := w)
    (by decide) (by decide) (by decide) (by decide) h3 (by omega) hsd
  omega

/-- **Sharpness 5 (Non-Unit Divided Frobenius Determinant Breaks Mazur Endpoint Equality)**:
for `w = ![0, 1, 2]` and `U = diag(5, 1, 1) ∈ M₃(ℤ_[5])` (`¬ IsUnit U.det`), the Frobenius
determinant valuation is `4`, strictly exceeding `hodgePolygon w 3 = 3`. -/
theorem sharpness_nonunit_det_breaks_mazur_endpoint_rank3 :
    have h5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    let U : Matrix (Fin 3) (Fin 3) ℤ_[5] := Matrix.diagonal ![(5 : ℤ_[5]), 1, 1]
    ¬ IsUnit U.det ∧ (frobMatrixOf 5 ![0, 1, 2] U).det.valuation = 4 ∧
      hodgePolygon ![0, 1, 2] 3 < (frobMatrixOf 5 ![0, 1, 2] U).det.valuation := by
  intro h5 U
  have hdetU : U.det = ((5 : ℕ) : ℤ_[5]) := by
    simp [U, Matrix.det_diagonal, Fin.prod_univ_three]
  have hnotu : ¬ IsUnit U.det := by
    rw [hdetU, PadicInt.isUnit_iff, PadicInt.norm_p]; norm_num
  have hval : (frobMatrixOf 5 ![0, 1, 2] U).det.valuation = 4 := by
    rw [det_frobMatrixOf, hdetU, (hodgePolygon_rank3_values ![0, 1, 2]).2.2.2]
    change (((5 : ℕ) : ℤ_[5]) * ((5 : ℕ) : ℤ_[5]) ^ (0 + 1 + 2)).valuation = 4
    rw [show ((5 : ℕ) : ℤ_[5]) * ((5 : ℕ) : ℤ_[5]) ^ (0 + 1 + 2) =
        ((5 : ℕ) : ℤ_[5]) ^ 4 * 1 by ring,
      PadicInt.valuation_p_pow_mul _ _ one_ne_zero, PadicInt.valuation_one, add_zero]
  refine ⟨hnotu, hval, ?_⟩
  rw [hval, (hodgePolygon_rank3_values ![0, 1, 2]).2.2.2]; decide

end RealizationsAndSharpness

end PaperLib.NumberTheory.GaloisDeformation.ThornePatching.UnitaryFontaineWeight

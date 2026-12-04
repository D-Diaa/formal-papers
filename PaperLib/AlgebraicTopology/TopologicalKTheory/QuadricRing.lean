module

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Ideal.Span

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Topological $K$-Theory Ring of a Smooth Complex Quadric

This module develops the (under standard Lean axioms) algebraic theory of the $K$-theory ring of an
$(m - 1)$-dimensional smooth complex quadric $F \subset \mathbb{P}^m$ ($m \ge 3$), including its
integral basis characterization, equivalence of the spinor relation and alternating polynomial
formula, non-zero-divisor and sharp $2$-adic divisibility theorems, canonical integral ring
realization and rank homomorphism for even $m = 2k$ ($k \ge 2$), and the
$\mathrm{Spin}(m+1)/\mathrm{Spin}^c(m-1)$ exterior-power recurrence elimination lemma. (The
odd-dimensional realization $m = 2k + 1$ and the $m = 3$ Künneth isomorphism reside in
`PaperLib.AlgebraicTopology.TopologicalKTheory.QuadricOdd`.)

## Main declarations

- `TauCeti.evenQuadricBasisVec`, `TauCeti.IsEvenQuadricKBasis`, `TauCeti.oddQuadricBasisVec`,
  `TauCeti.IsOddQuadricKBasis`, `TauCeti.HasQuadricKRingStructure`: intrinsic `Prop`
  characterizations of the integral $K$-theory ring structure of a smooth complex quadric of
  dimension $m - 1 \ge 2$.
- `TauCeti.IsEvenQuadricKBasis.basis`, `TauCeti.IsOddQuadricKBasis.basis`,
  `TauCeti.IsEvenQuadricKBasis.moduleFree`, `TauCeti.IsOddQuadricKBasis.moduleFree`,
  `TauCeti.IsEvenQuadricKBasis.isTorsionFree`, `TauCeti.IsOddQuadricKBasis.isTorsionFree`,
  `TauCeti.IsEvenQuadricKBasis.finrank_eq`, `TauCeti.IsOddQuadricKBasis.finrank_eq`:
  freeness, torsion-freeness, and rank formulas (`m` for even `m`, `m + 1` for odd `m`).
- `TauCeti.two_pow_mul_eq_alt_sum_of_mul_eq`, `TauCeti.mul_eq_of_two_pow_mul_eq_alt_sum`,
  `TauCeti.IsEvenQuadricKBasis.two_pow_mul_eq_alt_sum`,
  `TauCeti.IsOddQuadricKBasis.two_pow_mul_add_eq_alt_sum`: equivalence between the spinor
  multiplication relation and the alternating polynomial expansion.
- `TauCeti.mul_left_eq_zero_of_one_add_mul`,
  `TauCeti.IsEvenQuadricKBasis.one_add_dvd_intCast_iff`,
  `TauCeti.IsOddQuadricKBasis.one_add_dvd_intCast_iff`,
  `TauCeti.HasQuadricKRingStructure.one_add_dvd_intCast_iff`: regularity of $1 + h$ and the sharp
  $2$-adic divisibility equivalence $(1 + h) \mid l \iff 2^{\lfloor (m+1)/2 \rfloor} \mid l$.
- `TauCeti.EvenQuadricRatAlg`, `TauCeti.EvenQuadricKRing`, `TauCeti.evenQuadricL`,
  `TauCeti.evenQuadricX`, `TauCeti.isEvenQuadricKBasis_evenQuadricKRing`,
  `TauCeti.evenQuadricRankHom`: canonical integral model and rank homomorphism for even $m = 2k$
  ($k \ge 2$).
- `TauCeti.mem_adjoin_of_spinRecurrence`: $\mathrm{Spin}(m+1)/\mathrm{Spin}^c(m-1)$
  exterior-power recurrence elimination lemma.
-/

@[expose] public section

open Polynomial

namespace TauCeti

/-! ### Intrinsic `Prop` characterizations and basis/divisibility theorems -/

section QuadricKBasis

/-- The `m`-element candidate `ℤ`-basis `(1, L, L^2, ..., L^(m - 2), X)` for the `K`-theory ring
of an `(m - 1)`-dimensional smooth complex quadric with `m` even. -/
def evenQuadricBasisVec {R : Type*} [CommRing R] (m : ℕ) (L X : R) (i : Fin m) : R :=
  if i.1 + 1 < m then L ^ i.1 else X

theorem evenQuadricBasisVec_def {R : Type*} [CommRing R] (m : ℕ) (L X : R) (i : Fin m) :
    evenQuadricBasisVec m L X i = if i.1 + 1 < m then L ^ i.1 else X := rfl

@[simp, grind =]
theorem evenQuadricBasisVec_of_lt {R : Type*} [CommRing R] {m : ℕ} {L X : R} {i : Fin m}
    (hi : i.1 + 1 < m) : evenQuadricBasisVec m L X i = L ^ i.1 := by
  simp [evenQuadricBasisVec, hi]

@[simp, grind =]
theorem evenQuadricBasisVec_last {R : Type*} [CommRing R] {m : ℕ} (hm : 0 < m) (L X : R) :
    evenQuadricBasisVec m L X ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ = X := by
  simp [evenQuadricBasisVec, show ¬ (m - 1 + 1 < m) by omega]

/-- Intrinsic `Prop` characterization of an integral `K`-theory ring basis for an
`(m - 1)`-dimensional smooth complex quadric with `m ≥ 3` even, where `h` represents `𝒪(1)` and
`X` represents the spinor bundle class. -/
def IsEvenQuadricKBasis {R : Type*} [CommRing R] (m : ℕ) (h X : R) : Prop :=
  Even m ∧ 3 ≤ m ∧ (h - 1) ^ m = 0 ∧ (h - 1) * X = (2 ^ (m / 2) : R) - 2 * X ∧
    LinearIndependent ℤ (evenQuadricBasisVec m (h - 1) X) ∧
    Submodule.span ℤ (Set.range (evenQuadricBasisVec m (h - 1) X)) = ⊤

theorem isEvenQuadricKBasis_iff {R : Type*} [CommRing R] {m : ℕ} {h X : R} :
    IsEvenQuadricKBasis m h X ↔
      Even m ∧ 3 ≤ m ∧ (h - 1) ^ m = 0 ∧ (h - 1) * X = (2 ^ (m / 2) : R) - 2 * X ∧
        LinearIndependent ℤ (evenQuadricBasisVec m (h - 1) X) ∧
        Submodule.span ℤ (Set.range (evenQuadricBasisVec m (h - 1) X)) = ⊤ :=
  Iff.rfl

/-- The `(m + 1)`-element candidate `ℤ`-basis `(1, L, L^2, ..., L^(m - 2), X⁺, X⁻)` for the
`K`-theory ring of an `(m - 1)`-dimensional smooth complex quadric with `m` odd. -/
def oddQuadricBasisVec {R : Type*} [CommRing R] (m : ℕ) (L Xp Xm : R) (i : Fin (m + 1)) : R :=
  if i.1 + 1 < m then L ^ i.1 else if i.1 + 1 = m then Xp else Xm

theorem oddQuadricBasisVec_def {R : Type*} [CommRing R] (m : ℕ) (L Xp Xm : R) (i : Fin (m + 1)) :
    oddQuadricBasisVec m L Xp Xm i =
      if i.1 + 1 < m then L ^ i.1 else if i.1 + 1 = m then Xp else Xm := rfl

@[simp, grind =]
theorem oddQuadricBasisVec_of_lt {R : Type*} [CommRing R] {m : ℕ} {L Xp Xm : R}
    {i : Fin (m + 1)} (hi : i.1 + 1 < m) : oddQuadricBasisVec m L Xp Xm i = L ^ i.1 := by
  simp [oddQuadricBasisVec, hi]

@[simp, grind =]
theorem oddQuadricBasisVec_plus {R : Type*} [CommRing R] {m : ℕ} (hm : 0 < m) (L Xp Xm : R) :
    oddQuadricBasisVec m L Xp Xm ⟨m - 1, by omega⟩ = Xp := by
  simp [oddQuadricBasisVec, show m - 1 + 1 = m by omega]

@[simp, grind =]
theorem oddQuadricBasisVec_minus {R : Type*} [CommRing R] (m : ℕ) (L Xp Xm : R) :
    oddQuadricBasisVec m L Xp Xm ⟨m, Nat.lt_succ_self m⟩ = Xm := by
  simp [oddQuadricBasisVec, show ¬ (m + 1 < m) by omega]

/-- At index `i.1 + 1 = m`, `oddQuadricBasisVec` evaluates to the first half-spinor class `Xp`. -/
theorem oddQuadricBasisVec_of_eq_sub_one {R : Type*} [CommRing R] {m : ℕ} {L Xp Xm : R}
    {i : Fin (m + 1)} (hi : i.1 + 1 = m) : oddQuadricBasisVec m L Xp Xm i = Xp := by
  simp [oddQuadricBasisVec, hi]

/-- At the last index `i.1 = m`, `oddQuadricBasisVec` evaluates to the second half-spinor class
`Xm`. -/
theorem oddQuadricBasisVec_of_eq_m {R : Type*} [CommRing R] {m : ℕ} {L Xp Xm : R}
    {i : Fin (m + 1)} (hi : i.1 = m) : oddQuadricBasisVec m L Xp Xm i = Xm := by
  simp [oddQuadricBasisVec, hi]

/-- Intrinsic `Prop` characterization of an integral `K`-theory ring basis for an
`(m - 1)`-dimensional smooth complex quadric with `m ≥ 3` odd, where `h` represents `𝒪(1)` and
`Xp`, `Xm` represent the two half-spinor bundle classes. -/
def IsOddQuadricKBasis {R : Type*} [CommRing R] (m : ℕ) (h Xp Xm : R) : Prop :=
  Odd m ∧ 3 ≤ m ∧ (h - 1) ^ m = 0 ∧
    (h - 1) * Xp = (2 ^ ((m - 1) / 2) : R) - Xp - Xm ∧
    (h - 1) * Xm = (2 ^ ((m - 1) / 2) : R) - Xp - Xm ∧
    LinearIndependent ℤ (oddQuadricBasisVec m (h - 1) Xp Xm) ∧
    Submodule.span ℤ (Set.range (oddQuadricBasisVec m (h - 1) Xp Xm)) = ⊤

theorem isOddQuadricKBasis_iff {R : Type*} [CommRing R] {m : ℕ} {h Xp Xm : R} :
    IsOddQuadricKBasis m h Xp Xm ↔
      Odd m ∧ 3 ≤ m ∧ (h - 1) ^ m = 0 ∧
        (h - 1) * Xp = (2 ^ ((m - 1) / 2) : R) - Xp - Xm ∧
        (h - 1) * Xm = (2 ^ ((m - 1) / 2) : R) - Xp - Xm ∧
        LinearIndependent ℤ (oddQuadricBasisVec m (h - 1) Xp Xm) ∧
        Submodule.span ℤ (Set.range (oddQuadricBasisVec m (h - 1) Xp Xm)) = ⊤ :=
  Iff.rfl

/-- Unified intrinsic `Prop` stating that a commutative ring `R` with distinguished element `h`
admits the integral `K`-theory ring structure of an `(m - 1)`-dimensional smooth complex quadric
($m \ge 3$). -/
def HasQuadricKRingStructure (m : ℕ) (R : Type*) [CommRing R] (h : R) : Prop :=
  (Even m ∧ ∃ X : R, IsEvenQuadricKBasis m h X) ∨
    (Odd m ∧ ∃ Xp Xm : R, IsOddQuadricKBasis m h Xp Xm)

theorem hasQuadricKRingStructure_iff {m : ℕ} {R : Type*} [CommRing R] {h : R} :
    HasQuadricKRingStructure m R h ↔
      (Even m ∧ ∃ X : R, IsEvenQuadricKBasis m h X) ∨
        (Odd m ∧ ∃ Xp Xm : R, IsOddQuadricKBasis m h Xp Xm) :=
  Iff.rfl

/-- Transport of `IsEvenQuadricKBasis` along a ring isomorphism. -/
theorem IsEvenQuadricKBasis.map {R S : Type*} [CommRing R] [CommRing S]
    {m : ℕ} {h X : R} (hb : IsEvenQuadricKBasis m h X) (e : R ≃+* S) :
    IsEvenQuadricKBasis m (e h) (e X) := by
  rcases hb with ⟨heven, hm, hpow, hrel, hli, hsp⟩
  let eLin : R ≃ₗ[ℤ] S := e.toAddEquiv.toIntLinearEquiv
    (modM := AddCommGroup.toIntModule R) (modM₂ := AddCommGroup.toIntModule S)
  have hvec : evenQuadricBasisVec m (e h - 1) (e X) =
      eLin ∘ evenQuadricBasisVec m (h - 1) X := by
    funext i; by_cases hi : i.1 + 1 < m <;> simp [evenQuadricBasisVec, hi, eLin]
  refine ⟨heven, hm, by simpa using congrArg e hpow,
    by simpa [map_ofNat] using congrArg e hrel,
    hvec ▸ hli.map' eLin.toLinearMap eLin.ker, ?_⟩
  rw [hvec, Set.range_comp]
  change Submodule.span ℤ ((eLin.toLinearMap) '' Set.range (evenQuadricBasisVec m (h - 1) X)) = ⊤
  rw [← Submodule.map_span, hsp, eq_top_iff]
  exact fun y _ ↦ ⟨eLin.symm y, trivial, eLin.apply_symm_apply y⟩

/-- Transport of `IsOddQuadricKBasis` along a ring isomorphism. -/
theorem IsOddQuadricKBasis.map {R S : Type*} [CommRing R] [CommRing S]
    {m : ℕ} {h Xp Xm : R} (hb : IsOddQuadricKBasis m h Xp Xm) (e : R ≃+* S) :
    IsOddQuadricKBasis m (e h) (e Xp) (e Xm) := by
  rcases hb with ⟨hodd, hm, hpow, hrelp, hrelm, hli, hsp⟩
  let eLin : R ≃ₗ[ℤ] S := e.toAddEquiv.toIntLinearEquiv
    (modM := AddCommGroup.toIntModule R) (modM₂ := AddCommGroup.toIntModule S)
  have hvec : oddQuadricBasisVec m (e h - 1) (e Xp) (e Xm) =
      eLin ∘ oddQuadricBasisVec m (h - 1) Xp Xm := by
    funext i
    by_cases hi : i.1 + 1 < m
    · simp [oddQuadricBasisVec, hi, eLin]
    · by_cases hi' : i.1 + 1 = m <;> simp [oddQuadricBasisVec, hi, hi', eLin]
  refine ⟨hodd, hm, by simpa using congrArg e hpow,
    by simpa [map_ofNat] using congrArg e hrelp,
    by simpa [map_ofNat] using congrArg e hrelm,
    hvec ▸ hli.map' eLin.toLinearMap eLin.ker, ?_⟩
  rw [hvec, Set.range_comp]
  change Submodule.span ℤ ((eLin.toLinearMap) '' Set.range (oddQuadricBasisVec m (h - 1) Xp Xm)) = ⊤
  rw [← Submodule.map_span, hsp, eq_top_iff]
  exact fun y _ ↦ ⟨eLin.symm y, trivial, eLin.apply_symm_apply y⟩

/-- Transport of `HasQuadricKRingStructure` along a ring isomorphism. -/
theorem HasQuadricKRingStructure.map {R S : Type*} [CommRing R] [CommRing S]
    {m : ℕ} {h : R} (hs : HasQuadricKRingStructure m R h) (e : R ≃+* S) :
    HasQuadricKRingStructure m S (e h) := by
  rcases hs with ⟨heven, X, hb⟩ | ⟨hodd, Xp, Xm, hb⟩
  · exact Or.inl ⟨heven, e X, hb.map e⟩
  · exact Or.inr ⟨hodd, e Xp, e Xm, hb.map e⟩

/-- The `ℤ`-basis of `R` indexed by `Fin m` extracted from `IsEvenQuadricKBasis`. -/
noncomputable def IsEvenQuadricKBasis.basis {R : Type*} [CommRing R] {m : ℕ} {h X : R}
    (hb : IsEvenQuadricKBasis m h X) : Module.Basis (Fin m) ℤ R :=
  Module.Basis.mk hb.2.2.2.2.1 hb.2.2.2.2.2.ge

@[simp]
theorem IsEvenQuadricKBasis.coe_basis {R : Type*} [CommRing R] {m : ℕ} {h X : R}
    (hb : IsEvenQuadricKBasis m h X) :
    ⇑hb.basis = evenQuadricBasisVec m (h - 1) X :=
  Module.Basis.coe_mk hb.2.2.2.2.1 hb.2.2.2.2.2.ge

/-- The `ℤ`-basis of `R` indexed by `Fin (m + 1)` extracted from `IsOddQuadricKBasis`. -/
noncomputable def IsOddQuadricKBasis.basis {R : Type*} [CommRing R] {m : ℕ} {h Xp Xm : R}
    (hb : IsOddQuadricKBasis m h Xp Xm) : Module.Basis (Fin (m + 1)) ℤ R :=
  Module.Basis.mk hb.2.2.2.2.2.1 hb.2.2.2.2.2.2.ge

@[simp]
theorem IsOddQuadricKBasis.coe_basis {R : Type*} [CommRing R] {m : ℕ} {h Xp Xm : R}
    (hb : IsOddQuadricKBasis m h Xp Xm) :
    ⇑hb.basis = oddQuadricBasisVec m (h - 1) Xp Xm :=
  Module.Basis.coe_mk hb.2.2.2.2.2.1 hb.2.2.2.2.2.2.ge

/-- An even-quadric `K`-theory ring is free as a `ℤ`-module. -/
theorem IsEvenQuadricKBasis.moduleFree {R : Type*} [CommRing R] {m : ℕ} {h X : R}
    (hb : IsEvenQuadricKBasis m h X) : Module.Free ℤ R := Module.Free.of_basis hb.basis

/-- An odd-quadric `K`-theory ring is free as a `ℤ`-module. -/
theorem IsOddQuadricKBasis.moduleFree {R : Type*} [CommRing R] {m : ℕ} {h Xp Xm : R}
    (hb : IsOddQuadricKBasis m h Xp Xm) : Module.Free ℤ R := Module.Free.of_basis hb.basis

/-- An even-quadric `K`-theory ring is `ℤ`-torsion-free. -/
theorem IsEvenQuadricKBasis.isTorsionFree {R : Type*} [CommRing R] {m : ℕ} {h X : R}
    (hb : IsEvenQuadricKBasis m h X) : Module.IsTorsionFree ℤ R := hb.basis.isTorsionFree

/-- An odd-quadric `K`-theory ring is `ℤ`-torsion-free. -/
theorem IsOddQuadricKBasis.isTorsionFree {R : Type*} [CommRing R] {m : ℕ} {h Xp Xm : R}
    (hb : IsOddQuadricKBasis m h Xp Xm) : Module.IsTorsionFree ℤ R := hb.basis.isTorsionFree

/-- The `ℤ`-rank of an even-quadric `K`-theory ring (`dim F = m - 1` odd) equals `m`. -/
theorem IsEvenQuadricKBasis.finrank_eq {R : Type*} [CommRing R] {m : ℕ} {h X : R}
    (hb : IsEvenQuadricKBasis m h X) : Module.finrank ℤ R = m := by
  simpa using Module.finrank_eq_card_basis hb.basis

/-- The `ℤ`-rank of an odd-quadric `K`-theory ring (`dim F = m - 1` even) equals `m + 1`. -/
theorem IsOddQuadricKBasis.finrank_eq {R : Type*} [CommRing R] {m : ℕ} {h Xp Xm : R}
    (hb : IsOddQuadricKBasis m h Xp Xm) : Module.finrank ℤ R = m + 1 := by
  simpa using Module.finrank_eq_card_basis hb.basis

/-- Negative witness: `ℤ` does not admit a quadric `K`-theory ring structure for any `m` and `h`. -/
theorem not_hasQuadricKRingStructure_int (m : ℕ) (h : ℤ) :
    ¬ HasQuadricKRingStructure m ℤ h := by
  rintro (⟨_, X, hb⟩ | ⟨_, Xp, Xm, hb⟩)
  · have := hb.finrank_eq; rw [Module.finrank_self] at this; have := hb.2.1; omega
  · have := hb.finrank_eq; rw [Module.finrank_self] at this; have := hb.2.1; omega

/-- Geometric telescoping identity:
`(2 + L) * ∑ j : Fin m, (-1)^j * 2^(m - 1 - j) * L^j = 2^m - (-L)^m` in any commutative ring. -/
theorem two_add_mul_alt_sum {R : Type*} [CommRing R] (m : ℕ) (L : R) :
    (2 + L) * ∑ j : Fin m, (-1 : R) ^ j.1 * (2 : R) ^ (m - 1 - j.1) * L ^ j.1 =
      (2 : R) ^ m - (-L) ^ m := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have hcast : ∑ j : Fin n, (-1 : R) ^ j.1 * (2 : R) ^ (n - j.1) * L ^ j.1 =
        2 * ∑ j : Fin n, (-1 : R) ^ j.1 * (2 : R) ^ (n - 1 - j.1) * L ^ j.1 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show n - j.1 = (n - 1 - j.1) + 1 by omega, pow_succ]; ring
    simp only [Fin.val_castSucc, Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    rw [hcast, mul_add, ← mul_assoc, mul_comm (2 + L) 2, mul_assoc, ih, pow_succ, pow_succ,
      show (-1 : R) ^ n * L ^ n = (-L) ^ n by rw [← mul_pow]; simp]
    ring

/-- Forward direction of the alternating-sum equivalence under `Module.IsTorsionFree ℤ R`:
if `L^m = 0`, `r ≤ m`, and `(2 + L) * S = 2^r`, then
`2^(m - r) * S = ∑ j : Fin m, (-1)^j * 2^(m - 1 - j) * L^j`. -/
theorem two_pow_mul_eq_alt_sum_of_mul_eq {R : Type*} [CommRing R] [Module.IsTorsionFree ℤ R]
    {m r : ℕ} {L S : R} (hr : r ≤ m) (hpow : L ^ m = 0) (hmul : (2 + L) * S = (2 : R) ^ r) :
    (2 : R) ^ (m - r) * S =
      ∑ j : Fin m, (-1 : R) ^ j.1 * (2 : R) ^ (m - 1 - j.1) * L ^ j.1 := by
  set A : R := ∑ j : Fin m, (-1 : R) ^ j.1 * (2 : R) ^ (m - 1 - j.1) * L ^ j.1
  have hA : (2 + L) * A = (2 : R) ^ m := by
    have h := two_add_mul_alt_sum m L; rwa [neg_pow, hpow, mul_zero, sub_zero] at h
  have hdiff : ((2 : ℤ) ^ r) • ((2 : R) ^ (m - r) * S - A) = 0 := by
    rw [zsmul_eq_mul, mul_sub]; push_cast
    rw [show (2 : R) ^ r * ((2 : R) ^ (m - r) * S) - (2 : R) ^ r * A =
      ((2 : R) ^ r * (2 : R) ^ (m - r)) * S - (2 : R) ^ r * A by ring,
      ← pow_add, Nat.add_sub_cancel' hr, ← hmul, ← hA]; ring
  exact sub_eq_zero.mp
    ((isRegular_iff_ne_zero.mpr (pow_ne_zero r (by norm_num))).smul_eq_zero_iff_right.mp hdiff)

/-- Converse direction of the alternating-sum equivalence under `Module.IsTorsionFree ℤ R`:
if `L^m = 0`, `r ≤ m`, and `2^(m - r) * S = ∑ j : Fin m, (-1)^j * 2^(m - 1 - j) * L^j`,
then `(2 + L) * S = 2^r`. -/
theorem mul_eq_of_two_pow_mul_eq_alt_sum {R : Type*} [CommRing R] [Module.IsTorsionFree ℤ R]
    {m r : ℕ} {L S : R} (hr : r ≤ m) (hpow : L ^ m = 0)
    (hsum : (2 : R) ^ (m - r) * S =
      ∑ j : Fin m, (-1 : R) ^ j.1 * (2 : R) ^ (m - 1 - j.1) * L ^ j.1) :
    (2 + L) * S = (2 : R) ^ r := by
  have hA : (2 + L) * ∑ j : Fin m, (-1 : R) ^ j.1 * (2 : R) ^ (m - 1 - j.1) * L ^ j.1 =
      (2 : R) ^ m := by
    have h := two_add_mul_alt_sum m L; rwa [neg_pow, hpow, mul_zero, sub_zero] at h
  have hdiff : ((2 : ℤ) ^ (m - r)) • ((2 + L) * S - (2 : R) ^ r) = 0 := by
    rw [zsmul_eq_mul, mul_sub]; push_cast
    rw [show (2 : R) ^ (m - r) * ((2 + L) * S) - (2 : R) ^ (m - r) * (2 : R) ^ r =
      (2 + L) * ((2 : R) ^ (m - r) * S) - (2 : R) ^ (m - r) * (2 : R) ^ r by ring,
      hsum, hA, ← pow_add, Nat.sub_add_cancel hr, sub_self]
  exact sub_eq_zero.mp
    ((isRegular_iff_ne_zero.mpr (pow_ne_zero _ (by norm_num))).smul_eq_zero_iff_right.mp hdiff)

/-- Under `IsEvenQuadricKBasis`, `2^(m/2) * X` equals the alternating sum in `L = h - 1`. -/
theorem IsEvenQuadricKBasis.two_pow_mul_eq_alt_sum {R : Type*} [CommRing R]
    {m : ℕ} {h X : R} (hb : IsEvenQuadricKBasis m h X) :
    (2 : R) ^ (m / 2) * X =
      ∑ j : Fin m, (-1 : R) ^ j.1 * (2 : R) ^ (m - 1 - j.1) * (h - 1) ^ j.1 := by
  have : Module.IsTorsionFree ℤ R := hb.isTorsionFree
  rcases hb with ⟨⟨k, rfl⟩, _, hpow, hrel, _, _⟩
  rw [show (k + k) / 2 = k by omega] at hrel
  have hres := two_pow_mul_eq_alt_sum_of_mul_eq (L := h - 1) (S := X) (r := k) (m := k + k)
    (by omega) hpow (by linear_combination hrel)
  simpa [show (k + k) / 2 = k by omega, show k + k - k = k by omega] using hres

/-- Under `IsOddQuadricKBasis`, `2^((m-1)/2) * (Xp + Xm)` equals the alternating sum in `L = h - 1`.
-/
theorem IsOddQuadricKBasis.two_pow_mul_add_eq_alt_sum {R : Type*} [CommRing R]
    {m : ℕ} {h Xp Xm : R} (hb : IsOddQuadricKBasis m h Xp Xm) :
    (2 : R) ^ ((m - 1) / 2) * (Xp + Xm) =
      ∑ j : Fin m, (-1 : R) ^ j.1 * (2 : R) ^ (m - 1 - j.1) * (h - 1) ^ j.1 := by
  have : Module.IsTorsionFree ℤ R := hb.isTorsionFree
  rcases hb with ⟨⟨k, rfl⟩, _, hpow, hrelp, hrelm, _, _⟩
  rw [show (2 * k + 1 - 1) / 2 = k by omega] at hrelp hrelm
  have hkmul : (2 + (h - 1)) * (Xp + Xm) = (2 : R) ^ (k + 1) := by
    rw [pow_succ]; linear_combination hrelp + hrelm
  have hres := two_pow_mul_eq_alt_sum_of_mul_eq (L := h - 1) (S := Xp + Xm) (r := k + 1)
    (m := 2 * k + 1) (by omega) hpow hkmul
  simpa [show (2 * k + 1 - 1) / 2 = k by omega, show 2 * k + 1 - (k + 1) = k by omega] using hres

/-- Regularity of `1 + h` when `(h - 1)^m = 0` in a `ℤ`-torsion-free commutative ring. -/
theorem mul_left_eq_zero_of_one_add_mul {R : Type*} [CommRing R] [Module.IsTorsionFree ℤ R]
    {m : ℕ} {h y : R} (hpow : (h - 1) ^ m = 0) (hy : (1 + h) * y = 0) : y = 0 := by
  set A : R := ∑ j : Fin m, (-1 : R) ^ j.1 * (2 : R) ^ (m - 1 - j.1) * (h - 1) ^ j.1
  have hA : (2 + (h - 1)) * A = (2 : R) ^ m := by
    have h1 := two_add_mul_alt_sum m (h - 1); rwa [neg_pow, hpow, mul_zero, sub_zero] at h1
  have h2m : ((2 : ℤ) ^ m) • y = 0 := by
    rw [zsmul_eq_mul]; push_cast
    rw [show (2 : R) ^ m * y = A * ((1 + h) * y) by
      rw [← hA, show (2 : R) + (h - 1) = 1 + h by ring]; ring, hy, mul_zero]
  exact (isRegular_iff_ne_zero.mpr (pow_ne_zero m (by norm_num))).smul_eq_zero_iff_right.mp h2m

private lemma one_add_dvd_intCast_of_mul {R : Type*} [CommRing R] [Module.IsTorsionFree ℤ R]
    {m : ℕ} {ι : Type*} (B : Module.Basis ι ℤ R) {h S : R} (hpow : (h - 1) ^ m = 0)
    (hprod : (1 + h) * S = ((2 ^ ((m + 1) / 2) : ℤ) : R)) {idx : ι} (hcoord : B.repr S idx = 1)
    (l : ℤ) : (1 + h) ∣ (l : R) ↔ (2 ^ ((m + 1) / 2) : ℤ) ∣ l := by
  constructor
  · rintro ⟨w, hw⟩
    have hmul : (1 + h) * ((2 ^ ((m + 1) / 2) : ℤ) • w - l • S) = 0 := by
      simp only [mul_sub, zsmul_eq_mul]
      rw [show (1 + h) * ((2 ^ ((m + 1) / 2) : ℤ) * w) =
          (2 ^ ((m + 1) / 2) : ℤ) * ((1 + h) * w) by ring, ← hw,
        show (1 + h) * ((l : R) * S) = (l : R) * ((1 + h) * S) by ring, hprod, mul_comm, sub_self]
    have hcancel := sub_eq_zero.mp (mul_left_eq_zero_of_one_add_mul hpow hmul)
    have hc := congrArg (fun z : R ↦ B.repr z idx) hcancel
    simp only [map_zsmul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hcoord, mul_one] at hc
    exact ⟨B.repr w idx, hc.symm⟩
  · rintro ⟨q, rfl⟩
    exact ⟨q • S, by
      rw [zsmul_eq_mul, mul_comm (q : R) S, ← mul_assoc, hprod]; push_cast; ring⟩

/-- Sharp `2`-adic divisibility equivalence for an even quadric `K`-theory ring:
`(1 + h) ∣ l ↔ 2 ^ ((m + 1) / 2) ∣ l`. -/
theorem IsEvenQuadricKBasis.one_add_dvd_intCast_iff {R : Type*} [CommRing R]
    {m : ℕ} {h X : R} (hb : IsEvenQuadricKBasis m h X) (l : ℤ) :
    (1 + h) ∣ (l : R) ↔ (2 ^ ((m + 1) / 2) : ℤ) ∣ l := by
  have : Module.IsTorsionFree ℤ R := hb.isTorsionFree
  rcases hb.1 with ⟨k, hk⟩; have hm3 := hb.2.1; subst hk
  have hprod : (1 + h) * X = ((2 ^ ((k + k + 1) / 2) : ℤ) : R) := by
    rw [show (k + k + 1) / 2 = k by omega]; push_cast
    have := hb.2.2.2.1; rw [show (k + k) / 2 = k by omega] at this; linear_combination this
  let idx : Fin (k + k) := ⟨k + k - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩
  have hX : hb.basis.repr X idx = 1 := by
    have h1 : hb.basis idx = X := by
      rw [hb.coe_basis]; exact evenQuadricBasisVec_last (by omega) _ _
    have h2 := congrArg (fun f : Fin (k + k) →₀ ℤ ↦ f idx) (hb.basis.repr_self idx)
    rwa [h1, Finsupp.single_eq_same] at h2
  exact one_add_dvd_intCast_of_mul hb.basis hb.2.2.1 hprod hX l

/-- Sharp `2`-adic divisibility equivalence for an odd quadric `K`-theory ring:
`(1 + h) ∣ l ↔ 2 ^ ((m + 1) / 2) ∣ l`. -/
theorem IsOddQuadricKBasis.one_add_dvd_intCast_iff {R : Type*} [CommRing R]
    {m : ℕ} {h Xp Xm : R} (hb : IsOddQuadricKBasis m h Xp Xm) (l : ℤ) :
    (1 + h) ∣ (l : R) ↔ (2 ^ ((m + 1) / 2) : ℤ) ∣ l := by
  have : Module.IsTorsionFree ℤ R := hb.isTorsionFree
  rcases hb.1 with ⟨k, rfl⟩; have hm3 := hb.2.1
  have hprod : (1 + h) * (Xp + Xm) = ((2 ^ ((2 * k + 1 + 1) / 2) : ℤ) : R) := by
    rw [show (2 * k + 1 + 1) / 2 = k + 1 by omega, pow_succ]; push_cast
    have h1 := hb.2.2.2.1; have h2 := hb.2.2.2.2.1
    rw [show (2 * k + 1 - 1) / 2 = k by omega] at h1 h2; linear_combination h1 + h2
  let idxP : Fin (2 * k + 1 + 1) := ⟨2 * k, by omega⟩
  let idxM : Fin (2 * k + 1 + 1) := ⟨2 * k + 1, Nat.lt_succ_self _⟩
  have hne : idxM ≠ idxP := fun heq ↦ by
    have := congrArg Fin.val heq; dsimp [idxP, idxM] at this; omega
  have hXp : hb.basis.repr Xp idxP = 1 := by
    have h1 : hb.basis idxP = Xp := by
      rw [hb.coe_basis, oddQuadricBasisVec_of_eq_sub_one rfl]
    have h2 := congrArg (fun f : Fin (2 * k + 1 + 1) →₀ ℤ ↦ f idxP) (hb.basis.repr_self idxP)
    rwa [h1, Finsupp.single_eq_same] at h2
  have hXm : hb.basis.repr Xm idxP = 0 := by
    have h1 : hb.basis idxM = Xm := by rw [hb.coe_basis]; exact oddQuadricBasisVec_minus _ _ _ _
    have h2 := congrArg (fun f : Fin (2 * k + 1 + 1) →₀ ℤ ↦ f idxP) (hb.basis.repr_self idxM)
    rw [h1, Finsupp.single_eq_of_ne hne.symm] at h2; exact h2
  have hsum : hb.basis.repr (Xp + Xm) idxP = 1 := by
    rw [map_add, Finsupp.add_apply, hXp, hXm, add_zero]
  exact one_add_dvd_intCast_of_mul hb.basis hb.2.2.1 hprod hsum l

/-- Unified sharp `2`-adic divisibility equivalence for any commutative ring satisfying
`HasQuadricKRingStructure m R h`: `(1 + h) ∣ l ↔ 2 ^ ((m + 1) / 2) ∣ l`. -/
theorem HasQuadricKRingStructure.one_add_dvd_intCast_iff {m : ℕ} {R : Type*} [CommRing R]
    {h : R} (hs : HasQuadricKRingStructure m R h) (l : ℤ) :
    (1 + h) ∣ (l : R) ↔ (2 ^ ((m + 1) / 2) : ℤ) ∣ l := by
  rcases hs with ⟨_, X, hb⟩ | ⟨_, Xp, Xm, hb⟩
  · exact hb.one_add_dvd_intCast_iff l
  · exact hb.one_add_dvd_intCast_iff l

end QuadricKBasis

/-! ### Canonical integral model for even `m = 2k` (`k ≥ 2`) -/

section PolyModHelpers

/-- Rational quotient ring `ℚ[X] / (X^N)`. -/
abbrev PolyModXPow (N : ℕ) : Type :=
  Polynomial ℚ ⧸ Ideal.span ({Polynomial.X ^ N} : Set (Polynomial ℚ))

/-- The nilpotent generator `X mod X^N` inside `PolyModXPow N`. -/
noncomputable def polyModX (N : ℕ) : PolyModXPow N :=
  Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ N} : Set (Polynomial ℚ))) Polynomial.X

/-- In `PolyModXPow N`, the `N`-th power of the generator `polyModX N` vanishes. -/
theorem polyModX_pow (N : ℕ) : polyModX N ^ N = 0 := by
  rw [polyModX, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Set.mem_singleton _)

/-- Evaluation at `0` on `ℚ[X] / (X^N)` for `0 < N`. -/
noncomputable def polyModEval0 (N : ℕ) (hN : 0 < N) : PolyModXPow N →+* ℚ :=
  Ideal.Quotient.lift (Ideal.span ({Polynomial.X ^ N} : Set (Polynomial ℚ)))
    (Polynomial.evalRingHom 0) (by
      intro p hp; rw [Ideal.mem_span_singleton] at hp; rcases hp with ⟨q, rfl⟩
      simp [zero_pow (Nat.ne_of_gt hN)])

@[simp]
theorem polyModEval0_mk (N : ℕ) (hN : 0 < N) (p : Polynomial ℚ) :
    polyModEval0 N hN (Ideal.Quotient.mk _ p) = p.eval 0 := rfl

@[simp]
theorem polyModEval0_X (N : ℕ) (hN : 0 < N) : polyModEval0 N hN (polyModX N) = 0 := by
  simp [polyModX]

@[simp]
theorem polyModEval0_smul (N : ℕ) (hN : 0 < N) (q : ℚ) (p : PolyModXPow N) :
    polyModEval0 N hN (q • p) = q * polyModEval0 N hN p := by
  rw [Algebra.smul_def, map_mul]
  change (polyModEval0 N hN (Ideal.Quotient.mk _ (Polynomial.C q))) * polyModEval0 N hN p = _
  rw [polyModEval0_mk, Polynomial.eval_C]

/-- Multiplying the top non-vanishing power `polyModX N ^ (N - 1)` by any `p` scales by its
constant term `polyModEval0 N hN p`. -/
theorem polyModX_pow_sub_one_mul (N : ℕ) (hN : 0 < N) (p : PolyModXPow N) :
    polyModX N ^ (N - 1) * p = polyModEval0 N hN p • polyModX N ^ (N - 1) := by
  rcases Ideal.Quotient.mk_surjective p with ⟨f, rfl⟩
  have hquot : Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ N} : Set (Polynomial ℚ))) f =
      f.eval 0 • 1 + polyModX N * Ideal.Quotient.mk _ f.divX := by
    have hf : f = Polynomial.C (f.eval 0) + Polynomial.X * f.divX := by
      have h := Polynomial.X_mul_divX_add f
      rw [Polynomial.coeff_zero_eq_eval_zero] at h; linear_combination -h
    conv_lhs => rw [hf]
    rw [map_add, map_mul, Algebra.smul_def, mul_one]; rfl
  rw [hquot, mul_add, mul_smul_comm, mul_one, ← mul_assoc, mul_comm (polyModX N ^ (N - 1)),
    ← pow_succ', Nat.sub_add_cancel hN, polyModX_pow, zero_mul, add_zero, map_add, map_mul,
    polyModEval0_X, zero_mul, add_zero, polyModEval0_smul, map_one, mul_one]

/-- The truncated monomials `1, X, …, X^(N - 1)` in `PolyModXPow N` are `ℚ`-linearly independent.
-/
theorem linearIndependent_polyModX_pow (N : ℕ) :
    LinearIndependent ℚ (fun i : Fin N ↦ polyModX N ^ i.1) := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  let p : Polynomial ℚ := ∑ j ∈ s, Polynomial.C (g j) * Polynomial.X ^ j.1
  have hmk : Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ N} : Set (Polynomial ℚ))) p = 0 := by
    have hterm : ∀ j : Fin N, g j • polyModX N ^ j.1 =
        Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ N} : Set (Polynomial ℚ)))
          (Polynomial.C (g j) * Polynomial.X ^ j.1) := fun j ↦ by
      rw [Algebra.smul_def, map_mul, map_pow]; rfl
    simp_rw [hterm, ← map_sum] at hg; exact hg
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hmk
  rcases hmk with ⟨q, hq⟩
  have hcoeff : p.coeff i.1 = 0 := by
    rw [hq, Polynomial.coeff_X_pow_mul']; simp [show ¬ (N ≤ i.1) by omega]
  have hp_coeff : p.coeff i.1 = g i := by
    rw [← Polynomial.lcoeff_apply, map_sum, Finset.sum_eq_single i]
    · simp [Polynomial.lcoeff_apply]
    · intro j _ hji; rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow, ite_eq_right]
      exact fun h ↦ absurd (Fin.ext h.symm) hji
    · exact fun hnot ↦ absurd hi hnot
  exact hp_coeff.symm.trans hcoeff

private lemma sum_range_sq_trunc {A : Type*} [AddCommMonoid A] (N : ℕ) (g : ℕ → ℕ → A)
    (hg : ∀ a b, N ≤ a + b → g a b = 0) :
    ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N, g a b =
      ∑ j ∈ Finset.range N, ∑ a ∈ Finset.range (j + 1), g a (j - a) := by
  rw [← Finset.sum_product']
  have hlhs : ∑ x ∈ Finset.range N ×ˢ Finset.range N, g x.1 x.2 =
      ∑ x ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p : ℕ × ℕ ↦ p.1 + p.2 < N),
        g x.1 x.2 := by
    symm; refine Finset.sum_filter_of_ne ?_
    rintro ⟨a, b⟩ _ hne; by_contra hlt; exact hne (hg a b (by omega))
  rw [hlhs, Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ ↦ ⟨p.1 + p.2, p.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    simp only [Finset.mem_sigma, Finset.mem_range]; exact ⟨hp.2, by omega⟩
  · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq
    have h1 : a₁ = a₂ := congrArg Sigma.snd heq
    have h2 : a₁ + b₁ = a₂ + b₂ := congrArg Sigma.fst heq
    ext <;> omega
  · rintro ⟨j, a⟩ hq; simp only [Finset.mem_sigma, Finset.mem_range] at hq
    refine ⟨(a, j - a), ?_, by simp [show a + (j - a) = j by omega]⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨by omega, by omega⟩, by omega⟩
  · rintro ⟨a, b⟩ _; dsimp; rw [Nat.add_sub_cancel_left]

/-- Cauchy-product expansion of the square of a truncated alternating `2`-power series when
`L ^ N = 0`. -/
theorem sq_alt_two_zpow_sum {A : Type*} [CommRing A] [Algebra ℚ A] {N : ℕ} (r : ℤ) {L : A}
    (hpow : L ^ N = 0) :
    (∑ j ∈ Finset.range N, ((-1 : ℚ) ^ j * (2 : ℚ) ^ (r - (j : ℤ))) • L ^ j) ^ 2 =
      ∑ j ∈ Finset.range N,
        ((-1 : ℚ) ^ j * ((j + 1 : ℚ) * (2 : ℚ) ^ (2 * r - (j : ℤ)))) • L ^ j := by
  rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum, smul_mul_smul_comm, ← pow_add]
  rw [sum_range_sq_trunc N (fun a b ↦
      (((-1 : ℚ) ^ a * (2 : ℚ) ^ (r - (a : ℤ))) *
        ((-1 : ℚ) ^ b * (2 : ℚ) ^ (r - (b : ℤ)))) • L ^ (a + b))
    (fun a b hab ↦ by rw [← Nat.add_sub_cancel' hab, pow_add, hpow, zero_mul, smul_zero])]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  have hterm : ∀ a ∈ Finset.range (j + 1),
      (((-1 : ℚ) ^ a * (2 : ℚ) ^ (r - (a : ℤ))) *
        ((-1 : ℚ) ^ (j - a) * (2 : ℚ) ^ (r - ((j - a : ℕ) : ℤ)))) • L ^ (a + (j - a)) =
      ((-1 : ℚ) ^ j * (2 : ℚ) ^ (2 * r - (j : ℤ))) • L ^ j := fun a ha ↦ by
    rw [Finset.mem_range] at ha
    have hadd : a + (j - a) = j := by omega
    have hz : (r - (a : ℤ)) + (r - ((j - a : ℕ) : ℤ)) = 2 * r - (j : ℤ) := by omega
    rw [hadd]; congr 1
    calc ((-1 : ℚ) ^ a * (2 : ℚ) ^ (r - (a : ℤ))) *
          ((-1 : ℚ) ^ (j - a) * (2 : ℚ) ^ (r - ((j - a : ℕ) : ℤ)))
        = ((-1 : ℚ) ^ a * (-1 : ℚ) ^ (j - a)) *
            ((2 : ℚ) ^ (r - (a : ℤ)) * (2 : ℚ) ^ (r - ((j - a : ℕ) : ℤ))) := by ring
      _ = (-1 : ℚ) ^ j * (2 : ℚ) ^ (2 * r - (j : ℤ)) := by
          rw [← pow_add, hadd, ← zpow_add₀ (by norm_num), hz]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range,
    ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
  congr 1; push_cast; ring

end PolyModHelpers

/-! ### Canonical integral model for even `m = 2k` (`k ≥ 2`) -/

section EvenQuadricModel

/-- The rational ambient algebra `ℚ[L] / (L^(2k))` for the even-dimensional quadric `K`-theory
ring (`m = 2k`). -/
abbrev EvenQuadricRatAlg (k : ℕ) : Type := PolyModXPow (2 * k)

/-- The nilpotent hyperplane generator `L = X mod L^(2k)` inside `EvenQuadricRatAlg k`. -/
noncomputable def evenQuadricRatL (k : ℕ) : EvenQuadricRatAlg k := polyModX (2 * k)

/-- The hyperplane generator `evenQuadricRatL k` satisfies `L^(2k) = 0` in `EvenQuadricRatAlg k`.
-/
theorem evenQuadricRatL_pow (k : ℕ) : evenQuadricRatL k ^ (2 * k) = 0 := polyModX_pow (2 * k)

/-- The rational spinor class `X_ℚ = ∑ j ∈ range (2k), (-1)^j * 2^(k - 1 - j) * L^j` inside
`EvenQuadricRatAlg k`. -/
noncomputable def evenQuadricRatX (k : ℕ) : EvenQuadricRatAlg k :=
  ∑ j ∈ Finset.range (2 * k),
    ((-1 : ℚ) ^ j * (2 : ℚ) ^ ((k : ℤ) - 1 - (j : ℤ))) • evenQuadricRatL k ^ j

private theorem evenQuadricRatX_eq_sum_zsmul (k : ℕ) :
    (2 : ℚ) ^ k • evenQuadricRatX k =
      ∑ j ∈ Finset.range (2 * k),
        ((-1 : ℚ) ^ j * (2 : ℚ) ^ (2 * k - 1 - j)) • evenQuadricRatL k ^ j := by
  rw [evenQuadricRatX, Finset.smul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj; rw [smul_smul]; congr 1
  rw [mul_left_comm, ← zpow_natCast (2 : ℚ) k, ← zpow_add₀ (by norm_num),
    show (k : ℤ) + ((k : ℤ) - 1 - (j : ℤ)) = ((2 * k - 1 - j : ℕ) : ℤ) by omega, zpow_natCast]

/-- In `EvenQuadricRatAlg k`, `(2 + L) * X_ℚ = 2^k`. -/
theorem evenQuadricRat_two_add_L_mul_X (k : ℕ) :
    (2 + evenQuadricRatL k) * evenQuadricRatX k = (2 : EvenQuadricRatAlg k) ^ k := by
  have hA : (2 + evenQuadricRatL k) * ((2 : ℚ) ^ k • evenQuadricRatX k) =
      (2 : EvenQuadricRatAlg k) ^ (2 * k) := by
    rw [evenQuadricRatX_eq_sum_zsmul k, ← Fin.sum_univ_eq_sum_range]
    have hsum : ∑ j : Fin (2 * k),
        ((-1 : ℚ) ^ j.1 * (2 : ℚ) ^ (2 * k - 1 - j.1)) • evenQuadricRatL k ^ j.1 =
        ∑ j : Fin (2 * k), (-1 : EvenQuadricRatAlg k) ^ j.1 *
          (2 : EvenQuadricRatAlg k) ^ (2 * k - 1 - j.1) * evenQuadricRatL k ^ j.1 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Algebra.smul_def, map_mul, map_pow, map_pow, map_neg, map_one, map_ofNat, mul_assoc]
    rw [hsum]
    have h := two_add_mul_alt_sum (2 * k) (evenQuadricRatL k)
    rwa [neg_pow, evenQuadricRatL_pow, mul_zero, sub_zero] at h
  have h3 : (2 : ℚ) ^ k • ((2 + evenQuadricRatL k) * evenQuadricRatX k) =
      (2 : ℚ) ^ k • (2 : EvenQuadricRatAlg k) ^ k := by
    rw [← mul_smul_comm, hA, Algebra.smul_def, map_pow, map_ofNat, ← pow_add,
      show k + k = 2 * k by omega]
  exact smul_right_injective (EvenQuadricRatAlg k) (pow_ne_zero k (by norm_num)) h3

/-- In `EvenQuadricRatAlg k`, `L * X_ℚ = 2^k - 2 * X_ℚ`. -/
theorem evenQuadricRatL_mul_X (k : ℕ) :
    evenQuadricRatL k * evenQuadricRatX k =
      (2 : EvenQuadricRatAlg k) ^ k - 2 * evenQuadricRatX k := by
  linear_combination evenQuadricRat_two_add_L_mul_X k

private theorem evenQuadricRatEval0_X (k : ℕ) (hk : 2 ≤ k) :
    polyModEval0 (2 * k) (by omega) (evenQuadricRatX k) = (2 : ℚ) ^ (k - 1) := by
  have hmul := congrArg (polyModEval0 (2 * k) (by omega)) (evenQuadricRat_two_add_L_mul_X k)
  simp only [map_mul, map_add, map_ofNat, evenQuadricRatL, polyModEval0_X, add_zero,
    map_pow] at hmul
  have hpow : (2 : ℚ) ^ k = 2 * (2 : ℚ) ^ (k - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]
  rw [hpow] at hmul
  exact mul_left_cancel₀ (by norm_num) hmul

/-- Explicit quadratic multiplication identity for `evenQuadricRatX k ^ 2` inside
`EvenQuadricRatAlg k`. -/
theorem evenQuadricRatX_sq (k : ℕ) (hk : 2 ≤ k) :
    evenQuadricRatX k ^ 2 =
      ((k : ℤ) * 2 ^ k) • evenQuadricRatX k +
        ∑ j ∈ Finset.range (2 * k - 1),
          ((-1 : ℤ) ^ j * ((j : ℤ) + 1 - 2 * k) * 2 ^ (2 * k - 2 - j)) •
            evenQuadricRatL k ^ j := by
  have hsq := sq_alt_two_zpow_sum ((k : ℤ) - 1) (evenQuadricRatL_pow k)
  rw [← evenQuadricRatX] at hsq
  have hlin : ((k : ℤ) * 2 ^ k) • evenQuadricRatX k =
      ∑ j ∈ Finset.range (2 * k),
        ((-1 : ℚ) ^ j * ((2 * k : ℚ) * (2 : ℚ) ^ (2 * (k : ℤ) - 2 - (j : ℤ)))) •
          evenQuadricRatL k ^ j := by
    rw [evenQuadricRatX, Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Int.cast_smul_eq_zsmul ℚ, smul_smul]; congr 1
    have hexp : (2 : ℚ) ^ k * (2 : ℚ) ^ ((k : ℤ) - 1 - (j : ℤ)) =
        2 * (2 : ℚ) ^ (2 * (k : ℤ) - 2 - (j : ℤ)) := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num),
        show (k : ℤ) + ((k : ℤ) - 1 - (j : ℤ)) = (2 * (k : ℤ) - 2 - (j : ℤ)) + 1 by omega,
        zpow_add₀ (by norm_num), zpow_one]; ring
    push_cast; linear_combination (-1 : ℚ) ^ j * (k : ℚ) * hexp
  have hsum_cast :
      ∑ j ∈ Finset.range (2 * k - 1),
        ((-1 : ℤ) ^ j * ((j : ℤ) + 1 - 2 * k) * 2 ^ (2 * k - 2 - j)) • evenQuadricRatL k ^ j =
      ∑ j ∈ Finset.range (2 * k),
        ((-1 : ℚ) ^ j * (((j + 1 : ℚ) - 2 * k) * (2 : ℚ) ^ (2 * (k : ℤ) - 2 - (j : ℤ)))) •
          evenQuadricRatL k ^ j := by
    rw [show Finset.range (2 * k) = Finset.range ((2 * k - 1) + 1) by congr 1; omega,
      Finset.sum_range_succ]
    have hlast : (((2 * k - 1 : ℕ) : ℚ) + 1 - 2 * k) = 0 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hlast, zero_mul, mul_zero, zero_smul, add_zero]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj; rw [← Int.cast_smul_eq_zsmul ℚ]; congr 1; push_cast
    rw [← zpow_natCast (2 : ℚ),
      show ((2 * k - 2 - j : ℕ) : ℤ) = 2 * (k : ℤ) - 2 - (j : ℤ) by omega]
    ring
  rw [hsq, hlin, hsum_cast, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← add_smul, show 2 * ((k : ℤ) - 1) - (j : ℤ) = 2 * (k : ℤ) - 2 - (j : ℤ) by omega]
  congr 1; ring

private lemma evenQuadricRatL_pow_mem_span {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    evenQuadricRatL k ^ n ∈
      Submodule.span ℤ (Set.range (evenQuadricBasisVec (2 * k) (evenQuadricRatL k)
        (evenQuadricRatX k))) := by
  set sp := Submodule.span ℤ (Set.range (evenQuadricBasisVec (2 * k) (evenQuadricRatL k)
    (evenQuadricRatX k)))
  by_cases hn : n < 2 * k - 1
  · rw [← evenQuadricBasisVec_of_lt (m := 2 * k) (L := evenQuadricRatL k)
      (X := evenQuadricRatX k) (i := ⟨n, by omega⟩) (by dsimp; omega)]
    exact Submodule.subset_span ⟨⟨n, by omega⟩, rfl⟩
  · by_cases hn' : n = 2 * k - 1
    · subst hn'
      have hSX := evenQuadricRatX_eq_sum_zsmul k
      rw [show Finset.range (2 * k) = Finset.range ((2 * k - 1) + 1) by congr 1; omega,
        Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one,
        (show Odd (2 * k - 1) from ⟨k - 1, by omega⟩).neg_one_pow, neg_one_smul] at hSX
      have hLlast : evenQuadricRatL k ^ (2 * k - 1) =
          (∑ j ∈ Finset.range (2 * k - 1),
            ((-1 : ℤ) ^ j * (2 : ℤ) ^ (2 * k - 1 - j)) • evenQuadricRatL k ^ j) -
            ((2 : ℤ) ^ k) • evenQuadricRatX k := by
        have h1 : ∑ j ∈ Finset.range (2 * k - 1),
            ((-1 : ℚ) ^ j * (2 : ℚ) ^ (2 * k - 1 - j)) • evenQuadricRatL k ^ j =
            ∑ j ∈ Finset.range (2 * k - 1),
              ((-1 : ℤ) ^ j * (2 : ℤ) ^ (2 * k - 1 - j)) • evenQuadricRatL k ^ j :=
          Finset.sum_congr rfl fun j _ ↦ by rw [← Int.cast_smul_eq_zsmul ℚ]; push_cast; rfl
        have h2 : (2 : ℚ) ^ k • evenQuadricRatX k = ((2 : ℤ) ^ k) • evenQuadricRatX k := by
          rw [← Int.cast_smul_eq_zsmul ℚ]; push_cast; rfl
        rw [h1, h2] at hSX; exact eq_sub_of_add_eq' (by rw [hSX]; abel)
      rw [hLlast]
      refine Submodule.sub_mem sp (Submodule.sum_mem sp fun j hj ↦ Submodule.smul_mem sp _ ?_)
        (Submodule.smul_mem sp _ ?_)
      · rw [Finset.mem_range] at hj
        rw [← evenQuadricBasisVec_of_lt (m := 2 * k) (L := evenQuadricRatL k)
          (X := evenQuadricRatX k) (i := ⟨j, by omega⟩) (by dsimp; omega)]
        exact Submodule.subset_span ⟨⟨j, by omega⟩, rfl⟩
      · rw [← evenQuadricBasisVec_last (by omega : 0 < 2 * k)
          (evenQuadricRatL k) (evenQuadricRatX k)]
        exact Submodule.subset_span ⟨⟨2 * k - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩, rfl⟩
    · have h0 : evenQuadricRatL k ^ n = 0 := by
        rw [← Nat.add_sub_cancel' (by omega : 2 * k ≤ n), pow_add, evenQuadricRatL_pow, zero_mul]
      rw [h0]; exact Submodule.zero_mem sp

/-- The canonical integral `K`-theory ring of a `(2k - 1)`-dimensional smooth complex quadric
(`m = 2k`, `k ≥ 2`), realized as `Subring.closure {L, X}` inside `EvenQuadricRatAlg k`. -/
noncomputable def EvenQuadricKRing (k : ℕ) : Subring (EvenQuadricRatAlg k) :=
  Subring.closure ({evenQuadricRatL k, evenQuadricRatX k} : Set (EvenQuadricRatAlg k))

/-- The nilpotent hyperplane generator `L = 𝒪(1) - 1` inside `EvenQuadricKRing k`. -/
noncomputable def evenQuadricL (k : ℕ) : EvenQuadricKRing k :=
  ⟨evenQuadricRatL k, Subring.subset_closure (by simp)⟩

/-- The spinor bundle class `X` inside `EvenQuadricKRing k`. -/
noncomputable def evenQuadricX (k : ℕ) : EvenQuadricKRing k :=
  ⟨evenQuadricRatX k, Subring.subset_closure (by simp)⟩

@[simp]
theorem coe_evenQuadricL (k : ℕ) :
    ((evenQuadricL k : EvenQuadricKRing k) : EvenQuadricRatAlg k) = evenQuadricRatL k := rfl

@[simp]
theorem coe_evenQuadricX (k : ℕ) :
    ((evenQuadricX k : EvenQuadricKRing k) : EvenQuadricRatAlg k) = evenQuadricRatX k := rfl

private theorem mem_evenQuadricKRing_iff_mem_span {k : ℕ} (hk : 2 ≤ k)
    (z : EvenQuadricRatAlg k) :
    z ∈ EvenQuadricKRing k ↔
      z ∈ Submodule.span ℤ (Set.range (evenQuadricBasisVec (2 * k) (evenQuadricRatL k)
        (evenQuadricRatX k))) := by
  set sp := Submodule.span ℤ (Set.range (evenQuadricBasisVec (2 * k) (evenQuadricRatL k)
    (evenQuadricRatX k)))
  have h1 : (1 : EvenQuadricRatAlg k) ∈ sp := by simpa using evenQuadricRatL_pow_mem_span hk 0
  have hX_mem : evenQuadricRatX k ∈ sp := by
    rw [← evenQuadricBasisVec_last (by omega : 0 < 2 * k) (evenQuadricRatL k) (evenQuadricRatX k)]
    exact Submodule.subset_span ⟨⟨2 * k - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩, rfl⟩
  have hL_mul_sp : ∀ w ∈ sp, evenQuadricRatL k * w ∈ sp := fun w hw ↦ by
    induction hw using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨i, rfl⟩
      by_cases hi : i.1 + 1 < 2 * k
      · rw [evenQuadricBasisVec_of_lt hi, ← pow_succ']
        exact evenQuadricRatL_pow_mem_span hk (i.1 + 1)
      · rw [show evenQuadricBasisVec (2 * k) (evenQuadricRatL k) (evenQuadricRatX k) i =
          evenQuadricRatX k by simp [evenQuadricBasisVec, hi], evenQuadricRatL_mul_X k,
          show (2 : EvenQuadricRatAlg k) ^ k = ((2 : ℤ) ^ k) • (1 : EvenQuadricRatAlg k) by
            rw [zsmul_eq_mul, mul_one]; push_cast; rfl,
          show 2 * evenQuadricRatX k = (2 : ℤ) • evenQuadricRatX k by rw [zsmul_eq_mul]; norm_cast]
        exact Submodule.sub_mem sp (Submodule.smul_mem sp _ h1) (Submodule.smul_mem sp _ hX_mem)
    | zero => rw [mul_zero]; exact Submodule.zero_mem sp
    | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem sp hx hy
    | smul a x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem sp a hx
  have hL_pow_mul_sp : ∀ n : ℕ, ∀ w ∈ sp, evenQuadricRatL k ^ n * w ∈ sp := fun n ↦ by
    induction n with
    | zero => intro w hw; simpa using hw
    | succ n ih => intro w hw; rw [pow_succ', mul_assoc]; exact hL_mul_sp _ (ih w hw)
  have hX_mul_sp : ∀ w ∈ sp, evenQuadricRatX k * w ∈ sp := fun w hw ↦ by
    induction hw using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨i, rfl⟩
      by_cases hi : i.1 + 1 < 2 * k
      · rw [evenQuadricBasisVec_of_lt (m := 2 * k) (L := evenQuadricRatL k)
          (X := evenQuadricRatX k) hi]
        rw [mul_comm (evenQuadricRatX k)]
        exact hL_pow_mul_sp i.1 _ hX_mem
      · rw [show evenQuadricBasisVec (2 * k) (evenQuadricRatL k) (evenQuadricRatX k) i =
          evenQuadricRatX k by simp [evenQuadricBasisVec, hi], ← sq, evenQuadricRatX_sq k hk]
        exact Submodule.add_mem sp (Submodule.smul_mem sp _ hX_mem)
          (Submodule.sum_mem sp fun j _ ↦
            Submodule.smul_mem sp _ (evenQuadricRatL_pow_mem_span hk j))
    | zero => rw [mul_zero]; exact Submodule.zero_mem sp
    | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem sp hx hy
    | smul a x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem sp a hx
  let spSubring : Subring (EvenQuadricRatAlg k) :=
    { carrier := sp, zero_mem' := Submodule.zero_mem sp, one_mem' := h1,
      add_mem' := Submodule.add_mem sp, neg_mem' := Submodule.neg_mem sp,
      mul_mem' := fun {a b} ha hb ↦ by
        induction ha using Submodule.span_induction with
        | mem x hx =>
          rcases hx with ⟨i, rfl⟩
          by_cases hi : i.1 + 1 < 2 * k
          · rw [evenQuadricBasisVec_of_lt hi]; exact hL_pow_mul_sp i.1 b hb
          · rw [show evenQuadricBasisVec (2 * k) (evenQuadricRatL k) (evenQuadricRatX k) i =
              evenQuadricRatX k by simp [evenQuadricBasisVec, hi]]; exact hX_mul_sp b hb
        | zero => rw [zero_mul]; exact Submodule.zero_mem sp
        | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem sp hx hy
        | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem sp c hx }
  constructor
  · intro hz
    have hle : EvenQuadricKRing k ≤ spSubring := by
      rw [EvenQuadricKRing, Subring.closure_le]
      rintro y (rfl | rfl)
      · have hL1 : evenQuadricRatL k ∈ sp := by
          simpa only [pow_one] using evenQuadricRatL_pow_mem_span hk 1
        exact hL1
      · exact hX_mem
    exact hle hz
  · intro hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨i, rfl⟩
      by_cases hi : i.1 + 1 < 2 * k
      · rw [evenQuadricBasisVec_of_lt hi]; exact pow_mem (Subring.subset_closure (by simp)) i.1
      · rw [show evenQuadricBasisVec (2 * k) (evenQuadricRatL k) (evenQuadricRatX k) i =
          evenQuadricRatX k by simp [evenQuadricBasisVec, hi]]
        exact Subring.subset_closure (by simp)
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul c x _ hx => exact zsmul_mem hx c

private theorem linearIndependent_evenQuadricRat {k : ℕ} (hk : 2 ≤ k) :
    LinearIndependent ℚ (evenQuadricBasisVec (2 * k) (evenQuadricRatL k) (evenQuadricRatX k)) := by
  have hpb_li := linearIndependent_polyModX_pow (2 * k)
  let lastIdx : Fin (2 * k) := ⟨2 * k - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩
  have hnot_lt : ¬ (lastIdx.1 + 1 < 2 * k) := by dsimp [lastIdx]; omega
  rw [linearIndependent_iff']; intro s g hg i hi
  let g' : Fin (2 * k) → ℚ := fun j ↦ if j ∈ s then g j else 0
  have hg' : ∑ j : Fin (2 * k), g' j • evenQuadricBasisVec (2 * k) (evenQuadricRatL k)
      (evenQuadricRatX k) j = 0 := by
    have hs1 : ∑ j : Fin (2 * k), g' j • evenQuadricBasisVec (2 * k) (evenQuadricRatL k)
        (evenQuadricRatX k) j = ∑ j ∈ s, g' j • evenQuadricBasisVec (2 * k) (evenQuadricRatL k)
          (evenQuadricRatX k) j := by
      symm; refine Finset.sum_subset (Finset.subset_univ s) fun j _ hj ↦ ?_; simp [g', hj]
    have hs2 : ∑ j ∈ s, g' j • evenQuadricBasisVec (2 * k) (evenQuadricRatL k)
        (evenQuadricRatX k) j = ∑ j ∈ s, g j • evenQuadricBasisVec (2 * k) (evenQuadricRatL k)
          (evenQuadricRatX k) j := Finset.sum_congr rfl fun j hj ↦ by simp [g', hj]
    rw [hs1, hs2, hg]
  let c' : Fin (2 * k) → ℚ := fun j ↦
    (if j.1 + 1 < 2 * k then g' j else 0) +
      g' lastIdx * ((-1 : ℚ) ^ j.1 * (2 : ℚ) ^ ((k : ℤ) - 1 - (j.1 : ℤ)))
  have hsum_c' : ∑ j : Fin (2 * k), c' j • evenQuadricRatL k ^ j.1 = 0 := by
    have hsplit : ∑ j : Fin (2 * k), g' j • evenQuadricBasisVec (2 * k) (evenQuadricRatL k)
        (evenQuadricRatX k) j =
        (∑ j : Fin (2 * k), (if j.1 + 1 < 2 * k then g' j else 0) • evenQuadricRatL k ^ j.1) +
          g' lastIdx • evenQuadricRatX k := by
      have hlast : ∀ j : Fin (2 * k),
          g' j • evenQuadricBasisVec (2 * k) (evenQuadricRatL k) (evenQuadricRatX k) j =
            (if j.1 + 1 < 2 * k then g' j else 0) • evenQuadricRatL k ^ j.1 +
              if j = lastIdx then g' j • evenQuadricRatX k else 0 := fun j ↦ by
        have := j.isLt; by_cases hj : j.1 + 1 < 2 * k
        · have hne : j ≠ lastIdx := fun heq ↦ by
            have := congrArg Fin.val heq; dsimp [lastIdx] at this; omega
          simp [hj, hne]
        · have heq : j = lastIdx := Fin.ext (by dsimp [lastIdx]; omega)
          subst heq; rw [evenQuadricBasisVec_last (by omega)]; simp [hnot_lt]
      simp_rw [hlast, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hc'_eq : ∑ j : Fin (2 * k), c' j • evenQuadricRatL k ^ j.1 =
        (∑ j : Fin (2 * k), (if j.1 + 1 < 2 * k then g' j else 0) • evenQuadricRatL k ^ j.1) +
          g' lastIdx • evenQuadricRatX k := by
      simp only [c', add_smul, Finset.sum_add_distrib]; congr 1
      rw [evenQuadricRatX, ← Fin.sum_univ_eq_sum_range, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [smul_smul]
    rw [hc'_eq, ← hsplit, hg']
  have hc'_zero := fun j ↦
    (linearIndependent_iff'.mp hpb_li) Finset.univ c' hsum_c' j (Finset.mem_univ j)
  have hlast_c := hc'_zero lastIdx
  simp only [c', hnot_lt, ite_false, zero_add] at hlast_c
  have hglast : g' lastIdx = 0 := eq_zero_of_ne_zero_of_mul_right_eq_zero
    (mul_ne_zero (pow_ne_zero _ (by norm_num)) (zpow_ne_zero _ (by norm_num))) hlast_c
  have := i.isLt; by_cases hi_lt : i.1 + 1 < 2 * k
  · have hic := hc'_zero i; simp only [c', hi_lt, ite_true, hglast, zero_mul, add_zero] at hic
    simpa [g', hi] using hic
  · have heq : i = lastIdx := Fin.ext (by dsimp [lastIdx]; omega)
    rw [heq] at hi ⊢; simpa [g', hi] using hglast

/-- The canonical integral quadric model `EvenQuadricKRing k` satisfies `IsEvenQuadricKBasis` for
every `k ≥ 2` (`m = 2k ≥ 4`). -/
theorem isEvenQuadricKBasis_evenQuadricKRing {k : ℕ} (hk : 2 ≤ k) :
    IsEvenQuadricKBasis (2 * k) (1 + evenQuadricL k) (evenQuadricX k) := by
  have hsubL : (1 + evenQuadricL k) - 1 = evenQuadricL k := by ring
  have hmap : ((EvenQuadricKRing k).subtype.toIntLinearMap ∘
      evenQuadricBasisVec (2 * k) (evenQuadricL k) (evenQuadricX k)) =
      evenQuadricBasisVec (2 * k) (evenQuadricRatL k) (evenQuadricRatX k) := by
    funext i; have := i.isLt; by_cases hi : i.1 + 1 < 2 * k
    · simp [evenQuadricBasisVec_of_lt hi]
    · have heq : i = ⟨2 * k - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ := Fin.ext (by dsimp; omega)
      dsimp only [Function.comp_apply]
      rw [heq, evenQuadricBasisVec_last (by omega), evenQuadricBasisVec_last (by omega)]; rfl
  refine ⟨⟨k, by omega⟩, by omega, ?_, ?_, ?_, ?_⟩
  · rw [hsubL]; ext; push_cast; exact evenQuadricRatL_pow k
  · rw [hsubL]; ext; push_cast; rw [show 2 * k / 2 = k by omega]; exact evenQuadricRatL_mul_X k
  · rw [hsubL]
    have hli := (linearIndependent_evenQuadricRat hk).restrict_scalars
      (smul_left_injective ℤ one_ne_zero)
    rw [← hmap] at hli
    exact LinearIndependent.of_comp (EvenQuadricKRing k).subtype.toIntLinearMap hli
  · rw [hsubL, eq_top_iff]; rintro ⟨z, hz⟩ _
    rw [mem_evenQuadricKRing_iff_mem_span hk] at hz
    have hms : Submodule.map (EvenQuadricKRing k).subtype.toIntLinearMap
        (Submodule.span ℤ (Set.range (evenQuadricBasisVec (2 * k) (evenQuadricL k)
          (evenQuadricX k)))) =
        Submodule.span ℤ (Set.range (evenQuadricBasisVec (2 * k) (evenQuadricRatL k)
          (evenQuadricRatX k))) := by rw [Submodule.map_span, ← Set.range_comp, hmap]
    rw [← hms] at hz; rcases hz with ⟨w, hw, hweq⟩
    have hw_eq : w = ⟨z, hz⟩ := Subtype.ext hweq
    exact hw_eq ▸ hw

/-- Evaluating any element of `EvenQuadricKRing k` (`k ≥ 2`) at `L = 0` yields an integer. -/
theorem evenQuadricKRing_eval0_int {k : ℕ} (hk : 2 ≤ k) (z : EvenQuadricKRing k) :
    ∃ n : ℤ, polyModEval0 (2 * k) (by omega) z.1 = n := by
  obtain ⟨y, hy⟩ := z; change ∃ n : ℤ, polyModEval0 (2 * k) (by omega) y = n
  rw [mem_evenQuadricKRing_iff_mem_span hk] at hy
  induction hy using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨i, rfl⟩; have := i.isLt; by_cases hi : i.1 + 1 < 2 * k
    · rw [evenQuadricBasisVec_of_lt hi, map_pow, evenQuadricRatL, polyModEval0_X]
      by_cases hi0 : i.1 = 0
      · exact ⟨1, by simp [hi0]⟩
      · exact ⟨0, by simp [zero_pow hi0]⟩
    · have heq : i = ⟨2 * k - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ := Fin.ext (by dsimp; omega)
      rw [heq, evenQuadricBasisVec_last (by omega), evenQuadricRatEval0_X k hk]
      exact ⟨2 ^ (k - 1), by push_cast; rfl⟩
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    rcases hx with ⟨a, ha⟩; rcases hy with ⟨b, hb⟩; exact ⟨a + b, by simp [ha, hb]⟩
  | smul c x _ hx => rcases hx with ⟨a, ha⟩; exact ⟨c * a, by simp [ha]⟩

/-- The canonical rank homomorphism `EvenQuadricKRing k →+* ℤ` sending `L ↦ 0` and
`X ↦ 2^(k - 1)`. -/
noncomputable def evenQuadricRankHom {k : ℕ} (hk : 2 ≤ k) : EvenQuadricKRing k →+* ℤ where
  toFun z := (polyModEval0 (2 * k) (by omega) z.1).num
  map_one' := by simp
  map_mul' x y := by
    rcases evenQuadricKRing_eval0_int hk x with ⟨a, ha⟩
    rcases evenQuadricKRing_eval0_int hk y with ⟨b, hb⟩
    have hxy : polyModEval0 (2 * k) (by omega) (x * y).1 = ((a * b : ℤ) : ℚ) := by
      rw [Subring.coe_mul, map_mul, ha, hb, Int.cast_mul]
    rw [ha, hb, hxy, Rat.num_intCast, Rat.num_intCast, Rat.num_intCast]
  map_zero' := by simp
  map_add' x y := by
    rcases evenQuadricKRing_eval0_int hk x with ⟨a, ha⟩
    rcases evenQuadricKRing_eval0_int hk y with ⟨b, hb⟩
    have hxy : polyModEval0 (2 * k) (by omega) (x + y).1 = ((a + b : ℤ) : ℚ) := by
      rw [Subring.coe_add, map_add, ha, hb, Int.cast_add]
    rw [ha, hb, hxy, Rat.num_intCast, Rat.num_intCast, Rat.num_intCast]

private theorem evenQuadricRankHom_coe_eq {k : ℕ} (hk : 2 ≤ k) (z : EvenQuadricKRing k) :
    (evenQuadricRankHom hk z : ℚ) = polyModEval0 (2 * k) (by omega) z.1 := by
  rcases evenQuadricKRing_eval0_int hk z with ⟨n, hn⟩
  dsimp [evenQuadricRankHom]; rw [hn, Rat.num_intCast]

@[simp]
theorem evenQuadricRankHom_L {k : ℕ} (hk : 2 ≤ k) : evenQuadricRankHom hk (evenQuadricL k) = 0 := by
  have h1 := evenQuadricRankHom_coe_eq hk (evenQuadricL k)
  rw [coe_evenQuadricL, evenQuadricRatL, polyModEval0_X] at h1
  exact Int.cast_injective (α := ℚ) (by simpa using h1)

@[simp]
theorem evenQuadricRankHom_X {k : ℕ} (hk : 2 ≤ k) :
    evenQuadricRankHom hk (evenQuadricX k) = 2 ^ (k - 1) := by
  have h1 := evenQuadricRankHom_coe_eq hk (evenQuadricX k)
  rw [coe_evenQuadricX, evenQuadricRatEval0_X k hk] at h1
  exact Int.cast_injective (α := ℚ) (by push_cast; exact h1)

end EvenQuadricModel


/-! ### Spin^c exterior-power recurrence elimination -/

section SpinRecurrence

/-- Elimination lemma for the $\mathrm{Spin}(m+1)/\mathrm{Spin}^c(m-1)$ exterior-power recurrence:
if $\lambda_0 = 1$, $\lambda_1 + (t + t^{-1}) = d_1$, and
$\lambda_{i+1} + (t + t^{-1}) \lambda_i + \lambda_{i-1} = d_{i+1}$ for all $i \ge 1$ with
$d_j \in \mathbb{Z}$, then every $\lambda_i$ lies in the $\mathbb{Z}$-subalgebra generated by
$t$ and $t^{-1}$. -/
theorem mem_adjoin_of_spinRecurrence {R : Type*} [CommRing R] (t tInv : R) (lam : ℕ → R)
    (d : ℕ → ℤ) (h0 : lam 0 = 1) (h1 : lam 1 + (t + tInv) = (d 1 : R))
    (hrec : ∀ i : ℕ, 1 ≤ i → lam (i + 1) + (t + tInv) * lam i + lam (i - 1) = (d (i + 1) : R)) :
    ∀ i : ℕ, lam i ∈ Algebra.adjoin ℤ ({t, tInv} : Set R) := by
  set A := Algebra.adjoin ℤ ({t, tInv} : Set R)
  have hsum : t + tInv ∈ A :=
    Subalgebra.add_mem A (Algebra.subset_adjoin (by simp)) (Algebra.subset_adjoin (by simp))
  intro i
  induction i using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · rw [h0]; exact Subalgebra.one_mem A
    · rw [eq_sub_of_add_eq h1]
      exact Subalgebra.sub_mem A (Subalgebra.intCast_mem A (d 1)) hsum
    · have hrec' := hrec (k + 1) (by omega)
      simp only [Nat.add_sub_cancel] at hrec'
      have heq : lam (k + 2) =
          ((d (k + 2) : ℤ) : R) - (t + tInv) * lam (k + 1) - lam k := by
        linear_combination hrec'
      rw [heq]
      exact Subalgebra.sub_mem A
        (Subalgebra.sub_mem A (Subalgebra.intCast_mem A (d (k + 2)))
          (Subalgebra.mul_mem A hsum (ih (k + 1) (by omega))))
        (ih k (by omega))

end SpinRecurrence

end TauCeti

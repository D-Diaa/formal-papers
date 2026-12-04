/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
public import PaperLib.AlgebraicTopology.PersistentHomology.Interleaving
public import PaperLib.AlgebraicTopology.PersistentHomology.IntervalModule

import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import Mathlib.CategoryTheory.Limits.EssentiallySmall
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

/-!
# The Zigzag Poset, Upper Half-Plane Block Extension, and Zigzag Interleaving Distance

Foundations for zigzag persistence modules (Carlsson–de Silva 2010, Botnan–Lesnick 2018)
verified under standard Lean axioms:

1. **The zigzag poset**: `PaperLib.CategoryTheory.ZigzagPoset` inside `ℤᵒᵈ × ℤ`, its equivalence
   `PaperLib.CategoryTheory.zigzagEquivInt : ZigzagPoset ≃ ℤ`, parity sink/source and covering
   laws, and order-convexity (`Set.OrdConnected`) and poset-connectivity (`Set.IsPosetConnected`)
   of integer intervals.
2. **The upper half-plane poset**: `PaperLib.CategoryTheory.UpperHalfPlane` inside `ℝᵒᵈ × ℝ`
   with its ordered additive commutative monoid structure and shift ray
   `PaperLib.CategoryTheory.upperHalfPlaneShiftRay`.
3. **Block extension functor**: pointwise left Kan extension existence into `ModuleCat.{u} R`,
   Botnan–Lesnick's colimit- and biproduct-preserving `PaperLib.CategoryTheory.blockExtension R`,
   and the natural block interval isomorphism
   `PaperLib.CategoryTheory.blockExtensionIntervalModuleIso`.
4. **Zigzag interleaving distance**: `PaperLib.CategoryTheory.zigzagInterleavingDist` with
   extended pseudometric laws and exact finite (`1 / 4`) and infinite (`⊤`) separation witnesses.

## Main definitions

* `PaperLib.CategoryTheory.ZigzagPoset`, `PaperLib.CategoryTheory.zigzagEquivInt`:
  the zigzag poset and its canonical integer parametrization.
* `PaperLib.CategoryTheory.UpperHalfPlane`, `PaperLib.CategoryTheory.upperHalfPlaneShiftRay`:
  the upper half-plane poset and its diagonal shift ray `ε ↦ (-ε, ε)`.
* `PaperLib.CategoryTheory.zigzagToRealOpReal`, `PaperLib.CategoryTheory.upperHalfPlaneInclusion`,
  `PaperLib.CategoryTheory.blockExtension`: canonical inclusions into `ℝᵒᵈ × ℝ` and the
  left Kan block extension functor.
* `PaperLib.CategoryTheory.zigzagBlock`, `PaperLib.CategoryTheory.zigzagInterleavingDist`:
  upper half-plane block regions and the extended zigzag interleaving distance.

## Main results

* `PaperLib.CategoryTheory.ZigzagPoset.le_iff_toInt`,
  `PaperLib.CategoryTheory.ZigzagPoset.isMax_iff_even`,
  `PaperLib.CategoryTheory.ZigzagPoset.isMin_iff_odd`,
  `PaperLib.CategoryTheory.ZigzagPoset.ofInt_covBy_of_odd`,
  `PaperLib.CategoryTheory.ZigzagPoset.isPosetConnected_ofInt_Icc`:
  order, parity, covering, and connectivity properties of `ZigzagPoset`.
* `PaperLib.CategoryTheory.blockExtensionBiprodIso`,
  `PaperLib.CategoryTheory.blockExtensionSigmaIso`,
  `PaperLib.CategoryTheory.blockExtensionIntervalModuleIso`:
  colimit/biproduct preservation and interval-module block formulas.
* `PaperLib.CategoryTheory.zigzagInterleavingDist_eq_zero_of_iso`,
  `PaperLib.CategoryTheory.zigzagInterleavingDist_comm`,
  `PaperLib.CategoryTheory.zigzagInterleavingDist_triangle`,
  `PaperLib.CategoryTheory.zigzagInterleavingDist_intervalModule_source_pair`,
  `PaperLib.CategoryTheory.zigzagInterleavingDist_intervalModule_sink_source`:
  extended pseudometric laws and exact separation witnesses.

## References

* M. B. Botnan and M. Lesnick, *Algebraic stability of zigzag persistence modules*,
  Algebraic & Geometric Topology 18 (2018), no. 6, 3133–3204,
  `doi:10.2140/agt.2018.18.3133`, `arXiv:1604.00655`.
* G. Carlsson and V. de Silva, *Zigzag persistence*,
  Foundations of Computational Mathematics 10 (2010), no. 4, 367–405,
  `doi:10.1007/s10208-010-9066-0`.
* E. Riehl, *Category Theory in Context*, Dover Publications, 2017, `ISBN 048680903X`.
-/

public section

open scoped NNReal ENNReal
open _root_.CategoryTheory
open _root_.CategoryTheory.Limits

universe w w' v₁ v₂ u

namespace PaperLib.CategoryTheory

section ZigzagPosetSection

/-- The zigzag poset `ℤ_ZZ` inside `ℤᵒᵈ × ℤ`: pairs `(i, j)` with `j = i` or `j = i - 1`,
equipped with the partial order `p ≤ q ↔ q.fstInt ≤ p.fstInt ∧ p.sndInt ≤ q.sndInt`. -/
@[ext]
structure ZigzagPoset : Type where
  /-- First integer coordinate `i` of `(i, j) ∈ ℤ_ZZ` (contravariant in the poset order). -/
  fstInt : ℤ
  /-- Second integer coordinate `j` of `(i, j) ∈ ℤ_ZZ` (covariant in the poset order). -/
  sndInt : ℤ
  /-- Zigzag adjacency condition: `sndInt = fstInt` or `sndInt = fstInt - 1`. -/
  sndInt_eq_or' : sndInt = fstInt ∨ sndInt = fstInt - 1

namespace ZigzagPoset

/-- Every point `p : ZigzagPoset` satisfies `p.sndInt = p.fstInt` or `p.sndInt = p.fstInt - 1`. -/
theorem sndInt_eq_or (p : ZigzagPoset) : p.sndInt = p.fstInt ∨ p.sndInt = p.fstInt - 1 :=
  p.sndInt_eq_or'

/-- Coordinate inequality `p.sndInt ≤ p.fstInt` for every `p : ZigzagPoset`. -/
theorem sndInt_le_fstInt (p : ZigzagPoset) : p.sndInt ≤ p.fstInt :=
  p.sndInt_eq_or.elim (fun h ↦ by omega) (fun h ↦ by omega)

/-- Decidable equality on `ZigzagPoset`. -/
instance instDecidableEq : DecidableEq ZigzagPoset := fun a b ↦
  decidable_of_iff (a.fstInt = b.fstInt ∧ a.sndInt = b.sndInt) ZigzagPoset.ext_iff.symm

/-- Partial order on `ZigzagPoset` inherited from `ℤᵒᵈ × ℤ`. -/
instance instPartialOrder : PartialOrder ZigzagPoset :=
  PartialOrder.lift (fun p : ZigzagPoset ↦ (OrderDual.toDual p.fstInt, p.sndInt))
    fun _ _ h ↦ by
      ext
      · exact OrderDual.toDual_inj.mp (congrArg Prod.fst h)
      · exact congrArg Prod.snd h

/-- `ZigzagPoset` is inhabited by `(0, 0)`. -/
instance instInhabited : Inhabited ZigzagPoset := ⟨⟨0, 0, Or.inl rfl⟩⟩

/-- Order characterization on `ZigzagPoset`: `p ≤ q ↔ q.fstInt ≤ p.fstInt ∧ p.sndInt ≤ q.sndInt`. -/
@[grind =]
theorem le_iff {p q : ZigzagPoset} :
    p ≤ q ↔ q.fstInt ≤ p.fstInt ∧ p.sndInt ≤ q.sndInt :=
  Iff.rfl

/-- Contravariance of `fstInt` along `≤` in `ZigzagPoset`. -/
theorem fstInt_le_of_le {p q : ZigzagPoset} (hpq : p ≤ q) : q.fstInt ≤ p.fstInt :=
  (le_iff.mp hpq).1

/-- Covariance of `sndInt` along `≤` in `ZigzagPoset`. -/
theorem sndInt_le_of_le {p q : ZigzagPoset} (hpq : p ≤ q) : p.sndInt ≤ q.sndInt :=
  (le_iff.mp hpq).2

/-- Canonical integer index `toInt p = p.fstInt + p.sndInt`. -/
def toInt (p : ZigzagPoset) : ℤ := p.fstInt + p.sndInt

/-- Equation expressing `ZigzagPoset.toInt` in terms of coordinates. -/
theorem toInt_eq (p : ZigzagPoset) : p.toInt = p.fstInt + p.sndInt := by rfl

/-- Canonical integer embedding `ofInt k` sending `k : ℤ` to `(k - k / 2, k / 2)`. -/
def ofInt (k : ℤ) : ZigzagPoset := ⟨k - k / 2, k / 2, by omega⟩

/-- First coordinate of `ZigzagPoset.ofInt k`. -/
@[simp, grind =]
theorem fstInt_ofInt (k : ℤ) : (ofInt k).fstInt = k - k / 2 := by rfl

/-- Second coordinate of `ZigzagPoset.ofInt k`. -/
@[simp, grind =]
theorem sndInt_ofInt (k : ℤ) : (ofInt k).sndInt = k / 2 := by rfl

/-- Right inverse `(ofInt k).toInt = k`. -/
@[simp]
theorem toInt_ofInt (k : ℤ) : (ofInt k).toInt = k := by
  rw [toInt_eq, fstInt_ofInt, sndInt_ofInt]
  omega

/-- Left inverse `ofInt p.toInt = p`. -/
@[simp]
theorem ofInt_toInt (p : ZigzagPoset) : ofInt p.toInt = p := by
  rcases p.sndInt_eq_or with h | h <;> ext <;>
    simp only [fstInt_ofInt, sndInt_ofInt, toInt_eq] <;> omega

/-- Injectivity of `ZigzagPoset.ofInt`. -/
theorem ofInt_injective : Function.Injective ofInt := fun _ _ h ↦ by
  simpa only [toInt_ofInt] using congrArg toInt h

/-- Monotonicity of `k ↦ (ofInt k).fstInt`. -/
theorem fstInt_ofInt_mono : Monotone (fun k ↦ (ofInt k).fstInt) := fun _ _ _ ↦ by
  simp only [fstInt_ofInt]
  omega

/-- Monotonicity of `k ↦ (ofInt k).sndInt`. -/
theorem sndInt_ofInt_mono : Monotone (fun k ↦ (ofInt k).sndInt) := fun _ _ _ ↦ by
  simp only [sndInt_ofInt]
  omega

end ZigzagPoset

/-- Explicit bijection `ZigzagPoset ≃ ℤ` given by `p ↦ p.fstInt + p.sndInt`. -/
def zigzagEquivInt : ZigzagPoset ≃ ℤ :=
  ⟨ZigzagPoset.toInt, ZigzagPoset.ofInt, ZigzagPoset.ofInt_toInt, ZigzagPoset.toInt_ofInt⟩

/-- Forward evaluation of `zigzagEquivInt`. -/
@[simp, grind =]
theorem zigzagEquivInt_apply (p : ZigzagPoset) : zigzagEquivInt p = p.toInt := by rfl

/-- Inverse evaluation of `zigzagEquivInt`. -/
@[simp, grind =]
theorem zigzagEquivInt_symm_apply (k : ℤ) :
    zigzagEquivInt.symm k = ZigzagPoset.ofInt k := by rfl

namespace ZigzagPoset

/-- `ZigzagPoset` is countable. -/
instance instCountable : Countable ZigzagPoset := Countable.of_equiv ℤ zigzagEquivInt.symm

/-- Parity-based characterization of `p ≤ q` in `ZigzagPoset` via `toInt`. -/
theorem le_iff_toInt {p q : ZigzagPoset} :
    p ≤ q ↔ p = q ∨ (Odd p.toInt ∧ (q.toInt = p.toInt - 1 ∨ q.toInt = p.toInt + 1)) := by
  rw [le_iff]
  have hp := p.sndInt_eq_or
  have hq := q.sndInt_eq_or
  refine ⟨fun ⟨_, _⟩ ↦ ?_, ?_⟩
  · rcases Int.even_or_odd p.toInt with ⟨m, hm⟩ | ⟨m, hm⟩ <;> rw [toInt_eq p] at hm
    · exact Or.inl (ZigzagPoset.ext (by omega) (by omega))
    · rcases (by rw [toInt_eq q]; omega :
          q.toInt = 2 * m ∨ q.toInt = 2 * m + 1 ∨ q.toInt = 2 * m + 2) with h | h | h
      · exact Or.inr ⟨⟨m, hm⟩, Or.inl (by rw [toInt_eq p]; omega)⟩
      · rw [toInt_eq q] at h
        exact Or.inl (ZigzagPoset.ext (by omega) (by omega))
      · exact Or.inr ⟨⟨m, hm⟩, Or.inr (by rw [toInt_eq p]; omega)⟩
  · rintro (rfl | ⟨⟨m, hm⟩, h | h⟩)
    · exact ⟨le_rfl, le_rfl⟩
    all_goals
      rw [toInt_eq p] at hm h
      rw [toInt_eq q] at h
      exact ⟨by omega, by omega⟩

/-- Every even-indexed element `p` is maximal: `p ≤ q` implies `p = q`. -/
theorem eq_of_le_of_even {p q : ZigzagPoset} (hp : Even p.toInt) (hpq : p ≤ q) : p = q :=
  (le_iff_toInt.mp hpq).elim id fun ⟨ho, _⟩ ↦ (Int.not_even_iff_odd.mpr ho hp).elim

/-- Every odd-indexed element `q` is minimal: `p ≤ q` implies `p = q`. -/
theorem eq_of_le_of_odd_right {p q : ZigzagPoset} (hq : Odd q.toInt) (hpq : p ≤ q) : p = q := by
  rcases le_iff_toInt.mp hpq with rfl | ⟨⟨_, hm⟩, h | h⟩
  · rfl
  all_goals
    obtain ⟨_, hn⟩ := hq
    omega

/-- An element `p : ZigzagPoset` is maximal iff `Even p.toInt`. -/
theorem isMax_iff_even {p : ZigzagPoset} : IsMax p ↔ Even p.toInt := by
  refine ⟨fun hp ↦ ?_, fun hp _ hpq ↦ (eq_of_le_of_even hp hpq).ge⟩
  by_contra hne
  have hle : p ≤ ofInt (p.toInt + 1) :=
    le_iff_toInt.mpr (Or.inr ⟨Int.not_even_iff_odd.mp hne, Or.inr (toInt_ofInt _)⟩)
  have h1 := congrArg toInt (le_antisymm hle (hp hle))
  rw [toInt_ofInt] at h1
  omega

/-- An element `p : ZigzagPoset` is minimal iff `Odd p.toInt`. -/
theorem isMin_iff_odd {p : ZigzagPoset} : IsMin p ↔ Odd p.toInt := by
  refine ⟨fun hp ↦ ?_, fun hq _ hpq ↦ (eq_of_le_of_odd_right hq hpq).ge⟩
  by_contra hno
  obtain ⟨m, hm⟩ := Int.not_odd_iff_even.mp hno
  have hle : ofInt (p.toInt - 1) ≤ p := le_iff_toInt.mpr
    (Or.inr ⟨by rw [toInt_ofInt]; exact ⟨m - 1, by omega⟩, Or.inr (by rw [toInt_ofInt]; omega)⟩)
  have h1 := congrArg toInt (le_antisymm (hp hle) hle)
  rw [toInt_ofInt] at h1
  omega

/-- For odd `k`, `ofInt k ≤ ofInt (k - 1)`. -/
theorem ofInt_le_ofInt_pred_of_odd {k : ℤ} (hk : Odd k) : ofInt k ≤ ofInt (k - 1) :=
  le_iff_toInt.mpr (Or.inr ⟨by rwa [toInt_ofInt], Or.inl (by rw [toInt_ofInt, toInt_ofInt])⟩)

/-- For odd `k`, `ofInt k ≤ ofInt (k + 1)`. -/
theorem ofInt_le_ofInt_succ_of_odd {k : ℤ} (hk : Odd k) : ofInt k ≤ ofInt (k + 1) :=
  le_iff_toInt.mpr (Or.inr ⟨by rwa [toInt_ofInt], Or.inr (by rw [toInt_ofInt, toInt_ofInt])⟩)

/-- In `ZigzagPoset`, the covering relation `p ⋖ q` coincides with strict order `p < q`. -/
theorem covBy_iff_lt {p q : ZigzagPoset} : p ⋖ q ↔ p < q := by
  refine ⟨CovBy.lt, fun hlt ↦ ⟨hlt, fun r hr1 hr2 ↦ ?_⟩⟩
  rcases le_iff_toInt.mp hlt.le with rfl | ⟨⟨m, _⟩, _⟩
  · exact hlt.ne rfl
  rcases le_iff_toInt.mp hr1.le with rfl | ⟨_, h | h⟩
  · exact hr1.ne rfl
  · exact hr2.ne (eq_of_le_of_even ⟨m, by omega⟩ hr2.le)
  · exact hr2.ne (eq_of_le_of_even ⟨m + 1, by omega⟩ hr2.le)

/-- For odd `k`, `ofInt k` is covered by `ofInt (k - 1)` and `ofInt (k + 1)`. -/
theorem ofInt_covBy_of_odd {k : ℤ} (hk : Odd k) :
    ofInt k ⋖ ofInt (k - 1) ∧ ofInt k ⋖ ofInt (k + 1) :=
  ⟨covBy_iff_lt.mpr (lt_of_le_of_ne (ofInt_le_ofInt_pred_of_odd hk)
      (ne_of_apply_ne toInt (by rw [toInt_ofInt, toInt_ofInt]; omega))),
    covBy_iff_lt.mpr (lt_of_le_of_ne (ofInt_le_ofInt_succ_of_odd hk)
      (ne_of_apply_ne toInt (by rw [toInt_ofInt, toInt_ofInt]; omega)))⟩

/-- Every subset `S ⊆ ZigzagPoset` is automatically order-convex (`Set.OrdConnected`). -/
theorem ordConnected_of_subset (S : Set ZigzagPoset) : S.OrdConnected :=
  ⟨fun _ hx _ hy r hr ↦ (Int.even_or_odd r.toInt).elim
    (fun he ↦ by rwa [eq_of_le_of_even he hr.2])
    (fun ho ↦ by rwa [← eq_of_le_of_odd_right ho hr.1])⟩

/-- Any integer interval `ofInt '' Set.Icc a b` is order-convex in `ZigzagPoset`. -/
instance instOrdConnectedOfIntIcc (a b : ℤ) : (ofInt '' Set.Icc a b).OrdConnected :=
  ordConnected_of_subset _

private lemma eqvGen_ofInt_Icc {a b i j : ℤ} (hij : i ≤ j)
    (hi : i ∈ Set.Icc a b) (hj : j ∈ Set.Icc a b) :
    Relation.EqvGen (fun x y : (ofInt '' Set.Icc a b) ↦ (x : ZigzagPoset) ≤ y)
      ⟨ofInt i, ⟨i, hi, rfl⟩⟩ ⟨ofInt j, ⟨j, hj, rfl⟩⟩ := by
  induction n : (j - i).toNat generalizing j with
  | zero =>
    obtain rfl : i = j := by omega
    exact Relation.EqvGen.refl _
  | succ m ih =>
    have hij' : i ≤ j - 1 := by omega
    have hj1 : j - 1 ∈ Set.Icc a b := ⟨hi.1.trans hij', (by omega : j - 1 ≤ j).trans hj.2⟩
    refine Relation.EqvGen.trans _ ⟨ofInt (j - 1), ⟨j - 1, hj1, rfl⟩⟩ _ (ih hij' hj1 (by omega)) ?_
    exact (Int.even_or_odd (j - 1)).elim
      (fun ⟨k, _⟩ ↦ Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _
        (ofInt_le_ofInt_pred_of_odd ⟨k, by omega⟩)))
      (fun ho ↦ Relation.EqvGen.rel _ _
        (by simpa only [sub_add_cancel] using ofInt_le_ofInt_succ_of_odd ho))

/-- Whenever `a ≤ b`, `ofInt '' Set.Icc a b` is poset-connected in `ZigzagPoset`. -/
theorem isPosetConnected_ofInt_Icc {a b : ℤ} (hab : a ≤ b) :
    PaperLib.Set.IsPosetConnected (ofInt '' Set.Icc a b) := by
  refine PaperLib.Set.isPosetConnected_iff.mpr ⟨⟨ofInt a, a, ⟨le_rfl, hab⟩, rfl⟩, ?_⟩
  rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
  exact (le_total i j).elim (fun h ↦ eqvGen_ofInt_Icc h hi hj)
    (fun h ↦ Relation.EqvGen.symm _ _ (eqvGen_ofInt_Icc h hj hi))

/-- `ofInt '' Set.Icc a b` is poset-connected iff `a ≤ b`. -/
theorem isPosetConnected_ofInt_Icc_iff {a b : ℤ} :
    PaperLib.Set.IsPosetConnected (ofInt '' Set.Icc a b) ↔ a ≤ b :=
  ⟨fun h ↦ by obtain ⟨_, ⟨_, hk, rfl⟩⟩ := h.nonempty; exact hk.1.trans hk.2,
    isPosetConnected_ofInt_Icc⟩

end ZigzagPoset

end ZigzagPosetSection

section UpperHalfPlaneSection

/-- The upper half-plane poset `ℝ_U = {(x, y) ∈ ℝᵒᵈ × ℝ | x ≤ y}`, equipped with the partial
order `u ≤ v ↔ v.fstReal ≤ u.fstReal ∧ u.sndReal ≤ v.sndReal`. -/
@[ext]
structure UpperHalfPlane : Type where
  /-- Left coordinate `x` of `(x, y) ∈ ℝ_U` (contravariant in the poset order). -/
  fstReal : ℝ
  /-- Right coordinate `y` of `(x, y) ∈ ℝ_U` (covariant in the poset order). -/
  sndReal : ℝ
  /-- Upper half-plane condition `fstReal ≤ sndReal`. -/
  fstReal_le_sndReal' : fstReal ≤ sndReal

namespace UpperHalfPlane

/-- Coordinate inequality `u.fstReal ≤ u.sndReal` on `UpperHalfPlane`. -/
theorem fstReal_le_sndReal (u : UpperHalfPlane) : u.fstReal ≤ u.sndReal :=
  u.fstReal_le_sndReal'

/-- Partial order on `UpperHalfPlane` inherited from `ℝᵒᵈ × ℝ`. -/
instance instPartialOrder : PartialOrder UpperHalfPlane :=
  PartialOrder.lift (fun u : UpperHalfPlane ↦ (OrderDual.toDual u.fstReal, u.sndReal))
    fun _ _ h ↦ by
      ext
      · exact OrderDual.toDual_inj.mp (congrArg Prod.fst h)
      · exact congrArg Prod.snd h

/-- Order characterization on `UpperHalfPlane`:
`u ≤ v ↔ v.fstReal ≤ u.fstReal ∧ u.sndReal ≤ v.sndReal`. -/
@[grind =]
theorem le_iff {u v : UpperHalfPlane} :
    u ≤ v ↔ v.fstReal ≤ u.fstReal ∧ u.sndReal ≤ v.sndReal :=
  Iff.rfl

/-- Contravariance of `fstReal` along `≤` in `UpperHalfPlane`. -/
theorem fstReal_le_of_le {u v : UpperHalfPlane} (huv : u ≤ v) : v.fstReal ≤ u.fstReal :=
  (le_iff.mp huv).1

/-- Covariance of `sndReal` along `≤` in `UpperHalfPlane`. -/
theorem sndReal_le_of_le {u v : UpperHalfPlane} (huv : u ≤ v) : u.sndReal ≤ v.sndReal :=
  (le_iff.mp huv).2

/-- Additive commutative monoid structure on `UpperHalfPlane` under coordinatewise addition. -/
instance instAddCommMonoid : AddCommMonoid UpperHalfPlane where
  zero := ⟨0, 0, le_rfl⟩
  add u v := ⟨u.fstReal + v.fstReal, u.sndReal + v.sndReal,
    add_le_add u.fstReal_le_sndReal' v.fstReal_le_sndReal'⟩
  nsmul n u := ⟨n • u.fstReal, n • u.sndReal, nsmul_le_nsmul_right u.fstReal_le_sndReal' n⟩
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  add_comm _ _ := by ext <;> exact add_comm _ _
  nsmul_zero _ := by ext <;> exact zero_nsmul _
  nsmul_succ _ _ := by ext <;> exact succ_nsmul _ _

/-- First coordinate of `(0 : UpperHalfPlane)` is `0`. -/
@[simp]
theorem fstReal_zero : (0 : UpperHalfPlane).fstReal = 0 := by rfl

/-- Second coordinate of `(0 : UpperHalfPlane)` is `0`. -/
@[simp]
theorem sndReal_zero : (0 : UpperHalfPlane).sndReal = 0 := by rfl

/-- First coordinate of `u + v` in `UpperHalfPlane`. -/
@[simp, grind =]
theorem fstReal_add (u v : UpperHalfPlane) :
    (u + v).fstReal = u.fstReal + v.fstReal := by rfl

/-- Second coordinate of `u + v` in `UpperHalfPlane`. -/
@[simp, grind =]
theorem sndReal_add (u v : UpperHalfPlane) :
    (u + v).sndReal = u.sndReal + v.sndReal := by rfl

/-- Ordered additive monoid structure on `UpperHalfPlane`. -/
instance instIsOrderedAddMonoid : IsOrderedAddMonoid UpperHalfPlane where
  add_le_add_left _ _ h _ := by
    rw [le_iff] at h ⊢
    rw [fstReal_add, fstReal_add, sndReal_add, sndReal_add]
    exact ⟨by linarith [h.1], by linarith [h.2]⟩

end UpperHalfPlane

/-- Canonical additive shift ray `ε ↦ (-ε, ε)` on `UpperHalfPlane`. -/
def upperHalfPlaneShiftRay : ℝ≥0 →+ UpperHalfPlane where
  toFun ε := UpperHalfPlane.mk (-(ε : ℝ)) (ε : ℝ) (neg_le_self ε.coe_nonneg)
  map_zero' := by ext <;> simp
  map_add' _ _ := by
    ext
    · simp only [UpperHalfPlane.fstReal_add, NNReal.coe_add]
      ring
    · simp

/-- Evaluation of `upperHalfPlaneShiftRay` at `ε : ℝ≥0`. -/
@[simp, grind =]
theorem upperHalfPlaneShiftRay_apply (ε : ℝ≥0) :
    upperHalfPlaneShiftRay ε =
      UpperHalfPlane.mk (-(ε : ℝ)) (ε : ℝ) (neg_le_self ε.coe_nonneg) := by rfl

/-- First coordinate of `upperHalfPlaneShiftRay ε` is `-(ε : ℝ)`. -/
theorem upperHalfPlaneShiftRay_fstReal (ε : ℝ≥0) :
    (upperHalfPlaneShiftRay ε).fstReal = -(ε : ℝ) := by rfl

/-- Second coordinate of `upperHalfPlaneShiftRay ε` is `(ε : ℝ)`. -/
theorem upperHalfPlaneShiftRay_sndReal (ε : ℝ≥0) :
    (upperHalfPlaneShiftRay ε).sndReal = (ε : ℝ) := by rfl

/-- Monotonicity of `upperHalfPlaneShiftRay : ℝ≥0 →+ UpperHalfPlane`. -/
theorem monotone_upperHalfPlaneShiftRay : Monotone upperHalfPlaneShiftRay := fun _ _ h ↦
  UpperHalfPlane.le_iff.mpr ⟨neg_le_neg (NNReal.coe_le_coe.mpr h), NNReal.coe_le_coe.mpr h⟩

end UpperHalfPlaneSection

section BlockExtensionSection

/-- Canonical poset inclusion `ZigzagPoset ⥤ ℝᵒᵈ × ℝ`. -/
@[expose]
def zigzagToRealOpReal : Preorder.Diagram ZigzagPoset (ℝᵒᵈ × ℝ) where
  obj p := (OrderDual.toDual (p.fstInt : ℝ), (p.sndInt : ℝ))
  map h :=
    (homOfLE (OrderDual.toDual_le_toDual.mpr (Int.cast_le.mpr (ZigzagPoset.le_iff.mp h.le).1)),
      homOfLE (Int.cast_le.mpr (ZigzagPoset.le_iff.mp h.le).2))
  map_id _ := Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  map_comp _ _ := Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)

/-- Object evaluation of `zigzagToRealOpReal`. -/
@[simp, grind =]
theorem zigzagToRealOpReal_obj (p : ZigzagPoset) :
    zigzagToRealOpReal.obj p = (OrderDual.toDual (p.fstInt : ℝ), (p.sndInt : ℝ)) := rfl

/-- Morphism evaluation of `zigzagToRealOpReal`. -/
@[simp]
theorem zigzagToRealOpReal_map {p q : ZigzagPoset} (h : p ⟶ q) :
    zigzagToRealOpReal.map h =
      (homOfLE (OrderDual.toDual_le_toDual.mpr (Int.cast_le.mpr (ZigzagPoset.le_iff.mp h.le).1)),
        homOfLE (Int.cast_le.mpr (ZigzagPoset.le_iff.mp h.le).2)) := rfl

/-- Full subposet inclusion `UpperHalfPlane ⥤ ℝᵒᵈ × ℝ`. -/
@[expose]
def upperHalfPlaneInclusion : Preorder.Diagram UpperHalfPlane (ℝᵒᵈ × ℝ) where
  obj u := (OrderDual.toDual u.fstReal, u.sndReal)
  map h :=
    (homOfLE (OrderDual.toDual_le_toDual.mpr (UpperHalfPlane.le_iff.mp h.le).1),
      homOfLE (UpperHalfPlane.le_iff.mp h.le).2)
  map_id _ := Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  map_comp _ _ := Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)

/-- Object evaluation of `upperHalfPlaneInclusion`. -/
@[simp, grind =]
theorem upperHalfPlaneInclusion_obj (u : UpperHalfPlane) :
    upperHalfPlaneInclusion.obj u = (OrderDual.toDual u.fstReal, u.sndReal) := rfl

/-- Morphism evaluation of `upperHalfPlaneInclusion`. -/
@[simp]
theorem upperHalfPlaneInclusion_map {u v : UpperHalfPlane} (h : u ⟶ v) :
    upperHalfPlaneInclusion.map h =
      (homOfLE (OrderDual.toDual_le_toDual.mpr (UpperHalfPlane.le_iff.mp h.le).1),
        homOfLE (UpperHalfPlane.le_iff.mp h.le).2) := rfl

private instance instLocallySmallRealOpReal : LocallySmall.{u} (ℝᵒᵈ × ℝ) where
  hom_small x y :=
    have : Subsingleton (x ⟶ y) :=
      ⟨fun _ _ ↦ Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩
    inferInstance

/-- Any functor from a `u`-small preorder `P` to `ModuleCat.{u} R` admits a pointwise left Kan
extension along any monotone map `ι : P ⥤ Q`. -/
theorem hasPointwiseLeftKanExtension_of_small_preorder {P : Type v₁} [Preorder P] [Small.{u} P]
    {Q : Type v₂} [Preorder Q] {R : Type u} [Ring R] (ι : Preorder.Diagram P Q)
    (F : Preorder.Diagram P (ModuleCat.{u} R)) : Functor.HasPointwiseLeftKanExtension ι F :=
  fun y ↦ by
    change HasColimit (CostructuredArrow.proj ι y ⋙ F)
    have : EssentiallySmall.{u} P := essentiallySmall_of_small_of_locallySmall.{u} P
    have : EssentiallySmall.{u} (CostructuredArrow ι y) := CostructuredArrow.essentiallySmall
    have := hasColimitsOfShape_of_essentiallySmall (CostructuredArrow ι y) (ModuleCat.{u} R)
    infer_instance

/-- Every zigzag persistence module admits a pointwise left Kan extension along
`zigzagToRealOpReal`. -/
theorem hasPointwiseLeftKanExtension_zigzagToRealOpReal {R : Type u} [Ring R]
    (M : Preorder.Diagram ZigzagPoset (ModuleCat.{u} R)) :
    Functor.HasPointwiseLeftKanExtension zigzagToRealOpReal M := fun y ↦ by
  change HasColimit (CostructuredArrow.proj zigzagToRealOpReal y ⋙ M)
  have : EssentiallySmall.{u} ZigzagPoset :=
    essentiallySmall_of_small_of_locallySmall.{u} ZigzagPoset
  have : EssentiallySmall.{u} (CostructuredArrow zigzagToRealOpReal y) :=
    CostructuredArrow.essentiallySmall
  have := hasColimitsOfShape_of_essentiallySmall (CostructuredArrow zigzagToRealOpReal y)
    (ModuleCat.{u} R)
  infer_instance

/-- Canonical `HasLeftKanExtension` instance for zigzag persistence modules along
`zigzagToRealOpReal`. -/
instance instHasLeftKanExtensionZigzagToRealOpReal {R : Type u} [Ring R]
    (M : Preorder.Diagram ZigzagPoset (ModuleCat.{u} R)) :
    Functor.HasLeftKanExtension zigzagToRealOpReal M := by
  have := hasPointwiseLeftKanExtension_zigzagToRealOpReal M
  infer_instance

/-- The Botnan–Lesnick block extension functor sending a zigzag persistence module over `R` to
its left Kan extension along `zigzagToRealOpReal`, restricted to `UpperHalfPlane`. -/
@[expose]
noncomputable def blockExtension (R : Type u) [Ring R] :
    Preorder.Diagram ZigzagPoset (ModuleCat.{u} R) ⥤
      Preorder.Diagram UpperHalfPlane (ModuleCat.{u} R) :=
  zigzagToRealOpReal.lan ⋙
    (Functor.whiskeringLeft UpperHalfPlane (ℝᵒᵈ × ℝ) (ModuleCat.{u} R)).obj
      upperHalfPlaneInclusion

/-- Object evaluation of `blockExtension`. -/
theorem blockExtension_obj (R : Type u) [Ring R]
    (M : Preorder.Diagram ZigzagPoset (ModuleCat.{u} R)) :
    (blockExtension R).obj M = upperHalfPlaneInclusion ⋙ zigzagToRealOpReal.lan.obj M := rfl

/-- Morphism evaluation of `blockExtension`. -/
theorem blockExtension_map (R : Type u) [Ring R]
    {M N : Preorder.Diagram ZigzagPoset (ModuleCat.{u} R)} (α : M ⟶ N) :
    (blockExtension R).map α =
      Functor.whiskerLeft upperHalfPlaneInclusion (zigzagToRealOpReal.lan.map α) := rfl

/-- Pointwise colimit isomorphism for `((blockExtension R).obj M).obj u`. -/
noncomputable def blockExtensionObjIsoColimit (R : Type u) [Ring R]
    (M : Preorder.Diagram ZigzagPoset (ModuleCat.{u} R)) (u : UpperHalfPlane) :
    ((blockExtension R).obj M).obj u ≅
      colimit (CostructuredArrow.proj zigzagToRealOpReal (upperHalfPlaneInclusion.obj u) ⋙ M) :=
  have := hasPointwiseLeftKanExtension_zigzagToRealOpReal M (upperHalfPlaneInclusion.obj u)
  zigzagToRealOpReal.leftKanExtensionObjIsoColimit M (upperHalfPlaneInclusion.obj u)

/-- `blockExtension R` preserves colimits of any shape `J` existing in `ModuleCat.{u} R`. -/
instance instPreservesColimitsOfShapeBlockExtension (R : Type u) [Ring R] (J : Type w')
    [Category.{w} J] [HasColimitsOfShape J (ModuleCat.{u} R)] :
    PreservesColimitsOfShape J (blockExtension R) := by
  change PreservesColimitsOfShape J (zigzagToRealOpReal.lan ⋙
    (Functor.whiskeringLeft UpperHalfPlane (ℝᵒᵈ × ℝ) (ModuleCat.{u} R)).obj
      upperHalfPlaneInclusion)
  have : PreservesColimitsOfShape J (zigzagToRealOpReal.lan (H := ModuleCat.{u} R)) :=
    (Adjunction.leftAdjoint_preservesColimits
      (zigzagToRealOpReal.lanAdjunction (ModuleCat.{u} R))).preservesColimitsOfShape
  have : PreservesColimitsOfShape J ((Functor.whiskeringLeft UpperHalfPlane (ℝᵒᵈ × ℝ)
      (ModuleCat.{u} R)).obj upperHalfPlaneInclusion) :=
    whiskeringLeft_preservesColimitsOfShape J upperHalfPlaneInclusion
  exact comp_preservesColimitsOfShape _ _

/-- `blockExtension R` preserves all `u`-small colimits. -/
instance instPreservesColimitsOfSizeBlockExtension (R : Type u) [Ring R] :
    PreservesColimitsOfSize.{u, u} (blockExtension R) :=
  ⟨instPreservesColimitsOfShapeBlockExtension R _⟩

/-- `blockExtension R` preserves all finite colimits. -/
instance instPreservesFiniteColimitsBlockExtension (R : Type u) [Ring R] :
    PreservesFiniteColimits (blockExtension R) :=
  ⟨fun J _ _ ↦ instPreservesColimitsOfShapeBlockExtension R J⟩

/-- `blockExtension R` preserves zero morphisms. -/
instance instPreservesZeroMorphismsBlockExtension (R : Type u) [Ring R] :
    (blockExtension R).PreservesZeroMorphisms :=
  Functor.preservesZeroMorphisms_of_preserves_initial_object

/-- `blockExtension R` preserves binary biproducts. -/
instance instPreservesBinaryBiproductsBlockExtension (R : Type u) [Ring R] :
    PreservesBinaryBiproducts (blockExtension R) :=
  Limits.preservesBinaryBiproducts_of_preservesBinaryCoproducts _

/-- `blockExtension R` is an additive functor. -/
instance instAdditiveBlockExtension (R : Type u) [Ring R] : (blockExtension R).Additive :=
  Functor.additive_of_preservesBinaryBiproducts _

/-- `blockExtension R` preserves all finite biproducts. -/
instance instPreservesFiniteBiproductsBlockExtension (R : Type u) [Ring R] :
    PreservesFiniteBiproducts (blockExtension R) :=
  Functor.preservesFiniteBiproductsOfAdditive _

/-- Canonical biproduct preservation isomorphism for `blockExtension`. -/
noncomputable def blockExtensionBiprodIso (R : Type u) [Ring R]
    (M N : Preorder.Diagram ZigzagPoset (ModuleCat.{u} R)) :
    (blockExtension R).obj (M ⊞ N) ≅ (blockExtension R).obj M ⊞ (blockExtension R).obj N :=
  (blockExtension R).mapBiprod M N

/-- Canonical small-coproduct preservation isomorphism for `blockExtension`. -/
noncomputable def blockExtensionSigmaIso (R : Type u) [Ring R] {ι : Type w} [Small.{u} ι]
    (M : ι → Preorder.Diagram ZigzagPoset (ModuleCat.{u} R)) :
    (blockExtension R).obj (∐ M) ≅ ∐ fun i ↦ (blockExtension R).obj (M i) :=
  have := hasCoproductsOfShape_of_small (ModuleCat.{u} R) ι
  PreservesCoproduct.iso (blockExtension R) M

end BlockExtensionSection

section ZigzagBlockSection

/-- The block interval `zigzagBlock a b ⊆ UpperHalfPlane` associated with `[a, b]` in `ℤ`. -/
def zigzagBlock (a b : ℤ) : Set UpperHalfPlane :=
  { u : UpperHalfPlane | a ≤ b ∧ u.fstReal ≤ ((ZigzagPoset.ofInt b).fstInt : ℝ) ∧
    ((ZigzagPoset.ofInt a).sndInt : ℝ) ≤ u.sndReal ∧
    (Odd a → ((ZigzagPoset.ofInt (a - 1)).fstInt : ℝ) < u.fstReal) ∧
    (Odd b → u.sndReal < ((ZigzagPoset.ofInt (b + 1)).sndInt : ℝ)) }

/-- Membership characterization for `zigzagBlock a b`. -/
@[grind =]
theorem mem_zigzagBlock_iff {a b : ℤ} {u : UpperHalfPlane} :
    u ∈ zigzagBlock a b ↔ a ≤ b ∧ u.fstReal ≤ ((ZigzagPoset.ofInt b).fstInt : ℝ) ∧
      ((ZigzagPoset.ofInt a).sndInt : ℝ) ≤ u.sndReal ∧
      (Odd a → ((ZigzagPoset.ofInt (a - 1)).fstInt : ℝ) < u.fstReal) ∧
      (Odd b → u.sndReal < ((ZigzagPoset.ofInt (b + 1)).sndInt : ℝ)) :=
  Iff.rfl

/-- Membership in `zigzagBlock (2 * m) (2 * n)` (closed-closed block). -/
theorem mem_zigzagBlock_even_even_iff {m n : ℤ} {u : UpperHalfPlane} :
    u ∈ zigzagBlock (2 * m) (2 * n) ↔ m ≤ n ∧ u.fstReal ≤ (n : ℝ) ∧ (m : ℝ) ≤ u.sndReal := by
  simp only [mem_zigzagBlock_iff, ZigzagPoset.fstInt_ofInt, ZigzagPoset.sndInt_ofInt,
    show (2 * n - 2 * n / 2 : ℤ) = n by omega, show (2 * m / 2 : ℤ) = m by omega]
  have ha : ¬ Odd (2 * m) := Int.not_odd_iff_even.mpr ⟨m, by omega⟩
  have hb : ¬ Odd (2 * n) := Int.not_odd_iff_even.mpr ⟨n, by omega⟩
  exact ⟨fun ⟨_, h2, h3, _⟩ ↦ ⟨by omega, h2, h3⟩,
    fun ⟨_, h2, h3⟩ ↦ ⟨by omega, h2, h3, fun h ↦ (ha h).elim, fun h ↦ (hb h).elim⟩⟩

/-- Membership in `zigzagBlock (2 * m + 1) (2 * n + 1)` (open-open block). -/
theorem mem_zigzagBlock_odd_odd_iff {m n : ℤ} {u : UpperHalfPlane} :
    u ∈ zigzagBlock (2 * m + 1) (2 * n + 1) ↔
      m ≤ n ∧ (m : ℝ) < u.fstReal ∧ u.sndReal < ((n + 1 : ℤ) : ℝ) := by
  simp only [mem_zigzagBlock_iff, ZigzagPoset.fstInt_ofInt, ZigzagPoset.sndInt_ofInt,
    show (2 * m + 1 - 1 - (2 * m + 1 - 1) / 2 : ℤ) = m by omega,
    show ((2 * n + 1 + 1) / 2 : ℤ) = n + 1 by omega,
    show (2 * n + 1 - (2 * n + 1) / 2 : ℤ) = n + 1 by omega,
    show ((2 * m + 1) / 2 : ℤ) = m by omega]
  have hu := u.fstReal_le_sndReal
  exact ⟨fun ⟨_, _, _, ha, hb⟩ ↦ ⟨by omega, ha ⟨m, rfl⟩, hb ⟨n, rfl⟩⟩,
    fun ⟨_, ha, hb⟩ ↦ ⟨by omega, by push_cast at hb ⊢; linarith, by linarith,
      fun _ ↦ ha, fun _ ↦ hb⟩⟩

/-- Membership in `zigzagBlock (2 * m) (2 * n + 1)` (half-open vertical strip). -/
theorem mem_zigzagBlock_even_odd_iff {m n : ℤ} {u : UpperHalfPlane} :
    u ∈ zigzagBlock (2 * m) (2 * n + 1) ↔
      m ≤ n ∧ (m : ℝ) ≤ u.sndReal ∧ u.sndReal < ((n + 1 : ℤ) : ℝ) := by
  simp only [mem_zigzagBlock_iff, ZigzagPoset.fstInt_ofInt, ZigzagPoset.sndInt_ofInt,
    show (2 * m / 2 : ℤ) = m by omega, show ((2 * n + 1 + 1) / 2 : ℤ) = n + 1 by omega,
    show (2 * n + 1 - (2 * n + 1) / 2 : ℤ) = n + 1 by omega]
  have ha : ¬ Odd (2 * m) := Int.not_odd_iff_even.mpr ⟨m, by omega⟩
  have hu := u.fstReal_le_sndReal
  exact ⟨fun ⟨_, _, h3, _, hb⟩ ↦ ⟨by omega, h3, hb ⟨n, rfl⟩⟩,
    fun ⟨_, h3, hb⟩ ↦ ⟨by omega, by push_cast at hb ⊢; linarith, h3,
      fun h ↦ (ha h).elim, fun _ ↦ hb⟩⟩

/-- Membership in `zigzagBlock (2 * m + 1) (2 * n)` (half-open horizontal strip). -/
theorem mem_zigzagBlock_odd_even_iff {m n : ℤ} {u : UpperHalfPlane} :
    u ∈ zigzagBlock (2 * m + 1) (2 * n) ↔
      m < n ∧ (m : ℝ) < u.fstReal ∧ u.fstReal ≤ (n : ℝ) := by
  simp only [mem_zigzagBlock_iff, ZigzagPoset.fstInt_ofInt, ZigzagPoset.sndInt_ofInt,
    show (2 * n - 2 * n / 2 : ℤ) = n by omega,
    show (2 * m + 1 - 1 - (2 * m + 1 - 1) / 2 : ℤ) = m by omega,
    show ((2 * m + 1) / 2 : ℤ) = m by omega]
  have hb : ¬ Odd (2 * n) := Int.not_odd_iff_even.mpr ⟨n, by omega⟩
  have hu := u.fstReal_le_sndReal
  exact ⟨fun ⟨_, h2, _, ha, _⟩ ↦ ⟨by omega, ha ⟨m, rfl⟩, h2⟩,
    fun ⟨_, ha, h2⟩ ↦ ⟨by omega, h2, by linarith, fun _ ↦ ha, fun h ↦ (hb h).elim⟩⟩

/-- Every block interval `zigzagBlock a b` is order-convex (`Set.OrdConnected`). -/
instance instOrdConnectedZigzagBlock (a b : ℤ) : (zigzagBlock a b).OrdConnected where
  out' u₁ hu₁ u₂ hu₂ u hu := by
    rw [mem_zigzagBlock_iff] at hu₁ hu₂ ⊢
    have h1 := UpperHalfPlane.le_iff.mp hu.1
    have h2 := UpperHalfPlane.le_iff.mp hu.2
    exact ⟨hu₁.1, h1.1.trans hu₁.2.1, hu₁.2.2.1.trans h1.2,
      fun ha ↦ (hu₂.2.2.2.1 ha).trans_le h2.1, fun hb ↦ h2.2.trans_lt (hu₂.2.2.2.2 hb)⟩

private lemma real_le_fstInt_ofInt_iff {x : ℝ} {k : ℤ} :
    x ≤ ((ZigzagPoset.ofInt k).fstInt : ℝ) ↔ 2 * ⌈x⌉ - 1 ≤ k := by
  rw [ZigzagPoset.fstInt_ofInt, ← Int.ceil_le]
  omega

private lemma sndInt_ofInt_le_real_iff {y : ℝ} {k : ℤ} :
    ((ZigzagPoset.ofInt k).sndInt : ℝ) ≤ y ↔ k ≤ 2 * ⌊y⌋ + 1 := by
  rw [ZigzagPoset.sndInt_ofInt, ← Int.le_floor]
  omega

private lemma kMin_le_kMax_of_upperHalfPlane (u : UpperHalfPlane) :
    2 * ⌈u.fstReal⌉ - 1 ≤ 2 * ⌊u.sndReal⌋ + 1 := by
  by_contra hlt
  have hy := Int.lt_floor_add_one u.sndReal
  have hx := Int.ceil_lt_add_one u.fstReal
  have hcast : ((⌊u.sndReal⌋ + 1 : ℤ) : ℝ) ≤ ((⌈u.fstReal⌉ - 1 : ℤ) : ℝ) :=
    Int.cast_le.mpr (by omega)
  push_cast at hcast hy hx
  linarith [u.fstReal_le_sndReal]

private lemma mem_zigzagBlock_iff_kBounds {a b : ℤ} {u : UpperHalfPlane} :
    u ∈ zigzagBlock a b ↔ a ≤ b ∧ 2 * ⌈u.fstReal⌉ - 1 ≤ b ∧ a ≤ 2 * ⌊u.sndReal⌋ + 1 ∧
      (Odd a → a ≤ 2 * ⌈u.fstReal⌉ - 1) ∧ (Odd b → 2 * ⌊u.sndReal⌋ + 1 ≤ b) := by
  simp only [mem_zigzagBlock_iff, real_le_fstInt_ofInt_iff, sndInt_ofInt_le_real_iff]
  have ha : ∀ (_ : Odd a), (((ZigzagPoset.ofInt (a - 1)).fstInt : ℝ) < u.fstReal ↔
      a ≤ 2 * ⌈u.fstReal⌉ - 1) := fun ⟨m, _⟩ ↦ by
    rw [ZigzagPoset.fstInt_ofInt, show a - 1 - (a - 1) / 2 = m by omega, ← Int.lt_ceil]
    omega
  have hb : ∀ (_ : Odd b), (u.sndReal < ((ZigzagPoset.ofInt (b + 1)).sndInt : ℝ) ↔
      2 * ⌊u.sndReal⌋ + 1 ≤ b) := fun ⟨n, _⟩ ↦ by
    rw [ZigzagPoset.sndInt_ofInt, show (b + 1) / 2 = n + 1 by omega, ← Int.floor_lt]
    omega
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr (forall_congr' ha) (forall_congr' hb)

private lemma intervalModule_iso_inv_comp_map {P : Type*} [Preorder P] (R : Type u) [Ring R]
    {I : Set P} [I.OrdConnected] {p q : P} (f : p ⟶ q) (hp : p ∈ I) (hq : q ∈ I) :
    (intervalModuleObjIso R hp).inv ≫ (intervalModule R I).map f =
      (intervalModuleObjIso R hq).inv :=
  ModuleCat.hom_ext <| LinearMap.ext fun r ↦ by
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, intervalModuleObjIso_inv,
      ModuleCat.hom_ofHom]
    exact intervalModule_map_symm_apply R f hp hq r

private lemma intervalModule_map_comp_iso_hom {P : Type*} [Preorder P] (R : Type u) [Ring R]
    {I : Set P} [I.OrdConnected] {p q : P} (f : p ⟶ q) (hp : p ∈ I) (hq : q ∈ I) :
    (intervalModule R I).map f ≫ (intervalModuleObjIso R hq).hom =
      (intervalModuleObjIso R hp).hom :=
  ModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, intervalModuleObjIso_hom]
    exact intervalModuleObjLinearEquiv_map_apply R f hp hq x

private noncomputable abbrev zzDiag (R : Type u) [Ring R] (a b : ℤ) (u : UpperHalfPlane) :=
  CostructuredArrow.proj zigzagToRealOpReal (upperHalfPlaneInclusion.obj u) ⋙
    intervalModule R (ZigzagPoset.ofInt '' Set.Icc a b)

private noncomputable abbrev uIcc (u : UpperHalfPlane) : Set ℤ :=
  Set.Icc (2 * ⌈u.fstReal⌉ - 1) (2 * ⌊u.sndReal⌋ + 1)

private abbrev arrowOfInt (u : UpperHalfPlane) (k : ℤ) (hk : k ∈ uIcc u) :
    CostructuredArrow zigzagToRealOpReal (upperHalfPlaneInclusion.obj u) :=
  CostructuredArrow.mk (homOfLE (OrderDual.toDual_le_toDual.mpr
    (real_le_fstInt_ofInt_iff.mpr hk.1)), homOfLE (sndInt_ofInt_le_real_iff.mpr hk.2))

private lemma arrow_kBounds {u : UpperHalfPlane}
    (g : CostructuredArrow zigzagToRealOpReal (upperHalfPlaneInclusion.obj u)) :
    g.left.toInt ∈ uIcc u :=
  ⟨real_le_fstInt_ofInt_iff.mp (by rw [ZigzagPoset.ofInt_toInt]; exact g.hom.1.le),
    sndInt_ofInt_le_real_iff.mp (by rw [ZigzagPoset.ofInt_toInt]; exact g.hom.2.le)⟩

private def arrowIsoOfInt {u : UpperHalfPlane}
    (g : CostructuredArrow zigzagToRealOpReal (upperHalfPlaneInclusion.obj u)) :
    g ≅ arrowOfInt u g.left.toInt (arrow_kBounds g) :=
  CostructuredArrow.isoMk (eqToIso (ZigzagPoset.ofInt_toInt g.left).symm)
    (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))

private lemma mem_Icc_image {a b k : ℤ} (hk : k ∈ Set.Icc a b) :
    ZigzagPoset.ofInt k ∈ ZigzagPoset.ofInt '' Set.Icc a b :=
  ⟨k, hk, rfl⟩

private lemma cocone_eq_of_le {R : Type u} [Ring R] {a b : ℤ} (u : UpperHalfPlane)
    (s : Cocone (zzDiag R a b u)) {k₁ k₂ : ℤ} (hk : k₁ ≤ k₂)
    (hk₁ : k₁ ∈ Set.Icc a b) (hk₂ : k₂ ∈ Set.Icc a b) {hu₁ : k₁ ∈ uIcc u} {hu₂ : k₂ ∈ uIcc u} :
    (intervalModuleObjIso R (mem_Icc_image hk₁)).inv ≫ s.ι.app (arrowOfInt u k₁ hu₁) =
    (intervalModuleObjIso R (mem_Icc_image hk₂)).inv ≫ s.ι.app (arrowOfInt u k₂ hu₂) := by
  have hhom : ∀ {x y : ℤ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) {ux : x ∈ uIcc u}
      {uy : y ∈ uIcc u}, ZigzagPoset.ofInt x ≤ ZigzagPoset.ofInt y →
      (intervalModuleObjIso R (mem_Icc_image hx)).inv ≫ s.ι.app (arrowOfInt u x ux) =
      (intervalModuleObjIso R (mem_Icc_image hy)).inv ≫ s.ι.app (arrowOfInt u y uy) :=
    fun {x y} hx hy {ux uy} hle ↦ by
      let φ : arrowOfInt u x ux ⟶ arrowOfInt u y uy := CostructuredArrow.homMk (homOfLE hle)
        (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))
      have hw : (intervalModule R (ZigzagPoset.ofInt '' Set.Icc a b)).map φ.left ≫
          s.ι.app (arrowOfInt u y uy) = s.ι.app (arrowOfInt u x ux) := s.w φ
      rw [← hw, ← Category.assoc, intervalModule_iso_inv_comp_map]
  induction n : (k₂ - k₁).toNat generalizing k₂ with
  | zero =>
    obtain rfl : k₁ = k₂ := by omega
    rfl
  | succ m ih =>
    have hle' : k₁ ≤ k₂ - 1 := by omega
    have hk' : k₂ - 1 ∈ Set.Icc a b := ⟨hk₁.1.trans hle', (by omega : k₂ - 1 ≤ k₂).trans hk₂.2⟩
    have hu' : k₂ - 1 ∈ uIcc u := ⟨hu₁.1.trans hle', (by omega : k₂ - 1 ≤ k₂).trans hu₂.2⟩
    refine (ih hle' hk' (hu₂ := hu') (by omega)).trans ((Int.even_or_odd (k₂ - 1)).elim
      (fun ⟨q, _⟩ ↦ (hhom hk₂ hk' (by
        simpa only [show k₂ - 1 + 1 - 1 = k₂ - 1 by omega, sub_add_cancel] using
          ZigzagPoset.ofInt_le_ofInt_pred_of_odd ⟨q, by omega⟩)).symm)
      (fun ho ↦ hhom hk' hk₂ (by
        simpa only [sub_add_cancel] using ZigzagPoset.ofInt_le_ofInt_succ_of_odd ho)))

private lemma cocone_iota_eq_zero_of_notMem {R : Type u} [Ring R] {a b : ℤ} (u : UpperHalfPlane)
    (hu : u ∉ zigzagBlock a b) (s : Cocone (zzDiag R a b u))
    (g : CostructuredArrow zigzagToRealOpReal (upperHalfPlaneInclusion.obj u)) :
    s.ι.app g = 0 := by
  -- Step 1: Any leg mapping into an endpoint outside `[a, b]` vanishes.
  have hz : ∀ {k k' : ℤ} {uk : k ∈ uIcc u}, k' ∈ uIcc u →
      ZigzagPoset.ofInt k ≤ ZigzagPoset.ofInt k' →
      ZigzagPoset.ofInt k' ∉ ZigzagPoset.ofInt '' Set.Icc a b → s.ι.app (arrowOfInt u k uk) = 0 :=
    fun {k k' uk} uk' hle hnot ↦ by
      let φ : arrowOfInt u k uk ⟶ arrowOfInt u k' uk' := CostructuredArrow.homMk (homOfLE hle)
        (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))
      have hw : (intervalModule R (ZigzagPoset.ofInt '' Set.Icc a b)).map φ.left ≫
          s.ι.app (arrowOfInt u k' uk') = s.ι.app (arrowOfInt u k uk) := s.w φ
      rw [← hw, (isZero_intervalModule_obj_of_notMem R hnot).eq_of_tgt
        ((intervalModule R (ZigzagPoset.ofInt '' Set.Icc a b)).map φ.left) 0, Limits.zero_comp]
  -- Step 2: Case-split on whether `g.left` lies in the interval `[a, b]`.
  by_cases hg : g.left ∈ ZigzagPoset.ofInt '' Set.Icc a b
  · obtain ⟨k, hk0, hgk⟩ := hg
    have hk : g.left.toInt ∈ Set.Icc a b := by
      simpa only [← hgk, ZigzagPoset.toInt_ofInt] using hk0
    have hkb := arrow_kBounds g
    have hkb1 := hkb.1
    have hkb2 := hkb.2
    rw [← s.w (arrowIsoOfInt g).hom]
    suffices hs0 : s.ι.app (arrowOfInt u g.left.toInt hkb) = 0 by rw [hs0, Limits.comp_zero]
    have hab := hk.1.trans hk.2
    have hmin_b := hkb1.trans hk.2
    have ha_max := hk.1.trans hkb2
    have hcases : (Odd a ∧ 2 * ⌈u.fstReal⌉ - 1 ≤ a - 1) ∨
        (Odd b ∧ b + 1 ≤ 2 * ⌊u.sndReal⌋ + 1) := by
      rw [mem_zigzagBlock_iff_kBounds] at hu
      by_contra hnone
      apply hu
      refine ⟨hab, hmin_b, ha_max, fun ha ↦ ?_, fun hb ↦ ?_⟩ <;> by_contra hle <;>
        exact hnone (by first | exact Or.inl ⟨ha, by omega⟩ | exact Or.inr ⟨hb, by omega⟩)
    rcases hcases with ⟨ha_odd, ha_pred⟩ | ⟨hb_odd, hb_succ⟩
    · have hu1 : a ∈ uIcc u := ⟨by omega, ha_max⟩
      have hc := cocone_eq_of_le u s hk.1 ⟨le_rfl, hab⟩ hk (hu₁ := hu1) (hu₂ := hkb)
      rw [hz ⟨ha_pred, by omega⟩ (ZigzagPoset.ofInt_le_ofInt_pred_of_odd ha_odd)
        (fun ⟨_, ⟨_, _⟩, h⟩ ↦ by have := ZigzagPoset.ofInt_injective h; omega),
        Limits.comp_zero] at hc
      exact (cancel_epi (intervalModuleObjIso R (mem_Icc_image hk)).inv).mp
        (by simpa only [Limits.comp_zero] using hc.symm)
    · have hu1 : b ∈ uIcc u := ⟨hmin_b, by omega⟩
      have hc := cocone_eq_of_le u s hk.2 hk ⟨hab, le_rfl⟩ (hu₁ := hkb) (hu₂ := hu1)
      rw [hz ⟨by omega, hb_succ⟩ (ZigzagPoset.ofInt_le_ofInt_succ_of_odd hb_odd)
        (fun ⟨_, ⟨_, _⟩, h⟩ ↦ by have := ZigzagPoset.ofInt_injective h; omega),
        Limits.comp_zero] at hc
      exact (cancel_epi (intervalModuleObjIso R (mem_Icc_image hk)).inv).mp
        (by simpa only [Limits.comp_zero] using hc)
  · exact (isZero_intervalModule_obj_of_notMem R hg).eq_of_src _ _

private noncomputable abbrev blockIntervalCocone (R : Type u) [Ring R] (a b : ℤ)
    (u : UpperHalfPlane) : Cocone (zzDiag R a b u) where
  pt := (intervalModule R (zigzagBlock a b)).obj u
  ι :=
    { app := fun g ↦ by
        classical
        exact if h : u ∈ zigzagBlock a b ∧ g.left ∈ ZigzagPoset.ofInt '' Set.Icc a b then
          (intervalModuleObjIso R h.2).hom ≫ (intervalModuleObjIso R h.1).inv else 0
      naturality := fun g₁ g₂ φ ↦ by
        classical
        by_cases hu : u ∈ zigzagBlock a b
        · by_cases hg₁ : g₁.left ∈ ZigzagPoset.ofInt '' Set.Icc a b
          · by_cases hg₂ : g₂.left ∈ ZigzagPoset.ofInt '' Set.Icc a b
            · simp only [hu, hg₁, hg₂, and_self, ↓reduceDIte, Functor.const_obj_map]
              change (intervalModule R (ZigzagPoset.ofInt '' Set.Icc a b)).map φ.left ≫
                  ((intervalModuleObjIso R hg₂).hom ≫ (intervalModuleObjIso R hu).inv) =
                ((intervalModuleObjIso R hg₁).hom ≫ (intervalModuleObjIso R hu).inv) ≫
                  𝟙 ((intervalModule R (zigzagBlock a b)).obj u)
              rw [Category.comp_id, ← Category.assoc, intervalModule_map_comp_iso_hom]
            · exfalso
              obtain ⟨k₁, ⟨hka, hkb⟩, hg₁_eq⟩ := hg₁
              have hle : ZigzagPoset.ofInt k₁ ≤ g₂.left := by
                rw [hg₁_eq]
                exact φ.left.le
              rw [ZigzagPoset.le_iff_toInt, ZigzagPoset.toInt_ofInt] at hle
              have hb1 := (arrow_kBounds g₂).1
              have hb2 := (arrow_kBounds g₂).2
              rcases hle with h | ⟨hodd, h | h⟩
              · exact hg₂ ⟨k₁, ⟨hka, hkb⟩, h⟩
              · by_cases hk₁_a : k₁ = a
                · subst hk₁_a
                  have := (mem_zigzagBlock_iff_kBounds.mp hu).2.2.2.1 hodd
                  omega
                · exact hg₂ ⟨k₁ - 1, ⟨by omega, by omega⟩, by rw [← h, ZigzagPoset.ofInt_toInt]⟩
              · by_cases hk₁_b : k₁ = b
                · subst hk₁_b
                  have := (mem_zigzagBlock_iff_kBounds.mp hu).2.2.2.2 hodd
                  omega
                · exact hg₂ ⟨k₁ + 1, ⟨by omega, by omega⟩, by rw [← h, ZigzagPoset.ofInt_toInt]⟩
          · exact (isZero_intervalModule_obj_of_notMem R hg₁).eq_of_src _ _
        · exact (isZero_intervalModule_obj_of_notMem R hu).eq_of_tgt _ _ }

private lemma k0_mem_Icc {a b : ℤ} {u : UpperHalfPlane} (hu : u ∈ zigzagBlock a b) :
    max a (2 * ⌈u.fstReal⌉ - 1) ∈ Set.Icc a b :=
  ⟨le_max_left _ _, max_le (mem_zigzagBlock_iff_kBounds.mp hu).1
    (mem_zigzagBlock_iff_kBounds.mp hu).2.1⟩

private noncomputable def isColimitBlockIntervalCocone (R : Type u) [Ring R] (a b : ℤ)
    (u : UpperHalfPlane) : IsColimit (blockIntervalCocone R a b u) where
  desc s := by
    classical
    exact if hu : u ∈ zigzagBlock a b then
      (intervalModuleObjIso R hu).hom ≫
        (intervalModuleObjIso R (mem_Icc_image (k0_mem_Icc hu))).inv ≫
        s.ι.app (arrowOfInt u (max a (2 * ⌈u.fstReal⌉ - 1)) ⟨le_max_right _ _,
          max_le (mem_zigzagBlock_iff_kBounds.mp hu).2.2.1 (kMin_le_kMax_of_upperHalfPlane u)⟩)
    else 0
  fac s g := by
    classical
    dsimp only [blockIntervalCocone]
    by_cases hu : u ∈ zigzagBlock a b
    · have hu' := mem_zigzagBlock_iff_kBounds.mp hu
      by_cases hg : g.left ∈ ZigzagPoset.ofInt '' Set.Icc a b
      · have hg_mem : g.left ∈ ZigzagPoset.ofInt '' Set.Icc a b := hg
        simp only [hu, hg_mem, and_self, ↓reduceDIte]
        obtain ⟨k, hk0, hgk⟩ := hg
        have hk : g.left.toInt ∈ Set.Icc a b := by
          simpa only [← hgk, ZigzagPoset.toInt_ofInt] using hk0
        have hkb := arrow_kBounds g
        rw [Category.assoc, ← Category.assoc (intervalModuleObjIso R hu).inv,
          Iso.inv_hom_id, Category.id_comp]
        have hconst := (cocone_eq_of_le u s (max_le hk.1 hkb.1) (k0_mem_Icc hu) hk
          (hu₁ := ⟨le_max_right _ _,
            max_le hu'.2.2.1 (kMin_le_kMax_of_upperHalfPlane u)⟩) (hu₂ := hkb)).symm
        rw [← hconst, ← intervalModule_map_comp_iso_hom R (arrowIsoOfInt g).hom.left hg_mem
          (mem_Icc_image hk), Category.assoc,
          ← Category.assoc (intervalModuleObjIso R (mem_Icc_image hk)).hom,
          Iso.hom_inv_id, Category.id_comp]
        exact s.w (arrowIsoOfInt g).hom
      · simp only [hu, hg, and_false, ↓reduceDIte, Limits.zero_comp]
        exact (isZero_intervalModule_obj_of_notMem R hg).eq_of_src _ _
    · simp only [hu, false_and, ↓reduceDIte, Limits.zero_comp]
      exact (cocone_iota_eq_zero_of_notMem u hu s g).symm
  uniq s m hm := by
    classical
    dsimp only
    by_cases hu : u ∈ zigzagBlock a b
    · have hu' := mem_zigzagBlock_iff_kBounds.mp hu
      let g₀ := arrowOfInt u (max a (2 * ⌈u.fstReal⌉ - 1)) ⟨le_max_right _ _,
        max_le hu'.2.2.1 (kMin_le_kMax_of_upperHalfPlane u)⟩
      have hg₀_mem : g₀.left ∈ ZigzagPoset.ofInt '' Set.Icc a b := mem_Icc_image (k0_mem_Icc hu)
      have hm0 := hm g₀
      dsimp only [blockIntervalCocone] at hm0
      simp only [hu, hg₀_mem, and_self, ↓reduceDIte] at hm0
      simp only [hu, ↓reduceDIte]
      rw [Category.assoc] at hm0
      exact (Iso.inv_comp_eq (intervalModuleObjIso R hu)).mp
        (by rw [← hm0, ← Category.assoc, Iso.inv_hom_id, Category.id_comp])
    · simp only [hu, ↓reduceDIte]
      exact (isZero_intervalModule_obj_of_notMem R hu).eq_of_src _ _

/-- Natural isomorphism identifying the block extension of a zigzag interval module
`intervalModule R (ZigzagPoset.ofInt '' Set.Icc a b)` with `intervalModule R (zigzagBlock a b)`. -/
noncomputable def blockExtensionIntervalModuleIso (R : Type u) [Ring R] (a b : ℤ) :
    (blockExtension R).obj (intervalModule R (ZigzagPoset.ofInt '' Set.Icc a b)) ≅
      intervalModule R (zigzagBlock a b) := by
  let F := intervalModule R (ZigzagPoset.ofInt '' Set.Icc a b)
  let G := intervalModule R (zigzagBlock a b)
  have := hasPointwiseLeftKanExtension_zigzagToRealOpReal F
  let hpt := zigzagToRealOpReal.isPointwiseLeftKanExtensionLeftKanExtensionUnit F
  let ext := Functor.LeftExtension.mk _ (zigzagToRealOpReal.leftKanExtensionUnit F)
  -- Step 1: Assemble the natural isomorphism pointwise via unique colimit isomorphisms.
  refine NatIso.ofComponents
    (fun u ↦ (hpt (upperHalfPlaneInclusion.obj u)).coconePointUniqueUpToIso
      (isColimitBlockIntervalCocone R a b u))
    (fun {u v} f ↦ IsColimit.hom_ext (hpt (upperHalfPlaneInclusion.obj u)) fun g ↦ ?_)
  -- Step 2: Express both sides of naturality on a cocone leg `g`.
  have hL : (ext.coconeAt (upperHalfPlaneInclusion.obj u)).ι.app g ≫
      ((blockExtension R).obj F).map f ≫
        (IsColimit.coconePointUniqueUpToIso (hpt (upperHalfPlaneInclusion.obj v))
          (isColimitBlockIntervalCocone R a b v)).hom =
      (blockIntervalCocone R a b v).ι.app
        ((CostructuredArrow.map (upperHalfPlaneInclusion.map f)).obj g) := by
    have hcoc := IsColimit.comp_coconePointUniqueUpToIso_hom
      (hpt (upperHalfPlaneInclusion.obj v)) (isColimitBlockIntervalCocone R a b v)
      ((CostructuredArrow.map (upperHalfPlaneInclusion.map f)).obj g)
    dsimp only [ext, Functor.LeftExtension.coconeAt_ι_app, Functor.comp_obj,
      Functor.LeftExtension.mk_right, Functor.LeftExtension.mk_hom, blockExtension,
      Functor.comp_map, Functor.whiskeringLeft, Functor.whiskerLeft_app,
      Functor.lan, CostructuredArrow.map_obj_left, CostructuredArrow.map_obj_hom] at hcoc ⊢
    rw [Functor.map_comp, Category.assoc] at hcoc
    exact hcoc
  have hR : (ext.coconeAt (upperHalfPlaneInclusion.obj u)).ι.app g ≫
      (IsColimit.coconePointUniqueUpToIso (hpt (upperHalfPlaneInclusion.obj u))
        (isColimitBlockIntervalCocone R a b u)).hom ≫ G.map f =
      (blockIntervalCocone R a b u).ι.app g ≫ G.map f := by
    rw [← Category.assoc]
    exact congrArg (· ≫ G.map f) (IsColimit.comp_coconePointUniqueUpToIso_hom
      (hpt (upperHalfPlaneInclusion.obj u)) (isColimitBlockIntervalCocone R a b u) g)
  change (ext.coconeAt (upperHalfPlaneInclusion.obj u)).ι.app g ≫
      ((blockExtension R).obj F).map f ≫ _ =
    (ext.coconeAt (upperHalfPlaneInclusion.obj u)).ι.app g ≫ _ ≫ G.map f
  rw [hL, hR]
  -- Step 3: Verify commutativity according to membership of `v` and `g.left`.
  classical
  by_cases hv : v ∈ zigzagBlock a b
  · by_cases hg : g.left ∈ ZigzagPoset.ofInt '' Set.Icc a b
    · have hg_mem : g.left ∈ ZigzagPoset.ofInt '' Set.Icc a b := hg
      obtain ⟨k, hk, hgk⟩ := hg
      have hk' : g.left.toInt ∈ Set.Icc a b := by
        simpa only [← hgk, ZigzagPoset.toInt_ofInt] using hk
      have hkb := arrow_kBounds g
      have hv0 := mem_zigzagBlock_iff.mp hv
      have huv := UpperHalfPlane.le_iff.mp f.le
      have hu : u ∈ zigzagBlock a b := mem_zigzagBlock_iff.mpr ⟨hv0.1,
        (real_le_fstInt_ofInt_iff.mpr hkb.1).trans
          (Int.cast_le.mpr (ZigzagPoset.fstInt_ofInt_mono hk'.2)),
        (Int.cast_le.mpr (ZigzagPoset.sndInt_ofInt_mono hk'.1)).trans
          (sndInt_ofInt_le_real_iff.mpr hkb.2),
        fun ha ↦ (hv0.2.2.2.1 ha).trans_le huv.1, fun hb ↦ huv.2.trans_lt (hv0.2.2.2.2 hb)⟩
      dsimp only [blockIntervalCocone]
      simp only [hu, hv, hg_mem, CostructuredArrow.map_obj_left, and_self, ↓reduceDIte]
      rw [Category.assoc, intervalModule_iso_inv_comp_map]
    · exact (isZero_intervalModule_obj_of_notMem R hg).eq_of_src _ _
  · exact (isZero_intervalModule_obj_of_notMem R hv).eq_of_tgt _ _

end ZigzagBlockSection

section ZigzagInterleavingSection

/-- Extended interleaving distance in `ℝ≥0∞` between zigzag persistence modules over `R`,
defined via `blockExtension R` and the shift ray `ε ↦ (-ε, ε)` on `UpperHalfPlane`. -/
noncomputable def zigzagInterleavingDist {R : Type u} [Ring R]
    (M N : Preorder.Diagram ZigzagPoset (ModuleCat.{u} R)) : ℝ≥0∞ :=
  interleavingDist upperHalfPlaneShiftRay monotone_upperHalfPlaneShiftRay
    ((blockExtension R).obj M) ((blockExtension R).obj N)

/-- Definitional formula for `zigzagInterleavingDist`. -/
theorem zigzagInterleavingDist_def {R : Type u} [Ring R]
    (M N : Preorder.Diagram ZigzagPoset (ModuleCat.{u} R)) :
    zigzagInterleavingDist M N =
      interleavingDist upperHalfPlaneShiftRay monotone_upperHalfPlaneShiftRay
        ((blockExtension R).obj M) ((blockExtension R).obj N) := by rfl

/-- Natural isomorphism invariance of `zigzagInterleavingDist`. -/
theorem zigzagInterleavingDist_eq_zero_of_iso {R : Type u} [Ring R]
    {M N : Preorder.Diagram ZigzagPoset (ModuleCat.{u} R)} (e : M ≅ N) :
    zigzagInterleavingDist M N = 0 :=
  interleavingDist_eq_zero_of_iso _ _ ((blockExtension R).mapIso e)

/-- Self-distance under `zigzagInterleavingDist` is `0`. -/
@[simp]
theorem zigzagInterleavingDist_self {R : Type u} [Ring R]
    (M : Preorder.Diagram ZigzagPoset (ModuleCat.{u} R)) :
    zigzagInterleavingDist M M = 0 :=
  interleavingDist_self _ _ _

/-- Symmetry of `zigzagInterleavingDist`. -/
theorem zigzagInterleavingDist_comm {R : Type u} [Ring R]
    (M N : Preorder.Diagram ZigzagPoset (ModuleCat.{u} R)) :
    zigzagInterleavingDist M N = zigzagInterleavingDist N M :=
  interleavingDist_comm _ _ _ _

/-- Triangle inequality for `zigzagInterleavingDist` in `ℝ≥0∞`. -/
theorem zigzagInterleavingDist_triangle {R : Type u} [Ring R]
    (M N P : Preorder.Diagram ZigzagPoset (ModuleCat.{u} R)) :
    zigzagInterleavingDist M P ≤ zigzagInterleavingDist M N + zigzagInterleavingDist N P :=
  interleavingDist_triangle _ _ _ _ _

private lemma interleavingDist_congr_iso {P : Type*} [AddCommMonoid P] [Preorder P]
    [IsOrderedAddMonoid P] {C : Type*} [Category* C] (σ : ℝ≥0 →+ P) (hσ : Monotone σ)
    {F₁ F₁' F₂ F₂' : P ⥤ C} (e₁ : F₁ ≅ F₁') (e₂ : F₂ ≅ F₂') :
    interleavingDist σ hσ F₁ F₂ = interleavingDist σ hσ F₁' F₂' := by
  have hle : ∀ {A₁ A₁' A₂ A₂' : P ⥤ C}, (A₁ ≅ A₁') → (A₂ ≅ A₂') →
      interleavingDist σ hσ A₁ A₂ ≤ interleavingDist σ hσ A₁' A₂' :=
    fun {A₁ A₁' A₂ A₂'} i₁ i₂ ↦ by
      have h1 := interleavingDist_triangle σ hσ A₁ A₁' A₂
      have h2 := interleavingDist_triangle σ hσ A₁' A₂' A₂
      rw [interleavingDist_eq_zero_of_iso σ hσ i₁, zero_add] at h1
      rw [interleavingDist_eq_zero_of_iso σ hσ i₂.symm, add_zero] at h2
      exact h1.trans h2
  exact le_antisymm (hle e₁ e₂) (hle e₁.symm e₂.symm)

private lemma false_of_interval_witness (R : Type u) [Ring R] [Nontrivial R]
    {I J : Set UpperHalfPlane} [I.OrdConnected] [J.OrdConnected] {δ : ℝ≥0}
    (hI : Interleaving (intervalModule R I) (intervalModule R J)
      (monotone_shift_nonneg monotone_upperHalfPlaneShiftRay δ))
    {u : UpperHalfPlane} (hu : u ∈ I)
    (hu2 : u + upperHalfPlaneShiftRay δ + upperHalfPlaneShiftRay δ ∈ I)
    (hu1 : u + upperHalfPlaneShiftRay δ ∉ J) : False := by
  have hv := monotone_shift_nonneg monotone_upperHalfPlaneShiftRay δ
  have hle : u ≤ u + upperHalfPlaneShiftRay δ + upperHalfPlaneShiftRay δ :=
    (le_add_of_nonneg_right hv).trans (le_add_of_nonneg_right hv)
  have hzero : hI.φ u ≫ hI.ψ (u + upperHalfPlaneShiftRay δ) = 0 := by
    rw [(isZero_intervalModule_obj_of_notMem R hu1).eq_of_tgt (hI.φ u) 0, Limits.zero_comp]
  rw [hI.φ_ψ u] at hzero
  have hid : (intervalModuleObjIso R hu).inv ≫ (intervalModule R I).map (homOfLE hle) ≫
      (intervalModuleObjIso R hu2).hom = 𝟙 (ModuleCat.of R R) := by
    rw [← Category.assoc, intervalModule_iso_inv_comp_map R (homOfLE hle) hu hu2, Iso.inv_hom_id]
  have heq : (𝟙 (ModuleCat.of R R) : ModuleCat.of R R ⟶ ModuleCat.of R R) = 0 := by
    rw [← hid, hzero, Limits.zero_comp, Limits.comp_zero]
  exact one_ne_zero (α := R)
    (by simpa using congrArg (fun f : ModuleCat.of R R ⟶ ModuleCat.of R R ↦ f.hom (1 : R)) heq)

private lemma source_singleton_shift_zero (R : Type u) [Ring R] {a m : ℤ} (ha : a = 2 * m + 1)
    {u w : UpperHalfPlane} (f : u ⟶ w)
    (hw : (1 : ℝ) ≤ (w.sndReal - u.sndReal) + (u.fstReal - w.fstReal)) :
    0 = (intervalModule R (zigzagBlock a a)).map f := by
  subst ha
  by_cases hu : u ∈ zigzagBlock (2 * m + 1) (2 * m + 1)
  · refine (intervalModule_map_eq_zero_of_notMem_right R _ fun hu' ↦ ?_).symm
    have h1 := (mem_zigzagBlock_odd_odd_iff (m := m) (n := m)).mp hu
    have h2 := (mem_zigzagBlock_odd_odd_iff (m := m) (n := m)).mp hu'
    push_cast at h1 h2
    linarith [u.fstReal_le_sndReal]
  · exact (intervalModule_map_eq_zero_of_notMem_left R _ hu).symm

/-- Exact separation witness: `zigzagInterleavingDist` between odd source singletons at `1` and
`3` equals `1 / 4`. -/
theorem zigzagInterleavingDist_intervalModule_source_pair (R : Type u) [Ring R] [Nontrivial R] :
    zigzagInterleavingDist (intervalModule R (ZigzagPoset.ofInt '' Set.Icc 1 1))
      (intervalModule R (ZigzagPoset.ofInt '' Set.Icc 3 3)) = ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
  rw [zigzagInterleavingDist_def, interleavingDist_congr_iso _ _
    (blockExtensionIntervalModuleIso R 1 1) (blockExtensionIntervalModuleIso R 3 3)]
  refine le_antisymm ?_ ?_
  · refine interleavingDist_le_of_interleaving (I :=
      { φ := fun _ ↦ 0
        ψ := fun _ ↦ 0
        naturality_φ := fun _ ↦ by simp
        naturality_ψ := fun _ ↦ by simp
        φ_ψ := fun u ↦ by
          rw [Limits.zero_comp]
          refine source_singleton_shift_zero R (m := 0) rfl _ ?_
          simp only [UpperHalfPlane.fstReal_add, upperHalfPlaneShiftRay_fstReal,
            UpperHalfPlane.sndReal_add, upperHalfPlaneShiftRay_sndReal]
          push_cast
          linarith
        ψ_φ := fun u ↦ by
          rw [Limits.zero_comp]
          refine source_singleton_shift_zero R (m := 1) rfl _ ?_
          simp only [UpperHalfPlane.fstReal_add, upperHalfPlaneShiftRay_fstReal,
            UpperHalfPlane.sndReal_add, upperHalfPlaneShiftRay_sndReal]
          push_cast
          linarith })
  · rw [interleavingDist_def, le_sInf_iff]
    rintro _ ⟨δ, ⟨I⟩, rfl⟩
    rw [ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
    by_contra! hlt
    have hδ_lt : (δ : ℝ) < 1 / 4 := by
      norm_num at hlt
      exact hlt
    let u := UpperHalfPlane.mk (1 / 2) (1 / 2) le_rfl
    have hu : u ∈ zigzagBlock 1 1 :=
      (mem_zigzagBlock_odd_odd_iff (m := 0) (n := 0)).mpr ⟨le_rfl, by norm_num [u], by norm_num [u]⟩
    have hu2 : u + upperHalfPlaneShiftRay δ + upperHalfPlaneShiftRay δ ∈ zigzagBlock 1 1 :=
      (mem_zigzagBlock_odd_odd_iff (m := 0) (n := 0)).mpr
        ⟨le_rfl, by simp [u]; linarith, by simp [u]; linarith⟩
    exact false_of_interval_witness R I hu hu2 fun hmem ↦ by
      have h3 := (mem_zigzagBlock_odd_odd_iff (m := 1) (n := 1)).mp hmem
      simp only [UpperHalfPlane.fstReal_add, upperHalfPlaneShiftRay_fstReal,
        Int.cast_one, u] at h3
      linarith [δ.coe_nonneg]

/-- Infinite separation witness: `zigzagInterleavingDist` between sink singleton `0` and source
singleton `1` is `⊤`. -/
theorem zigzagInterleavingDist_intervalModule_sink_source (R : Type u) [Ring R] [Nontrivial R] :
    zigzagInterleavingDist (intervalModule R (ZigzagPoset.ofInt '' Set.Icc 0 0))
      (intervalModule R (ZigzagPoset.ofInt '' Set.Icc 1 1)) = ⊤ := by
  rw [zigzagInterleavingDist_def,
    interleavingDist_congr_iso _ _ (blockExtensionIntervalModuleIso R 0 0)
      (blockExtensionIntervalModuleIso R 1 1), interleavingDist_eq_top_iff]
  intro δ
  refine ⟨fun I ↦ ?_⟩
  let u := UpperHalfPlane.mk 0 0 le_rfl
  have hu : u ∈ zigzagBlock 0 0 :=
    (mem_zigzagBlock_even_even_iff (m := 0) (n := 0)).mpr ⟨le_rfl, by simp [u], by simp [u]⟩
  have hu2 : u + upperHalfPlaneShiftRay δ + upperHalfPlaneShiftRay δ ∈ zigzagBlock 0 0 :=
    (mem_zigzagBlock_even_even_iff (m := 0) (n := 0)).mpr ⟨le_rfl, by simp [u], by simp [u]⟩
  exact false_of_interval_witness R I hu hu2 fun hmem ↦ by
    have h1 := (mem_zigzagBlock_odd_odd_iff (m := 0) (n := 0)).mp hmem
    simp only [UpperHalfPlane.fstReal_add, upperHalfPlaneShiftRay_fstReal,
      Int.cast_zero, u] at h1
    linarith [δ.coe_nonneg]

end ZigzagInterleavingSection

end PaperLib.CategoryTheory

end

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.KnotTheory.GaussCode.Canonical
public import PaperLib.KnotTheory.GaussCode.Interlace
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Knotoid Gauss Diagrams: Chord Sides, Degrees, Intersection Indices, and Index Functions

This module develops the combinatorial theory of Gauss diagrams of oriented knotoids on top of
`TauCeti.BasedOrientedGaussCode`. Cutting the Gauss circle at the leg–head basepoint identifies
the traversal with `Fin (2 * n)`.

For each chord `c : Fin n`:

* `inInterior D c` and `inExterior D c` partition visits distinct from `c` into the non-lead arc
  strictly between `D.firstVisit c` and `D.secondVisit c` and the complementary lead arc containing
  the leg–head basepoint.
* `pointsIntoLead D c` (`λ(c)`) and `pointsOutOfLead D c` (`ρ(c)`) are the chords transverse to `c`
  directed into and out of the lead side of `c`, respectively.
* `pointsRight D c` (`r(c)`) and `pointsLeft D c` (`l(c)`) are the chords transverse to `c`
  directed to the right-hand side and left-hand side of `c`, respectively.
* `degree D c` (`d(c)`) and `intersectionIndex D c` (`i(c)`) satisfy `|d(c)| = |i(c)|` and the
  global skew-symmetry identity `∑ c, d(c) * sgn(c) = 0`.
* `KnotTheory.GaussCode.PhaseRing m := AddMonoidAlgebra ℤ (ZMod m)` realizes the quotient Laurent
  polynomial ring `ℤ[v, v⁻¹] / (v^m - 1)` (recovering `ℤ[v, v⁻¹]` when `m = 0`), hosting the
  chord index functions `gIndex` (`g_c(v)`) and `nthGIndex` (`g_c^k(v)`).

## Main declarations

* `KnotTheory.GaussCode.PhaseRing`, `KnotTheory.GaussCode.phaseVar`,
  `KnotTheory.GaussCode.phaseRingCast`, `KnotTheory.GaussCode.phaseRingInvEquiv`,
  `KnotTheory.GaussCode.phaseRingEvalOne`.
* `TauCeti.BasedOrientedGaussCode.inInterior`, `TauCeti.BasedOrientedGaussCode.inExterior`,
  `TauCeti.BasedOrientedGaussCode.isLeadLeft`,
  `TauCeti.BasedOrientedGaussCode.pointsIntoLead`, `TauCeti.BasedOrientedGaussCode.pointsOutOfLead`,
  `TauCeti.BasedOrientedGaussCode.pointsRight`, `TauCeti.BasedOrientedGaussCode.pointsLeft`.
* `TauCeti.BasedOrientedGaussCode.degree`, `TauCeti.BasedOrientedGaussCode.intersectionIndex`,
  `TauCeti.BasedOrientedGaussCode.sum_degree_mul_sign_eq_zero`,
  `TauCeti.BasedOrientedGaussCode.nthDegree`,
  `TauCeti.BasedOrientedGaussCode.gIndex`, `TauCeti.BasedOrientedGaussCode.nthGIndex`.
-/

public section

namespace KnotTheory.GaussCode

/-! ### Phase Rings `ℤ[v, v⁻¹] / (v^m - 1)` -/

/-- The quotient Laurent polynomial ring `ℤ[v, v⁻¹] / (v^m - 1)` for `m : ℕ`, realized as the
group algebra `AddMonoidAlgebra ℤ (ZMod m)`. When `m = 0`, `ZMod 0 = ℤ`, recovering `ℤ[v, v⁻¹]`. -/
abbrev PhaseRing (m : ℕ) : Type := AddMonoidAlgebra ℤ (ZMod m)

/-- The canonical monomial `v^k` in `PhaseRing m` for `k : ℤ`. -/
noncomputable def phaseVar {m : ℕ} (k : ℤ) : PhaseRing m :=
  AddMonoidAlgebra.single (k : ZMod m) 1

/-- Definitional formula for `phaseVar`. -/
theorem phaseVar_def {m : ℕ} (k : ℤ) :
    (phaseVar k : PhaseRing m) = AddMonoidAlgebra.single (k : ZMod m) 1 := by
  rfl

/-- `phaseVar` sends `0` to `1`. -/
@[simp]
theorem phaseVar_zero (m : ℕ) : (phaseVar 0 : PhaseRing m) = 1 := by
  rw [phaseVar, Int.cast_zero, AddMonoidAlgebra.one_def]

/-- `phaseVar` turns addition in `ℤ` into multiplication in `PhaseRing m`. -/
@[simp]
theorem phaseVar_add {m : ℕ} (a b : ℤ) :
    (phaseVar (a + b) : PhaseRing m) = phaseVar a * phaseVar b := by
  simp [phaseVar, AddMonoidAlgebra.single_mul_single]

/-- Negating the exponent of `phaseVar` gives its multiplicative inverse. -/
theorem phaseVar_neg_mul {m : ℕ} (a : ℤ) :
    (phaseVar (-a) : PhaseRing m) * phaseVar a = 1 := by
  rw [← phaseVar_add, neg_add_cancel, phaseVar_zero]

/-- If `m ∣ k`, then `v^k = 1` in `PhaseRing m`. -/
theorem phaseVar_eq_one_of_dvd {m : ℕ} {k : ℤ} (hk : (m : ℤ) ∣ k) :
    (phaseVar k : PhaseRing m) = 1 := by
  rw [phaseVar, ← phaseVar_zero m, phaseVar]
  have hz : (k : ZMod m) = ((0 : ℤ) : ZMod m) := by
    rw [Int.cast_zero]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd k m).mpr hk
  rw [hz]

/-- `v^m = 1` in `PhaseRing m`. -/
@[simp]
theorem phaseVar_natCast_self (m : ℕ) : (phaseVar (m : ℤ) : PhaseRing m) = 1 :=
  phaseVar_eq_one_of_dvd dvd_rfl

/-- Adding a multiple of `m` to the exponent does not change `phaseVar`. -/
theorem phaseVar_add_natCast_mul {m : ℕ} (k q : ℤ) :
    (phaseVar (k + (m : ℤ) * q) : PhaseRing m) = phaseVar k := by
  rw [phaseVar_add, phaseVar_eq_one_of_dvd (dvd_mul_right (m : ℤ) q), mul_one]

/-- Adding a multiple of an integer `d` to the exponent does not change `phaseVar` in
`PhaseRing d.natAbs`. -/
theorem phaseVar_add_mul_natAbs {d : ℤ} (k q : ℤ) :
    (phaseVar (k + d * q) : PhaseRing d.natAbs) = phaseVar k := by
  have hdvd : (d.natAbs : ℤ) ∣ d * q :=
    dvd_mul_of_dvd_left (Int.natAbs_dvd.mpr dvd_rfl) q
  rw [phaseVar_add, phaseVar_eq_one_of_dvd hdvd, mul_one]

/-- Transport between `PhaseRing m₁` and `PhaseRing m₂` when `m₁ = m₂`. -/
noncomputable def phaseRingCast {m₁ m₂ : ℕ} (h : m₁ = m₂) : PhaseRing m₁ ≃+* PhaseRing m₂ :=
  Eq.recOn h (RingEquiv.refl _)

@[simp]
theorem phaseRingCast_refl (m : ℕ) : phaseRingCast (rfl : m = m) = RingEquiv.refl _ := by
  rfl

@[simp]
theorem phaseRingCast_phaseVar {m₁ m₂ : ℕ} (h : m₁ = m₂) (k : ℤ) :
    phaseRingCast h (phaseVar k) = phaseVar k := by
  subst h
  rfl

@[simp]
theorem phaseRingCast_trans {m₁ m₂ m₃ : ℕ} (h₁ : m₁ = m₂) (h₂ : m₂ = m₃) (p : PhaseRing m₁) :
    phaseRingCast h₂ (phaseRingCast h₁ p) = phaseRingCast (h₁.trans h₂) p := by
  subst h₁
  subst h₂
  rfl

/-- `phaseRingCast` commutes with `if _ then _ else 0`. -/
theorem phaseRingCast_ite_zero {m₁ m₂ : ℕ} (hm : m₁ = m₂) (P : Prop) [Decidable P]
    (x : PhaseRing m₁) :
    phaseRingCast hm (if P then x else 0) = if P then phaseRingCast hm x else 0 := by
  subst hm
  rfl

/-- The ring automorphism `v ↦ v⁻¹` of `PhaseRing m`. -/
noncomputable def phaseRingInvEquiv (m : ℕ) : PhaseRing m ≃+* PhaseRing m :=
  (AddMonoidAlgebra.domCongr ℤ ℤ (AddEquiv.neg (ZMod m))).toRingEquiv

@[simp]
theorem phaseRingInvEquiv_phaseVar (m : ℕ) (k : ℤ) :
    phaseRingInvEquiv m (phaseVar k) = phaseVar (-k) := by
  simp [phaseRingInvEquiv, phaseVar]

@[simp]
theorem phaseRingInvEquiv_involutive (m : ℕ) (p : PhaseRing m) :
    phaseRingInvEquiv m (phaseRingInvEquiv m p) = p := by
  ext a
  simp [phaseRingInvEquiv]

@[simp]
theorem phaseRingCast_phaseRingInvEquiv {m₁ m₂ : ℕ} (h : m₁ = m₂) (p : PhaseRing m₁) :
    phaseRingCast h (phaseRingInvEquiv m₁ p) = phaseRingInvEquiv m₂ (phaseRingCast h p) := by
  subst h
  rfl

/-- The augmentation homomorphism `v ↦ 1` from `PhaseRing m` to `ℤ`. -/
noncomputable def phaseRingEvalOne (m : ℕ) : PhaseRing m →+* ℤ :=
  (AddMonoidAlgebra.lift ℤ ℤ (ZMod m) (1 : Multiplicative (ZMod m) →* ℤ)).toRingHom

@[simp]
theorem phaseRingEvalOne_phaseVar (m : ℕ) (k : ℤ) :
    phaseRingEvalOne m (phaseVar k) = 1 := by
  simp [phaseRingEvalOne, phaseVar]

theorem phaseRingEvalOne_algebraMap (m : ℕ) (a : ℤ) :
    phaseRingEvalOne m (algebraMap ℤ (PhaseRing m) a) = a :=
  AlgHom.commutes (AddMonoidAlgebra.lift ℤ ℤ (ZMod m) (1 : Multiplicative (ZMod m) →* ℤ)) a

end KnotTheory.GaussCode

namespace TauCeti.BasedOrientedGaussCode

open scoped BigOperators
open KnotTheory.GaussCode

variable {n : ℕ}

/-! ### Chord Sides, Degrees, and Intersection Indices -/

section ChordGeometry

variable (D : BasedOrientedGaussCode n)

/-- Whether a visit `x` lies strictly inside the non-lead interval `(firstVisit c, secondVisit c)`
of chord `c` (the open arc between the two visits to `c` not containing the leg–head basepoint). -/
def inInterior (c : Fin n) (x : Fin (2 * n)) : Prop :=
  D.firstVisit c < x ∧ x < D.secondVisit c

theorem inInterior_def (c : Fin n) (x : Fin (2 * n)) :
    D.inInterior c x ↔ D.firstVisit c < x ∧ x < D.secondVisit c :=
  Iff.rfl

noncomputable instance instDecidableInInterior (c : Fin n) (x : Fin (2 * n)) :
    Decidable (D.inInterior c x) :=
  inferInstanceAs (Decidable (D.firstVisit c < x ∧ x < D.secondVisit c))

/-- Whether a visit `x` lies strictly inside the lead interval of chord `c` (the open arc
between the two visits to `c` containing the leg–head basepoint). -/
def inExterior (c : Fin n) (x : Fin (2 * n)) : Prop :=
  x < D.firstVisit c ∨ D.secondVisit c < x

theorem inExterior_def (c : Fin n) (x : Fin (2 * n)) :
    D.inExterior c x ↔ x < D.firstVisit c ∨ D.secondVisit c < x :=
  Iff.rfl

noncomputable instance instDecidableInExterior (c : Fin n) (x : Fin (2 * n)) :
    Decidable (D.inExterior c x) :=
  inferInstanceAs (Decidable (x < D.firstVisit c ∨ D.secondVisit c < x))

/-- `inInterior` and `inExterior` are mutually disjoint. -/
theorem not_inExterior_of_inInterior {c : Fin n} {x : Fin (2 * n)}
    (h : D.inInterior c x) : ¬ D.inExterior c x := by
  rcases h with ⟨h1, h2⟩
  rintro (hx | hx)
  · exact absurd (hx.trans h1) (lt_irrefl _)
  · exact absurd (h2.trans hx) (lt_irrefl _)

/-- Every visit with crossing label `e ≠ c` lies either strictly inside `inInterior c` or strictly
inside `inExterior c`. -/
theorem inInterior_or_inExterior_of_visit_ne {c : Fin n} {x : Fin (2 * n)}
    (hx : D.visit x ≠ c) : D.inInterior c x ∨ D.inExterior c x := by
  have h1 : x ≠ D.firstVisit c := fun h => hx (by simp [h])
  have h2 : x ≠ D.secondVisit c := fun h => hx (by simp [h])
  rcases lt_trichotomy x (D.firstVisit c) with hlt | rfl | hgt
  · exact Or.inr (Or.inl hlt)
  · exact (h1 rfl).elim
  · rcases lt_trichotomy x (D.secondVisit c) with hlt2 | rfl | hgt2
    · exact Or.inl ⟨hgt, hlt2⟩
    · exact (h2 rfl).elim
    · exact Or.inr (Or.inr hgt2)

/-- Whether the left-hand side of the directed chord `c` (from `overVisit c` to `underVisit c`) is
the lead side containing the leg–head basepoint. This holds iff `overVisit c < underVisit c`. -/
noncomputable def isLeadLeft (c : Fin n) : Bool :=
  decide (D.overVisit c < D.underVisit c)

theorem isLeadLeft_def (c : Fin n) :
    D.isLeadLeft c = decide (D.overVisit c < D.underVisit c) := by
  rfl

theorem isLeadLeft_eq_true_iff (c : Fin n) :
    D.isLeadLeft c = true ↔ D.overVisit c < D.underVisit c := by
  simp [isLeadLeft]

theorem isLeadLeft_eq_false_iff (c : Fin n) :
    D.isLeadLeft c = false ↔ D.underVisit c < D.overVisit c := by
  simp only [isLeadLeft, decide_eq_false_iff_not, not_lt]
  exact le_iff_lt_or_eq.trans (or_iff_left (D.overVisit_ne_underVisit c).symm)

/-- When `isLeadLeft c = true`, `firstVisit c = overVisit c`. -/
theorem firstVisit_eq_overVisit_of_isLeadLeft {c : Fin n} (h : D.isLeadLeft c = true) :
    D.firstVisit c = D.overVisit c := by
  rw [firstVisit_def]
  exact min_eq_left ((D.isLeadLeft_eq_true_iff c).mp h).le

/-- When `isLeadLeft c = true`, `secondVisit c = underVisit c`. -/
theorem secondVisit_eq_underVisit_of_isLeadLeft {c : Fin n} (h : D.isLeadLeft c = true) :
    D.secondVisit c = D.underVisit c := by
  rw [secondVisit_def]
  exact max_eq_right ((D.isLeadLeft_eq_true_iff c).mp h).le

/-- When `isLeadLeft c = false`, `firstVisit c = underVisit c`. -/
theorem firstVisit_eq_underVisit_of_not_isLeadLeft {c : Fin n} (h : D.isLeadLeft c = false) :
    D.firstVisit c = D.underVisit c := by
  rw [firstVisit_def]
  exact min_eq_right ((D.isLeadLeft_eq_false_iff c).mp h).le

/-- When `isLeadLeft c = false`, `secondVisit c = overVisit c`. -/
theorem secondVisit_eq_overVisit_of_not_isLeadLeft {c : Fin n} (h : D.isLeadLeft c = false) :
    D.secondVisit c = D.overVisit c := by
  rw [secondVisit_def]
  exact max_eq_left ((D.isLeadLeft_eq_false_iff c).mp h).le

/-- Chord `e` belongs to `λ(c)` (`pointsIntoLead D c e`) when `e` crosses `c` and points into the
lead side of `c` (from `inInterior c` at `overVisit e` to `inExterior c` at `underVisit e`). -/
def pointsIntoLead (c e : Fin n) : Prop :=
  D.inInterior c (D.overVisit e) ∧ D.inExterior c (D.underVisit e)

theorem pointsIntoLead_def (c e : Fin n) :
    D.pointsIntoLead c e ↔ D.inInterior c (D.overVisit e) ∧ D.inExterior c (D.underVisit e) :=
  Iff.rfl

noncomputable instance instDecidablePointsIntoLead (c e : Fin n) :
    Decidable (D.pointsIntoLead c e) :=
  inferInstanceAs (Decidable (D.inInterior c (D.overVisit e) ∧ D.inExterior c (D.underVisit e)))

/-- Chord `e` belongs to `ρ(c)` (`pointsOutOfLead D c e`) when `e` crosses `c` and points out of
the lead side of `c` (from `inExterior c` at `overVisit e` to `inInterior c` at `underVisit e`). -/
def pointsOutOfLead (c e : Fin n) : Prop :=
  D.inExterior c (D.overVisit e) ∧ D.inInterior c (D.underVisit e)

theorem pointsOutOfLead_def (c e : Fin n) :
    D.pointsOutOfLead c e ↔ D.inExterior c (D.overVisit e) ∧ D.inInterior c (D.underVisit e) :=
  Iff.rfl

noncomputable instance instDecidablePointsOutOfLead (c e : Fin n) :
    Decidable (D.pointsOutOfLead c e) :=
  inferInstanceAs (Decidable (D.inExterior c (D.overVisit e) ∧ D.inInterior c (D.underVisit e)))

/-- Chord `e` belongs to `r(c)` (`pointsRight D c e`) when `e` crosses `c` and points to the
right-hand side of `c`. -/
def pointsRight (c e : Fin n) : Prop :=
  if D.isLeadLeft c then D.pointsOutOfLead c e else D.pointsIntoLead c e

theorem pointsRight_def (c e : Fin n) :
    D.pointsRight c e ↔ if D.isLeadLeft c then D.pointsOutOfLead c e else D.pointsIntoLead c e :=
  Iff.rfl

noncomputable instance instDecidablePointsRight (c e : Fin n) :
    Decidable (D.pointsRight c e) :=
  inferInstanceAs (Decidable
    (if D.isLeadLeft c then D.pointsOutOfLead c e else D.pointsIntoLead c e))

/-- Chord `e` belongs to `l(c)` (`pointsLeft D c e`) when `e` crosses `c` and points to the
left-hand side of `c`. -/
def pointsLeft (c e : Fin n) : Prop :=
  if D.isLeadLeft c then D.pointsIntoLead c e else D.pointsOutOfLead c e

theorem pointsLeft_def (c e : Fin n) :
    D.pointsLeft c e ↔ if D.isLeadLeft c then D.pointsIntoLead c e else D.pointsOutOfLead c e :=
  Iff.rfl

noncomputable instance instDecidablePointsLeft (c e : Fin n) :
    Decidable (D.pointsLeft c e) :=
  inferInstanceAs (Decidable
    (if D.isLeadLeft c then D.pointsIntoLead c e else D.pointsOutOfLead c e))

/-- A chord never points into its own lead side. -/
@[simp]
theorem not_pointsIntoLead_self (c : Fin n) : ¬ D.pointsIntoLead c c := by
  rintro ⟨⟨h1, h2⟩, _⟩
  rw [D.firstVisit_def c] at h1
  rw [D.secondVisit_def c] at h2
  rcases min_choice (D.overVisit c) (D.underVisit c) with h | h <;>
    rcases max_choice (D.overVisit c) (D.underVisit c) with h' | h' <;> omega

/-- A chord never points out of its own lead side. -/
@[simp]
theorem not_pointsOutOfLead_self (c : Fin n) : ¬ D.pointsOutOfLead c c := by
  rintro ⟨_, ⟨h1, h2⟩⟩
  rw [D.firstVisit_def c] at h1
  rw [D.secondVisit_def c] at h2
  rcases min_choice (D.overVisit c) (D.underVisit c) with h | h <;>
    rcases max_choice (D.overVisit c) (D.underVisit c) with h' | h' <;> omega

@[simp]
theorem not_pointsRight_self (c : Fin n) : ¬ D.pointsRight c c := by
  rw [pointsRight]
  split_ifs
  · exact D.not_pointsOutOfLead_self c
  · exact D.not_pointsIntoLead_self c

@[simp]
theorem not_pointsLeft_self (c : Fin n) : ¬ D.pointsLeft c c := by
  rw [pointsLeft]
  split_ifs
  · exact D.not_pointsIntoLead_self c
  · exact D.not_pointsOutOfLead_self c

/-- Disjointness of `pointsIntoLead` and `pointsOutOfLead`. -/
theorem not_pointsOutOfLead_of_pointsIntoLead {c e : Fin n}
    (h : D.pointsIntoLead c e) : ¬ D.pointsOutOfLead c e := by
  rintro ⟨ho, _⟩
  exact D.not_inExterior_of_inInterior h.1 ho

/-- Disjointness of `pointsRight` and `pointsLeft`. -/
theorem not_pointsLeft_of_pointsRight {c e : Fin n}
    (h : D.pointsRight c e) : ¬ D.pointsLeft c e := by
  rw [pointsRight] at h
  rw [pointsLeft]
  cases hl : D.isLeadLeft c <;> simp only [hl, Bool.false_eq_true, ↓reduceIte] at h ⊢
  · exact D.not_pointsOutOfLead_of_pointsIntoLead h
  · exact fun h' => D.not_pointsOutOfLead_of_pointsIntoLead h' h

private theorem eq_firstVisit_and_eq_secondVisit_of_lt {i₁ i₂ : Fin (2 * n)} {c : Fin n}
    (hlt : i₁ < i₂) (h1 : D.visit i₁ = c) (h2 : D.visit i₂ = c) :
    i₁ = D.firstVisit c ∧ i₂ = D.secondVisit c := by
  have h1' : i₁ = D.firstVisit c ∨ i₁ = D.secondVisit c :=
    (D.visit_eq_iff_eq_firstVisit_or_secondVisit i₁ c).mp h1
  have h2' : i₂ = D.firstVisit c ∨ i₂ = D.secondVisit c :=
    (D.visit_eq_iff_eq_firstVisit_or_secondVisit i₂ c).mp h2
  have hfs := D.firstVisit_lt_secondVisit c
  rcases h1' with rfl | rfl <;> rcases h2' with rfl | rfl <;> omega

/-- Characterization of interlacing in terms of `pointsIntoLead` and `pointsOutOfLead`. -/
theorem interlaces_iff_pointsIntoLead_or_pointsOutOfLead (c e : Fin n) :
    D.Interlaces c e ↔ D.pointsIntoLead c e ∨ D.pointsOutOfLead c e := by
  by_cases hce : c = e
  · subst hce
    simp
  have h1 := D.inInterior_or_inExterior_of_visit_ne (c := c) (x := D.overVisit e)
    (by simp [Ne.symm hce])
  have h2 := D.inInterior_or_inExterior_of_visit_ne (c := c) (x := D.underVisit e)
    (by simp [Ne.symm hce])
  constructor
  · rw [interlaces_def]
    rintro ⟨i₁, j₁, i₂, j₂, hij, hji, hij2, h⟩
    have hc_pair : (i₁ = D.firstVisit c ∧ i₂ = D.secondVisit c) ∨
        (j₁ = D.firstVisit c ∧ j₂ = D.secondVisit c) := by
      rcases h with ⟨h1', h2', -, -⟩ | ⟨-, -, h1', h2'⟩
      · exact Or.inl (D.eq_firstVisit_and_eq_secondVisit_of_lt (hij.trans hji) h1' h2')
      · exact Or.inr (D.eq_firstVisit_and_eq_secondVisit_of_lt (hji.trans hij2) h1' h2')
    have he_pair : (i₁ = D.firstVisit e ∧ i₂ = D.secondVisit e) ∨
        (j₁ = D.firstVisit e ∧ j₂ = D.secondVisit e) := by
      rcases h with ⟨-, -, h1', h2'⟩ | ⟨h1', h2', -, -⟩
      · exact Or.inr (D.eq_firstVisit_and_eq_secondVisit_of_lt (hji.trans hij2) h1' h2')
      · exact Or.inl (D.eq_firstVisit_and_eq_secondVisit_of_lt (hij.trans hji) h1' h2')
    rcases h1 with ho1 | ho2 <;> rcases h2 with hu1 | hu2
    · exfalso
      rcases ho1 with ⟨a1, a2⟩
      rcases hu1 with ⟨b1, b2⟩
      have hf : D.firstVisit c < D.firstVisit e := by
        rw [D.firstVisit_def e]
        exact lt_min a1 b1
      have hs : D.secondVisit e < D.secondVisit c := by
        rw [D.secondVisit_def e]
        exact max_lt a2 b2
      rcases hc_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases he_pair with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> omega
    · exact Or.inl ⟨ho1, hu2⟩
    · exact Or.inr ⟨ho2, hu1⟩
    · exfalso
      have he_out : (D.firstVisit e < D.firstVisit c ∨ D.secondVisit c < D.firstVisit e) ∧
          (D.secondVisit e < D.firstVisit c ∨ D.secondVisit c < D.secondVisit e) := by
        rw [D.firstVisit_def e, D.secondVisit_def e]
        rcases ho2 with h1' | h1' <;> rcases hu2 with h2' | h2'
        · exact ⟨Or.inl (min_lt_of_left_lt h1'), Or.inl (max_lt h1' h2')⟩
        · exact ⟨Or.inl (min_lt_of_left_lt h1'), Or.inr (lt_max_of_lt_right h2')⟩
        · exact ⟨Or.inl (min_lt_of_right_lt h2'), Or.inr (lt_max_of_lt_left h1')⟩
        · exact ⟨Or.inr (lt_min h1' h2'), Or.inr (lt_max_of_lt_left h1')⟩
      rcases hc_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases he_pair with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> omega
  · rw [interlaces_def]
    rintro (⟨⟨ho1, ho2⟩, hu1 | hu2⟩ | ⟨ho1 | ho2, ⟨hu1, hu2⟩⟩)
    · refine ⟨D.underVisit e, D.firstVisit c, D.overVisit e, D.secondVisit c, hu1, ho1, ho2,
        Or.inr ⟨by simp, by simp, by simp, by simp⟩⟩
    · refine ⟨D.firstVisit c, D.overVisit e, D.secondVisit c, D.underVisit e, ho1, ho2, hu2,
        Or.inl ⟨by simp, by simp, by simp, by simp⟩⟩
    · refine ⟨D.overVisit e, D.firstVisit c, D.underVisit e, D.secondVisit c, ho1, hu1, hu2,
        Or.inr ⟨by simp, by simp, by simp, by simp⟩⟩
    · refine ⟨D.firstVisit c, D.underVisit e, D.secondVisit c, D.overVisit e, hu1, hu2, ho2,
        Or.inl ⟨by simp, by simp, by simp, by simp⟩⟩

/-- Characterization of interlacing in terms of `pointsRight` and `pointsLeft`. -/
theorem interlaces_iff_pointsRight_or_pointsLeft (c e : Fin n) :
    D.Interlaces c e ↔ D.pointsRight c e ∨ D.pointsLeft c e := by
  rw [D.interlaces_iff_pointsIntoLead_or_pointsOutOfLead, pointsRight, pointsLeft]
  split_ifs <;> tauto

/-- **Fundamental skew-symmetry of chord sides**: chord `e` points to the right-hand side of
chord `c` if and only if chord `c` points to the left-hand side of chord `e`. -/
theorem pointsRight_iff_pointsLeft (c e : Fin n) :
    D.pointsRight c e ↔ D.pointsLeft e c := by
  have h_not_both : ∀ a b, D.pointsRight a b → D.pointsRight b a → False := by
    intro a b hab hba
    rw [pointsRight] at hab hba
    rcases hl : D.isLeadLeft a with _ | _ <;> rcases hr : D.isLeadLeft b with _ | _
    · simp only [hl, Bool.false_eq_true, ↓reduceIte] at hab
      simp only [hr, Bool.false_eq_true, ↓reduceIte] at hba
      have ha1 := D.firstVisit_eq_underVisit_of_not_isLeadLeft hl
      have ha2 := D.secondVisit_eq_overVisit_of_not_isLeadLeft hl
      have hb1 := D.firstVisit_eq_underVisit_of_not_isLeadLeft hr
      have hb2 := D.secondVisit_eq_overVisit_of_not_isLeadLeft hr
      rcases hab with ⟨⟨h1', h2'⟩, h3' | h3'⟩ <;> rcases hba with ⟨⟨k1, k2⟩, k3 | k3⟩ <;> omega
    · simp only [hl, Bool.false_eq_true, ↓reduceIte] at hab
      simp only [hr, ↓reduceIte] at hba
      have ha1 := D.firstVisit_eq_underVisit_of_not_isLeadLeft hl
      have ha2 := D.secondVisit_eq_overVisit_of_not_isLeadLeft hl
      have hb1 := D.firstVisit_eq_overVisit_of_isLeadLeft hr
      have hb2 := D.secondVisit_eq_underVisit_of_isLeadLeft hr
      rcases hab with ⟨⟨h1', h2'⟩, h3' | h3'⟩ <;> rcases hba with ⟨k1 | k1, ⟨k2, k3⟩⟩ <;> omega
    · simp only [hl, ↓reduceIte] at hab
      simp only [hr, Bool.false_eq_true, ↓reduceIte] at hba
      have ha1 := D.firstVisit_eq_overVisit_of_isLeadLeft hl
      have ha2 := D.secondVisit_eq_underVisit_of_isLeadLeft hl
      have hb1 := D.firstVisit_eq_underVisit_of_not_isLeadLeft hr
      have hb2 := D.secondVisit_eq_overVisit_of_not_isLeadLeft hr
      rcases hab with ⟨h1' | h1', ⟨h2', h3'⟩⟩ <;> rcases hba with ⟨⟨k1, k2⟩, k3 | k3⟩ <;> omega
    · simp only [hl, ↓reduceIte] at hab
      simp only [hr, ↓reduceIte] at hba
      have ha1 := D.firstVisit_eq_overVisit_of_isLeadLeft hl
      have ha2 := D.secondVisit_eq_underVisit_of_isLeadLeft hl
      have hb1 := D.firstVisit_eq_overVisit_of_isLeadLeft hr
      have hb2 := D.secondVisit_eq_underVisit_of_isLeadLeft hr
      rcases hab with ⟨h1' | h1', ⟨h2', h3'⟩⟩ <;> rcases hba with ⟨k1 | k1, ⟨k2, k3⟩⟩ <;> omega
  constructor
  · intro hce
    have hinter : D.Interlaces e c :=
      ((D.interlaces_iff_pointsRight_or_pointsLeft c e).mpr (Or.inl hce)).symm
    rcases (D.interlaces_iff_pointsRight_or_pointsLeft e c).mp hinter with hec | hec
    · exact absurd hce (fun h => h_not_both c e h hec)
    · exact hec
  · intro hec
    have hinter : D.Interlaces c e :=
      ((D.interlaces_iff_pointsRight_or_pointsLeft e c).mpr (Or.inr hec)).symm
    rcases (D.interlaces_iff_pointsRight_or_pointsLeft c e).mp hinter with hce | hce
    · exact hce
    · have hinter' : D.Interlaces e c :=
        ((D.interlaces_iff_pointsRight_or_pointsLeft c e).mpr (Or.inr hce)).symm
      rcases (D.interlaces_iff_pointsRight_or_pointsLeft e c).mp hinter' with hec_r | _
      · exact absurd hec (D.not_pointsLeft_of_pointsRight hec_r)
      · rw [pointsLeft] at hce hec
        rcases hl : D.isLeadLeft c with _ | _ <;> rcases hr : D.isLeadLeft e with _ | _
        · simp only [hl, Bool.false_eq_true, ↓reduceIte] at hce
          simp only [hr, Bool.false_eq_true, ↓reduceIte] at hec
          have ha1 := D.firstVisit_eq_underVisit_of_not_isLeadLeft hl
          have ha2 := D.secondVisit_eq_overVisit_of_not_isLeadLeft hl
          have hb1 := D.firstVisit_eq_underVisit_of_not_isLeadLeft hr
          have hb2 := D.secondVisit_eq_overVisit_of_not_isLeadLeft hr
          rcases hce with ⟨h1 | h1, ⟨h2, h3⟩⟩ <;> rcases hec with ⟨k1 | k1, ⟨k2, k3⟩⟩ <;> omega
        · simp only [hl, Bool.false_eq_true, ↓reduceIte] at hce
          simp only [hr, ↓reduceIte] at hec
          have ha1 := D.firstVisit_eq_underVisit_of_not_isLeadLeft hl
          have ha2 := D.secondVisit_eq_overVisit_of_not_isLeadLeft hl
          have hb1 := D.firstVisit_eq_overVisit_of_isLeadLeft hr
          have hb2 := D.secondVisit_eq_underVisit_of_isLeadLeft hr
          rcases hce with ⟨h1 | h1, ⟨h2, h3⟩⟩ <;> rcases hec with ⟨⟨k1, k2⟩, k3 | k3⟩ <;> omega
        · simp only [hl, ↓reduceIte] at hce
          simp only [hr, Bool.false_eq_true, ↓reduceIte] at hec
          have ha1 := D.firstVisit_eq_overVisit_of_isLeadLeft hl
          have ha2 := D.secondVisit_eq_underVisit_of_isLeadLeft hl
          have hb1 := D.firstVisit_eq_underVisit_of_not_isLeadLeft hr
          have hb2 := D.secondVisit_eq_overVisit_of_not_isLeadLeft hr
          rcases hce with ⟨⟨h1, h2⟩, h3 | h3⟩ <;> rcases hec with ⟨k1 | k1, ⟨k2, k3⟩⟩ <;> omega
        · simp only [hl, ↓reduceIte] at hce
          simp only [hr, ↓reduceIte] at hec
          have ha1 := D.firstVisit_eq_overVisit_of_isLeadLeft hl
          have ha2 := D.secondVisit_eq_underVisit_of_isLeadLeft hl
          have hb1 := D.firstVisit_eq_overVisit_of_isLeadLeft hr
          have hb2 := D.secondVisit_eq_underVisit_of_isLeadLeft hr
          rcases hce with ⟨⟨h1, h2⟩, h3 | h3⟩ <;> rcases hec with ⟨⟨k1, k2⟩, k3 | k3⟩ <;> omega

/-- Chord `e` points to the left-hand side of `c` iff `c` points to the right-hand side of `e`. -/
theorem pointsLeft_iff_pointsRight (c e : Fin n) :
    D.pointsLeft c e ↔ D.pointsRight e c :=
  (D.pointsRight_iff_pointsLeft e c).symm

/-! ### Chord Side Finsets, Degrees, and Index Functions -/

section Finsets

/-- The set `r(c)` of chords passing through `c` and pointing to its right-hand side. -/
noncomputable def rightFinset (c : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun e => D.pointsRight c e

theorem rightFinset_def (c : Fin n) :
    D.rightFinset c = Finset.univ.filter fun e => D.pointsRight c e := by
  rfl

@[simp]
theorem mem_rightFinset (c e : Fin n) : e ∈ D.rightFinset c ↔ D.pointsRight c e := by
  simp [rightFinset]

/-- The set `l(c)` of chords passing through `c` and pointing to its left-hand side. -/
noncomputable def leftFinset (c : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun e => D.pointsLeft c e

theorem leftFinset_def (c : Fin n) :
    D.leftFinset c = Finset.univ.filter fun e => D.pointsLeft c e := by
  rfl

@[simp]
theorem mem_leftFinset (c e : Fin n) : e ∈ D.leftFinset c ↔ D.pointsLeft c e := by
  simp [leftFinset]

/-- The set `r^+(c)` of positive chords in `r(c)`. -/
noncomputable def rightPosFinset (c : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun e => D.pointsRight c e ∧ D.sign e = 1

theorem rightPosFinset_def (c : Fin n) :
    D.rightPosFinset c = Finset.univ.filter fun e => D.pointsRight c e ∧ D.sign e = 1 := by
  rfl

@[simp]
theorem mem_rightPosFinset (c e : Fin n) :
    e ∈ D.rightPosFinset c ↔ D.pointsRight c e ∧ D.sign e = 1 := by
  simp [rightPosFinset]

/-- The set `r^-(c)` of negative chords in `r(c)`. -/
noncomputable def rightNegFinset (c : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun e => D.pointsRight c e ∧ D.sign e = -1

theorem rightNegFinset_def (c : Fin n) :
    D.rightNegFinset c = Finset.univ.filter fun e => D.pointsRight c e ∧ D.sign e = -1 := by
  rfl

@[simp]
theorem mem_rightNegFinset (c e : Fin n) :
    e ∈ D.rightNegFinset c ↔ D.pointsRight c e ∧ D.sign e = -1 := by
  simp [rightNegFinset]

/-- The set `l^+(c)` of positive chords in `l(c)`. -/
noncomputable def leftPosFinset (c : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun e => D.pointsLeft c e ∧ D.sign e = 1

theorem leftPosFinset_def (c : Fin n) :
    D.leftPosFinset c = Finset.univ.filter fun e => D.pointsLeft c e ∧ D.sign e = 1 := by
  rfl

@[simp]
theorem mem_leftPosFinset (c e : Fin n) :
    e ∈ D.leftPosFinset c ↔ D.pointsLeft c e ∧ D.sign e = 1 := by
  simp [leftPosFinset]

/-- The set `l^-(c)` of negative chords in `l(c)`. -/
noncomputable def leftNegFinset (c : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun e => D.pointsLeft c e ∧ D.sign e = -1

theorem leftNegFinset_def (c : Fin n) :
    D.leftNegFinset c = Finset.univ.filter fun e => D.pointsLeft c e ∧ D.sign e = -1 := by
  rfl

@[simp]
theorem mem_leftNegFinset (c e : Fin n) :
    e ∈ D.leftNegFinset c ↔ D.pointsLeft c e ∧ D.sign e = -1 := by
  simp [leftNegFinset]

/-- The set `λ(c)` of chords passing through `c` and pointing into its lead side. -/
noncomputable def leadInFinset (c : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun e => D.pointsIntoLead c e

theorem leadInFinset_def (c : Fin n) :
    D.leadInFinset c = Finset.univ.filter fun e => D.pointsIntoLead c e := by
  rfl

@[simp]
theorem mem_leadInFinset (c e : Fin n) : e ∈ D.leadInFinset c ↔ D.pointsIntoLead c e := by
  simp [leadInFinset]

/-- The set `ρ(c)` of chords passing through `c` and pointing out of its lead side. -/
noncomputable def leadOutFinset (c : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun e => D.pointsOutOfLead c e

theorem leadOutFinset_def (c : Fin n) :
    D.leadOutFinset c = Finset.univ.filter fun e => D.pointsOutOfLead c e := by
  rfl

@[simp]
theorem mem_leadOutFinset (c e : Fin n) : e ∈ D.leadOutFinset c ↔ D.pointsOutOfLead c e := by
  simp [leadOutFinset]

/-- The degree `d(c)` of chord `c` in `G(D)`, defined as
`|r^+(c)| - |r^-(c)| - |l^+(c)| + |l^-(c)|`. -/
noncomputable def degree (c : Fin n) : ℤ :=
  ((D.rightPosFinset c).card : ℤ) - (D.rightNegFinset c).card -
    (D.leftPosFinset c).card + (D.leftNegFinset c).card

theorem degree_def (c : Fin n) :
    D.degree c = ((D.rightPosFinset c).card : ℤ) - (D.rightNegFinset c).card -
      (D.leftPosFinset c).card + (D.leftNegFinset c).card := by
  rfl

private theorem sum_sign_filter_eq {p : Fin n → Prop} [DecidablePred p] :
    ∑ e ∈ Finset.univ.filter p, ((D.sign e : ℤˣ) : ℤ) =
      ((Finset.univ.filter fun e => p e ∧ D.sign e = 1).card : ℤ) -
        (Finset.univ.filter fun e => p e ∧ D.sign e = -1).card := by
  have h1 : (Finset.univ.filter fun e => p e ∧ D.sign e = 1) =
      (Finset.univ.filter p).filter fun e => D.sign e = 1 := by
    ext e
    simp [Finset.mem_filter]
  have h2 : (Finset.univ.filter fun e => p e ∧ D.sign e = -1) =
      (Finset.univ.filter p).filter fun e => D.sign e ≠ 1 := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
    rcases Int.units_eq_one_or (D.sign e) with hs | hs <;> simp [hs]
  rw [h1, h2]
  have hs1 : ∑ e ∈ Finset.univ.filter p, ((D.sign e : ℤˣ) : ℤ) =
      ∑ e ∈ Finset.univ.filter p, (if D.sign e = 1 then (1 : ℤ) else -1) := by
    refine Finset.sum_congr rfl fun e _ => ?_
    rcases Int.units_eq_one_or (D.sign e) with hs | hs <;> simp [hs]
  rw [hs1, Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
    mul_one, mul_neg_one, ← sub_eq_add_neg]

/-- The degree `d(c)` expressed directly as `∑_{e ∈ r(c)} sgn(e) - ∑_{e ∈ l(c)} sgn(e)`. -/
theorem degree_eq_sum_sign (c : Fin n) :
    D.degree c = ∑ e ∈ D.rightFinset c, ((D.sign e : ℤˣ) : ℤ) -
      ∑ e ∈ D.leftFinset c, ((D.sign e : ℤˣ) : ℤ) := by
  have hr : ∑ e ∈ D.rightFinset c, ((D.sign e : ℤˣ) : ℤ) =
      ((D.rightPosFinset c).card : ℤ) - (D.rightNegFinset c).card := by
    simpa [rightFinset, rightPosFinset, rightNegFinset] using
      D.sum_sign_filter_eq (p := fun e => D.pointsRight c e)
  have hl : ∑ e ∈ D.leftFinset c, ((D.sign e : ℤˣ) : ℤ) =
      ((D.leftPosFinset c).card : ℤ) - (D.leftNegFinset c).card := by
    simpa [leftFinset, leftPosFinset, leftNegFinset] using
      D.sum_sign_filter_eq (p := fun e => D.pointsLeft c e)
  rw [hr, hl, degree]
  ring

/-- The intersection index `i(c)` of chord `c`, defined as the sum of endpoint signs on the lead
side of `c`: `∑_{e ∈ ρ(c)} sgn(e) - ∑_{e ∈ λ(c)} sgn(e)`. -/
noncomputable def intersectionIndex (c : Fin n) : ℤ :=
  ∑ e ∈ D.leadOutFinset c, ((D.sign e : ℤˣ) : ℤ) -
    ∑ e ∈ D.leadInFinset c, ((D.sign e : ℤˣ) : ℤ)

theorem intersectionIndex_def (c : Fin n) :
    D.intersectionIndex c =
      ∑ e ∈ D.leadOutFinset c, ((D.sign e : ℤˣ) : ℤ) -
        ∑ e ∈ D.leadInFinset c, ((D.sign e : ℤˣ) : ℤ) := by
  rfl

/-- Relationship between `d(c)` and `i(c)`: when the left side of `c` is the lead side,
`d(c) = i(c)`; otherwise `d(c) = -i(c)`. -/
theorem degree_eq_if_isLeadLeft (c : Fin n) :
    D.degree c = if D.isLeadLeft c then D.intersectionIndex c else -D.intersectionIndex c := by
  rw [D.degree_eq_sum_sign, intersectionIndex]
  by_cases hl : D.isLeadLeft c = true
  · have hr : D.rightFinset c = D.leadOutFinset c := by
      ext e
      simp [pointsRight, hl]
    have hlf : D.leftFinset c = D.leadInFinset c := by
      ext e
      simp [pointsLeft, hl]
    simp [hl, hr, hlf]
  · have hlf_bool : D.isLeadLeft c = false := Bool.eq_false_iff.mpr hl
    have hr : D.rightFinset c = D.leadInFinset c := by
      ext e
      simp [pointsRight, hlf_bool]
    have hlf : D.leftFinset c = D.leadOutFinset c := by
      ext e
      simp [pointsLeft, hlf_bool]
    simp only [hlf_bool, Bool.false_eq_true, ↓reduceIte, hr, hlf]
    ring

/-- The absolute values of `d(c)` and `i(c)` always coincide: `|d(c)| = |i(c)|`. -/
@[simp]
theorem natAbs_degree_eq_natAbs_intersectionIndex (c : Fin n) :
    (D.degree c).natAbs = (D.intersectionIndex c).natAbs := by
  rw [D.degree_eq_if_isLeadLeft]
  split_ifs <;> simp

/-- **Global degree–sign balance**: for every based oriented Gauss diagram `D`,
`∑ c, d(c) * sgn(c) = 0`, proved via the skew-symmetry `e ∈ r(c) ↔ c ∈ l(e)`. -/
theorem sum_degree_mul_sign_eq_zero :
    ∑ c : Fin n, D.degree c * ((D.sign c : ℤˣ) : ℤ) = 0 := by
  let sgnInt : Fin n → ℤ := fun c => ((D.sign c : ℤˣ) : ℤ)
  let pairTerm : Fin n → Fin n → ℤ := fun c e =>
    ((if D.pointsRight c e then (1 : ℤ) else 0) - if D.pointsLeft c e then 1 else 0) *
      sgnInt e * sgnInt c
  have hcol (c : Fin n) : D.degree c * sgnInt c = ∑ e : Fin n, pairTerm c e := by
    rw [D.degree_eq_sum_sign, rightFinset, leftFinset, Finset.sum_filter, Finset.sum_filter,
      ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [pairTerm, sgnInt]
    split_ifs <;> ring
  have hskew (c e : Fin n) : pairTerm c e = -pairTerm e c := by
    simp only [pairTerm]
    by_cases hr : D.pointsRight c e <;> by_cases hl : D.pointsLeft c e
    · exact (D.not_pointsLeft_of_pointsRight hr hl).elim
    · have hl' : D.pointsLeft e c := (D.pointsRight_iff_pointsLeft c e).mp hr
      have hr' : ¬D.pointsRight e c := fun h => hl ((D.pointsLeft_iff_pointsRight c e).mpr h)
      simp only [hr, hl, hr', hl', ↓reduceIte]
      ring
    · have hr' : D.pointsRight e c := (D.pointsLeft_iff_pointsRight c e).mp hl
      have hl' : ¬D.pointsLeft e c := fun h => hr ((D.pointsRight_iff_pointsLeft c e).mpr h)
      simp only [hr, hl, hr', hl', ↓reduceIte]
      ring
    · have hl' : ¬D.pointsLeft e c := fun h => hr ((D.pointsRight_iff_pointsLeft c e).mpr h)
      have hr' : ¬D.pointsRight e c := fun h => hl ((D.pointsLeft_iff_pointsRight c e).mpr h)
      simp only [hr, hl, hr', hl', ↓reduceIte]
      ring
  have hsum : ∑ c : Fin n, ∑ e : Fin n, pairTerm c e =
      -∑ c : Fin n, ∑ e : Fin n, pairTerm c e := by
    calc
      ∑ c : Fin n, ∑ e : Fin n, pairTerm c e
          = ∑ e : Fin n, ∑ c : Fin n, pairTerm c e := Finset.sum_comm
      _ = ∑ e : Fin n, ∑ c : Fin n, (-pairTerm e c) := by
        refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun c _ => hskew c e
      _ = -∑ e : Fin n, ∑ c : Fin n, pairTerm e c := by
        simp [Finset.sum_neg_distrib]
  have hzero : ∑ c : Fin n, ∑ e : Fin n, pairTerm c e = 0 := by omega
  calc
    ∑ c : Fin n, D.degree c * ((D.sign c : ℤˣ) : ℤ)
        = ∑ c : Fin n, ∑ e : Fin n, pairTerm c e := Finset.sum_congr rfl fun c _ => hcol c
    _ = 0 := hzero

/-! ### `k`-th Degrees and Chord Index Functions -/

/-- The set `C_k(D, c)` of chords `e` intersecting `c` with `Int.gcd (d(c)) (d(e)) = k`. -/
noncomputable def nthCrossingFinset (k : ℕ) (c : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun e => D.Interlaces c e ∧ Int.gcd (D.degree c) (D.degree e) = k

theorem nthCrossingFinset_def (k : ℕ) (c : Fin n) :
    D.nthCrossingFinset k c =
      Finset.univ.filter fun e => D.Interlaces c e ∧ Int.gcd (D.degree c) (D.degree e) = k := by
  rfl

@[simp]
theorem mem_nthCrossingFinset (k : ℕ) (c e : Fin n) :
    e ∈ D.nthCrossingFinset k c ↔ D.Interlaces c e ∧ Int.gcd (D.degree c) (D.degree e) = k := by
  simp [nthCrossingFinset]

/-- The set `r^k(c) = r(c) ∩ C_k(D, c)`. -/
noncomputable def nthRightFinset (k : ℕ) (c : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun e => D.pointsRight c e ∧ Int.gcd (D.degree c) (D.degree e) = k

theorem nthRightFinset_def (k : ℕ) (c : Fin n) :
    D.nthRightFinset k c =
      Finset.univ.filter fun e => D.pointsRight c e ∧ Int.gcd (D.degree c) (D.degree e) = k := by
  rfl

@[simp]
theorem mem_nthRightFinset (k : ℕ) (c e : Fin n) :
    e ∈ D.nthRightFinset k c ↔ D.pointsRight c e ∧ Int.gcd (D.degree c) (D.degree e) = k := by
  simp [nthRightFinset]

/-- The set `l^k(c) = l(c) ∩ C_k(D, c)`. -/
noncomputable def nthLeftFinset (k : ℕ) (c : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun e => D.pointsLeft c e ∧ Int.gcd (D.degree c) (D.degree e) = k

theorem nthLeftFinset_def (k : ℕ) (c : Fin n) :
    D.nthLeftFinset k c =
      Finset.univ.filter fun e => D.pointsLeft c e ∧ Int.gcd (D.degree c) (D.degree e) = k := by
  rfl

@[simp]
theorem mem_nthLeftFinset (k : ℕ) (c e : Fin n) :
    e ∈ D.nthLeftFinset k c ↔ D.pointsLeft c e ∧ Int.gcd (D.degree c) (D.degree e) = k := by
  simp [nthLeftFinset]

/-- The `k`-th degree `d_k(c)` of chord `c`. -/
noncomputable def nthDegree (k : ℕ) (c : Fin n) : ℤ :=
  ∑ e ∈ D.nthRightFinset k c, ((D.sign e : ℤˣ) : ℤ) -
    ∑ e ∈ D.nthLeftFinset k c, ((D.sign e : ℤˣ) : ℤ)

theorem nthDegree_def (k : ℕ) (c : Fin n) :
    D.nthDegree k c =
      ∑ e ∈ D.nthRightFinset k c, ((D.sign e : ℤˣ) : ℤ) -
        ∑ e ∈ D.nthLeftFinset k c, ((D.sign e : ℤˣ) : ℤ) := by
  rfl

/-- The index function `g_c(v) ∈ PhaseRing |d(c)|`, defined by
`∑_{e ∈ r(c)} sgn(e) v^{φ_c(d(e))} - ∑_{e ∈ l(c)} sgn(e) v^{φ_c(-d(e))}`. -/
noncomputable def gIndex (c : Fin n) : PhaseRing (D.degree c).natAbs :=
  ∑ e ∈ D.rightFinset c, ((D.sign e : ℤˣ) : ℤ) • phaseVar (D.degree e) -
    ∑ e ∈ D.leftFinset c, ((D.sign e : ℤˣ) : ℤ) • phaseVar (-D.degree e)

theorem gIndex_def (c : Fin n) :
    D.gIndex c =
      ∑ e ∈ D.rightFinset c, ((D.sign e : ℤˣ) : ℤ) • phaseVar (D.degree e) -
        ∑ e ∈ D.leftFinset c, ((D.sign e : ℤˣ) : ℤ) • phaseVar (-D.degree e) := by
  rfl

/-- The `k`-th index function `g_c^k(v) ∈ PhaseRing |d(c)|`. -/
noncomputable def nthGIndex (k : ℕ) (c : Fin n) : PhaseRing (D.degree c).natAbs :=
  ∑ e ∈ D.nthRightFinset k c, ((D.sign e : ℤˣ) : ℤ) • phaseVar (D.degree e) -
    ∑ e ∈ D.nthLeftFinset k c, ((D.sign e : ℤˣ) : ℤ) • phaseVar (-D.degree e)

theorem nthGIndex_def (k : ℕ) (c : Fin n) :
    D.nthGIndex k c =
      ∑ e ∈ D.nthRightFinset k c, ((D.sign e : ℤˣ) : ℤ) • phaseVar (D.degree e) -
        ∑ e ∈ D.nthLeftFinset k c, ((D.sign e : ℤˣ) : ℤ) • phaseVar (-D.degree e) := by
  rfl

/-- Evaluating `g_c(v)` at `v = 1` recovers the chord degree `d(c)`. -/
@[simp]
theorem phaseRingEvalOne_gIndex (c : Fin n) :
    phaseRingEvalOne (D.degree c).natAbs (D.gIndex c) = D.degree c := by
  simp only [gIndex, Algebra.smul_def, map_sub, map_sum, map_mul, phaseRingEvalOne_algebraMap,
    phaseRingEvalOne_phaseVar, mul_one]
  exact (D.degree_eq_sum_sign c).symm

end Finsets

end ChordGeometry

end TauCeti.BasedOrientedGaussCode

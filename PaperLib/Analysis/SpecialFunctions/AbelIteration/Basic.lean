/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Data.Int.GCD

/-!
# Abel Conjugacy, Fractional Iterates, and Regularity Transfer

Foundational theory of Abel's functional equation $\psi(f(x)) = \psi(x) + 1$ on an $f$-invariant
set $D$ with coordinate range $I$, defining fractional iterates $f^{[t]}$ via `Function.invFunOn`
and establishing their semigroup laws, coprime Bézout composition identities, $C^n$ regularity
transfer on $\mathbb{R}$, and domain-authentic positive and negative witnesses. All declarations
are proved under standard Lean axioms.

## Main definitions

- `PaperLib.Dynamics.IsAbelConjugacyOn`: predicate asserting that `f` maps `D` into `D`, `ψ`
  maps `D` bijectively onto `I`, `I` is closed under `+ 1`, and `ψ (f x) = ψ x + 1` on `D`.
- `PaperLib.Dynamics.abelFracIterate`: fractional iterate
  `x ↦ Function.invFunOn ψ D (ψ x + t)`.

## Main results

- `PaperLib.Dynamics.isAbelConjugacyOn_def`, `PaperLib.Dynamics.isAbelConjugacyOn_iff`,
  `PaperLib.Dynamics.abelFracIterate_def`, `PaperLib.Dynamics.abelFracIterate_zero`,
  `PaperLib.Dynamics.apply_abelFracIterate`: definitional characterizations and basic
  evaluation laws for Abel conjugacies and fractional iterates.
- `PaperLib.Dynamics.IsAbelConjugacyOn.iterate_apply`,
  `PaperLib.Dynamics.IsAbelConjugacyOn.abelFracIterate_mem`,
  `PaperLib.Dynamics.IsAbelConjugacyOn.abelFracIterate_one`,
  `PaperLib.Dynamics.IsAbelConjugacyOn.abelFracIterate_natCast`,
  `PaperLib.Dynamics.IsAbelConjugacyOn.abelFracIterate_add`,
  `PaperLib.Dynamics.IsAbelConjugacyOn.abelFracIterate_iterate`,
  `PaperLib.Dynamics.IsAbelConjugacyOn.abelFracIterate_int_eq_iterate`,
  `PaperLib.Dynamics.IsAbelConjugacyOn.abelFracIterate_half_comp_on`,
  `PaperLib.Dynamics.IsAbelConjugacyOn.abelFracIterate_half_comp`: iterate evaluation,
  semigroup laws, and the half-iterate square-root composition identity
  $f^{[1/2]} \circ f^{[1/2]} = f$.
- `PaperLib.Dynamics.IsAbelConjugacyOn.abelFracIterate_inv_nat_comp`,
  `PaperLib.Dynamics.IsAbelConjugacyOn.abelFracIterate_inv_nat_comp_univ`,
  `PaperLib.Dynamics.IsAbelConjugacyOn.abelFracIterate_bezout`,
  `PaperLib.Dynamics.IsAbelConjugacyOn.abelFracIterate_bezout_univ`,
  `PaperLib.Dynamics.IsAbelConjugacyOn.abelFracIterate_bezout_iterate_univ`,
  `PaperLib.Dynamics.IsAbelConjugacyOn.abelFracIterate_one_sixth_of_half_third`,
  `PaperLib.Dynamics.IsAbelConjugacyOn.abelFracIterate_one_sixth_of_half_third_univ`:
  coprime higher-order composition theorems and $1/6$, $5/6$ relations.
- `PaperLib.Dynamics.contDiffOn_invFunOn_of_strictMonoOn`,
  `PaperLib.Dynamics.IsAbelConjugacyOn.contDiffOn_invFunOn`,
  `PaperLib.Dynamics.IsAbelConjugacyOn.contDiffOn_abelFracIterate`,
  `PaperLib.Dynamics.IsAbelConjugacyOn.contDiffOn_abelFracIterate_of_mapsTo`,
  `PaperLib.Dynamics.IsAbelConjugacyOn.contDiff_abelFracIterate`:
  $C^n$ regularity transfer for `Function.invFunOn` and `abelFracIterate` on open real domains.
- `PaperLib.Dynamics.isAbelConjugacyOn_add_one`, `PaperLib.Dynamics.abelFracIterate_id_univ`,
  `PaperLib.Dynamics.isAbelConjugacyOn_two_mul`, `PaperLib.Dynamics.abelFracIterate_logTwo`,
  `PaperLib.Dynamics.not_isAbelConjugacyOn_of_isFixedPt`,
  `PaperLib.Dynamics.not_isAbelConjugacyOn_id`,
  `PaperLib.Dynamics.not_isAbelConjugacyOn_id_real`: positive and negative witnesses.

## References

- G. Szekeres, *Regular iteration of real and complex functions*, Acta Mathematica, 1958,
  DOI `10.1007/bf02559539`.
- I. N. Baker, *Permutable power series and regular iteration*, Journal of the Australian
  Mathematical Society, 1962, DOI `10.1017/s1446788700026884`.
- W. Rudin, *Real and Complex Analysis*, McGraw-Hill, 1987.
-/

public section

open Filter Function Set
open scoped ContDiff Topology

namespace PaperLib.Dynamics

/-! ### 1. Abel Conjugacy and Fractional Iterates -/

section Conjugacy

variable {α : Type*}

/-- A real-valued coordinate `ψ : α → ℝ` is an **Abel conjugacy** for `f : α → α` on `D : Set α`
onto `I : Set ℝ` if `f` maps `D` into `D`, `ψ` restricts to a bijection `D → I`, `I` is closed
under right translation by `1`, and `ψ (f x) = ψ x + 1` for every `x ∈ D`. -/
@[expose]
def IsAbelConjugacyOn (f : α → α) (ψ : α → ℝ) (D : Set α) (I : Set ℝ) : Prop :=
  Set.MapsTo f D D ∧ Set.BijOn ψ D I ∧ (∀ t ∈ I, t + 1 ∈ I) ∧ (∀ x ∈ D, ψ (f x) = ψ x + 1)

/-- Definitional equality for `PaperLib.Dynamics.IsAbelConjugacyOn`. -/
theorem isAbelConjugacyOn_def (f : α → α) (ψ : α → ℝ) (D : Set α) (I : Set ℝ) :
    IsAbelConjugacyOn f ψ D I =
      (Set.MapsTo f D D ∧ Set.BijOn ψ D I ∧ (∀ t ∈ I, t + 1 ∈ I) ∧
        (∀ x ∈ D, ψ (f x) = ψ x + 1)) :=
  rfl

/-- Characterization of `PaperLib.Dynamics.IsAbelConjugacyOn`. -/
@[grind =]
theorem isAbelConjugacyOn_iff {f : α → α} {ψ : α → ℝ} {D : Set α} {I : Set ℝ} :
    IsAbelConjugacyOn f ψ D I ↔
      Set.MapsTo f D D ∧ Set.BijOn ψ D I ∧ (∀ t ∈ I, t + 1 ∈ I) ∧
        (∀ x ∈ D, ψ (f x) = ψ x + 1) :=
  Iff.rfl

namespace IsAbelConjugacyOn

variable {f : α → α} {ψ : α → ℝ} {D : Set α} {I : Set ℝ}

/-- The map `f` leaves `D` forward-invariant. -/
theorem mapsTo (h : IsAbelConjugacyOn f ψ D I) : Set.MapsTo f D D := h.1

/-- The Abel coordinate `ψ` maps `D` bijectively onto `I`. -/
theorem bijOn (h : IsAbelConjugacyOn f ψ D I) : Set.BijOn ψ D I := h.2.1

/-- The Abel coordinate `ψ` is injective on `D`. -/
theorem injOn (h : IsAbelConjugacyOn f ψ D I) : Set.InjOn ψ D := h.2.1.injOn

/-- The Abel coordinate `ψ` maps `D` surjectively onto `I`. -/
theorem surjOn (h : IsAbelConjugacyOn f ψ D I) : Set.SurjOn ψ D I := h.2.1.surjOn

/-- The Abel coordinate `ψ` maps `D` into `I`. -/
theorem mapsTo_coord (h : IsAbelConjugacyOn f ψ D I) : Set.MapsTo ψ D I := h.2.1.mapsTo

/-- Every point `x ∈ D` has Abel coordinate `ψ x ∈ I`. -/
theorem apply_mem (h : IsAbelConjugacyOn f ψ D I) {x : α} (hx : x ∈ D) : ψ x ∈ I :=
  h.mapsTo_coord hx

/-- The image interval `I` is closed under `+ 1`. -/
theorem add_one_mem (h : IsAbelConjugacyOn f ψ D I) {t : ℝ} (ht : t ∈ I) : t + 1 ∈ I :=
  h.2.2.1 t ht

/-- Abel's functional equation `ψ (f x) = ψ x + 1` on `D`. -/
theorem apply_map (h : IsAbelConjugacyOn f ψ D I) {x : α} (hx : x ∈ D) : ψ (f x) = ψ x + 1 :=
  h.2.2.2 x hx

/-- The image set `I` is closed under translation by any `n : ℕ`. -/
theorem natCast_add_mem (h : IsAbelConjugacyOn f ψ D I) {t : ℝ} (ht : t ∈ I) :
    ∀ n : ℕ, t + n ∈ I
  | 0 => by simpa only [Nat.cast_zero, add_zero] using ht
  | n + 1 => by
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc]
    exact h.add_one_mem (h.natCast_add_mem ht n)

/-- Every natural iterate `f^[n]` leaves `D` invariant. -/
theorem iterate_mem (h : IsAbelConjugacyOn f ψ D I) {x : α} (hx : x ∈ D) :
    ∀ n : ℕ, f^[n] x ∈ D
  | 0 => hx
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    exact h.mapsTo (h.iterate_mem hx n)

/-- Abel's functional equation for natural iterates: `ψ (f^[n] x) = ψ x + n`. -/
theorem iterate_apply (h : IsAbelConjugacyOn f ψ D I) {x : α} (hx : x ∈ D) :
    ∀ n : ℕ, ψ (f^[n] x) = ψ x + n
  | 0 => by simp only [Function.iterate_zero, id_eq, Nat.cast_zero, add_zero]
  | n + 1 => by
    rw [Function.iterate_succ_apply', h.apply_map (h.iterate_mem hx n), h.iterate_apply hx n,
      Nat.cast_add, Nat.cast_one, add_assoc]

end IsAbelConjugacyOn

/-- The **fractional iterate** `f^[t]` induced by an Abel coordinate `ψ` on `D`:
`abelFracIterate ψ D t x = Function.invFunOn ψ D (ψ x + t)`. -/
noncomputable def abelFracIterate [Nonempty α] (ψ : α → ℝ) (D : Set α) (t : ℝ) (x : α) : α :=
  Function.invFunOn ψ D (ψ x + t)

/-- Definitional equality for `PaperLib.Dynamics.abelFracIterate`. -/
theorem abelFracIterate_def [Nonempty α] (ψ : α → ℝ) (D : Set α) (t : ℝ) (x : α) :
    abelFracIterate ψ D t x = Function.invFunOn ψ D (ψ x + t) := by
  rfl

/-- Zero-order fractional iteration is the identity on `D` whenever `ψ` is injective on `D`. -/
@[simp]
theorem abelFracIterate_zero [Nonempty α] {ψ : α → ℝ} {D : Set α} (hψ : Set.InjOn ψ D)
    {x : α} (hx : x ∈ D) : abelFracIterate ψ D 0 x = x := by
  rw [abelFracIterate_def, add_zero]
  exact hψ.leftInvOn_invFunOn hx

/-- Evaluating `ψ` on a fractional iterate yields `ψ x + t` whenever `ψ x + t ∈ ψ '' D`. -/
theorem apply_abelFracIterate [Nonempty α] {ψ : α → ℝ} {D : Set α} {t : ℝ} {x : α}
    (ht : ψ x + t ∈ ψ '' D) : ψ (abelFracIterate ψ D t x) = ψ x + t :=
  Function.invFunOn_eq ht

/-- If `ψ x + t ∈ ψ '' D`, then `abelFracIterate ψ D t x` lies in `D`. -/
theorem abelFracIterate_mem_of_mem_image [Nonempty α] {ψ : α → ℝ} {D : Set α} {t : ℝ} {x : α}
    (ht : ψ x + t ∈ ψ '' D) : abelFracIterate ψ D t x ∈ D :=
  Function.invFunOn_mem ht

/-- Uniqueness of fractional iterates: if `ψ` is injective on `D`, `y ∈ D`, and `ψ y = ψ x + t`,
then `abelFracIterate ψ D t x = y`. -/
theorem abelFracIterate_eq_of_eq [Nonempty α] {ψ : α → ℝ} {D : Set α} (hψ : Set.InjOn ψ D)
    {x y : α} (hy : y ∈ D) {t : ℝ} (hxy : ψ y = ψ x + t) : abelFracIterate ψ D t x = y := by
  rw [abelFracIterate_def, ← hxy]
  exact hψ.leftInvOn_invFunOn hy

namespace IsAbelConjugacyOn

variable [Nonempty α] {f : α → α} {ψ : α → ℝ} {D : Set α} {I : Set ℝ}

/-- Membership of `abelFracIterate ψ D t x` in `D` when the shifted coordinate stays in `I`. -/
theorem abelFracIterate_mem (h : IsAbelConjugacyOn f ψ D I) {x : α} {t : ℝ}
    (ht : ψ x + t ∈ I) : abelFracIterate ψ D t x ∈ D :=
  h.bijOn.surjOn.mapsTo_invFunOn ht

/-- Evaluation of `ψ` on `abelFracIterate ψ D t x` when `ψ x + t ∈ I`. -/
theorem apply_abelFracIterate (h : IsAbelConjugacyOn f ψ D I) {x : α} {t : ℝ}
    (ht : ψ x + t ∈ I) : ψ (abelFracIterate ψ D t x) = ψ x + t :=
  h.bijOn.surjOn.rightInvOn_invFunOn ht

/-- Zero-order fractional iterate on `D` equals the identity. -/
theorem abelFracIterate_zero (h : IsAbelConjugacyOn f ψ D I) {x : α} (hx : x ∈ D) :
    abelFracIterate ψ D 0 x = x :=
  PaperLib.Dynamics.abelFracIterate_zero h.injOn hx

/-- Unit-order fractional iterate on `D` equals `f`. -/
theorem abelFracIterate_one (h : IsAbelConjugacyOn f ψ D I) {x : α} (hx : x ∈ D) :
    abelFracIterate ψ D 1 x = f x :=
  abelFracIterate_eq_of_eq h.injOn (h.mapsTo hx) (h.apply_map hx)

/-- Natural-number fractional iterates on `D` coincide with `f^[n]`. -/
theorem abelFracIterate_natCast (h : IsAbelConjugacyOn f ψ D I) {x : α} (hx : x ∈ D) (n : ℕ) :
    abelFracIterate ψ D n x = f^[n] x :=
  abelFracIterate_eq_of_eq h.injOn (h.iterate_mem hx n) (h.iterate_apply hx n)

/-- Flow semigroup identity `f^[t] (f^[s] x) = f^[s + t] x` whenever intermediate shifts stay
in `I`. -/
theorem abelFracIterate_add (h : IsAbelConjugacyOn f ψ D I) {x : α} {s t : ℝ}
    (hs : ψ x + s ∈ I) (hst : ψ x + (s + t) ∈ I) :
    abelFracIterate ψ D t (abelFracIterate ψ D s x) = abelFracIterate ψ D (s + t) x := by
  have hψ1 : ψ (abelFracIterate ψ D s x) = ψ x + s := h.apply_abelFracIterate hs
  have hsum : ψ (abelFracIterate ψ D s x) + t ∈ I := by rwa [hψ1, add_assoc]
  refine h.injOn (h.abelFracIterate_mem hsum) (h.abelFracIterate_mem hst) ?_
  rw [h.apply_abelFracIterate hsum, hψ1, h.apply_abelFracIterate hst, add_assoc]

/-- Iterating `abelFracIterate ψ D t` `n` times yields `abelFracIterate ψ D (n * t)` when all
intermediate shifts lie in `I`. -/
theorem abelFracIterate_iterate (h : IsAbelConjugacyOn f ψ D I) {x : α} (hx : x ∈ D) (t : ℝ) :
    ∀ n : ℕ, (∀ k : ℕ, k ≤ n → ψ x + k * t ∈ I) →
      (abelFracIterate ψ D t)^[n] x = abelFracIterate ψ D (n * t) x
  | 0, _ => by simp only [Function.iterate_zero, id_eq, Nat.cast_zero, zero_mul,
      h.abelFracIterate_zero hx]
  | n + 1, hI => by
    have ih := h.abelFracIterate_iterate hx t n fun k hk ↦ hI k (Nat.le_succ_of_le hk)
    rw [Function.iterate_succ_apply', ih]
    have hn : ψ x + (n : ℝ) * t ∈ I := hI n (Nat.le_succ n)
    have hn1 : ψ x + ((n : ℝ) * t + t) ∈ I := by
      have h' := hI (n + 1) le_rfl
      simpa only [Nat.cast_add, Nat.cast_one, add_mul, one_mul] using h'
    rw [h.abelFracIterate_add hn hn1]
    congr 1
    push_cast
    ring

/-- Representation of signed integer multiples `k * t` via forward and backward natural iterates of
`abelFracIterate ψ D (±t)`. -/
theorem abelFracIterate_int_eq_iterate (h : IsAbelConjugacyOn f ψ D Set.univ) {x : α} (hx : x ∈ D)
    (t : ℝ) (k : ℤ) :
    abelFracIterate ψ D (k * t) x =
      if 0 ≤ k then (abelFracIterate ψ D t)^[k.toNat] x
      else (abelFracIterate ψ D (-t))^[(-k).toNat] x := by
  split_ifs with hk
  · have hnat : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hk
    rw [h.abelFracIterate_iterate hx t k.toNat (fun _ _ ↦ Set.mem_univ _), hnat]
  · have hkneg : 0 ≤ -k := by linarith
    have hnat : (((-k).toNat : ℕ) : ℝ) = (-k : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hkneg
    rw [h.abelFracIterate_iterate hx (-t) (-k).toNat (fun _ _ ↦ Set.mem_univ _), hnat,
      neg_mul_neg]

/-- On `D`, if `I` is closed under `+ (1 / 2)`, then `f^[1/2] ∘ f^[1/2]` agrees with `f`. -/
theorem abelFracIterate_half_comp_on (h : IsAbelConjugacyOn f ψ D I)
    (hI : ∀ t ∈ I, t + 1 / 2 ∈ I) :
    Set.EqOn (abelFracIterate ψ D (1 / 2) ∘ abelFracIterate ψ D (1 / 2)) f D := by
  intro x hx
  have hxI : ψ x ∈ I := h.apply_mem hx
  have h1 : ψ x + 1 / 2 ∈ I := hI _ hxI
  have h2 : ψ x + (1 / 2 + 1 / 2) ∈ I := by
    have h12 : ψ x + 1 / 2 + 1 / 2 ∈ I := hI _ h1
    simpa only [add_assoc] using h12
  simp only [Function.comp_apply]
  rw [h.abelFracIterate_add h1 h2, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
    h.abelFracIterate_one hx]

/-- Globally on `Set.univ`, if `I` is closed under `+ (1 / 2)`, then `f^[1/2] ∘ f^[1/2] = f`. -/
theorem abelFracIterate_half_comp (h : IsAbelConjugacyOn f ψ Set.univ I)
    (hI : ∀ t ∈ I, t + 1 / 2 ∈ I) :
    abelFracIterate ψ Set.univ (1 / 2) ∘ abelFracIterate ψ Set.univ (1 / 2) = f :=
  funext fun x ↦ h.abelFracIterate_half_comp_on hI (Set.mem_univ x)

end IsAbelConjugacyOn

end Conjugacy

/-! ### 2. Coprime Higher-Order Composition Theorems -/

section CoprimeComposition

namespace IsAbelConjugacyOn

variable {α : Type*} [Nonempty α] {f : α → α} {ψ : α → ℝ} {D : Set α} {I : Set ℝ}

/-- Reciprocal composition law: `f^[1/a] (f^[1/b] x) = f^[(a + b) / (a * b)] x` for
nonzero `a, b : ℕ` whenever the intermediate shifts lie in `I`. -/
theorem abelFracIterate_inv_nat_comp (h : IsAbelConjugacyOn f ψ D I) {x : α}
    {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hIb : ψ x + 1 / (b : ℝ) ∈ I) (hIab : ψ x + ((a : ℝ) + b) / (a * b) ∈ I) :
    abelFracIterate ψ D (1 / (a : ℝ)) (abelFracIterate ψ D (1 / (b : ℝ)) x) =
      abelFracIterate ψ D (((a : ℝ) + b) / (a * b)) x := by
  have ha' : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha
  have hb' : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb
  have hsum : 1 / (b : ℝ) + 1 / (a : ℝ) = ((a : ℝ) + b) / (a * b) := by
    field_simp
  have hIsum : ψ x + (1 / (b : ℝ) + 1 / (a : ℝ)) ∈ I := by rwa [hsum]
  rw [h.abelFracIterate_add hIb hIsum, hsum]

/-- Global reciprocal composition law when `I = Set.univ`. -/
theorem abelFracIterate_inv_nat_comp_univ (h : IsAbelConjugacyOn f ψ D Set.univ)
    {x : α} {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    abelFracIterate ψ D (1 / (a : ℝ)) (abelFracIterate ψ D (1 / (b : ℝ)) x) =
      abelFracIterate ψ D (((a : ℝ) + b) / (a * b)) x :=
  h.abelFracIterate_inv_nat_comp ha hb (Set.mem_univ _) (Set.mem_univ _)

/-- **Bézout composition theorem**: for coprime positive naturals `a, b`, the Bézout coefficients
from `Int.gcd_eq_gcd_ab` yield shifts `(Int.gcdB a b : ℝ) / a` and `(Int.gcdA a b : ℝ) / b`
whose composition equals `f^[1 / (a * b)]` on `D`. -/
theorem abelFracIterate_bezout (h : IsAbelConjugacyOn f ψ D I) {x : α}
    {a b : ℕ} (hab : Nat.Coprime a b) (ha : 0 < a) (hb : 0 < b)
    (hI1 : ψ x + (Int.gcdB (a : ℤ) (b : ℤ) : ℝ) / (a : ℝ) ∈ I)
    (hI2 : ψ x + 1 / ((a : ℝ) * (b : ℝ)) ∈ I) :
    abelFracIterate ψ D ((Int.gcdA (a : ℤ) (b : ℤ) : ℝ) / (b : ℝ))
        (abelFracIterate ψ D ((Int.gcdB (a : ℤ) (b : ℤ) : ℝ) / (a : ℝ)) x) =
      abelFracIterate ψ D (1 / ((a : ℝ) * (b : ℝ))) x := by
  have ha' : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hb' : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hbezInt : (a : ℤ) * Int.gcdA (a : ℤ) (b : ℤ) + (b : ℤ) * Int.gcdB (a : ℤ) (b : ℤ) = 1 := by
    have hg := Int.gcd_eq_gcd_ab (a : ℤ) (b : ℤ)
    simpa [Int.gcd_natCast_natCast, hab.gcd_eq_one] using hg.symm
  have hbezReal :
      (a : ℝ) * (Int.gcdA (a : ℤ) (b : ℤ) : ℝ) + (b : ℝ) * (Int.gcdB (a : ℤ) (b : ℤ) : ℝ) = 1 := by
    exact_mod_cast hbezInt
  have hsum :
      (Int.gcdB (a : ℤ) (b : ℤ) : ℝ) / (a : ℝ) + (Int.gcdA (a : ℤ) (b : ℤ) : ℝ) / (b : ℝ) =
        1 / ((a : ℝ) * (b : ℝ)) := by
    field_simp
    linarith
  have hIsum :
      ψ x + ((Int.gcdB (a : ℤ) (b : ℤ) : ℝ) / (a : ℝ) +
        (Int.gcdA (a : ℤ) (b : ℤ) : ℝ) / (b : ℝ)) ∈ I := by
    rwa [hsum]
  rw [h.abelFracIterate_add hI1 hIsum, hsum]

/-- Global Bézout composition theorem when `I = Set.univ`. -/
theorem abelFracIterate_bezout_univ (h : IsAbelConjugacyOn f ψ D Set.univ) {x : α}
    {a b : ℕ} (hab : Nat.Coprime a b) (ha : 0 < a) (hb : 0 < b) :
    abelFracIterate ψ D ((Int.gcdA (a : ℤ) (b : ℤ) : ℝ) / (b : ℝ))
        (abelFracIterate ψ D ((Int.gcdB (a : ℤ) (b : ℤ) : ℝ) / (a : ℝ)) x) =
      abelFracIterate ψ D (1 / ((a : ℝ) * (b : ℝ))) x :=
  h.abelFracIterate_bezout hab ha hb (Set.mem_univ _) (Set.mem_univ _)

/-- Signed natural-iterate formulation of the Bézout composition theorem when `I = Set.univ`:
explicit positive/negative natural iterates of `f^[±1/b]` and `f^[±1/a]` determined by
`Int.gcdA a b` and `Int.gcdB a b` compose to `f^[1/(a*b)]`. -/
theorem abelFracIterate_bezout_iterate_univ (h : IsAbelConjugacyOn f ψ D Set.univ) {x : α}
    (hx : x ∈ D) {a b : ℕ} (hab : Nat.Coprime a b) (ha : 0 < a) (hb : 0 < b) :
    (if 0 ≤ Int.gcdA (a : ℤ) (b : ℤ) then
        (abelFracIterate ψ D (1 / (b : ℝ)))^[(Int.gcdA (a : ℤ) (b : ℤ)).toNat]
      else (abelFracIterate ψ D (-(1 / (b : ℝ))))^[(-Int.gcdA (a : ℤ) (b : ℤ)).toNat])
      ((if 0 ≤ Int.gcdB (a : ℤ) (b : ℤ) then
          (abelFracIterate ψ D (1 / (a : ℝ)))^[(Int.gcdB (a : ℤ) (b : ℤ)).toNat]
        else (abelFracIterate ψ D (-(1 / (a : ℝ))))^[(-Int.gcdB (a : ℤ) (b : ℤ)).toNat]) x) =
      abelFracIterate ψ D (1 / ((a : ℝ) * (b : ℝ))) x := by
  have hxB : abelFracIterate ψ D ((Int.gcdB (a : ℤ) (b : ℤ) : ℝ) / (a : ℝ)) x ∈ D :=
    h.abelFracIterate_mem (Set.mem_univ _)
  have hB :
      (if 0 ≤ Int.gcdB (a : ℤ) (b : ℤ) then
          (abelFracIterate ψ D (1 / (a : ℝ)))^[(Int.gcdB (a : ℤ) (b : ℤ)).toNat]
        else (abelFracIterate ψ D (-(1 / (a : ℝ))))^[(-Int.gcdB (a : ℤ) (b : ℤ)).toNat]) x =
        abelFracIterate ψ D ((Int.gcdB (a : ℤ) (b : ℤ) : ℝ) / (a : ℝ)) x := by
    have heq := (h.abelFracIterate_int_eq_iterate hx (1 / (a : ℝ)) (Int.gcdB (a : ℤ) (b : ℤ))).symm
    rw [show (Int.gcdB (a : ℤ) (b : ℤ) : ℝ) * (1 / (a : ℝ)) =
        (Int.gcdB (a : ℤ) (b : ℤ) : ℝ) / (a : ℝ) by ring] at heq
    split_ifs at heq ⊢ <;> exact heq
  have hA :
      (if 0 ≤ Int.gcdA (a : ℤ) (b : ℤ) then
          (abelFracIterate ψ D (1 / (b : ℝ)))^[(Int.gcdA (a : ℤ) (b : ℤ)).toNat]
        else (abelFracIterate ψ D (-(1 / (b : ℝ))))^[(-Int.gcdA (a : ℤ) (b : ℤ)).toNat])
          (abelFracIterate ψ D ((Int.gcdB (a : ℤ) (b : ℤ) : ℝ) / (a : ℝ)) x) =
        abelFracIterate ψ D ((Int.gcdA (a : ℤ) (b : ℤ) : ℝ) / (b : ℝ))
          (abelFracIterate ψ D ((Int.gcdB (a : ℤ) (b : ℤ) : ℝ) / (a : ℝ)) x) := by
    have heq :=
      (h.abelFracIterate_int_eq_iterate hxB (1 / (b : ℝ)) (Int.gcdA (a : ℤ) (b : ℤ))).symm
    rw [show (Int.gcdA (a : ℤ) (b : ℤ) : ℝ) * (1 / (b : ℝ)) =
        (Int.gcdA (a : ℤ) (b : ℤ) : ℝ) / (b : ℝ) by ring] at heq
    split_ifs at heq ⊢ <;> exact heq
  rw [hB, hA, h.abelFracIterate_bezout_univ hab ha hb]

/-- One-sixth and five-sixths composition identities from `f^[1/2]` and `f^[1/3]`. -/
theorem abelFracIterate_one_sixth_of_half_third (h : IsAbelConjugacyOn f ψ D I) {x : α}
    (hI3 : ψ x + 1 / 3 ∈ I) (hI56 : ψ x + 5 / 6 ∈ I) (hIm56 : ψ x + (-(5 / 6)) ∈ I) :
    f (abelFracIterate ψ D (-(5 / 6)) x) = abelFracIterate ψ D (1 / 6) x ∧
      abelFracIterate ψ D (1 / 2) (abelFracIterate ψ D (1 / 3) x) =
        abelFracIterate ψ D (5 / 6) x := by
  refine ⟨?_, ?_⟩
  · have hmem : abelFracIterate ψ D (-(5 / 6)) x ∈ D := h.abelFracIterate_mem hIm56
    have hI16 : ψ x + (-(5 / 6) + 1) ∈ I := by
      have h1 := h.add_one_mem hIm56
      simpa only [add_assoc] using h1
    rw [← h.abelFracIterate_one hmem, h.abelFracIterate_add hIm56 hI16]
    norm_num
  · have h1 : abelFracIterate ψ D (1 / (2 : ℕ)) (abelFracIterate ψ D (1 / (3 : ℕ)) x) =
        abelFracIterate ψ D (((2 : ℝ) + 3) / (2 * 3)) x := by
      refine h.abelFracIterate_inv_nat_comp (a := 2) (b := 3) (by norm_num) (by norm_num) ?_ ?_
      · norm_num; exact hI3
      · norm_num; exact hI56
    norm_num at h1 ⊢
    exact h1

/-- Global one-sixth and five-sixths composition identities when `I = Set.univ`. -/
theorem abelFracIterate_one_sixth_of_half_third_univ (h : IsAbelConjugacyOn f ψ D Set.univ)
    (x : α) :
    f (abelFracIterate ψ D (-(5 / 6)) x) = abelFracIterate ψ D (1 / 6) x ∧
      abelFracIterate ψ D (1 / 2) (abelFracIterate ψ D (1 / 3) x) =
        abelFracIterate ψ D (5 / 6) x :=
  h.abelFracIterate_one_sixth_of_half_third (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _)

end IsAbelConjugacyOn

end CoprimeComposition

/-! ### 3. $C^n$ Regularity Transfer on $\mathbb{R}$ -/

section RegularityTransfer

/-- Continuity of `Function.invFunOn ψ D` on `I` for a strictly monotone bijection `ψ : D → I`
on an open domain `D ⊆ ℝ`. -/
private theorem continuousOn_invFunOn_of_strictMonoOn {ψ : ℝ → ℝ} {D I : Set ℝ}
    (hD : IsOpen D) (hbij : Set.BijOn ψ D I) (hmono : StrictMonoOn ψ D) :
    ContinuousOn (Function.invFunOn ψ D) I := by
  intro y₀ hy₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨x₀, hx₀, rfl⟩ := hbij.surjOn hy₀
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hD x₀ hx₀
  set δ₁ : ℝ := min (ε / 2) (r / 2)
  have hδ₁_pos : 0 < δ₁ := lt_min (half_pos hε) (half_pos hr_pos)
  set x₁ : ℝ := x₀ - δ₁
  set x₂ : ℝ := x₀ + δ₁
  have hx₁ : x₁ ∈ D := hr_sub (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [min_le_right (ε / 2) (r / 2)])
  have hx₂ : x₂ ∈ D := hr_sub (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [min_le_right (ε / 2) (r / 2)])
  have hψ₁ : ψ x₁ < ψ x₀ := hmono hx₁ hx₀ (by linarith)
  have hψ₂ : ψ x₀ < ψ x₂ := hmono hx₀ hx₂ (by linarith)
  set δ : ℝ := min (ψ x₀ - ψ x₁) (ψ x₂ - ψ x₀)
  refine ⟨δ, lt_min (sub_pos.mpr hψ₁) (sub_pos.mpr hψ₂), fun y hy hy_dist ↦ ?_⟩
  rw [Real.dist_eq, abs_lt] at hy_dist
  have hmem : Function.invFunOn ψ D y ∈ D := hbij.surjOn.mapsTo_invFunOn hy
  have hval : ψ (Function.invFunOn ψ D y) = y := hbij.surjOn.rightInvOn_invFunOn hy
  have hlt1 : ψ x₁ < ψ (Function.invFunOn ψ D y) := by
    rw [hval]; linarith [hy_dist.1, min_le_left (ψ x₀ - ψ x₁) (ψ x₂ - ψ x₀)]
  have hlt2 : ψ (Function.invFunOn ψ D y) < ψ x₂ := by
    rw [hval]; linarith [hy_dist.2, min_le_right (ψ x₀ - ψ x₁) (ψ x₂ - ψ x₀)]
  have hx1_lt : x₁ < Function.invFunOn ψ D y := (hmono.lt_iff_lt hx₁ hmem).mp hlt1
  have hx2_lt : Function.invFunOn ψ D y < x₂ := (hmono.lt_iff_lt hmem hx₂).mp hlt2
  rw [hbij.injOn.leftInvOn_invFunOn hx₀, Real.dist_eq, abs_lt]
  constructor <;> linarith [min_le_left (ε / 2) (r / 2)]

/-- **$C^n$ inverse regularity transfer on $\mathbb{R}$**: if `D ⊆ ℝ` is open, `ψ` is a strictly
monotone `C^n` bijection `D → I`, and `deriv ψ x ≠ 0` on `D`, then `Function.invFunOn ψ D` is
`C^n` on `I`. -/
theorem contDiffOn_invFunOn_of_strictMonoOn {ψ : ℝ → ℝ} {D I : Set ℝ} {n : ℕ∞ω}
    (hD : IsOpen D) (hbij : Set.BijOn ψ D I) (hmono : StrictMonoOn ψ D)
    (hcd : ContDiffOn ℝ n ψ D) (hderiv : ∀ x ∈ D, deriv ψ x ≠ 0) :
    ContDiffOn ℝ n (Function.invFunOn ψ D) I := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact contDiffOn_zero.mpr (continuousOn_invFunOn_of_strictMonoOn hD hbij hmono)
  · intro y₀ hy₀
    obtain ⟨x₀, hx₀, rfl⟩ := hbij.surjOn hy₀
    have hψ_at : ContDiffAt ℝ n ψ x₀ := hcd.contDiffAt (hD.mem_nhds hx₀)
    have hdiff₀ : DifferentiableAt ℝ ψ x₀ := hψ_at.differentiableAt hn
    have hfd₀ : HasDerivAt ψ (deriv ψ x₀) x₀ := hdiff₀.hasDerivAt
    have hfe := hfd₀.hasFDerivAt_equiv (hderiv x₀ hx₀)
    let φ := hψ_at.toOpenPartialHomeomorph ψ hfe hn
    have hφ_target : ψ x₀ ∈ φ.target := hψ_at.image_mem_toOpenPartialHomeomorph_target hfe hn
    have hφ_cd : ContDiffAt ℝ n φ.symm (ψ x₀) := hψ_at.to_localInverse hfe hn
    have hsymm_eq : Function.invFunOn ψ D =ᶠ[𝓝 (ψ x₀)] φ.symm := by
      have hsymm_val : φ.symm (ψ x₀) = x₀ := hψ_at.localInverse_apply_image hfe hn
      have hcont : ContinuousAt φ.symm (ψ x₀) := φ.continuousAt_symm hφ_target
      have hx₀' : φ.symm (ψ x₀) ∈ D := hsymm_val.symm ▸ hx₀
      have hmemD : ∀ᶠ y in 𝓝 (ψ x₀), φ.symm y ∈ D :=
        hcont.eventually_mem (hD.mem_nhds hx₀')
      filter_upwards [hmemD, φ.open_target.mem_nhds hφ_target] with y hyD hyT
      have hright : ψ (φ.symm y) = y := φ.right_inv hyT
      conv_lhs => rw [← hright]
      exact hbij.injOn.leftInvOn_invFunOn hyD
    exact (hφ_cd.congr_of_eventuallyEq hsymm_eq).contDiffWithinAt

namespace IsAbelConjugacyOn

/-- An Abel conjugacy `ψ` on an open set `D ⊆ ℝ` that is strictly monotone and `C^n` with
nonvanishing derivative admits a `C^n` inverse `Function.invFunOn ψ D` on `I`. -/
theorem contDiffOn_invFunOn {f ψ : ℝ → ℝ} {D I : Set ℝ} {n : ℕ∞ω}
    (h : IsAbelConjugacyOn f ψ D I) (hD : IsOpen D) (hmono : StrictMonoOn ψ D)
    (hcd : ContDiffOn ℝ n ψ D) (hderiv : ∀ x ∈ D, deriv ψ x ≠ 0) :
    ContDiffOn ℝ n (Function.invFunOn ψ D) I :=
  contDiffOn_invFunOn_of_strictMonoOn hD h.bijOn hmono hcd hderiv

/-- On an open domain `D ⊆ ℝ` with open image `I ⊆ ℝ`, if `ψ` is strictly monotone and `C^n` with
nonvanishing derivative, then `D ∩ (fun x ↦ ψ x + t) ⁻¹' I` is open and `abelFracIterate ψ D t` is
`C^n` on it. -/
theorem contDiffOn_abelFracIterate {f ψ : ℝ → ℝ} {D I : Set ℝ} {n : ℕ∞ω}
    (h : IsAbelConjugacyOn f ψ D I) (hD : IsOpen D) (hI : IsOpen I)
    (hmono : StrictMonoOn ψ D) (hcd : ContDiffOn ℝ n ψ D)
    (hderiv : ∀ x ∈ D, deriv ψ x ≠ 0) (t : ℝ) :
    IsOpen (D ∩ (fun x ↦ ψ x + t) ⁻¹' I) ∧
      ContDiffOn ℝ n (abelFracIterate ψ D t) (D ∩ (fun x ↦ ψ x + t) ⁻¹' I) := by
  have hshift_cont : ContinuousOn (fun x ↦ ψ x + t) D :=
    hcd.continuousOn.add continuousOn_const
  have hopen : IsOpen (D ∩ (fun x ↦ ψ x + t) ⁻¹' I) :=
    hshift_cont.isOpen_inter_preimage hD hI
  have hinv : ContDiffOn ℝ n (Function.invFunOn ψ D) I :=
    h.contDiffOn_invFunOn hD hmono hcd hderiv
  have hshift_cd : ContDiffOn ℝ n (fun x ↦ ψ x + t) (D ∩ (fun x ↦ ψ x + t) ⁻¹' I) :=
    (hcd.mono Set.inter_subset_left).add contDiffOn_const
  have hcomp : ContDiffOn ℝ n (abelFracIterate ψ D t) (D ∩ (fun x ↦ ψ x + t) ⁻¹' I) :=
    hinv.comp hshift_cd fun _ hx ↦ hx.2
  exact ⟨hopen, hcomp⟩

/-- If `∀ x ∈ D, ψ x + t ∈ I`, then `abelFracIterate ψ D t` is `C^n` on all of `D`. -/
theorem contDiffOn_abelFracIterate_of_mapsTo {f ψ : ℝ → ℝ} {D I : Set ℝ} {n : ℕ∞ω}
    (h : IsAbelConjugacyOn f ψ D I) (hD : IsOpen D) (hmono : StrictMonoOn ψ D)
    (hcd : ContDiffOn ℝ n ψ D) (hderiv : ∀ x ∈ D, deriv ψ x ≠ 0) (t : ℝ)
    (ht : ∀ x ∈ D, ψ x + t ∈ I) :
    ContDiffOn ℝ n (abelFracIterate ψ D t) D := by
  have hinv : ContDiffOn ℝ n (Function.invFunOn ψ D) I :=
    h.contDiffOn_invFunOn hD hmono hcd hderiv
  have hshift_cd : ContDiffOn ℝ n (fun x ↦ ψ x + t) D := hcd.add contDiffOn_const
  exact hinv.comp hshift_cd fun x hx ↦ ht x hx

/-- Globally on `ℝ`, if `IsAbelConjugacyOn f ψ Set.univ Set.univ` with strictly monotone `C^n`
coordinate `ψ` having nowhere-vanishing derivative, then `abelFracIterate ψ Set.univ t` is `C^n`
on `ℝ`. -/
theorem contDiff_abelFracIterate {f ψ : ℝ → ℝ} {n : ℕ∞ω}
    (h : IsAbelConjugacyOn f ψ Set.univ Set.univ) (hmono : StrictMono ψ)
    (hcd : ContDiff ℝ n ψ) (hderiv : ∀ x : ℝ, deriv ψ x ≠ 0) (t : ℝ) :
    ContDiff ℝ n (abelFracIterate ψ Set.univ t) := by
  rw [← contDiffOn_univ]
  exact h.contDiffOn_abelFracIterate_of_mapsTo isOpen_univ (hmono.strictMonoOn _)
    hcd.contDiffOn (fun x _ ↦ hderiv x) t fun _ _ ↦ Set.mem_univ _

end IsAbelConjugacyOn

end RegularityTransfer

/-! ### 4. Concrete Positive and Negative Witnesses -/

section Witnesses

/-- Positive witness 1: unit translation `x ↦ x + 1` on `ℝ` is Abel-conjugate to translation via
`ψ = id`. -/
theorem isAbelConjugacyOn_add_one :
    IsAbelConjugacyOn (fun x : ℝ ↦ x + 1) id Set.univ Set.univ := by
  refine ⟨Set.mapsTo_univ _ _, Set.bijOn_id Set.univ, fun _ _ ↦ Set.mem_univ _, fun _ _ ↦ rfl⟩

/-- Fractional iterates of `x ↦ x + 1` with `ψ = id` are `x ↦ x + t`. -/
@[simp]
theorem abelFracIterate_id_univ (t x : ℝ) :
    abelFracIterate id Set.univ t x = x + t :=
  abelFracIterate_eq_of_eq (Set.injOn_id _) (Set.mem_univ _) rfl

/-- Positive witness 2: doubling `x ↦ 2 * x` on `(0, ∞)` is Abel-conjugate to translation via
`x ↦ Real.log x / Real.log 2`. -/
theorem isAbelConjugacyOn_two_mul :
    IsAbelConjugacyOn (fun x : ℝ ↦ 2 * x) (fun x : ℝ ↦ Real.log x / Real.log 2)
      (Set.Ioi 0) Set.univ := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_ne : Real.log 2 ≠ 0 := hlog2_pos.ne'
  refine ⟨fun x hx ↦ ?_, ⟨fun _ _ ↦ Set.mem_univ _, ?_, ?_⟩, fun _ _ ↦ Set.mem_univ _,
    fun x hx ↦ ?_⟩
  · rw [Set.mem_Ioi] at hx ⊢
    linarith
  · intro x hx y hy hxy
    dsimp only at hxy
    have hlog : Real.log x = Real.log y := (div_left_inj₀ hlog2_ne).mp hxy
    exact Real.log_injOn_pos hx hy hlog
  · intro y _
    refine ⟨Real.exp (y * Real.log 2), Real.exp_pos _, ?_⟩
    dsimp only
    rw [Real.log_exp]
    exact mul_div_cancel_right₀ y hlog2_ne
  · rw [Set.mem_Ioi] at hx
    dsimp only
    rw [Real.log_mul (by norm_num) hx.ne', add_div, div_self hlog2_ne, add_comm]

/-- Fractional iterates of `x ↦ 2 * x` on `(0, ∞)` via `log₂` are `x ↦ x * (2 : ℝ) ^ t`. -/
theorem abelFracIterate_logTwo (t : ℝ) {x : ℝ} (hx : 0 < x) :
    abelFracIterate (fun u : ℝ ↦ Real.log u / Real.log 2) (Set.Ioi 0) t x =
      x * (2 : ℝ) ^ t := by
  have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hmem : x * (2 : ℝ) ^ t ∈ Set.Ioi (0 : ℝ) :=
    mul_pos hx (Real.rpow_pos_of_pos (by norm_num) t)
  refine abelFracIterate_eq_of_eq isAbelConjugacyOn_two_mul.injOn hmem ?_
  rw [Real.log_mul hx.ne' (Real.rpow_pos_of_pos (by norm_num) t).ne', Real.log_rpow (by norm_num),
    add_div, mul_div_assoc, div_self hlog2_ne, mul_one]

/-- Negative witness: any map admitting a fixed point in `D` cannot admit an Abel conjugacy on `D`.
-/
theorem not_isAbelConjugacyOn_of_isFixedPt {α : Type*} {f : α → α} {ψ : α → ℝ}
    {D : Set α} {I : Set ℝ} {x₀ : α} (hx₀ : x₀ ∈ D) (hfix : f x₀ = x₀) :
    ¬ IsAbelConjugacyOn f ψ D I := by
  intro h
  have heq := h.apply_map hx₀
  rw [hfix] at heq
  linarith

/-- Negative witness: the identity map admits no Abel conjugacy on any nonempty set `D`. -/
theorem not_isAbelConjugacyOn_id {α : Type*} {ψ : α → ℝ} {D : Set α} {I : Set ℝ}
    (hD : D.Nonempty) : ¬ IsAbelConjugacyOn id ψ D I :=
  let ⟨_, hx₀⟩ := hD
  not_isAbelConjugacyOn_of_isFixedPt hx₀ rfl

/-- Concrete negative witness on `ℝ`: `id : ℝ → ℝ` admits no Abel conjugacy on `ℝ`. -/
theorem not_isAbelConjugacyOn_id_real (ψ : ℝ → ℝ) (I : Set ℝ) :
    ¬ IsAbelConjugacyOn (id : ℝ → ℝ) ψ Set.univ I :=
  not_isAbelConjugacyOn_id Set.univ_nonempty

end Witnesses

end PaperLib.Dynamics

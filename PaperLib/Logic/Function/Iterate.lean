/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Dynamics.PeriodicPts.Defs

import TauCeti.Logic.Function.Iterate

/-!
# Variable-Step Simulation and Iteration of Self-Maps

For self-maps `f : α → α` and `g : β → β` linked by a state map `Φ : α → β`, `g` *simulates* `f`
along `Φ` (`PaperLib.Function.Simulates g f Φ`) when every single step `f a` is matched on
`Φ`-images by some finite iterate `g^[m] (Φ a) = Φ (f a)` whose step count `m : ℕ` may depend on
the state `a`. When `m` can always be chosen strictly positive (`0 < m`), `g` *positively simulates*
`f` along `Φ` (`PaperLib.Function.PosSimulates g f Φ`).

This module develops closure laws for `PaperLib.Function.Simulates` and
`PaperLib.Function.PosSimulates` (bridges from `Function.Semiconj`, iterate replay via
`TauCeti.exists_iterate_of_forall_exists_iterate`, left-iterate reduction, and transitivity along
composed state maps), orbit and fixed-point invariance, transfer of periodic points under positive
simulation, and nontrivial separation theorems, proved under standard Lean axioms.

## Main definitions

* `PaperLib.Function.Simulates`: variable-step simulation `∀ a, ∃ m : ℕ, g^[m] (Φ a) = Φ (f a)`.
* `PaperLib.Function.PosSimulates`: positive variable-step simulation
  `∀ a, ∃ m : ℕ, 0 < m ∧ g^[m] (Φ a) = Φ (f a)`.

## Main results

* `PaperLib.Function.simulates_iff`, `PaperLib.Function.posSimulates_iff`,
  `PaperLib.Function.PosSimulates.simulates`: pointwise characterizations and weakening of positive
  simulation to simulation.
* `PaperLib.Function.Semiconj.posSimulates`, `PaperLib.Function.Semiconj.simulates`,
  `PaperLib.Function.Semiconj.posSimulates_of_iterate`,
  `PaperLib.Function.Semiconj.simulates_of_iterate`, `PaperLib.Function.simulates_id_right`,
  `PaperLib.Function.posSimulates_self_id`, `PaperLib.Function.simulates_self_id`: bridges from
  semiconjugacy and identity laws.
* `PaperLib.Function.Simulates.iterate_right`, `PaperLib.Function.PosSimulates.exists_le_iterate`,
  `PaperLib.Function.PosSimulates.iterate_right`, `PaperLib.Function.Simulates.of_iterate_left`,
  `PaperLib.Function.PosSimulates.of_iterate_left`, `PaperLib.Function.Simulates.trans`,
  `PaperLib.Function.PosSimulates.trans`: iterate replay, left-iterate reduction, and
  transitivity along composed state maps `Ψ ∘ Φ`.
* `PaperLib.Function.Simulates.map_iterate_eq_of_isFixedPt`,
  `PaperLib.Function.Simulates.isFixedPt_of_injective`,
  `PaperLib.Function.PosSimulates.exists_isPeriodicPt`,
  `PaperLib.Function.PosSimulates.mapsTo_periodicPts`,
  `PaperLib.Function.PosSimulates.mapsTo_fixedPoints`: orbit constancy over fixed points,
  fixed-point reflection for injective `Φ`, and periodic-point transfer under positive simulation.
* `PaperLib.Function.exists_posSimulates_not_semiconj_iterate`,
  `PaperLib.Function.exists_simulates_not_posSimulates`,
  `PaperLib.Function.exists_not_simulates`, `PaperLib.Function.exists_not_posSimulates`:
  separation and non-tautology theorems on arbitrary `[Nontrivial α]` types.

## References

* [H. B. Enderton, *Elements of Set Theory*][enderton_1977] (1977), Academic Press, Ch. 3
  (Functions), ISBN 978-0-12-238440-0.
* A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*,
  Encyclopedia of Mathematics and Its Applications 54, Cambridge University Press, 1995, Ch. 1–2.

## Tags

function, iterate, simulation, semiconjugacy, fixed point, periodic point
-/

public section

namespace PaperLib.Function

open _root_.Function (Injective IsFixedPt IsPeriodicPt Semiconj comp_apply fixedPoints
  iterate_add_apply iterate_id iterate_mul iterate_one iterate_succ_apply iterate_succ_apply'
  iterate_zero_apply periodicPts)

section Simulation

variable {α β γ : Type*}

/-- A self-map `g : β → β` simulates `f : α → α` along a state map `Φ : α → β` when every single
step of `f` from `a` is matched on `Φ`-images by some finite iterate `g^[m]`. -/
def Simulates (g : β → β) (f : α → α) (Φ : α → β) : Prop :=
  ∀ a : α, ∃ m : ℕ, g^[m] (Φ a) = Φ (f a)

/-- A self-map `g : β → β` positively simulates `f : α → α` along `Φ : α → β` when every single
step of `f` from `a` is matched on `Φ`-images by a positive iterate `g^[m]` (`0 < m`). -/
def PosSimulates (g : β → β) (f : α → α) (Φ : α → β) : Prop :=
  ∀ a : α, ∃ m : ℕ, 0 < m ∧ g^[m] (Φ a) = Φ (f a)

/-- Pointwise characterization of `PaperLib.Function.Simulates`. -/
@[grind =]
theorem simulates_iff {g : β → β} {f : α → α} {Φ : α → β} :
    Simulates g f Φ ↔ ∀ a : α, ∃ m : ℕ, g^[m] (Φ a) = Φ (f a) :=
  Iff.rfl

/-- Pointwise characterization of `PaperLib.Function.PosSimulates`. -/
@[grind =]
theorem posSimulates_iff {g : β → β} {f : α → α} {Φ : α → β} :
    PosSimulates g f Φ ↔ ∀ a : α, ∃ m : ℕ, 0 < m ∧ g^[m] (Φ a) = Φ (f a) :=
  Iff.rfl

/-- Positive simulation implies simulation by forgetting positivity of step counts. -/
theorem PosSimulates.simulates {g : β → β} {f : α → α} {Φ : α → β} (h : PosSimulates g f Φ) :
    Simulates g f Φ :=
  fun a ↦ (h a).imp fun _ hm ↦ hm.2

/-- If `Φ` semiconjugates `f` to `g` (`∀ a, Φ (f a) = g (Φ a)`), then `g` positively simulates `f`
along `Φ` with uniform step count `m = 1`. -/
theorem Semiconj.posSimulates {Φ : α → β} {f : α → α} {g : β → β} (h : Semiconj Φ f g) :
    PosSimulates g f Φ :=
  fun a ↦ ⟨1, Nat.one_pos, (h a).symm⟩

/-- If `Φ` semiconjugates `f` to `g`, then `g` simulates `f` along `Φ`. -/
theorem Semiconj.simulates {Φ : α → β} {f : α → α} {g : β → β} (h : Semiconj Φ f g) :
    Simulates g f Φ :=
  (Semiconj.posSimulates h).simulates

/-- If `Φ` semiconjugates `f` to a fixed iterate `g^[k]`, then `g` simulates `f` along `Φ`. -/
theorem Semiconj.simulates_of_iterate {Φ : α → β} {f : α → α} {g : β → β} {k : ℕ}
    (h : Semiconj Φ f g^[k]) : Simulates g f Φ :=
  fun a ↦ ⟨k, (h a).symm⟩

/-- If `Φ` semiconjugates `f` to a positive fixed iterate `g^[k]` (`0 < k`), then `g` positively
simulates `f` along `Φ`. -/
theorem Semiconj.posSimulates_of_iterate {Φ : α → β} {f : α → α} {g : β → β} {k : ℕ}
    (hk : 0 < k) (h : Semiconj Φ f g^[k]) : PosSimulates g f Φ :=
  fun a ↦ ⟨k, hk, (h a).symm⟩

/-- Every self-map `g : β → β` simulates `id : α → α` along any `Φ : α → β` via `m = 0`. -/
@[simp]
theorem simulates_id_right (g : β → β) (Φ : α → β) : Simulates g id Φ :=
  fun _ ↦ ⟨0, rfl⟩

/-- Every self-map positively simulates itself along `id`. -/
@[simp]
theorem posSimulates_self_id (f : α → α) : PosSimulates f f id :=
  Semiconj.posSimulates Semiconj.id_left

/-- Every self-map simulates itself along `id`. -/
@[simp]
theorem simulates_self_id (f : α → α) : Simulates f f id :=
  (posSimulates_self_id f).simulates

/-- If `g` simulates `f` along `Φ`, then `g` simulates every iterate `f^[n]` along `Φ`. -/
theorem Simulates.iterate_right {g : β → β} {f : α → α} {Φ : α → β} (h : Simulates g f Φ)
    (n : ℕ) : Simulates g f^[n] Φ :=
  TauCeti.exists_iterate_of_forall_exists_iterate h n

/-- Under positive simulation of `f` by `g` along `Φ`, every `n`-step transition of `f` from `a`
is matched by an `m`-step transition of `g` from `Φ a` with `n ≤ m`. -/
theorem PosSimulates.exists_le_iterate {g : β → β} {f : α → α} {Φ : α → β}
    (h : PosSimulates g f Φ) (n : ℕ) (a : α) :
    ∃ m : ℕ, n ≤ m ∧ g^[m] (Φ a) = Φ (f^[n] a) := by
  induction n generalizing a with
  | zero => exact ⟨0, le_rfl, rfl⟩
  | succ n ih =>
    obtain ⟨m₁, hm₁_pos, hm₁⟩ := h a
    obtain ⟨m₂, hm₂_le, hm₂⟩ := ih (f a)
    exact ⟨m₂ + m₁, Nat.add_le_add hm₂_le hm₁_pos,
      by rw [iterate_add_apply, hm₁, hm₂, iterate_succ_apply]⟩

/-- If `g` positively simulates `f` along `Φ`, then `g` positively simulates every positive iterate
`f^[n]` (`0 < n`) along `Φ`. -/
theorem PosSimulates.iterate_right {g : β → β} {f : α → α} {Φ : α → β} (h : PosSimulates g f Φ)
    {n : ℕ} (hn : 0 < n) : PosSimulates g f^[n] Φ := fun a ↦ by
  obtain ⟨m, hnm, hm⟩ := h.exists_le_iterate n a
  exact ⟨m, lt_of_lt_of_le hn hnm, hm⟩

/-- If some iterate `g^[k]` simulates `f` along `Φ`, then `g` simulates `f` along `Φ`. -/
theorem Simulates.of_iterate_left {g : β → β} {f : α → α} {Φ : α → β} {k : ℕ}
    (h : Simulates g^[k] f Φ) : Simulates g f Φ := fun a ↦ by
  obtain ⟨m, hm⟩ := h a
  exact ⟨k * m, by rwa [iterate_mul]⟩

/-- If a positive iterate `g^[k]` (`0 < k`) positively simulates `f` along `Φ`, then `g` positively
simulates `f` along `Φ`. -/
theorem PosSimulates.of_iterate_left {g : β → β} {f : α → α} {Φ : α → β} {k : ℕ} (hk : 0 < k)
    (h : PosSimulates g^[k] f Φ) : PosSimulates g f Φ := fun a ↦ by
  obtain ⟨m, hm_pos, hm⟩ := h a
  exact ⟨k * m, Nat.mul_pos hk hm_pos, by rwa [iterate_mul]⟩

/-- Simulation of self-maps composes transitively along state maps: if `g` simulates `f` along `Φ`
and `h` simulates `g` along `Ψ`, then `h` simulates `f` along `Ψ ∘ Φ`. -/
theorem Simulates.trans {f : α → α} {g : β → β} {h : γ → γ} {Φ : α → β} {Ψ : β → γ}
    (h₁ : Simulates g f Φ) (h₂ : Simulates h g Ψ) : Simulates h f (Ψ ∘ Φ) := fun a ↦ by
  obtain ⟨m, hm⟩ := h₁ a
  obtain ⟨k, hk⟩ := h₂.iterate_right m (Φ a)
  exact ⟨k, by simpa only [comp_apply, hm] using hk⟩

/-- Positive simulation of self-maps composes transitively along state maps. -/
theorem PosSimulates.trans {f : α → α} {g : β → β} {h : γ → γ} {Φ : α → β} {Ψ : β → γ}
    (h₁ : PosSimulates g f Φ) (h₂ : PosSimulates h g Ψ) :
    PosSimulates h f (Ψ ∘ Φ) := fun a ↦ by
  obtain ⟨m, hm_pos, hm⟩ := h₁ a
  obtain ⟨k, hk_pos, hk⟩ := (h₂.iterate_right hm_pos) (Φ a)
  exact ⟨k, hk_pos, by simpa only [comp_apply, hm] using hk⟩

/-- If `g` simulates `f` along `Φ` and `Φ a` is a fixed point of `g`, then `Φ` is constant on the
forward `f`-orbit of `a`. -/
theorem Simulates.map_iterate_eq_of_isFixedPt {g : β → β} {f : α → α} {Φ : α → β}
    (h : Simulates g f Φ) {a : α} (ha : IsFixedPt g (Φ a)) (n : ℕ) :
    Φ (f^[n] a) = Φ a := by
  obtain ⟨m, hm⟩ := h.iterate_right n a
  exact hm.symm.trans (ha.iterate m)

/-- If `g` simulates `f` along an injective map `Φ` and `Φ a` is a fixed point of `g`, then `a`
is a fixed point of `f`. -/
theorem Simulates.isFixedPt_of_injective {g : β → β} {f : α → α} {Φ : α → β}
    (h : Simulates g f Φ) (hΦ : Injective Φ) {a : α} (ha : IsFixedPt g (Φ a)) :
    IsFixedPt f a :=
  hΦ (h.map_iterate_eq_of_isFixedPt ha 1)

/-- Under positive simulation of `f` by `g` along `Φ`, every periodic point of `f` of positive
period `n` maps to a periodic point of `g` of some positive period `m`. -/
theorem PosSimulates.exists_isPeriodicPt {g : β → β} {f : α → α} {Φ : α → β}
    (h : PosSimulates g f Φ) {n : ℕ} (hn : 0 < n) {a : α} (ha : IsPeriodicPt f n a) :
    ∃ m : ℕ, 0 < m ∧ IsPeriodicPt g m (Φ a) := by
  obtain ⟨m, hm_pos, hm⟩ := (h.iterate_right hn) a
  exact ⟨m, hm_pos, hm.trans (congrArg Φ ha.eq)⟩

/-- Positive simulation of `f` by `g` along `Φ` sends `Function.periodicPts f` into
`Function.periodicPts g`. -/
theorem PosSimulates.mapsTo_periodicPts {g : β → β} {f : α → α} {Φ : α → β}
    (h : PosSimulates g f Φ) : Set.MapsTo Φ (periodicPts f) (periodicPts g) :=
  fun _ ⟨_, hn, ha⟩ ↦ h.exists_isPeriodicPt hn ha

/-- Positive simulation of `f` by `g` along `Φ` sends `Function.fixedPoints f` into
`Function.periodicPts g`. -/
theorem PosSimulates.mapsTo_fixedPoints {g : β → β} {f : α → α} {Φ : α → β}
    (h : PosSimulates g f Φ) : Set.MapsTo Φ (fixedPoints f) (periodicPts g) :=
  fun _ ha ↦ h.exists_isPeriodicPt Nat.one_pos (ha.isPeriodicPt 1)

end Simulation

section Separations

/-- On any nontrivial type `α`, there exist self-maps `f, g : α → α` such that `g` positively
simulates `f` along `id`, yet `id` does not semiconjugate `f` to any single fixed iterate
`g^[k]`. -/
theorem exists_posSimulates_not_semiconj_iterate {α : Type*} [Nontrivial α] :
    ∃ f g : α → α, PosSimulates g f id ∧ ¬ ∃ k : ℕ, Semiconj id f g^[k] := by
  classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  let g : α → α := fun x ↦ if x = a then b else a
  have hga : g a = b := by simp [g]
  have hgb : g b = a := by simp [g, hab.symm]
  refine ⟨fun _ ↦ b, g, ?_, ?_⟩
  · intro x
    by_cases hx : x = a
    · exact ⟨1, Nat.one_pos, by rw [id_eq, iterate_one, hx, hga]; rfl⟩
    · have hgx : g x = a := by simp [g, hx]
      exact ⟨2, Nat.two_pos, by rw [id_eq, iterate_succ_apply, iterate_one, hgx, hga]; rfl⟩
  · rintro ⟨k, hk⟩
    have hg_two : g^[2] a = a := by
      rw [iterate_succ_apply, iterate_one, hga, hgb]
    have hg_even : ∀ q : ℕ, g^[2 * q] a = a := fun q ↦ by
      induction q with
      | zero => rfl
      | succ q ih => rw [Nat.mul_succ, iterate_add_apply, hg_two, ih]
    rcases (by omega : k = 2 * (k / 2) ∨ k = 2 * (k / 2) + 1) with hk_even | hk_odd
    · have h_step : g^[k] a = a := by rw [hk_even, hg_even]
      exact hab ((hk a).trans h_step).symm
    · have h_step : g^[k] b = a := by
        rw [hk_odd, iterate_add_apply, iterate_one, hgb, hg_even]
      exact hab ((hk b).trans h_step).symm

/-- On any nontrivial type `α`, there exist self-maps `f, g : α → α` such that `g` simulates `f`
along `id` without positively simulating `f` along `id`. -/
theorem exists_simulates_not_posSimulates {α : Type*} [Nontrivial α] :
    ∃ f g : α → α, Simulates g f id ∧ ¬ PosSimulates g f id := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  refine ⟨id, fun _ ↦ b, simulates_id_right _ _, fun h ↦ ?_⟩
  obtain ⟨m, hm_pos, hm⟩ := h a
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
  rw [id_eq, iterate_succ_apply'] at hm
  exact hab hm.symm

/-- On any nontrivial type `α`, there exist self-maps `f, g : α → α` such that `g` does not
simulate `f` along `id`. -/
theorem exists_not_simulates {α : Type*} [Nontrivial α] :
    ∃ f g : α → α, ¬ Simulates g f id := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  refine ⟨fun _ ↦ b, id, fun h ↦ ?_⟩
  obtain ⟨m, hm⟩ := h a
  simp only [iterate_id, id_eq] at hm
  exact hab hm

/-- On any nontrivial type `α`, there exist self-maps `f, g : α → α` such that `g` does not
positively simulate `f` along `id`. -/
theorem exists_not_posSimulates {α : Type*} [Nontrivial α] :
    ∃ f g : α → α, ¬ PosSimulates g f id := by
  obtain ⟨f, g, h⟩ := exists_not_simulates (α := α)
  exact ⟨f, g, fun hp ↦ h hp.simulates⟩

end Separations

section Examples

private lemma iterate_add_one_int (k : ℕ) (x : ℤ) : ((· + 1 : ℤ → ℤ)^[k]) x = x + k := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply, ih]
    omega

-- Concrete `ℤ` witnesses: piecewise step counts separate `PosSimulates` from uniform-iterate
-- semiconjugacy, while `x ↦ x + 1` separates `Simulates` from `PosSimulates` and `id` fails to
-- simulate `x ↦ x + 1`.
example :
    let f : ℤ → ℤ := fun x ↦ if x ≤ 0 then x + 1 else x + 2
    let g : ℤ → ℤ := fun x ↦ x + 1
    PosSimulates g f id ∧ ¬ ∃ k : ℕ, Semiconj id f g^[k] := by
  refine ⟨fun x ↦ ?_, ?_⟩
  · by_cases hx : x ≤ 0
    · exact ⟨1, Nat.one_pos, by simp [hx]⟩
    · refine ⟨2, Nat.two_pos, ?_⟩
      simp only [hx, ↓reduceIte, id_eq, iterate_succ_apply, iterate_zero_apply]
      omega
  · rintro ⟨k, hk⟩
    have h0 : (1 : ℤ) = (0 : ℤ) + k := by
      simpa [iterate_add_one_int] using hk.eq 0
    have h1 : (3 : ℤ) = (1 : ℤ) + k := by
      simpa [iterate_add_one_int] using hk.eq 1
    omega

example :
    Simulates (fun x : ℤ ↦ x + 1) id id ∧ ¬ PosSimulates (fun x : ℤ ↦ x + 1) id id := by
  refine ⟨simulates_id_right _ _, fun h ↦ ?_⟩
  obtain ⟨m, hm_pos, hm⟩ := h 0
  simp only [id_eq, iterate_add_one_int] at hm
  omega

example : ¬ Simulates (id : ℤ → ℤ) (fun x : ℤ ↦ x + 1) id := by
  intro h
  obtain ⟨m, hm⟩ := h 0
  simp only [iterate_id, id_eq] at hm
  omega

end Examples

end PaperLib.Function

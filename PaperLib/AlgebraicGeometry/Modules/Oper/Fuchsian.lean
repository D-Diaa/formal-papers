/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Apparent Fuchsian Singularities and the Duistermaat–Müller Eliminant

Let $R$ be a commutative ring. This module formalizes local scalar Fuchsian differential expansions
$F = (n, c_\bullet, \delta_\bullet)$ of order $n \ge 2$ over $R$, their polar and constant-term
Taylor jet relations, resonant jet completion (`completePolarJet`), the simple apparent singularity
condition (`IsSimpleApparentFuchsian`), the Duistermaat–Müller recursion
(`SatisfiesDuistermaatMuller`), the closed-form polar residue polynomial (`closedFormResidue`), the
degree-$n$ top-row eliminant (`fuchsianEliminant`), and the sharp equivalences
`isSimpleApparentFuchsian_iff`, `satisfiesDuistermaatMuller_iff`, and
`isSimpleApparentFuchsian_iff_closedForm`, verified non-vacuously at order $3$ and separated at
order $2$. All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.AlgebraicGeometry.FuchsianExpansion`: local Fuchsian differential expansion
  $(n, c_\bullet, \delta_\bullet)$ of order $n \ge 2$ over $R$.
* `PaperLib.AlgebraicGeometry.FuchsianExpansion.shiftedParam`: shifted residue parameter
  $v = c_2 + \delta_1$.
* `PaperLib.AlgebraicGeometry.FuchsianExpansion.IsPolarJet`,
  `PaperLib.AlgebraicGeometry.FuchsianExpansion.IsConstantTermJet`: polar and constant-term Taylor
  jet relations.
* `PaperLib.AlgebraicGeometry.FuchsianExpansion.IsSimpleApparentFuchsian`,
  `PaperLib.AlgebraicGeometry.FuchsianExpansion.SatisfiesDuistermaatMuller`: simple apparent
  Fuchsian condition and the Duistermaat–Müller recursion.
* `PaperLib.AlgebraicGeometry.FuchsianExpansion.completePolarJet`: resonant jet completion at
  index $n - 1$.
* `PaperLib.AlgebraicGeometry.FuchsianExpansion.closedFormResidue`,
  `PaperLib.AlgebraicGeometry.FuchsianExpansion.fuchsianEliminant`: closed-form polar residue
  polynomial $C_k(F)$ and degree-$n$ top-row eliminant $E_n(F)$.

## Main results

* `PaperLib.AlgebraicGeometry.FuchsianExpansion.isPolarJet_completePolarJet`,
  `PaperLib.AlgebraicGeometry.FuchsianExpansion.completePolarJet_eq_self_of_isPolarJet`,
  `PaperLib.AlgebraicGeometry.FuchsianExpansion.completePolarJet_completePolarJet`: polar jet
  realization, fixed-point characterization, and idempotence of `completePolarJet`.
* `PaperLib.AlgebraicGeometry.FuchsianExpansion.isConstantTermJet_iff_of_isPolarJet`,
  `PaperLib.AlgebraicGeometry.FuchsianExpansion.isSimpleApparentFuchsian_iff`: residual identity
  for polar jets and the Duistermaat–Müller criterion for simple apparent Fuchsian expansions.
* `PaperLib.AlgebraicGeometry.FuchsianExpansion.closedFormResidue_two`,
  `PaperLib.AlgebraicGeometry.FuchsianExpansion.closedFormResidue_succ`,
  `PaperLib.AlgebraicGeometry.FuchsianExpansion.shiftedParam_mul_closedFormResidue_add_constCoeff`,
  `PaperLib.AlgebraicGeometry.FuchsianExpansion.satisfiesDuistermaatMuller_iff`,
  `PaperLib.AlgebraicGeometry.FuchsianExpansion.isSimpleApparentFuchsian_iff_closedForm`:
  recurrence relations, top-step elimination identity, and closed-form eliminant criteria.

## References

* P. Deligne, *Équations différentielles à points singuliers réguliers* (1970), Lecture Notes in
  Mathematics 163, Springer-Verlag, Berlin–New York, Ch. I–II.
* E. L. Ince, *Ordinary Differential Equations* (1956), Dover Publications, New York (reprint of
  Longmans, Green & Co., 1926), Ch. XV–XVI.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), 3rd ed., Graduate Texts in Mathematics,
  Springer New York, NY, Ch. II & IV, doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.
* [N. Bourbaki, *Algebra. I. Chapters 1–3*][bourbaki1989] (1998), Springer-Verlag, Berlin,
  Ch. I–II, ISBN 3-540-64243-9, Zbl 0904.00001.

## Tags

Fuchsian differential operator, apparent singularity, Duistermaat–Müller recursion, eliminant
-/

public section

namespace PaperLib.AlgebraicGeometry

section FuchsianApparentSingularities

/-- A local Fuchsian differential expansion $F = (n, c_\bullet, \delta_\bullet)$ of differential
order $n \ge 2$ over $R$, with polar residue sequence $c : \mathbb{N} \to R$ along $z^{-1}$ and
constant-order coefficient sequence $\delta : \mathbb{N} \to R$ along $z^0$. -/
@[ext]
structure FuchsianExpansion (R : Type*) where
  /-- Differential order $n \in \mathbb{N}$ of the scalar Fuchsian operator. -/
  order : ℕ
  /-- Order guard $n \ge 2$ ensuring non-clamping resonant indices $n - 1$ and $n - 2$. -/
  two_le_order : 2 ≤ order
  /-- Polar residue sequence $c : \mathbb{N} \to R$. -/
  polarResidue : ℕ → R
  /-- Constant-order coefficient sequence $\delta : \mathbb{N} \to R$. -/
  constCoeff : ℕ → R

namespace FuchsianExpansion

/-- Canonical inhabited instance on `FuchsianExpansion R`, taking order `2` and default
coefficient sequences. -/
instance instInhabited {R : Type*} [Inhabited R] : Inhabited (FuchsianExpansion R) :=
  ⟨⟨2, le_rfl, fun _ ↦ default, fun _ ↦ default⟩⟩

section CommRing

variable {R : Type*} [CommRing R]

/-- The shifted residue parameter $v \coloneqq c_2 + \delta_1 \in R$ of a Fuchsian expansion. -/
def shiftedParam (F : FuchsianExpansion R) : R := F.polarResidue 2 + F.constCoeff 1

/-- Definitional formula $v = c_2 + \delta_1$ for `shiftedParam`. -/
@[grind =]
lemma shiftedParam_eq (F : FuchsianExpansion R) :
    F.shiftedParam = F.polarResidue 2 + F.constCoeff 1 := by rfl

/-- Evaluation of `shiftedParam` on an explicit constructor `⟨n, hn, c, δ⟩`. -/
@[simp]
lemma shiftedParam_mk (n : ℕ) (hn : 2 ≤ n) (c δ : ℕ → R) :
    (⟨n, hn, c, δ⟩ : FuchsianExpansion R).shiftedParam = c 2 + δ 1 := by rfl

/-- A Taylor jet $u : \mathbb{N} \to R$ satisfies the polar jet relation for $F$ if
$u_{n - 1} = \sum_{k = 2}^n c_k u_{n - k}$. -/
def IsPolarJet (F : FuchsianExpansion R) (u : ℕ → R) : Prop :=
  u (F.order - 1) = ∑ k ∈ Finset.Icc 2 F.order, F.polarResidue k * u (F.order - k)

/-- Equational characterization of the polar jet relation `IsPolarJet`. -/
@[grind =]
lemma isPolarJet_iff (F : FuchsianExpansion R) (u : ℕ → R) :
    F.IsPolarJet u ↔
      u (F.order - 1) =
        ∑ k ∈ Finset.Icc 2 F.order, F.polarResidue k * u (F.order - k) := Iff.rfl

/-- A Taylor jet $u : \mathbb{N} \to R$ satisfies the constant-term jet relation for $F$ if
$(\delta_1 + c_2) u_{n - 1} + \sum_{k = 2}^{n - 1} (\delta_k + c_{k + 1}) u_{n - k} +
\delta_n u_0 = 0$. -/
def IsConstantTermJet (F : FuchsianExpansion R) (u : ℕ → R) : Prop :=
  (F.constCoeff 1 + F.polarResidue 2) * u (F.order - 1) +
    (∑ k ∈ Finset.Ico 2 F.order, (F.constCoeff k + F.polarResidue (k + 1)) * u (F.order - k)) +
    F.constCoeff F.order * u 0 = 0

/-- Equational characterization of the constant-term jet relation `IsConstantTermJet`. -/
@[grind =]
lemma isConstantTermJet_iff (F : FuchsianExpansion R) (u : ℕ → R) :
    F.IsConstantTermJet u ↔
      (F.constCoeff 1 + F.polarResidue 2) * u (F.order - 1) +
        (∑ k ∈ Finset.Ico 2 F.order,
          (F.constCoeff k + F.polarResidue (k + 1)) * u (F.order - k)) +
        F.constCoeff F.order * u 0 = 0 := Iff.rfl

/-- A local Fuchsian expansion $F$ is a simple apparent Fuchsian expansion if $c_1 = -1$ and every
Taylor jet satisfying the polar jet relation also satisfies the constant-term jet relation. -/
def IsSimpleApparentFuchsian (F : FuchsianExpansion R) : Prop :=
  F.polarResidue 1 = -1 ∧ ∀ u : ℕ → R, F.IsPolarJet u → F.IsConstantTermJet u

/-- Definitional unfolding of `IsSimpleApparentFuchsian`. -/
lemma isSimpleApparentFuchsian_def (F : FuchsianExpansion R) :
    F.IsSimpleApparentFuchsian ↔
      F.polarResidue 1 = -1 ∧
        ∀ u : ℕ → R, F.IsPolarJet u → F.IsConstantTermJet u := Iff.rfl

/-- A simple apparent Fuchsian expansion satisfies $c_1 = -1$. -/
lemma IsSimpleApparentFuchsian.polarResidue_one {F : FuchsianExpansion R}
    (hF : F.IsSimpleApparentFuchsian) : F.polarResidue 1 = -1 := hF.1

/-- A simple apparent Fuchsian expansion maps every polar jet to a constant-term jet. -/
lemma IsSimpleApparentFuchsian.isConstantTermJet {F : FuchsianExpansion R}
    (hF : F.IsSimpleApparentFuchsian) {u : ℕ → R} (hpol : F.IsPolarJet u) :
    F.IsConstantTermJet u := hF.2 u hpol

/-- The Duistermaat–Müller recursion for a local Fuchsian expansion $F$:
$v c_k + \delta_k + c_{k + 1} = 0$ for all $2 \le k < n$, and $v c_n + \delta_n = 0$. -/
def SatisfiesDuistermaatMuller (F : FuchsianExpansion R) : Prop :=
  (∀ k, 2 ≤ k → k < F.order →
    F.shiftedParam * F.polarResidue k + F.constCoeff k + F.polarResidue (k + 1) = 0) ∧
    F.shiftedParam * F.polarResidue F.order + F.constCoeff F.order = 0

/-- Definitional unfolding of `SatisfiesDuistermaatMuller`. -/
lemma satisfiesDuistermaatMuller_def (F : FuchsianExpansion R) :
    F.SatisfiesDuistermaatMuller ↔
      (∀ k, 2 ≤ k → k < F.order →
        F.shiftedParam * F.polarResidue k + F.constCoeff k + F.polarResidue (k + 1) = 0) ∧
        F.shiftedParam * F.polarResidue F.order + F.constCoeff F.order = 0 := Iff.rfl

/-- Step relation $v c_k + \delta_k + c_{k + 1} = 0$ ($2 \le k < n$) from
`SatisfiesDuistermaatMuller`. -/
lemma SatisfiesDuistermaatMuller.step {F : FuchsianExpansion R}
    (hF : F.SatisfiesDuistermaatMuller) {k : ℕ} (hk2 : 2 ≤ k) (hkn : k < F.order) :
    F.shiftedParam * F.polarResidue k + F.constCoeff k + F.polarResidue (k + 1) = 0 :=
  hF.1 k hk2 hkn

/-- Top-row relation $v c_n + \delta_n = 0$ from `SatisfiesDuistermaatMuller`. -/
lemma SatisfiesDuistermaatMuller.top {F : FuchsianExpansion R}
    (hF : F.SatisfiesDuistermaatMuller) :
    F.shiftedParam * F.polarResidue F.order + F.constCoeff F.order = 0 :=
  hF.2

/-- Resonant jet completion modifying $u_0 : \mathbb{N} \to R$ solely at index $n - 1$ to
$\widetilde{u}_{n - 1} = \sum_{j = 2}^n c_j u_0(n - j)$. -/
def completePolarJet (F : FuchsianExpansion R) (u₀ : ℕ → R) : ℕ → R :=
  fun m ↦ if m = F.order - 1 then
    ∑ j ∈ Finset.Icc 2 F.order, F.polarResidue j * u₀ (F.order - j) else u₀ m

/-- Coordinatewise evaluation of the resonant jet completion `completePolarJet`. -/
@[grind =]
lemma completePolarJet_apply (F : FuchsianExpansion R) (u₀ : ℕ → R) (m : ℕ) :
    F.completePolarJet u₀ m = if m = F.order - 1 then
      ∑ j ∈ Finset.Icc 2 F.order, F.polarResidue j * u₀ (F.order - j) else u₀ m := by rfl

/-- Evaluation of `completePolarJet` at the resonant index $n - 1$. -/
@[simp, grind =]
lemma completePolarJet_order_sub_one (F : FuchsianExpansion R) (u₀ : ℕ → R) :
    F.completePolarJet u₀ (F.order - 1) =
      ∑ j ∈ Finset.Icc 2 F.order, F.polarResidue j * u₀ (F.order - j) := by
  rw [completePolarJet_apply]; simp only [↓reduceIte]

/-- Off the resonant index $n - 1$, `completePolarJet` preserves $u_0$. -/
@[simp]
lemma completePolarJet_of_ne (F : FuchsianExpansion R) (u₀ : ℕ → R) {m : ℕ}
    (hm : m ≠ F.order - 1) : F.completePolarJet u₀ m = u₀ m := by
  rw [completePolarJet_apply]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hm

/-- At index $0$, `completePolarJet` preserves $u_0(0)$ since $n \ge 2$. -/
@[simp]
lemma completePolarJet_zero (F : FuchsianExpansion R) (u₀ : ℕ → R) :
    F.completePolarJet u₀ 0 = u₀ 0 := by
  have hn := F.two_le_order
  exact F.completePolarJet_of_ne u₀ (by omega)

/-- Modifying any sequence $u_0 : \mathbb{N} \to R$ at index $n - 1$ via `completePolarJet`
produces a Taylor jet satisfying the polar jet relation. -/
theorem isPolarJet_completePolarJet (F : FuchsianExpansion R) (u₀ : ℕ → R) :
    F.IsPolarJet (F.completePolarJet u₀) := by
  have hn := F.two_le_order
  rw [isPolarJet_iff, completePolarJet_order_sub_one]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_Icc] at hj
  rw [F.completePolarJet_of_ne u₀ (by omega)]

/-- Any Taylor jet already satisfying the polar jet relation is fixed by `completePolarJet`. -/
theorem completePolarJet_eq_self_of_isPolarJet {F : FuchsianExpansion R} {u : ℕ → R}
    (hpol : F.IsPolarJet u) : F.completePolarJet u = u := by
  ext m
  by_cases hm : m = F.order - 1
  · subst hm
    rw [completePolarJet_order_sub_one, (isPolarJet_iff F u).mp hpol]
  · exact F.completePolarJet_of_ne u hm

/-- Resonant jet completion `completePolarJet` is idempotent. -/
@[simp]
theorem completePolarJet_completePolarJet (F : FuchsianExpansion R) (u₀ : ℕ → R) :
    F.completePolarJet (F.completePolarJet u₀) = F.completePolarJet u₀ :=
  completePolarJet_eq_self_of_isPolarJet (F.isPolarJet_completePolarJet u₀)

/-- Residual identity for polar jets: if `F.IsPolarJet u`, then `F.IsConstantTermJet u` holds if
and only if $\sum_{k = 2}^{n - 1} (v c_k + \delta_k + c_{k + 1}) u_{n - k} +
(v c_n + \delta_n) u_0 = 0$. -/
theorem isConstantTermJet_iff_of_isPolarJet (F : FuchsianExpansion R) {u : ℕ → R}
    (hpol : F.IsPolarJet u) :
    F.IsConstantTermJet u ↔
      (∑ k ∈ Finset.Ico 2 F.order,
        (F.shiftedParam * F.polarResidue k + F.constCoeff k + F.polarResidue (k + 1)) *
          u (F.order - k)) +
        (F.shiftedParam * F.polarResidue F.order + F.constCoeff F.order) * u 0 = 0 := by
  rw [isConstantTermJet_iff]
  -- Step 1: separate the `k = F.order` term from the polar jet relation.
  rw [isPolarJet_iff, (Finset.insert_right_Ico F.two_le_order).symm, Finset.sum_insert (by simp),
    Nat.sub_self] at hpol
  have hv : F.constCoeff 1 + F.polarResidue 2 = F.shiftedParam := by rw [shiftedParam_eq]; ring
  -- Step 2: distribute `F.shiftedParam` across `Ico 2 F.order` and collect terms.
  have hsum : F.shiftedParam *
        (∑ k ∈ Finset.Ico 2 F.order, F.polarResidue k * u (F.order - k)) +
      (∑ k ∈ Finset.Ico 2 F.order,
        (F.constCoeff k + F.polarResidue (k + 1)) * u (F.order - k)) =
      ∑ k ∈ Finset.Ico 2 F.order,
        (F.shiftedParam * F.polarResidue k + F.constCoeff k + F.polarResidue (k + 1)) *
          u (F.order - k) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [show (F.constCoeff 1 + F.polarResidue 2) * u (F.order - 1) +
      (∑ k ∈ Finset.Ico 2 F.order,
        (F.constCoeff k + F.polarResidue (k + 1)) * u (F.order - k)) +
      F.constCoeff F.order * u 0 =
      (∑ k ∈ Finset.Ico 2 F.order,
        (F.shiftedParam * F.polarResidue k + F.constCoeff k + F.polarResidue (k + 1)) *
          u (F.order - k)) +
        (F.shiftedParam * F.polarResidue F.order + F.constCoeff F.order) * u 0 by
    rw [hv, hpol, ← hsum]; ring]

private lemma residualSum_eq_zero_of_isSimpleApparent {F : FuchsianExpansion R}
    (hF : F.IsSimpleApparentFuchsian) (u₀ : ℕ → R) :
    (∑ k ∈ Finset.Ico 2 F.order,
      (F.shiftedParam * F.polarResidue k + F.constCoeff k + F.polarResidue (k + 1)) *
        u₀ (F.order - k)) +
      (F.shiftedParam * F.polarResidue F.order + F.constCoeff F.order) * u₀ 0 = 0 := by
  have hn := F.two_le_order
  have hpol := F.isPolarJet_completePolarJet u₀
  have hconst := (F.isConstantTermJet_iff_of_isPolarJet hpol).mp (hF.isConstantTermJet hpol)
  have hsum_eq : ∑ k ∈ Finset.Ico 2 F.order,
      (F.shiftedParam * F.polarResidue k + F.constCoeff k + F.polarResidue (k + 1)) *
        F.completePolarJet u₀ (F.order - k) =
      ∑ k ∈ Finset.Ico 2 F.order,
        (F.shiftedParam * F.polarResidue k + F.constCoeff k + F.polarResidue (k + 1)) *
          u₀ (F.order - k) :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [Finset.mem_Ico] at hk
      rw [F.completePolarJet_of_ne u₀ (by omega)]
  rwa [F.completePolarJet_zero u₀, hsum_eq] at hconst

/-- Duistermaat–Müller criterion: $F$ is a simple apparent Fuchsian expansion if and only if
$c_1 = -1$ and $F$ satisfies the Duistermaat–Müller recursion. -/
@[grind =]
theorem isSimpleApparentFuchsian_iff (F : FuchsianExpansion R) :
    F.IsSimpleApparentFuchsian ↔ F.polarResidue 1 = -1 ∧ F.SatisfiesDuistermaatMuller := by
  refine ⟨fun hF ↦ ⟨hF.polarResidue_one, ⟨fun k hk2 hkn ↦ ?_, ?_⟩⟩,
    fun ⟨hc1, ⟨hrec, htop⟩⟩ ↦ ⟨hc1, ?_⟩⟩
  · -- Step 1: test on the indicator sequence supported at `F.order - k`.
    let u : ℕ → R := fun m ↦ if m = F.order - k then 1 else 0
    have hu := residualSum_eq_zero_of_isSimpleApparent hF u
    have hu0 : u 0 = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
    rw [hu0, mul_zero, add_zero] at hu
    have hsum : ∑ j ∈ Finset.Ico 2 F.order,
        (F.shiftedParam * F.polarResidue j + F.constCoeff j + F.polarResidue (j + 1)) *
          u (F.order - j) =
        F.shiftedParam * F.polarResidue k + F.constCoeff k + F.polarResidue (k + 1) := by
      rw [Finset.sum_eq_single k (fun j hj hjk ↦ ?_)
        (fun hk_mem ↦ (hk_mem (Finset.mem_Ico.mpr ⟨hk2, hkn⟩)).elim)]
      · dsimp [u]; simp only [↓reduceIte, mul_one]
      · rw [Finset.mem_Ico] at hj
        dsimp [u]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), mul_zero]
    rwa [hsum] at hu
  · -- Step 2: test on the indicator sequence supported at `0`.
    let u : ℕ → R := fun m ↦ if m = 0 then 1 else 0
    have hu := residualSum_eq_zero_of_isSimpleApparent hF u
    have hsum0 : ∑ j ∈ Finset.Ico 2 F.order,
        (F.shiftedParam * F.polarResidue j + F.constCoeff j + F.polarResidue (j + 1)) *
          u (F.order - j) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [Finset.mem_Ico] at hj
        dsimp [u]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), mul_zero]
    rw [hsum0, zero_add] at hu
    dsimp [u] at hu
    rwa [mul_one] at hu
  · -- Step 3: sufficiency from the Duistermaat–Müller recursion.
    intro u hpol
    refine (F.isConstantTermJet_iff_of_isPolarJet hpol).mpr ?_
    have hsum0 : ∑ k ∈ Finset.Ico 2 F.order,
        (F.shiftedParam * F.polarResidue k + F.constCoeff k + F.polarResidue (k + 1)) *
          u (F.order - k) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [Finset.mem_Ico] at hk; rw [hrec k hk.1 hk.2, zero_mul]
    rw [hsum0, htop, zero_mul, add_zero]

/-- Closed-form polar residue polynomial
$C_k(F) \coloneqq (-1)^{k - 2} v^{k - 2} c_2 + \sum_{j = 2}^{k - 1} (-1)^{k - j} v^{k - 1 - j}
\delta_j$ for $k \ge 2$. -/
def closedFormResidue (F : FuchsianExpansion R) (k : ℕ) : R :=
  (-1 : R) ^ (k - 2) * F.shiftedParam ^ (k - 2) * F.polarResidue 2 +
    ∑ j ∈ Finset.Ico 2 k, (-1 : R) ^ (k - j) * F.shiftedParam ^ (k - 1 - j) * F.constCoeff j

/-- Definitional expansion of the closed-form polar residue polynomial `closedFormResidue`. -/
lemma closedFormResidue_def (F : FuchsianExpansion R) (k : ℕ) :
    F.closedFormResidue k =
      (-1 : R) ^ (k - 2) * F.shiftedParam ^ (k - 2) * F.polarResidue 2 +
        ∑ j ∈ Finset.Ico 2 k,
          (-1 : R) ^ (k - j) * F.shiftedParam ^ (k - 1 - j) * F.constCoeff j := by rfl

/-- Base-case evaluation $C_2(F) = c_2$ of the closed-form polar residue polynomial. -/
@[simp, grind =]
lemma closedFormResidue_two (F : FuchsianExpansion R) :
    F.closedFormResidue 2 = F.polarResidue 2 := by
  simp only [closedFormResidue_def, Nat.sub_self, pow_zero, one_mul, Finset.Ico_self,
    Finset.sum_empty, add_zero]

/-- Step recursion $C_{k + 1}(F) = -v C_k(F) - \delta_k$ for all $k \ge 2$. -/
theorem closedFormResidue_succ (F : FuchsianExpansion R) {k : ℕ} (hk : 2 ≤ k) :
    F.closedFormResidue (k + 1) = -F.shiftedParam * F.closedFormResidue k - F.constCoeff k := by
  rw [closedFormResidue_def, closedFormResidue_def]
  rw [Finset.sum_Ico_succ_top hk]
  have hlead : (-1 : R) ^ (k + 1 - 2) * F.shiftedParam ^ (k + 1 - 2) * F.polarResidue 2 =
      -F.shiftedParam * ((-1 : R) ^ (k - 2) * F.shiftedParam ^ (k - 2) * F.polarResidue 2) := by
    rw [show k + 1 - 2 = (k - 2) + 1 by omega, pow_succ, pow_succ]; ring
  have hsum : ∑ j ∈ Finset.Ico 2 k,
      (-1 : R) ^ (k + 1 - j) * F.shiftedParam ^ (k + 1 - 1 - j) * F.constCoeff j =
      -F.shiftedParam * ∑ j ∈ Finset.Ico 2 k,
        (-1 : R) ^ (k - j) * F.shiftedParam ^ (k - 1 - j) * F.constCoeff j := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    rw [show k + 1 - j = (k - j) + 1 by omega, show k + 1 - 1 - j = (k - 1 - j) + 1 by omega,
      pow_succ, pow_succ]; ring
  have hlast : (-1 : R) ^ (k + 1 - k) * F.shiftedParam ^ (k + 1 - 1 - k) * F.constCoeff k =
      -F.constCoeff k := by
    rw [show k + 1 - k = 1 by omega, show k + 1 - 1 - k = 0 by omega, pow_one, pow_zero]; ring
  rw [hlead, hsum, hlast]; ring

/-- Degree-$n$ top-row Fuchsian eliminant
$E_n(F) \coloneqq (-1)^{n - 2} v^{n - 1} c_2 + \sum_{k = 2}^n (-1)^{n - k} v^{n - k} \delta_k$. -/
def fuchsianEliminant (F : FuchsianExpansion R) : R :=
  (-1 : R) ^ (F.order - 2) * F.shiftedParam ^ (F.order - 1) * F.polarResidue 2 +
    ∑ k ∈ Finset.Icc 2 F.order,
      (-1 : R) ^ (F.order - k) * F.shiftedParam ^ (F.order - k) * F.constCoeff k

/-- Definitional expansion of the top-row Fuchsian eliminant `fuchsianEliminant`. -/
lemma fuchsianEliminant_def (F : FuchsianExpansion R) :
    F.fuchsianEliminant =
      (-1 : R) ^ (F.order - 2) * F.shiftedParam ^ (F.order - 1) * F.polarResidue 2 +
        ∑ k ∈ Finset.Icc 2 F.order,
          (-1 : R) ^ (F.order - k) * F.shiftedParam ^ (F.order - k) * F.constCoeff k := by rfl

/-- Top-step elimination identity $v C_n(F) + \delta_n = E_n(F)$ for order $n \ge 2$. -/
theorem shiftedParam_mul_closedFormResidue_add_constCoeff (F : FuchsianExpansion R) :
    F.shiftedParam * F.closedFormResidue F.order + F.constCoeff F.order =
      F.fuchsianEliminant := by
  have hn := F.two_le_order
  rw [closedFormResidue_def, fuchsianEliminant_def]
  have hlead : F.shiftedParam *
      ((-1 : R) ^ (F.order - 2) * F.shiftedParam ^ (F.order - 2) * F.polarResidue 2) =
      (-1 : R) ^ (F.order - 2) * F.shiftedParam ^ (F.order - 1) * F.polarResidue 2 := by
    rw [show F.order - 1 = (F.order - 2) + 1 by omega, pow_succ]; ring
  have hsum : F.shiftedParam * (∑ j ∈ Finset.Ico 2 F.order,
        (-1 : R) ^ (F.order - j) * F.shiftedParam ^ (F.order - 1 - j) * F.constCoeff j) =
      ∑ j ∈ Finset.Ico 2 F.order,
        (-1 : R) ^ (F.order - j) * F.shiftedParam ^ (F.order - j) * F.constCoeff j := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    rw [show F.order - j = (F.order - 1 - j) + 1 by omega, pow_succ]; ring
  rw [(Finset.insert_right_Ico F.two_le_order).symm, Finset.sum_insert (by simp)]
  simp only [Nat.sub_self, pow_zero, one_mul]; rw [mul_add, hlead, hsum]; ring

/-- At order $n = 2$, the top-row Fuchsian eliminant simplifies to $v c_2 + \delta_2$. -/
theorem fuchsianEliminant_of_order_eq_two {F : FuchsianExpansion R} (h2 : F.order = 2) :
    F.fuchsianEliminant = F.shiftedParam * F.polarResidue 2 + F.constCoeff 2 := by
  rw [← F.shiftedParam_mul_closedFormResidue_add_constCoeff, h2, F.closedFormResidue_two]

private lemma polarResidue_eq_closedFormResidue_of_step {F : FuchsianExpansion R}
    (hrec : ∀ k, 2 ≤ k → k < F.order →
      F.shiftedParam * F.polarResidue k + F.constCoeff k + F.polarResidue (k + 1) = 0)
    (k : ℕ) (hk2 : 2 ≤ k) (hkn : k ≤ F.order) :
    F.polarResidue k = F.closedFormResidue k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := Nat.exists_eq_add_of_le' hk2
  induction m with
  | zero => exact (F.closedFormResidue_two).symm
  | succ m ih =>
    have hm_lt : m + 2 < F.order := by omega
    have hstep := hrec (m + 2) (by omega) hm_lt
    have hck_succ : F.polarResidue (m + 2 + 1) =
        -F.shiftedParam * F.polarResidue (m + 2) - F.constCoeff (m + 2) := by
      calc F.polarResidue (m + 2 + 1) =
          (F.shiftedParam * F.polarResidue (m + 2) + F.constCoeff (m + 2) +
            F.polarResidue (m + 2 + 1)) -
            F.shiftedParam * F.polarResidue (m + 2) - F.constCoeff (m + 2) := by ring
        _ = -F.shiftedParam * F.polarResidue (m + 2) - F.constCoeff (m + 2) := by rw [hstep]; ring
    rw [show m + 1 + 2 = m + 2 + 1 by omega, hck_succ, ih (by omega) (Nat.le_of_lt hm_lt),
      ← F.closedFormResidue_succ (by omega : 2 ≤ m + 2)]

/-- Sharp closed-form characterization: $F$ satisfies the Duistermaat–Müller recursion if
and only if $c_k = C_k(F)$ for all $2 \le k \le n$ and $E_n(F) = 0$. -/
@[grind =]
theorem satisfiesDuistermaatMuller_iff (F : FuchsianExpansion R) :
    F.SatisfiesDuistermaatMuller ↔
      (∀ k, 2 ≤ k → k ≤ F.order → F.polarResidue k = F.closedFormResidue k) ∧
        F.fuchsianEliminant = 0 := by
  have hn := F.two_le_order
  refine ⟨fun ⟨hrec, _⟩ ↦ ?_,
    fun ⟨hclosed, helim⟩ ↦ ⟨fun k hk2 hkn ↦ ?_, ?_⟩⟩
  · have hclosed := polarResidue_eq_closedFormResidue_of_step hrec
    refine ⟨hclosed, ?_⟩
    rwa [← F.shiftedParam_mul_closedFormResidue_add_constCoeff, ← hclosed F.order hn le_rfl]
  · rw [hclosed k hk2 (Nat.le_of_lt hkn), hclosed (k + 1) (by omega) hkn,
      F.closedFormResidue_succ hk2]; ring
  · rw [hclosed F.order hn le_rfl, F.shiftedParam_mul_closedFormResidue_add_constCoeff, helim]

/-- Extraction of the closed-form residue identity $c_k = C_k(F)$ ($2 \le k \le n$) from
`SatisfiesDuistermaatMuller`. -/
lemma SatisfiesDuistermaatMuller.polarResidue_eq_closedFormResidue {F : FuchsianExpansion R}
    (hF : F.SatisfiesDuistermaatMuller) {k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ F.order) :
    F.polarResidue k = F.closedFormResidue k :=
  ((F.satisfiesDuistermaatMuller_iff).mp hF).1 k hk2 hkn

/-- Vanishing of the top-row eliminant $E_n(F) = 0$ from `SatisfiesDuistermaatMuller`. -/
lemma SatisfiesDuistermaatMuller.fuchsianEliminant_eq_zero {F : FuchsianExpansion R}
    (hF : F.SatisfiesDuistermaatMuller) : F.fuchsianEliminant = 0 :=
  ((F.satisfiesDuistermaatMuller_iff).mp hF).2

/-- Combined closed-form criterion: $F$ is a simple apparent Fuchsian expansion if and only if
$c_1 = -1$, $c_k = C_k(F)$ for all $2 \le k \le n$, and $E_n(F) = 0$. -/
theorem isSimpleApparentFuchsian_iff_closedForm (F : FuchsianExpansion R) :
    F.IsSimpleApparentFuchsian ↔
      F.polarResidue 1 = -1 ∧
        (∀ k, 2 ≤ k → k ≤ F.order → F.polarResidue k = F.closedFormResidue k) ∧
        F.fuchsianEliminant = 0 := by
  rw [F.isSimpleApparentFuchsian_iff, F.satisfiesDuistermaatMuller_iff]

end CommRing

/-! ### Non-vacuity and separation witnesses -/

section Witnesses

private def orderThreeApparentWitness (R : Type*) [Ring R] : FuchsianExpansion R where
  order := 3
  two_le_order := by decide
  polarResidue k := if k = 1 then -1 else if k = 2 then 1 else -1
  constCoeff k := if k = 3 then 1 else 0

private def orderTwoNonApparentWitness (R : Type*) [Ring R] : FuchsianExpansion R where
  order := 2
  two_le_order := le_rfl
  polarResidue k := if k = 1 then -1 else 0
  constCoeff k := if k = 2 then 1 else 0

-- At order `2`, `orderTwoNonApparentWitness R` has eliminant `E_2 = 1` over any commutative ring.
example (R : Type*) [CommRing R] :
    (orderTwoNonApparentWitness R).fuchsianEliminant = 1 := by
  rw [fuchsianEliminant_of_order_eq_two rfl, shiftedParam_eq]
  simp only [orderTwoNonApparentWitness, OfNat.ofNat_ne_one, ↓reduceIte, zero_add,
    OfNat.one_ne_ofNat, zero_mul]

-- Over any nontrivial commutative ring `R`, `orderThreeApparentWitness R` is a simple apparent
-- Fuchsian expansion of order `3` with `c_2 = 1 ≠ 0` and vanishing eliminant `E_3 = 0`.
example (R : Type*) [CommRing R] [Nontrivial R] :
    ∃ F : FuchsianExpansion R,
      F.order = 3 ∧
      F.IsSimpleApparentFuchsian ∧
      F.polarResidue 2 = 1 ∧
      F.polarResidue 2 ≠ 0 ∧
      F.fuchsianEliminant = 0 := by
  refine ⟨orderThreeApparentWitness R, rfl, ?_⟩
  have hdm : (orderThreeApparentWitness R).SatisfiesDuistermaatMuller := by
    refine ⟨fun k hk2 hkn ↦ ?_, ?_⟩
    · have hk : k = 2 := by change k < 3 at hkn; omega
      subst hk
      rw [shiftedParam_eq]
      simp only [orderThreeApparentWitness, OfNat.ofNat_ne_one, ↓reduceIte, OfNat.one_ne_ofNat,
        Nat.reduceEqDiff, add_zero, mul_one, add_neg_cancel]
    · rw [shiftedParam_eq]
      simp only [orderThreeApparentWitness, OfNat.ofNat_ne_one, ↓reduceIte, OfNat.one_ne_ofNat,
        Nat.reduceEqDiff, add_zero, mul_neg, mul_one, neg_add_cancel]
  exact ⟨(isSimpleApparentFuchsian_iff _).mpr ⟨by simp [orderThreeApparentWitness], hdm⟩,
    by simp [orderThreeApparentWitness], by simp [orderThreeApparentWitness],
    hdm.fuchsianEliminant_eq_zero⟩

-- Over any nontrivial commutative ring `R`, `orderTwoNonApparentWitness R` has eliminant
-- `E_2 = 1 ≠ 0` and fails to be a simple apparent Fuchsian expansion.
example (R : Type*) [CommRing R] [Nontrivial R] :
    ∃ F : FuchsianExpansion R,
      F.order = 2 ∧
      F.fuchsianEliminant = 1 ∧
      F.fuchsianEliminant ≠ 0 ∧
      ¬ F.IsSimpleApparentFuchsian := by
  have helim : (orderTwoNonApparentWitness R).fuchsianEliminant = 1 := by
    rw [fuchsianEliminant_of_order_eq_two rfl, shiftedParam_eq]
    simp only [orderTwoNonApparentWitness, OfNat.ofNat_ne_one, ↓reduceIte, zero_add,
      OfNat.one_ne_ofNat, zero_mul]
  refine ⟨orderTwoNonApparentWitness R, rfl, helim, helim ▸ one_ne_zero, fun h ↦ ?_⟩
  have h0 := ((satisfiesDuistermaatMuller_iff _).mp
    ((isSimpleApparentFuchsian_iff _).mp h).2).2
  exact one_ne_zero (helim.symm.trans h0)

end Witnesses

end FuchsianExpansion

end FuchsianApparentSingularities

end PaperLib.AlgebraicGeometry

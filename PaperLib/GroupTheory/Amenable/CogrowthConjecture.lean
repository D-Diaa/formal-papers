/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
public import Mathlib.Basic.Complex.Basic
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.GroupTheory.Amenable.Foelner

import PaperLib.GroupTheory.Amenable.Coamenable
import TauCeti.GroupTheory.Amenable.Int

/-!
# Cogrowth Series, Rationality Conjectures, and the Cogrowth Equality Conjecture

This module defines the univariate and multivariate cogrowth series and directional cogrowth
indicatrices for subgroups of free groups, together with the open cogrowth rationality conjectures
of Darbinyan–Grigorchuk–Shaikh (2021) and Grigorchuk–Quint–Shaikh (2023) and the multivariate
cogrowth amenability conjecture of Grigorchuk–Quint–Shaikh (2023). All definitions and results are
established unconditionally under standard Lean axioms.

## Main definitions

* `FreeGroup.symmGenFreq`: symmetrized generator-occurrence frequency vector of a reduced word in
  `FreeGroup α`, with `FreeGroup.symmGenFreq_def`, `FreeGroup.symmGenFreq_apply`,
  `FreeGroup.symmGenFreq_one`, `FreeGroup.symmGenFreq_inv`, `FreeGroup.symmGenFreq_eq_zero_iff`,
  and `FreeGroup.sum_symmGenFreq_eq_length`.
* `Subgroup.cogrowthCount`, `Subgroup.cogrowthModCount`: univariate and symmetrized multivariate
  cogrowth counting functions of a subgroup `H ≤ FreeGroup α`.
* `Subgroup.cogrowthPowerSeries`, `Subgroup.multivarCogrowthSeries`: formal univariate and
  multivariate cogrowth power series over `ℂ`.
* `Subgroup.CogrowthSeriesRational`, `Subgroup.MultivariateCogrowthSeriesRational`: rationality
  predicates for `H.cogrowthPowerSeries` and `H.multivarCogrowthSeries`.
* `Subgroup.CogrowthRationalityConjecture`, `Subgroup.MultivariateCogrowthRationalityConjecture`:
  open conjectures characterizing finite generation of `H ≤ FreeGroup (Fin m)` via rationality of
  the univariate and multivariate cogrowth series.
* `Subgroup.cogrowthGrowthIndicatrice`: Quint's directional cone growth indicatrice of
  `H ≤ FreeGroup α` on the discrete measure weighted by `H.cogrowthModCount`.
* `Subgroup.CogrowthEqualityConjecture`: open conjecture asserting that for `2 ≤ m` and a normal
  subgroup `N ⊴ FreeGroup (Fin m)`, `FreeGroup (Fin m) ⧸ N` admits Følner sets if and only if
  `N.cogrowthGrowthIndicatrice` matches
  `(⊤ : Subgroup (FreeGroup (Fin m))).cogrowthGrowthIndicatrice` everywhere.

## Main results

* `Subgroup.cogrowthSeriesRational_bot`, `Subgroup.multivariateCogrowthSeriesRational_bot`:
  rationality of the univariate and multivariate cogrowth series of the trivial subgroup `⊥`.
* `Subgroup.hasFoelnerSets_quotient_top`, `Subgroup.cogrowthGrowthIndicatrice_top_self`:
  the `N = ⊤` boundary case of `Subgroup.CogrowthEqualityConjecture`.
* `Subgroup.cogrowthGrowthIndicatrice_bot_of_ne_zero`,
  `Subgroup.not_hasFoelnerSets_quotient_bot_of_two_le`,
  `Subgroup.one_le_cogrowthModCount_top_const`,
  `Subgroup.zero_le_cogrowthGrowthIndicatrice_top_const`,
  `Subgroup.cogrowthGrowthIndicatrice_bot_iff_top_of_two_le`: unconditional `N = ⊥` verification
  of `Subgroup.CogrowthEqualityConjecture` for every rank `m ≥ 2`.
* `Subgroup.cogrowthGrowthIndicatrice_top_one`,
  `Subgroup.not_eq_cogrowthGrowthIndicatrice_bot_top_one`: rank-one (`m = 1`) sharpness witness
  showing that the rank hypothesis `2 ≤ m` in `Subgroup.CogrowthEqualityConjecture` cannot be
  dropped.

## References

* J. M. Cohen, *Cogrowth and amenability of discrete groups*, J. Funct. Anal. (1982),
  doi:10.1016/0022-1236(82)90090-8.
* A. Darbinyan, R. Grigorchuk, and A. Shaikh, *Finitely generated subgroups of free groups as formal
  languages and their cogrowth*, J. Groups Complex. Cryptol. **13** (2021), no. 2,
  doi:10.46298/jgcc.2021.13.2.7617.
* R. Grigorchuk, J.-F. Quint, and A. Shaikh (2023).
* J.-F. Quint, *Divergence exponentielle des sous-groupes discrets en rang supérieur*,
  Comment. Math. Helv. (2002), doi:10.1007/s00014-002-8352-0.
* W. Woess, *Random Walks on Infinite Graphs and Groups*, Cambridge Tracts in Mathematics **138**,
  Cambridge University Press (2000), doi:10.1017/cbo9780511470967.
-/

public section

open Filter MeasureTheory Topology
open scoped ENNReal BigOperators

/-! ### 1. Symmetrized Generator-Occurrence Frequencies in Free Groups -/

namespace FreeGroup

section SymmGenFreq

variable {α : Type*} [DecidableEq α]

/-- Symmetrized generator-occurrence frequency vector of an element `g : FreeGroup α`, counting
the total number of occurrences of each generator `a : α` and its inverse `a⁻¹` in the freely
reduced word `g.toWord`. -/
def symmGenFreq (g : FreeGroup α) : α → ℕ :=
  fun a ↦ g.toWord.count (a, true) + g.toWord.count (a, false)

/-- Definitional unfolding of `FreeGroup.symmGenFreq`. -/
theorem symmGenFreq_def (g : FreeGroup α) :
    symmGenFreq g = fun a ↦ g.toWord.count (a, true) + g.toWord.count (a, false) := by
  rfl

/-- Coordinatewise evaluation of `FreeGroup.symmGenFreq`. -/
@[simp, grind =] theorem symmGenFreq_apply (g : FreeGroup α) (a : α) :
    symmGenFreq g a = g.toWord.count (a, true) + g.toWord.count (a, false) := by
  rfl

/-- The identity element has zero symmetrized generator frequency vector. -/
@[simp] theorem symmGenFreq_one : symmGenFreq (1 : FreeGroup α) = 0 := by
  ext a
  simp

private lemma count_invRev (w : List (α × Bool)) (a : α) (b : Bool) :
    (invRev w).count (a, b) = w.count (a, !b) := by
  simp only [invRev, List.count_reverse]
  induction w with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨x, c⟩
    simp [List.count_cons, ih, Bool.not_eq_eq_eq_not]

/-- Inversion preserves the symmetrized generator frequency vector. -/
@[simp] theorem symmGenFreq_inv (g : FreeGroup α) : symmGenFreq g⁻¹ = symmGenFreq g := by
  ext a
  rw [symmGenFreq_apply, symmGenFreq_apply, toWord_inv, count_invRev, count_invRev]
  simp [add_comm]

/-- A free group element has zero symmetrized generator frequency vector if and only if it is the
identity. -/
@[simp] theorem symmGenFreq_eq_zero_iff {g : FreeGroup α} : symmGenFreq g = 0 ↔ g = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ symmGenFreq_one⟩
  rcases hw : g.toWord with _ | ⟨⟨a, b⟩, tl⟩
  · exact toWord_eq_nil_iff.mp hw
  · have ha : symmGenFreq g a = 0 := congrFun h a
    rw [symmGenFreq_apply, hw] at ha
    cases b <;> simp at ha

private lemma sum_count_bool_eq_length [Fintype α] (w : List (α × Bool)) :
    ∑ a : α, (w.count (a, true) + w.count (a, false)) = w.length := by
  induction w with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨x, b⟩
    have hstep : ∀ a : α,
        ((x, b) :: tl).count (a, true) + ((x, b) :: tl).count (a, false) =
          (tl.count (a, true) + tl.count (a, false)) + if a = x then 1 else 0 := fun a ↦ by
      cases b <;> by_cases hax : a = x
      · simp [hax]; omega
      · simp [hax, Ne.symm hax]
      · simp [hax]; omega
      · simp [hax, Ne.symm hax]
    simp_rw [hstep]
    rw [Finset.sum_add_distrib, ih]
    simp [Finset.sum_ite_eq' Finset.univ x (fun _ ↦ (1 : ℕ))]

/-- Over a finite generating set, the sum of all coordinates of `FreeGroup.symmGenFreq g` equals
the reduced word length `g.toWord.length`. -/
theorem sum_symmGenFreq_eq_length [Fintype α] (g : FreeGroup α) :
    ∑ a : α, symmGenFreq g a = g.toWord.length :=
  sum_count_bool_eq_length g.toWord

end SymmGenFreq

end FreeGroup

/-! ### 2. Subgroup Cogrowth Counts, Series, and Rationality Conjectures -/

namespace Subgroup

section CogrowthSeries

variable {α : Type*} [DecidableEq α]

/-- Univariate cogrowth count `|H_n|` of a subgroup `H ≤ FreeGroup α`, giving the number of
elements `g ∈ H` whose freely reduced word has length `n`. -/
noncomputable def cogrowthCount (H : Subgroup (FreeGroup α)) (n : ℕ) : ℕ :=
  Nat.card {g : FreeGroup α | g ∈ H ∧ g.toWord.length = n}

/-- Definitional unfolding of `Subgroup.cogrowthCount`. -/
theorem cogrowthCount_def (H : Subgroup (FreeGroup α)) (n : ℕ) :
    H.cogrowthCount n = Nat.card {g : FreeGroup α | g ∈ H ∧ g.toWord.length = n} := by
  rfl

/-- Every subgroup has `cogrowthCount H 0 = 1`, witnessed by the identity element `1 ∈ H`. -/
@[simp] theorem cogrowthCount_zero (H : Subgroup (FreeGroup α)) : H.cogrowthCount 0 = 1 := by
  have hset : {g : FreeGroup α | g ∈ H ∧ g.toWord.length = 0} = {1} := by
    ext g
    simp only [Set.mem_ofPred_eq, List.length_eq_zero_iff, Set.mem_singleton_iff]
    refine ⟨fun h ↦ FreeGroup.toWord_eq_nil_iff.mp h.2, fun h ↦ ?_⟩
    subst h
    exact ⟨H.one_mem, by simp⟩
  rw [cogrowthCount_def, hset]
  simp

/-- Cogrowth counts of the trivial subgroup `⊥ ≤ FreeGroup α`. -/
theorem cogrowthCount_bot (n : ℕ) :
    (⊥ : Subgroup (FreeGroup α)).cogrowthCount n = if n = 0 then 1 else 0 := by
  split_ifs with hn
  · subst hn; exact cogrowthCount_zero _
  · have hset : {g : FreeGroup α | g ∈ (⊥ : Subgroup (FreeGroup α)) ∧ g.toWord.length = n} =
        ∅ := by
      ext g
      simp only [Set.mem_ofPred_eq, mem_bot, Set.mem_empty_iff_false, iff_false, not_and]
      rintro rfl
      simpa using Ne.symm hn
    rw [cogrowthCount_def, hset]
    simp

/-- Every positive-length cogrowth count of the trivial subgroup `⊥` is zero. -/
@[simp] theorem cogrowthCount_bot_succ (n : ℕ) :
    (⊥ : Subgroup (FreeGroup α)).cogrowthCount (n + 1) = 0 := by
  simpa using cogrowthCount_bot (α := α) (n + 1)

/-- Symmetrized multivariate cogrowth count of a subgroup `H ≤ FreeGroup α`, counting elements
`g ∈ H` with `FreeGroup.symmGenFreq g = k`. -/
noncomputable def cogrowthModCount (H : Subgroup (FreeGroup α)) (k : α → ℕ) : ℕ :=
  Nat.card {g : FreeGroup α | g ∈ H ∧ FreeGroup.symmGenFreq g = k}

/-- Definitional unfolding of `Subgroup.cogrowthModCount`. -/
theorem cogrowthModCount_def (H : Subgroup (FreeGroup α)) (k : α → ℕ) :
    H.cogrowthModCount k = Nat.card {g : FreeGroup α | g ∈ H ∧ FreeGroup.symmGenFreq g = k} := by
  rfl

/-- Every subgroup has `cogrowthModCount H 0 = 1`, witnessed by `1 ∈ H`. -/
@[simp] theorem cogrowthModCount_zero (H : Subgroup (FreeGroup α)) :
    H.cogrowthModCount 0 = 1 := by
  have hset : {g : FreeGroup α | g ∈ H ∧ FreeGroup.symmGenFreq g = 0} = {1} := by
    ext g
    simp only [Set.mem_ofPred_eq, FreeGroup.symmGenFreq_eq_zero_iff, Set.mem_singleton_iff]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ H.one_mem, h⟩⟩
  rw [cogrowthModCount_def, hset]
  simp

/-- Every nonzero-multi-index cogrowth count of the trivial subgroup `⊥` vanishes. -/
theorem cogrowthModCount_bot_of_ne_zero {k : α → ℕ} (hk : k ≠ 0) :
    (⊥ : Subgroup (FreeGroup α)).cogrowthModCount k = 0 := by
  have hset : {g : FreeGroup α | g ∈ (⊥ : Subgroup (FreeGroup α)) ∧
      FreeGroup.symmGenFreq g = k} = ∅ := by
    ext g
    simp only [Set.mem_ofPred_eq, mem_bot, Set.mem_empty_iff_false, iff_false, not_and]
    rintro rfl
    simpa [eq_comm] using hk
  rw [cogrowthModCount_def, hset]
  simp

/-- Formal univariate cogrowth power series `∑' n, cogrowthCount H n * X^n` of a subgroup
`H ≤ FreeGroup α`. -/
noncomputable def cogrowthPowerSeries (H : Subgroup (FreeGroup α)) : PowerSeries ℂ :=
  PowerSeries.mk fun n ↦ (H.cogrowthCount n : ℂ)

/-- Definitional unfolding of `Subgroup.cogrowthPowerSeries`. -/
theorem cogrowthPowerSeries_def (H : Subgroup (FreeGroup α)) :
    H.cogrowthPowerSeries = PowerSeries.mk fun n ↦ (H.cogrowthCount n : ℂ) := by
  rfl

/-- Coefficient extraction for `Subgroup.cogrowthPowerSeries`. -/
@[simp, grind =] theorem coeff_cogrowthPowerSeries (H : Subgroup (FreeGroup α)) (n : ℕ) :
    PowerSeries.coeff n H.cogrowthPowerSeries = (H.cogrowthCount n : ℂ) := by
  rw [cogrowthPowerSeries_def, PowerSeries.coeff_mk]

/-- The univariate cogrowth series of the trivial subgroup `⊥` equals `1`. -/
@[simp] theorem cogrowthPowerSeries_bot :
    (⊥ : Subgroup (FreeGroup α)).cogrowthPowerSeries = 1 := by
  ext n
  rcases n with _ | n <;> simp

/-- Formal symmetrized multivariate cogrowth power series of a subgroup `H ≤ FreeGroup α`. -/
noncomputable def multivarCogrowthSeries (H : Subgroup (FreeGroup α)) : MvPowerSeries α ℂ :=
  fun s ↦ (H.cogrowthModCount (fun a ↦ s a) : ℂ)

/-- Definitional unfolding of `Subgroup.multivarCogrowthSeries`. -/
theorem multivarCogrowthSeries_def (H : Subgroup (FreeGroup α)) :
    H.multivarCogrowthSeries = fun s ↦ (H.cogrowthModCount (fun a ↦ s a) : ℂ) := by
  rfl

/-- Coefficient extraction for `Subgroup.multivarCogrowthSeries`. -/
@[simp, grind =] theorem coeff_multivarCogrowthSeries
    (H : Subgroup (FreeGroup α)) (s : α →₀ ℕ) :
    MvPowerSeries.coeff s H.multivarCogrowthSeries = (H.cogrowthModCount (fun a ↦ s a) : ℂ) := by
  rfl

/-- The multivariate cogrowth series of the trivial subgroup `⊥` equals `1`. -/
@[simp] theorem multivarCogrowthSeries_bot :
    (⊥ : Subgroup (FreeGroup α)).multivarCogrowthSeries = 1 := by
  ext s
  rw [coeff_multivarCogrowthSeries, MvPowerSeries.coeff_one]
  by_cases hs : s = 0
  · subst hs
    rw [show (fun a : α ↦ (0 : α →₀ ℕ) a) = 0 from rfl, cogrowthModCount_zero]
    simp
  · have hfn : (fun a ↦ s a) ≠ 0 := fun h ↦ hs (Finsupp.ext (congrFun h))
    simp [hs, cogrowthModCount_bot_of_ne_zero hfn]

/-- Rationality predicate for the univariate cogrowth series of a subgroup `H ≤ FreeGroup α`:
there exist complex polynomials `P, Q` with `Q.coeff 0 ≠ 0` such that
`(Q : PowerSeries ℂ) * H.cogrowthPowerSeries = (P : PowerSeries ℂ)`. -/
def CogrowthSeriesRational (H : Subgroup (FreeGroup α)) : Prop :=
  ∃ P Q : Polynomial ℂ, Q.coeff 0 ≠ 0 ∧
    (Q : PowerSeries ℂ) * H.cogrowthPowerSeries = (P : PowerSeries ℂ)

/-- Definitional unfolding of `Subgroup.CogrowthSeriesRational`. -/
theorem cogrowthSeriesRational_def (H : Subgroup (FreeGroup α)) :
    H.CogrowthSeriesRational =
      (∃ P Q : Polynomial ℂ, Q.coeff 0 ≠ 0 ∧
        (Q : PowerSeries ℂ) * H.cogrowthPowerSeries = (P : PowerSeries ℂ)) := by
  rfl

/-- Equivalence characterization of `Subgroup.CogrowthSeriesRational`. -/
@[simp, grind =] theorem cogrowthSeriesRational_iff (H : Subgroup (FreeGroup α)) :
    H.CogrowthSeriesRational ↔
      ∃ P Q : Polynomial ℂ, Q.coeff 0 ≠ 0 ∧
        (Q : PowerSeries ℂ) * H.cogrowthPowerSeries = (P : PowerSeries ℂ) := by
  exact Iff.rfl

/-- Unmarked base case: the trivial subgroup `⊥ ≤ FreeGroup α` has a rational univariate cogrowth
series (with `P = 1` and `Q = 1`). -/
theorem cogrowthSeriesRational_bot : (⊥ : Subgroup (FreeGroup α)).CogrowthSeriesRational :=
  ⟨1, 1, by simp, by simp⟩

/-- Rationality predicate for the multivariate cogrowth series of a subgroup `H ≤ FreeGroup α`:
there exist multivariate complex polynomials `P, Q` with `MvPolynomial.constantCoeff Q ≠ 0` such
that `Q.toMvPowerSeries * H.multivarCogrowthSeries = P.toMvPowerSeries`. -/
def MultivariateCogrowthSeriesRational (H : Subgroup (FreeGroup α)) : Prop :=
  ∃ P Q : MvPolynomial α ℂ, MvPolynomial.constantCoeff Q ≠ 0 ∧
    Q.toMvPowerSeries * H.multivarCogrowthSeries = P.toMvPowerSeries

/-- Definitional unfolding of `Subgroup.MultivariateCogrowthSeriesRational`. -/
theorem multivariateCogrowthSeriesRational_def (H : Subgroup (FreeGroup α)) :
    H.MultivariateCogrowthSeriesRational =
      (∃ P Q : MvPolynomial α ℂ, MvPolynomial.constantCoeff Q ≠ 0 ∧
        Q.toMvPowerSeries * H.multivarCogrowthSeries = P.toMvPowerSeries) := by
  rfl

/-- Equivalence characterization of `Subgroup.MultivariateCogrowthSeriesRational`. -/
@[simp, grind =] theorem multivariateCogrowthSeriesRational_iff
    (H : Subgroup (FreeGroup α)) :
    H.MultivariateCogrowthSeriesRational ↔
      ∃ P Q : MvPolynomial α ℂ, MvPolynomial.constantCoeff Q ≠ 0 ∧
        Q.toMvPowerSeries * H.multivarCogrowthSeries = P.toMvPowerSeries := by
  exact Iff.rfl

/-- Unmarked base case: the trivial subgroup `⊥ ≤ FreeGroup α` has a rational multivariate
cogrowth series (with `P = 1` and `Q = 1`). -/
theorem multivariateCogrowthSeriesRational_bot :
    (⊥ : Subgroup (FreeGroup α)).MultivariateCogrowthSeriesRational :=
  ⟨1, 1, by simp, by simp⟩

/-- The **Darbinyan–Grigorchuk–Shaikh Cogrowth Rationality Conjecture** (2021): for every rank
`m : ℕ` and every subgroup `H ≤ FreeGroup (Fin m)`, the univariate cogrowth series
`H.cogrowthPowerSeries` is rational if and only if `H` is finitely generated. -/
def CogrowthRationalityConjecture : Prop :=
  ∀ (m : ℕ) (H : Subgroup (FreeGroup (Fin m))), H.CogrowthSeriesRational ↔ H.FG

/-- Definitional unfolding of `Subgroup.CogrowthRationalityConjecture`. -/
theorem cogrowthRationalityConjecture_def :
    CogrowthRationalityConjecture =
      (∀ (m : ℕ) (H : Subgroup (FreeGroup (Fin m))), H.CogrowthSeriesRational ↔ H.FG) := by
  rfl

/-- Equivalence characterization of `Subgroup.CogrowthRationalityConjecture`. -/
theorem cogrowthRationalityConjecture_iff :
    CogrowthRationalityConjecture ↔
      ∀ (m : ℕ) (H : Subgroup (FreeGroup (Fin m))), H.CogrowthSeriesRational ↔ H.FG := by
  exact Iff.rfl

/-- The **Multivariate Cogrowth Rationality Conjecture** (Darbinyan–Grigorchuk–Shaikh, 2021;
Grigorchuk–Quint–Shaikh, 2023): for every rank `m : ℕ` and every subgroup
`H ≤ FreeGroup (Fin m)`, the multivariate cogrowth series `H.multivarCogrowthSeries` is rational
if and only if `H` is finitely generated. -/
def MultivariateCogrowthRationalityConjecture : Prop :=
  ∀ (m : ℕ) (H : Subgroup (FreeGroup (Fin m))), H.MultivariateCogrowthSeriesRational ↔ H.FG

/-- Definitional unfolding of `Subgroup.MultivariateCogrowthRationalityConjecture`. -/
theorem multivariateCogrowthRationalityConjecture_def :
    MultivariateCogrowthRationalityConjecture =
      (∀ (m : ℕ) (H : Subgroup (FreeGroup (Fin m))),
        H.MultivariateCogrowthSeriesRational ↔ H.FG) := by
  rfl

/-- Equivalence characterization of `Subgroup.MultivariateCogrowthRationalityConjecture`. -/
theorem multivariateCogrowthRationalityConjecture_iff :
    MultivariateCogrowthRationalityConjecture ↔
      ∀ (m : ℕ) (H : Subgroup (FreeGroup (Fin m))),
        H.MultivariateCogrowthSeriesRational ↔ H.FG := by
  exact Iff.rfl

end CogrowthSeries

/-! ### 3. Multivariate Cogrowth Indicatrice and Equality Conjecture -/

section CogrowthIndicatrice

variable {α : Type*}

/-- Quint's directional multivariate cogrowth indicatrice `ψ_H(r)` of a subgroup
`H ≤ FreeGroup α`, computed as the infimum over open positive cones `C` containing `r` of the
`ℓ¹`-annular exponential cone growth rate of the discrete measure weighted by
`H.cogrowthModCount`. -/
noncomputable def cogrowthGrowthIndicatrice [Fintype α] [DecidableEq α]
    (H : Subgroup (FreeGroup α)) (r : α → ℝ) : EReal := by
  classical
  let ν : Measure (α → ℝ) :=
    Measure.sum fun k : α → ℕ ↦
      ENNReal.ofReal (H.cogrowthModCount k : ℝ) • Measure.dirac (fun i ↦ (k i : ℝ))
  exact if r = 0 then 0
    else ((∑ i : α, |r i| : ℝ) : EReal) *
      sInf {Filter.limsup
        (fun R : ℝ ↦ ((R⁻¹ : ℝ) : EReal) *
          ENNReal.log (ν {x ∈ C | R ≤ ∑ i : α, |x i| ∧ ∑ i : α, |x i| ≤ R + 1}))
        Filter.atTop |
        (C : Set (α → ℝ)) (_ : IsOpen C ∧ ∀ x ∈ C, ∀ t : ℝ, 0 < t → t • x ∈ C) (_ : r ∈ C)}

/-- At the origin `0`, `cogrowthGrowthIndicatrice` evaluates to `0`. -/
@[simp] theorem cogrowthGrowthIndicatrice_zero [Fintype α] [DecidableEq α]
    (H : Subgroup (FreeGroup α)) : H.cogrowthGrowthIndicatrice 0 = 0 := by
  classical
  simp [cogrowthGrowthIndicatrice]

/-- Explicit cone-infimum expression for `H.cogrowthGrowthIndicatrice r` away from `0`. -/
theorem cogrowthGrowthIndicatrice_of_ne_zero [Fintype α] [DecidableEq α]
    (H : Subgroup (FreeGroup α)) {r : α → ℝ} (hr : r ≠ 0) :
    H.cogrowthGrowthIndicatrice r =
      ((∑ i : α, |r i| : ℝ) : EReal) *
        sInf {Filter.limsup
          (fun R : ℝ ↦ ((R⁻¹ : ℝ) : EReal) *
            ENNReal.log
              ((Measure.sum fun k : α → ℕ ↦
                ENNReal.ofReal (H.cogrowthModCount k : ℝ) •
                  Measure.dirac (fun i ↦ (k i : ℝ)))
                {x ∈ C | R ≤ ∑ i : α, |x i| ∧ ∑ i : α, |x i| ≤ R + 1}))
          Filter.atTop |
          (C : Set (α → ℝ)) (_ : IsOpen C ∧ ∀ x ∈ C, ∀ t : ℝ, 0 < t → t • x ∈ C)
          (_ : r ∈ C)} := by
  classical
  simp [cogrowthGrowthIndicatrice, hr]

/-- The **Multivariate Cogrowth Equality Conjecture** (Grigorchuk–Quint–Shaikh, 2023): for every
rank `m ≥ 2` and every normal subgroup `N ⊴ FreeGroup (Fin m)`, the quotient group
`FreeGroup (Fin m) ⧸ N` is amenable (admits Følner sets) if and only if
`N.cogrowthGrowthIndicatrice r = (⊤ : Subgroup (FreeGroup (Fin m))).cogrowthGrowthIndicatrice r`
for all `r : Fin m → ℝ`. The hypothesis `2 ≤ m` is sharp because at `m = 1` and `N = ⊥`,
`FreeGroup (Fin 1) ⧸ ⊥ ≃* Multiplicative ℤ` admits Følner sets while
`(⊥ : Subgroup (FreeGroup (Fin 1))).cogrowthGrowthIndicatrice ![1] = ⊥ ≠ 0`. -/
def CogrowthEqualityConjecture : Prop :=
  ∀ (m : ℕ), 2 ≤ m → ∀ (N : Subgroup (FreeGroup (Fin m))) [N.Normal],
    TauCeti.HasFoelnerSets (FreeGroup (Fin m) ⧸ N) ↔
      ∀ r : Fin m → ℝ,
        N.cogrowthGrowthIndicatrice r =
          (⊤ : Subgroup (FreeGroup (Fin m))).cogrowthGrowthIndicatrice r

/-- Definitional unfolding of `Subgroup.CogrowthEqualityConjecture`. -/
theorem cogrowthEqualityConjecture_def :
    CogrowthEqualityConjecture =
      (∀ (m : ℕ), 2 ≤ m → ∀ (N : Subgroup (FreeGroup (Fin m))) [N.Normal],
        TauCeti.HasFoelnerSets (FreeGroup (Fin m) ⧸ N) ↔
          ∀ r : Fin m → ℝ,
            N.cogrowthGrowthIndicatrice r =
              (⊤ : Subgroup (FreeGroup (Fin m))).cogrowthGrowthIndicatrice r) := by
  rfl

/-- Equivalence characterization of `Subgroup.CogrowthEqualityConjecture`. -/
theorem cogrowthEqualityConjecture_iff :
    CogrowthEqualityConjecture ↔
      ∀ (m : ℕ), 2 ≤ m → ∀ (N : Subgroup (FreeGroup (Fin m))) [N.Normal],
        TauCeti.HasFoelnerSets (FreeGroup (Fin m) ⧸ N) ↔
          ∀ r : Fin m → ℝ,
            N.cogrowthGrowthIndicatrice r =
              (⊤ : Subgroup (FreeGroup (Fin m))).cogrowthGrowthIndicatrice r := by
  exact Iff.rfl

end CogrowthIndicatrice

/-! ### 4. Boundary Cases and Rank-One Sharpness Witnesses -/

section BoundaryAndSharpness

private lemma l1Norm_pos_of_ne_zero {α : Type*} [Fintype α] {r : α → ℝ} (hr : r ≠ 0) :
    0 < ∑ i : α, |r i| := by
  refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) ?_
  intro h0
  apply hr
  ext i
  have hi : |r i| = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ abs_nonneg (r j))).mp h0.symm i
      (Finset.mem_univ i)
  exact abs_eq_zero.mp hi

private lemma continuous_sum_abs {α : Type*} [Fintype α] :
    Continuous (fun x : α → ℝ ↦ ∑ i : α, |x i|) := by
  fun_prop

private lemma measurableSet_annulus {α : Type*} [Fintype α] {C : Set (α → ℝ)}
    (hC : IsOpen C) (R : ℝ) :
    MeasurableSet {x ∈ C | R ≤ ∑ i : α, |x i| ∧ ∑ i : α, |x i| ≤ R + 1} := by
  have heq :
      {x ∈ C | R ≤ ∑ i : α, |x i| ∧ ∑ i : α, |x i| ≤ R + 1} =
        C ∩ ({x : α → ℝ | R ≤ ∑ i : α, |x i|} ∩ {x : α → ℝ | ∑ i : α, |x i| ≤ R + 1}) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
  rw [heq]
  exact hC.measurableSet.inter ((isClosed_le continuous_const continuous_sum_abs).inter
    (isClosed_le continuous_sum_abs continuous_const)).measurableSet

private lemma cogrowthMeasure_apply {α : Type*} [DecidableEq α]
    (H : Subgroup (FreeGroup α)) {S : Set (α → ℝ)} [DecidablePred (· ∈ S)]
    (hS : MeasurableSet S) :
    (Measure.sum fun k : α → ℕ ↦
      ENNReal.ofReal (H.cogrowthModCount k : ℝ) • Measure.dirac (fun i ↦ (k i : ℝ))) S =
      ∑' k : α → ℕ, if (fun i ↦ (k i : ℝ)) ∈ S then ENNReal.ofReal (H.cogrowthModCount k : ℝ)
        else 0 := by
  rw [Measure.sum_apply _ hS]
  refine tsum_congr fun k ↦ ?_
  rw [smul_apply, Measure.dirac_apply' _ hS, smul_eq_mul]
  by_cases hk : (fun i ↦ (k i : ℝ)) ∈ S <;> simp [hk]

/-- The quotient `G ⧸ ⊤` is subsingleton and therefore admits Følner sets. -/
theorem hasFoelnerSets_quotient_top {G : Type*} [Group G] :
    TauCeti.HasFoelnerSets (G ⧸ (⊤ : Subgroup G)) :=
  (isCoamenable_normal_iff_hasFoelnerSets (⊤ : Subgroup G)).mp isCoamenable_top

/-- Trivial `N = ⊤` boundary case of `CogrowthEqualityConjecture`: `FreeGroup α ⧸ ⊤` admits Følner
sets and `(⊤ : Subgroup (FreeGroup α)).cogrowthGrowthIndicatrice` identically matches itself. -/
theorem cogrowthGrowthIndicatrice_top_self {α : Type*} [Fintype α] [DecidableEq α] :
    TauCeti.HasFoelnerSets (FreeGroup α ⧸ (⊤ : Subgroup (FreeGroup α))) ∧
      ∀ r : α → ℝ,
        (⊤ : Subgroup (FreeGroup α)).cogrowthGrowthIndicatrice r =
          (⊤ : Subgroup (FreeGroup α)).cogrowthGrowthIndicatrice r :=
  ⟨hasFoelnerSets_quotient_top, fun _ ↦ rfl⟩

/-- Away from `0`, the multivariate cogrowth indicatrice of the trivial subgroup `⊥` equals `⊥`
(`-∞`). -/
theorem cogrowthGrowthIndicatrice_bot_of_ne_zero {α : Type*} [Fintype α] [DecidableEq α]
    {r : α → ℝ} (hr : r ≠ 0) :
    (⊥ : Subgroup (FreeGroup α)).cogrowthGrowthIndicatrice r = ⊥ := by
  classical
  let ν : Measure (α → ℝ) :=
    Measure.sum fun k : α → ℕ ↦
      ENNReal.ofReal ((⊥ : Subgroup (FreeGroup α)).cogrowthModCount k : ℝ) •
        Measure.dirac (fun i ↦ (k i : ℝ))
  have hmeas_zero : ∀ R : ℝ, 1 ≤ R →
      ν {x ∈ (Set.univ : Set (α → ℝ)) | R ≤ ∑ i : α, |x i| ∧ ∑ i : α, |x i| ≤ R + 1} = 0 :=
    fun R hR ↦ by
      rw [cogrowthMeasure_apply (⊥ : Subgroup (FreeGroup α))
        (measurableSet_annulus isOpen_univ R)]
      refine (tsum_congr fun k ↦ ?_).trans tsum_zero
      by_cases hk0 : k = 0
      · subst hk0
        have hmem : ¬ (fun i : α ↦ ((0 : α → ℕ) i : ℝ)) ∈
            {x ∈ (Set.univ : Set (α → ℝ)) | R ≤ ∑ i : α, |x i| ∧ ∑ i : α, |x i| ≤ R + 1} := by
          rw [Set.mem_ofPred_eq]
          rintro ⟨_, hle, _⟩
          simp only [Pi.zero_apply, Nat.cast_zero, abs_zero, Finset.sum_const_zero] at hle
          linarith
        exact ite_eq_right_iff.mpr (fun h ↦ absurd h hmem)
      · simp [cogrowthModCount_bot_of_ne_zero hk0]
  have hlimsup : Filter.limsup
      (fun R : ℝ ↦ ((R⁻¹ : ℝ) : EReal) *
        ENNReal.log (ν {x ∈ (Set.univ : Set (α → ℝ)) |
          R ≤ ∑ i : α, |x i| ∧ ∑ i : α, |x i| ≤ R + 1}))
      Filter.atTop = ⊥ := by
    refine le_antisymm (Filter.limsup_le_of_le (by isBoundedDefault) ?_) bot_le
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with R hR
    rw [hmeas_zero R hR, ENNReal.log_zero,
      EReal.coe_mul_bot_of_pos (inv_pos.mpr (lt_of_lt_of_le zero_lt_one hR))]
  have hsInf : sInf {Filter.limsup
      (fun R : ℝ ↦ ((R⁻¹ : ℝ) : EReal) *
        ENNReal.log (ν {x ∈ C | R ≤ ∑ i : α, |x i| ∧ ∑ i : α, |x i| ≤ R + 1}))
      Filter.atTop |
      (C : Set (α → ℝ)) (_ : IsOpen C ∧ ∀ x ∈ C, ∀ t : ℝ, 0 < t → t • x ∈ C) (_ : r ∈ C)} = ⊥ :=
    le_antisymm (hlimsup ▸ sInf_le ⟨Set.univ, ⟨isOpen_univ, fun _ _ _ _ ↦ trivial⟩, trivial, rfl⟩)
      bot_le
  rw [cogrowthGrowthIndicatrice_of_ne_zero (⊥ : Subgroup (FreeGroup α)) hr]
  change ((∑ i : α, |r i| : ℝ) : EReal) * sInf _ = ⊥
  rw [hsInf, EReal.coe_mul_bot_of_pos (l1Norm_pos_of_ne_zero hr)]

/-- For `m ≥ 2`, the quotient `FreeGroup (Fin m) ⧸ ⊥` (isomorphic to `FreeGroup (Fin m)`) does
not admit Følner sets. -/
theorem not_hasFoelnerSets_quotient_bot_of_two_le {m : ℕ} (hm : 2 ≤ m) :
    ¬ TauCeti.HasFoelnerSets (FreeGroup (Fin m) ⧸ (⊥ : Subgroup (FreeGroup (Fin m)))) := by
  have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr hm
  rw [← isCoamenable_normal_iff_hasFoelnerSets]
  exact not_isCoamenable_bot_freeGroup

private lemma isReduced_replicate_ofFn_true {m : ℕ} (n : ℕ) :
    FreeGroup.IsReduced (List.replicate n (List.ofFn fun i : Fin m ↦ (i, true))).flatten := by
  have hchain : ∀ l : List (Fin m × Bool), (∀ x ∈ l, x.2 = true) → FreeGroup.IsReduced l := by
    intro l hl
    induction l with
    | nil => simp [FreeGroup.IsReduced]
    | cons hd tl ih =>
      cases tl with
      | nil => simp [FreeGroup.IsReduced]
      | cons hd2 tl2 =>
        rw [FreeGroup.IsReduced, List.isChain_cons_cons]
        refine ⟨?_, ih fun x hx ↦ hl x (List.mem_cons_of_mem _ hx)⟩
        intro _
        have h1 : hd.2 = true := hl hd (by simp)
        have h2 : hd2.2 = true := hl hd2 (by simp)
        simp [h1, h2]
  refine hchain _ fun x hx ↦ ?_
  rw [List.mem_flatten] at hx
  rcases hx with ⟨l, hl_rep, hxl⟩
  rw [List.mem_replicate] at hl_rep
  rw [hl_rep.2, List.mem_ofFn] at hxl
  rcases hxl with ⟨i, rfl⟩
  rfl

private lemma count_replicate_ofFn_true {m : ℕ} (n : ℕ) (i : Fin m) (b : Bool) :
    ((List.replicate n (List.ofFn fun j : Fin m ↦ (j, true))).flatten).count (i, b) =
      if b then n else 0 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, List.count_append, ih]
    have hsingle : (List.ofFn fun j : Fin m ↦ (j, true)).count (i, b) = if b then 1 else 0 := by
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, List.count_eq_zero, List.mem_ofFn]
        rintro ⟨j, hj⟩
        exact Bool.noConfusion (congrArg Prod.snd hj)
      · have hnodup : (List.ofFn fun j : Fin m ↦ (j, true)).Nodup :=
          List.nodup_ofFn.mpr fun a b hab ↦ (Prod.ext_iff.mp hab).1
        simpa using List.count_eq_one_of_mem hnodup (List.mem_ofFn.mpr ⟨i, rfl⟩)
    rw [hsingle]
    cases b <;> simp [Nat.add_comm]

/-- For every rank `m ≥ 1` and every `n : ℕ`, at least one element of `FreeGroup (Fin m)` has
constant symmetrized generator frequency vector `fun _ ↦ n`. -/
theorem one_le_cogrowthModCount_top_const {m : ℕ} (n : ℕ) :
    1 ≤ (⊤ : Subgroup (FreeGroup (Fin m))).cogrowthModCount (fun _ ↦ n) := by
  let w : List (Fin m × Bool) :=
    (List.replicate n (List.ofFn fun i : Fin m ↦ (i, true))).flatten
  let g : FreeGroup (Fin m) := FreeGroup.mk w
  have hg_word : g.toWord = w := by
    rw [FreeGroup.toWord_mk]
    exact (isReduced_replicate_ofFn_true (m := m) n).reduce_eq
  have hfreq : FreeGroup.symmGenFreq g = fun _ ↦ n := by
    ext i
    rw [FreeGroup.symmGenFreq_apply, hg_word, count_replicate_ofFn_true,
      count_replicate_ofFn_true]
    simp
  have hne : Nonempty {x : FreeGroup (Fin m) | x ∈ (⊤ : Subgroup (FreeGroup (Fin m))) ∧
      FreeGroup.symmGenFreq x = fun _ ↦ n} :=
    ⟨⟨g, mem_top g, hfreq⟩⟩
  have hfin : {x : FreeGroup (Fin m) | x ∈ (⊤ : Subgroup (FreeGroup (Fin m))) ∧
      FreeGroup.symmGenFreq x = fun _ ↦ n}.Finite := by
    have hsub : {x : FreeGroup (Fin m) | x ∈ (⊤ : Subgroup (FreeGroup (Fin m))) ∧
        FreeGroup.symmGenFreq x = fun _ ↦ n} ⊆
        {x : FreeGroup (Fin m) | x.toWord.length = m * n} := fun x hx ↦ by
      change x.toWord.length = m * n
      rw [← FreeGroup.sum_symmGenFreq_eq_length x, hx.2]
      simp [Finset.sum_const, smul_eq_mul]
    refine Set.Finite.subset ?_ hsub
    let e : {x : FreeGroup (Fin m) // x.toWord.length = m * n} ↪ (Fin (m * n) → Fin m × Bool) :=
      { toFun := fun x i ↦ x.1.toWord[i.1]'(by rw [x.2]; exact i.2)
        inj' := fun x y hxy ↦ Subtype.ext <| FreeGroup.toWord_injective <| by
          apply List.ext_getElem (x.2.trans y.2.symm)
          intro i hx _hy
          exact congrFun hxy ⟨i, x.2 ▸ hx⟩ }
    have : Finite {x : FreeGroup (Fin m) // x.toWord.length = m * n} :=
      Finite.of_injective e e.injective
    exact Set.toFinite _
  exact @Nat.card_pos _ hne hfin

/-- For every rank `m ≥ 1`, the multivariate cogrowth indicatrice of `⊤ = FreeGroup (Fin m)` at
the all-ones direction `fun _ ↦ 1` is nonnegative. -/
theorem zero_le_cogrowthGrowthIndicatrice_top_const {m : ℕ} (hm : 1 ≤ m) :
    0 ≤ (⊤ : Subgroup (FreeGroup (Fin m))).cogrowthGrowthIndicatrice (fun _ ↦ 1) := by
  classical
  -- Step 1: Unfold the indicatrice at `fun _ ↦ 1 ≠ 0` and reduce to each open cone `C ∋ 1`.
  have hm_pos : 0 < m := hm
  have hne : (fun _ : Fin m ↦ (1 : ℝ)) ≠ 0 := fun h ↦ by
    have h0 := congrFun h ⟨0, hm_pos⟩
    norm_num at h0
  rw [cogrowthGrowthIndicatrice_of_ne_zero _ hne]
  let ν : Measure (Fin m → ℝ) :=
    Measure.sum fun k : Fin m → ℕ ↦
      ENNReal.ofReal ((⊤ : Subgroup (FreeGroup (Fin m))).cogrowthModCount k : ℝ) •
        Measure.dirac (fun i ↦ (k i : ℝ))
  have hl1 : (0 : EReal) ≤ ((∑ _i : Fin m, |(1 : ℝ)| : ℝ) : EReal) :=
    EReal.coe_nonneg.mpr (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  refine mul_nonneg hl1 (le_sInf ?_)
  rintro _ ⟨C, ⟨hC_open, hC_cone⟩, h1C, rfl⟩
  -- Step 2: Along `R = m * n`, the point `(n, ..., n)` lies in `C ∩ annulus` with mass ≥ 1.
  have hfreq : ∃ᶠ R : ℝ in Filter.atTop,
      0 ≤ ((R⁻¹ : ℝ) : EReal) *
        ENNReal.log (ν {x ∈ C | R ≤ ∑ i : Fin m, |x i| ∧ ∑ i : Fin m, |x i| ≤ R + 1}) := by
    rw [Filter.frequently_atTop]
    intro R₀
    let n : ℕ := ⌈max R₀ 1⌉₊
    have hn_pos : 0 < n := Nat.ceil_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
    have hn_ge_R0 : R₀ ≤ (n : ℝ) := (le_max_left R₀ 1).trans (Nat.le_ceil _)
    have hm_ge_one : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hR0_le : R₀ ≤ (m : ℝ) * (n : ℝ) :=
      hn_ge_R0.trans (le_mul_of_one_le_left (Nat.cast_nonneg n) hm_ge_one)
    refine ⟨(m : ℝ) * (n : ℝ), hR0_le, ?_⟩
    let R : ℝ := (m : ℝ) * (n : ℝ)
    have hR_pos : 0 < R := mul_pos (Nat.cast_pos.mpr hm_pos) (Nat.cast_pos.mpr hn_pos)
    let k₀ : Fin m → ℕ := fun _ ↦ n
    let S : Set (Fin m → ℝ) := {x ∈ C | R ≤ ∑ i : Fin m, |x i| ∧ ∑ i : Fin m, |x i| ≤ R + 1}
    have hk₀_mem : (fun i : Fin m ↦ (k₀ i : ℝ)) ∈ S := by
      have hsum : ∑ i : Fin m, |(k₀ i : ℝ)| = R := by
        simp [k₀, R, Finset.sum_const, nsmul_eq_mul]
      refine ⟨?_, hsum.ge, by linarith⟩
      have hsmul : (fun i : Fin m ↦ (k₀ i : ℝ)) = (n : ℝ) • (fun _ : Fin m ↦ (1 : ℝ)) := by
        ext i
        simp [k₀]
      rw [hsmul]
      exact hC_cone _ h1C (n : ℝ) (Nat.cast_pos.mpr hn_pos)
    have hmeas_ge : (1 : ℝ≥0∞) ≤ ν S := by
      rw [cogrowthMeasure_apply _ (measurableSet_annulus hC_open R)]
      let f : (Fin m → ℕ) → ℝ≥0∞ := fun k ↦
        if (fun i ↦ (k i : ℝ)) ∈ S then
          ENNReal.ofReal ((⊤ : Subgroup (FreeGroup (Fin m))).cogrowthModCount k : ℝ)
        else 0
      have hterm : (1 : ℝ≥0∞) ≤ f k₀ := by
        simp only [f, ite_eq_left_iff.mpr (fun h ↦ absurd hk₀_mem h)]
        have h1 : (1 : ℝ) ≤ ((⊤ : Subgroup (FreeGroup (Fin m))).cogrowthModCount k₀ : ℝ) := by
          exact_mod_cast one_le_cogrowthModCount_top_const (m := m) n
        simpa using ENNReal.ofReal_le_ofReal h1
      exact hterm.trans (CompleteLattice.summable.le_tsum k₀ (fun _ _ ↦ zero_le))
    have hlog_ge : (0 : EReal) ≤ ENNReal.log (ν S) := by
      simpa only [ENNReal.log_one] using ENNReal.log_monotone hmeas_ge
    exact mul_nonneg (EReal.coe_nonneg.mpr (inv_pos.mpr hR_pos).le) hlog_ge
  exact Filter.le_limsup_of_frequently_le hfreq (by isBoundedDefault)

/-- Unconditional `N = ⊥` case of `Subgroup.CogrowthEqualityConjecture` for every rank `m ≥ 2`:
neither side holds, so the conjectured equivalence is unconditionally valid at `N = ⊥`. -/
theorem cogrowthGrowthIndicatrice_bot_iff_top_of_two_le {m : ℕ} (hm : 2 ≤ m) :
    TauCeti.HasFoelnerSets (FreeGroup (Fin m) ⧸ (⊥ : Subgroup (FreeGroup (Fin m)))) ↔
      ∀ r : Fin m → ℝ,
        (⊥ : Subgroup (FreeGroup (Fin m))).cogrowthGrowthIndicatrice r =
          (⊤ : Subgroup (FreeGroup (Fin m))).cogrowthGrowthIndicatrice r := by
  have hlhs : ¬ TauCeti.HasFoelnerSets
      (FreeGroup (Fin m) ⧸ (⊥ : Subgroup (FreeGroup (Fin m)))) :=
    not_hasFoelnerSets_quotient_bot_of_two_le hm
  have hrhs : ¬ ∀ r : Fin m → ℝ,
      (⊥ : Subgroup (FreeGroup (Fin m))).cogrowthGrowthIndicatrice r =
        (⊤ : Subgroup (FreeGroup (Fin m))).cogrowthGrowthIndicatrice r := by
    intro h
    have h1 := h (fun _ ↦ 1)
    have hne : (fun _ : Fin m ↦ (1 : ℝ)) ≠ 0 := fun hz ↦ by
      have h0 := congrFun hz ⟨0, by omega⟩
      norm_num at h0
    rw [cogrowthGrowthIndicatrice_bot_of_ne_zero hne] at h1
    have htop := zero_le_cogrowthGrowthIndicatrice_top_const (m := m) (by omega)
    rw [← h1] at htop
    exact absurd htop (by decide)
  exact iff_of_false hlhs hrhs

private lemma isReduced_fin1_eq_replicate (w : List (Fin 1 × Bool)) (hw : FreeGroup.IsReduced w) :
    ∃ b₀ : Bool, w = List.replicate w.length (0, b₀) := by
  induction w with
  | nil => exact ⟨true, by simp⟩
  | cons hd tl ih =>
    rcases hd with ⟨i, b⟩
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    rcases ih hw.tail with ⟨b₀, htl⟩
    cases tl with
    | nil => exact ⟨b, by simp⟩
    | cons hd2 tl2 =>
      have hhead : hd2 = (0, b₀) := by
        have h := congrArg List.head? htl
        rw [List.length_cons, List.replicate_succ] at h
        exact Option.some.inj h
      subst hhead
      rw [FreeGroup.IsReduced, List.isChain_cons_cons] at hw
      have hb : b = b₀ := hw.1 rfl
      subst hb
      exact ⟨b, by rw [List.length_cons, List.replicate_succ, ← htl]⟩

private lemma cogrowthModCount_top_fin1_le_two (k : Fin 1 → ℕ) :
    (⊤ : Subgroup (FreeGroup (Fin 1))).cogrowthModCount k ≤ 2 := by
  let gT : FreeGroup (Fin 1) := FreeGroup.mk (List.replicate (k 0) (0, true))
  let gF : FreeGroup (Fin 1) := FreeGroup.mk (List.replicate (k 0) (0, false))
  have hsub : {g : FreeGroup (Fin 1) | g ∈ (⊤ : Subgroup (FreeGroup (Fin 1))) ∧
      FreeGroup.symmGenFreq g = k} ⊆ ({gT, gF} : Finset (FreeGroup (Fin 1))) := by
    intro g hg
    have hlen : g.toWord.length = k 0 := by
      have := FreeGroup.sum_symmGenFreq_eq_length g
      rw [hg.2, Fin.sum_univ_one] at this
      exact this.symm
    rcases isReduced_fin1_eq_replicate g.toWord FreeGroup.isReduced_toWord with ⟨b₀, hb₀⟩
    have h1 : g = if b₀ then gT else gF := by
      rw [← FreeGroup.mk_toWord (x := g), hb₀, hlen]
      cases b₀ <;> rfl
    cases b₀ <;> simp [h1]
  rw [cogrowthModCount_def]
  calc Nat.card {g : FreeGroup (Fin 1) | g ∈ (⊤ : Subgroup (FreeGroup (Fin 1))) ∧
          FreeGroup.symmGenFreq g = k}
      ≤ Nat.card ({gT, gF} : Finset (FreeGroup (Fin 1))) :=
        Nat.card_le_card_of_injective (Set.inclusion hsub) (Set.inclusion_injective hsub)
    _ = ({gT, gF} : Finset (FreeGroup (Fin 1))).card := by
        rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    _ ≤ 2 := Finset.card_le_two

private lemma cogrowthMeasure_top_fin1_annulus_le_four (R : ℝ) :
    (Measure.sum fun k : Fin 1 → ℕ ↦
      ENNReal.ofReal ((⊤ : Subgroup (FreeGroup (Fin 1))).cogrowthModCount k : ℝ) •
        Measure.dirac (fun i ↦ (k i : ℝ)))
      {x ∈ (Set.univ : Set (Fin 1 → ℝ)) |
        R ≤ ∑ i : Fin 1, |x i| ∧ ∑ i : Fin 1, |x i| ≤ R + 1} ≤ 4 := by
  let S : Set (Fin 1 → ℝ) :=
    {x ∈ (Set.univ : Set (Fin 1 → ℝ)) | R ≤ ∑ i : Fin 1, |x i| ∧ ∑ i : Fin 1, |x i| ≤ R + 1}
  rw [cogrowthMeasure_apply _ (measurableSet_annulus isOpen_univ R)]
  let F : Finset (Fin 1 → ℕ) :=
    (Finset.Icc ⌊R⌋₊ (⌊R⌋₊ + 1)).image (fun n _ ↦ n)
  have hsupp : ∀ k : Fin 1 → ℕ,
      (if (fun i ↦ (k i : ℝ)) ∈ S then
        ENNReal.ofReal ((⊤ : Subgroup (FreeGroup (Fin 1))).cogrowthModCount k : ℝ) else 0) ≤
        if k ∈ F then 2 else 0 := fun k ↦ by
    split_ifs with hkS hkF
    · have hle2 : ((⊤ : Subgroup (FreeGroup (Fin 1))).cogrowthModCount k : ℝ) ≤ 2 := by
        exact_mod_cast cogrowthModCount_top_fin1_le_two k
      simpa using ENNReal.ofReal_le_ofReal hle2
    · exfalso
      apply hkF
      rw [Finset.mem_image]
      refine ⟨k 0, Finset.mem_Icc.mpr ⟨?_, ?_⟩, by ext i; fin_cases i; rfl⟩
      · have hmem := hkS.2.1
        simp only [Fin.sum_univ_one, Nat.abs_cast] at hmem
        exact Nat.floor_le_of_le hmem
      · have hmem := hkS.2.2
        simp only [Fin.sum_univ_one, Nat.abs_cast] at hmem
        have hlt : ((k 0 : ℕ) : ℝ) < ((⌊R⌋₊ + 2 : ℕ) : ℝ) := by
          have := Nat.lt_floor_add_one R
          push_cast
          linarith
        exact Nat.lt_succ_iff.mp (Nat.cast_lt.mp hlt)
    · exact zero_le
    · exact le_rfl
  have htsum_le :
      (∑' k : Fin 1 → ℕ, if (fun i ↦ (k i : ℝ)) ∈ S then
        ENNReal.ofReal ((⊤ : Subgroup (FreeGroup (Fin 1))).cogrowthModCount k : ℝ) else 0) ≤
        ∑' k : Fin 1 → ℕ, if k ∈ F then (2 : ℝ≥0∞) else 0 :=
    CompleteLattice.summable.tsum_le_tsum hsupp CompleteLattice.summable
  refine htsum_le.trans ?_
  rw [tsum_eq_sum (s := F) (fun k hk ↦ by simp [hk])]
  have hsum : (∑ k ∈ F, if k ∈ F then (2 : ℝ≥0∞) else 0) = (F.card : ℝ≥0∞) * 2 := by
    have hite : ∀ k ∈ F, (if k ∈ F then (2 : ℝ≥0∞) else 0) = 2 :=
      fun k hk ↦ ite_eq_left_iff.mpr (fun h ↦ absurd hk h)
    rw [Finset.sum_congr rfl hite, Finset.sum_const, nsmul_eq_mul]
  rw [hsum]
  have hF_card : (F.card : ℝ≥0∞) ≤ 2 := by
    have hle : F.card ≤ (Finset.Icc ⌊R⌋₊ (⌊R⌋₊ + 1)).card := Finset.card_image_le
    have hcc : (Finset.Icc ⌊R⌋₊ (⌊R⌋₊ + 1)).card = 2 := by rw [Nat.card_Icc]; omega
    exact_mod_cast hle.trans_eq hcc
  calc (F.card : ℝ≥0∞) * 2 ≤ 2 * 2 := by gcongr
    _ = 4 := by norm_num

/-- At rank `m = 1` (`FreeGroup (Fin 1) ≃* Multiplicative ℤ`), the multivariate cogrowth
indicatrice of the full group `⊤` at `![1]` equals `0`. -/
theorem cogrowthGrowthIndicatrice_top_one :
    (⊤ : Subgroup (FreeGroup (Fin 1))).cogrowthGrowthIndicatrice ![1] = 0 := by
  classical
  -- Step 1: Lower bound `0 ≤ ψ_{F₁}(1)` from `zero_le_cogrowthGrowthIndicatrice_top_const`.
  have h1eq : (fun _ : Fin 1 ↦ (1 : ℝ)) = ![1] := by
    ext i
    fin_cases i
    rfl
  have hge : 0 ≤ (⊤ : Subgroup (FreeGroup (Fin 1))).cogrowthGrowthIndicatrice ![1] :=
    h1eq ▸ zero_le_cogrowthGrowthIndicatrice_top_const (m := 1) le_rfl
  have hne : (![1] : Fin 1 → ℝ) ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0
    norm_num at h0
  let ν : Measure (Fin 1 → ℝ) :=
    Measure.sum fun k : Fin 1 → ℕ ↦
      ENNReal.ofReal ((⊤ : Subgroup (FreeGroup (Fin 1))).cogrowthModCount k : ℝ) •
        Measure.dirac (fun i ↦ (k i : ℝ))
  -- Step 2: Bound the limsup on `C = Set.univ` by `R⁻¹ * log 4 → 0`.
  have hlimsup_le : Filter.limsup
      (fun R : ℝ ↦ ((R⁻¹ : ℝ) : EReal) *
        ENNReal.log (ν {x ∈ (Set.univ : Set (Fin 1 → ℝ)) |
          R ≤ ∑ i : Fin 1, |x i| ∧ ∑ i : Fin 1, |x i| ≤ R + 1}))
      Filter.atTop ≤ 0 := by
    have hle_seq : ∀ᶠ R : ℝ in Filter.atTop,
        ((R⁻¹ : ℝ) : EReal) *
          ENNReal.log (ν {x ∈ (Set.univ : Set (Fin 1 → ℝ)) |
            R ≤ ∑ i : Fin 1, |x i| ∧ ∑ i : Fin 1, |x i| ≤ R + 1}) ≤
          ((R⁻¹ * Real.log 4 : ℝ) : EReal) := by
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with R hR
      have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR
      have hlog : ENNReal.log (ν {x ∈ (Set.univ : Set (Fin 1 → ℝ)) |
          R ≤ ∑ i : Fin 1, |x i| ∧ ∑ i : Fin 1, |x i| ≤ R + 1}) ≤ (Real.log 4 : EReal) := by
        refine (ENNReal.log_monotone (cogrowthMeasure_top_fin1_annulus_le_four R)).trans ?_
        rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, ENNReal.log_ofReal_of_pos (by norm_num)]
      have hm := mul_le_mul_of_nonneg_left hlog (EReal.coe_nonneg.mpr (inv_pos.mpr hR_pos).le)
      simpa [← EReal.coe_mul] using hm
    have htend : Filter.Tendsto (fun R : ℝ ↦ ((R⁻¹ * Real.log 4 : ℝ) : EReal))
        Filter.atTop (𝓝 (0 : EReal)) := by
      have hreal : Filter.Tendsto (fun R : ℝ ↦ R⁻¹ * Real.log 4) Filter.atTop (𝓝 0) := by
        simpa using tendsto_inv_atTop_zero.mul_const (Real.log 4)
      exact EReal.tendsto_coe.mpr hreal
    exact (Filter.limsup_le_limsup hle_seq).trans htend.limsup_eq.le
  -- Step 3: Conclude `ψ_{F₁}(1) ≤ 0` and combine with the lower bound.
  have hle : (⊤ : Subgroup (FreeGroup (Fin 1))).cogrowthGrowthIndicatrice ![1] ≤ 0 := by
    rw [cogrowthGrowthIndicatrice_of_ne_zero _ hne]
    have hl1 : ∑ i : Fin 1, |(![1] : Fin 1 → ℝ) i| = 1 := by simp
    change ((∑ i : Fin 1, |(![1] : Fin 1 → ℝ) i| : ℝ) : EReal) * sInf _ ≤ 0
    rw [hl1, EReal.coe_one, one_mul]
    refine (sInf_le ?_).trans hlimsup_le
    exact ⟨Set.univ, ⟨isOpen_univ, fun _ _ _ _ ↦ trivial⟩, trivial, rfl⟩
  exact le_antisymm hle hge

/-- Sharpness witness for the rank condition `2 ≤ m` in `Subgroup.CogrowthEqualityConjecture`:
at `m = 1` and `N = ⊥`, the quotient `FreeGroup (Fin 1) ⧸ ⊥ ≃* Multiplicative ℤ` admits Følner
sets, whereas `(⊥ : Subgroup (FreeGroup (Fin 1))).cogrowthGrowthIndicatrice ![1] = ⊥`, which
differs from `(⊤ : Subgroup (FreeGroup (Fin 1))).cogrowthGrowthIndicatrice ![1] = 0`. -/
theorem not_eq_cogrowthGrowthIndicatrice_bot_top_one :
    TauCeti.HasFoelnerSets (FreeGroup (Fin 1) ⧸ (⊥ : Subgroup (FreeGroup (Fin 1)))) ∧
      (⊥ : Subgroup (FreeGroup (Fin 1))).cogrowthGrowthIndicatrice ![1] = ⊥ ∧
      (⊥ : Subgroup (FreeGroup (Fin 1))).cogrowthGrowthIndicatrice ![1] ≠
        (⊤ : Subgroup (FreeGroup (Fin 1))).cogrowthGrowthIndicatrice ![1] := by
  let φ : FreeGroup (Fin 1) →* Multiplicative ℤ :=
    FreeGroup.lift fun _ ↦ Multiplicative.ofAdd (1 : ℤ)
  have he : FreeGroup (Fin 1) ≃* Multiplicative ℤ :=
    { toFun := φ
      invFun := fun n ↦ (FreeGroup.of 0) ^ n.toAdd
      left_inv := fun g ↦ by
        induction g using FreeGroup.induction_on with
        | one => simp
        | of i =>
          have hi : i = 0 := Subsingleton.elim i 0
          subst hi
          simp [φ]
        | inv_of i _ =>
          have hi : i = 0 := Subsingleton.elim i 0
          subst hi
          simp [φ]
        | mul x y hx hy =>
          dsimp only at hx hy ⊢
          rw [map_mul, toAdd_mul, zpow_add, hx, hy]
      right_inv := fun n ↦ by
        rw [map_zpow]
        change (φ (FreeGroup.of 0)) ^ n.toAdd = n
        rw [FreeGroup.lift_apply_of, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]
      map_mul' := φ.map_mul }
  have hfoelner_fg1 : TauCeti.HasFoelnerSets (FreeGroup (Fin 1)) :=
    (MulEquiv.hasFoelnerSets_iff he).mpr TauCeti.hasFoelnerSets_multiplicative_int
  have hfoelner_quot :
      TauCeti.HasFoelnerSets (FreeGroup (Fin 1) ⧸ (⊥ : Subgroup (FreeGroup (Fin 1)))) :=
    (MulEquiv.hasFoelnerSets_iff QuotientGroup.quotientBot).mpr hfoelner_fg1
  have hne : (![1] : Fin 1 → ℝ) ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0
    norm_num at h0
  have hbot : (⊥ : Subgroup (FreeGroup (Fin 1))).cogrowthGrowthIndicatrice ![1] = ⊥ :=
    cogrowthGrowthIndicatrice_bot_of_ne_zero hne
  refine ⟨hfoelner_quot, hbot, ?_⟩
  rw [hbot, cogrowthGrowthIndicatrice_top_one]
  decide

end BoundaryAndSharpness

end Subgroup

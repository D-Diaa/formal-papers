/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Combinatorics.Schnirelmann
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import PaperLib.Combinatorics.Additive.Schnirelmann
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Combinatorics.Additive.ErdosGinzburgZiv
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Rify

/-!
# Cauchy–Davenport, Chevalley–Warning, Erdős–Ginzburg–Ziv, and Mann–Schnirelmann Results

This module collects reusable additive number theory and polynomial-method results over prime
fields, finite fields, integers, and natural numbers, built directly on `Mathlib`
(`ZMod.cauchy_davenport`, `char_dvd_card_solutions_of_sum_lt`, `Int.erdos_ginzburg_ziv`,
`ZMod.erdos_ginzburg_ziv`, `schnirelmannDensity`) and `PaperLib` under standard Lean axioms.

## Main results

* `PaperLib.NumberTheory.Additive.cauchyDavenport_card_sub_zmod`,
  `PaperLib.NumberTheory.Additive.cauchyDavenport_density_zmod`,
  `PaperLib.NumberTheory.Additive.zmod_add_eq_univ_of_card_add_gt`,
  `PaperLib.NumberTheory.Additive.zmod_sub_eq_univ_of_card_add_gt`,
  `PaperLib.NumberTheory.Additive.cauchyDavenport_card_finset_sum_zmod`,
  `PaperLib.NumberTheory.Additive.cauchyDavenport_card_list_sum_zmod`: difference-set, normalized
  density, saturation, and iterated sumset forms of the Cauchy–Davenport theorem over `ZMod p`.
* `PaperLib.NumberTheory.Additive.chevalleyWarning_exists_ne_zero_of_eval_zero`,
  `PaperLib.NumberTheory.Additive.chevalleyWarning_exists_ne_zero_of_homogeneous`,
  `PaperLib.NumberTheory.Additive.chevalleyWarning_single_homogeneous_exists_ne_zero`: existence
  of nontrivial common zeros via Chevalley–Warning for systems vanishing at `0` and positive-degree
  homogeneous systems over finite fields.
* `PaperLib.NumberTheory.Additive.erdosGinzburgZiv_modEq_zero`,
  `PaperLib.NumberTheory.Additive.erdosGinzburgZiv_fin_zeroSum`,
  `PaperLib.NumberTheory.Additive.erdosGinzburgZiv_fin_zmod_zeroSum`: congruence and `(2 * n - 1)`-
  tuple formulations of the Erdős–Ginzburg–Ziv zero-sum theorem over `ℤ` and `ZMod n`.
* `PaperLib.NumberTheory.Additive.mann_schnirelmannDensity_sumset`,
  `PaperLib.NumberTheory.Additive.schnirelmann_inequality_sumset`,
  `PaperLib.NumberTheory.Additive.schnirelmann_inequality_complement_two`,
  `PaperLib.NumberTheory.Additive.one_sub_schnirelmannDensity_nsmul_le`,
  `PaperLib.NumberTheory.Additive.schnirelmann_basis_theorem`,
  `PaperLib.NumberTheory.Additive.nsmul_insert_zero_modeq_one_eq_univ_and_notMem`: Mann's density
  theorem, Shnirel'man's inequality, Shnirel'man's finite-order basis theorem for subsets
  containing `0`, and exact basis order `m` for modular progressions `{0} ∪ {n | n ≡ 1 [MOD m]}`.

## References

* A.-L. Cauchy, *Recherches sur les nombres*, J. École Polytech. 9 (1813), 99–116.
* H. Davenport, *On the addition of residue classes*, J. London Math. Soc. 10 (1935), 30–32.
* C. Chevalley, *Démonstration d'une hypothèse de M. Artin*, Abh. Math. Sem. Univ. Hamburg 11
  (1935), 73–75.
* E. Warning, *Bemerkung zur vorstehenden Arbeit von Herrn Chevalley*, Abh. Math. Sem. Univ.
  Hamburg 11 (1935), 76–83.
* H. B. Mann, *A proof of the fundamental theorem on the density of sums of sets of positive
  integers*, Ann. of Math. (2) 43 (1942), 523–527.
* P. Erdős, A. Ginzburg, and A. Ziv, *Theorem in the additive number theory*, Bull. Res. Council
  Israel Sect. F 10F (1961), 41–43.
* [T. Tao and V. H. Vu, *Additive combinatorics*][tao-vu] (2006), Cambridge Studies in Advanced
  Mathematics 105, Cambridge University Press, Chapters 1, 5, and 9, ISBN 0-521-85386-9.
* [I. Ruzsa, *Sumsets and structure*][ruzsa2009] (2009), Combinatorial Number Theory and Additive
  Group Theory, Chapter 1.

## Tags

additive number theory, Cauchy-Davenport, Chevalley-Warning, Erdos-Ginzburg-Ziv, Schnirelmann
density, Mann theorem, additive basis
-/

public section

namespace PaperLib.NumberTheory.Additive

open Finset
open scoped Pointwise

/-! ### 1. Cauchy–Davenport variants over `ZMod p` -/

section CauchyDavenport

/-- **Cauchy–Davenport theorem** for difference sets in `ZMod p`:
for prime `p` and nonempty `A, B : Finset (ZMod p)`, `min p (#A + #B - 1) ≤ #(A - B)`. -/
theorem cauchyDavenport_card_sub_zmod {p : ℕ} (hp : p.Prime) {A B : Finset (ZMod p)}
    (hA : A.Nonempty) (hB : B.Nonempty) : min p (#A + #B - 1) ≤ #(A - B) := by
  rw [sub_eq_add_neg]
  simpa [Finset.card_neg] using ZMod.cauchy_davenport hp hA hB.neg

/-- Normalized density form of **Cauchy–Davenport** in `ZMod p`:
`min 1 ((#A + #B - 1) / p) ≤ #(A + B) / p`. -/
theorem cauchyDavenport_density_zmod {p : ℕ} (hp : p.Prime) {A B : Finset (ZMod p)}
    (hA : A.Nonempty) (hB : B.Nonempty) :
    min (1 : ℝ) ((((#A : ℝ) + (#B : ℝ)) - 1) / (p : ℝ)) ≤ (#(A + B) : ℝ) / (p : ℝ) := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hcd := ZMod.cauchy_davenport hp hA hB
  have h1 : 1 ≤ #A + #B := Nat.le_add_right_of_le (Finset.card_pos.mpr hA)
  rcases le_or_gt p (#A + #B - 1) with hp_le | hp_lt
  · have hmin : p ≤ #(A + B) := by rwa [min_eq_left hp_le] at hcd
    have hdiv : (1 : ℝ) ≤ (#(A + B) : ℝ) / p :=
      (one_le_div hp_pos).mpr (by exact_mod_cast hmin)
    exact (min_le_left _ _).trans hdiv
  · have hmin : #A + #B - 1 ≤ #(A + B) := by rwa [min_eq_right hp_lt.le] at hcd
    have hcast : (#A : ℝ) + #B - 1 ≤ (#(A + B) : ℝ) := by
      rify [h1] at hmin
      exact hmin
    exact (min_le_right _ _).trans (div_le_div_of_nonneg_right hcast hp_pos.le)

/-- Saturation criterion from Cauchy–Davenport: if `p` is prime, `A, B : Finset (ZMod p)` are
nonempty, and `p < #A + #B`, then `A + B = Finset.univ`. -/
theorem zmod_add_eq_univ_of_card_add_gt {p : ℕ} (hp : p.Prime) [Fintype (ZMod p)]
    {A B : Finset (ZMod p)} (hA : A.Nonempty) (hB : B.Nonempty) (hcard : p < #A + #B) :
    A + B = Finset.univ := by
  have hle : p ≤ #(A + B) := by
    have hcd := ZMod.cauchy_davenport hp hA hB
    have hp_le : p ≤ #A + #B - 1 := Nat.le_sub_one_of_lt hcard
    rwa [min_eq_left hp_le] at hcd
  have hle_univ : #(A + B) ≤ p := (Finset.card_le_univ (A + B)).trans_eq (ZMod.card p)
  exact Finset.eq_univ_of_card (A + B) ((le_antisymm hle_univ hle).trans (ZMod.card p).symm)

/-- Saturation criterion for difference sets in `ZMod p`: if `p` is prime, `A, B` are nonempty,
and `p < #A + #B`, then `A - B = Finset.univ`. -/
theorem zmod_sub_eq_univ_of_card_add_gt {p : ℕ} (hp : p.Prime) [Fintype (ZMod p)]
    {A B : Finset (ZMod p)} (hA : A.Nonempty) (hB : B.Nonempty) (hcard : p < #A + #B) :
    A - B = Finset.univ := by
  rw [sub_eq_add_neg]
  exact zmod_add_eq_univ_of_card_add_gt hp hA hB.neg
    (by simpa only [Finset.card_neg] using hcard)

private lemma finset_sum_nonempty_zmod {ι : Type*} {p : ℕ} {s : Finset ι}
    (A : ι → Finset (ZMod p)) (hs : s.Nonempty) (hA : ∀ i ∈ s, (A i).Nonempty) :
    (s.sum A).Nonempty := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | @insert a t hat ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simpa using hA a (Finset.mem_insert_self a ∅)
    · rw [Finset.sum_insert hat]
      have ha : (A a).Nonempty := hA a (Finset.mem_insert_self a t)
      have htsum : (t.sum A).Nonempty :=
        ih ht (fun i hi ↦ hA i (Finset.mem_insert_of_mem hi))
      exact ha.add htsum

private lemma card_finset_le_sum_card_zmod {ι : Type*} {p : ℕ} {s : Finset ι}
    (A : ι → Finset (ZMod p)) (hA : ∀ i ∈ s, (A i).Nonempty) :
    #s ≤ ∑ i ∈ s, #(A i) := by
  rw [Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun i hi ↦ Finset.card_pos.mpr (hA i hi)

/-- Iterated **Cauchy–Davenport theorem** for a nonempty finite family of nonempty subsets of
`ZMod p`: `min p ((∑ i ∈ s, #(A i)) - #s + 1) ≤ #(s.sum A)`. -/
theorem cauchyDavenport_card_finset_sum_zmod {ι : Type*} {p : ℕ} (hp : p.Prime)
    {s : Finset ι} (hs : s.Nonempty) (A : ι → Finset (ZMod p))
    (hA : ∀ i ∈ s, (A i).Nonempty) :
    min p ((∑ i ∈ s, #(A i)) - #s + 1) ≤ #(s.sum A) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | @insert a t hat ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simp only [Finset.sum_insert hat, Finset.sum_empty, add_zero,
        Finset.card_insert_of_notMem hat, Finset.card_empty, zero_add]
      have hpos : 1 ≤ #(A a) := Finset.card_pos.mpr (hA a (Finset.mem_insert_self a ∅))
      have hEq : #(A a) - 1 + 1 = #(A a) := Nat.sub_add_cancel hpos
      rw [hEq]
      exact min_le_right p #(A a)
    · have ha : (A a).Nonempty := hA a (Finset.mem_insert_self a t)
      have hAt : ∀ i ∈ t, (A i).Nonempty := fun i hi ↦ hA i (Finset.mem_insert_of_mem hi)
      have htsum_ne : (t.sum A).Nonempty := finset_sum_nonempty_zmod A ht hAt
      have hih : min p ((∑ i ∈ t, #(A i)) - #t + 1) ≤ #(t.sum A) := ih ht hAt
      have hcd := ZMod.cauchy_davenport hp ha htsum_ne
      simp only [Finset.sum_insert hat, Finset.card_insert_of_notMem hat]
      have hle_t : #t ≤ ∑ i ∈ t, #(A i) := card_finset_le_sum_card_zmod A hAt
      have ha_pos : 1 ≤ #(A a) := Finset.card_pos.mpr ha
      have hstep :
          min p (#(A a) + ((∑ i ∈ t, #(A i)) - #t + 1) - 1) ≤
            min p (#(A a) + #(t.sum A) - 1) := by
        rcases le_or_gt p ((∑ i ∈ t, #(A i)) - #t + 1) with hp_le | hp_lt
        · rw [min_eq_left hp_le] at hih
          have h1 : p ≤ #(A a) + ((∑ i ∈ t, #(A i)) - #t + 1) - 1 := by omega
          have h2 : p ≤ #(A a) + #(t.sum A) - 1 := by omega
          rw [min_eq_left h1, min_eq_left h2]
        · have hsub_le : (∑ i ∈ t, #(A i)) - #t + 1 ≤ #(t.sum A) := by
            rwa [min_eq_right hp_lt.le] at hih
          exact min_le_min_left p (Nat.sub_le_sub_right (Nat.add_le_add_left hsub_le _) 1)
      have hEq :
          #(A a) + (∑ i ∈ t, #(A i)) - (#t + 1) + 1 =
            #(A a) + ((∑ i ∈ t, #(A i)) - #t + 1) - 1 := by
        omega
      rw [hEq]
      exact hstep.trans hcd

/-- Iterated **Cauchy–Davenport theorem** for a nonempty list of nonempty subsets of `ZMod p`:
`min p ((As.map Finset.card).sum - As.length + 1) ≤ #As.sum`. -/
theorem cauchyDavenport_card_list_sum_zmod {p : ℕ} (hp : p.Prime)
    {As : List (Finset (ZMod p))} (hAs : As ≠ []) (hne : ∀ A ∈ As, A.Nonempty) :
    min p ((As.map Finset.card).sum - As.length + 1) ≤ #As.sum := by
  have hsum_eq : (∑ i : Fin As.length, As[i]) = As.sum := by simp
  have hcard_eq : (∑ i : Fin As.length, #As[i]) = (As.map Finset.card).sum := by simp
  have hlen_pos : 0 < As.length := List.length_pos_of_ne_nil hAs
  have huniv_ne : (Finset.univ : Finset (Fin As.length)).Nonempty :=
    ⟨⟨0, hlen_pos⟩, Finset.mem_univ _⟩
  have hmem : ∀ i ∈ (Finset.univ : Finset (Fin As.length)), As[i].Nonempty :=
    fun i _ ↦ hne As[i] (List.getElem_mem _)
  have hcd := cauchyDavenport_card_finset_sum_zmod hp huniv_ne (fun i : Fin As.length ↦ As[i]) hmem
  rwa [hsum_eq, hcard_eq, Finset.card_univ, Fintype.card_fin] at hcd

-- Sharp non-saturated equality check for Cauchy–Davenport in `ZMod 7`.
example :
    let A : Finset (ZMod 7) := {0, 1, 2}
    let B : Finset (ZMod 7) := {0, 1}
    Nat.Prime 7 ∧ A.Nonempty ∧ B.Nonempty ∧ min 7 (#A + #B - 1) = #(A + B) ∧ #(A + B) < 7 := by
  refine ⟨by norm_num, ?_⟩
  decide

-- Saturation check for Cauchy–Davenport in `ZMod 7`.
example :
    let A : Finset (ZMod 7) := {0, 1, 2, 3}
    let B : Finset (ZMod 7) := {0, 1, 2, 3}
    A.Nonempty ∧ B.Nonempty ∧ 7 < #A + #B ∧ A + B = Finset.univ := by
  decide

end CauchyDavenport

/-! ### 2. Chevalley–Warning nontrivial-zero corollaries over finite fields -/

section ChevalleyWarning

private lemma exists_ne_zero_of_card_dvd {S : Type*} [Fintype S] (s0 : S) {p : ℕ}
    (hp_gt : 1 < p) (hdvd : p ∣ Fintype.card S) :
    ∃ y : S, y ≠ s0 := by
  have hpos : 0 < Fintype.card S := Fintype.card_pos_iff.mpr ⟨s0⟩
  have hle : p ≤ Fintype.card S := Nat.le_of_dvd hpos hdvd
  have hcard_gt : 1 < Fintype.card S := lt_of_lt_of_le hp_gt hle
  exact Fintype.exists_ne_of_one_lt_card hcard_gt s0

/-- Existence of a nontrivial common zero via Chevalley–Warning when all polynomials vanish at `0`:
if `∀ i ∈ s, MvPolynomial.eval 0 (f i) = 0` and `(∑ i ∈ s, (f i).totalDegree) < Fintype.card σ`,
then there exists `x ≠ 0` solving `∀ i ∈ s, MvPolynomial.eval x (f i) = 0`. -/
theorem chevalleyWarning_exists_ne_zero_of_eval_zero {K σ ι : Type*}
    [Finite K] [Field K] [Fintype σ]
    (p : ℕ) [CharP K p] {s : Finset ι} {f : ι → MvPolynomial σ K}
    (h0 : ∀ i ∈ s, MvPolynomial.eval 0 (f i) = 0)
    (hdeg : (∑ i ∈ s, (f i).totalDegree) < Fintype.card σ) :
    ∃ x : σ → K, x ≠ 0 ∧ ∀ i ∈ s, MvPolynomial.eval x (f i) = 0 := by
  classical
  have := Fintype.ofFinite K
  obtain ⟨y, hy⟩ := exists_ne_zero_of_card_dvd
    (⟨0, h0⟩ : { x : σ → K // ∀ i ∈ s, MvPolynomial.eval x (f i) = 0 })
    (CharP.char_is_prime K p).one_lt (char_dvd_card_solutions_of_sum_lt p hdeg)
  exact ⟨y.1, fun h ↦ hy (Subtype.ext h), y.2⟩

/-- Homogeneous form of **Chevalley–Warning**: if each `f i` (`i ∈ s`) is homogeneous of degree
`d i` with `1 ≤ d i` and `(∑ i ∈ s, d i) < Fintype.card σ`, then the system admits a nonzero
common solution in `σ → K`. -/
theorem chevalleyWarning_exists_ne_zero_of_homogeneous {K σ ι : Type*}
    [Finite K] [Field K] [Fintype σ]
    (p : ℕ) [CharP K p] {s : Finset ι} {f : ι → MvPolynomial σ K} {d : ι → ℕ}
    (hhom : ∀ i ∈ s, (f i).IsHomogeneous (d i))
    (hd : ∀ i ∈ s, 1 ≤ d i)
    (hdeg : (∑ i ∈ s, d i) < Fintype.card σ) :
    ∃ x : σ → K, x ≠ 0 ∧ ∀ i ∈ s, MvPolynomial.eval x (f i) = 0 := by
  have h0 : ∀ i ∈ s, MvPolynomial.eval 0 (f i) = 0 := by
    intro i hi
    rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
    refine (hhom i hi).coeff_eq_zero ?_
    have hdi : 1 ≤ d i := hd i hi
    rw [map_zero]
    omega
  have hdeg_le : (∑ i ∈ s, (f i).totalDegree) ≤ ∑ i ∈ s, d i :=
    Finset.sum_le_sum fun i hi ↦ (hhom i hi).totalDegree_le
  exact chevalleyWarning_exists_ne_zero_of_eval_zero p h0 (lt_of_le_of_lt hdeg_le hdeg)

/-- Single-form homogeneous corollary of Chevalley–Warning: any homogeneous polynomial `f` of
positive degree `d < Fintype.card σ` over a finite field `K` has a nonzero root. -/
theorem chevalleyWarning_single_homogeneous_exists_ne_zero {K σ : Type*}
    [Finite K] [Field K] [Fintype σ]
    (p : ℕ) [CharP K p] {f : MvPolynomial σ K} {d : ℕ}
    (hhom : f.IsHomogeneous d) (hd : 1 ≤ d) (hdeg : d < Fintype.card σ) :
    ∃ x : σ → K, x ≠ 0 ∧ MvPolynomial.eval x f = 0 := by
  obtain ⟨x, hx0, hxf⟩ := chevalleyWarning_exists_ne_zero_of_homogeneous p (s := {()})
    (f := fun _ ↦ f) (d := fun _ ↦ d)
    (fun _ _ ↦ hhom) (fun _ _ ↦ hd) (by simpa only [Finset.sum_singleton] using hdeg)
  exact ⟨x, hx0, hxf () (Finset.mem_singleton_self ())⟩

-- Diagonal quadratic check over `ZMod 5`: `X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2` vanishes at `![1, 2, 0]`.
example :
    let f : MvPolynomial (Fin 3) (ZMod 5) :=
      MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 ^ 2
    f.IsHomogeneous 2 ∧
      (∃ x : Fin 3 → ZMod 5, x ≠ 0 ∧ MvPolynomial.eval x f = 0) ∧
      (let x₀ : Fin 3 → ZMod 5 := ![1, 2, 0]
      x₀ ≠ 0 ∧ MvPolynomial.eval x₀ f = 0) := by
  have h1 : (1 : ZMod 5) ≠ 0 := by decide
  have h05 : ((1 : ZMod 5) ^ 2 + 2 ^ 2 + 0 ^ 2 : ZMod 5) = 0 := by decide
  intro f
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hX0 : (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 3) (ZMod 5)).IsHomogeneous 2 := by
    simpa using (MvPolynomial.isHomogeneous_X (ZMod 5) (0 : Fin 3)).pow 2
  have hX1 : (MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 3) (ZMod 5)).IsHomogeneous 2 := by
    simpa using (MvPolynomial.isHomogeneous_X (ZMod 5) (1 : Fin 3)).pow 2
  have hX2 : (MvPolynomial.X 2 ^ 2 : MvPolynomial (Fin 3) (ZMod 5)).IsHomogeneous 2 := by
    simpa using (MvPolynomial.isHomogeneous_X (ZMod 5) (2 : Fin 3)).pow 2
  have hhom : f.IsHomogeneous 2 := (hX0.add hX1).add hX2
  refine ⟨hhom, ?_, ?_⟩
  · exact chevalleyWarning_single_homogeneous_exists_ne_zero (K := ZMod 5) 5 hhom
      (by norm_num) (by norm_num)
  · refine ⟨?_, ?_⟩
    · intro h
      have h0 : (![(1 : ZMod 5), 2, 0] : Fin 3 → ZMod 5) 0 = (0 : Fin 3 → ZMod 5) 0 :=
        congrFun h 0
      simp only [Matrix.cons_val_zero, Pi.zero_apply] at h0
      exact h1 h0
    · simpa [f] using h05

end ChevalleyWarning

/-! ### 3. Erdős–Ginzburg–Ziv zero-sum variants -/

section ErdosGinzburgZiv

/-- Congruence formulation of **Erdős–Ginzburg–Ziv** over `ℤ`:
`∑ i ∈ t, a i ≡ 0 [ZMOD n]`. -/
theorem erdosGinzburgZiv_modEq_zero {ι : Type*} (n : ℕ) (a : ι → ℤ)
    {s : Finset ι} (hs : 2 * n - 1 ≤ #s) :
    ∃ t ⊆ s, #t = n ∧ (∑ i ∈ t, a i) ≡ 0 [ZMOD n] := by
  obtain ⟨t, hts, hcard, hdvd⟩ := Int.erdos_ginzburg_ziv a hs
  refine ⟨t, hts, hcard, ?_⟩
  rw [Int.modEq_zero_iff_dvd]
  exact hdvd

/-- **Erdős–Ginzburg–Ziv theorem** indexed by `Fin (2 * n - 1)` for `n ≥ 1`. -/
theorem erdosGinzburgZiv_fin_zeroSum {n : ℕ} (hn : 1 ≤ n) (a : Fin (2 * n - 1) → ℤ) :
    ∃ t : Finset (Fin (2 * n - 1)), #t = n ∧ (n : ℤ) ∣ ∑ i ∈ t, a i := by
  have hs : 2 * n - 1 ≤ #(Finset.univ : Finset (Fin (2 * n - 1))) := by
    have : 1 ≤ 2 * n := by omega
    simp
  obtain ⟨t, _, ht_card, ht_dvd⟩ := Int.erdos_ginzburg_ziv a hs
  exact ⟨t, ht_card, ht_dvd⟩

/-- **Erdős–Ginzburg–Ziv theorem** over `ZMod n` indexed by `Fin (2 * n - 1)` for `n ≥ 1`. -/
theorem erdosGinzburgZiv_fin_zmod_zeroSum {n : ℕ} (hn : 1 ≤ n) (a : Fin (2 * n - 1) → ZMod n) :
    ∃ t : Finset (Fin (2 * n - 1)), #t = n ∧ ∑ i ∈ t, a i = 0 := by
  have hs : 2 * n - 1 ≤ #(Finset.univ : Finset (Fin (2 * n - 1))) := by
    have : 1 ≤ 2 * n := by omega
    simp
  obtain ⟨t, _, ht_card, ht_sum⟩ := ZMod.erdos_ginzburg_ziv a hs
  exact ⟨t, ht_card, ht_sum⟩

-- Concrete check for Erdős–Ginzburg–Ziv at `n = 4`.
example :
    let a : Fin 7 → ℤ := ![1, 2, 3, 5, 6, 7, 10]
    let t : Finset (Fin 7) := {0, 1, 2, 6}
    #t = 4 ∧ (4 : ℤ) ∣ ∑ i ∈ t, a i := by
  decide

end ErdosGinzburgZiv

/-! ### 4. Mann's theorem, Schnirelmann's inequality, and basis theorem -/

section MannSchnirelmann

private lemma addWithZero_eq_add_of_zero_mem {A B : Set ℕ}
    (hA : (0 : ℕ) ∈ A) (hB : (0 : ℕ) ∈ B) : Set.addWithZero A B = A + B := by
  rw [Set.addWithZero_def, Set.insert_eq_of_mem hA, Set.insert_eq_of_mem hB]

private lemma nsmulWithZero_eq_nsmul_of_zero_mem {A : Set ℕ}
    (hA : (0 : ℕ) ∈ A) (h : ℕ) : Set.nsmulWithZero A h = h • A := by
  rw [Set.nsmulWithZero_def, Set.insert_eq_of_mem hA]

/-- **Mann's theorem**: for `A, B : Set ℕ` containing `0`,
`min 1 (schnirelmannDensity A + schnirelmannDensity B) ≤ schnirelmannDensity (A + B)`. -/
theorem mann_schnirelmannDensity_sumset (A B : Set ℕ)
    [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)] [DecidablePred (· ∈ A + B)]
    (hA : (0 : ℕ) ∈ A) (hB : (0 : ℕ) ∈ B) :
    min 1 (schnirelmannDensity A + schnirelmannDensity B) ≤ schnirelmannDensity (A + B) := by
  classical
  have hmann := Set.le_schnirelmannDensity_addWithZero A B
  have hcongr : schnirelmannDensity (Set.addWithZero A B) = schnirelmannDensity (A + B) :=
    schnirelmannDensity_congr (addWithZero_eq_add_of_zero_mem hA hB)
  exact hmann.trans_eq hcongr

/-- **Schnirelmann's inequality** for sumsets containing `0`:
`σ(A) + σ(B) - σ(A) * σ(B) ≤ σ(A + B)`. -/
theorem schnirelmann_inequality_sumset (A B : Set ℕ)
    [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)] [DecidablePred (· ∈ A + B)]
    (hA : (0 : ℕ) ∈ A) (hB : (0 : ℕ) ∈ B) :
    schnirelmannDensity A + schnirelmannDensity B -
        schnirelmannDensity A * schnirelmannDensity B ≤
      schnirelmannDensity (A + B) := by
  classical
  have hsh := Set.shnirelmann_inequality A B
  have hcongr : schnirelmannDensity (Set.addWithZero A B) = schnirelmannDensity (A + B) :=
    schnirelmannDensity_congr (addWithZero_eq_add_of_zero_mem hA hB)
  exact hsh.trans_eq hcongr

/-- Multiplicative complement form of Schnirelmann's inequality for two sumsets containing `0`:
`1 - σ(A + B) ≤ (1 - σ(A)) * (1 - σ(B))`. -/
theorem schnirelmann_inequality_complement_two (A B : Set ℕ)
    [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)] [DecidablePred (· ∈ A + B)]
    (hA : (0 : ℕ) ∈ A) (hB : (0 : ℕ) ∈ B) :
    1 - schnirelmannDensity (A + B) ≤
      (1 - schnirelmannDensity A) * (1 - schnirelmannDensity B) := by
  have hsh := schnirelmann_inequality_sumset A B hA hB
  have hring :
      (1 - schnirelmannDensity A) * (1 - schnirelmannDensity B) =
        1 - (schnirelmannDensity A + schnirelmannDensity B -
          schnirelmannDensity A * schnirelmannDensity B) := by
    ring
  linarith

/-- Multiplicative complement form of Schnirelmann's inequality for `h • A` when `0 ∈ A`:
`1 - schnirelmannDensity (h • A) ≤ (1 - schnirelmannDensity A) ^ h`. -/
theorem one_sub_schnirelmannDensity_nsmul_le (A : Set ℕ) [DecidablePred (· ∈ A)] (h : ℕ)
    [DecidablePred (· ∈ h • A)] (hA : (0 : ℕ) ∈ A) :
    1 - schnirelmannDensity (h • A) ≤ (1 - schnirelmannDensity A) ^ h := by
  classical
  have hbd := Set.one_sub_schnirelmannDensity_nsmulWithZero_le A h
  have hcongr : schnirelmannDensity (Set.nsmulWithZero A h) = schnirelmannDensity (h • A) :=
    schnirelmannDensity_congr (nsmulWithZero_eq_nsmul_of_zero_mem hA h)
  linarith

/-- **Schnirelmann's basis theorem**: if `0 ∈ A` and `0 < schnirelmannDensity A`, then `A` is a
finite-order additive basis for `ℕ`, i.e., `∃ h : ℕ, 1 ≤ h ∧ (h • A : Set ℕ) = Set.univ`. -/
theorem schnirelmann_basis_theorem (A : Set ℕ) [DecidablePred (· ∈ A)]
    (hA : (0 : ℕ) ∈ A) (hpos : 0 < schnirelmannDensity A) :
    ∃ h : ℕ, 1 ≤ h ∧ (h • A : Set ℕ) = Set.univ := by
  obtain ⟨h, hh, huniv⟩ := Set.exists_nsmulWithZero_eq_univ_of_schnirelmannDensity_pos hpos
  refine ⟨h, hh, ?_⟩
  rwa [← nsmulWithZero_eq_nsmul_of_zero_mem hA h]

-- Odd integers check: `insert 0 (Set.ofPred Odd)` has density `2⁻¹` and covers `ℕ` in two sums.
example :
    let A : Set ℕ := insert 0 (Set.ofPred Odd)
    schnirelmannDensity A = 2⁻¹ ∧ A + A = Set.univ := by
  classical
  intro A
  have hdens : schnirelmannDensity A = 2⁻¹ := by
    rw [schnirelmannDensity_insert_zero, schnirelmannDensity_setOfPred_Odd]
  refine ⟨hdens, ?_⟩
  exact add_eq_univ_of_one_le_schirelmannDensity_add_schnirelmannDensity
    (Set.mem_insert 0 _) (Set.mem_insert 0 _) (by rw [hdens]; norm_num)

private lemma one_mem_modEq_one (m : ℕ) : (1 : ℕ) ∈ insert (0 : ℕ) {n : ℕ | n ≡ 1 [MOD m]} :=
  Set.mem_insert_of_mem 0 rfl

private lemma nsmul_modEq_one_of_pos (m : ℕ) :
    ∀ r : ℕ, (r : ℕ) ∈ r • insert (0 : ℕ) {n : ℕ | n ≡ 1 [MOD m]}
  | 0 => by simp
  | r + 1 => by
    rw [succ_nsmul]
    exact Set.add_mem_add (nsmul_modEq_one_of_pos m r) (one_mem_modEq_one m)

private lemma nsmul_modEq_one_subset {A : Set ℕ} (h0 : (0 : ℕ) ∈ A) {k m : ℕ} (hkm : k ≤ m) :
    k • A ⊆ m • A := by
  rw [← nsmulWithZero_eq_nsmul_of_zero_mem h0 k, ← nsmulWithZero_eq_nsmul_of_zero_mem h0 m]
  exact Set.nsmulWithZero_mono_nat A hkm

private lemma mul_add_one_mem_insert_zero_modeq_one (m q : ℕ) :
    m * q + 1 ∈ insert (0 : ℕ) {n : ℕ | n ≡ 1 [MOD m]} := by
  refine Set.mem_insert_of_mem 0 ?_
  change m * q + 1 ≡ 1 [MOD m]
  simp [Nat.ModEq]

private lemma mul_add_mem_nsmul_insert_zero_modeq_one {m q r : ℕ}
    (hr : 1 ≤ r) (hrm : r ≤ m) :
    m * q + r ∈ m • insert (0 : ℕ) {n : ℕ | n ≡ 1 [MOD m]} := by
  let A : Set ℕ := insert 0 {n : ℕ | n ≡ 1 [MOD m]}
  have h0 : (0 : ℕ) ∈ A := Set.mem_insert 0 _
  have ha : m * q + 1 ∈ A := mul_add_one_mem_insert_zero_modeq_one m q
  have hb : r - 1 ∈ (r - 1) • A := nsmul_modEq_one_of_pos m (r - 1)
  have hsum : (m * q + 1) + (r - 1) = m * q + r := by omega
  have hmem_r : m * q + r ∈ r • A := by
    have hr_eq : r = (r - 1) + 1 := (Nat.sub_add_cancel hr).symm
    rw [← hsum, hr_eq, succ_nsmul']
    exact Set.add_mem_add ha hb
  exact nsmul_modEq_one_subset h0 hrm hmem_r

private lemma modEq_one_nsmul_invariant (m : ℕ) :
    ∀ k : ℕ, ∀ x ∈ k • insert (0 : ℕ) {n : ℕ | n ≡ 1 [MOD m]},
      x = 0 ∨ ∃ t : ℕ, 1 ≤ t ∧ t ≤ k ∧ x ≡ t [MOD m]
  | 0, x, hx => by
    simp only [zero_nsmul, Set.mem_zero] at hx
    exact Or.inl hx
  | k + 1, x, hx => by
    rw [succ_nsmul'] at hx
    rcases Set.mem_add.mp hx with ⟨a, ha, y, hy, rfl⟩
    rcases Set.mem_insert_iff.mp ha with rfl | ha_mod
    · rw [zero_add]
      rcases modEq_one_nsmul_invariant m k y hy with rfl | ⟨t, ht1, htk, hyt⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨t, ht1, Nat.le_succ_of_le htk, hyt⟩
    · rcases modEq_one_nsmul_invariant m k y hy with rfl | ⟨t, ht1, htk, hyt⟩
      · rw [add_zero]
        exact Or.inr ⟨1, le_rfl, Nat.succ_pos k, ha_mod⟩
      · refine Or.inr ⟨t + 1, by omega, Nat.succ_le_succ htk, ?_⟩
        exact add_comm 1 t ▸ ha_mod.add hyt

/-- Exact basis-order theorem for modular arithmetic progressions:
for `m ≥ 1`, `A = insert 0 {n | n ≡ 1 [MOD m]}` satisfies `m • A = Set.univ`, and when `m ≥ 2`,
`m ∉ (m - 1) • A`, showing that `m` is the exact minimal basis order. -/
theorem nsmul_insert_zero_modeq_one_eq_univ_and_notMem {m : ℕ} (hm : 1 ≤ m) :
    let A : Set ℕ := insert 0 {n : ℕ | n ≡ 1 [MOD m]}
    m • A = Set.univ ∧ (2 ≤ m → m ∉ (m - 1) • A) := by
  intro A
  have h0 : (0 : ℕ) ∈ A := Set.mem_insert 0 _
  refine ⟨Set.eq_univ_of_forall fun n ↦ ?_, ?_⟩
  · -- Step 1: Every `n : ℕ` lies in `m • A` by dividing `n` by `m`.
    rcases eq_or_ne n 0 with rfl | hn0
    · exact nsmul_modEq_one_subset h0 (Nat.zero_le m) (by simp)
    · have hdiv : m * (n / m) + n % m = n := Nat.div_add_mod n m
      have hr_lt : n % m < m := Nat.mod_lt n hm
      rcases eq_or_ne (n % m) 0 with hr0 | hr_pos
      · rw [hr0, add_zero] at hdiv
        have hq_pos : 1 ≤ n / m := Nat.pos_of_ne_zero fun hq0 ↦ by
          rw [hq0, mul_zero] at hdiv
          exact hn0 hdiv.symm
        have heq : m * (n / m - 1) + m = n := by
          have h1 : m * (n / m - 1) + m = m * (n / m) := by
            conv_rhs => rw [← Nat.sub_add_cancel hq_pos]
            rw [mul_add, mul_one]
          omega
        exact heq ▸ mul_add_mem_nsmul_insert_zero_modeq_one hm le_rfl
      · exact hdiv ▸ mul_add_mem_nsmul_insert_zero_modeq_one (Nat.pos_of_ne_zero hr_pos) hr_lt.le
  · -- Step 2: When `m ≥ 2`, `m ∉ (m - 1) • A` by residue tracking modulo `m`.
    intro hm2 hmem
    rcases modEq_one_nsmul_invariant m (m - 1) m hmem with hm0 | ⟨t, ht1, htm, hmt⟩
    · omega
    · have ht0 : t ≡ 0 [MOD m] :=
        hmt.symm.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl)
      have hle : m ≤ t := Nat.le_of_dvd ht1 (Nat.modEq_zero_iff_dvd.mp ht0)
      omega

end MannSchnirelmann

end PaperLib.NumberTheory.Additive

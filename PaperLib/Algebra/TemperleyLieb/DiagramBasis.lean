/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Algebra.BrauerAlgebra.Monoidal
public import PaperLib.Algebra.TemperleyLieb.JonesWenzlExpansion
public import TauCeti.Algebra.TemperleyLieb.SingleClasp

import PaperLib.Combinatorics.Enumerative.PlanarMatching.Nesting
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.FiniteType
import TauCeti.Combinatorics.PlanarMatching.HalfDiagram

/-!
# Catalan Diagram Basis and All-Strand Planar Brauer Isomorphism for Temperley–Lieb Algebras

This module establishes the fundamental all-strand structure theorem for the Temperley–Lieb algebra
`TauCeti.TemperleyLieb R δ n`: over every commutative ring `R` and for every loop parameter `δ : R`
and strand count `n : ℕ`, the canonical homomorphism `PaperLib.BrauerAlgebra.temperleyLiebToPlanar`
is an `R`-algebra isomorphism onto `PaperLib.BrauerAlgebra.planarSubalgebra R δ n`, and
`TemperleyLieb R δ n` is a finitely generated free `R`-module of Catalan rank `catalan n` with
canonical diagram, cap-form planar-matching, and standard reduced-monomial bases.

## Main declarations

* `TemperleyLieb.insertArc`, `TemperleyLieb.contract_insertArc`,
  `TemperleyLieb.insertArc_contract`, `TemperleyLieb.insertArc_eq_iff`,
  `TemperleyLieb.exists_val_eq_succ_of_le`: adjacent-arc insertion inverse to `contract`
  and pigeonhole existence of an innermost consecutive arc in `{0, …, n + 1}` on `2n + 2` points.
* `TemperleyLieb.singleRightCup`, `TemperleyLieb.singleRightCup_succ_mul_e`,
  `TemperleyLieb.singleRightCupDiagram`: single right-cup generator words
  `e_{n-1} ⋯ e_a` (`1` at `a = n`) and their planar Brauer diagrams.
* `TemperleyLieb.strandIncl_of_mul_singleRightCup`,
  `TemperleyLieb.middleLoopCount_addStrand_singleRightCupDiagram`,
  `TemperleyLieb.composeDiagram_addStrand_singleRightCupDiagram`,
  `TemperleyLieb.temperleyLiebToPlanar_surjective`: loop-free right multiplication by
  `singleRightCup` in `BrauerAlgebra` realizing `insertArc` on planar matchings, and surjectivity
  of `temperleyLiebToPlanar` over any commutative semiring.
* `TemperleyLieb.card_reducedMonomial_eq_catalan`:
  `Fintype.card (TauCeti.TemperleyLieb.ReducedMonomial m) = catalan (m + 1)` via half-diagram
  ballot counts `halfCount (s + 1 + r) (s + 1 - r)`.
* `TemperleyLieb.temperleyLiebToPlanar_bijective`,
  `TemperleyLieb.temperleyLiebAlgEquivPlanar`,
  `TemperleyLieb.temperleyLiebToBrauer_injective`: all-strand planar Brauer isomorphism and
  faithfulness of `temperleyLiebToBrauer` over every commutative ring.
* `TemperleyLieb.diagramBasis`, `TemperleyLieb.diagramCoeff`,
  `TemperleyLieb.capformBasis`, `TemperleyLieb.capformCoeff`,
  `TemperleyLieb.strandIncl_capformBasis_mul_singleRightCup`,
  `TemperleyLieb.reducedMonomialBasis`, `TemperleyLieb.finrank_eq_catalan`,
  `TemperleyLieb.e_ne_zero`: canonical planar-diagram, cap-form, and reduced-monomial bases,
  Catalan rank formula, and non-vanishing of all generators `e δ i`.
-/

public section

namespace TemperleyLieb

open Equiv Finset TauCeti

/-! ### 1. Adjacent-arc insertion and innermost-cap pigeonhole on planar matchings -/

section InsertArc
open TauCeti.PlanarMatching PaperLib.PlanarMatching
variable {k : ℕ}

private def insertArcFun (a : Fin (k + 1)) (x : PlanarMatching k) : Fin (k + 2) → Fin (k + 2) :=
  a.castSucc.insertNth a.succ
    (a.insertNth a.castSucc fun i ↦ a.castSucc.succAbove (a.succAbove (x.1.val i)))

private theorem castSucc_succAbove_self (a : Fin (k + 1)) :
    a.castSucc.succAbove a = a.succ :=
  Fin.succAbove_of_le_castSucc a.castSucc a le_rfl

private theorem insertArcFun_castSucc (a : Fin (k + 1)) (x : PlanarMatching k) :
    insertArcFun a x a.castSucc = a.succ := by
  simp [insertArcFun]

private theorem insertArcFun_succ (a : Fin (k + 1)) (x : PlanarMatching k) :
    insertArcFun a x a.succ = a.castSucc := by
  rw [← castSucc_succAbove_self a, insertArcFun, Fin.insertNth_apply_succAbove,
    Fin.insertNth_apply_same]

private theorem insertArcFun_succAbove_succAbove (a : Fin (k + 1)) (x : PlanarMatching k)
    (i : Fin k) :
    insertArcFun a x (a.castSucc.succAbove (a.succAbove i)) =
      a.castSucc.succAbove (a.succAbove (x.1.val i)) := by
  simp [insertArcFun]

private theorem val_succAbove_succAbove (a : Fin (k + 1)) (i : Fin k) :
    (a.castSucc.succAbove (a.succAbove i) : ℕ) =
      if (i : ℕ) < (a : ℕ) then (i : ℕ) else (i : ℕ) + 2 := by
  split_ifs with h
  · have h' : i.castSucc < a := Fin.lt_def.mpr h
    rw [Fin.succAbove_of_castSucc_lt a i h', Fin.succAbove_of_castSucc_lt a.castSucc i.castSucc h']
    simp
  · have h' : a ≤ i.castSucc := Fin.le_def.mpr (by simp; omega)
    rw [Fin.succAbove_of_le_castSucc a i h',
      Fin.succAbove_of_le_castSucc a.castSucc i.succ (Fin.le_def.mpr (by simp; omega))]
    simp

private theorem succAbove_succAbove_ne_castSucc (a : Fin (k + 1)) (i : Fin k) :
    a.castSucc.succAbove (a.succAbove i) ≠ a.castSucc :=
  Fin.succAbove_ne a.castSucc _

private theorem succAbove_succAbove_ne_succ (a : Fin (k + 1)) (i : Fin k) :
    a.castSucc.succAbove (a.succAbove i) ≠ a.succ := by
  rw [← castSucc_succAbove_self a]
  exact Fin.succAbove_right_injective.ne (Fin.succAbove_ne a i)

private theorem insertArcFun_involutive (a : Fin (k + 1)) (x : PlanarMatching k) :
    Function.Involutive (insertArcFun a x) := fun z ↦
  a.castSucc.succAboveCases (by rw [insertArcFun_castSucc, insertArcFun_succ])
    (fun u ↦ a.succAboveCases
      (by rw [castSucc_succAbove_self, insertArcFun_succ, insertArcFun_castSucc])
      (fun i ↦ by
        rw [insertArcFun_succAbove_succAbove, insertArcFun_succAbove_succAbove, x.1.apply_apply]) u)
    z

private theorem insertArcFun_ne (a : Fin (k + 1)) (x : PlanarMatching k) (z : Fin (k + 2)) :
    insertArcFun a x z ≠ z :=
  a.castSucc.succAboveCases (by rw [insertArcFun_castSucc]; exact Fin.castSucc_lt_succ.ne')
    (fun u ↦ a.succAboveCases
      (by rw [castSucc_succAbove_self, insertArcFun_succ]; exact Fin.castSucc_lt_succ.ne)
      (fun i ↦ by
        rw [insertArcFun_succAbove_succAbove]
        exact fun h ↦
          x.1.apply_ne i (Fin.succAbove_right_injective (Fin.succAbove_right_injective h))) u) z

private theorem isNoncrossingMatching_insertArc (a : Fin (k + 1)) (x : PlanarMatching k) :
    (PerfectMatching.ofInvolutive (insertArcFun_involutive a x)
      (insertArcFun_ne a x)).val.IsNoncrossingMatching := by
  rw [Perm.isNoncrossingMatching_iff]
  have hmono : StrictMono fun i : Fin k ↦ a.castSucc.succAbove (a.succAbove i) :=
    (Fin.strictMono_succAbove a.castSucc).comp (Fin.strictMono_succAbove a)
  intro u v; simp only [PerfectMatching.ofInvolutive_apply]
  refine a.castSucc.succAboveCases
    (fun huv hvu _ ↦ by
      rw [insertArcFun_castSucc] at hvu
      have : (a : ℕ) < (v : ℕ) := huv; have : (v : ℕ) < (a : ℕ) + 1 := hvu; omega)
    (fun u₀ ↦ a.succAboveCases
      (fun huv hvu _ ↦ by
        rw [castSucc_succAbove_self, insertArcFun_succ] at hvu
        exact absurd (huv.trans hvu)
          (by rw [castSucc_succAbove_self]; exact Fin.castSucc_lt_succ.not_gt))
      (fun i ↦ a.castSucc.succAboveCases
        (fun _ hvu hlt ↦ by
          rw [insertArcFun_succAbove_succAbove] at hvu hlt; rw [insertArcFun_castSucc] at hlt
          have : (a : ℕ) < (a.castSucc.succAbove (a.succAbove (x.1.val i)) : ℕ) := hvu
          have : (a.castSucc.succAbove (a.succAbove (x.1.val i)) : ℕ) < (a : ℕ) + 1 := hlt
          omega)
        (fun v₀ ↦ a.succAboveCases
          (fun _ hvu hlt ↦ by
            rw [insertArcFun_succAbove_succAbove] at hvu hlt
            rw [castSucc_succAbove_self, insertArcFun_succ] at hlt
            exact absurd (hvu.trans hlt)
              (by rw [castSucc_succAbove_self]; exact Fin.castSucc_lt_succ.not_gt))
          (fun j huv hvu hlt ↦ by
            rw [insertArcFun_succAbove_succAbove] at hvu hlt
            rw [insertArcFun_succAbove_succAbove] at hlt
            exact Perm.isNoncrossingMatching_iff.mp x.2
              (hmono.lt_iff_lt.mp huv) (hmono.lt_iff_lt.mp hvu) (hmono.lt_iff_lt.mp hlt)) v₀) v)
      u₀) u

/-- **Adjacent-arc insertion** on planar matchings: given `a : Fin (k + 1)` and
`x : PlanarMatching k`, `insertArc a x` is the planar matching on `k + 2` boundary points pairing
`a.castSucc` with `a.succ` and transporting every arc `{i, x i}` along
`a.castSucc.succAbove ∘ a.succAbove`. -/
def insertArc (a : Fin (k + 1)) (x : PlanarMatching k) : PlanarMatching (k + 2) :=
  ⟨PerfectMatching.ofInvolutive (insertArcFun_involutive a x) (insertArcFun_ne a x),
    isNoncrossingMatching_insertArc a x⟩

/-- Definitional formula for the partner map of `TemperleyLieb.insertArc`. -/
theorem insertArc_def (a : Fin (k + 1)) (x : PlanarMatching k) (z : Fin (k + 2)) :
    (insertArc a x).1.val z =
      Fin.insertNth (α := fun _ ↦ Fin (k + 2)) a.castSucc a.succ
        (Fin.insertNth (α := fun _ ↦ Fin (k + 2)) a a.castSucc
          fun i ↦ a.castSucc.succAbove (a.succAbove (x.1.val i))) z :=
  PerfectMatching.ofInvolutive_apply _ _ z

/-- `insertArc a x` pairs `a.castSucc` with `a.succ`. -/
@[simp, grind =]
theorem insertArc_castSucc (a : Fin (k + 1)) (x : PlanarMatching k) :
    (insertArc a x).1.val a.castSucc = a.succ := by rw [insertArc_def, Fin.insertNth_apply_same]

/-- `insertArc a x` pairs `a.succ` with `a.castSucc`. -/
@[simp, grind =]
theorem insertArc_succ (a : Fin (k + 1)) (x : PlanarMatching k) :
    (insertArc a x).1.val a.succ = a.castSucc := by
  rw [insertArc_def, ← castSucc_succAbove_self a, Fin.insertNth_apply_succAbove,
    Fin.insertNth_apply_same]

/-- Away from `a.castSucc` and `a.succ`, `insertArc a x` transports `x` along
`a.castSucc.succAbove ∘ a.succAbove`. -/
@[simp, grind =]
theorem insertArc_succAbove_succAbove (a : Fin (k + 1)) (x : PlanarMatching k) (i : Fin k) :
    (insertArc a x).1.val (a.castSucc.succAbove (a.succAbove i)) =
      a.castSucc.succAbove (a.succAbove (x.1.val i)) := by
  rw [insertArc_def, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]

/-- Contracting `(a, a + 1)` in `insertArc a x` recovers `x`. -/
@[simp, grind =]
theorem contract_insertArc (a : Fin (k + 1)) (x : PlanarMatching k) :
    (insertArc a x).contract a = x := by
  refine PlanarMatching.ext fun i ↦ Fin.succAbove_right_injective (p := a) <|
    Fin.succAbove_right_injective (p := a.castSucc) ?_
  rw [succAbove_succAbove_contract_val, insertArc_succAbove_succAbove,
    ite_eq_right (succAbove_succAbove_ne_castSucc a (x.1.val i)),
    ite_eq_right (succAbove_succAbove_ne_succ a (x.1.val i))]

/-- Reinserting the consecutive arc `(a, a + 1)` after contracting `a` recovers `y` whenever `y`
joins `a.castSucc` to `a.succ`. -/
theorem insertArc_contract {y : PlanarMatching (k + 2)} {a : Fin (k + 1)}
    (h : y.1.val a.castSucc = a.succ) : insertArc a (y.contract a) = y := by
  refine PlanarMatching.ext fun z ↦ a.castSucc.succAboveCases (by rw [insertArc_castSucc, h])
    (fun u ↦ a.succAboveCases
      (by rw [castSucc_succAbove_self, insertArc_succ, y.1.apply_eq_of_apply_eq h])
      (fun i ↦ ?_) u) z
  have hne₁ : y.1.val (a.castSucc.succAbove (a.succAbove i)) ≠ a.castSucc := fun hc ↦
    succAbove_succAbove_ne_succ a i (by rw [← y.1.apply_eq_of_apply_eq hc, h])
  have hne₂ : y.1.val (a.castSucc.succAbove (a.succAbove i)) ≠ a.succ := fun hc ↦
    succAbove_succAbove_ne_castSucc a i (by rw [← y.1.apply_eq_of_apply_eq hc, ← h,
      y.1.apply_apply])
  rw [insertArc_succAbove_succAbove, succAbove_succAbove_contract_val,
    ite_eq_right hne₁, ite_eq_right hne₂]

/-- Adjacent-arc insertion `insertArc a` is injective. -/
theorem insertArc_injective (a : Fin (k + 1)) : Function.Injective (insertArc (k := k) a) :=
  fun _ _ h ↦ by simpa using congrArg (·.contract a) h

/-- `insertArc a x` equals `y` if and only if `y` joins `a.castSucc` to `a.succ` and contracts at
`a` to `x`. -/
theorem insertArc_eq_iff {a : Fin (k + 1)} {x : PlanarMatching k} {y : PlanarMatching (k + 2)} :
    insertArc a x = y ↔ y.1.val a.castSucc = a.succ ∧ y.contract a = x := by
  refine ⟨?_, fun ⟨h, hx⟩ ↦ hx ▸ insertArc_contract h⟩
  rintro rfl; exact ⟨insertArc_castSucc a x, contract_insertArc a x⟩

/-- **Left-half innermost-cap lemma**: every planar matching on `(n + 1) + (n + 1)` boundary points
admits at least one consecutive arc `{a, a + 1}` with `0 ≤ a ≤ n` (`a : Fin (n + 1)`). -/
theorem exists_val_eq_succ_of_le (n : ℕ) (x : PlanarMatching ((n + 1) + (n + 1))) :
    ∃ a : Fin (n + 1), x.1.val ⟨a.val, by omega⟩ = ⟨a.val + 1, by omega⟩ := by
  let top : Fin ((n + 1) + (n + 1)) := ⟨n + 1, by omega⟩
  let B : Finset (Fin ((n + 1) + (n + 1))) := Finset.Iic top
  let S : Finset (Fin ((n + 1) + (n + 1))) := B.filter fun u ↦ x.1.val u ∈ B
  have hB_card : B.card = n + 2 := Fin.card_Iic top
  have hBc_card : Bᶜ.card = n := by
    have htot := Finset.card_add_card_compl B; rw [hB_card, Fintype.card_fin] at htot; omega
  have hS : S.Nonempty := by
    by_contra hS_empty
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hS_empty
    have := Finset.card_le_card_of_injOn x.1.val
      (fun u hu ↦ Finset.mem_compl.mpr (hS_empty hu)) x.1.val.injective.injOn
    omega
  obtain ⟨u, huS, hmin⟩ :=
    Finset.exists_min_image S (fun u ↦ (rightEnd x u : ℕ) - (leftEnd x u : ℕ)) hS
  have huB : (u : ℕ) ≤ n + 1 ∧ (x.1.val u : ℕ) ≤ n + 1 := by
    simpa only [S, B, Finset.mem_filter, Finset.mem_Iic, Fin.le_def] using huS
  have hr_le : (rightEnd x u : ℕ) ≤ n + 1 := by
    rw [rightEnd_def, Fin.val_max]; exact max_le huB.1 huB.2
  have hlr : (leftEnd x u : ℕ) < (rightEnd x u : ℕ) := leftEnd_lt_rightEnd x u
  have hconsec : (rightEnd x u : ℕ) = (leftEnd x u : ℕ) + 1 := by
    by_contra hne
    let v : Fin ((n + 1) + (n + 1)) := ⟨(leftEnd x u : ℕ) + 1, by omega⟩
    obtain ⟨hlt_l, hlt_r⟩ := encloses_iff.mp (encloses_iff_mem_Ioo.mpr
      ⟨Fin.lt_def.mpr (show (leftEnd x u : ℕ) < (v : ℕ) by dsimp [v]; omega),
        Fin.lt_def.mpr (show (v : ℕ) < (rightEnd x u : ℕ) by dsimp [v]; omega)⟩)
    have hv_le : (v : ℕ) ≤ (rightEnd x v : ℕ) := self_le_rightEnd x v
    have hxv_le : (x.1.val v : ℕ) ≤ (rightEnd x v : ℕ) := by
      rw [← rightEnd_apply x v]; exact self_le_rightEnd x (x.1.val v)
    have : (leftEnd x u : ℕ) < (leftEnd x v : ℕ) := hlt_l
    have : (rightEnd x v : ℕ) < (rightEnd x u : ℕ) := hlt_r
    have hvS : v ∈ S := by
      simp only [S, B, Finset.mem_filter, Finset.mem_Iic, Fin.le_def, top]; omega
    have := hmin v hvS; omega
  have hl_eq : (⟨(leftEnd x u : ℕ), by omega⟩ : Fin ((n + 1) + (n + 1))) = leftEnd x u :=
    Fin.ext rfl
  have hr_eq : rightEnd x u = ⟨(leftEnd x u : ℕ) + 1, by omega⟩ := Fin.ext hconsec
  exact ⟨⟨(leftEnd x u : ℕ), by omega⟩, by rw [hl_eq, val_leftEnd x u, hr_eq]⟩

end InsertArc

/-! ### 2. Single right-cup words and loop-free planar Brauer action -/

section SingleRightCup
open TauCeti.TemperleyLieb
variable {R : Type*} [CommSemiring R]

/-- **Single right-cup word** in `TemperleyLieb R δ (n + 1)` indexed by `a : Fin (n + 1)`: equals
`1` at `a = Fin.last n`, and equals the descending generator word `e_{n-1} ⋯ e_a` when
`a < Fin.last n` (`n = m + 1`). -/
def singleRightCup (δ : R) : (n : ℕ) → Fin (n + 1) → TemperleyLieb R δ (n + 1)
  | 0, _ => 1
  | m + 1, a => Fin.lastCases 1 (fun j : Fin (m + 1) ↦ descendingWord δ m j) a

/-- On one strand (`n = 0`), `singleRightCup δ 0 a` is `1`. -/
@[simp, grind =]
theorem singleRightCup_zero (δ : R) (a : Fin 1) : singleRightCup δ 0 a = 1 := by rfl

/-- At the last index `Fin.last n`, `singleRightCup δ n (Fin.last n)` is `1`. -/
@[simp, grind =]
theorem singleRightCup_last (δ : R) (n : ℕ) : singleRightCup δ n (Fin.last n) = 1 := by
  cases n <;> simp [singleRightCup]

/-- For `j : Fin (m + 1)`, `singleRightCup δ (m + 1) j.castSucc` is `descendingWord δ m j`. -/
@[simp, grind =]
theorem singleRightCup_castSucc (δ : R) (m : ℕ) (j : Fin (m + 1)) :
    singleRightCup δ (m + 1) j.castSucc = descendingWord δ m j := by simp [singleRightCup]

private theorem aug_descendingWord (δ : R) :
    ∀ (m : ℕ) (j : Fin (m + 1)), aug (descendingWord δ m j) = 0
  | 0, j => by fin_cases j; simp
  | m + 1, j => by
    induction j using Fin.lastCases with
    | last => simp
    | cast k => simp [aug_descendingWord δ m k]

/-- Augmentation of `singleRightCup δ n a`: `1` at `a = Fin.last n` and `0` otherwise. -/
@[simp, grind =]
theorem aug_singleRightCup (δ : R) (n : ℕ) (a : Fin (n + 1)) :
    aug (singleRightCup δ n a) = if a = Fin.last n then 1 else 0 := by
  cases n with
  | zero => fin_cases a; simp
  | succ m =>
    induction a using Fin.lastCases with
    | last => simp
    | cast j => simp [Fin.castSucc_ne_last, aug_descendingWord]

/-- Prepending the rightmost generator `e δ (Fin.last n)` to `strandIncl (singleRightCup δ n a)`
produces `singleRightCup δ (n + 1) a.castSucc`. -/
theorem e_last_mul_strandIncl_singleRightCup (δ : R) (n : ℕ) (a : Fin (n + 1)) :
    e δ (Fin.last n) * strandIncl (singleRightCup δ n a) = singleRightCup δ (n + 1) a.castSucc := by
  cases n with
  | zero =>
    fin_cases a
    change e δ (Fin.last 0) * strandIncl (1 : TemperleyLieb R δ 1) =
      singleRightCup δ 1 (0 : Fin 1).castSucc
    simp only [map_one, mul_one, singleRightCup_castSucc, descendingWord_zero]; rfl
  | succ m =>
    induction a using Fin.lastCases with
    | last => simp
    | cast j => simp

/-- Right-multiplying `singleRightCup δ (m + 1) j.succ` by `e δ j` steps the bottom-cup index down
to `j.castSucc`. -/
theorem singleRightCup_succ_mul_e (δ : R) :
    ∀ (m : ℕ) (j : Fin (m + 1)),
      singleRightCup δ (m + 1) j.succ * e δ j = singleRightCup δ (m + 1) j.castSucc
  | 0, j => by
    fin_cases j
    change singleRightCup δ 1 (Fin.last 1) * e δ 0 = singleRightCup δ 1 (0 : Fin 1).castSucc
    simp only [singleRightCup_last, one_mul, singleRightCup_castSucc, descendingWord_zero]
  | m + 1, j => by
    induction j using Fin.lastCases with
    | last =>
      change singleRightCup δ (m + 2) (Fin.last (m + 2)) * e δ (Fin.last (m + 1)) =
        singleRightCup δ (m + 2) (Fin.last (m + 1)).castSucc
      simp
    | cast k =>
      rw [Fin.succ_castSucc, ← e_last_mul_strandIncl_singleRightCup, ← strandIncl_e, mul_assoc,
        ← map_mul, singleRightCup_succ_mul_e δ m k, e_last_mul_strandIncl_singleRightCup]

end SingleRightCup

section SingleRightCupDiagram

/-- The planar Brauer diagram on `n + 1` strands corresponding to `singleRightCup`: obtained by
inserting an adjacent arc at `(a, a + 1)` into the fully nested matching `PlanarMatching.nested n`
and transporting to `BrauerDiagram (n + 1)`. -/
def singleRightCupDiagram (n : ℕ) (a : Fin (n + 1)) : BrauerDiagram (n + 1) :=
  (PlanarMatching.brauerDiagramEquiv (n + 1)
    (PlanarMatching.cast (by omega)
      (insertArc ⟨a.val, by omega⟩ (PlanarMatching.nested n)))).1

/-- Unfolding formula for `TemperleyLieb.singleRightCupDiagram`. -/
theorem singleRightCupDiagram_def (n : ℕ) (a : Fin (n + 1)) :
    singleRightCupDiagram n a =
      (PlanarMatching.brauerDiagramEquiv (n + 1)
        (PlanarMatching.cast (by omega)
          (insertArc ⟨a.val, by omega⟩ (PlanarMatching.nested n)))).1 := by rfl

/-- Every `singleRightCupDiagram n a` is a planar Brauer diagram. -/
@[simp]
theorem isPlanar_singleRightCupDiagram (n : ℕ) (a : Fin (n + 1)) :
    (singleRightCupDiagram n a).IsPlanar := (PlanarMatching.brauerDiagramEquiv (n + 1) _).2

end SingleRightCupDiagram

section InsertArcStack
open TauCeti.BrauerDiagram PaperLib.BrauerDiagram

private theorem finSumFinRevEquiv_brauerDiagramEquiv_val {k : ℕ} (x : PlanarMatching (k + k))
    (w : Fin k ⊕ Fin k) :
    finSumFinRevEquiv k k (k + k) rfl ((PlanarMatching.brauerDiagramEquiv k x).1.val w) =
      x.1.val (finSumFinRevEquiv k k (k + k) rfl w) := by
  rw [PlanarMatching.coe_brauerDiagramEquiv_apply, PerfectMatching.congr_val_apply,
    Equiv.symm_symm, Equiv.apply_symm_apply]

private theorem brauerDiagramEquiv_nested (n : ℕ) :
    (PlanarMatching.brauerDiagramEquiv n (PlanarMatching.nested n)).1 = permToBrauer 1 := by
  refine Subtype.ext (Equiv.ext fun w ↦ (finSumFinRevEquiv n n (n + n) rfl).injective ?_)
  rw [finSumFinRevEquiv_brauerDiagramEquiv_val, PlanarMatching.nested_val, Fin.revPerm_apply,
    ← finSumFinRevEquiv_swap]
  rcases w with i | j <;> simp [Equiv.Perm.one_def]

private def insNat (a q : ℕ) : ℕ := if q < a then q else q + 2

private theorem insNat_lt {n : ℕ} (a : ℕ) {q : ℕ} (hq : q < n + n) :
    insNat a q < (n + 1) + (n + 1) := by simp only [insNat]; split_ifs <;> omega

private def pvNat {k : ℕ} (x : PlanarMatching k) (q : ℕ) : ℕ :=
  if h : q < k then (x.1.val ⟨q, h⟩ : ℕ) else q

private theorem pvNat_of_lt {k : ℕ} (x : PlanarMatching k) {q : ℕ} (h : q < k) :
    pvNat x q = (x.1.val ⟨q, h⟩ : ℕ) := by simp [pvNat, h]

private theorem val_insertArc_cast_ccw (n : ℕ) (x : PlanarMatching (n + n)) (a : Fin (n + 1))
    (z : Fin ((n + 1) + (n + 1))) :
    ((PlanarMatching.cast (by omega : n + n + 2 = (n + 1) + (n + 1))
        (insertArc ⟨a.val, by omega⟩ x)).1.val z : ℕ) =
      if (z : ℕ) = a.val then a.val + 1
      else if (z : ℕ) = a.val + 1 then a.val
      else insNat a.val (pvNat x (if (z : ℕ) < a.val then (z : ℕ) else (z : ℕ) - 2)) := by
  have hz_lt := z.isLt; have ha_lt := a.isLt
  let a' : Fin (n + n + 1) := ⟨a.val, by omega⟩
  let hc : n + n + 2 = (n + 1) + (n + 1) := by omega
  let z₀ : Fin (n + n + 2) := Fin.cast hc.symm z
  have hLHS : ((PlanarMatching.cast hc (insertArc a' x)).1.val z : ℕ) =
      ((insertArc a' x).1.val z₀ : ℕ) := by
    rw [PlanarMatching.coe_cast_apply, PerfectMatching.congr_val_apply]; rfl
  rw [hLHS]
  by_cases h1 : (z : ℕ) = a.val
  · rw [ite_eq_left h1, show z₀ = a'.castSucc from Fin.ext h1, insertArc_castSucc]
    rfl
  rw [ite_eq_right h1]
  by_cases h2 : (z : ℕ) = a.val + 1
  · rw [ite_eq_left h2, show z₀ = a'.succ from Fin.ext h2, insertArc_succ]; rfl
  rw [ite_eq_right h2]
  by_cases hlt : (z : ℕ) < a.val
  · have hidx_lt : (z : ℕ) < n + n := by omega
    let i : Fin (n + n) := ⟨z.val, hidx_lt⟩
    have hz₀ : z₀ = a'.castSucc.succAbove (a'.succAbove i) := by
      apply Fin.ext; rw [val_succAbove_succAbove]
      change (z : ℕ) = if (i : ℕ) < a.val then (i : ℕ) else (i : ℕ) + 2
      rw [ite_eq_left hlt]
    rw [hz₀, insertArc_succAbove_succAbove, val_succAbove_succAbove,
      ite_eq_left hlt, pvNat_of_lt x hidx_lt]
    rfl
  · have hidx_lt : (z : ℕ) - 2 < n + n := by omega
    let i : Fin (n + n) := ⟨(z : ℕ) - 2, hidx_lt⟩
    have hz₀ : z₀ = a'.castSucc.succAbove (a'.succAbove i) := by
      apply Fin.ext; rw [val_succAbove_succAbove]
      change (z : ℕ) = if (i : ℕ) < a.val then (i : ℕ) else (i : ℕ) + 2
      rw [ite_eq_right (by dsimp [i]; omega)]; dsimp [i]; omega
    rw [hz₀, insertArc_succAbove_succAbove, val_succAbove_succAbove,
      ite_eq_right hlt, pvNat_of_lt x hidx_lt]
    rfl

private theorem ccw_insertArcDiagram_val (n : ℕ) (x : PlanarMatching (n + n)) (a : Fin (n + 1))
    (w : Fin (n + 1) ⊕ Fin (n + 1)) :
    (finSumFinRevEquiv (n + 1) (n + 1) ((n + 1) + (n + 1)) rfl
      ((PlanarMatching.brauerDiagramEquiv (n + 1)
        (PlanarMatching.cast (by omega : n + n + 2 = (n + 1) + (n + 1))
          (insertArc ⟨a.val, by omega⟩ x))).1.val w) : ℕ) =
      ((PlanarMatching.cast (by omega : n + n + 2 = (n + 1) + (n + 1))
        (insertArc ⟨a.val, by omega⟩ x)).1.val
          (finSumFinRevEquiv (n + 1) (n + 1) ((n + 1) + (n + 1)) rfl w) : ℕ) :=
  congrArg Fin.val (finSumFinRevEquiv_brauerDiagramEquiv_val _ w)

private theorem insertArcDiagram_last (n : ℕ) (x : PlanarMatching (n + n)) :
    (PlanarMatching.brauerDiagramEquiv (n + 1)
      (PlanarMatching.cast (by omega : n + n + 2 = (n + 1) + (n + 1))
        (insertArc ⟨(Fin.last n).val, by omega⟩ x))).1 =
      PaperLib.BrauerDiagram.addStrand (PlanarMatching.brauerDiagramEquiv n x).1 := by
  set e₁ := finSumFinRevEquiv (n + 1) (n + 1) ((n + 1) + (n + 1)) rfl
  set e₀ := finSumFinRevEquiv n n (n + n) rfl
  have hmap_ccw : ∀ y : Fin n ⊕ Fin n,
      (e₁ (Sum.map Fin.castSucc Fin.castSucc y) : ℕ) = insNat n (e₀ y : ℕ) := fun y ↦ by
    rcases y with i | j
    · simp [e₁, e₀, insNat, i.isLt]
    · have := j.isLt
      simp only [e₁, e₀, Sum.map_inr, finSumFinRevEquiv_inr_val, Fin.val_castSucc, insNat]
      split_ifs <;> omega
  refine Subtype.ext (Equiv.ext fun w ↦ e₁.injective (Fin.ext ?_))
  rw [ccw_insertArcDiagram_val, val_insertArc_cast_ccw]
  rcases w with i | j
  · induction i using Fin.lastCases with
    | last => rw [addStrand_val_inl_last]; simp [e₁]
    | cast i₀ =>
      have hi₀ := i₀.isLt
      rw [addStrand_val_inl_castSucc, hmap_ccw ((PlanarMatching.brauerDiagramEquiv n x).1.val _),
        show (e₁ (Sum.inl i₀.castSucc) : ℕ) = i₀.val by simp [e₁]]
      simp only [Fin.val_last, show i₀.val ≠ n by omega, show i₀.val ≠ n + 1 by omega, ↓reduceIte,
        hi₀, pvNat_of_lt x (show i₀.val < n + n by omega)]
      rw [show (⟨i₀.val, by omega⟩ : Fin (n + n)) = e₀ (Sum.inl i₀) from Fin.ext (by simp [e₀])]
      exact congrArg (insNat n ∘ Fin.val) (finSumFinRevEquiv_brauerDiagramEquiv_val x _).symm
  · induction j using Fin.lastCases with
    | last =>
      rw [addStrand_val_inr_last, show (e₁ (Sum.inr (Fin.last n)) : ℕ) = n + 1 by simp [e₁]]
      simp [e₁]
    | cast j₀ =>
      have hj₀ := j₀.isLt
      rw [addStrand_val_inr_castSucc, hmap_ccw ((PlanarMatching.brauerDiagramEquiv n x).1.val _),
        show (e₁ (Sum.inr j₀.castSucc) : ℕ) = (n + 1) + (n - j₀.val) by simp [e₁]]
      simp only [Fin.val_last, show (n + 1) + (n - j₀.val) ≠ n by omega,
        show (n + 1) + (n - j₀.val) ≠ n + 1 by omega,
        show ¬ (n + 1) + (n - j₀.val) < n by omega, ↓reduceIte,
        pvNat_of_lt x (show (n + 1) + (n - j₀.val) - 2 < n + n by omega)]
      rw [show (⟨(n + 1) + (n - j₀.val) - 2, by omega⟩ : Fin (n + n)) = e₀ (Sum.inr j₀) from
        Fin.ext (by simp [e₀]; omega)]
      exact congrArg (insNat n ∘ Fin.val) (finSumFinRevEquiv_brauerDiagramEquiv_val x _).symm

private theorem insertArcDiagram_succ_val_inl_succ (n : ℕ) (x : PlanarMatching (n + n))
    (j : Fin n) :
    let D₁ := (PlanarMatching.brauerDiagramEquiv (n + 1)
      (PlanarMatching.cast (by omega : n + n + 2 = (n + 1) + (n + 1))
        (insertArc ⟨j.succ.val, by omega⟩ x))).1
    D₁.val (Sum.inl j.succ) =
      if h : j.val + 1 < n then Sum.inl ⟨j.val + 2, by omega⟩ else Sum.inr (Fin.last n) := by
  intro D₁
  set e₁ := finSumFinRevEquiv (n + 1) (n + 1) ((n + 1) + (n + 1)) rfl
  apply e₁.injective; apply Fin.ext
  have hL := ccw_insertArcDiagram_val n x j.succ (Sum.inl j.succ)
  rw [val_insertArc_cast_ccw, show (e₁ (Sum.inl j.succ) : ℕ) = j.succ.val by simp [e₁]] at hL
  simp only [ite_true] at hL
  change (e₁ (D₁.val (Sum.inl j.succ)) : ℕ) = _
  rw [hL]; have := j.isLt
  split_ifs with h
  · simp [e₁]
  · simp [e₁, Fin.val_succ, show j.val + 1 = n by omega]

private theorem middleLoopCount_insertArcDiagram_succ_capCup (n : ℕ) (x : PlanarMatching (n + n))
    (j : Fin n) :
    let D₁ := (PlanarMatching.brauerDiagramEquiv (n + 1)
      (PlanarMatching.cast (by omega : n + n + 2 = (n + 1) + (n + 1))
        (insertArc ⟨j.succ.val, by omega⟩ x))).1
    middleLoopCount D₁ (capCup j.castSucc j.succ) = 0 := by
  intro D₁
  have hab : j.castSucc ≠ j.succ := Fin.castSucc_lt_succ.ne
  refine middleLoopCount_eq_zero_iff.mpr fun u hu ↦ ?_
  have hcup : (capCup j.castSucc j.succ).IsCup (Sum.inr u) :=
    ((isMiddleVertex_def _ _ _).mp hu.isMiddleVertex).2
  have hsucc : OnMiddleLoop D₁ (capCup j.castSucc j.succ) j.succ := by
    rcases (isCup_capCup_inr_iff hab).mp hcup with rfl | rfl
    · have hp := hu.cupPartner; rwa [capCup_val_inr_left hab, middlePoint_inr] at hp
    · exact hu
  have hval := insertArcDiagram_succ_val_inl_succ n x j
  change D₁.val (Sum.inl j.succ) = _ at hval
  split_ifs at hval with hlt
  · have hc : OnMiddleLoop D₁ (capCup j.castSucc j.succ) ⟨j.val + 2, by omega⟩ := by
      have hp := hsucc.capPartner; rwa [hval, middlePoint_inl] at hp
    have hcup_c := (isCup_capCup_inr_iff hab).mp ((isMiddleVertex_def _ _ _).mp hc.isMiddleVertex).2
    rcases hcup_c with hc₁ | hc₂
    · have := congrArg Fin.val hc₁; simp at this
    · have := congrArg Fin.val hc₂; simp at this
  · exact not_onMiddleLoop_of_isThrough_left (by simp [isThrough_def, hval]) hsucc

private theorem exists_exit_of_inl_val {k : ℕ} {D₁ : BrauerDiagram k} {a b u : Fin k}
    {z : Fin k ⊕ Fin k} (hu : D₁.val (Sum.inl u) = z)
    (hza : z ≠ Sum.inl a) (hzb : z ≠ Sum.inl b) :
    ∃ t, Relation.ReflTransGen (fun p q ↦ stackStep D₁ (capCup a b) p = Sum.inr q) (Sum.inl u) t ∧
      stackStep D₁ (capCup a b) t = Sum.inl z := by
  rcases z with i' | j'
  · exact ⟨Sum.inr i', .single (by simp [hu]), by
      simp [capCup_val_inr_of_ne (fun h ↦ hza (congrArg Sum.inl h))
        (fun h ↦ hzb (congrArg Sum.inl h))]⟩
  · exact ⟨Sum.inl u, .refl, by simp [hu]⟩

private theorem composeDiagram_insertArcDiagram_succ_capCup (n : ℕ) (x : PlanarMatching (n + n))
    (j : Fin n) :
    let D₁ := (PlanarMatching.brauerDiagramEquiv (n + 1)
      (PlanarMatching.cast (by omega : n + n + 2 = (n + 1) + (n + 1))
        (insertArc ⟨j.succ.val, by omega⟩ x))).1
    let D₀ := (PlanarMatching.brauerDiagramEquiv (n + 1)
      (PlanarMatching.cast (by omega : n + n + 2 = (n + 1) + (n + 1))
        (insertArc ⟨j.castSucc.val, by omega⟩ x))).1
    composeDiagram D₁ (capCup j.castSucc j.succ) = D₀ := by
  intro D₁ D₀
  set e₁ := finSumFinRevEquiv (n + 1) (n + 1) ((n + 1) + (n + 1)) rfl
  set E := capCup j.castSucc j.succ
  have hab : j.castSucc ≠ j.succ := Fin.castSucc_lt_succ.ne
  have hj_lt := j.isLt
  have hD₀_j : D₀.val (Sum.inl j.castSucc) = Sum.inl j.succ := by
    apply e₁.injective; apply Fin.ext
    have hL := ccw_insertArcDiagram_val n x j.castSucc (Sum.inl j.castSucc)
    rw [val_insertArc_cast_ccw] at hL; simpa [D₀, e₁] using hL
  have hcomp_j : (composeDiagram D₁ E).val (Sum.inl j.castSucc) = Sum.inl j.succ :=
    composeDiagram_val_inl_eq_inl_of_cap_lower D₁ E (capCup_val_inl_left hab)
  let j₂ : Fin (n + n) := ⟨j.val, by omega⟩
  let qj : ℕ := (x.1.val j₂ : ℕ)
  have hqj_lt : qj < n + n := (x.1.val j₂).isLt
  have hqj_ne : qj ≠ j.val := fun h ↦ x.1.apply_ne j₂ (Fin.ext h)
  let w₂ : Fin (n + 1) ⊕ Fin (n + 1) := e₁.symm ⟨j.val + 2, by omega⟩
  let w' : Fin (n + 1) ⊕ Fin (n + 1) := e₁.symm ⟨insNat j.val qj, insNat_lt j.val hqj_lt⟩
  have hw'_ccw : (e₁ w' : ℕ) = insNat j.val qj := by simp [w']
  have hw'_ne_a : w' ≠ Sum.inl j.castSucc := fun h ↦ by
    have := congrArg (fun u ↦ (e₁ u : ℕ)) h
    simp only [hw'_ccw, e₁, finSumFinRevEquiv_inl_val, Fin.val_castSucc, insNat] at this
    split_ifs at this <;> omega
  have hw'_ne_b : w' ≠ Sum.inl j.succ := fun h ↦ by
    have := congrArg (fun u ↦ (e₁ u : ℕ)) h
    simp only [hw'_ccw, e₁, finSumFinRevEquiv_inl_val, Fin.val_succ, insNat] at this
    split_ifs at this <;> omega
  have hD₀_w₂ : D₀.val w₂ = w' := by
    apply e₁.injective; apply Fin.ext
    have hL := ccw_insertArcDiagram_val n x j.castSucc w₂
    rw [val_insertArc_cast_ccw, show (e₁ w₂ : ℕ) = j.val + 2 by simp [w₂]] at hL
    simp only [Fin.val_castSucc, show j.val + 2 ≠ j.val by omega,
      show j.val + 2 ≠ j.val + 1 by omega, show ¬ j.val + 2 < j.val by omega, ↓reduceIte,
      Nat.add_sub_cancel, pvNat_of_lt x (show j.val < n + n by omega)] at hL
    exact hL.trans hw'_ccw.symm
  have hD₁_j : D₁.val (Sum.inl j.castSucc) = w' := by
    apply e₁.injective; apply Fin.ext
    have hL := ccw_insertArcDiagram_val n x j.succ (Sum.inl j.castSucc)
    rw [val_insertArc_cast_ccw, show (e₁ (Sum.inl j.castSucc) : ℕ) = j.val by simp [e₁]] at hL
    simp only [Fin.val_succ, show j.val ≠ j.val + 1 by omega, show j.val ≠ j.val + 1 + 1 by omega,
      show j.val < j.val + 1 by omega, ↓reduceIte,
      pvNat_of_lt x (show j.val < n + n by omega)] at hL
    have hins : insNat (j.val + 1) qj = insNat j.val qj := by
      simp only [insNat]; split_ifs <;> omega
    exact hL.trans (hins.trans hw'_ccw.symm)
  have hcomp_w₂ : (composeDiagram D₁ E).val w₂ = w' := by
    obtain ⟨t, ht_path, ht_exit⟩ := exists_exit_of_inl_val (a := j.castSucc) (b := j.succ)
      hD₁_j hw'_ne_a hw'_ne_b
    have hstep_b : stackStep D₁ E (Sum.inr j.succ) = Sum.inr (Sum.inl j.castSucc) := by
      simp [E, capCup_val_inr_right hab]
    have hval_succ := insertArcDiagram_succ_val_inl_succ n x j
    change D₁.val (Sum.inl j.succ) = _ at hval_succ
    split_ifs at hval_succ with hlt
    · let c : Fin (n + 1) := ⟨j.val + 2, by omega⟩
      have hw₂_eq : w₂ = Sum.inl c := e₁.injective (Fin.ext (by simp [w₂, c, e₁]))
      have hD₁_c : D₁.val (Sum.inl c) = Sum.inl j.succ := D₁.apply_eq_of_apply_eq hval_succ
      have hstep_c : stackStep D₁ E (Sum.inl c) = Sum.inr (Sum.inr j.succ) := by simp [hD₁_c]
      rw [hw₂_eq]
      have hc_a : c ≠ j.castSucc := Fin.ne_of_val_ne (by simp [c])
      have hc_b : c ≠ j.succ := Fin.ne_of_val_ne (by simp [c])
      exact (composeDiagram_val_eq_iff D₁ E).mpr (Or.inr ⟨Sum.inl c, t,
        by simp [E, capCup_val_inl_of_ne hc_a hc_b],
        Relation.ReflTransGen.head hstep_c (Relation.ReflTransGen.head hstep_b ht_path), ht_exit⟩)
    · have hjeq : j.val + 1 = n := by omega
      have hw₂_eq : w₂ = Sum.inr (Fin.last n) :=
        e₁.injective (Fin.ext (by simp [w₂, e₁, ← hjeq]))
      have hD₁_last : D₁.val (Sum.inr (Fin.last n)) = Sum.inl j.succ :=
        D₁.apply_eq_of_apply_eq hval_succ
      rw [hw₂_eq]
      exact (composeDiagram_val_eq_iff D₁ E).mpr (Or.inr ⟨Sum.inr j.succ, t, by simp [hD₁_last],
        Relation.ReflTransGen.head hstep_b ht_path, ht_exit⟩)
  refine Subtype.ext (Equiv.ext fun w ↦ ?_)
  by_cases hp0 : (e₁ w : ℕ) = j.val
  · have hw : w = Sum.inl j.castSucc := e₁.injective (Fin.ext (hp0.trans (by simp [e₁])))
    rw [hw, hcomp_j, hD₀_j]
  by_cases hp1 : (e₁ w : ℕ) = j.val + 1
  · have hw : w = Sum.inl j.succ := e₁.injective (Fin.ext (hp1.trans (by simp [e₁])))
    rw [hw, (composeDiagram D₁ E).apply_eq_of_apply_eq hcomp_j, D₀.apply_eq_of_apply_eq hD₀_j]
  by_cases hp2 : (e₁ w : ℕ) = j.val + 2
  · have hw : w = w₂ := e₁.injective (Fin.ext (hp2.trans (by simp [w₂])))
    rw [hw, hcomp_w₂, hD₀_w₂]
  by_cases hpw' : w = w'
  · rw [hpw', (composeDiagram D₁ E).apply_eq_of_apply_eq hcomp_w₂, D₀.apply_eq_of_apply_eq hD₀_w₂]
  have hp_lt : (e₁ w : ℕ) < (n + 1) + (n + 1) := (e₁ w).isLt
  have hr_lt : (if (e₁ w : ℕ) < j.val then (e₁ w : ℕ) else (e₁ w : ℕ) - 2) < n + n := by
    split_ifs <;> omega
  let r : Fin (n + n) := ⟨if (e₁ w : ℕ) < j.val then (e₁ w : ℕ) else (e₁ w : ℕ) - 2, hr_lt⟩
  let qr : ℕ := (x.1.val r : ℕ)
  have hqr_lt : qr < n + n := (x.1.val r).isLt
  have hqr_ne : qr ≠ j.val := fun h ↦ hpw' <| by
    have hr_eq : r = x.1.val j₂ := (x.1.apply_eq_of_apply_eq (Fin.ext h)).symm
    apply e₁.injective; apply Fin.ext
    rw [hw'_ccw, show qj = r.val from congrArg Fin.val hr_eq.symm]
    dsimp only [r, insNat]; split_ifs <;> omega
  let z : Fin (n + 1) ⊕ Fin (n + 1) := e₁.symm ⟨insNat j.val qr, insNat_lt j.val hqr_lt⟩
  have hz_ccw : (e₁ z : ℕ) = insNat j.val qr := by simp [z]
  have hD₀_w : D₀.val w = z := by
    apply e₁.injective; apply Fin.ext
    have hL := ccw_insertArcDiagram_val n x j.castSucc w
    rw [val_insertArc_cast_ccw] at hL; change (e₁ (D₀.val w) : ℕ) = _ at hL
    have hp0' : (e₁ w : ℕ) ≠ j.castSucc.val := hp0
    have hp1' : (e₁ w : ℕ) ≠ j.castSucc.val + 1 := hp1
    rw [hL, hz_ccw, ite_eq_right hp0', ite_eq_right hp1']
    change insNat j.val (pvNat x (if (e₁ w : ℕ) < j.val then (e₁ w : ℕ) else (e₁ w : ℕ) - 2)) =
      insNat j.val qr
    rw [pvNat_of_lt x hr_lt]
  have hD₁_w : D₁.val w = z := by
    apply e₁.injective; apply Fin.ext
    have hL := ccw_insertArcDiagram_val n x j.succ w
    rw [val_insertArc_cast_ccw] at hL; change (e₁ (D₁.val w) : ℕ) = _ at hL
    have hp1' : (e₁ w : ℕ) ≠ j.succ.val := hp1; have hp2' : (e₁ w : ℕ) ≠ j.succ.val + 1 := hp2
    have hr'_lt : (if (e₁ w : ℕ) < j.succ.val then (e₁ w : ℕ) else (e₁ w : ℕ) - 2) < n + n := by
      simp only [Fin.val_succ]; split_ifs <;> omega
    rw [hL, hz_ccw, ite_eq_right hp1', ite_eq_right hp2', pvNat_of_lt x hr'_lt,
      show (⟨if (e₁ w : ℕ) < j.succ.val then (e₁ w : ℕ) else (e₁ w : ℕ) - 2, hr'_lt⟩ :
        Fin (n + n)) = r from Fin.ext (by dsimp only [r, Fin.val_succ]; split_ifs <;> omega)]
    change insNat (j.val + 1) qr = insNat j.val qr
    simp only [insNat]; split_ifs <;> omega
  have hz_ne_a : z ≠ Sum.inl j.castSucc := fun h ↦ by
    have := congrArg (fun u ↦ (e₁ u : ℕ)) h
    simp only [hz_ccw, e₁, finSumFinRevEquiv_inl_val, Fin.val_castSucc, insNat] at this
    split_ifs at this <;> omega
  have hz_ne_b : z ≠ Sum.inl j.succ := fun h ↦ by
    have := congrArg (fun u ↦ (e₁ u : ℕ)) h
    simp only [hz_ccw, e₁, finSumFinRevEquiv_inl_val, Fin.val_succ, insNat] at this
    split_ifs at this <;> omega
  rw [hD₀_w]
  rcases w with i | j'
  · have hia : i ≠ j.castSucc := fun h ↦ hp0 (by subst h; simp [e₁])
    have hib : i ≠ j.succ := fun h ↦ hp1 (by subst h; simp [e₁])
    obtain ⟨t, ht_path, ht_exit⟩ := exists_exit_of_inl_val (a := j.castSucc) (b := j.succ)
      hD₁_w hz_ne_a hz_ne_b
    exact (composeDiagram_val_eq_iff D₁ E).mpr
      (Or.inr ⟨Sum.inl i, t, by simp [E, capCup_val_inl_of_ne hia hib], ht_path, ht_exit⟩)
  · rcases h : z with i₂ | j₂'
    · rw [h] at hD₁_w hz_ne_a hz_ne_b
      exact composeDiagram_val_inr_eq_inl_of_through D₁ E hD₁_w
        (capCup_val_inr_of_ne (fun hc ↦ hz_ne_a (congrArg Sum.inl hc))
          (fun hc ↦ hz_ne_b (congrArg Sum.inl hc)))
    · rw [h] at hD₁_w
      exact composeDiagram_val_inr_eq_inr_of_cup_upper D₁ E hD₁_w

end InsertArcStack

section SingleRightCupAction
open TauCeti.BrauerDiagram TauCeti.BrauerAlgebra PaperLib.BrauerAlgebra
variable {R : Type*} [CommSemiring R]

/-- **Key loop-free right-multiplication theorem**: for any planar matching `x` on `n + n` boundary
points with planar Brauer diagram `D` and any `a : Fin (n + 1)`, adjoining a rightmost vertical
strand via `PaperLib.BrauerAlgebra.strandIncl` and right-multiplying by the image of
`singleRightCup δ n a` produces the single diagram basis element `of D'` corresponding to
`insertArc ⟨a.val, _⟩ x` with coefficient `1` (zero closed loops). -/
theorem strandIncl_of_mul_singleRightCup (δ : R) (n : ℕ) (x : PlanarMatching (n + n))
    (a : Fin (n + 1)) :
    strandIncl R δ n (of (PlanarMatching.brauerDiagramEquiv n x).1) *
        temperleyLiebToBrauer R δ (n + 1) (singleRightCup δ n a) =
      of (PlanarMatching.brauerDiagramEquiv (n + 1)
        (PlanarMatching.cast (by omega)
          (insertArc ⟨a.val, by omega⟩ x))).1 := by
  suffices ∀ (d : ℕ) (a : Fin (n + 1)), n - a.val = d →
      strandIncl R δ n (of (PlanarMatching.brauerDiagramEquiv n x).1) *
          temperleyLiebToBrauer R δ (n + 1) (singleRightCup δ n a) =
        of (PlanarMatching.brauerDiagramEquiv (n + 1)
          (PlanarMatching.cast (by omega)
            (insertArc ⟨a.val, by omega⟩ x))).1 from
    this (n - a.val) a rfl
  intro d
  induction d with
  | zero =>
    intro a hd
    have ha : a = Fin.last n := Fin.ext (by simp only [Fin.val_last]; have := a.isLt; omega)
    subst ha; rw [singleRightCup_last, map_one, mul_one, strandIncl_of,
      insertArcDiagram_last]
  | succ d ih =>
    intro a hd
    cases n with
    | zero => omega
    | succ m =>
      let j : Fin (m + 1) := ⟨a.val, by omega⟩
      have ha_eq : a = j.castSucc := Fin.ext rfl
      have hstep := ih j.succ (by dsimp [j]; omega)
      have he : temperleyLiebToBrauer R δ (m + 2) (TauCeti.TemperleyLieb.e δ j) =
          of (capCup j.castSucc j.succ) := by rw [temperleyLiebToBrauer_e]; rfl
      rw [ha_eq, ← singleRightCup_succ_mul_e, map_mul, ← mul_assoc, hstep, he,
        of_mul_of_of_middleLoopCount_eq_zero
          (middleLoopCount_insertArcDiagram_succ_capCup (m + 1) x j),
        composeDiagram_insertArcDiagram_succ_capCup (m + 1) x j]

/-- `temperleyLiebToBrauer` maps `singleRightCup δ n a` to `of (singleRightCupDiagram n a)`. -/
@[simp, grind =]
theorem temperleyLiebToBrauer_singleRightCup (δ : R) (n : ℕ) (a : Fin (n + 1)) :
    temperleyLiebToBrauer R δ (n + 1) (singleRightCup δ n a) =
      of (singleRightCupDiagram n a) := by
  have h := strandIncl_of_mul_singleRightCup (R := R) δ n (PlanarMatching.nested n) a
  rwa [brauerDiagramEquiv_nested, ← BrauerAlgebra.one_def, map_one, one_mul,
    ← singleRightCupDiagram_def] at h

end SingleRightCupAction

section SingleRightCupStack
open TauCeti.BrauerDiagram TauCeti.BrauerAlgebra PaperLib.BrauerAlgebra

/-- Stacking `D.addStrand` above `singleRightCupDiagram n a` yields the planar Brauer diagram of
`insertArc ⟨a.val, _⟩ x` when `D` is the planar Brauer diagram of `x`. -/
theorem composeDiagram_addStrand_singleRightCupDiagram
    (n : ℕ) (x : PlanarMatching (n + n)) (a : Fin (n + 1)) :
    composeDiagram (PaperLib.BrauerDiagram.addStrand (PlanarMatching.brauerDiagramEquiv n x).1)
      (singleRightCupDiagram n a) =
      (PlanarMatching.brauerDiagramEquiv (n + 1)
        (PlanarMatching.cast (by omega)
          (insertArc ⟨a.val, by omega⟩ x))).1 := by
  have h := strandIncl_of_mul_singleRightCup (R := ℕ) (2 : ℕ) n x a
  rw [strandIncl_of, temperleyLiebToBrauer_singleRightCup, of_mul_of] at h
  have hc := congrArg (fun z : BrauerAlgebra ℕ 2 (n + 1) ↦
    z.coeff (composeDiagram
      (PaperLib.BrauerDiagram.addStrand (PlanarMatching.brauerDiagramEquiv n x).1)
      (singleRightCupDiagram n a))) h
  rw [coeff_smul, coeff_of, coeff_of, Finsupp.smul_single_one, Finsupp.single_eq_same,
    Finsupp.single_apply] at hc
  have hpos : 0 < (2 : ℕ) ^ middleLoopCount
      (PaperLib.BrauerDiagram.addStrand (PlanarMatching.brauerDiagramEquiv n x).1)
      (singleRightCupDiagram n a) := Nat.two_pow_pos _
  split_ifs at hc with heq
  · exact heq.symm
  · exact absurd hc hpos.ne'

/-- Stacking `D.addStrand` above `singleRightCupDiagram n a` closes zero middle loops for every
planar Brauer diagram `D` represented by `x : PlanarMatching (n + n)`. -/
theorem middleLoopCount_addStrand_singleRightCupDiagram
    (n : ℕ) (x : PlanarMatching (n + n)) (a : Fin (n + 1)) :
    middleLoopCount (PaperLib.BrauerDiagram.addStrand (PlanarMatching.brauerDiagramEquiv n x).1)
      (singleRightCupDiagram n a) = 0 := by
  have h := strandIncl_of_mul_singleRightCup (R := ℕ) (2 : ℕ) n x a
  rw [strandIncl_of, temperleyLiebToBrauer_singleRightCup, of_mul_of,
    composeDiagram_addStrand_singleRightCupDiagram] at h
  have hc := congrArg (fun z : BrauerAlgebra ℕ 2 (n + 1) ↦
    z.coeff (PlanarMatching.brauerDiagramEquiv (n + 1)
      (PlanarMatching.cast (by omega) (insertArc ⟨a.val, by omega⟩ x))).1) h
  simp only [coeff_smul, coeff_of, Finsupp.smul_single_one, Finsupp.single_eq_same] at hc
  cases hm : middleLoopCount
      (PaperLib.BrauerDiagram.addStrand (PlanarMatching.brauerDiagramEquiv n x).1)
      (singleRightCupDiagram n a) with
  | zero => rfl
  | succ k => rw [hm, pow_succ'] at hc; have := Nat.two_pow_pos k; omega

end SingleRightCupStack

section Surjectivity
open TauCeti.BrauerDiagram TauCeti.BrauerAlgebra PaperLib.BrauerAlgebra
variable {R : Type*} [CommSemiring R]

/-- Tower version of `strandIncl_of_mul_singleRightCup` via `TauCeti.TemperleyLieb.strandIncl`: if
`u` maps to `of D` (`D` coming from `x : PlanarMatching ((m + 1) + (m + 1))`), then
`TauCeti.TemperleyLieb.strandIncl u * singleRightCup δ (m + 1) a` maps to `of D'` (`D'` coming from
`insertArc ⟨a.val, _⟩ x`). -/
theorem temperleyLiebToBrauer_strandIncl_mul_singleRightCup {δ : R} {m : ℕ}
    {u : TemperleyLieb R δ (m + 1)} {x : PlanarMatching ((m + 1) + (m + 1))}
    (hu : temperleyLiebToBrauer R δ (m + 1) u = of (PlanarMatching.brauerDiagramEquiv (m + 1) x).1)
    (a : Fin (m + 2)) :
    temperleyLiebToBrauer R δ (m + 2)
        (TauCeti.TemperleyLieb.strandIncl u * singleRightCup δ (m + 1) a) =
      of (PlanarMatching.brauerDiagramEquiv (m + 2)
        (PlanarMatching.cast (by omega)
          (insertArc ⟨a.val, by omega⟩ x))).1 := by
  rw [map_mul, temperleyLiebToBrauer_strandIncl, hu, strandIncl_of_mul_singleRightCup]

private theorem brauerDiagram_eq_permToBrauer_one_of_le_one {n : ℕ} (hn : n ≤ 1)
    (D : BrauerDiagram n) : D = permToBrauer 1 := by
  refine Subtype.ext (Equiv.ext fun w ↦ ?_)
  rcases w with i | j
  · rcases h : D.val (Sum.inl i) with i' | j'
    · exfalso; exact D.apply_ne (Sum.inl i) (by
        rw [h]; congr 1; apply Fin.ext; have := i.isLt; have := i'.isLt; omega)
    · rw [permToBrauer_val_inl, Equiv.Perm.one_apply]
      congr 1; apply Fin.ext; have := i.isLt; have := j'.isLt; omega
  · rcases h : D.val (Sum.inr j) with i' | j'
    · rw [permToBrauer_val_inr]; simp only [Equiv.Perm.one_def, Equiv.refl_symm, Equiv.refl_apply]
      congr 1; apply Fin.ext; have := j.isLt; have := i'.isLt; omega
    · exfalso; exact D.apply_ne (Sum.inr j) (by
        rw [h]; congr 1; apply Fin.ext; have := j.isLt; have := j'.isLt; omega)

/-- Over every commutative semiring `R`, every planar Brauer diagram basis element `of D` lies in
the image of `temperleyLiebToBrauer R δ n`. -/
theorem exists_temperleyLiebToBrauer_eq_of (δ : R) :
    ∀ (n : ℕ) {D : BrauerDiagram n}, D.IsPlanar →
      ∃ u : TemperleyLieb R δ n, temperleyLiebToBrauer R δ n u = of D
  | 0, D, _ =>
    ⟨1, by
      rw [map_one, brauerDiagram_eq_permToBrauer_one_of_le_one (Nat.zero_le 1) D,
        BrauerAlgebra.one_def]⟩
  | 1, D, _ =>
    ⟨1, by
      rw [map_one, brauerDiagram_eq_permToBrauer_one_of_le_one le_rfl D, BrauerAlgebra.one_def]⟩
  | m + 2, D, hD => by
    let y : PlanarMatching ((m + 2) + (m + 2)) :=
      (PlanarMatching.brauerDiagramEquiv (m + 2)).symm ⟨D, hD⟩
    have hyD : (PlanarMatching.brauerDiagramEquiv (m + 2) y).1 = D := by simp [y]
    obtain ⟨a, ha⟩ := exists_val_eq_succ_of_le (m + 1) y
    let hc : (m + 1) + (m + 1) + 2 = (m + 2) + (m + 2) := by omega
    let y₀ : PlanarMatching ((m + 1) + (m + 1) + 2) := PlanarMatching.cast hc.symm y
    let a' : Fin ((m + 1) + (m + 1) + 1) := ⟨a.val, by omega⟩
    have hy₀ : y₀.1.val a'.castSucc = a'.succ := by
      have ha_cast : a'.castSucc = Fin.cast hc.symm ⟨a.val, by omega⟩ := Fin.ext rfl
      rw [ha_cast]
      exact (PlanarMatching.cast_apply_val_apply hc.symm y ⟨a.val, by omega⟩).trans
        (Fin.ext (by rw [Fin.val_cast, ha]; rfl))
    let x : PlanarMatching ((m + 1) + (m + 1)) := y₀.contract a'
    have hy_eq : PlanarMatching.cast hc (insertArc a' x) = y := by
      rw [insertArc_contract hy₀]; simp [y₀]
    obtain ⟨u, hu⟩ := exists_temperleyLiebToBrauer_eq_of δ (m + 1)
      (PlanarMatching.brauerDiagramEquiv (m + 1) x).2
    exact ⟨TauCeti.TemperleyLieb.strandIncl u * singleRightCup δ (m + 1) a, by
      rw [temperleyLiebToBrauer_strandIncl_mul_singleRightCup hu a, hy_eq, hyD]⟩

/-- Over every commutative semiring `R`, every loop parameter `δ : R`, and every strand count
`n : ℕ`, the canonical homomorphism `temperleyLiebToPlanar R δ n` onto the planar Brauer subalgebra
is surjective. -/
theorem temperleyLiebToPlanar_surjective {δ : R} {n : ℕ} :
    Function.Surjective (temperleyLiebToPlanar R δ n) := by
  intro y
  have hex : ∀ D : {D : BrauerDiagram n // D.IsPlanar},
      ∃ u : TemperleyLieb R δ n, temperleyLiebToPlanar R δ n u = planarBasis R δ n D := fun D ↦ by
    obtain ⟨u, hu⟩ := exists_temperleyLiebToBrauer_eq_of δ n D.2
    exact ⟨u, Subtype.ext (by rw [coe_temperleyLiebToPlanar, coe_planarBasis_apply, hu])⟩
  choose u hu using hex
  refine ⟨∑ D : {D : BrauerDiagram n // D.IsPlanar}, (planarBasis R δ n).repr y D • u D, ?_⟩
  rw [map_sum]; conv_rhs => rw [← (planarBasis R δ n).sum_repr y]
  exact Finset.sum_congr rfl fun D _ ↦ by rw [map_smul, hu D]

end Surjectivity

/-! ### 3. Catalan cardinality of `ReducedMonomial m` -/

section ReducedMonomialCard
open TauCeti.TemperleyLieb TauCeti.TemperleyLieb.ReducedMonomial

private theorem halfCount_step_sum (r : ℕ) :
    ∀ {s : ℕ}, r + 1 ≤ s →
      halfCount (s + 1 + (r + 1)) (s + 1 - (r + 1)) =
        halfCount (s + 1 + r) (s + 1 - r) +
          ∑ t ∈ Finset.Icc (r + 1) s, halfCount (t - 1 + 1 + r) (t - 1 + 1 - r) := by
  intro s hrs
  induction s, hrs using Nat.le_induction with
  | base =>
    have h1 := halfCount_succ_succ (2 * (r + 1)) 0; have h2 := halfCount_succ_zero (2 * r + 1)
    rw [Finset.Icc_self, Finset.sum_singleton, Nat.add_sub_cancel,
      show r + 1 + 1 + (r + 1) = 2 * (r + 1) + 1 by omega,
      show r + 1 + 1 - (r + 1) = 0 + 1 by omega, h1,
      show 2 * (r + 1) = (2 * r + 1) + 1 by omega, h2,
      show 2 * r + 1 = r + 1 + r by omega, show r + 1 - r = 1 by omega,
      show (r + 1 + r) + 1 = r + 1 + 1 + r by omega, show 0 + 2 = r + 1 + 1 - r by omega,
      add_comm]
  | succ s' hrs' ih =>
    have hrec := halfCount_succ_succ (s' + 1 + (r + 1)) (s' - r)
    rw [show s' - r = s' + 1 - (r + 1) by omega,
      show s' + 1 - (r + 1) + 2 = s' + 1 + 1 - r by omega] at hrec
    rw [Finset.sum_Icc_succ_top (by omega : r + 1 ≤ s' + 1), Nat.add_sub_cancel,
      show s' + 1 + 1 + (r + 1) = (s' + 1 + (r + 1)) + 1 by omega,
      show s' + 1 + 1 - (r + 1) = (s' + 1 - (r + 1)) + 1 by omega, hrec,
      show s' + 1 + (r + 1) = s' + 1 + 1 + r by omega,
      show s' + 1 + 1 - r = (s' + 1 - (r + 1)) + 2 by omega] at *
    have hstep : halfCount (s' + 1 + 1 + r) (s' + 1 - (r + 1) + 2) =
        halfCount (s' + 1 + 1 + r) (s' + 1 + 1 - r) := by congr 1; omega
    omega

private def boundedFinset (m r s : ℕ) : Finset (ReducedMonomial m) :=
  Finset.univ.filter fun w ↦ ∀ p ∈ w.intervals, p.1 ≤ r ∧ p.2 ≤ s

private theorem card_boundedFinset_zero (m s : ℕ) : (boundedFinset m 0 s).card = 1 := by
  have heq : boundedFinset m 0 s = {one} := by
    ext w
    simp only [boundedFinset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun hw ↦ ?_, fun h ↦ by subst h; simp⟩
    cases hL : w.intervals with
    | nil => exact ReducedMonomial.ext hL
    | cons p ps =>
      have := (w.bounds_mem p (by simp [hL])).1; have := (hw p (by simp [hL])).1; omega
  rw [heq, Finset.card_singleton]

private theorem card_boundedFinset_eq_halfCount (m : ℕ) :
    ∀ (r s : ℕ), r ≤ s → s ≤ m →
      (boundedFinset m r s).card = halfCount (s + 1 + r) (s + 1 - r)
  | 0, s, _, _ => by rw [card_boundedFinset_zero, Nat.sub_zero, add_zero, halfCount_self]
  | r + 1, s, hrs, hsm => by
    let A := (boundedFinset m (r + 1) s).filter fun w ↦ ∀ p ∈ w.intervals, p.1 ≤ r
    let B := (boundedFinset m (r + 1) s).filter fun w ↦ ¬ ∀ p ∈ w.intervals, p.1 ≤ r
    have hsplit : (boundedFinset m (r + 1) s).card = A.card + B.card :=
      (Finset.card_filter_add_card_filter_not (s := boundedFinset m (r + 1) s)
        (fun w ↦ ∀ p ∈ w.intervals, p.1 ≤ r)).symm
    have hA : A = boundedFinset m r s := by
      ext w; simp only [A, boundedFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨hw, hr⟩ p hp ↦ ⟨hr p hp, (hw p hp).2⟩,
        fun hw ↦ ⟨fun p hp ↦ ⟨by have := (hw p hp).1; omega, (hw p hp).2⟩, fun p hp ↦ (hw p hp).1⟩⟩
    let T := (Finset.Icc (r + 1) s).sigma fun t ↦ boundedFinset m r (t - 1)
    have hTB : T.card = B.card := by
      refine Finset.card_bij
        (fun z hz ↦ by
          have hz' := Finset.mem_sigma.mp hz; have ht := Finset.mem_Icc.mp hz'.1
          have hw := (Finset.mem_filter.mp hz'.2).2
          exact cons (r + 1) z.1 (by omega) ht.1 (ht.2.trans hsm) z.2
            (fun p hp ↦ ⟨by have := (hw p hp).1; omega, by have := (hw p hp).2; omega⟩))
        (fun z hz ↦ ?_) (fun z₁ _ z₂ _ heq ↦ ?_) (fun w hw ↦ ?_)
      · dsimp only; obtain ⟨hz₁, hz₂⟩ := Finset.mem_sigma.mp hz
        obtain ⟨_, hts⟩ := Finset.mem_Icc.mp hz₁; have hw := (Finset.mem_filter.mp hz₂).2
        simp only [B, boundedFinset, Finset.mem_filter, Finset.mem_univ, true_and, intervals_cons]
        refine ⟨fun p hp ↦ ?_, fun hall ↦ ?_⟩
        · rcases List.mem_cons.mp hp with rfl | hp'
          · exact ⟨le_rfl, hts⟩
          · exact ⟨by have := (hw p hp').1; omega, by have := (hw p hp').2; omega⟩
        · have := hall (r + 1, z.1) List.mem_cons_self; omega
      · have hL := congrArg intervals heq
        simp only [intervals_cons, List.cons.injEq, Prod.mk.injEq, true_and] at hL
        cases z₁; cases z₂; obtain ⟨rfl, hw_eq⟩ := hL
        exact congrArg (Sigma.mk _) (ReducedMonomial.ext hw_eq)
      · obtain ⟨hw_bd, hnot⟩ := Finset.mem_filter.mp hw
        have hw_b := (Finset.mem_filter.mp hw_bd).2
        obtain ⟨r₁, s₁, hr₁, hrs₁, hs₁m, w₁, hlt₁, rfl⟩ :=
          exists_eq_cons_of_ne_one (w := w) fun h ↦ hnot (by subst h; simp)
        have hr₁_eq : r₁ = r + 1 := by
          have := (hw_b (r₁, s₁) List.mem_cons_self).1
          by_contra hne; refine hnot fun p hp ↦ ?_
          rcases List.mem_cons.mp hp with rfl | hp'
          · omega
          · have := (hlt₁ p hp').1; omega
        subst hr₁_eq
        have hs₁_le : s₁ ≤ s := (hw_b (r + 1, s₁) List.mem_cons_self).2
        have hw₁_mem : w₁ ∈ boundedFinset m r (s₁ - 1) := by
          simp only [boundedFinset, Finset.mem_filter, Finset.mem_univ, true_and]
          intro p hp; obtain ⟨hp1, hp2⟩ := hlt₁ p hp; exact ⟨by omega, by omega⟩
        exact ⟨⟨s₁, w₁⟩, Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hrs₁, hs₁_le⟩, hw₁_mem⟩,
          ReducedMonomial.ext rfl⟩
    have hT_sum : T.card =
        ∑ t ∈ Finset.Icc (r + 1) s, halfCount (t - 1 + 1 + r) (t - 1 + 1 - r) := by
      rw [Finset.card_sigma]; refine Finset.sum_congr rfl fun t ht ↦ ?_
      obtain ⟨_, _⟩ := Finset.mem_Icc.mp ht
      exact card_boundedFinset_eq_halfCount m r (t - 1) (by omega) (by omega)
    rw [hsplit, hA, ← hTB, hT_sum, card_boundedFinset_eq_halfCount m r s (by omega) hsm,
      ← halfCount_step_sum r hrs]

/-- The number of standard reduced Temperley–Lieb monomials in `m` generators (`m + 1` strands) is
the Catalan number `catalan (m + 1)`. -/
theorem card_reducedMonomial_eq_catalan (m : ℕ) :
    Fintype.card (ReducedMonomial m) = catalan (m + 1) := by
  have huniv : boundedFinset m m m = Finset.univ := by
    ext w; simp only [boundedFinset, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    intro p hp; obtain ⟨_, hp12, hpm⟩ := w.bounds_mem p hp; exact ⟨hp12.trans hpm, hpm⟩
  rw [← Finset.card_univ, ← huniv, card_boundedFinset_eq_halfCount m m m le_rfl le_rfl,
    show m + 1 - m = 1 by omega, show m + 1 + m = 2 * m + 1 by omega,
    ← halfCount_succ_zero, show (2 * m + 1) + 1 = 2 * (m + 1) by omega, halfCount_two_mul_zero]

end ReducedMonomialCard

/-! ### 4. All-strand planar Brauer isomorphism, Catalan bases, and generator non-vanishing -/

section AllStrandEquiv
open TauCeti.BrauerDiagram TauCeti.BrauerAlgebra PaperLib.BrauerAlgebra

private theorem bijective_and_linearIndependent_succ {R : Type*} [CommRing R] (δ : R) (m : ℕ) :
    Function.Bijective (temperleyLiebToPlanar R δ (m + 1)) ∧
      LinearIndependent R
        (fun w : TauCeti.TemperleyLieb.ReducedMonomial m ↦ w.toTL (R := R) δ) := by
  classical
  let I := TauCeti.TemperleyLieb.ReducedMonomial m
  let J := {D : BrauerDiagram (m + 1) // D.IsPlanar}
  have hcard : Fintype.card J = Fintype.card I := by
    rw [card_isPlanar, card_reducedMonomial_eq_catalan]
  let e : J ≃ I := Fintype.equivOfCardEq hcard
  let v' : J → TemperleyLieb R δ (m + 1) := fun j ↦ (e j).toTL δ
  let b := planarBasis R δ (m + 1)
  let φ : TemperleyLieb R δ (m + 1) →ₗ[R] planarSubalgebra R δ (m + 1) :=
    (temperleyLiebToPlanar R δ (m + 1)).toLinearMap
  have hsurj : ∀ k : J, ∃ u : TemperleyLieb R δ (m + 1), φ u = b k :=
    fun k ↦ temperleyLiebToPlanar_surjective (b k)
  choose u hu using hsurj
  have hspan_u : ∀ k : J, ∃ c : I → R, u k = ∑ w : I, c w • w.toTL δ :=
    fun k ↦ ⟨_, (TauCeti.TemperleyLieb.exists_eq_sum_toTL δ m (u k)).choose_spec.1⟩
  choose cu hcu using hspan_u
  have hu_sum : ∀ k : J, u k = ∑ j : J, cu k (e j) • v' j := fun k ↦ by
    rw [hcu k, ← Equiv.sum_comp e]
  let A : Matrix J J R := fun i j ↦ b.repr (φ (v' j)) i
  let B : Matrix J J R := fun j k ↦ cu k (e j)
  have hAB : A * B = 1 := by
    ext i k; rw [Matrix.mul_apply, Matrix.one_apply]
    have hcalc : b.repr (φ (u k)) i = ∑ j : J, A i j * B j k := by
      let ev : (J →₀ R) →ₗ[R] R := Finsupp.lapply i
      change ev (b.repr (φ (u k))) = _
      rw [hu_sum k, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, map_smul, Finsupp.lapply_apply, Finsupp.smul_apply, smul_eq_mul, mul_comm]
    rw [← hcalc, hu k, b.repr_self, Finsupp.single_apply]
    by_cases hik : i = k
    · subst hik; simp
    · simp [hik, Ne.symm hik]
  have hBA : B * A = 1 := mul_eq_one_comm.mp hAB
  refine ⟨?_, ?_⟩
  · let ψ : planarSubalgebra R δ (m + 1) →ₗ[R] TemperleyLieb R δ (m + 1) := b.constr R u
    have hright : Function.RightInverse ψ φ := fun y ↦
      DFunLike.congr_fun (b.ext fun k ↦ by simp [ψ, hu k] : φ.comp ψ = LinearMap.id) y
    have hleft_v' : ∀ k : J, ψ (φ (v' k)) = v' k := fun k ↦ by
      rw [(b.sum_repr (φ (v' k))).symm, map_sum]
      have hstep : ∑ i : J, ψ (A i k • b i) = ∑ j : J, (B * A) j k • v' j := by
        calc ∑ i : J, ψ (A i k • b i)
            = ∑ i : J, A i k • (∑ j : J, B j i • v' j) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [map_smul, show ψ (b i) = u i from b.constr_basis R u i, hu_sum i]
          _ = ∑ j : J, (B * A) j k • v' j := by
              simp_rw [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [← Finset.sum_smul, Matrix.mul_apply]
              exact congrArg (· • v' j) (Finset.sum_congr rfl fun i _ ↦ mul_comm _ _)
      rw [hstep, hBA]; simp [Matrix.one_apply]
    have hleft : Function.LeftInverse ψ φ := fun z ↦ by
      obtain ⟨c, rfl, -⟩ := TauCeti.TemperleyLieb.exists_eq_sum_toTL δ m z
      rw [← Equiv.sum_comp e (fun w ↦ c w • w.toTL δ), map_sum, map_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by
        change ψ (φ (c (e k) • v' k)) = c (e k) • v' k
        rw [map_smul, map_smul, hleft_v' k]
    exact ⟨hleft.injective, hright.surjective⟩
  · refine Fintype.linearIndependent_iff.mpr fun g hg w ↦ ?_
    have hg_sum : ∑ k : J, g (e k) • v' k = 0 := by
      simpa only [v'] using (Equiv.sum_comp e (fun w ↦ g w • w.toTL δ)).trans hg
    have hAg : ∀ i : J, ∑ k : J, A i k * g (e k) = 0 := fun i ↦ by
      let ev : (J →₀ R) →ₗ[R] R := Finsupp.lapply i
      have h0 : ev (b.repr (φ (∑ k : J, g (e k) • v' k))) = 0 := by
        rw [hg_sum, map_zero, map_zero, map_zero]
      rw [map_sum, map_sum, map_sum] at h0
      rw [← h0]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul, map_smul, Finsupp.lapply_apply, Finsupp.smul_apply, smul_eq_mul, mul_comm]
    let j : J := e.symm w
    rw [← e.apply_symm_apply w]
    calc g (e j)
        = ∑ k : J, (B * A) j k * g (e k) := by
          simp_rw [hBA, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
            Finset.mem_univ, ite_true]
      _ = ∑ i : J, B j i * (∑ k : J, A i k * g (e k)) := by
          simp_rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
          exact Finset.sum_comm
      _ = 0 := by simp_rw [hAg, mul_zero, Finset.sum_const_zero]

/-- Over every commutative ring `R`, every loop parameter `δ : R`, and every strand count `n : ℕ`,
`temperleyLiebToPlanar R δ n` is bijective. -/
theorem temperleyLiebToPlanar_bijective {R : Type*} [CommRing R] {δ : R} {n : ℕ} :
    Function.Bijective (temperleyLiebToPlanar R δ n) := by
  cases n with
  | zero => exact temperleyLiebToPlanar_bijective_of_le_three (by omega)
  | succ m => exact (bijective_and_linearIndependent_succ δ m).1

/-- **All-strand planar Brauer isomorphism**: for every commutative ring `R`, loop parameter
`δ : R`, and strand count `n : ℕ`, the canonical map `temperleyLiebToPlanar R δ n` is an
`R`-algebra isomorphism `TemperleyLieb R δ n ≃ₐ[R] planarSubalgebra R δ n`. -/
noncomputable def temperleyLiebAlgEquivPlanar (R : Type*) [CommRing R] (δ : R) (n : ℕ) :
    TemperleyLieb R δ n ≃ₐ[R] planarSubalgebra R δ n :=
  AlgEquiv.ofBijective (temperleyLiebToPlanar R δ n) temperleyLiebToPlanar_bijective

/-- Forward evaluation of `temperleyLiebAlgEquivPlanar R δ n` agrees with
`temperleyLiebToPlanar R δ n`. -/
@[simp, grind =]
theorem temperleyLiebAlgEquivPlanar_apply {R : Type*} [CommRing R] {δ : R} {n : ℕ}
    (x : TemperleyLieb R δ n) :
    temperleyLiebAlgEquivPlanar R δ n x = temperleyLiebToPlanar R δ n x := by rfl

/-- Coercing `temperleyLiebAlgEquivPlanar R δ n x` to `BrauerAlgebra R δ n` yields
`temperleyLiebToBrauer R δ n x`. -/
@[grind =]
theorem coe_temperleyLiebAlgEquivPlanar_apply {R : Type*} [CommRing R] {δ : R} {n : ℕ}
    (x : TemperleyLieb R δ n) :
    (temperleyLiebAlgEquivPlanar R δ n x : BrauerAlgebra R δ n) =
      temperleyLiebToBrauer R δ n x := by
  rw [temperleyLiebAlgEquivPlanar_apply, coe_temperleyLiebToPlanar]

/-- Applying `temperleyLiebToPlanar` after `(temperleyLiebAlgEquivPlanar R δ n).symm` is the
identity on `planarSubalgebra R δ n`. -/
@[simp, grind =]
theorem temperleyLiebToPlanar_temperleyLiebAlgEquivPlanar_symm {R : Type*} [CommRing R]
    {δ : R} {n : ℕ} (y : planarSubalgebra R δ n) :
    temperleyLiebToPlanar R δ n ((temperleyLiebAlgEquivPlanar R δ n).symm y) = y :=
  (temperleyLiebAlgEquivPlanar R δ n).apply_symm_apply y

/-- Applying `temperleyLiebToBrauer` after `(temperleyLiebAlgEquivPlanar R δ n).symm` recovers the
ambient `BrauerAlgebra` element `y.1`. -/
@[simp, grind =]
theorem temperleyLiebToBrauer_temperleyLiebAlgEquivPlanar_symm {R : Type*} [CommRing R]
    {δ : R} {n : ℕ} (y : planarSubalgebra R δ n) :
    temperleyLiebToBrauer R δ n ((temperleyLiebAlgEquivPlanar R δ n).symm y) = y.1 := by
  rw [← coe_temperleyLiebToPlanar]
  exact congrArg Subtype.val (temperleyLiebToPlanar_temperleyLiebAlgEquivPlanar_symm y)

/-- Applying `(temperleyLiebAlgEquivPlanar R δ n).symm` after `temperleyLiebToPlanar` is the
identity on `TemperleyLieb R δ n`. -/
@[simp, grind =]
theorem temperleyLiebAlgEquivPlanar_symm_temperleyLiebToPlanar {R : Type*} [CommRing R]
    {δ : R} {n : ℕ} (x : TemperleyLieb R δ n) :
    (temperleyLiebAlgEquivPlanar R δ n).symm (temperleyLiebToPlanar R δ n x) = x :=
  (temperleyLiebAlgEquivPlanar R δ n).symm_apply_apply x

/-- **Faithfulness of `temperleyLiebToBrauer`**: over every commutative ring `R`, the canonical
homomorphism `temperleyLiebToBrauer R δ n : TemperleyLieb R δ n →ₐ[R] BrauerAlgebra R δ n` is
injective for every `δ : R` and `n : ℕ`. -/
theorem temperleyLiebToBrauer_injective {R : Type*} [CommRing R] {δ : R} {n : ℕ} :
    Function.Injective (temperleyLiebToBrauer R δ n) :=
  fun _ _ hxy ↦ (temperleyLiebAlgEquivPlanar R δ n).injective
    (Subtype.ext (by simp only [temperleyLiebAlgEquivPlanar_apply, coe_temperleyLiebToPlanar, hxy]))

end AllStrandEquiv

section Bases
open TauCeti.BrauerDiagram TauCeti.BrauerAlgebra PaperLib.BrauerAlgebra

/-- **Planar Brauer diagram basis** of `TemperleyLieb R δ n` over a commutative ring `R`, indexed
by `{D : BrauerDiagram n // D.IsPlanar}` and transported from `PaperLib.BrauerAlgebra.planarBasis`
along `(temperleyLiebAlgEquivPlanar R δ n).symm`. -/
noncomputable def diagramBasis (R : Type*) [CommRing R] (δ : R) (n : ℕ) :
    Module.Basis {D : BrauerDiagram n // D.IsPlanar} R (TemperleyLieb R δ n) :=
  (planarBasis R δ n).map (temperleyLiebAlgEquivPlanar R δ n).symm.toLinearEquiv

/-- Unfolding formula for `TemperleyLieb.diagramBasis`. -/
theorem diagramBasis_def (R : Type*) [CommRing R] (δ : R) (n : ℕ)
    (D : {D : BrauerDiagram n // D.IsPlanar}) :
    diagramBasis R δ n D = (temperleyLiebAlgEquivPlanar R δ n).symm (planarBasis R δ n D) :=
  Module.Basis.map_apply _ _ D

section BasesEval
variable {R : Type*} [CommRing R] {δ : R} {n : ℕ}

/-- `temperleyLiebToPlanar` carries `diagramBasis R δ n D` to `planarBasis R δ n D`. -/
@[simp, grind =]
theorem temperleyLiebToPlanar_diagramBasis (D : {D : BrauerDiagram n // D.IsPlanar}) :
    temperleyLiebToPlanar R δ n (diagramBasis R δ n D) = planarBasis R δ n D := by
  rw [diagramBasis_def, temperleyLiebToPlanar_temperleyLiebAlgEquivPlanar_symm]

/-- `temperleyLiebToBrauer` carries `diagramBasis R δ n D` to `BrauerAlgebra.of D.1`. -/
@[simp, grind =]
theorem temperleyLiebToBrauer_diagramBasis (D : {D : BrauerDiagram n // D.IsPlanar}) :
    temperleyLiebToBrauer R δ n (diagramBasis R δ n D) = BrauerAlgebra.of D.1 := by
  rw [← coe_temperleyLiebToPlanar, temperleyLiebToPlanar_diagramBasis, coe_planarBasis_apply]

/-- Coordinate of `u : TemperleyLieb R δ n` at `D : {D : BrauerDiagram n // D.IsPlanar}` in the
planar Brauer diagram basis `diagramBasis R δ n`. -/
noncomputable def diagramCoeff (u : TemperleyLieb R δ n)
    (D : {D : BrauerDiagram n // D.IsPlanar}) : R :=
  (diagramBasis R δ n).repr u D

/-- Unfolding formula for `TemperleyLieb.diagramCoeff`. -/
theorem diagramCoeff_def (u : TemperleyLieb R δ n) (D : {D : BrauerDiagram n // D.IsPlanar}) :
    diagramCoeff u D = (diagramBasis R δ n).repr u D := by rfl

/-- Kronecker delta evaluation of `diagramCoeff` on `diagramBasis`. -/
@[simp, grind =]
theorem diagramCoeff_diagramBasis (D E : {D : BrauerDiagram n // D.IsPlanar}) :
    diagramCoeff (diagramBasis R δ n D) E = if D = E then 1 else 0 := by
  rw [diagramCoeff_def, Module.Basis.repr_self, Finsupp.single_apply]

/-- Canonical expansion of every `u : TemperleyLieb R δ n` in `diagramBasis R δ n`. -/
@[simp]
theorem sum_diagramCoeff_smul (u : TemperleyLieb R δ n) :
    ∑ D : {D : BrauerDiagram n // D.IsPlanar}, diagramCoeff u D • diagramBasis R δ n D = u :=
  (diagramBasis R δ n).sum_repr u

/-- `diagramCoeff` coincides with the coefficient of `D.1` in `temperleyLiebToBrauer R δ n u`. -/
theorem diagramCoeff_eq_brauer_coeff (u : TemperleyLieb R δ n)
    (D : {D : BrauerDiagram n // D.IsPlanar}) :
    diagramCoeff u D = (temperleyLiebToBrauer R δ n u).coeff D.1 := by
  classical
  let ev : (BrauerDiagram n →₀ R) →ₗ[R] R := Finsupp.lapply D.1
  have h1 : (temperleyLiebToBrauer R δ n u).coeff D.1 =
      ev (coeffLinearEquiv R δ n (temperleyLiebToBrauer R δ n u)) := by
    rw [Finsupp.lapply_apply, coeffLinearEquiv_apply]
  rw [h1]; conv_rhs => rw [← sum_diagramCoeff_smul u]
  rw [map_sum, ← LinearEquiv.coe_toLinearMap (coeffLinearEquiv R δ n), map_sum, map_sum]
  simp only [ev, LinearEquiv.coe_toLinearMap, coeffLinearEquiv_apply, map_smul,
    temperleyLiebToBrauer_diagramBasis, coeff_of, Finsupp.lapply_apply, Finsupp.smul_single_one,
    Finsupp.single_apply, Subtype.coe_inj, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end BasesEval

/-- **Cap-form planar-matching basis** of `TemperleyLieb R δ n` over a commutative ring `R`,
indexed by `PlanarMatching (n + n)` via `PlanarMatching.brauerDiagramEquiv n`. -/
noncomputable def capformBasis (R : Type*) [CommRing R] (δ : R) (n : ℕ) :
    Module.Basis (PlanarMatching (n + n)) R (TemperleyLieb R δ n) :=
  (diagramBasis R δ n).reindex (PlanarMatching.brauerDiagramEquiv n).symm

/-- Unfolding formula for `TemperleyLieb.capformBasis`. -/
theorem capformBasis_def (R : Type*) [CommRing R] (δ : R) (n : ℕ) :
    capformBasis R δ n =
      (diagramBasis R δ n).reindex (PlanarMatching.brauerDiagramEquiv n).symm := by rfl

section CapformEval
variable {R : Type*} [CommRing R] {δ : R} {n : ℕ}

/-- Evaluation of `capformBasis R δ n x` in terms of `diagramBasis` and
`PlanarMatching.brauerDiagramEquiv`. -/
@[grind =]
theorem capformBasis_apply (x : PlanarMatching (n + n)) :
    capformBasis R δ n x = diagramBasis R δ n (PlanarMatching.brauerDiagramEquiv n x) := by
  simp [capformBasis_def]

/-- `temperleyLiebToPlanar` sends `capformBasis R δ n x` to
`planarBasis R δ n (PlanarMatching.brauerDiagramEquiv n x)`. -/
@[simp, grind =]
theorem temperleyLiebToPlanar_capformBasis (x : PlanarMatching (n + n)) :
    temperleyLiebToPlanar R δ n (capformBasis R δ n x) =
      planarBasis R δ n (PlanarMatching.brauerDiagramEquiv n x) := by
  rw [capformBasis_apply, temperleyLiebToPlanar_diagramBasis]

/-- `temperleyLiebToBrauer` sends `capformBasis R δ n x` to
`BrauerAlgebra.of (PlanarMatching.brauerDiagramEquiv n x).1`. -/
@[simp, grind =]
theorem temperleyLiebToBrauer_capformBasis (x : PlanarMatching (n + n)) :
    temperleyLiebToBrauer R δ n (capformBasis R δ n x) =
      BrauerAlgebra.of (PlanarMatching.brauerDiagramEquiv n x).1 := by
  rw [capformBasis_apply, temperleyLiebToBrauer_diagramBasis]

/-- Coordinate of `u : TemperleyLieb R δ n` at `x : PlanarMatching (n + n)` in the cap-form basis
`capformBasis R δ n`. -/
noncomputable def capformCoeff (u : TemperleyLieb R δ n) (x : PlanarMatching (n + n)) : R :=
  (capformBasis R δ n).repr u x

/-- Unfolding formula for `TemperleyLieb.capformCoeff`. -/
theorem capformCoeff_def (u : TemperleyLieb R δ n) (x : PlanarMatching (n + n)) :
    capformCoeff u x = (capformBasis R δ n).repr u x := by rfl

/-- Kronecker delta evaluation of `capformCoeff` on `capformBasis`. -/
@[simp, grind =]
theorem capformCoeff_capformBasis (x y : PlanarMatching (n + n)) :
    capformCoeff (capformBasis R δ n x) y = if x = y then 1 else 0 := by
  rw [capformCoeff_def, Module.Basis.repr_self, Finsupp.single_apply]

/-- Canonical expansion of every `u : TemperleyLieb R δ n` in `capformBasis R δ n`. -/
@[simp]
theorem sum_capformCoeff_smul (u : TemperleyLieb R δ n) :
    ∑ x : PlanarMatching (n + n), capformCoeff u x • capformBasis R δ n x = u :=
  (capformBasis R δ n).sum_repr u

/-- `capformCoeff u x` reads off the Brauer-diagram coefficient of
`(PlanarMatching.brauerDiagramEquiv n x).1` in `temperleyLiebToBrauer R δ n u`. -/
theorem capformCoeff_eq_brauer_coeff (u : TemperleyLieb R δ n) (x : PlanarMatching (n + n)) :
    capformCoeff u x =
      (temperleyLiebToBrauer R δ n u).coeff (PlanarMatching.brauerDiagramEquiv n x).1 := by
  classical
  let ev : (BrauerDiagram n →₀ R) →ₗ[R] R :=
    Finsupp.lapply (PlanarMatching.brauerDiagramEquiv n x).1
  have h1 : (temperleyLiebToBrauer R δ n u).coeff (PlanarMatching.brauerDiagramEquiv n x).1 =
      ev (coeffLinearEquiv R δ n (temperleyLiebToBrauer R δ n u)) := by
    rw [Finsupp.lapply_apply, coeffLinearEquiv_apply]
  rw [h1]; conv_rhs => rw [← sum_capformCoeff_smul u]
  rw [map_sum, ← LinearEquiv.coe_toLinearMap (coeffLinearEquiv R δ n), map_sum, map_sum]
  have hinj : ∀ y x : PlanarMatching (n + n),
      (PlanarMatching.brauerDiagramEquiv n y).1 = (PlanarMatching.brauerDiagramEquiv n x).1 ↔
        y = x :=
    fun y x ↦ Subtype.coe_inj.trans (PlanarMatching.brauerDiagramEquiv n).injective.eq_iff
  simp only [ev, LinearEquiv.coe_toLinearMap, coeffLinearEquiv_apply, map_smul,
    temperleyLiebToBrauer_capformBasis, coeff_of, Finsupp.lapply_apply, Finsupp.smul_single_one,
    Finsupp.single_apply, hinj, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end CapformEval

/-- At the fully nested planar matching `PlanarMatching.nested n`, `capformBasis R δ n` equals `1`.
-/
@[simp, grind =]
theorem capformBasis_nested (R : Type*) [CommRing R] (δ : R) (n : ℕ) :
    capformBasis R δ n (PlanarMatching.nested n) = 1 := by
  apply temperleyLiebToBrauer_injective
  rw [temperleyLiebToBrauer_capformBasis, map_one, brauerDiagramEquiv_nested]
  exact BrauerAlgebra.one_def.symm

/-- Coordinates of `1 : TemperleyLieb R δ n` in `capformBasis R δ n`: `1` at
`PlanarMatching.nested n` and `0` elsewhere. -/
@[simp, grind =]
theorem capformCoeff_one {R : Type*} [CommRing R] {δ : R} {n : ℕ}
    (x : PlanarMatching (n + n)) :
    capformCoeff (1 : TemperleyLieb R δ n) x =
      if x = PlanarMatching.nested n then 1 else 0 := by
  simp_rw [← capformBasis_nested R δ n, capformCoeff_capformBasis, eq_comm]

/-- **Inductive cap-form product rule**: adjoining a straight strand via `strandIncl` to
`capformBasis R δ (m + 1) x` and right-multiplying by `singleRightCup δ (m + 1) a` produces
`capformBasis R δ (m + 2)` at `insertArc ⟨a.val, _⟩ x`. -/
@[simp, grind =]
theorem strandIncl_capformBasis_mul_singleRightCup (R : Type*) [CommRing R] (δ : R) (m : ℕ)
    (x : PlanarMatching ((m + 1) + (m + 1))) (a : Fin (m + 2)) :
    TauCeti.TemperleyLieb.strandIncl (capformBasis R δ (m + 1) x) *
        singleRightCup δ (m + 1) a =
      capformBasis R δ (m + 2)
        (PlanarMatching.cast (by omega) (insertArc ⟨a.val, by omega⟩ x)) := by
  apply temperleyLiebToBrauer_injective
  rw [temperleyLiebToBrauer_strandIncl_mul_singleRightCup (temperleyLiebToBrauer_capformBasis x) a,
    temperleyLiebToBrauer_capformBasis]

/-- **Standard reduced-monomial basis** of `TemperleyLieb R δ (m + 1)` over a commutative ring `R`,
indexed by `TauCeti.TemperleyLieb.ReducedMonomial m`. -/
noncomputable def reducedMonomialBasis (R : Type*) [CommRing R] (δ : R) (m : ℕ) :
    Module.Basis (TauCeti.TemperleyLieb.ReducedMonomial m) R (TemperleyLieb R δ (m + 1)) :=
  Module.Basis.mk (bijective_and_linearIndependent_succ δ m).2
    (TauCeti.TemperleyLieb.span_range_toTL δ m).ge

/-- `reducedMonomialBasis R δ m w` evaluates to `w.toTL δ`. -/
@[simp, grind =]
theorem reducedMonomialBasis_apply (R : Type*) [CommRing R] (δ : R) (m : ℕ)
    (w : TauCeti.TemperleyLieb.ReducedMonomial m) :
    reducedMonomialBasis R δ m w = w.toTL δ :=
  Module.Basis.mk_apply _ _ w

/-- Over any commutative ring `R`, `TemperleyLieb R δ n` is a free `R`-module for every `δ : R` and
`n : ℕ`. -/
theorem module_free (R : Type*) [CommRing R] (δ : R) (n : ℕ) :
    Module.Free R (TemperleyLieb R δ n) := Module.Free.of_basis (diagramBasis R δ n)

/-- Over any commutative ring `R`, `TemperleyLieb R δ n` is a finitely generated `R`-module for
every `δ : R` and `n : ℕ`. -/
theorem module_finite (R : Type*) [CommRing R] (δ : R) (n : ℕ) :
    Module.Finite R (TemperleyLieb R δ n) := Module.Finite.of_basis (diagramBasis R δ n)

/-- Over any nontrivial commutative ring `R`, `TemperleyLieb R δ n` is free of finite rank equal to
the Catalan number `catalan n`. -/
theorem finrank_eq_catalan (R : Type*) [CommRing R] [Nontrivial R] (δ : R) (n : ℕ) :
    Module.finrank R (TemperleyLieb R δ n) = catalan n := by
  rw [Module.finrank_eq_card_basis (diagramBasis R δ n), card_isPlanar]

/-- Over any nontrivial commutative ring `R`, `TemperleyLieb R δ n` has cardinal rank `catalan n`.
-/
theorem rank_eq_catalan (R : Type*) [CommRing R] [Nontrivial R] (δ : R) (n : ℕ) :
    Module.rank R (TemperleyLieb R δ n) = catalan n := by
  rw [rank_eq_card_basis (diagramBasis R δ n), card_isPlanar]

end Bases

section GeneratorNonVanishing
open TauCeti.BrauerAlgebra PaperLib.BrauerAlgebra
variable {R : Type*} [CommSemiring R] {δ : R} {n : ℕ}

/-- Over every commutative semiring `R`, scalar multiples of any generator `e δ i` in
`TemperleyLieb R δ n` determine their scalar uniquely. -/
theorem smul_left_injective_e (i : Fin (n - 1)) :
    Function.Injective fun r : R ↦ r • TauCeti.TemperleyLieb.e δ i := fun r s h ↦ by
  simpa using congrArg (fun x ↦
    (temperleyLiebToBrauer R δ n x).coeff (capCup ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩)) h

/-- Over any nontrivial commutative semiring `R`, every Temperley–Lieb generator `e δ i`
(`i : Fin (n - 1)`) is nonzero. -/
theorem e_ne_zero [Nontrivial R] (i : Fin (n - 1)) :
    (TauCeti.TemperleyLieb.e δ i : TemperleyLieb R δ n) ≠ 0 := fun h ↦
  one_ne_zero <| smul_left_injective_e (R := R) (δ := δ) (n := n) i
    (by dsimp only; rw [one_smul, zero_smul, h])

/-- Over any nontrivial commutative semiring `R`, distinct generator indices give distinct
Temperley–Lieb generators (`e δ i = e δ j ↔ i = j`). -/
theorem e_eq_e_iff [Nontrivial R] {i j : Fin (n - 1)} :
    (TauCeti.TemperleyLieb.e δ i : TemperleyLieb R δ n) = TauCeti.TemperleyLieb.e δ j ↔
      i = j := by
  refine ⟨fun h ↦ ?_, congrArg _⟩
  have hc := congrArg (fun x ↦
    (temperleyLiebToBrauer R δ n x).coeff (capCup ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩)) h
  simp only [temperleyLiebToBrauer_e, coeff_of, Finsupp.single_apply, ite_true] at hc
  split_ifs at hc with heq
  · rcases (capCup_eq_capCup_iff (Fin.ne_of_val_ne (by dsimp only; omega))).mp heq.symm with
      ⟨hi, -⟩ | ⟨hi, hj⟩
    · exact Fin.ext (Fin.mk.inj hi)
    · have := Fin.mk.inj hi; have := Fin.mk.inj hj; omega
  · exact absurd hc.symm zero_ne_one

/-- Concrete rank benchmark on `n = 4` strands over `ℤ`: `TemperleyLieb ℤ 2 4` is free of rank
`14` (`= catalan 4`). -/
theorem finrank_four_int : Module.finrank ℤ (TemperleyLieb ℤ (2 : ℤ) 4) = 14 := by
  have h := finrank_eq_catalan ℤ (2 : ℤ) 4
  rw [catalan_eq_centralBinom_div] at h; exact h.trans (by decide)

/-- Concrete non-vanishing benchmark on `n = 4` strands over `ℤ`: all three generators `e 2 0`,
`e 2 1`, `e 2 2` of `TemperleyLieb ℤ 2 4` are nonzero. -/
theorem e_ne_zero_four_int (i : Fin 3) :
    (TauCeti.TemperleyLieb.e (2 : ℤ) i : TemperleyLieb ℤ (2 : ℤ) 4) ≠ 0 :=
  e_ne_zero (R := ℤ) (δ := (2 : ℤ)) (n := 4) i

end GeneratorNonVanishing
end TemperleyLieb

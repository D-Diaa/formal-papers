/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.KnotTheory.Reidemeister.PolyakMinimalFourMoves.ArnoldCurveInvariants
public import TauCeti.KnotTheory.PDCode.Oriented.Reidemeister.Three.Basic
public import TauCeti.KnotTheory.PDCode.Oriented.Reidemeister.Three.Component

import PaperLib.KnotTheory.PDCode.Region.Basic
import PaperLib.KnotTheory.PDCode.Region.Triangle
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Cases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.KnotTheory.PDCode.Oriented.Component

/-!
# Arnold Triple-Point Perestroika Jump Laws (Reidemeister III)

Proves V. I. Arnold's triple-point jump identities for `(J⁺, J⁻, St)` under
`TauCeti.OrientedPDCode.reidemeisterThree`: `ΔJ⁻ = 0`, `ΔJ⁺ = 0`, and
`ΔSt = triplePointSign D c e ∈ {-1, +1}`. All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.KnotTheory.BKLDowkerPolyak.{reidemeisterThreeWindingNum, triplePointSign}`

## Main results

* `PaperLib.KnotTheory.BKLDowkerPolyak.arnoldJMinus_reidemeisterThree`,
  `arnoldJPlus_reidemeisterThree`, `triplePointSign_eq_one_or_neg_one`,
  `arnoldSt_reidemeisterThree`

## References

* V. I. Arnold, *Topological Invariants of Plane Curves and Caustics*, AMS (1994).
* O. Viro, *Amer. Math. Soc. Transl. Ser. 2*, 173 (1996), 231–252; A. Shumakovich,
  *Algebra i Analiz* 7 (1995), 165–199.
-/

namespace PaperLib.KnotTheory.BKLDowkerPolyak

public section

open TauCeti

section ReidemeisterThree

variable {n : ℕ} (D : OrientedPDCode n) (lam : D.toPDCode.Face → ℤ)
  (c : Fin 3 ↪ Fin n)

private theorem r3_finRotate_val_eq_add_one {m : ℕ} {x : Fin m}
    (hx : (finRotate m x : ℕ) ≠ 0) :
    (finRotate m x : ℕ) = (x : ℕ) + 1 := by
  cases m with
  | zero => exact Fin.elim0 x
  | succ m =>
    have hlt : (x : ℕ) < m + 1 := x.isLt
    by_cases hm0 : m = 0
    · subst hm0
      have hx0 : x = 0 := Fin.ext (by omega)
      subst hx0
      exact absurd (by decide : (finRotate 1 0 : ℕ) = 0) hx
    · have h1v : ((1 : Fin (m + 1)) : ℕ) = 1 := by
        change 1 % (m + 1) = 1; exact Nat.mod_eq_of_lt (by omega)
      by_cases hlast : (x : ℕ) = m
      · exfalso; apply hx
        simp only [finRotate_apply, Fin.val_add, hlast, h1v, Nat.mod_self]
      · simp only [finRotate_apply, Fin.val_add, h1v]
        exact Nat.mod_eq_of_lt (by omega)

/-- Induced winding numbering on `D.reidemeisterThree c`: every exterior face keeps its value
under `D.reidemeisterThreeFaceEquiv c h`, while the inverted central triangle `T` receives
`λ(S) - d₀ - d₁ + d₂` matching the three flipped triangle-boundary strands. -/
noncomputable def reidemeisterThreeWindingNum (h : D.toPDCode.HasReidemeisterThreeTriangleArcs c) :
    (D.reidemeisterThree c).toPDCode.Face → ℤ :=
  fun f' =>
    let φ := D.reidemeisterThreeFaceEquiv c h
    let S := D.toPDCode.face (D.crossing (c 0) 1)
    if φ.symm f' = S then
      lam S - (if D.orientation (D.crossing (c 0) 0) then 1 else -1)
            - (if D.orientation (D.crossing (c 0) 1) then 1 else -1)
            + (if D.orientation (D.crossing (c 1) 1) then 1 else -1)
    else lam (φ.symm f')

private theorem triangleFace_mem_iff (h : D.toPDCode.HasReidemeisterThreeTriangleArcs c)
    (x : Fin (4 * n)) :
    D.toPDCode.face x = D.toPDCode.face (D.crossing (c 0) 1) ↔
      x = D.crossing (c 0) 1 ∨ x = D.crossing (c 1) 0 ∨ x = D.crossing (c 2) 3 := by
  obtain ⟨he02, he11, he01⟩ := (PDCode.hasReidemeisterThreeTriangleArcs_iff D.toPDCode c).mp h
  have hp0 : D.toPDCode.facePerm (D.crossing (c 0) 1) = D.crossing (c 1) 0 := by
    rw [PDCode.facePerm_apply, PDCode.crossing_apply, PDCode.crossingRotation_crossing]
    exact he02
  have hp1 : D.toPDCode.facePerm (D.crossing (c 1) 0) = D.crossing (c 2) 3 := by
    rw [PDCode.facePerm_apply, PDCode.crossing_apply, PDCode.crossingRotation_crossing]
    exact he11
  have hp2 : D.toPDCode.facePerm (D.crossing (c 2) 3) = D.crossing (c 0) 1 := by
    rw [PDCode.facePerm_apply, PDCode.crossing_apply, PDCode.crossingRotation_crossing]
    have h20 : (3 : Fin 4) + 1 = 0 := by decide
    rw [h20, ← he01, D.edgePair.prop.apply_apply]
  constructor
  · intro hfx
    have hfx' := hfx.symm
    rw [PDCode.face_eq_face_iff] at hfx'
    rcases hfx' with ⟨k, rfl⟩
    have hpow : ∀ m : ℤ,
        (D.toPDCode.facePerm ^ m) (D.crossing (c 0) 1) = D.crossing (c 0) 1 ∨
        (D.toPDCode.facePerm ^ m) (D.crossing (c 0) 1) = D.crossing (c 1) 0 ∨
        (D.toPDCode.facePerm ^ m) (D.crossing (c 0) 1) = D.crossing (c 2) 3 := by
      have hsucc : ∀ y, (y = D.crossing (c 0) 1 ∨ y = D.crossing (c 1) 0 ∨
          y = D.crossing (c 2) 3) →
          (D.toPDCode.facePerm y = D.crossing (c 0) 1 ∨
           D.toPDCode.facePerm y = D.crossing (c 1) 0 ∨
           D.toPDCode.facePerm y = D.crossing (c 2) 3) := by
        rintro y (rfl | rfl | rfl)
        · exact Or.inr (Or.inl hp0)
        · exact Or.inr (Or.inr hp1)
        · exact Or.inl hp2
      have hpred : ∀ y, (y = D.crossing (c 0) 1 ∨ y = D.crossing (c 1) 0 ∨
          y = D.crossing (c 2) 3) →
          (D.toPDCode.facePerm.symm y = D.crossing (c 0) 1 ∨
           D.toPDCode.facePerm.symm y = D.crossing (c 1) 0 ∨
           D.toPDCode.facePerm.symm y = D.crossing (c 2) 3) := by
        rintro y (rfl | rfl | rfl)
        · exact Or.inr (Or.inr ((Equiv.symm_apply_eq _).mpr hp2.symm))
        · exact Or.inl ((Equiv.symm_apply_eq _).mpr hp0.symm)
        · exact Or.inr (Or.inl ((Equiv.symm_apply_eq _).mpr hp1.symm))
      intro m
      refine Int.induction_on m (Or.inl (by simp)) ?_ ?_
      · intro k ih
        rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]
        exact hsucc _ ih
      · intro k ih
        rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
        exact hpred _ ih
    exact hpow k
  · rintro (rfl | rfl | rfl)
    · rfl
    · rw [← hp0, PDCode.face_facePerm]
    · rw [← hp1, PDCode.face_facePerm, ← hp0, PDCode.face_facePerm]

private theorem r3_crossing_inj {i j : Fin n} {s t : Fin 4}
    (h : D.crossing i s = D.crossing j t) : i = j ∧ s = t := by
  rw [PDCode.crossing_apply, PDCode.crossing_apply] at h
  have hp := (PDCode.crossingSlotEquiv n).injective (D.halfEdge.injective h)
  exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩

private theorem triangleFace_ne_of_ne_slots (h : D.toPDCode.HasReidemeisterThreeTriangleArcs c)
    {i : Fin n} {s : Fin 4}
    (h0 : i ≠ c 0 ∨ s ≠ 1) (h1 : i ≠ c 1 ∨ s ≠ 0) (h2 : i ≠ c 2 ∨ s ≠ 3) :
    D.toPDCode.face (D.crossing i s) ≠ D.toPDCode.face (D.crossing (c 0) 1) := by
  intro heq
  rcases (triangleFace_mem_iff D c h (D.crossing i s)).mp heq with hm | hm | hm
  · have := r3_crossing_inj D hm; exact h0.elim (· this.1) (· this.2)
  · have := r3_crossing_inj D hm; exact h1.elim (· this.1) (· this.2)
  · have := r3_crossing_inj D hm; exact h2.elim (· this.1) (· this.2)

private theorem reidemeisterThreeWindingNum_apply_eq_lam
    (h : D.toPDCode.HasReidemeisterThreeTriangleArcs c) {f : D.toPDCode.Face}
    (hf : f ≠ D.toPDCode.face (D.crossing (c 0) 1)) :
    reidemeisterThreeWindingNum D lam c h (D.reidemeisterThreeFaceEquiv c h f) = lam f := by
  simp only [reidemeisterThreeWindingNum, Equiv.symm_apply_apply,
    ite_eq_right_iff.mpr (fun h' => absurd h' hf)]

private theorem reidemeisterThreeWindingNum_apply_triangle
    (h : D.toPDCode.HasReidemeisterThreeTriangleArcs c) :
    reidemeisterThreeWindingNum D lam c h
        (D.reidemeisterThreeFaceEquiv c h (D.toPDCode.face (D.crossing (c 0) 1))) =
      lam (D.toPDCode.face (D.crossing (c 0) 1))
        - (if D.orientation (D.crossing (c 0) 0) then 1 else -1)
        - (if D.orientation (D.crossing (c 0) 1) then 1 else -1)
        + (if D.orientation (D.crossing (c 1) 1) then 1 else -1) := by
  simp only [reidemeisterThreeWindingNum, Equiv.symm_apply_apply, ↓reduceIte]

private theorem reidemeisterThree_crossing_apply (i : Fin n) (s : Fin 4) :
    (D.reidemeisterThree c).crossing i s = D.crossing i s := by
  rw [OrientedPDCode.toPDCode_reidemeisterThree]
  exact D.toPDCode.reidemeisterThree_crossing c i s

private theorem r3_triangle_orientations (h : D.toPDCode.HasReidemeisterThreeTriangleArcs c) :
    let b₀ := D.orientation (D.crossing (c 0) 0)
    let b₁ := D.orientation (D.crossing (c 0) 1)
    let b₂ := D.orientation (D.crossing (c 1) 1)
    D.orientation (D.crossing (c 0) 2) = !b₀ ∧
    D.orientation (D.crossing (c 0) 3) = !b₁ ∧
    D.orientation (D.crossing (c 1) 0) = b₀ ∧
    D.orientation (D.crossing (c 1) 2) = !b₀ ∧
    D.orientation (D.crossing (c 1) 3) = !b₂ ∧
    D.orientation (D.crossing (c 2) 0) = !b₁ ∧
    D.orientation (D.crossing (c 2) 1) = b₂ ∧
    D.orientation (D.crossing (c 2) 2) = b₁ ∧
    D.orientation (D.crossing (c 2) 3) = !b₂ := by
  obtain ⟨he02, he11, he01⟩ := (PDCode.hasReidemeisterThreeTriangleArcs_iff D.toPDCode c).mp h
  have hopp (j : Fin n) (s : Fin 4) :
      D.orientation (D.crossing j (s + 2)) = !D.orientation (D.crossing j s) := by
    have h1 := D.orientation_crossingTurn (D.crossing j s)
    rw [PDCode.crossing_apply, PDCode.crossingTurn_crossing,
      PDCode.oppositeCrossingSlot_apply, ← PDCode.crossing_apply] at h1
    exact h1
  have h02 : D.orientation (D.crossing (c 0) 2) = !D.orientation (D.crossing (c 0) 0) :=
    hopp (c 0) 0
  have h03 : D.orientation (D.crossing (c 0) 3) = !D.orientation (D.crossing (c 0) 1) :=
    hopp (c 0) 1
  have h10 : D.orientation (D.crossing (c 1) 0) = D.orientation (D.crossing (c 0) 0) := by
    rw [← he02, D.orientation_edgePair, h02, Bool.not_not]
  have h12 : D.orientation (D.crossing (c 1) 2) = !D.orientation (D.crossing (c 0) 0) := by
    rw [show (2 : Fin 4) = 0 + 2 from rfl, hopp (c 1) 0, h10]
  have h13 : D.orientation (D.crossing (c 1) 3) = !D.orientation (D.crossing (c 1) 1) :=
    hopp (c 1) 1
  have h20 : D.orientation (D.crossing (c 2) 0) = !D.orientation (D.crossing (c 0) 1) := by
    rw [← he01, D.orientation_edgePair]
  have h22 : D.orientation (D.crossing (c 2) 2) = D.orientation (D.crossing (c 0) 1) := by
    rw [show (2 : Fin 4) = 0 + 2 from rfl, hopp (c 2) 0, h20, Bool.not_not]
  have h23 : D.orientation (D.crossing (c 2) 3) = !D.orientation (D.crossing (c 1) 1) := by
    rw [← he11, D.orientation_edgePair]
  have h21 : D.orientation (D.crossing (c 2) 1) = D.orientation (D.crossing (c 1) 1) := by
    have := hopp (c 2) 3
    rw [show (3 : Fin 4) + 2 = 1 from by decide, h23, Bool.not_not] at this
    exact this
  exact ⟨h02, h03, h10, h12, h13, h20, h21, h22, h23⟩

private theorem r3_exterior_windingNums (h : D.toPDCode.HasReidemeisterThreeTriangleArcs c)
    (hlam : D.IsAlexanderNumbering lam) :
    let s := lam (D.toPDCode.face (D.crossing (c 0) 1))
    let d₀ : ℤ := if D.orientation (D.crossing (c 0) 0) then 1 else -1
    let d₁ : ℤ := if D.orientation (D.crossing (c 0) 1) then 1 else -1
    let d₂ : ℤ := if D.orientation (D.crossing (c 1) 1) then 1 else -1
    lam (D.toPDCode.face (D.crossing (c 0) 0)) = s - d₁ ∧
    lam (D.toPDCode.face (D.crossing (c 2) 1)) = s - d₁ + d₂ ∧
    lam (D.toPDCode.face (D.crossing (c 2) 2)) = s + d₂ ∧
    lam (D.toPDCode.face (D.crossing (c 1) 2)) = s - d₀ + d₂ ∧
    lam (D.toPDCode.face (D.crossing (c 1) 3)) = s - d₀ ∧
    lam (D.toPDCode.face (D.crossing (c 0) 3)) = s - d₀ - d₁ := by
  intro s d₀ d₁ d₂
  have hlam' := (OrientedPDCode.isAlexanderNumbering_iff D lam).mp hlam
  have htf := D.toPDCode.reidemeisterThree_triangle_faces c h
  dsimp only at htf
  have hori := r3_triangle_orientations D c h
  dsimp only at hori
  have hstep (j : Fin n) (t : Fin 4) :
      lam (D.toPDCode.face (D.crossing j t)) - lam (D.toPDCode.face (D.crossing j (t - 1))) =
        if D.orientation (D.crossing j t) then 1 else -1 := by
    have hfp : D.toPDCode.face (D.edgePair.val (D.crossing j t)) =
        D.toPDCode.face (D.crossing j (t - 1)) := by
      have h1 : D.toPDCode.facePerm (D.crossing j (t - 1)) =
          D.edgePair.val (D.crossing j ((t - 1) + 1)) := by
        rw [PDCode.facePerm_apply, PDCode.crossing_apply, PDCode.crossingRotation_crossing]
      rw [show (t - 1) + 1 = t by abel] at h1
      rw [← h1, PDCode.face_facePerm]
    rw [← hfp]; exact hlam' (D.crossing j t)
  have h01 := hstep (c 0) 1
  have h02 := hstep (c 0) 2
  have h11 := hstep (c 1) 1
  have h00 := hstep (c 0) 0
  have h12 := hstep (c 1) 2
  have h21 := hstep (c 2) 1
  rw [show (1 : Fin 4) - 1 = 0 by decide] at h01 h11 h21
  rw [show (2 : Fin 4) - 1 = 1 by decide] at h02 h12
  rw [show (0 : Fin 4) - 1 = 3 by decide] at h00
  rw [htf.1.1] at h02
  rw [htf.1.2.1, htf.1.2.2.1] at h11
  rw [htf.1.2.2.1] at h12
  rw [htf.1.2.2.2.1] at h21
  rw [hori.1] at h02
  rw [hori.2.2.2.1] at h12
  rw [hori.2.2.2.2.2.2.1] at h21
  dsimp only [s, d₀, d₁, d₂]
  cases hb0 : D.orientation (D.crossing (c 0) 0) <;>
    cases hb1 : D.orientation (D.crossing (c 0) 1) <;>
    cases hb2 : D.orientation (D.crossing (c 1) 1) <;>
    simp only [hb0, hb1, hb2, ↓reduceIte, Bool.not_true, Bool.not_false,
      Bool.false_eq_true] at h01 h02 h11 h00 h12 h21 ⊢ <;>
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

private theorem r3_new_face_values (h : D.toPDCode.HasReidemeisterThreeTriangleArcs c) :
    let D' := D.reidemeisterThree c
    let lam' := reidemeisterThreeWindingNum D lam c h
    let F₀ := lam (D.toPDCode.face (D.crossing (c 0) 0))
    let F₁ := lam (D.toPDCode.face (D.crossing (c 2) 1))
    let F₂ := lam (D.toPDCode.face (D.crossing (c 2) 2))
    let F₃ := lam (D.toPDCode.face (D.crossing (c 1) 2))
    let F₄ := lam (D.toPDCode.face (D.crossing (c 1) 3))
    let F₅ := lam (D.toPDCode.face (D.crossing (c 0) 3))
    let T := lam (D.toPDCode.face (D.crossing (c 0) 1))
        - (if D.orientation (D.crossing (c 0) 0) then 1 else -1)
        - (if D.orientation (D.crossing (c 0) 1) then 1 else -1)
        + (if D.orientation (D.crossing (c 1) 1) then 1 else -1)
    (lam' (D'.toPDCode.face (D.crossing (c 0) 0)) = F₅ ∧
     lam' (D'.toPDCode.face (D.crossing (c 0) 1)) = T ∧
     lam' (D'.toPDCode.face (D.crossing (c 0) 2)) = F₃ ∧
     lam' (D'.toPDCode.face (D.crossing (c 0) 3)) = F₄) ∧
    (lam' (D'.toPDCode.face (D.crossing (c 1) 0)) = F₀ ∧
     lam' (D'.toPDCode.face (D.crossing (c 1) 1)) = F₁ ∧
     lam' (D'.toPDCode.face (D.crossing (c 1) 2)) = T ∧
     lam' (D'.toPDCode.face (D.crossing (c 1) 3)) = F₅) ∧
    (lam' (D'.toPDCode.face (D.crossing (c 2) 0)) = F₁ ∧
     lam' (D'.toPDCode.face (D.crossing (c 2) 1)) = F₂ ∧
     lam' (D'.toPDCode.face (D.crossing (c 2) 2)) = F₃ ∧
     lam' (D'.toPDCode.face (D.crossing (c 2) 3)) = T) := by
  intro D' lam' F₀ F₁ F₂ F₃ F₄ F₅ T
  dsimp only [D', lam', F₀, F₁, F₂, F₃, F₄, F₅, T]
  have htf := D.toPDCode.reidemeisterThree_triangle_faces c h
  dsimp only at htf
  have hne01 : c 0 ≠ c 1 := fun e => absurd (c.injective e) (by decide)
  have hne02 : c 0 ≠ c 2 := fun e => absurd (c.injective e) (by decide)
  have hne12 : c 1 ≠ c 2 := fun e => absurd (c.injective e) (by decide)
  have hneF0 : D.toPDCode.face (D.crossing (c 0) 0) ≠ D.toPDCode.face (D.crossing (c 0) 1) :=
    triangleFace_ne_of_ne_slots D c h (Or.inr (by decide)) (Or.inl hne01) (Or.inl hne02)
  have hneF1 : D.toPDCode.face (D.crossing (c 2) 1) ≠ D.toPDCode.face (D.crossing (c 0) 1) :=
    triangleFace_ne_of_ne_slots D c h (Or.inl hne02.symm) (Or.inl hne12.symm) (Or.inr (by decide))
  have hneF2 : D.toPDCode.face (D.crossing (c 2) 2) ≠ D.toPDCode.face (D.crossing (c 0) 1) :=
    triangleFace_ne_of_ne_slots D c h (Or.inl hne02.symm) (Or.inl hne12.symm) (Or.inr (by decide))
  have hneF3 : D.toPDCode.face (D.crossing (c 1) 2) ≠ D.toPDCode.face (D.crossing (c 0) 1) :=
    triangleFace_ne_of_ne_slots D c h (Or.inl hne01.symm) (Or.inr (by decide)) (Or.inl hne12)
  have hneF4 : D.toPDCode.face (D.crossing (c 1) 3) ≠ D.toPDCode.face (D.crossing (c 0) 1) :=
    triangleFace_ne_of_ne_slots D c h (Or.inl hne01.symm) (Or.inr (by decide)) (Or.inl hne12)
  have hneF5 : D.toPDCode.face (D.crossing (c 0) 3) ≠ D.toPDCode.face (D.crossing (c 0) 1) :=
    triangleFace_ne_of_ne_slots D c h (Or.inr (by decide)) (Or.inl hne01) (Or.inl hne02)
  have hcorner_surj (j : Fin 3) (s : Fin 4) : ∃ k : Fin 4, D.cornerSlot (c j) k = s := by
    by_cases hs : D.crossingSign (c j) = 1
    · refine ⟨s - D.overOutgoingSlot (c j), ?_⟩
      rw [OrientedPDCode.cornerSlot_def]; simp [hs]
    · refine ⟨![(1 : Fin 4), 0, 3, 2] (s - D.overOutgoingSlot (c j)), ?_⟩
      rw [OrientedPDCode.cornerSlot_def]
      have hinv : ∀ t : Fin 4, ![(1 : Fin 4), 0, 3, 2] (![(1 : Fin 4), 0, 3, 2] t) = t := by
        intro t; fin_cases t <;> rfl
      simp [hs, hinv]
  have hslot_face (j : Fin 3) (s : Fin 4) :
      (D.reidemeisterThree c).toPDCode.face (D.crossing (c (Equiv.swap 0 2 j)) s) =
        ((![![D.reidemeisterThreeFaceEquiv c h (D.toPDCode.face (D.crossing (c 2) 1)),
              D.reidemeisterThreeFaceEquiv c h (D.toPDCode.face (D.crossing (c 2) 2)),
              D.reidemeisterThreeFaceEquiv c h (D.toPDCode.face (D.crossing (c 1) 2)),
              (D.reidemeisterThree c).toPDCode.face (D.crossing (c 0) 1)],
            ![D.reidemeisterThreeFaceEquiv c h (D.toPDCode.face (D.crossing (c 0) 0)),
              D.reidemeisterThreeFaceEquiv c h (D.toPDCode.face (D.crossing (c 2) 1)),
              (D.reidemeisterThree c).toPDCode.face (D.crossing (c 0) 1),
              D.reidemeisterThreeFaceEquiv c h (D.toPDCode.face (D.crossing (c 0) 3))],
            ![D.reidemeisterThreeFaceEquiv c h (D.toPDCode.face (D.crossing (c 0) 3)),
              (D.reidemeisterThree c).toPDCode.face (D.crossing (c 0) 1),
              D.reidemeisterThreeFaceEquiv c h (D.toPDCode.face (D.crossing (c 1) 2)),
              D.reidemeisterThreeFaceEquiv c h (D.toPDCode.face (D.crossing (c 1) 3))]] :
          Fin 3 → Fin 4 → (D.reidemeisterThree c).toPDCode.Face) j) s := by
    obtain ⟨k, hk⟩ := hcorner_surj j s
    have hct := (D.corners_reidemeisterThree_triangle c h j k).2
    have hcs := D.cornerSlot_reidemeisterThree_triangle c h (Equiv.swap 0 2 j) k
    rw [Equiv.swap_apply_self] at hcs
    rw [OrientedPDCode.cornerFace_def, hcs, hk, reidemeisterThree_crossing_apply] at hct
    exact hct
  have hT_mem : ∀ x : Fin (4 * n),
      (D.reidemeisterThree c).toPDCode.face x =
        (D.reidemeisterThree c).toPDCode.face (D.crossing (c 0) 1) ↔
      x = D.crossing (c 0) 1 ∨ x = D.crossing (c 1) 2 ∨ x = D.crossing (c 2) 3 := by
    obtain ⟨ha01, ha12, ha23⟩ := D.toPDCode.reidemeisterThree_triangleArcs c h
    have hep' : ∀ y, (D.reidemeisterThree c).edgePair.val y =
        (D.toPDCode.reidemeisterThree c).edgePair.val y := fun y => by
      rw [OrientedPDCode.toPDCode_reidemeisterThree]
    have hfp0 : (D.reidemeisterThree c).toPDCode.facePerm (D.crossing (c 0) 1) =
        D.crossing (c 2) 3 := by
      rw [← reidemeisterThree_crossing_apply D c (c 0) 1, PDCode.facePerm_apply,
        PDCode.crossing_apply, PDCode.crossingRotation_crossing,
        reidemeisterThree_crossing_apply, show (1 : Fin 4) + 1 = 2 from rfl, hep']
      exact ha23
    have hfp2 : (D.reidemeisterThree c).toPDCode.facePerm (D.crossing (c 2) 3) =
        D.crossing (c 1) 2 := by
      rw [← reidemeisterThree_crossing_apply D c (c 2) 3, PDCode.facePerm_apply,
        PDCode.crossing_apply, PDCode.crossingRotation_crossing,
        reidemeisterThree_crossing_apply, show (3 : Fin 4) + 1 = 0 by decide, hep']
      have := congrArg (D.toPDCode.reidemeisterThree c).edgePair.val ha12
      rw [(D.toPDCode.reidemeisterThree c).edgePair.prop.apply_apply] at this
      exact this.symm
    have hfp1 : (D.reidemeisterThree c).toPDCode.facePerm (D.crossing (c 1) 2) =
        D.crossing (c 0) 1 := by
      rw [← reidemeisterThree_crossing_apply D c (c 1) 2, PDCode.facePerm_apply,
        PDCode.crossing_apply, PDCode.crossingRotation_crossing,
        reidemeisterThree_crossing_apply, show (2 : Fin 4) + 1 = 3 from rfl, hep']
      have := congrArg (D.toPDCode.reidemeisterThree c).edgePair.val ha01
      rw [(D.toPDCode.reidemeisterThree c).edgePair.prop.apply_apply] at this
      exact this.symm
    intro x
    constructor
    · intro hfx
      have hfx' := hfx.symm
      rw [PDCode.face_eq_face_iff] at hfx'
      rcases hfx' with ⟨k, rfl⟩
      have hpow : ∀ m : ℤ,
          ((D.reidemeisterThree c).toPDCode.facePerm ^ m) (D.crossing (c 0) 1) =
            D.crossing (c 0) 1 ∨
          ((D.reidemeisterThree c).toPDCode.facePerm ^ m) (D.crossing (c 0) 1) =
            D.crossing (c 1) 2 ∨
          ((D.reidemeisterThree c).toPDCode.facePerm ^ m) (D.crossing (c 0) 1) =
            D.crossing (c 2) 3 := by
        intro m
        refine Int.induction_on m (Or.inl (by simp)) ?_ ?_
        · intro k ih
          rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]
          rcases ih with h1 | h1 | h1
          · exact Or.inr (Or.inr (by rw [h1, hfp0]))
          · exact Or.inl (by rw [h1, hfp1])
          · exact Or.inr (Or.inl (by rw [h1, hfp2]))
        · intro k ih
          rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
          rcases ih with h1 | h1 | h1
          · exact Or.inr (Or.inl (by rw [h1]; exact (Equiv.symm_apply_eq _).mpr hfp1.symm))
          · exact Or.inr (Or.inr (by rw [h1]; exact (Equiv.symm_apply_eq _).mpr hfp2.symm))
          · exact Or.inl (by rw [h1]; exact (Equiv.symm_apply_eq _).mpr hfp0.symm)
      exact hpow k
    · rintro (rfl | rfl | rfl)
      · rfl
      · rw [← hfp1, PDCode.face_facePerm]
      · rw [← hfp0, PDCode.face_facePerm]
  have hT_ne_slot {i : Fin n} {s : Fin 4}
      (h0 : i ≠ c 0 ∨ s ≠ 1) (h1 : i ≠ c 1 ∨ s ≠ 2) (h2 : i ≠ c 2 ∨ s ≠ 3) :
      (D.reidemeisterThree c).toPDCode.face (D.crossing i s) ≠
        (D.reidemeisterThree c).toPDCode.face (D.crossing (c 0) 1) := by
    intro heq
    rcases (hT_mem (D.crossing i s)).mp heq with hm | hm | hm
    · have := r3_crossing_inj D hm; exact h0.elim (· this.1) (· this.2)
    · have := r3_crossing_inj D hm; exact h1.elim (· this.1) (· this.2)
    · have := r3_crossing_inj D hm; exact h2.elim (· this.1) (· this.2)
  have hT_eq : (D.reidemeisterThree c).toPDCode.face (D.crossing (c 0) 1) =
      D.reidemeisterThreeFaceEquiv c h (D.toPDCode.face (D.crossing (c 0) 1)) := by
    symm
    apply (Equiv.eq_symm_apply (D.reidemeisterThreeFaceEquiv c h)).mp
    by_contra hne
    set f := (D.reidemeisterThreeFaceEquiv c h).symm
      ((D.reidemeisterThree c).toPDCode.face (D.crossing (c 0) 1))
    obtain ⟨x, hx⟩ := D.toPDCode.face_surjective f
    obtain ⟨z, rfl⟩ := D.halfEdge.surjective x
    obtain ⟨⟨i, s⟩, rfl⟩ := (PDCode.crossingSlotEquiv n).surjective z
    rw [← PDCode.crossing_apply] at hx
    have hf_eq : D.reidemeisterThreeFaceEquiv c h (D.toPDCode.face (D.crossing i s)) =
        (D.reidemeisterThree c).toPDCode.face (D.crossing (c 0) 1) := by
      rw [hx, Equiv.apply_symm_apply]
    by_cases hi : i ∈ Set.range c
    · rcases hi with ⟨l, rfl⟩
      have hneS : D.toPDCode.face (D.crossing (c l) s) ≠ D.toPDCode.face (D.crossing (c 0) 1) := by
        intro hS; exact hne (hx.symm.trans hS).symm
      have h00 := hslot_face 2 0; have h02 := hslot_face 2 2; have h03 := hslot_face 2 3
      have h10 := hslot_face 1 0; have h11 := hslot_face 1 1; have h13 := hslot_face 1 3
      have h20 := hslot_face 0 0; have h21 := hslot_face 0 1; have h22 := hslot_face 0 2
      simp only [Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 3) ≠ 0) (by decide : (1 : Fin 3) ≠ 2),
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h00 h02 h03 h10 h11 h13
      simp only [Equiv.swap_apply_left,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h20 h21 h22
      rcases (show l = 0 ∨ l = 1 ∨ l = 2 by omega) with rfl | rfl | rfl <;>
        rcases (show s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 by omega) with rfl | rfl | rfl | rfl
      · exact hT_ne_slot (Or.inl hne01.symm) (Or.inr (by decide)) (Or.inl hne12) (h10.trans hf_eq)
      · exact hneS rfl
      · exact hT_ne_slot (Or.inr (by decide)) (Or.inl hne01) (Or.inl hne02)
          (h03.trans (by rw [← htf.1.1, hf_eq]))
      · exact hT_ne_slot (Or.inr (by decide)) (Or.inl hne01) (Or.inl hne02) (h00.trans hf_eq)
      · exact hneS htf.1.2.1
      · exact hT_ne_slot (Or.inl hne02.symm) (Or.inl hne12.symm) (Or.inr (by decide))
          (h21.trans (by rw [← htf.1.2.2.1, hf_eq]))
      · exact hT_ne_slot (Or.inr (by decide)) (Or.inl hne01) (Or.inl hne02) (h02.trans hf_eq)
      · exact hT_ne_slot (Or.inr (by decide)) (Or.inl hne01) (Or.inl hne02) (h03.trans hf_eq)
      · exact hT_ne_slot (Or.inl hne01.symm) (Or.inr (by decide)) (Or.inl hne12)
          (h10.trans (by rw [← htf.1.2.2.2.1, hf_eq]))
      · exact hT_ne_slot (Or.inl hne01.symm) (Or.inr (by decide)) (Or.inl hne12) (h11.trans hf_eq)
      · exact hT_ne_slot (Or.inl hne02.symm) (Or.inl hne12.symm) (Or.inr (by decide))
          (h21.trans hf_eq)
      · exact hneS htf.1.2.2.2.2
    · rw [D.reidemeisterThreeFaceEquiv_face_of_notMem c h hi s] at hf_eq
      exact hT_ne_slot (Or.inl fun h0 => hi ⟨0, h0.symm⟩) (Or.inl fun h1 => hi ⟨1, h1.symm⟩)
        (Or.inl fun h2 => hi ⟨2, h2.symm⟩) hf_eq
  have h00 := hslot_face 2 0; have h02 := hslot_face 2 2; have h03 := hslot_face 2 3
  have h10 := hslot_face 1 0; have h11 := hslot_face 1 1; have h12 := hslot_face 1 2
  have h13 := hslot_face 1 3
  have h20 := hslot_face 0 0; have h21 := hslot_face 0 1; have h22 := hslot_face 0 2
  have h23 := hslot_face 0 3
  simp only [Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 3) ≠ 0) (by decide : (1 : Fin 3) ≠ 2),
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h00 h02 h03 h10 h11 h12 h13
  simp only [Equiv.swap_apply_left,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h20 h21 h22 h23
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [h00, reidemeisterThreeWindingNum_apply_eq_lam D lam c h hneF5]
  · rw [hT_eq, reidemeisterThreeWindingNum_apply_triangle]
  · rw [h02, reidemeisterThreeWindingNum_apply_eq_lam D lam c h hneF3]
  · rw [h03, reidemeisterThreeWindingNum_apply_eq_lam D lam c h hneF4]
  · rw [h10, reidemeisterThreeWindingNum_apply_eq_lam D lam c h hneF0]
  · rw [h11, reidemeisterThreeWindingNum_apply_eq_lam D lam c h hneF1]
  · rw [h12, hT_eq, reidemeisterThreeWindingNum_apply_triangle]
  · rw [h13, reidemeisterThreeWindingNum_apply_eq_lam D lam c h hneF5]
  · rw [h20, reidemeisterThreeWindingNum_apply_eq_lam D lam c h hneF1]
  · rw [h21, reidemeisterThreeWindingNum_apply_eq_lam D lam c h hneF2]
  · rw [h22, reidemeisterThreeWindingNum_apply_eq_lam D lam c h hneF3]
  · rw [h23, hT_eq, reidemeisterThreeWindingNum_apply_triangle]

/-- The induced winding numbering `reidemeisterThreeWindingNum` on `D.reidemeisterThree c` is a
valid `OrientedPDCode.IsAlexanderNumbering` whenever `lam` is an Alexander numbering on `D`. -/
theorem isAlexanderNumbering_reidemeisterThreeWindingNum
    (h : D.toPDCode.HasReidemeisterThreeTriangleArcs c) (hlam : D.IsAlexanderNumbering lam) :
    (D.reidemeisterThree c).IsAlexanderNumbering (reidemeisterThreeWindingNum D lam c h) := by
  have hlam' := (OrientedPDCode.isAlexanderNumbering_iff D lam).mp hlam
  rw [OrientedPDCode.isAlexanderNumbering_iff]
  intro x
  obtain ⟨z, rfl⟩ := (D.reidemeisterThree c).halfEdge.surjective x
  obtain ⟨⟨i, s⟩, rfl⟩ := (PDCode.crossingSlotEquiv n).surjective z
  rw [← PDCode.crossing_apply]
  have hstep' (j : Fin n) (t : Fin 4) :
      (D.reidemeisterThree c).toPDCode.face
          ((D.reidemeisterThree c).edgePair.val ((D.reidemeisterThree c).crossing j t)) =
        (D.reidemeisterThree c).toPDCode.face ((D.reidemeisterThree c).crossing j (t - 1)) := by
    have hfp : (D.reidemeisterThree c).toPDCode.facePerm
          ((D.reidemeisterThree c).crossing j (t - 1)) =
        (D.reidemeisterThree c).edgePair.val
          ((D.reidemeisterThree c).crossing j ((t - 1) + 1)) := by
      rw [PDCode.facePerm_apply, PDCode.crossing_apply, PDCode.crossingRotation_crossing]
    rw [show (t - 1) + 1 = t by abel] at hfp
    rw [← hfp, PDCode.face_facePerm]
  rw [hstep', reidemeisterThree_crossing_apply, reidemeisterThree_crossing_apply]
  by_cases hi : i ∈ Set.range c
  · rcases hi with ⟨k, rfl⟩
    have hnf := r3_new_face_values D lam c h; dsimp only at hnf
    have hex := r3_exterior_windingNums D lam c h hlam; dsimp only at hex
    have hori := r3_triangle_orientations D c h; dsimp only at hori
    let o₀ := D.orientation (D.crossing (c 0) 0)
    let o₁ := D.orientation (D.crossing (c 0) 1)
    let o₂ := D.orientation (D.crossing (c 1) 1)
    have hori_val (k' : Fin 3) (s' : Fin 4) :
        (D.reidemeisterThree c).orientation (D.crossing (c k') s') =
          match k', s' with
          | 0, 0 => !o₁ | 0, 1 => o₂ | 0, 2 => o₁  | 0, 3 => !o₂
          | 1, 0 => o₀  | 1, 1 => o₂ | 1, 2 => !o₀ | 1, 3 => !o₂
          | 2, 0 => o₀  | 2, 1 => o₁ | 2, 2 => !o₀ | 2, 3 => !o₁ := by
      rcases (show k' = 0 ∨ k' = 1 ∨ k' = 2 by omega) with rfl | rfl | rfl <;>
        rcases (show s' = 0 ∨ s' = 1 ∨ s' = 2 ∨ s' = 3 by omega) with rfl | rfl | rfl | rfl <;>
        rw [D.orientation_reidemeisterThree_crossing, PDCode.reidemeisterThreeSlots_symm_apply] <;>
        first | rfl | exact hori.1 | exact hori.2.1 | exact hori.2.2.1 | exact hori.2.2.2.1 |
          exact hori.2.2.2.2.1 | exact hori.2.2.2.2.2.1 | exact hori.2.2.2.2.2.2.1 |
          exact hori.2.2.2.2.2.2.2.1 | exact hori.2.2.2.2.2.2.2.2
    rw [hori_val k s]
    have hsub : (0 : Fin 4) - 1 = 3 ∧ (1 : Fin 4) - 1 = 0 ∧
        (2 : Fin 4) - 1 = 1 ∧ (3 : Fin 4) - 1 = 2 := by decide
    have hnot (b : Bool) : (if (!b) = true then (1 : ℤ) else -1) = -(if b = true then 1 else -1) :=
      by cases b <;> rfl
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;>
      rcases (show s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 by omega) with rfl | rfl | rfl | rfl <;>
      simp only [hsub.1, hsub.2.1, hsub.2.2.1, hsub.2.2.2,
        hnf.1.1, hnf.1.2.1, hnf.1.2.2.1, hnf.1.2.2.2,
        hnf.2.1.1, hnf.2.1.2.1, hnf.2.1.2.2.1, hnf.2.1.2.2.2,
        hnf.2.2.1, hnf.2.2.2.1, hnf.2.2.2.2.1, hnf.2.2.2.2.2,
        hex.1, hex.2.1, hex.2.2.1, hex.2.2.2.1, hex.2.2.2.2.1, hex.2.2.2.2.2, hnot] <;>
      ring
  · have hne_all (t : Fin 4) :
        D.toPDCode.face (D.crossing i t) ≠ D.toPDCode.face (D.crossing (c 0) 1) :=
      triangleFace_ne_of_ne_slots D c h
        (Or.inl fun h0 => hi ⟨0, h0.symm⟩)
        (Or.inl fun h1 => hi ⟨1, h1.symm⟩)
        (Or.inl fun h2 => hi ⟨2, h2.symm⟩)
    rw [← D.reidemeisterThreeFaceEquiv_face_of_notMem c h hi s,
      ← D.reidemeisterThreeFaceEquiv_face_of_notMem c h hi (s - 1),
      reidemeisterThreeWindingNum_apply_eq_lam D lam c h (hne_all s),
      reidemeisterThreeWindingNum_apply_eq_lam D lam c h (hne_all (s - 1)),
      D.orientation_reidemeisterThree_crossing_of_notMem c hi s]
    have hfp : D.toPDCode.face (D.crossing i (s - 1)) =
        D.toPDCode.face (D.edgePair.val (D.crossing i s)) := by
      have h1 : D.toPDCode.facePerm (D.crossing i (s - 1)) =
          D.edgePair.val (D.crossing i ((s - 1) + 1)) := by
        rw [PDCode.facePerm_apply, PDCode.crossing_apply, PDCode.crossingRotation_crossing]
      rw [show (s - 1) + 1 = s by abel] at h1
      rw [← h1, PDCode.face_facePerm]
    rw [hfp]; exact hlam' (D.crossing i s)

private theorem crossingAlexIndex_reidemeisterThree_of_notMem
    (h : D.toPDCode.HasReidemeisterThreeTriangleArcs c) {i : Fin n} (hi : i ∉ Set.range c) :
    crossingAlexIndex (D.reidemeisterThree c) (reidemeisterThreeWindingNum D lam c h) i =
      crossingAlexIndex D lam i := by
  have hne_all (t : Fin 4) :
      D.toPDCode.face (D.crossing i t) ≠ D.toPDCode.face (D.crossing (c 0) 1) :=
    triangleFace_ne_of_ne_slots D c h
      (Or.inl fun h0 => hi ⟨0, h0.symm⟩)
      (Or.inl fun h1 => hi ⟨1, h1.symm⟩)
      (Or.inl fun h2 => hi ⟨2, h2.symm⟩)
  have hslot : (D.reidemeisterThree c).leftInSlot i = D.leftInSlot i := by
    rw [OrientedPDCode.leftInSlot_def, OrientedPDCode.leftInSlot_def,
      reidemeisterThree_crossing_apply, reidemeisterThree_crossing_apply,
      D.orientation_reidemeisterThree_crossing_of_notMem c hi 0,
      D.orientation_reidemeisterThree_crossing_of_notMem c hi 1]
  rw [crossingAlexIndex_def, crossingAlexIndex_def, hslot, reidemeisterThree_crossing_apply,
    ← D.reidemeisterThreeFaceEquiv_face_of_notMem c h hi _,
    reidemeisterThreeWindingNum_apply_eq_lam D lam c h (hne_all _)]

private theorem crossingAlexIndex_reidemeisterThree_triangle
    (h : D.toPDCode.HasReidemeisterThreeTriangleArcs c) (hlam : D.IsAlexanderNumbering lam) :
    let D' := D.reidemeisterThree c
    let lam' := reidemeisterThreeWindingNum D lam c h
    let a₀ : ℤ := if D.orientation (D.crossing (c 0) 0) then 1 else -1
    let a₁ : ℤ := if D.orientation (D.crossing (c 0) 1) then 1 else -1
    let a₂ : ℤ := if D.orientation (D.crossing (c 1) 1) then -1 else 1
    let s := lam (D.toPDCode.face (D.crossing (c 0) 1))
    2 * crossingAlexIndex D lam (c 0) = 2 * s - a₀ - a₁ ∧
    2 * crossingAlexIndex D lam (c 1) = 2 * s - a₀ - a₂ ∧
    2 * crossingAlexIndex D lam (c 2) = 2 * s - a₁ - a₂ ∧
    crossingAlexIndex D' lam' (c 0) = crossingAlexIndex D lam (c 2) - a₀ ∧
    crossingAlexIndex D' lam' (c 1) = crossingAlexIndex D lam (c 1) - a₁ ∧
    crossingAlexIndex D' lam' (c 2) = crossingAlexIndex D lam (c 0) - a₂ := by
  intro D' lam' a₀ a₁ a₂ s
  have hlam' := isAlexanderNumbering_reidemeisterThreeWindingNum D lam c h hlam
  have htf := D.toPDCode.reidemeisterThree_triangle_faces c h
  dsimp only at htf
  have hex := r3_exterior_windingNums D lam c h hlam
  dsimp only at hex
  have hnf := r3_new_face_values D lam c h
  dsimp only at hnf
  have h4_0 := four_mul_crossingAlexIndex_eq_sum_corners hlam (c 0)
  have h4_1 := four_mul_crossingAlexIndex_eq_sum_corners hlam (c 1)
  have h4_2 := four_mul_crossingAlexIndex_eq_sum_corners hlam (c 2)
  have h4'_0 := four_mul_crossingAlexIndex_eq_sum_corners hlam' (c 0)
  have h4'_1 := four_mul_crossingAlexIndex_eq_sum_corners hlam' (c 1)
  have h4'_2 := four_mul_crossingAlexIndex_eq_sum_corners hlam' (c 2)
  rw [Fin.sum_univ_four] at h4_0 h4_1 h4_2 h4'_0 h4'_1 h4'_2
  rw [reidemeisterThree_crossing_apply, reidemeisterThree_crossing_apply,
    reidemeisterThree_crossing_apply, reidemeisterThree_crossing_apply] at h4'_0 h4'_1 h4'_2
  rw [htf.1.1] at h4_0
  rw [htf.1.2.1, htf.1.2.2.1] at h4_1
  rw [htf.1.2.2.2.1, htf.1.2.2.2.2] at h4_2
  rw [hnf.1.1, hnf.1.2.1, hnf.1.2.2.1, hnf.1.2.2.2] at h4'_0
  rw [hnf.2.1.1, hnf.2.1.2.1, hnf.2.1.2.2.1, hnf.2.1.2.2.2] at h4'_1
  rw [hnf.2.2.1, hnf.2.2.2.1, hnf.2.2.2.2.1, hnf.2.2.2.2.2] at h4'_2
  rw [hex.1, hex.2.2.2.2.1, hex.2.2.2.2.2] at h4_0
  rw [hex.2.2.1, hex.2.2.2.1, hex.2.2.2.2.1] at h4_1
  rw [hex.1, hex.2.1, hex.2.2.1] at h4_2
  rw [hex.2.2.2.1, hex.2.2.2.2.1, hex.2.2.2.2.2] at h4'_0
  rw [hex.1, hex.2.1, hex.2.2.2.2.2] at h4'_1
  rw [hex.2.1, hex.2.2.1, hex.2.2.2.1] at h4'_2
  have ha₂ : (if D.orientation (D.crossing (c 1) 1) then (1 : ℤ) else -1) = -a₂ := by
    dsimp [a₂]; split_ifs <;> ring
  rw [ha₂] at h4_1 h4_2 h4'_0 h4'_1 h4'_2
  clear htf hex hnf hlam hlam' ha₂
  dsimp only [D', lam', a₀, a₁, a₂, s] at h4_0 h4_1 h4_2 h4'_0 h4'_1 h4'_2 ⊢
  refine ⟨by linarith [h4_0], by linarith [h4_1], by linarith [h4_2],
    by linarith [h4'_0, h4_2], by linarith [h4'_1, h4_1], by linarith [h4'_2, h4_0]⟩

private theorem sum_sub_triangle {f g : Fin n → ℤ}
    (hout : ∀ i : Fin n, i ∉ Set.range c → f i = g i) :
    (∑ i : Fin n, f i) - (∑ i : Fin n, g i) =
      (f (c 0) + f (c 1) + f (c 2)) - (g (c 0) + g (c 1) + g (c 2)) := by
  rw [← Finset.sum_sub_distrib]
  have hsub : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      i ∉ ({c 0, c 1, c 2} : Finset (Fin n)) → f i - g i = 0 := by
    intro i _ hi
    have hnr : i ∉ Set.range c := by
      rintro ⟨k, rfl⟩
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;> simp at hi
    rw [hout i hnr, sub_self]
  rw [← Finset.sum_subset (Finset.subset_univ _) hsub]
  have h01 : c 0 ≠ c 1 := fun e => absurd (c.injective e) (by decide)
  have h02 : c 0 ≠ c 2 := fun e => absurd (c.injective e) (by decide)
  have h12 : c 1 ≠ c 2 := fun e => absurd (c.injective e) (by decide)
  rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
    Finset.sum_singleton]
  ring

/-- **Invariance of `J⁻` under Reidemeister III triple-point perestroikas** (`ΔJ⁻ = 0`). -/
theorem arnoldJMinus_reidemeisterThree
    (h : D.toPDCode.HasReidemeisterThreeTriangleArcs c) (hlam : D.IsAlexanderNumbering lam) :
    arnoldJMinus (D.reidemeisterThree c) (reidemeisterThreeWindingNum D lam c h) -
      arnoldJMinus D lam = 0 := by
  let D' := D.reidemeisterThree c
  let lam' := reidemeisterThreeWindingNum D lam c h
  let S := D.toPDCode.face (D.crossing (c 0) 1)
  have hface_diff :
      (∑ f' : D'.toPDCode.Face, (lam' f') ^ 2) - (∑ f : D.toPDCode.Face, (lam f) ^ 2) =
        (lam' (D.reidemeisterThreeFaceEquiv c h S)) ^ 2 - (lam S) ^ 2 := by
    rw [← Equiv.sum_comp (D.reidemeisterThreeFaceEquiv c h), ← Finset.sum_sub_distrib,
      Finset.sum_eq_single S]
    · intro f _ hf
      dsimp only [lam', S] at hf ⊢
      rw [reidemeisterThreeWindingNum_apply_eq_lam D lam c h hf, sub_self]
    · intro hS; exact absurd (Finset.mem_univ S) hS
  have hcr_diff :
      (∑ i : Fin n, (crossingAlexIndex D' lam' i) ^ 2) -
        (∑ i : Fin n, (crossingAlexIndex D lam i) ^ 2) =
      ((crossingAlexIndex D' lam' (c 0)) ^ 2 + (crossingAlexIndex D' lam' (c 1)) ^ 2 +
        (crossingAlexIndex D' lam' (c 2)) ^ 2) -
      ((crossingAlexIndex D lam (c 0)) ^ 2 + (crossingAlexIndex D lam (c 1)) ^ 2 +
        (crossingAlexIndex D lam (c 2)) ^ 2) :=
    sum_sub_triangle c (fun i hi => by
      rw [crossingAlexIndex_reidemeisterThree_of_notMem D lam c h hi])
  have hind := crossingAlexIndex_reidemeisterThree_triangle D lam c h hlam
  dsimp only at hind
  have hT := reidemeisterThreeWindingNum_apply_triangle D lam c h
  have halg : ∀ s x₀ x₁ x₂ a₀ a₁ a₂ : ℤ,
      2 * x₀ = 2 * s - a₀ - a₁ → 2 * x₁ = 2 * s - a₀ - a₂ → 2 * x₂ = 2 * s - a₁ - a₂ →
      ((x₂ - a₀) ^ 2 + (x₁ - a₁) ^ 2 + (x₀ - a₂) ^ 2) - (x₀ ^ 2 + x₁ ^ 2 + x₂ ^ 2) -
        ((s - a₀ - a₁ - a₂) ^ 2 - s ^ 2) = 0 := by
    intro s x₀ x₁ x₂ a₀ a₁ a₂ hx₀ hx₁ hx₂
    have hstep : ((x₂ - a₀) ^ 2 + (x₁ - a₁) ^ 2 + (x₀ - a₂) ^ 2) - (x₀ ^ 2 + x₁ ^ 2 + x₂ ^ 2) -
        ((s - a₀ - a₁ - a₂) ^ 2 - s ^ 2) =
        -(a₀ * (2 * x₂) + a₁ * (2 * x₁) + a₂ * (2 * x₀)) +
          2 * s * (a₀ + a₁ + a₂) - 2 * (a₀ * a₁ + a₀ * a₂ + a₁ * a₂) := by ring
    rw [hstep, hx₀, hx₁, hx₂]; ring
  rw [arnoldJMinus_def, arnoldJMinus_def]
  have hdiff : (∑ i : Fin n, (crossingAlexIndex D' lam' i) ^ 2) -
      (∑ i : Fin n, (crossingAlexIndex D lam i) ^ 2) -
      ((∑ f' : D'.toPDCode.Face, (lam' f') ^ 2) - (∑ f : D.toPDCode.Face, (lam f) ^ 2)) = 0 := by
    rw [hcr_diff, hface_diff]
    dsimp only [D', lam', S] at hind hT ⊢
    rw [hT, hind.2.2.2.1, hind.2.2.2.2.1, hind.2.2.2.2.2]
    set a₀ : ℤ := if D.orientation (D.crossing (c 0) 0) then 1 else -1
    set a₁ : ℤ := if D.orientation (D.crossing (c 0) 1) then 1 else -1
    set a₂ : ℤ := if D.orientation (D.crossing (c 1) 1) then -1 else 1
    have hT' : lam (D.toPDCode.face (D.crossing (c 0) 1)) - a₀ - a₁ +
        (if D.orientation (D.crossing (c 1) 1) then (1 : ℤ) else -1) =
        lam (D.toPDCode.face (D.crossing (c 0) 1)) - a₀ - a₁ - a₂ := by
      dsimp [a₂]; split_ifs <;> ring
    rw [hT']
    exact halg _ _ _ _ a₀ a₁ a₂ hind.1 hind.2.1 hind.2.2.1
  linarith

/-- **Invariance of `J⁺` under Reidemeister III triple-point perestroikas** (`ΔJ⁺ = 0`). -/
theorem arnoldJPlus_reidemeisterThree
    (h : D.toPDCode.HasReidemeisterThreeTriangleArcs c) (hlam : D.IsAlexanderNumbering lam) :
    arnoldJPlus (D.reidemeisterThree c) (reidemeisterThreeWindingNum D lam c h) -
      arnoldJPlus D lam = 0 := by
  have hjm := arnoldJMinus_reidemeisterThree D lam c h hlam
  rw [arnoldJPlus_def, arnoldJPlus_def]; linarith

/-- The Arnold triple-point sign `±1` of a Reidemeister III perestroika at triangle `c` relative
to a Gauss traversal `e`: equals `ΔSt = St(D') - St(D)` whenever `e` starts outside `c`. -/
def triplePointSign
    (e : Fin (2 * n) ≃ {h : Fin (4 * n) // D.orientation h = true}) : ℤ :=
  let a₀ : ℤ := if D.orientation (D.crossing (c 0) 0) then 1 else -1
  let a₁ : ℤ := if D.orientation (D.crossing (c 0) 1) then 1 else -1
  let a₂ : ℤ := if D.orientation (D.crossing (c 1) 1) then -1 else 1;
  -(a₀ * shumakovichSign D e (c 2) + a₁ * shumakovichSign D e (c 1) +
    a₂ * shumakovichSign D e (c 0))

/-- Definitional unfolding of `triplePointSign`. -/
theorem triplePointSign_def
    (e : Fin (2 * n) ≃ {h : Fin (4 * n) // D.orientation h = true}) :
    triplePointSign D c e =
      -((if D.orientation (D.crossing (c 0) 0) then (1 : ℤ) else -1) *
          shumakovichSign D e (c 2) +
        (if D.orientation (D.crossing (c 0) 1) then (1 : ℤ) else -1) *
          shumakovichSign D e (c 1) +
        (if D.orientation (D.crossing (c 1) 1) then (-1 : ℤ) else 1) *
          shumakovichSign D e (c 0)) := by rfl

/-- Transporting a Gauss traversal `e` across `D.reidemeisterThreeOutgoingEquiv c` yields a valid
Gauss traversal of `D.reidemeisterThree c`. -/
theorem isGaussTraversal_reidemeisterThree
    (e : Fin (2 * n) ≃ {h : Fin (4 * n) // D.orientation h = true})
    (he : IsGaussTraversal D e) :
    IsGaussTraversal (D.reidemeisterThree c) (e.trans (D.reidemeisterThreeOutgoingEquiv c)) := by
  rw [isGaussTraversal_iff] at he ⊢
  intro k
  simp only [Equiv.trans_apply, he k, OrientedPDCode.componentPermOutgoing_reidemeisterThree,
    Equiv.permCongr_apply, Equiv.symm_apply_apply]

private theorem r3_triplePointSign_arith (b0 b1 b2 : Bool) (x0 x1 x2 : ℕ)
    (h01 : x0 ≠ x1) (h02 : x0 ≠ x2) (h12 : x1 ≠ x2) :
    -((if b0 then (1 : ℤ) else -1) *
        (if (!b1) = b2 then (if x2 < x1 then 1 else -1) else (if x1 < x2 then 1 else -1)) +
      (if b1 then (1 : ℤ) else -1) *
        (if b0 = b2 then (if x2 < x0 then 1 else -1) else (if x0 < x2 then 1 else -1)) +
      (if b2 then (-1 : ℤ) else 1) *
        (if b0 = b1 then (if x1 < x0 then 1 else -1) else (if x0 < x1 then 1 else -1))) = 1 ∨
    -((if b0 then (1 : ℤ) else -1) *
        (if (!b1) = b2 then (if x2 < x1 then 1 else -1) else (if x1 < x2 then 1 else -1)) +
      (if b1 then (1 : ℤ) else -1) *
        (if b0 = b2 then (if x2 < x0 then 1 else -1) else (if x0 < x2 then 1 else -1)) +
      (if b2 then (-1 : ℤ) else 1) *
        (if b0 = b1 then (if x1 < x0 then 1 else -1) else (if x0 < x1 then 1 else -1))) = -1 := by
  by_cases h1 : x0 < x1 <;> by_cases h2 : x0 < x2 <;> by_cases h3 : x1 < x2
  all_goals
    have h1' : x1 < x0 ↔ ¬ x0 < x1 := by omega
    have h2' : x2 < x0 ↔ ¬ x0 < x2 := by omega
    have h3' : x2 < x1 ↔ ¬ x1 < x2 := by omega
    cases b0 <;> cases b1 <;> cases b2 <;> simp [h1, h2, h3, h1', h2', h3'] <;> omega

private theorem adj_lt_iff {a b x y : ℕ}
    (hab : b = a + 1 ∨ a = b + 1) (hxy : y = x + 1 ∨ x = y + 1)
    (h1 : a ≠ x) (h2 : a ≠ y) (h3 : b ≠ x) (h4 : b ≠ y) :
    (a < x ↔ b < y) ∧ (x < a ↔ y < b) := by
  rcases hab with rfl | rfl <;> rcases hxy with rfl | rfl <;> constructor <;> omega

private theorem adj_lt_iff_single {a b x : ℕ} (hab : b = a + 1 ∨ a = b + 1)
    (h1 : a ≠ x) (h2 : b ≠ x) :
    (b < x ↔ a < x) ∧ (x < b ↔ x < a) := by
  rcases hab with rfl | rfl <;> constructor <;> omega

private theorem r3_triangle_signs_and_values
    (h : D.toPDCode.HasReidemeisterThreeTriangleArcs c)
    (e : Fin (2 * n) ≃ {h : Fin (4 * n) // D.orientation h = true})
    (he : IsGaussTraversal D e) (hn : 0 < n)
    (hbase : ∀ (j : Fin 3) (s : Fin 4), (e ⟨0, by omega⟩).1 ≠ D.crossing (c j) s) :
    let D' := D.reidemeisterThree c
    let e' := e.trans (D.reidemeisterThreeOutgoingEquiv c)
    (shumakovichSign D' e' (c 0) = shumakovichSign D e (c 2) ∧
     shumakovichSign D' e' (c 1) = shumakovichSign D e (c 1) ∧
     shumakovichSign D' e' (c 2) = shumakovichSign D e (c 0)) ∧
    (triplePointSign D c e = 1 ∨ triplePointSign D c e = -1) := by
  intro D' e'
  obtain ⟨he02, he11, he01⟩ := (PDCode.hasReidemeisterThreeTriangleArcs_iff D.toPDCode c).mp h
  have hori := r3_triangle_orientations D c h
  dsimp only at hori
  have hcp_val (x : {h : Fin (4 * n) // D.orientation h = true}) :
      (D.componentPermOutgoing x).1 = D.crossingTurn (D.edgePair.val x.1) := by
    have h1 : (D.componentPermOutgoing x).1 = D.toPDCode.componentPerm x.1 := by
      rw [OrientedPDCode.componentPermOutgoing_apply]
    rw [h1, PDCode.componentPerm_apply]
  have hct (j : Fin n) (t : Fin 4) : D.crossingTurn (D.crossing j t) = D.crossing j (t + 2) := by
    rw [PDCode.crossing_apply, PDCode.crossingTurn_crossing, PDCode.oppositeCrossingSlot_apply]
  have hstep (x : {h : Fin (4 * n) // D.orientation h = true}) (j : Fin 3) (t : Fin 4)
      (ht : D.orientation (D.crossing (c j) t) = true)
      (hxy : D.componentPermOutgoing x = ⟨D.crossing (c j) t, ht⟩) :
      (e.symm ⟨D.crossing (c j) t, ht⟩ : ℕ) = (e.symm x : ℕ) + 1 := by
    have hrot : finRotate (2 * n) (e.symm x) = e.symm ⟨D.crossing (c j) t, ht⟩ := by
      apply e.injective
      rw [(isGaussTraversal_iff D e).mp he, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hxy]
    rw [← hrot]; apply r3_finRotate_val_eq_add_one; intro h0
    have heq : (⟨D.crossing (c j) t, ht⟩ : {h : Fin (4 * n) // D.orientation h = true}) =
        e ⟨0, by omega⟩ := by
      rw [← Equiv.apply_symm_apply e ⟨D.crossing (c j) t, ht⟩, ← hrot]
      exact congrArg e (Fin.ext h0)
    exact hbase j t (congrArg Subtype.val heq).symm
  have he'_symm (i : Fin 3) (s : Fin 4) (hi : D'.orientation (D'.crossing (c i) s) = true)
      (i' : Fin 3) (s' : Fin 4) (hslot : PDCode.reidemeisterThreeSlots (i', s') = (i, s))
      (hi' : D.orientation (D.crossing (c i') s') = true) :
      (e'.symm ⟨D'.crossing (c i) s, hi⟩ : ℕ) = (e.symm ⟨D.crossing (c i') s', hi'⟩ : ℕ) := by
    have hψ : D.reidemeisterThreeOutgoingEquiv c ⟨D.crossing (c i') s', hi'⟩ =
        ⟨D'.crossing (c i) s, hi⟩ := by
      apply Subtype.ext
      rw [OrientedPDCode.reidemeisterThreeOutgoingEquiv_apply]
      change D.toPDCode.reidemeisterThreePerm c (D.crossing (c i') s') = D'.crossing (c i) s
      rw [reidemeisterThree_crossing_apply,
        D.toPDCode.reidemeisterThreePerm_apply_crossing c i' s', hslot]
    rw [← hψ]; simp [e']
  have hne_idx : ∀ x y : {h : Fin (4 * n) // D.orientation h = true},
      x.1 ≠ y.1 → (e.symm x : ℕ) ≠ (e.symm y : ℕ) := fun x y hxy h =>
    hxy (congrArg Subtype.val (e.symm.injective (Fin.ext h)))
  have hcr_diff {i₁ i₂ : Fin 3} (hi : i₁ ≠ i₂) (s₁ s₂ : Fin 4) :
      D.crossing (c i₁) s₁ ≠ D.crossing (c i₂) s₂ := fun heq =>
    hi (c.injective (r3_crossing_inj D heq).1)
  have hcr_slot (i : Fin 3) {s₁ s₂ : Fin 4} (hs : s₁ ≠ s₂) :
      D.crossing (c i) s₁ ≠ D.crossing (c i) s₂ := fun heq =>
    hs (r3_crossing_inj D heq).2
  have hss (E : OrientedPDCode n)
      (f : Fin (2 * n) ≃ {h : Fin (4 * n) // E.orientation h = true})
      (j : Fin n) (s2 s1 : Fin 4)
      (hs2 : E.leftInSlot j + 2 = s2) (hs1 : E.leftInSlot j + 1 = s1)
      (h2 : E.orientation (E.crossing j s2) = true)
      (h1 : E.orientation (E.crossing j s1) = true) :
      shumakovichSign E f j =
        if (f.symm ⟨E.crossing j s2, h2⟩ : ℕ) <
            (f.symm ⟨E.crossing j s1, h1⟩ : ℕ) then 1 else -1 := by
    rw [shumakovichSign_def]
    have heq2 : (⟨E.crossing j (E.leftInSlot j + 2),
        E.orientation_leftInSlot_add_two j⟩ :
        {h : Fin (4 * n) // E.orientation h = true}) = ⟨E.crossing j s2, h2⟩ :=
      Subtype.ext (congrArg (E.crossing j) hs2)
    have heq1 : (⟨E.crossing j (E.leftInSlot j + 1),
        E.orientation_leftInSlot_add_one j⟩ :
        {h : Fin (4 * n) // E.orientation h = true}) = ⟨E.crossing j s1, h1⟩ :=
      Subtype.ext (congrArg (E.crossing j) hs1)
    rw [heq2, heq1]
  have hstrand0 : ∃ (u₀ v₀ : Fin (4 * n)) (hu₀ : D.orientation u₀ = true)
      (hv₀ : D.orientation v₀ = true),
      ((e.symm ⟨v₀, hv₀⟩ : ℕ) = (e.symm ⟨u₀, hu₀⟩ : ℕ) + 1 ∨
       (e.symm ⟨u₀, hu₀⟩ : ℕ) = (e.symm ⟨v₀, hv₀⟩ : ℕ) + 1) ∧
      u₀ = D.crossing (c 0) (if D.orientation (D.crossing (c 0) 0) then 0 else 2) ∧
      v₀ = D.crossing (c 1) (if D.orientation (D.crossing (c 0) 0) then 0 else 2) := by
    cases hb0 : D.orientation (D.crossing (c 0) 0)
    · have h02 : D.orientation (D.crossing (c 0) 2) = true := by rw [hori.1, hb0]; rfl
      have h12 : D.orientation (D.crossing (c 1) 2) = true := by rw [hori.2.2.2.1, hb0]; rfl
      refine ⟨D.crossing (c 0) 2, D.crossing (c 1) 2, h02, h12, Or.inl ?_, rfl, rfl⟩
      exact hstep ⟨D.crossing (c 0) 2, h02⟩ 1 2 h12
        (Subtype.ext (by rw [hcp_val, he02, hct]; rfl))
    · have h00 : D.orientation (D.crossing (c 0) 0) = true := hb0
      have h10 : D.orientation (D.crossing (c 1) 0) = true := by rw [hori.2.2.1, hb0]
      refine ⟨D.crossing (c 0) 0, D.crossing (c 1) 0, h00, h10, Or.inr ?_, rfl, rfl⟩
      have he10 : D.edgePair.val (D.crossing (c 1) 0) = D.crossing (c 0) 2 := by
        rw [← he02, D.edgePair.prop.apply_apply]
      exact hstep ⟨D.crossing (c 1) 0, h10⟩ 0 0 h00
        (Subtype.ext (by rw [hcp_val, he10, hct]; rfl))
  have hstrand1 : ∃ (u₁ v₁ : Fin (4 * n)) (hu₁ : D.orientation u₁ = true)
      (hv₁ : D.orientation v₁ = true),
      ((e.symm ⟨v₁, hv₁⟩ : ℕ) = (e.symm ⟨u₁, hu₁⟩ : ℕ) + 1 ∨
       (e.symm ⟨u₁, hu₁⟩ : ℕ) = (e.symm ⟨v₁, hv₁⟩ : ℕ) + 1) ∧
      u₁ = D.crossing (c 0) (if D.orientation (D.crossing (c 0) 1) then 1 else 3) ∧
      v₁ = D.crossing (c 2) (if D.orientation (D.crossing (c 0) 1) then 2 else 0) := by
    cases hb1 : D.orientation (D.crossing (c 0) 1)
    · have h03 : D.orientation (D.crossing (c 0) 3) = true := by rw [hori.2.1, hb1]; rfl
      have h20 : D.orientation (D.crossing (c 2) 0) = true := by rw [hori.2.2.2.2.2.1, hb1]; rfl
      refine ⟨D.crossing (c 0) 3, D.crossing (c 2) 0, h03, h20, Or.inr ?_, rfl, rfl⟩
      have he20 : D.edgePair.val (D.crossing (c 2) 0) = D.crossing (c 0) 1 := by
        rw [← he01, D.edgePair.prop.apply_apply]
      exact hstep ⟨D.crossing (c 2) 0, h20⟩ 0 3 h03
        (Subtype.ext (by rw [hcp_val, he20, hct]; rfl))
    · have h01 : D.orientation (D.crossing (c 0) 1) = true := hb1
      have h22 : D.orientation (D.crossing (c 2) 2) = true := by rw [hori.2.2.2.2.2.2.2.1, hb1]
      refine ⟨D.crossing (c 0) 1, D.crossing (c 2) 2, h01, h22, Or.inl ?_, rfl, rfl⟩
      exact hstep ⟨D.crossing (c 0) 1, h01⟩ 2 2 h22
        (Subtype.ext (by rw [hcp_val, he01, hct]; rfl))
  have hstrand2 : ∃ (u₂ v₂ : Fin (4 * n)) (hu₂ : D.orientation u₂ = true)
      (hv₂ : D.orientation v₂ = true),
      ((e.symm ⟨v₂, hv₂⟩ : ℕ) = (e.symm ⟨u₂, hu₂⟩ : ℕ) + 1 ∨
       (e.symm ⟨u₂, hu₂⟩ : ℕ) = (e.symm ⟨v₂, hv₂⟩ : ℕ) + 1) ∧
      u₂ = D.crossing (c 1) (if D.orientation (D.crossing (c 1) 1) then 1 else 3) ∧
      v₂ = D.crossing (c 2) (if D.orientation (D.crossing (c 1) 1) then 1 else 3) := by
    cases hb2 : D.orientation (D.crossing (c 1) 1)
    · have h13 : D.orientation (D.crossing (c 1) 3) = true := by rw [hori.2.2.2.2.1, hb2]; rfl
      have h23 : D.orientation (D.crossing (c 2) 3) = true := by rw [hori.2.2.2.2.2.2.2.2, hb2]; rfl
      refine ⟨D.crossing (c 1) 3, D.crossing (c 2) 3, h13, h23, Or.inr ?_, rfl, rfl⟩
      have he23 : D.edgePair.val (D.crossing (c 2) 3) = D.crossing (c 1) 1 := by
        rw [← he11, D.edgePair.prop.apply_apply]
      exact hstep ⟨D.crossing (c 2) 3, h23⟩ 1 3 h13
        (Subtype.ext (by rw [hcp_val, he23, hct]; rfl))
    · have h11 : D.orientation (D.crossing (c 1) 1) = true := hb2
      have h21 : D.orientation (D.crossing (c 2) 1) = true := by rw [hori.2.2.2.2.2.2.1, hb2]
      refine ⟨D.crossing (c 1) 1, D.crossing (c 2) 1, h11, h21, Or.inl ?_, rfl, rfl⟩
      exact hstep ⟨D.crossing (c 1) 1, h11⟩ 2 1 h21
        (Subtype.ext (by rw [hcp_val, he11, hct]; rfl))
  obtain ⟨u₀, v₀, hu₀, hv₀, hadj0, hu0_eq, hv0_eq⟩ := hstrand0
  obtain ⟨u₁, v₁, hu₁, hv₁, hadj1, hu1_eq, hv1_eq⟩ := hstrand1
  obtain ⟨u₂, v₂, hu₂, hv₂, hadj2, hu2_eq, hv2_eq⟩ := hstrand2
  let t0a : ℕ := e.symm ⟨u₀, hu₀⟩; let t0b : ℕ := e.symm ⟨v₀, hv₀⟩
  let t1a : ℕ := e.symm ⟨u₁, hu₁⟩; let t1b : ℕ := e.symm ⟨v₁, hv₁⟩
  let t2a : ℕ := e.symm ⟨u₂, hu₂⟩; let t2b : ℕ := e.symm ⟨v₂, hv₂⟩
  have hne01_aa : t0a ≠ t1a :=
    hne_idx _ _ (hu0_eq ▸ hu1_eq ▸ hcr_slot 0 (by split_ifs <;> decide))
  have hne01_ab : t0a ≠ t1b := hne_idx _ _ (hu0_eq ▸ hv1_eq ▸ hcr_diff (by decide) _ _)
  have hne01_ba : t0b ≠ t1a := hne_idx _ _ (hv0_eq ▸ hu1_eq ▸ hcr_diff (by decide) _ _)
  have hne01_bb : t0b ≠ t1b := hne_idx _ _ (hv0_eq ▸ hv1_eq ▸ hcr_diff (by decide) _ _)
  have hne02_aa : t0a ≠ t2a := hne_idx _ _ (hu0_eq ▸ hu2_eq ▸ hcr_diff (by decide) _ _)
  have hne02_ab : t0a ≠ t2b := hne_idx _ _ (hu0_eq ▸ hv2_eq ▸ hcr_diff (by decide) _ _)
  have hne02_ba : t0b ≠ t2a :=
    hne_idx _ _ (hv0_eq ▸ hu2_eq ▸ hcr_slot 1 (by split_ifs <;> decide))
  have hne02_bb : t0b ≠ t2b := hne_idx _ _ (hv0_eq ▸ hv2_eq ▸ hcr_diff (by decide) _ _)
  have hne12_aa : t1a ≠ t2a := hne_idx _ _ (hu1_eq ▸ hu2_eq ▸ hcr_diff (by decide) _ _)
  have hne12_ab : t1a ≠ t2b := hne_idx _ _ (hu1_eq ▸ hv2_eq ▸ hcr_diff (by decide) _ _)
  have hne12_ba : t1b ≠ t2a := hne_idx _ _ (hv1_eq ▸ hu2_eq ▸ hcr_diff (by decide) _ _)
  have hne12_bb : t1b ≠ t2b :=
    hne_idx _ _ (hv1_eq ▸ hv2_eq ▸ hcr_slot 2 (by split_ifs <;> decide))
  have hord01 : (t0a < t1a ↔ t0b < t1b) ∧ (t1a < t0a ↔ t1b < t0b) :=
    adj_lt_iff hadj0 hadj1 hne01_aa hne01_ab hne01_ba hne01_bb
  have hord02 : (t0b < t2a ↔ t0a < t2b) ∧ (t2a < t0b ↔ t2b < t0a) :=
    adj_lt_iff hadj0.symm hadj2 hne02_ba hne02_bb hne02_aa hne02_ab
  have hord12 : (t1b < t2b ↔ t1a < t2a) ∧ (t2b < t1b ↔ t2a < t1a) :=
    adj_lt_iff hadj1.symm hadj2.symm hne12_bb hne12_ba hne12_ab hne12_aa
  have hslot_D (j : Fin 3) : D.leftInSlot (c j) =
      match D.orientation (D.crossing (c j) 0), D.orientation (D.crossing (c j) 1) with
      | false, true => 0 | false, false => 1 | true, false => 2 | true, true => 3 := by
    rw [OrientedPDCode.leftInSlot_def]; rfl
  have hslot_D' (j : Fin 3) : D'.leftInSlot (c j) =
      match D'.orientation (D.crossing (c j) 0), D'.orientation (D.crossing (c j) 1) with
      | false, true => 0 | false, false => 1 | true, false => 2 | true, true => 3 := by
    rw [OrientedPDCode.leftInSlot_def, reidemeisterThree_crossing_apply,
      reidemeisterThree_crossing_apply]; rfl
  have hD'_o00 : D'.orientation (D.crossing (c 0) 0) = !D.orientation (D.crossing (c 0) 1) := by
    rw [D.orientation_reidemeisterThree_crossing c 0 0, PDCode.reidemeisterThreeSlots_symm_apply]
    exact hori.2.1
  have hD'_o01 : D'.orientation (D.crossing (c 0) 1) = D.orientation (D.crossing (c 1) 1) := by
    rw [D.orientation_reidemeisterThree_crossing c 0 1, PDCode.reidemeisterThreeSlots_symm_apply]
    rfl
  have hD'_o10 : D'.orientation (D.crossing (c 1) 0) = D.orientation (D.crossing (c 0) 0) := by
    rw [D.orientation_reidemeisterThree_crossing c 1 0, PDCode.reidemeisterThreeSlots_symm_apply]
    rfl
  have hD'_o11 : D'.orientation (D.crossing (c 1) 1) = D.orientation (D.crossing (c 1) 1) := by
    rw [D.orientation_reidemeisterThree_crossing c 1 1, PDCode.reidemeisterThreeSlots_symm_apply]
    exact hori.2.2.2.2.2.2.1
  have hD'_o20 : D'.orientation (D.crossing (c 2) 0) = D.orientation (D.crossing (c 0) 0) := by
    rw [D.orientation_reidemeisterThree_crossing c 2 0, PDCode.reidemeisterThreeSlots_symm_apply]
    exact hori.2.2.1
  have hD'_o21 : D'.orientation (D.crossing (c 2) 1) = D.orientation (D.crossing (c 0) 1) := by
    rw [D.orientation_reidemeisterThree_crossing c 2 1, PDCode.reidemeisterThreeSlots_symm_apply]
    exact hori.2.2.2.2.2.2.2.1
  have ht0a {x : Fin (4 * n)} {hx : D.orientation x = true} (hxy : u₀ = x) :
      (e.symm ⟨x, hx⟩ : ℕ) = t0a := congrArg (fun z => (e.symm z : ℕ)) (Subtype.ext hxy.symm)
  have ht0b {x : Fin (4 * n)} {hx : D.orientation x = true} (hxy : v₀ = x) :
      (e.symm ⟨x, hx⟩ : ℕ) = t0b := congrArg (fun z => (e.symm z : ℕ)) (Subtype.ext hxy.symm)
  have ht1a {x : Fin (4 * n)} {hx : D.orientation x = true} (hxy : u₁ = x) :
      (e.symm ⟨x, hx⟩ : ℕ) = t1a := congrArg (fun z => (e.symm z : ℕ)) (Subtype.ext hxy.symm)
  have ht1b {x : Fin (4 * n)} {hx : D.orientation x = true} (hxy : v₁ = x) :
      (e.symm ⟨x, hx⟩ : ℕ) = t1b := congrArg (fun z => (e.symm z : ℕ)) (Subtype.ext hxy.symm)
  have ht2a {x : Fin (4 * n)} {hx : D.orientation x = true} (hxy : u₂ = x) :
      (e.symm ⟨x, hx⟩ : ℕ) = t2a := congrArg (fun z => (e.symm z : ℕ)) (Subtype.ext hxy.symm)
  have ht2b {x : Fin (4 * n)} {hx : D.orientation x = true} (hxy : v₂ = x) :
      (e.symm ⟨x, hx⟩ : ℕ) = t2b := congrArg (fun z => (e.symm z : ℕ)) (Subtype.ext hxy.symm)
  have hsgn_c0 :
      (shumakovichSign D e (c 0) =
        if D.orientation (D.crossing (c 0) 0) = D.orientation (D.crossing (c 0) 1) then
          (if t1a < t0a then 1 else -1) else (if t0a < t1a then 1 else -1)) ∧
      shumakovichSign D' e' (c 2) = shumakovichSign D e (c 0) := by
    have hD0 := hslot_D 0; have hD'2 := hslot_D' 2
    rw [hD'_o20, hD'_o21] at hD'2
    cases hb0 : D.orientation (D.crossing (c 0) 0) <;>
      cases hb1 : D.orientation (D.crossing (c 0) 1) <;>
      simp only [hb0, hb1, ↓reduceIte, Bool.false_eq_true]
        at hD0 hD'2 hu0_eq hv0_eq hu1_eq hv1_eq ⊢
    · have h03 : D.orientation (D.crossing (c 0) 3) = true := by rw [hori.2.1, hb1]; rfl
      have h02 : D.orientation (D.crossing (c 0) 2) = true := by rw [hori.1, hb0]; rfl
      have h23' : D'.orientation (D'.crossing (c 2) 3) = true := by
        rw [reidemeisterThree_crossing_apply, D.orientation_reidemeisterThree_crossing c 2 3,
          PDCode.reidemeisterThreeSlots_symm_apply]
        change D.orientation (D.crossing (c 2) 0) = true; rw [hori.2.2.2.2.2.1, hb1]; rfl
      have h22' : D'.orientation (D'.crossing (c 2) 2) = true := by
        rw [reidemeisterThree_crossing_apply, D.orientation_reidemeisterThree_crossing c 2 2,
          PDCode.reidemeisterThreeSlots_symm_apply]
        change D.orientation (D.crossing (c 1) 2) = true; rw [hori.2.2.2.1, hb0]; rfl
      have h1 := hss D e (c 0) 3 2 (by rw [hD0]; rfl) (by rw [hD0]; rfl) h03 h02
      have h2 := hss D' e' (c 2) 3 2 (by rw [hD'2]; rfl) (by rw [hD'2]; rfl) h23' h22'
      rw [h1, ht1a hu1_eq, ht0a hu0_eq]
      refine ⟨rfl, ?_⟩
      rw [h2, he'_symm 2 3 h23' 2 0 (by rw [PDCode.reidemeisterThreeSlots_apply]; rfl)
          (by rw [hori.2.2.2.2.2.1, hb1]; rfl),
        he'_symm 2 2 h22' 1 2 (by rw [PDCode.reidemeisterThreeSlots_apply]; rfl)
          (by rw [hori.2.2.2.1, hb0]; rfl),
        ht1b hv1_eq, ht0b hv0_eq]
      exact if_congr hord01.2.symm rfl rfl
    · have h02 : D.orientation (D.crossing (c 0) 2) = true := by rw [hori.1, hb0]; rfl
      have h01 : D.orientation (D.crossing (c 0) 1) = true := hb1
      have h22' : D'.orientation (D'.crossing (c 2) 2) = true := by
        rw [reidemeisterThree_crossing_apply, D.orientation_reidemeisterThree_crossing c 2 2,
          PDCode.reidemeisterThreeSlots_symm_apply]
        change D.orientation (D.crossing (c 1) 2) = true; rw [hori.2.2.2.1, hb0]; rfl
      have h21' : D'.orientation (D'.crossing (c 2) 1) = true := by
        rw [reidemeisterThree_crossing_apply, hD'_o21, hb1]
      have h1 := hss D e (c 0) 2 1 (by rw [hD0]; rfl) (by rw [hD0]; rfl) h02 h01
      have h2 := hss D' e' (c 2) 2 1 (by rw [hD'2]; rfl) (by rw [hD'2]; rfl) h22' h21'
      rw [h1, ht0a hu0_eq, ht1a hu1_eq]
      refine ⟨rfl, ?_⟩
      rw [h2, he'_symm 2 2 h22' 1 2 (by rw [PDCode.reidemeisterThreeSlots_apply]; rfl)
          (by rw [hori.2.2.2.1, hb0]; rfl),
        he'_symm 2 1 h21' 2 2 (by rw [PDCode.reidemeisterThreeSlots_apply]; rfl)
          (by rw [hori.2.2.2.2.2.2.2.1, hb1]),
        ht0b hv0_eq, ht1b hv1_eq]
      exact if_congr hord01.1.symm rfl rfl
    · have h00 : D.orientation (D.crossing (c 0) 0) = true := hb0
      have h03 : D.orientation (D.crossing (c 0) 3) = true := by rw [hori.2.1, hb1]; rfl
      have h20' : D'.orientation (D'.crossing (c 2) 0) = true := by
        rw [reidemeisterThree_crossing_apply, hD'_o20, hb0]
      have h23' : D'.orientation (D'.crossing (c 2) 3) = true := by
        rw [reidemeisterThree_crossing_apply, D.orientation_reidemeisterThree_crossing c 2 3,
          PDCode.reidemeisterThreeSlots_symm_apply]
        change D.orientation (D.crossing (c 2) 0) = true; rw [hori.2.2.2.2.2.1, hb1]; rfl
      have h1 := hss D e (c 0) 0 3 (by rw [hD0]; rfl) (by rw [hD0]; rfl) h00 h03
      have h2 := hss D' e' (c 2) 0 3 (by rw [hD'2]; rfl) (by rw [hD'2]; rfl) h20' h23'
      rw [h1, ht0a hu0_eq, ht1a hu1_eq]
      refine ⟨rfl, ?_⟩
      rw [h2, he'_symm 2 0 h20' 1 0 (by rw [PDCode.reidemeisterThreeSlots_apply]; rfl)
          (by rw [hori.2.2.1, hb0]),
        he'_symm 2 3 h23' 2 0 (by rw [PDCode.reidemeisterThreeSlots_apply]; rfl)
          (by rw [hori.2.2.2.2.2.1, hb1]; rfl),
        ht0b hv0_eq, ht1b hv1_eq]
      exact if_congr hord01.1.symm rfl rfl
    · have h01 : D.orientation (D.crossing (c 0) 1) = true := hb1
      have h00 : D.orientation (D.crossing (c 0) 0) = true := hb0
      have h21' : D'.orientation (D'.crossing (c 2) 1) = true := by
        rw [reidemeisterThree_crossing_apply, hD'_o21, hb1]
      have h20' : D'.orientation (D'.crossing (c 2) 0) = true := by
        rw [reidemeisterThree_crossing_apply, hD'_o20, hb0]
      have h1 := hss D e (c 0) 1 0 (by rw [hD0]; rfl) (by rw [hD0]; rfl) h01 h00
      have h2 := hss D' e' (c 2) 1 0 (by rw [hD'2]; rfl) (by rw [hD'2]; rfl) h21' h20'
      rw [h1, ht1a hu1_eq, ht0a hu0_eq]
      refine ⟨rfl, ?_⟩
      rw [h2, he'_symm 2 1 h21' 2 2 (by rw [PDCode.reidemeisterThreeSlots_apply]; rfl)
          (by rw [hori.2.2.2.2.2.2.2.1, hb1]),
        he'_symm 2 0 h20' 1 0 (by rw [PDCode.reidemeisterThreeSlots_apply]; rfl)
          (by rw [hori.2.2.1, hb0]),
        ht1b hv1_eq, ht0b hv0_eq]
      exact if_congr hord01.2.symm rfl rfl
  have hsgn_c1 :
      (shumakovichSign D e (c 1) =
        if D.orientation (D.crossing (c 0) 0) = D.orientation (D.crossing (c 1) 1) then
          (if t2a < t0b then 1 else -1) else (if t0b < t2a then 1 else -1)) ∧
      shumakovichSign D' e' (c 1) = shumakovichSign D e (c 1) := by
    have hD1 := hslot_D 1; have hD'1 := hslot_D' 1
    rw [hori.2.2.1] at hD1; rw [hD'_o10, hD'_o11] at hD'1
    cases hb0 : D.orientation (D.crossing (c 0) 0) <;>
      cases hb2 : D.orientation (D.crossing (c 1) 1) <;>
      simp only [hb0, hb2, ↓reduceIte, Bool.false_eq_true]
        at hD1 hD'1 hu0_eq hv0_eq hu2_eq hv2_eq ⊢
    · have h13 : D.orientation (D.crossing (c 1) 3) = true := by rw [hori.2.2.2.2.1, hb2]; rfl
      have h12 : D.orientation (D.crossing (c 1) 2) = true := by rw [hori.2.2.2.1, hb0]; rfl
      have h13' : D'.orientation (D'.crossing (c 1) 3) = true := by
        rw [reidemeisterThree_crossing_apply, D.orientation_reidemeisterThree_crossing c 1 3,
          PDCode.reidemeisterThreeSlots_symm_apply]
        change D.orientation (D.crossing (c 2) 3) = true; rw [hori.2.2.2.2.2.2.2.2, hb2]; rfl
      have h12' : D'.orientation (D'.crossing (c 1) 2) = true := by
        rw [reidemeisterThree_crossing_apply, D.orientation_reidemeisterThree_crossing c 1 2,
          PDCode.reidemeisterThreeSlots_symm_apply]
        change D.orientation (D.crossing (c 0) 2) = true; rw [hori.1, hb0]; rfl
      have h1 := hss D e (c 1) 3 2 (by rw [hD1]; rfl) (by rw [hD1]; rfl) h13 h12
      have h2 := hss D' e' (c 1) 3 2 (by rw [hD'1]; rfl) (by rw [hD'1]; rfl) h13' h12'
      rw [h1, ht2a hu2_eq, ht0b hv0_eq]
      refine ⟨rfl, ?_⟩
      rw [h2, he'_symm 1 3 h13' 2 3 (by rw [PDCode.reidemeisterThreeSlots_apply]; rfl)
          (by rw [hori.2.2.2.2.2.2.2.2, hb2]; rfl),
        he'_symm 1 2 h12' 0 2 (by rw [PDCode.reidemeisterThreeSlots_apply]; rfl)
          (by rw [hori.1, hb0]; rfl),
        ht2b hv2_eq, ht0a hu0_eq]
      exact if_congr hord02.2.symm rfl rfl
    · have h12 : D.orientation (D.crossing (c 1) 2) = true := by rw [hori.2.2.2.1, hb0]; rfl
      have h11 : D.orientation (D.crossing (c 1) 1) = true := hb2
      have h12' : D'.orientation (D'.crossing (c 1) 2) = true := by
        rw [reidemeisterThree_crossing_apply, D.orientation_reidemeisterThree_crossing c 1 2,
          PDCode.reidemeisterThreeSlots_symm_apply]
        change D.orientation (D.crossing (c 0) 2) = true; rw [hori.1, hb0]; rfl
      have h11' : D'.orientation (D'.crossing (c 1) 1) = true := by
        rw [reidemeisterThree_crossing_apply, hD'_o11, hb2]
      have h1 := hss D e (c 1) 2 1 (by rw [hD1]; rfl) (by rw [hD1]; rfl) h12 h11
      have h2 := hss D' e' (c 1) 2 1 (by rw [hD'1]; rfl) (by rw [hD'1]; rfl) h12' h11'
      rw [h1, ht0b hv0_eq, ht2a hu2_eq]
      refine ⟨rfl, ?_⟩
      rw [h2, he'_symm 1 2 h12' 0 2 (by rw [PDCode.reidemeisterThreeSlots_apply]; rfl)
          (by rw [hori.1, hb0]; rfl),
        he'_symm 1 1 h11' 2 1 (by rw [PDCode.reidemeisterThreeSlots_apply]; rfl)
          (by rw [hori.2.2.2.2.2.2.1, hb2]),
        ht0a hu0_eq, ht2b hv2_eq]
      exact if_congr hord02.1.symm rfl rfl
    · have h10 : D.orientation (D.crossing (c 1) 0) = true := by rw [hori.2.2.1, hb0]
      have h13 : D.orientation (D.crossing (c 1) 3) = true := by rw [hori.2.2.2.2.1, hb2]; rfl
      have h10' : D'.orientation (D'.crossing (c 1) 0) = true := by
        rw [reidemeisterThree_crossing_apply, hD'_o10, hb0]
      have h13' : D'.orientation (D'.crossing (c 1) 3) = true := by
        rw [reidemeisterThree_crossing_apply, D.orientation_reidemeisterThree_crossing c 1 3,
          PDCode.reidemeisterThreeSlots_symm_apply]
        change D.orientation (D.crossing (c 2) 3) = true; rw [hori.2.2.2.2.2.2.2.2, hb2]; rfl
      have h1 := hss D e (c 1) 0 3 (by rw [hD1]; rfl) (by rw [hD1]; rfl) h10 h13
      have h2 := hss D' e' (c 1) 0 3 (by rw [hD'1]; rfl) (by rw [hD'1]; rfl) h10' h13'
      rw [h1, ht0b hv0_eq, ht2a hu2_eq]
      refine ⟨rfl, ?_⟩
      rw [h2, he'_symm 1 0 h10' 0 0 (by rw [PDCode.reidemeisterThreeSlots_apply]; rfl) hb0,
        he'_symm 1 3 h13' 2 3 (by rw [PDCode.reidemeisterThreeSlots_apply]; rfl)
          (by rw [hori.2.2.2.2.2.2.2.2, hb2]; rfl),
        ht0a hu0_eq, ht2b hv2_eq]
      exact if_congr hord02.1.symm rfl rfl
    · have h11 : D.orientation (D.crossing (c 1) 1) = true := hb2
      have h10 : D.orientation (D.crossing (c 1) 0) = true := by rw [hori.2.2.1, hb0]
      have h11' : D'.orientation (D'.crossing (c 1) 1) = true := by
        rw [reidemeisterThree_crossing_apply, hD'_o11, hb2]
      have h10' : D'.orientation (D'.crossing (c 1) 0) = true := by
        rw [reidemeisterThree_crossing_apply, hD'_o10, hb0]
      have h1 := hss D e (c 1) 1 0 (by rw [hD1]; rfl) (by rw [hD1]; rfl) h11 h10
      have h2 := hss D' e' (c 1) 1 0 (by rw [hD'1]; rfl) (by rw [hD'1]; rfl) h11' h10'
      rw [h1, ht2a hu2_eq, ht0b hv0_eq]
      refine ⟨rfl, ?_⟩
      rw [h2, he'_symm 1 1 h11' 2 1 (by rw [PDCode.reidemeisterThreeSlots_apply]; rfl)
          (by rw [hori.2.2.2.2.2.2.1, hb2]),
        he'_symm 1 0 h10' 0 0 (by rw [PDCode.reidemeisterThreeSlots_apply]; rfl) hb0,
        ht2b hv2_eq, ht0a hu0_eq]
      exact if_congr hord02.2.symm rfl rfl
  have hsgn_c2 :
      (shumakovichSign D e (c 2) =
        if (!D.orientation (D.crossing (c 0) 1)) = D.orientation (D.crossing (c 1) 1) then
          (if t2b < t1b then 1 else -1) else (if t1b < t2b then 1 else -1)) ∧
      shumakovichSign D' e' (c 0) = shumakovichSign D e (c 2) := by
    have hD2 := hslot_D 2; have hD'0 := hslot_D' 0
    rw [hori.2.2.2.2.2.1, hori.2.2.2.2.2.2.1] at hD2; rw [hD'_o00, hD'_o01] at hD'0
    cases hb1 : D.orientation (D.crossing (c 0) 1) <;>
      cases hb2 : D.orientation (D.crossing (c 1) 1) <;>
      simp only [hb1, hb2, ↓reduceIte, Bool.not_true, Bool.not_false,
        Bool.false_eq_true] at hD2 hD'0 hu1_eq hv1_eq hu2_eq hv2_eq ⊢
    · have h20 : D.orientation (D.crossing (c 2) 0) = true := by rw [hori.2.2.2.2.2.1, hb1]; rfl
      have h23 : D.orientation (D.crossing (c 2) 3) = true := by rw [hori.2.2.2.2.2.2.2.2, hb2]; rfl
      have h00' : D'.orientation (D'.crossing (c 0) 0) = true := by
        rw [reidemeisterThree_crossing_apply, hD'_o00, hb1]; rfl
      have h03' : D'.orientation (D'.crossing (c 0) 3) = true := by
        rw [reidemeisterThree_crossing_apply, D.orientation_reidemeisterThree_crossing c 0 3,
          PDCode.reidemeisterThreeSlots_symm_apply]
        change D.orientation (D.crossing (c 1) 3) = true; rw [hori.2.2.2.2.1, hb2]; rfl
      have h1 := hss D e (c 2) 0 3 (by rw [hD2]; rfl) (by rw [hD2]; rfl) h20 h23
      have h2 := hss D' e' (c 0) 0 3 (by rw [hD'0]; rfl) (by rw [hD'0]; rfl) h00' h03'
      rw [h1, ht1b hv1_eq, ht2b hv2_eq]
      refine ⟨rfl, ?_⟩
      rw [h2, he'_symm 0 0 h00' 0 3 (by rw [PDCode.reidemeisterThreeSlots_apply]; rfl)
          (by rw [hori.2.1, hb1]; rfl),
        he'_symm 0 3 h03' 1 3 (by rw [PDCode.reidemeisterThreeSlots_apply]; rfl)
          (by rw [hori.2.2.2.2.1, hb2]; rfl),
        ht1a hu1_eq, ht2a hu2_eq]
      exact if_congr hord12.1.symm rfl rfl
    · have h21 : D.orientation (D.crossing (c 2) 1) = true := by rw [hori.2.2.2.2.2.2.1, hb2]
      have h20 : D.orientation (D.crossing (c 2) 0) = true := by rw [hori.2.2.2.2.2.1, hb1]; rfl
      have h01' : D'.orientation (D'.crossing (c 0) 1) = true := by
        rw [reidemeisterThree_crossing_apply, hD'_o01, hb2]
      have h00' : D'.orientation (D'.crossing (c 0) 0) = true := by
        rw [reidemeisterThree_crossing_apply, hD'_o00, hb1]; rfl
      have h1 := hss D e (c 2) 1 0 (by rw [hD2]; rfl) (by rw [hD2]; rfl) h21 h20
      have h2 := hss D' e' (c 0) 1 0 (by rw [hD'0]; rfl) (by rw [hD'0]; rfl) h01' h00'
      rw [h1, ht2b hv2_eq, ht1b hv1_eq]
      refine ⟨rfl, ?_⟩
      rw [h2, he'_symm 0 1 h01' 1 1 (by rw [PDCode.reidemeisterThreeSlots_apply]; rfl) hb2,
        he'_symm 0 0 h00' 0 3 (by rw [PDCode.reidemeisterThreeSlots_apply]; rfl)
          (by rw [hori.2.1, hb1]; rfl),
        ht2a hu2_eq, ht1a hu1_eq]
      exact if_congr hord12.2.symm rfl rfl
    · have h23 : D.orientation (D.crossing (c 2) 3) = true := by rw [hori.2.2.2.2.2.2.2.2, hb2]; rfl
      have h22 : D.orientation (D.crossing (c 2) 2) = true := by rw [hori.2.2.2.2.2.2.2.1, hb1]
      have h03' : D'.orientation (D'.crossing (c 0) 3) = true := by
        rw [reidemeisterThree_crossing_apply, D.orientation_reidemeisterThree_crossing c 0 3,
          PDCode.reidemeisterThreeSlots_symm_apply]
        change D.orientation (D.crossing (c 1) 3) = true; rw [hori.2.2.2.2.1, hb2]; rfl
      have h02' : D'.orientation (D'.crossing (c 0) 2) = true := by
        rw [reidemeisterThree_crossing_apply, D.orientation_reidemeisterThree_crossing c 0 2,
          PDCode.reidemeisterThreeSlots_symm_apply]
        change D.orientation (D.crossing (c 0) 1) = true; exact hb1
      have h1 := hss D e (c 2) 3 2 (by rw [hD2]; rfl) (by rw [hD2]; rfl) h23 h22
      have h2 := hss D' e' (c 0) 3 2 (by rw [hD'0]; rfl) (by rw [hD'0]; rfl) h03' h02'
      rw [h1, ht2b hv2_eq, ht1b hv1_eq]
      refine ⟨rfl, ?_⟩
      rw [h2, he'_symm 0 3 h03' 1 3 (by rw [PDCode.reidemeisterThreeSlots_apply]; rfl)
          (by rw [hori.2.2.2.2.1, hb2]; rfl),
        he'_symm 0 2 h02' 0 1 (by rw [PDCode.reidemeisterThreeSlots_apply]; rfl) hb1,
        ht2a hu2_eq, ht1a hu1_eq]
      exact if_congr hord12.2.symm rfl rfl
    · have h22 : D.orientation (D.crossing (c 2) 2) = true := by rw [hori.2.2.2.2.2.2.2.1, hb1]
      have h21 : D.orientation (D.crossing (c 2) 1) = true := by rw [hori.2.2.2.2.2.2.1, hb2]
      have h02' : D'.orientation (D'.crossing (c 0) 2) = true := by
        rw [reidemeisterThree_crossing_apply, D.orientation_reidemeisterThree_crossing c 0 2,
          PDCode.reidemeisterThreeSlots_symm_apply]
        change D.orientation (D.crossing (c 0) 1) = true; exact hb1
      have h01' : D'.orientation (D'.crossing (c 0) 1) = true := by
        rw [reidemeisterThree_crossing_apply, hD'_o01, hb2]
      have h1 := hss D e (c 2) 2 1 (by rw [hD2]; rfl) (by rw [hD2]; rfl) h22 h21
      have h2 := hss D' e' (c 0) 2 1 (by rw [hD'0]; rfl) (by rw [hD'0]; rfl) h02' h01'
      rw [h1, ht1b hv1_eq, ht2b hv2_eq]
      refine ⟨rfl, ?_⟩
      rw [h2, he'_symm 0 2 h02' 0 1 (by rw [PDCode.reidemeisterThreeSlots_apply]; rfl) hb1,
        he'_symm 0 1 h01' 1 1 (by rw [PDCode.reidemeisterThreeSlots_apply]; rfl) hb2,
        ht1a hu1_eq, ht2a hu2_eq]
      exact if_congr hord12.1.symm rfl rfl
  refine ⟨⟨hsgn_c2.2, hsgn_c1.2, hsgn_c0.2⟩, ?_⟩
  rw [triplePointSign_def, hsgn_c0.1, hsgn_c1.1, hsgn_c2.1]
  have hord02' : (t0b < t2a ↔ t0a < t2a) ∧ (t2a < t0b ↔ t2a < t0a) :=
    adj_lt_iff_single hadj0 hne02_aa hne02_ba
  have h1 := r3_triplePointSign_arith (D.orientation (D.crossing (c 0) 0))
    (D.orientation (D.crossing (c 0) 1)) (D.orientation (D.crossing (c 1) 1))
    t0a t1a t2a hne01_aa hne02_aa hne12_aa
  have heq_s1 : (if D.orientation (D.crossing (c 0) 0) = D.orientation (D.crossing (c 1) 1) then
        (if t2a < t0b then (1 : ℤ) else -1) else (if t0b < t2a then 1 else -1)) =
      (if D.orientation (D.crossing (c 0) 0) = D.orientation (D.crossing (c 1) 1) then
        (if t2a < t0a then (1 : ℤ) else -1) else (if t0a < t2a then 1 else -1)) :=
    if_congr Iff.rfl (if_congr hord02'.2 rfl rfl) (if_congr hord02'.1 rfl rfl)
  have heq_s2 : (if (!D.orientation (D.crossing (c 0) 1)) = D.orientation (D.crossing (c 1) 1) then
        (if t2b < t1b then (1 : ℤ) else -1) else (if t1b < t2b then 1 else -1)) =
      (if (!D.orientation (D.crossing (c 0) 1)) = D.orientation (D.crossing (c 1) 1) then
        (if t2a < t1a then (1 : ℤ) else -1) else (if t1a < t2a then 1 else -1)) :=
    if_congr Iff.rfl (if_congr hord12.2 rfl rfl) (if_congr hord12.1 rfl rfl)
  rw [heq_s1, heq_s2]; exact h1

/-- **The triple-point sign takes values in `{-1, +1}`** for every Gauss traversal whose basepoint
lies outside the three triangle crossings. -/
theorem triplePointSign_eq_one_or_neg_one
    (h : D.toPDCode.HasReidemeisterThreeTriangleArcs c)
    (e : Fin (2 * n) ≃ {h : Fin (4 * n) // D.orientation h = true})
    (he : IsGaussTraversal D e) (hn : 0 < n)
    (hbase : ∀ (j : Fin 3) (s : Fin 4), (e ⟨0, by omega⟩).1 ≠ D.crossing (c j) s) :
    triplePointSign D c e = 1 ∨ triplePointSign D c e = -1 :=
  (r3_triangle_signs_and_values D c h e he hn hbase).2

/-- **Strangeness jump law under Reidemeister III triple-point perestroikas**:
`St(D', λ', e') - St(D, λ, e) = triplePointSign D c e ∈ {-1, +1}` for any Gauss traversal `e`
whose basepoint lies outside the three triangle crossings. -/
theorem arnoldSt_reidemeisterThree
    (h : D.toPDCode.HasReidemeisterThreeTriangleArcs c) (hlam : D.IsAlexanderNumbering lam)
    (e : Fin (2 * n) ≃ {h : Fin (4 * n) // D.orientation h = true})
    (he : IsGaussTraversal D e) (hn : 0 < n)
    (hbase : ∀ (j : Fin 3) (s : Fin 4), (e ⟨0, by omega⟩).1 ≠ D.crossing (c j) s) :
    arnoldSt (D.reidemeisterThree c) (reidemeisterThreeWindingNum D lam c h)
        (e.trans (D.reidemeisterThreeOutgoingEquiv c)) hn -
      arnoldSt D lam e hn = triplePointSign D c e := by
  let D' := D.reidemeisterThree c
  let lam' := reidemeisterThreeWindingNum D lam c h
  let e' := e.trans (D.reidemeisterThreeOutgoingEquiv c)
  have hout_sign (i : Fin n) (hi : i ∉ Set.range c) :
      shumakovichSign D' e' i = shumakovichSign D e i := by
    have hslot : D'.leftInSlot i = D.leftInSlot i := by
      rw [OrientedPDCode.leftInSlot_def, OrientedPDCode.leftInSlot_def,
        reidemeisterThree_crossing_apply, reidemeisterThree_crossing_apply,
        D.orientation_reidemeisterThree_crossing_of_notMem c hi 0,
        D.orientation_reidemeisterThree_crossing_of_notMem c hi 1]
    have hψ (s : Fin 4) (h1 : D.orientation (D.crossing i s) = true)
        (h2 : D'.orientation (D'.crossing i s) = true) :
        e'.symm ⟨D'.crossing i s, h2⟩ = e.symm ⟨D.crossing i s, h1⟩ := by
      have heq : D.reidemeisterThreeOutgoingEquiv c ⟨D.crossing i s, h1⟩ =
          ⟨D'.crossing i s, h2⟩ := by
        apply Subtype.ext
        rw [OrientedPDCode.reidemeisterThreeOutgoingEquiv_apply]
        change D.reidemeisterThreePerm c (D.crossing i s) = D'.crossing i s
        rw [reidemeisterThree_crossing_apply,
          D.toPDCode.reidemeisterThreePerm_crossing_of_notMem c hi s]
      rw [← heq]; simp [e']
    rw [shumakovichSign_def, shumakovichSign_def]
    have heq2 : (e'.symm ⟨D'.crossing i (D'.leftInSlot i + 2),
        D'.orientation_leftInSlot_add_two i⟩ : ℕ) =
      (e.symm ⟨D.crossing i (D.leftInSlot i + 2),
        D.orientation_leftInSlot_add_two i⟩ : ℕ) := by
      have hcast : (⟨D'.crossing i (D'.leftInSlot i + 2),
          D'.orientation_leftInSlot_add_two i⟩ :
          {h : Fin (4 * n) // D'.orientation h = true}) =
        ⟨D'.crossing i (D.leftInSlot i + 2), by
          rw [reidemeisterThree_crossing_apply,
            D.orientation_reidemeisterThree_crossing_of_notMem c hi]
          exact D.orientation_leftInSlot_add_two i⟩ :=
        Subtype.ext (congrArg (D'.crossing i) (by rw [hslot]))
      rw [hcast, hψ]
    have heq1 : (e'.symm ⟨D'.crossing i (D'.leftInSlot i + 1),
        D'.orientation_leftInSlot_add_one i⟩ : ℕ) =
      (e.symm ⟨D.crossing i (D.leftInSlot i + 1),
        D.orientation_leftInSlot_add_one i⟩ : ℕ) := by
      have hcast : (⟨D'.crossing i (D'.leftInSlot i + 1),
          D'.orientation_leftInSlot_add_one i⟩ :
          {h : Fin (4 * n) // D'.orientation h = true}) =
        ⟨D'.crossing i (D.leftInSlot i + 1), by
          rw [reidemeisterThree_crossing_apply,
            D.orientation_reidemeisterThree_crossing_of_notMem c hi]
          exact D.orientation_leftInSlot_add_one i⟩ :=
        Subtype.ext (congrArg (D'.crossing i) (by rw [hslot]))
      rw [hcast, hψ]
    rw [heq2, heq1]
  have hsum := sum_sub_triangle c (f := fun i => shumakovichSign D' e' i *
      crossingAlexIndex D' lam' i) (g := fun i => shumakovichSign D e i *
      crossingAlexIndex D lam i) (fun i hi => by
    rw [hout_sign i hi, crossingAlexIndex_reidemeisterThree_of_notMem D lam c h hi])
  obtain ⟨⟨hs0, hs1, hs2⟩, _⟩ := r3_triangle_signs_and_values D c h e he hn hbase
  have hind := crossingAlexIndex_reidemeisterThree_triangle D lam c h hlam
  dsimp only at hind
  obtain ⟨z, hz⟩ := D.halfEdge.surjective (e ⟨0, by omega⟩).1
  obtain ⟨⟨i₀, s₀⟩, rfl⟩ := (PDCode.crossingSlotEquiv n).surjective z
  rw [← PDCode.crossing_apply] at hz
  have hi₀ : i₀ ∉ Set.range c := by
    rintro ⟨j, rfl⟩; exact hbase j s₀ hz.symm
  have hbase'_val : (e' ⟨0, by omega⟩).1 = D.crossing i₀ s₀ := by
    simp only [e', Equiv.trans_apply, OrientedPDCode.reidemeisterThreeOutgoingEquiv_apply, ← hz,
      D.toPDCode.reidemeisterThreePerm_crossing_of_notMem c hi₀ s₀]
  have hb0_old : D.crossingTurn (e ⟨0, by omega⟩).1 = D.crossing i₀ (s₀ + 2) := by
    rw [← hz, PDCode.crossing_apply, PDCode.crossingTurn_crossing,
      PDCode.oppositeCrossingSlot_apply]
  have hb0_new : D'.crossingTurn (e' ⟨0, by omega⟩).1 = D.crossing i₀ (s₀ + 2) := by
    rw [hbase'_val, ← reidemeisterThree_crossing_apply D c, PDCode.crossing_apply,
      PDCode.crossingTurn_crossing, PDCode.oppositeCrossingSlot_apply]
    exact reidemeisterThree_crossing_apply D c i₀ (s₀ + 2)
  have hne_i₀ (t : Fin 4) :
      D.toPDCode.face (D.crossing i₀ t) ≠ D.toPDCode.face (D.crossing (c 0) 1) :=
    triangleFace_ne_of_ne_slots D c h
      (Or.inl fun h0 => hi₀ ⟨0, h0.symm⟩)
      (Or.inl fun h1 => hi₀ ⟨1, h1.symm⟩)
      (Or.inl fun h2 => hi₀ ⟨2, h2.symm⟩)
  have hf_b0 : lam' (D'.toPDCode.face (D'.crossingTurn (e' ⟨0, by omega⟩).1)) =
      lam (D.toPDCode.face (D.crossingTurn (e ⟨0, by omega⟩).1)) := by
    rw [hb0_new, hb0_old, ← D.reidemeisterThreeFaceEquiv_face_of_notMem c h hi₀]
    exact reidemeisterThreeWindingNum_apply_eq_lam D lam c h (hne_i₀ _)
  have hf_ep : lam' (D'.toPDCode.face (D'.edgePair.val (D'.crossingTurn (e' ⟨0, by omega⟩).1))) =
      lam (D.toPDCode.face (D.edgePair.val (D.crossingTurn (e ⟨0, by omega⟩).1))) := by
    have hstep' : D'.toPDCode.face (D'.edgePair.val (D.crossing i₀ (s₀ + 2))) =
        D'.toPDCode.face (D.crossing i₀ (s₀ + 1)) := by
      rw [← reidemeisterThree_crossing_apply D c i₀ (s₀ + 2),
        ← reidemeisterThree_crossing_apply D c i₀ (s₀ + 1)]
      have hfp : D'.toPDCode.facePerm (D'.crossing i₀ (s₀ + 1)) =
          D'.edgePair.val (D'.crossing i₀ ((s₀ + 1) + 1)) := by
        rw [PDCode.facePerm_apply, PDCode.crossing_apply, PDCode.crossingRotation_crossing]
      rw [show (s₀ + 1) + 1 = s₀ + 2 by abel] at hfp
      rw [← hfp, PDCode.face_facePerm]
    have hstep : D.toPDCode.face (D.edgePair.val (D.crossing i₀ (s₀ + 2))) =
        D.toPDCode.face (D.crossing i₀ (s₀ + 1)) := by
      have hfp : D.toPDCode.facePerm (D.crossing i₀ (s₀ + 1)) =
          D.edgePair.val (D.crossing i₀ ((s₀ + 1) + 1)) := by
        rw [PDCode.facePerm_apply, PDCode.crossing_apply, PDCode.crossingRotation_crossing]
      rw [show (s₀ + 1) + 1 = s₀ + 2 by abel] at hfp
      rw [← hfp, PDCode.face_facePerm]
    rw [hb0_new, hb0_old, hstep', hstep, ← D.reidemeisterThreeFaceEquiv_face_of_notMem c h hi₀]
    exact reidemeisterThreeWindingNum_apply_eq_lam D lam c h (hne_i₀ _)
  rw [arnoldSt_def, arnoldSt_def, triplePointSign_def]
  change ((∑ i : Fin n, shumakovichSign D' e' i * crossingAlexIndex D' lam' i) +
      lam' (D'.toPDCode.face (D'.crossingTurn (e' ⟨0, by omega⟩).1)) *
        lam' (D'.toPDCode.face (D'.edgePair.val (D'.crossingTurn (e' ⟨0, by omega⟩).1)))) -
    ((∑ i : Fin n, shumakovichSign D e i * crossingAlexIndex D lam i) +
      lam (D.toPDCode.face (D.crossingTurn (e ⟨0, by omega⟩).1)) *
        lam (D.toPDCode.face (D.edgePair.val (D.crossingTurn (e ⟨0, by omega⟩).1)))) = _
  rw [hf_b0, hf_ep]
  dsimp only [D', lam', e'] at hsum hs0 hs1 hs2 hind ⊢
  rw [hs0, hs1, hs2, hind.2.2.2.1, hind.2.2.2.2.1, hind.2.2.2.2.2] at hsum
  linarith

end ReidemeisterThree

end
end PaperLib.KnotTheory.BKLDowkerPolyak

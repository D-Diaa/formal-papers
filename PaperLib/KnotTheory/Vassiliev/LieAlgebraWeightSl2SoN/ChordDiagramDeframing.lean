/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.KnotTheory.Vassiliev.LieAlgebraWeightSl2SoN.MetrizedLieWeight
public import PaperLib.KnotTheory.Vassiliev.ChordDiagramFourTerm.VassilievFiltrationKontsevichWeightSystem

import PaperLib.Combinatorics.ChordDiagram.Basic
import PaperLib.Combinatorics.ChordDiagram.ConnectedSum
import PaperLib.Combinatorics.ChordDiagram.WeightSystem
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.List.Sort
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Enumerative.PerfectMatching
import TauCeti.Data.Fin.Basic
import TauCeti.LinearAlgebra.BilinearForm.Dual.Basis

/-!
# Hopf-Algebra Deframing Projection and One-Term Annihilation on Chord Diagrams

This module constructs the Hopf-algebra exponential deframing operator on graded four-term
weight systems and proves one-term (`1T`) annihilation, four-term (`4T`) preservation, the
convolution group law, and scalar-Casimir deframing for metrized Lie weight systems under
standard Lean axioms.

## Main definitions

* `PaperLib.KnotTheory.Vassiliev.IsIsolatedScaled`: graded chord-diagram families scaling by `c`
  under deletion of an isolated chord.
* `PaperLib.KnotTheory.Vassiliev.deframeExpFun`: Hopf-algebra exponential deframing operator
  `w * exp(-c · Θ*)` on chord diagrams.
* `PaperLib.KnotTheory.Vassiliev.deframeWeightSystem`,
  `PaperLib.KnotTheory.Vassiliev.deframeToUnframed`: bundled four-term and unframed weight systems
  produced by exponential deframing.

## Main results

* `PaperLib.KnotTheory.Vassiliev.weightSystem_fourTerm_b_zero`: isolated-chord sliding modulo `4T`.
* `PaperLib.KnotTheory.Vassiliev.deframeExpFun_zero`,
  `PaperLib.KnotTheory.Vassiliev.deframeExpFun_add`: identity and convolution group law for
  `deframeExpFun`.
* `PaperLib.KnotTheory.Vassiliev.deframeExpFun_satisfiesOneTerm`: one-term (`1T`) annihilation for
  `c`-isolated-scaled families.
* `PaperLib.KnotTheory.Vassiliev.deframeExpFun_satisfiesFourTerm`: preservation of `4T` under
  exponential deframing.
* `PaperLib.KnotTheory.Vassiliev.metrizedLieWeightSystem_isIsolatedScaled`: scalar-Casimir
  metrized Lie weight systems are `c`-isolated-scaled.
* `PaperLib.KnotTheory.Vassiliev.deframingProjection_primitiveKillIsolatedChord`: combined Hopf
  deframing projection theorem.

## References

* D. Bar-Natan, *On the Vassiliev knot invariants*, Topology **34** (1995), no. 2, 423–472,
  Sections 2–3.
* S. Chmutov, S. Duzhin, and J. Mostovoy, *Introduction to Vassiliev Knot Invariants*, Cambridge
  University Press, 2012, Chapters 4 and 6.

## Tags

Vassiliev invariant, chord diagram, deframing, one-term relation, four-term relation, Casimir
-/

public section

open Equiv Finset TauCeti KnotTheory.ConcordanceTorusVassiliev

namespace PaperLib.KnotTheory.Vassiliev

private lemma cyclicShift_iter_val {N : ℕ} (t : ℕ) (a : PerfectMatching (Fin N)) (x : Fin N) :
    ((PerfectMatching.cyclicShift^[t]) a).val x =
      (finRotate N ^ t).symm (a.val ((finRotate N ^ t) x)) := by
  induction t generalizing a x with
  | zero => simp only [Function.iterate_zero_apply, pow_zero]; rfl
  | succ t ih =>
    have hpow : ∀ y, (finRotate N ^ (t + 1)).symm y =
        (finRotate N ^ t).symm ((finRotate N).symm y) := fun y ↦ by
      change ((finRotate N * finRotate N ^ t)⁻¹) y = _
      rw [mul_inv_rev, Equiv.Perm.mul_apply]; rfl
    rw [Function.iterate_succ_apply, ih a.cyclicShift x, PerfectMatching.cyclicShift_val_apply,
      hpow, pow_succ', Equiv.Perm.mul_apply]

private lemma isolated_cyclicShift_zero {m : ℕ} (p : PerfectMatching (Fin (2 * (m + 1))))
    (i : Fin (2 * (m + 1))) (hi : p.val i = finRotate (2 * (m + 1)) i) :
    let q := (PerfectMatching.cyclicShift^[i.1]) p
    q.val ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
  let r := finRotate (2 * (m + 1))
  have h0i : (r ^ i.1) ⟨0, by omega⟩ = i :=
    Fin.ext (by rw [Fin.coe_finRotate_pow]; simp [Nat.mod_eq_of_lt i.2])
  have h01 : r ⟨0, by omega⟩ = ⟨1, by omega⟩ :=
    Fin.ext (coe_finRotate_of_ne_last (n := 2 * m + 1) (by simp [Fin.ext_iff, Fin.last]))
  have h1i : (r ^ i.1) ⟨1, by omega⟩ = r i := by
    rw [← h01, ← Equiv.Perm.mul_apply, ← pow_succ, pow_succ', Equiv.Perm.mul_apply, h0i]
  dsimp only; rw [cyclicShift_iter_val, h0i, hi, ← h1i, Equiv.symm_apply_apply]

private theorem fourTermConfig_dartList_zero {m : ℕ} (cfg : Combinatorics.FourTermConfig m) :
    cfg.dartList 0 = [some (Sum.inl 0)] ++ ((List.finRange cfg.a).map fun i ↦
      some (Sum.inr ⟨i.1, by have := cfg.sum_eq; omega⟩)) ++ ([none, some (Sum.inl 1)] ++
      ((List.finRange cfg.b).map fun i ↦
        some (Sum.inr ⟨cfg.a + i.1, by have := cfg.sum_eq; omega⟩)) ++ [some (Sum.inl 2)]) ++
      ((List.finRange cfg.c).map fun i ↦
        some (Sum.inr ⟨cfg.a + cfg.b + i.1, by have := cfg.sum_eq; omega⟩)) := rfl

private theorem fourTermConfig_dartList_one {m : ℕ} (cfg : Combinatorics.FourTermConfig m) :
    cfg.dartList 1 = [some (Sum.inl 0)] ++ ((List.finRange cfg.a).map fun i ↦
      some (Sum.inr ⟨i.1, by have := cfg.sum_eq; omega⟩)) ++ ([some (Sum.inl 1), none] ++
      ((List.finRange cfg.b).map fun i ↦
        some (Sum.inr ⟨cfg.a + i.1, by have := cfg.sum_eq; omega⟩)) ++ [some (Sum.inl 2)]) ++
      ((List.finRange cfg.c).map fun i ↦
        some (Sum.inr ⟨cfg.a + cfg.b + i.1, by have := cfg.sum_eq; omega⟩)) := rfl

private theorem fourTermConfig_dartList_two {m : ℕ} (cfg : Combinatorics.FourTermConfig m) :
    cfg.dartList 2 = [some (Sum.inl 0)] ++ ((List.finRange cfg.a).map fun i ↦
      some (Sum.inr ⟨i.1, by have := cfg.sum_eq; omega⟩)) ++ ([some (Sum.inl 1)] ++
      ((List.finRange cfg.b).map fun i ↦
        some (Sum.inr ⟨cfg.a + i.1, by have := cfg.sum_eq; omega⟩)) ++
      [none, some (Sum.inl 2)]) ++ ((List.finRange cfg.c).map fun i ↦
        some (Sum.inr ⟨cfg.a + cfg.b + i.1, by have := cfg.sum_eq; omega⟩)) := rfl

private theorem fourTermConfig_dartList_three {m : ℕ} (cfg : Combinatorics.FourTermConfig m) :
    cfg.dartList 3 = [some (Sum.inl 0)] ++ ((List.finRange cfg.a).map fun i ↦
      some (Sum.inr ⟨i.1, by have := cfg.sum_eq; omega⟩)) ++ ([some (Sum.inl 1)] ++
      ((List.finRange cfg.b).map fun i ↦
        some (Sum.inr ⟨cfg.a + i.1, by have := cfg.sum_eq; omega⟩)) ++
      [some (Sum.inl 2), none]) ++ ((List.finRange cfg.c).map fun i ↦
        some (Sum.inr ⟨cfg.a + cfg.b + i.1, by have := cfg.sum_eq; omega⟩)) := rfl

section DeframingProjection

/-- When `cfg.b = 0`, the middle two diagrams of `cfg` coincide, so every `4T` weight system
identifies `cfg.chordDiagram 0` and `cfg.chordDiagram 3` (isolated-chord sliding modulo `4T`). -/
theorem weightSystem_fourTerm_b_zero {m : ℕ} {R : Type*} [AddCommGroup R]
    (w : Combinatorics.WeightSystem (m + 2) R) (cfg : Combinatorics.FourTermConfig m)
    (hb : cfg.b = 0) : w.1 (cfg.chordDiagram 0) = w.1 (cfg.chordDiagram 3) := by
  have h4t : w.1 (cfg.chordDiagram 0) - w.1 (cfg.chordDiagram 1) +
      w.1 (cfg.chordDiagram 2) - w.1 (cfg.chordDiagram 3) = 0 :=
    w.map_fourTerm ⟨m, rfl, cfg, rfl, rfl, rfl, rfl⟩
  obtain ⟨a, b, c, hsum, pm⟩ := cfg
  dsimp only at hb; subst hb
  let cfg0 : Combinatorics.FourTermConfig m := ⟨a, 0, c, hsum, pm⟩
  have hdl : cfg0.dartList 1 = cfg0.dartList 2 := by
    rw [fourTermConfig_dartList_one, fourTermConfig_dartList_two]; rfl
  have heq : cfg0.dartEquiv 1 = cfg0.dartEquiv 2 := Equiv.ext fun i ↦ by
    simp only [Combinatorics.FourTermConfig.dartEquiv_apply, hdl]
  have h12 : cfg0.chordDiagram 1 = cfg0.chordDiagram 2 := by
    simp only [Combinatorics.FourTermConfig.chordDiagram_def,
      Combinatorics.FourTermConfig.diagram_def, heq]
  change w.1 (cfg0.chordDiagram 0) - w.1 (cfg0.chordDiagram 1) +
      w.1 (cfg0.chordDiagram 2) - w.1 (cfg0.chordDiagram 3) = 0 at h4t
  rw [h12, sub_add_cancel] at h4t; exact sub_eq_zero.mp h4t

/-- A graded family `w : ∀ k, ChordDiagram k → R` is **`c`-isolated-scaled** if deleting any
isolated chord multiplies `w` by `c`. -/
@[expose] def IsIsolatedScaled {R : Type*} [CommRing R] (c : R)
    (w : ∀ k : ℕ, Combinatorics.ChordDiagram k → R) : Prop :=
  ∀ {n : ℕ} (p : PerfectMatching (Fin (2 * (n + 1)))) (i : Fin (2 * (n + 1))),
    p.val i = finRotate (2 * (n + 1)) i →
    let S : Finset (Fin (2 * (n + 1))) := (Finset.univ.erase i).erase (p.val i)
    have hcard : S.card = 2 * n := by
      have hne : p.val i ≠ i := p.apply_ne i; simp [S, Finset.card_erase_of_mem, hne]; omega
    have hinv : ∀ x ∈ S, p.val x ∈ S := fun x hx ↦ by
      simp only [S, Finset.mem_erase, Finset.mem_univ, and_true] at hx ⊢
      exact ⟨fun h ↦ hx.2 (p.val.injective h), fun h ↦ hx.1 (p.apply_eq_of_apply_eq h).symm⟩
    w (n + 1) (Combinatorics.ChordDiagram.mk p) =
      c * w n (Combinatorics.ChordDiagram.mk (subMatchingOfSet p S hcard hinv))

/-- Characterization of `IsIsolatedScaled`. -/
theorem isIsolatedScaled_iff {R : Type*} [CommRing R] (c : R)
    (w : ∀ k : ℕ, Combinatorics.ChordDiagram k → R) :
    IsIsolatedScaled c w ↔
      ∀ {n : ℕ} (p : PerfectMatching (Fin (2 * (n + 1)))) (i : Fin (2 * (n + 1))),
        p.val i = finRotate (2 * (n + 1)) i →
        let S : Finset (Fin (2 * (n + 1))) := (Finset.univ.erase i).erase (p.val i)
        have hcard : S.card = 2 * n := by
          have hne : p.val i ≠ i := p.apply_ne i; simp [S, Finset.card_erase_of_mem, hne]; omega
        have hinv : ∀ x ∈ S, p.val x ∈ S := fun x hx ↦ by
          simp only [S, Finset.mem_erase, Finset.mem_univ, and_true] at hx ⊢
          exact ⟨fun h ↦ hx.2 (p.val.injective h), fun h ↦ hx.1 (p.apply_eq_of_apply_eq h).symm⟩
        w (n + 1) (Combinatorics.ChordDiagram.mk p) =
          c * w n (Combinatorics.ChordDiagram.mk (subMatchingOfSet p S hcard hinv)) :=
  Iff.rfl

/-- **Hopf-algebra exponential deframing** `w * exp(-c · Θ*)` on a graded family `w`:
on a chord diagram `D` of degree `n`, sums `(-c)^{n - |E|} w_{|E|}(D_E)` over all subsets `E` of
chords of `D`. -/
noncomputable def deframeExpFun {R : Type*} [CommRing R] (c : R)
    (w : ∀ k : ℕ, Combinatorics.ChordDiagram k → R) (n : ℕ) : Combinatorics.ChordDiagram n → R :=
  Quotient.lift (fun p : PerfectMatching (Fin (2 * n)) ↦
    ∑ E : Finset p.toRibbonGraph.Edge,
      (-c) ^ (n - E.card) * w E.card (Combinatorics.ChordDiagram.mk (subMatchingEdge p E)))
    fun p q hpq ↦ by
      obtain ⟨k, rfl⟩ := (PerfectMatching.cyclicEquiv_iff n p q).mp hpq; clear hpq
      induction k generalizing p with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply, ← ih p.cyclicShift]
        let edgeEquiv : p.toRibbonGraph.Edge ≃ p.cyclicShift.toRibbonGraph.Edge :=
          { toFun := fun e ↦ Quotient.liftOn e (fun i ↦
              p.cyclicShift.toRibbonGraph.edgeOf ((finRotate (2 * n)).symm i)) fun i j hij ↦ by
              let i₀ : Fin (2 * n) := i; let j₀ : Fin (2 * n) := j
              rcases (p.toRibbonGraph.edgeOf_eq_edgeOf_iff (d := i₀) (d' := j₀)).mp
                  (Quotient.sound hij) with rfl | hij''
              · rfl
              · rw [p.toRibbonGraph_edgeRev] at hij''
                have hcs : p.cyclicShift.val ((finRotate (2 * n)).symm j₀) =
                    (finRotate (2 * n)).symm i₀ := by
                  have h1 := PerfectMatching.cyclicShift_val_apply p ((finRotate (2 * n)).symm j₀)
                  rw [Equiv.apply_symm_apply] at h1
                  exact h1.trans (congrArg (finRotate (2 * n)).symm hij''.symm)
                exact (p.cyclicShift.toRibbonGraph.edgeOf_eq_edgeOf_iff).mpr
                  (Or.inr (show (finRotate (2 * n)).symm i₀ =
                    p.cyclicShift.toRibbonGraph.edgeRev ((finRotate (2 * n)).symm j₀) from
                      hcs.symm))
            invFun := fun e ↦ Quotient.liftOn e (fun i ↦
              p.toRibbonGraph.edgeOf (finRotate (2 * n) i)) fun i j hij ↦ by
              let i₀ : Fin (2 * n) := i; let j₀ : Fin (2 * n) := j
              rcases (p.cyclicShift.toRibbonGraph.edgeOf_eq_edgeOf_iff
                  (d := i₀) (d' := j₀)).mp (Quotient.sound hij) with rfl | hij''
              · rfl
              · rw [p.cyclicShift.toRibbonGraph_edgeRev] at hij''
                have hcs : p.val (finRotate (2 * n) j₀) = finRotate (2 * n) i₀ := by
                  have h1 := PerfectMatching.cyclicShift_val_apply p j₀
                  exact (Equiv.symm_apply_eq (finRotate (2 * n))).mp (h1.symm.trans hij''.symm)
                exact (p.toRibbonGraph.edgeOf_eq_edgeOf_iff).mpr
                  (Or.inr (show finRotate (2 * n) i₀ =
                    p.toRibbonGraph.edgeRev (finRotate (2 * n) j₀) from hcs.symm))
            left_inv := fun e ↦ by
              induction e using Quotient.inductionOn with | _ i =>
              exact congrArg p.toRibbonGraph.edgeOf (Equiv.apply_symm_apply (finRotate (2 * n)) i)
            right_inv := fun e ↦ by
              induction e using Quotient.inductionOn with | _ i =>
              exact congrArg p.cyclicShift.toRibbonGraph.edgeOf
                (Equiv.symm_apply_apply (finRotate (2 * n)) i) }
        let eEdge : Finset p.toRibbonGraph.Edge ≃ Finset p.cyclicShift.toRibbonGraph.Edge :=
          Equiv.finsetCongr edgeEquiv
        rw [← Equiv.sum_comp eEdge]
        refine Finset.sum_congr rfl fun E _ ↦ ?_
        have hcardE : (eEdge E).card = E.card := Finset.card_map _
        have hdarts : edgeDarts p.cyclicShift (eEdge E) =
            (edgeDarts p E).image (finRotate (2 * n)).symm := by
          ext x; simp only [mem_edgeDarts_iff, Finset.mem_image, eEdge, Equiv.finsetCongr_apply,
            Finset.mem_map_equiv]
          exact ⟨fun hx ↦ ⟨finRotate (2 * n) x, hx, Equiv.apply_symm_apply _ _⟩,
            fun ⟨y, hy, hyx⟩ ↦ by
              have h1 : edgeEquiv (p.toRibbonGraph.edgeOf y) =
                  p.cyclicShift.toRibbonGraph.edgeOf ((finRotate (2 * n)).symm y) := rfl
              rw [← hyx, ← h1, Equiv.symm_apply_apply]; exact hy⟩
        have hcyc := subMatchingOfSet_cyclicShift_mk p (edgeDarts p E) (card_edgeDarts p E)
          (fun _ ↦ edgeDarts_inv p E)
        have hsub : w (eEdge E).card (Combinatorics.ChordDiagram.mk
            (subMatchingEdge p.cyclicShift (eEdge E))) =
            w E.card (Combinatorics.ChordDiagram.mk (subMatchingEdge p E)) := by
          rw [subMatchingEdge_def, subMatchingEdge_def]
          have h1 : ∀ (k : ℕ) (_ : k = E.card) (S : Finset (Fin (2 * n)))
              (_ : S = (edgeDarts p E).image (finRotate (2 * n)).symm)
              (hc : S.card = 2 * k) (hi : ∀ x ∈ S, p.cyclicShift.val x ∈ S),
              w k (Combinatorics.ChordDiagram.mk (subMatchingOfSet p.cyclicShift S hc hi)) =
              w E.card (Combinatorics.ChordDiagram.mk (subMatchingOfSet p (edgeDarts p E)
                (card_edgeDarts p E) (fun _ ↦ edgeDarts_inv p E))) := by
            rintro k rfl S rfl hc hi; exact congrArg (w E.card) hcyc
          exact h1 _ hcardE _ hdarts _ _
        rw [hsub, hcardE]

/-- Evaluation of `deframeExpFun` on a matching representative `p`. -/
theorem deframeExpFun_mk {R : Type*} [CommRing R] (c : R)
    (w : ∀ k : ℕ, Combinatorics.ChordDiagram k → R) {n : ℕ}
    (p : PerfectMatching (Fin (2 * n))) :
    deframeExpFun c w n (Combinatorics.ChordDiagram.mk p) =
      ∑ E : Finset p.toRibbonGraph.Edge,
        (-c) ^ (n - E.card) * w E.card (Combinatorics.ChordDiagram.mk (subMatchingEdge p E)) := by
  rfl

/-- At `c = 0`, `deframeExpFun 0 w = w`. -/
@[simp] theorem deframeExpFun_zero {R : Type*} [CommRing R]
    (w : ∀ k : ℕ, Combinatorics.ChordDiagram k → R) (n : ℕ) (d : Combinatorics.ChordDiagram n) :
    deframeExpFun (0 : R) w n d = w n d := by
  induction d using Quotient.inductionOn with | _ p =>
  rw [← Combinatorics.ChordDiagram.mk_def, deframeExpFun_mk]
  have hcard_univ : (Finset.univ : Finset p.toRibbonGraph.Edge).card = n :=
    p.toRibbonGraph_edgeCount
  rw [Finset.sum_eq_single Finset.univ]
  · simp only [neg_zero]
    have huniv : edgeDarts p Finset.univ = Finset.univ := by ext x; simp [mem_edgeDarts_iff]
    have hcast : ∀ (k : ℕ) (hk : k = n) (S : Finset (Fin (2 * n))) (hS : S = Finset.univ)
        (hc : S.card = 2 * k) (hi : ∀ x ∈ S, p.val x ∈ S),
        w k (Combinatorics.ChordDiagram.mk (subMatchingOfSet p S hc hi)) =
          w n (Combinatorics.ChordDiagram.mk p) := by
      rintro k rfl S rfl hc hi; congr 2; apply Subtype.ext; ext i
      let e := (Finset.univ : Finset (Fin (2 * k))).orderIsoOfFin hc
      have he : ∀ j, (e j).1 = j := fun j ↦ by
        let U : Finset (Fin (2 * k)) := Finset.univ
        let f : Fin (2 * k) → ↥U := fun x ↦ ⟨x, Finset.mem_univ x⟩
        exact finset_orderIsoOfFin_eq_of_strictMono hc f (fun _ _ h ↦ h) j
      have hv := subMatchingOfSet_val p Finset.univ hc hi i
      rw [he, he] at hv; exact congrArg Fin.val hv
    have hw_univ : w (Finset.univ : Finset p.toRibbonGraph.Edge).card
        (Combinatorics.ChordDiagram.mk (subMatchingEdge p Finset.univ)) =
        w n (Combinatorics.ChordDiagram.mk p) := by
      rw [subMatchingEdge_def]
      exact hcast _ hcard_univ _ huniv _ _
    rw [hw_univ, hcard_univ, Nat.sub_self, pow_zero, one_mul]
  · intro E _ hEne
    have hlt : E.card < n :=
      (Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hEne)).trans_eq hcard_univ
    rw [neg_zero, zero_pow (by omega), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **One-parameter Hopf-algebra convolution group law:**
`deframeExpFun c₁ (deframeExpFun c₂ w) = deframeExpFun (c₁ + c₂) w`. -/
theorem deframeExpFun_add {R : Type*} [CommRing R] (c₁ c₂ : R)
    (w : ∀ k : ℕ, Combinatorics.ChordDiagram k → R) (n : ℕ) (d : Combinatorics.ChordDiagram n) :
    deframeExpFun c₁ (deframeExpFun c₂ w) n d = deframeExpFun (c₁ + c₂) w n d := by
  induction d using Quotient.inductionOn with | _ p =>
  rw [← Combinatorics.ChordDiagram.mk_def, deframeExpFun_mk, deframeExpFun_mk]
  -- Expand inner deframeExpFun c₂ w on subMatchingEdge p E
  have hinner : ∀ E : Finset p.toRibbonGraph.Edge,
      deframeExpFun c₂ w E.card (Combinatorics.ChordDiagram.mk (subMatchingEdge p E)) =
        ∑ F ∈ E.powerset, (-c₂) ^ (E.card - F.card) *
          w F.card (Combinatorics.ChordDiagram.mk (subMatchingEdge p F)) := fun E ↦ by
    rw [deframeExpFun_mk]
    let q := subMatchingEdge p E
    let e := (edgeDarts p E).orderIsoOfFin (card_edgeDarts p E)
    -- Map edges of q bijectively to elements of E
    let edgeToE (e0 : q.toRibbonGraph.Edge) : p.toRibbonGraph.Edge :=
      Quotient.liftOn e0 (fun i ↦ p.toRibbonGraph.edgeOf (e i).1) fun i j hij ↦ by
        have h1 : i = j ∨ i = q.val j :=
          (q.toRibbonGraph.edgeOf_eq_edgeOf_iff).mp (Quotient.sound hij)
        rcases h1 with rfl | rfl
        · rfl
        · have hv := subMatchingEdge_val p E j
          change p.toRibbonGraph.edgeOf (e (q.val j)).1 = p.toRibbonGraph.edgeOf (e j).1
          dsimp only [q, e]; rw [hv]; exact p.toRibbonGraph.edgeOf_edgeRev _
    have hedgeToE_mem : ∀ e0, edgeToE e0 ∈ E := fun e0 ↦ by
      induction e0 using Quotient.inductionOn with | _ i =>
      exact (mem_edgeDarts_iff p E (e i).1).mp (e i).2
    have hedgeToE_inj : Function.Injective edgeToE := fun a b hab ↦ by
      induction a using Quotient.inductionOn with | _ i =>
      induction b using Quotient.inductionOn with | _ j =>
      have h1 : (e i).1 = (e j).1 ∨ (e i).1 = p.val (e j).1 :=
        (p.toRibbonGraph.edgeOf_eq_edgeOf_iff).mp hab
      rcases h1 with h | h
      · exact congrArg q.toRibbonGraph.edgeOf (e.injective (Subtype.ext h))
      · have hv := subMatchingEdge_val p E j
        have hij : i = q.val j := by
          apply e.injective; apply Subtype.ext
          dsimp only [q, e]; rw [hv]; exact h
        rw [hij]; exact q.toRibbonGraph.edgeOf_edgeRev j
    have hedgeToE_surj : ∀ x ∈ E, ∃ e0, edgeToE e0 = x := fun x hx ↦ by
      obtain ⟨u, rfl⟩ := p.toRibbonGraph.edgeOf_surjective x
      have hu : u ∈ edgeDarts p E := (mem_edgeDarts_iff p E u).mpr hx
      refine ⟨q.toRibbonGraph.edgeOf (e.symm ⟨u, hu⟩), ?_⟩
      change p.toRibbonGraph.edgeOf (e (e.symm ⟨u, hu⟩)).1 = p.toRibbonGraph.edgeOf u
      simp
    let emb : q.toRibbonGraph.Edge ↪ p.toRibbonGraph.Edge := ⟨edgeToE, hedgeToE_inj⟩
    let ePow : Finset q.toRibbonGraph.Edge ≃ {F : Finset p.toRibbonGraph.Edge // F ∈ E.powerset} :=
      { toFun := fun G ↦ ⟨G.map emb, Finset.mem_powerset.mpr fun x hx ↦ by
          rcases Finset.mem_map.mp hx with ⟨a, _, rfl⟩; exact hedgeToE_mem a⟩
        invFun := fun F ↦ Finset.univ.filter fun a ↦ edgeToE a ∈ F.1
        left_inv := fun G ↦ by ext a; simp [emb]
        right_inv := fun F ↦ Subtype.ext (by
          ext x; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, emb,
            Function.Embedding.coeFn_mk]
          exact ⟨fun ⟨a, ha, hax⟩ ↦ hax ▸ ha, fun hx ↦ by
            obtain ⟨a, ha⟩ :=
              hedgeToE_surj x (Finset.mem_powerset.mp F.2 hx); exact ⟨a, ha ▸ hx, ha⟩⟩) }
    rw [← Finset.sum_attach E.powerset, ← Equiv.sum_comp ePow.symm]
    refine Finset.sum_congr rfl fun F _ ↦ ?_
    have hcardF : (ePow.symm F).card = F.1.card := by
      have h := congrArg (fun S ↦ S.1.card) (ePow.apply_symm_apply F)
      simpa [ePow] using h
    have hsub : w (ePow.symm F).card (Combinatorics.ChordDiagram.mk
        (subMatchingEdge q (ePow.symm F))) =
        w F.1.card (Combinatorics.ChordDiagram.mk (subMatchingEdge p F.1)) := by
      have htrans : ∀ (k : ℕ) (hk : k = F.1.card) (G : Finset q.toRibbonGraph.Edge)
          (hG : G.card = k) (hGeq : G.map emb = F.1),
          w k (Combinatorics.ChordDiagram.mk (subMatchingOfSet q (edgeDarts q G)
              (by rw [card_edgeDarts, hG]) (fun _ ↦ edgeDarts_inv q G))) =
            w F.1.card (Combinatorics.ChordDiagram.mk (subMatchingEdge p F.1)) := by
        rintro k rfl G hG hGeq; congr 2; apply Subtype.ext; ext i
        let eG := (edgeDarts q G).orderIsoOfFin (by rw [card_edgeDarts, hG])
        let eF := (edgeDarts p F.1).orderIsoOfFin (card_edgeDarts p F.1)
        have hcomp : ∀ j, (e (eG j).1).1 = (eF j).1 := fun j ↦ by
          let f : Fin (2 * F.1.card) → ↥(edgeDarts p F.1) := fun t ↦
            ⟨(e (eG t).1).1, by
              have hm := (mem_edgeDarts_iff q G (eG t).1).mp (eG t).2
              have hmem : p.toRibbonGraph.edgeOf (e (eG t).1).1 ∈ G.map emb :=
                Finset.mem_map.mpr ⟨q.toRibbonGraph.edgeOf (eG t).1, hm, rfl⟩
              rw [hGeq] at hmem
              exact (mem_edgeDarts_iff p F.1 _).mpr hmem⟩
          have hf_s : StrictMono f := fun a b hab ↦ e.strictMono (eG.strictMono hab)
          exact (finset_orderIsoOfFin_eq_of_strictMono (card_edgeDarts p F.1) f hf_s j).symm
        have hv1 := subMatchingOfSet_val q (edgeDarts q G) (by rw [card_edgeDarts, hG])
          (fun _ ↦ edgeDarts_inv q G) i
        have hv2 : (eF ((subMatchingEdge p F.1).val i)).1 = p.val (eF i).1 :=
          subMatchingEdge_val p F.1 i
        have hq : (e (q.val (eG i).1)).1 = p.val (e (eG i).1).1 := by
          dsimp only [q, e]; exact subMatchingEdge_val p E (eG i).1
        have h3 : (eF ((subMatchingOfSet q (edgeDarts q G) (by rw [card_edgeDarts, hG])
            (fun _ ↦ edgeDarts_inv q G)).val i)).1 = (eF ((subMatchingEdge p F.1).val i)).1 := by
          rw [← hcomp, hv1, hq, hcomp i, hv2]
        exact congrArg Fin.val (eF.injective (Subtype.ext h3))
      rw [subMatchingEdge_def]
      exact htrans _ hcardF (ePow.symm F) rfl (congrArg Subtype.val (ePow.apply_symm_apply F))
    rw [hsub, hcardF]
  simp_rw [hinner, Finset.mul_sum]
  rw [Finset.sum_sigma']
  have hswap : (∑ x ∈ Finset.univ.sigma (fun E : Finset p.toRibbonGraph.Edge ↦ E.powerset),
      (-c₁) ^ (n - x.1.card) * ((-c₂) ^ (x.1.card - x.2.card) *
        w x.2.card (Combinatorics.ChordDiagram.mk (subMatchingEdge p x.2)))) =
      ∑ F : Finset p.toRibbonGraph.Edge,
        (∑ G ∈ (Finset.univ \ F).powerset, (-c₁) ^ ((Finset.univ \ F).card -
          G.card) * (-c₂) ^ G.card) *
          w F.card (Combinatorics.ChordDiagram.mk (subMatchingEdge p F)) := by
    have hcard_u : (Finset.univ : Finset p.toRibbonGraph.Edge).card = n := p.toRibbonGraph_edgeCount
    conv_rhs => arg 2; ext F; rw [Finset.sum_mul]
    have hsigma : (∑ F : Finset p.toRibbonGraph.Edge, ∑ G ∈ (Finset.univ \ F).powerset,
        (-c₁) ^ ((Finset.univ \ F).card - G.card) * (-c₂) ^ G.card *
          w F.card (Combinatorics.ChordDiagram.mk (subMatchingEdge p F))) =
        ∑ x ∈ Finset.univ.sigma (fun F : Finset p.toRibbonGraph.Edge ↦
            (Finset.univ \ F).powerset),
          (-c₁) ^ ((Finset.univ \ x.1).card - x.2.card) * (-c₂) ^ x.2.card *
            w x.1.card (Combinatorics.ChordDiagram.mk (subMatchingEdge p x.1)) := by
      rw [Finset.sum_sigma]
    rw [hsigma]
    refine Finset.sum_bij (fun x _ ↦ ⟨x.2, x.1 \ x.2⟩) ?_ ?_ ?_ ?_
    · intro ⟨E, F⟩ hx; simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_powerset,
      true_and] at hx ⊢
      intro a ha; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp ha).2⟩
    · intro ⟨E₁, F₁⟩ h1 ⟨E₂, F₂⟩ h2 heq
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_powerset, true_and] at h1 h2
      have hF : F₁ = F₂ := congrArg Sigma.fst heq; subst hF
      have hD : E₁ \ F₁ = E₂ \ F₁ := by simpa using heq
      exact Sigma.ext (by rw [← Finset.union_sdiff_of_subset h1, ← Finset.union_sdiff_of_subset h2,
        hD]) HEq.rfl
    · intro ⟨F, G⟩ hFG
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_powerset, true_and] at hFG
      have hdisj : Disjoint F G := Finset.disjoint_right.mpr fun x hx hF ↦
        (Finset.mem_sdiff.mp (hFG hx)).2 hF
      refine ⟨⟨F ∪ G, F⟩, by simp, ?_⟩
      exact Sigma.ext rfl (heq_of_eq (Finset.union_sdiff_cancel_left hdisj))
    · intro ⟨E, F⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_powerset, true_and] at hx
      have hcs : (Finset.univ \ F).card = n - F.card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ F), hcard_u]
      have hce : (E \ F).card = E.card - F.card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hx]
      have hle : E.card ≤ n := (Finset.card_le_univ E).trans_eq
        (by rw [← p.toRibbonGraph.edgeCount_def, p.toRibbonGraph_edgeCount])
      have hle2 : F.card ≤ E.card := Finset.card_le_card hx
      rw [hcs, hce, show n - F.card - (E.card - F.card) = n - E.card by omega, mul_assoc]
  rw [hswap]
  refine Finset.sum_congr rfl fun F _ ↦ ?_
  have hcard_u : (Finset.univ : Finset p.toRibbonGraph.Edge).card = n := p.toRibbonGraph_edgeCount
  have hcs : (Finset.univ \ F).card = n - F.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ F), hcard_u]
  have hbinom : ∀ (S : Finset p.toRibbonGraph.Edge),
      ∑ G ∈ S.powerset, (-c₁) ^ (S.card - G.card) * (-c₂) ^ G.card = (-(c₁ + c₂)) ^ S.card := by
    intro S; induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      rw [Finset.powerset_insert, Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
          rcases Finset.mem_image.mp h2 with ⟨H, _, rfl⟩
          exact ha (Finset.mem_powerset.mp h1 (Finset.mem_insert_self a H))),
        Finset.sum_image (fun H₁ h1 H₂ h2 heq ↦ by
          rw [← Finset.erase_insert (fun h ↦ ha (Finset.mem_powerset.mp h1 h)),
            ← Finset.erase_insert (fun h ↦ ha (Finset.mem_powerset.mp h2 h)), heq]),
        Finset.card_insert_of_notMem ha]
      have h1 : ∑ G ∈ S.powerset, (-c₁) ^ (S.card + 1 - G.card) * (-c₂) ^ G.card =
          (-c₁) * ∑ G ∈ S.powerset, (-c₁) ^ (S.card - G.card) * (-c₂) ^ G.card := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun G hG ↦ ?_
        have := Finset.card_le_card (Finset.mem_powerset.mp hG)
        rw [show S.card + 1 - G.card = (S.card - G.card) + 1 by omega, pow_succ']; ring
      have h2 : ∑ G ∈ S.powerset, (-c₁) ^ (S.card + 1 - (insert a G).card) *
          (-c₂) ^ (insert a G).card =
          (-c₂) * ∑ G ∈ S.powerset, (-c₁) ^ (S.card - G.card) * (-c₂) ^ G.card := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun G hG ↦ ?_
        rw [Finset.card_insert_of_notMem (fun h ↦ ha (Finset.mem_powerset.mp hG h)),
          Nat.add_sub_add_right, pow_succ']; ring
      rw [h1, h2, ih, ← add_mul, show -c₁ + -c₂ = -(c₁ + c₂) by ring, pow_succ']
  rw [hbinom, hcs]

/-- **One-term (`1T`) annihilation theorem:** if `w` is `c`-isolated-scaled, then
`deframeExpFun c w n` vanishes on every chord diagram with an isolated chord. -/
theorem deframeExpFun_satisfiesOneTerm {R : Type*} [CommRing R] {c : R}
    {w : ∀ k : ℕ, Combinatorics.ChordDiagram k → R} (hw : IsIsolatedScaled c w) (n : ℕ) :
    SatisfiesOneTerm (deframeExpFun c w n) := by
  intro d hd; induction d using Quotient.inductionOn with | _ p =>
  rw [← Combinatorics.ChordDiagram.mk_def] at hd ⊢; rw [hasIsolatedChord_mk] at hd
  obtain ⟨i, hi⟩ := hd
  rcases n with _ | m
  · exact Fin.elim0 i
  · let r := finRotate (2 * (m + 1))
    let q : PerfectMatching (Fin (2 * (m + 1))) := (PerfectMatching.cyclicShift^[i.1]) p
    have hmk : Combinatorics.ChordDiagram.mk p = Combinatorics.ChordDiagram.mk q :=
      Combinatorics.ChordDiagram.mk_eq_iff.mpr
        ((PerfectMatching.cyclicEquiv_iff _ p q).mpr ⟨i.1, rfl⟩)
    have hq0 : q.val ⟨0, by omega⟩ = ⟨1, by omega⟩ := isolated_cyclicShift_zero p i hi
    rw [hmk, deframeExpFun_mk]
    let e0 : q.toRibbonGraph.Edge := q.toRibbonGraph.edgeOf ⟨0, by omega⟩
    let A := {E : Finset q.toRibbonGraph.Edge // e0 ∉ E}
    let ePair : A ⊕ A ≃ Finset q.toRibbonGraph.Edge :=
      { toFun := Sum.elim (fun E ↦ E.1) (fun E ↦ insert e0 E.1)
        invFun := fun E ↦ if h : e0 ∈ E then Sum.inr ⟨E.erase e0, Finset.notMem_erase _ _⟩
          else Sum.inl ⟨E, h⟩
        left_inv := fun s ↦ by rcases s with ⟨E, h⟩ | ⟨E, h⟩ <;> simp [h]
        right_inv := fun E ↦ by by_cases h : e0 ∈ E <;> simp [h] }
    rw [← Equiv.sum_comp ePair, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun ⟨E, hE⟩ _ ↦ ?_
    have hcard_in : (insert e0 E).card = E.card + 1 := Finset.card_insert_of_notMem hE
    have hEle : E.card ≤ m := by
      have := Finset.card_le_univ (insert e0 E)
      rw [← q.toRibbonGraph.edgeCount_def, q.toRibbonGraph_edgeCount, hcard_in] at this; omega
    let qIn : PerfectMatching (Fin (2 * (E.card + 1))) :=
      subMatchingOfSet q (edgeDarts q (insert e0 E)) (by rw [card_edgeDarts, hcard_in])
        (fun _ ↦ edgeDarts_inv q _)
    let eIn := (edgeDarts q (insert e0 E)).orderIsoOfFin (by rw [card_edgeDarts, hcard_in])
    have h0m : (⟨0, by omega⟩ : Fin (2 * (m + 1))) ∈ edgeDarts q (insert e0 E) :=
      (mem_edgeDarts_iff q (insert e0 E) _).mpr (Finset.mem_insert_self _ _)
    have h1m : (⟨1, by omega⟩ : Fin (2 * (m + 1))) ∈ edgeDarts q (insert e0 E) := by
      rw [mem_edgeDarts_iff, ← hq0]
      have hrev : q.toRibbonGraph.edgeOf (q.val ⟨0, by omega⟩) =
          q.toRibbonGraph.edgeOf ⟨0, by omega⟩ := by
        rw [← q.toRibbonGraph_edgeRev]; exact q.toRibbonGraph.edgeOf_edgeRev ⟨0, by omega⟩
      rw [hrev]; exact Finset.mem_insert_self _ _
    have heIn0 : (eIn ⟨0, by omega⟩).1 = ⟨0, by omega⟩ := Fin.ext (Nat.eq_zero_of_le_zero (by
      have h1 : eIn ⟨0, by omega⟩ ≤ eIn (eIn.symm ⟨⟨0, by omega⟩, h0m⟩) :=
        eIn.map_rel_iff.mpr (Fin.zero_le _)
      rw [OrderIso.apply_symm_apply] at h1; exact h1))
    have heIn1 : (eIn ⟨1, by omega⟩).1 = ⟨1, by omega⟩ := by
      have hlt : (eIn ⟨0, by omega⟩).1.1 < (eIn ⟨1, by omega⟩).1.1 :=
        eIn.strictMono (Fin.lt_def.mpr (by dsimp only; omega))
      rw [heIn0] at hlt
      have hne0 : eIn.symm ⟨⟨1, by omega⟩, h1m⟩ ≠ ⟨0, by omega⟩ := fun h ↦ by
        have h1 := congrArg (fun x ↦ (eIn x).1.1) h
        rw [OrderIso.apply_symm_apply, heIn0] at h1
        dsimp only at h1; omega
      have hle : (eIn ⟨1, by omega⟩).1.1 ≤ (⟨1, by omega⟩ : Fin (2 * (m + 1))).1 := by
        have h1 : (⟨1, by omega⟩ : Fin (2 * (E.card + 1))) ≤ eIn.symm ⟨⟨1, by omega⟩, h1m⟩ :=
          Fin.le_def.mpr (Nat.one_le_iff_ne_zero.mpr fun h ↦ hne0 (Fin.ext h))
        have h2 := eIn.map_rel_iff.mpr h1
        rwa [OrderIso.apply_symm_apply] at h2
      exact Fin.ext (Nat.le_antisymm hle hlt)
    have hqIn0 : qIn.val ⟨0, by omega⟩ = finRotate (2 * (E.card + 1)) ⟨0, by omega⟩ := by
      have hr0 : finRotate (2 * (E.card + 1)) ⟨0, by omega⟩ = ⟨1, by omega⟩ := Fin.ext (by
        change (finRotate ((2 * E.card + 1) + 1) ⟨0, by omega⟩).1 = 1
        exact coe_finRotate_of_ne_last (n := 2 * E.card + 1) (by simp [Fin.ext_iff, Fin.last]))
      rw [hr0]; apply eIn.injective; apply Subtype.ext; rw [subMatchingOfSet_val, heIn0, heIn1, hq0]
    have hscale := hw qIn ⟨0, by omega⟩ hqIn0
    let Sdel : Finset (Fin (2 * (E.card + 1))) :=
      (Finset.univ.erase ⟨0, by omega⟩).erase (qIn.val ⟨0, by omega⟩)
    have hcard_del : Sdel.card = 2 * E.card := by
      have hne := qIn.apply_ne ⟨0, by omega⟩; simp [Sdel, Finset.card_erase_of_mem]; omega
    have hinv_del : ∀ x ∈ Sdel, qIn.val x ∈ Sdel := fun x hx ↦ by
      simp only [Sdel, Finset.mem_erase, Finset.mem_univ, and_true] at hx ⊢
      exact ⟨fun h ↦ hx.2 (qIn.val.injective h), fun h ↦ hx.1 (qIn.apply_eq_of_apply_eq h).symm⟩
    have hdel_eq : subMatchingOfSet qIn Sdel hcard_del hinv_del = subMatchingEdge q E := by
      let eDel := Sdel.orderIsoOfFin hcard_del
      let eOut := (edgeDarts q E).orderIsoOfFin (card_edgeDarts q E)
      have hshift : ∀ j : Fin (2 * E.card), (eDel j).1.1 = j.1 + 2 := fun j ↦ by
        have hr0 : (qIn.val ⟨0, by omega⟩).1 = 1 := by
          rw [hqIn0]; change (finRotate ((2 * E.card + 1) + 1) ⟨0, by omega⟩).1 = 1
          exact coe_finRotate_of_ne_last (n := 2 * E.card + 1) (by simp [Fin.ext_iff, Fin.last])
        let f : Fin (2 * E.card) → ↥Sdel := fun t ↦ ⟨⟨t.1 + 2, by omega⟩, by
          simp only [Sdel, Finset.mem_erase, Finset.mem_univ, and_true]
          exact ⟨fun h ↦ by have h' := congrArg Fin.val h; rw [hr0] at h'; dsimp only at h'; omega,
            fun h ↦ by have h' := congrArg Fin.val h; dsimp only at h'; omega⟩⟩
        exact congrArg Fin.val (finset_orderIsoOfFin_eq_of_strictMono hcard_del f
          (fun _ _ h ↦ by
            simp only [f, Subtype.mk_lt_mk, Fin.lt_def]; exact Nat.add_lt_add_right h 2) j)
      have heOut : ∀ j : Fin (2 * E.card), (eOut j).1 = (eIn ⟨j.1 + 2, by omega⟩).1 := fun j ↦ by
        let f : Fin (2 * E.card) → ↥(edgeDarts q E) := fun t ↦ ⟨(eIn ⟨t.1 + 2, by omega⟩).1, by
          have hm := (mem_edgeDarts_iff q (insert e0 E) _).mp (eIn ⟨t.1 + 2, by omega⟩).2
          rcases Finset.mem_insert.mp hm with h0 | hok
          · exfalso; rcases (q.toRibbonGraph.edgeOf_eq_edgeOf_iff).mp h0 with h0' | h1'
            · have := eIn.injective (Subtype.ext (h0'.trans heIn0.symm)); simp at this
            · have : q.toRibbonGraph.edgeRev ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
                rw [q.toRibbonGraph_edgeRev]; exact hq0
              rw [this] at h1'
              have := eIn.injective (Subtype.ext (h1'.trans heIn1.symm)); simp at this
          · exact (mem_edgeDarts_iff q E _).mpr hok⟩
        exact finset_orderIsoOfFin_eq_of_strictMono (card_edgeDarts q E) f
          (fun _ _ h ↦ eIn.strictMono (Fin.lt_def.mpr (Nat.add_lt_add_right (Fin.lt_def.mp h) 2))) j
      apply Subtype.ext; ext j
      have hv1 := subMatchingOfSet_val qIn Sdel hcard_del hinv_del j
      have h1 : (eIn ⟨(eDel ((subMatchingOfSet qIn Sdel hcard_del hinv_del).val j)).1.1,
          by omega⟩).1 = q.val (eIn ⟨j.1 + 2, by omega⟩).1 := by
        have hidx : (⟨(eDel ((subMatchingOfSet qIn Sdel hcard_del hinv_del).val j)).1.1,
            by omega⟩ : Fin (2 * (E.card + 1))) = qIn.val (eDel j).1 :=
          Fin.ext (congrArg Fin.val hv1)
        rw [hidx, show (eDel j).1 = ⟨j.1 + 2, by omega⟩ from Fin.ext (hshift j)]
        exact subMatchingOfSet_val q (edgeDarts q (insert e0 E))
          (by rw [card_edgeDarts, hcard_in]) (fun _ ↦ edgeDarts_inv q _) ⟨j.1 + 2, by omega⟩
      have h2 : (eOut ((subMatchingOfSet qIn Sdel hcard_del hinv_del).val j)).1 =
          (eOut ((subMatchingEdge q E).val j)).1 := by
        rw [heOut, subMatchingEdge_val q E j, heOut j, ← h1]
        exact congrArg (fun x ↦ (eIn x).1) (Fin.ext (hshift _).symm)
      exact congrArg Fin.val (eOut.injective (Subtype.ext h2))
    have hcast : w (insert e0 E).card (Combinatorics.ChordDiagram.mk
        (subMatchingEdge q (insert e0 E))) =
        w (E.card + 1) (Combinatorics.ChordDiagram.mk qIn) := by
      have h : ∀ (k : ℕ) (hk : k = E.card + 1) (hc : (edgeDarts q (insert e0 E)).card = 2 * k),
          w k (Combinatorics.ChordDiagram.mk (subMatchingOfSet q (edgeDarts q (insert e0 E)) hc
            (fun _ ↦ edgeDarts_inv q _))) = w (E.card + 1) (Combinatorics.ChordDiagram.mk qIn) := by
        rintro k rfl hc; rfl
      rw [subMatchingEdge_def]; exact h _ hcard_in (card_edgeDarts q (insert e0 E))
    dsimp only [ePair, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr]
    rw [hcast, hscale, hdel_eq, hcard_in]
    rw [show m + 1 - E.card = (m + 1 - (E.card + 1)) + 1 by omega, pow_succ]; ring

/-- **Four-term (`4T`) preservation:** if every `w k` satisfies `4T`, then `deframeExpFun c w n`
satisfies `4T` for every `c : R` and every `n : ℕ`. -/
theorem deframeExpFun_satisfiesFourTerm {R : Type*} [CommRing R] (c : R)
    (w : ∀ k : ℕ, Combinatorics.WeightSystem k R) (n : ℕ) :
    Combinatorics.SatisfiesFourTerm (deframeExpFun c (fun k ↦ (w k).1) n) := by
  intro c₁ c₂ c₃ c₄ h; rw [Combinatorics.isFourTermTuple_def] at h
  obtain ⟨m, rfl, cfg, rfl, rfl, rfl, rfl⟩ := h
  let pm := Combinatorics.FourTermConfig.modelMatching cfg.matching
  -- Uniformly index chord subsets across idx : Fin 4 via (b0, b1, Ebg)
  let mkD (b0 b1 : Bool) (Ebg : Finset cfg.matching.toRibbonGraph.Edge) :
      Finset (Combinatorics.FourTermConfig.ModelDart m) :=
    (if b0 then {none, some (Sum.inl 0)} else ∅) ∪
    (if b1 then {some (Sum.inl 1), some (Sum.inl 2)} else ∅) ∪
    (edgeDarts cfg.matching Ebg).image (fun u ↦ some (Sum.inr u))
  have hmk_inv : ∀ b0 b1 Ebg d, d ∈ mkD b0 b1 Ebg → pm.val d ∈ mkD b0 b1 Ebg := by
    intro b0 b1 Ebg d hd; simp only [mkD, Finset.mem_union, Finset.mem_image] at hd ⊢
    rcases hd with (h0 | h1) | ⟨u, hu, rfl⟩
    · left; left; cases b0
      · simp at h0
      · simp only [↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at h0 ⊢
        rcases h0 with rfl | rfl <;>
          simp [pm, Combinatorics.FourTermConfig.modelMatching_none,
            Combinatorics.FourTermConfig.modelMatching_inl_zero]
    · left; right; cases b1
      · simp at h1
      · simp only [↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at h1 ⊢
        rcases h1 with rfl | rfl <;>
          simp [pm, Combinatorics.FourTermConfig.modelMatching_inl_one,
            Combinatorics.FourTermConfig.modelMatching_inl_two]
    · right; exact ⟨cfg.matching.val u, edgeDarts_inv cfg.matching Ebg hu,
        (Combinatorics.FourTermConfig.modelMatching_inr cfg.matching u).symm⟩
  -- For each idx, build the bijection between (Bool × Bool × Finset Edge) and Finset (diagram
  -- idx).Edge
  let toE (idx : Fin 4) (t : (Bool × Bool) × Finset cfg.matching.toRibbonGraph.Edge) :
      Finset (cfg.diagram idx).toRibbonGraph.Edge :=
    (Finset.univ.filter fun i : Fin (2 * (m + 2)) ↦
      cfg.dartEquiv idx i ∈ mkD t.1.1 t.1.2 t.2).image
        (fun i : Fin (2 * (m + 2)) ↦ (cfg.diagram idx).toRibbonGraph.edgeOf i)
  have htoE_darts : ∀ idx t, edgeDarts (cfg.diagram idx) (toE idx t) =
      Finset.univ.filter fun i : Fin (2 * (m + 2)) ↦ cfg.dartEquiv idx i ∈ mkD t.1.1 t.1.2 t.2 := by
    intro idx t; ext i
    dsimp only [toE]
    rw [mem_edgeDarts_iff, Finset.mem_image]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hj, hij⟩
      rcases ((cfg.diagram idx).toRibbonGraph.edgeOf_eq_edgeOf_iff (d := j) (d' := i)).mp hij with
        hj_eq | hji
      · rw [hj_eq] at hj; exact hj
      · have hrev : (cfg.diagram idx).toRibbonGraph.edgeRev i = (cfg.diagram idx).val i :=
          congrArg (fun f : Equiv.Perm _ ↦ f i) (cfg.diagram idx).toRibbonGraph_edgeRev
        have hval : (cfg.diagram idx).val j = i :=
          (cfg.diagram idx).apply_eq_of_apply_eq (hrev ▸ hji.symm)
        have := (cfg.diagram_val_eq_iff idx j i).mp hval
        rw [← this]; exact hmk_inv _ _ _ _ hj
    · intro hi; exact ⟨i, hi, rfl⟩
  have htoE_card : ∀ idx t, (toE idx t).card =
      (if t.1.1 then 1 else 0) + (if t.1.2 then 1 else 0) + t.2.card := fun idx ⟨⟨b0, b1⟩, Ebg⟩ ↦ by
    have h1 := card_edgeDarts (cfg.diagram idx) (toE idx ((b0, b1), Ebg))
    rw [htoE_darts] at h1
    have hfilt : (Finset.univ.filter fun i : Fin (2 * (m + 2)) ↦
        cfg.dartEquiv idx i ∈ mkD b0 b1 Ebg).card = (mkD b0 b1 Ebg).card := by
      have : Finset.univ.filter (fun i ↦ cfg.dartEquiv idx i ∈ mkD b0 b1 Ebg) =
          (mkD b0 b1 Ebg).image (cfg.dartEquiv idx).symm := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun h ↦ ⟨cfg.dartEquiv idx i, h, Equiv.symm_apply_apply _ _⟩,
          fun ⟨d, hd, hdi⟩ ↦ hdi ▸ by
            rw [Equiv.apply_symm_apply]; exact hd⟩
      rw [this, Finset.card_image_of_injective _ (cfg.dartEquiv idx).symm.injective]
    have hmkc : (mkD b0 b1 Ebg).card =
      2 * ((if b0 then 1 else 0) + (if b1 then 1 else 0) + Ebg.card) := by
      have hd1 : Disjoint (if b0 then ({none,
        some (Sum.inl 0)} : Finset (Combinatorics.FourTermConfig.ModelDart m)) else ∅)
          (if b1 then {some (Sum.inl 1), some (Sum.inl 2)} else ∅) := by
        cases b0 <;> cases b1 <;> simp [Finset.disjoint_left]
      have hd2 : Disjoint ((if b0 then ({none,
        some (Sum.inl 0)} : Finset (Combinatorics.FourTermConfig.ModelDart m)) else ∅) ∪
          (if b1 then {some (Sum.inl 1), some (Sum.inl 2)} else ∅))
          ((edgeDarts cfg.matching Ebg).image (fun u ↦ some (Sum.inr u))) := by
        rw [Finset.disjoint_left]; intro d hd h2; rcases Finset.mem_image.mp h2 with ⟨_, _, rfl⟩
        cases b0 <;> cases b1 <;> simp at hd
      dsimp only [mkD]
      rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
        Finset.card_image_of_injective _ (fun _ _ h ↦ by injection h with h'; injection h'),
        card_edgeDarts cfg.matching Ebg]
      cases b0 <;> cases b1 <;> simp <;> omega
    rw [hfilt, hmkc] at h1; dsimp only; omega
  have htoE_bij : ∀ idx, Function.Bijective (toE idx) := fun idx ↦ by
    have hnot0 : ∀ (u : Fin (2 * m)) (b : Bool),
        (some (Sum.inr u) : Combinatorics.FourTermConfig.ModelDart m) ∉ (if b then ({none,
          some (Sum.inl 0)} : Finset (Combinatorics.FourTermConfig.ModelDart m)) else ∅) := by
      rintro u (_ | _) <;> simp
    have hnot1 : ∀ (u : Fin (2 * m)) (b : Bool),
        (some (Sum.inr u) : Combinatorics.FourTermConfig.ModelDart m) ∉
          (if b then ({some (Sum.inl 1), some (Sum.inl 2)} :
            Finset (Combinatorics.FourTermConfig.ModelDart m)) else ∅) := by
      rintro u (_ | _) <;> simp
    refine ⟨fun ⟨⟨a0, a1⟩, Ea⟩ ⟨⟨b0, b1⟩, Eb⟩ heq ↦ ?_, fun E ↦ ?_⟩
    · have hd : mkD a0 a1 Ea = mkD b0 b1 Eb := by
        have h1 : edgeDarts (cfg.diagram idx) (toE idx ((a0, a1), Ea)) =
            edgeDarts (cfg.diagram idx) (toE idx ((b0, b1), Eb)) := by rw [heq]
        rw [htoE_darts, htoE_darts] at h1
        ext d; have := congrArg (fun S ↦ (cfg.dartEquiv idx).symm d ∈ S) h1
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply] at this
        exact iff_of_eq this
      have ha0 : a0 = b0 := by
        have := congrArg (fun S ↦ (none : Combinatorics.FourTermConfig.ModelDart m) ∈ S) hd
        dsimp only [mkD] at this; cases a0 <;> cases b0 <;> try rfl
        · cases a1 <;> cases b1 <;> simp at this
        · cases a1 <;> cases b1 <;> simp at this
      have ha1 : a1 = b1 := by
        have := congrArg (fun S ↦
          (some (Sum.inl 1) : Combinatorics.FourTermConfig.ModelDart m) ∈ S) hd
        dsimp only [mkD] at this; cases a1 <;> cases b1 <;> try rfl
        · cases a0 <;> cases b0 <;> simp at this
        · cases a0 <;> cases b0 <;> simp at this
      subst ha0 ha1
      have hE : Ea = Eb := by
        ext e; obtain ⟨u, rfl⟩ := cfg.matching.toRibbonGraph.edgeOf_surjective e
        let u₀ : Fin (2 * m) := u
        have hmem := congrArg (fun S ↦
          (some (Sum.inr u₀) : Combinatorics.FourTermConfig.ModelDart m) ∈ S) hd
        dsimp only [mkD] at hmem
        simp only [Finset.mem_union, Finset.mem_image, hnot0 u₀, hnot1 u₀, false_or,
          eq_iff_iff] at hmem
        have hiff : u₀ ∈ edgeDarts cfg.matching Ea ↔ u₀ ∈ edgeDarts cfg.matching Eb := by
          simpa using hmem
        rw [mem_edgeDarts_iff, mem_edgeDarts_iff] at hiff; exact hiff
      subst hE; rfl
    · let D := (edgeDarts (cfg.diagram idx) E).image (cfg.dartEquiv idx)
      let b0 := decide ((none : Combinatorics.FourTermConfig.ModelDart m) ∈ D)
      let b1 := decide ((some (Sum.inl 1) : Combinatorics.FourTermConfig.ModelDart m) ∈ D)
      let Ebg : Finset cfg.matching.toRibbonGraph.Edge :=
        (Finset.univ.filter fun u : Fin (2 * m) ↦ some (Sum.inr u) ∈ D).image
          (fun u : Fin (2 * m) ↦ cfg.matching.toRibbonGraph.edgeOf u)
      refine ⟨((b0, b1), Ebg), ?_⟩
      have hD_inv : ∀ d ∈ D, pm.val d ∈ D := fun d hd ↦ by
        rcases Finset.mem_image.mp hd with ⟨i, hi, rfl⟩
        exact Finset.mem_image.mpr ⟨(cfg.diagram idx).val i, edgeDarts_inv _ _ hi,
          ((cfg.diagram_val_eq_iff idx i _).mp rfl).symm⟩
      have hD_eq : mkD b0 b1 Ebg = D := by
        have hb0_iff : b0 = true ↔ (none : Combinatorics.FourTermConfig.ModelDart m) ∈ D :=
          iff_of_eq decide_eq_true_eq
        have hb1_iff : b1 = true ↔
            (some (Sum.inl 1) : Combinatorics.FourTermConfig.ModelDart m) ∈ D :=
          iff_of_eq decide_eq_true_eq
        ext d; rcases d with _ | (r | u)
        · have hn : (none : Combinatorics.FourTermConfig.ModelDart m) ∈ mkD b0 b1 Ebg ↔
              b0 = true := by dsimp only [mkD]; cases b0 <;> cases b1 <;> simp
          exact hn.trans hb0_iff
        · fin_cases r
          · have h0m : (some (Sum.inl 0) : Combinatorics.FourTermConfig.ModelDart m) ∈
                mkD b0 b1 Ebg ↔ b0 = true := by dsimp only [mkD]; cases b0 <;> cases b1 <;> simp
            refine h0m.trans (hb0_iff.trans ⟨fun h ↦ ?_, fun h ↦ ?_⟩)
            · have := hD_inv none h; rwa [Combinatorics.FourTermConfig.modelMatching_none] at this
            · have := hD_inv (some (Sum.inl 0)) h
              rwa [Combinatorics.FourTermConfig.modelMatching_inl_zero] at this
          · have h1m : (some (Sum.inl 1) : Combinatorics.FourTermConfig.ModelDart m) ∈
                mkD b0 b1 Ebg ↔ b1 = true := by dsimp only [mkD]; cases b0 <;> cases b1 <;> simp
            exact h1m.trans hb1_iff
          · have h2m : (some (Sum.inl 2) : Combinatorics.FourTermConfig.ModelDart m) ∈
                mkD b0 b1 Ebg ↔ b1 = true := by dsimp only [mkD]; cases b0 <;> cases b1 <;> simp
            refine h2m.trans (hb1_iff.trans ⟨fun h ↦ ?_, fun h ↦ ?_⟩)
            · have := hD_inv (some (Sum.inl 1)) h
              rwa [Combinatorics.FourTermConfig.modelMatching_inl_one] at this
            · have := hD_inv (some (Sum.inl 2)) h
              rwa [Combinatorics.FourTermConfig.modelMatching_inl_two] at this
        · let u₀ : Fin (2 * m) := u
          change (some (Sum.inr u₀) : Combinatorics.FourTermConfig.ModelDart m) ∈
              mkD b0 b1 Ebg ↔ some (Sum.inr u₀) ∈ D
          dsimp only [mkD]; simp only [Finset.mem_union, Finset.mem_image, hnot0 u₀, hnot1 u₀,
            false_or]
          constructor
          · rintro ⟨v, hv, hvu⟩
            injection hvu with h'; injection h' with h''; subst h''
            rw [mem_edgeDarts_iff] at hv; dsimp only [Ebg] at hv; rw [Finset.mem_image] at hv
            rcases hv with ⟨w, hw, hvw⟩; rw [Finset.mem_filter] at hw
            rcases (cfg.matching.toRibbonGraph.edgeOf_eq_edgeOf_iff (d := w) (d' := u₀)).mp
                hvw with hw_eq | hvw'
            · rw [hw_eq] at hw; exact hw.2
            · have hrev : cfg.matching.toRibbonGraph.edgeRev u₀ = cfg.matching.val u₀ :=
                congrArg (fun f : Equiv.Perm _ ↦ f u₀) cfg.matching.toRibbonGraph_edgeRev
              have hinv := hD_inv _ hw.2
              have hmw : cfg.matching.val w = u₀ := by
                rw [hvw', hrev, cfg.matching.apply_apply]
              rwa [Combinatorics.FourTermConfig.modelMatching_inr, hmw] at hinv
          · intro hu; refine ⟨u₀, ?_, rfl⟩
            rw [mem_edgeDarts_iff]; dsimp only [Ebg]
            exact Finset.mem_image.mpr ⟨u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, rfl⟩
      ext e; obtain ⟨i, rfl⟩ := (cfg.diagram idx).toRibbonGraph.edgeOf_surjective e
      let i₀ : Fin (2 * (m + 2)) := i
      have h1 : i₀ ∈ edgeDarts (cfg.diagram idx) (toE idx ((b0, b1), Ebg)) ↔
          i₀ ∈ edgeDarts (cfg.diagram idx) E := by
        rw [htoE_darts, hD_eq]
        simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun ⟨j, hj, hji⟩ ↦ (cfg.dartEquiv idx).injective hji ▸ hj,
          fun hi ↦ ⟨i₀, hi, rfl⟩⟩
      rw [mem_edgeDarts_iff, mem_edgeDarts_iff] at h1
      exact h1
  have hrew : ∀ idx : Fin 4, deframeExpFun c (fun k ↦ (w k).1) (m + 2) (cfg.chordDiagram idx) =
      ∑ t : (Bool × Bool) × Finset cfg.matching.toRibbonGraph.Edge, (-c) ^ (m +
        2 - (toE idx t).card)
        * (w (toE idx t).card).1 (Combinatorics.ChordDiagram.mk
          (subMatchingEdge (cfg.diagram idx) (toE idx t))) := fun idx ↦ by
    rw [cfg.chordDiagram_def, deframeExpFun_mk,
      ← Equiv.sum_comp (Equiv.ofBijective (toE idx) (htoE_bij idx))]; rfl
  change deframeExpFun c (fun k ↦ (w k).1) (m + 2) (cfg.chordDiagram 0) -
    deframeExpFun c (fun k ↦ (w k).1) (m + 2) (cfg.chordDiagram 1) +
    deframeExpFun c (fun k ↦ (w k).1) (m + 2) (cfg.chordDiagram 2) -
    deframeExpFun c (fun k ↦ (w k).1) (m + 2) (cfg.chordDiagram 3) = 0
  rw [hrew 0, hrew 1, hrew 2, hrew 3]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun ⟨⟨b0, b1⟩, Ebg⟩ _ ↦ ?_
  let D := mkD b0 b1 Ebg; let k := (if b0 then 1 else 0) + (if b1 then 1 else 0) + Ebg.card
  let filtList (idx : Fin 4) : List (Combinatorics.FourTermConfig.ModelDart m) :=
    (cfg.dartList idx).filter (fun d ↦ decide (d ∈ D))
  have hfilt_eq : ∀ idx : Fin 4,
      let S := edgeDarts (cfg.diagram idx) (toE idx ((b0, b1), Ebg))
      let e := S.orderIsoOfFin (by rw [card_edgeDarts, htoE_card])
      (List.finRange (2 * k)).map (fun j ↦ cfg.dartEquiv idx (e j).1) = filtList idx := by
    intro idx S e
    have hmap : cfg.dartList idx = (List.finRange (2 * (m + 2))).map (cfg.dartEquiv idx) :=
      List.ext_getElem (by simp [cfg.length_dartList]) fun j hj _ ↦ by simp [cfg.dartEquiv_apply]
    have hfin : ((List.finRange (2 * (m + 2))).filter (fun i ↦ decide (cfg.dartEquiv idx i ∈ D))) =
        (List.finRange (2 * k)).map (fun j ↦ (e j).1) := by
      let L1 := (List.finRange (2 * (m + 2))).filter (fun i ↦ decide (cfg.dartEquiv idx i ∈ D))
      let L2 := (List.finRange (2 * k)).map (fun j ↦ (e j).1)
      have hsorted1 : L1.Pairwise (· < ·) := (List.pairwise_lt_finRange _).filter _
      have hsorted2 : L2.Pairwise (· < ·) :=
        (List.pairwise_lt_finRange _).map _ fun _ _ h ↦ e.strictMono h
      have hmem : ∀ x, x ∈ L1 ↔ x ∈ L2 := fun x ↦ by
        simp only [L1, L2, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
          List.mem_map]
        refine ⟨fun hx ↦ ?_, fun ⟨j, hj_eq⟩ ↦ ?_⟩
        · have hxS : x ∈ S := by
            dsimp only [S]; rw [htoE_darts]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
          exact ⟨e.symm ⟨x, hxS⟩, by simp⟩
        · have hj' : x ∈ edgeDarts (cfg.diagram idx) (toE idx ((b0, b1), Ebg)) := hj_eq ▸ (e j).2
          rw [htoE_darts] at hj'; exact (Finset.mem_filter.mp hj').2
      exact hsorted1.eq_of_mem_iff hsorted2 hmem
    dsimp only [filtList]; rw [hmap, List.filter_map, Function.comp_def, hfin, List.map_map]; rfl
  have hcast_term : ∀ idx : Fin 4,
      (-c) ^ (m + 2 - (toE idx ((b0, b1), Ebg)).card) * (w (toE idx ((b0, b1), Ebg)).card).1
        (Combinatorics.ChordDiagram.mk (subMatchingEdge (cfg.diagram idx) (toE idx ((b0, b1),
          Ebg)))) = (-c) ^ (m + 2 - k) * (w k).1 (Combinatorics.ChordDiagram.mk (subMatchingOfSet
        (cfg.diagram idx) (edgeDarts (cfg.diagram idx) (toE idx ((b0, b1), Ebg)))
        (by rw [card_edgeDarts, htoE_card]) (fun _ ↦ edgeDarts_inv _ _))) := by
    intro idx; have hcard_eq : (toE idx ((b0, b1), Ebg)).card = k := htoE_card idx ((b0, b1), Ebg)
    have hsub : ∀ (r : ℕ) (hr : r =
      k) (hc : (edgeDarts (cfg.diagram idx) (toE idx ((b0, b1), Ebg))).card = 2 * r),
        (w r).1 (Combinatorics.ChordDiagram.mk (subMatchingOfSet (cfg.diagram idx)
          (edgeDarts (cfg.diagram idx) (toE idx ((b0, b1), Ebg))) hc (fun _ ↦ edgeDarts_inv _ _))) =
        (w k).1 (Combinatorics.ChordDiagram.mk (subMatchingOfSet (cfg.diagram idx)
          (edgeDarts (cfg.diagram idx) (toE idx ((b0, b1), Ebg)))
          (by rw [card_edgeDarts, htoE_card]) (fun _ ↦ edgeDarts_inv _ _))) := by
      rintro r rfl hc; rfl
    rw [subMatchingEdge_def]; congr 1
    · rw [hcard_eq]
    · exact hsub _ hcard_eq _
  rw [hcast_term 0, hcast_term 1, hcast_term 2, hcast_term 3]
  have hsame : ∀ idx₁ idx₂ : Fin 4, filtList idx₁ = filtList idx₂ →
      subMatchingOfSet (cfg.diagram idx₁) (edgeDarts (cfg.diagram idx₁) (toE idx₁ ((b0, b1), Ebg)))
        (by rw [card_edgeDarts, htoE_card]) (fun _ ↦ edgeDarts_inv _ _) =
      subMatchingOfSet (cfg.diagram idx₂) (edgeDarts (cfg.diagram idx₂) (toE idx₂ ((b0, b1), Ebg)))
        (by rw [card_edgeDarts, htoE_card]) (fun _ ↦ edgeDarts_inv _ _) := by
    intro idx₁ idx₂ hfeq
    have hget : ∀ j : Fin (2 * k),
        cfg.dartEquiv idx₁ (((edgeDarts (cfg.diagram idx₁) (toE idx₁ ((b0, b1), Ebg))).orderIsoOfFin
          (by rw [card_edgeDarts, htoE_card])) j).1 =
        cfg.dartEquiv idx₂ (((edgeDarts (cfg.diagram idx₂) (toE idx₂ ((b0, b1), Ebg))).orderIsoOfFin
          (by rw [card_edgeDarts, htoE_card])) j).1 := fun j ↦ by
      have h1 := hfilt_eq idx₁; have h2 := hfilt_eq idx₂
      have hm := h1.trans (hfeq.trans h2.symm)
      have := congrArg (fun L ↦ L[j.1]?) hm
      simpa [List.getElem?_map, j.2] using this
    apply Subtype.ext; ext j
    let S1 := edgeDarts (cfg.diagram idx₁) (toE idx₁ ((b0, b1), Ebg))
    let S2 := edgeDarts (cfg.diagram idx₂) (toE idx₂ ((b0, b1), Ebg))
    let e1 := S1.orderIsoOfFin (by rw [card_edgeDarts, htoE_card])
    let e2 := S2.orderIsoOfFin (by rw [card_edgeDarts, htoE_card])
    let p1 := subMatchingOfSet (cfg.diagram idx₁) S1 (by rw [card_edgeDarts, htoE_card])
      (fun _ ↦ edgeDarts_inv _ _)
    let p2 := subMatchingOfSet (cfg.diagram idx₂) S2 (by rw [card_edgeDarts, htoE_card])
      (fun _ ↦ edgeDarts_inv _ _)
    have hv1 := subMatchingOfSet_val (cfg.diagram idx₁) S1 (by rw [card_edgeDarts, htoE_card])
      (fun _ ↦ edgeDarts_inv _ _) j
    have hv2 := subMatchingOfSet_val (cfg.diagram idx₂) S2 (by rw [card_edgeDarts, htoE_card])
      (fun _ ↦ edgeDarts_inv _ _) j
    have hm1 : pm.val (cfg.dartEquiv idx₁ (e1 j).1) = cfg.dartEquiv idx₁ (e1 (p1.val j)).1 := by
      rw [hv1]; exact (cfg.diagram_val_eq_iff idx₁ _ _).mp rfl
    have hm2 : pm.val (cfg.dartEquiv idx₂ (e2 j).1) = cfg.dartEquiv idx₂ (e2 (p2.val j)).1 := by
      rw [hv2]; exact (cfg.diagram_val_eq_iff idx₂ _ _).mp rfl
    rw [hget j, hm2, ← hget] at hm1
    exact congrArg Fin.val (e1.injective (Subtype.ext ((cfg.dartEquiv idx₁).injective hm1.symm)))
  cases b0
  · have hfn : decide ((none : Combinatorics.FourTermConfig.ModelDart m) ∈ D) = false :=
      decide_eq_false (by cases b1 <;> simp [D, mkD])
    have h01 : filtList 0 = filtList 1 := by
      dsimp only [filtList]; rw [fourTermConfig_dartList_zero, fourTermConfig_dartList_one]
      simp only [List.filter_append, List.filter_cons, List.filter_nil, hfn, Bool.false_eq_true,
        ↓reduceIte]
    have h02 : filtList 0 = filtList 2 := by
      dsimp only [filtList]; rw [fourTermConfig_dartList_zero, fourTermConfig_dartList_two]
      simp only [List.filter_append, List.filter_cons, List.filter_nil, hfn, Bool.false_eq_true,
        ↓reduceIte]
    have h03 : filtList 0 = filtList 3 := by
      dsimp only [filtList]; rw [fourTermConfig_dartList_zero, fourTermConfig_dartList_three]
      simp only [List.filter_append, List.filter_cons, List.filter_nil, hfn, Bool.false_eq_true,
        ↓reduceIte]
    rw [← hsame 0 1 h01, ← hsame 0 2 h02, ← hsame 0 3 h03]; ring
  · cases b1
    · have hf1 : decide ((some (Sum.inl 1) : Combinatorics.FourTermConfig.ModelDart m) ∈ D) =
          false := decide_eq_false (by simp [D, mkD])
      have hf2 : decide ((some (Sum.inl 2) : Combinatorics.FourTermConfig.ModelDart m) ∈ D) =
          false := decide_eq_false (by simp [D, mkD])
      have h01 : filtList 0 = filtList 1 := by
        dsimp only [filtList]; rw [fourTermConfig_dartList_zero, fourTermConfig_dartList_one]
        simp only [List.filter_append, List.filter_cons, List.filter_nil, hf1, Bool.false_eq_true,
          ↓reduceIte]
      have h23 : filtList 2 = filtList 3 := by
        dsimp only [filtList]; rw [fourTermConfig_dartList_two, fourTermConfig_dartList_three]
        simp only [List.filter_append, List.filter_cons, List.filter_nil, hf2, Bool.false_eq_true,
          ↓reduceIte]
      rw [hsame 0 1 h01, hsame 2 3 h23]; ring
    · -- Both active chords are in D: induces a smaller FourTermConfig of degree Ebg.card!
      have hsum := cfg.sum_eq
      let eBg := (edgeDarts cfg.matching Ebg).orderIsoOfFin (card_edgeDarts cfg.matching Ebg)
      let a' := ((List.finRange cfg.a).filter fun i ↦
        decide ((⟨i.1, by omega⟩ : Fin (2 * m)) ∈ edgeDarts cfg.matching Ebg)).length
      let b' := ((List.finRange cfg.b).filter fun i ↦
        decide ((⟨cfg.a + i.1, by omega⟩ : Fin (2 * m)) ∈ edgeDarts cfg.matching Ebg)).length
      let c' := ((List.finRange cfg.c).filter fun i ↦
        decide ((⟨cfg.a + cfg.b + i.1, by omega⟩ : Fin (2 * m)) ∈
          edgeDarts cfg.matching Ebg)).length
      have hsum_bg : a' + b' + c' = 2 * Ebg.card := by
        have hpart : (List.finRange (2 * m)) =
            ((List.finRange cfg.a).map fun i ↦ (⟨i.1, by omega⟩ : Fin (2 * m))) ++
            ((List.finRange cfg.b).map fun i ↦ (⟨cfg.a + i.1, by omega⟩ : Fin (2 * m))) ++
            ((List.finRange cfg.c).map fun i ↦ (⟨cfg.a + cfg.b + i.1, by omega⟩ :
              Fin (2 * m))) := by
          apply List.ext_getElem
          · simp only [List.length_finRange, List.length_append, List.length_map]; exact hsum.symm
          · intro j hj _; simp only [List.getElem_finRange]
            by_cases h1 : j < cfg.a
            · rw [List.getElem_append_left (by simp; omega),
                List.getElem_append_left (by simp; omega), List.getElem_map, List.getElem_finRange]
              apply Fin.ext; simp
            · by_cases h2 : j < cfg.a + cfg.b
              · rw [List.getElem_append_left (by simp; omega),
                  List.getElem_append_right (by simp; omega),
                  List.getElem_map, List.getElem_finRange]
                apply Fin.ext; simp; omega
              · rw [List.getElem_append_right (by simp; omega), List.getElem_map,
                  List.getElem_finRange]
                apply Fin.ext; simp; omega
        have hlen_all :=
          congrArg (fun L ↦ (L.filter (fun u ↦
            decide (u ∈ edgeDarts cfg.matching Ebg))).length) hpart
        simp only [List.filter_append, List.length_append, List.filter_map, List.length_map,
          Function.comp_def] at hlen_all
        have hl : ((List.finRange (2 * m)).filter (fun u ↦
            decide (u ∈ edgeDarts cfg.matching Ebg))).length =
            2 * Ebg.card := by
          rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
          have : ((List.finRange (2 * m)).filter (fun u ↦
              decide (u ∈ edgeDarts cfg.matching Ebg))).toFinset =
              edgeDarts cfg.matching Ebg := by ext u; simp
          rw [this, card_edgeDarts]
        omega
      let cfg' : Combinatorics.FourTermConfig Ebg.card :=
        ⟨a', b', c', hsum_bg, subMatchingEdge cfg.matching Ebg⟩
      have hk_eq : k = Ebg.card + 2 := by dsimp only [k]; simp; omega
      let mapDart : Combinatorics.FourTermConfig.ModelDart Ebg.card →
          Combinatorics.FourTermConfig.ModelDart m
        | none => none
        | some (Sum.inl r) => some (Sum.inl r)
        | some (Sum.inr u) => some (Sum.inr (eBg u).1)
      have hmap_inj : Function.Injective mapDart := fun x y hxy ↦ by
        rcases x with _ | (r | u) <;> rcases y with _ | (s | v) <;>
          simp only [mapDart, Option.some.injEq, Sum.inl.injEq, Sum.inr.injEq,
            reduceCtorEq] at hxy
        all_goals first | rfl | (subst hxy; rfl) |
          exact congrArg (some ∘ Sum.inr) (eBg.injective (Subtype.ext hxy))
      have hmap_filt : ∀ idx : Fin 4, (cfg'.dartList idx).map mapDart = filtList idx := by
        intro idx
        have hinD : ∀ (l : List (Fin (2 * m))),
            (l.map fun u ↦ (some (Sum.inr u) : Combinatorics.FourTermConfig.ModelDart m)).filter
              (fun d ↦ decide (d ∈ D)) =
            (l.filter fun u ↦ decide (u ∈ edgeDarts cfg.matching Ebg)).map
              (fun u ↦ some (Sum.inr u)) := fun l ↦ by
          rw [List.filter_map]; congr 1; ext u
          simp [Function.comp_def, D, mkD]
        have hbg_list : ((List.finRange (2 * m)).filter fun u ↦
            decide (u ∈ edgeDarts cfg.matching Ebg)) =
            (List.finRange (2 * Ebg.card)).map (fun j ↦ (eBg j).1) := by
          let L1 := (List.finRange (2 * m)).filter (fun u ↦ decide (u ∈ edgeDarts cfg.matching Ebg))
          let L2 := (List.finRange (2 * Ebg.card)).map (fun j ↦ (eBg j).1)
          have hsorted1 : L1.Pairwise (· < ·) := (List.pairwise_lt_finRange _).filter _
          have hsorted2 : L2.Pairwise (· < ·) :=
            (List.pairwise_lt_finRange _).map _ fun _ _ h ↦ eBg.strictMono h
          have hmem : ∀ x, x ∈ L1 ↔ x ∈ L2 := fun x ↦ by
            simp only [L1, L2, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
              List.mem_map]
            exact ⟨fun hx ↦ ⟨eBg.symm ⟨x, hx⟩, by simp⟩, fun ⟨j, hj⟩ ↦ hj ▸ (eBg j).2⟩
          exact hsorted1.eq_of_mem_iff hsorted2 hmem
        have hpre_fn : ∀ (s : ℕ) (_ : s ≤ 2 * m), (List.finRange (2 * m)).take s =
            (List.finRange s).map fun i ↦ (⟨i.1, by omega⟩ : Fin (2 * m)) := fun s _ ↦
          List.ext_getElem (by simp; omega) fun j hj _ ↦ by apply Fin.ext; simp
        have htake_fn : ∀ (s len : ℕ) (_ : s + len ≤ 2 * m),
            (List.finRange (2 * m)).take (s + len) = (List.finRange (2 * m)).take s ++
              (List.finRange len).map fun i ↦ (⟨s + i.1, by omega⟩ : Fin (2 * m)) :=
          fun s len _ ↦ List.ext_getElem (by simp; omega) fun j hj _ ↦ by
            by_cases hjs : j < s
            · rw [List.getElem_append_left (by simp; omega)]; apply Fin.ext; simp
            · rw [List.getElem_append_right (by simp; omega)]; apply Fin.ext; simp; omega
        have hpart_f : ∀ (s len : ℕ) (hbound : s + len ≤ 2 * m),
            let seg := (List.finRange len).map fun i ↦ (⟨s + i.1, by omega⟩ : Fin (2 * m))
            let seg' := seg.filter fun u ↦ decide (u ∈ edgeDarts cfg.matching Ebg)
            ∀ (off : ℕ) (hoff : off = ((List.finRange s).filter fun i ↦
              decide ((⟨i.1, by omega⟩ : Fin (2 * m)) ∈ edgeDarts cfg.matching Ebg)).length),
            seg' = (List.finRange seg'.length).map fun i ↦ (eBg ⟨off + i.1, by
              have hlen_le : off + seg'.length ≤ 2 * Ebg.card := by
                have h1 := congrArg (fun L ↦ (L.filter (fun u ↦
                  decide (u ∈ edgeDarts cfg.matching Ebg))).length) (htake_fn s len hbound)
                rw [List.filter_append, List.length_append, hpre_fn s (by omega), List.filter_map,
                  List.length_map] at h1
                have h2 : (((List.finRange (2 * m)).take (s + len)).filter
                    (fun u ↦ decide (u ∈ edgeDarts cfg.matching Ebg))).length ≤
                    ((List.finRange (2 * m)).filter (fun u ↦
                      decide (u ∈ edgeDarts cfg.matching Ebg))).length := by
                  have hspl := (List.take_append_drop (s + len) (List.finRange (2 * m))).symm
                  have := congrArg (fun L ↦ (L.filter (fun u ↦
                    decide (u ∈ edgeDarts cfg.matching Ebg))).length) hspl
                  rw [List.filter_append, List.length_append] at this; omega
                rw [hbg_list, List.length_map, List.length_finRange] at h2
                dsimp only [seg', seg] at h1 ⊢; rw [hoff]
                simp only [Function.comp_def] at h1; omega
              omega⟩).1 := fun s len hbound off hoff ↦ by
          have hspl : List.finRange (2 * m) = ((List.finRange (2 * m)).take s ++
              (List.finRange len).map fun i ↦ (⟨s + i.1, by omega⟩ : Fin (2 * m))) ++
              (List.finRange (2 * m)).drop (s + len) := by
            rw [← htake_fn s len hbound, List.take_append_drop]
          have hf_spl := congrArg (List.filter (fun u ↦
            decide (u ∈ edgeDarts cfg.matching Ebg))) hspl
          rw [hbg_list, List.filter_append, List.filter_append] at hf_spl
          have hlen_pre : (((List.finRange (2 * m)).take s).filter
              (fun u ↦ decide (u ∈ edgeDarts cfg.matching Ebg))).length = off := by
            rw [hpre_fn s (by omega), List.filter_map, List.length_map, hoff]; rfl
          apply List.ext_getElem (by simp)
          intro j hj _
          have hget := congrArg (fun L ↦ L[off + j]?) hf_spl
          have hlt_all : off + j <
              ((List.finRange (2 * Ebg.card)).map (fun t ↦ (eBg t).1)).length := by
            have := congrArg List.length hf_spl
            simp only [List.length_append, hlen_pre] at this; omega
          have hj' : j < (((List.finRange len).map fun i ↦
              (⟨s + i.1, by omega⟩ : Fin (2 * m))).filter
              fun u ↦ decide (u ∈ edgeDarts cfg.matching Ebg)).length := hj
          have hlt_pre : off + j < ((((List.finRange (2 * m)).take s).filter fun u ↦
              decide (u ∈ edgeDarts cfg.matching Ebg)) ++
              (((List.finRange len).map fun i ↦ (⟨s + i.1, by omega⟩ : Fin (2 * m))).filter
                fun u ↦ decide (u ∈ edgeDarts cfg.matching Ebg))).length := by
            rw [List.length_append, hlen_pre]; omega
          rw [List.getElem?_eq_getElem hlt_all, List.getElem?_append_left hlt_pre,
            List.getElem?_append_right (by rw [hlen_pre]; omega), hlen_pre,
            Nat.add_sub_cancel_left, List.getElem?_eq_getElem hj'] at hget
          have hget' := (Option.some.inj hget).symm
          simp only [List.getElem_map, List.getElem_finRange] at hget' ⊢
          exact hget'
        have hc_off : a' + b' = ((List.finRange (cfg.a + cfg.b)).filter fun i ↦
            decide ((⟨i.1, by omega⟩ : Fin (2 * m)) ∈ edgeDarts cfg.matching Ebg)).length := by
          have h1 : (List.finRange (cfg.a + cfg.b)).map
              (fun i ↦ (⟨i.1, by omega⟩ : Fin (2 * m))) =
              ((List.finRange cfg.a).map fun i ↦ (⟨i.1, by omega⟩ : Fin (2 * m))) ++
              ((List.finRange cfg.b).map fun i ↦ (⟨cfg.a + i.1, by omega⟩ : Fin (2 * m))) :=
            List.ext_getElem (by simp) fun j hj _ ↦ by
              by_cases hja : j < cfg.a
              · rw [List.getElem_append_left (by simp; omega)]; apply Fin.ext; simp
              · rw [List.getElem_append_right (by simp; omega)]; apply Fin.ext; simp; omega
          have := congrArg (fun L ↦ (L.filter (fun u ↦
            decide (u ∈ edgeDarts cfg.matching Ebg))).length) h1
          simp only [List.filter_append, List.length_append, List.filter_map, List.length_map,
            Function.comp_def] at this
          exact this.symm
        have hseg_eq : ∀ (s len off len' : ℕ) (hbound : s + len ≤ 2 * m)
            (hoff : off = ((List.finRange s).filter fun i ↦
              decide ((⟨i.1, by omega⟩ : Fin (2 * m)) ∈ edgeDarts cfg.matching Ebg)).length)
            (hlen' : len' = ((List.finRange len).filter fun i ↦
              decide ((⟨s + i.1, by omega⟩ : Fin (2 * m)) ∈ edgeDarts cfg.matching Ebg)).length)
            (hb' : off + len' ≤ 2 * Ebg.card),
            ((List.finRange len').map fun i ↦
              mapDart (some (Sum.inr ⟨off + i.1, by omega⟩))) =
            ((List.finRange len).map fun i ↦ (some (Sum.inr ⟨s + i.1, by omega⟩) :
              Combinatorics.FourTermConfig.ModelDart m)).filter (fun d ↦ decide (d ∈ D)) := by
          intro s len off len' hbound hoff hlen' hb'
          have hseg := hpart_f s len hbound off hoff
          have h1 := hinD ((List.finRange len).map fun i ↦ ⟨s + i.1, by omega⟩)
          rw [hseg] at h1; simp only [List.map_map, Function.comp_def] at h1; rw [h1]
          exact List.ext_getElem (by simp [List.filter_map, hlen', Function.comp_def])
            fun j hj _ ↦ by simp [mapDart]
        have ha_eq : ((List.finRange a').map fun i ↦ mapDart (some (Sum.inr ⟨i.1, by omega⟩))) =
            ((List.finRange cfg.a).map fun i ↦ (some (Sum.inr ⟨i.1, by omega⟩) :
              Combinatorics.FourTermConfig.ModelDart m)).filter (fun d ↦ decide (d ∈ D)) := by
          simpa using hseg_eq 0 cfg.a 0 a' (by omega) (by simp) (by simp [a']) (by omega)
        have hb_eq := hseg_eq cfg.a cfg.b a' b' (by omega) rfl rfl (by omega)
        have hc_eq := hseg_eq (cfg.a + cfg.b) cfg.c (a' + b') c' (by omega) hc_off rfl (by omega)
        have hd0 : (some (Sum.inl 0) : Combinatorics.FourTermConfig.ModelDart m) ∈ D := by
          simp [D, mkD]
        have hdn : (none : Combinatorics.FourTermConfig.ModelDart m) ∈ D := by simp [D, mkD]
        have hd1 : (some (Sum.inl 1) : Combinatorics.FourTermConfig.ModelDart m) ∈ D := by
          simp [D, mkD]
        have hd2 : (some (Sum.inl 2) : Combinatorics.FourTermConfig.ModelDart m) ∈ D := by
          simp [D, mkD]
        fin_cases idx <;>
          (first
            | (change (cfg'.dartList 0).map mapDart = filtList 0; dsimp only [filtList];
                rw [fourTermConfig_dartList_zero cfg', fourTermConfig_dartList_zero cfg])
            | (change (cfg'.dartList 1).map mapDart = filtList 1; dsimp only [filtList];
                rw [fourTermConfig_dartList_one cfg', fourTermConfig_dartList_one cfg])
            | (change (cfg'.dartList 2).map mapDart = filtList 2; dsimp only [filtList];
                rw [fourTermConfig_dartList_two cfg', fourTermConfig_dartList_two cfg])
            | (change (cfg'.dartList 3).map mapDart = filtList 3; dsimp only [filtList];
                rw [fourTermConfig_dartList_three cfg', fourTermConfig_dartList_three cfg])) <;>
          (simp only [cfg', List.map_append, List.map_cons, List.map_nil, List.map_map,
            Function.comp_def, List.filter_append, List.filter_cons, List.filter_nil,
            hd0, hdn, hd1, hd2, decide_true, ↓reduceIte];
           rw [ha_eq, hb_eq, hc_eq])
      have hdiag_eq : ∀ idx : Fin 4,
          (w k).1 (Combinatorics.ChordDiagram.mk (subMatchingOfSet (cfg.diagram idx)
            (edgeDarts (cfg.diagram idx) (toE idx ((true, true), Ebg)))
            (by rw [card_edgeDarts, htoE_card]) (fun _ ↦ edgeDarts_inv _ _))) =
          (w (Ebg.card + 2)).1 (cfg'.chordDiagram idx) := fun idx ↦ by
        have hsub : ∀ (r : ℕ) (_ : r = Ebg.card + 2)
            (hc : (edgeDarts (cfg.diagram idx) (toE idx ((true, true), Ebg))).card = 2 * r),
            (w r).1 (Combinatorics.ChordDiagram.mk (subMatchingOfSet (cfg.diagram idx)
              (edgeDarts (cfg.diagram idx) (toE idx ((true, true), Ebg)))
              hc (fun _ ↦ edgeDarts_inv _ _))) =
            (w (Ebg.card + 2)).1 (cfg'.chordDiagram idx) := by
          rintro r rfl hc; rw [cfg'.chordDiagram_def]
          refine congrArg (fun p ↦ (w (Ebg.card + 2)).1 (Combinatorics.ChordDiagram.mk p)) ?_
          apply Subtype.ext; ext j
          let S0 := edgeDarts (cfg.diagram idx) (toE idx ((true, true), Ebg))
          let eSub := S0.orderIsoOfFin hc
          let e0 := S0.orderIsoOfFin (by rw [card_edgeDarts, htoE_card])
          have hget : ∀ t : Fin (2 * (Ebg.card + 2)),
              mapDart (cfg'.dartEquiv idx t) = cfg.dartEquiv idx (eSub t).1 := fun t ↦ by
            let f : Fin (2 * (Ebg.card + 2)) → ↥S0 := fun u ↦ e0 ⟨u.1, by dsimp only; omega⟩
            have he_eq : (eSub t).1 = (e0 ⟨t.1, by dsimp only; omega⟩).1 :=
              (finset_orderIsoOfFin_eq_of_strictMono hc f (fun _ _ h ↦ e0.strictMono h) t).symm
            have hget0 := congrArg (fun L ↦ L[t.1]?) ((hmap_filt idx).trans (hfilt_eq idx).symm)
            rw [List.getElem?_map,
              List.getElem?_eq_getElem (by rw [cfg'.length_dartList]; exact t.2),
              List.getElem?_map,
              List.getElem?_eq_getElem (by rw [List.length_finRange, hk_eq]; exact t.2)]
              at hget0
            have hval := Option.some.inj hget0; rw [List.getElem_finRange] at hval
            exact (congrArg mapDart (Combinatorics.FourTermConfig.dartEquiv_apply cfg' idx t)).trans
              ((hval.trans (congrArg (fun j ↦ cfg.dartEquiv idx (e0 j).1) (Fin.ext rfl))).trans
                (congrArg (cfg.dartEquiv idx) he_eq).symm)
          have hm_compat : ∀ d : Combinatorics.FourTermConfig.ModelDart Ebg.card,
              mapDart ((Combinatorics.FourTermConfig.modelMatching cfg'.matching).val d) =
                pm.val (mapDart d) := fun d ↦ by
            rcases d with _ | (s | u)
            · simp [pm, mapDart, Combinatorics.FourTermConfig.modelMatching_none]
            · fin_cases s <;> simp [pm, mapDart,
                Combinatorics.FourTermConfig.modelMatching_inl_zero,
                Combinatorics.FourTermConfig.modelMatching_inl_one,
                Combinatorics.FourTermConfig.modelMatching_inl_two]
            · simp only [pm, mapDart, Combinatorics.FourTermConfig.modelMatching_inr, cfg']
              exact congrArg (fun x : Fin (2 * m) ↦
                (some (Sum.inr x) : Combinatorics.FourTermConfig.ModelDart m))
                (subMatchingEdge_val cfg.matching Ebg u)
          have hiff := cfg'.diagram_val_eq_iff idx j ((subMatchingOfSet (cfg.diagram idx)
            S0 hc (fun _ ↦ edgeDarts_inv _ _)).val j)
          refine (congrArg Fin.val (hiff.mpr ?_)).symm
          apply hmap_inj; rw [hm_compat, hget, hget]
          rw [subMatchingOfSet_val (cfg.diagram idx) _ hc (fun _ ↦ edgeDarts_inv _ _) j]
          exact (cfg.diagram_val_eq_iff idx _ _).mp rfl
        exact hsub k hk_eq _
      rw [hdiag_eq 0, hdiag_eq 1, hdiag_eq 2, hdiag_eq 3]
      have h4 := (w (Ebg.card + 2)).map_fourTerm ⟨Ebg.card, rfl, cfg', rfl, rfl, rfl, rfl⟩
      rw [← mul_sub, ← mul_add, ← mul_sub, h4, mul_zero]

/-- **Scalar-Casimir Lie weight systems are `c`-isolated-scaled:** whenever
`casimirEnd hB ρ = c • 1`, deleting any isolated chord divides `metrizedLieWeightSystem hB ρ`
by `c`. -/
theorem metrizedLieWeightSystem_isIsolatedScaled {𝕜 𝔤 V : Type*} [Field 𝕜] [LieRing 𝔤]
    [LieAlgebra 𝕜 𝔤] [FiniteDimensional 𝕜 𝔤] [AddCommGroup V] [Module 𝕜 V]
    {B : LinearMap.BilinForm 𝕜 𝔤} (hB : IsMetricLieForm B) {ρ : 𝔤 →ₗ[𝕜] Module.End 𝕜 V}
    {c : 𝕜} (hcas : casimirEnd hB ρ = c • (1 : Module.End 𝕜 V)) :
    IsIsolatedScaled c (fun k ↦ metrizedLieWeightSystem (n := k) hB ρ) := by
  intro n p i hi S hcard hinv
  let r := finRotate (2 * (n + 1))
  let q : PerfectMatching (Fin (2 * (n + 1))) := (PerfectMatching.cyclicShift^[i.1]) p
  have hmk : Combinatorics.ChordDiagram.mk p = Combinatorics.ChordDiagram.mk q :=
    Combinatorics.ChordDiagram.mk_eq_iff.mpr
      ((PerfectMatching.cyclicEquiv_iff _ p q).mpr ⟨i.1, rfl⟩)
  have hq0 : q.val ⟨0, by omega⟩ = ⟨1, by omega⟩ := isolated_cyclicShift_zero p i hi
  let S' : Finset (Fin (2 * (n + 1))) := (Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩
  have hcard' : S'.card = 2 * n := by simp [S', Finset.card_erase_of_mem]; omega
  have hinv' : ∀ x ∈ S', q.val x ∈ S' := fun x hx ↦ by
    simp only [S', Finset.mem_erase, Finset.mem_univ, and_true] at hx ⊢
    exact ⟨fun h ↦ hx.2 (q.val.injective (h.trans hq0.symm)),
      fun h ↦ hx.1 (q.val.injective (h.trans (q.apply_eq_of_apply_eq hq0).symm))⟩
  have hsub_congr : ∀ {a₁ a₂ : PerfectMatching (Fin (2 * (n + 1)))}
      {T₁ T₂ : Finset (Fin (2 * (n + 1)))} (_ha : a₁ = a₂) (_hT : T₁ = T₂)
      (hc₁ : T₁.card = 2 * n) (hi₁ : ∀ x ∈ T₁, a₁.val x ∈ T₁)
      (hc₂ : T₂.card = 2 * n) (hi₂ : ∀ x ∈ T₂, a₂.val x ∈ T₂),
      subMatchingOfSet a₁ T₁ hc₁ hi₁ = subMatchingOfSet a₂ T₂ hc₂ hi₂ := by
    rintro a _ T _ rfl rfl _ _ _ _; rfl
  have hpow_symm : ∀ (t : ℕ) (y : Fin (2 * (n + 1))),
      (r ^ (t + 1)).symm y = (r ^ t).symm (r.symm y) := fun t y ↦ by
    change ((r * r ^ t)⁻¹) y = _; rw [mul_inv_rev, Equiv.Perm.mul_apply]; rfl
  have hsub_mk : Combinatorics.ChordDiagram.mk (subMatchingOfSet p S hcard hinv) =
      Combinatorics.ChordDiagram.mk (subMatchingOfSet q S' hcard' hinv') := by
    have hit_sub : ∀ (t : ℕ) (a : PerfectMatching (Fin (2 * (n + 1))))
        (T : Finset (Fin (2 * (n + 1)))) (hT : T.card = 2 * n) (hTi : ∀ x ∈ T, a.val x ∈ T),
        Combinatorics.ChordDiagram.mk (subMatchingOfSet ((PerfectMatching.cyclicShift^[t]) a)
          (T.image (r ^ t).symm) (by rw [Finset.card_image_of_injective _ (r ^ t).symm.injective,
            hT]) (fun x hx ↦ by
            rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
            rw [cyclicShift_iter_val, Equiv.apply_symm_apply]
            exact Finset.mem_image_of_mem _ (hTi y hy))) =
        Combinatorics.ChordDiagram.mk (subMatchingOfSet a T hT hTi) := fun t ↦ by
      induction t with
      | zero =>
        intro a T hT hTi; congr 1
        exact hsub_congr rfl (by ext x; simp [Equiv.Perm.one_def]) _ _ _ _
      | succ t ih =>
        intro a T hT hTi
        have hstep := subMatchingOfSet_cyclicShift_mk a T hT hTi
        have h2 := ih a.cyclicShift (T.image r.symm)
          (by rw [Finset.card_image_of_injective _ r.symm.injective, hT]) fun x hx ↦ by
          rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
          rw [PerfectMatching.cyclicShift_val_apply, Equiv.apply_symm_apply]
          exact Finset.mem_image_of_mem _ (hTi y hy)
        have hSimg : T.image (r ^ (t + 1)).symm = (T.image r.symm).image (r ^ t).symm := by
          rw [Finset.image_image]; ext x; simp [Function.comp_apply, hpow_symm]
        rw [← hstep, ← h2]; congr 1
        exact hsub_congr (Function.iterate_succ_apply _ _ _) hSimg _ _ _ _
    have hSimg : S.image (r ^ i.1).symm = S' := by
      have h0i' : (r ^ i.1) ⟨0, by omega⟩ = i :=
        Fin.ext (by rw [Fin.coe_finRotate_pow]; simp [Nat.mod_eq_of_lt i.2])
      have h0i : (r ^ i.1).symm i = ⟨0, by omega⟩ := (r ^ i.1).symm_apply_eq.mpr h0i'.symm
      have h01 : r ⟨0, by omega⟩ = ⟨1, by omega⟩ :=
        Fin.ext (coe_finRotate_of_ne_last (n := 2 * n + 1) (by simp [Fin.ext_iff, Fin.last]))
      have h1i : (r ^ i.1).symm (p.val i) = ⟨1, by omega⟩ := by
        rw [hi, (r ^ i.1).symm_apply_eq, ← h01, ← Equiv.Perm.mul_apply, ← pow_succ, pow_succ',
          Equiv.Perm.mul_apply, h0i']
      ext x; simp only [S, S', Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun ⟨y, ⟨h1, h2⟩, hyx⟩ ↦
        ⟨fun h ↦ h1 ((r ^ i.1).symm.injective (hyx.trans (h.trans h1i.symm))),
         fun h ↦ h2 ((r ^ i.1).symm.injective (hyx.trans (h.trans h0i.symm)))⟩,
        fun ⟨h1, h2⟩ ↦ ⟨(r ^ i.1) x, ⟨fun h ↦ h1 (by
          have h' := congrArg (r ^ i.1).symm h; rwa [Equiv.symm_apply_apply, h1i] at h'),
          fun h ↦ h2 (by
          have h' := congrArg (r ^ i.1).symm h; rwa [Equiv.symm_apply_apply, h0i] at h')⟩,
          Equiv.symm_apply_apply _ _⟩⟩
    rw [(hit_sub i.1 p S hcard hinv).symm]
    exact congrArg Combinatorics.ChordDiagram.mk (hsub_congr rfl hSimg _ _ _ _)
  rw [hmk, hsub_mk]
  let q' := subMatchingOfSet q S' hcard' hinv'
  let e' := S'.orderIsoOfFin hcard'
  have he' : ∀ j : Fin (2 * n), (e' j).1 = ⟨j.1 + 2, by omega⟩ := fun j ↦ by
    let f : Fin (2 * n) → ↥S' := fun t ↦ ⟨⟨t.1 + 2, by omega⟩, by
      simp only [S', Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun h ↦ by have hv := congrArg Fin.val h; change t.1 + 2 = 1 at hv; omega,
             fun h ↦ by have hv := congrArg Fin.val h; change t.1 + 2 = 0 at hv; omega⟩⟩
    exact finset_orderIsoOfFin_eq_of_strictMono hcard' f
      (fun _ _ h ↦ by simp only [f, Subtype.mk_lt_mk, Fin.lt_def]; exact Nat.add_lt_add_right h 2) j
  have hq'_val : ∀ j : Fin (2 * n), q.val ⟨j.1 + 2, by omega⟩ = ⟨(q'.val j).1 + 2, by omega⟩ :=
    fun j ↦ by have :=
      subMatchingOfSet_val q S' hcard' hinv' j; rw [he', he'] at this; exact this.symm
  let b := Module.finBasis 𝕜 𝔤; let ι0 := Fin (Module.finrank 𝕜 𝔤)
  dsimp only
  rw [metrizedLieWeightSystem_mk_eq hB ρ b q (stdOrientAux q) (stdOrientAux_matching q),
    metrizedLieWeightSystem_mk_eq hB ρ b q' (stdOrientAux q') (stdOrientAux_matching q'),
    lieWeightSum_def, lieWeightSum_def]
  have h0_pos : stdOrientAux q ⟨0, by omega⟩ = true := by
    rw [stdOrientAux_apply, hq0]; exact decide_eq_true (Fin.lt_def.mpr (by change 0 < 1; omega))
  have h1_neg : stdOrientAux q ⟨1, by omega⟩ = false := by
    rw [stdOrientAux_apply, q.apply_eq_of_apply_eq hq0]
    exact decide_eq_false (by rw [Fin.lt_def]; change ¬(1 < 0); omega)
  have htail_ord : ∀ j : Fin (2 * n), stdOrientAux q ⟨j.1 + 2, by omega⟩ = stdOrientAux q' j :=
    fun j ↦ by
    rw [stdOrientAux_apply, stdOrientAux_apply, hq'_val j]; congr 1
    exact propext ⟨fun h ↦ by change j.1 + 2 < (q'.val j).1 + 2 at h; omega,
      fun h ↦ by change j.1 + 2 < (q'.val j).1 + 2; exact Nat.add_lt_add_right h 2⟩
  let Sq := {a : Fin (2 * (n + 1)) // stdOrientAux q a = true}
  let Sq' := {j : Fin (2 * n) // stdOrientAux q' j = true}
  let eSq : (Sq → ι0) ≃ ι0 × (Sq' → ι0) :=
    { toFun := fun f ↦ (f ⟨⟨0, by omega⟩, h0_pos⟩,
        fun j ↦ f ⟨⟨j.1.1 + 2, by omega⟩, by rw [htail_ord]; exact j.2⟩)
      invFun := fun ⟨i0, g⟩ ⟨a, ha⟩ ↦
        if h0 : a.1 = 0 then i0
        else if h1 : a.1 = 1 then False.elim (by
          have ha1 : stdOrientAux q ⟨1, by omega⟩ = true :=
            (Fin.ext (by dsimp only; exact h1) : a = ⟨1, by omega⟩) ▸ ha
          rw [h1_neg] at ha1; exact Bool.false_ne_true ha1)
        else g ⟨⟨a.1 - 2, by omega⟩, by
          have ha' : (⟨(a.1 - 2) + 2, by omega⟩ : Fin (2 * (n + 1))) = a :=
            Fin.ext (by dsimp only; omega)
          rw [← htail_ord, ha']; exact ha⟩
      left_inv := fun f ↦ funext fun ⟨a, ha⟩ ↦ by
        by_cases h0 : a.1 = 0
        · dsimp only; simp only [h0, ↓reduceDIte]
          exact congrArg f (Subtype.ext (Fin.ext (by dsimp only; exact h0.symm)))
        · have h1 : a.1 ≠ 1 := fun h ↦ by
            have ha1 : a = ⟨1, by omega⟩ := Fin.ext (by dsimp only; exact h)
            rw [ha1, h1_neg] at ha; cases ha
          dsimp only; simp only [h0, h1, ↓reduceDIte]
          exact congrArg f (Subtype.ext (Fin.ext (by dsimp only; omega)))
      right_inv := fun ⟨i0, g⟩ ↦ Prod.ext (by dsimp only; simp only [↓reduceDIte])
        (funext fun ⟨j, hj⟩ ↦ by
          have h0' : (⟨j.1 + 2, by omega⟩ : Fin (2 * (n + 1))).1 ≠ 0 := by dsimp only; omega
          have h1' : (⟨j.1 + 2, by omega⟩ : Fin (2 * (n + 1))).1 ≠ 1 := by dsimp only; omega
          dsimp only; simp only [h0', h1', ↓reduceDIte]
          exact congrArg g (Subtype.ext (Fin.ext (by dsimp only; omega)))) }
  rw [← Equiv.sum_comp eSq.symm, Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  have hfr : List.finRange (2 * (n + 1)) = ⟨0, by omega⟩ :: ⟨1, by omega⟩ ::
      (List.finRange (2 * n)).map (fun j ↦ ⟨j.1 + 2, by omega⟩) :=
    List.ext_getElem (by simp; omega) fun t ht _ ↦ by rcases t with _ | (_ | t) <;> simp
  have hterm : ∀ i0 : ι0, ((List.finRange (2 * (n + 1))).map (chordEvalHom hB ρ b q
      (stdOrientAux q) (stdOrientAux_matching q) (eSq.symm (i0, g)))).prod =
      (ρ (b i0) * ρ (B.dualBasis hB.2.1 b i0)) * ((List.finRange (2 * n)).map
        (chordEvalHom hB ρ b q' (stdOrientAux q') (stdOrientAux_matching q') g)).prod :=
    fun i0 ↦ by
    rw [hfr, List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, ← mul_assoc]
    congr 1
    · congr 1
      · rw [chordEvalHom_apply]; simp only [h0_pos, ↓reduceDIte]
        exact congrArg (fun x ↦ ρ (b x)) (by simp [eSq])
      · rw [chordEvalHom_apply]; simp only [h1_neg, Bool.false_eq_true, ↓reduceDIte]
        have hq1 : q.val ⟨1, by omega⟩ = ⟨0, by omega⟩ := q.apply_eq_of_apply_eq hq0
        have hsub0 : ∀ (pf : stdOrientAux q (q.val ⟨1, by omega⟩) = true),
            (⟨q.val ⟨1, by omega⟩, pf⟩ : Sq) = ⟨⟨0, by omega⟩, h0_pos⟩ :=
          fun _ ↦ Subtype.ext hq1
        rw [hsub0 _]; exact congrArg (fun x ↦ ρ (B.dualBasis hB.2.1 b x)) (by simp [eSq])
    · congr 1; rw [List.map_map]; refine List.map_congr_left fun j _ ↦ ?_
      dsimp only [Function.comp_def]; rw [chordEvalHom_apply, chordEvalHom_apply]
      by_cases hj : stdOrientAux q' j = true
      · have hjq : stdOrientAux q ⟨j.1 + 2, by omega⟩ = true := by rw [htail_ord j]; exact hj
        simp only [hjq, hj, ↓reduceDIte]; refine congrArg (fun x ↦ ρ (b x)) ?_
        have h0' : (⟨j.1 + 2, by omega⟩ : Fin (2 * (n + 1))).1 ≠ 0 := by dsimp only; omega
        have h1' : (⟨j.1 + 2, by omega⟩ : Fin (2 * (n + 1))).1 ≠ 1 := by dsimp only; omega
        simp only [eSq, Equiv.coe_fn_symm_mk, h0', h1', ↓reduceDIte]
        exact congrArg g (Subtype.ext (Fin.ext (by dsimp only; omega)))
      · have hjf : stdOrientAux q' j = false := Bool.eq_false_iff.mpr hj
        have hjq : stdOrientAux q ⟨j.1 + 2, by omega⟩ = false := by rw [htail_ord j]; exact hjf
        simp only [hjq, hj, Bool.false_eq_true, ↓reduceDIte]
        refine congrArg (fun x ↦ ρ (B.dualBasis hB.2.1 b x)) ?_
        have hval : (q.val ⟨j.1 + 2, by omega⟩).1 = (q'.val j).1 + 2 :=
          congrArg Fin.val (hq'_val j)
        have h01 : (q.val ⟨j.1 + 2, by omega⟩).1 ≠ 0 ∧
            (q.val ⟨j.1 + 2, by omega⟩).1 ≠ 1 := ⟨by omega, by omega⟩
        simp only [eSq, Equiv.coe_fn_symm_mk, h01.1, h01.2, ↓reduceDIte]
        exact congrArg g (Subtype.ext (Fin.ext (by dsimp only; omega)))
  simp_rw [hterm]
  have hsum_in : ∀ g : Sq' → ι0, ∑ i0 : ι0, LinearMap.trace 𝕜 V
      ((ρ (b i0) * ρ (B.dualBasis hB.2.1 b i0)) * ((List.finRange (2 * n)).map
        (chordEvalHom hB ρ b q' (stdOrientAux q') (stdOrientAux_matching q') g)).prod) =
      LinearMap.trace 𝕜 V (casimirEnd hB ρ * ((List.finRange (2 * n)).map
        (chordEvalHom hB ρ b q' (stdOrientAux q') (stdOrientAux_matching q') g)).prod) :=
    fun g ↦ by rw [← map_sum, ← Finset.sum_mul, ← casimirEnd_eq_sum_basis hB ρ b]
  simp_rw [hsum_in, hcas, Algebra.smul_mul_assoc, one_mul, map_smul, smul_eq_mul]

/-- Bundled Hopf-algebra deframing operator on graded `4T` weight systems. -/
noncomputable def deframeWeightSystem {R : Type*} [CommRing R] (c : R)
    (w : ∀ k : ℕ, Combinatorics.WeightSystem k R) (n : ℕ) : Combinatorics.WeightSystem n R :=
  ⟨deframeExpFun c (fun k ↦ (w k).1) n, deframeExpFun_satisfiesFourTerm c w n⟩

/-- Evaluation of `deframeWeightSystem` coincides with `deframeExpFun`. -/
@[simp] theorem deframeWeightSystem_apply {R : Type*} [CommRing R] (c : R)
    (w : ∀ k : ℕ, Combinatorics.WeightSystem k R) (n : ℕ) (d : Combinatorics.ChordDiagram n) :
    (deframeWeightSystem c w n).1 d = deframeExpFun c (fun k ↦ (w k).1) n d := by rfl

/-- Bundled unframed (`4T` + `1T`) weight system produced by deframing a `c`-isolated-scaled
graded `4T` weight system. -/
noncomputable def deframeToUnframed {R : Type*} [CommRing R] {c : R}
    (w : ∀ k : ℕ, Combinatorics.WeightSystem k R)
    (hw : IsIsolatedScaled c (fun k ↦ (w k).1)) (n : ℕ) : UnframedWeightSystem n R :=
  ⟨deframeExpFun c (fun k ↦ (w k).1) n,
   ⟨deframeExpFun_satisfiesFourTerm c w n, deframeExpFun_satisfiesOneTerm hw n⟩⟩

/-- Evaluation of `deframeToUnframed` coincides with `deframeExpFun`. -/
@[simp] theorem deframeToUnframed_apply {R : Type*} [CommRing R] {c : R}
    (w : ∀ k : ℕ, Combinatorics.WeightSystem k R) (hw : IsIsolatedScaled c (fun k ↦ (w k).1))
    (n : ℕ) (d : Combinatorics.ChordDiagram n) :
    (deframeToUnframed w hw n).1 d = deframeExpFun c (fun k ↦ (w k).1) n d := by rfl

/-- **Hopf-Algebra Deframing Projection Theorem:** deframing a `c`-isolated-scaled graded `4T`
weight system satisfies `4T` and `1T`, annihilates every diagram with an isolated chord, obeys the
convolution group law `deframeExpFun c₁ (deframeExpFun c₂ w) = deframeExpFun (c₁ + c₂) w`, and is
fixed by re-deframing at `0`. -/
theorem deframingProjection_primitiveKillIsolatedChord {R : Type*} [CommRing R] {c : R}
    (w : ∀ k : ℕ, Combinatorics.WeightSystem k R)
    (hw : IsIsolatedScaled c (fun k ↦ (w k).1)) (n : ℕ) :
    Combinatorics.SatisfiesFourTerm (deframeWeightSystem c w n).1 ∧
    SatisfiesOneTerm (deframeWeightSystem c w n).1 ∧
    (∀ d : Combinatorics.ChordDiagram n, HasIsolatedChord d → (deframeWeightSystem c w n).1 d = 0) ∧
    (∀ c₁ c₂ d, deframeExpFun c₁ (deframeExpFun c₂ (fun k ↦ (w k).1)) n d =
      deframeExpFun (c₁ + c₂) (fun k ↦ (w k).1) n d) ∧
    (∀ d, deframeExpFun (0 : R) (fun k ↦ (deframeWeightSystem c w k).1) n d =
      (deframeWeightSystem c w n).1 d) :=
  ⟨(deframeWeightSystem c w n).2,
   fun d hd ↦ by rw [deframeWeightSystem_apply]; exact deframeExpFun_satisfiesOneTerm hw n d hd,
   fun d hd ↦ by rw [deframeWeightSystem_apply]; exact deframeExpFun_satisfiesOneTerm hw n d hd,
   fun c₁ c₂ d ↦ deframeExpFun_add c₁ c₂ (fun k ↦ (w k).1) n d,
   fun d ↦ deframeExpFun_zero (fun k ↦ (deframeWeightSystem c w k).1) n d⟩

end DeframingProjection

end PaperLib.KnotTheory.Vassiliev

end

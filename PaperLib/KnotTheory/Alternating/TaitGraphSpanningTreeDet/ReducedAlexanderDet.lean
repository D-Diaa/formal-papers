/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.KnotTheory.PDCode.Alternating
public import TauCeti.Algebra.Polynomial.Laurent.Basic
public import TauCeti.KnotTheory.PDCode.Trefoil

import PaperLib.KnotTheory.FloerHomology.PretzelLSpace.LSpacePoly
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import TauCeti.Algebra.GroupAction.OrbitRelQuotient
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import TauCeti.Algebra.Polynomial.Laurent.Units
import TauCeti.Combinatorics.ChordDiagram
import TauCeti.GroupTheory.Perm.OrbitCount.Basic
import TauCeti.KnotTheory.PDCode.Alexander.Reduced
import TauCeti.KnotTheory.PDCode.Alexander.Trefoil
import TauCeti.KnotTheory.PDCode.ChordDiagram
import TauCeti.RingTheory.FittingIdeal.Determinant

/-!
# Planar Winding Numbers, Reduced Alexander Determinants, and Fox Determinants

For a connected planar oriented link diagram `D : TauCeti.OrientedPDCode n` with `1 ≤ n`,
contracting a spanning tree yields Alexander--Conway region winding numbers jumping by `±1`
across every arc, inducing a Laurent-monomial linear dependence among the `2 * n` Alexander
relations on `PDEdge D`. Deleting a base edge `e₀` and one under-crossing relation `v₀` gives
the `(2 * n - 1) × (2 * n - 1)` matrix `reducedAlexanderMatrix D e₀ v₀` whose determinant
generates `D.elementaryIdeal 1`, evaluates to `±1` at `1` on knots, and specializes at `-1`
(up to sign) to `foxDeterminant D.toPDCode`.

Conway-style unit normalization via `normalizeAlexanderLaurent` defines
`normalizedAlexanderPoly D`, verified on `PDCode.kink` (`foxDeterminant = 1`) and
`rightHandedTrefoilPDCode` (`Δ = T - 1 + T⁻¹`, `foxDeterminant = 3`), all under standard Lean
axioms.

## Formalization notes

Upstream `PaperLib.KnotTheory.RandomDiagram.AlexanderDeterminant` currently fails to compile
on `v4.36.0` via `PaperLib.Algebra.Polynomial.FoxMilnor` (`warningAsError` on unused simp arg),
so this add-only module builds directly on `TauCeti.KnotTheory.PDCode.Alexander.Reduced`.
-/

public section

namespace KnotTheory.AlternatingKauffmanAlex

open Equiv Equiv.Perm LaurentPolynomial PaperLib.LaurentPolynomial Submodule TauCeti

/-! ### 1. Planar Connectivity and Alexander--Conway Winding Numbers -/

section PlanarWinding

/-- When `D.crossingComponentCount = 1`, `Subgroup.closure {D.crossingRotation, D.edgePair.val}`
acts pretransitively on `Fin (4 * n)`. -/
theorem isPretransitive_closure_of_crossingComponentCount_eq_one {n : ℕ} (D : PDCode n)
    (hcc : D.crossingComponentCount = 1) :
    MulAction.IsPretransitive
      (Subgroup.closure {D.crossingRotation, D.edgePair.val}) (Fin (4 * n)) := by
  have hsub : Subsingleton D.toPermutationTriple.MonodromyOrbit :=
    Finite.card_le_one_iff_subsingleton.mp (hcc ▸ D.card_monodromyOrbit_le_crossingComponentCount)
  have hpre : MulAction.IsPretransitive D.toPermutationTriple.monodromyGroup (Fin (4 * n)) :=
    ⟨fun x y ↦ Quotient.exact (hsub.elim (Quotient.mk _ y) (Quotient.mk _ x))⟩
  rwa [← PermutationTriple.closure_pair_eq_monodromyGroup, PDCode.toPermutationTriple_σ0,
    PDCode.toPermutationTriple_σ1] at hpre

private theorem isConnected_of_isPretransitive_closure {n : ℕ} (D : PDCode n) (hn : 1 ≤ n)
    (hconn : MulAction.IsPretransitive
      (Subgroup.closure {D.crossingRotation, D.edgePair.val}) (Fin (4 * n))) :
    D.toPermutationTriple.IsConnected := by
  refine PermutationTriple.isConnected_iff.mpr ⟨by omega, ?_⟩
  rwa [← PermutationTriple.closure_pair_eq_monodromyGroup, PDCode.toPermutationTriple_σ0,
    PDCode.toPermutationTriple_σ1]

private theorem not_sameCycle_componentPerm_edgePair {n : ℕ} (D : PDCode n) (h : Fin (4 * n)) :
    ¬ D.componentPerm.SameCycle h (D.edgePair.val h) :=
  D.componentPerm_def ▸ D.isPerfectMatching_crossingTurn.not_sameCycle_self_apply D.edgePair.prop h

/-- Every unoriented `D : PDCode n` admits at least one compatible strand orientation. -/
theorem exists_orientedPDCode {n : ℕ} (D : PDCode n) :
    ∃ O : OrientedPDCode n, O.toPDCode = D := by
  classical
  let cycSet (x : Fin (4 * n)) := Finset.univ.filter (fun y ↦ D.componentPerm.SameCycle x y)
  have hne (x : Fin (4 * n)) : (cycSet x).Nonempty :=
    ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, SameCycle.refl _ x⟩⟩
  let rep (x : Fin (4 * n)) : Fin (4 * n) := (cycSet x).min' (hne x)
  have hrep_eq {x y : Fin (4 * n)} (hxy : D.componentPerm.SameCycle x y) : rep x = rep y := by
    have hset : cycSet x = cycSet y := by
      ext z; simp only [cycSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hxy.symm.trans, hxy.trans⟩
    simp only [rep, hset]
  have hrep_ne (h : Fin (4 * n)) : rep h ≠ rep (D.edgePair.val h) := fun heq ↦ by
    have hm1 : D.componentPerm.SameCycle h (rep h) :=
      (Finset.mem_filter.mp (Finset.min'_mem _ (hne h))).2
    have hm2 : D.componentPerm.SameCycle (D.edgePair.val h) (rep (D.edgePair.val h)) :=
      (Finset.mem_filter.mp (Finset.min'_mem _ (hne (D.edgePair.val h)))).2
    exact not_sameCycle_componentPerm_edgePair D h (hm1.trans (heq ▸ hm2).symm)
  have hflip {a b : Fin (4 * n)} (hab : a ≠ b) : decide (b < a) = !decide (a < b) := by
    rcases lt_trichotomy a b with h | h | h <;> [simp [h, not_lt_of_gt h]; exact absurd h hab;
      simp [h, not_lt_of_gt h]]
  refine ⟨{
    toPDCode := D, orientation := fun h ↦ decide (rep h < rep (D.edgePair.val h))
    orientation_edgePair := fun h ↦ by simp [D.edgePair.prop.involutive h, hflip (hrep_ne h)]
    orientation_oppositeCrossingSlot := fun i slot ↦ by
      simp only [← D.crossing_apply]; set h := D.crossing i slot
      have h1 : rep (D.crossingTurn h) = rep (D.edgePair.val h) :=
        (hrep_eq ⟨1, by simp [PDCode.componentPerm_apply]⟩).symm
      have h2 : rep (D.edgePair.val (D.crossingTurn h)) = rep h :=
        hrep_eq ⟨1, by simp [PDCode.componentPerm_apply]⟩
      rw [show D.crossing i (PDCode.oppositeCrossingSlot slot) = D.crossingTurn h by
        simp [h, PDCode.crossing_apply], h1, h2, hflip (hrep_ne h)]
    crossinglessComponents := Multiset.replicate D.crossinglessComponentCount true
    card_crossinglessComponents := Multiset.card_replicate _ _ }, rfl⟩

private theorem exists_cotreePrefixWinding {n : ℕ} (D : OrientedPDCode n) (hn : 1 ≤ n)
    (hplanar : D.toPDCode.IsPlanar) (hconnT : D.toPermutationTriple.IsConnected)
    (c : SpanningTreeContraction D.crossingRotation D.edgePair.val) :
    ∃ w : Fin (4 * n) → ℤ, (∀ h, w (D.facePerm h) = w h) ∧
      ∀ h, c.matching h ≠ h → w (D.edgePair.val h) - w h = if D.orientation h then -1 else 1 := by
  classical
  have : Nonempty (Fin (4 * n)) := ⟨⟨0, by omega⟩⟩
  obtain ⟨e', he'⟩ :
      ∃ e' : Fin (4 * n) ≃ Fin (4 * n), e'.permCongr c.rotation = finRotate (4 * n) :=
    (Fintype.card_fin (4 * n)).ndrec
      (motive := fun m ↦ ∃ e' : Fin (4 * n) ≃ Fin m, e'.permCongr c.rotation = finRotate m)
      (exists_equiv_permCongr_eq_finRotate (σ := c.rotation) c.orbitCount_rotation)
  let μ : Perm (Fin (4 * n)) := e'.permCongr c.matching
  have hμ_inv : Function.Involutive μ := fun j ↦ by simp [μ, c.involutive_matching (e'.symm j)]
  have hμ_nc : μ.IsNoncrossingMatching :=
    (D.toPDCode.isPlanar_iff_isNoncrossingMatching hconnT c e' he').mp hplanar
  let g : Fin (4 * n) → ℤ := fun j ↦
    if μ j = j then 0 else if D.orientation (e'.symm j) then 1 else -1
  have hg_neg (j : Fin (4 * n)) : g (μ j) = -g j := by
    by_cases hj : μ j = j; · simp [g, hj]
    have hμj : μ (μ j) ≠ μ j := fun h ↦ hj (μ.injective h)
    have hcm := (c.matching_apply_eq_or (e'.symm j)).resolve_left fun h ↦ hj (by simp [μ, h])
    simp only [g, hj, hμj, ↓reduceIte, show e'.symm (μ j) = D.edgePair.val (e'.symm j) by
      simp [μ, hcm], D.orientation_edgePair]
    cases D.orientation (e'.symm j) <;> simp
  have hsum_zero {I : Finset (Fin (4 * n))} (hI : ∀ j ∈ I, μ j ∈ I) : ∑ j ∈ I, g j = 0 := by
    have hbij : ∑ j ∈ I, g j = ∑ j ∈ I, -g j := Finset.sum_nbij μ hI
      (fun _ _ _ _ h ↦ μ.injective h) (fun b hb ↦ ⟨μ b, hI b hb, hμ_inv b⟩)
      (fun a _ ↦ by rw [hg_neg a, neg_neg])
    rw [Finset.sum_neg_distrib] at hbij; omega
  let W : Fin (4 * n) → ℤ := fun k ↦ ∑ j ∈ Finset.Iic k, g j
  have hW_rot (k : Fin (4 * n)) : W (finRotate (4 * n) k) = W k + g (finRotate (4 * n) k) := by
    have hrc : (finRotate (4 * n) k).val = if k.val = 4 * n - 1 then 0 else k.val + 1 := by
      rcases Nat.exists_eq_succ_of_ne_zero (show 4 * n ≠ 0 by omega) with ⟨m, hm⟩
      revert k; rw [hm]; intro k; split_ifs with hx
      · rw [show k = Fin.last m from Fin.ext hx, finRotate_last]; rfl
      · exact congrArg Fin.val (finRotate_of_lt (by omega))
    by_cases hlast : k.val = 4 * n - 1
    · have huniv : Finset.Iic k = Finset.univ := by
        ext j; simp only [Finset.mem_Iic, Finset.mem_univ, iff_true, Fin.le_iff_val_le_val]; omega
      have hWk : W k = 0 := by dsimp [W]; rw [huniv]; exact hsum_zero fun _ _ ↦ Finset.mem_univ _
      have hrot0 : finRotate (4 * n) k = ⟨0, by omega⟩ := Fin.ext (by rw [hrc]; simp [hlast])
      have hIic0 : Finset.Iic (⟨0, by omega⟩ : Fin (4 * n)) = {⟨0, by omega⟩} := by
        ext j; simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.ext_iff, Fin.le_iff_val_le_val]
        omega
      rw [hWk, zero_add, hrot0]; simp [W, hIic0]
    · have hrv : (finRotate (4 * n) k).val = k.val + 1 := by rw [hrc]; simp [hlast]
      have hIic : Finset.Iic (finRotate (4 * n) k) = insert (finRotate (4 * n) k) (Finset.Iic k) :=
        by ext j; simp only [Finset.mem_Iic, Finset.mem_insert, Fin.ext_iff,
          Fin.le_iff_val_le_val, hrv]; omega
      have hnot : finRotate (4 * n) k ∉ Finset.Iic k := by
        simp only [Finset.mem_Iic, Fin.le_iff_val_le_val, hrv]; omega
      dsimp [W]; rw [hIic, Finset.sum_insert hnot, add_comm]
  have hW_lt {b : Fin (4 * n)} (hb : b < μ b) : W (μ b) = W b - g b := by
    have hIoo : ∑ j ∈ Finset.Ioo b (μ b), g j = 0 := hsum_zero fun x hx ↦ Finset.mem_Ioo.mpr
      (hμ_nc.apply_mem_Ioo hμ_inv (Finset.mem_Ioo.mp hx).1 (Finset.mem_Ioo.mp hx).2)
    have hpart : Finset.Iic (μ b) = insert (μ b) (Finset.Iic b ∪ Finset.Ioo b (μ b)) := by
      ext x; simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_union, Finset.mem_Ioo,
        Fin.le_iff_val_le_val, Fin.lt_def, Fin.ext_iff]; have := Fin.lt_def.mp hb; omega
    dsimp [W]; rw [hpart, Finset.sum_insert (by simp [not_le_of_gt hb]),
      Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 ↦
        not_lt_of_ge (Finset.mem_Iic.mp h1) (Finset.mem_Ioo.mp h2).1), hIoo, add_zero, hg_neg]; ring
  have hW_μ (b : Fin (4 * n)) : W (μ b) = W b - g b := by
    rcases lt_trichotomy b (μ b) with hlt | heq | hgt
    · exact hW_lt hlt
    · rw [← heq, show g b = 0 by simp [g, heq.symm], sub_zero]
    · have h := hW_lt (b := μ b) (by rwa [hμ_inv]); rw [hμ_inv, hg_neg] at h; omega
  refine ⟨fun h ↦ W (e' h), fun h ↦ ?_, fun h hh ↦ ?_⟩
  · have hfp : e' (D.facePerm h) = μ (finRotate (4 * n) (e' h)) := by
      rw [← c.matching_mul_rotation.trans D.facePerm_def.symm,
        show e' ((c.matching * c.rotation) h) = (e'.permCongr (c.matching * c.rotation)) (e' h) by
          rw [Equiv.permCongr_apply, e'.symm_apply_apply], Equiv.permCongr_mul, he', Perm.mul_apply]
    dsimp only; rw [hfp, hW_μ, hW_rot]; ring
  · have hma : c.matching h = D.edgePair.val h := (c.matching_apply_eq_or h).resolve_left hh
    have hμne : μ (e' h) ≠ e' h := fun h0 ↦ hh (by simpa [μ] using congrArg e'.symm h0)
    dsimp only; rw [show e' (D.edgePair.val h) = μ (e' h) by simp [μ, ← hma], hW_μ]
    simp only [g, hμne, ↓reduceIte, e'.symm_apply_apply]; cases D.orientation h <;> simp

private theorem two_mul_orbitCount_add_card_support {d : ℕ} (σ : Perm (Fin d))
    (hσ : Function.Involutive σ) : 2 * orbitCount σ + σ.support.card = 2 * d := by
  have hsq : σ ^ 2 = 1 := Equiv.ext fun x ↦ by simp [sq, hσ x]
  have hct := σ.cycleType_of_pow_prime_eq_one hsq
  have hsum := σ.sum_cycleType; rw [hct, Multiset.sum_replicate, smul_eq_mul] at hsum
  have hle : σ.support.card ≤ d := by simpa using σ.support.card_le_univ
  rw [σ.orbitCount_eq_card_parts_partition, σ.card_parts_partition, hct, Multiset.card_replicate,
    Fintype.card_fin]; omega

private theorem eq_zero_of_cotree_eq_zero {n : ℕ} (D : OrientedPDCode n)
    (c : SpanningTreeContraction D.crossingRotation D.edgePair.val) {Δ : Fin (4 * n) → ℤ}
    (hΔ_cotree : ∀ {h : Fin (4 * n)}, c.matching h ≠ h → Δ h = 0)
    (hΔ_α : ∀ h : Fin (4 * n), Δ (D.edgePair.val h) = -Δ h)
    (hΔ_cross : ∀ i : Fin n, ∑ slot : Fin 4, Δ (D.crossing i slot) = 0) (h₀ : Fin (4 * n)) :
    Δ h₀ = 0 := by
  classical
  by_cases hh₀ : c.matching h₀ = h₀; swap; · exact hΔ_cotree hh₀
  let ρ := D.crossingRotation; let α := D.edgePair.val
  have hα : Function.Involutive α := D.edgePair.prop.involutive
  let τ : Perm (Fin (4 * n)) := α * c.matching
  have hτ_apply (x : Fin (4 * n)) : τ x = if c.matching x = x then α x else x := by
    split_ifs with hx <;> [simp [τ, hx];
      simp [τ, α, (c.matching_apply_eq_or x).resolve_left hx, hα x]]
  have hcm_α {x : Fin (4 * n)} (hx : c.matching x = x) : c.matching (α x) = α x :=
    (c.matching_apply_eq_or (α x)).resolve_right fun h ↦ by
      rw [hα x] at h; have := congrArg c.matching h
      rw [c.involutive_matching, hx] at this; exact D.edgePair.prop.apply_ne x this
  have hτ_inv : Function.Involutive τ := fun x ↦ by
    by_cases hx : c.matching x = x
    · rw [show τ x = α x by simp [hτ_apply, hx],
        show τ (α x) = α (α x) by simp [hτ_apply, hcm_α hx], hα x]
    · have h1 : τ x = x := by simp [hτ_apply, hx]
      rw [h1, h1]
  have hτρ : τ * ρ = c.rotation := by
    have h : τ * ρ = τ * (τ * c.rotation) := congrArg (τ * ·) (c.mul_matching_mul_rotation hα).symm
    rwa [← mul_assoc, show τ * τ = 1 from Equiv.ext hτ_inv, one_mul] at h
  have horb_sum : orbitCount c.matching + orbitCount τ = 6 * n := by
    have hm := two_mul_orbitCount_add_card_support c.matching c.involutive_matching
    have ht := two_mul_orbitCount_add_card_support τ hτ_inv
    have hiff (x : Fin (4 * n)) : x ∈ τ.support ↔ x ∉ c.matching.support := by
      rw [mem_support, mem_support, not_not, hτ_apply]; split_ifs with hx
      · exact ⟨fun _ ↦ hx, fun _ ↦ D.edgePair.prop.apply_ne x⟩
      · exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd h hx⟩
    have hsupp : c.matching.support.card + τ.support.card = 4 * n := by
      rw [show τ.support = Finset.univ \ c.matching.support by ext x; simp [hiff], add_comm]
      simpa using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ c.matching.support)
    omega
  have horb_cm : orbitCount c.matching = 3 * n - 1 := by
    have h := c.orbitCount_matching
    rw [D.orbitCount_edgePair, D.orbitCount_crossingRotation] at h; omega
  have hsc_rot : ∀ x y : Fin (4 * n), c.rotation.SameCycle x y :=
    orbitCount_le_one_iff.mp (by rw [c.orbitCount_rotation])
  let τ' : Perm (Fin (4 * n)) := swap h₀ (α h₀) * τ
  have hne₀ : h₀ ≠ α h₀ := (D.edgePair.prop.apply_ne h₀).symm
  have hτh₀ : τ h₀ = α h₀ := by simp [hτ_apply, hh₀]
  have hταh₀ : τ (α h₀) = h₀ := by rw [← hτh₀, hτ_inv]
  have horb_τ' : orbitCount τ' = 3 * n + 2 := by
    have h := orbitCount_swap_mul_of_sameCycle hne₀ (⟨1, hτh₀⟩ : τ.SameCycle h₀ (α h₀))
    dsimp [τ']; omega
  have horb_τ'ρ : orbitCount (τ' * ρ) = 2 := by
    have h := orbitCount_swap_mul_of_sameCycle hne₀ (hsc_rot h₀ (α h₀))
    rw [c.orbitCount_rotation] at h
    rwa [show τ' * ρ = swap h₀ (α h₀) * c.rotation by rw [← hτρ]; dsimp [τ']; rw [mul_assoc]]
  let K := Subgroup.closure ({ρ, τ'} : Set (Perm (Fin (4 * n))))
  have heuler := Equiv.Perm.orbitCount_add_orbitCount_add_orbitCount_mul_le ρ τ'
  rw [D.orbitCount_crossingRotation, horb_τ', horb_τ'ρ, Nat.card_fin] at heuler
  have hnot_orb : α h₀ ∉ MulAction.orbit K h₀ := fun hmem ↦ by
    let mk : Fin (4 * n) → MulAction.orbitRel.Quotient K (Fin (4 * n)) := Quotient.mk _
    have hmk_eq : mk (α h₀) = mk h₀ := Quotient.sound hmem
    have hmk_K {g : Perm (Fin (4 * n))} (hg : g ∈ K) (z : Fin (4 * n)) : mk (g z) = mk z :=
      Quotient.sound ⟨⟨g, hg⟩, rfl⟩
    have hmk_rot (z : Fin (4 * n)) : mk (c.rotation z) = mk z := by
      have hr : c.rotation z = swap h₀ (α h₀) (τ' (ρ z)) := by
        rw [← show swap h₀ (α h₀) * τ' * ρ = c.rotation by
          rw [← hτρ]; dsimp [τ']; simp [← mul_assoc]]; rfl
      have hsw (y : Fin (4 * n)) : mk (swap h₀ (α h₀) y) = mk y := by
        rcases eq_or_ne y h₀ with rfl | h1; · rw [swap_apply_left, hmk_eq]
        rcases eq_or_ne y (α h₀) with rfl | h2; · rw [swap_apply_right, hmk_eq]
        rw [swap_apply_of_ne_of_ne h1 h2]
      rw [hr, hsw, hmk_K (Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)),
        hmk_K (Subgroup.subset_closure (Set.mem_insert _ _))]
    have hle1 : Nat.card (MulAction.orbitRel.Quotient K (Fin (4 * n))) ≤ 1 :=
      Finite.card_le_one_iff_subsingleton.mpr ⟨fun q1 q2 ↦ by
        induction q1 using Quotient.inductionOn with | h x =>
        induction q2 using Quotient.inductionOn with | h y =>
        obtain ⟨m, rfl⟩ := (hsc_rot x y).exists_nat_pow_eq
        exact (Nat.rec (motive := fun k ↦ mk ((c.rotation ^ k) x) = mk x) rfl
          (fun k ih ↦ by rw [pow_succ', Perm.mul_apply, hmk_rot, ih]) m).symm⟩
    dsimp [K] at hle1; omega
  let S : Finset (Fin (4 * n)) := Finset.univ.filter (fun x ↦ x ∈ MulAction.orbit K h₀)
  have hS_ρ (x : Fin (4 * n)) : ρ x ∈ S ↔ x ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    let gρ : K := ⟨ρ, Subgroup.subset_closure (Set.mem_insert _ _)⟩
    refine ⟨fun ⟨g, hg⟩ ↦ ⟨gρ⁻¹ * g, ?_⟩, fun ⟨g, hg⟩ ↦ ⟨gρ * g, ?_⟩⟩
    · dsimp only at hg ⊢; rw [mul_smul]; exact ρ.symm_apply_apply x ▸ congrArg ρ.symm hg
    · dsimp only at hg ⊢; rw [mul_smul]; exact congrArg ρ hg
  have hS_cross (i : Fin n) (slot : Fin 4) : D.crossing i slot ∈ S ↔ D.crossing i 0 ∈ S := by
    have hst (t : Fin 4) : D.crossing i (t + 1) ∈ S ↔ D.crossing i t ∈ S := by
      rw [← show ρ (D.crossing i t) = D.crossing i (t + 1) by simp [ρ, PDCode.crossing_apply], hS_ρ]
    fin_cases slot <;> [rfl; exact hst 0; exact (hst 1).trans (hst 0);
      exact (hst 2).trans ((hst 1).trans (hst 0))]
  have hsum_S : ∑ x ∈ S, Δ x = 0 := by
    let eqv : Fin n × Fin 4 ≃ Fin (4 * n) := (PDCode.crossingSlotEquiv n).trans D.halfEdge
    have heqv (i : Fin n) (slot : Fin 4) : eqv (i, slot) = D.crossing i slot :=
      (D.crossing_apply i slot).symm
    rw [← Finset.filter_univ_mem S, Finset.sum_filter,
      ← eqv.sum_comp (fun x ↦ if x ∈ S then Δ x else 0), Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : D.crossing i 0 ∈ S
    · rw [Finset.sum_congr rfl fun slot _ ↦ by
        rw [heqv, ite_eq_left_of_eq_true _ _ (eq_true ((hS_cross i slot).mpr hi))], hΔ_cross i]
    · exact Finset.sum_eq_zero fun slot _ ↦ by
        rw [heqv, ite_eq_right_of_eq_false _ _ (eq_false (mt (hS_cross i slot).mp hi))]
  have hΔ_τ (x : Fin (4 * n)) : Δ (τ x) = -Δ x := by
    by_cases hx : c.matching x = x
    · rw [show τ x = α x by simp [hτ_apply, hx], hΔ_α]
    · rw [show τ x = x by simp [hτ_apply, hx], hΔ_cotree hx, neg_zero]
  let S' := S.erase h₀
  have hS'_τ {x : Fin (4 * n)} (hx : x ∈ S') : τ x ∈ S' := by
    obtain ⟨hxne, hxS⟩ := Finset.mem_erase.mp hx
    have hmem : x ∈ MulAction.orbit K h₀ := (Finset.mem_filter.mp hxS).2
    have hxα : x ≠ α h₀ := fun h ↦ hnot_orb (h ▸ hmem)
    have hτne1 : τ x ≠ h₀ := fun h ↦ hxα (τ.injective (h.trans hταh₀.symm))
    have hτne2 : τ x ≠ α h₀ := fun h ↦ hxne (τ.injective (h.trans hτh₀.symm))
    obtain ⟨g, hg⟩ := hmem
    let gτ' : K := ⟨τ', Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)⟩
    exact Finset.mem_erase.mpr ⟨hτne1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨gτ' * g, by
      dsimp only at hg ⊢; rw [mul_smul, hg]; exact swap_apply_of_ne_of_ne hτne1 hτne2⟩⟩⟩
  have hsum_S' : ∑ x ∈ S', Δ x = 0 := by
    have hbij : ∑ x ∈ S', Δ x = ∑ x ∈ S', -Δ x := Finset.sum_nbij τ (fun _ hx ↦ hS'_τ hx)
      (fun _ _ _ _ h ↦ τ.injective h) (fun b hb ↦ ⟨τ b, hS'_τ hb, hτ_inv b⟩)
      (fun a _ ↦ by rw [hΔ_τ a, neg_neg])
    rw [Finset.sum_neg_distrib] at hbij; omega
  have hsplit : ∑ x ∈ S, Δ x = Δ h₀ + ∑ x ∈ S', Δ x := (Finset.add_sum_erase S Δ
    (Finset.mem_filter.mpr ⟨Finset.mem_univ h₀, MulAction.mem_orbit_self h₀⟩)).symm
  omega

/-- **Planar Alexander--Conway winding numbers**: every connected planar `D : OrientedPDCode n`
with `1 ≤ n` admits `w : Fin (4 * n) → ℤ` invariant under `D.facePerm` and jumping by `-1` across
outgoing half-edges (`D.orientation h = true`) and `+1` across incoming half-edges. -/
theorem exists_planarWinding {n : ℕ} (D : OrientedPDCode n) (hn : 1 ≤ n)
    (hplanar : D.toPDCode.IsPlanar)
    (hconn : MulAction.IsPretransitive
      (Subgroup.closure {D.crossingRotation, D.edgePair.val}) (Fin (4 * n))) :
    ∃ w : Fin (4 * n) → ℤ, (∀ h : Fin (4 * n), w (D.facePerm h) = w h) ∧
      (∀ h : Fin (4 * n), w (D.edgePair.val h) - w h = if D.orientation h then -1 else 1) := by
  let ρ := D.crossingRotation; let α := D.edgePair.val
  have : Nonempty (Fin (4 * n)) := ⟨⟨0, by omega⟩⟩
  obtain ⟨c⟩ := TauCeti.nonempty_spanningTreeContraction (ρ := ρ) (α := α)
    D.edgePair.prop.involutive hconn
  obtain ⟨w, hw_face, hw_cotree⟩ := exists_cotreePrefixWinding D hn hplanar
    (isConnected_of_isPretransitive_closure D.toPDCode hn hconn) c
  refine ⟨w, hw_face, ?_⟩
  let s : Fin (4 * n) → ℤ := fun h ↦ if D.orientation h then -1 else 1
  let Δ : Fin (4 * n) → ℤ := fun h ↦ w (α h) - w h - s h
  have hΔ_α (h : Fin (4 * n)) : Δ (α h) = -Δ h := by
    dsimp [Δ, s]; rw [D.edgePair.prop.involutive h, D.orientation_edgePair]
    cases D.orientation h <;> simp <;> ring
  have hΔ_cross (i : Fin n) : ∑ slot : Fin 4, Δ (D.crossing i slot) = 0 := by
    have hw_step (slot : Fin 4) : w (α (D.crossing i (slot + 1))) = w (D.crossing i slot) := by
      rw [← show D.facePerm (D.crossing i slot) = α (D.crossing i (slot + 1)) by
        rw [PDCode.facePerm_apply, show ρ (D.crossing i slot) = D.crossing i (slot + 1) by
          simp [ρ, PDCode.crossing_apply]], hw_face]
    have hsum_w : ∑ slot : Fin 4, (w (α (D.crossing i slot)) - w (D.crossing i slot)) = 0 := by
      rw [Finset.sum_sub_distrib, sub_eq_zero,
        ← Fintype.sum_equiv (Equiv.addRight (1 : Fin 4)) _ (fun x ↦ w (α (D.crossing i x)))
          fun _ ↦ rfl]
      exact Finset.sum_congr rfl fun slot _ ↦ hw_step slot
    have hsum_s : ∑ slot : Fin 4, s (D.crossing i slot) = 0 := by
      rw [Fin.sum_univ_four]; dsimp [s]
      rw [D.orientation_crossing_of_add_two_eq i (s := 0) (t := 2) rfl,
        D.orientation_crossing_of_add_two_eq i (s := 1) (t := 3) rfl]
      cases D.orientation (D.crossing i 0) <;> cases D.orientation (D.crossing i 1) <;> simp
    dsimp [Δ]; rw [Finset.sum_sub_distrib, hsum_w, hsum_s, sub_zero]
  exact fun h₀ ↦ sub_eq_zero.mp (eq_zero_of_cotree_eq_zero D c
    (fun hh ↦ sub_eq_zero.mpr (hw_cotree _ hh)) hΔ_α hΔ_cross h₀)

end PlanarWinding

/-! ### 2. PD-Code Edges, Reduced Indexing, and Fox Determinant -/

section PDEdgesAndFox

/-- Arcs (edges) of `D : PDCode n`, as the quotient of `Fin (4 * n)` by `D.edgePair`. -/
@[expose] def PDEdge {n : ℕ} (D : PDCode n) : Type := Quotient (SameCycle.setoid D.edgePair.val)

/-- Computable equality on `PDEdge`. -/
instance instDecidableEqPDEdge {n : ℕ} (D : PDCode n) : DecidableEq (PDEdge D) :=
  @Quotient.decidableEq _ _ (inferInstanceAs (DecidableRel D.edgePair.val.SameCycle))

/-- Finiteness of `PDEdge`. -/
instance instFintypePDEdge {n : ℕ} (D : PDCode n) : Fintype (PDEdge D) :=
  @Quotient.fintype _ _ _ (inferInstanceAs (DecidableRel D.edgePair.val.SameCycle))

/-- The edge of `D : PDCode n` incident to half-edge `h : Fin (4 * n)`. -/
@[expose] def pdEdge {n : ℕ} (D : PDCode n) (h : Fin (4 * n)) : PDEdge D :=
  Quotient.mk (SameCycle.setoid D.edgePair.val) h

/-- Definitional unfolding of `pdEdge`. -/
theorem pdEdge_def {n : ℕ} (D : PDCode n) (h : Fin (4 * n)) :
    pdEdge D h = Quotient.mk (SameCycle.setoid D.edgePair.val) h := (rfl)

/-- Opposite half-edges of an arc determine the same edge. -/
@[simp, grind =] theorem pdEdge_edgePair {n : ℕ} (D : PDCode n) (h : Fin (4 * n)) :
    pdEdge D (D.edgePair.val h) = pdEdge D h :=
  Quotient.sound ⟨1, by simp [D.edgePair.prop.involutive h]⟩

/-- Two half-edges determine the same edge iff they are equal or paired by `D.edgePair`. -/
theorem pdEdge_eq_edge_iff {n : ℕ} (D : PDCode n) (x y : Fin (4 * n)) :
    pdEdge D x = pdEdge D y ↔ x = y ∨ x = D.edgePair.val y :=
  Quotient.eq.trans (D.edgePair.prop.involutive.sameCycle_iff x y)

/-- Every edge of `D` is represented by a half-edge. -/
theorem pdEdge_surjective {n : ℕ} (D : PDCode n) : Function.Surjective (pdEdge D) :=
  Quotient.mk_surjective

/-- A diagram with `n` crossings has `2 * n` edges. -/
@[simp] theorem card_pdEdge {n : ℕ} (D : PDCode n) : Fintype.card (PDEdge D) = 2 * n := by
  rw [← Nat.card_eq_fintype_card]
  exact (orbitCount_def D.edgePair.val).symm.trans D.orbitCount_edgePair

private theorem card_subtype_ne {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    Fintype.card {x : α // x ≠ a} = Fintype.card α - 1 := by
  rw [Fintype.card_subtype, show Finset.univ.filter (· ≠ a) = Finset.univ.erase a by
    ext x; simp [and_comm], Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]

/-- Deleting one base edge leaves `2 * n - 1` edges. -/
theorem card_subtype_pdEdge_ne {n : ℕ} (D : PDCode n) (e₀ : PDEdge D) :
    Fintype.card {e : PDEdge D // e ≠ e₀} = 2 * n - 1 := by rw [card_subtype_ne, card_pdEdge]

/-- Bijection indexing the `2 * n - 1` reduced crossing rows (`{i ≠ v₀} ⊕ Fin n`). -/
noncomputable def reducedRowEquiv {n : ℕ} (v₀ : Fin n) :
    ({i : Fin n // i ≠ v₀} ⊕ Fin n) ≃ Fin (2 * n - 1) :=
  Fintype.equivFinOfCardEq <| by
    have := v₀.isLt; rw [Fintype.card_sum, card_subtype_ne, Fintype.card_fin]; omega

theorem reducedRowEquiv_def {n : ℕ} (v₀ : Fin n) :
    reducedRowEquiv v₀ = Fintype.equivFinOfCardEq (by
      have := v₀.isLt; rw [Fintype.card_sum, card_subtype_ne, Fintype.card_fin]; omega) := by rfl

/-- Bijection indexing the `2 * n - 1` non-base edges `{e : PDEdge D // e ≠ e₀}`. -/
noncomputable def reducedEdgeEquiv {n : ℕ} (D : PDCode n) (e₀ : PDEdge D) :
    {e : PDEdge D // e ≠ e₀} ≃ Fin (2 * n - 1) :=
  Fintype.equivFinOfCardEq (card_subtype_pdEdge_ne D e₀)

theorem reducedEdgeEquiv_def {n : ℕ} (D : PDCode n) (e₀ : PDEdge D) :
    reducedEdgeEquiv D e₀ = Fintype.equivFinOfCardEq (card_subtype_pdEdge_ne D e₀) := by rfl

/-- Unoriented over-arc Fox coloring relation vector at crossing `i`. -/
@[expose] def foxOverVec {n : ℕ} (D : PDCode n) (i : Fin n) : PDEdge D → ℤ :=
  if D.overPair i then
    Pi.single (pdEdge D (D.crossing i 1)) 1 - Pi.single (pdEdge D (D.crossing i 3)) 1
  else Pi.single (pdEdge D (D.crossing i 0)) 1 - Pi.single (pdEdge D (D.crossing i 2)) 1

/-- Definitional unfolding of `foxOverVec`. -/
theorem foxOverVec_def {n : ℕ} (D : PDCode n) (i : Fin n) : foxOverVec D i =
    if D.overPair i then
      Pi.single (pdEdge D (D.crossing i 1)) 1 - Pi.single (pdEdge D (D.crossing i 3)) 1
    else Pi.single (pdEdge D (D.crossing i 0)) 1 - Pi.single (pdEdge D (D.crossing i 2)) 1 :=
  (rfl)

/-- Unoriented crossing Fox `2`-coloring relation vector `e(i,0) + e(i,2) - e(i,1) - e(i,3)`. -/
@[expose] def foxCrossingVec {n : ℕ} (D : PDCode n) (i : Fin n) : PDEdge D → ℤ :=
  Pi.single (pdEdge D (D.crossing i 0)) 1 + Pi.single (pdEdge D (D.crossing i 2)) 1 -
    Pi.single (pdEdge D (D.crossing i 1)) 1 - Pi.single (pdEdge D (D.crossing i 3)) 1

/-- Definitional unfolding of `foxCrossingVec`. -/
theorem foxCrossingVec_def {n : ℕ} (D : PDCode n) (i : Fin n) : foxCrossingVec D i =
    Pi.single (pdEdge D (D.crossing i 0)) 1 + Pi.single (pdEdge D (D.crossing i 2)) 1 -
      Pi.single (pdEdge D (D.crossing i 1)) 1 - Pi.single (pdEdge D (D.crossing i 3)) 1 := (rfl)

/-- Reduced `(2 * n - 1) × (2 * n - 1)` edge-based Fox `2`-coloring matrix at `(e₀, v₀)`. -/
@[expose] noncomputable def foxColoringMatrix {n : ℕ} (D : PDCode n) (e₀ : PDEdge D)
    (v₀ : Fin n) : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) ℤ :=
  (Matrix.of fun (r : {i : Fin n // i ≠ v₀} ⊕ Fin n) (c : {e : PDEdge D // e ≠ e₀}) ↦
    match r with | .inl i => foxCrossingVec D i.1 c.1 | .inr i => foxOverVec D i c.1).submatrix
      (reducedRowEquiv v₀).symm (reducedEdgeEquiv D e₀).symm

/-- Definitional unfolding of `foxColoringMatrix`. -/
theorem foxColoringMatrix_def {n : ℕ} (D : PDCode n) (e₀ : PDEdge D) (v₀ : Fin n) :
    foxColoringMatrix D e₀ v₀ =
      (Matrix.of fun (r : {i : Fin n // i ≠ v₀} ⊕ Fin n) (c : {e : PDEdge D // e ≠ e₀}) ↦
        match r with
        | .inl i => foxCrossingVec D i.1 c.1
        | .inr i => foxOverVec D i c.1).submatrix
        (reducedRowEquiv v₀).symm (reducedEdgeEquiv D e₀).symm := (rfl)

/-- **Unoriented Fox determinant** of `D : PDCode n`: `|(foxColoringMatrix D (pdEdge D 0) 0).det|`
for `1 ≤ n`, and `if D.componentCount = 1 then 1 else 0` for `n = 0`. -/
noncomputable def foxDeterminant {n : ℕ} (D : PDCode n) : ℕ :=
  if hn : 1 ≤ n then (foxColoringMatrix D (pdEdge D ⟨0, by omega⟩) ⟨0, hn⟩).det.natAbs
  else if D.componentCount = 1 then 1 else 0

/-- Definitional unfolding of `foxDeterminant`. -/
theorem foxDeterminant_def {n : ℕ} (D : PDCode n) :
    foxDeterminant D =
      if hn : 1 ≤ n then (foxColoringMatrix D (pdEdge D ⟨0, by omega⟩) ⟨0, hn⟩).det.natAbs
      else if D.componentCount = 1 then 1 else 0 := (rfl)

end PDEdgesAndFox

/-! ### 3. Conway-Style Laurent Normalization -/

section LaurentNormalization

/-- Every unit of `ℤ[T;T⁻¹]` has the form `C η * T k` with `η ∈ {1, -1}` and `k : ℤ`. -/
theorem isUnit_iff_exists_zpow {u : ℤ[T;T⁻¹]} :
    IsUnit u ↔ ∃ (η k : ℤ), (η = 1 ∨ η = -1) ∧ u = C η * T k := by
  rw [isUnit_iff_exists_eq_T_or_neg_T]
  exact ⟨fun ⟨k, h⟩ ↦ h.elim (fun hk ↦ ⟨1, k, .inl rfl, by simp [hk]⟩)
      (fun hk ↦ ⟨-1, k, .inr rfl, by simp [hk]⟩),
    fun ⟨η, k, hη, hu⟩ ↦ hη.elim (fun h1 ↦ ⟨k, .inl (by simp [hu, h1])⟩)
      (fun h2 ↦ ⟨k, .inr (by simp [hu, h2])⟩)⟩

/-- Conway-style unit normalization
`C (laurentEval (1 : ℤˣ) g) * T (-((minExp g + maxExp g) / 2)) * g`. -/
noncomputable def normalizeAlexanderLaurent (g : ℤ[T;T⁻¹]) : ℤ[T;T⁻¹] :=
  C (laurentEval (1 : ℤˣ) g) * T (-((minExp g + maxExp g) / 2)) * g

/-- Definitional unfolding of `normalizeAlexanderLaurent`. -/
theorem normalizeAlexanderLaurent_def (g : ℤ[T;T⁻¹]) :
    normalizeAlexanderLaurent g =
      C (laurentEval (1 : ℤˣ) g) * T (-((minExp g + maxExp g) / 2)) * g := (rfl)

/-- Normalizing `0` gives `0`. -/
@[simp] theorem normalizeAlexanderLaurent_zero : normalizeAlexanderLaurent 0 = 0 := by
  simp [normalizeAlexanderLaurent]

/-- Normalizing `1` gives `1`. -/
@[simp] theorem normalizeAlexanderLaurent_one : normalizeAlexanderLaurent 1 = 1 := by
  simp [normalizeAlexanderLaurent]

/-- When `laurentEval (1 : ℤˣ) g ∈ {1, -1}`, `normalizeAlexanderLaurent` is invariant under
multiplication by units of `ℤ[T;T⁻¹]`. -/
theorem normalizeAlexanderLaurent_unit_mul {u g : ℤ[T;T⁻¹]} (hu : IsUnit u)
    (hg : laurentEval (1 : ℤˣ) g = 1 ∨ laurentEval (1 : ℤˣ) g = -1) :
    normalizeAlexanderLaurent (u * g) = normalizeAlexanderLaurent g := by
  have hg0 : g ≠ 0 := by rintro rfl; rcases hg with h | h <;> simp at h
  obtain ⟨η, k, hη, rfl⟩ := isUnit_iff_exists_zpow.mp hu
  have hcg : C η * g ≠ 0 := by rcases hη with rfl | rfl <;> simpa using hg0
  have hmin_c : minExp (C η * g) = minExp g := by
    rcases hη with rfl | rfl <;> simp [minExp_def, maxExp_def]
  have hmax_c : maxExp (C η * g) = maxExp g := by
    rcases hη with rfl | rfl <;> simp [maxExp_def]
  have hmin : minExp (C η * T k * g) = minExp g + k := by
    rw [show C η * T k * g = (C η * g) * T k by ring, minExp_mul_T hcg k, hmin_c]
  have hmax : maxExp (C η * T k * g) = maxExp g + k := by
    rw [show C η * T k * g = (C η * g) * T k by ring, maxExp_mul_T hcg k, hmax_c]
  have hdiv : ((minExp g + k) + (maxExp g + k)) / 2 = (minExp g + maxExp g) / 2 + k := by
    rw [show (minExp g + k) + (maxExp g + k) = (minExp g + maxExp g) + k * 2 by ring,
      Int.add_mul_ediv_right _ _ (by decide : (2 : ℤ) ≠ 0)]
  have hη2 : C (η * laurentEval (1 : ℤˣ) g) * C η = C (laurentEval (1 : ℤˣ) g) := by
    rw [← map_mul]; rcases hη with rfl | rfl <;> simp
  have hev : laurentEval (1 : ℤˣ) (C η * T k * g) = η * laurentEval (1 : ℤˣ) g := by
    simp [map_mul]
  rw [normalizeAlexanderLaurent_def, normalizeAlexanderLaurent_def, hmin, hmax, hdiv, hev,
    show C (η * laurentEval (1 : ℤˣ) g) * T (-((minExp g + maxExp g) / 2 + k)) *
        (C η * T k * g) =
      (C (η * laurentEval (1 : ℤˣ) g) * C η) *
        (T (-((minExp g + maxExp g) / 2) + -k) * T k) * g by rw [neg_add]; ring,
    hη2, ← T_add, add_assoc, neg_add_cancel, add_zero]

/-- Evaluating `normalizeAlexanderLaurent g` at `1` gives `1` when
`laurentEval (1 : ℤˣ) g ∈ {1, -1}`. -/
theorem evalOne_normalizeAlexanderLaurent {g : ℤ[T;T⁻¹]}
    (hg : laurentEval (1 : ℤˣ) g = 1 ∨ laurentEval (1 : ℤˣ) g = -1) :
    laurentEval (1 : ℤˣ) (normalizeAlexanderLaurent g) = 1 := by
  simp only [normalizeAlexanderLaurent_def, map_mul, AlgHom.apply_laurentPolynomial_C_self,
    laurentEval_T, one_zpow, Units.val_one, mul_one]
  rcases hg with h | h <;> simp [h]

/-- `normalizeAlexanderLaurent` preserves `|laurentEval (-1 : ℤˣ) g|` whenever
`laurentEval (1 : ℤˣ) g ∈ {1, -1}`. -/
theorem natAbs_evalNegOne_normalizeAlexanderLaurent {g : ℤ[T;T⁻¹]}
    (hg : laurentEval (1 : ℤˣ) g = 1 ∨ laurentEval (1 : ℤˣ) g = -1) :
    (laurentEval (-1 : ℤˣ) (normalizeAlexanderLaurent g)).natAbs =
      (laurentEval (-1 : ℤˣ) g).natAbs := by
  simp only [normalizeAlexanderLaurent_def, map_mul, AlgHom.apply_laurentPolynomial_C_self,
    laurentEval_T, Int.natAbs_mul]
  have h1 : (laurentEval (1 : ℤˣ) g).natAbs = 1 := by rcases hg with h | h <;> simp [h]
  have h2 : ((((-1 : ℤˣ) ^ (-((minExp g + maxExp g) / 2)) : ℤˣ) : ℤ)).natAbs = 1 :=
    Int.natAbs_eq_iff.mpr (Int.isUnit_iff.mp ((-1 : ℤˣ) ^ (-((minExp g + maxExp g) / 2))).isUnit)
  rw [h1, h2, one_mul, one_mul]

/-- When `laurentEval (1 : ℤˣ) g ∈ {1, -1}`, `normalizeAlexanderLaurent g` generates
`Ideal.span {g}`. -/
theorem span_singleton_normalizeAlexanderLaurent {g : ℤ[T;T⁻¹]}
    (hg : laurentEval (1 : ℤˣ) g = 1 ∨ laurentEval (1 : ℤˣ) g = -1) :
    Ideal.span {normalizeAlexanderLaurent g} = Ideal.span {g} :=
  Ideal.span_singleton_eq_span_singleton.mpr
    (associated_unit_mul_left g _ (isUnit_iff_exists_zpow.mpr ⟨laurentEval (1 : ℤˣ) g, _, hg, rfl⟩))

/-- `normalizeAlexanderLaurent` is idempotent whenever `laurentEval (1 : ℤˣ) g ∈ {1, -1}`. -/
theorem normalizeAlexanderLaurent_idem {g : ℤ[T;T⁻¹]}
    (hg : laurentEval (1 : ℤˣ) g = 1 ∨ laurentEval (1 : ℤˣ) g = -1) :
    normalizeAlexanderLaurent (normalizeAlexanderLaurent g) = normalizeAlexanderLaurent g :=
  normalizeAlexanderLaurent_unit_mul
    (isUnit_iff_exists_zpow.mpr ⟨laurentEval (1 : ℤˣ) g, _, hg, rfl⟩) hg

/-- Principal ideals `(g₁) = (g₂)` with `laurentEval (1 : ℤˣ) g₁ ∈ {1, -1}` have equal
normalized generators. -/
theorem normalizeAlexanderLaurent_eq_of_span_singleton_eq {g₁ g₂ : ℤ[T;T⁻¹]}
    (hspan : Ideal.span {g₁} = Ideal.span {g₂})
    (hg₁ : laurentEval (1 : ℤˣ) g₁ = 1 ∨ laurentEval (1 : ℤˣ) g₁ = -1) :
    normalizeAlexanderLaurent g₁ = normalizeAlexanderLaurent g₂ := by
  obtain ⟨u, rfl⟩ := Ideal.span_singleton_eq_span_singleton.mp hspan
  rw [mul_comm]; exact (normalizeAlexanderLaurent_unit_mul u.isUnit hg₁).symm

end LaurentNormalization

/-! ### 4. Planar Alexander Row Redundancy and Reduced Alexander Determinants -/

section ReducedAlexanderMatrix

variable {n : ℕ} (D : OrientedPDCode n)

/-- Unique incoming under-strand slot `q_i : Fin 4` at crossing `i : Fin n`. -/
def underIncomingSlot (i : Fin n) : Fin 4 :=
  if D.overPair i then if D.orientation (D.crossing i 0) then 2 else 0
  else if D.orientation (D.crossing i 1) then 3 else 1

/-- Definitional unfolding of `underIncomingSlot`. -/
theorem underIncomingSlot_def (i : Fin n) :
    underIncomingSlot D i =
      if D.overPair i then if D.orientation (D.crossing i 0) then 2 else 0
      else if D.orientation (D.crossing i 1) then 3 else 1 := (rfl)

private lemma isOver_underIncomingSlot_shift (i : Fin n) (k : Fin 4) :
    D.isOver i (underIncomingSlot D i + k) = decide (k = 1 ∨ k = 3) := by
  dsimp [underIncomingSlot]; cases hb : D.overPair i <;>
    (simp only [Bool.false_eq_true, ↓reduceIte]; fin_cases k <;> split_ifs <;>
      (rw [PDCode.isOver_def, hb]; decide))

/-- `underIncomingSlot D i` is an under-strand slot. -/
@[simp] theorem isOver_underIncomingSlot (i : Fin n) :
    D.isOver i (underIncomingSlot D i) = false := by
  simpa using isOver_underIncomingSlot_shift D i 0

/-- `underIncomingSlot D i` is oriented toward crossing `i` (`orientation = false`). -/
theorem orientation_underIncomingSlot (i : Fin n) :
    D.orientation (D.crossing i (underIncomingSlot D i)) = false := by
  have h02 := D.orientation_crossing_of_add_two_eq i (s := 0) (t := 2) rfl
  have h13 := D.orientation_crossing_of_add_two_eq i (s := 1) (t := 3) rfl
  dsimp [underIncomingSlot]; cases D.overPair i <;> split_ifs <;> simp_all

/-- Uniqueness characterization of `underIncomingSlot D i` as the incoming under-slot. -/
theorem underIncomingSlot_eq_iff (i : Fin n) (s : Fin 4) :
    underIncomingSlot D i = s ↔ D.isOver i s = false ∧ D.orientation (D.crossing i s) = false := by
  refine ⟨fun h ↦ h ▸ ⟨isOver_underIncomingSlot D i, orientation_underIncomingSlot D i⟩, ?_⟩
  have h02 := D.orientation_crossing_of_add_two_eq i (s := 0) (t := 2) rfl
  have h13 := D.orientation_crossing_of_add_two_eq i (s := 1) (t := 3) rfl
  dsimp [underIncomingSlot]
  fin_cases s <;> cases hb : D.overPair i <;> simp_all [PDCode.isOver_def]

/-- `underIncomingSlot D i + 1` is an over-strand slot. -/
@[simp] theorem isOver_underIncomingSlot_add_one (i : Fin n) :
    D.isOver i (underIncomingSlot D i + 1) = true :=
  isOver_underIncomingSlot_shift D i 1

/-- `underIncomingSlot D i + 2` is the outgoing under-strand slot (`isOver = false`). -/
@[simp] theorem isOver_underIncomingSlot_add_two (i : Fin n) :
    D.isOver i (underIncomingSlot D i + 2) = false :=
  isOver_underIncomingSlot_shift D i 2

/-- `underIncomingSlot D i + 3` is an over-strand slot. -/
@[simp] theorem isOver_underIncomingSlot_add_three (i : Fin n) :
    D.isOver i (underIncomingSlot D i + 3) = true :=
  isOver_underIncomingSlot_shift D i 3

/-- `underIncomingSlot D i + 2` is oriented away from crossing `i` (`orientation = true`). -/
theorem orientation_underIncomingSlot_add_two (i : Fin n) :
    D.orientation (D.crossing i (underIncomingSlot D i + 2)) = true := by
  rw [D.orientation_crossing_of_add_two_eq i rfl, orientation_underIncomingSlot D, Bool.not_false]

/-- The Alexander weight at `underIncomingSlot D i` is `T (D.crossingSign i)`. -/
theorem alexanderWeight_underIncomingSlot (i : Fin n) :
    D.alexanderWeight i (underIncomingSlot D i) = T (D.crossingSign i) := by
  rw [OrientedPDCode.alexanderWeight_def, isOver_underIncomingSlot, orientation_underIncomingSlot]
  rfl

/-- Crossing `i` has positive `TauCeti` sign iff `underIncomingSlot D i + 1` is outgoing. -/
theorem crossingSign_eq_one_iff_orientation_underIncomingSlot_add_one (i : Fin n) :
    D.crossingSign i = 1 ↔ D.orientation (D.crossing i (underIncomingSlot D i + 1)) = true := by
  have h02 := D.orientation_crossing_of_add_two_eq i (s := 0) (t := 2) rfl
  have h13 := D.orientation_crossing_of_add_two_eq i (s := 1) (t := 3) rfl
  have a0 : (0 + 1 : Fin 4) = 1 := rfl; have a1 : (1 + 1 : Fin 4) = 2 := rfl
  have a2 : (2 + 1 : Fin 4) = 3 := rfl; have a3 : (3 + 1 : Fin 4) = 0 := rfl
  rw [OrientedPDCode.crossingSign_eq_one_iff]; dsimp [underIncomingSlot]
  cases hb : D.overPair i <;> cases hc0 : D.orientation (D.crossing i 0) <;>
    cases hc1 : D.orientation (D.crossing i 1) <;> simp_all

/-- Over-arc linear form `O_i(x) = x(e(c(i, q_i + 1))) - x(e(c(i, q_i + 3)))` at crossing `i`. -/
noncomputable def overRelationEval (i : Fin n) (x : PDEdge D.toPDCode → ℤ[T;T⁻¹]) : ℤ[T;T⁻¹] :=
  x (pdEdge D.toPDCode (D.crossing i (underIncomingSlot D i + 1))) -
    x (pdEdge D.toPDCode (D.crossing i (underIncomingSlot D i + 3)))

/-- Definitional unfolding of `overRelationEval`. -/
theorem overRelationEval_def (i : Fin n) (x : PDEdge D.toPDCode → ℤ[T;T⁻¹]) :
    overRelationEval D i x =
      x (pdEdge D.toPDCode (D.crossing i (underIncomingSlot D i + 1))) -
        x (pdEdge D.toPDCode (D.crossing i (underIncomingSlot D i + 3))) := (rfl)

/-- Under-crossing Alexander linear form `U_i(x)` at crossing `i`. -/
noncomputable def underRelationEval (i : Fin n) (x : PDEdge D.toPDCode → ℤ[T;T⁻¹]) : ℤ[T;T⁻¹] :=
  x (pdEdge D.toPDCode (D.crossing i (underIncomingSlot D i + 2))) -
    T (D.crossingSign i) * x (pdEdge D.toPDCode (D.crossing i (underIncomingSlot D i))) -
    (1 - T (D.crossingSign i)) * x (pdEdge D.toPDCode (D.crossing i (underIncomingSlot D i + 1)))

/-- Definitional unfolding of `underRelationEval`. -/
theorem underRelationEval_def (i : Fin n) (x : PDEdge D.toPDCode → ℤ[T;T⁻¹]) :
    underRelationEval D i x =
      x (pdEdge D.toPDCode (D.crossing i (underIncomingSlot D i + 2))) -
        T (D.crossingSign i) * x (pdEdge D.toPDCode (D.crossing i (underIncomingSlot D i))) -
        (1 - T (D.crossingSign i)) *
          x (pdEdge D.toPDCode (D.crossing i (underIncomingSlot D i + 1))) := (rfl)

/-- Over-arc relation vector in `PDEdge D.toPDCode → ℤ[T;T⁻¹]` representing
`overRelationEval`. -/
noncomputable def overRelationVec (i : Fin n) : PDEdge D.toPDCode → ℤ[T;T⁻¹] :=
  Pi.single (pdEdge D.toPDCode (D.crossing i (underIncomingSlot D i + 1))) 1 -
    Pi.single (pdEdge D.toPDCode (D.crossing i (underIncomingSlot D i + 3))) 1

/-- Definitional unfolding of `overRelationVec`. -/
theorem overRelationVec_def (i : Fin n) : overRelationVec D i =
    Pi.single (pdEdge D.toPDCode (D.crossing i (underIncomingSlot D i + 1))) 1 -
      Pi.single (pdEdge D.toPDCode (D.crossing i (underIncomingSlot D i + 3))) 1 := (rfl)

/-- Under-crossing relation vector in `PDEdge D.toPDCode → ℤ[T;T⁻¹]` representing
`underRelationEval`. -/
noncomputable def underRelationVec (i : Fin n) : PDEdge D.toPDCode → ℤ[T;T⁻¹] :=
  Pi.single (pdEdge D.toPDCode (D.crossing i (underIncomingSlot D i + 2))) 1 -
    T (D.crossingSign i) • Pi.single (pdEdge D.toPDCode (D.crossing i (underIncomingSlot D i))) 1 -
    ((1 : ℤ[T;T⁻¹]) - T (D.crossingSign i)) •
      Pi.single (pdEdge D.toPDCode (D.crossing i (underIncomingSlot D i + 1))) 1

/-- Definitional unfolding of `underRelationVec`. -/
theorem underRelationVec_def (i : Fin n) : underRelationVec D i =
    Pi.single (pdEdge D.toPDCode (D.crossing i (underIncomingSlot D i + 2))) 1 -
      T (D.crossingSign i) •
        Pi.single (pdEdge D.toPDCode (D.crossing i (underIncomingSlot D i))) 1 -
      ((1 : ℤ[T;T⁻¹]) - T (D.crossingSign i)) •
        Pi.single (pdEdge D.toPDCode (D.crossing i (underIncomingSlot D i + 1))) 1 := (rfl)

private theorem single_one_comm (a e : PDEdge D.toPDCode) :
    (Pi.single (M := fun _ ↦ ℤ[T;T⁻¹]) e 1) a = (Pi.single (M := fun _ ↦ ℤ[T;T⁻¹]) a 1) e := by
  by_cases h : a = e <;> simp [h, eq_comm]

/-- **Planar Alexander row redundancy**: given a planar winding function `w : Fin (4 * n) → ℤ`,
`∑ i, (u_i * U_i(x) + c_i * O_i(x)) = 0` for all `x : PDEdge D.toPDCode → ℤ[T;T⁻¹]`, with unit
monomial weights `u_i = T (-w (D.crossing i (q_i + 2)))`. -/
theorem alexander_row_redundancy (w : Fin (4 * n) → ℤ)
    (hw_face : ∀ h : Fin (4 * n), w (D.facePerm h) = w h)
    (hw_edge : ∀ h : Fin (4 * n), w (D.edgePair.val h) - w h = if D.orientation h then -1 else 1)
    (x : PDEdge D.toPDCode → ℤ[T;T⁻¹]) :
    ∑ i : Fin n,
      (T (-w (D.crossing i (underIncomingSlot D i + 2))) * underRelationEval D i x +
        (if D.crossingSign i = 1 then T (-w (D.crossing i (underIncomingSlot D i + 2)))
          else -T (-w (D.crossing i (underIncomingSlot D i + 3)))) *
          overRelationEval D i x) = 0 := by
  let ψ : Fin (4 * n) → ℤ[T;T⁻¹] := fun h ↦
    if D.orientation h then T (-w h) else -T (-w (D.edgePair.val h))
  have hψ_α (h : Fin (4 * n)) : ψ (D.edgePair.val h) = -ψ h := by
    dsimp [ψ]; rw [D.edgePair.prop.involutive h, D.orientation_edgePair]
    cases D.orientation h <;> simp
  have htot : ∑ h : Fin (4 * n), ψ h * x (pdEdge D.toPDCode h) = 0 := by
    have hbij : ∑ h : Fin (4 * n), ψ h * x (pdEdge D.toPDCode h) =
        -(∑ h : Fin (4 * n), ψ h * x (pdEdge D.toPDCode h)) :=
      (Fintype.sum_equiv D.edgePair.val _ _ fun _ ↦ rfl).symm.trans
        (by simp only [hψ_α, pdEdge_edgePair, neg_mul, Finset.sum_neg_distrib])
    ext m; have hm := congrArg (fun p : ℤ[T;T⁻¹] ↦ p.coeff m) hbij; simp at hm ⊢; omega
  let eqv : Fin n × Fin 4 ≃ Fin (4 * n) := (PDCode.crossingSlotEquiv n).trans D.halfEdge
  have hpart : ∑ h : Fin (4 * n), ψ h * x (pdEdge D.toPDCode h) =
      ∑ i : Fin n, ∑ s : Fin 4, ψ (D.crossing i (underIncomingSlot D i + s)) *
        x (pdEdge D.toPDCode (D.crossing i (underIncomingSlot D i + s))) := by
    rw [← Fintype.sum_equiv eqv _ _ fun _ ↦ rfl, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦
      (Fintype.sum_equiv (Equiv.addLeft (underIncomingSlot D i)) _ _ fun s ↦ ?_).symm
    simp only [Equiv.coe_addLeft]
    rw [show eqv (i, underIncomingSlot D i + s) = D.crossing i (underIncomingSlot D i + s) from
      (D.crossing_apply _ _).symm]
  suffices hcr : ∀ i : Fin n,
      (∑ s : Fin 4, ψ (D.crossing i (underIncomingSlot D i + s)) *
        x (pdEdge D.toPDCode (D.crossing i (underIncomingSlot D i + s)))) =
      T (-w (D.crossing i (underIncomingSlot D i + 2))) * underRelationEval D i x +
        (if D.crossingSign i = 1 then T (-w (D.crossing i (underIncomingSlot D i + 2)))
          else -T (-w (D.crossing i (underIncomingSlot D i + 3)))) *
          overRelationEval D i x by
    rw [← Finset.sum_congr rfl fun i _ ↦ hcr i, ← hpart, htot]
  intro i; let q := underIncomingSlot D i; let h : Fin 4 → Fin (4 * n) :=
    fun s ↦ D.crossing i (q + s)
  have hh (s : Fin 4) : D.crossing i (underIncomingSlot D i + s) = h s := rfl
  have hh0 : D.crossing i (underIncomingSlot D i) = h 0 := by simp [h, q]
  have hw_step (s : Fin 4) : w (D.edgePair.val (h (s + 1))) = w (h s) := by
    rw [← show D.facePerm (h s) = D.edgePair.val (h (s + 1)) by
      rw [PDCode.facePerm_apply, show D.crossingRotation (h s) = h (s + 1) by
        simp [h, q, PDCode.crossing_apply, add_assoc]], hw_face]
  have hw0 : w (D.edgePair.val (h 0)) = w (h 3) := by simpa [h, add_assoc] using hw_step 3
  have hw1 : w (D.edgePair.val (h 1)) = w (h 0) := by simpa [h, add_assoc] using hw_step 0
  have hw2 : w (D.edgePair.val (h 2)) = w (h 1) := by simpa [h, add_assoc] using hw_step 1
  have hw3 : w (D.edgePair.val (h 3)) = w (h 2) := by simpa [h, add_assoc] using hw_step 2
  have ho0 : D.orientation (h 0) = false := hh0 ▸ orientation_underIncomingSlot D i
  have ho2 : D.orientation (h 2) = true := orientation_underIncomingSlot_add_two D i
  have hr30 : w (h 3) - w (h 0) = 1 := by simpa [hw0, ho0] using hw_edge (h 0)
  have hr12 : w (h 1) - w (h 2) = -1 := by simpa [hw2, ho2] using hw_edge (h 2)
  have ho13 : D.orientation (h 3) = !D.orientation (h 1) :=
    D.orientation_crossing_of_add_two_eq i (add_assoc q 1 2)
  rw [Fin.sum_univ_four]
  have hsign := crossingSign_eq_one_iff_orientation_underIncomingSlot_add_one D i
  rcases D.crossingSign_eq_one_or_neg_one i with hs1 | hs1
  · have ho1 : D.orientation (h 1) = true := hsign.mp hs1
    have ho3 : D.orientation (h 3) = false := by rw [ho13, ho1]; rfl
    have hr01 : w (h 0) - w (h 1) = -1 := by simpa [hw1, ho1] using hw_edge (h 1)
    have he1 : -w (h 1) = -w (h 2) + 1 := by omega
    have he3 : -w (h 3) = -w (h 2) + 1 := by omega
    simp only [underRelationEval, overRelationEval, hh, hh0, hs1, ↓reduceIte]
    simp only [ψ, ho0, ho1, ho2, ho3, hw0, hw3, he1, he3, Bool.false_eq_true, ↓reduceIte, T_add]
    ring
  · have ho1 : D.orientation (h 1) = false :=
      Bool.eq_false_iff.mpr fun ht ↦ (show D.crossingSign i ≠ 1 by omega) (hsign.mpr ht)
    have ho3 : D.orientation (h 3) = true := by rw [ho13, ho1]; rfl
    have hr01 : w (h 0) - w (h 1) = 1 := by simpa [hw1, ho1] using hw_edge (h 1)
    have he0 : -w (h 0) = -w (h 2) := by omega
    have he3 : -w (h 3) = -w (h 2) + (-1) := by omega
    simp only [underRelationEval, overRelationEval, hh, hh0, hs1,
      eq_false (by decide : (-1 : ℤ) ≠ 1), ↓reduceIte]
    simp only [ψ, ho0, ho1, ho2, ho3, hw0, hw1, he0, he3, Bool.false_eq_true, ↓reduceIte, T_add]
    ring

/-- Existential unit form of planar Alexander row redundancy on connected planar `D` (`1 ≤ n`). -/
theorem exists_isUnit_alexander_row_redundancy (hn : 1 ≤ n) (hplanar : D.toPDCode.IsPlanar)
    (hconn : MulAction.IsPretransitive
      (Subgroup.closure {D.crossingRotation, D.edgePair.val}) (Fin (4 * n))) :
    ∃ (u c : Fin n → ℤ[T;T⁻¹]), (∀ i : Fin n, IsUnit (u i) ∧ laurentEval (1 : ℤˣ) (u i) = 1) ∧
      ∀ x : PDEdge D.toPDCode → ℤ[T;T⁻¹],
        ∑ i : Fin n, (u i * underRelationEval D i x + c i * overRelationEval D i x) = 0 := by
  obtain ⟨w, hw_face, hw_edge⟩ := exists_planarWinding D hn hplanar hconn
  exact ⟨fun i ↦ T (-w (D.crossing i (underIncomingSlot D i + 2))),
    fun i ↦ if D.crossingSign i = 1 then T (-w (D.crossing i (underIncomingSlot D i + 2)))
      else -T (-w (D.crossing i (underIncomingSlot D i + 3))),
    fun _ ↦ ⟨isUnit_T _, by simp⟩, alexander_row_redundancy D w hw_face hw_edge⟩

private theorem exists_isUnit_alexander_row_redundancy_vec (hn : 1 ≤ n)
    (hplanar : D.toPDCode.IsPlanar)
    (hconn : MulAction.IsPretransitive
      (Subgroup.closure {D.crossingRotation, D.edgePair.val}) (Fin (4 * n))) :
    ∃ (u c : Fin n → ℤ[T;T⁻¹]), (∀ i : Fin n, IsUnit (u i) ∧ laurentEval (1 : ℤˣ) (u i) = 1) ∧
      ∑ i : Fin n, (u i • underRelationVec D i + c i • overRelationVec D i) = 0 := by
  obtain ⟨u, c, hu, hred⟩ := exists_isUnit_alexander_row_redundancy D hn hplanar hconn
  refine ⟨u, c, hu, funext fun e ↦ ?_⟩
  have h1 := hred (Pi.single e 1)
  have ho (i : Fin n) : overRelationEval D i (Pi.single e 1) = overRelationVec D i e := by
    simp [overRelationEval, overRelationVec, single_one_comm]
  have hu' (i : Fin n) : underRelationEval D i (Pi.single e 1) = underRelationVec D i e := by
    simp [underRelationEval, underRelationVec, single_one_comm]
  simpa [Finset.sum_apply, ho, hu'] using h1

private noncomputable def reducedAlexanderRaw (e₀ : PDEdge D.toPDCode) (v₀ : Fin n) :
    Matrix ({i : Fin n // i ≠ v₀} ⊕ Fin n) {e : PDEdge D.toPDCode // e ≠ e₀} ℤ[T;T⁻¹] :=
  Matrix.of fun r c ↦ match r with
    | .inl i => underRelationVec D i.1 c.1
    | .inr i => overRelationVec D i c.1

/-- Square `(2 * n - 1) × (2 * n - 1)` **reduced Alexander matrix** of `D : OrientedPDCode n`
obtained by killing base edge `e₀` and dropping under-crossing relation `v₀`. -/
noncomputable def reducedAlexanderMatrix (e₀ : PDEdge D.toPDCode) (v₀ : Fin n) :
    Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) ℤ[T;T⁻¹] :=
  (reducedAlexanderRaw D e₀ v₀).submatrix
    (reducedRowEquiv v₀).symm (reducedEdgeEquiv D.toPDCode e₀).symm

/-- Definitional unfolding of `reducedAlexanderMatrix`. -/
theorem reducedAlexanderMatrix_def (e₀ : PDEdge D.toPDCode) (v₀ : Fin n) :
    reducedAlexanderMatrix D e₀ v₀ =
      (Matrix.of fun (r : {i : Fin n // i ≠ v₀} ⊕ Fin n)
          (c : {e : PDEdge D.toPDCode // e ≠ e₀}) ↦
        match r with
        | .inl i => underRelationVec D i.1 c.1
        | .inr i => overRelationVec D i c.1).submatrix
        (reducedRowEquiv v₀).symm (reducedEdgeEquiv D.toPDCode e₀).symm := (rfl)

private theorem exists_reducedEdgePresentation
    (hplanar : D.toPDCode.IsPlanar)
    (hconn : MulAction.IsPretransitive
      (Subgroup.closure {D.crossingRotation, D.edgePair.val}) (Fin (4 * n)))
    (hc0 : D.crossinglessComponentCount = 0) (e₀ : PDEdge D.toPDCode) (v₀ : Fin n) :
    ∃ π : (Fin (2 * n - 1) → ℤ[T;T⁻¹]) →ₗ[ℤ[T;T⁻¹]] D.ReducedAlexanderModule,
      Function.Surjective π ∧
      LinearMap.ker π = LinearMap.range (reducedAlexanderMatrix D e₀ v₀).transpose.mulVecLin := by
  classical
  have hn : 1 ≤ n := by have := v₀.isLt; omega
  obtain ⟨h₀, hh₀⟩ := pdEdge_surjective D.toPDCode e₀
  let g₀ : Fin (4 * n) ⊕ Fin D.crossinglessComponentCount := .inl h₀
  let redEdgeGen : PDEdge D.toPDCode → D.ReducedAlexanderModule :=
    Quotient.lift (fun h ↦ D.reducedAlexanderGenerator g₀ (.inl h)) fun a b hab ↦ by
      rcases (D.edgePair.prop.involutive.sameCycle_iff a b).mp hab with rfl | rfl
      · rfl
      · exact D.reducedAlexanderGenerator_edgePair g₀ b
  have hred_e₀ : redEdgeGen e₀ = 0 := hh₀ ▸ D.reducedAlexanderGenerator_self g₀
  let ec := reducedEdgeEquiv D.toPDCode e₀; let er := reducedRowEquiv v₀; let K := Fin (2 * n - 1)
  let res : (PDEdge D.toPDCode → ℤ[T;T⁻¹]) →ₗ[ℤ[T;T⁻¹]] (K → ℤ[T;T⁻¹]) :=
    { toFun := fun w k ↦ w (ec.symm k).1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let π : (K → ℤ[T;T⁻¹]) →ₗ[ℤ[T;T⁻¹]] D.ReducedAlexanderModule :=
    Fintype.linearCombination ℤ[T;T⁻¹] (fun k : K ↦ redEdgeGen (ec.symm k).1)
  have hres_single (e : PDEdge D.toPDCode) :
      res (Pi.single e 1) = if he : e = e₀ then 0 else Pi.single (ec ⟨e, he⟩) 1 := by
    funext k; split_ifs with he
    · subst he; exact Pi.single_eq_of_ne (ec.symm k).2 1
    · by_cases hk : k = ec ⟨e, he⟩; · subst hk; simp [res]
      have hne : (ec.symm k).1 ≠ e := fun h ↦ hk <|
        (ec.apply_symm_apply k).symm.trans (congrArg ec (Subtype.ext h : ec.symm k = ⟨e, he⟩))
      simp [res, Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hk]
  have hπ_single (e : PDEdge D.toPDCode) : π (res (Pi.single e 1)) = redEdgeGen e := by
    rw [hres_single]; split_ifs with he
    · rw [he, map_zero, hred_e₀]
    · simp [π]
  have hπ_surj : Function.Surjective π := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← D.span_range_reducedAlexanderGenerator g₀,
      Submodule.span_le]
    rintro _ ⟨h | k, rfl⟩
    · exact ⟨res (Pi.single (pdEdge D.toPDCode h) 1), hπ_single (pdEdge D.toPDCode h)⟩
    · exact Fin.elim0 (hc0 ▸ k)
  let Rsub := LinearMap.range (reducedAlexanderMatrix D e₀ v₀).transpose.mulVecLin
  have hcol_mem (r : {i : Fin n // i ≠ v₀} ⊕ Fin n) :
      res (match r with | .inl i => underRelationVec D i.1 | .inr i => overRelationVec D i) ∈
        Rsub := by
    dsimp only [Rsub]; rw [Matrix.range_mulVecLin]; refine Submodule.subset_span ⟨er r,
      funext fun k ↦ ?_⟩
    dsimp only [er]; simp only [Matrix.col_apply, Matrix.transpose_apply, reducedAlexanderMatrix,
      Matrix.submatrix_apply, Equiv.symm_apply_apply]; rcases r with i | i <;> rfl
  refine ⟨π, hπ_surj, le_antisymm ?_ ?_⟩
  · obtain ⟨u, ccoef, hu, hvec_red⟩ :=
      exists_isUnit_alexander_row_redundancy_vec D hn hplanar hconn
    have hover_m (i : Fin n) : res (overRelationVec D i) ∈ Rsub := hcol_mem (.inr i)
    have hunder_m (i : Fin n) : res (underRelationVec D i) ∈ Rsub := by
      by_cases hi : i = v₀; swap; · exact hcol_mem (.inl ⟨i, hi⟩)
      subst i; obtain ⟨u₀, hu₀⟩ := (hu v₀).1
      have h1 : (∑ j : Fin n, u j • res (underRelationVec D j)) +
          ∑ j : Fin n, ccoef j • res (overRelationVec D j) = 0 := by
        rw [← Finset.sum_add_distrib]
        simpa only [map_zero, map_sum, map_add, LinearMap.map_smul] using congrArg res hvec_red
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v₀), add_assoc] at h1
      have hsum_m : (∑ j ∈ Finset.univ.erase v₀, u j • res (underRelationVec D j) +
          ∑ j : Fin n, ccoef j • res (overRelationVec D j)) ∈ Rsub :=
        add_mem (sum_mem fun j hj ↦ smul_mem _ _ (hcol_mem (.inl ⟨j, (Finset.mem_erase.mp hj).1⟩)))
          (sum_mem fun j _ ↦ smul_mem _ _ (hover_m j))
      have hm0 := smul_mem Rsub (↑u₀⁻¹ : ℤ[T;T⁻¹])
        (eq_neg_of_add_eq_zero_left h1 ▸ neg_mem hsum_m)
      rwa [smul_smul, ← hu₀, Units.inv_mul, one_smul] at hm0
    let qEdge : PDEdge D.toPDCode → (K → ℤ[T;T⁻¹]) ⧸ Rsub := fun e ↦ Rsub.mkQ (res (Pi.single e 1))
    let vLift : Fin (4 * n) ⊕ Fin D.crossinglessComponentCount → (K → ℤ[T;T⁻¹]) ⧸ Rsub
      | .inl h => qEdge (pdEdge D.toPDCode h) | .inr k => Fin.elim0 (hc0 ▸ k)
    have hcross (i : Fin n) (slot : Fin 4) :
        vLift (.inl (D.crossing i (slot + 2))) =
          D.alexanderWeight i slot • vLift (.inl (D.crossing i slot)) +
            (1 - D.alexanderWeight i slot) • vLift (.inl (D.crossing i (slot + 1))) := by
      let q := underIncomingSlot D i
      have hover_eq : qEdge (pdEdge D.toPDCode (D.crossing i (q + 1))) =
          qEdge (pdEdge D.toPDCode (D.crossing i (q + 3))) := by
        simpa [overRelationVec, qEdge, sub_eq_zero] using
          (Submodule.Quotient.mk_eq_zero Rsub).mpr (hover_m i)
      have hunder_eq : qEdge (pdEdge D.toPDCode (D.crossing i (q + 2))) =
          (T (D.crossingSign i) : ℤ[T;T⁻¹]) • qEdge (pdEdge D.toPDCode (D.crossing i q)) +
            ((1 : ℤ[T;T⁻¹]) - T (D.crossingSign i)) •
              qEdge (pdEdge D.toPDCode (D.crossing i (q + 1))) := by
        have hm := (Submodule.Quotient.mk_eq_zero Rsub).mpr (hunder_m i)
        simp only [underRelationVec, map_sub, sub_sub] at hm; exact eq_of_sub_eq_zero hm
      obtain ⟨s, rfl⟩ : ∃ s : Fin 4, q + s = slot := ⟨slot - q, add_sub_cancel q slot⟩
      fin_cases s
      · dsimp only [vLift]; simp only [Fin.zero_eta, add_zero]
        rw [alexanderWeight_underIncomingSlot]; exact hunder_eq
      · simpa [vLift, q, add_assoc, D.alexanderWeight_of_isOver
          (isOver_underIncomingSlot_add_one D i)] using hover_eq.symm
      · have hw02 := D.alexanderWeight_add_two_mul_alexanderWeight i q
        rw [alexanderWeight_underIncomingSlot] at hw02
        have h1 : D.alexanderWeight i (q + 2) • qEdge (pdEdge D.toPDCode (D.crossing i (q + 2))) =
            qEdge (pdEdge D.toPDCode (D.crossing i q)) + (D.alexanderWeight i (q + 2) - 1) •
              qEdge (pdEdge D.toPDCode (D.crossing i (q + 1))) := by
          rw [hunder_eq, smul_add, smul_smul, hw02, one_smul, smul_smul,
            show D.alexanderWeight i (q + 2) * (1 - T (D.crossingSign i)) =
              D.alexanderWeight i (q + 2) - 1 by linear_combination -hw02]
        have hg : qEdge (pdEdge D.toPDCode (D.crossing i q)) =
            D.alexanderWeight i (q + 2) • qEdge (pdEdge D.toPDCode (D.crossing i (q + 2))) +
              (1 - D.alexanderWeight i (q + 2)) •
                qEdge (pdEdge D.toPDCode (D.crossing i (q + 3))) := by rw [← hover_eq, h1]; module
        simpa [vLift, q, add_assoc] using hg
      · simpa [vLift, q, add_assoc, D.alexanderWeight_of_isOver
          (isOver_underIncomingSlot_add_three D i)] using hover_eq
    obtain ⟨ψ, hψ, -⟩ := D.existsUnique_reducedAlexanderLift g₀ vLift (fun _ ↦ by simp [vLift])
      hcross (by simp [vLift, g₀, hh₀, qEdge, hres_single])
    have hcomp : ψ.comp π = Rsub.mkQ := by
      ext k; obtain ⟨h, hh⟩ := pdEdge_surjective D.toPDCode (ec.symm k).1
      have hrg : redEdgeGen (ec.symm k).1 = D.reducedAlexanderGenerator g₀ (.inl h) := hh ▸ rfl
      simp [π, hrg, hψ, vLift, hh, qEdge, hres_single, (ec.symm k).2]
    intro x hx; change x ∈ Rsub
    rw [← Submodule.ker_mkQ Rsub, ← hcomp, LinearMap.mem_ker, LinearMap.comp_apply,
      LinearMap.mem_ker.mp hx, map_zero]
  · rw [Matrix.range_mulVecLin, Submodule.span_le]; rintro _ ⟨k, rfl⟩
    have hcol : (reducedAlexanderMatrix D e₀ v₀).transpose.col k =
        res (match er.symm k with
          | .inl i => underRelationVec D i.1 | .inr i => overRelationVec D i) := by
      funext j; simp only [Matrix.col_apply, Matrix.transpose_apply, reducedAlexanderMatrix,
        Matrix.submatrix_apply]; rcases er.symm k with i | i <;> rfl
    rw [SetLike.mem_coe, LinearMap.mem_ker, hcol]
    rcases er.symm k with i | i
    · simp only [underRelationVec, map_sub, map_smul, hπ_single]
      have hrel := D.reducedAlexanderGenerator_crossing_add_two g₀ i.1 (underIncomingSlot D i.1)
      rw [alexanderWeight_underIncomingSlot] at hrel
      exact sub_eq_zero.mpr (sub_eq_iff_eq_add.mpr (by simpa [redEdgeGen, pdEdge, add_comm]
        using hrel))
    · simp only [overRelationVec, map_sub, hπ_single]
      have hrel := D.reducedAlexanderGenerator_crossing_add_two g₀ i (underIncomingSlot D i + 1)
      rw [D.alexanderWeight_of_isOver (isOver_underIncomingSlot_add_one D i), one_smul, sub_self,
        zero_smul, add_zero, add_assoc, show (1 + 2 : Fin 4) = 3 from rfl] at hrel
      exact sub_eq_zero.mpr (by simpa [redEdgeGen, pdEdge] using hrel.symm)

/-- **Principality of `E₁(D)`**: on connected planar `D : OrientedPDCode n` with
`D.crossinglessComponentCount = 0`, `D.elementaryIdeal 1` is generated by
`(reducedAlexanderMatrix D e₀ v₀).det`. -/
theorem elementaryIdeal_one_eq_span_det_reducedAlexanderMatrix
    (hplanar : D.toPDCode.IsPlanar)
    (hconn : MulAction.IsPretransitive
      (Subgroup.closure {D.crossingRotation, D.edgePair.val}) (Fin (4 * n)))
    (hc0 : D.crossinglessComponentCount = 0) (e₀ : PDEdge D.toPDCode) (v₀ : Fin n) :
    D.elementaryIdeal 1 = Ideal.span {(reducedAlexanderMatrix D e₀ v₀).det} := by
  obtain ⟨π, hπ, hker⟩ := exists_reducedEdgePresentation D hplanar hconn hc0 e₀ v₀
  rw [D.elementaryIdeal_succ_eq_fittingIdeal_reduced 0,
    (reducedAlexanderMatrix D e₀ v₀).transpose.fittingIdeal_zero_eq_span_det_of_ker_eq_range
      hπ hker,
    Matrix.det_transpose]

private theorem crossingComponentCount_eq_one_and_crossingless_eq_zero {n : ℕ}
    (D : OrientedPDCode n) (hn : 1 ≤ n) (hcomp : D.componentCount = 1) :
    D.crossingComponentCount = 1 ∧ D.crossinglessComponentCount = 0 := by
  have hpos := D.toPDCode.crossingComponentCount_pos (by omega)
  have heq : D.crossingComponentCount + D.crossinglessComponentCount = 1 := hcomp; omega

/-- **Unimodularity at `T = 1` for knots**: when `D : OrientedPDCode n` is planar with
`D.componentCount = 1`, `laurentEval (1 : ℤˣ) (reducedAlexanderMatrix D e₀ v₀).det ∈ {1, -1}`. -/
theorem evalOne_det_reducedAlexanderMatrix_eq_one_or_neg_one
    (hplanar : D.toPDCode.IsPlanar) (hcomp : D.componentCount = 1)
    (e₀ : PDEdge D.toPDCode) (v₀ : Fin n) :
    laurentEval (1 : ℤˣ) (reducedAlexanderMatrix D e₀ v₀).det = 1 ∨
      laurentEval (1 : ℤˣ) (reducedAlexanderMatrix D e₀ v₀).det = -1 := by
  have hn : 1 ≤ n := by have := v₀.isLt; omega
  obtain ⟨hcc, _⟩ := crossingComponentCount_eq_one_and_crossingless_eq_zero D hn hcomp
  have hconn := isPretransitive_closure_of_crossingComponentCount_eq_one D.toPDCode hcc
  set d : ℤ := laurentEval (1 : ℤˣ) (reducedAlexanderMatrix D e₀ v₀).det
  suffices hd1 : d.natAbs = 1 by simpa using Int.natAbs_eq_iff.mp hd1
  by_contra hne1; obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne1; have : Fact p.Prime :=
    ⟨hp⟩
  let φp : ℤ[T;T⁻¹] →+* ZMod p := (Int.castRingHom (ZMod p)).comp (laurentEval (1 : ℤˣ)).toRingHom
  have hdet0 : ((reducedAlexanderMatrix D e₀ v₀).map φp).det = 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, RingHom.comp_apply]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd d p).mpr (Int.ofNat_dvd_left.mpr hpdvd)
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  let ec := reducedEdgeEquiv D.toPDCode e₀
  let x : PDEdge D.toPDCode → ZMod p := fun e ↦ if he : e = e₀ then 0 else v (ec ⟨e, he⟩)
  let ev : (PDEdge D.toPDCode → ℤ[T;T⁻¹]) →+ ZMod p :=
    { toFun := fun w ↦ ∑ k : Fin (2 * n - 1), φp (w (ec.symm k).1) * v k
      map_zero' := by simp, map_add' := fun _ _ ↦ by simp [add_mul, Finset.sum_add_distrib] }
  have hev_smul (r : ℤ[T;T⁻¹]) (w) : ev (r • w) = φp r * ev w := by
    simp [ev, mul_assoc, Finset.mul_sum]
  have hev_single (e : PDEdge D.toPDCode) : ev (Pi.single e 1) = x e := by
    by_cases he : e = e₀
    · subst he; simp only [ev, AddMonoidHom.coe_mk, ZeroHom.coe_mk, x, ↓reduceDIte]
      exact Finset.sum_eq_zero fun k _ ↦ by rw [Pi.single_eq_of_ne (ec.symm k).2, map_zero,
        zero_mul]
    · rw [show x e = v (ec ⟨e, he⟩) by simp [x, he]]
      refine (Fintype.sum_eq_single (ec ⟨e, he⟩) fun k hk ↦ ?_).trans (by simp)
      have hne : (ec.symm k).1 ≠ e := fun h ↦ hk <|
        (ec.apply_symm_apply k).symm.trans (congrArg ec (Subtype.ext h : ec.symm k = ⟨e, he⟩))
      simp [Pi.single_eq_of_ne hne]
  have hev_under (i : Fin n) : ev (underRelationVec D i) =
      x (pdEdge D.toPDCode (D.crossing i (underIncomingSlot D i + 2))) -
        x (pdEdge D.toPDCode (D.crossing i (underIncomingSlot D i))) := by
    simp [underRelationVec, map_sub, hev_smul, hev_single, φp]
  have hrow0 (r : {i : Fin n // i ≠ v₀} ⊕ Fin n) :
      ev (match r with | .inl i => underRelationVec D i.1 | .inr i => overRelationVec D i) = 0 := by
    have hr := congrFun hv0 (reducedRowEquiv v₀ r)
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, reducedAlexanderMatrix,
      Matrix.submatrix_apply, Equiv.symm_apply_apply,
        Pi.zero_apply] at hr; rcases r with i | i <;> exact hr
  have hover_x (i : Fin n) : x (pdEdge D.toPDCode (D.crossing i (underIncomingSlot D i + 1))) =
      x (pdEdge D.toPDCode (D.crossing i (underIncomingSlot D i + 3))) :=
    sub_eq_zero.mp (by simpa [overRelationVec, map_sub, hev_single] using hrow0 (.inr i))
  have hunder_ne (i : Fin n) (hi : i ≠ v₀) :
      x (pdEdge D.toPDCode (D.crossing i (underIncomingSlot D i + 2))) =
        x (pdEdge D.toPDCode (D.crossing i (underIncomingSlot D i))) :=
    sub_eq_zero.mp ((hev_under i).symm.trans (hrow0 (.inl ⟨i, hi⟩)))
  obtain ⟨u, _, hu, hvec_red⟩ := exists_isUnit_alexander_row_redundancy_vec D hn hplanar hconn
  have hunder_v₀ : x (pdEdge D.toPDCode (D.crossing v₀ (underIncomingSlot D v₀ + 2))) =
      x (pdEdge D.toPDCode (D.crossing v₀ (underIncomingSlot D v₀))) := by
    have hr := congrArg ev hvec_red
    simp only [map_zero, map_sum, map_add, hev_smul, show ∀ i, φp (u i) = 1 from fun i ↦ by
      simp [φp, (hu i).2], show ∀ i, ev (overRelationVec D i) = 0 from fun i ↦ hrow0 (.inr i),
      one_mul, mul_zero, add_zero] at hr
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v₀),
      Finset.sum_eq_zero fun i hi ↦ hrow0 (.inl ⟨i, (Finset.mem_erase.mp hi).1⟩),
      add_zero, hev_under] at hr; exact sub_eq_zero.mp hr
  have hturn (h : Fin (4 * n)) :
      x (pdEdge D.toPDCode (D.toPDCode.crossingTurn h)) = x (pdEdge D.toPDCode h) := by
    obtain ⟨p, rfl⟩ := D.halfEdge.surjective h; obtain ⟨⟨i, s0⟩, rfl⟩ :=
      (PDCode.crossingSlotEquiv n).surjective p
    rw [D.toPDCode.crossingTurn_crossing, PDCode.oppositeCrossingSlot_apply,
      ← PDCode.crossing_apply]
    have hall (j : Fin n) := if hj : j = v₀ then hj ▸ hunder_v₀ else hunder_ne j hj
    obtain ⟨s, rfl⟩ : ∃ s : Fin 4, underIncomingSlot D i + s = s0 := ⟨_, add_sub_cancel _ s0⟩
    fin_cases s <;> [simpa [add_assoc] using hall i; simpa [add_assoc] using (hover_x i).symm;
      simpa [add_assoc] using (hall i).symm; simpa [add_assoc] using hover_x i]
  have hsc_eq {a b : Fin (4 * n)} (hab : D.componentPerm.SameCycle a b) :
      x (pdEdge D.toPDCode b) = x (pdEdge D.toPDCode a) := by
    obtain ⟨m, rfl⟩ := hab.exists_nat_pow_eq; clear hab
    induction m with
    | zero => rfl
    | succ m ihm => rw [pow_succ', Perm.mul_apply, PDCode.componentPerm_apply, hturn,
      pdEdge_edgePair, ihm]
  obtain ⟨h₀, hh₀⟩ := pdEdge_surjective D.toPDCode e₀
  have horb2 : orbitCount D.componentPerm = 2 := by
    obtain ⟨k, hk⟩ := D.toPDCode.even_orbitCount_componentPerm
    have hc := D.toPDCode.crossingComponentCount_def.symm.trans hcc; omega
  let Q := Quotient (SameCycle.setoid D.componentPerm); let mk : Fin (4 * n) → Q := Quotient.mk _
  have hne_mk : mk h₀ ≠ mk (D.edgePair.val h₀) := fun heq ↦
    not_sameCycle_componentPerm_edgePair D.toPDCode h₀ (Quotient.exact heq)
  have hcardQ : Nat.card Q = 2 := (orbitCount_def D.componentPerm).symm.trans horb2
  have hall_zero (h : Fin (4 * n)) : x (pdEdge D.toPDCode h) = 0 := by
    have hcase : mk h = mk h₀ ∨ mk h = mk (D.edgePair.val h₀) := by
      by_contra! hne
      have hf : Function.Injective ![mk h₀, mk (D.edgePair.val h₀), mk h] := fun a b hab ↦ by
        fin_cases a <;> fin_cases b <;> simp_all [hne_mk.symm]
      exact absurd (by simpa using Nat.card_le_card_of_injective _ hf : 3 ≤ Nat.card Q) (by omega)
    rcases hcase with h1 | h2
    · rw [hsc_eq (Quotient.exact h1).symm, hh₀]; simp [x]
    · rw [hsc_eq (Quotient.exact h2).symm, pdEdge_edgePair, hh₀]; simp [x]
  apply hv_ne; ext k; obtain ⟨h, hh⟩ := pdEdge_surjective D.toPDCode (ec.symm k).1
  have hk := hall_zero h; rw [hh] at hk; simpa [x, (ec.symm k).2] using hk

private theorem natAbs_evalNegOne_det_reducedAlexanderMatrix_eq_natAbs_det_foxColoringMatrix
    (e₀ : PDEdge D.toPDCode) (v₀ : Fin n) :
    (laurentEval (-1 : ℤˣ) (reducedAlexanderMatrix D e₀ v₀).det).natAbs =
      (foxColoringMatrix D.toPDCode e₀ v₀).det.natAbs := by
  classical
  let fneg : ℤ[T;T⁻¹] →+* ℤ := (laurentEval (-1 : ℤˣ)).toRingHom
  let R := {i : Fin n // i ≠ v₀} ⊕ Fin n; let C := {e : PDEdge D.toPDCode // e ≠ e₀}
  let er := reducedRowEquiv v₀; let ec := reducedEdgeEquiv D.toPDCode e₀
  let A : Matrix R C ℤ := (reducedAlexanderRaw D e₀ v₀).map fneg
  let F : Matrix R C ℤ := Matrix.of fun r c ↦ match r with
    | .inl i => foxCrossingVec D.toPDCode i.1 c.1 | .inr i => foxOverVec D.toPDCode i c.1
  let B : Matrix {i : Fin n // i ≠ v₀} (Fin n) ℤ := Matrix.of fun i j ↦ if i.1 = j then 1 else 0
  let S : Matrix R R ℤ := Matrix.fromBlocks 1 B 0 1
  have hS_det : (S.submatrix er.symm er.symm).det = 1 := by
    rw [Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one,
      Matrix.det_one, mul_one]
  let d : R → ℤ := fun r ↦ match r with
    | .inl i => if D.overPair i.1 then 1 else -1
    | .inr i => if D.overPair i then (if underIncomingSlot D i = 0 then 1 else -1)
        else (if underIncomingSlot D i = 3 then 1 else -1)
  have hd_unit (r : R) : (d r).natAbs = 1 := by
    rcases r with i | i <;> (dsimp [d]; split_ifs <;> rfl)
  have hT_neg (i : Fin n) : fneg (T (D.crossingSign i)) = -1 := by
    rcases D.crossingSign_eq_one_or_neg_one i with h | h <;> rw [h] <;> simp [fneg]
  have hev_s (h : Fin (4 * n)) (c : C) :
      fneg ((Pi.single (M := fun _ ↦ ℤ[T;T⁻¹]) (pdEdge D.toPDCode h) 1) c.1) =
        (Pi.single (M := fun _ ↦ ℤ) (pdEdge D.toPDCode h) 1) c.1 := by
    by_cases he : c.1 = pdEdge D.toPDCode h <;> simp [he]
  have hSA : S * A = Matrix.diagonal d * F := by
    ext (i | i) c
    · rw [show (S * A) (.inl i) c = A (.inl i) c + A (.inr i.1) c by
        simp [S, B, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply], Matrix.diagonal_mul]
      dsimp [A, F, reducedAlexanderRaw, d]
      simp only [underRelationVec, overRelationVec, foxCrossingVec, Pi.sub_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, map_sub, map_mul, map_one, hT_neg, hev_s]
      have hq := isOver_underIncomingSlot D i.1; generalize underIncomingSlot D i.1 = q at hq ⊢
      fin_cases q <;> cases hb : D.overPair i.1 <;> simp_all [PDCode.isOver_def] <;> ring
    · rw [show (S * A) (.inr i) c = A (.inr i) c by
        simp [S, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply], Matrix.diagonal_mul]
      dsimp [A, F, reducedAlexanderRaw, d]
      simp only [overRelationVec, foxOverVec, Pi.sub_apply, map_sub, hev_s]
      have hq := isOver_underIncomingSlot D i; generalize underIncomingSlot D i = q at hq ⊢
      fin_cases q <;> cases hb : D.overPair i <;> simp_all [PDCode.isOver_def]
  have hsub : (S.submatrix er.symm er.symm) * (A.submatrix er.symm ec.symm) =
      Matrix.diagonal (d ∘ er.symm) * (F.submatrix er.symm ec.symm) := by
    rw [Matrix.submatrix_mul_equiv S A er.symm er.symm ec.symm, hSA,
      ← Matrix.submatrix_mul_equiv (Matrix.diagonal d) F er.symm er.symm ec.symm]; congr 1
    ext a b; by_cases hab : a = b; · subst hab; simp
    have hne : er.symm a ≠ er.symm b := fun h ↦ hab (er.symm.injective h); simp [hab, hne]
  have hdet_eq := congrArg (fun M : Matrix _ _ ℤ ↦ M.det.natAbs) hsub
  rw [Matrix.det_mul, Matrix.det_mul, Int.natAbs_mul, Int.natAbs_mul, hS_det, Int.natAbs_one,
    one_mul, Matrix.det_diagonal, show (∏ k : Fin (2 * n - 1), (d ∘ er.symm) k).natAbs = 1 by
      rw [Int.natAbs_prod]; exact Finset.prod_eq_one fun k _ ↦ hd_unit (er.symm k),
    one_mul] at hdet_eq
  have hmap : laurentEval (-1 : ℤˣ) (reducedAlexanderMatrix D e₀ v₀).det =
      (A.submatrix er.symm ec.symm).det := fneg.map_det (reducedAlexanderMatrix D e₀ v₀)
  have hF : F.submatrix er.symm ec.symm = foxColoringMatrix D.toPDCode e₀ v₀ := rfl
  rw [hF, ← hmap] at hdet_eq; exact hdet_eq

/-- **Specialization at `T = -1`**: on connected planar `D : OrientedPDCode n` with
`D.crossinglessComponentCount = 0`,
`|(laurentEval (-1 : ℤˣ) (reducedAlexanderMatrix D e₀ v₀).det)| = foxDeterminant D.toPDCode`. -/
theorem natAbs_evalNegOne_det_reducedAlexanderMatrix_eq_foxDeterminant
    (hplanar : D.toPDCode.IsPlanar)
    (hconn : MulAction.IsPretransitive
      (Subgroup.closure {D.crossingRotation, D.edgePair.val}) (Fin (4 * n)))
    (hc0 : D.crossinglessComponentCount = 0) (e₀ : PDEdge D.toPDCode) (v₀ : Fin n) :
    (laurentEval (-1 : ℤˣ) (reducedAlexanderMatrix D e₀ v₀).det).natAbs =
      foxDeterminant D.toPDCode := by
  have hn : 1 ≤ n := by have := v₀.isLt; omega
  let e_b := pdEdge D.toPDCode ⟨0, by omega⟩; let v_b : Fin n := ⟨0, hn⟩
  have hspan : Ideal.span {(reducedAlexanderMatrix D e₀ v₀).det} =
      Ideal.span {(reducedAlexanderMatrix D e_b v_b).det} := by
    rw [← elementaryIdeal_one_eq_span_det_reducedAlexanderMatrix D hplanar hconn hc0,
      ← elementaryIdeal_one_eq_span_det_reducedAlexanderMatrix D hplanar hconn hc0]
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hspan
  obtain ⟨η, k, hη, hu_eq⟩ := isUnit_iff_exists_zpow.mp u.isUnit
  have hu_abs : (laurentEval (-1 : ℤˣ) (u : ℤ[T;T⁻¹])).natAbs = 1 := by
    rw [hu_eq, map_mul, AlgHom.apply_laurentPolynomial_C_self, laurentEval_T, Int.natAbs_mul,
      show η.natAbs = 1 by rcases hη with rfl | rfl <;> rfl,
      Int.natAbs_eq_iff.mpr (Int.isUnit_iff.mp ((-1 : ℤˣ) ^ k).isUnit)]
  have heq_abs : (laurentEval (-1 : ℤˣ) (reducedAlexanderMatrix D e₀ v₀).det).natAbs =
      (laurentEval (-1 : ℤˣ) (reducedAlexanderMatrix D e_b v_b).det).natAbs := by
    rw [← hu, map_mul, Int.natAbs_mul, hu_abs, mul_one]
  rw [heq_abs, natAbs_evalNegOne_det_reducedAlexanderMatrix_eq_natAbs_det_foxColoringMatrix]
  simp [foxDeterminant, hn, e_b, v_b]

end ReducedAlexanderMatrix

/-! ### 5. Normalized Alexander Polynomial and Concrete Witnesses -/

section NormalizedAlexanderAndWitnesses

private theorem crossingComponentCount_of_zero (D : PDCode 0) : D.crossingComponentCount = 0 := by
  have : IsEmpty (Fin (4 * 0)) := ⟨fun x ↦ by have := x.isLt; omega⟩
  rw [PDCode.crossingComponentCount_def, orbitCount_def, Nat.card_of_isEmpty]

/-- **Normalized Alexander polynomial** `Δ_D(T) ∈ ℤ[T;T⁻¹]` of `D : OrientedPDCode n`: `1` when
`n = 0`, `normalizeAlexanderLaurent (reducedAlexanderMatrix D (pdEdge D 0) 0).det` when `1 ≤ n`
and `D.toPDCode.IsPlanar ∧ D.componentCount = 1`, and `0` otherwise. -/
noncomputable def normalizedAlexanderPoly {n : ℕ} (D : OrientedPDCode n) : ℤ[T;T⁻¹] :=
  if hn : n = 0 then 1
  else @ite _ (D.toPDCode.IsPlanar ∧ D.componentCount = 1) (Classical.propDecidable _)
    (normalizeAlexanderLaurent
      (reducedAlexanderMatrix D (pdEdge D.toPDCode ⟨0, by omega⟩) ⟨0, by omega⟩).det) 0

/-- Definitional unfolding of `normalizedAlexanderPoly`. -/
theorem normalizedAlexanderPoly_def {n : ℕ} (D : OrientedPDCode n) :
    normalizedAlexanderPoly D =
      if hn : n = 0 then 1
      else @ite _ (D.toPDCode.IsPlanar ∧ D.componentCount = 1) (Classical.propDecidable _)
        (normalizeAlexanderLaurent
          (reducedAlexanderMatrix D (pdEdge D.toPDCode ⟨0, by omega⟩) ⟨0, by omega⟩).det)
        0 := (rfl)

/-- Every `0`-crossing diagram has normalized Alexander polynomial `1`. -/
@[simp] theorem normalizedAlexanderPoly_of_zero_crossings (D : OrientedPDCode 0) :
    normalizedAlexanderPoly D = 1 := by simp [normalizedAlexanderPoly]

private theorem normalizedAlexanderPoly_of_pos {n : ℕ} (D : OrientedPDCode n) (hn : 0 < n)
    (hplanar : D.toPDCode.IsPlanar) (hcomp : D.componentCount = 1) :
    normalizedAlexanderPoly D = normalizeAlexanderLaurent
      (reducedAlexanderMatrix D (pdEdge D.toPDCode ⟨0, by omega⟩) ⟨0, hn⟩).det ∧
    (laurentEval (1 : ℤˣ)
        (reducedAlexanderMatrix D (pdEdge D.toPDCode ⟨0, by omega⟩) ⟨0, hn⟩).det = 1 ∨
      laurentEval (1 : ℤˣ)
        (reducedAlexanderMatrix D (pdEdge D.toPDCode ⟨0, by omega⟩) ⟨0, hn⟩).det = -1) := by
  classical
  exact ⟨by simp [normalizedAlexanderPoly, (show n ≠ 0 by omega), hplanar, hcomp],
    evalOne_det_reducedAlexanderMatrix_eq_one_or_neg_one D hplanar hcomp _ _⟩

/-- For every planar `1`-component `D : OrientedPDCode n`, `normalizedAlexanderPoly D` generates
`D.elementaryIdeal 1`. -/
theorem span_singleton_normalizedAlexanderPoly {n : ℕ} (D : OrientedPDCode n)
    (hplanar : D.toPDCode.IsPlanar) (hcomp : D.componentCount = 1) :
    Ideal.span {normalizedAlexanderPoly D} = D.elementaryIdeal 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hc0 := crossingComponentCount_of_zero D.toPDCode; have hsum := D.toPDCode.componentCount_eq
    rw [normalizedAlexanderPoly_of_zero_crossings, Ideal.span_singleton_one,
      D.elementaryIdeal_of_zero_crossings 1, show D.crossinglessComponentCount = 1 by omega]; simp
  · obtain ⟨hdef, hdet1⟩ := normalizedAlexanderPoly_of_pos D hn hplanar hcomp
    obtain ⟨hcc1, hcl0⟩ := crossingComponentCount_eq_one_and_crossingless_eq_zero D hn hcomp
    rw [hdef, span_singleton_normalizeAlexanderLaurent hdet1,
      elementaryIdeal_one_eq_span_det_reducedAlexanderMatrix D hplanar
        (isPretransitive_closure_of_crossingComponentCount_eq_one D.toPDCode hcc1) hcl0]

/-- On planar `1`-component `D : OrientedPDCode n`,
`laurentEval (1 : ℤˣ) (normalizedAlexanderPoly D) = 1`. -/
theorem evalOne_normalizedAlexanderPoly {n : ℕ} (D : OrientedPDCode n)
    (hplanar : D.toPDCode.IsPlanar) (hcomp : D.componentCount = 1) :
    laurentEval (1 : ℤˣ) (normalizedAlexanderPoly D) = 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn; · simp
  obtain ⟨hdef, hdet1⟩ := normalizedAlexanderPoly_of_pos D hn hplanar hcomp
  rw [hdef, evalOne_normalizeAlexanderLaurent hdet1]

/-- `normalizedAlexanderPoly D` is fixed by `normalizeAlexanderLaurent` on planar knots. -/
theorem normalizeAlexanderLaurent_normalizedAlexanderPoly {n : ℕ} (D : OrientedPDCode n)
    (hplanar : D.toPDCode.IsPlanar) (hcomp : D.componentCount = 1) :
    normalizeAlexanderLaurent (normalizedAlexanderPoly D) = normalizedAlexanderPoly D := by
  rcases Nat.eq_zero_or_pos n with rfl | hn; · simp
  obtain ⟨hdef, hdet1⟩ := normalizedAlexanderPoly_of_pos D hn hplanar hcomp
  rw [hdef, normalizeAlexanderLaurent_idem hdet1]

/-- On planar `1`-component `D : OrientedPDCode n`,
`foxDeterminant D.toPDCode = |laurentEval (-1 : ℤˣ) (normalizedAlexanderPoly D)|`. -/
theorem foxDeterminant_eq_natAbs_evalNegOne_normalizedAlexanderPoly {n : ℕ} (D : OrientedPDCode n)
    (hplanar : D.toPDCode.IsPlanar) (hcomp : D.componentCount = 1) :
    foxDeterminant D.toPDCode = (laurentEval (-1 : ℤˣ) (normalizedAlexanderPoly D)).natAbs := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hc' : D.toPDCode.componentCount = 1 := hcomp; simp [foxDeterminant, hc']
  · obtain ⟨hdef, hdet1⟩ := normalizedAlexanderPoly_of_pos D hn hplanar hcomp
    obtain ⟨hcc1, hcl0⟩ := crossingComponentCount_eq_one_and_crossingless_eq_zero D hn hcomp
    rw [hdef, natAbs_evalNegOne_normalizeAlexanderLaurent hdet1,
      natAbs_evalNegOne_det_reducedAlexanderMatrix_eq_foxDeterminant D hplanar
        (isPretransitive_closure_of_crossingComponentCount_eq_one D.toPDCode hcc1) hcl0]

/-- The `1`-crossing kink `PDCode.kink` has Fox determinant `1`. -/
@[simp] theorem foxDeterminant_kink : foxDeterminant PDCode.kink = 1 := by
  have hk_cr (t : Fin 4) : PDCode.kink.crossing 0 t = ⟨t.1, by omega⟩ :=
    Fin.ext (by rw [PDCode.kink_crossing, PDCode.crossingSlotEquiv_apply_val]; simp)
  have hslot (t : Fin 4) : PDCode.crossingSlotEquiv 1 (0, t) = ⟨t.1, by omega⟩ := by
    rw [← PDCode.kink_crossing, hk_cr]
  have hep0 : PDCode.kink.edgePair.val 0 = 1 := by
    have h := PDCode.kink_edgePair_apply 0 0
    simp only [hslot, PDCode.slotSmoothing_true, Perm.mul_apply] at h; rw [h]; decide
  have hep2 : PDCode.kink.edgePair.val 2 = 3 := by
    have h := PDCode.kink_edgePair_apply 0 2
    simp only [hslot, PDCode.slotSmoothing_true, Perm.mul_apply] at h; rw [h]; decide
  have he01 : pdEdge PDCode.kink 1 = pdEdge PDCode.kink 0 := by
    simpa [hep0] using pdEdge_edgePair PDCode.kink 0
  have he23 : pdEdge PDCode.kink 3 = pdEdge PDCode.kink 2 := by
    simpa [hep2] using pdEdge_edgePair PDCode.kink 2
  have hne : pdEdge PDCode.kink 2 ≠ pdEdge PDCode.kink 0 := by
    rw [ne_eq, pdEdge_eq_edge_iff, hep0]; decide
  have hsub : Subsingleton {e : PDEdge PDCode.kink // e ≠ pdEdge PDCode.kink 0} :=
    Finite.card_le_one_iff_subsingleton.mp <| by rw [Nat.card_eq_fintype_card,
      card_subtype_pdEdge_ne]
  have hrow : (reducedRowEquiv (0 : Fin 1)).symm 0 = .inr 0 := by
    rcases h : (reducedRowEquiv (0 : Fin 1)).symm 0 with ⟨i, hi⟩ | i
    · exact absurd (Subsingleton.elim i 0) hi
    · exact congrArg Sum.inr (Subsingleton.elim i 0)
  have hcol : (reducedEdgeEquiv PDCode.kink (pdEdge PDCode.kink 0)).symm 0 =
      ⟨pdEdge PDCode.kink 2, hne⟩ := Subsingleton.elim _ _
  simp only [foxDeterminant_def, le_refl, ↓reduceDIte]
  rw [show (⟨0, Nat.zero_lt_succ 3⟩ : Fin (4 * 1)) = 0 from rfl,
    show (⟨0, Nat.zero_lt_one⟩ : Fin 1) = 0 from rfl, Matrix.det_fin_one, foxColoringMatrix_def,
    Matrix.submatrix_apply, Matrix.of_apply, hrow, hcol]
  simp only [foxOverVec_def, PDCode.kink_overPair, ↓reduceIte, hk_cr 1, hk_cr 3, Fin.val_one,
    Fin.reduceFinMk, he01, he23, Pi.sub_apply, Pi.single_eq_of_ne hne, Pi.single_eq_same, zero_sub]
  rfl

/-- The right-handed trefoil `rightHandedTrefoilPDCode` has Conway-normalized Alexander polynomial
`T 1 - 1 + T (-1)`. -/
@[simp] theorem normalizedAlexanderPoly_rightHandedTrefoilPDCode :
    normalizedAlexanderPoly rightHandedTrefoilPDCode = T 1 - 1 + T (-1) := by
  let P : ℤ[T;T⁻¹] := T 1 - 1 + T (-1)
  have hp := isPlanar_rightHandedTrefoilPDCode; have hc := rightHandedTrefoilPDCode_componentCount
  have hspan : Ideal.span {normalizedAlexanderPoly rightHandedTrefoilPDCode} = Ideal.span {P} := by
    rw [span_singleton_normalizedAlexanderPoly rightHandedTrefoilPDCode hp hc,
      OrientedPDCode.elementaryIdeal_rightHandedTrefoilPDCode_one]
  have hP_ls : P = PaperLib.KnotTheory.lspaceAlexanderPoly [1, 0] := by
    rw [PaperLib.KnotTheory.lspaceAlexanderPoly_cons_of_ne_nil 1 (by decide),
      PaperLib.KnotTheory.lspaceAlexanderPoly_singleton]; simp [P]; ring
  have hmin : minExp P = -1 := by
    rw [hP_ls, PaperLib.KnotTheory.minExp_lspaceAlexanderPoly
      PaperLib.KnotTheory.isLSpaceExponentSeq_trefoil]; rfl
  have hmax : maxExp P = 1 := by
    rw [hP_ls, PaperLib.KnotTheory.maxExp_lspaceAlexanderPoly
      PaperLib.KnotTheory.isLSpaceExponentSeq_trefoil]; rfl
  have heq := normalizeAlexanderLaurent_eq_of_span_singleton_eq hspan
    (.inl (evalOne_normalizedAlexanderPoly rightHandedTrefoilPDCode hp hc))
  rwa [normalizeAlexanderLaurent_normalizedAlexanderPoly rightHandedTrefoilPDCode hp hc,
    show normalizeAlexanderLaurent P = P by simp [normalizeAlexanderLaurent, hmin, hmax, P]] at heq

/-- The right-handed trefoil diagram `rightHandedTrefoilPDCode` has Fox determinant `3`. -/
@[simp] theorem foxDeterminant_rightHandedTrefoilPDCode :
    foxDeterminant rightHandedTrefoilPDCode.toPDCode = 3 := by
  rw [foxDeterminant_eq_natAbs_evalNegOne_normalizedAlexanderPoly rightHandedTrefoilPDCode
      isPlanar_rightHandedTrefoilPDCode rightHandedTrefoilPDCode_componentCount,
    normalizedAlexanderPoly_rightHandedTrefoilPDCode,
    show laurentEval (-1 : ℤˣ) (T 1 - 1 + T (-1) : ℤ[T;T⁻¹]) = -3 by simp [map_add, map_sub]]; rfl

end NormalizedAlexanderAndWitnesses

end KnotTheory.AlternatingKauffmanAlex

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.KnotTheory.JonesPolynomial.RootOfUnityEvaluations.JonesRoots
public import PaperLib.KnotTheory.JonesPolynomial.RootOfUnityEvaluations.ProperLinkRadical

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Data.List.Rotate
import TauCeti.KnotTheory.Markov.Skein

/-!
# Evaluation of the Jones Polynomial at `I` (`T = exp(π I / 4)`), Proper Links, and Arf Invariant

This module builds directly on precompiled `TauCeti` braid, Markov-braid, and Seifert-matrix
carriers (via `JonesRoots` and `ProperLinkRadical`). It establishes Murakami's evaluation theorem
for the Jones polynomial `braidJones` at the primitive eighth root of unity
`unitZeta8 = exp(π I / 4)` (corresponding to `t = ζ₈² = I`), proper links `IsProperLink`,
component total linking `componentTotalLinking`, the modulo-`2` kernel of the Seifert intersection
form `seifertModTwoBilin`, `braidArfInvariant`, and the headline evaluation theorem
`jonesEval_atI_arfInvariant_properLink` together with concrete witnesses. All results are proved
under standard Lean axioms.
-/

public section

namespace KnotTheory.BMWTangleJonesRoots

open TauCeti LaurentPolynomial

/-! ### Section 1: The Eighth Root of Unity `ζ₈` and the Skein Relation -/

/-- The primitive eighth root of unity `ζ₈ = exp(π I / 4)` in `ℂˣ`, satisfying `ζ₈² = I`. -/
@[expose] noncomputable def unitZeta8 : ℂˣ :=
  Units.mk0 (Complex.exp (Real.pi * Complex.I / 4)) (Complex.exp_ne_zero _)

/-- Defining expression for `unitZeta8`. -/
theorem unitZeta8_def :
    unitZeta8 = Units.mk0 (Complex.exp (Real.pi * Complex.I / 4)) (Complex.exp_ne_zero _) :=
  rfl

/-- Underlying complex value of `unitZeta8`. -/
@[simp]
theorem val_unitZeta8 : (unitZeta8 : ℂ) = Complex.exp (Real.pi * Complex.I / 4) := rfl

/-- Trigonometric Cartesian form `√2 / 2 + (√2 / 2) * I` of `unitZeta8`. -/
theorem val_unitZeta8_eq :
    (unitZeta8 : ℂ) = (Real.sqrt 2 : ℂ) / 2 + ((Real.sqrt 2 : ℂ) / 2) * Complex.I := by
  rw [val_unitZeta8, show Real.pi * Complex.I / 4 = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  push_cast; ring

/-- Trigonometric Cartesian form `√2 / 2 - (√2 / 2) * I` of `unitZeta8⁻¹`. -/
theorem val_unitZeta8_inv_eq :
    ((unitZeta8⁻¹ : ℂˣ) : ℂ) = (Real.sqrt 2 : ℂ) / 2 - ((Real.sqrt 2 : ℂ) / 2) * Complex.I := by
  have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hprod : ((Real.sqrt 2 : ℂ) / 2 + ((Real.sqrt 2 : ℂ) / 2) * Complex.I) *
      ((Real.sqrt 2 : ℂ) / 2 - ((Real.sqrt 2 : ℂ) / 2) * Complex.I) = 1 := by
    calc _ = ((Real.sqrt 2 : ℂ) ^ 2 / 4) * (1 - Complex.I ^ 2) := by ring
      _ = (2 / 4 : ℂ) * (1 - (-1)) := by rw [hsq, Complex.I_sq]
      _ = 1 := by norm_num
  apply mul_left_cancel₀ unitZeta8.ne_zero
  rw [Units.mul_inv, val_unitZeta8_eq, hprod]

/-- Squaring `unitZeta8` gives `unitI`. -/
@[simp]
theorem unitZeta8_sq_eq_unitI : unitZeta8 ^ 2 = unitI := by
  ext
  rw [Units.val_pow_eq_pow_val, val_unitZeta8_eq, val_unitI]
  have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  calc ((Real.sqrt 2 : ℂ) / 2 + ((Real.sqrt 2 : ℂ) / 2) * Complex.I) ^ 2
      = ((Real.sqrt 2 : ℂ) ^ 2 / 4) * (1 + Complex.I ^ 2) +
          ((Real.sqrt 2 : ℂ) ^ 2 / 2) * Complex.I := by ring
    _ = Complex.I := by rw [hsq, Complex.I_sq]; norm_num

/-- Sum of `unitZeta8` and its inverse equals `√2`. -/
theorem val_unitZeta8_add_inv :
    (unitZeta8 : ℂ) + ((unitZeta8⁻¹ : ℂˣ) : ℂ) = (Real.sqrt 2 : ℂ) := by
  rw [val_unitZeta8_eq, val_unitZeta8_inv_eq]; ring

/-- Difference of `unitZeta8` and its inverse equals `I * √2`. -/
theorem val_unitZeta8_sub_inv :
    (unitZeta8 : ℂ) - ((unitZeta8⁻¹ : ℂˣ) : ℂ) = Complex.I * (Real.sqrt 2 : ℂ) := by
  rw [val_unitZeta8_eq, val_unitZeta8_inv_eq]; ring

/-- At `T = ζ₈`, the Jones skein relation simplifies to
`V(σᵢ c)(ζ₈) + V(σᵢ⁻¹ c)(ζ₈) = -√2 * V(c)(ζ₈)`. -/
theorem eval₂_unitZeta8_braidJones_skein {n : ℕ} (c : BraidGroup (n + 1)) (i : Fin n) :
    eval₂ (Int.castRingHom ℂ) unitZeta8
        (braidJones ⟨n, BraidGroup.sigma (n := n + 1) i * c⟩) +
      eval₂ (Int.castRingHom ℂ) unitZeta8
        (braidJones ⟨n, (BraidGroup.sigma (n := n + 1) i)⁻¹ * c⟩) =
      -(Real.sqrt 2 : ℂ) * eval₂ (Int.castRingHom ℂ) unitZeta8 (braidJones ⟨n, c⟩) := by
  have h := eval₂_braidJones_skein unitZeta8 c i
  have hm2 : ((unitZeta8⁻¹ ^ 2 : ℂˣ) : ℂ) = -Complex.I := by
    rw [inv_pow, unitZeta8_sq_eq_unitI]; exact val_unitI_inv
  have hp2 : (((unitZeta8⁻¹ ^ 2)⁻¹ : ℂˣ) : ℂ) = Complex.I := by
    rw [inv_pow, inv_inv, unitZeta8_sq_eq_unitI, val_unitI]
  rw [hm2, hp2, val_unitZeta8_sub_inv] at h
  have hmul := congrArg (Complex.I * ·) h
  set A := eval₂ (Int.castRingHom ℂ) unitZeta8
    (braidJones ⟨n, BraidGroup.sigma (n := n + 1) i * c⟩)
  set B := eval₂ (Int.castRingHom ℂ) unitZeta8
    (braidJones ⟨n, (BraidGroup.sigma (n := n + 1) i)⁻¹ * c⟩)
  set C := eval₂ (Int.castRingHom ℂ) unitZeta8 (braidJones ⟨n, c⟩)
  calc A + B = -(Complex.I ^ 2) * (A + B) := by rw [Complex.I_sq]; ring
    _ = Complex.I * (-Complex.I * A - Complex.I * B) := by ring
    _ = Complex.I * (Complex.I * (Real.sqrt 2 : ℂ) * C) := hmul
    _ = Complex.I ^ 2 * (Real.sqrt 2 : ℂ) * C := by ring
    _ = -(Real.sqrt 2 : ℂ) * C := by rw [Complex.I_sq]; ring

/-- Adding an uncrossed strand multiplies `braidJones` evaluated at `ζ₈` by `-√2`. -/
theorem eval₂_unitZeta8_braidJones_strandIncl {n : ℕ} (b : BraidGroup (n + 1)) :
    eval₂ (Int.castRingHom ℂ) unitZeta8 (braidJones ⟨n + 1, BraidGroup.strandIncl b⟩) =
      -(Real.sqrt 2 : ℂ) * eval₂ (Int.castRingHom ℂ) unitZeta8 (braidJones ⟨n, b⟩) := by
  rw [braidJones_strandIncl, map_mul, map_neg, map_add, eval₂_T, eval₂_T, _root_.zpow_one,
    _root_.zpow_neg_one, val_unitZeta8_add_inv]

/-! ### Section 2: Exact Murakami Gauss-Sum Formula via `MarkovBraid.eq_of_skein` -/

private def unusedLevelCount {n : ℕ} (w : BraidWord (n + 1)) : ℕ :=
  (Finset.univ.filter fun i : Fin (n + 1 - 1) ↦ ¬∃ x ∈ w, x.1 = i).card

private noncomputable def arfEvalWord {n : ℕ} (w : BraidWord (n + 1)) : ℂ :=
  (-Real.sqrt 2 : ℂ) ^ ((unusedLevelCount w : ℤ) - (w.seifertLoops.card : ℤ)) *
    (TauCeti.KnotTheory.seifertArfGaussSum w.seifertMatrix : ℂ)

private lemma neg_sqrt2_ne_zero : (-Real.sqrt 2 : ℂ) ≠ 0 := by norm_num

private lemma neg_sqrt2_sq : (-Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  rw [neg_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num

private lemma neg_sqrt2_zpow_neg_two_mul_two : (-Real.sqrt 2 : ℂ) ^ (-2 : ℤ) * 2 = 1 := by
  rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl, _root_.zpow_neg, _root_.zpow_natCast,
    neg_sqrt2_sq, inv_mul_cancel₀ (by norm_num)]

private lemma neg_sqrt2_zpow_neg_one_mul_two :
    (-Real.sqrt 2 : ℂ) ^ (-1 : ℤ) * 2 = (-Real.sqrt 2 : ℂ) := by
  rw [_root_.zpow_neg_one, ← neg_sqrt2_sq, sq, ← mul_assoc, inv_mul_cancel₀ neg_sqrt2_ne_zero,
    one_mul]

private lemma seifertArfGaussSum_zero_unit :
    TauCeti.KnotTheory.seifertArfGaussSum (0 : Matrix Unit Unit ℤ) = 2 := by
  classical
  rw [TauCeti.KnotTheory.seifertArfGaussSum_def]
  have hq : ∀ x : Unit → ZMod 2, TauCeti.KnotTheory.seifertModTwoQuad (0 : Matrix Unit Unit ℤ) x =
      0 := fun x ↦ by simp [TauCeti.KnotTheory.seifertModTwoQuad_def]
  simp [hq]

private lemma unusedLevelCount_congr {n : ℕ} {w w' : BraidWord (n + 1)}
    (h : ∀ i : Fin (n + 1 - 1), (∃ x ∈ w, x.1 = i) ↔ (∃ x ∈ w', x.1 = i)) :
    unusedLevelCount w = unusedLevelCount w' := by
  simp only [unusedLevelCount, h]

private lemma unusedLevelCount_insert_of_not_exists {n : ℕ} (u v : BraidWord (n + 1))
    (i : Fin (n + 1 - 1)) (ε : ℤˣ) (h : ¬∃ x ∈ u ++ v, x.1 = i) :
    unusedLevelCount (u ++ [(i, ε), (i, -ε)] ++ v) + 1 = unusedLevelCount (u ++ v) := by
  let s := Finset.univ.filter fun j : Fin (n + 1 - 1) ↦
    ¬∃ x ∈ u ++ [(i, ε), (i, -ε)] ++ v, x.1 = j
  let t := Finset.univ.filter fun j : Fin (n + 1 - 1) ↦ ¬∃ x ∈ u ++ v, x.1 = j
  have hi_not : i ∉ s := fun hi' ↦ (Finset.mem_filter.mp hi').2 ⟨(i, ε), by simp, rfl⟩
  have hst : insert i s = t := by
    ext j
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, s, t,
      List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    by_cases hji : j = i
    · subst hji
      exact iff_of_true (Or.inl rfl) fun ⟨x, hx, hxj⟩ ↦ h ⟨x, List.mem_append.mpr hx, hxj⟩
    · simp only [hji, false_or]
      refine ⟨fun h0 ⟨x, hx⟩ ↦ h0 ⟨x, ?_, hx.2⟩, fun h0 ⟨x, hx⟩ ↦ h0 ⟨x, ?_, hx.2⟩⟩
      · rcases hx.1 with h1 | h1
        · exact Or.inl (Or.inl h1)
        · exact Or.inr h1
      · rcases hx.1 with ((h1 | rfl | rfl) | h1)
        · exact Or.inl h1
        · exact absurd hx.2.symm hji
        · exact absurd hx.2.symm hji
        · exact Or.inr h1
  have hc := congrArg Finset.card hst
  rwa [Finset.card_insert_of_notMem hi_not] at hc

private lemma arfEvalWord_artinStep {n : ℕ} {w w' : BraidWord (n + 1)}
    (h : BraidWord.ArtinStep w w') : arfEvalWord w = arfEvalWord w' := by
  have hu : unusedLevelCount w = unusedLevelCount w' := unusedLevelCount_congr fun i ↦ by
    cases h <;> simp only [List.mem_append, List.mem_cons] <;> grind
  obtain ⟨ι, P, hP, hmat⟩ := BraidWord.exists_seifertMatrix_of_artinStep h
  have hcard : w'.seifertLoops.card = w.seifertLoops.card := by
    simpa only [Fintype.card_coe] using Fintype.card_congr ι
  have hG : TauCeti.KnotTheory.seifertArfGaussSum w'.seifertMatrix =
      TauCeti.KnotTheory.seifertArfGaussSum w.seifertMatrix := by
    rw [hmat, TauCeti.KnotTheory.seifertArfGaussSum_submatrix_equiv,
      TauCeti.KnotTheory.seifertArfGaussSum_congr hP]
  simp only [arfEvalWord, hu, hcard, hG]

private lemma arfEvalWord_insert {n : ℕ} (u v : BraidWord (n + 1)) (i : Fin (n + 1 - 1))
    (ε : ℤˣ) : arfEvalWord (u ++ [(i, ε), (i, -ε)] ++ v) = arfEvalWord (u ++ v) := by
  let w' : BraidWord (n + 1) := u ++ (i, ε) :: (i, -ε) :: v
  rw [show u ++ [(i, ε), (i, -ε)] ++ v = w' by simp [w']]
  by_cases hi : ∃ x ∈ u ++ v, x.1 = i
  · have hu : unusedLevelCount w' = unusedLevelCount (u ++ v) := unusedLevelCount_congr fun j ↦ by
      simp only [w', List.mem_append, List.mem_cons]
      obtain ⟨y, hy, hyi⟩ := hi
      refine ⟨fun ⟨x, hx, hxj⟩ ↦ ?_, fun ⟨x, hx, hxj⟩ ↦ ?_⟩
      · rcases hx with hx | rfl | rfl | hx
        · exact ⟨x, Or.inl hx, hxj⟩
        · exact ⟨y, List.mem_append.mp hy, hyi.trans hxj⟩
        · exact ⟨y, List.mem_append.mp hy, hyi.trans hxj⟩
        · exact ⟨x, Or.inr hx, hxj⟩
      · rcases hx with hx | hx
        · exact ⟨x, Or.inl hx, hxj⟩
        · exact ⟨x, Or.inr (Or.inr (Or.inr hx)), hxj⟩
    have hc : w'.seifertLoops.card = (u ++ v).seifertLoops.card + 2 := by
      simpa only [Fintype.card_coe] using BraidWord.card_seifertLoops_insert u v i ε hi
    have hG : TauCeti.KnotTheory.seifertArfGaussSum w'.seifertMatrix =
        2 * TauCeti.KnotTheory.seifertArfGaussSum (u ++ v).seifertMatrix := by
      rcases Int.units_eq_one_or ε with rfl | rfl
      · obtain ⟨ι, P, η, hP, hPV⟩ :=
          BraidWord.exists_seifertMatrix_insert_congr_enlargeRow u v i hi
        have h1 := congrArg TauCeti.KnotTheory.seifertArfGaussSum hPV
        rwa [TauCeti.KnotTheory.seifertArfGaussSum_congr hP,
          TauCeti.KnotTheory.seifertArfGaussSum_submatrix_equiv,
          TauCeti.KnotTheory.seifertArfGaussSum_enlargeRow] at h1
      · obtain ⟨ι, P, ξ, hP, hPV⟩ :=
          BraidWord.exists_seifertMatrix_insert_congr_enlargeColumn u v i hi
        have h1 := congrArg TauCeti.KnotTheory.seifertArfGaussSum hPV
        rw [TauCeti.KnotTheory.seifertArfGaussSum_congr hP,
          TauCeti.KnotTheory.seifertArfGaussSum_submatrix_equiv,
          TauCeti.KnotTheory.seifertArfGaussSum_enlargeColumn] at h1
        have hw'_eq : w' = u ++ (i, -1) :: (i, 1) :: v := by
          dsimp only [w']; rw [show (-(-1 : ℤˣ)) = 1 from by decide]
        rw [hw'_eq]; exact h1
    rw [arfEvalWord, arfEvalWord, hu, hc, hG]
    push_cast
    rw [show (unusedLevelCount (u ++ v) : ℤ) - ((u ++ v).seifertLoops.card + 2 : ℤ) =
        ((unusedLevelCount (u ++ v) : ℤ) - ((u ++ v).seifertLoops.card : ℤ)) + (-2 : ℤ) by ring,
      zpow_add₀ neg_sqrt2_ne_zero]
    linear_combination (TauCeti.KnotTheory.seifertArfGaussSum (u ++ v).seifertMatrix : ℂ) *
      (-Real.sqrt 2 : ℂ) ^ ((unusedLevelCount (u ++ v) : ℤ) - ((u ++ v).seifertLoops.card : ℤ)) *
      neg_sqrt2_zpow_neg_two_mul_two
  · have hu : unusedLevelCount w' + 1 = unusedLevelCount (u ++ v) := by
      simpa [w'] using unusedLevelCount_insert_of_not_exists u v i ε hi
    obtain ⟨ι, hι⟩ := BraidWord.exists_seifertMatrix_insert_eq_fromBlocks u v i ε hi
    have hc : w'.seifertLoops.card = (u ++ v).seifertLoops.card + 1 := by
      simpa [Fintype.card_coe] using (Fintype.card_congr ι).symm
    have hG : TauCeti.KnotTheory.seifertArfGaussSum w'.seifertMatrix =
        2 * TauCeti.KnotTheory.seifertArfGaussSum (u ++ v).seifertMatrix := by
      have h1 := congrArg TauCeti.KnotTheory.seifertArfGaussSum hι
      rw [TauCeti.KnotTheory.seifertArfGaussSum_submatrix_equiv,
        TauCeti.KnotTheory.seifertArfGaussSum_fromBlocks_zero,
        seifertArfGaussSum_zero_unit] at h1
      rw [h1]; ring
    rw [arfEvalWord, arfEvalWord, hc, hG]
    push_cast
    rw [show (unusedLevelCount w' : ℤ) - ((u ++ v).seifertLoops.card + 1 : ℤ) =
        ((unusedLevelCount (u ++ v) : ℤ) - ((u ++ v).seifertLoops.card : ℤ)) + (-2 : ℤ) by omega,
      zpow_add₀ neg_sqrt2_ne_zero]
    linear_combination (TauCeti.KnotTheory.seifertArfGaussSum (u ++ v).seifertMatrix : ℂ) *
      (-Real.sqrt 2 : ℂ) ^ ((unusedLevelCount (u ++ v) : ℤ) - ((u ++ v).seifertLoops.card : ℤ)) *
      neg_sqrt2_zpow_neg_two_mul_two

private lemma arfEvalWord_eq_of_toBraid_eq {n : ℕ} {w w' : BraidWord (n + 1)}
    (h : w.toBraid = w'.toBraid) : arfEvalWord w = arfEvalWord w' :=
  BraidWord.WordEquiv.induction (motive := fun u v ↦ arfEvalWord u = arfEvalWord v)
    arfEvalWord_artinStep
    (fun hs ↦ by cases hs with
      | insert u v i ε => exact (arfEvalWord_insert u v i ε).symm
      | delete u v i ε => exact arfEvalWord_insert u v i ε)
    (fun _ ↦ rfl) (fun _ ih ↦ ih.symm) (fun _ _ ih₁ ih₂ ↦ ih₁.trans ih₂)
    ((BraidWord.toBraid_eq_iff_wordEquiv (w := w) (w' := w')).mp h)

private lemma arfEvalWord_append_singleton {n : ℕ} (x : Fin (n + 1 - 1) × ℤˣ)
    (v : BraidWord (n + 1)) : arfEvalWord (v ++ [x]) = arfEvalWord (x :: v) := by
  let xv : BraidWord (n + 1) := x :: v
  have hu : unusedLevelCount (v ++ [x]) = unusedLevelCount xv :=
    unusedLevelCount_congr fun i ↦ by simp [xv, or_comm]
  obtain ⟨ι, P, hP, hmat⟩ := BraidWord.exists_seifertMatrix_append_singleton x v
  have hc : (v ++ [x]).seifertLoops.card = xv.seifertLoops.card := by
    simpa only [Fintype.card_coe] using Fintype.card_congr ι
  have hG : TauCeti.KnotTheory.seifertArfGaussSum (v ++ [x]).seifertMatrix =
      TauCeti.KnotTheory.seifertArfGaussSum xv.seifertMatrix := by
    rw [hmat, TauCeti.KnotTheory.seifertArfGaussSum_submatrix_equiv,
      TauCeti.KnotTheory.seifertArfGaussSum_congr hP]
  simp only [arfEvalWord, hu, hc, hG, xv]

private lemma arfEvalWord_rotate {n : ℕ} (w : BraidWord (n + 1)) (k : ℕ) :
    arfEvalWord (w.rotate k) = arfEvalWord w :=
  List.apply_rotate_of_append_singleton arfEvalWord arfEvalWord_append_singleton w k

private lemma unusedLevelCount_stabilize {n : ℕ} (w : BraidWord (n + 1)) (ε : ℤˣ) :
    unusedLevelCount (w.stabilize ε) = unusedLevelCount w := by
  let s := Finset.univ.filter fun i : Fin (n + 1 - 1) ↦ ¬∃ x ∈ w, x.1 = i
  let t := Finset.univ.filter fun i : Fin (n + 2 - 1) ↦ ¬∃ x ∈ w.stabilize ε, x.1 = i
  change t.card = s.card
  refine (Finset.card_nbij (fun i : Fin n ↦ i.castSucc) ?_
    (fun a _ b _ h ↦ Fin.castSucc_injective _ h) ?_).symm
  · intro i hi
    simp only [s, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [t, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      BraidWord.stabilize_def, BraidWord.strandIncl_def, List.mem_append, List.mem_map,
      List.mem_singleton]
    rintro ⟨y, (⟨x, hx, rfl⟩ | rfl), hy⟩
    · exact hi ⟨x, hx, Fin.castSucc_injective _ hy⟩
    · exact Fin.castSucc_ne_last i hy.symm
  · intro j hj
    simp only [t, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      BraidWord.stabilize_def, BraidWord.strandIncl_def, List.mem_append, List.mem_map,
      List.mem_singleton] at hj
    have hne : (j : Fin (n + 1)) ≠ Fin.last n :=
      fun h ↦ hj ⟨(Fin.last n, ε), Or.inr rfl, h.symm⟩
    obtain ⟨i, hi⟩ := Fin.eq_castSucc_of_ne_last hne
    refine ⟨i, ?_, hi⟩
    simp only [s, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    rintro ⟨x, hx, hxi⟩
    exact hj ⟨(x.1.castSucc, x.2), Or.inl ⟨x, hx, rfl⟩,
      Fin.ext (by simp [hi, hxi])⟩

private lemma arfEvalWord_stabilize {n : ℕ} (w : BraidWord (n + 1)) (ε : ℤˣ) :
    arfEvalWord (w.stabilize ε) = arfEvalWord w := by
  obtain ⟨ι, hmat⟩ := BraidWord.exists_seifertMatrix_stabilize w ε
  have hc : (w.stabilize ε).seifertLoops.card = w.seifertLoops.card := by
    simpa only [Fintype.card_coe] using Fintype.card_congr ι
  have hG : TauCeti.KnotTheory.seifertArfGaussSum (w.stabilize ε).seifertMatrix =
      TauCeti.KnotTheory.seifertArfGaussSum w.seifertMatrix := by
    rw [hmat, TauCeti.KnotTheory.seifertArfGaussSum_submatrix_equiv]
  rw [arfEvalWord, arfEvalWord, unusedLevelCount_stabilize, hc, hG]

private noncomputable def arfEvalMarkov (β : MarkovBraid) : ℂ :=
  MarkovBraid.liftWord arfEvalWord β

private lemma arfEvalMarkov_mk {n : ℕ} (w : BraidWord (n + 1)) :
    arfEvalMarkov ⟨n, w.toBraid⟩ = arfEvalWord w :=
  MarkovBraid.liftWord_mk _ arfEvalWord_eq_of_toBraid_eq w

private lemma arfEvalMarkov_eq_of_markovEquiv {β γ : MarkovBraid} (h : MarkovEquiv β γ) :
    arfEvalMarkov β = arfEvalMarkov γ :=
  MarkovEquiv.liftWord_eq arfEvalWord arfEvalWord_eq_of_toBraid_eq arfEvalWord_rotate
    arfEvalWord_stabilize h

private lemma unusedLevelCount_strandIncl {n : ℕ} (w : BraidWord (n + 1)) :
    unusedLevelCount w.strandIncl = unusedLevelCount w + 1 := by
  let s := Finset.univ.filter fun i : Fin (n + 1 - 1) ↦ ¬∃ x ∈ w, x.1 = i
  let t := Finset.univ.filter fun i : Fin (n + 2 - 1) ↦ ¬∃ x ∈ w.strandIncl, x.1 = i
  change t.card = s.card + 1
  have hlast : (Fin.last n : Fin (n + 2 - 1)) ∈ t := by
    simp only [t, Finset.mem_filter, Finset.mem_univ, true_and, BraidWord.strandIncl_def,
      List.mem_map]
    rintro ⟨y, ⟨x, _, rfl⟩, hy⟩
    exact Fin.castSucc_ne_last _ hy
  have hcard : (t.erase (Fin.last n)).card = s.card := by
    refine (Finset.card_nbij (fun i : Fin n ↦ i.castSucc) ?_
      (fun a _ b _ h ↦ Fin.castSucc_injective _ h) ?_).symm
    · intro i hi
      simp only [s, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [t, Finset.mem_coe, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
        BraidWord.strandIncl_def, List.mem_map]
      refine ⟨Fin.castSucc_ne_last i, ?_⟩
      rintro ⟨y, ⟨x, hx, rfl⟩, hy⟩
      exact hi ⟨x, hx, Fin.castSucc_injective _ hy⟩
    · intro j hj
      simp only [t, Finset.mem_coe, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
        BraidWord.strandIncl_def, List.mem_map] at hj
      obtain ⟨i, hi⟩ := Fin.eq_castSucc_of_ne_last hj.1
      refine ⟨i, ?_, hi⟩
      simp only [s, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      rintro ⟨x, hx, hxi⟩
      exact hj.2 ⟨(x.1.castSucc, x.2), ⟨x, hx, rfl⟩,
        Fin.ext (by simp [hi, hxi])⟩
  rw [Finset.card_erase_of_mem hlast] at hcard
  have hpos : 0 < t.card := Finset.card_pos.mpr ⟨Fin.last n, hlast⟩
  omega

private lemma levelAt_strandIncl {n : ℕ} (w : BraidWord (n + 1)) (k : ℕ) :
    w.strandIncl.levelAt k = w.levelAt k := by
  simp only [BraidWord.levelAt_def, BraidWord.strandIncl_def, List.getElem?_map,
    Option.map_map, Function.comp_def, Fin.val_castSucc]

private lemma signAt_strandIncl {n : ℕ} (w : BraidWord (n + 1)) (k : ℕ) :
    w.strandIncl.signAt k = w.signAt k := by
  simp only [BraidWord.signAt_def, BraidWord.strandIncl_def, List.getElem?_map,
    Option.map_map, Function.comp_def]

private lemma seifertLoops_strandIncl {n : ℕ} (w : BraidWord (n + 1)) :
    w.strandIncl.seifertLoops = w.seifertLoops := by
  ext p
  simp only [BraidWord.mem_seifertLoops, BraidWord.isSeifertLoop_iff, BraidWord.length_strandIncl,
    levelAt_strandIncl]

private lemma arfEvalWord_strandIncl {n : ℕ} (w : BraidWord (n + 1)) :
    arfEvalWord w.strandIncl = -(Real.sqrt 2 : ℂ) * arfEvalWord w := by
  have hloops := seifertLoops_strandIncl w
  let e : w.strandIncl.seifertLoops ≃ w.seifertLoops :=
    Equiv.subtypeEquivRight fun p ↦ by rw [hloops]
  have hmat : w.strandIncl.seifertMatrix = w.seifertMatrix.submatrix e e := by
    ext a b
    have he : ∀ c, (e c).1 = c.1 := fun _ ↦ rfl
    simp only [BraidWord.seifertMatrix_apply, Matrix.submatrix_apply, levelAt_strandIncl,
      signAt_strandIncl, he]
    exact if_congr (e.apply_eq_iff_eq).symm rfl rfl
  have hc : w.strandIncl.seifertLoops.card = w.seifertLoops.card := by rw [hloops]
  have hG : TauCeti.KnotTheory.seifertArfGaussSum w.strandIncl.seifertMatrix =
      TauCeti.KnotTheory.seifertArfGaussSum w.seifertMatrix := by
    rw [hmat, TauCeti.KnotTheory.seifertArfGaussSum_submatrix_equiv]
  rw [arfEvalWord, arfEvalWord, unusedLevelCount_strandIncl, hc, hG]
  push_cast
  rw [show (unusedLevelCount w + 1 : ℤ) - (w.seifertLoops.card : ℤ) =
      1 + ((unusedLevelCount w : ℤ) - (w.seifertLoops.card : ℤ)) by ring,
    zpow_add₀ neg_sqrt2_ne_zero, _root_.zpow_one]
  ring

private lemma seifertArfGaussSum_add_diagonal_single_neg_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) (α : ι) :
    TauCeti.KnotTheory.seifertArfGaussSum (V + Matrix.diagonal (Pi.single α (-1))) +
        TauCeti.KnotTheory.seifertArfGaussSum V =
      2 * TauCeti.KnotTheory.seifertArfGaussSum (V.submatrix ((↑) : {c // c ≠ α} → ι) (↑)) := by
  classical
  rw [TauCeti.KnotTheory.seifertArfGaussSum_def, TauCeti.KnotTheory.seifertArfGaussSum_def,
    TauCeti.KnotTheory.seifertArfGaussSum_def]
  let e : (({c // c ≠ α} → ZMod 2) × ZMod 2) ≃ (ι → ZMod 2) :=
    { toFun := fun ⟨y, b⟩ z ↦ if hz : z = α then b else y ⟨z, hz⟩
      invFun := fun x ↦ (fun c ↦ x c.1, x α)
      left_inv := fun ⟨y, b⟩ ↦ by
        refine Prod.ext (funext fun ⟨c, hc⟩ ↦ ?_) ?_
        · dsimp; simp [hc]
        · dsimp; simp
      right_inv := fun x ↦ funext fun z ↦ by
        dsimp; split_ifs with h
        · subst h; rfl
        · rfl }
  rw [← e.sum_comp, ← e.sum_comp, Fintype.sum_prod_type, Fintype.sum_prod_type,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hsub : TauCeti.KnotTheory.seifertModTwoQuad V (e (y, 0)) =
      TauCeti.KnotTheory.seifertModTwoQuad (V.submatrix ((↑) : {c // c ≠ α} → ι) (↑)) y := by
    have he0 : e (y, 0) α = 0 := dite_eq_left_iff.mpr fun h ↦ absurd rfl h
    have he_ne : ∀ c : {c // c ≠ α}, e (y, 0) c.1 = y c := fun c ↦ by
      dsimp only [e]; simp [c.2]
    simp only [TauCeti.KnotTheory.seifertModTwoQuad_def, Matrix.submatrix_apply]
    have hsplit : ∀ f : ι → ZMod 2, (∑ i : ι, f i) = f α + ∑ i : {c // c ≠ α}, f i.1 :=
      fun f ↦ by
        rw [← Finset.add_sum_erase _ f (Finset.mem_univ α)]
        congr 1
        exact Finset.sum_subtype (Finset.univ.erase α) (p := (· ≠ α))
          (fun _ ↦ by simp [Finset.mem_erase]) f
    rw [hsplit]
    simp only [he0, zero_mul, Finset.sum_const_zero, zero_add]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hsplit]
    simp only [he0, mul_zero, zero_add, he_ne]
  have hdiag : ∀ x : ι → ZMod 2,
      TauCeti.KnotTheory.seifertModTwoQuad (V + Matrix.diagonal (Pi.single α (-1))) x =
        TauCeti.KnotTheory.seifertModTwoQuad V x + x α := fun x ↦ by
    simp only [TauCeti.KnotTheory.seifertModTwoQuad_def, Matrix.add_apply, Matrix.diagonal_apply,
      Int.cast_add, add_mul, mul_add, Finset.sum_add_distrib]
    have hsingle : (∑ i : ι, ∑ j : ι,
        x i * ((if i = j then (Pi.single α (-1) : ι → ℤ) i else 0 : ℤ) : ZMod 2) * x j) =
        x α := by
      have hinner : ∀ i : ι,
          (∑ j : ι, x i *
            ((if i = j then (Pi.single α (-1) : ι → ℤ) i else 0 : ℤ) : ZMod 2) * x j) =
          if i = α then x α * x α else 0 := fun i ↦ by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have h0 : ∑ j ∈ Finset.univ.erase i, x i *
            ((if i = j then (Pi.single α (-1) : ι → ℤ) i else 0 : ℤ) : ZMod 2) * x j = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            have hne : i ≠ j := fun h ↦ (Finset.mem_erase.mp hj).1 h.symm
            simp [hne]
        rw [h0, add_zero, ite_eq_left rfl]
        by_cases hi : i = α
        · subst hi; simp [Pi.single_eq_same]
        · simp [hi]
      simp_rw [hinner]
      have hsq : x α * x α = x α := by
        have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
        rcases hz2 (x α) with h | h <;> simp [h]
      simp [hsq]
    rw [hsingle]
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  rw [huniv, Finset.sum_pair h01, Finset.sum_pair h01, hdiag (e (y, 0)), hdiag (e (y, 1))]
  have he0 : e (y, 0) α = 0 := dite_eq_left_iff.mpr fun h ↦ absurd rfl h
  have he1 : e (y, 1) α = 1 := dite_eq_left_iff.mpr fun h ↦ absurd rfl h
  rw [he0, he1, add_zero, hsub]
  have hflip : ∀ z : ZMod 2, (-1 : ℤ) ^ (z + 1).val + (-1 : ℤ) ^ z.val = 0 := by decide
  have hf := hflip (TauCeti.KnotTheory.seifertModTwoQuad V (e (y, 1)))
  omega

section AppendSkein

private lemma isSeifertLoop_append_singleton_last {n : ℕ} {v : BraidWord n} {i : Fin (n - 1)}
    {t : ℕ} (ht : t < v.length) (htl : v.levelAt t = some (i : ℕ))
    (htg : ∀ k, t < k → v.levelAt k ≠ some (i : ℕ)) (ε : ℤˣ) :
    (v ++ [(i, ε)]).IsSeifertLoop (t, v.length) := by
  refine (BraidWord.isSeifertLoop_iff _).2 ⟨ht, by simp, ?_, fun k hk hk' ↦ ?_⟩
  · simp only
    rw [BraidWord.levelAt_append_singleton_length,
      BraidWord.levelAt_append_singleton_of_lt v _ ht, htl]
  · simp only at hk hk'
    rw [BraidWord.levelAt_append_singleton_of_lt v _ hk,
      BraidWord.levelAt_append_singleton_of_lt v _ ht, htl]
    exact htg k hk'

private lemma isSeifertLoop_append_singleton_cases {n : ℕ} {v : BraidWord n} {i : Fin (n - 1)}
    {t : ℕ} (ht : t < v.length) (htl : v.levelAt t = some (i : ℕ))
    (htg : ∀ k, t < k → v.levelAt k ≠ some (i : ℕ)) {ε : ℤˣ} {c : ℕ × ℕ}
    (hc : (v ++ [(i, ε)]).IsSeifertLoop c) : c.2 < v.length ∨ c = (t, v.length) := by
  obtain ⟨h12, h2, hl, hb⟩ := (BraidWord.isSeifertLoop_iff _).1 hc
  simp only [List.length_append, List.length_singleton] at h2
  rcases Nat.lt_or_ge c.2 v.length with h | h
  · exact Or.inl h
  · right
    have h2' : c.2 = v.length := by omega
    have h1 : c.1 < v.length := h2' ▸ h12
    rw [h2', BraidWord.levelAt_append_singleton_length,
      BraidWord.levelAt_append_singleton_of_lt v _ h1] at hl
    have hle : c.1 ≤ t := not_lt.1 fun hlt ↦ htg _ hlt hl.symm
    have hge : t ≤ c.1 := not_lt.1 fun hlt ↦ hb t (h2' ▸ ht) hlt (by
      rw [BraidWord.levelAt_append_singleton_of_lt v _ ht,
        BraidWord.levelAt_append_singleton_of_lt v _ h1, htl, ← hl])
    exact Prod.ext (le_antisymm hle hge) h2'

private def appendLastLoop {n : ℕ} {v : BraidWord n} {i : Fin (n - 1)} {t : ℕ} (ht : t < v.length)
    (htl : v.levelAt t = some (i : ℕ)) (htg : ∀ k, t < k → v.levelAt k ≠ some (i : ℕ))
    (ε : ℤˣ) : (v ++ [(i, ε)]).seifertLoops :=
  ⟨(t, v.length),
    (BraidWord.mem_seifertLoops _).2 (isSeifertLoop_append_singleton_last ht htl htg ε)⟩

private lemma snd_lt_length_of_ne_appendLastLoop {n : ℕ} {v : BraidWord n} {i : Fin (n - 1)}
    {t : ℕ} (ht : t < v.length) (htl : v.levelAt t = some (i : ℕ))
    (htg : ∀ k, t < k → v.levelAt k ≠ some (i : ℕ)) {ε : ℤˣ} {c : (v ++ [(i, ε)]).seifertLoops}
    (hc : c ≠ appendLastLoop ht htl htg ε) : c.1.2 < v.length :=
  (isSeifertLoop_append_singleton_cases ht htl htg
    ((BraidWord.mem_seifertLoops _).1 c.2)).resolve_right fun h ↦ hc (Subtype.ext h)

private lemma seifertMatrix_append_singleton_one_submatrix {n : ℕ} {v : BraidWord n}
    {i : Fin (n - 1)} {t : ℕ} (ht : t < v.length) (htl : v.levelAt t = some (i : ℕ))
    (htg : ∀ k, t < k → v.levelAt k ≠ some (i : ℕ)) :
    (v ++ [(i, 1)]).seifertMatrix.submatrix
        (Equiv.subtypeEquivRight (BraidWord.mem_seifertLoops_append_singleton_iff v i (-1) 1))
        (Equiv.subtypeEquivRight (BraidWord.mem_seifertLoops_append_singleton_iff v i (-1) 1)) =
      (v ++ [(i, -1)]).seifertMatrix +
        Matrix.diagonal (Pi.single (appendLastLoop ht htl htg (-1)) (-1)) := by
  ext a b
  obtain ⟨⟨a₁, a₂⟩, ha⟩ := a; obtain ⟨⟨b₁, b₂⟩, hb⟩ := b
  have hα : ((⟨(a₁, a₂), ha⟩ : (v ++ [(i, -1)]).seifertLoops) =
      appendLastLoop ht htl htg (-1)) ↔ a₂ = v.length := by
    refine ⟨fun h ↦ congrArg (fun c : (v ++ [(i, -1)]).seifertLoops ↦ c.1.2) h, fun h ↦ ?_⟩
    rcases isSeifertLoop_append_singleton_cases ht htl htg
        ((BraidWord.mem_seifertLoops _).1 ha) with h' | h'
    · exact absurd h (Nat.ne_of_lt h')
    · exact Subtype.ext h'
  obtain ⟨ha12, ha2, -, -⟩ :=
    (BraidWord.isSeifertLoop_iff _).1 ((BraidWord.mem_seifertLoops _).1 ha)
  obtain ⟨hb12, hb2, -, -⟩ :=
    (BraidWord.isSeifertLoop_iff _).1 ((BraidWord.mem_seifertLoops _).1 hb)
  simp only [List.length_append, List.length_singleton] at ha2 hb2
  have ha1 : a₁ < v.length := by omega
  have hb1 : b₁ < v.length := by omega
  simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.diagonal_apply,
    BraidWord.seifertMatrix_apply, EmbeddingLike.apply_eq_iff_eq, Subtype.mk.injEq, Prod.mk.injEq,
    Equiv.subtypeEquivRight_apply_coe, BraidWord.levelAt_append_singleton,
    BraidWord.signAt_append_singleton_of_lt v (i, 1) ha1,
    BraidWord.signAt_append_singleton_of_lt v (i, -1) ha1,
    BraidWord.signAt_append_singleton, Units.val_one, Units.val_neg]
  by_cases hab : a₁ = b₁ ∧ a₂ = b₂
  · obtain ⟨rfl, rfl⟩ := hab
    simp only [and_self, ite_true, Pi.single_apply, hα]
    by_cases h2 : a₂ = v.length
    · rcases BraidWord.signAt_eq_one_or_eq_neg_one v ha1 with hs | hs <;> simp [h2, hs]
    · simp [h2]
  · simp only [hab, ite_false, add_zero]
    rcases eq_or_ne a₂ b₁ with rfl | h <;> simp [hb1.ne, *]

private def appendLastLoopComplEquiv {n : ℕ} {v : BraidWord n} {i : Fin (n - 1)} {t : ℕ}
    (ht : t < v.length) (htl : v.levelAt t = some (i : ℕ))
    (htg : ∀ k, t < k → v.levelAt k ≠ some (i : ℕ)) (ε : ℤˣ) :
    {c : (v ++ [(i, ε)]).seifertLoops // c ≠ appendLastLoop ht htl htg ε} ≃ v.seifertLoops where
  toFun c := ⟨c.1.1, (BraidWord.mem_seifertLoops _).2
    ((BraidWord.isSeifertLoop_append_singleton_iff v _
      (snd_lt_length_of_ne_appendLastLoop ht htl htg c.2)).1
      ((BraidWord.mem_seifertLoops _).1 c.1.2))⟩
  invFun d := by
    have hd := (BraidWord.mem_seifertLoops _).1 d.2
    have hd2 : d.1.2 < v.length := ((BraidWord.isSeifertLoop_iff _).1 hd).2.1
    refine ⟨⟨d.1, (BraidWord.mem_seifertLoops _).2
      ((BraidWord.isSeifertLoop_append_singleton_iff v _ hd2).2 hd)⟩, fun h ↦ ?_⟩
    have : d.1.2 = v.length := congrArg (fun c : (v ++ [(i, ε)]).seifertLoops ↦ c.1.2) h
    omega
  left_inv _ := rfl
  right_inv _ := rfl

private lemma seifertMatrix_append_singleton_submatrix_ne {n : ℕ} {v : BraidWord n}
    {i : Fin (n - 1)} {t : ℕ} (ht : t < v.length) (htl : v.levelAt t = some (i : ℕ))
    (htg : ∀ k, t < k → v.levelAt k ≠ some (i : ℕ)) (ε : ℤˣ) :
    (v ++ [(i, ε)]).seifertMatrix.submatrix
        ((↑) : {c // c ≠ appendLastLoop ht htl htg ε} → _) (↑) =
      v.seifertMatrix.submatrix (appendLastLoopComplEquiv ht htl htg ε)
        (appendLastLoopComplEquiv ht htl htg ε) := by
  ext a b
  have ha2 := snd_lt_length_of_ne_appendLastLoop ht htl htg a.2
  have hb2 := snd_lt_length_of_ne_appendLastLoop ht htl htg b.2
  have ha1 : a.1.1.1 < v.length :=
    ((BraidWord.isSeifertLoop_iff _).1 ((BraidWord.mem_seifertLoops _).1 a.1.2)).1.trans ha2
  have hb1 : b.1.1.1 < v.length :=
    ((BraidWord.isSeifertLoop_iff _).1 ((BraidWord.mem_seifertLoops _).1 b.1.2)).1.trans hb2
  simp only [Matrix.submatrix_apply, BraidWord.seifertMatrix_apply, appendLastLoopComplEquiv,
    Equiv.coe_fn_mk, Subtype.ext_iff, BraidWord.levelAt_append_singleton_of_lt v _ ha1,
    BraidWord.levelAt_append_singleton_of_lt v _ hb1,
    BraidWord.signAt_append_singleton_of_lt v _ ha1,
    BraidWord.signAt_append_singleton_of_lt v _ ha2]

private lemma arfEvalWord_append_singleton_skein {n : ℕ} (v : BraidWord (n + 1))
    (i : Fin (n + 1 - 1)) :
    arfEvalWord (v ++ [(i, 1)]) + arfEvalWord (v ++ [(i, -1)]) =
      -(Real.sqrt 2 : ℂ) * arfEvalWord v := by
  by_cases hi : ∃ x ∈ v, x.1 = i
  · obtain ⟨x₀, hx₀, hx₀i⟩ := hi
    obtain ⟨t, ht, htl, htg⟩ := BraidWord.exists_last_levelAt v ⟨x₀, hx₀, congrArg Fin.val hx₀i⟩
    have hu (ε : ℤˣ) : unusedLevelCount (v ++ [(i, ε)]) = unusedLevelCount v :=
      unusedLevelCount_congr fun j ↦ by
        simp only [List.mem_append, List.mem_singleton]
        exact ⟨fun ⟨y, hy, hyj⟩ ↦ hy.elim (fun hy ↦ ⟨y, hy, hyj⟩)
            (fun hy ↦ ⟨x₀, hx₀, hx₀i.trans ((congrArg Prod.fst hy).symm.trans hyj)⟩),
          fun ⟨y, hy, hyj⟩ ↦ ⟨y, Or.inl hy, hyj⟩⟩
    have hc (ε : ℤˣ) : (v ++ [(i, ε)]).seifertLoops.card = v.seifertLoops.card + 1 := by
      let α := appendLastLoop ht htl htg ε
      let f := appendLastLoopComplEquiv ht htl htg ε
      let e : (v ++ [(i, ε)]).seifertLoops ≃ v.seifertLoops ⊕ Unit :=
        { toFun := fun c ↦ if hc' : c = α then Sum.inr () else Sum.inl (f ⟨c, hc'⟩)
          invFun := Sum.elim (fun d ↦ (f.symm d).1) (fun _ ↦ α)
          left_inv := fun c ↦ by
            by_cases hc' : c = α
            · simp [hc']
            · simp [hc', Equiv.symm_apply_apply]
          right_inv := fun s ↦ by
            cases s with
            | inl d =>
              have hne : (f.symm d).1 ≠ α := (f.symm d).2
              simp [hne]
            | inr u => cases u; simp }
      simpa [Fintype.card_coe] using Fintype.card_congr e
    have hGsum : TauCeti.KnotTheory.seifertArfGaussSum (v ++ [(i, 1)]).seifertMatrix +
        TauCeti.KnotTheory.seifertArfGaussSum (v ++ [(i, -1)]).seifertMatrix =
        2 * TauCeti.KnotTheory.seifertArfGaussSum v.seifertMatrix := by
      have hsub := congrArg TauCeti.KnotTheory.seifertArfGaussSum
        (seifertMatrix_append_singleton_one_submatrix ht htl htg)
      rw [TauCeti.KnotTheory.seifertArfGaussSum_submatrix_equiv] at hsub
      rw [hsub, seifertArfGaussSum_add_diagonal_single_neg_one,
        seifertMatrix_append_singleton_submatrix_ne ht htl htg (-1),
        TauCeti.KnotTheory.seifertArfGaussSum_submatrix_equiv]
    rw [arfEvalWord, arfEvalWord, arfEvalWord, hu 1, hu (-1), hc 1, hc (-1), ← mul_add]
    push_cast
    rw [← Int.cast_add, hGsum, show (unusedLevelCount v : ℤ) - (v.seifertLoops.card + 1 : ℤ) =
        ((unusedLevelCount v : ℤ) - (v.seifertLoops.card : ℤ)) + (-1 : ℤ) by ring,
      zpow_add₀ neg_sqrt2_ne_zero]
    push_cast
    linear_combination (TauCeti.KnotTheory.seifertArfGaussSum v.seifertMatrix : ℂ) *
      (-Real.sqrt 2 : ℂ) ^ ((unusedLevelCount v : ℤ) - (v.seifertLoops.card : ℤ)) *
      neg_sqrt2_zpow_neg_one_mul_two
  · have hu (ε : ℤˣ) : unusedLevelCount (v ++ [(i, ε)]) + 1 = unusedLevelCount v := by
      let s := Finset.univ.filter fun j : Fin (n + 1 - 1) ↦ ¬∃ x ∈ v ++ [(i, ε)], x.1 = j
      let t := Finset.univ.filter fun j : Fin (n + 1 - 1) ↦ ¬∃ x ∈ v, x.1 = j
      have hi_not : i ∉ s := by simp [s]
      have hst : insert i s = t := by
        ext j
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
          List.mem_append, List.mem_singleton, s, t]
        by_cases hji : j = i
        · subst hji; exact iff_of_true (Or.inl rfl) hi
        · simp only [hji, false_or]
          exact ⟨fun h0 ⟨x, hx, hxj⟩ ↦ h0 ⟨x, Or.inl hx, hxj⟩,
            fun h0 ⟨x, hx, hxj⟩ ↦ hx.elim (fun hx ↦ h0 ⟨x, hx, hxj⟩)
              (fun hx ↦ absurd (congrArg Prod.fst hx ▸ hxj).symm hji)⟩
      have hc := congrArg Finset.card hst
      rwa [Finset.card_insert_of_notMem hi_not] at hc
    have hloops (ε : ℤˣ) : (v ++ [(i, ε)]).seifertLoops = v.seifertLoops := by
      ext p; simp only [BraidWord.mem_seifertLoops]
      refine ⟨fun hp ↦ ?_, fun hp ↦ (BraidWord.isSeifertLoop_append_singleton_iff _ _
          ((BraidWord.isSeifertLoop_iff _).1 hp).2.1).mpr hp⟩
      have hlt : p.2 < v.length := by
        obtain ⟨h12, h2, hl, -⟩ := (BraidWord.isSeifertLoop_iff _).1 hp
        simp only [List.length_append, List.length_singleton] at h2
        by_contra hge
        have hp2 : p.2 = v.length := by omega
        have hp1 : p.1 < v.length := by omega
        rw [hp2, BraidWord.levelAt_append_singleton_length,
          BraidWord.levelAt_append_singleton_of_lt v _ hp1, eq_comm,
          BraidWord.levelAt_eq_some_iff] at hl
        exact hi ⟨v[p.1], List.getElem_mem hl.1, Fin.ext hl.2⟩
      exact (BraidWord.isSeifertLoop_append_singleton_iff _ _ hlt).mp hp
    have hG (ε : ℤˣ) : TauCeti.KnotTheory.seifertArfGaussSum (v ++ [(i, ε)]).seifertMatrix =
        TauCeti.KnotTheory.seifertArfGaussSum v.seifertMatrix := by
      let e : (v ++ [(i, ε)]).seifertLoops ≃ v.seifertLoops :=
        Equiv.subtypeEquivRight fun p ↦ by rw [hloops ε]
      have hmat : (v ++ [(i, ε)]).seifertMatrix = v.seifertMatrix.submatrix e e := by
        ext a b
        have ha2 : a.1.2 < v.length := ((BraidWord.isSeifertLoop_iff _).1
          ((BraidWord.mem_seifertLoops _).1 (e a).2)).2.1
        have ha1 : a.1.1 < v.length := ((BraidWord.isSeifertLoop_iff _).1
          ((BraidWord.mem_seifertLoops _).1 (e a).2)).1.trans ha2
        have hb2 : b.1.2 < v.length := ((BraidWord.isSeifertLoop_iff _).1
          ((BraidWord.mem_seifertLoops _).1 (e b).2)).2.1
        have hb1 : b.1.1 < v.length := ((BraidWord.isSeifertLoop_iff _).1
          ((BraidWord.mem_seifertLoops _).1 (e b).2)).1.trans hb2
        simp only [BraidWord.seifertMatrix_apply, Matrix.submatrix_apply,
          BraidWord.levelAt_append_singleton_of_lt v _ ha1,
          BraidWord.levelAt_append_singleton_of_lt v _ hb1,
          BraidWord.signAt_append_singleton_of_lt v _ ha1,
          BraidWord.signAt_append_singleton_of_lt v _ ha2]
        exact if_congr (e.apply_eq_iff_eq).symm rfl rfl
      rw [hmat, TauCeti.KnotTheory.seifertArfGaussSum_submatrix_equiv]
    have hc (ε : ℤˣ) : (v ++ [(i, ε)]).seifertLoops.card = v.seifertLoops.card := by rw [hloops ε]
    rw [arfEvalWord, arfEvalWord, arfEvalWord, hc 1, hc (-1), hG 1, hG (-1)]
    have hexp (ε : ℤˣ) : (unusedLevelCount (v ++ [(i, ε)]) : ℤ) - (v.seifertLoops.card : ℤ) =
        ((unusedLevelCount v : ℤ) - (v.seifertLoops.card : ℤ)) + (-1 : ℤ) := by
      have := hu ε; omega
    rw [hexp 1, hexp (-1), zpow_add₀ neg_sqrt2_ne_zero]
    linear_combination (TauCeti.KnotTheory.seifertArfGaussSum v.seifertMatrix : ℂ) *
      (-Real.sqrt 2 : ℂ) ^ ((unusedLevelCount v : ℤ) - (v.seifertLoops.card : ℤ)) *
      neg_sqrt2_zpow_neg_one_mul_two

end AppendSkein

private lemma eval₂_unitZeta8_braidJones_eq_arfEvalMarkov :
    (fun γ ↦ eval₂ (Int.castRingHom ℂ) unitZeta8 (braidJones γ)) = arfEvalMarkov := by
  refine MarkovBraid.eq_of_skein (M := ℂ) unitI (-Complex.I * (Real.sqrt 2 : ℂ))
    (-(Real.sqrt 2 : ℂ))
    (fun _ _ h ↦ congrArg _ (braidJones_eq_of_markovEquiv h))
    (fun _ _ h ↦ arfEvalMarkov_eq_of_markovEquiv h)
    (fun n c i ↦ by
      simp only [smul_eq_mul, val_unitI, val_unitI_inv]
      have h := eval₂_unitZeta8_braidJones_skein c i
      linear_combination Complex.I * h)
    (fun n c i ↦ by
      simp only [smul_eq_mul, val_unitI, val_unitI_inv]
      obtain ⟨v, rfl⟩ := BraidWord.toBraid_surjective c
      let i' : Fin (n + 1 - 1) := i
      have hconj (ε : ℤˣ) :
          MarkovEquiv ⟨n, (BraidGroup.sigma (n := n + 1) i) ^ (ε : ℤ) * v.toBraid⟩
            ⟨n, (v ++ [(i', ε)]).toBraid⟩ := by
        refine (IsMarkovMove.conj ((BraidGroup.sigma (n := n + 1) i) ^ (ε : ℤ) * v.toBraid)
          v.toBraid).markovEquiv.symm.trans ?_
        have heq : v.toBraid * ((BraidGroup.sigma (n := n + 1) i) ^ (ε : ℤ) * v.toBraid) *
            v.toBraid⁻¹ = (v ++ [(i', ε)]).toBraid := by
          rw [BraidWord.toBraid_append (w := v) (w' := [(i', ε)]),
            BraidWord.toBraid_cons, BraidWord.toBraid_nil, mul_one]
          change v.toBraid * ((BraidGroup.sigma (n := n + 1) i) ^ (ε : ℤ) * v.toBraid) *
            v.toBraid⁻¹ = v.toBraid * (BraidGroup.sigma (n := n + 1) i) ^ (ε : ℤ)
          group
        rw [heq]
      have hpos := arfEvalMarkov_eq_of_markovEquiv (hconj 1)
      have hneg := arfEvalMarkov_eq_of_markovEquiv (hconj (-1))
      simp only [Units.val_one, _root_.zpow_one, Units.val_neg, _root_.zpow_neg] at hpos hneg
      rw [hpos, hneg, arfEvalMarkov_mk, arfEvalMarkov_mk, arfEvalMarkov_mk]
      have hs := arfEvalWord_append_singleton_skein v i'
      linear_combination Complex.I * hs)
    (fun n b ↦ by simpa [smul_eq_mul] using eval₂_unitZeta8_braidJones_strandIncl b)
    (fun n b ↦ by
      simp only [smul_eq_mul]
      obtain ⟨w, rfl⟩ := BraidWord.toBraid_surjective b
      rw [← BraidWord.toBraid_strandIncl, arfEvalMarkov_mk, arfEvalMarkov_mk]
      exact arfEvalWord_strandIncl w)
    (by
      rw [braidJones_one_zero, map_one, arfEvalMarkov,
        MarkovBraid.liftWord_eq_of_toBraid_eq _ arfEvalWord_eq_of_toBraid_eq
          (w := ([] : BraidWord 1)) BraidWord.toBraid_nil,
        arfEvalWord]
      have hu : unusedLevelCount ([] : BraidWord 1) = 0 := by simp [unusedLevelCount]
      have : IsEmpty (BraidWord.seifertLoops ([] : BraidWord 1)) := ⟨fun ⟨p, hp⟩ ↦ by
        simp [BraidWord.mem_seifertLoops, BraidWord.isSeifertLoop_iff] at hp⟩
      have hl : BraidWord.seifertLoops ([] : BraidWord 1) = ∅ := by
        ext p; simp [BraidWord.mem_seifertLoops, BraidWord.isSeifertLoop_iff]
      have hcard : (BraidWord.seifertLoops ([] : BraidWord 1)).card = 0 := by rw [hl]; rfl
      rw [hu, hcard, TauCeti.KnotTheory.seifertArfGaussSum_of_isEmpty]
      simp)

/-- **Murakami's Gauss-sum formula**: evaluating `braidJones β` at `ζ₈ = exp(π I / 4)` equals
`(-√2) ^ (u - m) * seifertArfGaussSum w.seifertMatrix` for any representing braid word `w`. -/
theorem eval₂_unitZeta8_braidJones_eq_arfGaussSum (β : MarkovBraid)
    {w : BraidWord (β.predStrands + 1)} (hw : w.toBraid = β.braid) :
    eval₂ (Int.castRingHom ℂ) unitZeta8 (braidJones β) =
      (-Real.sqrt 2 : ℂ) ^
        (((Finset.univ.filter fun i : Fin β.predStrands ↦ ¬∃ x ∈ w, x.1 = i).card : ℤ) -
          (w.seifertLoops.card : ℤ)) *
        (TauCeti.KnotTheory.seifertArfGaussSum w.seifertMatrix : ℂ) := by
  rw [congrFun eval₂_unitZeta8_braidJones_eq_arfEvalMarkov β, arfEvalMarkov,
    MarkovBraid.liftWord_eq_of_toBraid_eq _ arfEvalWord_eq_of_toBraid_eq hw, arfEvalWord,
    unusedLevelCount]
  congr 2

/-! ### Section 3: General Matrix Gauss-Sum Radical and Polarization Lemmas -/

private lemma zmod2_neg_one_pow_val_add (a b : ZMod 2) :
    (-1 : ℤ) ^ (a + b).val = (-1 : ℤ) ^ a.val * (-1 : ℤ) ^ b.val := by
  revert a b; decide

private lemma seifertModTwoBilin_apply_eq_zero_of_mem_ker_right {ι : Type*} [Fintype ι]
    (V : Matrix ι ι ℤ) {u : ι → ZMod 2}
    (hu : u ∈ LinearMap.ker (TauCeti.KnotTheory.seifertModTwoBilin V)) (x : ι → ZMod 2) :
    TauCeti.KnotTheory.seifertModTwoBilin V x u = 0 := by
  have h1 : TauCeti.KnotTheory.seifertModTwoBilin V u x = 0 := by
    rw [LinearMap.mem_ker.mp hu, LinearMap.zero_apply]
  have h2 := TauCeti.KnotTheory.isAlt_seifertModTwoBilin V (x + u)
  simp only [map_add, LinearMap.add_apply, TauCeti.KnotTheory.isAlt_seifertModTwoBilin V x,
    TauCeti.KnotTheory.isAlt_seifertModTwoBilin V u, h1, add_zero, zero_add] at h2
  exact h2

/-- If there exists `u` in `LinearMap.ker (seifertModTwoBilin V)` with
`seifertModTwoQuad V u ≠ 0`, then the Arf Gauss sum `seifertArfGaussSum V` vanishes. -/
theorem seifertArfGaussSum_eq_zero_of_exists_ker_seifertModTwoQuad_ne_zero
    {ι : Type*} [Fintype ι] (V : Matrix ι ι ℤ)
    (hu : ∃ u ∈ LinearMap.ker (TauCeti.KnotTheory.seifertModTwoBilin V),
      TauCeti.KnotTheory.seifertModTwoQuad V u ≠ 0) :
    TauCeti.KnotTheory.seifertArfGaussSum V = 0 := by
  classical
  have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  obtain ⟨u, hu_ker, hu_q⟩ := hu
  have hu_one : TauCeti.KnotTheory.seifertModTwoQuad V u = 1 := by
    rcases hz2 (TauCeti.KnotTheory.seifertModTwoQuad V u) with h0 | h1
    · exact absurd h0 hu_q
    · exact h1
  have hterm : ∀ x : ι → ZMod 2,
      (-1 : ℤ) ^ (TauCeti.KnotTheory.seifertModTwoQuad V (x + u)).val =
        -((-1 : ℤ) ^ (TauCeti.KnotTheory.seifertModTwoQuad V x).val) := fun x ↦ by
    rw [TauCeti.KnotTheory.seifertModTwoQuad_add,
      seifertModTwoBilin_apply_eq_zero_of_mem_ker_right V hu_ker x, add_zero, hu_one,
      zmod2_neg_one_pow_val_add, ZMod.val_one, pow_one, mul_neg_one]
  have hsum : TauCeti.KnotTheory.seifertArfGaussSum V =
      -TauCeti.KnotTheory.seifertArfGaussSum V := by
    rw [TauCeti.KnotTheory.seifertArfGaussSum_def]
    calc ∑ x : ι → ZMod 2, (-1 : ℤ) ^ (TauCeti.KnotTheory.seifertModTwoQuad V x).val
        = ∑ x : ι → ZMod 2,
            (-1 : ℤ) ^ (TauCeti.KnotTheory.seifertModTwoQuad V (x + u)).val :=
          (Equiv.sum_comp (Equiv.addRight u)
            fun z ↦ (-1 : ℤ) ^ (TauCeti.KnotTheory.seifertModTwoQuad V z).val).symm
      _ = ∑ x : ι → ZMod 2, -((-1 : ℤ) ^ (TauCeti.KnotTheory.seifertModTwoQuad V x).val) :=
          Finset.sum_congr rfl fun x _ ↦ hterm x
      _ = -∑ x : ι → ZMod 2, (-1 : ℤ) ^ (TauCeti.KnotTheory.seifertModTwoQuad V x).val := by
          rw [Finset.sum_neg_distrib]
      _ = -TauCeti.KnotTheory.seifertArfGaussSum V := by
          rw [TauCeti.KnotTheory.seifertArfGaussSum_def]
  omega

/-- If `seifertModTwoQuad V` vanishes identically on
`LinearMap.ker (seifertModTwoBilin V)`, then `(seifertArfGaussSum V) ^ 2` equals
`2 ^ (Fintype.card ι + Module.finrank (ZMod 2) (LinearMap.ker (seifertModTwoBilin V)))`. -/
theorem sq_seifertArfGaussSum_eq_of_forall_ker_seifertModTwoQuad_eq_zero
    {ι : Type*} [Fintype ι] (V : Matrix ι ι ℤ)
    (hq : ∀ u ∈ LinearMap.ker (TauCeti.KnotTheory.seifertModTwoBilin V),
      TauCeti.KnotTheory.seifertModTwoQuad V u = 0) :
    (TauCeti.KnotTheory.seifertArfGaussSum V) ^ 2 =
      (2 : ℤ) ^ (Fintype.card ι +
        Module.finrank (ZMod 2)
          (LinearMap.ker (TauCeti.KnotTheory.seifertModTwoBilin V))) := by
  classical
  have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have hadd2 : ∀ a : ZMod 2, a + a = 0 := by decide
  have hsq : (TauCeti.KnotTheory.seifertArfGaussSum V) ^ 2 =
      ∑ x : ι → ZMod 2,
        (-1 : ℤ) ^ (TauCeti.KnotTheory.seifertModTwoQuad V x).val *
          ∑ y : ι → ZMod 2, (-1 : ℤ) ^ (TauCeti.KnotTheory.seifertModTwoBilin V x y).val := by
    rw [sq, TauCeti.KnotTheory.seifertArfGaussSum_def]
    calc (∑ x : ι → ZMod 2, (-1 : ℤ) ^ (TauCeti.KnotTheory.seifertModTwoQuad V x).val) *
          (∑ y : ι → ZMod 2, (-1 : ℤ) ^ (TauCeti.KnotTheory.seifertModTwoQuad V y).val)
        = ∑ y : ι → ZMod 2,
            (∑ x : ι → ZMod 2, (-1 : ℤ) ^ (TauCeti.KnotTheory.seifertModTwoQuad V x).val) *
              (-1 : ℤ) ^ (TauCeti.KnotTheory.seifertModTwoQuad V y).val := by
          rw [Finset.mul_sum]
      _ = ∑ y : ι → ZMod 2, ∑ x : ι → ZMod 2,
            (-1 : ℤ) ^ (TauCeti.KnotTheory.seifertModTwoQuad V (x + y)).val *
              (-1 : ℤ) ^ (TauCeti.KnotTheory.seifertModTwoQuad V y).val := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [← Equiv.sum_comp (Equiv.addRight y)
            fun z ↦ (-1 : ℤ) ^ (TauCeti.KnotTheory.seifertModTwoQuad V z).val, Finset.sum_mul]
          have haddR : ∀ i, (Equiv.addRight y) i = i + y := fun _ ↦ rfl
          simp_rw [haddR]
      _ = ∑ y : ι → ZMod 2, ∑ x : ι → ZMod 2,
            (-1 : ℤ) ^ (TauCeti.KnotTheory.seifertModTwoQuad V x).val *
              (-1 : ℤ) ^ (TauCeti.KnotTheory.seifertModTwoBilin V x y).val := by
          refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
          have hxy : TauCeti.KnotTheory.seifertModTwoQuad V (x + y) +
              TauCeti.KnotTheory.seifertModTwoQuad V y =
              TauCeti.KnotTheory.seifertModTwoQuad V x +
                TauCeti.KnotTheory.seifertModTwoBilin V x y := by
            rw [TauCeti.KnotTheory.seifertModTwoQuad_add]
            linear_combination hadd2 (TauCeti.KnotTheory.seifertModTwoQuad V y)
          rw [← zmod2_neg_one_pow_val_add, hxy, zmod2_neg_one_pow_val_add]
      _ = ∑ x : ι → ZMod 2, ∑ y : ι → ZMod 2,
            (-1 : ℤ) ^ (TauCeti.KnotTheory.seifertModTwoQuad V x).val *
              (-1 : ℤ) ^ (TauCeti.KnotTheory.seifertModTwoBilin V x y).val := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun x _ ↦ by rw [Finset.mul_sum]
  have hinner : ∀ x : ι → ZMod 2,
      (∑ y : ι → ZMod 2, (-1 : ℤ) ^ (TauCeti.KnotTheory.seifertModTwoBilin V x y).val) =
        if x ∈ LinearMap.ker (TauCeti.KnotTheory.seifertModTwoBilin V) then
          (2 : ℤ) ^ Fintype.card ι
        else 0 := fun x ↦ by
    by_cases hx : x ∈ LinearMap.ker (TauCeti.KnotTheory.seifertModTwoBilin V)
    · rw [ite_eq_left hx]
      have h0 : ∀ y : ι → ZMod 2, TauCeti.KnotTheory.seifertModTwoBilin V x y = 0 := fun y ↦ by
        rw [LinearMap.mem_ker.mp hx, LinearMap.zero_apply]
      simp only [h0, ZMod.val_zero, pow_zero, Finset.sum_const, Finset.card_univ,
        Fintype.card_fun, ZMod.card, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
    · rw [ite_eq_right hx]
      have hne : TauCeti.KnotTheory.seifertModTwoBilin V x ≠ 0 := by
        simpa [LinearMap.mem_ker] using hx
      obtain ⟨y₀, hy₀⟩ := DFunLike.ne_iff.mp hne
      have hy₀_one : TauCeti.KnotTheory.seifertModTwoBilin V x y₀ = 1 := by
        rcases hz2 (TauCeti.KnotTheory.seifertModTwoBilin V x y₀) with h0 | h1
        · exact absurd h0 hy₀
        · exact h1
      have hneg :
          (∑ y : ι → ZMod 2, (-1 : ℤ) ^ (TauCeti.KnotTheory.seifertModTwoBilin V x y).val) =
          -(∑ y : ι → ZMod 2, (-1 : ℤ) ^ (TauCeti.KnotTheory.seifertModTwoBilin V x y).val) := by
        calc (∑ y : ι → ZMod 2, (-1 : ℤ) ^ (TauCeti.KnotTheory.seifertModTwoBilin V x y).val)
            = ∑ y : ι → ZMod 2,
                (-1 : ℤ) ^ (TauCeti.KnotTheory.seifertModTwoBilin V x (y + y₀)).val :=
              (Equiv.sum_comp (Equiv.addRight y₀)
                fun z ↦ (-1 : ℤ) ^ (TauCeti.KnotTheory.seifertModTwoBilin V x z).val).symm
          _ = ∑ y : ι → ZMod 2,
                -((-1 : ℤ) ^ (TauCeti.KnotTheory.seifertModTwoBilin V x y).val) := by
              refine Finset.sum_congr rfl fun y _ ↦ ?_
              rw [map_add, hy₀_one, zmod2_neg_one_pow_val_add, ZMod.val_one, pow_one, mul_neg_one]
          _ = _ := by rw [Finset.sum_neg_distrib]
      omega
  rw [hsq]
  simp_rw [hinner]
  have hker_sum :
      (∑ x : ι → ZMod 2,
        (-1 : ℤ) ^ (TauCeti.KnotTheory.seifertModTwoQuad V x).val *
          if x ∈ LinearMap.ker (TauCeti.KnotTheory.seifertModTwoBilin V) then
            (2 : ℤ) ^ Fintype.card ι
          else 0) =
      (Fintype.card (LinearMap.ker (TauCeti.KnotTheory.seifertModTwoBilin V)) : ℤ) *
        (2 : ℤ) ^ Fintype.card ι := by
    have hterm : ∀ x : ι → ZMod 2,
        (-1 : ℤ) ^ (TauCeti.KnotTheory.seifertModTwoQuad V x).val *
          (if x ∈ LinearMap.ker (TauCeti.KnotTheory.seifertModTwoBilin V) then
            (2 : ℤ) ^ Fintype.card ι
          else 0) =
        if x ∈ LinearMap.ker (TauCeti.KnotTheory.seifertModTwoBilin V) then
          (2 : ℤ) ^ Fintype.card ι
        else 0 := fun x ↦ by
      by_cases hx : x ∈ LinearMap.ker (TauCeti.KnotTheory.seifertModTwoBilin V)
      · rw [ite_eq_left hx, hq x hx, ZMod.val_zero, pow_zero, one_mul]
      · rw [ite_eq_right hx, mul_zero]
    simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 1
    simp [Fintype.card_subtype]
  rw [hker_sum, Module.card_eq_pow_finrank (K := ZMod 2)
    (V := LinearMap.ker (TauCeti.KnotTheory.seifertModTwoBilin V)), ZMod.card, Nat.cast_pow,
    Nat.cast_ofNat, ← pow_add, add_comm]

/-! ### Section 4: `braidArfInvariant` and the Headline Evaluation Theorem at `ζ₈` (`t = I`) -/

/-- The `ZMod 2`-valued Arf invariant of a closed Markov braid `β`, defined via the modulo-`2`
Seifert Arf invariant of a representing braid word (`0` on non-proper links). -/
@[expose] noncomputable def braidArfInvariant (β : MarkovBraid) : ZMod 2 :=
  TauCeti.KnotTheory.seifertArfInvariant
    (BraidWord.toBraid_surjective β.braid).choose.seifertMatrix

/-- Defining expression for `braidArfInvariant`. -/
theorem braidArfInvariant_def (β : MarkovBraid) :
    braidArfInvariant β = TauCeti.KnotTheory.seifertArfInvariant
      (BraidWord.toBraid_surjective β.braid).choose.seifertMatrix := rfl

private lemma seifertArfGaussSum_eq_of_sq_eq {ι : Type*} [Fintype ι] (V : Matrix ι ι ℤ)
    (r : ℕ) (hsq : (TauCeti.KnotTheory.seifertArfGaussSum V) ^ 2 = (2 : ℤ) ^ (2 * r)) :
    TauCeti.KnotTheory.seifertArfGaussSum V =
      (-1 : ℤ) ^ (TauCeti.KnotTheory.seifertArfInvariant V).val * (2 : ℤ) ^ r := by
  have hfac : (TauCeti.KnotTheory.seifertArfGaussSum V - (2 : ℤ) ^ r) *
      (TauCeti.KnotTheory.seifertArfGaussSum V + (2 : ℤ) ^ r) = 0 := by
    have hpow : (2 : ℤ) ^ (2 * r) = ((2 : ℤ) ^ r) ^ 2 := by rw [← pow_mul, mul_comm]
    linear_combination hsq - hpow
  rcases mul_eq_zero.mp hfac with hsub | hadd
  · have hpos : TauCeti.KnotTheory.seifertArfGaussSum V = (2 : ℤ) ^ r := sub_eq_zero.mp hsub
    have hge : ¬(TauCeti.KnotTheory.seifertArfGaussSum V < 0) := by
      rw [hpos]; exact not_lt.mpr (by positivity)
    rw [TauCeti.KnotTheory.seifertArfInvariant_def, ite_eq_right hge, ZMod.val_zero, pow_zero,
      one_mul, hpos]
  · have hneg : TauCeti.KnotTheory.seifertArfGaussSum V = -((2 : ℤ) ^ r) :=
      eq_neg_of_add_eq_zero_left hadd
    have hlt : TauCeti.KnotTheory.seifertArfGaussSum V < 0 := by
      rw [hneg]; exact neg_lt_zero.mpr (by positivity)
    rw [TauCeti.KnotTheory.seifertArfInvariant_def, ite_eq_left hlt, ZMod.val_one, pow_one,
      neg_one_mul, hneg]

private lemma eval₂_unitZeta8_eq_of_isProperLink_word {β : MarkovBraid} (hprop : IsProperLink β)
    {w : BraidWord (β.predStrands + 1)} (hw : w.toBraid = β.braid) :
    eval₂ (Int.castRingHom ℂ) unitZeta8 (braidJones β) =
      (-Real.sqrt 2 : ℂ) ^ (β.componentCount - 1) *
        (-1 : ℂ) ^ (TauCeti.KnotTheory.seifertArfInvariant w.seifertMatrix).val := by
  have hβ_eq : β = ⟨β.predStrands, w.toBraid⟩ := by cases β; simp only at hw; simp [hw]
  have hker := (properLink_iff_forall_ker_seifertModTwoQuad_eq_zero w).mp (hβ_eq ▸ hprop)
  have hsq := sq_seifertArfGaussSum_eq_of_forall_ker_seifertModTwoQuad_eq_zero w.seifertMatrix hker
  have hfr := finrank_ker_seifertModTwoBilin w
  have hle := unusedLevelCount_le_componentCount_sub_one w
  have hev := even_unusedLevelCount_sub_seifertLoops_card_sub w
  have hpos := componentCount_pos ⟨β.predStrands, w.toBraid⟩
  let u := (Finset.univ.filter fun i : Fin β.predStrands ↦ ¬∃ x ∈ w, x.1 = i).card
  let m := w.seifertLoops.card
  let c := (⟨β.predStrands, w.toBraid⟩ : MarkovBraid).componentCount
  obtain ⟨k, hk⟩ := hev
  let r : ℕ := (m + (c - 1 - u)) / 2
  have hr : m + (c - 1 - u) = 2 * r := by
    have : ((u : ℤ) - m - (c - 1)) = k + k := hk
    omega
  rw [Fintype.card_coe, hfr] at hsq
  change (TauCeti.KnotTheory.seifertArfGaussSum w.seifertMatrix) ^ 2 =
    (2 : ℤ) ^ (m + (c - 1 - u)) at hsq
  rw [hr] at hsq
  have hG := seifertArfGaussSum_eq_of_sq_eq w.seifertMatrix r hsq
  rw [eval₂_unitZeta8_braidJones_eq_arfGaussSum β hw, hG]
  push_cast
  have h2pow : ((2 : ℂ) ^ r) = (-Real.sqrt 2 : ℂ) ^ (2 * r : ℤ) := by
    rw [show (2 * r : ℤ) = ((2 * r : ℕ) : ℤ) by omega, _root_.zpow_natCast, pow_mul,
      neg_sqrt2_sq]
  rw [h2pow]
  have hexp : ((u : ℤ) - (m : ℤ)) + (2 * r : ℤ) = ((β.componentCount - 1 : ℕ) : ℤ) := by
    have hc_eq : β.componentCount = c := by rw [hβ_eq]
    rw [hc_eq]
    omega
  calc (-Real.sqrt 2 : ℂ) ^ ((u : ℤ) - (m : ℤ)) *
        ((-1 : ℂ) ^ (TauCeti.KnotTheory.seifertArfInvariant w.seifertMatrix).val *
          (-Real.sqrt 2 : ℂ) ^ (2 * r : ℤ))
      = ((-Real.sqrt 2 : ℂ) ^ ((u : ℤ) - (m : ℤ)) * (-Real.sqrt 2 : ℂ) ^ (2 * r : ℤ)) *
          (-1 : ℂ) ^ (TauCeti.KnotTheory.seifertArfInvariant w.seifertMatrix).val := by ring
    _ = (-Real.sqrt 2 : ℂ) ^ (((u : ℤ) - (m : ℤ)) + (2 * r : ℤ)) *
          (-1 : ℂ) ^ (TauCeti.KnotTheory.seifertArfInvariant w.seifertMatrix).val := by
        rw [← zpow_add₀ neg_sqrt2_ne_zero]
    _ = (-Real.sqrt 2 : ℂ) ^ (β.componentCount - 1) *
          (-1 : ℂ) ^ (TauCeti.KnotTheory.seifertArfInvariant w.seifertMatrix).val := by
        rw [hexp, _root_.zpow_natCast]

private lemma seifertArfInvariant_eq_zero_and_eval_eq_zero_of_not_isProperLink
    {β : MarkovBraid} (hprop : ¬IsProperLink β) {w : BraidWord (β.predStrands + 1)}
    (hw : w.toBraid = β.braid) :
    TauCeti.KnotTheory.seifertArfInvariant w.seifertMatrix = 0 ∧
      eval₂ (Int.castRingHom ℂ) unitZeta8 (braidJones β) = 0 := by
  have hβ_eq : β = ⟨β.predStrands, w.toBraid⟩ := by cases β; simp only at hw; simp [hw]
  have hex : ∃ u ∈ LinearMap.ker (TauCeti.KnotTheory.seifertModTwoBilin w.seifertMatrix),
      TauCeti.KnotTheory.seifertModTwoQuad w.seifertMatrix u ≠ 0 := by
    by_contra hnone
    push Not at hnone
    exact hprop (hβ_eq ▸ (properLink_iff_forall_ker_seifertModTwoQuad_eq_zero w).mpr hnone)
  have hG0 := seifertArfGaussSum_eq_zero_of_exists_ker_seifertModTwoQuad_ne_zero
    w.seifertMatrix hex
  refine ⟨?_, ?_⟩
  · simp [TauCeti.KnotTheory.seifertArfInvariant_def, hG0]
  · rw [eval₂_unitZeta8_braidJones_eq_arfGaussSum β hw, hG0, Int.cast_zero, mul_zero]

private lemma zmod2_eq_of_neg_one_pow_eq {a b : ZMod 2}
    (h : (-1 : ℂ) ^ a.val = (-1 : ℂ) ^ b.val) : a = b := by
  have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases hz2 a with rfl | rfl <;> rcases hz2 b with rfl | rfl <;>
    simp only [ZMod.val_zero, ZMod.val_one, pow_zero, pow_one] at h ⊢
  · exact absurd h (by norm_num)
  · exact absurd h (by norm_num)

/-- `braidArfInvariant` equals `seifertArfInvariant w.seifertMatrix` for any braid word `w`
representing `β.braid`. -/
theorem braidArfInvariant_eq_of_toBraid_eq {β : MarkovBraid}
    {w : BraidWord (β.predStrands + 1)} (hw : w.toBraid = β.braid) :
    braidArfInvariant β = TauCeti.KnotTheory.seifertArfInvariant w.seifertMatrix := by
  have hc : (BraidWord.toBraid_surjective β.braid).choose.toBraid = β.braid :=
    (BraidWord.toBraid_surjective β.braid).choose_spec
  by_cases hprop : IsProperLink β
  · have h1 := eval₂_unitZeta8_eq_of_isProperLink_word hprop hc
    have h2 := eval₂_unitZeta8_eq_of_isProperLink_word hprop hw
    have hmul : (-Real.sqrt 2 : ℂ) ^ (β.componentCount - 1) *
          (-1 : ℂ) ^ (TauCeti.KnotTheory.seifertArfInvariant
            (BraidWord.toBraid_surjective β.braid).choose.seifertMatrix).val =
        (-Real.sqrt 2 : ℂ) ^ (β.componentCount - 1) *
          (-1 : ℂ) ^ (TauCeti.KnotTheory.seifertArfInvariant w.seifertMatrix).val :=
            h1.symm.trans h2
    exact zmod2_eq_of_neg_one_pow_eq
      (mul_left_cancel₀ (pow_ne_zero _ neg_sqrt2_ne_zero) hmul)
  · have h1 := (seifertArfInvariant_eq_zero_and_eval_eq_zero_of_not_isProperLink hprop hc).1
    have h2 := (seifertArfInvariant_eq_zero_and_eval_eq_zero_of_not_isProperLink hprop hw).1
    rw [braidArfInvariant_def, h1, h2]

/-- On non-proper links, `braidArfInvariant` vanishes by convention. -/
theorem braidArfInvariant_eq_zero_of_not_isProperLink {β : MarkovBraid}
    (hprop : ¬IsProperLink β) : braidArfInvariant β = 0 :=
  (seifertArfInvariant_eq_zero_and_eval_eq_zero_of_not_isProperLink hprop
    (BraidWord.toBraid_surjective β.braid).choose_spec).1

/-- `braidArfInvariant` is invariant under Markov equivalence. -/
theorem braidArfInvariant_eq_of_markovEquiv {β γ : MarkovBraid} (h : MarkovEquiv β γ) :
    braidArfInvariant β = braidArfInvariant γ := by
  by_cases hprop : IsProperLink β
  · have hprop' : IsProperLink γ := IsProperLink.of_markovEquiv h hprop
    have h1 := eval₂_unitZeta8_eq_of_isProperLink_word hprop
      (BraidWord.toBraid_surjective β.braid).choose_spec
    have h2 := eval₂_unitZeta8_eq_of_isProperLink_word hprop'
      (BraidWord.toBraid_surjective γ.braid).choose_spec
    rw [← braidArfInvariant_def] at h1 h2
    have heq : eval₂ (Int.castRingHom ℂ) unitZeta8 (braidJones β) =
        eval₂ (Int.castRingHom ℂ) unitZeta8 (braidJones γ) := by
      rw [braidJones_eq_of_markovEquiv h]
    have hmul : (-Real.sqrt 2 : ℂ) ^ (β.componentCount - 1) *
          (-1 : ℂ) ^ (braidArfInvariant β).val =
        (-Real.sqrt 2 : ℂ) ^ (β.componentCount - 1) *
          (-1 : ℂ) ^ (braidArfInvariant γ).val := by
      rw [← h1, heq, h2, h.componentCount_eq]
    exact zmod2_eq_of_neg_one_pow_eq (mul_left_cancel₀ (pow_ne_zero _ neg_sqrt2_ne_zero) hmul)
  · have hprop' : ¬IsProperLink γ := fun hg ↦ hprop (IsProperLink.of_markovEquiv h.symm hg)
    rw [braidArfInvariant_eq_zero_of_not_isProperLink hprop,
      braidArfInvariant_eq_zero_of_not_isProperLink hprop']

/-- **Murakami's evaluation theorem at `T = ζ₈` (`t = I`)**: for every closed Markov braid `β`,
evaluating `braidJones β` at `unitZeta8 = exp(π I / 4)` gives
`(-√2) ^ (β.componentCount - 1) * (-1) ^ (braidArfInvariant β).val` when `β` is a proper
link, and `0` otherwise. -/
theorem jonesEval_atI_arfInvariant_properLink (β : MarkovBraid) :
    (IsProperLink β →
      eval₂ (Int.castRingHom ℂ) unitZeta8 (braidJones β) =
        (-Real.sqrt 2 : ℂ) ^ (β.componentCount - 1) *
          (-1 : ℂ) ^ (braidArfInvariant β).val) ∧
    (¬ IsProperLink β →
      eval₂ (Int.castRingHom ℂ) unitZeta8 (braidJones β) = 0) :=
  ⟨fun hprop ↦ eval₂_unitZeta8_eq_of_isProperLink_word hprop
      (BraidWord.toBraid_surjective β.braid).choose_spec,
   fun hprop ↦ (seifertArfInvariant_eq_zero_and_eval_eq_zero_of_not_isProperLink hprop
      (BraidWord.toBraid_surjective β.braid).choose_spec).2⟩

/-- Adding a trivial uncrossed strand preserves `braidArfInvariant`. -/
@[simp]
theorem braidArfInvariant_strandIncl {n : ℕ} (b : BraidGroup (n + 1)) :
    braidArfInvariant ⟨n + 1, BraidGroup.strandIncl b⟩ = braidArfInvariant ⟨n, b⟩ := by
  by_cases hprop : IsProperLink ⟨n, b⟩
  · have hprop' : IsProperLink ⟨n + 1, BraidGroup.strandIncl b⟩ :=
      (isProperLink_strandIncl_iff b).mpr hprop
    have h1 := (jonesEval_atI_arfInvariant_properLink ⟨n + 1, BraidGroup.strandIncl b⟩).1 hprop'
    have h2 := (jonesEval_atI_arfInvariant_properLink ⟨n, b⟩).1 hprop
    have hev := eval₂_unitZeta8_braidJones_strandIncl b
    rw [h1, h2, componentCount_strandIncl] at hev
    have hpos := componentCount_pos ⟨n, b⟩
    have hpow : (-Real.sqrt 2 : ℂ) ^ ((⟨n, b⟩ : MarkovBraid).componentCount + 1 - 1) =
        (-Real.sqrt 2 : ℂ) * (-Real.sqrt 2 : ℂ) ^ ((⟨n, b⟩ : MarkovBraid).componentCount - 1) := by
      rw [show (⟨n, b⟩ : MarkovBraid).componentCount + 1 - 1 =
        ((⟨n, b⟩ : MarkovBraid).componentCount - 1) + 1 by omega, pow_succ']
    rw [hpow, ← mul_assoc] at hev
    exact zmod2_eq_of_neg_one_pow_eq (mul_left_cancel₀
      (mul_ne_zero neg_sqrt2_ne_zero (pow_ne_zero _ neg_sqrt2_ne_zero)) hev)
  · have hprop' : ¬IsProperLink ⟨n + 1, BraidGroup.strandIncl b⟩ :=
      fun h ↦ hprop ((isProperLink_strandIncl_iff b).mp h)
    rw [braidArfInvariant_eq_zero_of_not_isProperLink hprop',
      braidArfInvariant_eq_zero_of_not_isProperLink hprop]

/-- **Knot Arf invariant and second-derivative congruences**: every knot `β`
(`β.componentCount = 1`) is a proper link, satisfies
`eval₂ (Int.castRingHom ℂ) unitI (jonesHalf (braidJones β)) = (-1) ^ (braidArfInvariant β).val`,
and satisfies `braidArfInvariant β = 0 ↔ 12 ∣ W''_β(1) ↔ 48 ∣ V''_β(1)`. -/
theorem jonesEval_atI_knot_arfInvariant {β : MarkovBraid} (hβ : β.componentCount = 1) :
    IsProperLink β ∧
    eval₂ (Int.castRingHom ℂ) unitI (jonesHalf (braidJones β)) =
      (-1 : ℂ) ^ (braidArfInvariant β).val ∧
    (braidArfInvariant β = 0 ↔
      (12 : ℤ) ∣ eval₂ (Int.castRingHom ℤ) 1
        (derivative (derivative (jonesHalf (braidJones β))))) ∧
    ((12 : ℤ) ∣ eval₂ (Int.castRingHom ℤ) 1
        (derivative (derivative (jonesHalf (braidJones β)))) ↔
      (48 : ℤ) ∣ eval₂ (Int.castRingHom ℤ) 1 (derivative (derivative (braidJones β)))) := by
  have hprop := isProperLink_of_componentCount_eq_one hβ
  have hev : rescale ℤ (-1) (braidJones β) = braidJones β := by
    rw [rescale_neg_one_braidJones, hβ, Nat.sub_self, pow_zero, one_smul]
  have hW : eval₂ (Int.castRingHom ℂ) unitI (jonesHalf (braidJones β)) =
      (-1 : ℂ) ^ (braidArfInvariant β).val := by
    rw [← unitZeta8_sq_eq_unitI, eval₂_jonesHalf_sq unitZeta8 hev,
      (jonesEval_atI_arfInvariant_properLink β).1 hprop, hβ, Nat.sub_self, pow_zero, one_mul]
  have hcases : eval₂ (Int.castRingHom ℂ) unitI (jonesHalf (braidJones β)) = 1 ∨
      eval₂ (Int.castRingHom ℂ) unitI (jonesHalf (braidJones β)) = -1 := by
    have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases hz2 (braidArfInvariant β) with ha | ha <;> rw [hW, ha]
    · left; simp [ZMod.val_zero]
    · right; simp [ZMod.val_one]
  obtain ⟨-, -, hcong⟩ := knot_secondDeriv_congruences hβ
  obtain ⟨h12, h48⟩ := hcong hcases
  have h0_iff : braidArfInvariant β = 0 ↔
      eval₂ (Int.castRingHom ℂ) unitI (jonesHalf (braidJones β)) = 1 := by
    rw [hW]
    have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases hz2 (braidArfInvariant β) with ha | ha <;> rw [ha]
    · simp [ZMod.val_zero]
    · simp only [ZMod.val_one, pow_one]
      constructor
      · intro h; exact absurd h (by decide)
      · intro h; exact absurd h (by norm_num)
  exact ⟨hprop, hW, h0_iff.trans h12, h48⟩

/-! ### Section 5: Concrete Witnesses (Trefoil, Hopf Link, `(2, 4)` Torus Link, and Unlink) -/

/-- The right-handed trefoil `⟨1, σ₀³⟩` is a proper link with Arf invariant `1` and Jones
polynomial evaluation `-1` at `ζ₈`. -/
theorem trefoil_isProperLink_and_arfInvariant :
    IsProperLink ⟨1, BraidGroup.sigma (n := 2) 0 ^ 3⟩ ∧
    braidArfInvariant ⟨1, BraidGroup.sigma (n := 2) 0 ^ 3⟩ = 1 ∧
    eval₂ (Int.castRingHom ℂ) unitZeta8
      (braidJones ⟨1, BraidGroup.sigma (n := 2) 0 ^ 3⟩) = -1 := by
  obtain ⟨hprop, hW, -, -⟩ := jonesEval_atI_knot_arfInvariant componentCount_trefoil
  have heval : eval₂ (Int.castRingHom ℂ) unitZeta8
      (braidJones ⟨1, BraidGroup.sigma (n := 2) 0 ^ 3⟩) = -1 := by
    have hev : rescale ℤ (-1) (braidJones ⟨1, BraidGroup.sigma (n := 2) 0 ^ 3⟩) =
        braidJones ⟨1, BraidGroup.sigma (n := 2) 0 ^ 3⟩ := by
      rw [rescale_neg_one_braidJones, componentCount_trefoil, Nat.sub_self, pow_zero, one_smul]
    rw [← eval₂_jonesHalf_sq unitZeta8 hev, unitZeta8_sq_eq_unitI, eval₂_I_jonesHalf_trefoil]
  have harf : braidArfInvariant ⟨1, BraidGroup.sigma (n := 2) 0 ^ 3⟩ = 1 := by
    have h1 : (-1 : ℂ) ^ (braidArfInvariant ⟨1, BraidGroup.sigma (n := 2) 0 ^ 3⟩).val =
        (-1 : ℂ) ^ (1 : ZMod 2).val := by
      rw [← hW, eval₂_I_jonesHalf_trefoil, ZMod.val_one, pow_one]
    exact zmod2_eq_of_neg_one_pow_eq h1
  exact ⟨hprop, harf, heval⟩

/-- The positive Hopf link `⟨1, σ₀²⟩` is not a proper link and its Jones polynomial vanishes at
`ζ₈`. -/
theorem hopfLink_not_isProperLink_and_eval :
    ¬IsProperLink ⟨1, BraidGroup.sigma (n := 2) 0 ^ 2⟩ ∧
    eval₂ (Int.castRingHom ℂ) unitZeta8
      (braidJones ⟨1, BraidGroup.sigma (n := 2) 0 ^ 2⟩) = 0 := by
  have heval : eval₂ (Int.castRingHom ℂ) unitZeta8
      (braidJones ⟨1, BraidGroup.sigma (n := 2) 0 ^ 2⟩) = 0 := by
    have h2 : (unitZeta8 : ℂ) ^ 2 = Complex.I := by
      rw [← Units.val_pow_eq_pow_val, unitZeta8_sq_eq_unitI, val_unitI]
    rw [braidJones_hopfLink, map_neg, map_add, eval₂_T, eval₂_T, _root_.zpow_one,
      Units.val_zpow_eq_zpow_val, show (5 : ℤ) = ((5 : ℕ) : ℤ) from rfl, zpow_natCast]
    calc -((unitZeta8 : ℂ) + (unitZeta8 : ℂ) ^ 5)
        = -((unitZeta8 : ℂ) + (unitZeta8 : ℂ) * ((unitZeta8 : ℂ) ^ 2) ^ 2) := by ring
      _ = -((unitZeta8 : ℂ) + (unitZeta8 : ℂ) * Complex.I ^ 2) := by rw [h2]
      _ = 0 := by rw [Complex.I_sq]; ring
  have hnprop : ¬IsProperLink ⟨1, BraidGroup.sigma (n := 2) 0 ^ 2⟩ := by
    intro hprop
    have h := (jonesEval_atI_arfInvariant_properLink ⟨1, BraidGroup.sigma (n := 2) 0 ^ 2⟩).1 hprop
    rw [heval] at h
    exact (mul_ne_zero (pow_ne_zero _ neg_sqrt2_ne_zero)
      (pow_ne_zero _ (by norm_num : (-1 : ℂ) ≠ 0))) h.symm
  exact ⟨hnprop, heval⟩

/-- The `(2, 4)` torus link `⟨1, σ₀⁴⟩` is a `2`-component proper link with Arf invariant `1` and
Jones polynomial evaluation `√2` at `ζ₈`. -/
theorem torusTwoFour_isProperLink_and_arfInvariant :
    IsProperLink ⟨1, BraidGroup.sigma (n := 2) 0 ^ 4⟩ ∧
    (⟨1, BraidGroup.sigma (n := 2) 0 ^ 4⟩ : MarkovBraid).componentCount = 2 ∧
    braidArfInvariant ⟨1, BraidGroup.sigma (n := 2) 0 ^ 4⟩ = 1 ∧
    eval₂ (Int.castRingHom ℂ) unitZeta8
      (braidJones ⟨1, BraidGroup.sigma (n := 2) 0 ^ 4⟩) = (Real.sqrt 2 : ℂ) := by
  have hcomp : (⟨1, BraidGroup.sigma (n := 2) 0 ^ 4⟩ : MarkovBraid).componentCount = 2 := by
    rw [componentCount_eq_orbitCount, map_pow, BraidGroup.permHom_sigma,
      show BraidGroup.transposition (n := 2) 0 ^ 4 =
        (BraidGroup.transposition 0 * BraidGroup.transposition 0) *
          (BraidGroup.transposition 0 * BraidGroup.transposition 0) by
        simp [pow_succ],
      BraidGroup.transposition_mul_self, one_mul, orbitCount_one, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  have heval : eval₂ (Int.castRingHom ℂ) unitZeta8
      (braidJones ⟨1, BraidGroup.sigma (n := 2) 0 ^ 4⟩) = (Real.sqrt 2 : ℂ) := by
    have hsk := eval₂_unitZeta8_braidJones_skein (BraidGroup.sigma (n := 2) 0 ^ 3) 0
    have hp4 : BraidGroup.sigma (n := 2) 0 * BraidGroup.sigma (n := 2) 0 ^ 3 =
        BraidGroup.sigma (n := 2) 0 ^ 4 := by rw [← pow_succ']
    have hm2 : (BraidGroup.sigma (n := 2) 0)⁻¹ * BraidGroup.sigma (n := 2) 0 ^ 3 =
        BraidGroup.sigma (n := 2) 0 ^ 2 := by
      rw [show BraidGroup.sigma (n := 2) 0 ^ 3 =
          BraidGroup.sigma (n := 2) 0 * BraidGroup.sigma (n := 2) 0 ^ 2 by rw [← pow_succ'],
        ← mul_assoc, inv_mul_cancel, one_mul]
    rw [hp4, hm2, hopfLink_not_isProperLink_and_eval.2,
      trefoil_isProperLink_and_arfInvariant.2.2] at hsk
    linear_combination hsk
  have hprop : IsProperLink ⟨1, BraidGroup.sigma (n := 2) 0 ^ 4⟩ := by
    by_contra hnprop
    have h := (jonesEval_atI_arfInvariant_properLink
      ⟨1, BraidGroup.sigma (n := 2) 0 ^ 4⟩).2 hnprop
    rw [heval] at h
    have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    exact hpos.ne' (Complex.ofReal_eq_zero.mp h)
  have harf : braidArfInvariant ⟨1, BraidGroup.sigma (n := 2) 0 ^ 4⟩ = 1 := by
    have h := (jonesEval_atI_arfInvariant_properLink
      ⟨1, BraidGroup.sigma (n := 2) 0 ^ 4⟩).1 hprop
    have hpow1 : (-Real.sqrt 2 : ℂ) ^ (2 - 1) = -Real.sqrt 2 := by norm_num
    rw [heval, hcomp, hpow1] at h
    have hneg : (-Real.sqrt 2 : ℂ) * (-1 : ℂ) ^
        (braidArfInvariant ⟨1, BraidGroup.sigma (n := 2) 0 ^ 4⟩).val =
        (-Real.sqrt 2 : ℂ) * (-1 : ℂ) ^ (1 : ZMod 2).val := by
      rw [← h, ZMod.val_one, pow_one]; ring
    exact zmod2_eq_of_neg_one_pow_eq (mul_left_cancel₀ neg_sqrt2_ne_zero hneg)
  exact ⟨hprop, hcomp, harf, heval⟩

/-- The `2`-component unlink `⟨1, 1⟩` is a `2`-component proper link with Arf invariant `0` and
Jones polynomial evaluation `-√2` at `ζ₈`. -/
theorem unlinkTwo_isProperLink_and_arfInvariant :
    IsProperLink ⟨1, (1 : BraidGroup 2)⟩ ∧
    (⟨1, (1 : BraidGroup 2)⟩ : MarkovBraid).componentCount = 2 ∧
    braidArfInvariant ⟨1, (1 : BraidGroup 2)⟩ = 0 ∧
    eval₂ (Int.castRingHom ℂ) unitZeta8 (braidJones ⟨1, (1 : BraidGroup 2)⟩) =
      -(Real.sqrt 2 : ℂ) := by
  have hcomp0 : (⟨0, (1 : BraidGroup 1)⟩ : MarkovBraid).componentCount = 1 := by
    rw [componentCount_eq_orbitCount, map_one, orbitCount_one, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  have hprop0 : IsProperLink ⟨0, (1 : BraidGroup 1)⟩ :=
    isProperLink_of_componentCount_eq_one hcomp0
  have hcomp : (⟨1, (1 : BraidGroup 2)⟩ : MarkovBraid).componentCount = 2 := by
    rw [← map_one BraidGroup.strandIncl, componentCount_strandIncl, hcomp0]
  have hprop : IsProperLink ⟨1, (1 : BraidGroup 2)⟩ := by
    rwa [← map_one BraidGroup.strandIncl, isProperLink_strandIncl_iff]
  have heval : eval₂ (Int.castRingHom ℂ) unitZeta8 (braidJones ⟨1, (1 : BraidGroup 2)⟩) =
      -(Real.sqrt 2 : ℂ) := by
    rw [← map_one BraidGroup.strandIncl, eval₂_unitZeta8_braidJones_strandIncl,
      braidJones_one_zero, map_one, mul_one]
  have harf : braidArfInvariant ⟨1, (1 : BraidGroup 2)⟩ = 0 := by
    have h := (jonesEval_atI_arfInvariant_properLink ⟨1, (1 : BraidGroup 2)⟩).1 hprop
    have hpow1 : (-Real.sqrt 2 : ℂ) ^ (2 - 1) = -Real.sqrt 2 := by norm_num
    rw [heval, hcomp, hpow1] at h
    have hpos : (-Real.sqrt 2 : ℂ) * (-1 : ℂ) ^ (0 : ZMod 2).val =
        (-Real.sqrt 2 : ℂ) * (-1 : ℂ) ^ (braidArfInvariant ⟨1, (1 : BraidGroup 2)⟩).val := by
      rw [← h, ZMod.val_zero, pow_zero, mul_one]
    exact (zmod2_eq_of_neg_one_pow_eq (mul_left_cancel₀ neg_sqrt2_ne_zero hpos)).symm
  exact ⟨hprop, hcomp, harf, heval⟩

end KnotTheory.BMWTangleJonesRoots

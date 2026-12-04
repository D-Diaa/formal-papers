/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.GroupTheory.FreeGroup.Basic
public import PaperLib.KnotTheory.SeifertMatrix.IntersectionForm
public import PaperLib.KnotTheory.SeifertMatrix.Nonsingular
public import PaperLib.LowDimTopology.Contact.BennequinGirouxOpenBook.SymplecticRadicalForm

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Murasugi–Hopf Plumbing Matrices and Free-Group Dehn Twist Shears

This module develops the algebraic ingredients of signed Hopf-band plumbing (Murasugi sum with a
positive or negative Hopf annulus):
- `HopfStabilizationSign`: positive (right-handed, self-linking `-1`) vs. negative (left-handed,
  self-linking `+1`) Hopf-band plumbing signs.
- `AnchoredWord` and `dehnTwistShear`: exact free-group automorphisms `T` on
  `FreeGroup (Fin (r + 1))` fixing the new Hopf core generator `t`, mapping an anchored curve
  `w₀.toWord ↦ w₀.toWord * t ^ (-ε c)`, and realizing the homology transvection
  `[[1, 0], [-ε aᵀ, 1]]` when `a ⬝ᵥ [w₀] = c`.
- `murasugiExtMonodromy`: Murasugi-sum monodromy extension `M` on `FreeGroup (Fin (r + 1))`
  restricting to `φ` on `Fin r` and acting by `t ↦ ι(w) * t`.
- `hopfPlumbingMatrix`: upper-triangular Seifert matrix bordering `[[V, a], [0, ε]]`, its
  skew-symmetrization `borderSkew (V - Vᵀ) a`, determinant and unimodularity preservation, and
  homological monodromy compatibility `(V')ᵀ⁻¹ * V' = [T ∘ M]`.

## References

- J. R. Stallings, *Constructions of fibred knots and links*, in *Algebraic and Geometric Topology
  (Stanford, 1976), Part 2*, Proc. Sympos. Pure Math., vol. 32, Amer. Math. Soc., Providence, RI,
  1978, pp. 55–60, `doi:10.1090/pspum/032.2/520522`.
- L. Rudolph, *Quasipositive plumbing (constructions of quasipositive knots and links, V)*, Proc.
  Amer. Math. Soc. **126** (1998), no. 1, 257–267, `doi:10.1090/s0002-9939-98-04407-4`.
- J. B. Etnyre, *Lectures on open book decompositions and contact structures*, in *Floer Homology,
  Gauge Theory, and Low-Dimensional Topology*, Clay Math. Proc., vol. 5, Amer. Math. Soc., 2006,
  pp. 103–141, `arXiv:math/0409402`, `doi:10.48550/arxiv.math/0409402`.
-/

namespace PaperLib.LowDimTopology.Contact

open scoped Matrix
open Matrix

public section

/-- Sign of a Hopf-band stabilization (positive right-handed vs. negative left-handed). -/
inductive HopfStabilizationSign where
  /-- Positive (right-handed) Hopf band, self-linking `-1`, preserving the contact structure. -/
  | pos
  /-- Negative (left-handed) Hopf band, self-linking `+1`, producing an overtwisted contact
  structure. -/
  | neg
  deriving DecidableEq

/-- Self-linking number (`-1` for a positive right-handed Hopf band, `+1` for a negative
left-handed Hopf band). -/
@[expose] def HopfStabilizationSign.selfLinking : HopfStabilizationSign → ℤ
  | .pos => -1
  | .neg => 1

/-- Definitional value of `HopfStabilizationSign.selfLinking` on `.pos`. -/
@[simp] theorem HopfStabilizationSign.selfLinking_pos :
    HopfStabilizationSign.pos.selfLinking = -1 := by rfl

/-- Definitional value of `HopfStabilizationSign.selfLinking` on `.neg`. -/
@[simp] theorem HopfStabilizationSign.selfLinking_neg :
    HopfStabilizationSign.neg.selfLinking = 1 := by rfl

/-- A word in `FreeGroup (Fin r)` either equal to `1` or ending with a distinguished generator
`FreeGroup.of i₀` preceded by a word in the remaining generators `{j : Fin r // j ≠ i₀}`. -/
inductive AnchoredWord (r : ℕ) : Type
  /-- The trivial word `1`. -/
  | one : AnchoredWord r
  /-- A word `u₀ * x_{i₀}` where `u₀` uses only generators `j ≠ i₀`. -/
  | tail (i₀ : Fin r) (u₀ : FreeGroup {j : Fin r // j ≠ i₀}) : AnchoredWord r

/-- Underlying element of `FreeGroup (Fin r)` represented by an `AnchoredWord r`. -/
@[expose] def AnchoredWord.toWord {r : ℕ} : AnchoredWord r → FreeGroup (Fin r)
  | .one => 1
  | .tail i₀ u₀ => FreeGroup.map Subtype.val u₀ * FreeGroup.of i₀

/-- Evaluation of `AnchoredWord.toWord` on `.one`. -/
@[simp] theorem AnchoredWord.toWord_one {r : ℕ} :
    (AnchoredWord.one : AnchoredWord r).toWord = 1 := rfl

/-- Evaluation of `AnchoredWord.toWord` on `.tail i₀ u₀`. -/
@[simp] theorem AnchoredWord.toWord_tail {r : ℕ} (i₀ : Fin r)
    (u₀ : FreeGroup {j : Fin r // j ≠ i₀}) :
    (AnchoredWord.tail i₀ u₀).toWord = FreeGroup.map Subtype.val u₀ * FreeGroup.of i₀ := rfl

private theorem finSumFinEquiv_symm_castSucc {r : ℕ} (i : Fin r) :
    (finSumFinEquiv : Fin r ⊕ Fin 1 ≃ Fin (r + 1)).symm i.castSucc = Sum.inl i := by
  refine (Equiv.symm_apply_eq _).mpr ?_
  ext; rfl

private theorem finSumFinEquiv_symm_last (r : ℕ) :
    (finSumFinEquiv : Fin r ⊕ Fin 1 ≃ Fin (r + 1)).symm (Fin.last r) = Sum.inr 0 := by
  refine (Equiv.symm_apply_eq _).mpr ?_
  ext; rfl

private def dehnOtherLift {r : ℕ} (i₀ : Fin r) (σ : ℤ) (a : Fin r → ℤ) :
    FreeGroup {j : Fin r // j ≠ i₀} →* FreeGroup (Fin (r + 1)) :=
  FreeGroup.lift fun j ↦
    FreeGroup.of j.1.castSucc * FreeGroup.of (Fin.last r) ^ (σ * a j.1)

private theorem dehnOtherLift_of {r : ℕ} (i₀ : Fin r) (σ : ℤ) (a : Fin r → ℤ)
    (j : {j : Fin r // j ≠ i₀}) :
    dehnOtherLift i₀ σ a (FreeGroup.of j) =
      FreeGroup.of j.1.castSucc * FreeGroup.of (Fin.last r) ^ (σ * a j.1) := by
  simp [dehnOtherLift]

private def dehnTwistShearFwd {r : ℕ} (s : HopfStabilizationSign) (a : Fin r → ℤ)
    (w₀ : AnchoredWord r) (c : ℤ) :
    FreeGroup (Fin (r + 1)) →* FreeGroup (Fin (r + 1)) :=
  let t : FreeGroup (Fin (r + 1)) := FreeGroup.of (Fin.last r)
  let ε := s.selfLinking
  match w₀ with
  | .one =>
    FreeGroup.lift (Fin.lastCases t fun i ↦ FreeGroup.of i.castSucc * t ^ (-ε * a i))
  | .tail i₀ u₀ =>
    let uFwd := dehnOtherLift i₀ (-ε) a u₀
    let uCast := FreeGroup.map (Fin.castSucc ∘ Subtype.val) u₀
    FreeGroup.lift
      (Fin.lastCases t fun i ↦
        if i = i₀ then uFwd⁻¹ * uCast * FreeGroup.of i₀.castSucc * t ^ (-ε * c)
        else FreeGroup.of i.castSucc * t ^ (-ε * a i))

private def dehnTwistShearInv {r : ℕ} (s : HopfStabilizationSign) (a : Fin r → ℤ)
    (w₀ : AnchoredWord r) (c : ℤ) :
    FreeGroup (Fin (r + 1)) →* FreeGroup (Fin (r + 1)) :=
  let t : FreeGroup (Fin (r + 1)) := FreeGroup.of (Fin.last r)
  let ε := s.selfLinking
  match w₀ with
  | .one =>
    FreeGroup.lift (Fin.lastCases t fun i ↦ FreeGroup.of i.castSucc * t ^ (ε * a i))
  | .tail i₀ u₀ =>
    let uInv := dehnOtherLift i₀ ε a u₀
    let uCast := FreeGroup.map (Fin.castSucc ∘ Subtype.val) u₀
    FreeGroup.lift
      (Fin.lastCases t fun i ↦
        if i = i₀ then uInv⁻¹ * uCast * FreeGroup.of i₀.castSucc * t ^ (ε * c)
        else FreeGroup.of i.castSucc * t ^ (ε * a i))

private theorem dehnTwistShearInv_comp_fwd {r : ℕ} (s : HopfStabilizationSign) (a : Fin r → ℤ)
    (w₀ : AnchoredWord r) (c : ℤ) (z : FreeGroup (Fin (r + 1))) :
    dehnTwistShearInv s a w₀ c (dehnTwistShearFwd s a w₀ c z) = z := by
  induction z using FreeGroup.induction_on with
  | one => simp
  | inv_of x ih => rw [map_inv, map_inv, ih]
  | mul x y ihx ihy => rw [map_mul, map_mul, ihx, ihy]
  | of x =>
    refine Fin.lastCases ?_ (fun i ↦ ?_) x
    · cases w₀ <;> simp [dehnTwistShearFwd, dehnTwistShearInv]
    · cases w₀ with
      | one =>
        simp [dehnTwistShearFwd, dehnTwistShearInv, mul_assoc]
      | tail i₀ u₀ =>
        let F := dehnTwistShearFwd s a (.tail i₀ u₀) c
        let I := dehnTwistShearInv s a (.tail i₀ u₀) c
        change I (F (FreeGroup.of i.castSucc)) = FreeGroup.of i.castSucc
        have hI_last : I (FreeGroup.of (Fin.last r)) = FreeGroup.of (Fin.last r) := by
          simp [I, dehnTwistShearInv]
        have hI_other : ∀ j : {j : Fin r // j ≠ i₀},
            I (FreeGroup.of j.1.castSucc) =
              FreeGroup.of j.1.castSucc *
                FreeGroup.of (Fin.last r) ^ (s.selfLinking * a j.1) := by
          intro j
          simp [I, dehnTwistShearInv, j.2]
        have hI_uCast : ∀ v : FreeGroup {j : Fin r // j ≠ i₀},
            I (FreeGroup.map (Fin.castSucc ∘ Subtype.val) v) =
              dehnOtherLift i₀ s.selfLinking a v := by
          intro v
          induction v using FreeGroup.induction_on with
          | one => simp
          | of j =>
            rw [FreeGroup.map.of, Function.comp_apply, dehnOtherLift_of]
            exact hI_other j
          | inv_of j => simp [map_inv, hI_other j, dehnOtherLift_of]
          | mul x y ihx ihy => rw [map_mul, map_mul, map_mul, ihx, ihy]
        have hI_uFwd : ∀ v : FreeGroup {j : Fin r // j ≠ i₀},
            I (dehnOtherLift i₀ (-s.selfLinking) a v) =
              FreeGroup.map (Fin.castSucc ∘ Subtype.val) v := by
          intro v
          induction v using FreeGroup.induction_on with
          | one => simp
          | of j =>
            rw [dehnOtherLift_of, map_mul, map_zpow, hI_other j, hI_last,
              FreeGroup.map.of, Function.comp_apply]
            rw [mul_assoc, ← _root_.zpow_add, neg_mul, add_neg_cancel, zpow_zero, mul_one]
          | inv_of j =>
            rw [map_inv, map_inv, map_inv, dehnOtherLift_of, map_mul, map_zpow, hI_other j,
              hI_last, FreeGroup.map.of, Function.comp_apply]
            rw [mul_assoc, ← _root_.zpow_add, neg_mul, add_neg_cancel, zpow_zero, mul_one]
          | mul x y ihx ihy => rw [map_mul, map_mul, map_mul, ihx, ihy]
        by_cases hi : i = i₀
        · subst hi
          have hFi₀ : F (FreeGroup.of i.castSucc) =
              (dehnOtherLift i (-s.selfLinking) a u₀)⁻¹ *
                FreeGroup.map (Fin.castSucc ∘ Subtype.val) u₀ *
                FreeGroup.of i.castSucc *
                FreeGroup.of (Fin.last r) ^ (-s.selfLinking * c) := by
            simp [F, dehnTwistShearFwd]
          have hIi₀ : I (FreeGroup.of i.castSucc) =
              (dehnOtherLift i s.selfLinking a u₀)⁻¹ *
                FreeGroup.map (Fin.castSucc ∘ Subtype.val) u₀ *
                FreeGroup.of i.castSucc *
                FreeGroup.of (Fin.last r) ^ (s.selfLinking * c) := by
            simp [I, dehnTwistShearInv]
          rw [hFi₀]
          simp only [map_mul, map_inv, map_zpow, hI_uFwd u₀, hI_uCast u₀, hI_last, hIi₀]
          group
        · have hFi : F (FreeGroup.of i.castSucc) =
              FreeGroup.of i.castSucc * FreeGroup.of (Fin.last r) ^ (-s.selfLinking * a i) := by
            simp [F, dehnTwistShearFwd, hi]
          have hIi : I (FreeGroup.of i.castSucc) =
              FreeGroup.of i.castSucc * FreeGroup.of (Fin.last r) ^ (s.selfLinking * a i) := by
            simp [I, dehnTwistShearInv, hi]
          rw [hFi, map_mul, map_zpow, hI_last, hIi]
          group

private theorem dehnTwistShearFwd_comp_inv {r : ℕ} (s : HopfStabilizationSign) (a : Fin r → ℤ)
    (w₀ : AnchoredWord r) (c : ℤ) (z : FreeGroup (Fin (r + 1))) :
    dehnTwistShearFwd s a w₀ c (dehnTwistShearInv s a w₀ c z) = z := by
  induction z using FreeGroup.induction_on with
  | one => simp
  | inv_of x ih => rw [map_inv, map_inv, ih]
  | mul x y ihx ihy => rw [map_mul, map_mul, ihx, ihy]
  | of x =>
    refine Fin.lastCases ?_ (fun i ↦ ?_) x
    · cases w₀ <;> simp [dehnTwistShearFwd, dehnTwistShearInv]
    · cases w₀ with
      | one =>
        simp [dehnTwistShearFwd, dehnTwistShearInv, mul_assoc]
      | tail i₀ u₀ =>
        let F := dehnTwistShearFwd s a (.tail i₀ u₀) c
        let I := dehnTwistShearInv s a (.tail i₀ u₀) c
        change F (I (FreeGroup.of i.castSucc)) = FreeGroup.of i.castSucc
        have hF_last : F (FreeGroup.of (Fin.last r)) = FreeGroup.of (Fin.last r) := by
          simp [F, dehnTwistShearFwd]
        have hF_other : ∀ j : {j : Fin r // j ≠ i₀},
            F (FreeGroup.of j.1.castSucc) =
              FreeGroup.of j.1.castSucc *
                FreeGroup.of (Fin.last r) ^ (-s.selfLinking * a j.1) := by
          intro j
          simp [F, dehnTwistShearFwd, j.2]
        have hF_uCast : ∀ v : FreeGroup {j : Fin r // j ≠ i₀},
            F (FreeGroup.map (Fin.castSucc ∘ Subtype.val) v) =
              dehnOtherLift i₀ (-s.selfLinking) a v := by
          intro v
          induction v using FreeGroup.induction_on with
          | one => simp
          | of j =>
            rw [FreeGroup.map.of, Function.comp_apply, dehnOtherLift_of]
            exact hF_other j
          | inv_of j => simp [map_inv, hF_other j, dehnOtherLift_of]
          | mul x y ihx ihy => rw [map_mul, map_mul, map_mul, ihx, ihy]
        have hF_uInv : ∀ v : FreeGroup {j : Fin r // j ≠ i₀},
            F (dehnOtherLift i₀ s.selfLinking a v) =
              FreeGroup.map (Fin.castSucc ∘ Subtype.val) v := by
          intro v
          induction v using FreeGroup.induction_on with
          | one => simp
          | of j =>
            rw [dehnOtherLift_of, map_mul, map_zpow, hF_other j, hF_last,
              FreeGroup.map.of, Function.comp_apply]
            rw [mul_assoc, ← _root_.zpow_add, neg_mul, neg_add_cancel, zpow_zero, mul_one]
          | inv_of j =>
            rw [map_inv, map_inv, map_inv, dehnOtherLift_of, map_mul, map_zpow, hF_other j,
              hF_last, FreeGroup.map.of, Function.comp_apply]
            rw [mul_assoc, ← _root_.zpow_add, neg_mul, neg_add_cancel, zpow_zero, mul_one]
          | mul x y ihx ihy => rw [map_mul, map_mul, map_mul, ihx, ihy]
        by_cases hi : i = i₀
        · subst hi
          have hIi₀ : I (FreeGroup.of i.castSucc) =
              (dehnOtherLift i s.selfLinking a u₀)⁻¹ *
                FreeGroup.map (Fin.castSucc ∘ Subtype.val) u₀ *
                FreeGroup.of i.castSucc *
                FreeGroup.of (Fin.last r) ^ (s.selfLinking * c) := by
            simp [I, dehnTwistShearInv]
          have hFi₀ : F (FreeGroup.of i.castSucc) =
              (dehnOtherLift i (-s.selfLinking) a u₀)⁻¹ *
                FreeGroup.map (Fin.castSucc ∘ Subtype.val) u₀ *
                FreeGroup.of i.castSucc *
                FreeGroup.of (Fin.last r) ^ (-s.selfLinking * c) := by
            simp [F, dehnTwistShearFwd]
          rw [hIi₀]
          simp only [map_mul, map_inv, map_zpow, hF_uInv u₀, hF_uCast u₀, hF_last, hFi₀]
          group
        · have hIi : I (FreeGroup.of i.castSucc) =
              FreeGroup.of i.castSucc * FreeGroup.of (Fin.last r) ^ (s.selfLinking * a i) := by
            simp [I, dehnTwistShearInv, hi]
          have hFi : F (FreeGroup.of i.castSucc) =
              FreeGroup.of i.castSucc * FreeGroup.of (Fin.last r) ^ (-s.selfLinking * a i) := by
            simp [F, dehnTwistShearFwd, hi]
          rw [hIi, map_mul, map_zpow, hF_last, hFi]
          group

/-- Free-group Dehn-twist shear automorphism `T` on `FreeGroup (Fin (r + 1))` along a core curve
with homology intersection vector `a` and anchored word `w₀`: fixes `t = FreeGroup.of (Fin.last r)`,
sends `w₀.toWord ↦ w₀.toWord * t ^ (-s.selfLinking * c)`, and induces the homology transvection
`[[1, 0], [-s.selfLinking * aᵀ, 1]]` whenever `a ⬝ᵥ [w₀.toWord] = c`. -/
def dehnTwistShear {r : ℕ} (s : HopfStabilizationSign) (a : Fin r → ℤ)
    (w₀ : AnchoredWord r) (c : ℤ) :
    FreeGroup (Fin (r + 1)) ≃* FreeGroup (Fin (r + 1)) :=
  { toFun := dehnTwistShearFwd s a w₀ c
    invFun := dehnTwistShearInv s a w₀ c
    left_inv := dehnTwistShearInv_comp_fwd s a w₀ c
    right_inv := dehnTwistShearFwd_comp_inv s a w₀ c
    map_mul' := (dehnTwistShearFwd s a w₀ c).map_mul }

/-- `dehnTwistShear` fixes the new Hopf core generator `FreeGroup.of (Fin.last r)`. -/
@[simp] theorem dehnTwistShear_last {r : ℕ} (s : HopfStabilizationSign) (a : Fin r → ℤ)
    (w₀ : AnchoredWord r) (c : ℤ) :
    dehnTwistShear s a w₀ c (FreeGroup.of (Fin.last r)) = FreeGroup.of (Fin.last r) := by
  change dehnTwistShearFwd s a w₀ c (FreeGroup.of (Fin.last r)) = _
  cases w₀ <;> simp [dehnTwistShearFwd]

/-- Action of `dehnTwistShear` with trivial anchor `.one` on an embedded generator `i.castSucc`. -/
@[simp] theorem dehnTwistShear_one_castSucc {r : ℕ} (s : HopfStabilizationSign) (a : Fin r → ℤ)
    (c : ℤ) (i : Fin r) :
    dehnTwistShear s a .one c (FreeGroup.of i.castSucc) =
      FreeGroup.of i.castSucc * FreeGroup.of (Fin.last r) ^ (-s.selfLinking * a i) := by
  change dehnTwistShearFwd s a .one c (FreeGroup.of i.castSucc) = _
  simp [dehnTwistShearFwd]

/-- Action of `dehnTwistShear` with tail anchor `.tail i₀ u₀` on any off-anchor generator
`i.castSucc` (`i ≠ i₀`). -/
theorem dehnTwistShear_tail_castSucc_of_ne {r : ℕ} (s : HopfStabilizationSign) (a : Fin r → ℤ)
    (i₀ : Fin r) (u₀ : FreeGroup {j : Fin r // j ≠ i₀}) (c : ℤ) {i : Fin r} (hi : i ≠ i₀) :
    dehnTwistShear s a (.tail i₀ u₀) c (FreeGroup.of i.castSucc) =
      FreeGroup.of i.castSucc * FreeGroup.of (Fin.last r) ^ (-s.selfLinking * a i) := by
  change dehnTwistShearFwd s a (.tail i₀ u₀) c (FreeGroup.of i.castSucc) = _
  simp [dehnTwistShearFwd, hi]

/-- When `a = 0`, `w₀ = .one`, and `c = 0`, `dehnTwistShear` is the identity automorphism. -/
theorem dehnTwistShear_zero_one {r : ℕ} (s : HopfStabilizationSign) :
    dehnTwistShear s (0 : Fin r → ℤ) .one 0 = MulEquiv.refl (FreeGroup (Fin (r + 1))) := by
  ext x
  induction x using FreeGroup.induction_on with
  | one => simp
  | inv_of a ih => simp [map_inv, ih]
  | mul a b iha ihb => simp [map_mul, iha, ihb]
  | of a =>
    refine Fin.lastCases ?_ (fun i ↦ ?_) a
    · simp
    · simp [dehnTwistShear, dehnTwistShearFwd]

/-- Action of `dehnTwistShear s a w₀ c` on the embedded word `w₀.toWord`:
`T (ι w₀) = ι w₀ * t ^ (-s.selfLinking * c)` (provided `c = 0` when `w₀ = .one`). -/
theorem dehnTwistShear_castSucc_toWord {r : ℕ} (s : HopfStabilizationSign) (a : Fin r → ℤ)
    (w₀ : AnchoredWord r) {c : ℤ} (hc : w₀ = .one → c = 0) :
    dehnTwistShear s a w₀ c (FreeGroup.map Fin.castSucc w₀.toWord) =
      FreeGroup.map Fin.castSucc w₀.toWord * FreeGroup.of (Fin.last r) ^ (-s.selfLinking * c) := by
  cases w₀ with
  | one =>
    rw [hc rfl]
    simp [AnchoredWord.toWord]
  | tail i₀ u₀ =>
    change dehnTwistShearFwd s a (.tail i₀ u₀) c
        (FreeGroup.map Fin.castSucc (FreeGroup.map Subtype.val u₀ * FreeGroup.of i₀)) =
      FreeGroup.map Fin.castSucc (FreeGroup.map Subtype.val u₀ * FreeGroup.of i₀) *
        FreeGroup.of (Fin.last r) ^ (-s.selfLinking * c)
    rw [map_mul, map_mul, FreeGroup.map.of]
    have hcomp : FreeGroup.map Fin.castSucc (FreeGroup.map Subtype.val u₀) =
        FreeGroup.map (Fin.castSucc ∘ Subtype.val) u₀ := by
      induction u₀ using FreeGroup.induction_on with
      | one => simp
      | of j => simp
      | inv_of j => simp
      | mul x y ihx ihy => simp [ihx, ihy]
    rw [hcomp]
    have hF_uCast : ∀ v : FreeGroup {j : Fin r // j ≠ i₀},
        dehnTwistShearFwd s a (.tail i₀ u₀) c (FreeGroup.map (Fin.castSucc ∘ Subtype.val) v) =
          dehnOtherLift i₀ (-s.selfLinking) a v := by
      intro v
      induction v using FreeGroup.induction_on with
      | one => simp
      | of j => simp [dehnTwistShearFwd, dehnOtherLift_of, j.2]
      | inv_of j => simp [dehnTwistShearFwd, dehnOtherLift_of, j.2]
      | mul x y ihx ihy => rw [map_mul, map_mul, map_mul, ihx, ihy]
    rw [hF_uCast u₀]
    have hF_i₀ :
        dehnTwistShearFwd s a (.tail i₀ u₀) c (FreeGroup.of i₀.castSucc) =
          (dehnOtherLift i₀ (-s.selfLinking) a u₀)⁻¹ *
            FreeGroup.map (Fin.castSucc ∘ Subtype.val) u₀ *
            FreeGroup.of i₀.castSucc *
            FreeGroup.of (Fin.last r) ^ (-s.selfLinking * c) := by
      simp [dehnTwistShearFwd]
    rw [hF_i₀]
    group

private theorem freeGroupAb_dehnOtherLift {r : ℕ} (i₀ : Fin r) (σ : ℤ) (a : Fin r → ℤ)
    (u₀ : FreeGroup {j : Fin r // j ≠ i₀}) :
    Multiplicative.toAdd (freeGroupAb (r + 1) (dehnOtherLift i₀ σ a u₀)) =
      Multiplicative.toAdd (freeGroupAb (r + 1) (FreeGroup.map (Fin.castSucc ∘ Subtype.val) u₀)) +
        Pi.single (Fin.last r)
          (σ * (a ⬝ᵥ Multiplicative.toAdd (freeGroupAb r (FreeGroup.map Subtype.val u₀)))) := by
  induction u₀ using FreeGroup.induction_on with
  | one => simp
  | of j =>
    ext k
    rw [dehnOtherLift_of, map_mul, map_zpow, toAdd_mul, toAdd_zpow, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, FreeGroup.map.of, FreeGroup.map.of, Function.comp_apply, freeGroupAb_of,
      freeGroupAb_of, freeGroupAb_of]
    have hdot : a ⬝ᵥ Pi.single j.1 (1 : ℤ) = a j.1 := by
      simp [dotProduct, Pi.single_apply]
    rw [hdot]
    refine Fin.lastCases ?_ (fun i' ↦ ?_) k
    · simp [Fin.castSucc_ne_last]
    · simp [Fin.castSucc_ne_last i']
  | inv_of j =>
    simp only [map_inv, toAdd_inv, dotProduct_neg, mul_neg]
    have hof : Multiplicative.toAdd (freeGroupAb (r + 1) (dehnOtherLift i₀ σ a (FreeGroup.of j))) =
        Multiplicative.toAdd
          (freeGroupAb (r + 1) (FreeGroup.map (Fin.castSucc ∘ Subtype.val) (FreeGroup.of j))) +
        Pi.single (Fin.last r)
          (σ * (a ⬝ᵥ Multiplicative.toAdd
            (freeGroupAb r (FreeGroup.map Subtype.val (FreeGroup.of j))))) := by
      ext k
      rw [dehnOtherLift_of, map_mul, map_zpow, toAdd_mul, toAdd_zpow, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, FreeGroup.map.of, FreeGroup.map.of, Function.comp_apply, freeGroupAb_of,
        freeGroupAb_of, freeGroupAb_of]
      have hdot : a ⬝ᵥ Pi.single j.1 (1 : ℤ) = a j.1 := by
        simp [dotProduct, Pi.single_apply]
      rw [hdot]
      refine Fin.lastCases ?_ (fun i' ↦ ?_) k
      · simp [Fin.castSucc_ne_last]
      · simp [Fin.castSucc_ne_last i']
    rw [hof]
    ext k
    simp only [Pi.neg_apply, Pi.add_apply, Pi.single_apply]
    split_ifs <;> ring
  | mul x y ihx ihy =>
    simp only [map_mul, toAdd_mul, ihx, ihy, dotProduct_add, mul_add]
    ext k
    simp only [Pi.add_apply, Pi.single_apply]
    split_ifs <;> ring

/-- Induced homology matrix of `dehnTwistShear s a w₀ c` when `a ⬝ᵥ [w₀.toWord] = c`. -/
theorem freeGroupAbMatrix_dehnTwistShear {r : ℕ} (s : HopfStabilizationSign) (a : Fin r → ℤ)
    (w₀ : AnchoredWord r) (c : ℤ)
    (haw : a ⬝ᵥ Multiplicative.toAdd (freeGroupAb r w₀.toWord) = c) :
    freeGroupAbMatrix (dehnTwistShear s a w₀ c).toMonoidHom =
      (Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) ℤ) 0
        (Matrix.of fun (_ : Fin 1) j ↦ -s.selfLinking * a j)
        (1 : Matrix (Fin 1) (Fin 1) ℤ)).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm := by
  have h1 : ∀ (i j : Fin r),
      Multiplicative.toAdd
          (freeGroupAb (r + 1) (dehnTwistShear s a w₀ c (FreeGroup.of j.castSucc))) i.castSucc =
        if i = j then 1 else 0 := by
    intro i j
    change Multiplicative.toAdd
        (freeGroupAb (r + 1) (dehnTwistShearFwd s a w₀ c (FreeGroup.of j.castSucc))) i.castSucc = _
    cases w₀ with
    | one =>
      have hgen : dehnTwistShearFwd s a .one c (FreeGroup.of j.castSucc) =
          FreeGroup.of j.castSucc * FreeGroup.of (Fin.last r) ^ (-s.selfLinking * a j) := by
        simp [dehnTwistShearFwd]
      rw [hgen]
      simp [Pi.single_apply, Fin.castSucc_ne_last]
    | tail i₀ u₀ =>
      by_cases hj : j = i₀
      · subst hj
        have hgen : dehnTwistShearFwd s a (.tail j u₀) c (FreeGroup.of j.castSucc) =
            (dehnOtherLift j (-s.selfLinking) a u₀)⁻¹ *
              FreeGroup.map (Fin.castSucc ∘ Subtype.val) u₀ *
              FreeGroup.of j.castSucc *
              FreeGroup.of (Fin.last r) ^ (-s.selfLinking * c) := by
          simp [dehnTwistShearFwd]
        rw [hgen]
        simp [freeGroupAb_dehnOtherLift, Pi.single_apply, Fin.castSucc_ne_last]
      · have hgen : dehnTwistShearFwd s a (.tail i₀ u₀) c (FreeGroup.of j.castSucc) =
            FreeGroup.of j.castSucc * FreeGroup.of (Fin.last r) ^ (-s.selfLinking * a j) := by
          simp [dehnTwistShearFwd, hj]
        rw [hgen]
        simp [Pi.single_apply, Fin.castSucc_ne_last]
  have h2 : ∀ j : Fin r,
      Multiplicative.toAdd
          (freeGroupAb (r + 1) (dehnTwistShear s a w₀ c (FreeGroup.of j.castSucc))) (Fin.last r) =
        -s.selfLinking * a j := by
    intro j
    change Multiplicative.toAdd
        (freeGroupAb (r + 1) (dehnTwistShearFwd s a w₀ c (FreeGroup.of j.castSucc))) (Fin.last r) =
      _
    cases w₀ with
    | one =>
      simp [dehnTwistShearFwd, Fin.castSucc_ne_last]
    | tail i₀ u₀ =>
      by_cases hj : j = i₀
      · subst hj
        have hdot : a ⬝ᵥ Multiplicative.toAdd (freeGroupAb r (FreeGroup.map Subtype.val u₀)) +
            a j = c := by
          simpa [AnchoredWord.toWord, map_mul, toAdd_mul, dotProduct_add, dotProduct_single] using
            haw
        have hgen : dehnTwistShearFwd s a (.tail j u₀) c (FreeGroup.of j.castSucc) =
            (dehnOtherLift j (-s.selfLinking) a u₀)⁻¹ *
              FreeGroup.map (Fin.castSucc ∘ Subtype.val) u₀ *
              FreeGroup.of j.castSucc *
              FreeGroup.of (Fin.last r) ^ (-s.selfLinking * c) := by
          simp [dehnTwistShearFwd]
        rw [hgen]
        simp only [map_mul, map_inv, map_zpow, toAdd_mul, toAdd_inv, toAdd_zpow, Pi.add_apply,
          Pi.neg_apply, Pi.smul_apply, smul_eq_mul, freeGroupAb_of, freeGroupAb_dehnOtherLift,
          Pi.single_eq_same, Pi.single_eq_of_ne (Fin.castSucc_ne_last _).symm]
        linear_combination s.selfLinking * hdot
      · simp [dehnTwistShearFwd, hj, Fin.castSucc_ne_last]
  ext i j
  simp only [freeGroupAbMatrix_apply, MulEquiv.coe_toMonoidHom, Matrix.submatrix_apply]
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · simp
  · rw [finSumFinEquiv_symm_last, finSumFinEquiv_symm_castSucc]
    simpa using h2 j'
  · simp
  · rw [finSumFinEquiv_symm_castSucc, finSumFinEquiv_symm_castSucc]
    simpa [Matrix.one_apply, eq_comm] using h1 i' j'

/-- Projection homomorphism `FreeGroup (Fin (r + 1)) →* FreeGroup (Fin r)` collapsing the new
generator `Fin.last r` to `1`. -/
def dropLastHom (r : ℕ) : FreeGroup (Fin (r + 1)) →* FreeGroup (Fin r) :=
  FreeGroup.lift (Fin.lastCases 1 FreeGroup.of)

/-- `dropLastHom r` is left inverse to `FreeGroup.map Fin.castSucc`. -/
@[simp] theorem dropLastHom_castSucc {r : ℕ} (w : FreeGroup (Fin r)) :
    dropLastHom r (FreeGroup.map Fin.castSucc w) = w := by
  induction w using FreeGroup.induction_on with
  | one => simp
  | of a => simp [dropLastHom]
  | inv_of a => simp [dropLastHom]
  | mul x y ihx ihy => simp [map_mul, ihx, ihy]

/-- `dropLastHom r` sends `FreeGroup.of (Fin.last r)` to `1`. -/
@[simp] theorem dropLastHom_last (r : ℕ) :
    dropLastHom r (FreeGroup.of (Fin.last r)) = 1 := by
  simp [dropLastHom]

private theorem dropLastHom_dehnOtherLift {r : ℕ} (i₀ : Fin r) (σ : ℤ) (a : Fin r → ℤ)
    (u₀ : FreeGroup {j : Fin r // j ≠ i₀}) :
    dropLastHom r (dehnOtherLift i₀ σ a u₀) = FreeGroup.map Subtype.val u₀ := by
  induction u₀ using FreeGroup.induction_on with
  | one => simp
  | of j => simp [dehnOtherLift, dropLastHom]
  | inv_of j => simp [dehnOtherLift, dropLastHom]
  | mul x y ihx ihy => simp [map_mul, ihx, ihy]

/-- `dropLastHom r` intertwines `dehnTwistShear s a w₀ c` with the identity on
`FreeGroup (Fin r)`. -/
theorem dropLastHom_dehnTwistShear {r : ℕ} (s : HopfStabilizationSign) (a : Fin r → ℤ)
    (w₀ : AnchoredWord r) (c : ℤ) (z : FreeGroup (Fin (r + 1))) :
    dropLastHom r (dehnTwistShear s a w₀ c z) = dropLastHom r z := by
  change dropLastHom r (dehnTwistShearFwd s a w₀ c z) = dropLastHom r z
  induction z using FreeGroup.induction_on with
  | one => simp
  | inv_of x ih => simp [map_inv, ih]
  | mul x y ihx ihy => simp [map_mul, ihx, ihy]
  | of x =>
    refine Fin.lastCases ?_ (fun i ↦ ?_) x
    · cases w₀ <;> simp [dehnTwistShearFwd, dropLastHom]
    · cases w₀ with
      | one => simp [dehnTwistShearFwd, dropLastHom]
      | tail i₀ u₀ =>
        by_cases hi : i = i₀
        · subst hi
          have h1 : ∀ v : FreeGroup {j : Fin r // j ≠ i},
              dropLastHom r (FreeGroup.map (Fin.castSucc ∘ Subtype.val) v) =
                FreeGroup.map Subtype.val v := by
            intro v
            induction v using FreeGroup.induction_on with
            | one => simp
            | of j => simp [dropLastHom]
            | inv_of j => simp [dropLastHom]
            | mul x y ihx ihy => rw [map_mul, map_mul, map_mul, ihx, ihy]
          have hgen : dehnTwistShearFwd s a (.tail i u₀) c (FreeGroup.of i.castSucc) =
              (dehnOtherLift i (-s.selfLinking) a u₀)⁻¹ *
                FreeGroup.map (Fin.castSucc ∘ Subtype.val) u₀ *
                FreeGroup.of i.castSucc *
                FreeGroup.of (Fin.last r) ^ (-s.selfLinking * c) := by
            simp [dehnTwistShearFwd]
          rw [hgen, map_mul, map_mul, map_mul, map_inv, map_zpow, dropLastHom_dehnOtherLift, h1 u₀,
            dropLastHom_last, _root_.one_zpow, mul_one, inv_mul_cancel, one_mul]
        · simp [dehnTwistShearFwd, hi, dropLastHom]

private def murasugiExtMonodromyFwd {r : ℕ} (φ : FreeGroup (Fin r) ≃* FreeGroup (Fin r))
    (w : FreeGroup (Fin r)) :
    FreeGroup (Fin (r + 1)) →* FreeGroup (Fin (r + 1)) :=
  FreeGroup.lift
    (Fin.lastCases (FreeGroup.map Fin.castSucc w * FreeGroup.of (Fin.last r))
      fun i ↦ FreeGroup.map Fin.castSucc (φ (FreeGroup.of i)))

private def murasugiExtMonodromyInv {r : ℕ} (φ : FreeGroup (Fin r) ≃* FreeGroup (Fin r))
    (w : FreeGroup (Fin r)) :
    FreeGroup (Fin (r + 1)) →* FreeGroup (Fin (r + 1)) :=
  FreeGroup.lift
    (Fin.lastCases ((FreeGroup.map Fin.castSucc (φ.symm w))⁻¹ * FreeGroup.of (Fin.last r))
      fun i ↦ FreeGroup.map Fin.castSucc (φ.symm (FreeGroup.of i)))

/-- Murasugi-sum monodromy extension `M` on `FreeGroup (Fin (r + 1))`: restricts to `φ` on the
old page `Fin r` and sends the new Hopf core generator `t ↦ ι(w) * t`. -/
def murasugiExtMonodromy {r : ℕ} (φ : FreeGroup (Fin r) ≃* FreeGroup (Fin r))
    (w : FreeGroup (Fin r)) :
    FreeGroup (Fin (r + 1)) ≃* FreeGroup (Fin (r + 1)) :=
  { toFun := murasugiExtMonodromyFwd φ w
    invFun := murasugiExtMonodromyInv φ w
    left_inv := fun z ↦ by
      have hcast : ∀ y : FreeGroup (Fin r),
          murasugiExtMonodromyInv φ w (FreeGroup.map Fin.castSucc y) =
            FreeGroup.map Fin.castSucc (φ.symm y) := by
        intro y
        induction y using FreeGroup.induction_on with
        | one => simp
        | of a => simp [murasugiExtMonodromyInv]
        | inv_of a => simp [murasugiExtMonodromyInv]
        | mul x y ihx ihy => simp [map_mul, ihx, ihy]
      induction z using FreeGroup.induction_on with
      | one => simp
      | inv_of x ih => rw [map_inv, map_inv, ih]
      | mul x y ihx ihy => rw [map_mul, map_mul, ihx, ihy]
      | of x =>
        refine Fin.lastCases ?_ (fun i ↦ ?_) x
        · have h1 : murasugiExtMonodromyFwd φ w (FreeGroup.of (Fin.last r)) =
              FreeGroup.map Fin.castSucc w * FreeGroup.of (Fin.last r) := by
            simp [murasugiExtMonodromyFwd]
          rw [h1, map_mul, hcast w]
          simp [murasugiExtMonodromyInv]
        · have h1 : murasugiExtMonodromyFwd φ w (FreeGroup.of i.castSucc) =
              FreeGroup.map Fin.castSucc (φ (FreeGroup.of i)) := by
            simp [murasugiExtMonodromyFwd]
          rw [h1, hcast]
          simp
    right_inv := fun z ↦ by
      have hcast : ∀ y : FreeGroup (Fin r),
          murasugiExtMonodromyFwd φ w (FreeGroup.map Fin.castSucc y) =
            FreeGroup.map Fin.castSucc (φ y) := by
        intro y
        induction y using FreeGroup.induction_on with
        | one => simp
        | of a => simp [murasugiExtMonodromyFwd]
        | inv_of a => simp [murasugiExtMonodromyFwd]
        | mul x y ihx ihy => simp [map_mul, ihx, ihy]
      induction z using FreeGroup.induction_on with
      | one => simp
      | inv_of x ih => rw [map_inv, map_inv, ih]
      | mul x y ihx ihy => rw [map_mul, map_mul, ihx, ihy]
      | of x =>
        refine Fin.lastCases ?_ (fun i ↦ ?_) x
        · have h1 : murasugiExtMonodromyInv φ w (FreeGroup.of (Fin.last r)) =
              (FreeGroup.map Fin.castSucc (φ.symm w))⁻¹ * FreeGroup.of (Fin.last r) := by
            simp [murasugiExtMonodromyInv]
          rw [h1, map_mul, map_inv, hcast (φ.symm w)]
          simp [murasugiExtMonodromyFwd]
        · have h1 : murasugiExtMonodromyInv φ w (FreeGroup.of i.castSucc) =
              FreeGroup.map Fin.castSucc (φ.symm (FreeGroup.of i)) := by
            simp [murasugiExtMonodromyInv]
          rw [h1, hcast]
          simp
    map_mul' := (murasugiExtMonodromyFwd φ w).map_mul }

/-- Restriction of `murasugiExtMonodromy φ w` to `FreeGroup.map Fin.castSucc`. -/
@[simp] theorem murasugiExtMonodromy_castSucc {r : ℕ}
    (φ : FreeGroup (Fin r) ≃* FreeGroup (Fin r)) (w z : FreeGroup (Fin r)) :
    murasugiExtMonodromy φ w (FreeGroup.map Fin.castSucc z) =
      FreeGroup.map Fin.castSucc (φ z) := by
  change murasugiExtMonodromyFwd φ w (FreeGroup.map Fin.castSucc z) = _
  induction z using FreeGroup.induction_on with
  | one => simp
  | of a => simp [murasugiExtMonodromyFwd]
  | inv_of a => simp [murasugiExtMonodromyFwd]
  | mul x y ihx ihy => simp [map_mul, ihx, ihy]

/-- Action of `murasugiExtMonodromy φ w` on `FreeGroup.of (Fin.last r)`. -/
@[simp] theorem murasugiExtMonodromy_last {r : ℕ}
    (φ : FreeGroup (Fin r) ≃* FreeGroup (Fin r)) (w : FreeGroup (Fin r)) :
    murasugiExtMonodromy φ w (FreeGroup.of (Fin.last r)) =
      FreeGroup.map Fin.castSucc w * FreeGroup.of (Fin.last r) := by
  simp [murasugiExtMonodromy, murasugiExtMonodromyFwd]

/-- Induced homology matrix of `murasugiExtMonodromy φ w`. -/
theorem freeGroupAbMatrix_murasugiExtMonodromy {r : ℕ}
    (φ : FreeGroup (Fin r) ≃* FreeGroup (Fin r)) (w : FreeGroup (Fin r)) :
    freeGroupAbMatrix (murasugiExtMonodromy φ w).toMonoidHom =
      (Matrix.fromBlocks (freeGroupAbMatrix φ.toMonoidHom)
        (Matrix.of fun i (_ : Fin 1) ↦ Multiplicative.toAdd (freeGroupAb r w) i)
        0 (1 : Matrix (Fin 1) (Fin 1) ℤ)).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm := by
  ext i j
  simp only [freeGroupAbMatrix_apply, MulEquiv.coe_toMonoidHom, Matrix.submatrix_apply]
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · rw [finSumFinEquiv_symm_last]
    simp [murasugiExtMonodromy_last, freeGroupAb_map_castSucc_last]
  · rw [finSumFinEquiv_symm_last, finSumFinEquiv_symm_castSucc]
    have hj' : murasugiExtMonodromy φ w (FreeGroup.of j'.castSucc) =
        FreeGroup.map Fin.castSucc (φ (FreeGroup.of j')) := by
      simpa using murasugiExtMonodromy_castSucc φ w (FreeGroup.of j')
    simp [hj']
  · rw [finSumFinEquiv_symm_castSucc, finSumFinEquiv_symm_last]
    simp [murasugiExtMonodromy_last, freeGroupAb_map_castSucc, Fin.castSucc_ne_last]
  · rw [finSumFinEquiv_symm_castSucc, finSumFinEquiv_symm_castSucc]
    have hj' : murasugiExtMonodromy φ w (FreeGroup.of j'.castSucc) =
        FreeGroup.map Fin.castSucc (φ (FreeGroup.of j')) := by
      simpa using murasugiExtMonodromy_castSucc φ w (FreeGroup.of j')
    simp [hj', freeGroupAb_map_castSucc]

/-- Murasugi–Hopf plumbed Seifert matrix `[[V, a], [0, s.selfLinking]]` on `Fin (r + 1)`. -/
@[expose] def hopfPlumbingMatrix {r : ℕ} (V : Matrix (Fin r) (Fin r) ℤ) (a : Fin r → ℤ)
    (s : HopfStabilizationSign) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ :=
  (Matrix.fromBlocks V (Matrix.of fun i _ ↦ a i) 0
    (Matrix.of fun (_ _ : Fin 1) ↦ s.selfLinking)).submatrix
    finSumFinEquiv.symm finSumFinEquiv.symm

/-- Block-matrix presentation of `hopfPlumbingMatrix V a s` under `finSumFinEquiv`. -/
theorem hopfPlumbingMatrix_fromBlocks {r : ℕ} (V : Matrix (Fin r) (Fin r) ℤ) (a : Fin r → ℤ)
    (s : HopfStabilizationSign) :
    (hopfPlumbingMatrix V a s).submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks V (Matrix.of fun i _ ↦ a i) 0
        (Matrix.of fun (_ _ : Fin 1) ↦ s.selfLinking) := by
  ext (i | i) (j | j) <;> simp [hopfPlumbingMatrix]

/-- Upper-left entry of `hopfPlumbingMatrix V a s`. -/
@[simp] theorem hopfPlumbingMatrix_castSucc_castSucc {r : ℕ} (V : Matrix (Fin r) (Fin r) ℤ)
    (a : Fin r → ℤ) (s : HopfStabilizationSign) (i j : Fin r) :
    hopfPlumbingMatrix V a s i.castSucc j.castSucc = V i j := by
  simp [hopfPlumbingMatrix]

/-- Upper-right entry of `hopfPlumbingMatrix V a s`. -/
@[simp] theorem hopfPlumbingMatrix_castSucc_last {r : ℕ} (V : Matrix (Fin r) (Fin r) ℤ)
    (a : Fin r → ℤ) (s : HopfStabilizationSign) (i : Fin r) :
    hopfPlumbingMatrix V a s i.castSucc (Fin.last r) = a i := by
  simp [hopfPlumbingMatrix]

/-- Lower-left entry of `hopfPlumbingMatrix V a s`. -/
@[simp] theorem hopfPlumbingMatrix_last_castSucc {r : ℕ} (V : Matrix (Fin r) (Fin r) ℤ)
    (a : Fin r → ℤ) (s : HopfStabilizationSign) (j : Fin r) :
    hopfPlumbingMatrix V a s (Fin.last r) j.castSucc = 0 := by
  simp [hopfPlumbingMatrix]

/-- Bottom-right entry of `hopfPlumbingMatrix V a s`. -/
@[simp] theorem hopfPlumbingMatrix_last_last {r : ℕ} (V : Matrix (Fin r) (Fin r) ℤ)
    (a : Fin r → ℤ) (s : HopfStabilizationSign) :
    hopfPlumbingMatrix V a s (Fin.last r) (Fin.last r) = s.selfLinking := by
  simp [hopfPlumbingMatrix]

/-- For zero arc vector `a = 0`, `hopfPlumbingMatrix V 0 s` is the block-diagonal direct sum
`V ⊕ (s.selfLinking)` reindexed by `finSumFinEquiv.symm`. -/
theorem hopfPlumbingMatrix_zero {r : ℕ} (V : Matrix (Fin r) (Fin r) ℤ)
    (s : HopfStabilizationSign) :
    hopfPlumbingMatrix V 0 s =
      (Matrix.fromBlocks V 0 0 (Matrix.of fun (_ _ : Fin 1) ↦ s.selfLinking)).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm := by
  ext i j
  simp only [hopfPlumbingMatrix, Matrix.submatrix_apply]
  cases (finSumFinEquiv : Fin r ⊕ Fin 1 ≃ Fin (r + 1)).symm i <;>
    cases (finSumFinEquiv : Fin r ⊕ Fin 1 ≃ Fin (r + 1)).symm j <;> rfl

/-- Skew-symmetrization of `hopfPlumbingMatrix V a s` equals `borderSkew (V - Vᵀ) a`. -/
theorem hopfPlumbingMatrix_sub_transpose {r : ℕ} (V : Matrix (Fin r) (Fin r) ℤ) (a : Fin r → ℤ)
    (s : HopfStabilizationSign) :
    TauCeti.KnotTheory.seifertIntersection (hopfPlumbingMatrix V a s) =
      borderSkew (TauCeti.KnotTheory.seifertIntersection V) a := by
  have hsub : (TauCeti.KnotTheory.seifertIntersection (hopfPlumbingMatrix V a s)).submatrix
        finSumFinEquiv finSumFinEquiv =
      (borderSkew (TauCeti.KnotTheory.seifertIntersection V) a).submatrix
        finSumFinEquiv finSumFinEquiv := by
    rw [borderSkew_fromBlocks]
    ext (i | i) (j | j) <;> simp [hopfPlumbingMatrix]
  ext i j
  have hi := finSumFinEquiv.apply_symm_apply i
  have hj := finSumFinEquiv.apply_symm_apply j
  have h := congrFun (congrFun hsub (finSumFinEquiv.symm i)) (finSumFinEquiv.symm j)
  simpa [Matrix.submatrix_apply, hi, hj] using h

/-- Determinant of the plumbed Seifert matrix: `det(hopfPlumbingMatrix V a s) = V.det * ε`. -/
theorem det_hopfPlumbingMatrix {r : ℕ} (V : Matrix (Fin r) (Fin r) ℤ) (a : Fin r → ℤ)
    (s : HopfStabilizationSign) :
    (hopfPlumbingMatrix V a s).det = V.det * s.selfLinking := by
  rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv (hopfPlumbingMatrix V a s),
    hopfPlumbingMatrix_fromBlocks, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fin_one]
  rfl

/-- Unimodularity is preserved under signed Hopf-band plumbing. -/
theorem isUnimodularSeifertMatrix_hopfPlumbingMatrix_iff {r : ℕ} (V : Matrix (Fin r) (Fin r) ℤ)
    (a : Fin r → ℤ) (s : HopfStabilizationSign) :
    TauCeti.KnotTheory.IsUnimodularSeifertMatrix (hopfPlumbingMatrix V a s) ↔
      TauCeti.KnotTheory.IsUnimodularSeifertMatrix V := by
  rw [TauCeti.KnotTheory.isUnimodularSeifertMatrix_iff,
    TauCeti.KnotTheory.isUnimodularSeifertMatrix_iff, det_hopfPlumbingMatrix]
  cases s <;> simp

/-- Homological monodromy compatibility for signed Hopf plumbing: if `[φ] = Vᵀ⁻¹ V` and
`[w] = Vᵀ⁻¹ a`, then `[T ∘ M] = (V')ᵀ⁻¹ V'`. -/
theorem hopfPlumbingMatrix_monodromy_matrix {r : ℕ}
    {V : Matrix (Fin r) (Fin r) ℤ} (hV : TauCeti.KnotTheory.IsUnimodularSeifertMatrix V)
    (a : Fin r → ℤ) (s : HopfStabilizationSign)
    {φ : FreeGroup (Fin r) ≃* FreeGroup (Fin r)} (hφ : freeGroupAbMatrix φ.toMonoidHom = Vᵀ⁻¹ * V)
    {w : FreeGroup (Fin r)} (hw : Multiplicative.toAdd (freeGroupAb r w) = Vᵀ⁻¹ *ᵥ a)
    (w₀ : AnchoredWord r) (c : ℤ)
    (haw : a ⬝ᵥ Multiplicative.toAdd (freeGroupAb r w₀.toWord) = c) :
    freeGroupAbMatrix
        (((dehnTwistShear s a w₀ c).toMonoidHom).comp
          (murasugiExtMonodromy φ w).toMonoidHom) =
      (hopfPlumbingMatrix V a s)ᵀ⁻¹ * hopfPlumbingMatrix V a s := by
  rw [freeGroupAbMatrix_comp, freeGroupAbMatrix_dehnTwistShear s a w₀ c haw,
    freeGroupAbMatrix_murasugiExtMonodromy, hφ, hw]
  let V' := hopfPlumbingMatrix V a s
  have hV' : IsUnit V'ᵀ.det := by
    rw [Matrix.det_transpose]
    exact TauCeti.KnotTheory.isUnimodularSeifertMatrix_iff.mp
      ((isUnimodularSeifertMatrix_hopfPlumbingMatrix_iff V a s).mpr hV)
  have hVT : IsUnit Vᵀ.det := by
    rw [Matrix.det_transpose]
    exact TauCeti.KnotTheory.isUnimodularSeifertMatrix_iff.mp hV
  let Tmat : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ :=
    (Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) ℤ) 0
      (Matrix.of fun (_ : Fin 1) j ↦ -s.selfLinking * a j)
      (1 : Matrix (Fin 1) (Fin 1) ℤ)).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm
  let Mmat : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ :=
    (Matrix.fromBlocks (Vᵀ⁻¹ * V)
      (Matrix.of fun i (_ : Fin 1) ↦ (Vᵀ⁻¹ *ᵥ a) i)
      0 (1 : Matrix (Fin 1) (Fin 1) ℤ)).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm
  change Tmat * Mmat = V'ᵀ⁻¹ * V'
  have hmul : V'ᵀ * (Tmat * Mmat) = V' := by
    have hsub : (V'ᵀ * (Tmat * Mmat)).submatrix finSumFinEquiv finSumFinEquiv =
        V'.submatrix finSumFinEquiv finSumFinEquiv := by
      have hV'sub : V'.submatrix finSumFinEquiv finSumFinEquiv =
          Matrix.fromBlocks V (Matrix.of fun i _ ↦ a i) 0
            (Matrix.of fun (_ _ : Fin 1) ↦ s.selfLinking) :=
        hopfPlumbingMatrix_fromBlocks V a s
      have hTsub : Tmat.submatrix finSumFinEquiv finSumFinEquiv =
          Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) ℤ) 0
            (Matrix.of fun (_ : Fin 1) j ↦ -s.selfLinking * a j)
            (1 : Matrix (Fin 1) (Fin 1) ℤ) := by
        ext (x | x) (y | y) <;> simp [Tmat]
      have hMsub : Mmat.submatrix finSumFinEquiv finSumFinEquiv =
          Matrix.fromBlocks (Vᵀ⁻¹ * V)
            (Matrix.of fun i (_ : Fin 1) ↦ (Vᵀ⁻¹ *ᵥ a) i)
            0 (1 : Matrix (Fin 1) (Fin 1) ℤ) := by
        ext (x | x) (y | y) <;> simp [Mmat]
      have htr : V'ᵀ.submatrix finSumFinEquiv finSumFinEquiv =
          (V'.submatrix finSumFinEquiv finSumFinEquiv)ᵀ := rfl
      rw [Matrix.submatrix_mul (he₂ := finSumFinEquiv.bijective),
        Matrix.submatrix_mul (he₂ := finSumFinEquiv.bijective),
        htr, hV'sub, hTsub, hMsub, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
        Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      have h1 : Vᵀ * (Vᵀ⁻¹ * V) = V := by
        rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hVT, Matrix.one_mul]
      have h2 : Vᵀ * (Matrix.of fun i (_ : Fin 1) ↦ (Vᵀ⁻¹ *ᵥ a) i) =
          Matrix.of fun i (_ : Fin 1) ↦ a i := by
        ext i j; fin_cases j
        have hc := congrFun (by
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hVT, Matrix.one_mulVec] :
          Vᵀ *ᵥ (Vᵀ⁻¹ *ᵥ a) = a) i
        simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using hc
      have h3 : (Matrix.of fun i _ ↦ a i)ᵀ +
          (Matrix.of fun (_ _ : Fin 1) ↦ s.selfLinking) *
            (Matrix.of fun (_ : Fin 1) j ↦ -s.selfLinking * a j) = 0 := by
        ext i j; fin_cases i
        have hsq : s.selfLinking * s.selfLinking = 1 := by cases s <;> decide
        simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.of_apply,
          Matrix.mul_apply, Fintype.sum_unique, Matrix.zero_apply]
        linear_combination -a j * hsq
      have hT_self : (Matrix.of fun (_ _ : Fin 1) ↦ s.selfLinking)ᵀ =
          Matrix.of fun (_ _ : Fin 1) ↦ s.selfLinking := by
        ext i j; fin_cases i; fin_cases j; rfl
      simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero,
        Matrix.mul_add, ← Matrix.mul_assoc, ← add_assoc, ← Matrix.add_mul, hT_self, h1, h2, h3,
        zero_add]
    ext i j
    have hi := finSumFinEquiv.apply_symm_apply i
    have hj := finSumFinEquiv.apply_symm_apply j
    have h := congrFun (congrFun hsub (finSumFinEquiv.symm i)) (finSumFinEquiv.symm j)
    simpa [Matrix.submatrix_apply, hi, hj] using h
  calc Tmat * Mmat = 1 * (Tmat * Mmat) := (Matrix.one_mul _).symm
    _ = (V'ᵀ⁻¹ * V'ᵀ) * (Tmat * Mmat) := by rw [Matrix.nonsing_inv_mul _ hV']
    _ = V'ᵀ⁻¹ * (V'ᵀ * (Tmat * Mmat)) := Matrix.mul_assoc _ _ _
    _ = V'ᵀ⁻¹ * V' := by rw [hmul]

/-- Naturality of `freeGroupAb` under generator reindexing `FreeGroup.freeGroupCongr e`. -/
theorem freeGroupAb_freeGroupCongr {r r' : ℕ} (e : Fin r ≃ Fin r')
    (w : FreeGroup (Fin r)) (k : Fin r') :
    Multiplicative.toAdd (freeGroupAb r' (FreeGroup.freeGroupCongr e w)) k =
      Multiplicative.toAdd (freeGroupAb r w) (e.symm k) := by
  induction w using FreeGroup.induction_on with
  | one => simp
  | of a =>
    simp only [FreeGroup.freeGroupCongr_apply, FreeGroup.map.of, freeGroupAb_of]
    by_cases hk : a = e.symm k
    · subst hk; simp
    · have hk' : e a ≠ k := fun h ↦ hk (e.symm_apply_eq.mpr h.symm).symm
      simp [Pi.single_eq_of_ne' hk, Pi.single_eq_of_ne' hk']
  | inv_of a =>
    simp only [map_inv, FreeGroup.freeGroupCongr_apply, FreeGroup.map.of, toAdd_inv, Pi.neg_apply,
      freeGroupAb_of]
    by_cases hk : a = e.symm k
    · subst hk; simp
    · have hk' : e a ≠ k := fun h ↦ hk (e.symm_apply_eq.mpr h.symm).symm
      simp [Pi.single_eq_of_ne' hk, Pi.single_eq_of_ne' hk']
  | mul x y ihx ihy =>
    simp only [FreeGroup.freeGroupCongr_apply] at ihx ihy ⊢
    simp [map_mul, toAdd_mul, ihx, ihy]

/-- Any homomorphism out of `FreeGroup (Fin (r + 1))` killing the last generator factors through
`FreeGroup.map Fin.castSucc ∘ dropLastHom r`. -/
theorem hom_eq_comp_dropLast_of_last_eq_one {r : ℕ} {G : Type*} [Group G]
    (f : FreeGroup (Fin (r + 1)) →* G) (hlast : f (FreeGroup.of (Fin.last r)) = 1)
    (z : FreeGroup (Fin (r + 1))) :
    f (FreeGroup.map Fin.castSucc (dropLastHom r z)) = f z := by
  induction z using FreeGroup.induction_on with
  | one => simp
  | inv_of x ih => simp [map_inv, ih]
  | mul x y ihx ihy => simp [map_mul, ihx, ihy]
  | of x =>
    refine Fin.lastCases ?_ (fun i ↦ ?_) x
    · simp [dropLastHom_last, hlast]
    · have h : dropLastHom r (FreeGroup.of i.castSucc) = FreeGroup.of i := by
        simpa using dropLastHom_castSucc (FreeGroup.of i)
      rw [h, FreeGroup.map.of]

/-- Any homomorphism out of `FreeGroup (Fin (r + 1))` killing `FreeGroup.of (Fin.last r)` is
invariant under `dehnTwistShear`. -/
theorem hom_dehnTwistShear_eq_of_last_eq_one {r : ℕ} {G : Type*} [Group G]
    (f : FreeGroup (Fin (r + 1)) →* G) (hlast : f (FreeGroup.of (Fin.last r)) = 1)
    (s : HopfStabilizationSign) (a : Fin r → ℤ) (w₀ : AnchoredWord r) (c : ℤ)
    (z : FreeGroup (Fin (r + 1))) :
    f (dehnTwistShear s a w₀ c z) = f z := by
  calc f (dehnTwistShear s a w₀ c z)
      = f (FreeGroup.map Fin.castSucc (dropLastHom r (dehnTwistShear s a w₀ c z))) :=
        (hom_eq_comp_dropLast_of_last_eq_one f hlast _).symm
    _ = f (FreeGroup.map Fin.castSucc (dropLastHom r z)) := by
        rw [dropLastHom_dehnTwistShear]
    _ = f z := hom_eq_comp_dropLast_of_last_eq_one f hlast z

/-- The last abelianized coordinate of `dehnTwistShear s a w₀ c (ι z)` equals
`-s.selfLinking * (a ⬝ᵥ [z])`. -/
theorem freeGroupAb_dehnTwistShear_castSucc_last {r : ℕ}
    (s : HopfStabilizationSign) (a : Fin r → ℤ) (w₀ : AnchoredWord r) (c : ℤ)
    (haw : a ⬝ᵥ Multiplicative.toAdd (freeGroupAb r w₀.toWord) = c)
    (z : FreeGroup (Fin r)) :
    Multiplicative.toAdd
        (freeGroupAb (r + 1) (dehnTwistShear s a w₀ c (FreeGroup.map Fin.castSucc z)))
        (Fin.last r) =
      -s.selfLinking * (a ⬝ᵥ Multiplicative.toAdd (freeGroupAb r z)) := by
  have h1 := congrFun
    (freeGroupAb_hom_apply (dehnTwistShear s a w₀ c).toMonoidHom (FreeGroup.map Fin.castSucc z))
    (Fin.last r)
  change Multiplicative.toAdd
      (freeGroupAb (r + 1) ((dehnTwistShear s a w₀ c).toMonoidHom (FreeGroup.map Fin.castSucc z)))
      (Fin.last r) = _
  rw [h1, freeGroupAbMatrix_dehnTwistShear s a w₀ c haw]
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Fin.sum_univ_castSucc,
    freeGroupAb_map_castSucc_last, mul_zero, add_zero, finSumFinEquiv_symm_last,
    finSumFinEquiv_symm_castSucc, Matrix.fromBlocks_apply₂₁, Matrix.of_apply]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [freeGroupAb_map_castSucc]
  ring

end

end PaperLib.LowDimTopology.Contact

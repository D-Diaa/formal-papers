/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.Integrable.MultiIndexBell
public import PaperLib.Analysis.PDE.Integrable.WronskianCalculus
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.Module.Equiv.Basic

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Analytic Binary Bell Polynomials, Hirota Bilinear Operators, and 2D Calculus

This module develops the analytic calculus of multidimensional Bell polynomials, binary Bell
polynomials, $P$-polynomials, and Hirota bilinear differential operators, together with their
two-dimensional space-time specializations on `ℝ × ℝ` and low-order explicit expansions.

## Main declarations

* **2D space-time calculus on `ℝ × ℝ`**: `IntegrablePDE.toCoord2`, `IntegrablePDE.fromCoord2`,
  `IntegrablePDE.partialX_eq_coordinateDeriv`, `IntegrablePDE.partialT_eq_coordinateDeriv`,
  `IntegrablePDE.ContDiff.partialX`, `IntegrablePDE.ContDiff.partialT`,
  `IntegrablePDE.iterPartialX_iterPartialT_eq_multiPartialDeriv`,
  `IntegrablePDE.partialX_partialT_comm`, `IntegrablePDE.partialX_mul`,
  `IntegrablePDE.partialT_mul`.
* **Analytic Bell, binary Bell, and Hirota $D$-operators**: `IntegrablePDE.multiBellFn`,
  `IntegrablePDE.binaryBellFn`, `IntegrablePDE.pBellFn`, `IntegrablePDE.hirotaD`,
  `IntegrablePDE.hirotaD_eq_sum_revzip`,
  `IntegrablePDE.multiBellFn_eq_exp_mul_multiPartialDeriv_exp`,
  `IntegrablePDE.multiBellFn_log_eq_div`, `IntegrablePDE.binaryBellFn_log_eq_hirotaD_div`,
  `IntegrablePDE.pBellFn_two_mul_log_eq_hirotaD_div`, `IntegrablePDE.hirotaD_self_eq_zero_of_odd`.
* **2D specializations and low-order expansions**: `IntegrablePDE.multiBell2D`,
  `IntegrablePDE.binaryBell2D`, `IntegrablePDE.pBell2D`, `IntegrablePDE.hirotaD2D`,
  `IntegrablePDE.binaryBell2D_log_eq_hirotaD2D_div`,
  `IntegrablePDE.pBell2D_two_mul_log_eq_hirotaD2D_div`, `IntegrablePDE.multiBell2D_1_1`,
  `IntegrablePDE.multiBell2D_2_1`, `IntegrablePDE.binaryBell2D_1_0`,
  `IntegrablePDE.binaryBell2D_2_0`, `IntegrablePDE.binaryBell2D_1_1`,
  `IntegrablePDE.binaryBell2D_3_0`, `IntegrablePDE.binaryBell2D_2_1`, `IntegrablePDE.pBell2D_1_1`,
  `IntegrablePDE.pBell2D_2_0`, `IntegrablePDE.pBell2D_3_1`, `IntegrablePDE.pBell2D_4_0`.
-/

@[expose] public section

noncomputable section

namespace IntegrablePDE

open Filter Set TauCeti
open scoped ContDiff Topology

/-! ### 1. 2D Space-Time Partial Derivatives on `ℝ × ℝ` -/

section SpaceTime2D

/-- Canonical continuous linear equivalence identifying `(x, t) : ℝ × ℝ` with `!₂[x, t]`. -/
def toCoord2 : (ℝ × ℝ) ≃L[ℝ] CoordinateSpace 2 where
  toFun p := !₂[p.1, p.2]
  invFun v := (v 0, v 1)
  left_inv := fun ⟨_, _⟩ ↦ rfl
  right_inv v := by ext i; fin_cases i <;> rfl
  map_add' := fun ⟨_, _⟩ ⟨_, _⟩ ↦ by ext i; fin_cases i <;> rfl
  map_smul' c := fun ⟨_, _⟩ ↦ by ext i; fin_cases i <;> rfl
  continuous_toFun := Continuous.comp
    (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin 2 ↦ ℝ))
    (continuous_pi fun i ↦ by fin_cases i <;> fun_prop)
  continuous_invFun := Continuous.prodMk
    ((@continuous_apply (Fin 2) (fun _ ↦ ℝ) _ 0).comp
      (PiLp.continuous_ofLp (p := 2) (β := fun _ : Fin 2 ↦ ℝ)))
    ((@continuous_apply (Fin 2) (fun _ ↦ ℝ) _ 1).comp
      (PiLp.continuous_ofLp (p := 2) (β := fun _ : Fin 2 ↦ ℝ)))

/-- Inverse continuous linear equivalence `CoordinateSpace 2 ≃L[ℝ] (ℝ × ℝ)`. -/
def fromCoord2 : CoordinateSpace 2 ≃L[ℝ] (ℝ × ℝ) := toCoord2.symm

/-- Definitional equation for `IntegrablePDE.toCoord2`. -/
theorem toCoord2_def (p : ℝ × ℝ) : toCoord2 p = !₂[p.1, p.2] := rfl

/-- Evaluation of `toCoord2 p`. -/
@[grind =] theorem toCoord2_apply (p : ℝ × ℝ) : toCoord2 p = !₂[p.1, p.2] := rfl

/-- First coordinate of `toCoord2 p`. -/
@[simp, grind =] theorem toCoord2_apply_zero (p : ℝ × ℝ) : toCoord2 p 0 = p.1 := rfl

/-- Second coordinate of `toCoord2 p`. -/
@[simp, grind =] theorem toCoord2_apply_one (p : ℝ × ℝ) : toCoord2 p 1 = p.2 := rfl

/-- Definitional equation for `IntegrablePDE.fromCoord2`. -/
theorem fromCoord2_def (v : CoordinateSpace 2) : fromCoord2 v = (v 0, v 1) := rfl

/-- Evaluation of `fromCoord2 v`. -/
@[grind =] theorem fromCoord2_apply (v : CoordinateSpace 2) : fromCoord2 v = (v 0, v 1) := rfl

/-- Left inverse identity for `toCoord2` and `fromCoord2`. -/
@[simp, grind =]
theorem fromCoord2_toCoord2 (p : ℝ × ℝ) : fromCoord2 (toCoord2 p) = p := toCoord2.left_inv p

/-- Right inverse identity for `toCoord2` and `fromCoord2`. -/
@[simp, grind =]
theorem toCoord2_fromCoord2 (v : CoordinateSpace 2) : toCoord2 (fromCoord2 v) = v :=
  toCoord2.right_inv v

private lemma partialX_eq_coordinateDeriv_of_differentiableAt {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) :
    partialX f p = coordinateDeriv [0] (f ∘ fromCoord2) (toCoord2 p) := by
  have h1 : HasDerivAt (fun x : ℝ ↦ f (x, p.2)) (fderiv ℝ f p (1, 0)) p.1 :=
    hf.hasFDerivAt.comp_hasDerivAt p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
  have h2 : HasFDerivAt (f ∘ fromCoord2)
      ((fderiv ℝ f (fromCoord2 (toCoord2 p))).comp (fromCoord2 : CoordinateSpace 2 →L[ℝ] ℝ × ℝ))
      (toCoord2 p) :=
    (fromCoord2_toCoord2 p ▸ hf).hasFDerivAt.comp (toCoord2 p) fromCoord2.hasFDerivAt
  rw [partialX_def, h1.deriv, coordinateDeriv_cons, coordinateDeriv_nil, h2.fderiv]
  simp [fromCoord2_def]

private lemma partialT_eq_coordinateDeriv_of_differentiableAt {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) :
    partialT f p = coordinateDeriv [1] (f ∘ fromCoord2) (toCoord2 p) := by
  have h1 : HasDerivAt (fun t : ℝ ↦ f (p.1, t)) (fderiv ℝ f p (0, 1)) p.2 :=
    hf.hasFDerivAt.comp_hasDerivAt p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
  have h2 : HasFDerivAt (f ∘ fromCoord2)
      ((fderiv ℝ f (fromCoord2 (toCoord2 p))).comp (fromCoord2 : CoordinateSpace 2 →L[ℝ] ℝ × ℝ))
      (toCoord2 p) :=
    (fromCoord2_toCoord2 p ▸ hf).hasFDerivAt.comp (toCoord2 p) fromCoord2.hasFDerivAt
  rw [partialT_def, h1.deriv, coordinateDeriv_cons, coordinateDeriv_nil, h2.fderiv]
  simp [fromCoord2_def]

/-- For smooth `f : ℝ × ℝ → ℝ`,
`partialX f p = coordinateDeriv [0] (f ∘ fromCoord2) (toCoord2 p)`. -/
theorem partialX_eq_coordinateDeriv {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (p : ℝ × ℝ) :
    partialX f p = coordinateDeriv [0] (f ∘ fromCoord2) (toCoord2 p) :=
  partialX_eq_coordinateDeriv_of_differentiableAt (hf.differentiable (by simp) p)

/-- For smooth `f : ℝ × ℝ → ℝ`,
`partialT f p = coordinateDeriv [1] (f ∘ fromCoord2) (toCoord2 p)`. -/
theorem partialT_eq_coordinateDeriv {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (p : ℝ × ℝ) :
    partialT f p = coordinateDeriv [1] (f ∘ fromCoord2) (toCoord2 p) :=
  partialT_eq_coordinateDeriv_of_differentiableAt (hf.differentiable (by simp) p)

/-- `partialX` preserves smoothness. -/
theorem _root_.ContDiff.partialX {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (IntegrablePDE.partialX f) := by
  have hg : ContDiff ℝ ∞ (f ∘ fromCoord2) := hf.comp fromCoord2.contDiff
  have hfun : IntegrablePDE.partialX f = (coordinateDeriv [0] (f ∘ fromCoord2)) ∘ toCoord2 :=
    funext fun p ↦ partialX_eq_coordinateDeriv hf p
  rw [hfun]; exact (hg.coordinateDeriv [0]).comp toCoord2.contDiff

/-- `partialT` preserves smoothness. -/
theorem _root_.ContDiff.partialT {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (IntegrablePDE.partialT f) := by
  have hg : ContDiff ℝ ∞ (f ∘ fromCoord2) := hf.comp fromCoord2.contDiff
  have hfun : IntegrablePDE.partialT f = (coordinateDeriv [1] (f ∘ fromCoord2)) ∘ toCoord2 :=
    funext fun p ↦ partialT_eq_coordinateDeriv hf p
  rw [hfun]; exact (hg.coordinateDeriv [1]).comp toCoord2.contDiff

private lemma iterPartialX_eq_coordinateDeriv {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (m : ℕ)
    (p : ℝ × ℝ) :
    (partialX^[m] f) p = coordinateDeriv (List.replicate m 0) (f ∘ fromCoord2) (toCoord2 p) := by
  induction m generalizing f p with
  | zero => simp
  | succ m ih =>
    have hfun : partialX f = (coordinateDeriv [0] (f ∘ fromCoord2)) ∘ toCoord2 :=
      funext fun q ↦ partialX_eq_coordinateDeriv hf q
    have hcomp : ((coordinateDeriv [0] (f ∘ fromCoord2)) ∘ toCoord2) ∘ fromCoord2 =
        coordinateDeriv [0] (f ∘ fromCoord2) :=
      funext fun v ↦ congrArg (coordinateDeriv [0] (f ∘ fromCoord2)) (toCoord2_fromCoord2 v)
    rw [Function.iterate_succ_apply, ih hf.partialX, hfun, hcomp, ← coordinateDeriv_append,
      List.replicate_succ']

private lemma iterPartialT_eq_coordinateDeriv {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (k : ℕ)
    (p : ℝ × ℝ) :
    (partialT^[k] f) p = coordinateDeriv (List.replicate k 1) (f ∘ fromCoord2) (toCoord2 p) := by
  induction k generalizing f p with
  | zero => simp
  | succ k ih =>
    have hfun : partialT f = (coordinateDeriv [1] (f ∘ fromCoord2)) ∘ toCoord2 :=
      funext fun q ↦ partialT_eq_coordinateDeriv hf q
    have hcomp : ((coordinateDeriv [1] (f ∘ fromCoord2)) ∘ toCoord2) ∘ fromCoord2 =
        coordinateDeriv [1] (f ∘ fromCoord2) :=
      funext fun v ↦ congrArg (coordinateDeriv [1] (f ∘ fromCoord2)) (toCoord2_fromCoord2 v)
    rw [Function.iterate_succ_apply, ih hf.partialT, hfun, hcomp, ← coordinateDeriv_append,
      List.replicate_succ']

/-- Bridge between `(partialX^[m] (partialT^[k] f)) p` and
`multiPartialDeriv ![m, k] (f ∘ fromCoord2) (toCoord2 p)`. -/
theorem iterPartialX_iterPartialT_eq_multiPartialDeriv {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (m k : ℕ) (p : ℝ × ℝ) :
    (partialX^[m] (partialT^[k] f)) p =
      multiPartialDeriv ![m, k] (f ∘ fromCoord2) (toCoord2 p) := by
  have hk : ContDiff ℝ ∞ (partialT^[k] f) := by
    induction k with
    | zero => exact hf
    | succ k ih => exact Function.iterate_succ_apply' partialT k f ▸ ih.partialT
  have hfun : partialT^[k] f =
      (coordinateDeriv (List.replicate k 1) (f ∘ fromCoord2)) ∘ toCoord2 :=
    funext fun q ↦ iterPartialT_eq_coordinateDeriv hf k q
  have hcomp : ((coordinateDeriv (List.replicate k 1) (f ∘ fromCoord2)) ∘ toCoord2) ∘ fromCoord2 =
      coordinateDeriv (List.replicate k 1) (f ∘ fromCoord2) :=
    funext fun v ↦ congrArg (coordinateDeriv (List.replicate k 1) (f ∘ fromCoord2))
      (toCoord2_fromCoord2 v)
  rw [iterPartialX_eq_coordinateDeriv hk m p, hfun, hcomp, ← coordinateDeriv_append,
    multiPartialDeriv_def]
  congr 1; simp [multiIndexWord_def, List.finRange_succ, List.finRange_zero]

/-- Schwarz commutation `∂_x ∂_t f = ∂_t ∂_x f` for `C²` functions on `ℝ × ℝ`. -/
theorem partialX_partialT_comm {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f) (p : ℝ × ℝ) :
    partialX (partialT f) p = partialT (partialX f) p := by
  have hg : ContDiff ℝ 2 (f ∘ fromCoord2) := hf.comp fromCoord2.contDiff
  have hT_fun : partialT f = (coordinateDeriv [1] (f ∘ fromCoord2)) ∘ toCoord2 :=
    funext fun q ↦ partialT_eq_coordinateDeriv_of_differentiableAt
      (hf.differentiable (by norm_num) q)
  have hX_fun : partialX f = (coordinateDeriv [0] (f ∘ fromCoord2)) ∘ toCoord2 :=
    funext fun q ↦ partialX_eq_coordinateDeriv_of_differentiableAt
      (hf.differentiable (by norm_num) q)
  have hT_diff : DifferentiableAt ℝ (partialT f) p := by
    rw [hT_fun]; exact (((hg.coordinateDeriv_of_le [1] (by norm_num)).differentiable one_ne_zero)
      (toCoord2 p)).comp p toCoord2.differentiableAt
  have hX_diff : DifferentiableAt ℝ (partialX f) p := by
    rw [hX_fun]; exact (((hg.coordinateDeriv_of_le [0] (by norm_num)).differentiable one_ne_zero)
      (toCoord2 p)).comp p toCoord2.differentiableAt
  rw [partialX_eq_coordinateDeriv_of_differentiableAt hT_diff,
    partialT_eq_coordinateDeriv_of_differentiableAt hX_diff,
    show (partialT f) ∘ fromCoord2 = coordinateDeriv [1] (f ∘ fromCoord2) from by
      rw [hT_fun]; exact funext fun v ↦ congrArg _ (toCoord2_fromCoord2 v),
    show (partialX f) ∘ fromCoord2 = coordinateDeriv [0] (f ∘ fromCoord2) from by
      rw [hX_fun]; exact funext fun v ↦ congrArg _ (toCoord2_fromCoord2 v)]
  simpa [coordinateDeriv_cons, coordinateDeriv_nil] using
    coordinateDeriv_pair_comm hg 0 1 (toCoord2 p)

/-- Product rule for `partialX` on differentiable functions `ℝ × ℝ → ℝ`. -/
theorem partialX_mul {f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    partialX (f * g) p = partialX f p * g p + f p * partialX g p :=
  deriv_mul (hf.comp p.1 ((differentiableAt_id).prodMk (differentiableAt_const p.2)))
    (hg.comp p.1 ((differentiableAt_id).prodMk (differentiableAt_const p.2)))

/-- Product rule for `partialT` on differentiable functions `ℝ × ℝ → ℝ`. -/
theorem partialT_mul {f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    partialT (f * g) p = partialT f p * g p + f p * partialT g p :=
  deriv_mul (hf.comp p.2 ((differentiableAt_const p.1).prodMk differentiableAt_id))
    (hg.comp p.2 ((differentiableAt_const p.1).prodMk differentiableAt_id))

end SpaceTime2D

/-! ### 2. Analytic Bell, Binary Bell, and Hirota Bilinear Calculus -/

section AnalyticHirotaBell

variable {l : ℕ}

/-- Analytic multidimensional Bell polynomial evaluation `Y_n(y)(x)` on `CoordinateSpace l → ℝ`. -/
def multiBellFn (n : Fin l → ℕ) (y : CoordinateSpace l → ℝ) (x : CoordinateSpace l) : ℝ :=
  multiBellJet n (fun β ↦ multiPartialDeriv β y x)

/-- Definitional equation for `IntegrablePDE.multiBellFn`. -/
theorem multiBellFn_def (n : Fin l → ℕ) (y : CoordinateSpace l → ℝ) (x : CoordinateSpace l) :
    multiBellFn n y x = multiBellJet n (fun β ↦ multiPartialDeriv β y x) := rfl

/-- Base case `multiBellFn 0 y x = 1`. -/
@[simp, grind =]
theorem multiBellFn_zero (y : CoordinateSpace l → ℝ) (x : CoordinateSpace l) :
    multiBellFn (0 : Fin l → ℕ) y x = 1 := by simp [multiBellFn_def]

/-- Analytic multidimensional binary Bell polynomial evaluation `𝒴_n(v, w)(x)`. -/
def binaryBellFn (n : Fin l → ℕ) (v w : CoordinateSpace l → ℝ) (x : CoordinateSpace l) : ℝ :=
  binaryBellJet n (fun β ↦ multiPartialDeriv β v x) (fun β ↦ multiPartialDeriv β w x)

/-- Definitional equation for `IntegrablePDE.binaryBellFn`. -/
theorem binaryBellFn_def (n : Fin l → ℕ) (v w : CoordinateSpace l → ℝ) (x : CoordinateSpace l) :
    binaryBellFn n v w x =
      binaryBellJet n (fun β ↦ multiPartialDeriv β v x) (fun β ↦ multiPartialDeriv β w x) := rfl

/-- Base case `binaryBellFn 0 v w x = 1`. -/
@[simp, grind =]
theorem binaryBellFn_zero (v w : CoordinateSpace l → ℝ) (x : CoordinateSpace l) :
    binaryBellFn (0 : Fin l → ℕ) v w x = 1 := by simp [binaryBellFn_def]

/-- Analytic multidimensional $P$-polynomial evaluation `P_n(q)(x)`. -/
def pBellFn (n : Fin l → ℕ) (q : CoordinateSpace l → ℝ) (x : CoordinateSpace l) : ℝ :=
  pBellJet n (fun β ↦ multiPartialDeriv β q x)

/-- Definitional equation for `IntegrablePDE.pBellFn`. -/
theorem pBellFn_def (n : Fin l → ℕ) (q : CoordinateSpace l → ℝ) (x : CoordinateSpace l) :
    pBellFn n q x = pBellJet n (fun β ↦ multiPartialDeriv β q x) := rfl

/-- Base case `pBellFn 0 q x = 1`. -/
@[simp, grind =]
theorem pBellFn_zero (q : CoordinateSpace l → ℝ) (x : CoordinateSpace l) :
    pBellFn (0 : Fin l → ℕ) q x = 1 := by simp [pBellFn_def]

/-- Hirota bilinear differential operator `(D^n F · G)(x)` on `CoordinateSpace l`. -/
def hirotaD (n : Fin l → ℕ) (F G : CoordinateSpace l → ℝ) (x : CoordinateSpace l) : ℝ :=
  ∑ β ∈ Finset.Iic n, ((∏ j, (n j).choose (β j) : ℕ) : ℝ) *
    (-1 : ℝ) ^ (∑ j, (n j - β j)) * multiPartialDeriv β F x * multiPartialDeriv (n - β) G x

/-- Definitional equation for `IntegrablePDE.hirotaD`. -/
theorem hirotaD_def (n : Fin l → ℕ) (F G : CoordinateSpace l → ℝ) (x : CoordinateSpace l) :
    hirotaD n F G x = ∑ β ∈ Finset.Iic n, ((∏ j, (n j).choose (β j) : ℕ) : ℝ) *
      (-1 : ℝ) ^ (∑ j, (n j - β j)) * multiPartialDeriv β F x *
      multiPartialDeriv (n - β) G x := rfl

/-- Base case `hirotaD 0 F G x = F x * G x`. -/
@[simp, grind =]
theorem hirotaD_zero (F G : CoordinateSpace l → ℝ) (x : CoordinateSpace l) :
    hirotaD (0 : Fin l → ℕ) F G x = F x * G x := by
  have hbot : Finset.Iic (0 : Fin l → ℕ) = {0} := Finset.Iic_bot
  have hsub0 : (0 : Fin l → ℕ) - 0 = 0 := by ext i; simp
  rw [hirotaD_def, hbot, Finset.sum_singleton, hsub0]; simp

/-- Word-splitting representation of the Hirota bilinear operator `hirotaD n F G x`. -/
theorem hirotaD_eq_sum_revzip (n : Fin l → ℕ) (F G : CoordinateSpace l → ℝ)
    (x : CoordinateSpace l) :
    hirotaD n F G x = ((multiIndexWord n).sublists'.revzip.map fun p ↦
      (-1 : ℝ) ^ p.2.length * multiPartialDeriv (wordMultiIndex p.1) F x *
        multiPartialDeriv (wordMultiIndex p.2) G x).sum := by
  have h := sum_revzip_sublists'_wordMultiIndex (multiIndexWord n)
    (fun β γ ↦ (-1 : ℝ) ^ (∑ j, γ j) * multiPartialDeriv β F x * multiPartialDeriv γ G x)
  have hmap : ((multiIndexWord n).sublists'.revzip.map fun p ↦
      (-1 : ℝ) ^ (∑ j, wordMultiIndex p.2 j) * multiPartialDeriv (wordMultiIndex p.1) F x *
        multiPartialDeriv (wordMultiIndex p.2) G x) =
      ((multiIndexWord n).sublists'.revzip.map fun p ↦
        (-1 : ℝ) ^ p.2.length * multiPartialDeriv (wordMultiIndex p.1) F x *
          multiPartialDeriv (wordMultiIndex p.2) G x) :=
    List.map_congr_left fun p _ ↦ by rw [sum_wordMultiIndex]
  rw [← hmap, h]
  simp only [wordMultiIndex_multiIndexWord, hirotaD_def, Pi.sub_apply, nsmul_eq_mul, mul_assoc]

/-- Analytic exponential Bell formula: `Y_n(y)(x) = e^{-y(x)} ∂^n (e^y)(x)` for `C^|n|` `y`. -/
theorem multiBellFn_eq_exp_mul_multiPartialDeriv_exp (n : Fin l → ℕ)
    {y : CoordinateSpace l → ℝ} (hy : ContDiff ℝ (∑ i, n i) y) (x : CoordinateSpace l) :
    multiBellFn n y x = Real.exp (-y x) * multiPartialDeriv n (fun z ↦ Real.exp (y z)) x := by
  have hy_len : ContDiff ℝ (multiIndexWord n).length y := by
    rw [length_multiIndexWord]; push_cast; exact hy
  rw [multiPartialDeriv_def, coordinateDeriv_exp (multiIndexWord n) hy_len x]
  have hcong : wordBellJet (multiIndexWord n) (fun β ↦ coordinateDeriv β y x) =
      multiBellFn n y x := by
    rw [multiBellFn_def, multiBellJet_def]
    refine wordBellJet_congr fun γ hγ ↦ ?_; rw [length_multiIndexWord] at hγ
    exact congrFun (coordinateDeriv_eq_multiPartialDeriv (hy.of_le (by exact_mod_cast hγ))) x
  rw [hcong, ← mul_assoc, Real.exp_neg, inv_mul_cancel₀ (Real.exp_ne_zero (y x)), one_mul]

private lemma exists_contDiff_log_eventuallyEq {ψ : CoordinateSpace l → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) {x : CoordinateSpace l} (hx : 0 < ψ x) :
    ∃ y : CoordinateSpace l → ℝ, ContDiff ℝ ∞ y ∧ y =ᶠ[𝓝 x] fun z ↦ Real.log (ψ z) := by
  obtain ⟨R, hR, hpos⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_lt continuous_const hψ.continuous).mem_nhds hx)
  set b : ContDiffBump x := ⟨R / 3, R / 2, by positivity, by linarith⟩
  refine ⟨fun z ↦ b z * Real.log (ψ z), ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]; intro z
    by_cases hz : z ∈ Metric.ball x R
    · exact b.contDiffAt.mul ((hψ.contDiffAt).log (hpos hz).ne')
    · have hout : z ∈ (Metric.closedBall x (R / 2))ᶜ := by
        rw [Set.mem_compl_iff, Metric.mem_closedBall, not_le]
        rw [Metric.mem_ball, not_lt] at hz; linarith
      have hev : (fun w ↦ b w * Real.log (ψ w)) =ᶠ[𝓝 z] 0 := by
        filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hout] with w hw
        rw [Set.mem_compl_iff, Metric.mem_closedBall, not_le] at hw; simp [b.zero_of_le_dist hw.le]
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev
  · filter_upwards [b.eventuallyEq_one] with z hz; simp [hz]

/-- Hopf–Cole logarithmic derivative identity: `Y_n(ln ψ)(x) = ∂^n ψ(x) / ψ(x)` for smooth
`ψ` with `ψ(x) > 0`. -/
theorem multiBellFn_log_eq_div (n : Fin l → ℕ) {ψ : CoordinateSpace l → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) {x : CoordinateSpace l} (hx : 0 < ψ x) :
    multiBellFn n (fun z ↦ Real.log (ψ z)) x = multiPartialDeriv n ψ x / ψ x := by
  obtain ⟨y, hy, hev⟩ := exists_contDiff_log_eventuallyEq hψ hx
  have hbell : multiBellFn n (fun z ↦ Real.log (ψ z)) x = multiBellFn n y x := by
    simp only [multiBellFn_def, multiBellJet_def]; congr 1; ext α
    exact (hev.symm.multiPartialDeriv (wordMultiIndex α)).eq_of_nhds
  have hexp_ev : (fun z ↦ Real.exp (y z)) =ᶠ[𝓝 x] ψ := by
    filter_upwards [hev, (isOpen_lt continuous_const hψ.continuous).mem_nhds hx] with z hz1 hz2
    rw [hz1, Real.exp_log hz2]
  rw [hbell, multiBellFn_eq_exp_mul_multiPartialDeriv_exp n (hy.of_le (by simp)) x,
    (hexp_ev.multiPartialDeriv n).eq_of_nhds, hev.eq_of_nhds, Real.exp_neg, Real.exp_log hx,
    div_eq_inv_mul]

private lemma coordinateDeriv_reflect {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (α : List (Fin l)) (g : CoordinateSpace l → F) (x z : CoordinateSpace l) :
    coordinateDeriv α (fun w ↦ g (2 • x - w)) z =
      (-1 : ℝ) ^ α.length • coordinateDeriv α g (2 • x - z) := by
  induction α generalizing z with
  | nil => simp
  | cons j js ih =>
    have hfun : (coordinateDeriv js fun w ↦ g (2 • x - w)) =
        fun w ↦ (-1 : ℝ) ^ js.length • coordinateDeriv js g (2 • x - w) := funext fun w ↦ ih w
    have h1 : ∀ w, HasFDerivAt (fun u : CoordinateSpace l ↦ 2 • x - u)
        (-ContinuousLinearMap.id ℝ (CoordinateSpace l)) w := fun w ↦
      ((hasFDerivAt_const (2 • x) w).sub (hasFDerivAt_id w)).congr_fderiv (by ext v; simp)
    rw [coordinateDeriv_cons, hfun, coordinateDeriv_cons]
    by_cases hd : DifferentiableAt ℝ (coordinateDeriv js g) (2 • x - z)
    · have hderiv : HasFDerivAt (fun w ↦ (-1 : ℝ) ^ js.length • coordinateDeriv js g (2 • x - w))
          (((-1 : ℝ) ^ js.length) • ((fderiv ℝ (coordinateDeriv js g) (2 • x - z)).comp
            (-ContinuousLinearMap.id ℝ (CoordinateSpace l)))) z :=
        (hd.hasFDerivAt.comp z (h1 z)).const_smul ((-1 : ℝ) ^ js.length)
      rw [hderiv.fderiv]; simp [List.length_cons, pow_succ']
    · have hnd : ¬ DifferentiableAt ℝ
          (fun w ↦ (-1 : ℝ) ^ js.length • coordinateDeriv js g (2 • x - w)) z := by
        intro hdz
        have h1' : DifferentiableAt ℝ (fun w ↦ coordinateDeriv js g (2 • x - w)) z :=
          (hdz.const_smul ((-1 : ℝ) ^ js.length)).congr_of_eventuallyEq
            (Eventually.of_forall fun w ↦ by
              rw [Pi.smul_apply, smul_smul, ← pow_add, ← two_mul, pow_mul]; norm_num)
        have h1'' : DifferentiableAt ℝ (fun w ↦ coordinateDeriv js g (2 • x - w))
            (2 • x - (2 • x - z)) := by simpa [two_smul] using h1'
        have hcomp := h1''.comp (2 • x - z) (h1 (2 • x - z)).differentiableAt
        rw [show (fun w ↦ coordinateDeriv js g (2 • x - w)) ∘ (fun w ↦ 2 • x - w) =
          coordinateDeriv js g from by ext w; simp] at hcomp
        exact hd hcomp
      rw [fderiv_zero_of_not_differentiableAt hnd, fderiv_zero_of_not_differentiableAt hd]; simp

private lemma multiPartialDeriv_reflect (n : Fin l → ℕ) (g : CoordinateSpace l → ℝ)
    (x : CoordinateSpace l) :
    multiPartialDeriv n (fun w ↦ g (2 • x - w)) x =
      (-1 : ℝ) ^ (∑ i, n i) * multiPartialDeriv n g x := by
  rw [multiPartialDeriv_def, coordinateDeriv_reflect, length_multiIndexWord, smul_eq_mul,
    two_smul, add_sub_cancel_right]; rfl

/-- Hirota–Bell identity: for smooth `F, G` with `F(x) > 0` and `G(x) > 0`,
`𝒴_n(ln(F / G), ln(F G))(x) = (F(x) G(x))⁻¹ (D^n F · G)(x)`. -/
theorem binaryBellFn_log_eq_hirotaD_div (n : Fin l → ℕ) {F G : CoordinateSpace l → ℝ}
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) {x : CoordinateSpace l}
    (hFx : 0 < F x) (hGx : 0 < G x) :
    binaryBellFn n (fun z ↦ Real.log (F z / G z)) (fun z ↦ Real.log (F z * G z)) x =
      (F x * G x)⁻¹ * hirotaD n F G x := by
  obtain ⟨f, hf, hevf⟩ := exists_contDiff_log_eventuallyEq hF hFx
  obtain ⟨g, hg, hevg⟩ := exists_contDiff_log_eventuallyEq hG hGx
  have hFpos : ∀ᶠ z in 𝓝 x, 0 < F z := (isOpen_lt continuous_const hF.continuous).mem_nhds hFx
  have hGpos : ∀ᶠ z in 𝓝 x, 0 < G z := (isOpen_lt continuous_const hG.continuous).mem_nhds hGx
  have hdiv_ev : (fun z ↦ Real.log (F z / G z)) =ᶠ[𝓝 x] f - g := by
    filter_upwards [hevf, hevg, hFpos, hGpos] with z hfz hgz hFz hGz
    rw [Real.log_div hFz.ne' hGz.ne', Pi.sub_apply, hfz, hgz]
  have hmul_ev : (fun z ↦ Real.log (F z * G z)) =ᶠ[𝓝 x] f + g := by
    filter_upwards [hevf, hevg, hFpos, hGpos] with z hfz hgz hFz hGz
    rw [Real.log_mul hFz.ne' hGz.ne', Pi.add_apply, hfz, hgz]
  have hexpF : (fun z ↦ Real.exp (f z)) =ᶠ[𝓝 x] F := by
    filter_upwards [hevf, hFpos] with z hfz hFz; rw [hfz, Real.exp_log hFz]
  have hexpG : (fun z ↦ Real.exp (g z)) =ᶠ[𝓝 x] G := by
    filter_upwards [hevg, hGpos] with z hgz hGz; rw [hgz, Real.exp_log hGz]
  set h : CoordinateSpace l → ℝ := fun z ↦ f z + g (2 • x - z)
  have hh : ContDiff ℝ ∞ h := hf.add (hg.comp (contDiff_const.sub contDiff_id))
  have hjet_eq : (fun β ↦ multiPartialDeriv β h x) =
      binaryJet (fun β ↦ multiPartialDeriv β (f - g) x)
        (fun β ↦ multiPartialDeriv β (f + g) x) := by
    ext β
    have hg_refl_cd : ContDiff ℝ ∞ fun z ↦ g (2 • x - z) :=
      hg.comp (contDiff_const.sub contDiff_id)
    have hadd_f : multiPartialDeriv β h x =
        multiPartialDeriv β f x + (-1 : ℝ) ^ (∑ j, β j) * multiPartialDeriv β g x := by
      have hfun : h = f + fun z ↦ g (2 • x - z) := rfl
      rw [hfun, multiPartialDeriv_add β (hf.of_le (by simp)) (hg_refl_cd.of_le (by simp)),
        Pi.add_apply, multiPartialDeriv_reflect]
    rw [hadd_f]; by_cases hodd : Odd (∑ j, β j)
    · rw [binaryJet_of_odd _ _ hodd, hodd.neg_one_pow]
      have hsub : f - g = f + ((-1 : ℝ) • g) := by ext z; simp [sub_eq_add_neg]
      have hneg_cd : ContDiff ℝ (∑ j,
        β j) ((-1 : ℝ) • g) := (hg.const_smul (-1 : ℝ)).of_le (by simp)
      rw [hsub, multiPartialDeriv_add β (hf.of_le (by simp)) hneg_cd, multiPartialDeriv_const_smul]
      simp
    · have hev : Even (∑ j, β j) := Nat.not_odd_iff_even.mp hodd
      rw [binaryJet_of_even _ _ hev, hev.neg_one_pow, one_mul,
        multiPartialDeriv_add β (hf.of_le (by simp)) (hg.of_le (by simp))]; rfl
  have hbell_h : binaryBellFn n (fun z ↦ Real.log (F z / G z))
      (fun z ↦ Real.log (F z * G z)) x = multiBellFn n h x := by
    rw [binaryBellFn_def, binaryBellJet_def, multiBellFn_def,
      show (fun β ↦ multiPartialDeriv β (fun z ↦ Real.log (F z / G z)) x) =
        fun β ↦ multiPartialDeriv β (f - g) x from
        funext fun β ↦ (hdiv_ev.multiPartialDeriv β).eq_of_nhds,
      show (fun β ↦ multiPartialDeriv β (fun z ↦ Real.log (F z * G z)) x) =
        fun β ↦ multiPartialDeriv β (f + g) x from
        funext fun β ↦ (hmul_ev.multiPartialDeriv β).eq_of_nhds, ← hjet_eq]
  rw [hbell_h, multiBellFn_eq_exp_mul_multiPartialDeriv_exp n (hh.of_le (by simp)) x]
  have hx_val : Real.exp (-h x) = (F x * G x)⁻¹ := by
    simp only [h, two_smul, add_sub_cancel_right, neg_add, Real.exp_add, Real.exp_neg,
      hexpF.eq_of_nhds, hexpG.eq_of_nhds, mul_inv]
  have hexp_h : (fun z ↦ Real.exp (h z)) =
      (fun z ↦ Real.exp (f z)) * (fun z ↦ Real.exp (g (2 • x - z))) := by
    ext z; exact Real.exp_add (f z) (g (2 • x - z))
  have hf_cd : ContDiff ℝ (∑ j, n j) (fun z ↦ Real.exp (f z)) :=
    Real.contDiff_exp.comp (hf.of_le (by simp))
  have hg_cd : ContDiff ℝ (∑ j, n j) (fun z ↦ Real.exp (g (2 • x - z))) :=
    (Real.contDiff_exp.comp (hg.comp (contDiff_const.sub contDiff_id))).of_le (by simp)
  rw [hx_val, hexp_h, multiPartialDeriv_mul n hf_cd hg_cd x]; congr 1; rw [hirotaD_def]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  have hg_refl : multiPartialDeriv (n - β) (fun w ↦ Real.exp (g (2 • x - w))) x =
      (-1 : ℝ) ^ (∑ j, (n j - β j)) * multiPartialDeriv (n - β) (fun w ↦ Real.exp (g w)) x := by
    simpa [Pi.sub_apply] using multiPartialDeriv_reflect (n - β) (fun w ↦ Real.exp (g w)) x
  rw [hg_refl, (hexpF.multiPartialDeriv β).eq_of_nhds,
    (hexpG.multiPartialDeriv (n - β)).eq_of_nhds]; ring

/-- Diagonal $P$-polynomial specialization: for smooth `G` with `G(x) > 0`,
`P_n(2 ln G)(x) = (G(x) ^ 2)⁻¹ (D^n G · G)(x)`. -/
theorem pBellFn_two_mul_log_eq_hirotaD_div (n : Fin l → ℕ) {G : CoordinateSpace l → ℝ}
    (hG : ContDiff ℝ ∞ G) {x : CoordinateSpace l} (hGx : 0 < G x) :
    pBellFn n (fun z ↦ 2 * Real.log (G z)) x = (G x ^ 2)⁻¹ * hirotaD n G G x := by
  have hGpos : ∀ᶠ z in 𝓝 x, 0 < G z := (isOpen_lt continuous_const hG.continuous).mem_nhds hGx
  have hzero_ev : (fun z ↦ Real.log (G z / G z)) =ᶠ[𝓝 x] 0 := by
    filter_upwards [hGpos] with z hGz; simp [div_self hGz.ne']
  have htwo_ev : (fun z ↦ Real.log (G z * G z)) =ᶠ[𝓝 x] fun z ↦ 2 * Real.log (G z) := by
    filter_upwards [hGpos] with z hGz; rw [Real.log_mul hGz.ne' hGz.ne', two_mul]
  have hjet : binaryJet (0 : (Fin l → ℕ) → ℝ)
      (fun β ↦ multiPartialDeriv β (fun z ↦ 2 * Real.log (G z)) x) =
      binaryJet (fun β ↦ multiPartialDeriv β (fun z ↦ Real.log (G z / G z)) x)
        (fun β ↦ multiPartialDeriv β (fun z ↦ Real.log (G z * G z)) x) := by
    congr 1
    · ext β; rw [(hzero_ev.multiPartialDeriv β).eq_of_nhds]; simp
    · ext β; exact (htwo_ev.multiPartialDeriv β).eq_of_nhds.symm
  rw [pBellFn_def, pBellJet_def, binaryBellJet_def, hjet, ← binaryBellJet_def, ← binaryBellFn_def,
    binaryBellFn_log_eq_hirotaD_div n hG hG hGx hGx, sq]

/-- Every odd-weight diagonal Hirota derivative `(D^n G · G)(x)` vanishes. -/
theorem hirotaD_self_eq_zero_of_odd {n : Fin l → ℕ} (hn : Odd (∑ i, n i))
    (G : CoordinateSpace l → ℝ) (x : CoordinateSpace l) : hirotaD n G G x = 0 := by
  rw [hirotaD_def]
  set f : (Fin l → ℕ) → ℝ := fun β ↦
    ((∏ j, (n j).choose (β j) : ℕ) : ℝ) * (-1 : ℝ) ^ (∑ j, (n j - β j)) *
      multiPartialDeriv β G x * multiPartialDeriv (n - β) G x
  have hinv : ∑ β ∈ Finset.Iic n, f (n - β) = ∑ β ∈ Finset.Iic n, f β :=
    Finset.sum_bij' (fun β _ ↦ n - β) (fun β _ ↦ n - β)
      (fun _ _ ↦ Finset.mem_Iic.mpr fun j ↦ Nat.sub_le _ _)
      (fun _ _ ↦ Finset.mem_Iic.mpr fun j ↦ Nat.sub_le _ _)
      (fun β hβ ↦ by
        ext j; have hj : β j ≤ n j := Finset.mem_Iic.mp hβ j; simp only [Pi.sub_apply]; omega)
      (fun β hβ ↦ by
        ext j; have hj : β j ≤ n j := Finset.mem_Iic.mp hβ j; simp only [Pi.sub_apply]; omega)
      (fun _ _ ↦ rfl)
  have hneg : ∀ β ∈ Finset.Iic n, f (n - β) = -f β := by
    intro β hβ; rw [Finset.mem_Iic] at hβ
    have hsub_sub : n - (n - β) = β := by
      ext j; have hj : β j ≤ n j := hβ j; simp only [Pi.sub_apply]; omega
    have hchoose : (∏ j, (n j).choose ((n - β) j)) = ∏ j, (n j).choose (β j) :=
      Finset.prod_congr rfl fun j _ ↦ Nat.choose_symm (hβ j)
    have hexp_sum : (∑ j, (n j - (n - β) j)) + (∑ j, (n j - β j)) = ∑ j, n j := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj : β j ≤ n j := hβ j; simp only [Pi.sub_apply]; omega
    have hpow_mul :
        (-1 : ℝ) ^ (∑ j, (n j - (n - β) j)) * (-1 : ℝ) ^ (∑ j, (n j - β j)) = -1 := by
      rw [← pow_add, hexp_sum, hn.neg_one_pow]
    have hsq : (-1 : ℝ) ^ (∑ j, (n j - β j)) * (-1 : ℝ) ^ (∑ j, (n j - β j)) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    have hpow_neg :
        (-1 : ℝ) ^ (∑ j, (n j - (n - β) j)) = -(-1 : ℝ) ^ (∑ j, (n j - β j)) := by
      calc (-1 : ℝ) ^ (∑ j, (n j - (n - β) j))
          = ((-1 : ℝ) ^ (∑ j, (n j - (n - β) j)) * (-1 : ℝ) ^ (∑ j, (n j - β j))) *
              (-1 : ℝ) ^ (∑ j, (n j - β j)) := by rw [mul_assoc, hsq, mul_one]
        _ = -(-1 : ℝ) ^ (∑ j, (n j - β j)) := by rw [hpow_mul, neg_one_mul]
    simp only [f]; rw [hsub_sub, hchoose, hpow_neg]; ring
  have hsum_neg : ∑ β ∈ Finset.Iic n, f (n - β) = -∑ β ∈ Finset.Iic n, f β := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl hneg
  linarith

end AnalyticHirotaBell

/-! ### 3. Two-Dimensional Specializations and Low-Order Formulas -/

section TwoDimensionalSpecializations

/-- Two-dimensional exponential Bell polynomial `Y_{m x, k t}(y)(p)` on `ℝ × ℝ`. -/
def multiBell2D (m k : ℕ) (y : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  multiBellFn ![m, k] (y ∘ fromCoord2) (toCoord2 p)

/-- Definitional equation for `IntegrablePDE.multiBell2D`. -/
theorem multiBell2D_def (m k : ℕ) (y : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    multiBell2D m k y p = multiBellFn ![m, k] (y ∘ fromCoord2) (toCoord2 p) := rfl

/-- Base case `multiBell2D 0 0 y p = 1`. -/
@[simp, grind =]
theorem multiBell2D_zero (y : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : multiBell2D 0 0 y p = 1 := by
  have h0 : (![0, 0] : Fin 2 → ℕ) = 0 := by ext i; fin_cases i <;> rfl
  rw [multiBell2D_def, h0, multiBellFn_zero]

/-- Two-dimensional binary Bell polynomial `𝒴_{m x, k t}(v, w)(p)` on `ℝ × ℝ`. -/
def binaryBell2D (m k : ℕ) (v w : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  binaryBellFn ![m, k] (v ∘ fromCoord2) (w ∘ fromCoord2) (toCoord2 p)

/-- Definitional equation for `IntegrablePDE.binaryBell2D`. -/
theorem binaryBell2D_def (m k : ℕ) (v w : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    binaryBell2D m k v w p =
      binaryBellFn ![m, k] (v ∘ fromCoord2) (w ∘ fromCoord2) (toCoord2 p) := rfl

/-- Base case `binaryBell2D 0 0 v w p = 1`. -/
@[simp, grind =]
theorem binaryBell2D_zero (v w : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : binaryBell2D 0 0 v w p = 1 := by
  have h0 : (![0, 0] : Fin 2 → ℕ) = 0 := by ext i; fin_cases i <;> rfl
  rw [binaryBell2D_def, h0, binaryBellFn_zero]

/-- Two-dimensional $P$-polynomial `P_{m x, k t}(q)(p)` on `ℝ × ℝ`. -/
def pBell2D (m k : ℕ) (q : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  pBellFn ![m, k] (q ∘ fromCoord2) (toCoord2 p)

/-- Definitional equation for `IntegrablePDE.pBell2D`. -/
theorem pBell2D_def (m k : ℕ) (q : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    pBell2D m k q p = pBellFn ![m, k] (q ∘ fromCoord2) (toCoord2 p) := rfl

/-- Base case `pBell2D 0 0 q p = 1`. -/
@[simp, grind =]
theorem pBell2D_zero (q : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : pBell2D 0 0 q p = 1 := by
  have h0 : (![0, 0] : Fin 2 → ℕ) = 0 := by ext i; fin_cases i <;> rfl
  rw [pBell2D_def, h0, pBellFn_zero]

/-- Two-dimensional Hirota bilinear differential operator `(D_x^m D_t^k F · G)(p)` on `ℝ × ℝ`. -/
def hirotaD2D (m k : ℕ) (F G : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  hirotaD ![m, k] (F ∘ fromCoord2) (G ∘ fromCoord2) (toCoord2 p)

/-- Definitional equation for `IntegrablePDE.hirotaD2D`. -/
theorem hirotaD2D_def (m k : ℕ) (F G : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    hirotaD2D m k F G p = hirotaD ![m, k] (F ∘ fromCoord2) (G ∘ fromCoord2) (toCoord2 p) := rfl

/-- Base case `hirotaD2D 0 0 F G p = F p * G p`. -/
@[simp, grind =]
theorem hirotaD2D_zero (F G : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : hirotaD2D 0 0 F G p = F p * G p := by
  have h0 : (![0, 0] : Fin 2 → ℕ) = 0 := by ext i; fin_cases i <;> rfl
  rw [hirotaD2D_def, h0, hirotaD_zero]; simp

/-- Two-dimensional Hirota–Bell identity on `ℝ × ℝ`. -/
theorem binaryBell2D_log_eq_hirotaD2D_div (m k : ℕ) {F G : ℝ × ℝ → ℝ}
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) {p : ℝ × ℝ} (hFp : 0 < F p) (hGp : 0 < G p) :
    binaryBell2D m k (fun q ↦ Real.log (F q / G q)) (fun q ↦ Real.log (F q * G q)) p =
      (F p * G p)⁻¹ * hirotaD2D m k F G p := by
  have h := binaryBellFn_log_eq_hirotaD_div ![m, k]
    (hF.comp fromCoord2.contDiff) (hG.comp fromCoord2.contDiff)
    (by simpa using hFp : 0 < (F ∘ fromCoord2) (toCoord2 p))
    (by simpa using hGp : 0 < (G ∘ fromCoord2) (toCoord2 p))
  change binaryBell2D m k (fun q ↦ Real.log (F q / G q)) (fun q ↦ Real.log (F q * G q)) p =
    ((F ∘ fromCoord2) (toCoord2 p) * (G ∘ fromCoord2) (toCoord2 p))⁻¹ * hirotaD2D m k F G p at h
  simpa only [Function.comp_apply, fromCoord2_toCoord2] using h

/-- Two-dimensional diagonal $P$-polynomial identity
`P_{m x, k t}(2 ln G) = G⁻² D_x^m D_t^k G · G`. -/
theorem pBell2D_two_mul_log_eq_hirotaD2D_div (m k : ℕ) {G : ℝ × ℝ → ℝ}
    (hG : ContDiff ℝ ∞ G) {p : ℝ × ℝ} (hGp : 0 < G p) :
    pBell2D m k (fun q ↦ 2 * Real.log (G q)) p = (G p ^ 2)⁻¹ * hirotaD2D m k G G p := by
  have h := pBellFn_two_mul_log_eq_hirotaD_div ![m, k] (hG.comp fromCoord2.contDiff)
    (by simpa using hGp : 0 < (G ∘ fromCoord2) (toCoord2 p))
  change pBell2D m k (fun q ↦ 2 * Real.log (G q)) p =
    ((G ∘ fromCoord2) (toCoord2 p) ^ 2)⁻¹ * hirotaD2D m k G G p at h
  simpa only [Function.comp_apply, fromCoord2_toCoord2] using h

private lemma wordMultiIndex2_cons_zero (α : List (Fin 2)) :
    wordMultiIndex (0 :: α) = ![wordMultiIndex α 0 + 1, wordMultiIndex α 1] := by
  ext i; fin_cases i <;> simp

private lemma wordMultiIndex2_cons_one (α : List (Fin 2)) :
    wordMultiIndex (1 :: α) = ![wordMultiIndex α 0, wordMultiIndex α 1 + 1] := by
  ext i; fin_cases i <;> simp

private lemma wordMultiIndex2_nil : wordMultiIndex ([] : List (Fin 2)) = ![0, 0] := by
  ext i; fin_cases i <;> simp

private lemma binaryJet_two_odd {R : Type*} (v w : (Fin 2 → ℕ) → R) {a b : ℕ}
    (h : Odd (a + b)) : binaryJet v w ![a, b] = v ![a, b] :=
  binaryJet_of_odd v w (by simpa using h)

private lemma binaryJet_two_even {R : Type*} (v w : (Fin 2 → ℕ) → R) {a b : ℕ}
    (h : Even (a + b)) : binaryJet v w ![a, b] = w ![a, b] :=
  binaryJet_of_even v w (by simpa using h)

private lemma multiPartialDeriv2_eq {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (m k : ℕ)
    (p : ℝ × ℝ) :
    multiPartialDeriv ![m, k] (f ∘ fromCoord2) (toCoord2 p) = (partialX^[m] (partialT^[k] f)) p :=
  (iterPartialX_iterPartialT_eq_multiPartialDeriv hf m k p).symm

private lemma multiIndexWord2 (m k : ℕ) :
    multiIndexWord ![m, k] = List.replicate m 0 ++ List.replicate k 1 := by
  simp [multiIndexWord_def, List.finRange_succ, List.finRange_zero]

private lemma wordBellJet_1 {l : ℕ} {R : Type*} [CommRing R] (a : Fin l) (y : List (Fin l) → R) :
    wordBellJet [a] y = y [a] := by
  simp only [wordBellJet_cons, wordBellJet_nil, List.revzip, List.sublists'_nil, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.zip_cons_cons, List.zip_nil_left, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil]
  ring

private lemma wordBellJet_2 {l : ℕ} {R : Type*} [CommRing R] (a b : Fin l) (y : List (Fin l) → R) :
    wordBellJet [a, b] y = y [a, b] + y [a] * y [b] := by
  simp only [wordBellJet_cons, wordBellJet_nil, List.revzip, List.sublists'_cons,
    List.sublists'_nil, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

private lemma wordBellJet_3 {l : ℕ} {R : Type*} [CommRing R] (a b c : Fin l)
    (y : List (Fin l) → R) :
    wordBellJet [a, b, c] y =
      y [a, b, c] + y [a, b] * y [c] + y [a, c] * y [b] + y [a] * wordBellJet [b, c] y := by
  simp only [wordBellJet_cons, wordBellJet_nil, List.revzip, List.sublists'_cons,
    List.sublists'_nil, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

private lemma wordBellJet_4 {l : ℕ} {R : Type*} [CommRing R] (a b c d : Fin l)
    (y : List (Fin l) → R) :
    wordBellJet [a, b, c, d] y =
      y [a, b, c, d] + y [a, b, c] * y [d] + y [a, b, d] * y [c] +
        y [a, b] * wordBellJet [c, d] y + y [a, c, d] * y [b] +
        y [a, c] * wordBellJet [b, d] y + y [a, d] * wordBellJet [b, c] y +
        y [a] * wordBellJet [b, c, d] y := by
  simp only [wordBellJet_cons, wordBellJet_nil, List.revzip, List.sublists'_cons,
    List.sublists'_nil, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

private lemma wmi2_eq (α : List (Fin 2)) (a b : ℕ) (ha : α.count 0 = a) (hb : α.count 1 = b) :
    wordMultiIndex α = ![a, b] := by
  ext i; fin_cases i
  · exact ha
  · exact hb

private lemma multiBellJet2_1_0 {R : Type*} [CommRing R] (y : (Fin 2 → ℕ) → R) :
    multiBellJet ![1, 0] y = y ![1, 0] := by
  rw [multiBellJet_def, multiIndexWord2]; change wordBellJet [0] _ = _
  rw [wordBellJet_1, wmi2_eq [0] 1 0 rfl rfl]

private lemma multiBellJet2_2_0 {R : Type*} [CommRing R] (y : (Fin 2 → ℕ) → R) :
    multiBellJet ![2, 0] y = y ![2, 0] + y ![1, 0] ^ 2 := by
  rw [multiBellJet_def, multiIndexWord2]; change wordBellJet [0, 0] _ = _
  rw [wordBellJet_2, wmi2_eq [0, 0] 2 0 rfl rfl, wmi2_eq [0] 1 0 rfl rfl]; ring

private lemma multiBellJet2_1_1 {R : Type*} [CommRing R] (y : (Fin 2 → ℕ) → R) :
    multiBellJet ![1, 1] y = y ![1, 1] + y ![1, 0] * y ![0, 1] := by
  rw [multiBellJet_def, multiIndexWord2]; change wordBellJet [0, 1] _ = _
  rw [wordBellJet_2, wmi2_eq [0, 1] 1 1 rfl rfl, wmi2_eq [0] 1 0 rfl rfl, wmi2_eq [1] 0 1 rfl rfl]

private lemma multiBellJet2_3_0 {R : Type*} [CommRing R] (y : (Fin 2 → ℕ) → R) :
    multiBellJet ![3, 0] y = y ![3, 0] + 3 * y ![2, 0] * y ![1, 0] + y ![1, 0] ^ 3 := by
  rw [multiBellJet_def, multiIndexWord2]; change wordBellJet [0, 0, 0] _ = _
  rw [wordBellJet_3, wordBellJet_2, wmi2_eq [0, 0, 0] 3 0 rfl rfl,
    wmi2_eq [0, 0] 2 0 rfl rfl, wmi2_eq [0] 1 0 rfl rfl]; ring

private lemma multiBellJet2_2_1 {R : Type*} [CommRing R] (y : (Fin 2 → ℕ) → R) :
    multiBellJet ![2, 1] y = y ![2, 1] + 2 * y ![1, 1] * y ![1, 0] + y ![2, 0] * y ![0, 1] +
        y ![1, 0] ^ 2 * y ![0, 1] := by
  rw [multiBellJet_def, multiIndexWord2]; change wordBellJet [0, 0, 1] _ = _
  rw [wordBellJet_3, wordBellJet_2, wmi2_eq [0, 0, 1] 2 1 rfl rfl,
    wmi2_eq [0, 0] 2 0 rfl rfl, wmi2_eq [0, 1] 1 1 rfl rfl,
    wmi2_eq [0] 1 0 rfl rfl, wmi2_eq [1] 0 1 rfl rfl]; ring

private lemma multiBellJet2_3_1 {R : Type*} [CommRing R] (y : (Fin 2 → ℕ) → R) :
    multiBellJet ![3, 1] y = y ![3, 1] + 3 * y ![2, 1] * y ![1, 0] + 3 * y ![1, 1] * y ![2, 0] +
        3 * y ![1, 1] * y ![1, 0] ^ 2 + y ![3, 0] * y ![0, 1] +
        3 * y ![2, 0] * y ![1, 0] * y ![0, 1] + y ![1, 0] ^ 3 * y ![0, 1] := by
  rw [multiBellJet_def, multiIndexWord2]; change wordBellJet [0, 0, 0, 1] _ = _
  rw [wordBellJet_4, wordBellJet_3, wordBellJet_2, wordBellJet_2,
    wmi2_eq [0, 0, 0, 1] 3 1 rfl rfl, wmi2_eq [0, 0, 0] 3 0 rfl rfl,
    wmi2_eq [0, 0, 1] 2 1 rfl rfl, wmi2_eq [0, 0] 2 0 rfl rfl,
    wmi2_eq [0, 1] 1 1 rfl rfl, wmi2_eq [0] 1 0 rfl rfl, wmi2_eq [1] 0 1 rfl rfl]; ring

private lemma multiBellJet2_4_0 {R : Type*} [CommRing R] (y : (Fin 2 → ℕ) → R) :
    multiBellJet ![4, 0] y = y ![4, 0] + 4 * y ![3, 0] * y ![1, 0] + 3 * y ![2, 0] ^ 2 +
        6 * y ![2, 0] * y ![1, 0] ^ 2 + y ![1, 0] ^ 4 := by
  rw [multiBellJet_def, multiIndexWord2]; change wordBellJet [0, 0, 0, 0] _ = _
  rw [wordBellJet_4, wordBellJet_3, wordBellJet_2,
    wmi2_eq [0, 0, 0, 0] 4 0 rfl rfl, wmi2_eq [0, 0, 0] 3 0 rfl rfl,
    wmi2_eq [0, 0] 2 0 rfl rfl, wmi2_eq [0] 1 0 rfl rfl]; ring

/-- Explicit formula `Y_{x, t}(y) = y_{xt} + y_x y_t` for smooth `y : ℝ × ℝ → ℝ`. -/
theorem multiBell2D_1_1 {y : ℝ × ℝ → ℝ} (hy : ContDiff ℝ ∞ y) (p : ℝ × ℝ) :
    multiBell2D 1 1 y p = partialX (partialT y) p + partialX y p * partialT y p := by
  rw [multiBell2D_def, multiBellFn_def, multiBellJet2_1_1,
    multiPartialDeriv2_eq hy 1 1, multiPartialDeriv2_eq hy 1 0, multiPartialDeriv2_eq hy 0 1]; rfl

/-- Explicit formula `Y_{2x, t}(y) = y_{xxt} + 2 y_{xt} y_x + y_{xx} y_t + y_x^2 y_t`. -/
theorem multiBell2D_2_1 {y : ℝ × ℝ → ℝ} (hy : ContDiff ℝ ∞ y) (p : ℝ × ℝ) :
    multiBell2D 2 1 y p =
      partialX^[2] (partialT y) p + 2 * partialX (partialT y) p * partialX y p +
        partialX^[2] y p * partialT y p + (partialX y p) ^ 2 * partialT y p := by
  rw [multiBell2D_def, multiBellFn_def, multiBellJet2_2_1,
    multiPartialDeriv2_eq hy 2 1, multiPartialDeriv2_eq hy 1 1, multiPartialDeriv2_eq hy 1 0,
    multiPartialDeriv2_eq hy 2 0, multiPartialDeriv2_eq hy 0 1]; rfl

/-- Explicit formula `𝒴_x(v, w) = v_x` for smooth `v : ℝ × ℝ → ℝ`. -/
theorem binaryBell2D_1_0 {v : ℝ × ℝ → ℝ} (hv : ContDiff ℝ ∞ v) (w : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    binaryBell2D 1 0 v w p = partialX v p := by
  rw [binaryBell2D_def, binaryBellFn_def, binaryBellJet_def, multiBellJet2_1_0,
    binaryJet_two_odd _ _ (by decide), multiPartialDeriv2_eq hv 1 0]; rfl

/-- Explicit formula `𝒴_{2x}(v, w) = w_{xx} + v_x^2` for smooth `v, w : ℝ × ℝ → ℝ`. -/
theorem binaryBell2D_2_0 {v w : ℝ × ℝ → ℝ} (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w)
    (p : ℝ × ℝ) :
    binaryBell2D 2 0 v w p = partialX^[2] w p + (partialX v p) ^ 2 := by
  rw [binaryBell2D_def, binaryBellFn_def, binaryBellJet_def, multiBellJet2_2_0,
    binaryJet_two_even _ _ (by decide), binaryJet_two_odd _ _ (by decide),
    multiPartialDeriv2_eq hw 2 0, multiPartialDeriv2_eq hv 1 0]; rfl

/-- Explicit formula `𝒴_{x, t}(v, w) = w_{xt} + v_x v_t` for smooth `v, w : ℝ × ℝ → ℝ`. -/
theorem binaryBell2D_1_1 {v w : ℝ × ℝ → ℝ} (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w)
    (p : ℝ × ℝ) :
    binaryBell2D 1 1 v w p = partialX (partialT w) p + partialX v p * partialT v p := by
  rw [binaryBell2D_def, binaryBellFn_def, binaryBellJet_def, multiBellJet2_1_1,
    binaryJet_two_even _ _ (by decide), binaryJet_two_odd _ _ (by decide),
    binaryJet_two_odd _ _ (by decide), multiPartialDeriv2_eq hw 1 1,
    multiPartialDeriv2_eq hv 1 0, multiPartialDeriv2_eq hv 0 1]; rfl

/-- Explicit formula `𝒴_{3x}(v, w) = v_{xxx} + 3 w_{xx} v_x + v_x^3` for smooth `v, w`. -/
theorem binaryBell2D_3_0 {v w : ℝ × ℝ → ℝ} (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w)
    (p : ℝ × ℝ) :
    binaryBell2D 3 0 v w p =
      partialX^[3] v p + 3 * partialX^[2] w p * partialX v p + (partialX v p) ^ 3 := by
  rw [binaryBell2D_def, binaryBellFn_def, binaryBellJet_def, multiBellJet2_3_0,
    binaryJet_two_odd _ _ (by decide), binaryJet_two_even _ _ (by decide),
    binaryJet_two_odd _ _ (by decide), multiPartialDeriv2_eq hv 3 0,
    multiPartialDeriv2_eq hw 2 0, multiPartialDeriv2_eq hv 1 0]; rfl

/-- Explicit formula `𝒴_{2x, t}(v, w) = v_{xxt} + 2 w_{xt} v_x + w_{xx} v_t + v_x^2 v_t`. -/
theorem binaryBell2D_2_1 {v w : ℝ × ℝ → ℝ} (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w)
    (p : ℝ × ℝ) :
    binaryBell2D 2 1 v w p =
      partialX^[2] (partialT v) p + 2 * partialX (partialT w) p * partialX v p +
        partialX^[2] w p * partialT v p + (partialX v p) ^ 2 * partialT v p := by
  rw [binaryBell2D_def, binaryBellFn_def, binaryBellJet_def, multiBellJet2_2_1,
    binaryJet_two_odd _ _ (by decide), binaryJet_two_even _ _ (by decide),
    binaryJet_two_odd _ _ (by decide), binaryJet_two_even _ _ (by decide),
    binaryJet_two_odd _ _ (by decide), multiPartialDeriv2_eq hv 2 1,
    multiPartialDeriv2_eq hw 1 1, multiPartialDeriv2_eq hv 1 0,
    multiPartialDeriv2_eq hw 2 0, multiPartialDeriv2_eq hv 0 1]; rfl

/-- Explicit formula `P_{x, t}(q) = q_{xt}` for smooth `q : ℝ × ℝ → ℝ`. -/
theorem pBell2D_1_1 {q : ℝ × ℝ → ℝ} (hq : ContDiff ℝ ∞ q) (p : ℝ × ℝ) :
    pBell2D 1 1 q p = partialX (partialT q) p := by
  rw [pBell2D_def, pBellFn_def, pBellJet_def, binaryBellJet_def, multiBellJet2_1_1,
    binaryJet_two_even _ _ (by decide), binaryJet_two_odd _ _ (by decide),
    binaryJet_two_odd _ _ (by decide), multiPartialDeriv2_eq hq 1 1]; simp

/-- Explicit formula `P_{2x}(q) = q_{xx}` for smooth `q : ℝ × ℝ → ℝ`. -/
theorem pBell2D_2_0 {q : ℝ × ℝ → ℝ} (hq : ContDiff ℝ ∞ q) (p : ℝ × ℝ) :
    pBell2D 2 0 q p = partialX^[2] q p := by
  rw [pBell2D_def, pBellFn_def, pBellJet_def, binaryBellJet_def, multiBellJet2_2_0,
    binaryJet_two_even _ _ (by decide), binaryJet_two_odd _ _ (by decide),
    multiPartialDeriv2_eq hq 2 0]; simp

/-- Explicit formula `P_{3x, t}(q) = q_{xxxt} + 3 q_{xx} q_{xt}` for smooth `q : ℝ × ℝ → ℝ`. -/
theorem pBell2D_3_1 {q : ℝ × ℝ → ℝ} (hq : ContDiff ℝ ∞ q) (p : ℝ × ℝ) :
    pBell2D 3 1 q p =
      partialX^[3] (partialT q) p + 3 * partialX^[2] q p * partialX (partialT q) p := by
  rw [pBell2D_def, pBellFn_def, pBellJet_def, binaryBellJet_def, multiBellJet2_3_1,
    binaryJet_two_even _ _ (by decide), binaryJet_two_odd _ _ (by decide),
    binaryJet_two_odd _ _ (by decide), binaryJet_two_even _ _ (by decide),
    binaryJet_two_even _ _ (by decide), binaryJet_two_odd _ _ (by decide),
    binaryJet_two_odd _ _ (by decide), multiPartialDeriv2_eq hq 3 1,
    multiPartialDeriv2_eq hq 2 0, multiPartialDeriv2_eq hq 1 1]; simp; ring

/-- Explicit formula `P_{4x}(q) = q_{xxxx} + 3 q_{xx}^2` for smooth `q : ℝ × ℝ → ℝ`. -/
theorem pBell2D_4_0 {q : ℝ × ℝ → ℝ} (hq : ContDiff ℝ ∞ q) (p : ℝ × ℝ) :
    pBell2D 4 0 q p = partialX^[4] q p + 3 * (partialX^[2] q p) ^ 2 := by
  rw [pBell2D_def, pBellFn_def, pBellJet_def, binaryBellJet_def, multiBellJet2_4_0,
    binaryJet_two_even _ _ (by decide), binaryJet_two_odd _ _ (by decide),
    binaryJet_two_odd _ _ (by decide), binaryJet_two_even _ _ (by decide),
    multiPartialDeriv2_eq hq 4 0, multiPartialDeriv2_eq hq 2 0]; simp

end TwoDimensionalSpecializations

end IntegrablePDE

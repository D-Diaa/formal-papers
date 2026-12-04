/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Exponentially Weighted Bielecki $C^1([0, T], E)$ Banach Spaces

This module constructs the exponentially weighted Bielecki space
`PaperLib.Calculus.BieleckiC1 T γ E` of continuously differentiable maps on `[0, T]` valued in a
real normed space `E`, equipped with the Bielecki norm
`‖u‖ = sup_{t ∈ [0, T]} (‖u(t)‖ + ‖u'(t)‖) / exp(γ t)`.

Pairs `(val, derivVal)` are coupled directly by the within-interval derivative relation
`HasDerivWithinAt (fun s ↦ val (projIcc 0 T hT s)) (derivVal t) (Icc 0 T) t` so the carrier is
faithful over every real normed space `E` without Bochner-integral totalization artifacts. When
`E` is complete, the fundamental theorem of calculus equivalence (`integral_eq`, `mkOfPair`) and
Banach completeness (`completeSpace`) hold.

All theorems are proved under standard Lean axioms.

## Main definitions

* `PaperLib.Calculus.c1PairSubmodule`: The `ℝ`-linear subspace of
  `C(Icc 0 T, E) × C(Icc 0 T, E)` consisting of pairs `(val, derivVal)` satisfying the
  within-interval derivative relation on `[0, T]`.
* `PaperLib.Calculus.BieleckiC1`: The weighted Bielecki space on `[0, T]` with exponential weight
  `γ`.
* `PaperLib.Calculus.BieleckiC1.val`, `PaperLib.Calculus.BieleckiC1.derivVal`,
  `PaperLib.Calculus.BieleckiC1.mkOfPair`, `PaperLib.Calculus.BieleckiC1.ofContDiffOn`,
  `PaperLib.Calculus.BieleckiC1.weightProfile`: Value and derivative projections, constructors from
  integral pairs or `ContDiffOn ℝ 1` maps, and the continuous weighted profile.
* `PaperLib.Calculus.BieleckiC1.toFun`: Canonical global tangent-line `C^1` extension to `ℝ → E`.

## Main results

* `PaperLib.Calculus.BieleckiC1.hasDerivWithinAt_val`, `PaperLib.Calculus.BieleckiC1.integral_eq`:
  Within-interval derivative and fundamental theorem of calculus compatibility on `[0, T]`.
* `PaperLib.Calculus.BieleckiC1.instNormedAddCommGroup`,
  `PaperLib.Calculus.BieleckiC1.instNormedSpace`, `PaperLib.Calculus.BieleckiC1.completeSpace`:
  Normed vector space structure and Banach completeness for `CompleteSpace E` and `0 ≤ γ`.
* `PaperLib.Calculus.BieleckiC1.weighted_eval_le_norm`,
  `PaperLib.Calculus.BieleckiC1.norm_val_add_norm_derivVal_le`,
  `PaperLib.Calculus.BieleckiC1.norm_val_sub_add_norm_derivVal_sub_le`,
  `PaperLib.Calculus.BieleckiC1.norm_le_iff`, `PaperLib.Calculus.BieleckiC1.val_norm_le`,
  `PaperLib.Calculus.BieleckiC1.derivVal_norm_le`,
  `PaperLib.Calculus.BieleckiC1.norm_le_val_add_derivVal`: Pointwise and uniform norm bounds.
* `PaperLib.Calculus.BieleckiC1.toFun_eq_val`, `PaperLib.Calculus.BieleckiC1.hasDerivAt_toFun`,
  `PaperLib.Calculus.BieleckiC1.contDiff_toFun`, `PaperLib.Calculus.BieleckiC1.derivWithin_toFun`:
  Global `C^1` regularity and agreement of `toFun` with `(u.val, u.derivVal)` on `[0, T]`.
* `PaperLib.Calculus.BieleckiC1.unitLinear`, `PaperLib.Calculus.BieleckiC1.norm_unitLinear`,
  `PaperLib.Calculus.BieleckiC1.unitLinear_norm_lt_unweighted`,
  `PaperLib.Calculus.BieleckiC1.not_exists_abs_sub_half`: Non-vacuity and sharpness witnesses on
  `[0, 1]`.

## References

* A. Bielecki, *Une remarque sur la méthode de Banach-Caccioppoli-Tikhonov dans la théorie des
  équations différentielles ordinaires* (1956), Bulletin de l'Académie Polonaise des Sciences,
  Classe III 4, 261--264.
* [W. Rudin, *Real and Complex Analysis*][rudin1987] (1987), McGraw-Hill Book Company, Ch. 7, ISBN
  0-07-100276-6.
* [W. Rudin, *Functional Analysis*][rudin1991] (1991), New York, NY: McGraw-Hill, Ch. 1, ISBN
  0-07-054236-8, Zbl 0867.46001.
* [T. Hytönen, J. van Neerven, M. Veraar, and L. Weis, *Analysis in Banach
  spaces*][Hytonen_VanNeerven_Veraar_Wies_2016] (2016), A Series of Modern Surveys in Mathematics,
  Ch. 1, doi:10.1007/978-3-319-48520-1, ISBN 978-3-319-48520-1.

## Tags

Bielecki norm, exponentially weighted norm, continuously differentiable functions, Banach space
-/

public section

open Filter MeasureTheory Set Topology
open scoped NNReal

namespace PaperLib.Calculus

/-! ### Submodule of Continuously Differentiable Pairs -/

/-- The `ℝ`-linear subspace of `C(Icc 0 T, E) × C(Icc 0 T, E)` consisting of pairs
`(val, derivVal)` such that `s ↦ val (projIcc 0 T hT s)` has within-interval derivative
`derivVal t` on `Icc 0 T` at every `t ∈ Icc 0 T`. -/
noncomputable def c1PairSubmodule (T : ℝ) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Submodule ℝ (C(Icc (0 : ℝ) T, E) × C(Icc (0 : ℝ) T, E)) where
  carrier := {p | ∀ (hT : 0 ≤ T) (t : Icc (0 : ℝ) T),
    HasDerivWithinAt (fun s : ℝ ↦ p.1 (projIcc (0 : ℝ) T hT s)) (p.2 t) (Icc (0 : ℝ) T) t.1}
  zero_mem' _ t := by
    simpa using hasDerivWithinAt_const t.1 (Icc (0 : ℝ) T) (0 : E)
  add_mem' {p q} hp hq hT t := by
    simpa only [Prod.fst_add, Prod.snd_add, ContinuousMap.add_apply, Pi.add_def] using
      (hp hT t).add (hq hT t)
  smul_mem' c {p} hp hT t := by
    simpa only [Prod.smul_fst, Prod.smul_snd, ContinuousMap.smul_apply, Pi.smul_def] using
      (hp hT t).const_smul c

/-- Membership characterization for `PaperLib.Calculus.c1PairSubmodule`. -/
theorem mem_c1PairSubmodule_iff {T : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : C(Icc (0 : ℝ) T, E) × C(Icc (0 : ℝ) T, E)} :
    p ∈ c1PairSubmodule T E ↔
      ∀ (hT : 0 ≤ T) (t : Icc (0 : ℝ) T),
        HasDerivWithinAt (fun s : ℝ ↦ p.1 (projIcc (0 : ℝ) T hT s)) (p.2 t) (Icc (0 : ℝ) T) t.1 :=
  Iff.rfl

/-! ### Weighted Bielecki Space `BieleckiC1` -/

/-- Elements of `C^1([0, T], E)` represented as pairs `(val, derivVal)` in
`c1PairSubmodule T E`, endowed with the exponentially weighted Bielecki norm
`‖u‖ = sup_{t ∈ [0, T]} (‖u.val t‖ + ‖u.derivVal t‖) / exp(γ t)`. -/
@[ext]
structure BieleckiC1 (T γ : ℝ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- Underlying `C^1`-compatible continuous pair `(val, derivVal)` on `Icc 0 T`. -/
  pair : c1PairSubmodule T E

namespace BieleckiC1

section Basic

variable {T γ : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Function values on `[0, T]`. -/
@[expose]
def val (u : BieleckiC1 T γ E) : C(Icc (0 : ℝ) T, E) :=
  u.pair.1.1

/-- First derivative values on `[0, T]`. -/
@[expose]
def derivVal (u : BieleckiC1 T γ E) : C(Icc (0 : ℝ) T, E) :=
  u.pair.1.2

/-- Within-interval differentiability relation between `u.val` and `u.derivVal` on `[0, T]`. -/
theorem hasDerivWithinAt_val (u : BieleckiC1 T γ E) (hT : 0 ≤ T) (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (fun s : ℝ ↦ u.val (projIcc (0 : ℝ) T hT s)) (u.derivVal t)
      (Icc (0 : ℝ) T) t.1 :=
  u.pair.2 hT t

/-- Fundamental theorem of calculus relation between `u.val` and `u.derivVal` when `E` is
complete. -/
theorem integral_eq [CompleteSpace E] (u : BieleckiC1 T γ E) (hT : 0 ≤ T) (t : Icc (0 : ℝ) T) :
    u.val t = u.val ⟨0, left_mem_Icc.mpr hT⟩ +
      ∫ s in (0 : ℝ)..t.1, u.derivVal (projIcc (0 : ℝ) T hT s) := by
  let f : ℝ → E := fun s ↦ u.val (projIcc (0 : ℝ) T hT s)
  have hcont : ContinuousOn f (Icc 0 t.1) :=
    (u.val.continuous.comp continuous_projIcc).continuousOn
  have hderiv : ∀ x ∈ Ioo 0 t.1, HasDerivAt f (u.derivVal (projIcc (0 : ℝ) T hT x)) x := by
    intro x hx
    have hxIoo : x ∈ Ioo (0 : ℝ) T := ⟨hx.1, hx.2.trans_le t.2.2⟩
    have hxIcc : x ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self hxIoo
    have hd := u.hasDerivWithinAt_val hT ⟨x, hxIcc⟩
    rw [projIcc_of_mem hT hxIcc]
    exact hd.hasDerivAt (Icc_mem_nhds hxIoo.1 hxIoo.2)
  have hint : IntervalIntegrable (fun s ↦ u.derivVal (projIcc (0 : ℝ) T hT s)) volume 0 t.1 :=
    (u.derivVal.continuous.comp continuous_projIcc).intervalIntegrable 0 t.1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le t.2.1 hcont hderiv hint
  have hft : f t.1 = u.val t := by simp [f, projIcc_of_mem hT t.2]
  have hf0 : f 0 = u.val ⟨0, left_mem_Icc.mpr hT⟩ := by
    simp [f]
  rw [hft, hf0] at hftc
  rw [hftc, add_sub_cancel]

/-- Constructor for `BieleckiC1 T γ E` from `val`, `derivVal`, and integral compatibility when `E`
is complete. -/
@[expose]
def mkOfPair [CompleteSpace E] (val derivVal : C(Icc (0 : ℝ) T, E))
    (h : ∀ (hT : 0 ≤ T) (t : Icc (0 : ℝ) T),
      val t = val ⟨0, left_mem_Icc.mpr hT⟩ +
        ∫ s in (0 : ℝ)..t.1, derivVal (projIcc (0 : ℝ) T hT s)) :
    BieleckiC1 T γ E :=
  ⟨⟨(val, derivVal), mem_c1PairSubmodule_iff.mpr fun hT t ↦ by
    have hcont : Continuous (fun s : ℝ ↦ derivVal (projIcc (0 : ℝ) T hT s)) :=
      derivVal.continuous.comp continuous_projIcc
    have hprim : HasDerivAt
        (fun s : ℝ ↦ val ⟨0, left_mem_Icc.mpr hT⟩ +
          ∫ σ in (0 : ℝ)..s, derivVal (projIcc (0 : ℝ) T hT σ))
        (derivVal (projIcc (0 : ℝ) T hT t.1)) t.1 :=
      (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t.1)
        (hcont.stronglyMeasurableAtFilter volume (nhds t.1)) hcont.continuousAt).const_add _
    rw [projIcc_of_mem hT t.2] at hprim
    refine hprim.hasDerivWithinAt.congr (fun s hs ↦ ?_) ?_
    · rw [projIcc_of_mem hT hs]
      exact h hT ⟨s, hs⟩
    · rw [projIcc_of_mem hT t.2]
      exact h hT t⟩⟩

/-- Value projection of `mkOfPair`. -/
@[simp]
theorem mkOfPair_val [CompleteSpace E] (val derivVal : C(Icc (0 : ℝ) T, E)) (h) :
    (mkOfPair (γ := γ) val derivVal h).val = val :=
  rfl

/-- Derivative projection of `mkOfPair`. -/
@[simp]
theorem mkOfPair_derivVal [CompleteSpace E] (val derivVal : C(Icc (0 : ℝ) T, E)) (h) :
    (mkOfPair (γ := γ) val derivVal h).derivVal = derivVal :=
  rfl

/-- Construct an element of `BieleckiC1 T γ E` from a `ContDiffOn ℝ 1` map on `Icc 0 T`. -/
noncomputable def ofContDiffOn (hT : 0 < T) {f : ℝ → E}
    (hf : ContDiffOn ℝ 1 f (Icc 0 T)) : BieleckiC1 T γ E :=
  ⟨⟨(⟨fun t ↦ f t, hf.continuousOn.domRestrict⟩,
      ⟨fun t ↦ derivWithin f (Icc 0 T) t,
        (hf.continuousOn_derivWithin (uniqueDiffOn_Icc hT) le_rfl).domRestrict⟩),
    mem_c1PairSubmodule_iff.mpr fun hT0 t ↦ by
      have hd : HasDerivWithinAt f (derivWithin f (Icc 0 T) t.1) (Icc 0 T) t.1 :=
        (hf.differentiableOn one_ne_zero t.1 t.2).hasDerivWithinAt
      exact hd.congr
        (fun s hs ↦ by rw [projIcc_of_mem hT0 hs]; rfl)
        (by rw [projIcc_of_mem hT0 t.2]; rfl)⟩⟩

/-- Pointwise evaluation of `(ofContDiffOn hT hf).val`. -/
@[simp]
theorem ofContDiffOn_val (hT : 0 < T) {f : ℝ → E}
    (hf : ContDiffOn ℝ 1 f (Icc 0 T)) (t : Icc (0 : ℝ) T) :
    (ofContDiffOn (γ := γ) hT hf).val t = f t := by
  rw [ofContDiffOn]
  rfl

/-- Pointwise evaluation of `(ofContDiffOn hT hf).derivVal`. -/
@[simp]
theorem ofContDiffOn_derivVal (hT : 0 < T) {f : ℝ → E}
    (hf : ContDiffOn ℝ 1 f (Icc 0 T)) (t : Icc (0 : ℝ) T) :
    (ofContDiffOn (γ := γ) hT hf).derivVal t = derivWithin f (Icc 0 T) t := by
  rw [ofContDiffOn]
  rfl

/-- Continuous weighted profile `t ↦ (‖u.val t‖ + ‖u.derivVal t‖) / exp(γ t)` on `Icc 0 T`. -/
@[expose]
noncomputable def weightProfile (u : BieleckiC1 T γ E) : C(Icc (0 : ℝ) T, ℝ) where
  toFun t := (‖u.val t‖ + ‖u.derivVal t‖) / Real.exp (γ * t.1)
  continuous_toFun :=
    (u.val.continuous.norm.add u.derivVal.continuous.norm).div
      (Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val))
      (fun _ ↦ Real.exp_ne_zero _)

/-- Pointwise evaluation of `BieleckiC1.weightProfile`. -/
@[simp]
theorem weightProfile_apply (u : BieleckiC1 T γ E) (t : Icc (0 : ℝ) T) :
    u.weightProfile t = (‖u.val t‖ + ‖u.derivVal t‖) / Real.exp (γ * t.1) :=
  rfl

end Basic

/-! ### Vector Space and Normed Space Structure -/

section Algebra

variable {T γ : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Zero element of `BieleckiC1 T γ E`. -/
@[expose]
noncomputable def zero : BieleckiC1 T γ E :=
  ⟨0⟩

/-- Pointwise addition on `BieleckiC1 T γ E`. -/
@[expose]
noncomputable def add (u v : BieleckiC1 T γ E) : BieleckiC1 T γ E :=
  ⟨u.pair + v.pair⟩

/-- Pointwise negation on `BieleckiC1 T γ E`. -/
@[expose]
noncomputable def neg (u : BieleckiC1 T γ E) : BieleckiC1 T γ E :=
  ⟨-u.pair⟩

/-- Pointwise subtraction on `BieleckiC1 T γ E`. -/
@[expose]
noncomputable def sub (u v : BieleckiC1 T γ E) : BieleckiC1 T γ E :=
  ⟨u.pair - v.pair⟩

/-- Real scalar multiplication on `BieleckiC1 T γ E`. -/
@[expose]
noncomputable def smul (c : ℝ) (u : BieleckiC1 T γ E) : BieleckiC1 T γ E :=
  ⟨c • u.pair⟩

/-- `Zero` instance on `BieleckiC1 T γ E`. -/
noncomputable instance instZero : Zero (BieleckiC1 T γ E) where
  zero := zero

/-- `Inhabited` instance on `BieleckiC1 T γ E`. -/
noncomputable instance instInhabited : Inhabited (BieleckiC1 T γ E) :=
  ⟨0⟩

/-- `Add` instance on `BieleckiC1 T γ E`. -/
noncomputable instance instAdd : Add (BieleckiC1 T γ E) where
  add := add

/-- `Neg` instance on `BieleckiC1 T γ E`. -/
noncomputable instance instNeg : Neg (BieleckiC1 T γ E) where
  neg := neg

/-- `Sub` instance on `BieleckiC1 T γ E`. -/
noncomputable instance instSub : Sub (BieleckiC1 T γ E) where
  sub := sub

/-- `SMul ℝ` instance on `BieleckiC1 T γ E`. -/
noncomputable instance instSMul : SMul ℝ (BieleckiC1 T γ E) where
  smul := smul

/-- `AddCommGroup` instance on `BieleckiC1 T γ E`. -/
noncomputable instance instAddCommGroup : AddCommGroup (BieleckiC1 T γ E) where
  nsmul := nsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul := zsmulRec
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  add_assoc a b c := congrArg BieleckiC1.mk (add_assoc a.pair b.pair c.pair)
  zero_add a := congrArg BieleckiC1.mk (zero_add a.pair)
  add_zero a := congrArg BieleckiC1.mk (add_zero a.pair)
  neg_add_cancel a := congrArg BieleckiC1.mk (neg_add_cancel a.pair)
  add_comm a b := congrArg BieleckiC1.mk (add_comm a.pair b.pair)
  sub_eq_add_neg a b := congrArg BieleckiC1.mk (sub_eq_add_neg a.pair b.pair)

/-- `Module ℝ` instance on `BieleckiC1 T γ E`. -/
noncomputable instance instModule : Module ℝ (BieleckiC1 T γ E) where
  one_smul a := congrArg BieleckiC1.mk (one_smul ℝ a.pair)
  mul_smul c d a := congrArg BieleckiC1.mk (mul_smul c d a.pair)
  smul_zero c := congrArg BieleckiC1.mk (smul_zero c)
  smul_add c a b := congrArg BieleckiC1.mk (smul_add c a.pair b.pair)
  add_smul c d a := congrArg BieleckiC1.mk (add_smul c d a.pair)
  zero_smul a := congrArg BieleckiC1.mk (zero_smul ℝ a.pair)

/-- Value projection of `0`. -/
@[simp]
theorem zero_val : (0 : BieleckiC1 T γ E).val = 0 :=
  rfl

/-- Derivative projection of `0`. -/
@[simp]
theorem zero_derivVal : (0 : BieleckiC1 T γ E).derivVal = 0 :=
  rfl

/-- Value projection of `u + v`. -/
@[simp]
theorem add_val (u v : BieleckiC1 T γ E) : (u + v).val = u.val + v.val :=
  rfl

/-- Derivative projection of `u + v`. -/
@[simp]
theorem add_derivVal (u v : BieleckiC1 T γ E) : (u + v).derivVal = u.derivVal + v.derivVal :=
  rfl

/-- Value projection of `-u`. -/
@[simp]
theorem neg_val (u : BieleckiC1 T γ E) : (-u).val = -u.val :=
  rfl

/-- Derivative projection of `-u`. -/
@[simp]
theorem neg_derivVal (u : BieleckiC1 T γ E) : (-u).derivVal = -u.derivVal :=
  rfl

/-- Value projection of `u - v`. -/
@[simp]
theorem sub_val (u v : BieleckiC1 T γ E) : (u - v).val = u.val - v.val :=
  rfl

/-- Derivative projection of `u - v`. -/
@[simp]
theorem sub_derivVal (u v : BieleckiC1 T γ E) : (u - v).derivVal = u.derivVal - v.derivVal :=
  rfl

/-- Value projection of `c • u`. -/
@[simp]
theorem smul_val (c : ℝ) (u : BieleckiC1 T γ E) : (c • u).val = c • u.val :=
  rfl

/-- Derivative projection of `c • u`. -/
@[simp]
theorem smul_derivVal (c : ℝ) (u : BieleckiC1 T γ E) : (c • u).derivVal = c • u.derivVal :=
  rfl

/-- Weighted Bielecki norm `‖u‖ = ‖u.weightProfile‖` on `BieleckiC1 T γ E`. -/
noncomputable instance instNorm : Norm (BieleckiC1 T γ E) where
  norm u := ‖u.weightProfile‖

/-- Definitional unfolding of the norm on `BieleckiC1 T γ E`. -/
theorem norm_def (u : BieleckiC1 T γ E) : ‖u‖ = ‖u.weightProfile‖ :=
  rfl

/-- Normed space core data for `BieleckiC1 T γ E`. -/
theorem normedSpaceCore :
    NormedSpace.Core ℝ (BieleckiC1 T γ E) where
  norm_nonneg u := norm_nonneg u.weightProfile
  norm_eq_zero_iff u := by
    rw [norm_def, norm_eq_zero]
    constructor
    · intro h
      ext t
      · have ht := congrFun (congrArg DFunLike.coe h) t
        simp only [weightProfile_apply, ContinuousMap.zero_apply, div_eq_zero_iff,
          Real.exp_ne_zero, or_false] at ht
        have hv : ‖u.val t‖ ≤ 0 := by linarith [norm_nonneg (u.derivVal t)]
        exact norm_eq_zero.mp (le_antisymm hv (norm_nonneg _))
      · have ht := congrFun (congrArg DFunLike.coe h) t
        simp only [weightProfile_apply, ContinuousMap.zero_apply, div_eq_zero_iff,
          Real.exp_ne_zero, or_false] at ht
        have hd : ‖u.derivVal t‖ ≤ 0 := by linarith [norm_nonneg (u.val t)]
        exact norm_eq_zero.mp (le_antisymm hd (norm_nonneg _))
    · rintro rfl
      ext t
      simp
  norm_smul c u := by
    have hprof : weightProfile (c • u) = |c| • weightProfile u := by
      ext t
      simp only [weightProfile_apply, smul_val, smul_derivVal, ContinuousMap.smul_apply, norm_smul,
        Real.norm_eq_abs, smul_eq_mul]
      ring
    rw [norm_def, norm_def, hprof, norm_smul, Real.norm_eq_abs, abs_abs, Real.norm_eq_abs]
  norm_triangle u v := by
    rw [norm_def, norm_def, norm_def,
      ContinuousMap.norm_le _ (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    intro t
    have hpt : (u + v).weightProfile t ≤ u.weightProfile t + v.weightProfile t := by
      simp only [weightProfile_apply, add_val, add_derivVal, ContinuousMap.add_apply]
      have h1 : ‖u.val t + v.val t‖ ≤ ‖u.val t‖ + ‖v.val t‖ := norm_add_le _ _
      have h2 : ‖u.derivVal t + v.derivVal t‖ ≤ ‖u.derivVal t‖ + ‖v.derivVal t‖ :=
        norm_add_le _ _
      have hexp : 0 < Real.exp (γ * t.1) := Real.exp_pos _
      rw [← add_div, div_le_div_iff_of_pos_right hexp]
      linarith
    have hle1 : u.weightProfile t ≤ ‖u.weightProfile‖ :=
      le_trans (le_abs_self _) (ContinuousMap.norm_coe_le_norm u.weightProfile t)
    have hle2 : v.weightProfile t ≤ ‖v.weightProfile‖ :=
      le_trans (le_abs_self _) (ContinuousMap.norm_coe_le_norm v.weightProfile t)
    have hnonneg : 0 ≤ (u + v).weightProfile t :=
      div_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (Real.exp_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    exact le_trans hpt (add_le_add hle1 hle2)

/-- `NormedAddCommGroup` instance on `BieleckiC1 T γ E`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (BieleckiC1 T γ E) :=
  NormedAddCommGroup.ofCore (normedSpaceCore (T := T) (γ := γ) (E := E))

/-- `NormedSpace ℝ` instance on `BieleckiC1 T γ E`. -/
noncomputable instance instNormedSpace : NormedSpace ℝ (BieleckiC1 T γ E) :=
  NormedSpace.ofCore (normedSpaceCore (T := T) (γ := γ) (E := E))

end Algebra

/-! ### Pointwise Bounds and Completeness -/

section Bounds

variable {T γ : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pointwise weighted evaluation bound by the Bielecki norm. -/
theorem weighted_eval_le_norm (u : BieleckiC1 T γ E) (t : Icc (0 : ℝ) T) :
    (‖u.val t‖ + ‖u.derivVal t‖) / Real.exp (γ * t.1) ≤ ‖u‖ := by
  have h := ContinuousMap.norm_coe_le_norm u.weightProfile t
  have hnonneg : 0 ≤ u.weightProfile t :=
    div_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (Real.exp_nonneg _)
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg, weightProfile_apply] at h
  exact h

/-- Pointwise exponential growth bound on `‖u.val t‖ + ‖u.derivVal t‖`. -/
theorem norm_val_add_norm_derivVal_le (u : BieleckiC1 T γ E) (t : Icc (0 : ℝ) T) :
    ‖u.val t‖ + ‖u.derivVal t‖ ≤ Real.exp (γ * t.1) * ‖u‖ := by
  have h := u.weighted_eval_le_norm t
  rw [div_le_iff₀ (Real.exp_pos _)] at h
  linarith

/-- Pointwise exponential growth bound on differences
`‖u.val t - v.val t‖ + ‖u.derivVal t - v.derivVal t‖`. -/
theorem norm_val_sub_add_norm_derivVal_sub_le (u v : BieleckiC1 T γ E) (t : Icc (0 : ℝ) T) :
    ‖u.val t - v.val t‖ + ‖u.derivVal t - v.derivVal t‖ ≤ Real.exp (γ * t.1) * ‖u - v‖ :=
  (u - v).norm_val_add_norm_derivVal_le t

/-- Upper bound on the Bielecki norm from a uniform bound on the weighted profile. -/
theorem norm_le_of_forall {C : ℝ} (hC : 0 ≤ C) (u : BieleckiC1 T γ E)
    (h : ∀ t : Icc (0 : ℝ) T, (‖u.val t‖ + ‖u.derivVal t‖) / Real.exp (γ * t.1) ≤ C) :
    ‖u‖ ≤ C := by
  rw [norm_def, ContinuousMap.norm_le _ hC]
  intro t
  have hnonneg : 0 ≤ u.weightProfile t :=
    div_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (Real.exp_nonneg _)
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg, weightProfile_apply]
  exact h t

/-- Characterization of Bielecki norm bounds by pointwise weighted inequalities. -/
theorem norm_le_iff {C : ℝ} (hC : 0 ≤ C) (u : BieleckiC1 T γ E) :
    ‖u‖ ≤ C ↔
      ∀ t : Icc (0 : ℝ) T, (‖u.val t‖ + ‖u.derivVal t‖) / Real.exp (γ * t.1) ≤ C :=
  ⟨fun h t ↦ (u.weighted_eval_le_norm t).trans h, u.norm_le_of_forall hC⟩

/-- Supremum norm of `u.val` controlled by the Bielecki norm when `0 ≤ γ`. -/
theorem val_norm_le (hγ : 0 ≤ γ) (u : BieleckiC1 T γ E) :
    ‖u.val‖ ≤ Real.exp (γ * T) * ‖u‖ := by
  rw [ContinuousMap.norm_le _ (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))]
  intro t
  have h1 : ‖u.val t‖ ≤ Real.exp (γ * t.1) * ‖u‖ := by
    linarith [u.norm_val_add_norm_derivVal_le t, norm_nonneg (u.derivVal t)]
  have hexp : Real.exp (γ * t.1) ≤ Real.exp (γ * T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left t.2.2 hγ)
  exact le_trans h1 (mul_le_mul_of_nonneg_right hexp (norm_nonneg _))

/-- Supremum norm of `u.derivVal` controlled by the Bielecki norm when `0 ≤ γ`. -/
theorem derivVal_norm_le (hγ : 0 ≤ γ) (u : BieleckiC1 T γ E) :
    ‖u.derivVal‖ ≤ Real.exp (γ * T) * ‖u‖ := by
  rw [ContinuousMap.norm_le _ (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))]
  intro t
  have h1 : ‖u.derivVal t‖ ≤ Real.exp (γ * t.1) * ‖u‖ := by
    linarith [u.norm_val_add_norm_derivVal_le t, norm_nonneg (u.val t)]
  have hexp : Real.exp (γ * t.1) ≤ Real.exp (γ * T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left t.2.2 hγ)
  exact le_trans h1 (mul_le_mul_of_nonneg_right hexp (norm_nonneg _))

/-- Domination of the Bielecki norm by `‖u.val‖ + ‖u.derivVal‖` when `0 ≤ γ`. -/
theorem norm_le_val_add_derivVal (hγ : 0 ≤ γ) (u : BieleckiC1 T γ E) :
    ‖u‖ ≤ ‖u.val‖ + ‖u.derivVal‖ := by
  refine u.norm_le_of_forall (add_nonneg (norm_nonneg _) (norm_nonneg _)) fun t ↦ ?_
  have hexp : 1 ≤ Real.exp (γ * t.1) :=
    Real.one_le_exp (mul_nonneg hγ t.2.1)
  have hnum : ‖u.val t‖ + ‖u.derivVal t‖ ≤ ‖u.val‖ + ‖u.derivVal‖ :=
    add_le_add (ContinuousMap.norm_coe_le_norm u.val t)
      (ContinuousMap.norm_coe_le_norm u.derivVal t)
  calc
    (‖u.val t‖ + ‖u.derivVal t‖) / Real.exp (γ * t.1)
        ≤ (‖u.val t‖ + ‖u.derivVal t‖) / 1 :=
          div_le_div_of_nonneg_left (add_nonneg (norm_nonneg _) (norm_nonneg _)) zero_lt_one hexp
    _ = ‖u.val t‖ + ‖u.derivVal t‖ := div_one _
    _ ≤ ‖u.val‖ + ‖u.derivVal‖ := hnum

private lemma cauchySeq_map_of_norm_le {α : Type*} [NormedAddCommGroup α]
    {u : ℕ → BieleckiC1 T γ E} (hu : CauchySeq u) (f : BieleckiC1 T γ E → α)
    (hsub : ∀ x y : BieleckiC1 T γ E, f x - f y = f (x - y))
    (C : ℝ) (hC : 0 < C) (hbound : ∀ w : BieleckiC1 T γ E, ‖f w‖ ≤ C * ‖w‖) :
    CauchySeq (fun n ↦ f (u n)) := by
  rw [Metric.cauchySeq_iff] at hu ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hu (ε / C) (div_pos hε hC)
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  rw [dist_eq_norm, hsub]
  have hmn : ‖u m - u n‖ < ε / C := by
    simpa [dist_eq_norm] using hN m hm n hn
  calc
    ‖f (u m - u n)‖ ≤ C * ‖u m - u n‖ := hbound (u m - u n)
    _ < C * (ε / C) := mul_lt_mul_of_pos_left hmn hC
    _ = ε := mul_div_cancel₀ _ hC.ne'

private lemma tendsto_integral_projIcc {d : ℕ → C(Icc (0 : ℝ) T, E)}
    {dLim : C(Icc (0 : ℝ) T, E)} (hdLim : Tendsto d atTop (nhds dLim))
    (hT0 : 0 ≤ T) (t : Icc (0 : ℝ) T) :
    Tendsto (fun n ↦ ∫ s in (0 : ℝ)..t.1, d n (projIcc (0 : ℝ) T hT0 s)) atTop
      (nhds (∫ s in (0 : ℝ)..t.1, dLim (projIcc (0 : ℝ) T hT0 s))) := by
  rw [Metric.tendsto_atTop] at hdLim ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hdLim (ε / (t.1 + 1)) (div_pos hε (by linarith [t.2.1]))
  refine ⟨N, fun n hn ↦ ?_⟩
  have hsub :
      (∫ s in (0 : ℝ)..t.1, d n (projIcc (0 : ℝ) T hT0 s)) -
        (∫ s in (0 : ℝ)..t.1, dLim (projIcc (0 : ℝ) T hT0 s)) =
      ∫ s in (0 : ℝ)..t.1,
        (d n (projIcc (0 : ℝ) T hT0 s) - dLim (projIcc (0 : ℝ) T hT0 s)) :=
    (intervalIntegral.integral_sub
      (((d n).continuous.comp continuous_projIcc).intervalIntegrable 0 t.1)
      ((dLim.continuous.comp continuous_projIcc).intervalIntegrable 0 t.1)).symm
  rw [dist_eq_norm, hsub]
  have hbound : ‖∫ s in (0 : ℝ)..t.1,
      (d n (projIcc (0 : ℝ) T hT0 s) - dLim (projIcc (0 : ℝ) T hT0 s))‖ ≤
      ‖d n - dLim‖ * |t.1 - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s _ ↦ ?_
    exact ContinuousMap.norm_coe_le_norm (d n - dLim) (projIcc (0 : ℝ) T hT0 s)
  rw [sub_zero, abs_of_nonneg t.2.1] at hbound
  have hdlt : ‖d n - dLim‖ < ε / (t.1 + 1) := by
    simpa [dist_eq_norm] using hN n hn
  calc
    ‖∫ s in (0 : ℝ)..t.1, (d n (projIcc (0 : ℝ) T hT0 s) - dLim (projIcc (0 : ℝ) T hT0 s))‖
        ≤ ‖d n - dLim‖ * t.1 := hbound
    _ ≤ (ε / (t.1 + 1)) * t.1 := mul_le_mul_of_nonneg_right hdlt.le t.2.1
    _ < (ε / (t.1 + 1)) * (t.1 + 1) :=
        mul_lt_mul_of_pos_left (by linarith) (div_pos hε (by linarith [t.2.1]))
    _ = ε := div_mul_cancel₀ _ (by linarith [t.2.1])

/-- Completeness of `BieleckiC1 T γ E` when `E` is complete and `0 ≤ γ`. -/
theorem completeSpace [CompleteSpace E] (hγ : 0 ≤ γ) :
    CompleteSpace (BieleckiC1 T γ E) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  -- Step 1: Extract uniform limits of values and derivatives in `C(Icc 0 T, E)`.
  have hCauchyVal : CauchySeq (fun n ↦ (u n).val) :=
    cauchySeq_map_of_norm_le hu val (fun _ _ ↦ rfl) (Real.exp (γ * T)) (Real.exp_pos _)
      (val_norm_le hγ)
  have hCauchyDeriv : CauchySeq (fun n ↦ (u n).derivVal) :=
    cauchySeq_map_of_norm_le hu derivVal (fun _ _ ↦ rfl) (Real.exp (γ * T)) (Real.exp_pos _)
      (derivVal_norm_le hγ)
  obtain ⟨vLim, hvLim⟩ := cauchySeq_tendsto_of_complete hCauchyVal
  obtain ⟨dLim, hdLim⟩ := cauchySeq_tendsto_of_complete hCauchyDeriv
  -- Step 2: Pass to the limit in the fundamental theorem of calculus relation.
  have hintLim : ∀ (hT0 : 0 ≤ T) (t : Icc (0 : ℝ) T),
      vLim t = vLim ⟨0, left_mem_Icc.mpr hT0⟩ +
        ∫ s in (0 : ℝ)..t.1, dLim (projIcc (0 : ℝ) T hT0 s) := by
    intro hT0 t
    have hLHS : Tendsto (fun n ↦ (u n).val t) atTop (nhds (vLim t)) :=
      (continuous_eval_const t).continuousAt.tendsto.comp hvLim
    have h0 : Tendsto (fun n ↦ (u n).val ⟨0, left_mem_Icc.mpr hT0⟩) atTop
        (nhds (vLim ⟨0, left_mem_Icc.mpr hT0⟩)) :=
      (continuous_eval_const (⟨0, left_mem_Icc.mpr hT0⟩ : Icc (0 : ℝ) T)).continuousAt.tendsto.comp
        hvLim
    have hRHS := h0.add (tendsto_integral_projIcc hdLim hT0 t)
    have heq : (fun n ↦ (u n).val t) =
        (fun n ↦ (u n).val ⟨0, left_mem_Icc.mpr hT0⟩ +
          ∫ s in (0 : ℝ)..t.1, (u n).derivVal (projIcc (0 : ℝ) T hT0 s)) := by
      ext n
      exact (u n).integral_eq hT0 t
    rw [heq] at hLHS
    exact tendsto_nhds_unique hLHS hRHS
  -- Step 3: Build the limiting `BieleckiC1` element and verify Bielecki-norm convergence.
  let uLim : BieleckiC1 T γ E := mkOfPair vLim dLim hintLim
  refine ⟨uLim, ?_⟩
  rw [Metric.tendsto_atTop] at hvLim hdLim ⊢
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hvLim (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := hdLim (ε / 2) (half_pos hε)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  rw [dist_eq_norm]
  have h1 : ‖(u n).val - vLim‖ < ε / 2 := by
    simpa [dist_eq_norm] using hN₁ n (le_of_max_le_left hn)
  have h2 : ‖(u n).derivVal - dLim‖ < ε / 2 := by
    simpa [dist_eq_norm] using hN₂ n (le_of_max_le_right hn)
  calc
    ‖u n - uLim‖ ≤ ‖(u n - uLim).val‖ + ‖(u n - uLim).derivVal‖ :=
      (u n - uLim).norm_le_val_add_derivVal hγ
    _ = ‖(u n).val - vLim‖ + ‖(u n).derivVal - dLim‖ := rfl
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

end Bounds

/-! ### Global `C^1` Extension to `ℝ` -/

section Extension

variable {T γ : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Canonical global tangent-line `C^1` extension of `u : BieleckiC1 T γ E` to `ℝ → E`. -/
@[expose]
noncomputable def toFun (hT : 0 ≤ T) (u : BieleckiC1 T γ E) (t : ℝ) : E :=
  u.val (projIcc (0 : ℝ) T hT t) +
    (t - (projIcc (0 : ℝ) T hT t).1) • u.derivVal (projIcc (0 : ℝ) T hT t)

/-- Unfolding identity for `BieleckiC1.toFun`. -/
theorem toFun_def (hT : 0 ≤ T) (u : BieleckiC1 T γ E) (t : ℝ) :
    u.toFun hT t =
      u.val (projIcc (0 : ℝ) T hT t) +
        (t - (projIcc (0 : ℝ) T hT t).1) • u.derivVal (projIcc (0 : ℝ) T hT t) :=
  rfl

/-- Agreement of the global extension `u.toFun` with `u.val` on `[0, T]`. -/
theorem toFun_eq_val (hT : 0 ≤ T) (u : BieleckiC1 T γ E) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    u.toFun hT t = u.val ⟨t, ht⟩ := by
  simp [toFun_def, projIcc_of_mem hT ht]

private lemma hasDerivAt_tangentLine (a b : E) (c x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ a + (s - c) • b) b x := by
  simpa using (((hasDerivAt_id x).sub_const c).smul_const b).const_add a

/-- Global differentiability of `u.toFun` with derivative `u.derivVal (projIcc 0 T hT t)`. -/
theorem hasDerivAt_toFun (hT : 0 ≤ T) (u : BieleckiC1 T γ E) (t : ℝ) :
    HasDerivAt (u.toFun hT) (u.derivVal (projIcc (0 : ℝ) T hT t)) t := by
  have hleft : ∀ x ≤ (0 : ℝ),
      HasDerivWithinAt (u.toFun hT) (u.derivVal ⟨0, left_mem_Icc.mpr hT⟩) (Iic 0) x := by
    intro x hx
    refine (hasDerivAt_tangentLine (u.val ⟨0, left_mem_Icc.mpr hT⟩)
        (u.derivVal ⟨0, left_mem_Icc.mpr hT⟩) 0 x).hasDerivWithinAt.congr
      (fun s hs ↦ ?_) ?_
    · simp [toFun_def, projIcc_of_le_left hT hs]
    · simp [toFun_def, projIcc_of_le_left hT hx]
  have hright : ∀ x ≥ T,
      HasDerivWithinAt (u.toFun hT) (u.derivVal ⟨T, right_mem_Icc.mpr hT⟩) (Ici T) x := by
    intro x hx
    refine (hasDerivAt_tangentLine (u.val ⟨T, right_mem_Icc.mpr hT⟩)
        (u.derivVal ⟨T, right_mem_Icc.mpr hT⟩) T x).hasDerivWithinAt.congr
      (fun s hs ↦ ?_) ?_
    · simp [toFun_def, projIcc_of_right_le hT hs]
    · simp [toFun_def, projIcc_of_right_le hT hx]
  have hmid : ∀ x (hx : x ∈ Icc (0 : ℝ) T),
      HasDerivWithinAt (u.toFun hT) (u.derivVal ⟨x, hx⟩) (Icc 0 T) x := by
    intro x hx
    exact (u.hasDerivWithinAt_val hT ⟨x, hx⟩).congr
      (fun s hs ↦ by simp [toFun_def, projIcc_of_mem hT hs])
      (by simp [toFun_def, projIcc_of_mem hT hx])
  rcases eq_or_lt_of_le hT with rfl | hTpos
  -- Case 1: Degenerate interval `[0, 0]`, where `toFun` is a single affine tangent line.
  · have hproj : projIcc (0 : ℝ) 0 le_rfl t = ⟨0, left_mem_Icc.mpr le_rfl⟩ := by
      ext
      simp [projIcc]
    rw [hproj]
    have heq : u.toFun le_rfl = fun s : ℝ ↦
        u.val ⟨0, left_mem_Icc.mpr le_rfl⟩ + (s - 0) • u.derivVal ⟨0, left_mem_Icc.mpr le_rfl⟩ := by
      ext s
      have hs : projIcc (0 : ℝ) 0 le_rfl s = ⟨0, left_mem_Icc.mpr le_rfl⟩ := by
        ext
        simp [projIcc]
      simp [toFun_def, hs]
    rw [heq]
    exact hasDerivAt_tangentLine _ _ 0 t
  -- Case 2: Nondegenerate interval `[0, T]`, gluing one-sided derivatives at `0` and `T`.
  · rcases lt_trichotomy t 0 with ht0 | rfl | ht0
    · rw [projIcc_of_le_left hT ht0.le]
      exact (hleft t ht0.le).hasDerivAt (Iic_mem_nhds ht0)
    · rw [projIcc_of_mem hT (left_mem_Icc.mpr hT)]
      have hge : HasDerivWithinAt (u.toFun hT) (u.derivVal ⟨0, left_mem_Icc.mpr hT⟩) (Ici 0) 0 :=
        (hmid 0 (left_mem_Icc.mpr hT)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hTpos)
      have hunion := (hleft 0 le_rfl).union hge
      rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
    · rcases lt_trichotomy t T with htT | rfl | htT
      · have htIcc : t ∈ Icc (0 : ℝ) T := ⟨ht0.le, htT.le⟩
        rw [projIcc_of_mem hT htIcc]
        exact (hmid t htIcc).hasDerivAt (Icc_mem_nhds ht0 htT)
      · rw [projIcc_of_mem hT (right_mem_Icc.mpr hT)]
        have hle : HasDerivWithinAt (u.toFun hT) (u.derivVal ⟨t, right_mem_Icc.mpr hT⟩) (Iic t) t :=
          (hmid t (right_mem_Icc.mpr hT)).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE hTpos)
        have hunion := hle.union (hright t le_rfl)
        rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
      · rw [projIcc_of_right_le hT htT.le]
        exact (hright t htT.le).hasDerivAt (Ici_mem_nhds htT)

/-- Global `ContDiff ℝ 1` smoothness of `u.toFun`. -/
@[fun_prop]
theorem contDiff_toFun (hT : 0 ≤ T) (u : BieleckiC1 T γ E) :
    ContDiff ℝ 1 (u.toFun hT) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (u.hasDerivAt_toFun hT t).differentiableAt, ?_⟩
  have hderiv : deriv (u.toFun hT) = fun t ↦ u.derivVal (projIcc (0 : ℝ) T hT t) := by
    ext t
    exact (u.hasDerivAt_toFun hT t).deriv
  rw [hderiv]
  exact u.derivVal.continuous.comp continuous_projIcc

/-- Within-interval derivative of `u.toFun` on `[0, T]` when `0 < T`. -/
theorem derivWithin_toFun (hT : 0 < T) (u : BieleckiC1 T γ E)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    derivWithin (u.toFun hT.le) (Icc (0 : ℝ) T) t = u.derivVal ⟨t, ht⟩ := by
  rw [(u.hasDerivAt_toFun hT.le t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hT t ht),
    projIcc_of_mem hT.le ht]

end Extension

/-! ### Non-Vacuity and Sharpness Witnesses on `[0, 1]` -/

section Witnesses

/-- Concrete element `t ↦ t` in `BieleckiC1 1 1 ℝ`. -/
noncomputable def unitLinear : BieleckiC1 1 1 ℝ :=
  mkOfPair
    ⟨fun t ↦ t.1, continuous_subtype_val⟩
    ⟨fun _ ↦ 1, continuous_const⟩
    fun _hT t ↦ by
      simp only [ContinuousMap.coe_mk, intervalIntegral.integral_const, smul_eq_mul, mul_one,
        sub_zero, zero_add]

@[simp]
private theorem unitLinear_val_apply (t : Icc (0 : ℝ) 1) : unitLinear.val t = t.1 :=
  rfl

@[simp]
private theorem unitLinear_derivVal_apply (t : Icc (0 : ℝ) 1) : unitLinear.derivVal t = 1 :=
  rfl

/-- Exact Bielecki norm `‖unitLinear‖ = 1` in `BieleckiC1 1 1 ℝ`. -/
theorem norm_unitLinear : ‖unitLinear‖ = 1 := by
  refine le_antisymm ?_ ?_
  · refine unitLinear.norm_le_of_forall zero_le_one fun t ↦ ?_
    rw [unitLinear_val_apply, unitLinear_derivVal_apply, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg t.2.1, abs_one, one_mul, div_le_one (Real.exp_pos _)]
    have h1 : t.1 + 1 ≤ Real.exp t.1 := by
      linarith [Real.add_one_le_exp t.1]
    exact h1
  · have h0 := unitLinear.weighted_eval_le_norm ⟨0, left_mem_Icc.mpr zero_le_one⟩
    simpa [unitLinear_val_apply, unitLinear_derivVal_apply] using h0

/-- Strict inequality showing the Bielecki norm is strictly smaller than
`‖u.val‖ + ‖u.derivVal‖`. -/
theorem unitLinear_norm_lt_unweighted :
    ‖unitLinear‖ < ‖unitLinear.val‖ + ‖unitLinear.derivVal‖ := by
  have h1 : (1 : ℝ) ≤ ‖unitLinear.val‖ := by
    have h := ContinuousMap.norm_coe_le_norm unitLinear.val ⟨1, right_mem_Icc.mpr zero_le_one⟩
    simpa [unitLinear_val_apply] using h
  have h2 : (1 : ℝ) ≤ ‖unitLinear.derivVal‖ := by
    have h := ContinuousMap.norm_coe_le_norm unitLinear.derivVal ⟨0, left_mem_Icc.mpr zero_le_one⟩
    simpa [unitLinear_derivVal_apply] using h
  rw [norm_unitLinear]
  linarith

/-- Sharpness witness: the continuous function `t ↦ |t - 1 / 2|` does not lift to
`BieleckiC1 1 1 ℝ`. -/
theorem not_exists_abs_sub_half :
    ¬ ∃ u : BieleckiC1 1 1 ℝ, ∀ t : Icc (0 : ℝ) 1, u.val t = |t.1 - 1 / 2| := by
  rintro ⟨u, hu⟩
  have hx : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hdiff_ext : DifferentiableAt ℝ (u.toFun zero_le_one) (1 / 2) :=
    (u.hasDerivAt_toFun zero_le_one (1 / 2)).differentiableAt
  have heq : u.toFun zero_le_one =ᶠ[𝓝 (1 / 2 : ℝ)] fun s : ℝ ↦ |s - 1 / 2| := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with s hs
    have hsIcc : s ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hs
    rw [u.toFun_eq_val zero_le_one hsIcc, hu ⟨s, hsIcc⟩]
  have hdiff_sub : DifferentiableAt ℝ (fun s : ℝ ↦ |s - 1 / 2|) (1 / 2) :=
    hdiff_ext.congr_of_eventuallyEq heq.symm
  have hdiff_abs : DifferentiableAt ℝ (abs : ℝ → ℝ) 0 := by
    have hadd : DifferentiableAt ℝ (fun s : ℝ ↦ s + 1 / 2) (0 : ℝ) :=
      (differentiableAt_id : DifferentiableAt ℝ id (0 : ℝ)).add_const (1 / 2 : ℝ)
    have hsub' : DifferentiableAt ℝ (fun s : ℝ ↦ |s - 1 / 2|) ((0 : ℝ) + 1 / 2) := by
      simpa using hdiff_sub
    have hcomp : DifferentiableAt ℝ (fun s : ℝ ↦ |(s + 1 / 2) - 1 / 2|) (0 : ℝ) := by
      simpa only [Function.comp_def] using hsub'.comp (0 : ℝ) hadd
    simpa [add_sub_cancel_right] using hcomp
  exact not_differentiableAt_abs_zero hdiff_abs

-- Sanity check for `Inhabited`, `@[fun_prop]` on `contDiff_toFun`, and `toFun_eq_val`.
example :
    (default : BieleckiC1 1 1 ℝ) = 0 ∧
      Continuous (unitLinear.toFun zero_le_one) ∧
        unitLinear.toFun zero_le_one (1 / 2) = 1 / 2 := by
  refine ⟨rfl, by fun_prop, ?_⟩
  rw [unitLinear.toFun_eq_val zero_le_one (by constructor <;> norm_num)]
  rfl

end Witnesses

end BieleckiC1

end PaperLib.Calculus

end

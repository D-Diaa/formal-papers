/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Distribution.SchwartzSpace.Nuclear
public import Mathlib.Data.ZMod.Basic
public import TauCeti.Analysis.Fourier.Torus.Smooth
public import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Operator.Prod
import TauCeti.Algebra.Module.ZLattice.Summable
import TauCeti.Analysis.Calculus.ContDiff.FTaylorSeries
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Schwartz–Bruhat Space on Elementary Abelian Lie Groups

The Schwartz space `ElementarySchwartz a b c F` on a canonical elementary abelian Lie group
`ElementaryAbelian a b c F := EuclideanSpace ℝ (Fin a) × UnitAddTorus (Fin b) × (Fin c → ℤ) × F`,
where `a b c : ℕ` and `F` is a finite abelian group (Bruhat, Bull. Soc. Math. France 89, 1961, §9).
Equipping `ElementarySchwartz a b c F` with `ElementarySchwartz.seminorm k₁ k₂ m` yields a nuclear
Fréchet (hence Schwartz and Montel) space admitting an unconditional basis expansion in products of
multidimensional Hermite functions, torus Fourier monomials, and discrete indicator functions.

## Main declarations

- `SchwartzBruhat.ElementaryAbelian`, `SchwartzBruhat.elemSlice`, `SchwartzBruhat.intVecWeight`
- `SchwartzBruhat.ElementarySchwartz`, `SchwartzBruhat.ElementarySchwartz.seminorm`,
  `SchwartzBruhat.ElementarySchwartz.seminormFamily`,
  `SchwartzBruhat.ElementarySchwartz.withSeminorms`
- `SchwartzBruhat.ElementarySchwartz.instCompleteSpace`,
  `SchwartzBruhat.ElementarySchwartz.isFrechetSpace`
- `SchwartzBruhat.ElementarySchwartz.basisElem`,
  `SchwartzBruhat.ElementarySchwartz.exists_seminorm_basisElem_le`,
  `SchwartzBruhat.ElementarySchwartz.torusModeCLM`,
  `SchwartzBruhat.ElementarySchwartz.coeffCLM`,
  `SchwartzBruhat.ElementarySchwartz.coeffCLM_basisElem`,
  `SchwartzBruhat.ElementarySchwartz.exists_pow_mul_norm_coeffCLM_le`,
  `SchwartzBruhat.ElementarySchwartz.hasSum_basis_expansion`
- `SchwartzBruhat.ElementarySchwartz.isNuclearSpace`,
  `SchwartzBruhat.ElementarySchwartz.isSchwartzSpace`,
  `SchwartzBruhat.ElementarySchwartz.isCompact_of_isClosed_isVonNBounded`
- `SchwartzBruhat.ElementarySchwartz.toSchwartzMapEquiv`,
  `SchwartzBruhat.ElementarySchwartz.basisElem_zero_ne_zero`,
  `SchwartzBruhat.ElementarySchwartz.nontrivial`,
  `SchwartzBruhat.ElementarySchwartz.example_zmod2`

## Source correspondence

Bruhat's theory of Schwartz–Bruhat functions on elementary abelian Lie groups
`ℝᵃ × (ℝ / ℤ)ᵇ × ℤᶜ × F` (F. Bruhat, Bull. Soc. Math. France 89, 1961, §9).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped BigOperators BoundedContinuousFunction ContDiff ENNReal NNReal Real SchwartzMap
  Uniformity

namespace SchwartzBruhat

/-! ### Elementary abelian Lie groups, periodic lifts, and discrete weights -/

/-- Canonical elementary abelian Lie group `ℝᵃ × (ℝ / ℤ)ᵇ × ℤᶜ × F`. -/
abbrev ElementaryAbelian (a b c : ℕ) (F : Type*) : Type _ :=
  EuclideanSpace ℝ (Fin a) × UnitAddTorus (Fin b) × (Fin c → ℤ) × F

/-- Periodic lift of `f : ElementaryAbelian a b c F → ℂ` at `(n, u)` to `ℝᵃ × ℝᵇ`. -/
def elemSlice {a b c : ℕ} {F : Type*} (f : ElementaryAbelian a b c F → ℂ)
    (n : Fin c → ℤ) (u : F) : EuclideanSpace ℝ (Fin a) × (Fin b → ℝ) → ℂ :=
  fun z ↦ f (z.1, fun j ↦ (z.2 j : UnitAddCircle), n, u)

@[simp, grind =] theorem elemSlice_apply {a b c : ℕ} {F : Type*} (f : ElementaryAbelian a b c F → ℂ)
    (n : Fin c → ℤ) (u : F) (z : EuclideanSpace ℝ (Fin a) × (Fin b → ℝ)) :
    elemSlice f n u z = f (z.1, fun j ↦ (z.2 j : UnitAddCircle), n, u) := rfl
@[simp] theorem elemSlice_zero {a b c : ℕ} {F : Type*} (n : Fin c → ℤ) (u : F) :
    elemSlice (0 : ElementaryAbelian a b c F → ℂ) n u = 0 := rfl
@[simp] theorem elemSlice_add {a b c : ℕ} {F : Type*} (f g : ElementaryAbelian a b c F → ℂ)
    (n : Fin c → ℤ) (u : F) : elemSlice (f + g) n u = elemSlice f n u + elemSlice g n u := rfl
@[simp] theorem elemSlice_neg {a b c : ℕ} {F : Type*} (f : ElementaryAbelian a b c F → ℂ)
    (n : Fin c → ℤ) (u : F) : elemSlice (-f) n u = -elemSlice f n u := rfl
@[simp] theorem elemSlice_sub {a b c : ℕ} {F : Type*} (f g : ElementaryAbelian a b c F → ℂ)
    (n : Fin c → ℤ) (u : F) : elemSlice (f - g) n u = elemSlice f n u - elemSlice g n u := rfl
@[simp] theorem elemSlice_smul {a b c : ℕ} {F 𝕜 : Type*} [SMul 𝕜 ℂ] (r : 𝕜)
    (f : ElementaryAbelian a b c F → ℂ) (n : Fin c → ℤ) (u : F) :
    elemSlice (r • f) n u = r • elemSlice f n u := rfl

/-- Polynomial weight `1 + ∑ i, |n i|` on `Fin c → ℤ`. -/
def intVecWeight {c : ℕ} (n : Fin c → ℤ) : ℝ := 1 + ∑ i : Fin c, (Int.natAbs (n i) : ℝ)

/-- Definitional formula for `intVecWeight`. -/
theorem intVecWeight_def {c : ℕ} (n : Fin c → ℤ) :
    intVecWeight n = 1 + ∑ i : Fin c, (Int.natAbs (n i) : ℝ) := rfl

/-- Every discrete weight `intVecWeight n` is at least `1`. -/
theorem one_le_intVecWeight {c : ℕ} (n : Fin c → ℤ) : 1 ≤ intVecWeight n := by
  unfold intVecWeight
  linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
    Nat.cast_nonneg (α := ℝ) (Int.natAbs (n i))]

/-- Every discrete weight `intVecWeight n` is strictly positive. -/
theorem intVecWeight_pos {c : ℕ} (n : Fin c → ℤ) : 0 < intVecWeight n :=
  zero_lt_one.trans_le (one_le_intVecWeight n)

/-- Every discrete weight `intVecWeight n` is nonnegative. -/
theorem intVecWeight_nonneg {c : ℕ} (n : Fin c → ℤ) : 0 ≤ intVecWeight n :=
  (intVecWeight_pos n).le

/-- The discrete `ℓ¹`-weight dominates `1 + ‖n‖` (sup norm on `Fin c → ℤ`). -/
theorem one_add_norm_le_intVecWeight {c : ℕ} (n : Fin c → ℤ) : 1 + ‖n‖ ≤ intVecWeight n := by
  unfold intVecWeight; refine add_le_add_right ?_ 1
  rcases isEmpty_or_nonempty (Fin c) with h | h
  · simp [Subsingleton.elim n 0]
  · rw [Pi.norm_def]
    refine (NNReal.coe_le_coe.2 (Finset.sup_le fun i hi ↦
      Finset.single_le_sum (fun _ _ ↦ bot_le) hi)).trans_eq ?_
    rw [NNReal.coe_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [coe_nnNorm, Int.norm_eq_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

/-- The discrete `ℓ¹`-weight is bounded above by `(c + 1) * (1 + ‖n‖)`. -/
theorem intVecWeight_le_mul_one_add_norm {c : ℕ} (n : Fin c → ℤ) :
    intVecWeight n ≤ ((c : ℝ) + 1) * (1 + ‖n‖) := by
  unfold intVecWeight
  have hsum : ∑ i : Fin c, (Int.natAbs (n i) : ℝ) ≤ (c : ℝ) * ‖n‖ := by
    calc ∑ i : Fin c, (Int.natAbs (n i) : ℝ) ≤ ∑ _i : Fin c, ‖n‖ :=
          Finset.sum_le_sum fun i _ ↦ by
            have h := norm_le_pi_norm n i
            rwa [Int.norm_eq_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at h
      _ = (c : ℝ) * ‖n‖ := by simp
  nlinarith [norm_nonneg n, Nat.cast_nonneg (α := ℝ) c]

/-- The inverse power weight `intVecWeight n ^ (-(c + 1))` is summable over `Fin c → ℤ`. -/
theorem summable_inv_intVecWeight_pow (c : ℕ) :
    Summable fun n : Fin c → ℤ ↦ (intVecWeight n ^ (c + 1))⁻¹ := by
  refine (TauCeti.summable_pi_int_inv_one_add_norm_pow (d := Fin c)).of_nonneg_of_le
    (fun n ↦ inv_nonneg.2 (pow_nonneg (intVecWeight_nonneg n) _)) fun n ↦ ?_
  rw [Fintype.card_fin]
  exact inv_anti₀ (by positivity)
    (pow_le_pow_left₀ (by positivity) (one_add_norm_le_intVecWeight n) (c + 1))

/-! ### The Schwartz–Bruhat space `ElementarySchwartz` -/

/-- The Schwartz–Bruhat space `𝓢(ℝᵃ × (ℝ / ℤ)ᵇ × ℤᶜ × F, ℂ)` on a canonical elementary abelian
Lie group: functions whose periodic lifts are smooth on `ℝᵃ × ℝᵇ` and decay faster than any
polynomial in `‖x‖` and `intVecWeight n`, uniformly with all derivatives. -/
structure ElementarySchwartz (a b c : ℕ) (F : Type*) where
  /-- The underlying complex-valued function on `ElementaryAbelian a b c F`. -/
  toFun : ElementaryAbelian a b c F → ℂ
  /-- Every discrete slice `(n, u)` lifts to a smooth function on `ℝᵃ × ℝᵇ`. -/
  smooth' : ∀ (n : Fin c → ℤ) (u : F), ContDiff ℝ ∞ (elemSlice toFun n u)
  /-- All derivatives decay rapidly in `‖x‖` and `intVecWeight n`, uniformly in `(x, t, n, u)`. -/
  decay' : ∀ k₁ k₂ m : ℕ, ∃ C : ℝ,
    ∀ (x : EuclideanSpace ℝ (Fin a)) (t : Fin b → ℝ) (n : Fin c → ℤ) (u : F),
      ‖x‖ ^ k₁ * intVecWeight n ^ k₂ * ‖iteratedFDeriv ℝ m (elemSlice toFun n u) (x, t)‖ ≤ C

namespace ElementarySchwartz

section Basic

variable {a b c : ℕ} {F : Type*}

/-- Function coercion instance for `ElementarySchwartz`. -/
instance instFunLike : FunLike (ElementarySchwartz a b c F) (ElementaryAbelian a b c F) ℂ where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp] theorem coe_mk (f : ElementaryAbelian a b c F → ℂ)
    (hs : ∀ n u, ContDiff ℝ ∞ (elemSlice f n u))
    (hd : ∀ k₁ k₂ m, ∃ C, ∀ x t n u,
      ‖x‖ ^ k₁ * intVecWeight n ^ k₂ * ‖iteratedFDeriv ℝ m (elemSlice f n u) (x, t)‖ ≤ C) :
    ⇑(⟨f, hs, hd⟩ : ElementarySchwartz a b c F) = f := rfl

/-- Two elementary Schwartz functions are equal if they agree pointwise. -/
@[ext] theorem ext {f g : ElementarySchwartz a b c F} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Every discrete slice lift of an elementary Schwartz function is `C^m` for any `m : ℕ∞`. -/
@[fun_prop] theorem smooth (f : ElementarySchwartz a b c F) (n : Fin c → ℤ) (u : F) (m : ℕ∞) :
    ContDiff ℝ m (elemSlice f n u) :=
  (f.smooth' n u).of_le (mod_cast le_top)

/-- Every elementary Schwartz function is continuous when `F` carries the discrete topology. -/
@[continuity, fun_prop]
protected theorem continuous [TopologicalSpace F] [DiscreteTopology F]
    (f : ElementarySchwartz a b c F) : Continuous f := by
  let e := Homeomorph.prodAssoc (EuclideanSpace ℝ (Fin a)) (Fin b → ℝ) ((Fin c → ℤ) × F)
  have h1 : IsOpenQuotientMap (id : EuclideanSpace ℝ (Fin a) → EuclideanSpace ℝ (Fin a)) :=
    IsOpenQuotientMap.id
  have h2 : IsOpenQuotientMap (fun t : Fin b → ℝ ↦
      (fun j ↦ (t j : UnitAddCircle) : UnitAddTorus (Fin b))) :=
    TauCeti.UnitAddTorus.isOpenQuotientMap_coe
  have h3 : IsOpenQuotientMap (id : (Fin c → ℤ) × F → (Fin c → ℤ) × F) :=
    IsOpenQuotientMap.id
  have hq := (h1.prodMap (h2.prodMap h3)).comp e.isOpenQuotientMap
  rw [hq.isQuotientMap.continuous_iff, continuous_iff_continuousAt]
  intro ⟨z, n, u⟩
  have hopen : IsOpen ((Set.univ : Set (EuclideanSpace ℝ (Fin a) × (Fin b → ℝ))) ×ˢ
      ({(n, u)} : Set ((Fin c → ℤ) × F))) := isOpen_univ.prod (isOpen_discrete _)
  refine (((f.smooth n u ⊤).continuous.comp continuous_fst).continuousAt).congr ?_
  filter_upwards [hopen.mem_nhds ⟨trivial, rfl⟩] with ⟨z', n', u'⟩ ⟨_, hnu⟩
  rcases Prod.mk.inj hnu with ⟨rfl, rfl⟩; rfl

private theorem decay_nonneg (f : ElementarySchwartz a b c F) (k₁ k₂ m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : EuclideanSpace ℝ (Fin a)) (t : Fin b → ℝ) (n : Fin c → ℤ) (u : F),
      ‖x‖ ^ k₁ * intVecWeight n ^ k₂ * ‖iteratedFDeriv ℝ m (elemSlice f n u) (x, t)‖ ≤ C :=
  let ⟨C, hC⟩ := f.decay' k₁ k₂ m
  ⟨max C 0, le_max_right _ _, fun x t n u ↦ (hC x t n u).trans (le_max_left _ _)⟩

private noncomputable def seminormAux (k₁ k₂ m : ℕ) (f : ElementarySchwartz a b c F) : ℝ :=
  sInf {C : ℝ | 0 ≤ C ∧
    ∀ (x : EuclideanSpace ℝ (Fin a)) (t : Fin b → ℝ) (n : Fin c → ℤ) (u : F),
      ‖x‖ ^ k₁ * intVecWeight n ^ k₂ * ‖iteratedFDeriv ℝ m (elemSlice f n u) (x, t)‖ ≤ C}

private theorem seminormAux_nonneg (k₁ k₂ m : ℕ) (f : ElementarySchwartz a b c F) :
    0 ≤ seminormAux k₁ k₂ m f := le_csInf (decay_nonneg f k₁ k₂ m) fun _ h ↦ h.1

private theorem le_seminormAux (k₁ k₂ m : ℕ) (f : ElementarySchwartz a b c F)
    (x : EuclideanSpace ℝ (Fin a)) (t : Fin b → ℝ) (n : Fin c → ℤ) (u : F) :
    ‖x‖ ^ k₁ * intVecWeight n ^ k₂ * ‖iteratedFDeriv ℝ m (elemSlice f n u) (x, t)‖ ≤
      seminormAux k₁ k₂ m f := le_csInf (decay_nonneg f k₁ k₂ m) fun _ h ↦ h.2 x t n u

private theorem seminormAux_le_bound (k₁ k₂ m : ℕ) (f : ElementarySchwartz a b c F)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ (x : EuclideanSpace ℝ (Fin a)) (t : Fin b → ℝ) (n : Fin c → ℤ) (u : F),
      ‖x‖ ^ k₁ * intVecWeight n ^ k₂ * ‖iteratedFDeriv ℝ m (elemSlice f n u) (x, t)‖ ≤ M) :
    seminormAux k₁ k₂ m f ≤ M := csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hM0, hM⟩

private theorem decay_add_aux (k₁ k₂ m : ℕ) (f g : ElementarySchwartz a b c F)
    (x : EuclideanSpace ℝ (Fin a)) (t : Fin b → ℝ) (n : Fin c → ℤ) (u : F) :
    ‖x‖ ^ k₁ * intVecWeight n ^ k₂ * ‖iteratedFDeriv ℝ m (elemSlice (⇑f + ⇑g) n u) (x, t)‖ ≤
      seminormAux k₁ k₂ m f + seminormAux k₁ k₂ m g := by
  rw [elemSlice_add,
    iteratedFDeriv_add_apply ((f.smooth n u ⊤).contDiffAt.of_le (mod_cast le_top))
      ((g.smooth n u ⊤).contDiffAt.of_le (mod_cast le_top))]
  have hw := mul_nonneg (pow_nonneg (norm_nonneg x) k₁) (pow_nonneg (intVecWeight_nonneg n) k₂)
  calc _ ≤ ‖x‖ ^ k₁ * intVecWeight n ^ k₂ *
          (‖iteratedFDeriv ℝ m (elemSlice f n u) (x, t)‖ +
            ‖iteratedFDeriv ℝ m (elemSlice g n u) (x, t)‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) hw
    _ = ‖x‖ ^ k₁ * intVecWeight n ^ k₂ * ‖iteratedFDeriv ℝ m (elemSlice f n u) (x, t)‖ +
        ‖x‖ ^ k₁ * intVecWeight n ^ k₂ * ‖iteratedFDeriv ℝ m (elemSlice g n u) (x, t)‖ := by ring
    _ ≤ seminormAux k₁ k₂ m f + seminormAux k₁ k₂ m g :=
        add_le_add (le_seminormAux k₁ k₂ m f x t n u) (le_seminormAux k₁ k₂ m g x t n u)

private theorem decay_smul_aux {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 ℂ]
    [SMulCommClass ℝ 𝕜 ℂ] (k₁ k₂ m : ℕ) (r : 𝕜) (f : ElementarySchwartz a b c F)
    (x : EuclideanSpace ℝ (Fin a)) (t : Fin b → ℝ) (n : Fin c → ℤ) (u : F) :
    ‖x‖ ^ k₁ * intVecWeight n ^ k₂ * ‖iteratedFDeriv ℝ m (elemSlice (r • ⇑f) n u) (x, t)‖ ≤
      ‖r‖ * seminormAux k₁ k₂ m f := by
  rw [elemSlice_smul,
    iteratedFDeriv_const_smul_apply ((f.smooth n u ⊤).contDiffAt.of_le (mod_cast le_top)),
    norm_smul]
  calc _ = ‖r‖ * (‖x‖ ^ k₁ * intVecWeight n ^ k₂ *
          ‖iteratedFDeriv ℝ m (elemSlice f n u) (x, t)‖) := by ring
    _ ≤ ‖r‖ * seminormAux k₁ k₂ m f :=
        mul_le_mul_of_nonneg_left (le_seminormAux k₁ k₂ m f x t n u) (norm_nonneg _)

/-! ### Algebraic structure -/

/-- Zero element of `ElementarySchwartz a b c F`. -/
instance instZero : Zero (ElementarySchwartz a b c F) :=
  ⟨⟨0, fun _ _ ↦ contDiff_const, fun _ _ _ ↦ ⟨0, fun _ _ _ _ ↦ by simp⟩⟩⟩
/-- Default inhabitant `0` of `ElementarySchwartz a b c F`. -/
instance instInhabited : Inhabited (ElementarySchwartz a b c F) := ⟨0⟩
@[simp] theorem zero_apply (p : ElementaryAbelian a b c F) :
    (0 : ElementarySchwartz a b c F) p = 0 := rfl

/-- Negation on `ElementarySchwartz a b c F`. -/
instance instNeg : Neg (ElementarySchwartz a b c F) :=
  ⟨fun f ↦ ⟨-f, fun n u ↦ (f.smooth' n u).neg, fun k₁ k₂ m ↦ by
    obtain ⟨C, hC⟩ := f.decay' k₁ k₂ m
    exact ⟨C, fun x t n u ↦ by
      rw [elemSlice_neg, iteratedFDeriv_neg_apply, norm_neg]; exact hC x t n u⟩⟩⟩
@[simp] theorem neg_apply (f : ElementarySchwartz a b c F) (p : ElementaryAbelian a b c F) :
    (-f) p = -f p := rfl

/-- Addition on `ElementarySchwartz a b c F`. -/
instance instAdd : Add (ElementarySchwartz a b c F) :=
  ⟨fun f g ↦ ⟨⇑f + ⇑g, fun n u ↦ (f.smooth' n u).add (g.smooth' n u), fun k₁ k₂ m ↦ by
    exact ⟨seminormAux k₁ k₂ m f + seminormAux k₁ k₂ m g, decay_add_aux k₁ k₂ m f g⟩⟩⟩
@[simp] theorem add_apply (f g : ElementarySchwartz a b c F) (p : ElementaryAbelian a b c F) :
    (f + g) p = f p + g p := rfl

/-- Subtraction on `ElementarySchwartz a b c F`. -/
instance instSub : Sub (ElementarySchwartz a b c F) :=
  ⟨fun f g ↦ ⟨⇑f - ⇑g, fun n u ↦ (f.smooth' n u).sub (g.smooth' n u), fun k₁ k₂ m ↦ by
    refine ⟨seminormAux k₁ k₂ m f + seminormAux k₁ k₂ m g, fun x t n u ↦ ?_⟩
    have hsub : ⇑f - ⇑g = ⇑f + ⇑(-g) := by ext p; exact sub_eq_add_neg _ _
    have hneg : seminormAux k₁ k₂ m (-g) ≤ seminormAux k₁ k₂ m g :=
      seminormAux_le_bound k₁ k₂ m (-g) (seminormAux_nonneg k₁ k₂ m g) fun x' t' n' u' ↦ by
        change ‖x'‖ ^ k₁ * intVecWeight n' ^ k₂ *
          ‖iteratedFDeriv ℝ m (elemSlice (-⇑g) n' u') (x', t')‖ ≤ _
        rw [elemSlice_neg, iteratedFDeriv_neg_apply, norm_neg]
        exact le_seminormAux k₁ k₂ m g x' t' n' u'
    rw [hsub]; exact (decay_add_aux k₁ k₂ m f (-g) x t n u).trans (add_le_add_right hneg _)⟩⟩
@[simp] theorem sub_apply (f g : ElementarySchwartz a b c F) (p : ElementaryAbelian a b c F) :
    (f - g) p = f p - g p := rfl

/-- Scalar multiplication by any normed field `𝕜` acting on `ℂ` (in particular `ℝ` and `ℂ`). -/
instance instSMul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 ℂ] [SMulCommClass ℝ 𝕜 ℂ] :
    SMul 𝕜 (ElementarySchwartz a b c F) :=
  ⟨fun r f ↦ ⟨r • ⇑f, fun n u ↦ (f.smooth' n u).const_smul r, fun k₁ k₂ m ↦ by
    exact ⟨‖r‖ * seminormAux k₁ k₂ m f, decay_smul_aux k₁ k₂ m r f⟩⟩⟩
@[simp] theorem smul_apply {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 ℂ] [SMulCommClass ℝ 𝕜 ℂ]
    (r : 𝕜) (f : ElementarySchwartz a b c F) (p : ElementaryAbelian a b c F) :
    (r • f) p = r • f p := rfl

/-- Natural-number scalar multiplication on `ElementarySchwartz a b c F`. -/
instance instNSMul : SMul ℕ (ElementarySchwartz a b c F) :=
  ⟨fun k f ↦ ⟨k • ⇑f, fun n u ↦ (f.smooth' n u).const_smul k, fun k₁ k₂ m ↦ by
    obtain ⟨C, hC⟩ := ((k : ℝ) • f).decay' k₁ k₂ m
    exact ⟨C, fun x t n u ↦ by
      have heq : (k • ⇑f : ElementaryAbelian a b c F → ℂ) = ((k : ℝ) • f).toFun :=
        funext fun p ↦ (Nat.cast_smul_eq_nsmul ℝ k (f p)).symm
      rw [heq]; exact hC x t n u⟩⟩⟩

/-- Integer scalar multiplication on `ElementarySchwartz a b c F`. -/
instance instZSMul : SMul ℤ (ElementarySchwartz a b c F) :=
  ⟨fun k f ↦ ⟨k • ⇑f, fun n u ↦ (f.smooth' n u).const_smul k, fun k₁ k₂ m ↦ by
    obtain ⟨C, hC⟩ := ((k : ℝ) • f).decay' k₁ k₂ m
    exact ⟨C, fun x t n u ↦ by
      have heq : (k • ⇑f : ElementaryAbelian a b c F → ℂ) = ((k : ℝ) • f).toFun :=
        funext fun p ↦ (Int.cast_smul_eq_zsmul ℝ k (f p)).symm
      rw [heq]; exact hC x t n u⟩⟩⟩

instance : IsZeroApply (ElementarySchwartz a b c F) where
instance : IsNegApply (ElementarySchwartz a b c F) where
instance : IsAddApply (ElementarySchwartz a b c F) where
instance : IsSubApply (ElementarySchwartz a b c F) where
instance : IsSMulApply ℕ (ElementarySchwartz a b c F) where
instance : IsSMulApply ℤ (ElementarySchwartz a b c F) where
instance {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 ℂ] [SMulCommClass ℝ 𝕜 ℂ] :
    IsSMulApply 𝕜 (ElementarySchwartz a b c F) where

/-- Additive commutative group structure on `ElementarySchwartz a b c F`. -/
instance instAddCommGroup : AddCommGroup (ElementarySchwartz a b c F) :=
  fast_instance% FunLike.addCommGroup
/-- Module structure on `ElementarySchwartz a b c F` over `𝕜` (in particular `ℝ` and `ℂ`). -/
instance instModule {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 ℂ] [SMulCommClass ℝ 𝕜 ℂ] :
    Module 𝕜 (ElementarySchwartz a b c F) := fast_instance% FunLike.module
/-- Scalar tower compatibility `ℝ → ℂ → ElementarySchwartz a b c F`. -/
instance instIsScalarTower : IsScalarTower ℝ ℂ (ElementarySchwartz a b c F) := FunLike.isScalarTower
/-- Commutativity of real and complex scalar actions on `ElementarySchwartz a b c F`. -/
instance instSMulCommClass : SMulCommClass ℝ ℂ (ElementarySchwartz a b c F) := FunLike.smulCommClass

/-! ### Countable seminorm family and locally convex uniform topology -/

/-- The `(k₁, k₂, m)`-th Schwartz–Bruhat seminorm on `ElementarySchwartz a b c F`. -/
@[no_expose]
noncomputable def seminorm (k₁ k₂ m : ℕ) : Seminorm ℂ (ElementarySchwartz a b c F) :=
  Seminorm.ofSMulLE (seminormAux k₁ k₂ m)
    (le_antisymm (seminormAux_le_bound k₁ k₂ m 0 le_rfl fun _ _ _ _ ↦ by simp)
      (seminormAux_nonneg k₁ k₂ m 0))
    (fun f g ↦ seminormAux_le_bound k₁ k₂ m (f + g)
      (add_nonneg (seminormAux_nonneg k₁ k₂ m f) (seminormAux_nonneg k₁ k₂ m g))
      (decay_add_aux k₁ k₂ m f g))
    (fun c f ↦ seminormAux_le_bound k₁ k₂ m (c • f)
      (mul_nonneg (norm_nonneg c) (seminormAux_nonneg k₁ k₂ m f)) (decay_smul_aux k₁ k₂ m c f))

/-- Definitional infimum formula for `ElementarySchwartz.seminorm`. -/
theorem seminorm_apply (k₁ k₂ m : ℕ) (f : ElementarySchwartz a b c F) :
    seminorm k₁ k₂ m f = sInf {C : ℝ | 0 ≤ C ∧
      ∀ (x : EuclideanSpace ℝ (Fin a)) (t : Fin b → ℝ) (n : Fin c → ℤ) (u : F),
        ‖x‖ ^ k₁ * intVecWeight n ^ k₂ * ‖iteratedFDeriv ℝ m (elemSlice f n u) (x, t)‖ ≤ C} := by
  rfl
/-- Every `ElementarySchwartz.seminorm` is nonnegative. -/
theorem seminorm_nonneg (k₁ k₂ m : ℕ) (f : ElementarySchwartz a b c F) :
    0 ≤ seminorm k₁ k₂ m f := seminormAux_nonneg k₁ k₂ m f
/-- Pointwise weighted derivative bound by `ElementarySchwartz.seminorm`. -/
theorem le_seminorm (k₁ k₂ m : ℕ) (f : ElementarySchwartz a b c F)
    (x : EuclideanSpace ℝ (Fin a)) (t : Fin b → ℝ) (n : Fin c → ℤ) (u : F) :
    ‖x‖ ^ k₁ * intVecWeight n ^ k₂ * ‖iteratedFDeriv ℝ m (elemSlice f n u) (x, t)‖ ≤
      seminorm k₁ k₂ m f := le_seminormAux k₁ k₂ m f x t n u
/-- Upper bound criterion for `ElementarySchwartz.seminorm`. -/
theorem seminorm_le_bound (k₁ k₂ m : ℕ) (f : ElementarySchwartz a b c F) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ (x : EuclideanSpace ℝ (Fin a)) (t : Fin b → ℝ) (n : Fin c → ℤ) (u : F),
      ‖x‖ ^ k₁ * intVecWeight n ^ k₂ * ‖iteratedFDeriv ℝ m (elemSlice f n u) (x, t)‖ ≤ M) :
    seminorm k₁ k₂ m f ≤ M := seminormAux_le_bound k₁ k₂ m f hM0 hM
/-- The `(0, 0, 0)`-seminorm bounds the pointwise modulus of `f` everywhere. -/
theorem norm_le_seminorm (f : ElementarySchwartz a b c F) (p : ElementaryAbelian a b c F) :
    ‖f p‖ ≤ seminorm 0 0 0 f := by
  rcases p with ⟨x, τ, n, u⟩; obtain ⟨t, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe τ
  simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero, elemSlice_apply] using
    le_seminorm 0 0 0 f x t n u

/-- The countable family of Schwartz–Bruhat seminorms indexed by `ℕ × ℕ × ℕ`. -/
noncomputable def seminormFamily :
    SeminormFamily ℂ (ElementarySchwartz a b c F) (ℕ × ℕ × ℕ) := fun p ↦ seminorm p.1 p.2.1 p.2.2
@[simp] theorem seminormFamily_apply (k₁ k₂ m : ℕ) :
    seminormFamily (a := a) (b := b) (c := c) (F := F) (k₁, k₂, m) = seminorm k₁ k₂ m := rfl
/-- Uniform structure on `ElementarySchwartz a b c F` induced by `seminormFamily`. -/
noncomputable instance instUniformSpace : UniformSpace (ElementarySchwartz a b c F) :=
  (seminormFamily (a := a) (b := b) (c := c) (F := F)).addGroupFilterBasis.uniformSpace
/-- The topology of `ElementarySchwartz a b c F` is induced by `seminormFamily`. -/
theorem withSeminorms : WithSeminorms (seminormFamily (a := a) (b := b) (c := c) (F := F)) := ⟨rfl⟩
/-- `ElementarySchwartz a b c F` is a uniform additive group. -/
instance instIsUniformAddGroup : IsUniformAddGroup (ElementarySchwartz a b c F) :=
  (seminormFamily (a := a) (b := b) (c := c) (F := F)).addGroupFilterBasis.isUniformAddGroup
/-- `ElementarySchwartz a b c F` is a topological additive group. -/
instance instIsTopologicalAddGroup : IsTopologicalAddGroup (ElementarySchwartz a b c F) :=
  (seminormFamily (a := a) (b := b) (c := c) (F := F)).addGroupFilterBasis.isTopologicalAddGroup
/-- Complex scalar multiplication on `ElementarySchwartz a b c F` is continuous. -/
instance instContinuousSMul : ContinuousSMul ℂ (ElementarySchwartz a b c F) := by
  rw [(withSeminorms (a := a) (b := b) (c := c) (F := F)).withSeminorms_eq]
  exact (seminormFamily (a := a) (b := b) (c := c) (F := F)).moduleFilterBasis.continuousSMul
/-- Real scalar multiplication on `ElementarySchwartz a b c F` is continuous. -/
instance instContinuousSMulReal : ContinuousSMul ℝ (ElementarySchwartz a b c F) :=
  ⟨by
    have h : (fun p : ℝ × ElementarySchwartz a b c F ↦ p.1 • p.2) =
        fun p ↦ ((p.1 : ℂ) • p.2) := by ext ⟨r, f⟩ x; simp [Complex.real_smul]
    rw [h]
    exact continuous_smul.comp
      ((Complex.continuous_ofReal.comp continuous_fst).prodMk continuous_snd)⟩
/-- `ElementarySchwartz a b c F` is a locally convex real topological vector space. -/
instance instLocallyConvexSpace : LocallyConvexSpace ℝ (ElementarySchwartz a b c F) := by
  have hR : WithSeminorms fun p : ℕ × ℕ × ℕ ↦
      (seminormFamily (a := a) (b := b) (c := c) (F := F) p).restrictScalars ℝ := by
    have hC := withSeminorms (a := a) (b := b) (c := c) (F := F)
    rw [SeminormFamily.withSeminorms_iff_nhds_eq_iInf] at hC ⊢; exact hC
  exact hR.toLocallyConvexSpace
/-- `ElementarySchwartz a b c F` is first-countable. -/
instance instFirstCountableTopology : FirstCountableTopology (ElementarySchwartz a b c F) :=
  (withSeminorms (a := a) (b := b) (c := c) (F := F)).firstCountableTopology
/-- `ElementarySchwartz a b c F` is Hausdorff (`T2Space`). -/
instance instT2Space : T2Space (ElementarySchwartz a b c F) := by
  have : T1Space (ElementarySchwartz a b c F) :=
    (withSeminorms (a := a) (b := b) (c := c) (F := F)).T1_of_separating fun f hf ↦ by
      by_contra! h; apply hf; ext p
      have h0 : seminorm 0 0 0 f = 0 := h (0, 0, 0)
      exact norm_eq_zero.1 (le_antisymm ((norm_le_seminorm f p).trans h0.le) (norm_nonneg _))
  infer_instance

end Basic

/-! ### Completeness and Fréchet structure -/

section Completeness

variable {a b c : ℕ} {F : Type*}

private abbrev SliceDom (a b : ℕ) := EuclideanSpace ℝ (Fin a) × (Fin b → ℝ)

private noncomputable def sliceWeightedBCF (k₁ k₂ m : ℕ) (n : Fin c → ℤ) (u : F)
    (f : ElementarySchwartz a b c F) :
    SliceDom a b →ᵇ ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ SliceDom a b) ℂ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun z ↦ (‖z.1‖ ^ k₁ * intVecWeight n ^ k₂) • iteratedFDeriv ℝ m (elemSlice f n u) z,
      (((continuous_norm.comp continuous_fst).pow k₁).mul continuous_const).smul
        ((f.smooth n u ⊤).continuous_iteratedFDeriv (mod_cast le_top))⟩
    (2 * seminorm k₁ k₂ m f) fun z₁ z₂ ↦ by
      rw [dist_eq_norm]
      change ‖(‖z₁.1‖ ^ k₁ * intVecWeight n ^ k₂) • iteratedFDeriv ℝ m (elemSlice f n u) z₁ -
          (‖z₂.1‖ ^ k₁ * intVecWeight n ^ k₂) • iteratedFDeriv ℝ m (elemSlice f n u) z₂‖ ≤ _
      have hpt (z : SliceDom a b) :
          ‖(‖z.1‖ ^ k₁ * intVecWeight n ^ k₂) • iteratedFDeriv ℝ m (elemSlice f n u) z‖ ≤
            seminorm k₁ k₂ m f := by
        rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) _)
          (pow_nonneg (intVecWeight_nonneg _) _))]
        exact le_seminorm k₁ k₂ m f z.1 z.2 n u
      exact (norm_sub_le _ _).trans (by linarith [hpt z₁, hpt z₂])

private theorem norm_sliceWeightedBCF_le (k₁ k₂ m : ℕ) (n : Fin c → ℤ) (u : F)
    (f : ElementarySchwartz a b c F) : ‖sliceWeightedBCF k₁ k₂ m n u f‖ ≤ seminorm k₁ k₂ m f := by
  rw [BoundedContinuousFunction.norm_le (seminorm_nonneg k₁ k₂ m f)]; intro z
  change ‖(‖z.1‖ ^ k₁ * intVecWeight n ^ k₂) • iteratedFDeriv ℝ m (elemSlice f n u) z‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) _)
    (pow_nonneg (intVecWeight_nonneg _) _))]
  exact le_seminorm k₁ k₂ m f z.1 z.2 n u

private noncomputable def weightedJetLp (p : ℕ × ℕ × ℕ) (f : ElementarySchwartz a b c F) :
    lp (fun _ : (Fin c → ℤ) × F ↦
      SliceDom a b →ᵇ ContinuousMultilinearMap ℝ (fun _ : Fin p.2.2 ↦ SliceDom a b) ℂ) ∞ :=
  ⟨fun nu ↦ sliceWeightedBCF p.1 p.2.1 p.2.2 nu.1 nu.2 f, memℓp_infty ⟨seminorm p.1 p.2.1 p.2.2 f,
    by rintro _ ⟨nu, rfl⟩; exact norm_sliceWeightedBCF_le p.1 p.2.1 p.2.2 nu.1 nu.2 f⟩⟩

private theorem norm_weightedJetLp (p : ℕ × ℕ × ℕ) (f : ElementarySchwartz a b c F) :
    ‖weightedJetLp p f‖ = seminorm p.1 p.2.1 p.2.2 f :=
  le_antisymm (lp.norm_le_of_forall_le (seminorm_nonneg p.1 p.2.1 p.2.2 f) fun nu ↦
      norm_sliceWeightedBCF_le p.1 p.2.1 p.2.2 nu.1 nu.2 f)
    (seminorm_le_bound p.1 p.2.1 p.2.2 f (norm_nonneg _) fun x t n u ↦ by
      have h3 : ‖(‖x‖ ^ p.1 * intVecWeight n ^ p.2.1) •
          iteratedFDeriv ℝ p.2.2 (elemSlice f n u) (x, t)‖ ≤ ‖weightedJetLp p f‖ :=
        ((weightedJetLp p f (n, u)).norm_coe_le_norm (x, t)).trans
          (lp.norm_apply_le_norm (by simp) (weightedJetLp p f) (n, u))
      rwa [norm_smul, Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) _)
        (pow_nonneg (intVecWeight_nonneg _) _))] at h3)

private noncomputable def weightedJetPiLM :
    ElementarySchwartz a b c F →ₗ[ℂ]
      ∀ p : ℕ × ℕ × ℕ, lp (fun _ : (Fin c → ℤ) × F ↦
        SliceDom a b →ᵇ ContinuousMultilinearMap ℝ (fun _ : Fin p.2.2 ↦ SliceDom a b) ℂ) ∞ where
  toFun f p := weightedJetLp p f
  map_add' f g := funext fun ⟨k₁, k₂, m⟩ ↦ lp.ext <| funext fun ⟨n, u⟩ ↦ by
    ext z v
    have hadd := iteratedFDeriv_add_apply ((f.smooth n u ⊤).contDiffAt.of_le (mod_cast le_top))
      ((g.smooth n u ⊤).contDiffAt.of_le (mod_cast le_top)) (x := z) (i := m)
    change ((‖z.1‖ ^ k₁ * intVecWeight n ^ k₂) •
        iteratedFDeriv ℝ m (elemSlice f n u + elemSlice g n u) z) v =
      ((‖z.1‖ ^ k₁ * intVecWeight n ^ k₂) • iteratedFDeriv ℝ m (elemSlice f n u) z) v +
        ((‖z.1‖ ^ k₁ * intVecWeight n ^ k₂) • iteratedFDeriv ℝ m (elemSlice g n u) z) v
    rw [hadd, smul_add, _root_.add_apply]
  map_smul' r f := funext fun ⟨k₁, k₂, m⟩ ↦ lp.ext <| funext fun ⟨n, u⟩ ↦ by
    ext z v
    have hsmul := iteratedFDeriv_const_smul_apply
      ((f.smooth n u ⊤).contDiffAt.of_le (mod_cast le_top)) (a := r) (x := z) (i := m)
    change ((‖z.1‖ ^ k₁ * intVecWeight n ^ k₂) •
        iteratedFDeriv ℝ m (r • elemSlice f n u) z) v =
      r • ((‖z.1‖ ^ k₁ * intVecWeight n ^ k₂) • iteratedFDeriv ℝ m (elemSlice f n u) z) v
    rw [hsmul, smul_comm, _root_.smul_apply]

private theorem isUniformInducing_weightedJetPiLM :
    IsUniformInducing (weightedJetPiLM (a := a) (b := b) (c := c) (F := F)) := by
  have hpi := (withSeminorms_pi (𝕜 := ℂ)
    (E := fun p : ℕ × ℕ × ℕ ↦ lp (fun _ : (Fin c → ℤ) × F ↦
      SliceDom a b →ᵇ ContinuousMultilinearMap ℝ (fun _ : Fin p.2.2 ↦ SliceDom a b) ℂ) ∞)
    fun p ↦ norm_withSeminorms ℂ _).congr_equiv (Equiv.sigmaPUnit (ℕ × ℕ × ℕ)).symm
  have hnhds : 𝓝 (0 : ElementarySchwartz a b c F) =
      (𝓝 (0 : ∀ p : ℕ × ℕ × ℕ, lp (fun _ : (Fin c → ℤ) × F ↦
        SliceDom a b →ᵇ ContinuousMultilinearMap ℝ (fun _ : Fin p.2.2 ↦ SliceDom a b) ℂ) ∞)).comap
        weightedJetPiLM := by
    rw [(SeminormFamily.withSeminorms_iff_nhds_eq_iInf _).1 withSeminorms,
      (SeminormFamily.withSeminorms_iff_nhds_eq_iInf _).1 hpi, Filter.comap_iInf]
    refine iInf_congr fun p ↦ ?_
    rw [Filter.comap_comap]; congr 1; ext f; exact (norm_weightedJetLp p f).symm
  rw [isUniformInducing_iff_uniformSpace]; apply UniformSpace.ext
  change Filter.comap (Prod.map weightedJetPiLM weightedJetPiLM) (𝓤 _) = _
  rw [uniformity_eq_comap_nhds_zero, uniformity_eq_comap_nhds_zero, Filter.comap_comap, hnhds,
    Filter.comap_comap]
  congr 1; funext ⟨f, g⟩; exact (map_sub weightedJetPiLM g f).symm

/-- `ElementarySchwartz a b c F` is a complete uniform space. -/
instance instCompleteSpace : CompleteSpace (ElementarySchwartz a b c F) := by
  refine ⟨fun {l} hl ↦ ?_⟩; have := hl.1
  have huni := isUniformInducing_weightedJetPiLM (a := a) (b := b) (c := c) (F := F)
  have hcomp_bcf (m : ℕ) : CompleteSpace
      (SliceDom a b →ᵇ ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ SliceDom a b) ℂ) := inferInstance
  have hcomp_lp (p : ℕ × ℕ × ℕ) : CompleteSpace (lp (fun _ : (Fin c → ℤ) × F ↦
      SliceDom a b →ᵇ ContinuousMultilinearMap ℝ (fun _ : Fin p.2.2 ↦ SliceDom a b) ℂ) ∞) :=
    let _ := hcomp_bcf p.2.2; lp.completeSpace
  have hcomp_pi : CompleteSpace (∀ p : ℕ × ℕ × ℕ, lp (fun _ : (Fin c → ℤ) × F ↦
      SliceDom a b →ᵇ ContinuousMultilinearMap ℝ (fun _ : Fin p.2.2 ↦ SliceDom a b) ℂ) ∞) :=
    Pi.complete _
  obtain ⟨g, hg⟩ := CompleteSpace.complete (hl.map huni.uniformContinuous)
  have hslice_tend (k₁ k₂ m : ℕ) (n : Fin c → ℤ) (u : F) :
      TendstoUniformly (fun f : ElementarySchwartz a b c F ↦ ⇑(sliceWeightedBCF k₁ k₂ m n u f))
        (g (k₁, k₂, m) (n, u)) l :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1
      (((lp.evalCLM ℂ (fun _ : (Fin c → ℤ) × F ↦ SliceDom a b →ᵇ
        ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ SliceDom a b) ℂ) ∞ (n, u)).continuous.tendsto
          _).comp (tendsto_pi_nhds.1 hg (k₁, k₂, m)))
  have hderiv (m : ℕ) (n : Fin c → ℤ) (u : F) :
      TendstoUniformly (fun f : ElementarySchwartz a b c F ↦ iteratedFDeriv ℝ m (elemSlice f n u))
        (g (0, 0, m) (n, u)) l :=
    (tendstoUniformly_congr (Eventually.of_forall fun f ↦ by
      ext z v; change ((‖z.1‖ ^ 0 * intVecWeight n ^ 0) •
        iteratedFDeriv ℝ m (elemSlice f n u) z) v = _; simp)).1 (hslice_tend 0 0 m n u)
  let h : (Fin c → ℤ) → F → SliceDom a b → ℂ := fun n u z ↦ (g (0, 0, 0) (n, u) z).curry0
  have hlim (n : Fin c → ℤ) (u : F) (z : SliceDom a b) :
      Tendsto (fun f : ElementarySchwartz a b c F ↦ elemSlice f n u z) l (𝓝 (h n u z)) := by
    simpa [Function.comp_def, h] using
      ((continuousMultilinearCurryFin0 ℝ (SliceDom a b) ℂ).continuous.tendsto _).comp
        ((hderiv 0 n u).tendsto_at z)
  have hper (n : Fin c → ℤ) (u : F) (x : EuclideanSpace ℝ (Fin a)) (t : Fin b → ℝ)
      (k : Fin b → ℤ) : h n u (x, t + fun j ↦ (k j : ℝ)) = h n u (x, t) := by
    have ht : (fun j : Fin b ↦ (((t + fun j ↦ (k j : ℝ)) j : ℝ) : UnitAddCircle)) =
        fun j : Fin b ↦ (t j : UnitAddCircle) :=
      (TauCeti.UnitAddTorus.coe_eq_coe_iff.2 ⟨k, rfl⟩).symm
    have heq : (fun f : ElementarySchwartz a b c F ↦ elemSlice f n u (x, t + fun j ↦ (k j : ℝ))) =
        fun f : ElementarySchwartz a b c F ↦ elemSlice f n u (x, t) := by
      funext f; simp only [elemSlice_apply, ht]
    exact tendsto_nhds_unique (heq ▸ hlim n u (x, t + fun j ↦ (k j : ℝ))) (hlim n u (x, t))
  let f₀Fun : ElementaryAbelian a b c F → ℂ :=
    fun p ↦ h p.2.2.1 p.2.2.2 (p.1, fun j ↦ (p.2.1 j).out)
  have hslice_eq (n : Fin c → ℤ) (u : F) : elemSlice f₀Fun n u = h n u := by
    funext ⟨x, t⟩; simp only [elemSlice_apply, f₀Fun]
    have hcoe : (fun j : Fin b ↦ (t j : UnitAddCircle)) =
        fun j : Fin b ↦ (((t j : UnitAddCircle)).out : UnitAddCircle) := by ext j; simp
    obtain ⟨k, hk⟩ := TauCeti.UnitAddTorus.coe_eq_coe_iff.1 hcoe; rw [hk, hper]
  have hp (n : Fin c → ℤ) (u : F) :
      HasFTaylorSeriesUpTo (⊤ : ℕ∞) (elemSlice f₀Fun n u) fun z m ↦ g (0, 0, m) (n, u) z := by
    rw [hslice_eq]
    exact .of_tendstoLocallyUniformly (fun f ↦ (f.smooth n u ⊤).ftaylorSeries)
      (fun m _ ↦ (hderiv m n u).tendstoLocallyUniformly) (hlim n u)
  have hweight (k₁ k₂ m : ℕ) (n : Fin c → ℤ) (u : F) (z : SliceDom a b) :
      (‖z.1‖ ^ k₁ * intVecWeight n ^ k₂) • iteratedFDeriv ℝ m (elemSlice f₀Fun n u) z =
        g (k₁, k₂, m) (n, u) z := by
    rw [← (hp n u).eq_iteratedFDeriv (mod_cast le_top) z]
    exact tendsto_nhds_unique
      (((hderiv m n u).tendsto_at z).const_smul (‖z.1‖ ^ k₁ * intVecWeight n ^ k₂))
      ((hslice_tend k₁ k₂ m n u).tendsto_at z)
  let f₀ : ElementarySchwartz a b c F :=
    { toFun := f₀Fun, smooth' := fun n u ↦ (hp n u).contDiff
      decay' := fun k₁ k₂ m ↦ ⟨‖g (k₁, k₂, m)‖, fun x t n u ↦ by
        have h3 := ((g (k₁, k₂, m) (n, u)).norm_coe_le_norm (x, t)).trans
          (lp.norm_apply_le_norm (by simp) (g (k₁, k₂, m)) (n, u))
        rwa [← hweight k₁ k₂ m n u (x, t), norm_smul,
          Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) _)
            (pow_nonneg (intVecWeight_nonneg _) _))] at h3⟩ }
  exact ⟨f₀, huni.isInducing.tendsto_nhds_iff.2 <| (funext fun ⟨k₁, k₂, m⟩ ↦ lp.ext <|
    funext fun ⟨n, u⟩ ↦ by ext z : 1; exact hweight k₁ k₂ m n u z : weightedJetPiLM f₀ = g) ▸ hg⟩

/-- `ElementarySchwartz a b c F` is a complex Fréchet space. -/
theorem isFrechetSpace : IsFrechetSpace ℂ (ElementarySchwartz a b c F) :=
  IsFrechetSpace.of_withSeminorms withSeminorms

end Completeness

/-! ### Explicit Hermite–Fourier–discrete basis and polynomial seminorm bounds -/

section BasisElem

variable {a b c : ℕ} {F : Type*}

/-- Combined polynomial weight `(1 + ∑ α_i) * intVecWeight β * intVecWeight n` for basis indices. -/
def basisWeight (α : Fin a → ℕ) (β : Fin b → ℤ) (n : Fin c → ℤ) : ℝ :=
  (1 + ∑ i : Fin a, (α i : ℝ)) * intVecWeight β * intVecWeight n

/-- Every basis weight is at least `1`. -/
theorem one_le_basisWeight (α : Fin a → ℕ) (β : Fin b → ℤ) (n : Fin c → ℤ) :
    1 ≤ basisWeight α β n := by
  have hα : (1 : ℝ) ≤ 1 + ∑ i : Fin a, (α i : ℝ) := by
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ Nat.cast_nonneg (α := ℝ) (α i)]
  have hβ := one_le_intVecWeight β; have hn := one_le_intVecWeight n; unfold basisWeight
  calc (1 : ℝ) = 1 * 1 * 1 := by norm_num
    _ ≤ (1 + ∑ i : Fin a, (α i : ℝ)) * intVecWeight β * intVecWeight n :=
      mul_le_mul (mul_le_mul hα hβ zero_le_one (zero_le_one.trans hα)) hn zero_le_one
        (mul_nonneg (zero_le_one.trans hα) (zero_le_one.trans hβ))

/-- Every basis weight is strictly positive. -/
theorem basisWeight_pos (α : Fin a → ℕ) (β : Fin b → ℤ) (n : Fin c → ℤ) :
    0 < basisWeight α β n := zero_lt_one.trans_le (one_le_basisWeight α β n)

private theorem norm_iteratedFDeriv_hermite_mul_mFourier_le
    (α : Fin a → ℕ) (β : Fin b → ℤ) (k₁ m : ℕ) (x : EuclideanSpace ℝ (Fin a)) (t : Fin b → ℝ) :
    ‖x‖ ^ k₁ * ‖iteratedFDeriv ℝ m
      (fun z : SliceDom a b ↦ SchwartzMap.hermitePiSchwartz a α z.1 *
        UnitAddTorus.mFourier β fun j ↦ (z.2 j : UnitAddCircle)) (x, t)‖ ≤
      ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
        SchwartzMap.seminorm ℂ k₁ i (SchwartzMap.hermitePiSchwartz a α) *
          (2 * π * intVecWeight β) ^ (m - i) := by
  let f₁ := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin a)) (Fin b → ℝ)
  let f₂ := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin a)) (Fin b → ℝ)
  let ψ := SchwartzMap.hermitePiSchwartz a α
  let eβ : (Fin b → ℝ) → ℂ := fun y ↦ UnitAddTorus.mFourier β fun j ↦ (y j : UnitAddCircle)
  refine (mul_le_mul_of_nonneg_left
    (norm_iteratedFDeriv_mul_le ((ψ.smooth ⊤).comp f₁.contDiff)
      ((TauCeti.UnitAddTorus.contDiff_mFourier_coe β).comp f₂.contDiff) (x, t)
      (by exact_mod_cast le_top)) (pow_nonneg (norm_nonneg _) _)).trans ?_
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
  have h₁ : ‖iteratedFDeriv ℝ i (ψ ∘ f₁) (x, t)‖ ≤ ‖iteratedFDeriv ℝ i ψ x‖ :=
    (f₁.norm_iteratedFDeriv_comp_right_le (ψ.smooth ⊤) (x, t) (i := i)
      (WithTop.coe_le_coe.2 le_top)).trans (mul_le_of_le_one_right (norm_nonneg _)
        (pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ℝ _ _)))
  have h₂ : ‖iteratedFDeriv ℝ (m - i) (eβ ∘ f₂) (x, t)‖ ≤ (2 * π * intVecWeight β) ^ (m - i) := by
    have hcomp := (f₂.norm_iteratedFDeriv_comp_right_le
      (TauCeti.UnitAddTorus.contDiff_mFourier_coe β) (x, t) (i := m - i)
      (WithTop.coe_le_coe.2 le_top)).trans (mul_le_of_le_one_right (norm_nonneg _)
        (pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_snd_le ℝ _ _)))
    refine hcomp.trans ((TauCeti.UnitAddTorus.norm_iteratedFDeriv_mFourier_coe_le β (m - i) t).trans
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left ?_ (by positivity)) _))
    unfold intVecWeight
    have heq : ∑ j : Fin b, |(β j : ℝ)| = ∑ j : Fin b, (Int.natAbs (β j) : ℝ) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    linarith
  have hψs := ψ.le_seminorm ℂ k₁ i x
  have hβ0 : 0 ≤ (2 * π * intVecWeight β) ^ (m - i) :=
    pow_nonneg (mul_nonneg (by positivity) (intVecWeight_nonneg β)) _
  calc ‖x‖ ^ k₁ * ((m.choose i : ℝ) * ‖iteratedFDeriv ℝ i (ψ ∘ f₁) (x, t)‖ *
        ‖iteratedFDeriv ℝ (m - i) (eβ ∘ f₂) (x, t)‖)
      = (m.choose i : ℝ) * (‖x‖ ^ k₁ * ‖iteratedFDeriv ℝ i (ψ ∘ f₁) (x, t)‖) *
          ‖iteratedFDeriv ℝ (m - i) (eβ ∘ f₂) (x, t)‖ := by ring
    _ ≤ (m.choose i : ℝ) * (‖x‖ ^ k₁ * ‖iteratedFDeriv ℝ i ψ x‖) *
          (2 * π * intVecWeight β) ^ (m - i) := by gcongr
    _ ≤ (m.choose i : ℝ) * SchwartzMap.seminorm ℂ k₁ i ψ *
          (2 * π * intVecWeight β) ^ (m - i) := by gcongr

private theorem basisElem_decay_aux (α : Fin a → ℕ) (β : Fin b → ℤ) (n : Fin c → ℤ) (u : F)
    (k₁ k₂ m : ℕ) (x : EuclideanSpace ℝ (Fin a)) (t : Fin b → ℝ) (n' : Fin c → ℤ) (u' : F) :
    ‖x‖ ^ k₁ * intVecWeight n' ^ k₂ * ‖iteratedFDeriv ℝ m
      (elemSlice (fun p : ElementaryAbelian a b c F ↦
        @ite ℂ (p.2.2.1 = n ∧ p.2.2.2 = u) (Classical.propDecidable _)
          (SchwartzMap.hermitePiSchwartz a α p.1 * UnitAddTorus.mFourier β p.2.1) 0) n' u')
      (x, t)‖ ≤ intVecWeight n ^ k₂ * ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
        SchwartzMap.seminorm ℂ k₁ i (SchwartzMap.hermitePiSchwartz a α) *
          (2 * π * intVecWeight β) ^ (m - i) := by
  classical
  by_cases h : n' = n ∧ u' = u
  · rcases h with ⟨rfl, rfl⟩
    rw [show elemSlice (fun p : ElementaryAbelian a b c F ↦
        @ite ℂ (p.2.2.1 = n' ∧ p.2.2.2 = u') (Classical.propDecidable _)
          (SchwartzMap.hermitePiSchwartz a α p.1 * UnitAddTorus.mFourier β p.2.1) 0) n' u' =
        fun z : SliceDom a b ↦ SchwartzMap.hermitePiSchwartz a α z.1 *
          UnitAddTorus.mFourier β fun j ↦ (z.2 j : UnitAddCircle) from funext fun z ↦ by simp,
      mul_comm (‖x‖ ^ k₁), mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_hermite_mul_mFourier_le α β k₁ m x t)
      (pow_nonneg (intVecWeight_nonneg _) _)
  · rw [show elemSlice (fun p : ElementaryAbelian a b c F ↦
        @ite ℂ (p.2.2.1 = n ∧ p.2.2.2 = u) (Classical.propDecidable _)
          (SchwartzMap.hermitePiSchwartz a α p.1 * UnitAddTorus.mFourier β p.2.1) 0) n' u' =
        0 from funext fun z ↦ by simp [h], iteratedFDeriv_zero, Pi.zero_apply, norm_zero, mul_zero]
    exact mul_nonneg (pow_nonneg (intVecWeight_nonneg _) _) (Finset.sum_nonneg fun i _ ↦ by
      have := apply_nonneg (SchwartzMap.seminorm ℂ k₁ i) (SchwartzMap.hermitePiSchwartz a α)
      have := intVecWeight_nonneg β; positivity)

/-- Explicit countable basis element of `ElementarySchwartz a b c F`: product of the
multidimensional Hermite function `Ψ_α`, torus Fourier character `mFourier β`, and discrete
indicator at `(n, u)`. -/
noncomputable def basisElem (α : Fin a → ℕ) (β : Fin b → ℤ) (n : Fin c → ℤ) (u : F) :
    ElementarySchwartz a b c F where
  toFun p := @ite ℂ (p.2.2.1 = n ∧ p.2.2.2 = u) (Classical.propDecidable _)
    (SchwartzMap.hermitePiSchwartz a α p.1 * UnitAddTorus.mFourier β p.2.1) 0
  smooth' n' u' := by
    classical
    by_cases h : n' = n ∧ u' = u
    · rw [show elemSlice (fun p : ElementaryAbelian a b c F ↦
          @ite ℂ (p.2.2.1 = n ∧ p.2.2.2 = u) (Classical.propDecidable _)
            (SchwartzMap.hermitePiSchwartz a α p.1 * UnitAddTorus.mFourier β p.2.1) 0) n' u' =
          fun z : SliceDom a b ↦ SchwartzMap.hermitePiSchwartz a α z.1 *
            UnitAddTorus.mFourier β fun j ↦ (z.2 j : UnitAddCircle) from
          funext fun z ↦ by simp [h]]
      exact ((SchwartzMap.hermitePiSchwartz a α).smooth ⊤ |>.comp contDiff_fst).mul
        ((TauCeti.UnitAddTorus.contDiff_mFourier_coe β).comp contDiff_snd)
    · rw [show elemSlice (fun p : ElementaryAbelian a b c F ↦
          @ite ℂ (p.2.2.1 = n ∧ p.2.2.2 = u) (Classical.propDecidable _)
            (SchwartzMap.hermitePiSchwartz a α p.1 * UnitAddTorus.mFourier β p.2.1) 0) n' u' =
          0 from funext fun z ↦ by simp [h]]
      exact contDiff_const
  decay' k₁ k₂ m := by exact ⟨_, basisElem_decay_aux α β n u k₁ k₂ m⟩

@[simp] theorem basisElem_apply_self (α : Fin a → ℕ) (β : Fin b → ℤ) (n : Fin c → ℤ) (u : F)
    (x : EuclideanSpace ℝ (Fin a)) (τ : UnitAddTorus (Fin b)) :
    basisElem α β n u (x, τ, n, u) =
      SchwartzMap.hermitePiSchwartz a α x * UnitAddTorus.mFourier β τ := by
  change @ite ℂ (n = n ∧ u = u) (Classical.propDecidable _)
    (SchwartzMap.hermitePiSchwartz a α x * UnitAddTorus.mFourier β τ) 0 = _; simp
/-- Off its discrete support `(n, u)`, `basisElem α β n u` vanishes identically. -/
theorem basisElem_apply_of_ne (α : Fin a → ℕ) (β : Fin b → ℤ) (n : Fin c → ℤ) (u : F)
    (x : EuclideanSpace ℝ (Fin a)) (τ : UnitAddTorus (Fin b)) {n' : Fin c → ℤ} {u' : F}
    (h : ¬ (n' = n ∧ u' = u)) : basisElem α β n u (x, τ, n', u') = 0 := by
  change @ite ℂ (n' = n ∧ u' = u) (Classical.propDecidable _)
    (SchwartzMap.hermitePiSchwartz a α x * UnitAddTorus.mFourier β τ) 0 = 0; simp [h]
/-- Explicit pointwise evaluation of `basisElem` when `F` has decidable equality. -/
theorem basisElem_apply [DecidableEq F] (α : Fin a → ℕ) (β : Fin b → ℤ) (n : Fin c → ℤ) (u : F)
    (x : EuclideanSpace ℝ (Fin a)) (τ : UnitAddTorus (Fin b)) (n' : Fin c → ℤ) (u' : F) :
    basisElem α β n u (x, τ, n', u') =
      if n' = n ∧ u' = u then
        SchwartzMap.hermitePiSchwartz a α x * UnitAddTorus.mFourier β τ
      else 0 := by
  by_cases h : n' = n ∧ u' = u
  · rcases h with ⟨rfl, rfl⟩; simp
  · simp [basisElem_apply_of_ne α β n u x τ h, h]

/-- Polynomial growth of every Schwartz–Bruhat seminorm of `basisElem α β n u` in `basisWeight`. -/
theorem exists_seminorm_basisElem_le (a b c : ℕ) (F : Type*) (k₁ k₂ m : ℕ) :
    ∃ C > 0, ∃ N : ℕ, ∀ (α : Fin a → ℕ) (β : Fin b → ℤ) (n : Fin c → ℤ) (u : F),
      seminorm k₁ k₂ m (basisElem α β n u) ≤ C * basisWeight α β n ^ N := by
  choose Ch hCh Nh hH using fun i : ℕ ↦ SchwartzMap.exists_seminorm_hermitePiSchwartz_le a k₁ i
  let N : ℕ := max ((Finset.range (m + 1)).sup Nh) (max m k₂)
  let C : ℝ := ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * Ch i * (2 * π) ^ (m - i)
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun i _ ↦ by have := (hCh i).le; positivity
  refine ⟨C + 1, by positivity, N, fun α β n u ↦ ?_⟩
  have hsem : seminorm k₁ k₂ m (basisElem α β n u) ≤
      intVecWeight n ^ k₂ * ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
        SchwartzMap.seminorm ℂ k₁ i (SchwartzMap.hermitePiSchwartz a α) *
          (2 * π * intVecWeight β) ^ (m - i) :=
    seminorm_le_bound k₁ k₂ m _ (mul_nonneg (pow_nonneg (intVecWeight_nonneg _) _)
      (Finset.sum_nonneg fun i _ ↦ by
        have := apply_nonneg (SchwartzMap.seminorm ℂ k₁ i) (SchwartzMap.hermitePiSchwartz a α)
        have := intVecWeight_nonneg β; positivity)) (basisElem_decay_aux α β n u k₁ k₂ m)
  have hα1 : (1 : ℝ) ≤ 1 + ∑ i : Fin a, (α i : ℝ) := by
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ Nat.cast_nonneg (α := ℝ) (α i)]
  have hβ0 := intVecWeight_nonneg β; have hn0 := intVecWeight_nonneg n
  have hterm (i : ℕ) (hi : i ∈ Finset.range (m + 1)) :
      intVecWeight n ^ k₂ * ((m.choose i : ℝ) *
        SchwartzMap.seminorm ℂ k₁ i (SchwartzMap.hermitePiSchwartz a α) *
          (2 * π * intVecWeight β) ^ (m - i)) ≤
      ((m.choose i : ℝ) * Ch i * (2 * π) ^ (m - i)) * basisWeight α β n ^ N := by
    have hCi0 : 0 ≤ (m.choose i : ℝ) * Ch i * (2 * π) ^ (m - i) := by
      have := (hCh i).le; positivity
    have h1 : (1 + ∑ j : Fin a, (α j : ℝ)) ^ Nh i ≤ (1 + ∑ j : Fin a, (α j : ℝ)) ^ N :=
      pow_le_pow_right₀ hα1 ((Finset.le_sup (f := Nh) hi).trans (le_max_left _ _))
    have h2 : intVecWeight β ^ (m - i) ≤ intVecWeight β ^ N :=
      pow_le_pow_right₀ (one_le_intVecWeight β)
        ((Nat.sub_le m i).trans ((le_max_left m k₂).trans (le_max_right _ _)))
    have h3 : intVecWeight n ^ k₂ ≤ intVecWeight n ^ N :=
      pow_le_pow_right₀ (one_le_intVecWeight n) ((le_max_right m k₂).trans (le_max_right _ _))
    calc _ ≤ intVecWeight n ^ k₂ * ((m.choose i : ℝ) *
          (Ch i * (1 + ∑ j : Fin a, (α j : ℝ)) ^ Nh i) *
            ((2 * π) ^ (m - i) * intVecWeight β ^ (m - i))) := by
          rw [mul_pow]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hH i α) (Nat.cast_nonneg _))
            (mul_nonneg (by positivity) (pow_nonneg hβ0 _))) (pow_nonneg hn0 _)
      _ = ((m.choose i : ℝ) * Ch i * (2 * π) ^ (m - i)) *
            ((1 + ∑ j : Fin a, (α j : ℝ)) ^ Nh i * intVecWeight β ^ (m - i) *
              intVecWeight n ^ k₂) := by ring
      _ ≤ ((m.choose i : ℝ) * Ch i * (2 * π) ^ (m - i)) *
            ((1 + ∑ j : Fin a, (α j : ℝ)) ^ N * intVecWeight β ^ N * intVecWeight n ^ N) :=
          mul_le_mul_of_nonneg_left (mul_le_mul
            (mul_le_mul h1 h2 (pow_nonneg hβ0 _) (pow_nonneg (zero_le_one.trans hα1) _))
            h3 (pow_nonneg hn0 _)
            (mul_nonneg (pow_nonneg (zero_le_one.trans hα1) _) (pow_nonneg hβ0 _))) hCi0
      _ = ((m.choose i : ℝ) * Ch i * (2 * π) ^ (m - i)) * basisWeight α β n ^ N := by
          simp only [basisWeight, mul_pow]
  calc seminorm k₁ k₂ m (basisElem α β n u)
      ≤ ∑ i ∈ Finset.range (m + 1), intVecWeight n ^ k₂ * ((m.choose i : ℝ) *
          SchwartzMap.seminorm ℂ k₁ i (SchwartzMap.hermitePiSchwartz a α) *
            (2 * π * intVecWeight β) ^ (m - i)) := by rw [← Finset.mul_sum]; exact hsem
    _ ≤ ∑ i ∈ Finset.range (m + 1),
          ((m.choose i : ℝ) * Ch i * (2 * π) ^ (m - i)) * basisWeight α β n ^ N :=
        Finset.sum_le_sum hterm
    _ = C * basisWeight α β n ^ N := by rw [← Finset.sum_mul]
    _ ≤ (C + 1) * basisWeight α β n ^ N := by
        nlinarith [one_le_pow₀ (one_le_basisWeight α β n) (n := N)]

end BasisElem

/-! ### Torus Fourier modes and Hermite–Fourier–discrete coefficient functionals -/

section Coefficients

variable {a b c : ℕ} {F : Type*}

private theorem slice_mem_smoothFunctions (f : ElementarySchwartz a b c F)
    (x : EuclideanSpace ℝ (Fin a)) (n : Fin c → ℤ) (u : F) :
    (fun τ : UnitAddTorus (Fin b) ↦ f (x, τ, n, u)) ∈
      TauCeti.UnitAddTorus.smoothFunctions (Fin b) := by
  rw [TauCeti.UnitAddTorus.mem_smoothFunctions]
  exact (f.smooth n u ⊤).comp (contDiff_const.prodMk contDiff_id)

private noncomputable def torusModeFun (β : Fin b → ℤ) (n : Fin c → ℤ) (u : F)
    (f : ElementarySchwartz a b c F) (x : EuclideanSpace ℝ (Fin a)) : ℂ :=
  TauCeti.UnitAddTorus.mFourierCoeffₗ β
    ⟨fun τ ↦ f (x, τ, n, u), slice_mem_smoothFunctions f x n u⟩

private noncomputable def inlJetCLM (a b m : ℕ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ SliceDom a b) ℂ →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin a)) ℂ :=
  ContinuousMultilinearMap.compContinuousLinearMapL (F := ℂ)
    (fun _ : Fin m ↦ ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin a)) (Fin b → ℝ))

private theorem continuous_spatial_jet (f : ElementarySchwartz a b c F)
    (n : Fin c → ℤ) (u : F) (k : ℕ) :
    Continuous fun p : UnitAddTorus (Fin b) × EuclideanSpace ℝ (Fin a) ↦
      iteratedFDeriv ℝ k (fun x' ↦ f (x', p.1, n, u)) p.2 := by
  have hq : IsOpenQuotientMap fun p : (Fin b → ℝ) × EuclideanSpace ℝ (Fin a) ↦
      ((fun j ↦ (p.1 j : UnitAddCircle) : UnitAddTorus (Fin b)), p.2) :=
    TauCeti.UnitAddTorus.isOpenQuotientMap_coe.prodMap IsOpenQuotientMap.id
  rw [hq.isQuotientMap.continuous_iff]
  change Continuous fun p : (Fin b → ℝ) × EuclideanSpace ℝ (Fin a) ↦
    iteratedFDeriv ℝ k (fun x' ↦ f (x', fun j ↦ (p.1 j : UnitAddCircle), n, u)) p.2
  rw [show (fun p : (Fin b → ℝ) × EuclideanSpace ℝ (Fin a) ↦
      iteratedFDeriv ℝ k (fun x' ↦ f (x', fun j ↦ (p.1 j : UnitAddCircle), n, u)) p.2) =
      inlJetCLM a b k ∘ fun p ↦ iteratedFDeriv ℝ k (elemSlice f n u) (p.2, p.1) from
    funext fun ⟨t, x⟩ ↦ ((f.smooth n u ⊤).contDiffAt (x := (x, t))).iteratedFDeriv_prod_left k
      (mod_cast le_top)]
  exact (inlJetCLM a b k).continuous.comp
    (((f.smooth n u ⊤).continuous_iteratedFDeriv (mod_cast le_top)).comp continuous_swap)

private theorem contDiff_and_iteratedFDeriv_torusModeFun (β : Fin b → ℤ) (n : Fin c → ℤ) (u : F)
    (f : ElementarySchwartz a b c F) :
    ContDiff ℝ ∞ (torusModeFun β n u f) ∧ ∀ (m : ℕ) (x : EuclideanSpace ℝ (Fin a)),
      iteratedFDeriv ℝ m (torusModeFun β n u f) x =
        UnitAddTorus.mFourierCoeff (fun τ ↦ iteratedFDeriv ℝ m (fun x' ↦ f (x', τ, n, u)) x) β := by
  let g : UnitAddTorus (Fin b) → EuclideanSpace ℝ (Fin a) → ℂ :=
    fun τ x ↦ UnitAddTorus.mFourier (-β) τ • f (x, τ, n, u)
  have hfun : torusModeFun β n u f = fun x ↦ ∫ τ, g τ x := funext fun x ↦ by
    change TauCeti.UnitAddTorus.mFourierCoeffₗ β
      ⟨fun τ ↦ f (x, τ, n, u), slice_mem_smoothFunctions f x n u⟩ = _
    rw [TauCeti.UnitAddTorus.mFourierCoeffₗ_apply,
      TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  have hg_cd (τ : UnitAddTorus (Fin b)) : ContDiffOn ℝ ∞ (g τ) Set.univ := by
    obtain ⟨t, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe τ
    exact (((f.smooth n u ⊤).comp (contDiff_id.prodMk contDiff_const)).const_smul _).contDiffOn
  have hsmul (k : ℕ) (τ : UnitAddTorus (Fin b)) (x : EuclideanSpace ℝ (Fin a)) :
      iteratedFDeriv ℝ k (g τ) x =
        UnitAddTorus.mFourier (-β) τ • iteratedFDeriv ℝ k (fun x' ↦ f (x', τ, n, u)) x := by
    obtain ⟨t, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe τ
    exact iteratedFDeriv_const_smul_apply' (((f.smooth n u ⊤).comp
      (contDiff_id.prodMk contDiff_const)).contDiffAt.of_le (mod_cast le_top))
  have hg_jets (k : ℕ) : ContinuousOn (fun p : UnitAddTorus (Fin b) × EuclideanSpace ℝ (Fin a) ↦
      iteratedFDeriv ℝ k (g p.1) p.2) (Set.univ ×ˢ Set.univ) := by
    rw [show (fun p : UnitAddTorus (Fin b) × EuclideanSpace ℝ (Fin a) ↦
        iteratedFDeriv ℝ k (g p.1) p.2) = fun p ↦ UnitAddTorus.mFourier (-β) p.1 •
          iteratedFDeriv ℝ k (fun x' ↦ f (x', p.1, n, u)) p.2 from funext fun ⟨τ, x⟩ ↦ hsmul k τ x]
    exact (((UnitAddTorus.mFourier (-β)).continuous.comp continuous_fst).smul
      (continuous_spatial_jet f n u k)).continuousOn
  refine ⟨?_, fun m x ↦ ?_⟩
  · rw [hfun, ← contDiffOn_univ]
    exact TauCeti.contDiffOn_integral_of_continuous_jets isOpen_univ hg_cd hg_jets
  · rw [hfun, TauCeti.iteratedFDeriv_integral_of_continuous_jets isOpen_univ hg_cd hg_jets m
      (Set.mem_univ x), TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
    exact MeasureTheory.integral_congr_ae (.of_forall fun τ ↦ hsmul m τ x)

private theorem torusMode_decay_pointwise (β : Fin b → ℤ) (n : Fin c → ℤ) (u : F)
    (f : ElementarySchwartz a b c F) (k₁ k₂ m N₂ : ℕ) (x : EuclideanSpace ℝ (Fin a)) :
    intVecWeight β ^ N₂ * intVecWeight n ^ k₂ *
        (‖x‖ ^ k₁ * ‖iteratedFDeriv ℝ m (torusModeFun β n u f) x‖) ≤
      (2 * ((b : ℝ) + 1)) ^ N₂ * (seminorm k₁ k₂ m f + seminorm k₁ k₂ (N₂ + m) f) := by
  let w : ℝ := ‖x‖ ^ k₁ * intVecWeight n ^ k₂
  have hw0 := mul_nonneg (pow_nonneg (norm_nonneg x) k₁) (pow_nonneg (intVecWeight_nonneg n) k₂)
  let G : UnitAddTorus (Fin b) → ContinuousMultilinearMap ℝ
      (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin a)) ℂ :=
    fun τ ↦ (w : ℂ) • iteratedFDeriv ℝ m (fun x' ↦ f (x', τ, n, u)) x
  have hL : ‖inlJetCLM a b m‖ ≤ 1 := (inlJetCLM a b m).opNorm_le_bound zero_le_one fun g ↦ by
    rw [one_mul]; exact g.norm_compContinuous_linearIsometry_le
      fun _ ↦ LinearIsometry.inl ℝ (EuclideanSpace ℝ (Fin a)) (Fin b → ℝ)
  have hcdD : ContDiff ℝ ∞ (iteratedFDeriv ℝ m (elemSlice f n u)) :=
    (f.smooth n u ⊤).iteratedFDeriv_right (by simp)
  have hbase_eq : (fun y : Fin b → ℝ ↦
      iteratedFDeriv ℝ m (fun x' ↦ f (x', fun i ↦ (y i : UnitAddCircle), n, u)) x) =
      inlJetCLM a b m ∘ fun y : Fin b → ℝ ↦ iteratedFDeriv ℝ m (elemSlice f n u) (x, y) :=
    funext fun y ↦
      ((f.smooth n u ⊤).contDiffAt (x := (x, y))).iteratedFDeriv_prod_left m (mod_cast le_top)
  have hbase_smooth : ContDiff ℝ ∞ fun y : Fin b → ℝ ↦
      iteratedFDeriv ℝ m (fun x' ↦ f (x', fun i ↦ (y i : UnitAddCircle), n, u)) x := by
    rw [hbase_eq]
    exact (inlJetCLM a b m).contDiff.comp (hcdD.comp (contDiff_const.prodMk contDiff_id))
  have hG_smooth : ContDiff ℝ ∞ fun y : Fin b → ℝ ↦ G fun i ↦ (y i : UnitAddCircle) :=
    hbase_smooth.const_smul (w : ℂ)
  have hG_bound (j : ℕ) (t : Fin b → ℝ) :
      ‖iteratedFDeriv ℝ j (fun y : Fin b → ℝ ↦ G fun i ↦ (y i : UnitAddCircle)) t‖ ≤
        seminorm k₁ k₂ (j + m) f := by
    change ‖iteratedFDeriv ℝ j (fun y : Fin b → ℝ ↦ (w : ℂ) •
        iteratedFDeriv ℝ m (fun x' ↦ f (x', fun i ↦ (y i : UnitAddCircle), n, u)) x) t‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply' (hbase_smooth.contDiffAt.of_le (mod_cast le_top)),
      norm_smul, Complex.norm_real, Real.norm_of_nonneg hw0, hbase_eq]
    have hjet : ‖iteratedFDeriv ℝ j (inlJetCLM a b m ∘ fun y ↦
        iteratedFDeriv ℝ m (elemSlice f n u) (x, y)) t‖ ≤
        ‖iteratedFDeriv ℝ (j + m) (elemSlice f n u) (x, t)‖ :=
      calc _ ≤ ‖inlJetCLM a b m‖ *
              ‖iteratedFDeriv ℝ j (fun y ↦ iteratedFDeriv ℝ m (elemSlice f n u) (x, y)) t‖ :=
            (inlJetCLM a b m).norm_iteratedFDeriv_comp_left
              (hcdD.comp (contDiff_const.prodMk contDiff_id)).contDiffAt (mod_cast le_top)
        _ ≤ 1 * ‖iteratedFDeriv ℝ j (iteratedFDeriv ℝ m (elemSlice f n u)) (x, t)‖ :=
            mul_le_mul hL ((hcdD.contDiffAt (x := (x, t))).norm_iteratedFDeriv_prod_right_le j
              (mod_cast le_top)) (norm_nonneg _) zero_le_one
        _ = ‖iteratedFDeriv ℝ (j + m) (elemSlice f n u) (x, t)‖ := by
            rw [one_mul, TauCeti.norm_iteratedFDeriv_iteratedFDeriv]
    exact (mul_le_mul_of_nonneg_left hjet hw0).trans (le_seminorm k₁ k₂ (j + m) f x t n u)
  have hcoeff : ‖UnitAddTorus.mFourierCoeff G β‖ =
      w * ‖iteratedFDeriv ℝ m (torusModeFun β n u f) x‖ := by
    rw [(contDiff_and_iteratedFDeriv_torusModeFun β n u f).2 m x]
    change ‖UnitAddTorus.mFourierCoeff ((w : ℂ) •
      fun τ ↦ iteratedFDeriv ℝ m (fun x' ↦ f (x', τ, n, u)) x) β‖ = _
    rw [UnitAddTorus.mFourierCoeff_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hw0]
  have h0 : ‖UnitAddTorus.mFourierCoeff G β‖ ≤ seminorm k₁ k₂ m f := by
    simpa using TauCeti.UnitAddTorus.pow_mul_norm_mFourierCoeff_le (k := 0)
      (hG_smooth.of_le (mod_cast le_top)) (fun t ↦ by simpa using hG_bound 0 t) β
  have hN : ‖β‖ ^ N₂ * ‖UnitAddTorus.mFourierCoeff G β‖ ≤ seminorm k₁ k₂ (N₂ + m) f := by
    refine le_trans ?_ (TauCeti.UnitAddTorus.pow_mul_norm_mFourierCoeff_le (k := N₂)
      (hG_smooth.of_le (mod_cast le_top)) (hG_bound N₂) β)
    gcongr; nlinarith [Real.two_le_pi, norm_nonneg β]
  have hpow : (1 + ‖β‖) ^ N₂ ≤ 2 ^ N₂ * (1 + ‖β‖ ^ N₂) :=
    (add_pow_le zero_le_one (norm_nonneg β) N₂).trans (by
      rw [one_pow]; gcongr; exacts [one_le_two, Nat.sub_le N₂ 1])
  have hwβ : intVecWeight β ^ N₂ ≤ ((b : ℝ) + 1) ^ N₂ * (1 + ‖β‖) ^ N₂ := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (intVecWeight_nonneg β) (intVecWeight_le_mul_one_add_norm β) N₂
  calc intVecWeight β ^ N₂ * intVecWeight n ^ k₂ *
        (‖x‖ ^ k₁ * ‖iteratedFDeriv ℝ m (torusModeFun β n u f) x‖)
      = intVecWeight β ^ N₂ * ‖UnitAddTorus.mFourierCoeff G β‖ := by
        rw [hcoeff]; simp only [w]; ring
    _ ≤ (((b : ℝ) + 1) ^ N₂ * (2 ^ N₂ * (1 + ‖β‖ ^ N₂))) * ‖UnitAddTorus.mFourierCoeff G β‖ := by
        gcongr; exact hwβ.trans (mul_le_mul_of_nonneg_left hpow (by positivity))
    _ = (2 * ((b : ℝ) + 1)) ^ N₂ *
          (‖UnitAddTorus.mFourierCoeff G β‖ + ‖β‖ ^ N₂ * ‖UnitAddTorus.mFourierCoeff G β‖) := by
        rw [mul_pow]; ring
    _ ≤ (2 * ((b : ℝ) + 1)) ^ N₂ * (seminorm k₁ k₂ m f + seminorm k₁ k₂ (N₂ + m) f) := by gcongr

private noncomputable def torusModeSchwartz (β : Fin b → ℤ) (n : Fin c → ℤ) (u : F)
    (f : ElementarySchwartz a b c F) : 𝓢(EuclideanSpace ℝ (Fin a), ℂ) where
  toFun := torusModeFun β n u f
  smooth' := (contDiff_and_iteratedFDeriv_torusModeFun β n u f).1
  decay' k₁ m := ⟨2 * seminorm k₁ 0 m f, fun x ↦ by
    have h := torusMode_decay_pointwise β n u f k₁ 0 m 0 x
    simp only [pow_zero, one_mul, zero_add] at h; linarith⟩

/-- Continuous linear map extracting the `(β, n, u)` torus Fourier mode as a Euclidean Schwartz
function in `𝓢(EuclideanSpace ℝ (Fin a), ℂ)`. -/
@[no_expose]
noncomputable def torusModeCLM (β : Fin b → ℤ) (n : Fin c → ℤ) (u : F) :
    ElementarySchwartz a b c F →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin a), ℂ) := by
  let L : ElementarySchwartz a b c F →ₗ[ℂ] 𝓢(EuclideanSpace ℝ (Fin a), ℂ) :=
    { toFun := torusModeSchwartz β n u
      map_add' := fun f g ↦ by
        ext x; exact (TauCeti.UnitAddTorus.mFourierCoeffₗ β).map_add
          ⟨fun τ ↦ f (x, τ, n, u), slice_mem_smoothFunctions f x n u⟩
          ⟨fun τ ↦ g (x, τ, n, u), slice_mem_smoothFunctions g x n u⟩
      map_smul' := fun r f ↦ by
        ext x; exact (TauCeti.UnitAddTorus.mFourierCoeffₗ β).map_smul r
          ⟨fun τ ↦ f (x, τ, n, u), slice_mem_smoothFunctions f x n u⟩ }
  refine ContinuousLinearMap.mk L (WithSeminorms.continuous_of_isBounded withSeminorms
    (schwartz_withSeminorms ℂ (EuclideanSpace ℝ (Fin a)) ℂ) L fun ⟨k₁, m⟩ ↦ ⟨{(k₁, 0, m)}, 2,
      fun f ↦ ?_⟩)
  rw [Finset.sup_singleton]
  change SchwartzMap.seminorm ℂ k₁ m (torusModeSchwartz β n u f) ≤ 2 * seminorm k₁ 0 m f
  refine (torusModeSchwartz β n u f).seminorm_le_bound ℂ k₁ m
    (mul_nonneg zero_le_two (seminorm_nonneg k₁ 0 m f)) fun x ↦ ?_
  have h := torusMode_decay_pointwise β n u f k₁ 0 m 0 x
  simp only [pow_zero, one_mul, zero_add] at h
  change ‖x‖ ^ k₁ * ‖iteratedFDeriv ℝ m (torusModeFun β n u f) x‖ ≤ 2 * seminorm k₁ 0 m f; linarith

@[simp] theorem torusModeCLM_apply (β : Fin b → ℤ) (n : Fin c → ℤ) (u : F)
    (f : ElementarySchwartz a b c F) (x : EuclideanSpace ℝ (Fin a)) :
    torusModeCLM β n u f x = UnitAddTorus.mFourierCoeff (fun τ ↦ f (x, τ, n, u)) β :=
  TauCeti.UnitAddTorus.mFourierCoeffₗ_apply β
    ⟨fun τ ↦ f (x, τ, n, u), slice_mem_smoothFunctions f x n u⟩

/-- Rapid decay of every Euclidean Schwartz seminorm of `torusModeCLM β n u f` in `intVecWeight β`
and `intVecWeight n`. -/
theorem pow_mul_seminorm_torusModeCLM_le (β : Fin b → ℤ) (n : Fin c → ℤ) (u : F)
    (f : ElementarySchwartz a b c F) (k₁ k₂ m N₂ : ℕ) :
    intVecWeight β ^ N₂ * intVecWeight n ^ k₂ *
        SchwartzMap.seminorm ℂ k₁ m (torusModeCLM β n u f) ≤
      (2 * ((b : ℝ) + 1)) ^ N₂ * (seminorm k₁ k₂ m f + seminorm k₁ k₂ (N₂ + m) f) := by
  have hwpos := mul_pos (pow_pos (intVecWeight_pos β) N₂) (pow_pos (intVecWeight_pos n) k₂)
  rw [mul_comm, ← le_div_iff₀ hwpos]
  refine (torusModeCLM β n u f).seminorm_le_bound ℂ k₁ m (div_nonneg (mul_nonneg (by positivity)
    (add_nonneg (seminorm_nonneg k₁ k₂ m f) (seminorm_nonneg k₁ k₂ (N₂ + m) f))) hwpos.le)
    fun x ↦ ?_
  rw [le_div_iff₀ hwpos, mul_comm, show ⇑(torusModeCLM β n u f) = torusModeFun β n u f from
    funext fun y ↦ (torusModeCLM_apply β n u f y).trans (TauCeti.UnitAddTorus.mFourierCoeffₗ_apply
      β ⟨fun τ ↦ f (y, τ, n, u), slice_mem_smoothFunctions f y n u⟩).symm]
  exact torusMode_decay_pointwise β n u f k₁ k₂ m N₂ x

/-- The `(α, β, n, u)`-th continuous linear coefficient functional on `ElementarySchwartz a b c F`,
combining `SchwartzMap.hermiteCoeffCLM` and `TauCeti.UnitAddTorus.mFourierCoeffₗ`. -/
noncomputable def coeffCLM (α : Fin a → ℕ) (β : Fin b → ℤ) (n : Fin c → ℤ) (u : F) :
    ElementarySchwartz a b c F →L[ℂ] ℂ :=
  (SchwartzMap.hermiteCoeffCLM a α).comp (torusModeCLM β n u)

/-- Integral evaluation formula for `ElementarySchwartz.coeffCLM`. -/
@[simp] theorem coeffCLM_apply (α : Fin a → ℕ) (β : Fin b → ℤ) (n : Fin c → ℤ) (u : F)
    (f : ElementarySchwartz a b c F) :
    coeffCLM α β n u f = ∫ x : EuclideanSpace ℝ (Fin a),
      SchwartzMap.hermitePiSchwartz a α x *
        ∫ t : UnitAddTorus (Fin b), f (x, t, n, u) * star (UnitAddTorus.mFourier β t) := by
  simp only [coeffCLM, ContinuousLinearMap.comp_apply, SchwartzMap.hermiteCoeffCLM_apply,
    torusModeCLM_apply, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  congr 1 with x; congr 1; congr 1 with t
  rw [UnitAddTorus.mFourier_neg, smul_eq_mul, mul_comm, Complex.star_def]

/-- Biorthogonality of `coeffCLM` and `basisElem`. -/
theorem coeffCLM_basisElem [DecidableEq F] (α α' : Fin a → ℕ) (β β' : Fin b → ℤ)
    (n n' : Fin c → ℤ) (u u' : F) :
    coeffCLM α β n u (basisElem α' β' n' u') =
      if α = α' ∧ β = β' ∧ n = n' ∧ u = u' then 1 else 0 := by
  by_cases hnu : n = n' ∧ u = u'
  · rcases hnu with ⟨rfl, rfl⟩
    have hmode : torusModeCLM β n u (basisElem α' β' n u) =
        (if β = β' then (1 : ℂ) else 0) • SchwartzMap.hermitePiSchwartz a α' := by
      ext x; rw [torusModeCLM_apply, _root_.smul_apply, smul_eq_mul,
        show (fun τ : UnitAddTorus (Fin b) ↦ basisElem α' β' n u (x, τ, n, u)) =
          SchwartzMap.hermitePiSchwartz a α' x • ⇑(UnitAddTorus.mFourier β') from
          funext fun τ ↦ by simp [basisElem_apply_self],
        UnitAddTorus.mFourierCoeff_smul, TauCeti.UnitAddTorus.mFourierCoeff_mFourier]
      by_cases hβ : β = β'
      · subst hβ; simp
      · simp [hβ]
    rw [coeffCLM, ContinuousLinearMap.comp_apply, hmode, map_smul,
      SchwartzMap.hermiteCoeffCLM_hermitePiSchwartz]
    by_cases hα : α = α' <;> by_cases hβ : β = β' <;> simp [hα, hβ]
  · have hmode : torusModeCLM β n u (basisElem α' β' n' u') = 0 := by
      ext x; rw [torusModeCLM_apply, _root_.zero_apply,
        show (fun τ : UnitAddTorus (Fin b) ↦ basisElem α' β' n' u' (x, τ, n, u)) = 0 from
          funext fun τ ↦ basisElem_apply_of_ne α' β' n' u' x τ hnu,
        TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]; simp
    rw [coeffCLM, ContinuousLinearMap.comp_apply, hmode, map_zero]; simp [hnu]

/-- Rapid decay of `‖coeffCLM α β n u f‖` in `basisWeight α β n`, controlled uniformly by a
finite supremum of Schwartz–Bruhat seminorms of `f`. -/
theorem exists_pow_mul_norm_coeffCLM_le (a b c : ℕ) (F : Type*) (N : ℕ) :
    ∃ (s : Finset (ℕ × ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧
      ∀ (f : ElementarySchwartz a b c F) (α : Fin a → ℕ) (β : Fin b → ℤ)
        (n : Fin c → ℤ) (u : F),
        basisWeight α β n ^ N * ‖coeffCLM α β n u f‖ ≤ C * (s.sup seminormFamily) f := by
  classical
  obtain ⟨s₀, C₀, hC₀, hH⟩ := SchwartzMap.exists_pow_mul_norm_hermiteCoeffCLM_le a N
  let s : Finset (ℕ × ℕ × ℕ) := s₀.biUnion fun p ↦ {(p.1, N, p.2), (p.1, N, N + p.2)}
  let K : ℝ := 2 * (2 * ((b : ℝ) + 1)) ^ N
  refine ⟨s, C₀ * K, mul_nonneg hC₀ (by positivity), fun f α β n u ↦ ?_⟩
  have h1 := hH (torusModeCLM β n u f) α
  have hwpos := mul_pos (pow_pos (intVecWeight_pos β) N) (pow_pos (intVecWeight_pos n) N)
  have hsup : intVecWeight β ^ N * intVecWeight n ^ N *
      (s₀.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin a)) ℂ)) (torusModeCLM β n u f) ≤
      K * (s.sup seminormFamily) f := by
    rw [mul_comm, ← le_div_iff₀ hwpos]
    refine Seminorm.finset_sup_apply_le (div_nonneg
      (mul_nonneg (by positivity) (apply_nonneg _ f)) hwpos.le) fun p hp ↦ ?_
    rw [le_div_iff₀ hwpos, mul_comm]
    have hm1 : seminorm p.1 N p.2 f ≤ (s.sup seminormFamily) f :=
      (Finset.le_sup (f := seminormFamily) (b := (p.1, N, p.2))
        (Finset.mem_biUnion.2 ⟨p, hp, by simp⟩)) f
    have hm2 : seminorm p.1 N (N + p.2) f ≤ (s.sup seminormFamily) f :=
      (Finset.le_sup (f := seminormFamily) (b := (p.1, N, N + p.2))
        (Finset.mem_biUnion.2 ⟨p, hp, by simp⟩)) f
    calc intVecWeight β ^ N * intVecWeight n ^ N *
          schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin a)) ℂ p (torusModeCLM β n u f)
        ≤ (2 * ((b : ℝ) + 1)) ^ N * (seminorm p.1 N p.2 f + seminorm p.1 N (N + p.2) f) :=
          pow_mul_seminorm_torusModeCLM_le β n u f p.1 N p.2 N
      _ ≤ (2 * ((b : ℝ) + 1)) ^ N * ((s.sup seminormFamily) f + (s.sup seminormFamily) f) := by
          gcongr
      _ = K * (s.sup seminormFamily) f := by simp only [K]; ring
  calc basisWeight α β n ^ N * ‖coeffCLM α β n u f‖
      = (intVecWeight β ^ N * intVecWeight n ^ N) *
          ((1 + ∑ i : Fin a, (α i : ℝ)) ^ N * ‖SchwartzMap.hermiteCoeffCLM a α
            (torusModeCLM β n u f)‖) := by
        simp only [basisWeight, mul_pow, coeffCLM, ContinuousLinearMap.comp_apply]; ring
    _ ≤ (intVecWeight β ^ N * intVecWeight n ^ N) *
          (C₀ * (s₀.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin a)) ℂ))
            (torusModeCLM β n u f)) := mul_le_mul_of_nonneg_left h1 hwpos.le
    _ = C₀ * (intVecWeight β ^ N * intVecWeight n ^ N *
          (s₀.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin a)) ℂ))
            (torusModeCLM β n u f)) := by ring
    _ ≤ C₀ * (K * (s.sup seminormFamily) f) := mul_le_mul_of_nonneg_left hsup hC₀
    _ = (C₀ * K) * (s.sup seminormFamily) f := by ring

end Coefficients

/-! ### Unconditional basis expansion, nuclearity, Schwartz, and Montel properties -/

section NuclearityAndMontel

variable {a b c : ℕ} {F : Type*}

/-- Exponent guaranteeing summability of `(basisWeight α β n ^ basisExp a b c)⁻¹`. -/
def basisExp (a b c : ℕ) : ℕ := max (2 * a) (max (b + 1) (c + 1))

/-- Summability of `(basisWeight α β n ^ basisExp a b c)⁻¹` over `(α, β, n, u)` for finite `F`. -/
theorem summable_inv_basisWeight_pow (a b c : ℕ) (F : Type*) [Finite F] :
    Summable fun ι : (Fin a → ℕ) × (Fin b → ℤ) × (Fin c → ℤ) × F ↦
      (basisWeight ι.1 ι.2.1 ι.2.2.1 ^ basisExp a b c)⁻¹ := by
  have := Fintype.ofFinite F
  have hprod1 : Summable fun p : (Fin c → ℤ) × F ↦ (intVecWeight p.1 ^ (c + 1))⁻¹ * (1 : ℝ) :=
    (summable_inv_intVecWeight_pow c).mul_of_nonneg (hasSum_fintype _).summable
      (fun p ↦ inv_nonneg.2 (pow_nonneg (intVecWeight_nonneg p) _)) (fun _ ↦ zero_le_one)
  have hprod2 : Summable fun p : (Fin b → ℤ) × (Fin c → ℤ) × F ↦
      (intVecWeight p.1 ^ (b + 1))⁻¹ * ((intVecWeight p.2.1 ^ (c + 1))⁻¹ * (1 : ℝ)) :=
    (summable_inv_intVecWeight_pow b).mul_of_nonneg hprod1
      (fun p ↦ inv_nonneg.2 (pow_nonneg (intVecWeight_nonneg p) _))
      (fun p ↦ mul_nonneg (inv_nonneg.2 (pow_nonneg (intVecWeight_nonneg p.1) _)) zero_le_one)
  have hprod3 : Summable fun ι : (Fin a → ℕ) × (Fin b → ℤ) × (Fin c → ℤ) × F ↦
      ((1 + ∑ i : Fin a, (ι.1 i : ℝ)) ^ (2 * a))⁻¹ *
        ((intVecWeight ι.2.1 ^ (b + 1))⁻¹ * ((intVecWeight ι.2.2.1 ^ (c + 1))⁻¹ * (1 : ℝ))) :=
    (SchwartzMap.summable_inv_one_add_sum_pow a).mul_of_nonneg hprod2 (fun α ↦ by positivity)
      (fun p ↦ mul_nonneg (inv_nonneg.2 (pow_nonneg (intVecWeight_nonneg p.1) _))
        (mul_nonneg (inv_nonneg.2 (pow_nonneg (intVecWeight_nonneg p.2.1) _)) zero_le_one))
  refine hprod3.of_nonneg_of_le (fun ι ↦ inv_nonneg.2 (pow_nonneg (basisWeight_pos _ _ _).le _))
    fun ⟨α, β, n, u⟩ ↦ ?_
  have hα1 : (1 : ℝ) ≤ 1 + ∑ i : Fin a, (α i : ℝ) := by
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ Nat.cast_nonneg (α := ℝ) (α i)]
  have h1p : 0 < (1 + ∑ i : Fin a, (α i : ℝ)) ^ (2 * a) := pow_pos (zero_lt_one.trans_le hα1) _
  have h2p : 0 < intVecWeight β ^ (b + 1) := pow_pos (intVecWeight_pos β) _
  have h3p : 0 < intVecWeight n ^ (c + 1) := pow_pos (intVecWeight_pos n) _
  have h2' : 0 ≤ (intVecWeight β ^ basisExp a b c)⁻¹ :=
    inv_nonneg.2 (pow_nonneg (intVecWeight_nonneg β) _)
  have h3' : 0 ≤ (intVecWeight n ^ basisExp a b c)⁻¹ :=
    inv_nonneg.2 (pow_nonneg (intVecWeight_nonneg n) _)
  simp only [basisWeight, mul_pow, mul_inv, mul_one]; rw [mul_assoc]
  exact mul_le_mul (inv_anti₀ h1p (pow_le_pow_right₀ hα1 (le_max_left _ _)))
    (mul_le_mul (inv_anti₀ h2p (pow_le_pow_right₀ (one_le_intVecWeight β)
      ((le_max_left (b + 1) (c + 1)).trans (le_max_right (2 * a) _))))
      (inv_anti₀ h3p (pow_le_pow_right₀ (one_le_intVecWeight n)
        ((le_max_right (b + 1) (c + 1)).trans (le_max_right (2 * a) _))))
      h3' (inv_nonneg.2 h2p.le))
    (mul_nonneg h2' h3') (inv_nonneg.2 h1p.le)

/-- **Uniqueness of coefficients**: an elementary Schwartz function whose Hermite–Fourier–discrete
coefficients all vanish is identically zero. -/
theorem eq_zero_of_coeffCLM_eq_zero {f : ElementarySchwartz a b c F}
    (hf : ∀ α β n u, coeffCLM α β n u f = 0) : f = 0 := by
  ext ⟨x, τ, n, u⟩
  have hmode (β : Fin b → ℤ) : torusModeCLM β n u f = 0 :=
    (SchwartzMap.hasSum_hermite_expansion (torusModeCLM β n u f)).unique <| by
      rw [show (fun α : Fin a → ℕ ↦ SchwartzMap.hermiteCoeffCLM a α (torusModeCLM β n u f) •
          SchwartzMap.hermitePiSchwartz a α) = 0 from funext fun α ↦ by
        change coeffCLM α β n u f • SchwartzMap.hermitePiSchwartz a α = 0
        rw [hf α β n u, zero_smul]]
      exact hasSum_zero
  have hfc : (fun τ' : UnitAddTorus (Fin b) ↦ f (x, τ', n, u)) = 0 :=
    TauCeti.UnitAddTorus.eq_of_mFourierCoeff_eq (slice_mem_smoothFunctions f x n u)
      (Submodule.zero_mem _) fun β ↦ by
        have hx := DFunLike.congr_fun (hmode β) x
        rw [torusModeCLM_apply, _root_.zero_apply] at hx
        rw [hx, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]; simp
  exact congrFun hfc τ

/-- **Unconditional basis expansion in `ElementarySchwartz a b c F`**: every function `f` equals
the unconditionally convergent series `∑' (α, β, n, u), coeffCLM α β n u f • basisElem α β n u`. -/
theorem hasSum_basis_expansion [Finite F] (f : ElementarySchwartz a b c F) :
    HasSum (fun ι : (Fin a → ℕ) × (Fin b → ℤ) × (Fin c → ℤ) × F ↦
      coeffCLM ι.1 ι.2.1 ι.2.2.1 ι.2.2.2 f • basisElem ι.1 ι.2.1 ι.2.2.1 ι.2.2.2) f := by
  classical
  obtain ⟨g, hg⟩ : Summable fun ι : (Fin a → ℕ) × (Fin b → ℤ) × (Fin c → ℤ) × F ↦
      coeffCLM ι.1 ι.2.1 ι.2.2.1 ι.2.2.2 f • basisElem ι.1 ι.2.1 ι.2.2.1 ι.2.2.2 := by
    refine WithSeminorms.summable_of_summable_seminorm withSeminorms fun ⟨k₁, k₂, m⟩ ↦ ?_
    obtain ⟨C₁, hC₁, N₁, h1⟩ := exists_seminorm_basisElem_le a b c F k₁ k₂ m
    obtain ⟨s, C₂, hC₂, h2⟩ := exists_pow_mul_norm_coeffCLM_le a b c F (N₁ + basisExp a b c)
    set Q : ℝ := C₂ * (s.sup seminormFamily) f
    refine ((summable_inv_basisWeight_pow a b c F).mul_left (C₁ * Q)).of_nonneg_of_le
      (fun _ ↦ apply_nonneg _ _) fun ⟨α, β, n, u⟩ ↦ ?_
    set W : ℝ := basisWeight α β n; have hWpos : 0 < W := basisWeight_pos α β n
    have hc : ‖coeffCLM α β n u f‖ ≤ Q * (W ^ (N₁ + basisExp a b c))⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hWpos _), mul_comm]; exact h2 f α β n u
    rw [seminormFamily_apply, map_smul_eq_mul]
    calc ‖coeffCLM α β n u f‖ * seminorm k₁ k₂ m (basisElem α β n u)
        ≤ (Q * (W ^ (N₁ + basisExp a b c))⁻¹) * (C₁ * W ^ N₁) :=
          mul_le_mul hc (h1 α β n u) (apply_nonneg _ _) (by positivity)
      _ = (C₁ * Q) * (W ^ basisExp a b c)⁻¹ := by
          rw [pow_add, mul_inv]; have hWN : W ^ N₁ ≠ 0 := (pow_pos hWpos N₁).ne'; field_simp [hWN]
  have hcoeff_eq (α : Fin a → ℕ) (β : Fin b → ℤ) (n : Fin c → ℤ) (u : F) :
      coeffCLM α β n u g = coeffCLM α β n u f := by
    have hsum : HasSum (fun ι : (Fin a → ℕ) × (Fin b → ℤ) × (Fin c → ℤ) × F ↦
        coeffCLM ι.1 ι.2.1 ι.2.2.1 ι.2.2.2 f *
          if α = ι.1 ∧ β = ι.2.1 ∧ n = ι.2.2.1 ∧ u = ι.2.2.2 then (1 : ℂ) else 0)
        (coeffCLM α β n u g) :=
      ((coeffCLM α β n u).hasSum hg).congr_fun fun ⟨α', β', n', u'⟩ ↦ by
        rw [map_smul, coeffCLM_basisElem, smul_eq_mul]
    have hsingle : HasSum (fun ι : (Fin a → ℕ) × (Fin b → ℤ) × (Fin c → ℤ) × F ↦
        coeffCLM ι.1 ι.2.1 ι.2.2.1 ι.2.2.2 f *
          if α = ι.1 ∧ β = ι.2.1 ∧ n = ι.2.2.1 ∧ u = ι.2.2.2 then (1 : ℂ) else 0)
        (coeffCLM α β n u f) := by
      refine (hasSum_ite_eq (α, β, n, u) (coeffCLM α β n u f)).congr_fun fun ⟨α', β', n', u'⟩ ↦ ?_
      by_cases h : (α', β', n', u') = (α, β, n, u)
      · rcases Prod.mk.inj h with ⟨rfl, h1⟩; rcases Prod.mk.inj h1 with ⟨rfl, h2⟩
        rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩; simp
      · have h' : ¬ (α = α' ∧ β = β' ∧ n = n' ∧ u = u') := by
          rintro ⟨rfl, rfl, rfl, rfl⟩; exact h rfl
        simp [h, h']
    exact hsum.unique hsingle
  have heq : g = f := sub_eq_zero.1 <| eq_zero_of_coeffCLM_eq_zero fun α β n u ↦ by
    rw [map_sub, hcoeff_eq α β n u, sub_self]
  exact heq ▸ hg

private noncomputable def monotoneSeminorm (N : ℕ) : Seminorm ℂ (ElementarySchwartz a b c F) :=
  (Finset.Iic (N, N, N)).sup (seminormFamily (a := a) (b := b) (c := c) (F := F))

private theorem monotone_monotoneSeminorm :
    Monotone (monotoneSeminorm (a := a) (b := b) (c := c) (F := F)) :=
  fun _ _ h ↦ Finset.sup_mono
    (Finset.Iic_subset_Iic.2 (Prod.mk_le_mk.2 ⟨h, Prod.mk_le_mk.2 ⟨h, h⟩⟩))

private theorem withSeminorms_monotoneSeminorm :
    WithSeminorms (monotoneSeminorm (a := a) (b := b) (c := c) (F := F)) :=
  withSeminorms.congr
    (fun N ↦ ⟨Finset.Iic (N, N, N), 1, fun _ ↦ by rw [one_smul]; exact le_rfl⟩)
    fun ⟨k₁, k₂, m⟩ ↦ ⟨{max k₁ (max k₂ m)}, 1, fun f ↦ by
      rw [Finset.sup_singleton, one_smul]
      exact (Finset.le_sup (f := seminormFamily) (Finset.mem_Iic.2 (Prod.mk_le_mk.2
        ⟨le_max_left _ _, Prod.mk_le_mk.2 ⟨(le_max_left _ _).trans (le_max_right _ _),
          (le_max_right _ _).trans (le_max_right _ _)⟩⟩))) f⟩

/-- **Nuclearity of `ElementarySchwartz a b c F`**: the Schwartz–Bruhat space on every canonical
elementary abelian Lie group `ℝᵃ × (ℝ / ℤ)ᵇ × ℤᶜ × F` (`F` finite) is nuclear over `ℂ`. -/
theorem isNuclearSpace [Finite F] : IsNuclearSpace ℂ (ElementarySchwartz a b c F) := by
  classical
  have := Fintype.ofFinite F
  let Idx := (Fin a → ℕ) × (Fin b → ℤ) × (Fin c → ℤ) × F
  by_cases hfin : Finite Idx
  · let e : ElementarySchwartz a b c F →ₗ[ℂ] (Idx → ℂ) :=
      { toFun := fun f ι ↦ coeffCLM ι.1 ι.2.1 ι.2.2.1 ι.2.2.2 f
        map_add' := fun f g ↦ funext fun ι ↦ map_add _ f g
        map_smul' := fun r f ↦ funext fun ι ↦ map_smul _ r f }
    have : FiniteDimensional ℂ (ElementarySchwartz a b c F) :=
      FiniteDimensional.of_injective e fun f g h ↦ sub_eq_zero.1 <|
        eq_zero_of_coeffCLM_eq_zero fun α β n u ↦ by
          simpa [e, map_sub, sub_eq_zero] using congrFun h (α, β, n, u)
    exact IsNuclearSpace.of_finiteDimensional
  · have : Infinite Idx := not_finite_iff_infinite.1 hfin
    obtain ⟨dIdx⟩ := nonempty_denumerable Idx; let e : ℕ ≃ Idx := dIdx.eqv.symm
    let q := monotoneSeminorm (a := a) (b := b) (c := c) (F := F)
    refine IsNuclearSpace.of_withSeminorms withSeminorms_monotoneSeminorm
      monotone_monotoneSeminorm.directed_le fun N ↦ ?_
    choose Cp hCp Kp hpp using fun p : ℕ × ℕ × ℕ ↦
      exists_seminorm_basisElem_le a b c F p.1 p.2.1 p.2.2
    let K : ℕ := (Finset.Iic (N, N, N)).sup Kp
    let C₁ : ℝ := ∑ p ∈ Finset.Iic (N, N, N), Cp p
    have hqN_elem : ∀ ι : Idx,
        q N (basisElem ι.1 ι.2.1 ι.2.2.1 ι.2.2.2) ≤ C₁ * basisWeight ι.1 ι.2.1 ι.2.2.1 ^ K :=
      fun ι ↦ Seminorm.finset_sup_apply_le (mul_nonneg (Finset.sum_nonneg fun p _ ↦ (hCp p).le)
        (pow_nonneg (basisWeight_pos _ _ _).le K)) fun p hp ↦
          (hpp p ι.1 ι.2.1 ι.2.2.1 ι.2.2.2).trans <| (mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ (one_le_basisWeight _ _ _) (Finset.le_sup (f := Kp) hp))
            (hCp p).le).trans <| mul_le_mul_of_nonneg_right
              (Finset.single_le_sum (fun r _ ↦ (hCp r).le) hp)
              (pow_nonneg (basisWeight_pos _ _ _).le K)
    obtain ⟨s, C₂, hC₂, hdecay⟩ := exists_pow_mul_norm_coeffCLM_le a b c F (K + basisExp a b c)
    let M : ℕ := max N (s.sup fun p ↦ max p.1 (max p.2.1 p.2.2))
    have hle_NM : q N ≤ (1 : ℝ≥0) • q M := by
      rw [one_smul]; exact monotone_monotoneSeminorm (le_max_left _ _)
    have hs_le_M : s.sup seminormFamily ≤ q M :=
      Finset.sup_le fun p hp ↦ Finset.le_sup (f := seminormFamily) (Finset.mem_Iic.2 <| by
        have hsup := (Finset.le_sup (f := fun r : ℕ × ℕ × ℕ ↦ max r.1 (max r.2.1 r.2.2)) hp).trans
          (le_max_right N _)
        exact Prod.mk_le_mk.2 ⟨(le_max_left _ _).trans hsup, Prod.mk_le_mk.2
          ⟨((le_max_left _ _).trans (le_max_right _ _)).trans hsup,
            ((le_max_right _ _).trans (le_max_right _ _)).trans hsup⟩⟩)
    refine ⟨M, 1, hle_NM, ?_⟩
    have hbound : ∀ (ι : Idx) (f : ElementarySchwartz a b c F),
        ‖coeffCLM ι.1 ι.2.1 ι.2.2.1 ι.2.2.2 f‖ ≤
          (C₂ * (basisWeight ι.1 ι.2.1 ι.2.2.1 ^ (K + basisExp a b c))⁻¹) * q M f := fun ι f ↦ by
      set W : ℝ := basisWeight ι.1 ι.2.1 ι.2.2.1; have hWpos : 0 < W := basisWeight_pos _ _ _
      have hstep : W ^ (K + basisExp a b c) * ‖coeffCLM ι.1 ι.2.1 ι.2.2.1 ι.2.2.2 f‖ ≤
          C₂ * q M f :=
        (hdecay f ι.1 ι.2.1 ι.2.2.1 ι.2.2.2).trans (mul_le_mul_of_nonneg_left (hs_le_M f) hC₂)
      have h2 : ‖coeffCLM ι.1 ι.2.1 ι.2.2.1 ι.2.2.2 f‖ ≤ (C₂ * q M f) / W ^ (K + basisExp a b c) :=
        (le_div_iff₀ (pow_pos hWpos _)).2 (by rw [mul_comm]; exact hstep)
      exact h2.trans_eq (by rw [div_eq_mul_inv]; ring)
    let φ : ℕ → StrongDual ℂ (q M).LocalCompletion := fun k ↦
      (q M).localCompletionLift (coeffCLM (e k).1 (e k).2.1 (e k).2.2.1 (e k).2.2.2).toLinearMap
        (C₂ * (basisWeight (e k).1 (e k).2.1 (e k).2.2.1 ^ (K + basisExp a b c))⁻¹) (hbound (e k))
    let y : ℕ → (q N).LocalCompletion := fun k ↦
      (q N).toLocalCompletion (basisElem (e k).1 (e k).2.1 (e k).2.2.1 (e k).2.2.2)
    have hsum_φy : Summable fun k : ℕ ↦ ‖φ k‖ * ‖y k‖ := by
      refine (((summable_inv_basisWeight_pow a b c F).mul_left (C₁ * C₂)).comp_injective
        e.injective).of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
      set W : ℝ := basisWeight (e k).1 (e k).2.1 (e k).2.2.1
      have hWpos : 0 < W := basisWeight_pos _ _ _
      have hφk := (q M).norm_localCompletionLift_le
        (coeffCLM (e k).1 (e k).2.1 (e k).2.2.1 (e k).2.2.2).toLinearMap
        (C₂ * (W ^ (K + basisExp a b c))⁻¹) (by positivity) (hbound (e k))
      have hyk : ‖y k‖ ≤ C₁ * W ^ K := by
        simpa only [y, Seminorm.norm_toLocalCompletion] using hqN_elem (e k)
      calc ‖φ k‖ * ‖y k‖ ≤ (C₂ * (W ^ (K + basisExp a b c))⁻¹) * (C₁ * W ^ K) :=
            mul_le_mul hφk hyk (norm_nonneg _) (by positivity)
        _ = (C₁ * C₂) * (W ^ basisExp a b c)⁻¹ := by
            rw [pow_add, mul_inv]; have hWK : W ^ K ≠ 0 := (pow_pos hWpos K).ne'; field_simp [hWK]
    rw [TauCeti.mem_nuclearOperators_iff_exists_hasSum]; refine ⟨φ, y, hsum_φy, fun u ↦ ?_⟩
    let op : ℕ → (q M).LocalCompletion →L[ℂ] (q N).LocalCompletion := fun k ↦ (φ k).smulRight (y k)
    have hop_sum : Summable fun k ↦ ‖op k‖ := hsum_φy.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      fun k ↦ by simp [op, ContinuousLinearMap.norm_smulRight_apply]
    have hhas (v : (q M).LocalCompletion) : HasSum (fun k ↦ φ k v • y k) ((∑' k, op k) v) := by
      simpa only [ContinuousLinearMap.apply_apply, op, ContinuousLinearMap.smulRight_apply] using
        (ContinuousLinearMap.apply ℂ (q N).LocalCompletion v).hasSum hop_sum.of_norm.hasSum
    have hT_eq : ∑' k, op k = Seminorm.localLinking hle_NM := by
      ext v
      induction v using (q M).localCompletionInduction with
      | hclosed =>
        exact isClosed_eq (∑' k, op k).continuous (Seminorm.localLinking hle_NM).continuous
      | ih f =>
        let toLocN : ElementarySchwartz a b c F →L[ℂ] (q N).LocalCompletion :=
          ⟨(q N).toLocalCompletion, Seminorm.continuous_toLocalCompletion
            (withSeminorms_monotoneSeminorm.continuous_seminorm N)⟩
        have hhas_f : HasSum (fun k ↦ φ k ((q M).toLocalCompletion f) • y k)
            ((q N).toLocalCompletion f) :=
          ((e.hasSum_iff).2 (toLocN.hasSum (hasSum_basis_expansion f))).congr_fun fun k ↦ by
            simp only [Function.comp_apply, toLocN, ContinuousLinearMap.coe_mk', map_smul, φ, y,
              Seminorm.localCompletionLift_apply_toLocalCompletion, ContinuousLinearMap.coe_coe]
        rw [Seminorm.localLinking_apply_toLocalCompletion]
        exact (hhas ((q M).toLocalCompletion f)).unique hhas_f
    exact hT_eq ▸ hhas u

/-- `ElementarySchwartz a b c F` is a Schwartz locally convex space (`IsSchwartzSpace`) for every
finite type `F`. -/
theorem isSchwartzSpace [Finite F] : IsSchwartzSpace ℂ (ElementarySchwartz a b c F) :=
  let _ : IsNuclearSpace ℂ (ElementarySchwartz a b c F) := isNuclearSpace
  IsNuclearSpace.toIsSchwartzSpace

/-- **Montel property of `ElementarySchwartz a b c F`**: every closed von Neumann bounded subset
of `ElementarySchwartz a b c F` (`F` finite) is compact. -/
theorem isCompact_of_isClosed_isVonNBounded [Finite F]
    {K : Set (ElementarySchwartz a b c F)} (hK_closed : IsClosed K)
    (hK_bdd : Bornology.IsVonNBounded ℂ K) : IsCompact K :=
  let _ : IsFrechetSpace ℂ (ElementarySchwartz a b c F) := isFrechetSpace
  let _ : IsSchwartzSpace ℂ (ElementarySchwartz a b c F) := isSchwartzSpace
  IsSchwartzSpace.isCompact_of_isClosed_isVonNBounded hK_closed hK_bdd

end NuclearityAndMontel

/-! ### Bridge to Euclidean Schwartz space and concrete non-vacuity witnesses -/

section BridgeAndWitnesses

private theorem toSchwartz_fwd_eq {a : ℕ} (f : ElementarySchwartz a 0 0 PUnit) :
    (fun y : EuclideanSpace ℝ (Fin a) ↦ f (y, 0, 0, PUnit.unit)) =
      (elemSlice f 0 PUnit.unit) ∘
        ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin a)) (Fin 0 → ℝ) := funext fun y ↦ by
  simp only [Function.comp_apply, elemSlice_apply, ContinuousLinearMap.inl_apply]
  exact congrArg f (Prod.ext rfl (Prod.ext (Subsingleton.elim _ _) rfl))

private theorem toSchwartz_fwd_bound {a : ℕ} (f : ElementarySchwartz a 0 0 PUnit) (k m : ℕ)
    (x : EuclideanSpace ℝ (Fin a)) :
    ‖x‖ ^ k * ‖iteratedFDeriv ℝ m (fun y : EuclideanSpace ℝ (Fin a) ↦ f (y, 0, 0, PUnit.unit)) x‖ ≤
      seminorm k 0 m f := by
  let inl := ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin a)) (Fin 0 → ℝ)
  have hcomp : ‖iteratedFDeriv ℝ m ((elemSlice f 0 PUnit.unit) ∘ inl) x‖ ≤
      ‖iteratedFDeriv ℝ m (elemSlice f 0 PUnit.unit) (x, 0)‖ :=
    (inl.norm_iteratedFDeriv_comp_right_le (f.smooth 0 PUnit.unit ⊤) x (i := m)
      (WithTop.coe_le_coe.2 le_top)).trans (mul_le_of_le_one_right (norm_nonneg _)
        (pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_inl_le_one _ _ _)))
  rw [toSchwartz_fwd_eq f]
  refine (mul_le_mul_of_nonneg_left hcomp (pow_nonneg (norm_nonneg _) _)).trans ?_
  simpa only [pow_zero, mul_one] using le_seminorm k 0 m f x 0 0 PUnit.unit

private theorem toSchwartz_inv_bound {a : ℕ} (g : 𝓢(EuclideanSpace ℝ (Fin a), ℂ))
    (k₁ k₂ m : ℕ) (x : EuclideanSpace ℝ (Fin a)) (t : Fin 0 → ℝ) (n : Fin 0 → ℤ) (u : PUnit) :
    ‖x‖ ^ k₁ * intVecWeight n ^ k₂ *
        ‖iteratedFDeriv ℝ m (elemSlice (fun p : ElementaryAbelian a 0 0 PUnit ↦ g p.1) n u)
          (x, t)‖ ≤ SchwartzMap.seminorm ℂ k₁ m g := by
  let fst := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin a)) (Fin 0 → ℝ)
  have hcomp : ‖iteratedFDeriv ℝ m (⇑g ∘ fst) (x, t)‖ ≤ ‖iteratedFDeriv ℝ m g x‖ :=
    (fst.norm_iteratedFDeriv_comp_right_le (g.smooth ⊤) (x, t) (i := m)
      (WithTop.coe_le_coe.2 le_top)).trans (mul_le_of_le_one_right (norm_nonneg _)
        (pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ℝ _ _)))
  rw [show intVecWeight n = 1 by simp [intVecWeight], one_pow, mul_one]
  exact (mul_le_mul_of_nonneg_left hcomp (pow_nonneg (norm_nonneg _) _)).trans
    (g.le_seminorm ℂ k₁ m x)

/-- Canonical topological linear isomorphism
`ElementarySchwartz a 0 0 PUnit ≃L[ℂ] 𝓢(EuclideanSpace ℝ (Fin a), ℂ)`. -/
@[no_expose]
noncomputable def toSchwartzMapEquiv (a : ℕ) :
    ElementarySchwartz a 0 0 PUnit ≃L[ℂ] 𝓢(EuclideanSpace ℝ (Fin a), ℂ) := by
  let fwd : ElementarySchwartz a 0 0 PUnit →ₗ[ℂ] 𝓢(EuclideanSpace ℝ (Fin a), ℂ) :=
    { toFun := fun f ↦
        { toFun := fun x ↦ f (x, 0, 0, PUnit.unit)
          smooth' := by
            rw [toSchwartz_fwd_eq f]
            exact (f.smooth 0 PUnit.unit ⊤).comp
              (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin a)) (Fin 0 → ℝ)).contDiff
          decay' := fun k m ↦ ⟨seminorm k 0 m f, toSchwartz_fwd_bound f k m⟩ }
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let inv : 𝓢(EuclideanSpace ℝ (Fin a), ℂ) →ₗ[ℂ] ElementarySchwartz a 0 0 PUnit :=
    { toFun := fun g ↦
        { toFun := fun p ↦ g p.1
          smooth' := fun _ _ ↦ (g.smooth ⊤).comp
            (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin a)) (Fin 0 → ℝ)).contDiff
          decay' := fun k₁ k₂ m ↦ ⟨SchwartzMap.seminorm ℂ k₁ m g, toSchwartz_inv_bound g k₁ k₂ m⟩ }
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  refine ContinuousLinearEquiv.mk (LinearEquiv.ofLinearMap fwd inv (by ext g x; rfl) (by
    ext f ⟨x, τ, n, u⟩; change f (x, 0, 0, PUnit.unit) = f (x, τ, n, u)
    exact congrArg f (Prod.ext rfl (Prod.ext (Subsingleton.elim _ _)
      (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)))))) ?_ ?_
  · refine WithSeminorms.continuous_of_isBounded withSeminorms
      (schwartz_withSeminorms ℂ (EuclideanSpace ℝ (Fin a)) ℂ) fwd fun ⟨k, m⟩ ↦ ⟨{(k, 0, m)}, 1, ?_⟩
    intro f; rw [Finset.sup_singleton, one_smul]
    exact (fwd f).seminorm_le_bound ℂ k m (seminorm_nonneg k 0 m f) (toSchwartz_fwd_bound f k m)
  · refine WithSeminorms.continuous_of_isBounded (schwartz_withSeminorms ℂ _ ℂ) withSeminorms inv
      fun ⟨k₁, k₂, m⟩ ↦ ⟨{(k₁, m)}, 1, ?_⟩
    intro g; rw [Finset.sup_singleton, one_smul]
    exact seminorm_le_bound k₁ k₂ m (inv g) (apply_nonneg _ g) (toSchwartz_inv_bound g k₁ k₂ m)

@[simp] theorem toSchwartzMapEquiv_apply {a : ℕ} (f : ElementarySchwartz a 0 0 PUnit)
    (x : EuclideanSpace ℝ (Fin a)) : toSchwartzMapEquiv a f x = f (x, 0, 0, PUnit.unit) := by rfl
@[simp] theorem toSchwartzMapEquiv_symm_apply {a : ℕ} (g : 𝓢(EuclideanSpace ℝ (Fin a), ℂ))
    (p : ElementaryAbelian a 0 0 PUnit) : (toSchwartzMapEquiv a).symm g p = g p.1 := by rfl
/-- For any element `u : F`, the ground-state basis element `basisElem 0 0 0 u` is nonzero. -/
theorem basisElem_zero_ne_zero_of {a b c : ℕ} {F : Type*} (u : F) :
    basisElem (a := a) (b := b) (c := c) (F := F) 0 0 0 u ≠ 0 := by
  intro h; have h0 := DFunLike.congr_fun h (0, 0, 0, u)
  rw [basisElem_apply_self, zero_apply, UnitAddTorus.mFourier_zero,
    ContinuousMap.one_apply, mul_one, SchwartzMap.hermitePiSchwartz_apply] at h0
  have hprod : ∏ _i : Fin a, ((TauCeti.hermiteFunction 0 0 : ℝ) : ℂ) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun _ _ ↦ by
      rw [TauCeti.hermiteFunction_zero]; simp only [ne_eq, Complex.ofReal_eq_zero]; positivity
  exact hprod (by simpa using h0)
/-- Non-vacuity witness: `basisElem 0 0 0 0 ≠ 0` whenever `F` has `0`. -/
theorem basisElem_zero_ne_zero {a b c : ℕ} {F : Type*} [Zero F] :
    basisElem (a := a) (b := b) (c := c) (F := F) 0 0 0 0 ≠ 0 := basisElem_zero_ne_zero_of (0 : F)
/-- Non-vacuity witness: `ElementarySchwartz a b c F` is nontrivial whenever `F` is nonempty. -/
theorem nontrivial {a b c : ℕ} {F : Type*} [Nonempty F] :
    Nontrivial (ElementarySchwartz a b c F) :=
  let ⟨u⟩ := ‹Nonempty F›; ⟨⟨basisElem 0 0 0 u, 0, basisElem_zero_ne_zero_of u⟩⟩
/-- Concrete intended-domain witness on `ℝ × (ℝ / ℤ) × ℤ × (ℤ / 2ℤ)`: `ElementarySchwartz 1 1 1
(ZMod 2)` is a nontrivial nuclear Schwartz Fréchet space with nonzero ground-state basis element
`basisElem 0 0 0 0`. -/
theorem example_zmod2 :
    Nontrivial (ElementarySchwartz 1 1 1 (ZMod 2)) ∧
      basisElem (a := 1) (b := 1) (c := 1) (F := ZMod 2) 0 0 0 0 ≠ 0 ∧
      IsFrechetSpace ℂ (ElementarySchwartz 1 1 1 (ZMod 2)) ∧
      IsNuclearSpace ℂ (ElementarySchwartz 1 1 1 (ZMod 2)) ∧
      IsSchwartzSpace ℂ (ElementarySchwartz 1 1 1 (ZMod 2)) :=
  ⟨nontrivial, basisElem_zero_ne_zero, isFrechetSpace, isNuclearSpace, isSchwartzSpace⟩
end BridgeAndWitnesses
end ElementarySchwartz
end SchwartzBruhat

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv
public import TauCeti.MeasureTheory.Function.Lp.Multiplication

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.SpecialFunctions.Exp.Deriv

/-!
# Phase-Space Symplectic Form, Canonical Observables, and the Weyl Group

This module develops the Weyl representation on Schwartz space `𝓢(E, F)` and on `L²(E, K)` for
`E := EuclideanSpace ℝ (Fin d)`, together with canonical observables:

1. `PhaseSpace.sympForm`: standard symplectic form `σ((x, ξ), (y, η)) = ⟪x, η⟫_ℝ - ⟪y, ξ⟫_ℝ`.
2. `SchwartzMap.posOpCLM`, `SchwartzMap.momOpCLM`, `SchwartzMap.sympOpCLM`: canonical position,
   momentum, and symplectic operators with CCR and formal `L²` symmetry.
3. `SchwartzMap.weylOpFun`, `SchwartzMap.weylOpCLE`: projective Weyl representation on `𝓢(E, F)`
   with cocycle, conjugation of canonical observables, strong continuity, and directional slope
   differentiability at `0`.
4. `MeasureTheory.Lp.weylOpLp`: unitary Weyl representation on `Lp K 2 volume`.

## Main declarations

* `PhaseSpace.sympForm`, `PhaseSpace.sympForm_apply`, `PhaseSpace.sympForm_self`,
  `PhaseSpace.sympForm_skew`, `PhaseSpace.sympForm_add_left`, `PhaseSpace.sympForm_add_right`,
  `PhaseSpace.sympForm_smul_left`, `PhaseSpace.sympForm_smul_right`,
  `PhaseSpace.sympForm_neg_left`, `PhaseSpace.sympForm_neg_right`,
  `PhaseSpace.sympForm_zero_left`, `PhaseSpace.sympForm_zero_right`
* `SchwartzMap.posOpCLM`, `SchwartzMap.momOpCLM`, `SchwartzMap.sympOpCLM`,
  `SchwartzMap.posOpCLM_apply`, `SchwartzMap.momOpCLM_apply`, `SchwartzMap.sympOpCLM_apply`,
  `SchwartzMap.sympOpCLM_add`, `SchwartzMap.sympOpCLM_smul`, `SchwartzMap.sympOpCLM_neg`,
  `SchwartzMap.sympOpCLM_zero`, `SchwartzMap.sympOpCLM_single_zero`,
  `SchwartzMap.sympOpCLM_zero_single`, `SchwartzMap.sympOpCLM_eq_sum`,
  `SchwartzMap.posOpCLM_momOpCLM_comm`, `SchwartzMap.sympOpCLM_comm`,
  `SchwartzMap.integral_inner_posOpCLM`, `SchwartzMap.integral_inner_momOpCLM`,
  `SchwartzMap.integral_inner_sympOpCLM`
* `SchwartzMap.weylOpFun`, `SchwartzMap.weylOpFun_apply`, `SchwartzMap.weylOpCLE`,
  `SchwartzMap.weylOpCLE_apply`, `SchwartzMap.weylOpCLE_zero`, `SchwartzMap.weylOpCLE_symm`,
  `SchwartzMap.weylOpCLE_apply_weylOpCLE`, `SchwartzMap.weylOpCLE_postcompCLM`,
  `SchwartzMap.weylOpCLE_posOpCLM_weylOpCLE_neg`,
  `SchwartzMap.weylOpCLE_momOpCLM_weylOpCLE_neg`,
  `SchwartzMap.weylOpCLE_sympOpCLM_weylOpCLE_neg`, `SchwartzMap.continuous_weylOpCLE_apply`,
  `SchwartzMap.tendsto_slope_weylOpCLE_neg`, `SchwartzMap.weylOpCLE_neg_add_smul`
* `MeasureTheory.Lp.weylOpLp`, `MeasureTheory.Lp.coeFn_weylOpLp`,
  `MeasureTheory.Lp.weylOpLp_toLp`, `MeasureTheory.Lp.weylOpLp_zero`,
  `MeasureTheory.Lp.weylOpLp_symm`, `MeasureTheory.Lp.weylOpLp_apply_weylOpLp`
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped ComplexConjugate ContDiff ENNReal InnerProductSpace LineDeriv SchwartzMap

/-! ### 1. Symplectic form on phase space -/

namespace PhaseSpace

section SympForm

variable {d : ℕ}
local notation "Eucl" => EuclideanSpace ℝ (Fin d)

/-- The standard symplectic form `σ((x, ξ), (y, η)) = ⟪x, η⟫_ℝ - ⟪y, ξ⟫_ℝ` on
`EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)`. -/
def sympForm (z w : Eucl × Eucl) : ℝ := ⟪z.1, w.2⟫_ℝ - ⟪w.1, z.2⟫_ℝ

/-- Pointwise evaluation formula for `PhaseSpace.sympForm`. -/
@[grind =]
theorem sympForm_apply (z w : Eucl × Eucl) : sympForm z w = ⟪z.1, w.2⟫_ℝ - ⟪w.1, z.2⟫_ℝ := rfl

/-- The symplectic form vanishes on any diagonal pair `(z, z)`. -/
@[simp, grind =]
theorem sympForm_self (z : Eucl × Eucl) : sympForm z z = 0 := sub_self _

/-- Skew-symmetry of `PhaseSpace.sympForm`: `σ(z, w) = -σ(w, z)`. -/
theorem sympForm_skew (z w : Eucl × Eucl) : sympForm z w = -sympForm w z := (neg_sub _ _).symm

/-- Additivity of `PhaseSpace.sympForm` in the left argument. -/
@[simp, grind =]
theorem sympForm_add_left (z₁ z₂ w : Eucl × Eucl) :
    sympForm (z₁ + z₂) w = sympForm z₁ w + sympForm z₂ w := by
  simp only [sympForm_apply, Prod.fst_add, Prod.snd_add, inner_add_left, inner_add_right]; ring

/-- Additivity of `PhaseSpace.sympForm` in the right argument. -/
@[simp, grind =]
theorem sympForm_add_right (z w₁ w₂ : Eucl × Eucl) :
    sympForm z (w₁ + w₂) = sympForm z w₁ + sympForm z w₂ := by
  simp only [sympForm_apply, Prod.fst_add, Prod.snd_add, inner_add_left, inner_add_right]; ring

/-- Real homogeneity of `PhaseSpace.sympForm` in the left argument. -/
@[simp, grind =]
theorem sympForm_smul_left (c : ℝ) (z w : Eucl × Eucl) :
    sympForm (c • z) w = c * sympForm z w := by
  simp only [sympForm_apply, Prod.smul_fst, Prod.smul_snd, real_inner_smul_left,
    real_inner_smul_right]; ring

/-- Real homogeneity of `PhaseSpace.sympForm` in the right argument. -/
@[simp, grind =]
theorem sympForm_smul_right (c : ℝ) (z w : Eucl × Eucl) :
    sympForm z (c • w) = c * sympForm z w := by
  simp only [sympForm_apply, Prod.smul_fst, Prod.smul_snd, real_inner_smul_left,
    real_inner_smul_right]; ring

/-- Negation in the left argument of `PhaseSpace.sympForm`. -/
@[simp, grind =]
theorem sympForm_neg_left (z w : Eucl × Eucl) : sympForm (-z) w = -sympForm z w := by
  simp only [sympForm_apply, Prod.fst_neg, Prod.snd_neg, inner_neg_left, inner_neg_right]; ring

/-- Negation in the right argument of `PhaseSpace.sympForm`. -/
@[simp, grind =]
theorem sympForm_neg_right (z w : Eucl × Eucl) : sympForm z (-w) = -sympForm z w := by
  simp only [sympForm_apply, Prod.fst_neg, Prod.snd_neg, inner_neg_left, inner_neg_right]; ring

/-- Left vanishing of `PhaseSpace.sympForm` at `0`. -/
@[simp, grind =]
theorem sympForm_zero_left (w : Eucl × Eucl) : sympForm 0 w = 0 := by simp [sympForm_apply]

/-- Right vanishing of `PhaseSpace.sympForm` at `0`. -/
@[simp, grind =]
theorem sympForm_zero_right (z : Eucl × Eucl) : sympForm z 0 = 0 := by simp [sympForm_apply]

end SympForm

end PhaseSpace

/-! ### 2. Position, momentum, and symplectic operators on Schwartz space -/

namespace SchwartzMap

section CanonicalOperators

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
local notation "Eucl" => EuclideanSpace ℝ (Fin d)

private lemma hasTemperateGrowth_coord_complex (j : Fin d) :
    (fun y : Eucl ↦ (y j : ℂ)).HasTemperateGrowth :=
  Complex.hasTemperateGrowth_ofReal.comp (EuclideanSpace.proj j).hasTemperateGrowth

private lemma hasTemperateGrowth_inner_complex (ξ : Eucl) :
    (fun y : Eucl ↦ (⟪y, ξ⟫_ℝ : ℂ)).HasTemperateGrowth :=
  Complex.hasTemperateGrowth_ofReal.comp (Function.hasTemperateGrowth_inner_left ξ)

/-- The `j`-th position operator `(Q_j f)(y) = y_j f(y)` on `𝓢(EuclideanSpace ℝ (Fin d), F)`. -/
def posOpCLM (j : Fin d) : 𝓢(Eucl, F) →L[ℂ] 𝓢(Eucl, F) :=
  smulLeftCLM F (fun y : Eucl ↦ (y j : ℂ))

/-- The `j`-th momentum operator `(P_j f)(y) = -i ∂_{e_j} f(y)` on
`𝓢(EuclideanSpace ℝ (Fin d), F)`. -/
def momOpCLM (j : Fin d) : 𝓢(Eucl, F) →L[ℂ] 𝓢(Eucl, F) :=
  -Complex.I • LineDeriv.lineDerivOpCLM ℂ 𝓢(Eucl, F) (EuclideanSpace.single j (1 : ℝ))

/-- The symplectic canonical observable `σ(w, R) = w₁ · P - w₂ · Q` acting as
`-i ∂_{w₁} - ⟪·, w₂⟫_ℝ` on `𝓢(EuclideanSpace ℝ (Fin d), F)`. -/
def sympOpCLM (w : Eucl × Eucl) : 𝓢(Eucl, F) →L[ℂ] 𝓢(Eucl, F) :=
  -Complex.I • LineDeriv.lineDerivOpCLM ℂ 𝓢(Eucl, F) w.1 -
    smulLeftCLM F (fun y : Eucl ↦ (⟪y, w.2⟫_ℝ : ℂ))

/-- Pointwise evaluation of `SchwartzMap.posOpCLM`. -/
@[simp, grind =]
theorem posOpCLM_apply (j : Fin d) (f : 𝓢(Eucl, F)) (y : Eucl) :
    posOpCLM j f y = (y j : ℂ) • f y :=
  smulLeftCLM_apply_apply (hasTemperateGrowth_coord_complex j) f y

/-- Pointwise evaluation of `SchwartzMap.momOpCLM`. -/
@[simp, grind =]
theorem momOpCLM_apply (j : Fin d) (f : 𝓢(Eucl, F)) (y : Eucl) :
    momOpCLM j f y = -Complex.I • ∂_{EuclideanSpace.single j (1 : ℝ)} f y := rfl

/-- Pointwise evaluation of `SchwartzMap.sympOpCLM`. -/
@[simp, grind =]
theorem sympOpCLM_apply (w : Eucl × Eucl) (f : 𝓢(Eucl, F)) (y : Eucl) :
    sympOpCLM w f y = -Complex.I • ∂_{w.1} f y - (⟪y, w.2⟫_ℝ : ℂ) • f y := by
  change (-Complex.I • ∂_{w.1} f - smulLeftCLM F (fun y : Eucl ↦ (⟪y, w.2⟫_ℝ : ℂ)) f) y = _
  rw [sub_apply, smul_apply, smulLeftCLM_apply_apply (hasTemperateGrowth_inner_complex w.2) f y]

/-- Additivity of `SchwartzMap.sympOpCLM` in `w`. -/
@[simp, grind =]
theorem sympOpCLM_add (w₁ w₂ : Eucl × Eucl) :
    sympOpCLM (F := F) (w₁ + w₂) = sympOpCLM w₁ + sympOpCLM w₂ := by
  ext f y; simp only [add_apply, sympOpCLM_apply, Prod.fst_add, Prod.snd_add,
    LineDeriv.lineDerivOp_left_add, smul_add, inner_add_right, Complex.ofReal_add, add_smul]; abel

/-- Real homogeneity of `SchwartzMap.sympOpCLM` in `w`. -/
@[simp, grind =]
theorem sympOpCLM_smul (c : ℝ) (w : Eucl × Eucl) :
    sympOpCLM (F := F) (c • w) = c • sympOpCLM w := by
  ext f y; simp only [smul_apply, sympOpCLM_apply, Prod.smul_fst, Prod.smul_snd,
    LineDeriv.lineDerivOp_left_smul, real_inner_smul_right, Complex.ofReal_mul,
    RCLike.real_smul_eq_coe_smul (K := ℂ), smul_sub, smul_smul]; congr 2; ring

/-- Negation of `w` in `SchwartzMap.sympOpCLM`. -/
@[simp, grind =]
theorem sympOpCLM_neg (w : Eucl × Eucl) : sympOpCLM (F := F) (-w) = -sympOpCLM w := by
  ext f y; simp only [neg_apply, sympOpCLM_apply, Prod.fst_neg, Prod.snd_neg,
    LineDeriv.lineDerivOp_left_neg, smul_neg, inner_neg_right, Complex.ofReal_neg, neg_smul]; abel

/-- Vanishing of `SchwartzMap.sympOpCLM` at `0`. -/
@[simp, grind =]
theorem sympOpCLM_zero : sympOpCLM (F := F) (0 : Eucl × Eucl) = 0 := by ext f y; simp

/-- Evaluating `SchwartzMap.sympOpCLM` on `(e_j, 0)` yields `momOpCLM j`. -/
@[simp, grind =]
theorem sympOpCLM_single_zero (j : Fin d) :
    sympOpCLM (F := F) (EuclideanSpace.single j (1 : ℝ), 0) = momOpCLM j := by ext f y; simp

/-- Evaluating `SchwartzMap.sympOpCLM` on `(0, e_j)` yields `-posOpCLM j`. -/
@[simp, grind =]
theorem sympOpCLM_zero_single (j : Fin d) :
    sympOpCLM (F := F) (0, EuclideanSpace.single j (1 : ℝ)) = -posOpCLM j := by
  ext f y; simp [EuclideanSpace.inner_single_right]

/-- Basis expansion of `SchwartzMap.sympOpCLM w` in terms of `momOpCLM j` and `posOpCLM j`. -/
theorem sympOpCLM_eq_sum (w : Eucl × Eucl) (f : 𝓢(Eucl, F)) :
    sympOpCLM w f =
      ∑ j : Fin d, (w.1 j : ℂ) • momOpCLM j f - ∑ j : Fin d, (w.2 j : ℂ) • posOpCLM j f := by
  have hw₁ : w.1 = ∑ j : Fin d, w.1 j • EuclideanSpace.single j (1 : ℝ) := by
    simpa [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr w.1).symm
  ext y
  simp only [sympOpCLM_apply, sub_apply, sum_apply, smul_apply, momOpCLM_apply, posOpCLM_apply]
  have h1 : -Complex.I • ∂_{w.1} f y =
      ∑ j : Fin d, (w.1 j : ℂ) • (-Complex.I • ∂_{EuclideanSpace.single j (1 : ℝ)} f y) := by
    conv_lhs => rw [hw₁]
    simp only [LineDeriv.lineDerivOp_left_sum, sum_apply, LineDeriv.lineDerivOp_left_smul,
      smul_apply, Finset.smul_sum, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
    simp_rw [mul_comm]; rfl
  have h2 : (⟪y, w.2⟫_ℝ : ℂ) • f y = ∑ j : Fin d, (w.2 j : ℂ) • ((y j : ℂ) • f y) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Complex.ofReal_sum,
      Complex.ofReal_mul, Finset.sum_smul, smul_smul]
  rw [h1, h2]

private lemma lineDerivOp_smulLeftCLM_inner_complex (v ξ : Eucl) (f : 𝓢(Eucl, F)) :
    ∂_{v} (smulLeftCLM F (fun y : Eucl ↦ (⟪y, ξ⟫_ℝ : ℂ)) f) =
      smulLeftCLM F (fun y : Eucl ↦ (⟪y, ξ⟫_ℝ : ℂ)) (∂_{v} f) + (⟪v, ξ⟫_ℝ : ℂ) • f := by
  have hreal (g : 𝓢(Eucl, F)) : smulLeftCLM F (fun y : Eucl ↦ (⟪y, ξ⟫_ℝ : ℂ)) g =
      smulLeftCLM F (fun y : Eucl ↦ (innerSL ℝ ξ) y) g := by
    rw [← smulLeftCLM_ofReal ℂ (innerSL ℝ ξ).hasTemperateGrowth g]
    congr 2; ext y; simp [innerSL_apply_apply ℝ, real_inner_comm]
  rw [hreal f, lineDerivOp_smulLeftCLM_clm (innerSL ℝ ξ) f v, ← hreal (∂_{v} f),
    innerSL_apply_apply ℝ, real_inner_comm, RCLike.real_smul_eq_coe_smul (K := ℂ)]; rfl

/-- Canonical commutation relation `[σ(z, R), σ(w, R)] = i σ(z, w) I` on Schwartz space. -/
theorem sympOpCLM_comm (z w : Eucl × Eucl) (f : 𝓢(Eucl, F)) :
    sympOpCLM z (sympOpCLM w f) - sympOpCLM w (sympOpCLM z f) =
      (Complex.I * (PhaseSpace.sympForm z w : ℂ)) • f := by
  let M (ξ : Eucl) := smulLeftCLM F (fun y : Eucl ↦ (⟪y, ξ⟫_ℝ : ℂ))
  have hexp (u v : Eucl × Eucl) : sympOpCLM u (sympOpCLM v f) =
      (-Complex.I • ∂_{u.1} (-Complex.I • ∂_{v.1} f) + Complex.I • ∂_{u.1} (M v.2 f)) -
        (-Complex.I • M u.2 (∂_{v.1} f) - M u.2 (M v.2 f)) := by
    change (-Complex.I • ∂_{u.1} (-Complex.I • ∂_{v.1} f - M v.2 f) -
      M u.2 (-Complex.I • ∂_{v.1} f - M v.2 f)) = _
    simp only [sub_eq_add_neg, LineDeriv.lineDerivOp_add, LineDeriv.lineDerivOp_neg,
      LineDeriv.lineDerivOp_smul, map_add, map_neg, map_smul, smul_add, smul_neg, neg_smul]; abel
  have hDD : ∂_{z.1} (-Complex.I • ∂_{w.1} f) = ∂_{w.1} (-Complex.I • ∂_{z.1} f) := by
    simp only [LineDeriv.lineDerivOp_smul, lineDerivOp_comm f z.1 w.1]
  have hMM : M z.2 (M w.2 f) = M w.2 (M z.2 f) := by
    ext y; simp only [M, smulLeftCLM_apply_apply (hasTemperateGrowth_inner_complex _), smul_smul,
      mul_comm]
  rw [hexp z w, hexp w z, hDD, hMM, lineDerivOp_smulLeftCLM_inner_complex z.1 w.2 f,
    lineDerivOp_smulLeftCLM_inner_complex w.1 z.2 f]
  simp only [smul_add, smul_smul, neg_smul, PhaseSpace.sympForm_apply, Complex.ofReal_sub,
    mul_sub, sub_smul]; abel

/-- Canonical commutation relation `[Q_j, P_k] = i δ_{jk} I` on Schwartz space. -/
theorem posOpCLM_momOpCLM_comm (j k : Fin d) (f : 𝓢(Eucl, F)) :
    posOpCLM j (momOpCLM k f) - momOpCLM k (posOpCLM j f) =
      (if j = k then Complex.I else 0) • f := by
  have hcomm := sympOpCLM_comm (0, EuclideanSpace.single j (1 : ℝ))
    (EuclideanSpace.single k (1 : ℝ), 0) f
  simp only [sympOpCLM_zero_single, sympOpCLM_single_zero, neg_apply, map_neg, neg_sub_left,
    PhaseSpace.sympForm_apply, inner_zero_left, zero_sub, EuclideanSpace.inner_single_left,
    conj_trivial, one_mul, PiLp.single_apply, Complex.ofReal_neg, mul_neg] at hcomm
  have hcomm' := congrArg (- ·) hcomm
  simp only [neg_neg] at hcomm'; rw [add_comm, ← sub_eq_add_neg] at hcomm'
  by_cases hjk : j = k
  · subst hjk; simpa using hcomm'
  · simp only [hjk, Ne.symm hjk, ↓reduceIte, Complex.ofReal_zero, mul_zero, zero_smul,
      neg_zero] at hcomm' ⊢; exact hcomm'

end CanonicalOperators

section Symmetry

variable {d : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
local notation "Eucl" => EuclideanSpace ℝ (Fin d)

private def complexInnerBilin : K →L[ℝ] K →L[ℝ] ℂ :=
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun v ↦ ⟪u, v⟫_ℂ
          map_add' := fun v₁ v₂ ↦ inner_add_right u v₁ v₂
          map_smul' := fun r v ↦ by
            change ⟪u, r • v⟫_ℂ = r • ⟪u, v⟫_ℂ
            rw [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right]; rfl }
      map_add' := fun u₁ u₂ ↦ by ext v; exact inner_add_left u₁ u₂ v
      map_smul' := fun r u ↦ by
        ext v; change ⟪r • u, v⟫_ℂ = r • ⟪u, v⟫_ℂ
        rw [RCLike.real_smul_eq_coe_smul (K := ℂ) r u, inner_smul_left]
        simp [RCLike.real_smul_eq_coe_smul (K := ℂ)] }
    1 fun u v ↦ by simpa using norm_inner_le_norm u v

private lemma integrable_complexInner (f g : 𝓢(Eucl, K)) :
    Integrable (fun x ↦ ⟪f x, g x⟫_ℂ) :=
  (SchwartzMap.pairing (complexInnerBilin (K := K)) f g).integrable

/-- Formal symmetry of `SchwartzMap.posOpCLM` with respect to the `L²(E, K)` inner product. -/
theorem integral_inner_posOpCLM (j : Fin d) (f g : 𝓢(Eucl, K)) :
    ∫ x, ⟪f x, posOpCLM j g x⟫_ℂ = ∫ x, ⟪posOpCLM j f x, g x⟫_ℂ := by
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [posOpCLM_apply, inner_smul_right, inner_smul_left, Complex.conj_ofReal]

/-- Formal symmetry of `SchwartzMap.momOpCLM` with respect to the `L²(E, K)` inner product. -/
theorem integral_inner_momOpCLM (j : Fin d) (f g : 𝓢(Eucl, K)) :
    ∫ x, ⟪f x, momOpCLM j g x⟫_ℂ = ∫ x, ⟪momOpCLM j f x, g x⟫_ℂ := by
  have hibp := SchwartzMap.integral_bilinear_lineDerivOp_right_eq_neg_left
    (μ := (volume : Measure Eucl)) f g (complexInnerBilin (K := K))
    (EuclideanSpace.single j (1 : ℝ))
  change ∫ x, ⟪f x, (∂_{EuclideanSpace.single j (1 : ℝ)} g) x⟫_ℂ =
    -∫ x, ⟪(∂_{EuclideanSpace.single j (1 : ℝ)} f) x, g x⟫_ℂ at hibp
  calc ∫ x, ⟪f x, momOpCLM j g x⟫_ℂ
      = (-Complex.I) * ∫ x, ⟪f x, ∂_{EuclideanSpace.single j (1 : ℝ)} g x⟫_ℂ := by
        rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        simp only [momOpCLM_apply, inner_smul_right]
    _ = Complex.I * ∫ x, ⟪∂_{EuclideanSpace.single j (1 : ℝ)} f x, g x⟫_ℂ := by rw [hibp]; ring
    _ = ∫ x, ⟪momOpCLM j f x, g x⟫_ℂ := by
        rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        simp only [momOpCLM_apply, inner_smul_left, map_neg, Complex.conj_I, neg_neg]

/-- Formal symmetry of `SchwartzMap.sympOpCLM` with respect to the `L²(E, K)` inner product. -/
theorem integral_inner_sympOpCLM (w : Eucl × Eucl) (f g : 𝓢(Eucl, K)) :
    ∫ x, ⟪f x, sympOpCLM w g x⟫_ℂ = ∫ x, ⟪sympOpCLM w f x, g x⟫_ℂ := by
  have hibp := SchwartzMap.integral_bilinear_lineDerivOp_right_eq_neg_left
    (μ := (volume : Measure Eucl)) f g (complexInnerBilin (K := K)) w.1
  change ∫ x, ⟪f x, (∂_{w.1} g) x⟫_ℂ = -∫ x, ⟪(∂_{w.1} f) x, g x⟫_ℂ at hibp
  have hm : Integrable (fun x ↦ (⟪x, w.2⟫_ℝ : ℂ) * ⟪f x, g x⟫_ℂ) := by
    refine (integrable_complexInner f (smulLeftCLM K (fun y : Eucl ↦ (⟪y, w.2⟫_ℝ : ℂ)) g)).congr
      (Eventually.of_forall fun x ↦ ?_)
    simp only [smulLeftCLM_apply_apply (hasTemperateGrowth_inner_complex w.2), inner_smul_right]
  have h1 : ∫ x, ⟪f x, sympOpCLM w g x⟫_ℂ =
      (-Complex.I) * (∫ x, ⟪f x, ∂_{w.1} g x⟫_ℂ) - ∫ x, (⟪x, w.2⟫_ℝ : ℂ) * ⟪f x, g x⟫_ℂ := by
    rw [← integral_const_mul,
      ← integral_sub ((integrable_complexInner f (∂_{w.1} g)).const_mul _) hm]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [sympOpCLM_apply, inner_sub_right, inner_smul_right]
  have h2 : ∫ x, ⟪sympOpCLM w f x, g x⟫_ℂ =
      Complex.I * (∫ x, ⟪∂_{w.1} f x, g x⟫_ℂ) - ∫ x, (⟪x, w.2⟫_ℝ : ℂ) * ⟪f x, g x⟫_ℂ := by
    rw [← integral_const_mul,
      ← integral_sub ((integrable_complexInner (∂_{w.1} f) g).const_mul _) hm]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [sympOpCLM_apply, inner_sub_left, inner_smul_left, map_neg, Complex.conj_I, neg_neg,
      Complex.conj_ofReal]
  rw [h1, h2, hibp]; ring

end Symmetry

/-! ### 3. Weyl operators on Schwartz space -/

section WeylSchwartz

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
local notation "Eucl" => EuclideanSpace ℝ (Fin d)

/-- Pointwise Weyl operator formula
`(W_{(x, ξ)} f)(y) = exp (-i (⟪y, ξ⟫_ℝ + 2⁻¹ ⟪x, ξ⟫_ℝ)) • f (y + x)`. -/
def weylOpFun (z : Eucl × Eucl) (f : Eucl → F) (y : Eucl) : F :=
  Complex.exp (-Complex.I * ((⟪y, z.2⟫_ℝ + (2 : ℝ)⁻¹ * ⟪z.1, z.2⟫_ℝ : ℝ) : ℂ)) • f (y + z.1)

/-- Pointwise evaluation formula for `SchwartzMap.weylOpFun`. -/
theorem weylOpFun_apply (z : Eucl × Eucl) (f : Eucl → F) (y : Eucl) :
    weylOpFun z f y =
      Complex.exp (-Complex.I * ((⟪y, z.2⟫_ℝ + (2 : ℝ)⁻¹ * ⟪z.1, z.2⟫_ℝ : ℝ) : ℂ)) •
        f (y + z.1) := rfl

private lemma weylOpFun_zero (f : Eucl → F) : weylOpFun (0 : Eucl × Eucl) f = f := by
  ext y; simp [weylOpFun_apply]

private lemma weylOpFun_weylOpFun (z₁ z₂ : Eucl × Eucl) (f : Eucl → F) (y : Eucl) :
    weylOpFun z₁ (weylOpFun z₂ f) y =
      Complex.exp (-(Complex.I / 2) * (PhaseSpace.sympForm z₁ z₂ : ℂ)) •
        weylOpFun (z₁ + z₂) f y := by
  simp only [weylOpFun_apply, smul_smul, ← Complex.exp_add, Prod.fst_add, Prod.snd_add,
    add_assoc y z₁.1 z₂.1]
  congr 2; simp only [PhaseSpace.sympForm_apply, inner_add_left, inner_add_right,
    Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_inv,
    Complex.ofReal_ofNat]; ring

private lemma weylOpFun_neg_weylOpFun (z : Eucl × Eucl) (f : Eucl → F) (y : Eucl) :
    weylOpFun (-z) (weylOpFun z f) y = f y := by
  rw [weylOpFun_weylOpFun]; simp [weylOpFun_zero]

private lemma hasTemperateGrowth_weylPhase (z : Eucl × Eucl) :
    (fun y : Eucl ↦ Complex.exp (-Complex.I *
      ((⟪y, z.2⟫_ℝ + (2 : ℝ)⁻¹ * ⟪z.1, z.2⟫_ℝ : ℝ) : ℂ))).HasTemperateGrowth := by
  have h : (fun y : Eucl ↦
      Complex.exp (-Complex.I * ((⟪y, z.2⟫_ℝ + (2 : ℝ)⁻¹ * ⟪z.1, z.2⟫_ℝ : ℝ) : ℂ))) =
      fun y ↦ Complex.exp (((-(⟪y, z.2⟫_ℝ + (2 : ℝ)⁻¹ * ⟪z.1, z.2⟫_ℝ) : ℝ) : ℂ) *
        Complex.I) := by ext y; congr 1; push_cast; ring
  rw [h]; exact Complex.hasTemperateGrowth_exp_mul_I.comp (by fun_prop)

/-- The Weyl displacement operator `W_z` on Schwartz space `𝓢(EuclideanSpace ℝ (Fin d), F)` as a
continuous `ℂ`-linear equivalence. -/
def weylOpCLE (z : Eucl × Eucl) : 𝓢(Eucl, F) ≃L[ℂ] 𝓢(Eucl, F) :=
  let fwd := smulLeftCLM F (fun y : Eucl ↦
      Complex.exp (-Complex.I * ((⟪y, z.2⟫_ℝ + (2 : ℝ)⁻¹ * ⟪z.1, z.2⟫_ℝ : ℝ) : ℂ))) ∘L
    compSubConstCLM ℂ (-z.1)
  let bwd := smulLeftCLM F (fun y : Eucl ↦ Complex.exp (-Complex.I *
      ((⟪y, (-z).2⟫_ℝ + (2 : ℝ)⁻¹ * ⟪(-z).1, (-z).2⟫_ℝ : ℝ) : ℂ))) ∘L
    compSubConstCLM ℂ (-(-z).1)
  have hfwd : ∀ f, (⇑(fwd f) : Eucl → F) = weylOpFun z f := fun f ↦ by
    ext y; change (smulLeftCLM F _ (compSubConstCLM ℂ (-z.1) f)) y = _
    rw [smulLeftCLM_apply_apply (hasTemperateGrowth_weylPhase z), compSubConstCLM_apply,
      sub_neg_eq_add, weylOpFun_apply]
  have hbwd : ∀ f, (⇑(bwd f) : Eucl → F) = weylOpFun (-z) f := fun f ↦ by
    ext y; change (smulLeftCLM F _ (compSubConstCLM ℂ (-(-z).1) f)) y = _
    rw [smulLeftCLM_apply_apply (hasTemperateGrowth_weylPhase (-z)), compSubConstCLM_apply,
      sub_neg_eq_add, weylOpFun_apply]
  { toLinearEquiv :=
      { toFun := fwd, invFun := bwd, map_add' := fwd.map_add, map_smul' := fwd.map_smul
        left_inv := fun f ↦ ext fun y ↦ by
          change (bwd (fwd f)) y = f y; rw [hbwd, hfwd, weylOpFun_neg_weylOpFun]
        right_inv := fun f ↦ ext fun y ↦ by
          change (fwd (bwd f)) y = f y
          rw [hfwd, hbwd]; simpa using weylOpFun_neg_weylOpFun (-z) f y }
    continuous_toFun := fwd.continuous, continuous_invFun := bwd.continuous }

/-- Pointwise evaluation of `SchwartzMap.weylOpCLE`. -/
@[simp, grind =]
theorem weylOpCLE_apply (z : Eucl × Eucl) (f : 𝓢(Eucl, F)) (y : Eucl) :
    weylOpCLE z f y = weylOpFun z f y := by
  change (smulLeftCLM F (fun y : Eucl ↦
      Complex.exp (-Complex.I * ((⟪y, z.2⟫_ℝ + (2 : ℝ)⁻¹ * ⟪z.1, z.2⟫_ℝ : ℝ) : ℂ)))
    (compSubConstCLM ℂ (-z.1) f)) y = _
  rw [smulLeftCLM_apply_apply (hasTemperateGrowth_weylPhase z), compSubConstCLM_apply,
    sub_neg_eq_add, weylOpFun_apply]

/-- The Weyl operator at `0` is the identity equivalence on Schwartz space. -/
@[simp, grind =]
theorem weylOpCLE_zero :
    weylOpCLE (d := d) (F := F) 0 = ContinuousLinearEquiv.refl ℂ 𝓢(Eucl, F) := by
  ext f y; simp [weylOpFun_apply]

/-- Projective Weyl canonical commutation relation on Schwartz space:
`W_{z₁} (W_{z₂} f) = exp(-(i/2) σ(z₁, z₂)) W_{z₁ + z₂} f`. -/
@[simp, grind =]
theorem weylOpCLE_apply_weylOpCLE (z₁ z₂ : Eucl × Eucl) (f : 𝓢(Eucl, F)) :
    weylOpCLE z₁ (weylOpCLE z₂ f) =
      Complex.exp (-(Complex.I / 2) * (PhaseSpace.sympForm z₁ z₂ : ℂ)) •
        weylOpCLE (z₁ + z₂) f := by
  ext y; have h2 : (⇑(weylOpCLE z₂ f) : Eucl → F) = weylOpFun z₂ f := funext (weylOpCLE_apply z₂ f)
  simp only [weylOpCLE_apply, smul_apply]; rw [h2, weylOpFun_weylOpFun]

/-- The inverse of `weylOpCLE z` is `weylOpCLE (-z)`. -/
@[simp, grind =]
theorem weylOpCLE_symm (z : Eucl × Eucl) :
    (weylOpCLE (d := d) (F := F) z).symm = weylOpCLE (-z) := by
  refine ContinuousLinearEquiv.ext (funext fun f ↦ ?_)
  rw [ContinuousLinearEquiv.symm_apply_eq, weylOpCLE_apply_weylOpCLE]; simp

/-- `SchwartzMap.weylOpCLE` commutes with postcomposition by any continuous `ℂ`-linear map. -/
@[simp, grind =]
theorem weylOpCLE_postcompCLM {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    (z : Eucl × Eucl) (L : F →L[ℂ] G) (f : 𝓢(Eucl, F)) :
    (weylOpCLE z f).postcompCLM L = weylOpCLE z (f.postcompCLM L) := by
  ext y; simp [weylOpFun_apply, L.map_smul]

private lemma hasFDerivAt_inner_right (w u : Eucl) :
    HasFDerivAt (fun x : Eucl ↦ ⟪x, w⟫_ℝ) (innerSL ℝ w) u := by
  refine (innerSL ℝ w).hasFDerivAt.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)
  simp [innerSL_apply_apply ℝ, real_inner_comm]

private lemma lineDerivOp_weylOpCLE_neg (z : Eucl × Eucl) (v : Eucl) (f : 𝓢(Eucl, F)) :
    ∂_{v} (weylOpCLE (-z) f) =
      weylOpCLE (-z) (∂_{v} f) + (Complex.I * (⟪v, z.2⟫_ℝ : ℂ)) • weylOpCLE (-z) f := by
  ext u
  rw [lineDerivOp_apply_eq_fderiv, add_apply, smul_apply, weylOpCLE_apply, weylOpCLE_apply,
    weylOpFun_apply, weylOpFun_apply]
  let ψ : Eucl → ℂ := fun x ↦
    Complex.exp (-Complex.I * ((⟪x, (-z).2⟫_ℝ + (2 : ℝ)⁻¹ * ⟪(-z).1, (-z).2⟫_ℝ : ℝ) : ℂ))
  have h2 : HasFDerivAt (fun x : Eucl ↦
      -Complex.I * ((⟪x, (-z).2⟫_ℝ + (2 : ℝ)⁻¹ * ⟪(-z).1, (-z).2⟫_ℝ : ℝ) : ℂ))
      ((-Complex.I) • (Complex.ofRealCLM.comp (innerSL ℝ (-z).2))) u :=
    ((Complex.ofRealCLM.hasFDerivAt.comp u
      ((hasFDerivAt_inner_right (-z).2 u).add_const ((2 : ℝ)⁻¹ * ⟪(-z).1, (-z).2⟫_ℝ))).const_mul
      (-Complex.I)).congr_fderiv (by ext w; simp)
  have hf : HasFDerivAt (fun x : Eucl ↦ f (x + (-z).1)) (fderiv ℝ (⇑f) (u + (-z).1)) u :=
    ((f.differentiableAt (x := u + (-z).1)).hasFDerivAt.comp u
      ((hasFDerivAt_id u).add_const (-z).1)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have heq : (⇑(weylOpCLE (-z) f)) = ψ • (fun x : Eucl ↦ f (x + (-z).1)) := by
    ext x; simp [ψ, weylOpFun_apply]
  rw [heq, (h2.cexp.smul hf).fderiv]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, innerSL_apply_apply ℝ, Prod.snd_neg,
    inner_neg_left, Complex.ofReal_neg, mul_neg, smul_eq_mul, ← lineDerivOp_apply_eq_fderiv]
  rw [real_inner_comm z.2 v]
  congr 1
  rw [smul_smul]
  congr 1; ring

/-- Weyl conjugation of the symplectic canonical observable `SchwartzMap.sympOpCLM`:
`W_z σ(w, R) W_{-z} f = σ(w, R) f + σ(w, z) • f`. -/
theorem weylOpCLE_sympOpCLM_weylOpCLE_neg (z w : Eucl × Eucl) (f : 𝓢(Eucl, F)) :
    weylOpCLE z (sympOpCLM w (weylOpCLE (-z) f)) =
      sympOpCLM w f + (PhaseSpace.sympForm w z : ℂ) • f := by
  let M := smulLeftCLM F (fun y : Eucl ↦ (⟪y, w.2⟫_ℝ : ℂ))
  have hm : M (weylOpCLE (-z) f) =
      weylOpCLE (-z) (M f) + (⟪z.1, w.2⟫_ℝ : ℂ) • weylOpCLE (-z) f := by
    ext u
    rw [add_apply, smul_apply, smulLeftCLM_apply_apply (hasTemperateGrowth_inner_complex w.2),
      weylOpCLE_apply, weylOpFun_apply, weylOpCLE_apply, weylOpFun_apply,
      smulLeftCLM_apply_apply (hasTemperateGrowth_inner_complex w.2)]
    simp only [Prod.fst_neg, smul_smul]; rw [← add_smul]; congr 1
    have hlin : (⟪u, w.2⟫_ℝ : ℂ) = (⟪u + -z.1, w.2⟫_ℝ : ℂ) + (⟪z.1, w.2⟫_ℝ : ℂ) := by
      simp [inner_add_left, inner_neg_left]
    rw [hlin]; ring
  have hs : sympOpCLM w (weylOpCLE (-z) f) =
      weylOpCLE (-z) (sympOpCLM w f) + (PhaseSpace.sympForm w z : ℂ) • weylOpCLE (-z) f := by
    change -Complex.I • ∂_{w.1} (weylOpCLE (-z) f) - M (weylOpCLE (-z) f) =
      weylOpCLE (-z) (-Complex.I • ∂_{w.1} f - M f) +
        (PhaseSpace.sympForm w z : ℂ) • weylOpCLE (-z) f
    rw [lineDerivOp_weylOpCLE_neg, hm, map_sub, map_smul, smul_add, smul_smul]
    have hI : (-Complex.I) * Complex.I = (1 : ℂ) := by simp
    rw [← mul_assoc, hI, one_mul]
    simp only [PhaseSpace.sympForm_apply, Complex.ofReal_sub, sub_smul]; abel
  rw [hs, map_add, map_smul]
  have h1 : weylOpCLE z (weylOpCLE (-z) (sympOpCLM w f)) = sympOpCLM w f := by simp
  have h2 : weylOpCLE z (weylOpCLE (-z) f) = f := by simp
  rw [h1, h2]

/-- Weyl conjugation of the `j`-th position operator:
`W_z Q_j W_{-z} f = Q_j f + z₁ j • f`. -/
theorem weylOpCLE_posOpCLM_weylOpCLE_neg (z : Eucl × Eucl) (j : Fin d) (f : 𝓢(Eucl, F)) :
    weylOpCLE z (posOpCLM j (weylOpCLE (-z) f)) = posOpCLM j f + (z.1 j : ℂ) • f := by
  have h := weylOpCLE_sympOpCLM_weylOpCLE_neg z (0, EuclideanSpace.single j (1 : ℝ)) f
  simp only [sympOpCLM_zero_single, neg_apply, map_neg, PhaseSpace.sympForm_apply, inner_zero_left,
    zero_sub, EuclideanSpace.inner_single_right, conj_trivial, Complex.ofReal_neg, neg_smul] at h
  simpa [neg_add_rev, add_comm] using congrArg (- ·) h

/-- Weyl conjugation of the `j`-th momentum operator:
`W_z P_j W_{-z} f = P_j f + z₂ j • f`. -/
theorem weylOpCLE_momOpCLM_weylOpCLE_neg (z : Eucl × Eucl) (j : Fin d) (f : 𝓢(Eucl, F)) :
    weylOpCLE z (momOpCLM j (weylOpCLE (-z) f)) = momOpCLM j f + (z.2 j : ℂ) • f := by
  have h := weylOpCLE_sympOpCLM_weylOpCLE_neg z (EuclideanSpace.single j (1 : ℝ), 0) f
  simpa [PhaseSpace.sympForm_apply, EuclideanSpace.inner_single_left] using h

/-! ### 3b. Strong continuity and Schwartz differentiability of `weylOpCLE` -/

private lemma norm_exp_I_ofReal_mul (r : ℝ) : ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := by
  rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I r

private lemma norm_iteratedFDeriv_const_mul_cexp_inner_le (c : ℂ) (r : ℝ) (ξ : Eucl) (n : ℕ)
    (y : Eucl) :
    ‖iteratedFDeriv ℝ n (fun u : Eucl ↦
        c * Complex.exp (((r : ℂ) * Complex.I) * (⟪u, ξ⟫_ℝ : ℂ))) y‖ ≤
      ‖c‖ * (|r| * ‖ξ‖) ^ n := by
  let ℓ : Eucl →L[ℝ] ℂ := ((r : ℂ) * Complex.I) • (Complex.ofRealCLM.comp (innerSL ℝ ξ))
  let Lc : ℂ →L[ℝ] ℂ := c • ContinuousLinearMap.id ℝ ℂ
  have hLc : ‖Lc‖ ≤ ‖c‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg c) fun z ↦ by
    simp [Lc]
  have hℓ_norm : ‖ℓ‖ ≤ |r| * ‖ξ‖ := ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ by
    simp only [ℓ, smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
      innerSL_apply_apply ℝ, norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_I, mul_one]
    calc |r| * |⟪ξ, u⟫_ℝ| ≤ |r| * (‖ξ‖ * ‖u‖) := by gcongr; exact abs_real_inner_le_norm ξ u
      _ = |r| * ‖ξ‖ * ‖u‖ := by ring
  have hexp_norm : ‖Complex.exp (ℓ y)‖ = 1 := by
    have hre : Complex.exp (ℓ y) = Complex.exp (Complex.I * ((r * ⟪y, ξ⟫_ℝ : ℝ) : ℂ)) := by
      simp only [ℓ, smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
        innerSL_apply_apply ℝ, real_inner_comm, smul_eq_mul]; congr 1; push_cast; ring
    rw [hre, norm_exp_I_ofReal_mul]
  have hfun : (fun u : Eucl ↦ c * Complex.exp (((r : ℂ) * Complex.I) * (⟪u, ξ⟫_ℝ : ℂ))) =
      Lc ∘ (Complex.exp ∘ ℓ) := by
    ext u; simp only [Function.comp_apply, Lc, smul_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul, ℓ, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
      innerSL_apply_apply ℝ, real_inner_comm]
  have hcomp := Lc.norm_iteratedFDeriv_comp_left
    ((Complex.contDiff_exp (𝕜 := ℂ)).restrict_scalars ℝ |>.comp ℓ.contDiff).contDiffAt
    (mod_cast le_top) (n := n) (x := y)
  rw [hfun]
  calc ‖iteratedFDeriv ℝ n (Lc ∘ (Complex.exp ∘ ℓ)) y‖
      ≤ ‖Lc‖ * ‖iteratedFDeriv ℝ n (Complex.exp ∘ ℓ) y‖ := hcomp
    _ ≤ ‖c‖ * (‖Complex.exp (ℓ y)‖ * ‖ℓ‖ ^ n) := by
        gcongr; exact ContinuousLinearMap.norm_iteratedFDeriv_cexp_comp_le ℓ n y
    _ ≤ ‖c‖ * (|r| * ‖ξ‖) ^ n := by rw [hexp_norm, one_mul]; gcongr

private lemma seminorm_smulLeftCLM_compSubConst_le (k m n : ℕ) (f : 𝓢(Eucl, F)) {ψ : Eucl → ℂ}
    (hψ : ψ.HasTemperateGrowth) {Cψ : ℝ} (hCψ : 0 ≤ Cψ)
    (hψ_bd : ∀ i ≤ n, ∀ y, ‖iteratedFDeriv ℝ i ψ y‖ ≤ Cψ * (1 + ‖y‖) ^ m)
    {x : Eucl} (hx : ‖x‖ ≤ 1) :
    SchwartzMap.seminorm ℂ k n (smulLeftCLM F ψ (compSubConstCLM ℂ (-x) f)) ≤
      ((n : ℝ) + 1) * (n.choose (n / 2) : ℝ) * Cψ * 4 ^ (k + m) *
        (Finset.Iic (k + m, n)).sup (schwartzSeminormFamily ℂ _ _) f := by
  set S := (Finset.Iic (k + m, n)).sup (schwartzSeminormFamily ℂ _ _) f
  refine seminorm_le_bound ℂ k n _ (by positivity) fun y ↦ ?_
  let h : 𝓢(Eucl, F) := compSubConstCLM ℂ (-x) f
  have hfn : (⇑(smulLeftCLM F ψ h) : Eucl → F) = fun u ↦ ψ u • h u := by
    ext u; exact smulLeftCLM_apply_apply hψ h u
  have hh_fn : (⇑h : Eucl → F) = fun u ↦ f (u + x) := by ext u; simp [h, sub_neg_eq_add]
  have hterm (i : ℕ) (hi : i ≤ n) :
      ‖y‖ ^ k * ((n.choose i : ℝ) * ‖iteratedFDeriv ℝ i ψ y‖ * ‖iteratedFDeriv ℝ (n - i) h y‖) ≤
        (n.choose (n / 2) : ℝ) * Cψ * (4 ^ (k + m) * S) := by
    have h1y : 1 + ‖y‖ ≤ 2 * (1 + ‖y + x‖) := by
      have hy : ‖y‖ ≤ ‖y + x‖ + ‖x‖ := by
        calc ‖y‖ = ‖(y + x) - x‖ := by abel_nf
          _ ≤ ‖y + x‖ + ‖x‖ := norm_sub_le _ _
      linarith [norm_nonneg (y + x)]
    have hstep : ‖y‖ ^ k * (1 + ‖y‖) ^ m ≤ 2 ^ (k + m) * (1 + ‖y + x‖) ^ (k + m) := by
      calc ‖y‖ ^ k * (1 + ‖y‖) ^ m ≤ (1 + ‖y‖) ^ k * (1 + ‖y‖) ^ m := by gcongr; simp
        _ = (1 + ‖y‖) ^ (k + m) := (pow_add _ _ _).symm
        _ ≤ (2 * (1 + ‖y + x‖)) ^ (k + m) := by gcongr
        _ = 2 ^ (k + m) * (1 + ‖y + x‖) ^ (k + m) := mul_pow _ _ _
    have hsup := f.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (k + m, n))
      le_rfl (Nat.sub_le n i) (y + x)
    have hsub : ‖y‖ ^ k * (1 + ‖y‖) ^ m * ‖iteratedFDeriv ℝ (n - i) (⇑h) y‖ ≤
        4 ^ (k + m) * S := by
      rw [hh_fn, iteratedFDeriv_comp_add_right]
      calc (‖y‖ ^ k * (1 + ‖y‖) ^ m) * ‖iteratedFDeriv ℝ (n - i) (⇑f) (y + x)‖
          ≤ (2 ^ (k + m) * (1 + ‖y + x‖) ^ (k + m)) * ‖iteratedFDeriv ℝ (n - i) (⇑f) (y + x)‖ :=
            mul_le_mul_of_nonneg_right hstep (norm_nonneg _)
        _ = 2 ^ (k + m) * ((1 + ‖y + x‖) ^ (k + m) * ‖iteratedFDeriv ℝ (n - i) (⇑f) (y + x)‖) := by
            ring
        _ ≤ 2 ^ (k + m) * (2 ^ (k + m) * S) := mul_le_mul_of_nonneg_left hsup (by positivity)
        _ = 4 ^ (k + m) * S := by rw [← mul_assoc, ← mul_pow]; norm_num
    calc ‖y‖ ^ k * ((n.choose i : ℝ) * ‖iteratedFDeriv ℝ i ψ y‖ *
            ‖iteratedFDeriv ℝ (n - i) (⇑h) y‖)
        ≤ ‖y‖ ^ k * ((n.choose i : ℝ) * (Cψ * (1 + ‖y‖) ^ m) *
            ‖iteratedFDeriv ℝ (n - i) (⇑h) y‖) := by gcongr; exact hψ_bd i hi y
      _ = (n.choose i : ℝ) * Cψ *
            (‖y‖ ^ k * (1 + ‖y‖) ^ m * ‖iteratedFDeriv ℝ (n - i) (⇑h) y‖) := by ring
      _ ≤ (n.choose (n / 2) : ℝ) * Cψ * (4 ^ (k + m) * S) := by
          gcongr; exact_mod_cast Nat.choose_le_middle i n
  rw [hfn]
  have hleib := norm_iteratedFDeriv_smul_le hψ.1 (h.smooth ⊤) y (n := n) (mod_cast le_top)
  calc ‖y‖ ^ k * ‖iteratedFDeriv ℝ n (fun u ↦ ψ u • h u) y‖
      ≤ ∑ i ∈ Finset.range (n + 1), ‖y‖ ^ k *
          ((n.choose i : ℝ) * ‖iteratedFDeriv ℝ i ψ y‖ * ‖iteratedFDeriv ℝ (n - i) (⇑h) y‖) := by
        rw [← Finset.mul_sum]; gcongr
    _ ≤ ∑ _i ∈ Finset.range (n + 1), (n.choose (n / 2) : ℝ) * Cψ * (4 ^ (k + m) * S) :=
        Finset.sum_le_sum fun i hi ↦ hterm i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    _ = ((n : ℝ) + 1) * (n.choose (n / 2) : ℝ) * Cψ * 4 ^ (k + m) * S := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        ring

private lemma seminorm_compSubConstCLM_neg_sub_le (k n : ℕ) (f : 𝓢(Eucl, F)) {x : Eucl}
    (hx : ‖x‖ ≤ 1) :
    SchwartzMap.seminorm ℂ k n (compSubConstCLM ℂ (-x) f - f) ≤
      2 ^ k * (Finset.Iic (k, n + 1)).sup (schwartzSeminormFamily ℂ _ _) f * ‖x‖ := by
  set S := (Finset.Iic (k, n + 1)).sup (schwartzSeminormFamily ℂ _ _) f
  refine seminorm_le_bound ℂ k n _ (by positivity) fun y ↦ ?_
  let f₁ : Eucl → F := fun u ↦ f (u + x)
  have hfun : (⇑(compSubConstCLM ℂ (-x) f - f) : Eucl → F) = f₁ - ⇑f := by
    ext u; simp [f₁, sub_neg_eq_add]
  have hf₁ : ContDiff ℝ ∞ f₁ := (f.smooth ⊤).comp (contDiff_id.add contDiff_const)
  rw [hfun, iteratedFDeriv_sub_apply (hf₁.contDiffAt.of_le (mod_cast le_top))
    ((f.smooth ⊤).contDiffAt.of_le (mod_cast le_top)), iteratedFDeriv_comp_add_right]
  have hseg : segment ℝ y (y + x) ⊆ Metric.closedBall y ‖x‖ :=
    (convex_closedBall y ‖x‖).segment_subset (Metric.mem_closedBall_self (norm_nonneg x))
      (by simp [Metric.mem_closedBall])
  have hbound : ∀ u ∈ segment ℝ y (y + x),
      ‖y‖ ^ k * ‖fderiv ℝ (iteratedFDeriv ℝ n (⇑f)) u‖ ≤ 2 ^ k * S := fun u hu ↦ by
    have hu_dist : dist u y ≤ ‖x‖ := Metric.mem_closedBall.mp (hseg hu)
    have hyu : ‖y‖ ≤ 1 + ‖u‖ := by
      calc ‖y‖ = ‖u + (y - u)‖ := by abel_nf
        _ ≤ ‖u‖ + ‖y - u‖ := norm_add_le _ _
        _ = ‖u‖ + dist u y := by rw [dist_eq_norm, norm_sub_rev]
        _ ≤ 1 + ‖u‖ := by linarith
    have hsup := f.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (k, n + 1)) le_rfl le_rfl u
    calc ‖y‖ ^ k * ‖fderiv ℝ (iteratedFDeriv ℝ n (⇑f)) u‖
        ≤ (1 + ‖u‖) ^ k * ‖iteratedFDeriv ℝ (n + 1) (⇑f) u‖ := by
          rw [norm_fderiv_iteratedFDeriv]; gcongr
      _ ≤ 2 ^ k * S := hsup
  by_cases hy : ‖y‖ ^ k = 0
  · rw [hy, zero_mul]; positivity
  · have hy_pos : 0 < ‖y‖ ^ k := lt_of_le_of_ne (by positivity) (Ne.symm hy)
    have hdiff : ∀ u ∈ segment ℝ y (y + x), DifferentiableAt ℝ (iteratedFDeriv ℝ n (⇑f)) u :=
      fun u _ ↦ (f.smooth ⊤).differentiable_iteratedFDeriv (mod_cast ENat.natCast_lt_top n) u
    have hmv := (convex_segment y (y + x)).norm_image_sub_le_of_norm_fderiv_le hdiff
      (fun u hu ↦ (le_div_iff₀' hy_pos).2 (hbound u hu))
      (left_mem_segment ℝ y (y + x)) (right_mem_segment ℝ y (y + x))
    rw [add_sub_cancel_left] at hmv
    calc ‖y‖ ^ k * ‖iteratedFDeriv ℝ n (⇑f) (y + x) - iteratedFDeriv ℝ n (⇑f) y‖
        ≤ ‖y‖ ^ k * ((2 ^ k * S / ‖y‖ ^ k) * ‖x‖) := by gcongr
      _ = 2 ^ k * S * ‖x‖ := by field_simp

private lemma tendsto_compSubConstCLM_neg (f : 𝓢(Eucl, F)) :
    Tendsto (fun x : Eucl ↦ compSubConstCLM ℂ (-x) f) (𝓝 0) (𝓝 f) := by
  rw [(schwartz_withSeminorms ℂ Eucl F).tendsto_nhds _ f]; rintro ⟨k, n⟩ ε hε
  simp only [schwartzSeminormFamily_apply]
  set C := 2 ^ k * (Finset.Iic (k, n + 1)).sup (schwartzSeminormFamily ℂ _ _) f
  have hC : 0 ≤ C := by positivity
  refine Filter.eventually_of_mem (Metric.ball_mem_nhds 0 (lt_min zero_lt_one
    (div_pos hε (by positivity : 0 < C + 1)))) fun x hx ↦ ?_
  rw [mem_ball_zero_iff] at hx
  calc SchwartzMap.seminorm ℂ k n (compSubConstCLM ℂ (-x) f - f)
      ≤ C * ‖x‖ := seminorm_compSubConstCLM_neg_sub_le k n f
        (lt_of_lt_of_le hx (min_le_left _ _)).le
    _ ≤ (C + 1) * ‖x‖ := by gcongr; linarith
    _ < (C + 1) * (ε / (C + 1)) := by gcongr; exact lt_of_lt_of_le hx (min_le_right _ _)
    _ = ε := mul_div_cancel₀ _ (by positivity)

private lemma norm_iteratedFDeriv_weylPhase_sub_one_le (i : ℕ) {z : Eucl × Eucl} (hz₁ : ‖z.1‖ ≤ 1)
    (hz₂ : ‖z.2‖ ≤ 1) (y : Eucl) :
    ‖iteratedFDeriv ℝ i (fun u : Eucl ↦
        Complex.exp (-Complex.I * ((⟪u, z.2⟫_ℝ + (2 : ℝ)⁻¹ * ⟪z.1, z.2⟫_ℝ : ℝ) : ℂ)) - 1) y‖ ≤
      (2 * ‖z.2‖) * (1 + ‖y‖) ^ 1 := by
  let φ : Eucl → ℂ := fun u ↦
    Complex.exp (-Complex.I * ((⟪u, z.2⟫_ℝ + (2 : ℝ)⁻¹ * ⟪z.1, z.2⟫_ℝ : ℝ) : ℂ))
  rw [pow_one]
  cases i with
  | zero =>
    rw [norm_iteratedFDeriv_zero]; change ‖φ y - 1‖ ≤ _
    have harg : φ y = Complex.exp (Complex.I *
        ((-(⟪y, z.2⟫_ℝ + (2 : ℝ)⁻¹ * ⟪z.1, z.2⟫_ℝ) : ℝ) : ℂ)) := by
      simp only [φ]; congr 1; push_cast; ring
    rw [harg]; refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
    rw [Real.norm_eq_abs, abs_neg]
    calc |⟪y, z.2⟫_ℝ + (2 : ℝ)⁻¹ * ⟪z.1, z.2⟫_ℝ|
        ≤ |⟪y, z.2⟫_ℝ| + (2 : ℝ)⁻¹ * |⟪z.1, z.2⟫_ℝ| := by
          simpa [abs_mul] using abs_add_le ⟪y, z.2⟫_ℝ ((2 : ℝ)⁻¹ * ⟪z.1, z.2⟫_ℝ)
      _ ≤ ‖y‖ * ‖z.2‖ + (2 : ℝ)⁻¹ * (‖z.1‖ * ‖z.2‖) := by
          gcongr <;> exact abs_real_inner_le_norm _ _
      _ ≤ ‖y‖ * ‖z.2‖ + 1 * ‖z.2‖ := by
          gcongr
          · norm_num
          · exact mul_le_of_le_one_left (norm_nonneg _) hz₁
      _ = 1 * ‖z.2‖ * (1 + ‖y‖) := by ring
      _ ≤ 2 * ‖z.2‖ * (1 + ‖y‖) := by gcongr; norm_num
  | succ m =>
    have hcont : ContDiff ℝ ∞ φ := (hasTemperateGrowth_weylPhase z).1
    change ‖iteratedFDeriv ℝ (m + 1) (φ - fun _ ↦ (1 : ℂ)) y‖ ≤ _
    rw [iteratedFDeriv_sub_apply (hcont.contDiffAt.of_le (mod_cast le_top)) contDiffAt_const,
      iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m), Pi.zero_apply, sub_zero]
    let c : ℂ := Complex.exp (-Complex.I * (((2 : ℝ)⁻¹ * ⟪z.1, z.2⟫_ℝ : ℝ) : ℂ))
    have hc : ‖c‖ = 1 := by
      have hc' : c = Complex.exp (Complex.I * ((-((2 : ℝ)⁻¹ * ⟪z.1, z.2⟫_ℝ) : ℝ) : ℂ)) := by
        simp only [c]; congr 1; push_cast; ring
      rw [hc', norm_exp_I_ofReal_mul]
    have hφ_eq : φ = fun u ↦ c * Complex.exp ((((-1 : ℝ) : ℂ) * Complex.I) * (⟪u, z.2⟫_ℝ : ℂ)) := by
      ext u; simp only [φ, c, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [hφ_eq]
    have hle := norm_iteratedFDeriv_const_mul_cexp_inner_le c (-1) z.2 (m + 1) y
    rw [hc, one_mul, abs_neg, abs_one, one_mul] at hle
    calc ‖iteratedFDeriv ℝ (m + 1) (fun u ↦ c * Complex.exp ((((-1 : ℝ) : ℂ) * Complex.I) *
          (⟪u, z.2⟫_ℝ : ℂ))) y‖
        ≤ ‖z.2‖ ^ (m + 1) := hle
      _ ≤ ‖z.2‖ ^ 1 := pow_le_pow_of_le_one (norm_nonneg _) hz₂ (Nat.succ_pos m)
      _ = 1 * ‖z.2‖ * 1 := by ring
      _ ≤ 2 * ‖z.2‖ * (1 + ‖y‖) := by
          gcongr
          · norm_num
          · linarith [norm_nonneg y]

private lemma tendsto_weylOpCLE_zero (g : 𝓢(Eucl, F)) :
    Tendsto (fun z : Eucl × Eucl ↦ weylOpCLE z g) (𝓝 0) (𝓝 g) := by
  rw [(schwartz_withSeminorms ℂ Eucl F).tendsto_nhds _ g]; rintro ⟨k, n⟩ ε hε
  simp only [schwartzSeminormFamily_apply]
  set S₁ := (Finset.Iic (k + 1, n)).sup (schwartzSeminormFamily ℂ _ _) g
  set S₂ := (Finset.Iic (k, n + 1)).sup (schwartzSeminormFamily ℂ _ _) g
  set C₁ : ℝ := ((n : ℝ) + 1) * (n.choose (n / 2) : ℝ) * 2 * 4 ^ (k + 1) * S₁
  set C₂ : ℝ := 2 ^ k * S₂
  have hC₁ : 0 ≤ C₁ := by positivity
  have hC₂ : 0 ≤ C₂ := by positivity
  refine Filter.eventually_of_mem (Metric.ball_mem_nhds 0 (lt_min zero_lt_one
    (div_pos hε (by positivity : 0 < 2 * (C₁ + C₂ + 1))))) fun z hz ↦ ?_
  rw [mem_ball_zero_iff] at hz
  have hz₁ : ‖z.1‖ ≤ 1 := (norm_fst_le z).trans (lt_of_lt_of_le hz (min_le_left _ _)).le
  have hz₂ : ‖z.2‖ ≤ 1 := (norm_snd_le z).trans (lt_of_lt_of_le hz (min_le_left _ _)).le
  let ψ : Eucl → ℂ := fun u ↦
    Complex.exp (-Complex.I * ((⟪u, z.2⟫_ℝ + (2 : ℝ)⁻¹ * ⟪z.1, z.2⟫_ℝ : ℝ) : ℂ)) - 1
  have hψ : ψ.HasTemperateGrowth :=
    (hasTemperateGrowth_weylPhase z).sub (Function.HasTemperateGrowth.const 1)
  have hsplit : weylOpCLE z g - g =
      smulLeftCLM F ψ (compSubConstCLM ℂ (-z.1) g) + (compSubConstCLM ℂ (-z.1) g - g) := by
    ext y; simp only [sub_apply, add_apply, weylOpCLE_apply, weylOpFun_apply,
      smulLeftCLM_apply_apply hψ, compSubConstCLM_apply, sub_neg_eq_add, ψ, sub_smul,
      one_smul]; abel
  have hA := seminorm_smulLeftCLM_compSubConst_le k 1 n g hψ (by positivity : 0 ≤ 2 * ‖z.2‖)
    (fun i _ y ↦ norm_iteratedFDeriv_weylPhase_sub_one_le i hz₁ hz₂ y) hz₁
  have hB := seminorm_compSubConstCLM_neg_sub_le k n g hz₁
  have htot : SchwartzMap.seminorm ℂ k n (weylOpCLE z g - g) ≤ C₁ * ‖z.2‖ + C₂ * ‖z.1‖ := by
    rw [hsplit]; exact (map_add_le_add (SchwartzMap.seminorm ℂ k n) _ _).trans
      (add_le_add (hA.trans_eq (by simp only [C₁]; ring)) hB)
  have hz_bound : ‖z‖ < ε / (2 * (C₁ + C₂ + 1)) := lt_of_lt_of_le hz (min_le_right _ _)
  calc SchwartzMap.seminorm ℂ k n (weylOpCLE z g - g)
      ≤ C₁ * ‖z.2‖ + C₂ * ‖z.1‖ := htot
    _ ≤ C₁ * ‖z‖ + C₂ * ‖z‖ := add_le_add (mul_le_mul_of_nonneg_left (norm_snd_le z) hC₁)
        (mul_le_mul_of_nonneg_left (norm_fst_le z) hC₂)
    _ ≤ (C₁ + C₂ + 1) * ‖z‖ := by
        rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg z)
    _ < (C₁ + C₂ + 1) * (ε / (2 * (C₁ + C₂ + 1))) := by gcongr
    _ = ε / 2 := by field_simp
    _ < ε := half_lt_self hε

/-- Strong continuity of `z ↦ weylOpCLE z f` in the Schwartz topology on `𝓢(E, F)`. -/
theorem continuous_weylOpCLE_apply (f : 𝓢(Eucl, F)) :
    Continuous fun z : Eucl × Eucl ↦ weylOpCLE z f := by
  rw [continuous_iff_continuousAt]; intro z₀
  have hcocycle : (fun z : Eucl × Eucl ↦ weylOpCLE z f) = fun z ↦
      Complex.exp ((Complex.I / 2) * (PhaseSpace.sympForm (z - z₀) z₀ : ℂ)) •
        weylOpCLE (z - z₀) (weylOpCLE z₀ f) := by
    ext1 z; rw [weylOpCLE_apply_weylOpCLE, sub_add_cancel, smul_smul, ← Complex.exp_add]
    have h0 : (Complex.I / 2) * (PhaseSpace.sympForm (z - z₀) z₀ : ℂ) +
        -(Complex.I / 2) * (PhaseSpace.sympForm (z - z₀) z₀ : ℂ) = 0 := by ring
    rw [h0, Complex.exp_zero, one_smul]
  rw [hcocycle]
  have hscalar : ContinuousAt (fun z : Eucl × Eucl ↦
      Complex.exp ((Complex.I / 2) * (PhaseSpace.sympForm (z - z₀) z₀ : ℂ))) z₀ := by
    have hlin : Continuous (fun z : Eucl × Eucl ↦
        (Complex.I / 2) * ((⟪(z - z₀).1, z₀.2⟫_ℝ - ⟪z₀.1, (z - z₀).2⟫_ℝ : ℝ) : ℂ)) := by fun_prop
    exact (Complex.continuous_exp.comp hlin).continuousAt
  have hsub : Tendsto (fun z : Eucl × Eucl ↦ z - z₀) (𝓝 z₀) (𝓝 0) := by
    have hc : Continuous (fun z : Eucl × Eucl ↦ z - z₀) := by fun_prop
    simpa using hc.tendsto z₀
  have hmap : Tendsto (fun z : Eucl × Eucl ↦ weylOpCLE (z - z₀) (weylOpCLE z₀ f))
      (𝓝 z₀) (𝓝 (weylOpCLE z₀ f)) := (tendsto_weylOpCLE_zero (weylOpCLE z₀ f)).comp hsub
  rw [ContinuousAt]; have hsmul := hscalar.tendsto.smul hmap; simpa using hsmul

/-- Splitting `W_{-(z + t • w)} f` via the projective Weyl cocycle:
`W_{-(z + t • w)} f = exp(-(i/2) t σ(z, w)) W_{-(t • w)} (W_{-z} f)`. -/
theorem weylOpCLE_neg_add_smul (z w : Eucl × Eucl) (t : ℝ) (f : 𝓢(Eucl, F)) :
    weylOpCLE (-(z + t • w)) f =
      Complex.exp (-(Complex.I / 2) * ((t * PhaseSpace.sympForm z w : ℝ) : ℂ)) •
        weylOpCLE (-(t • w)) (weylOpCLE (-z) f) := by
  have h := weylOpCLE_apply_weylOpCLE (-(t • w)) (-z) f
  have hsum : -(t • w) + -z = -(z + t • w) := by abel
  have hsymp : PhaseSpace.sympForm (-(t • w)) (-z) = -(t * PhaseSpace.sympForm z w) := by
    simp [PhaseSpace.sympForm_skew z w]
  rw [hsum, hsymp] at h; rw [h, smul_smul, ← Complex.exp_add]
  have hexp : -(Complex.I / 2) * ((t * PhaseSpace.sympForm z w : ℝ) : ℂ) +
      -(Complex.I / 2) * ((-(t * PhaseSpace.sympForm z w) : ℝ) : ℂ) = 0 := by push_cast; ring
  rw [hexp, Complex.exp_zero, one_smul]

private lemma tendsto_zero_of_seminorm_le_mul_abs (u : ℝ → 𝓢(Eucl, F))
    (h : ∀ k n, ∃ C ≥ 0, ∃ δ > 0, ∀ {t : ℝ}, t ≠ 0 → |t| < δ →
      SchwartzMap.seminorm ℂ k n (u t) ≤ C * |t|) :
    Tendsto u (𝓝[≠] 0) (𝓝 0) := by
  rw [(schwartz_withSeminorms ℂ Eucl F).tendsto_nhds _ 0]; rintro ⟨k, n⟩ ε hε
  obtain ⟨C, hC, δ, hδ, hbd⟩ := h k n; simp only [schwartzSeminormFamily_apply, sub_zero]
  refine Filter.eventually_of_mem (inter_mem_nhdsWithin _
    (Metric.ball_mem_nhds 0 (lt_min hδ (div_pos hε (by positivity : 0 < C + 1)))))
    fun t ⟨ht0, ht_ball⟩ ↦ ?_
  rw [mem_ball_zero_iff, Real.norm_eq_abs] at ht_ball
  calc SchwartzMap.seminorm ℂ k n (u t) ≤ C * |t| :=
        hbd ht0 (lt_of_lt_of_le ht_ball (min_le_left _ _))
    _ ≤ (C + 1) * |t| := by gcongr; linarith
    _ < (C + 1) * (ε / (C + 1)) := by gcongr; exact lt_of_lt_of_le ht_ball (min_le_right _ _)
    _ = ε := mul_div_cancel₀ _ (by positivity)

private lemma norm_exp_I_mul_ofReal_sub_one_sub_le (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1 - Complex.I * (θ : ℂ)‖ ≤ θ ^ 2 := by
  let g : ℝ → ℂ := fun s ↦
    Complex.exp (Complex.I * ((s * θ : ℝ) : ℂ)) - 1 - Complex.I * ((s * θ : ℝ) : ℂ)
  have hderiv : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g
      (Complex.I * (θ : ℂ) * (Complex.exp (Complex.I * ((s * θ : ℝ) : ℂ)) - 1)) (Icc 0 1) s := by
    intro s _
    have h1 : HasDerivAt (fun s : ℝ ↦ Complex.I * ((s * θ : ℝ) : ℂ)) (Complex.I * (θ : ℂ)) s := by
      simpa using ((hasDerivAt_id s).mul_const θ).ofReal_comp.const_mul Complex.I
    have h2 : HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * ((s * θ : ℝ) : ℂ)))
        (Complex.exp (Complex.I * ((s * θ : ℝ) : ℂ)) * (Complex.I * (θ : ℂ))) s :=
      (Complex.hasDerivAt_exp _).comp s h1
    exact (HasDerivAt.congr_deriv ((h2.sub_const 1).fun_sub h1) (by ring)).hasDerivWithinAt
  have hbound : ∀ s ∈ Ico (0 : ℝ) 1,
      ‖Complex.I * (θ : ℂ) * (Complex.exp (Complex.I * ((s * θ : ℝ) : ℂ)) - 1)‖ ≤ θ ^ 2 := by
    intro s hs
    calc ‖Complex.I * (θ : ℂ) * (Complex.exp (Complex.I * ((s * θ : ℝ) : ℂ)) - 1)‖
        = |θ| * ‖Complex.exp (Complex.I * ((s * θ : ℝ) : ℂ)) - 1‖ := by
          simp [Complex.norm_I, Complex.norm_real]
      _ ≤ |θ| * ‖s * θ‖ := by gcongr; exact Real.norm_exp_I_mul_ofReal_sub_one_le
      _ = |θ| * (|s| * |θ|) := by simp [Real.norm_eq_abs]
      _ ≤ |θ| * (1 * |θ|) := by gcongr; rw [abs_of_nonneg hs.1]; exact hs.2.le
      _ = θ ^ 2 := by rw [one_mul, ← sq, sq_abs]
  simpa [g] using norm_image_sub_le_of_norm_deriv_le_segment_01' hderiv hbound

private lemma iteratedFDeriv_lineDerivOp (v : Eucl) (f : 𝓢(Eucl, F)) (n : ℕ) (y : Eucl) :
    iteratedFDeriv ℝ n (⇑(∂_{v} f : 𝓢(Eucl, F))) y = fderiv ℝ (iteratedFDeriv ℝ n (⇑f)) y v := by
  ext m
  have hcomm : ∀ (k : ℕ) (m' : Fin k → Eucl) (g : 𝓢(Eucl, F)),
      ∂^{m'} (∂_{v} g) = ∂_{v} (∂^{m'} g) := by
    intro k; induction k with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro m' g
      rw [LineDeriv.iteratedLineDerivOp_succ_left, ih (Fin.tail m') g,
        lineDerivOp_comm, LineDeriv.iteratedLineDerivOp_succ_left]
  rw [← iteratedLineDerivOp_eq_iteratedFDeriv, hcomm n m f, lineDerivOp_apply_eq_fderiv]
  have hfun : (⇑(∂^{m} f : 𝓢(Eucl, F))) =
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n ↦ Eucl) F m) ∘
        (iteratedFDeriv ℝ n (⇑f)) := by ext u; exact iteratedLineDerivOp_eq_iteratedFDeriv
  rw [hfun]
  have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ n (⇑f)) y :=
    (f.smooth ⊤).differentiable_iteratedFDeriv (mod_cast ENat.natCast_lt_top n) y
  have hc := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin n ↦ Eucl) F m).hasFDerivAt.comp y
    hd.hasFDerivAt).fderiv
  simpa using congrArg (fun L : Eucl →L[ℝ] F ↦ L v) hc

private lemma hasTemperateGrowth_weylPhaseSlope (w : Eucl × Eucl) (t : ℝ) :
    (fun y : Eucl ↦ (t : ℂ)⁻¹ * (Complex.exp (Complex.I *
        ((t * ⟪y, w.2⟫_ℝ - t ^ 2 / 2 * ⟪w.1, w.2⟫_ℝ : ℝ) : ℂ)) - 1) -
        Complex.I * (⟪y, w.2⟫_ℝ : ℂ)).HasTemperateGrowth := by
  have hexp : (fun y : Eucl ↦ Complex.exp (Complex.I *
      ((t * ⟪y, w.2⟫_ℝ - t ^ 2 / 2 * ⟪w.1, w.2⟫_ℝ : ℝ) : ℂ))).HasTemperateGrowth := by
    have heq : (fun y : Eucl ↦ Complex.exp (Complex.I *
          ((t * ⟪y, w.2⟫_ℝ - t ^ 2 / 2 * ⟪w.1, w.2⟫_ℝ : ℝ) : ℂ))) = fun y ↦ Complex.exp
        (((t * ⟪y, w.2⟫_ℝ - t ^ 2 / 2 * ⟪w.1, w.2⟫_ℝ : ℝ) : ℂ) * Complex.I) := by
      ext y; congr 1; ring
    rw [heq]; exact Complex.hasTemperateGrowth_exp_mul_I.comp (by fun_prop)
  exact ((Function.HasTemperateGrowth.const _).mul
    (hexp.sub (Function.HasTemperateGrowth.const 1))).sub
    ((Function.HasTemperateGrowth.const _).mul (hasTemperateGrowth_inner_complex w.2))

private lemma exists_bound_iteratedFDeriv_weylPhaseSlope (w : Eucl × Eucl) (n : ℕ) :
    ∃ M ≥ 0, ∀ {t : ℝ}, t ≠ 0 → |t| ≤ 1 → ∀ i ≤ n, ∀ y : Eucl,
      ‖iteratedFDeriv ℝ i (fun u : Eucl ↦ (t : ℂ)⁻¹ * (Complex.exp (Complex.I *
            ((t * ⟪u, w.2⟫_ℝ - t ^ 2 / 2 * ⟪w.1, w.2⟫_ℝ : ℝ) : ℂ)) - 1) -
            Complex.I * (⟪u, w.2⟫_ℝ : ℂ)) y‖ ≤ |t| * M * (1 + ‖y‖) ^ 2 := by
  let M₀ : ℝ := (‖w.2‖ * (1 + ‖w.1‖)) ^ 2 + ‖w.1‖ * ‖w.2‖
  let M₁ : ℝ := ‖w.2‖ ^ 2 * (1 + ‖w.1‖)
  let M₂ : ℝ := (1 + ‖w.2‖) ^ (n + 2)
  refine ⟨max M₀ (max M₁ M₂), by positivity, fun {t} ht0 ht1 i _hi y ↦ ?_⟩
  let θ : Eucl → ℝ := fun u ↦ t * ⟪u, w.2⟫_ℝ - t ^ 2 / 2 * ⟪w.1, w.2⟫_ℝ
  let μ : Eucl → ℂ := fun u ↦
    (t : ℂ)⁻¹ * (Complex.exp (Complex.I * (θ u : ℂ)) - 1) - Complex.I * (⟪u, w.2⟫_ℝ : ℂ)
  have h1y : (1 : ℝ) ≤ 1 + ‖y‖ := by linarith [norm_nonneg y]
  have h1y_sq : (1 : ℝ) ≤ (1 + ‖y‖) ^ 2 := one_le_pow₀ h1y
  have hθ_bound (u : Eucl) : |θ u| ≤ |t| * ‖w.2‖ * (1 + ‖w.1‖) * (1 + ‖u‖) := by
    have hrew : θ u = t * (⟪u, w.2⟫_ℝ - (t / 2) * ⟪w.1, w.2⟫_ℝ) := by simp only [θ]; ring
    rw [hrew, abs_mul, mul_assoc (|t|), mul_assoc (|t|)]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg t)
    calc |⟪u, w.2⟫_ℝ - (t / 2) * ⟪w.1, w.2⟫_ℝ|
        ≤ |⟪u, w.2⟫_ℝ| + |t / 2 * ⟪w.1, w.2⟫_ℝ| := abs_sub _ _
      _ = |⟪u, w.2⟫_ℝ| + |t / 2| * |⟪w.1, w.2⟫_ℝ| := by rw [abs_mul]
      _ ≤ ‖u‖ * ‖w.2‖ + 1 * (‖w.1‖ * ‖w.2‖) := by
          gcongr
          · exact abs_real_inner_le_norm _ _
          · rw [abs_div, Nat.abs_ofNat]; linarith
          · exact abs_real_inner_le_norm _ _
      _ = ‖w.2‖ * (‖u‖ + ‖w.1‖) := by ring
      _ ≤ ‖w.2‖ * ((1 + ‖w.1‖) * (1 + ‖u‖)) := by
          gcongr; linarith [mul_nonneg (norm_nonneg w.1) (norm_nonneg u)]
      _ = ‖w.2‖ * (1 + ‖w.1‖) * (1 + ‖u‖) := by ring
  let L : Eucl →L[ℝ] ℂ := Complex.I • (Complex.ofRealCLM.comp (innerSL ℝ w.2))
  have hL_norm : ‖L‖ ≤ ‖w.2‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg w.2) fun u ↦ by
    simp only [L, smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
      innerSL_apply_apply ℝ, norm_smul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs]; simpa [mul_comm] using abs_real_inner_le_norm w.2 u
  cases i with
  | zero =>
    rw [norm_iteratedFDeriv_zero]; change ‖μ y‖ ≤ _
    have hsplit : μ y = (t : ℂ)⁻¹ * (Complex.exp (Complex.I * (θ y : ℂ)) - 1 -
        Complex.I * (θ y : ℂ)) - Complex.I * (((t / 2) * ⟪w.1, w.2⟫_ℝ : ℝ) : ℂ) := by
      simp only [μ, θ]; have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0
      push_cast; field_simp [htC]; ring
    rw [hsplit]
    have h1 : ‖(t : ℂ)⁻¹ * (Complex.exp (Complex.I * (θ y : ℂ)) - 1 - Complex.I * (θ y : ℂ))‖ ≤
        |t| * (‖w.2‖ * (1 + ‖w.1‖)) ^ 2 * (1 + ‖y‖) ^ 2 := by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
      calc |t|⁻¹ * ‖Complex.exp (Complex.I * (θ y : ℂ)) - 1 - Complex.I * (θ y : ℂ)‖
          ≤ |t|⁻¹ * (θ y) ^ 2 := by gcongr; exact norm_exp_I_mul_ofReal_sub_one_sub_le (θ y)
        _ = |t|⁻¹ * |θ y| ^ 2 := by rw [sq_abs]
        _ ≤ |t|⁻¹ * (|t| * ‖w.2‖ * (1 + ‖w.1‖) * (1 + ‖y‖)) ^ 2 := by gcongr; exact hθ_bound y
        _ = |t| * (‖w.2‖ * (1 + ‖w.1‖)) ^ 2 * (1 + ‖y‖) ^ 2 := by
            have htpos : |t| ≠ 0 := abs_ne_zero.mpr ht0; field_simp [htpos]
    have h2 : ‖Complex.I * (((t / 2) * ⟪w.1, w.2⟫_ℝ : ℝ) : ℂ)‖ ≤
        |t| * (‖w.1‖ * ‖w.2‖) * (1 + ‖y‖) ^ 2 := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_div, Nat.abs_ofNat]
      calc (|t| / 2) * |⟪w.1, w.2⟫_ℝ| ≤ (|t| * 1) * (‖w.1‖ * ‖w.2‖) := by
            gcongr
            · linarith [abs_nonneg t]
            · exact abs_real_inner_le_norm w.1 w.2
        _ ≤ |t| * (‖w.1‖ * ‖w.2‖) * (1 + ‖y‖) ^ 2 := by
            rw [mul_one]; exact le_mul_of_one_le_right (by positivity) h1y_sq
    calc ‖(t : ℂ)⁻¹ * (Complex.exp (Complex.I * (θ y : ℂ)) - 1 - Complex.I * (θ y : ℂ)) -
            Complex.I * (((t / 2) * ⟪w.1, w.2⟫_ℝ : ℝ) : ℂ)‖
        ≤ |t| * M₀ * (1 + ‖y‖) ^ 2 := by
          have := (norm_sub_le _ _).trans (add_le_add h1 h2)
          simpa [M₀, add_mul, mul_add] using this
      _ ≤ |t| * max M₀ (max M₁ M₂) * (1 + ‖y‖) ^ 2 := by gcongr; exact le_max_left _ _
  | succ m =>
    cases m with
    | zero =>
      rw [norm_iteratedFDeriv_one]
      have hfd_θ : HasFDerivAt (fun u : Eucl ↦ Complex.I * (θ u : ℂ)) (t • L) y :=
        ((Complex.ofRealCLM.hasFDerivAt.comp y (((hasFDerivAt_inner_right w.2 y).const_mul
          t).sub_const (t ^ 2 / 2 * ⟪w.1, w.2⟫_ℝ))).const_mul Complex.I).congr_fderiv
          (by ext v; simp [L, innerSL_apply_apply ℝ]; ring)
      have hfd_μ : HasFDerivAt μ ((Complex.exp (Complex.I * (θ y : ℂ)) - 1) • L) y := by
        have hsub : HasFDerivAt (fun u ↦ (t : ℂ)⁻¹ * (Complex.exp (Complex.I * (θ u : ℂ)) - 1))
            ((Complex.exp (Complex.I * (θ y : ℂ))) • L) y :=
          ((hfd_θ.cexp.sub_const 1).const_mul (t : ℂ)⁻¹).congr_fderiv (by
            ext v; have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0
            simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_apply, smul_eq_mul]
            field_simp [htC]; rfl)
        have hlin : HasFDerivAt (fun u ↦ Complex.I * (⟪u, w.2⟫_ℝ : ℂ)) L y :=
          ((Complex.ofRealCLM.hasFDerivAt.comp y
            (hasFDerivAt_inner_right w.2 y)).const_mul Complex.I).congr_fderiv (by ext v; simp [L])
        exact (hsub.fun_sub hlin).congr_fderiv (by ext v; simp [sub_smul])
      change ‖fderiv ℝ μ y‖ ≤ _; rw [hfd_μ.fderiv, norm_smul]
      calc ‖Complex.exp (Complex.I * (θ y : ℂ)) - 1‖ * ‖L‖
          ≤ |θ y| * ‖w.2‖ := by
            gcongr; simpa [Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ y)
        _ ≤ (|t| * ‖w.2‖ * (1 + ‖w.1‖) * (1 + ‖y‖)) * ‖w.2‖ := by gcongr; exact hθ_bound y
        _ = |t| * M₁ * (1 + ‖y‖) := by simp only [M₁]; ring
        _ ≤ |t| * M₁ * (1 + ‖y‖) ^ 2 := by gcongr; exact le_self_pow₀ h1y two_ne_zero
        _ ≤ |t| * max M₀ (max M₁ M₂) * (1 + ‖y‖) ^ 2 := by
            gcongr; exact le_trans (le_max_left _ _) (le_max_right _ _)
    | succ k =>
      let c : ℂ := (t : ℂ)⁻¹ * Complex.exp (-Complex.I * ((t ^ 2 / 2 * ⟪w.1, w.2⟫_ℝ : ℝ) : ℂ))
      let ℓ : Eucl →L[ℝ] ℂ := ((t : ℂ) * Complex.I) • (Complex.ofRealCLM.comp (innerSL ℝ w.2))
      let aff : Eucl → ℂ := fun u ↦ (t : ℂ)⁻¹ + Complex.I * (⟪u, w.2⟫_ℝ : ℂ)
      have haff_d : fderiv ℝ aff = fun _ ↦ L := by
        ext u v
        have h2 : HasFDerivAt aff L u := (((Complex.ofRealCLM.hasFDerivAt.comp u
          (hasFDerivAt_inner_right w.2 u)).const_mul Complex.I).const_add (t : ℂ)⁻¹).congr_fderiv
          (by ext v'; simp [L])
        rw [h2.fderiv]
      have haff_zero : iteratedFDeriv ℝ (k + 2) aff y = 0 := by
        rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, haff_d,
          iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k), Pi.zero_apply, map_zero]
      have hμ_eq : μ = (fun u ↦ c * Complex.exp (ℓ u)) - aff := by
        ext u; simp only [μ, θ, c, ℓ, aff, Pi.sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
          Complex.ofRealCLM_apply, innerSL_apply_apply ℝ, real_inner_comm, smul_eq_mul]
        rw [mul_assoc, ← Complex.exp_add]
        have h1 : Complex.I * ((t * ⟪u, w.2⟫_ℝ - t ^ 2 / 2 * ⟪w.1, w.2⟫_ℝ : ℝ) : ℂ) =
            -Complex.I * ((t ^ 2 / 2 * ⟪w.1, w.2⟫_ℝ : ℝ) : ℂ) +
              ((t : ℂ) * Complex.I) * (⟪u, w.2⟫_ℝ : ℂ) := by push_cast; ring
        rw [h1]; ring
      have h_inner_cd : ContDiff ℝ ∞ (fun u : Eucl ↦ ⟪u, w.2⟫_ℝ) :=
        contDiff_iff_contDiffAt.mpr fun u ↦
          (innerSL ℝ w.2).contDiff.contDiffAt.congr_of_eventuallyEq
            (Eventually.of_forall fun x ↦ by simp [innerSL_apply_apply ℝ, real_inner_comm])
      have hc_cont : ContDiff ℝ ∞ (fun u : Eucl ↦ c * Complex.exp (ℓ u)) :=
        contDiff_const.mul ((Complex.contDiff_exp (𝕜 := ℂ)).restrict_scalars ℝ |>.comp ℓ.contDiff)
      have haff_cont : ContDiff ℝ ∞ aff :=
        contDiff_const.add (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp h_inner_cd))
      have h_cexp_eq : (fun u : Eucl ↦ c * Complex.exp (ℓ u)) =
          fun u ↦ c * Complex.exp (((t : ℂ) * Complex.I) * (⟪u, w.2⟫_ℝ : ℂ)) := by
        ext u; simp only [ℓ, smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
          innerSL_apply_apply ℝ, real_inner_comm, smul_eq_mul]
      change ‖iteratedFDeriv ℝ (k + 2) μ y‖ ≤ _
      rw [hμ_eq, iteratedFDeriv_sub_apply (hc_cont.contDiffAt.of_le (by simp))
        (haff_cont.contDiffAt.of_le (by simp)), haff_zero, sub_zero, h_cexp_eq]
      have hc_norm : ‖c‖ = |t|⁻¹ := by
        have hre : Complex.exp (-Complex.I * ((t ^ 2 / 2 * ⟪w.1, w.2⟫_ℝ : ℝ) : ℂ)) =
            Complex.exp (Complex.I * ((-(t ^ 2 / 2 * ⟪w.1, w.2⟫_ℝ) : ℝ) : ℂ)) := by
          congr 1; push_cast; ring
        rw [norm_mul, hre, norm_exp_I_ofReal_mul, mul_one, norm_inv, Complex.norm_real,
          Real.norm_eq_abs]
      have hle := norm_iteratedFDeriv_const_mul_cexp_inner_le c t w.2 (k + 2) y
      rw [hc_norm] at hle
      have hpow : ‖w.2‖ ^ (k + 2) ≤ M₂ :=
        (pow_le_pow_left₀ (norm_nonneg _) (by linarith) _).trans
          (pow_le_pow_right₀ (by linarith [norm_nonneg w.2]) (by omega))
      have ht_abs : |t| ≠ 0 := abs_ne_zero.mpr ht0
      calc ‖iteratedFDeriv ℝ (k + 2) (fun u ↦ c * Complex.exp (((t : ℂ) * Complex.I) *
            (⟪u, w.2⟫_ℝ : ℂ))) y‖
          ≤ |t|⁻¹ * (|t| * ‖w.2‖) ^ (k + 2) := hle
        _ = |t| ^ (k + 1) * ‖w.2‖ ^ (k + 2) := by
            rw [mul_pow, pow_succ' |t| (k + 1)]; field_simp [ht_abs]
        _ ≤ |t| ^ 1 * M₂ :=
            mul_le_mul (pow_le_pow_of_le_one (abs_nonneg t) ht1 (Nat.succ_pos k))
              hpow (by positivity) (by positivity)
        _ = |t| * M₂ := by rw [pow_one]
        _ ≤ |t| * M₂ * (1 + ‖y‖) ^ 2 := le_mul_of_one_le_right (by positivity) h1y_sq
        _ ≤ |t| * max M₀ (max M₁ M₂) * (1 + ‖y‖) ^ 2 := by
            gcongr; exact le_trans (le_max_right _ _) (le_max_right _ _)

private lemma norm_fderiv_fderiv_iteratedFDeriv_le (f : 𝓢(Eucl, F)) (n : ℕ) (u : Eucl) :
    ‖fderiv ℝ (fderiv ℝ (iteratedFDeriv ℝ n (⇑f))) u‖ ≤ ‖iteratedFDeriv ℝ (n + 2) (⇑f) u‖ := by
  let e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) ↦ Eucl) F
  have he_deriv : HasFDerivAt (fun x ↦ e (iteratedFDeriv ℝ (n + 1) (⇑f) x))
      (e.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (fderiv ℝ (iteratedFDeriv ℝ (n + 1) (⇑f)) u)) u :=
    e.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp u
      ((f.smooth ⊤).differentiable_iteratedFDeriv
        (mod_cast ENat.natCast_lt_top (n + 1)) u).hasFDerivAt
  rw [fderiv_iteratedFDeriv, show (e ∘ iteratedFDeriv ℝ (n + 1) (⇑f)) =
      fun x ↦ e (iteratedFDeriv ℝ (n + 1) (⇑f) x) from rfl, he_deriv.fderiv]
  calc ‖e.toContinuousLinearEquiv.toContinuousLinearMap.comp
          (fderiv ℝ (iteratedFDeriv ℝ (n + 1) (⇑f)) u)‖
      ≤ ‖e.toContinuousLinearEquiv.toContinuousLinearMap‖ *
          ‖fderiv ℝ (iteratedFDeriv ℝ (n + 1) (⇑f)) u‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * ‖iteratedFDeriv ℝ (n + 2) (⇑f) u‖ := by
        rw [norm_fderiv_iteratedFDeriv]; gcongr
        exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp [e.norm_map]
    _ = ‖iteratedFDeriv ℝ (n + 2) (⇑f) u‖ := one_mul _

private lemma tendsto_slope_sub_compSubConstCLM (a : Eucl) (f : 𝓢(Eucl, F)) :
    Tendsto (fun t : ℝ ↦ t⁻¹ • (compSubConstCLM ℂ (t • a) f - f) + ∂_{a} f) (𝓝[≠] 0) (𝓝 0) := by
  refine tendsto_zero_of_seminorm_le_mul_abs _ fun k n ↦ ?_
  set S := (Finset.Iic (k, n + 2)).sup (schwartzSeminormFamily ℂ _ _) f
  set B₀ : ℝ := (1 + ‖a‖) ^ k * 2 ^ k * S
  refine ⟨B₀ * ‖a‖ ^ 2, by positivity, (1 + ‖a‖)⁻¹, by positivity, fun {t} ht0 ht_lt ↦ ?_⟩
  have ht_le_one : |t| ≤ 1 := ht_lt.le.trans (inv_le_one_of_one_le₀ (by linarith [norm_nonneg a]))
  refine seminorm_le_bound ℂ k n _ (by positivity) fun y ↦ ?_
  let f₁ : Eucl → F := fun u ↦ f (u - t • a)
  have hfun : (⇑(t⁻¹ • (compSubConstCLM ℂ (t • a) f - f) + ∂_{a} f) : Eucl → F) =
      (t⁻¹ • (f₁ - ⇑f)) + ⇑(∂_{a} f : 𝓢(Eucl, F)) := by ext u; simp [f₁]
  have hf₁ : ContDiff ℝ ∞ f₁ := (f.smooth ⊤).comp (contDiff_id.sub contDiff_const)
  have hsub_cd : ContDiffAt ℝ n (f₁ - ⇑f) y :=
    (hf₁.sub (f.smooth ⊤)).contDiffAt.of_le (mod_cast le_top)
  have hsmul_cd : ContDiffAt ℝ n (t⁻¹ • (f₁ - ⇑f)) y :=
    ((hf₁.sub (f.smooth ⊤)).const_smul t⁻¹).contDiffAt.of_le (mod_cast le_top)
  have hda_cd : ContDiffAt ℝ n (⇑(∂_{a} f : 𝓢(Eucl, F))) y :=
    ((∂_{a} f).smooth ⊤).contDiffAt.of_le (mod_cast le_top)
  have hiter : iteratedFDeriv ℝ n ((t⁻¹ • (f₁ - ⇑f)) + ⇑(∂_{a} f : 𝓢(Eucl, F))) y =
      t⁻¹ • (iteratedFDeriv ℝ n (⇑f) (y - t • a) - iteratedFDeriv ℝ n (⇑f) y) +
        fderiv ℝ (iteratedFDeriv ℝ n (⇑f)) y a := by
    rw [iteratedFDeriv_add_apply hsmul_cd hda_cd, iteratedFDeriv_const_smul_apply hsub_cd,
      iteratedFDeriv_sub_apply (hf₁.contDiffAt.of_le (mod_cast le_top))
        ((f.smooth ⊤).contDiffAt.of_le (mod_cast le_top)),
      iteratedFDeriv_comp_sub, iteratedFDeriv_lineDerivOp]
  rw [hfun, hiter]
  by_cases hy : ‖y‖ ^ k = 0
  · rw [hy, zero_mul]; positivity
  · have hy_pos : 0 < ‖y‖ ^ k := lt_of_le_of_ne (by positivity) (Ne.symm hy)
    let g := iteratedFDeriv ℝ n (⇑f)
    have hg_smooth : ContDiff ℝ ∞ g := (f.smooth ⊤).iteratedFDeriv_right (by simp)
    have hdg_diff : Differentiable ℝ (fderiv ℝ g) :=
      (hg_smooth.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero
    have hg_diff : Differentiable ℝ g := hg_smooth.differentiable (by simp)
    let seg := segment ℝ y (y - t • a)
    have hseg : seg ⊆ Metric.closedBall y ‖t • a‖ :=
      (convex_closedBall y ‖t • a‖).segment_subset (Metric.mem_closedBall_self (norm_nonneg _))
        (by simp [Metric.mem_closedBall])
    have hD2 : ∀ u ∈ seg, ‖fderiv ℝ (fderiv ℝ g) u‖ ≤ B₀ / ‖y‖ ^ k := fun u hu ↦ by
      have hu_dist : dist u y ≤ ‖t • a‖ := Metric.mem_closedBall.mp (hseg hu)
      have hta1 : ‖t • a‖ ≤ ‖a‖ := by
        rw [norm_smul, Real.norm_eq_abs]; exact mul_le_of_le_one_left (norm_nonneg a) ht_le_one
      have hyu : ‖y‖ ≤ (1 + ‖a‖) * (1 + ‖u‖) := by
        have hy' : ‖y‖ ≤ ‖u‖ + ‖a‖ := by
          calc ‖y‖ = ‖u + (y - u)‖ := by abel_nf
            _ ≤ ‖u‖ + ‖y - u‖ := norm_add_le _ _
            _ = ‖u‖ + dist u y := by rw [dist_eq_norm, norm_sub_rev]
            _ ≤ ‖u‖ + ‖a‖ := by linarith
        linarith [mul_nonneg (norm_nonneg a) (norm_nonneg u)]
      have hsup := f.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (k, n + 2)) le_rfl le_rfl u
      refine (le_div_iff₀' hy_pos).2 ?_
      calc ‖y‖ ^ k * ‖fderiv ℝ (fderiv ℝ g) u‖
          ≤ ((1 + ‖a‖) * (1 + ‖u‖)) ^ k * ‖iteratedFDeriv ℝ (n + 2) (⇑f) u‖ :=
            mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hyu _)
              (norm_fderiv_fderiv_iteratedFDeriv_le f n u) (norm_nonneg _) (by positivity)
        _ = (1 + ‖a‖) ^ k * ((1 + ‖u‖) ^ k * ‖iteratedFDeriv ℝ (n + 2) (⇑f) u‖) := by
            rw [mul_pow]; ring
        _ ≤ (1 + ‖a‖) ^ k * (2 ^ k * S) := mul_le_mul_of_nonneg_left hsup (by positivity)
        _ = B₀ := by ring
    have hD1 : ∀ u ∈ seg, ‖fderiv ℝ g u - fderiv ℝ g y‖ ≤ (B₀ / ‖y‖ ^ k) * (|t| * ‖a‖) :=
      fun u hu ↦ by
      have hmv1 := (convex_segment y (y - t • a)).norm_image_sub_le_of_norm_fderiv_le
        (fun x _ ↦ hdg_diff x) hD2 (left_mem_segment ℝ y (y - t • a)) hu
      have huy : ‖u - y‖ ≤ |t| * ‖a‖ := by
        simpa [dist_eq_norm, norm_smul, Real.norm_eq_abs] using Metric.mem_closedBall.mp (hseg hu)
      exact hmv1.trans (mul_le_mul_of_nonneg_left huy (by positivity))
    have hmv2 := (convex_segment y (y - t • a)).norm_image_sub_le_of_norm_fderiv_le'
      (fun x _ ↦ hg_diff x) hD1 (left_mem_segment ℝ y (y - t • a))
      (right_mem_segment ℝ y (y - t • a))
    have hrew : g (y - t • a) - g y - (fderiv ℝ g y) ((y - t • a) - y) =
        g (y - t • a) - g y + t • fderiv ℝ g y a := by
      rw [sub_sub_cancel_left, map_neg, map_smul, sub_neg_eq_add]
    rw [hrew, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs] at hmv2
    have hrew2 : t⁻¹ • (g (y - t • a) - g y) + fderiv ℝ g y a =
        t⁻¹ • (g (y - t • a) - g y + t • fderiv ℝ g y a) := by
      rw [smul_add, smul_smul, inv_mul_cancel₀ ht0, one_smul]
    rw [hrew2, norm_smul, Real.norm_eq_abs, abs_inv]
    have ht_abs : |t| ≠ 0 := abs_ne_zero.mpr ht0
    calc ‖y‖ ^ k * (|t|⁻¹ * ‖g (y - t • a) - g y + t • fderiv ℝ g y a‖)
        ≤ ‖y‖ ^ k * (|t|⁻¹ * ((B₀ / ‖y‖ ^ k) * (|t| * ‖a‖) * (|t| * ‖a‖))) := by gcongr
      _ = B₀ * ‖a‖ ^ 2 * |t| := by field_simp [hy_pos.ne', ht_abs]

/-- Schwartz-topology directional differentiability of `t ↦ weylOpCLE (-(t • w)) f` at `0`:
`t⁻¹ • (W_{-t w} f - f) → -i σ(w, R) f` in `𝓢(E, F)` as `t → 0`, `t ≠ 0`. -/
theorem tendsto_slope_weylOpCLE_neg (w : Eucl × Eucl) (f : 𝓢(Eucl, F)) :
    Tendsto (fun t : ℝ ↦ t⁻¹ • (weylOpCLE (-(t • w)) f - f)) (𝓝[≠] 0)
      (𝓝 (-Complex.I • sympOpCLM w f)) := by
  let T₁ : ℝ → 𝓢(Eucl, F) := fun t ↦ t⁻¹ • (compSubConstCLM ℂ (t • w.1) f - f) + ∂_{w.1} f
  let μ : ℝ → Eucl → ℂ := fun t y ↦
    (t : ℂ)⁻¹ * (Complex.exp (Complex.I *
      ((t * ⟪y, w.2⟫_ℝ - t ^ 2 / 2 * ⟪w.1, w.2⟫_ℝ : ℝ) : ℂ)) - 1) -
      Complex.I * (⟪y, w.2⟫_ℝ : ℂ)
  let T₂ : ℝ → 𝓢(Eucl, F) := fun t ↦ smulLeftCLM F (μ t) (compSubConstCLM ℂ (t • w.1) f)
  let T₃ : ℝ → 𝓢(Eucl, F) := fun t ↦
    smulLeftCLM F (fun y ↦ Complex.I * (⟪y, w.2⟫_ℝ : ℂ)) (compSubConstCLM ℂ (t • w.1) f - f)
  have hT₁ : Tendsto T₁ (𝓝[≠] 0) (𝓝 0) := tendsto_slope_sub_compSubConstCLM w.1 f
  have hT₃ : Tendsto T₃ (𝓝[≠] 0) (𝓝 0) := by
    have hc : Continuous fun t : ℝ ↦ -(t • w.1) := by fun_prop
    have h0 : Tendsto (fun t : ℝ ↦ compSubConstCLM ℂ (-(-(t • w.1))) f) (𝓝 0) (𝓝 f) :=
      (tendsto_compSubConstCLM_neg f).comp (by simpa using hc.tendsto 0)
    have hsub : Tendsto (fun t : ℝ ↦ compSubConstCLM ℂ (t • w.1) f - f) (𝓝 0) (𝓝 0) := by
      simpa [neg_neg] using (tendsto_sub_nhds_zero_iff.mpr h0)
    have hL : Continuous (smulLeftCLM F (fun y : Eucl ↦ Complex.I * (⟪y, w.2⟫_ℝ : ℂ)) :
        𝓢(Eucl, F) →L[ℂ] 𝓢(Eucl, F)) := ContinuousLinearMap.continuous _
    have h1 : Tendsto (fun t : ℝ ↦ smulLeftCLM F (fun y : Eucl ↦ Complex.I * (⟪y, w.2⟫_ℝ : ℂ))
        (compSubConstCLM ℂ (t • w.1) f - f)) (𝓝 0) (𝓝 0) := by
      simpa only [Function.comp_def, map_zero] using (hL.tendsto 0).comp hsub
    exact h1.mono_left nhdsWithin_le_nhds
  have hT₂ : Tendsto T₂ (𝓝[≠] 0) (𝓝 0) := by
    refine tendsto_zero_of_seminorm_le_mul_abs T₂ fun k n ↦ ?_
    obtain ⟨M, hM, hM_bd⟩ := exists_bound_iteratedFDeriv_weylPhaseSlope w n
    set S := (Finset.Iic (k + 2, n)).sup (schwartzSeminormFamily ℂ _ _) f
    refine ⟨((n : ℝ) + 1) * (n.choose (n / 2) : ℝ) * M * 4 ^ (k + 2) * S, by positivity,
      (1 + ‖w.1‖)⁻¹, by positivity, fun {t} ht0 ht_lt ↦ ?_⟩
    have ht1 : |t| ≤ 1 := ht_lt.le.trans (inv_le_one_of_one_le₀ (by linarith [norm_nonneg w.1]))
    have htw1 : ‖-(t • w.1)‖ ≤ 1 := by
      rw [norm_neg, norm_smul, Real.norm_eq_abs]
      calc |t| * ‖w.1‖ ≤ (1 + ‖w.1‖)⁻¹ * ‖w.1‖ := by gcongr
        _ ≤ (1 + ‖w.1‖)⁻¹ * (1 + ‖w.1‖) := by gcongr; linarith
        _ = 1 := inv_mul_cancel₀ (by positivity)
    have hbd := seminorm_smulLeftCLM_compSubConst_le k 2 n f (hasTemperateGrowth_weylPhaseSlope w t)
      (by positivity) (fun i hi y ↦ hM_bd ht0 ht1 i hi y) htw1
    rw [neg_neg] at hbd; exact hbd.trans_eq (by dsimp only [S]; rw [add_comm k 2]; ring)
  have hsub_eq : (fun t : ℝ ↦ t⁻¹ • (weylOpCLE (-(t • w)) f - f) - (-Complex.I • sympOpCLM w f)) =
      fun t ↦ T₁ t + T₂ t + T₃ t := by
    ext t y
    have hlin_tg : (fun y : Eucl ↦ Complex.I * (⟪y, w.2⟫_ℝ : ℂ)).HasTemperateGrowth :=
      (Function.HasTemperateGrowth.const Complex.I).mul (hasTemperateGrowth_inner_complex w.2)
    simp only [T₁, T₂, T₃, sub_apply, add_apply, smul_apply, weylOpCLE_apply, weylOpFun_apply,
      compSubConstCLM_apply, sympOpCLM_apply, RCLike.real_smul_eq_coe_smul (K := ℂ)]
    rw [smulLeftCLM_apply_apply (hasTemperateGrowth_weylPhaseSlope w t),
      smulLeftCLM_apply_apply hlin_tg]
    simp only [compSubConstCLM_apply, sub_apply]
    have hphase_eq : Complex.exp (-Complex.I *
        ((⟪y, (-(t • w)).2⟫_ℝ + (2 : ℝ)⁻¹ * ⟪(-(t • w)).1, (-(t • w)).2⟫_ℝ : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((t * ⟪y, w.2⟫_ℝ - t ^ 2 / 2 * ⟪w.1, w.2⟫_ℝ : ℝ) : ℂ)) := by
      congr 1; simp only [Prod.fst_neg, Prod.snd_neg, Prod.smul_fst, Prod.smul_snd, inner_neg_left,
        inner_neg_right, real_inner_smul_left, real_inner_smul_right]; push_cast; ring
    have hy_eq : y + (-(t • w)).1 = y - t • w.1 := by simp [sub_eq_add_neg]
    rw [hphase_eq, hy_eq]; push_cast
    set e := Complex.exp (Complex.I *
      ((t : ℂ) * (⟪y, w.2⟫_ℝ : ℂ) - (t : ℂ) ^ 2 / 2 * (⟪w.1, w.2⟫_ℝ : ℂ)))
    set c_t : ℂ := (t : ℂ)⁻¹
    set r_y : ℂ := (⟪y, w.2⟫_ℝ : ℂ)
    set v₁ := f (y - t • w.1)
    set v₀ := f y
    set d₀ := ∂_{w.1} f y
    have h_lhs : c_t • (e • v₁ - v₀) - (-Complex.I • (-Complex.I • d₀ - r_y • v₀)) =
        (c_t * e) • v₁ - c_t • v₀ + d₀ - (Complex.I * r_y) • v₀ := by
      simp only [smul_sub, smul_smul, neg_smul, sub_neg_eq_add, smul_neg, neg_neg,
        Complex.I_mul_I, one_smul, neg_mul]; abel
    have h_rhs : (c_t • (v₁ - v₀) + d₀) + (c_t * (e - 1) - Complex.I * r_y) • v₁ +
        (Complex.I * r_y) • (v₁ - v₀) =
        (c_t * e) • v₁ - c_t • v₀ + d₀ - (Complex.I * r_y) • v₀ := by
      simp only [smul_sub, sub_smul, mul_sub, mul_one]; abel
    exact h_lhs.trans h_rhs.symm
  rw [← tendsto_sub_nhds_zero_iff, hsub_eq]
  simpa using (hT₁.add hT₂).add hT₃

end WeylSchwartz

end SchwartzMap

/-! ### 4. Unitary Weyl operators on `L²(E, K)` -/

namespace MeasureTheory.Lp

section WeylLp

variable {d : ℕ} {K : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K]
local notation "Eucl" => EuclideanSpace ℝ (Fin d)

/-- The unitary Weyl displacement operator `W_z` on `L²(EuclideanSpace ℝ (Fin d), K)` as a
`ℂ`-linear isometric equivalence. -/
def weylOpLp (z : Eucl × Eucl) :
    Lp K 2 (volume : Measure Eucl) ≃ₗᵢ[ℂ] Lp K 2 (volume : Measure Eucl) :=
  let tr : Lp K 2 (volume : Measure Eucl) ≃ₗᵢ[ℂ] Lp K 2 (volume : Measure Eucl) :=
    compMeasurePreservingₗᵢEquiv ℂ (measurePreserving_add_right (volume : Measure Eucl) z.1)
      (measurePreserving_add_right (volume : Measure Eucl) (-z.1))
      (EventuallyEq.of_eq (funext fun y ↦ by simp))
  let φ : Eucl → ℂ := fun y ↦
    Complex.exp (-Complex.I * ((⟪y, z.2⟫_ℝ + (2 : ℝ)⁻¹ * ⟪z.1, z.2⟫_ℝ : ℝ) : ℂ))
  let hφ_norm : ∀ y, ‖φ y‖ = 1 := fun y ↦ by
    have h : φ y =
        Complex.exp (((-(⟪y, z.2⟫_ℝ + (2 : ℝ)⁻¹ * ⟪z.1, z.2⟫_ℝ) : ℝ) : ℂ) * Complex.I) := by
      simp only [φ]; congr 1; push_cast; ring
    rw [h, Complex.norm_exp_ofReal_mul_I]
  let hmem : MemLp φ ∞ (volume : Measure Eucl) :=
    memLp_top_of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1
      (Eventually.of_forall fun y ↦ (hφ_norm y).le)
  let a : Lp ℂ ∞ (volume : Measure Eucl) := hmem.toLp φ
  let ha_norm : ∀ᵐ y ∂(volume : Measure Eucl), ‖a y‖ = 1 := by
    filter_upwards [hmem.coeFn_toLp] with y hy; rw [hy]; exact hφ_norm y
  let ha_star : star a * a = 1 := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_mul (star a) a, Lp.coeFn_star a, hmem.coeFn_toLp,
      Lp.coeFn_one (E := ℂ) (μ := (volume : Measure Eucl))] with y hmul hstar ha h1
    rw [hmul, Pi.mul_apply, hstar, Pi.star_apply, ha, h1, Pi.one_apply, Complex.star_def,
      Complex.conj_mul', hφ_norm y]
    norm_num
  let ha_mul_star : a * star a = 1 := by rwa [mul_comm]
  let mult : Lp K 2 (volume : Measure Eucl) ≃ₗᵢ[ℂ] Lp K 2 (volume : Measure Eucl) :=
    { toLinearEquiv :=
        { toFun := multiplicationOperator a, invFun := multiplicationOperator (star a)
          map_add' := (multiplicationOperator a).map_add
          map_smul' := (multiplicationOperator a).map_smul
          left_inv := fun f ↦ by
            change (multiplicationOperator (E := K) (star a) ∘L multiplicationOperator a) f = f
            rw [multiplicationOperator_comp_multiplicationOperator, ha_star,
              ← map_one (algebraMap ℂ (Lp ℂ ∞ _)), multiplicationOperator_algebraMap, one_smul]
            rfl
          right_inv := fun f ↦ by
            change (multiplicationOperator (E := K) a ∘L multiplicationOperator (star a)) f = f
            rw [multiplicationOperator_comp_multiplicationOperator, ha_mul_star,
              ← map_one (algebraMap ℂ (Lp ℂ ∞ _)), multiplicationOperator_algebraMap, one_smul]
            rfl }
      norm_map' := norm_multiplicationOperator_apply_of_ae_norm_eq_one ha_norm }
  tr.trans mult

/-- Almost-everywhere pointwise action of `MeasureTheory.Lp.weylOpLp`:
`weylOpLp z u =ᵐ[volume] SchwartzMap.weylOpFun z u`. -/
theorem coeFn_weylOpLp (z : Eucl × Eucl) (u : Lp K 2 (volume : Measure Eucl)) :
    ⇑(weylOpLp z u) =ᵐ[volume] SchwartzMap.weylOpFun z u := by
  let φ : Eucl → ℂ := fun y ↦
    Complex.exp (-Complex.I * ((⟪y, z.2⟫_ℝ + (2 : ℝ)⁻¹ * ⟪z.1, z.2⟫_ℝ : ℝ) : ℂ))
  have hmem : MemLp φ ∞ (volume : Measure Eucl) :=
    memLp_top_of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1
      (Eventually.of_forall fun y ↦ by
        have h : φ y = Complex.exp
            (((-(⟪y, z.2⟫_ℝ + (2 : ℝ)⁻¹ * ⟪z.1, z.2⟫_ℝ) : ℝ) : ℂ) * Complex.I) := by
          simp only [φ]; congr 1; push_cast; ring
        rw [h, Complex.norm_exp_ofReal_mul_I])
  let tr : Lp K 2 (volume : Measure Eucl) ≃ₗᵢ[ℂ] Lp K 2 (volume : Measure Eucl) :=
    compMeasurePreservingₗᵢEquiv ℂ (measurePreserving_add_right (volume : Measure Eucl) z.1)
      (measurePreserving_add_right (volume : Measure Eucl) (-z.1))
      (EventuallyEq.of_eq (funext fun y ↦ by simp))
  filter_upwards [multiplicationOperator_ae (E := K) (hmem.toLp φ) (tr u), hmem.coeFn_toLp,
    coeFn_compMeasurePreservingₗᵢEquiv ℂ (E := K) (p := 2)
      (measurePreserving_add_right (volume : Measure Eucl) z.1)
      (measurePreserving_add_right (volume : Measure Eucl) (-z.1))
      (EventuallyEq.of_eq (funext fun y ↦ by simp)) u] with y hy1 hy2 hy3
  change (multiplicationOperator (E := K) (hmem.toLp φ) (tr u)) y = _
  rw [hy1, hy2, hy3]; rfl

/-- Compatibility between `MeasureTheory.Lp.weylOpLp` and `SchwartzMap.weylOpCLE` under
`SchwartzMap.toLp`. -/
@[simp, grind =]
theorem weylOpLp_toLp (z : Eucl × Eucl) (f : 𝓢(Eucl, K)) :
    weylOpLp z (f.toLp 2) = (SchwartzMap.weylOpCLE z f).toLp 2 := by
  refine Lp.ext ?_
  filter_upwards [coeFn_weylOpLp z (f.toLp 2),
    (measurePreserving_add_right (volume : Measure Eucl) z.1).quasiMeasurePreserving.ae_eq_comp
      (f.coeFn_toLp 2 volume),
    (SchwartzMap.weylOpCLE z f).coeFn_toLp 2 volume] with y hy htr hcle
  change (f.toLp 2) (y + z.1) = f (y + z.1) at htr
  rw [hy, SchwartzMap.weylOpFun_apply, htr, hcle, SchwartzMap.weylOpCLE_apply,
    SchwartzMap.weylOpFun_apply]

/-- The `L²` Weyl operator at `0` is the identity equivalence. -/
@[simp, grind =]
theorem weylOpLp_zero :
    weylOpLp (d := d) (K := K) 0 = LinearIsometryEquiv.refl ℂ (Lp K 2 (volume : Measure Eucl)) := by
  refine LinearIsometryEquiv.ext fun u ↦ Lp.ext ?_
  filter_upwards [coeFn_weylOpLp (d := d) (K := K) 0 u] with y hy
  rw [hy, SchwartzMap.weylOpFun_apply]
  simp only [Prod.fst_zero, Prod.snd_zero, inner_zero_right, mul_zero, add_zero,
    Complex.ofReal_zero, Complex.exp_zero, one_smul]
  rfl

/-- Projective Weyl canonical commutation relation on `L²(E, K)`:
`weylOpLp z₁ (weylOpLp z₂ u) = exp(-(i/2) σ(z₁, z₂)) • weylOpLp (z₁ + z₂) u`. -/
@[simp, grind =]
theorem weylOpLp_apply_weylOpLp (z₁ z₂ : Eucl × Eucl) (u : Lp K 2 (volume : Measure Eucl)) :
    weylOpLp z₁ (weylOpLp z₂ u) =
      Complex.exp (-(Complex.I / 2) * (PhaseSpace.sympForm z₁ z₂ : ℂ)) •
        weylOpLp (z₁ + z₂) u := by
  refine Lp.ext ?_
  filter_upwards [coeFn_weylOpLp z₁ (weylOpLp z₂ u),
    (measurePreserving_add_right (volume : Measure Eucl) z₁.1).quasiMeasurePreserving.ae_eq_comp
      (coeFn_weylOpLp z₂ u),
    Lp.coeFn_smul (Complex.exp (-(Complex.I / 2) * (PhaseSpace.sympForm z₁ z₂ : ℂ)))
      (weylOpLp (z₁ + z₂) u),
    coeFn_weylOpLp (z₁ + z₂) u] with y hy1 hy2 hsmul hy12
  change (weylOpLp z₂ u) (y + z₁.1) = SchwartzMap.weylOpFun z₂ u (y + z₁.1) at hy2
  rw [hy1, hsmul, Pi.smul_apply, hy12, SchwartzMap.weylOpFun_apply, hy2,
    ← SchwartzMap.weylOpFun_apply]
  exact SchwartzMap.weylOpFun_weylOpFun z₁ z₂ u y

/-- The inverse of `weylOpLp z` is `weylOpLp (-z)`. -/
@[simp, grind =]
theorem weylOpLp_symm (z : Eucl × Eucl) : (weylOpLp (d := d) (K := K) z).symm = weylOpLp (-z) := by
  refine LinearIsometryEquiv.ext fun u ↦ ?_
  rw [LinearIsometryEquiv.symm_apply_eq, weylOpLp_apply_weylOpLp]; simp

end WeylLp

end MeasureTheory.Lp

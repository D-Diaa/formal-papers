/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.Completion
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_2_1P1.QuotientGroup
public import PaperLib.Analysis.MellinTransform.Strip
public import Mathlib.Analysis.LocallyConvex.StrongTopology
public import Mathlib.Analysis.LocallyConvex.WithSeminorms

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import TauCeti.Analysis.Calculus.ContDiff.FTaylorSeries

/-!
# Exponentially Decaying Schwartz Space $\mathcal{S}_E(\mathbb{R}_{>0})$

This module constructs the Fréchet space $\mathcal{S}_E(\mathbb{R}_{>0})$ of smooth functions
$f : \mathbb{R}_{>0} \to \mathbb{C}$ whose Euler derivatives $(t\partial_t)^k f(t)$ decay faster
than every exponential $e^{-N|\log t|}$ ($N \in \mathbb{N}$), i.e. faster than every positive and
negative power of $t$ near $0$ and $+\infty$:

1. **Carrier, Fréchet topology, and Euler/dilation operators**:
   `LocallyConvex.ExpSchwartzPosReal` (realized on `ℝ≥0ˣ`), its generating seminorm family
   `ExpSchwartzPosReal.seminorm k N` (supremum of $e^{N|u|} \|(\partial_u)^k (f \circ \exp)(u)\| =
   e^{N|\log t|} \|(t\partial_t)^k f(t)\|$), canonical `UniformSpace`, `IsUniformAddGroup`,
   `LocallyConvexSpace ℂ`, `T2Space`, `CompleteSpace`, and `IsFrechetSpace ℂ`, together with the
   continuous linear Euler operator `ExpSchwartzPosReal.eulerDerivCLM`, multiplicative dilation
   automorphisms `ExpSchwartzPosReal.dilateCLM` / `ExpSchwartzPosReal.dilateCLE`, smooth
   compactly supported constructor `ExpSchwartzPosReal.ofLogCompactSupport`, bounded-derivative
   multiplication `ExpSchwartzPosReal.mulLogBounded`, and point evaluation
   `ExpSchwartzPosReal.evalCLM`.
2. **Concrete non-vacuity witness and entire Mellin transform**:
   the log-Gaussian `ExpSchwartzPosReal.logGaussian` ($t \mapsto e^{-(\log t)^2}$), establishing
   `Nontrivial ExpSchwartzPosReal`, together with convergence of `mellin f.toRealFun s` for every
   $s \in \mathbb{C}$, the logarithmic pullback formula
   `mellin f.toRealFun s = ∫ u : ℝ, Complex.exp (s * u) * f.logPullback u`, the continuous
   functional `ExpSchwartzPosReal.mellinCLM s : StrongDual ℂ ExpSchwartzPosReal`, and its
   multiplicative dilation equivariance.

## Main declarations

- `LocallyConvex.ExpSchwartzPosReal`, `LocallyConvex.ExpSchwartzPosReal.logPullback`,
  `LocallyConvex.ExpSchwartzPosReal.toRealFun`, `LocallyConvex.ExpSchwartzPosReal.seminorm`
- `LocallyConvex.ExpSchwartzPosReal.withSeminorms`,
  `LocallyConvex.ExpSchwartzPosReal.instCompleteSpace`,
  `LocallyConvex.ExpSchwartzPosReal.instIsFrechetSpace`
- `LocallyConvex.ExpSchwartzPosReal.eulerDeriv`, `LocallyConvex.ExpSchwartzPosReal.eulerDerivCLM`,
  `LocallyConvex.ExpSchwartzPosReal.dilate`, `LocallyConvex.ExpSchwartzPosReal.dilateCLM`,
  `LocallyConvex.ExpSchwartzPosReal.dilateCLE`
- `LocallyConvex.ExpSchwartzPosReal.ofLogCompactSupport`,
  `LocallyConvex.ExpSchwartzPosReal.mulLogBounded`,
  `LocallyConvex.ExpSchwartzPosReal.seminorm_mulLogBounded_le`,
  `LocallyConvex.ExpSchwartzPosReal.evalCLM`
- `LocallyConvex.ExpSchwartzPosReal.logGaussian`,
  `LocallyConvex.ExpSchwartzPosReal.mellinConvergent`,
  `LocallyConvex.ExpSchwartzPosReal.mellin_eq_integral_logPullback`,
  `LocallyConvex.ExpSchwartzPosReal.mellinCLM`,
  `LocallyConvex.ExpSchwartzPosReal.mellinCLM_dilateCLM`

## Source correspondence

Supports the domain space $\mathcal{S}_E(\mathbb{R}_{>0})$ of the monogenic periodization operator
$\Phi_\gamma : \mathcal{S}_E(\mathbb{R}_{>0}) \to \mathcal{S}(\mathbb{R}_{>0}/\gamma^{\mathbb{Z}})$
and its Mellin–Fourier intertwining.
-/

@[expose] public section

open Filter MeasureTheory Set Topology UniformSpace
open scoped BigOperators BoundedContinuousFunction ComplexConjugate ENNReal NNReal Real Uniformity

namespace LocallyConvex

/-! ### 1. Carrier, algebraic structure, and generating seminorms -/

/-- The space $\mathcal{S}_E(\mathbb{R}_{>0})$ of smooth functions `f : ℝ≥0ˣ → ℂ` whose Euler
derivatives `(t ∂_t)^k f(t)` decay faster than `exp (-N * |log t|)` for all `k, N : ℕ`. -/
structure ExpSchwartzPosReal where
  /-- The underlying function `ℝ≥0ˣ → ℂ`. -/
  toFun : ℝ≥0ˣ → ℂ
  /-- Smoothness of the logarithmic pullback `u ↦ f (exp u)` on `ℝ`. -/
  smooth' : ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ ↦ toFun (expPosReal u))
  /-- Exponential decay of all derivatives of `u ↦ f (exp u)` at every exponential rate `N : ℕ`. -/
  decay' : ∀ k N : ℕ, ∃ C : ℝ, ∀ u : ℝ,
    Real.exp ((N : ℝ) * |u|) * ‖iteratedDeriv k (fun v : ℝ ↦ toFun (expPosReal v)) u‖ ≤ C

namespace ExpSchwartzPosReal

instance : FunLike ExpSchwartzPosReal ℝ≥0ˣ ℂ where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

@[ext]
theorem ext {f g : ExpSchwartzPosReal} (h : ∀ t : ℝ≥0ˣ, f t = g t) : f = g :=
  DFunLike.ext f g h

/-- The logarithmic pullback `u ↦ f (expPosReal u)` on `ℝ`. -/
noncomputable def logPullback (f : ExpSchwartzPosReal) (u : ℝ) : ℂ :=
  f (expPosReal u)

theorem logPullback_def (f : ExpSchwartzPosReal) (u : ℝ) :
    f.logPullback u = f (expPosReal u) := rfl

/-- Smoothness of `f.logPullback` on `ℝ`. -/
theorem contDiff_logPullback (f : ExpSchwartzPosReal) :
    ContDiff ℝ (⊤ : ℕ∞) f.logPullback :=
  f.smooth'

/-- Extension of `f : ExpSchwartzPosReal` by zero to a real-variable function `ℝ → ℂ`. -/
noncomputable def toRealFun (f : ExpSchwartzPosReal) (t : ℝ) : ℂ :=
  if ht : 0 < t then f (posRealUnit t ht) else 0

@[simp]
theorem toRealFun_of_pos (f : ExpSchwartzPosReal) {t : ℝ} (ht : 0 < t) :
    f.toRealFun t = f (posRealUnit t ht) :=
  dite_eq_left ht

theorem toRealFun_of_nonpos (f : ExpSchwartzPosReal) {t : ℝ} (ht : t ≤ 0) :
    f.toRealFun t = 0 :=
  dite_eq_right (not_lt.mpr ht)

@[simp]
theorem toRealFun_exp (f : ExpSchwartzPosReal) (u : ℝ) :
    f.toRealFun (Real.exp u) = f.logPullback u := by
  rw [toRealFun_of_pos f (Real.exp_pos u)]
  rfl

/-- `f.toRealFun` is `C^∞` on `(0, ∞)`. -/
theorem contDiffOn_toRealFun (f : ExpSchwartzPosReal) :
    ContDiffOn ℝ (⊤ : ℕ∞) f.toRealFun (Set.Ioi 0) := by
  refine contDiff_comp_exp_iff_contDiffOn_Ioi.mp ?_
  have h : (fun u : ℝ ↦ f.toRealFun (Real.exp u)) = f.logPullback :=
    funext fun u ↦ f.toRealFun_exp u
  rw [h]
  exact f.contDiff_logPullback

/-- Exact Euler-operator conjugacy: `iteratedDeriv k f.logPullback u` equals
`(MeasureTheory.eulerHomogOp^[k] f.toRealFun) (Real.exp u)`. -/
theorem iteratedDeriv_logPullback_eq_eulerHomogOp (f : ExpSchwartzPosReal) (k : ℕ) (u : ℝ) :
    iteratedDeriv k f.logPullback u =
      (MeasureTheory.eulerHomogOp^[k] f.toRealFun) (Real.exp u) := by
  have hcongr : (fun v : ℝ ↦ f.toRealFun (Real.exp v)) = f.logPullback :=
    funext fun v ↦ f.toRealFun_exp v
  rw [← hcongr]
  exact iteratedDeriv_comp_exp_eq_eulerHomogOp_iterate f.contDiffOn_toRealFun k u

/-- Continuity of `f : ExpSchwartzPosReal` as a function `ℝ≥0ˣ → ℂ`. -/
@[fun_prop]
theorem continuous (f : ExpSchwartzPosReal) : Continuous f := by
  have h : (f : ℝ≥0ˣ → ℂ) = f.logPullback ∘ logPosReal :=
    funext fun t ↦ by simp [logPullback]
  rw [h]
  exact f.contDiff_logPullback.continuous.comp continuous_logPosReal

private theorem iteratedDeriv_logPullback_add (f g : ExpSchwartzPosReal) (k : ℕ) (u : ℝ) :
    iteratedDeriv k (fun v : ℝ ↦ f (expPosReal v) + g (expPosReal v)) u =
      iteratedDeriv k f.logPullback u + iteratedDeriv k g.logPullback u :=
  iteratedDeriv_fun_add
    (f.contDiff_logPullback.contDiffAt.of_le (mod_cast le_top))
    (g.contDiff_logPullback.contDiffAt.of_le (mod_cast le_top))

private theorem iteratedDeriv_logPullback_neg (f : ExpSchwartzPosReal) (k : ℕ) (u : ℝ) :
    iteratedDeriv k (fun v : ℝ ↦ -f (expPosReal v)) u = -iteratedDeriv k f.logPullback u :=
  iteratedDeriv_fun_neg k f.logPullback u

private theorem iteratedDeriv_logPullback_smul (c : ℂ) (f : ExpSchwartzPosReal) (k : ℕ) (u : ℝ) :
    iteratedDeriv k (fun v : ℝ ↦ c * f (expPosReal v)) u =
      c * iteratedDeriv k f.logPullback u := by
  have h : (fun v : ℝ ↦ c * f (expPosReal v)) = fun v : ℝ ↦ c • f.logPullback v := rfl
  rw [h]
  exact iteratedDeriv_fun_const_smul_field c f.logPullback

instance : Zero ExpSchwartzPosReal where
  zero :=
    { toFun := 0
      smooth' := contDiff_const
      decay' := fun k N ↦ ⟨0, fun u ↦ by simp⟩ }

instance : Add ExpSchwartzPosReal where
  add f g :=
    { toFun := fun t ↦ f t + g t
      smooth' := f.smooth'.add g.smooth'
      decay' := fun k N ↦ by
        obtain ⟨Cf, hCf⟩ := f.decay' k N
        obtain ⟨Cg, hCg⟩ := g.decay' k N
        refine ⟨Cf + Cg, fun u ↦ ?_⟩
        rw [iteratedDeriv_logPullback_add f g k u]
        calc Real.exp ((N : ℝ) * |u|) *
              ‖iteratedDeriv k f.logPullback u + iteratedDeriv k g.logPullback u‖
            ≤ Real.exp ((N : ℝ) * |u|) *
              (‖iteratedDeriv k f.logPullback u‖ + ‖iteratedDeriv k g.logPullback u‖) := by
              gcongr; exact norm_add_le _ _
          _ = Real.exp ((N : ℝ) * |u|) * ‖iteratedDeriv k f.logPullback u‖ +
              Real.exp ((N : ℝ) * |u|) * ‖iteratedDeriv k g.logPullback u‖ := by ring
          _ ≤ Cf + Cg := add_le_add (hCf u) (hCg u) }

instance : Neg ExpSchwartzPosReal where
  neg f :=
    { toFun := fun t ↦ -f t
      smooth' := f.smooth'.neg
      decay' := fun k N ↦ by
        obtain ⟨Cf, hCf⟩ := f.decay' k N
        refine ⟨Cf, fun u ↦ ?_⟩
        rw [iteratedDeriv_logPullback_neg f k u, norm_neg]
        exact hCf u }

instance : Sub ExpSchwartzPosReal where
  sub f g := f + -g

instance instSMulComplex : SMul ℂ ExpSchwartzPosReal where
  smul c f :=
    { toFun := fun t ↦ c * f t
      smooth' := contDiff_const.mul f.smooth'
      decay' := fun k N ↦ by
        obtain ⟨Cf, hCf⟩ := f.decay' k N
        refine ⟨‖c‖ * max Cf 0, fun u ↦ ?_⟩
        rw [iteratedDeriv_logPullback_smul c f k u, norm_mul]
        calc Real.exp ((N : ℝ) * |u|) * (‖c‖ * ‖iteratedDeriv k f.logPullback u‖)
            = ‖c‖ * (Real.exp ((N : ℝ) * |u|) * ‖iteratedDeriv k f.logPullback u‖) := by ring
          _ ≤ ‖c‖ * max Cf 0 := by
              gcongr
              exact (hCf u).trans (le_max_left _ _) }

instance instSMulReal : SMul ℝ ExpSchwartzPosReal where
  smul r f := (r : ℂ) • f

@[simp]
theorem zero_apply (t : ℝ≥0ˣ) : (0 : ExpSchwartzPosReal) t = 0 := rfl

@[simp]
theorem add_apply (f g : ExpSchwartzPosReal) (t : ℝ≥0ˣ) : (f + g) t = f t + g t := rfl

@[simp]
theorem neg_apply (f : ExpSchwartzPosReal) (t : ℝ≥0ˣ) : (-f) t = -f t := rfl

@[simp]
theorem sub_apply (f g : ExpSchwartzPosReal) (t : ℝ≥0ˣ) : (f - g) t = f t - g t :=
  (sub_eq_add_neg (f t) (g t)).symm

@[simp]
theorem smul_apply (c : ℂ) (f : ExpSchwartzPosReal) (t : ℝ≥0ˣ) : (c • f) t = c * f t := rfl

@[simp]
theorem real_smul_apply (r : ℝ) (f : ExpSchwartzPosReal) (t : ℝ≥0ˣ) :
    (r • f) t = (r : ℂ) * f t := rfl

instance : AddCommGroup ExpSchwartzPosReal where
  add_assoc _ _ _ := ext fun _ ↦ add_assoc _ _ _
  zero_add _ := ext fun _ ↦ zero_add _
  add_zero _ := ext fun _ ↦ add_zero _
  add_comm _ _ := ext fun _ ↦ add_comm _ _
  neg_add_cancel _ := ext fun _ ↦ neg_add_cancel _
  sub_eq_add_neg _ _ := rfl
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module ℂ ExpSchwartzPosReal where
  one_smul _ := ext fun _ ↦ one_mul _
  mul_smul _ _ _ := ext fun _ ↦ mul_assoc _ _ _
  smul_zero _ := ext fun _ ↦ mul_zero _
  smul_add _ _ _ := ext fun _ ↦ mul_add _ _ _
  add_smul _ _ _ := ext fun _ ↦ add_mul _ _ _
  zero_smul _ := ext fun _ ↦ zero_mul _

noncomputable instance : Module ℝ ExpSchwartzPosReal where
  one_smul _ := ext fun _ ↦ by simp
  mul_smul _ _ _ := ext fun _ ↦ by simp [mul_assoc]
  smul_zero _ := ext fun _ ↦ by simp
  smul_add _ _ _ := ext fun _ ↦ by simp
  add_smul _ _ _ := ext fun _ ↦ by simp [add_mul]
  zero_smul _ := ext fun _ ↦ by simp

instance : IsScalarTower ℝ ℂ ExpSchwartzPosReal where
  smul_assoc r c f := ext fun t ↦ by simp [mul_assoc]

instance : SMulCommClass ℝ ℂ ExpSchwartzPosReal where
  smul_comm r c f := ext fun t ↦ by simp [mul_left_comm]

@[simp]
theorem logPullback_zero (u : ℝ) : (0 : ExpSchwartzPosReal).logPullback u = 0 := rfl

@[simp]
theorem logPullback_add (f g : ExpSchwartzPosReal) (u : ℝ) :
    (f + g).logPullback u = f.logPullback u + g.logPullback u := rfl

@[simp]
theorem logPullback_sub (f g : ExpSchwartzPosReal) (u : ℝ) :
    (f - g).logPullback u = f.logPullback u - g.logPullback u :=
  sub_apply f g (expPosReal u)

@[simp]
theorem logPullback_smul (c : ℂ) (f : ExpSchwartzPosReal) (u : ℝ) :
    (c • f).logPullback u = c * f.logPullback u := rfl

/-! ### 2. Generating seminorms and Fréchet space structure -/

private theorem decay_set_bddBelow (k N : ℕ) (f : ExpSchwartzPosReal) :
    BddBelow {C : ℝ | 0 ≤ C ∧ ∀ u : ℝ,
      Real.exp ((N : ℝ) * |u|) * ‖iteratedDeriv k f.logPullback u‖ ≤ C} :=
  ⟨0, fun _ h ↦ h.1⟩

private theorem decay_set_nonempty (k N : ℕ) (f : ExpSchwartzPosReal) :
    {C : ℝ | 0 ≤ C ∧ ∀ u : ℝ,
      Real.exp ((N : ℝ) * |u|) * ‖iteratedDeriv k f.logPullback u‖ ≤ C}.Nonempty := by
  obtain ⟨C, hC⟩ := f.decay' k N
  exact ⟨max C 0, le_max_right _ _, fun u ↦ (hC u).trans (le_max_left _ _)⟩

/-- The generating seminorm `p_{k, N}(f) = sup_{t > 0} e^{N|log t|} ‖(t ∂_t)^k f(t)‖` on
`ExpSchwartzPosReal`. -/
noncomputable def seminorm (k N : ℕ) : Seminorm ℂ ExpSchwartzPosReal where
  toFun f := sInf {C : ℝ | 0 ≤ C ∧ ∀ u : ℝ,
    Real.exp ((N : ℝ) * |u|) * ‖iteratedDeriv k f.logPullback u‖ ≤ C}
  map_zero' := le_antisymm
    (csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨le_rfl, fun u ↦ by
      change Real.exp ((N : ℝ) * |u|) * ‖iteratedDeriv k (fun _ : ℝ ↦ (0 : ℂ)) u‖ ≤ 0
      simp⟩)
    (Real.sInf_nonneg fun _ h ↦ h.1)
  add_le' f g := csInf_le ⟨0, fun _ h ↦ h.1⟩
    ⟨add_nonneg (Real.sInf_nonneg fun _ h ↦ h.1) (Real.sInf_nonneg fun _ h ↦ h.1), fun u ↦ by
      change Real.exp ((N : ℝ) * |u|) *
          ‖iteratedDeriv k (fun v : ℝ ↦ f (expPosReal v) + g (expPosReal v)) u‖ ≤ _
      rw [iteratedDeriv_logPullback_add f g k u]
      have hlef : Real.exp ((N : ℝ) * |u|) * ‖iteratedDeriv k f.logPullback u‖ ≤ _ :=
        le_csInf (decay_set_nonempty k N f) fun _ h ↦ h.2 u
      have hleg : Real.exp ((N : ℝ) * |u|) * ‖iteratedDeriv k g.logPullback u‖ ≤ _ :=
        le_csInf (decay_set_nonempty k N g) fun _ h ↦ h.2 u
      calc Real.exp ((N : ℝ) * |u|) *
            ‖iteratedDeriv k f.logPullback u + iteratedDeriv k g.logPullback u‖
          ≤ Real.exp ((N : ℝ) * |u|) *
            (‖iteratedDeriv k f.logPullback u‖ + ‖iteratedDeriv k g.logPullback u‖) := by
            gcongr; exact norm_add_le _ _
        _ = Real.exp ((N : ℝ) * |u|) * ‖iteratedDeriv k f.logPullback u‖ +
            Real.exp ((N : ℝ) * |u|) * ‖iteratedDeriv k g.logPullback u‖ := by ring
        _ ≤ _ := add_le_add hlef hleg⟩
  neg' f := le_antisymm
    (csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨Real.sInf_nonneg fun _ h ↦ h.1, fun u ↦ by
      change Real.exp ((N : ℝ) * |u|) *
          ‖iteratedDeriv k (fun v : ℝ ↦ -f (expPosReal v)) u‖ ≤ _
      rw [iteratedDeriv_logPullback_neg f k u, norm_neg]
      exact le_csInf (decay_set_nonempty k N f) fun _ h ↦ h.2 u⟩)
    (csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨Real.sInf_nonneg fun _ h ↦ h.1, fun u ↦ by
      have h := le_csInf (decay_set_nonempty k N (-f)) fun _ h ↦ h.2 u
      change Real.exp ((N : ℝ) * |u|) *
          ‖iteratedDeriv k (fun v : ℝ ↦ -f (expPosReal v)) u‖ ≤ _ at h
      rwa [iteratedDeriv_logPullback_neg f k u, norm_neg] at h⟩)
  smul' c f := by
    refine le_antisymm
      (csInf_le ⟨0, fun _ h ↦ h.1⟩
        ⟨mul_nonneg (norm_nonneg c) (Real.sInf_nonneg fun _ h ↦ h.1), fun u ↦ ?_⟩) ?_
    · change Real.exp ((N : ℝ) * |u|) *
          ‖iteratedDeriv k (fun v : ℝ ↦ c * f (expPosReal v)) u‖ ≤ _
      rw [iteratedDeriv_logPullback_smul c f k u, norm_mul]
      have hlef : Real.exp ((N : ℝ) * |u|) * ‖iteratedDeriv k f.logPullback u‖ ≤ _ :=
        le_csInf (decay_set_nonempty k N f) fun _ h ↦ h.2 u
      calc Real.exp ((N : ℝ) * |u|) * (‖c‖ * ‖iteratedDeriv k f.logPullback u‖)
          = ‖c‖ * (Real.exp ((N : ℝ) * |u|) * ‖iteratedDeriv k f.logPullback u‖) := by ring
        _ ≤ _ := by gcongr
    · by_cases hc : c = 0
      · subst hc
        simp only [norm_zero, zero_mul]
        exact Real.sInf_nonneg fun _ h ↦ h.1
      · have hc' : 0 < ‖c‖ := norm_pos_iff.mpr hc
        rw [← le_div_iff₀' hc']
        refine csInf_le ⟨0, fun _ h ↦ h.1⟩
          ⟨div_nonneg (Real.sInf_nonneg fun _ h ↦ h.1) hc'.le, fun u ↦ ?_⟩
        rw [le_div_iff₀' hc']
        have h := le_csInf (decay_set_nonempty k N (c • f)) fun _ h ↦ h.2 u
        change Real.exp ((N : ℝ) * |u|) *
            ‖iteratedDeriv k (fun v : ℝ ↦ c * f (expPosReal v)) u‖ ≤ _ at h
        rw [iteratedDeriv_logPullback_smul c f k u, norm_mul] at h
        linarith

theorem le_seminorm (k N : ℕ) (f : ExpSchwartzPosReal) (u : ℝ) :
    Real.exp ((N : ℝ) * |u|) * ‖iteratedDeriv k f.logPullback u‖ ≤ seminorm k N f :=
  le_csInf (decay_set_nonempty k N f) fun _ h ↦ h.2 u

theorem seminorm_le_bound (k N : ℕ) (f : ExpSchwartzPosReal) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ u : ℝ, Real.exp ((N : ℝ) * |u|) * ‖iteratedDeriv k f.logPullback u‖ ≤ C) :
    seminorm k N f ≤ C :=
  csInf_le (decay_set_bddBelow k N f) ⟨hC, h⟩

/-- Monotonicity of `seminorm k N` in the exponential decay order `N`. -/
theorem seminorm_mono_decay (k : ℕ) {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) (f : ExpSchwartzPosReal) :
    seminorm k N₁ f ≤ seminorm k N₂ f := by
  refine seminorm_le_bound k N₁ f (apply_nonneg (seminorm k N₂) f) fun u ↦ ?_
  calc Real.exp ((N₁ : ℝ) * |u|) * ‖iteratedDeriv k f.logPullback u‖
      ≤ Real.exp ((N₂ : ℝ) * |u|) * ‖iteratedDeriv k f.logPullback u‖ := by gcongr
    _ ≤ seminorm k N₂ f := le_seminorm k N₂ f u

/-- Pointwise norm bound by the `(0, 0)` seminorm. -/
theorem norm_apply_le_seminorm_zero (f : ExpSchwartzPosReal) (t : ℝ≥0ˣ) :
    ‖f t‖ ≤ seminorm 0 0 f := by
  have h := le_seminorm 0 0 f (logPosReal t)
  simpa [logPullback] using h

/-- Positive-real form of the seminorm inequality using `MeasureTheory.eulerHomogOp`. -/
theorem le_seminorm_posReal (k N : ℕ) (f : ExpSchwartzPosReal) {t : ℝ} (ht : 0 < t) :
    Real.exp ((N : ℝ) * |Real.log t|) * ‖(MeasureTheory.eulerHomogOp^[k] f.toRealFun) t‖ ≤
      seminorm k N f := by
  have h := le_seminorm k N f (Real.log t)
  rwa [iteratedDeriv_logPullback_eq_eulerHomogOp, Real.exp_log ht] at h

/-- The weighted `k`-th derivative `u ↦ exp (N * |u|) • iteratedDeriv k f.logPullback u` as a
bounded continuous function `ℝ →ᵇ ℂ`. -/
noncomputable def weightedDerivBCF (k N : ℕ) (f : ExpSchwartzPosReal) : ℝ →ᵇ ℂ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun u ↦ (Real.exp ((N : ℝ) * |u|) : ℂ) * iteratedDeriv k f.logPullback u,
      (Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp (continuous_const.mul continuous_abs))).mul
        (f.contDiff_logPullback.continuous_iteratedDeriv k (mod_cast le_top))⟩
    (2 * seminorm k N f) fun u v ↦ by
      rw [dist_eq_norm]
      change ‖(Real.exp ((N : ℝ) * |u|) : ℂ) * iteratedDeriv k f.logPullback u -
          (Real.exp ((N : ℝ) * |v|) : ℂ) * iteratedDeriv k f.logPullback v‖ ≤ _
      have hpt : ∀ w : ℝ,
          ‖(Real.exp ((N : ℝ) * |w|) : ℂ) * iteratedDeriv k f.logPullback w‖ ≤
            seminorm k N f := fun w ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact le_seminorm k N f w
      exact (norm_sub_le _ _).trans (by linarith [hpt u, hpt v])

@[simp]
theorem weightedDerivBCF_apply (k N : ℕ) (f : ExpSchwartzPosReal) (u : ℝ) :
    weightedDerivBCF k N f u =
      (Real.exp ((N : ℝ) * |u|) : ℂ) * iteratedDeriv k f.logPullback u := rfl

/-- The sup norm of `weightedDerivBCF k N f` equals `seminorm k N f`. -/
theorem norm_weightedDerivBCF (k N : ℕ) (f : ExpSchwartzPosReal) :
    ‖weightedDerivBCF k N f‖ = seminorm k N f := by
  apply le_antisymm
  · rw [BoundedContinuousFunction.norm_le (apply_nonneg _ _)]
    intro u
    rw [weightedDerivBCF_apply, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    exact le_seminorm k N f u
  · refine seminorm_le_bound k N f (norm_nonneg _) fun u ↦ ?_
    have h := (weightedDerivBCF k N f).norm_coe_le_norm u
    rwa [weightedDerivBCF_apply, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le] at h

/-- Canonical Fréchet uniform space on `ExpSchwartzPosReal`, induced by the family
`fun p : ℕ × ℕ ↦ seminorm p.1 p.2`. -/
noncomputable instance instUniformSpace : UniformSpace ExpSchwartzPosReal :=
  (SeminormFamily.moduleFilterBasis (𝕜 := ℂ)
    (fun p : ℕ × ℕ ↦ seminorm p.1 p.2)).toAddGroupFilterBasis.uniformSpace

instance instIsUniformAddGroup : IsUniformAddGroup ExpSchwartzPosReal :=
  (SeminormFamily.moduleFilterBasis (𝕜 := ℂ)
    (fun p : ℕ × ℕ ↦ seminorm p.1 p.2)).toAddGroupFilterBasis.isUniformAddGroup

/-- The canonical topology on `ExpSchwartzPosReal` is generated by `seminorm p.1 p.2`. -/
theorem withSeminorms :
    WithSeminorms (fun p : ℕ × ℕ ↦ seminorm p.1 p.2) := ⟨rfl⟩

instance instContinuousSMulComplex : ContinuousSMul ℂ ExpSchwartzPosReal :=
  withSeminorms.continuousSMul

instance instContinuousSMulReal : ContinuousSMul ℝ ExpSchwartzPosReal :=
  IsScalarTower.continuousSMul ℂ

instance instLocallyConvexSpaceReal : LocallyConvexSpace ℝ ExpSchwartzPosReal :=
  withSeminorms.toLocallyConvexSpace

instance instT1Space : T1Space ExpSchwartzPosReal := by
  refine withSeminorms.T1_of_separating fun f hf ↦ ?_
  refine ⟨(0, 0), ?_⟩
  intro hzero
  apply hf
  ext t
  have hle := norm_apply_le_seminorm_zero f t
  rw [hzero] at hle
  exact norm_le_zero_iff.mp hle

instance instT2Space : T2Space ExpSchwartzPosReal := inferInstance

private noncomputable def weightedDerivPiLM :
    ExpSchwartzPosReal →ₗ[ℂ] (∀ _ : ℕ × ℕ, ℝ →ᵇ ℂ) where
  toFun f p := weightedDerivBCF p.1 p.2 f
  map_add' f g := funext fun ⟨k, N⟩ ↦ by
    ext u
    change weightedDerivBCF k N (f + g) u =
      weightedDerivBCF k N f u + weightedDerivBCF k N g u
    simp only [weightedDerivBCF_apply]
    change (Real.exp ((N : ℝ) * |u|) : ℂ) *
        iteratedDeriv k (fun v : ℝ ↦ f (expPosReal v) + g (expPosReal v)) u = _
    rw [iteratedDeriv_logPullback_add f g k u, mul_add]
  map_smul' c f := funext fun ⟨k, N⟩ ↦ by
    ext u
    change weightedDerivBCF k N (c • f) u = c * weightedDerivBCF k N f u
    simp only [weightedDerivBCF_apply]
    change (Real.exp ((N : ℝ) * |u|) : ℂ) *
        iteratedDeriv k (fun v : ℝ ↦ c * f (expPosReal v)) u = _
    rw [iteratedDeriv_logPullback_smul c f k u]
    ring

private theorem isUniformInducing_weightedDerivPiLM :
    IsUniformInducing weightedDerivPiLM := by
  have hpi := (withSeminorms_pi (𝕜 := ℂ) (E := fun _ : ℕ × ℕ ↦ ℝ →ᵇ ℂ)
    fun _ ↦ norm_withSeminorms ℂ _).congr_equiv (Equiv.sigmaPUnit (ℕ × ℕ)).symm
  have hnhds : 𝓝 (0 : ExpSchwartzPosReal) =
      (𝓝 (0 : ∀ _ : ℕ × ℕ, ℝ →ᵇ ℂ)).comap weightedDerivPiLM := by
    rw [(SeminormFamily.withSeminorms_iff_nhds_eq_iInf _).1 withSeminorms,
      (SeminormFamily.withSeminorms_iff_nhds_eq_iInf _).1 hpi, Filter.comap_iInf]
    refine iInf_congr fun ⟨k, N⟩ ↦ ?_
    rw [Filter.comap_comap]
    congr 1
    ext f
    exact (norm_weightedDerivBCF k N f).symm
  rw [isUniformInducing_iff_uniformSpace]
  apply UniformSpace.ext
  change Filter.comap (Prod.map weightedDerivPiLM weightedDerivPiLM) (𝓤 _) = 𝓤 ExpSchwartzPosReal
  rw [uniformity_eq_comap_nhds_zero, uniformity_eq_comap_nhds_zero, Filter.comap_comap, hnhds,
    Filter.comap_comap]
  congr 1
  funext ⟨f, g⟩
  exact (map_sub weightedDerivPiLM g f).symm

/-- `ExpSchwartzPosReal` is a complete uniform space. -/
instance instCompleteSpace : CompleteSpace ExpSchwartzPosReal := by
  refine ⟨fun {l} hl ↦ ?_⟩
  have := hl.1
  have huni := isUniformInducing_weightedDerivPiLM
  obtain ⟨g, hg⟩ := CompleteSpace.complete (hl.map huni.uniformContinuous)
  have hunif (k N : ℕ) :
      TendstoUniformly (fun f : ExpSchwartzPosReal ↦ ⇑(weightedDerivBCF k N f)) (g (k, N)) l :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1 (tendsto_pi_nhds.1 hg (k, N))
  have hderiv (k : ℕ) :
      TendstoUniformly (fun f : ExpSchwartzPosReal ↦ iteratedDeriv k f.logPullback) (g (k, 0)) l :=
    (tendstoUniformly_congr (Eventually.of_forall fun f ↦ by
      ext u; simp [weightedDerivBCF_apply])).1 (hunif k 0)
  have hfderiv (k : ℕ) :
      TendstoUniformly (fun f : ExpSchwartzPosReal ↦ iteratedFDeriv ℝ k f.logPullback)
        (fun u ↦ (ContinuousMultilinearMap.mkPiRing ℝ (Fin k) (g (k, 0) u))) l := by
    have hd := Metric.tendstoUniformly_iff.1 (hderiv k)
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [hd ε hε] with f hf u
    have heq : iteratedFDeriv ℝ k f.logPullback u =
        ContinuousMultilinearMap.mkPiRing ℝ (Fin k) (iteratedDeriv k f.logPullback u) := by
      refine ContinuousMultilinearMap.ext fun m ↦ ?_
      rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, ContinuousMultilinearMap.mkPiRing_apply]
    have hsub : ContinuousMultilinearMap.mkPiRing ℝ (Fin k) ((g (k, 0)) u) -
          ContinuousMultilinearMap.mkPiRing ℝ (Fin k) (iteratedDeriv k f.logPullback u) =
        ContinuousMultilinearMap.mkPiRing ℝ (Fin k)
          ((g (k, 0)) u - iteratedDeriv k f.logPullback u) := by
      refine ContinuousMultilinearMap.ext fun m ↦ ?_
      simp [ContinuousMultilinearMap.mkPiRing_apply, smul_sub]
    rw [heq, dist_eq_norm, hsub, ContinuousMultilinearMap.norm_mkPiRing, ← dist_eq_norm]
    exact hf u
  let h : ℝ → ℂ := fun u ↦ g (0, 0) u
  have hlim (u : ℝ) : Tendsto (fun f : ExpSchwartzPosReal ↦ f.logPullback u) l (𝓝 (h u)) := by
    simpa [h, iteratedDeriv_zero] using (hderiv 0).tendsto_at u
  have hp : HasFTaylorSeriesUpTo (⊤ : ℕ∞) h
      (fun u k ↦ ContinuousMultilinearMap.mkPiRing ℝ (Fin k) (g (k, 0) u)) :=
    .of_tendstoLocallyUniformly (fun f ↦ (f.contDiff_logPullback).ftaylorSeries)
      (fun k _ ↦ (hfderiv k).tendstoLocallyUniformly) hlim
  have hiter (k : ℕ) (u : ℝ) : iteratedDeriv k h u = g (k, 0) u := by
    rw [iteratedDeriv, ← hp.eq_iteratedFDeriv (mod_cast le_top) u]
    simp [ContinuousMultilinearMap.mkPiRing_apply]
  have hweight (k N : ℕ) (u : ℝ) :
      (Real.exp ((N : ℝ) * |u|) : ℂ) * iteratedDeriv k h u = g (k, N) u := by
    rw [hiter k u]
    exact tendsto_nhds_unique
      (tendsto_const_nhds.mul ((hderiv k).tendsto_at u))
      ((hunif k N).tendsto_at u)
  let f₀ : ExpSchwartzPosReal :=
    { toFun := fun t ↦ h (logPosReal t)
      smooth' := by
        have hcongr : (fun u : ℝ ↦ h (logPosReal (expPosReal u))) = h := funext fun u ↦ by simp
        rw [hcongr]
        exact hp.contDiff
      decay' := fun k N ↦ ⟨‖g (k, N)‖, fun u ↦ by
        have hle := (g (k, N)).norm_coe_le_norm u
        have hcongr : (fun v : ℝ ↦ h (logPosReal (expPosReal v))) = h := funext fun v ↦ by simp
        rw [hcongr]
        rw [← hweight k N u, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le] at hle
        exact hle⟩ }
  have hf₀ : weightedDerivPiLM f₀ = g := funext fun ⟨k, N⟩ ↦ by
    ext u
    have hcongr : f₀.logPullback = h := funext fun v ↦ by
      change h (logPosReal (expPosReal v)) = h v
      rw [logPosReal_expPosReal]
    rw [weightedDerivPiLM, LinearMap.coe_mk, AddHom.coe_mk, weightedDerivBCF_apply, hcongr]
    exact hweight k N u
  exact ⟨f₀, huni.isInducing.tendsto_nhds_iff.2 (hf₀ ▸ hg)⟩

/-- `ExpSchwartzPosReal` is a complex Fréchet space. -/
instance instIsFrechetSpace : IsFrechetSpace ℂ ExpSchwartzPosReal :=
  IsFrechetSpace.of_withSeminorms withSeminorms

/-! ### 3. Euler derivative, multiplicative dilation, compact-support & multiplication operators -/

/-- The Euler derivative `t ∂_t` on `ExpSchwartzPosReal`, defined by differentiating the
logarithmic pullback. -/
noncomputable def eulerDeriv (f : ExpSchwartzPosReal) : ExpSchwartzPosReal where
  toFun t := deriv f.logPullback (logPosReal t)
  smooth' := by
    have h : (fun u : ℝ ↦ deriv f.logPullback (logPosReal (expPosReal u))) = deriv f.logPullback :=
      funext fun u ↦ by simp
    rw [h]
    exact f.contDiff_logPullback.deriv'
  decay' k N := by
    obtain ⟨C, hC⟩ := f.decay' (k + 1) N
    refine ⟨C, fun u ↦ ?_⟩
    have h : (fun v : ℝ ↦ deriv f.logPullback (logPosReal (expPosReal v))) = deriv f.logPullback :=
      funext fun v ↦ by simp
    rw [h, ← iteratedDeriv_succ']
    exact hC u

@[simp]
theorem logPullback_eulerDeriv (f : ExpSchwartzPosReal) :
    (eulerDeriv f).logPullback = deriv f.logPullback :=
  funext fun u ↦ by
    change deriv f.logPullback (logPosReal (expPosReal u)) = deriv f.logPullback u
    rw [logPosReal_expPosReal]

theorem logPullback_eulerDeriv_iterate (f : ExpSchwartzPosReal) (k : ℕ) :
    (eulerDeriv^[k] f).logPullback = iteratedDeriv k f.logPullback := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, logPullback_eulerDeriv]
    funext u
    exact (iteratedDeriv_succ' (f := f.logPullback) (n := k)).symm ▸ rfl

theorem seminorm_eulerDeriv (k N : ℕ) (f : ExpSchwartzPosReal) :
    seminorm k N (eulerDeriv f) = seminorm (k + 1) N f := by
  refine le_antisymm ?_ ?_
  · refine seminorm_le_bound k N (eulerDeriv f) (apply_nonneg _ _) fun u ↦ ?_
    rw [logPullback_eulerDeriv, ← iteratedDeriv_succ']
    exact le_seminorm (k + 1) N f u
  · refine seminorm_le_bound (k + 1) N f (apply_nonneg _ _) fun u ↦ ?_
    have h := le_seminorm k N (eulerDeriv f) u
    rwa [logPullback_eulerDeriv, ← iteratedDeriv_succ'] at h

/-- The Euler derivative `t ∂_t` as a continuous linear operator on `ExpSchwartzPosReal`. -/
noncomputable def eulerDerivCLM : ExpSchwartzPosReal →L[ℂ] ExpSchwartzPosReal :=
  let L : ExpSchwartzPosReal →ₗ[ℂ] ExpSchwartzPosReal :=
    { toFun := eulerDeriv
      map_add' := fun f g ↦ ext fun t ↦ by
        change deriv (f + g).logPullback (logPosReal t) =
          deriv f.logPullback (logPosReal t) + deriv g.logPullback (logPosReal t)
        have hfg : (f + g).logPullback = f.logPullback + g.logPullback := rfl
        rw [hfg]
        exact deriv_add (f.contDiff_logPullback.differentiable (by simp) _)
          (g.contDiff_logPullback.differentiable (by simp) _)
      map_smul' := fun c f ↦ ext fun t ↦ by
        change deriv (c • f).logPullback (logPosReal t) =
          c * deriv f.logPullback (logPosReal t)
        have hcf : (c • f).logPullback = fun u ↦ c * f.logPullback u := rfl
        rw [hcf, deriv_const_mul_field] }
  { toLinearMap := L
    cont := WithSeminorms.continuous_of_isBounded withSeminorms withSeminorms L fun ⟨k, N⟩ ↦ by
      refine ⟨{(k + 1, N)}, 1, fun f ↦ ?_⟩
      simp [L, seminorm_eulerDeriv] }

@[simp]
theorem eulerDerivCLM_apply (f : ExpSchwartzPosReal) : eulerDerivCLM f = eulerDeriv f := rfl

/-- Multiplicative dilation `(T_a f)(t) = f(a * t)` on `ExpSchwartzPosReal`. -/
noncomputable def dilate (a : ℝ≥0ˣ) (f : ExpSchwartzPosReal) : ExpSchwartzPosReal where
  toFun t := f (a * t)
  smooth' := by
    have h : (fun u : ℝ ↦ f (a * expPosReal u)) = fun u : ℝ ↦ f.logPullback (logPosReal a + u) :=
      funext fun u ↦ by simp [logPullback, expPosReal_add]
    rw [h]
    exact f.contDiff_logPullback.comp (contDiff_const.add contDiff_id)
  decay' k N := by
    obtain ⟨C, hC⟩ := f.decay' k N
    refine ⟨Real.exp ((N : ℝ) * |logPosReal a|) * max C 0, fun u ↦ ?_⟩
    have h : (fun v : ℝ ↦ f (a * expPosReal v)) = fun v : ℝ ↦ f.logPullback (logPosReal a + v) :=
      funext fun v ↦ by simp [logPullback, expPosReal_add]
    rw [h, iteratedDeriv_comp_const_add]
    have habs : |u| ≤ |logPosReal a| + |logPosReal a + u| := by
      calc |u| = |(logPosReal a + u) - logPosReal a| := by ring_nf
        _ ≤ |logPosReal a + u| + |logPosReal a| := abs_sub _ _
        _ = |logPosReal a| + |logPosReal a + u| := add_comm _ _
    have hexp : Real.exp ((N : ℝ) * |u|) ≤
        Real.exp ((N : ℝ) * |logPosReal a|) * Real.exp ((N : ℝ) * |logPosReal a + u|) := by
      rw [← Real.exp_add, ← mul_add]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left habs (Nat.cast_nonneg N))
    calc Real.exp ((N : ℝ) * |u|) * ‖iteratedDeriv k f.logPullback (logPosReal a + u)‖
        ≤ (Real.exp ((N : ℝ) * |logPosReal a|) * Real.exp ((N : ℝ) * |logPosReal a + u|)) *
            ‖iteratedDeriv k f.logPullback (logPosReal a + u)‖ := by gcongr
      _ = Real.exp ((N : ℝ) * |logPosReal a|) *
            (Real.exp ((N : ℝ) * |logPosReal a + u|) *
              ‖iteratedDeriv k f.logPullback (logPosReal a + u)‖) := by ring
      _ ≤ Real.exp ((N : ℝ) * |logPosReal a|) * max C 0 := by
          gcongr
          exact (hC (logPosReal a + u)).trans (le_max_left _ _)

@[simp]
theorem dilate_apply (a : ℝ≥0ˣ) (f : ExpSchwartzPosReal) (t : ℝ≥0ˣ) :
    dilate a f t = f (a * t) := rfl

@[simp]
theorem logPullback_dilate (a : ℝ≥0ˣ) (f : ExpSchwartzPosReal) (u : ℝ) :
    (dilate a f).logPullback u = f.logPullback (logPosReal a + u) := by
  change f (a * expPosReal u) = f (expPosReal (logPosReal a + u))
  rw [expPosReal_add, expPosReal_logPosReal]

theorem seminorm_dilate_le (a : ℝ≥0ˣ) (k N : ℕ) (f : ExpSchwartzPosReal) :
    seminorm k N (dilate a f) ≤ Real.exp ((N : ℝ) * |logPosReal a|) * seminorm k N f := by
  refine seminorm_le_bound k N (dilate a f)
    (mul_nonneg (Real.exp_pos _).le (apply_nonneg _ _)) fun u ↦ ?_
  have h : (dilate a f).logPullback = fun v : ℝ ↦ f.logPullback (logPosReal a + v) :=
    funext fun v ↦ logPullback_dilate a f v
  rw [h, iteratedDeriv_comp_const_add]
  have habs : |u| ≤ |logPosReal a| + |logPosReal a + u| := by
    calc |u| = |(logPosReal a + u) - logPosReal a| := by ring_nf
      _ ≤ |logPosReal a + u| + |logPosReal a| := abs_sub _ _
      _ = |logPosReal a| + |logPosReal a + u| := add_comm _ _
  have hexp : Real.exp ((N : ℝ) * |u|) ≤
      Real.exp ((N : ℝ) * |logPosReal a|) * Real.exp ((N : ℝ) * |logPosReal a + u|) := by
    rw [← Real.exp_add, ← mul_add]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left habs (Nat.cast_nonneg N))
  calc Real.exp ((N : ℝ) * |u|) * ‖iteratedDeriv k f.logPullback (logPosReal a + u)‖
      ≤ (Real.exp ((N : ℝ) * |logPosReal a|) * Real.exp ((N : ℝ) * |logPosReal a + u|)) *
          ‖iteratedDeriv k f.logPullback (logPosReal a + u)‖ := by gcongr
    _ = Real.exp ((N : ℝ) * |logPosReal a|) *
          (Real.exp ((N : ℝ) * |logPosReal a + u|) *
            ‖iteratedDeriv k f.logPullback (logPosReal a + u)‖) := by ring
    _ ≤ Real.exp ((N : ℝ) * |logPosReal a|) * seminorm k N f := by
        gcongr; exact le_seminorm k N f (logPosReal a + u)

/-- Multiplicative dilation `(T_a f)(t) = f(a * t)` as a continuous linear operator. -/
noncomputable def dilateCLM (a : ℝ≥0ˣ) : ExpSchwartzPosReal →L[ℂ] ExpSchwartzPosReal :=
  let L : ExpSchwartzPosReal →ₗ[ℂ] ExpSchwartzPosReal :=
    { toFun := dilate a
      map_add' := fun _ _ ↦ ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ ext fun _ ↦ rfl }
  { toLinearMap := L
    cont := WithSeminorms.continuous_of_isBounded withSeminorms withSeminorms L fun ⟨k, N⟩ ↦ by
      refine ⟨{(k, N)}, ⟨Real.exp ((N : ℝ) * |logPosReal a|), (Real.exp_pos _).le⟩, fun f ↦ ?_⟩
      change seminorm k N (dilate a f) ≤
        Real.exp ((N : ℝ) * |logPosReal a|) *
          (Finset.sup {(k, N)} (fun p : ℕ × ℕ ↦ seminorm p.1 p.2)) f
      rw [Finset.sup_singleton]
      exact seminorm_dilate_le a k N f }

@[simp]
theorem dilateCLM_apply (a : ℝ≥0ˣ) (f : ExpSchwartzPosReal) (t : ℝ≥0ˣ) :
    dilateCLM a f t = f (a * t) := rfl

theorem logPullback_dilateCLM (a : ℝ≥0ˣ) (f : ExpSchwartzPosReal) (u : ℝ) :
    (dilateCLM a f).logPullback u = f.logPullback (logPosReal a + u) :=
  logPullback_dilate a f u

theorem seminorm_dilateCLM_le (a : ℝ≥0ˣ) (k N : ℕ) (f : ExpSchwartzPosReal) :
    seminorm k N (dilateCLM a f) ≤ Real.exp ((N : ℝ) * |logPosReal a|) * seminorm k N f :=
  seminorm_dilate_le a k N f

@[simp]
theorem dilateCLM_one : dilateCLM 1 = ContinuousLinearMap.id ℂ ExpSchwartzPosReal :=
  ContinuousLinearMap.ext fun f ↦ ext fun t ↦ by simp

theorem dilateCLM_mul (a b : ℝ≥0ˣ) (f : ExpSchwartzPosReal) :
    dilateCLM (a * b) f = dilateCLM b (dilateCLM a f) :=
  ext fun t ↦ by simp [mul_assoc]

/-- Multiplicative dilation as a topological linear automorphism of `ExpSchwartzPosReal`. -/
noncomputable def dilateCLE (a : ℝ≥0ˣ) : ExpSchwartzPosReal ≃L[ℂ] ExpSchwartzPosReal :=
  ContinuousLinearEquiv.equivOfInverse (dilateCLM a) (dilateCLM a⁻¹)
    (fun f ↦ ext fun t ↦ by simp [← mul_assoc])
    (fun f ↦ ext fun t ↦ by simp [← mul_assoc])

@[simp]
theorem dilateCLE_apply (a : ℝ≥0ˣ) (f : ExpSchwartzPosReal) (t : ℝ≥0ˣ) :
    dilateCLE a f t = f (a * t) := rfl

@[simp]
theorem dilateCLE_symm_apply (a : ℝ≥0ˣ) (f : ExpSchwartzPosReal) (t : ℝ≥0ˣ) :
    (dilateCLE a).symm f t = f (a⁻¹ * t) := rfl

private theorem hasCompactSupport_iteratedDeriv {g : ℝ → ℂ} (hsupp : HasCompactSupport g) :
    ∀ k : ℕ, HasCompactSupport (iteratedDeriv k g)
  | 0 => by simpa using hsupp
  | k + 1 => by
      have ih := hasCompactSupport_iteratedDeriv hsupp k
      rw [iteratedDeriv_succ]
      exact ih.deriv

/-- Embed any smooth compactly supported function `g : ℝ → ℂ` into `ExpSchwartzPosReal` via
`t ↦ g (logPosReal t)`. -/
noncomputable def ofLogCompactSupport (g : ℝ → ℂ) (hsmooth : ContDiff ℝ (⊤ : ℕ∞) g)
    (hsupp : HasCompactSupport g) : ExpSchwartzPosReal where
  toFun t := g (logPosReal t)
  smooth' := by
    have hcongr : (fun u : ℝ ↦ g (logPosReal (expPosReal u))) = g := funext fun u ↦ by simp
    rw [hcongr]
    exact hsmooth
  decay' k N := by
    have hcongr : (fun v : ℝ ↦ g (logPosReal (expPosReal v))) = g := funext fun v ↦ by simp
    rw [hcongr]
    have hsupp_k : HasCompactSupport (iteratedDeriv k g) :=
      hasCompactSupport_iteratedDeriv hsupp k
    have hcont : Continuous (fun u : ℝ ↦ Real.exp ((N : ℝ) * |u|) * ‖iteratedDeriv k g u‖) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).mul
        (hsmooth.continuous_iteratedDeriv k (mod_cast le_top)).norm
    have hsupp_w : HasCompactSupport
        (fun u : ℝ ↦ Real.exp ((N : ℝ) * |u|) * ‖iteratedDeriv k g u‖) :=
      hsupp_k.norm.mul_left
    obtain ⟨C, hC⟩ := hcont.bounded_above_of_compact_support hsupp_w
    refine ⟨C, fun u ↦ ?_⟩
    have hnonneg : 0 ≤ Real.exp ((N : ℝ) * |u|) * ‖iteratedDeriv k g u‖ :=
      mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
    simpa [Real.norm_of_nonneg hnonneg] using hC u

@[simp]
theorem ofLogCompactSupport_apply (g : ℝ → ℂ) (hsmooth : ContDiff ℝ (⊤ : ℕ∞) g)
    (hsupp : HasCompactSupport g) (t : ℝ≥0ˣ) :
    ofLogCompactSupport g hsmooth hsupp t = g (logPosReal t) := rfl

@[simp]
theorem logPullback_ofLogCompactSupport (g : ℝ → ℂ) (hsmooth : ContDiff ℝ (⊤ : ℕ∞) g)
    (hsupp : HasCompactSupport g) (u : ℝ) :
    (ofLogCompactSupport g hsmooth hsupp).logPullback u = g u := by
  change g (logPosReal (expPosReal u)) = g u
  rw [logPosReal_expPosReal]

/-- Pointwise multiplication of `f : ExpSchwartzPosReal` by a smooth function `g : ℝ → ℂ` whose
derivatives of every order are uniformly bounded on `ℝ` (such as any smooth periodic function). -/
noncomputable def mulLogBounded (g : ℝ → ℂ) (hsmooth : ContDiff ℝ (⊤ : ℕ∞) g)
    (hbdd : ∀ j : ℕ, ∃ C : ℝ, ∀ u : ℝ, ‖iteratedDeriv j g u‖ ≤ C)
    (f : ExpSchwartzPosReal) : ExpSchwartzPosReal where
  toFun t := g (logPosReal t) * f t
  smooth' := by
    have h : (fun u : ℝ ↦ g (logPosReal (expPosReal u)) * f (expPosReal u)) =
        fun u : ℝ ↦ g u * f.logPullback u := funext fun u ↦ by simp [logPullback]
    rw [h]
    exact hsmooth.mul f.contDiff_logPullback
  decay' k N := by
    have h : (fun v : ℝ ↦ g (logPosReal (expPosReal v)) * f (expPosReal v)) =
        fun v : ℝ ↦ g v * f.logPullback v := funext fun v ↦ by simp [logPullback]
    rw [h]
    choose B hB using hbdd
    refine ⟨∑ j ∈ Finset.range (k + 1),
      (Nat.choose k j : ℝ) * max (B j) 0 * seminorm (k - j) N f, fun u ↦ ?_⟩
    rw [iteratedDeriv_fun_mul (hsmooth.contDiffAt.of_le (mod_cast le_top))
      (f.contDiff_logPullback.contDiffAt.of_le (mod_cast le_top))]
    calc Real.exp ((N : ℝ) * |u|) *
          ‖∑ j ∈ Finset.range (k + 1),
            (Nat.choose k j : ℂ) * iteratedDeriv j g u *
              iteratedDeriv (k - j) f.logPullback u‖
        ≤ Real.exp ((N : ℝ) * |u|) *
          ∑ j ∈ Finset.range (k + 1),
            ‖(Nat.choose k j : ℂ) * iteratedDeriv j g u *
              iteratedDeriv (k - j) f.logPullback u‖ := by
          gcongr; exact norm_sum_le _ _
      _ = ∑ j ∈ Finset.range (k + 1),
            (Nat.choose k j : ℝ) * ‖iteratedDeriv j g u‖ *
              (Real.exp ((N : ℝ) * |u|) * ‖iteratedDeriv (k - j) f.logPullback u‖) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [norm_mul, norm_mul, Complex.norm_natCast]
          ring
      _ ≤ ∑ j ∈ Finset.range (k + 1),
            (Nat.choose k j : ℝ) * max (B j) 0 * seminorm (k - j) N f := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have h1 : ‖iteratedDeriv j g u‖ ≤ max (B j) 0 := (hB j u).trans (le_max_left _ _)
          have h2 : Real.exp ((N : ℝ) * |u|) * ‖iteratedDeriv (k - j) f.logPullback u‖ ≤
              seminorm (k - j) N f := le_seminorm (k - j) N f u
          gcongr

@[simp]
theorem mulLogBounded_apply (g : ℝ → ℂ) (hsmooth : ContDiff ℝ (⊤ : ℕ∞) g)
    (hbdd : ∀ j : ℕ, ∃ C : ℝ, ∀ u : ℝ, ‖iteratedDeriv j g u‖ ≤ C)
    (f : ExpSchwartzPosReal) (t : ℝ≥0ˣ) :
    mulLogBounded g hsmooth hbdd f t = g (logPosReal t) * f t := rfl

@[simp]
theorem logPullback_mulLogBounded (g : ℝ → ℂ) (hsmooth : ContDiff ℝ (⊤ : ℕ∞) g)
    (hbdd : ∀ j : ℕ, ∃ C : ℝ, ∀ u : ℝ, ‖iteratedDeriv j g u‖ ≤ C)
    (f : ExpSchwartzPosReal) (u : ℝ) :
    (mulLogBounded g hsmooth hbdd f).logPullback u = g u * f.logPullback u := by
  change g (logPosReal (expPosReal u)) * f (expPosReal u) = g u * f.logPullback u
  rw [logPosReal_expPosReal, logPullback_def]

/-- Explicit Leibniz seminorm bound for `mulLogBounded`. -/
theorem seminorm_mulLogBounded_le (g : ℝ → ℂ) (hsmooth : ContDiff ℝ (⊤ : ℕ∞) g)
    (hbdd : ∀ j : ℕ, ∃ C : ℝ, ∀ u : ℝ, ‖iteratedDeriv j g u‖ ≤ C)
    (f : ExpSchwartzPosReal) (k N : ℕ) (B : ℕ → ℝ) (hB0 : ∀ j ≤ k, 0 ≤ B j)
    (hB : ∀ j ≤ k, ∀ u : ℝ, ‖iteratedDeriv j g u‖ ≤ B j) :
    seminorm k N (mulLogBounded g hsmooth hbdd f) ≤
      ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℝ) * B j * seminorm (k - j) N f := by
  refine seminorm_le_bound k N _
    (Finset.sum_nonneg fun j hj ↦ by
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hB0 j hjk)) (apply_nonneg _ _))
    fun u ↦ ?_
  have hfun : (mulLogBounded g hsmooth hbdd f).logPullback =
      fun v : ℝ ↦ g v * f.logPullback v :=
    funext fun v ↦ logPullback_mulLogBounded g hsmooth hbdd f v
  rw [hfun, iteratedDeriv_fun_mul (hsmooth.contDiffAt.of_le (mod_cast le_top))
    (f.contDiff_logPullback.contDiffAt.of_le (mod_cast le_top))]
  calc Real.exp ((N : ℝ) * |u|) *
        ‖∑ j ∈ Finset.range (k + 1),
          (Nat.choose k j : ℂ) * iteratedDeriv j g u *
            iteratedDeriv (k - j) f.logPullback u‖
      ≤ Real.exp ((N : ℝ) * |u|) *
        ∑ j ∈ Finset.range (k + 1),
          ‖(Nat.choose k j : ℂ) * iteratedDeriv j g u *
            iteratedDeriv (k - j) f.logPullback u‖ := by
        gcongr; exact norm_sum_le _ _
    _ = ∑ j ∈ Finset.range (k + 1),
          (Nat.choose k j : ℝ) * ‖iteratedDeriv j g u‖ *
            (Real.exp ((N : ℝ) * |u|) * ‖iteratedDeriv (k - j) f.logPullback u‖) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [norm_mul, norm_mul, Complex.norm_natCast]
        ring
    _ ≤ ∑ j ∈ Finset.range (k + 1),
          (Nat.choose k j : ℝ) * B j * seminorm (k - j) N f := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have h1 : ‖iteratedDeriv j g u‖ ≤ B j := hB j hjk u
        have h2 : Real.exp ((N : ℝ) * |u|) * ‖iteratedDeriv (k - j) f.logPullback u‖ ≤
            seminorm (k - j) N f := le_seminorm (k - j) N f u
        have h3 : 0 ≤ (Nat.choose k j : ℝ) * B j := mul_nonneg (Nat.cast_nonneg _) (hB0 j hjk)
        gcongr

/-- Point evaluation `f ↦ f t` as a continuous linear functional on `ExpSchwartzPosReal`. -/
noncomputable def evalCLM (t : ℝ≥0ˣ) : StrongDual ℂ ExpSchwartzPosReal :=
  let L : ExpSchwartzPosReal →ₗ[ℂ] ℂ :=
    { toFun := fun f ↦ f t
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  { toLinearMap := L
    cont := WithSeminorms.continuous_normedSpace_rng ℂ withSeminorms L <|
      ⟨{(0, 0)}, 1, fun f ↦ by simpa [L] using norm_apply_le_seminorm_zero f t⟩ }

@[simp]
theorem evalCLM_apply (t : ℝ≥0ˣ) (f : ExpSchwartzPosReal) : evalCLM t f = f t := rfl

theorem norm_evalCLM_le (t : ℝ≥0ˣ) (f : ExpSchwartzPosReal) :
    ‖evalCLM t f‖ ≤ seminorm 0 0 f :=
  norm_apply_le_seminorm_zero f t

/-! ### 4. Concrete non-vacuity witness (`logGaussian`) -/

private theorem exists_poly_iteratedDeriv_gaussian (k : ℕ) :
    ∃ P : Polynomial ℝ, ∀ u : ℝ,
      iteratedDeriv k (fun v : ℝ ↦ Real.exp (-(v ^ 2))) u = P.eval u * Real.exp (-(u ^ 2)) := by
  induction k with
  | zero =>
    refine ⟨1, fun u ↦ by simp⟩
  | succ k ih =>
    obtain ⟨P, hP⟩ := ih
    refine ⟨Polynomial.derivative P - 2 * Polynomial.X * P, fun u ↦ ?_⟩
    rw [iteratedDeriv_succ, show iteratedDeriv k (fun v : ℝ ↦ Real.exp (-(v ^ 2))) =
        fun v : ℝ ↦ P.eval v * Real.exp (-(v ^ 2)) from funext hP]
    have hdP : HasDerivAt (fun v : ℝ ↦ P.eval v) ((Polynomial.derivative P).eval u) u :=
      P.hasDerivAt u
    have hdE : HasDerivAt (fun v : ℝ ↦ Real.exp (-(v ^ 2)))
        (Real.exp (-(u ^ 2)) * (-2 * u)) u := by
      have hsq : HasDerivAt (fun v : ℝ ↦ -(v ^ 2)) (-2 * u) u := by
        have h1 : HasDerivAt (fun v : ℝ ↦ v ^ 2) (2 * u) u := by
          simpa using hasDerivAt_pow 2 u
        simpa [neg_mul] using h1.fun_neg
      simpa using hsq.exp
    have hprod := hdP.fun_mul hdE
    rw [hprod.deriv]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
    ring

private theorem exp_mul_poly_mul_gaussian_bdd (N : ℕ) (P : Polynomial ℝ) :
    ∃ C : ℝ, ∀ u : ℝ, Real.exp ((N : ℝ) * |u|) * |P.eval u * Real.exp (-(u ^ 2))| ≤ C := by
  have hpoly : ∃ A : ℝ, 0 ≤ A ∧ ∀ u : ℝ, |P.eval u| ≤ A * (1 + |u|) ^ P.natDegree := by
    refine ⟨∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i|,
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun u ↦ ?_⟩
    rw [Polynomial.eval_eq_sum_range]
    calc |∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * u ^ i|
        ≤ ∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i * u ^ i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i| * (1 + |u|) ^ P.natDegree := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          rw [abs_mul, abs_pow]
          have hi' : i ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hpow : |u| ^ i ≤ (1 + |u|) ^ P.natDegree :=
            (pow_le_pow_left₀ (abs_nonneg u) (by linarith [abs_nonneg u]) i).trans
              (pow_le_pow_right₀ (by linarith [abs_nonneg u]) hi')
          gcongr
      _ = (∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i|) * (1 + |u|) ^ P.natDegree := by
          rw [Finset.sum_mul]
  obtain ⟨A, hA0, hA⟩ := hpoly
  have hpow_exp : ∀ (d : ℕ) (x : ℝ), 0 ≤ x →
      (1 + x) ^ d ≤ (d.factorial : ℝ) * Real.exp (1 + x) := by
    intro d x hx
    have hsum := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ 1 + x) (d + 1)
    have hterm : (1 + x) ^ d / (d.factorial : ℝ) ≤
        ∑ i ∈ Finset.range (d + 1), (1 + x) ^ i / (i.factorial : ℝ) :=
      Finset.single_le_sum
        (f := fun i : ℕ ↦ (1 + x) ^ i / (i.factorial : ℝ))
        (fun i _ ↦ div_nonneg (pow_nonneg (by linarith : 0 ≤ 1 + x) _) (Nat.cast_nonneg _))
        (Finset.mem_range.mpr (Nat.lt_succ_self d))
    have hfac : (0 : ℝ) < (d.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
    exact ((div_le_iff₀ hfac).mp (hterm.trans hsum)).trans_eq (mul_comm _ _)
  refine ⟨A * (P.natDegree.factorial : ℝ) * Real.exp (1 + ((N : ℝ) + 1) ^ 2 / 4), fun u ↦ ?_⟩
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have h1 : |P.eval u| ≤ A * ((P.natDegree.factorial : ℝ) * Real.exp (1 + |u|)) :=
    (hA u).trans (mul_le_mul_of_nonneg_left (hpow_exp P.natDegree |u| (abs_nonneg u)) hA0)
  have hquad : (N : ℝ) * |u| + (1 + |u|) + -(u ^ 2) ≤ 1 + ((N : ℝ) + 1) ^ 2 / 4 := by
    have hsq : u ^ 2 = |u| ^ 2 := (sq_abs u).symm
    rw [hsq]
    nlinarith [sq_nonneg (|u| - ((N : ℝ) + 1) / 2)]
  calc Real.exp ((N : ℝ) * |u|) * (|P.eval u| * Real.exp (-(u ^ 2)))
      ≤ Real.exp ((N : ℝ) * |u|) *
          (A * ((P.natDegree.factorial : ℝ) * Real.exp (1 + |u|)) * Real.exp (-(u ^ 2))) := by
        gcongr
    _ = A * (P.natDegree.factorial : ℝ) *
          Real.exp ((N : ℝ) * |u| + (1 + |u|) + -(u ^ 2)) := by
        rw [Real.exp_add ((N : ℝ) * |u| + (1 + |u|)), Real.exp_add ((N : ℝ) * |u|)]
        ring
    _ ≤ A * (P.natDegree.factorial : ℝ) * Real.exp (1 + ((N : ℝ) + 1) ^ 2 / 4) := by
        gcongr

private theorem iteratedDeriv_ofReal_comp (g : ℝ → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (k : ℕ) :
    ∀ u : ℝ, iteratedDeriv k (fun v : ℝ ↦ (g v : ℂ)) u = Complex.ofReal (iteratedDeriv k g u) := by
  have hgk : ∀ m : ℕ, ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv m g) := by
    intro m
    induction m with
    | zero => simpa using hg
    | succ m ihm =>
      rw [iteratedDeriv_succ]
      exact ihm.deriv'
  induction k with
  | zero => intro u; simp
  | succ k ih =>
    intro u
    have hfun : iteratedDeriv k (fun v : ℝ ↦ (g v : ℂ)) =
        fun v : ℝ ↦ Complex.ofReal (iteratedDeriv k g v) := funext ih
    rw [iteratedDeriv_succ, iteratedDeriv_succ, hfun]
    have hd : HasDerivAt (iteratedDeriv k g) (deriv (iteratedDeriv k g) u) u :=
      ((hgk k).differentiable (by simp) u).hasDerivAt
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt u hd).deriv

/-- The concrete log-Gaussian `t ↦ exp (-(log t)^2)` in `ExpSchwartzPosReal`, providing a
strictly positive non-vacuity witness for `ExpSchwartzPosReal` and periodization. -/
noncomputable def logGaussian : ExpSchwartzPosReal where
  toFun t := (Real.exp (-(logPosReal t) ^ 2) : ℂ)
  smooth' := by
    have h : (fun u : ℝ ↦ (Real.exp (-(logPosReal (expPosReal u)) ^ 2) : ℂ)) =
        fun u : ℝ ↦ (Real.exp (-(u ^ 2)) : ℂ) := funext fun u ↦ by simp
    rw [h]
    exact Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp (contDiff_id.pow 2).neg)
  decay' k N := by
    have h : (fun v : ℝ ↦ (Real.exp (-(logPosReal (expPosReal v)) ^ 2) : ℂ)) =
        fun v : ℝ ↦ (Real.exp (-(v ^ 2)) : ℂ) := funext fun v ↦ by simp
    rw [h]
    obtain ⟨P, hP⟩ := exists_poly_iteratedDeriv_gaussian k
    obtain ⟨C, hC⟩ := exp_mul_poly_mul_gaussian_bdd N P
    have hgsmooth : ContDiff ℝ (⊤ : ℕ∞) (fun v : ℝ ↦ Real.exp (-(v ^ 2))) :=
      Real.contDiff_exp.comp (contDiff_id.pow 2).neg
    refine ⟨C, fun u ↦ ?_⟩
    rw [iteratedDeriv_ofReal_comp (fun v : ℝ ↦ Real.exp (-(v ^ 2))) hgsmooth k u,
      Complex.norm_real, Real.norm_eq_abs, hP u]
    exact hC u

theorem logGaussian_eq_ofReal_exp (t : ℝ≥0ˣ) :
    logGaussian t = (Real.exp (-(logPosReal t) ^ 2) : ℂ) := rfl

theorem logGaussian_apply (t : ℝ≥0ˣ) :
    logGaussian t = Complex.exp (-((logPosReal t : ℂ) ^ 2)) := by
  rw [logGaussian_eq_ofReal_exp, Complex.ofReal_exp]
  push_cast
  rfl

@[simp]
theorem logGaussian_one : logGaussian 1 = 1 := by
  simp [logGaussian_eq_ofReal_exp]

theorem re_logGaussian_pos (t : ℝ≥0ˣ) : 0 < (logGaussian t).re := by
  rw [logGaussian_eq_ofReal_exp, Complex.ofReal_re]
  exact Real.exp_pos _

theorem logGaussian_ne_zero : logGaussian ≠ 0 := fun h ↦ by
  have h1 : logGaussian 1 = (0 : ExpSchwartzPosReal) 1 := congrArg (fun f ↦ f 1) h
  simp at h1

instance instNontrivial : Nontrivial ExpSchwartzPosReal :=
  ⟨⟨logGaussian, 0, logGaussian_ne_zero⟩⟩

/-! ### 5. Entire Mellin transform on `ExpSchwartzPosReal` -/

private theorem integrable_exp_neg_abs : Integrable (fun u : ℝ ↦ Real.exp (-|u|)) volume := by
  have hpos : IntegrableOn (fun u : ℝ ↦ Real.exp (-u)) (Set.Ioi 0) volume := by
    simpa [neg_one_mul] using integrableOn_exp_mul_Ioi (a := (-1 : ℝ)) (by norm_num) 0
  have hneg : IntegrableOn (fun u : ℝ ↦ Real.exp u) (Set.Iic 0) volume := by
    simpa [one_mul] using integrableOn_exp_mul_Iic (a := (1 : ℝ)) (by norm_num) 0
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  refine ⟨hneg.congr_fun (fun u hu ↦ ?_) measurableSet_Iic,
    hpos.congr_fun (fun u hu ↦ ?_) measurableSet_Ioi⟩
  · simp [abs_of_nonpos hu]
  · simp [abs_of_pos hu]

private theorem integral_exp_neg_abs : ∫ u : ℝ, Real.exp (-|u|) = 2 := by
  have hpos : IntegrableOn (fun u : ℝ ↦ Real.exp (-|u|)) (Set.Ioi 0) volume :=
    integrable_exp_neg_abs.integrableOn
  have hneg : IntegrableOn (fun u : ℝ ↦ Real.exp (-|u|)) (Set.Iic 0) volume :=
    integrable_exp_neg_abs.integrableOn
  rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
    setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hneg hpos]
  have h1 : ∫ u in Set.Iic (0 : ℝ), Real.exp (-|u|) = 1 := by
    have hcongr : Set.EqOn (fun u : ℝ ↦ Real.exp (-|u|)) (fun u : ℝ ↦ Real.exp (1 * u))
        (Set.Iic 0) := fun u hu ↦ by simp [abs_of_nonpos hu]
    rw [setIntegral_congr_fun measurableSet_Iic hcongr,
      integral_exp_mul_Iic (a := (1 : ℝ)) (by norm_num) 0]
    norm_num
  have h2 : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-|u|) = 1 := by
    have hcongr : Set.EqOn (fun u : ℝ ↦ Real.exp (-|u|)) (fun u : ℝ ↦ Real.exp ((-1 : ℝ) * u))
        (Set.Ioi 0) := fun u hu ↦ by simp [abs_of_pos hu]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
      integral_exp_mul_Ioi (a := (-1 : ℝ)) (by norm_num) 0]
    norm_num
  linarith

/-- For every `f : ExpSchwartzPosReal` and `s : ℂ`, `u ↦ exp (s * u) * f.logPullback u` is
Lebesgue integrable on `ℝ`. -/
theorem integrable_exp_mul_logPullback (f : ExpSchwartzPosReal) (s : ℂ) :
    Integrable (fun u : ℝ ↦ Complex.exp (s * u) * f.logPullback u) volume := by
  let N : ℕ := Nat.ceil |s.re| + 1
  have hcont : Continuous (fun u : ℝ ↦ Complex.exp (s * u) * f.logPullback u) :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      f.contDiff_logPullback.continuous
  refine (integrable_exp_neg_abs.const_mul (seminorm 0 N f)).mono' hcont.aestronglyMeasurable
    (.of_forall fun u ↦ ?_)
  rw [norm_mul, Complex.norm_exp]
  have hre : (s * (u : ℂ)).re = s.re * u := by simp
  rw [hre]
  have hN : |s.re| + 1 ≤ (N : ℝ) := by
    push_cast [N]
    linarith [Nat.le_ceil |s.re|]
  have hexp_le : Real.exp (s.re * u) ≤ Real.exp (-|u|) * Real.exp ((N : ℝ) * |u|) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h1 : s.re * u ≤ |s.re| * |u| := by
      calc s.re * u ≤ |s.re * u| := le_abs_self _
        _ = |s.re| * |u| := abs_mul _ _
    have h2 : (|s.re| + 1) * |u| ≤ (N : ℝ) * |u| :=
      mul_le_mul_of_nonneg_right hN (abs_nonneg u)
    linarith
  calc Real.exp (s.re * u) * ‖f.logPullback u‖
      ≤ (Real.exp (-|u|) * Real.exp ((N : ℝ) * |u|)) * ‖f.logPullback u‖ := by gcongr
    _ = Real.exp (-|u|) * (Real.exp ((N : ℝ) * |u|) * ‖iteratedDeriv 0 f.logPullback u‖) := by
        simp [mul_assoc]
    _ ≤ Real.exp (-|u|) * seminorm 0 N f := by gcongr; exact le_seminorm 0 N f u
    _ = seminorm 0 N f * Real.exp (-|u|) := mul_comm _ _

/-- The Mellin transform of any `f : ExpSchwartzPosReal` converges at every `s : ℂ`. -/
theorem mellinConvergent (f : ExpSchwartzPosReal) (s : ℂ) :
    MellinConvergent f.toRealFun s := by
  rw [MeasureTheory.mellinConvergent_iff_integrable_mellinLogPullback]
  have h := (integrable_exp_mul_logPullback f (s.re : ℂ)).comp_neg
  refine h.congr (.of_forall fun u ↦ ?_)
  simp only [MeasureTheory.mellinLogPullback_apply, toRealFun_exp, Complex.real_smul]
  push_cast
  ring_nf

/-- Logarithmic pullback formula for the Mellin transform of `f : ExpSchwartzPosReal`:
`mellin f.toRealFun s = ∫ u : ℝ, Complex.exp (s * u) * f.logPullback u`. -/
theorem mellin_eq_integral_logPullback (f : ExpSchwartzPosReal) (s : ℂ) :
    mellin f.toRealFun s = ∫ u : ℝ, Complex.exp (s * u) * f.logPullback u := by
  rw [mellin, ← integral_comp_exp]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  simp only [toRealFun_exp, smul_eq_mul, Complex.real_smul]
  have hexp : (Real.exp u : ℂ) * (Real.exp u : ℂ) ^ (s - 1) = Complex.exp (s * u) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos u).ne'),
      ← Complex.ofReal_log (Real.exp_pos u).le, Real.log_exp, Complex.ofReal_exp,
      ← Complex.exp_add]
    congr 1
    ring
  rw [← mul_assoc, hexp]

/-- Uniform seminorm bound on the Mellin transform
`‖mellin f.toRealFun s‖ ≤ 2 * p_{0, ⌈|Re s|⌉+1}(f)`. -/
theorem norm_mellin_le (f : ExpSchwartzPosReal) (s : ℂ) :
    ‖mellin f.toRealFun s‖ ≤ 2 * seminorm 0 (Nat.ceil |s.re| + 1) f := by
  let N : ℕ := Nat.ceil |s.re| + 1
  rw [mellin_eq_integral_logPullback]
  calc ‖∫ u : ℝ, Complex.exp (s * u) * f.logPullback u‖
      ≤ ∫ u : ℝ, ‖Complex.exp (s * u) * f.logPullback u‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ u : ℝ, seminorm 0 N f * Real.exp (-|u|) := by
        refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
          (integrable_exp_neg_abs.const_mul (seminorm 0 N f)) (.of_forall fun u ↦ ?_)
        dsimp only
        rw [norm_mul, Complex.norm_exp]
        have hre : (s * (u : ℂ)).re = s.re * u := by simp
        rw [hre]
        have hN : |s.re| + 1 ≤ (N : ℝ) := by
          push_cast [N]; linarith [Nat.le_ceil |s.re|]
        have hexp_le : Real.exp (s.re * u) ≤ Real.exp (-|u|) * Real.exp ((N : ℝ) * |u|) := by
          rw [← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have h1 : s.re * u ≤ |s.re| * |u| :=
            (le_abs_self _).trans_eq (abs_mul _ _)
          have h2 : (|s.re| + 1) * |u| ≤ (N : ℝ) * |u| :=
            mul_le_mul_of_nonneg_right hN (abs_nonneg u)
          linarith
        calc Real.exp (s.re * u) * ‖f.logPullback u‖
            ≤ (Real.exp (-|u|) * Real.exp ((N : ℝ) * |u|)) * ‖f.logPullback u‖ := by gcongr
          _ = Real.exp (-|u|) * (Real.exp ((N : ℝ) * |u|) * ‖iteratedDeriv 0 f.logPullback u‖) := by
              simp [mul_assoc]
          _ ≤ Real.exp (-|u|) * seminorm 0 N f := by gcongr; exact le_seminorm 0 N f u
          _ = seminorm 0 N f * Real.exp (-|u|) := mul_comm _ _
    _ = seminorm 0 N f * ∫ u : ℝ, Real.exp (-|u|) := integral_const_mul _ _
    _ = 2 * seminorm 0 N f := by rw [integral_exp_neg_abs]; ring

/-- The Mellin transform evaluation `f ↦ mellin f.toRealFun s` as a continuous linear functional
in `StrongDual ℂ ExpSchwartzPosReal` for every `s : ℂ`. -/
noncomputable def mellinCLM (s : ℂ) : StrongDual ℂ ExpSchwartzPosReal :=
  let L : ExpSchwartzPosReal →ₗ[ℂ] ℂ :=
    { toFun := fun f ↦ mellin f.toRealFun s
      map_add' := fun f g ↦ by
        rw [mellin_eq_integral_logPullback, mellin_eq_integral_logPullback,
          mellin_eq_integral_logPullback]
        have h : (fun u : ℝ ↦ Complex.exp (s * u) * (f + g).logPullback u) =
            fun u : ℝ ↦ Complex.exp (s * u) * f.logPullback u +
              Complex.exp (s * u) * g.logPullback u :=
          funext fun u ↦ by simp [mul_add]
        rw [h, integral_add (integrable_exp_mul_logPullback f s)
          (integrable_exp_mul_logPullback g s)]
      map_smul' := fun c f ↦ by
        rw [mellin_eq_integral_logPullback, mellin_eq_integral_logPullback]
        simp only [RingHom.id_apply, smul_eq_mul, logPullback_smul]
        have h : (fun u : ℝ ↦ Complex.exp (s * u) * (c * f.logPullback u)) =
            fun u : ℝ ↦ c * (Complex.exp (s * u) * f.logPullback u) :=
          funext fun u ↦ by ring
        rw [h, integral_const_mul] }
  { toLinearMap := L
    cont := WithSeminorms.continuous_normedSpace_rng ℂ withSeminorms L <|
      ⟨{(0, Nat.ceil |s.re| + 1)}, 2, fun f ↦ by
        change ‖mellin f.toRealFun s‖ ≤
          2 * (Finset.sup {(0, Nat.ceil |s.re| + 1)} (fun p : ℕ × ℕ ↦ seminorm p.1 p.2)) f
        rw [Finset.sup_singleton]
        exact norm_mellin_le f s⟩ }

@[simp]
theorem mellinCLM_apply (s : ℂ) (f : ExpSchwartzPosReal) :
    mellinCLM s f = mellin f.toRealFun s := rfl

/-- Dilation equivariance of the Mellin transform on `ExpSchwartzPosReal`:
`mellin (T_a f) s = a ^ (-s) * mellin f s`. -/
theorem mellinCLM_dilateCLM (a : ℝ≥0ˣ) (s : ℂ) (f : ExpSchwartzPosReal) :
    mellinCLM s (dilateCLM a f) = (((a : ℝ≥0) : ℝ) : ℂ) ^ (-s) * mellinCLM s f := by
  rw [mellinCLM_apply, mellinCLM_apply, mellin_eq_integral_logPullback,
    mellin_eq_integral_logPullback]
  have hshift : ∫ u : ℝ, Complex.exp (s * u) * (dilateCLM a f).logPullback u =
      ∫ u : ℝ, Complex.exp (s * (u - logPosReal a)) * f.logPullback u := by
    have h1 : (fun u : ℝ ↦ Complex.exp (s * u) * (dilateCLM a f).logPullback u) =
        fun u : ℝ ↦ Complex.exp (s * (((logPosReal a + u : ℝ) : ℂ) - logPosReal a)) *
          f.logPullback (logPosReal a + u) :=
      funext fun u ↦ by simp [logPullback_dilateCLM]
    rw [h1]
    exact integral_add_left_eq_self (μ := (volume : Measure ℝ))
      (fun v : ℝ ↦ Complex.exp (s * (v - logPosReal a)) * f.logPullback v) (logPosReal a)
  rw [hshift]
  have ha_pos : (0 : ℝ) < (a : ℝ≥0) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr a.ne_zero)
  have hcpow : (((a : ℝ≥0) : ℝ) : ℂ) ^ (-s) = Complex.exp (-s * logPosReal a) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ha_pos.ne'),
      ← Complex.ofReal_log ha_pos.le, logPosReal_def]
    congr 1
    ring
  rw [hcpow, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  dsimp only
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  ring

end ExpSchwartzPosReal

end LocallyConvex

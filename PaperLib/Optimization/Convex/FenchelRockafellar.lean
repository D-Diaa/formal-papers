/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Variational.MoreauDecomposition

import PaperLib.Analysis.Variational.InfimalConvolution
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Convex.Extrema

/-!
# Fenchel–Rockafellar Duality, Slater Regularity, and Karush–Kuhn–Tucker Multipliers

Convex conjugate duality for composite programs `inf_{x ∈ E} (f(x) + g(A x))` along `A : E →L[ℝ] F`
between real topological vector spaces, Moreau–Rockafellar subdifferential calculus, and
Lagrange/Karush–Kuhn–Tucker multiplier theory under Slater's condition.

## Main declarations

* `TauCeti.strongDualPairing`, `TauCeti.fenchelPrimalVal`, `TauCeti.fenchelDualVal`,
  `TauCeti.HasFenchelQualification`, `TauCeti.fenchelDualVal_le_fenchelPrimalVal`,
  `TauCeti.mem_subdifferential_and_mem_subdifferential_iff_fenchel_duality_eq`: primal/dual
  values, continuity qualification, weak duality, and subdifferential optimality.
* `TauCeti.fenchelPrimalVal_lt_top`, `TauCeti.fenchelPrimalVal_eq_fenchelDualVal`,
  `TauCeti.exists_fenchelDual_attainment`,
  `TauCeti.HasFenchelQualification.subdifferential_add_comp_eq`,
  `TauCeti.HasFenchelQualification.subdifferential_add_eq`: strong duality, dual attainment, and
  Moreau–Rockafellar rules.
* `TauCeti.ineqFeasibleSet`, `TauCeti.ineqLagrangian`, `TauCeti.IsLagrangianSaddleOn`,
  `TauCeti.IsKKTPairOn`, `TauCeti.HasSlaterCondition`,
  `TauCeti.isLagrangianSaddleOn_iff_feasible_compl`, `TauCeti.isMinOn_of_isLagrangianSaddleOn`,
  `TauCeti.exists_isLagrangianSaddleOn_of_hasSlaterCondition`,
  `TauCeti.isLagrangianSaddleOn_iff_isKKTPairOn`,
  `TauCeti.feasible_and_isMinOn_iff_exists_isKKTPairOn`: Lagrangian saddle points and KKT theory.
* `TauCeti.slater_counterexample_real`, `TauCeti.exists_hasFenchelQualification_and_not`,
  `TauCeti.exists_hasSlaterCondition_and_not`,
  `TauCeti.exists_isLagrangianSaddleOn_and_isKKTPairOn_and_not`: sharpness and witnesses.
-/

public section
noncomputable section

open Filter Set Topology BigOperators
open scoped Pointwise

namespace TauCeti
private lemma eq_coe_of_ne_top_ne_bot {z : EReal} (htop : z ≠ ⊤) (hbot : z ≠ ⊥) :
    ∃ r : ℝ, z = r := ⟨z.toReal, (EReal.coe_toReal htop hbot).symm⟩

/-! ### Continuous dual pairing and Fenchel–Rockafellar primal–dual programs -/

section PrimalDualDefs
variable {E F : Type*} [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E]
  [AddCommMonoid F] [Module ℝ F] [TopologicalSpace F]
/-- Canonical evaluation bilinear pairing `E →ₗ[ℝ] StrongDual ℝ E →ₗ[ℝ] ℝ` (`(x, x*) ↦ x* x`). -/
def strongDualPairing : E →ₗ[ℝ] StrongDual ℝ E →ₗ[ℝ] ℝ := (topDualPairing ℝ E).flip

/-- Defining formula of `strongDualPairing`. -/
theorem strongDualPairing_def : strongDualPairing (E := E) = (topDualPairing ℝ E).flip := (rfl)

/-- Evaluation of `strongDualPairing` at `(x, xStar)` is `xStar x`. -/
@[simp, grind =] theorem strongDualPairing_apply (x : E) (xStar : StrongDual ℝ E) :
    strongDualPairing x xStar = xStar x := (rfl)

/-- The *Fenchel–Rockafellar primal optimal value* `⨅ x : E, (f x + g (A x))` in `EReal`. -/
def fenchelPrimalVal (f : E → EReal) (g : F → EReal) (A : E →L[ℝ] F) : EReal := ⨅ x, (f x + g (A x))

/-- Defining formula of `fenchelPrimalVal`. -/
theorem fenchelPrimalVal_def (f : E → EReal) (g : F → EReal) (A : E →L[ℝ] F) :
    fenchelPrimalVal f g A = ⨅ x : E, (f x + g (A x)) := (rfl)

/-- With zero first objective, `fenchelPrimalVal 0 g A` simplifies to `⨅ x, g (A x)`. -/
@[simp, grind =] theorem fenchelPrimalVal_zero_left (g : F → EReal) (A : E →L[ℝ] F) :
    fenchelPrimalVal 0 g A = ⨅ x, g (A x) := by
  simp [fenchelPrimalVal_def]

/-- Every primal point `x : E` bounds `fenchelPrimalVal f g A` from above. -/
theorem fenchelPrimalVal_le (f : E → EReal) (g : F → EReal) (A : E →L[ℝ] F) (x : E) :
    fenchelPrimalVal f g A ≤ f x + g (A x) := iInf_le (fun z ↦ f z + g (A z)) x

/-- Lower-bound characterization of `fenchelPrimalVal`. -/
@[simp, grind =] theorem le_fenchelPrimalVal_iff {f : E → EReal} {g : F → EReal} {A : E →L[ℝ] F}
    {c : EReal} : c ≤ fenchelPrimalVal f g A ↔ ∀ x : E, c ≤ f x + g (A x) := le_iInf_iff

/-- *Rockafellar's continuity qualification condition* for `(f, g, A)`: neither `f` nor `g` takes
`⊥`, and there exist `x₀ : E`, `U ∈ 𝓝 (A x₀)`, and `M : ℝ` with `f x₀ ≠ ⊤` and `g ≤ M` on `U`. -/
def HasFenchelQualification (f : E → EReal) (g : F → EReal) (A : E →L[ℝ] F) : Prop :=
  (∀ x, f x ≠ ⊥) ∧ (∀ y, g y ≠ ⊥) ∧
    ∃ (x₀ : E) (U : Set F) (M : ℝ), U ∈ 𝓝 (A x₀) ∧ f x₀ ≠ ⊤ ∧ ∀ y ∈ U, g y ≤ (M : EReal)

/-- Defining condition for `HasFenchelQualification`. -/
theorem hasFenchelQualification_def (f : E → EReal) (g : F → EReal) (A : E →L[ℝ] F) :
    HasFenchelQualification f g A ↔ (∀ x, f x ≠ ⊥) ∧ (∀ y, g y ≠ ⊥) ∧
      ∃ (x₀ : E) (U : Set F) (M : ℝ), U ∈ 𝓝 (A x₀) ∧ f x₀ ≠ ⊤ ∧ ∀ y ∈ U, g y ≤ M := Iff.rfl

/-- Unfolding equivalence for `HasFenchelQualification`. -/
@[simp, grind =] theorem hasFenchelQualification_iff {f : E → EReal} {g : F → EReal}
    {A : E →L[ℝ] F} : HasFenchelQualification f g A ↔ (∀ x, f x ≠ ⊥) ∧ (∀ y, g y ≠ ⊥) ∧
      ∃ (x₀ : E) (U : Set F) (M : ℝ), U ∈ 𝓝 (A x₀) ∧ f x₀ ≠ ⊤ ∧ ∀ y ∈ U, g y ≤ M := Iff.rfl

/-- Under `HasFenchelQualification f g A`, both `f` and `g` are proper. -/
theorem HasFenchelQualification.isProper_pair {f : E → EReal} {g : F → EReal} {A : E →L[ℝ] F}
    (hq : HasFenchelQualification f g A) : IsProper f ∧ IsProper g := by
  obtain ⟨hf_bot, hg_bot, x₀, U, M, hU, hx₀_top, hgU⟩ := hq
  exact ⟨isProper_iff.2 ⟨hf_bot, x₀, hx₀_top⟩, isProper_iff.2
    ⟨hg_bot, A x₀, ne_top_of_le_ne_top (EReal.coe_ne_top M) (hgU (A x₀) (mem_of_mem_nhds hU))⟩⟩

/-- Under `HasFenchelQualification f g A`, `fenchelPrimalVal f g A < ⊤`. -/
theorem fenchelPrimalVal_lt_top {f : E → EReal} {g : F → EReal} {A : E →L[ℝ] F}
    (hq : HasFenchelQualification f g A) : fenchelPrimalVal f g A < ⊤ := by
  obtain ⟨_, _, x₀, U, M, hU, hx₀_top, hgU⟩ := hq
  have hgAx₀ := ne_top_of_le_ne_top (EReal.coe_ne_top M) (hgU (A x₀) (mem_of_mem_nhds hU))
  exact lt_of_le_of_lt (fenchelPrimalVal_le f g A x₀)
    (lt_top_iff_ne_top.2 (EReal.add_ne_top hx₀_top hgAx₀))
end PrimalDualDefs

section DualDefAndWeakDuality
variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
/-- The *Fenchel–Rockafellar dual optimal value*
`⨆ yStar : StrongDual ℝ F, -(f*(-A* yStar) + g*(yStar))` in `EReal`. -/
def fenchelDualVal (f : E → EReal) (g : F → EReal) (A : E →L[ℝ] F) : EReal := ⨆ yStar,
  -(fenchelConjugate strongDualPairing f (-yStar.comp A) +
    fenchelConjugate strongDualPairing g yStar)

/-- Defining formula of `fenchelDualVal`. -/
theorem fenchelDualVal_def (f : E → EReal) (g : F → EReal) (A : E →L[ℝ] F) :
    fenchelDualVal f g A = ⨆ yStar : StrongDual ℝ F,
      -(fenchelConjugate strongDualPairing f (-yStar.comp A) +
        fenchelConjugate strongDualPairing g yStar) := (rfl)

/-- Every dual functional `yStar : StrongDual ℝ F` bounds `fenchelDualVal f g A` from below. -/
theorem le_fenchelDualVal (f : E → EReal) (g : F → EReal) (A : E →L[ℝ] F) (yStar : StrongDual ℝ F) :
    -(fenchelConjugate strongDualPairing f (-yStar.comp A) +
        fenchelConjugate strongDualPairing g yStar) ≤ fenchelDualVal f g A :=
  le_iSup (fun zStar ↦ -(fenchelConjugate strongDualPairing f (-zStar.comp A) +
    fenchelConjugate strongDualPairing g zStar)) yStar

/-- Upper-bound characterization of `fenchelDualVal`. -/
@[simp, grind =] theorem fenchelDualVal_le_iff {f : E → EReal} {g : F → EReal} {A : E →L[ℝ] F}
    {c : EReal} : fenchelDualVal f g A ≤ c ↔ ∀ yStar : StrongDual ℝ F,
      -(fenchelConjugate strongDualPairing f (-yStar.comp A) +
        fenchelConjugate strongDualPairing g yStar) ≤ c := iSup_le_iff
variable {f : E → EReal} {g : F → EReal} {A : E →L[ℝ] F}
/-- **Fenchel–Rockafellar termwise weak duality.** Whenever `f` and `g` never take `⊥`, every
`x : E` and `yStar : StrongDual ℝ F` satisfy `-(f*(-A* yStar) + g*(yStar)) ≤ f x + g (A x)`. -/
theorem neg_add_fenchelConjugate_le_add (hf : ∀ x, f x ≠ ⊥) (hg : ∀ y, g y ≠ ⊥)
    (x : E) (yStar : StrongDual ℝ F) :
    -(fenchelConjugate strongDualPairing f (-yStar.comp A) +
      fenchelConjugate strongDualPairing g yStar) ≤ f x + g (A x) := by
  rcases eq_or_ne (f x) ⊤ with hfx | hfx
  · rw [hfx, EReal.top_add_of_ne_bot (hg (A x))]; exact le_top
  rcases eq_or_ne (g (A x)) ⊤ with hgx | hgx
  · rw [hgx, EReal.add_top_of_ne_bot (hf x)]; exact le_top
  obtain ⟨r₁, hr₁⟩ := eq_coe_of_ne_top_ne_bot hfx (hf x)
  obtain ⟨r₂, hr₂⟩ := eq_coe_of_ne_top_ne_bot hgx (hg (A x))
  have h₁ := sub_le_fenchelConjugate strongDualPairing f x (-yStar.comp A)
  have h₂ := sub_le_fenchelConjugate strongDualPairing g (A x) yStar
  rw [strongDualPairing_apply, neg_apply, ContinuousLinearMap.comp_apply,
    hr₁, ← EReal.coe_sub] at h₁
  rw [strongDualPairing_apply, hr₂, ← EReal.coe_sub] at h₂
  have hsum := add_le_add h₁ h₂
  rw [← EReal.coe_add, show (-yStar (A x) - r₁) + (yStar (A x) - r₂) = -(r₁ + r₂) by ring,
    EReal.coe_neg] at hsum
  have hneg := EReal.neg_le_neg_iff.2 hsum; rwa [neg_neg, EReal.coe_add, ← hr₁, ← hr₂] at hneg

/-- **Fenchel–Rockafellar weak duality**: `fenchelDualVal f g A ≤ fenchelPrimalVal f g A`. -/
theorem fenchelDualVal_le_fenchelPrimalVal (hf : ∀ x, f x ≠ ⊥) (hg : ∀ y, g y ≠ ⊥) :
    fenchelDualVal f g A ≤ fenchelPrimalVal f g A :=
  fenchelDualVal_le_iff.2 fun yStar ↦
    le_fenchelPrimalVal_iff.2 fun x ↦ neg_add_fenchelConjugate_le_add hf hg x yStar

/-- **Primal–dual subdifferential optimality equivalence** for proper `f` and `g`: coupled
subgradient membership holds iff finite values and zero duality gap hold at `(xBar, yStar)`. -/
theorem mem_subdifferential_and_mem_subdifferential_iff_fenchel_duality_eq
    (hf : IsProper f) (hg : IsProper g) (xBar : E) (yStar : StrongDual ℝ F) :
    -yStar.comp A ∈ subdifferential strongDualPairing f xBar ∧
        yStar ∈ subdifferential strongDualPairing g (A xBar) ↔
      f xBar ≠ ⊤ ∧ g (A xBar) ≠ ⊤ ∧ f xBar + g (A xBar) =
        -(fenchelConjugate strongDualPairing f (-yStar.comp A) +
          fenchelConjugate strongDualPairing g yStar) := by
  constructor
  · rintro ⟨hsub₁, hsub₂⟩
    have hfx_top := ne_top_of_mem_subdifferential strongDualPairing hsub₁
    have hgx_top := ne_top_of_mem_subdifferential strongDualPairing hsub₂
    obtain ⟨r₁, hr₁⟩ := eq_coe_of_ne_top_ne_bot hfx_top (hf.ne_bot xBar)
    obtain ⟨r₂, hr₂⟩ := eq_coe_of_ne_top_ne_bot hgx_top (hg.ne_bot (A xBar))
    have hc₁ := fenchelConjugate_eq_of_mem_subdifferential strongDualPairing hsub₁
    have hc₂ := fenchelConjugate_eq_of_mem_subdifferential strongDualPairing hsub₂
    rw [strongDualPairing_apply, neg_apply, ContinuousLinearMap.comp_apply,
      hr₁, ← EReal.coe_sub] at hc₁
    rw [strongDualPairing_apply, hr₂, ← EReal.coe_sub] at hc₂
    refine ⟨hfx_top, hgx_top, ?_⟩
    rw [hc₁, hc₂, hr₁, hr₂, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_neg, EReal.coe_eq_coe_iff]
    ring
  · rintro ⟨hfx_top, hgx_top, heq⟩
    obtain ⟨r₁, hr₁⟩ := eq_coe_of_ne_top_ne_bot hfx_top (hf.ne_bot xBar)
    obtain ⟨r₂, hr₂⟩ := eq_coe_of_ne_top_ne_bot hgx_top (hg.ne_bot (A xBar))
    have hc₁_bot := fenchelConjugate_ne_bot strongDualPairing hfx_top (-yStar.comp A)
    have hc₂_bot := fenchelConjugate_ne_bot strongDualPairing hgx_top yStar
    have hsum_eq : fenchelConjugate strongDualPairing f (-yStar.comp A) +
        fenchelConjugate strongDualPairing g yStar = ((-(r₁ + r₂) : ℝ) : EReal) := by
      have hneg := congrArg Neg.neg heq
      rwa [neg_neg, hr₁, hr₂, ← EReal.coe_add, ← EReal.coe_neg, eq_comm] at hneg
    obtain ⟨s₁, hs₁⟩ := eq_coe_of_ne_top_ne_bot (fun htop ↦ EReal.coe_ne_top _
      ((EReal.top_add_of_ne_bot hc₂_bot).symm.trans (htop ▸ hsum_eq)).symm) hc₁_bot
    obtain ⟨s₂, hs₂⟩ := eq_coe_of_ne_top_ne_bot (fun htop ↦ EReal.coe_ne_top _
      ((EReal.add_top_of_ne_bot hc₁_bot).symm.trans (htop ▸ hsum_eq)).symm) hc₂_bot
    have hfy₁ := sub_le_fenchelConjugate strongDualPairing f xBar (-yStar.comp A)
    have hfy₂ := sub_le_fenchelConjugate strongDualPairing g (A xBar) yStar
    rw [strongDualPairing_apply, neg_apply, ContinuousLinearMap.comp_apply,
      hr₁, hs₁, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hfy₁
    rw [strongDualPairing_apply, hr₂, hs₂, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hfy₂
    rw [hs₁, hs₂, ← EReal.coe_add, EReal.coe_eq_coe_iff] at hsum_eq
    rw [mem_subdifferential_iff_add_fenchelConjugate_eq,
      mem_subdifferential_iff_add_fenchelConjugate_eq, strongDualPairing_apply,
      neg_apply, ContinuousLinearMap.comp_apply, strongDualPairing_apply,
      hr₁, hr₂, hs₁, hs₂, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_eq_coe_iff,
      EReal.coe_eq_coe_iff]
    exact ⟨by linarith, by linarith⟩

/-- Coupled primal–dual subgradient optimality implies global primal optimality on `E`. -/
theorem isMinOn_of_mem_subdifferential_pair {xBar : E} {yStar : StrongDual ℝ F} (hf : IsProper f)
    (hg : IsProper g) (hsub₁ : -yStar.comp A ∈ subdifferential strongDualPairing f xBar)
    (hsub₂ : yStar ∈ subdifferential strongDualPairing g (A xBar)) :
    IsMinOn (fun x ↦ f x + g (A x)) univ xBar :=
  let ⟨_, _, heq⟩ := (mem_subdifferential_and_mem_subdifferential_iff_fenchel_duality_eq hf hg
    xBar yStar).1 ⟨hsub₁, hsub₂⟩
  isMinOn_univ_iff.2 fun x ↦ heq ▸ neg_add_fenchelConjugate_le_add hf.ne_bot hg.ne_bot x yStar

/-- Coupled primal–dual subgradient optimality implies global dual optimality. -/
theorem dual_le_of_mem_subdifferential_pair {xBar : E} {yStar zStar : StrongDual ℝ F}
    (hf : IsProper f) (hg : IsProper g)
    (hsub₁ : -yStar.comp A ∈ subdifferential strongDualPairing f xBar)
    (hsub₂ : yStar ∈ subdifferential strongDualPairing g (A xBar)) :
    -(fenchelConjugate strongDualPairing f (-zStar.comp A) +
        fenchelConjugate strongDualPairing g zStar) ≤
      -(fenchelConjugate strongDualPairing f (-yStar.comp A) +
        fenchelConjugate strongDualPairing g yStar) :=
  let ⟨_, _, heq⟩ := (mem_subdifferential_and_mem_subdifferential_iff_fenchel_duality_eq hf hg
    xBar yStar).1 ⟨hsub₁, hsub₂⟩
  heq ▸ neg_add_fenchelConjugate_le_add hf.ne_bot hg.ne_bot xBar zStar

/-- Coupled primal–dual subgradient optimality implies `0 ∈ ∂(f + g ∘ A)(xBar)`. -/
theorem zero_mem_subdifferential_add_comp_of_mem_subdifferential_pair
    {xBar : E} {yStar : StrongDual ℝ F} (hf : IsProper f) (hg : IsProper g)
    (hsub₁ : -yStar.comp A ∈ subdifferential strongDualPairing f xBar)
    (hsub₂ : yStar ∈ subdifferential strongDualPairing g (A xBar)) :
    (0 : StrongDual ℝ E) ∈ subdifferential strongDualPairing (fun x ↦ f x + g (A x)) xBar := by
  have hcomp_prop : IsProper (fun x ↦ f x + g (A x)) :=
    isProper_iff.2 ⟨fun x ↦ EReal.add_ne_bot_iff.2 ⟨hf.ne_bot x, hg.ne_bot (A x)⟩, xBar,
      EReal.add_ne_top (ne_top_of_mem_subdifferential strongDualPairing hsub₁)
        (ne_top_of_mem_subdifferential strongDualPairing hsub₂)⟩
  exact (zero_mem_subdifferential_iff_isMinOn strongDualPairing hcomp_prop xBar).2
    (isMinOn_of_mem_subdifferential_pair hf hg hsub₁ hsub₂)

/-- Coupled primal–dual subgradient optimality implies zero duality gap. -/
theorem fenchelPrimalVal_eq_fenchelDualVal_of_mem_subdifferential_pair
    {xBar : E} {yStar : StrongDual ℝ F} (hf : IsProper f) (hg : IsProper g)
    (hsub₁ : -yStar.comp A ∈ subdifferential strongDualPairing f xBar)
    (hsub₂ : yStar ∈ subdifferential strongDualPairing g (A xBar)) :
    fenchelPrimalVal f g A = fenchelDualVal f g A ∧
      fenchelPrimalVal f g A = f xBar + g (A xBar) := by
  obtain ⟨_, _, heq⟩ :=
    (mem_subdifferential_and_mem_subdifferential_iff_fenchel_duality_eq hf hg xBar yStar).1
      ⟨hsub₁, hsub₂⟩
  have hp_le := fenchelPrimalVal_le f g A xBar
  have hd_ge : f xBar + g (A xBar) ≤ fenchelDualVal f g A :=
    heq.symm ▸ le_fenchelDualVal f g A yStar
  have hweak := fenchelDualVal_le_fenchelPrimalVal (A := A) hf.ne_bot hg.ne_bot
  exact ⟨le_antisymm (hp_le.trans hd_ge) hweak, le_antisymm hp_le (hd_ge.trans hweak)⟩
end DualDefAndWeakDuality

/-! ### Fenchel–Rockafellar strong duality and Moreau–Rockafellar subdifferential calculus -/

section StrongDuality
variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]
  {f : E → EReal} {g : F → EReal} {A : E →L[ℝ] F}
private lemma exists_fenchelDual_attainment_of_eq_coe
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hg : Convex ℝ {p : F × ℝ | g p.1 ≤ p.2})
    (hq : HasFenchelQualification f g A) {p : ℝ} (hp : fenchelPrimalVal f g A = p) :
    ∃ yStar : StrongDual ℝ F,
      -(fenchelConjugate strongDualPairing f (-yStar.comp A) +
        fenchelConjugate strongDualPairing g yStar) = p := by
  obtain ⟨hf_bot, hg_bot, x₀, U, M, hU, hx₀_top, hgU⟩ := hq
  let S₁ : Set (F × ℝ) := {q : F × ℝ | g q.1 < q.2}
  let L : E × ℝ →ₗ[ℝ] F × ℝ :=
    (A.toLinearMap.comp (LinearMap.fst ℝ E ℝ)).prod (-LinearMap.snd ℝ E ℝ)
  let S₂ : Set (F × ℝ) := ((0 : F), p) +ᵥ (L '' {q : E × ℝ | f q.1 ≤ q.2})
  have hS₁_conv : Convex ℝ S₁ := by
    simpa only [S₁, ← strictEpigraph_def] using convex_strictEpigraph_iff.2 hg
  have hS₂_conv : Convex ℝ S₂ := (hf.linear_image L).vadd _
  have hopen_sub : interior U ×ˢ Ioi M ⊆ S₁ := fun ⟨y, r⟩ ⟨hy, hr⟩ ↦
    (hgU y (interior_subset hy)).trans_lt (EReal.coe_lt_coe_iff.2 hr)
  have hS₁_int : (interior S₁).Nonempty :=
    ⟨(A x₀, M + 1), interior_maximal hopen_sub (isOpen_interior.prod isOpen_Ioi)
      ⟨mem_interior_iff_mem_nhds.2 hU, mem_Ioi.2 (lt_add_one M)⟩⟩
  obtain ⟨r₀, hr₀⟩ := eq_coe_of_ne_top_ne_bot hx₀_top (hf_bot x₀)
  have hmem_S₂ : (A x₀, p - r₀) ∈ S₂ :=
    ⟨(A x₀, -r₀), ⟨(x₀, r₀), by simp [hr₀], rfl⟩, by ext <;> simp [sub_eq_add_neg]⟩
  have hdisj : Disjoint (interior S₁) S₂ := Set.disjoint_left.2 fun q hq₁ hq₂ ↦ by
    have hq₁' : g q.1 < q.2 := interior_subset hq₁
    rcases hq₂ with ⟨_, ⟨⟨x, t⟩, hxt, rfl⟩, hq_eq⟩
    have hq_val : q = (A x, p - t) := by rw [← hq_eq]; ext <;> simp [L, sub_eq_add_neg]
    rw [hq_val] at hq₁'
    have hp_le : (p : EReal) ≤ f x + g (A x) := hp ▸ fenchelPrimalVal_le f g A x
    have ht_le : f x ≤ (t : EReal) := hxt
    obtain ⟨rx, hrx⟩ :=
      eq_coe_of_ne_top_ne_bot (ne_top_of_le_ne_top (EReal.coe_ne_top t) ht_le) (hf_bot x)
    obtain ⟨ry, hry⟩ := eq_coe_of_ne_top_ne_bot (ne_top_of_lt hq₁') (hg_bot (A x))
    rw [hrx, EReal.coe_le_coe_iff] at ht_le
    have hq₁'' : ry < p - t := EReal.coe_lt_coe_iff.1 (hry ▸ hq₁')
    exact (hp_le.trans_lt (by rw [hrx, hry, ← EReal.coe_add, EReal.coe_lt_coe_iff]; linarith)).false
  obtain ⟨Φ, α, hΦ_ne, hΦ₁, hΦ₂⟩ :=
    geometric_hahn_banach_of_nonempty_interior hS₁_conv hS₂_conv hdisj hS₁_int ⟨_, hmem_S₂⟩
  set ℓ : StrongDual ℝ F := Φ.comp (ContinuousLinearMap.inl ℝ F ℝ)
  set γ : ℝ := Φ (0, 1)
  have hΦ_decomp (y : F) (r : ℝ) : Φ (y, r) = ℓ y + γ * r := by
    rw [show ((y, r) : F × ℝ) = (y, 0) + r • ((0 : F), (1 : ℝ)) by ext <;> simp,
      map_add, map_smul, smul_eq_mul, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inl_apply]; ring
  have hγ_le : γ ≤ 0 := by
    by_contra! hγ_pos
    set R := max (M + 1) ((α - ℓ (A x₀)) / γ + 1)
    have hle := hΦ₁ (A x₀, R) ((hgU (A x₀) (mem_of_mem_nhds hU)).trans_lt
      (EReal.coe_lt_coe_iff.2 (lt_of_lt_of_le (lt_add_one M) (le_max_left _ _))))
    rw [hΦ_decomp] at hle
    have hmul := mul_le_mul_of_nonneg_left (le_max_right (M + 1) ((α - ℓ (A x₀)) / γ + 1)) hγ_pos.le
    rw [mul_add, mul_div_cancel₀ _ hγ_pos.ne', mul_one] at hmul; linarith
  have hγ_lt : γ < 0 := lt_of_le_of_ne hγ_le fun hγ0 ↦ by
    have hℓ_ne : ℓ ≠ 0 := fun hℓ0 ↦ hΦ_ne <| ContinuousLinearMap.ext fun ⟨y, r⟩ ↦ by
      rw [hΦ_decomp, hℓ0, hγ0]; simp
    have hℓ_U : ∀ y ∈ U, ℓ y ≤ α := fun y hy ↦ by
      have h1 := hΦ₁ (y, M + 1) ((hgU y hy).trans_lt (EReal.coe_lt_coe_iff.2 (lt_add_one M)))
      rwa [hΦ_decomp, hγ0, zero_mul, add_zero] at h1
    have hα_le : α ≤ ℓ (A x₀) := by
      have h2 := hΦ₂ (A x₀, p - r₀) hmem_S₂; rwa [hΦ_decomp, hγ0, zero_mul, add_zero] at h2
    obtain ⟨w, hw_ne⟩ : ∃ w : F, ℓ w ≠ 0 := by
      by_contra! hall; exact hℓ_ne (ContinuousLinearMap.ext hall)
    set v : F := if 0 < ℓ w then w else -w
    have hv_pos : 0 < ℓ v := by
      simp only [v]; split_ifs with hw
      · exact hw
      · rw [map_neg]; exact neg_pos.2 (lt_of_le_of_ne (not_lt.1 hw) hw_ne)
    have hcont : Continuous (fun t : ℝ ↦ A x₀ + t • v) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have h0 : A x₀ + (0 : ℝ) • v = A x₀ := by simp
    obtain ⟨δ, hδ_pos, hδ_mem⟩ := Metric.mem_nhds_iff.1
      (hcont.continuousAt.preimage_mem_nhds (h0.symm ▸ hU))
    have hε_pos : 0 < δ / 2 := half_pos hδ_pos
    have hle_ε := hℓ_U _ (hδ_mem (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε_pos]; exact half_lt_self hδ_pos))
    rw [map_add, map_smul, smul_eq_mul] at hle_ε; linarith [mul_pos hε_pos hv_pos]
  have hnegγ_pos : 0 < -γ := neg_pos.2 hγ_lt
  set yStar : StrongDual ℝ F := (-γ)⁻¹ • ℓ
  set β : ℝ := α / (-γ)
  have hyStar_apply (y : F) : yStar y = ℓ y / (-γ) := by
    change ((-γ)⁻¹ • ℓ) y = ℓ y / (-γ); rw [smul_apply, smul_eq_mul, inv_mul_eq_div]
  have hg_conj : fenchelConjugate strongDualPairing g yStar ≤ (β : EReal) :=
    fenchelConjugate_le strongDualPairing fun y ↦ by
      rcases eq_or_ne (g y) ⊤ with hgy | hgy
      · rw [hgy, EReal.sub_top]; exact bot_le
      obtain ⟨ry, hry⟩ := eq_coe_of_ne_top_ne_bot hgy (hg_bot y)
      rw [strongDualPairing_apply, hry, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have h1 := hΦ₁ (y, ry + ε) (by
        simp only [S₁, Set.mem_ofPred_eq, hry, EReal.coe_lt_coe_iff]; linarith)
      rw [hΦ_decomp] at h1
      have hdiv : (ℓ y + γ * (ry + ε)) / (-γ) ≤ β := div_le_div_of_nonneg_right h1 hnegγ_pos.le
      have hid : (ℓ y + γ * (ry + ε)) / (-γ) = yStar y - ry - ε := by
        rw [hyStar_apply, add_div, show γ * (ry + ε) = -((-γ) * (ry + ε)) by ring,
          neg_div, mul_div_cancel_left₀ _ hnegγ_pos.ne']; ring
      linarith [hdiv, hid]
  have hf_conj : fenchelConjugate strongDualPairing f (-yStar.comp A) ≤ ((-p - β : ℝ) : EReal) :=
    fenchelConjugate_le strongDualPairing fun x ↦ by
      rcases eq_or_ne (f x) ⊤ with hfx | hfx
      · rw [hfx, EReal.sub_top]; exact bot_le
      obtain ⟨rx, hrx⟩ := eq_coe_of_ne_top_ne_bot hfx (hf_bot x)
      have h2 := hΦ₂ (A x, p - rx)
        ⟨(A x, -rx), ⟨(x, rx), by simp [hrx], rfl⟩, by ext <;> simp [sub_eq_add_neg]⟩
      rw [hΦ_decomp] at h2
      have hdiv : β ≤ (ℓ (A x) + γ * (p - rx)) / (-γ) := div_le_div_of_nonneg_right h2 hnegγ_pos.le
      rw [strongDualPairing_apply, neg_apply, ContinuousLinearMap.comp_apply,
        hrx, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      have hid : (ℓ (A x) + γ * (p - rx)) / (-γ) = yStar (A x) - p + rx := by
        rw [hyStar_apply, add_div, show γ * (p - rx) = -((-γ) * (p - rx)) by ring,
          neg_div, mul_div_cancel_left₀ _ hnegγ_pos.ne']; ring
      linarith [hdiv, hid]
  refine ⟨yStar, le_antisymm (hp ▸ le_fenchelPrimalVal_iff.2 fun x ↦
    neg_add_fenchelConjugate_le_add hf_bot hg_bot x yStar) ?_⟩
  have hsum_le : fenchelConjugate strongDualPairing f (-yStar.comp A) +
      fenchelConjugate strongDualPairing g yStar ≤ (-p : ℝ) :=
    (add_le_add hf_conj hg_conj).trans
      (by rw [← EReal.coe_add]; exact EReal.coe_le_coe_iff.2 (by linarith))
  have hneg := EReal.neg_le_neg_iff.2 hsum_le; rwa [← EReal.coe_neg, neg_neg] at hneg

/-- **Fenchel–Rockafellar strong duality.** If `f` and `g` have convex real epigraphs and satisfy
`HasFenchelQualification f g A`, then `fenchelPrimalVal f g A = fenchelDualVal f g A`. -/
theorem fenchelPrimalVal_eq_fenchelDualVal
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hg : Convex ℝ {p : F × ℝ | g p.1 ≤ p.2})
    (hq : HasFenchelQualification f g A) :
    fenchelPrimalVal f g A = fenchelDualVal f g A := by
  have hweak := fenchelDualVal_le_fenchelPrimalVal (A := A) hq.1 hq.2.1
  rcases eq_or_ne (fenchelPrimalVal f g A) ⊥ with hp_bot | hp_bot
  · exact le_antisymm (hp_bot ▸ bot_le) hweak
  · obtain ⟨p, hp⟩ := eq_coe_of_ne_top_ne_bot (fenchelPrimalVal_lt_top hq).ne hp_bot
    obtain ⟨yStar, hyStar⟩ := exists_fenchelDual_attainment_of_eq_coe hf hg hq hp
    exact le_antisymm (by rw [hp, ← hyStar]; exact le_fenchelDualVal f g A yStar) hweak

/-- **Fenchel–Rockafellar dual attainment**: when `fenchelPrimalVal f g A ≠ ⊥`, there exists
`yStar : StrongDual ℝ F` attaining the common primal–dual optimal value. -/
theorem exists_fenchelDual_attainment
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hg : Convex ℝ {p : F × ℝ | g p.1 ≤ p.2})
    (hq : HasFenchelQualification f g A) (hp_bot : fenchelPrimalVal f g A ≠ ⊥) :
    ∃ yStar : StrongDual ℝ F,
      fenchelPrimalVal f g A = fenchelDualVal f g A ∧ fenchelPrimalVal f g A =
        -(fenchelConjugate strongDualPairing f (-yStar.comp A) +
          fenchelConjugate strongDualPairing g yStar) := by
  obtain ⟨p, hp⟩ := eq_coe_of_ne_top_ne_bot (fenchelPrimalVal_lt_top hq).ne hp_bot
  obtain ⟨yStar, hyStar⟩ := exists_fenchelDual_attainment_of_eq_coe hf hg hq hp
  exact ⟨yStar, fenchelPrimalVal_eq_fenchelDualVal hf hg hq, hp.trans hyStar.symm⟩

/-- **Moreau–Rockafellar composition rule**: under convex real epigraphs and
`HasFenchelQualification f g A`, `∂(f + g ∘ A)(xBar) = {xStar + yStar ∘ A | ...}`. -/
theorem HasFenchelQualification.subdifferential_add_comp_eq
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hg : Convex ℝ {p : F × ℝ | g p.1 ≤ p.2})
    (hq : HasFenchelQualification f g A) (xBar : E) :
    subdifferential strongDualPairing (fun x ↦ f x + g (A x)) xBar =
      {wStar | ∃ xStar ∈ subdifferential strongDualPairing f xBar,
        ∃ yStar ∈ subdifferential strongDualPairing g (A xBar), wStar = xStar + yStar.comp A} := by
  ext wStar; constructor
  · intro hw
    obtain ⟨hf_bot, hg_bot, x₀, U, M, hU, hx₀_top, hgU⟩ := hq
    have hsum_top := ne_top_of_mem_subdifferential (f := fun x ↦ f x + g (A x)) strongDualPairing hw
    have hfx_top : f xBar ≠ ⊤ := fun ht ↦ hsum_top (by rw [ht, EReal.top_add_of_ne_bot (hg_bot _)])
    have hgx_top : g (A xBar) ≠ ⊤ :=
      fun ht ↦ hsum_top (by rw [ht, EReal.add_top_of_ne_bot (hf_bot _)])
    obtain ⟨r₁, hr₁⟩ := eq_coe_of_ne_top_ne_bot hfx_top (hf_bot xBar)
    obtain ⟨r₂, hr₂⟩ := eq_coe_of_ne_top_ne_bot hgx_top (hg_bot (A xBar))
    let fTil : E → EReal := fun x ↦ f x + ((-wStar x + wStar xBar : ℝ) : EReal)
    have hfTil_bot : ∀ x, fTil x ≠ ⊥ := fun x ↦
      EReal.add_ne_bot_iff.2 ⟨hf_bot x, EReal.coe_ne_bot _⟩
    have hfTil_xBar : fTil xBar = r₁ := by
      simp only [fTil, hr₁, neg_add_cancel, EReal.coe_zero, add_zero]
    have hpTil : fenchelPrimalVal fTil g A = ((r₁ + r₂ : ℝ) : EReal) := by
      refine le_antisymm ((fenchelPrimalVal_le fTil g A xBar).trans
        (by rw [hfTil_xBar, hr₂, ← EReal.coe_add])) (le_fenchelPrimalVal_iff.2 fun x ↦ ?_)
      rcases eq_or_ne (f x) ⊤ with hfx | hfx
      · simp [fTil, hfx, EReal.top_add_of_ne_bot (hg_bot (A x))]
      rcases eq_or_ne (g (A x)) ⊤ with hgx | hgx
      · rw [hgx, EReal.add_top_of_ne_bot (hfTil_bot x)]; exact le_top
      obtain ⟨sx, hsx⟩ := eq_coe_of_ne_top_ne_bot hfx (hf_bot x)
      obtain ⟨sy, hsy⟩ := eq_coe_of_ne_top_ne_bot hgx (hg_bot (A x))
      have hsub :=
        add_le_of_mem_subdifferential (f := fun z ↦ f z + g (A z)) strongDualPairing hw x
      rw [hr₁, hr₂, hsx, hsy, strongDualPairing_apply, map_sub,
        ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hsub
      simp only [fTil, hsx, hsy, ← EReal.coe_add, EReal.coe_le_coe_iff]; linarith
    obtain ⟨yStar, hyStar_eq⟩ := exists_fenchelDual_attainment_of_eq_coe
      ((convex_epigraph_add_affine_iff strongDualPairing (-wStar) (wStar xBar)).2 hf) hg
      ⟨hfTil_bot, hg_bot, x₀, U, M, hU, EReal.add_ne_top hx₀_top (EReal.coe_ne_top _), hgU⟩ hpTil
    have hopt := (mem_subdifferential_and_mem_subdifferential_iff_fenchel_duality_eq
      (isProper_iff.2 ⟨hfTil_bot, xBar, hfTil_xBar ▸ EReal.coe_ne_top r₁⟩)
      (isProper_iff.2 ⟨hg_bot, A xBar, hgx_top⟩) xBar yStar).2
      ⟨hfTil_xBar ▸ EReal.coe_ne_top r₁, hgx_top, by
        rw [hfTil_xBar, hr₂, ← EReal.coe_add, hyStar_eq]⟩
    have hxStar :=
      (mem_subdifferential_add_affine_iff strongDualPairing (-wStar) (wStar xBar)).1 hopt.1
    refine ⟨wStar - yStar.comp A, ?_, yStar, hopt.2, by abel⟩
    convert hxStar using 1; abel
  · rintro ⟨xStar, hxStar, yStar, hyStar, rfl⟩
    obtain ⟨hf_bot, hg_bot, -⟩ := hq
    obtain ⟨r₁, hr₁⟩ :=
      eq_coe_of_ne_top_ne_bot (ne_top_of_mem_subdifferential strongDualPairing hxStar) (hf_bot xBar)
    obtain ⟨r₂, hr₂⟩ := eq_coe_of_ne_top_ne_bot
      (ne_top_of_mem_subdifferential strongDualPairing hyStar) (hg_bot (A xBar))
    rw [mem_subdifferential_iff]
    refine ⟨by rw [hr₁, hr₂, ← EReal.coe_add]; exact EReal.coe_ne_bot _,
      by rw [hr₁, hr₂, ← EReal.coe_add]; exact EReal.coe_ne_top _, fun z ↦ ?_⟩
    rcases eq_or_ne (f z) ⊤ with hfz | hfz
    · rw [hfz, EReal.top_add_of_ne_bot (hg_bot (A z))]; exact le_top
    rcases eq_or_ne (g (A z)) ⊤ with hgz | hgz
    · rw [hgz, EReal.add_top_of_ne_bot (hf_bot z)]; exact le_top
    obtain ⟨s₁, hs₁⟩ := eq_coe_of_ne_top_ne_bot hfz (hf_bot z)
    obtain ⟨s₂, hs₂⟩ := eq_coe_of_ne_top_ne_bot hgz (hg_bot (A z))
    have h1 := add_le_of_mem_subdifferential strongDualPairing hxStar z
    have h2 := add_le_of_mem_subdifferential strongDualPairing hyStar (A z)
    rw [hr₁, hs₁, strongDualPairing_apply, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
    rw [hr₂, hs₂, strongDualPairing_apply, ← map_sub A z xBar,
      ← EReal.coe_add, EReal.coe_le_coe_iff] at h2
    rw [hr₁, hr₂, hs₁, hs₂, strongDualPairing_apply, add_apply, ContinuousLinearMap.comp_apply,
      ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]; linarith

/-- **Moreau–Rockafellar sum rule**: under convex real epigraphs and continuity qualification for
`id`, `∂(f + g)(xBar) = ∂f(xBar) + ∂g(xBar)` for every `xBar : E`. -/
theorem HasFenchelQualification.subdifferential_add_eq
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] {g : E → EReal}
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hg : Convex ℝ {p : E × ℝ | g p.1 ≤ p.2})
    (hq : HasFenchelQualification f g (ContinuousLinearMap.id ℝ E)) (xBar : E) :
    subdifferential strongDualPairing (fun x ↦ f x + g x) xBar =
      subdifferential strongDualPairing f xBar + subdifferential strongDualPairing g xBar := by
  have hcomp := hq.subdifferential_add_comp_eq hf hg xBar
  simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_id] at hcomp
  rw [hcomp]; ext wStar; simp [Set.mem_add, eq_comm]
end StrongDuality

/-! ### Inequality-constrained programs, Slater condition, and Karush–Kuhn–Tucker multipliers -/

section SlaterKKTDefs
variable {E ι : Type*}
/-- The *inequality-constrained feasible set* `{x ∈ C | ∀ i, g i x ≤ 0}`. -/
def ineqFeasibleSet (C : Set E) (g : ι → E → ℝ) : Set E := {x ∈ C | ∀ i, g i x ≤ 0}

/-- Defining set-comprehension of `ineqFeasibleSet`. -/
theorem ineqFeasibleSet_def (C : Set E) (g : ι → E → ℝ) :
    ineqFeasibleSet C g = {x ∈ C | ∀ i, g i x ≤ 0} := (rfl)

/-- Membership characterization of `ineqFeasibleSet`. -/
@[simp, grind =] theorem mem_ineqFeasibleSet_iff {C : Set E} {g : ι → E → ℝ} {x : E} :
    x ∈ ineqFeasibleSet C g ↔ x ∈ C ∧ ∀ i, g i x ≤ 0 := (Iff.rfl)

/-- The inequality-constrained feasible set inside `∅` is empty. -/
@[simp, grind =] theorem ineqFeasibleSet_empty (g : ι → E → ℝ) :
    ineqFeasibleSet (∅ : Set E) g = ∅ := by
  ext x; simp

/-- With an empty constraint index type, `ineqFeasibleSet C g = C`. -/
@[simp, grind =] theorem ineqFeasibleSet_of_isEmpty [IsEmpty ι] (C : Set E) (g : ι → E → ℝ) :
    ineqFeasibleSet C g = C := by
  ext x; simp

/-- With identically zero constraints, `ineqFeasibleSet C 0 = C`. -/
@[simp, grind =] theorem ineqFeasibleSet_zero (C : Set E) :
    ineqFeasibleSet C (0 : ι → E → ℝ) = C := by
  ext x; simp

/-- The inequality-constrained feasible set is a subset of `C`. -/
theorem ineqFeasibleSet_subset (C : Set E) (g : ι → E → ℝ) : ineqFeasibleSet C g ⊆ C :=
  fun _ hx ↦ hx.1

/-- If `C` is convex and each constraint `g i` is convex on `C`, then `ineqFeasibleSet C g`
is convex. -/
theorem convex_ineqFeasibleSet [AddCommMonoid E] [Module ℝ E] {C : Set E} {g : ι → E → ℝ}
    (hC : Convex ℝ C) (hg : ∀ i, ConvexOn ℝ C (g i)) : Convex ℝ (ineqFeasibleSet C g) := by
  intro x hx y hy a b ha hb hab
  refine ⟨hC hx.1 hy.1 ha hb hab, fun i ↦ ?_⟩
  have hgi := (hg i).2 hx.1 hy.1 ha hb hab
  simp only [smul_eq_mul] at hgi
  nlinarith [hx.2 i, hy.2 i]

/-- *Slater's strict feasibility condition* for `(C, g)`: `∃ xHat ∈ C, ∀ i, g i xHat < 0`. -/
def HasSlaterCondition (C : Set E) (g : ι → E → ℝ) : Prop := ∃ xHat ∈ C, ∀ i, g i xHat < 0

/-- Defining condition for `HasSlaterCondition`. -/
theorem hasSlaterCondition_def (C : Set E) (g : ι → E → ℝ) :
    HasSlaterCondition C g ↔ ∃ xHat ∈ C, ∀ i, g i xHat < 0 := (Iff.rfl)

/-- Unfolding equivalence for `HasSlaterCondition`. -/
@[simp, grind =] theorem hasSlaterCondition_iff {C : Set E} {g : ι → E → ℝ} :
    HasSlaterCondition C g ↔ ∃ xHat ∈ C, ∀ i, g i xHat < 0 := (Iff.rfl)

/-- Every Slater point belongs to `ineqFeasibleSet C g`. -/
theorem HasSlaterCondition.nonempty_ineqFeasibleSet {C : Set E} {g : ι → E → ℝ}
    (hsl : HasSlaterCondition C g) : (ineqFeasibleSet C g).Nonempty :=
  let ⟨xHat, hxC, hxg⟩ := hsl; ⟨xHat, hxC, fun i ↦ (hxg i).le⟩

section Fintype
variable [Fintype ι]
/-- The *Lagrangian* `f₀ x + ∑ i, lam i * g i x` for objective `f₀` and constraints `g`. -/
def ineqLagrangian (f₀ : E → ℝ) (g : ι → E → ℝ) (x : E) (lam : ι → ℝ) : ℝ :=
  f₀ x + ∑ i, lam i * g i x

/-- Defining formula of `ineqLagrangian`. -/
theorem ineqLagrangian_def (f₀ : E → ℝ) (g : ι → E → ℝ) (x : E) (lam : ι → ℝ) :
    ineqLagrangian f₀ g x lam = f₀ x + ∑ i, lam i * g i x := (rfl)

/-- With zero objective, `ineqLagrangian 0 g x lam` reduces to `∑ i, lam i * g i x`. -/
@[simp, grind =] theorem ineqLagrangian_zero_left (g : ι → E → ℝ) (x : E) (lam : ι → ℝ) :
    ineqLagrangian 0 g x lam = ∑ i, lam i * g i x := by simp [ineqLagrangian_def]

/-- With identically zero constraints, `ineqLagrangian f₀ 0 x lam` reduces to `f₀ x`. -/
@[simp, grind =] theorem ineqLagrangian_zero_constraints (f₀ : E → ℝ) (x : E) (lam : ι → ℝ) :
    ineqLagrangian f₀ (0 : ι → E → ℝ) x lam = f₀ x := by simp [ineqLagrangian_def]

/-- With zero multipliers, `ineqLagrangian f₀ g x 0` reduces to `f₀ x`. -/
@[simp, grind =] theorem ineqLagrangian_zero_right (f₀ : E → ℝ) (g : ι → E → ℝ) (x : E) :
    ineqLagrangian f₀ g x 0 = f₀ x := by simp [ineqLagrangian]

/-- With an empty constraint index type, `ineqLagrangian f₀ g x lam` reduces to `f₀ x`. -/
@[simp, grind =] theorem ineqLagrangian_of_isEmpty [IsEmpty ι] (f₀ : E → ℝ) (g : ι → E → ℝ) (x : E)
    (lam : ι → ℝ) : ineqLagrangian f₀ g x lam = f₀ x := by simp [ineqLagrangian]

/-- `(xBar, lamBar)` is a *Lagrangian saddle point on `C`* if `xBar ∈ C`, `lamBar ≥ 0`, `lamBar`
maximizes `L(xBar, ·)` on `{lam | 0 ≤ lam}`, and `xBar` minimizes `L(·, lamBar)` on `C`. -/
def IsLagrangianSaddleOn (C : Set E) (f₀ : E → ℝ) (g : ι → E → ℝ)
    (xBar : E) (lamBar : ι → ℝ) : Prop :=
  xBar ∈ C ∧ (∀ i, 0 ≤ lamBar i) ∧
    (∀ lam : ι → ℝ, (∀ i, 0 ≤ lam i) →
      ineqLagrangian f₀ g xBar lam ≤ ineqLagrangian f₀ g xBar lamBar) ∧
    ∀ x ∈ C, ineqLagrangian f₀ g xBar lamBar ≤ ineqLagrangian f₀ g x lamBar

/-- Defining condition for `IsLagrangianSaddleOn`. -/
theorem isLagrangianSaddleOn_def (C : Set E) (f₀ : E → ℝ) (g : ι → E → ℝ)
    (xBar : E) (lamBar : ι → ℝ) :
    IsLagrangianSaddleOn C f₀ g xBar lamBar ↔ xBar ∈ C ∧ (∀ i, 0 ≤ lamBar i) ∧
      (∀ lam : ι → ℝ, (∀ i, 0 ≤ lam i) →
        ineqLagrangian f₀ g xBar lam ≤ ineqLagrangian f₀ g xBar lamBar) ∧
      ∀ x ∈ C, ineqLagrangian f₀ g xBar lamBar ≤ ineqLagrangian f₀ g x lamBar := (Iff.rfl)

/-- Unfolding equivalence for `IsLagrangianSaddleOn`. -/
@[simp, grind =] theorem isLagrangianSaddleOn_iff {C : Set E} {f₀ : E → ℝ} {g : ι → E → ℝ}
    {xBar : E} {lamBar : ι → ℝ} :
    IsLagrangianSaddleOn C f₀ g xBar lamBar ↔ xBar ∈ C ∧ (∀ i, 0 ≤ lamBar i) ∧
      (∀ lam : ι → ℝ, (∀ i, 0 ≤ lam i) →
        ineqLagrangian f₀ g xBar lam ≤ ineqLagrangian f₀ g xBar lamBar) ∧
      ∀ x ∈ C, ineqLagrangian f₀ g xBar lamBar ≤ ineqLagrangian f₀ g x lamBar := (Iff.rfl)

private lemma eq_zero_of_nonpos_of_sum_ge_zero {u : ι → ℝ} (hnp : ∀ i, u i ≤ 0)
    (hge : 0 ≤ ∑ i, u i) (i : ι) : u i = 0 :=
  (Finset.sum_eq_zero_iff_of_nonpos fun j _ ↦ hnp j).1
    (le_antisymm (Finset.sum_nonpos fun j _ ↦ hnp j) hge) i (Finset.mem_univ i)

/-- **Saddle-point complementarity equivalence** without convexity: `IsLagrangianSaddleOn` holds
iff `xBar` is feasible, `lamBar ≥ 0`, `lamBar i * g i xBar = 0`, and `xBar` minimizes `L(·, lamBar)`
on `C`. -/
theorem isLagrangianSaddleOn_iff_feasible_compl {C : Set E} {f₀ : E → ℝ} {g : ι → E → ℝ}
    {xBar : E} {lamBar : ι → ℝ} :
    IsLagrangianSaddleOn C f₀ g xBar lamBar ↔
      xBar ∈ ineqFeasibleSet C g ∧ (∀ i, 0 ≤ lamBar i) ∧ (∀ i, lamBar i * g i xBar = 0) ∧
        ∀ x ∈ C, ineqLagrangian f₀ g xBar lamBar ≤ ineqLagrangian f₀ g x lamBar := by
  classical
  constructor
  · rintro ⟨hxC, hlam_nn, hmax, hmin⟩
    have hfeas : ∀ j, g j xBar ≤ 0 := fun j ↦ by
      let lam : ι → ℝ := Function.update lamBar j (lamBar j + 1)
      have hle := hmax lam fun i ↦ by
        by_cases hij : i = j
        · subst hij; simp [lam]; linarith [hlam_nn i]
        · simp [lam, hij, hlam_nn i]
      have hdiff : ∑ i, lam i * g i xBar = (∑ i, lamBar i * g i xBar) + g j xBar := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j),
          ← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
        have heq : ∑ i ∈ Finset.univ.erase j, lam i * g i xBar =
            ∑ i ∈ Finset.univ.erase j, lamBar i * g i xBar :=
          Finset.sum_congr rfl fun i hi ↦ by simp [lam, Finset.ne_of_mem_erase hi]
        rw [heq]; simp [lam]; ring
      simp only [ineqLagrangian, hdiff] at hle; linarith
    have h0 := hmax 0 (fun _ ↦ le_rfl)
    rw [ineqLagrangian_zero_right, ineqLagrangian_def] at h0
    exact ⟨⟨hxC, hfeas⟩, hlam_nn, fun i ↦ eq_zero_of_nonpos_of_sum_ge_zero
      (fun j ↦ mul_nonpos_of_nonneg_of_nonpos (hlam_nn j) (hfeas j)) (by linarith) i, hmin⟩
  · rintro ⟨⟨hxC, hfeas⟩, hlam_nn, hcompl, hmin⟩
    refine ⟨hxC, hlam_nn, fun lam hnn ↦ ?_, hmin⟩
    simp only [ineqLagrangian, hcompl, Finset.sum_const_zero, add_zero]
    linarith [Finset.sum_nonpos (s := Finset.univ)
      fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hnn i) (hfeas i)]

/-- **Global sufficiency of Lagrangian saddle points** without convexity hypotheses. -/
theorem isMinOn_of_isLagrangianSaddleOn {C : Set E} {f₀ : E → ℝ} {g : ι → E → ℝ}
    {xBar : E} {lamBar : ι → ℝ} (hsad : IsLagrangianSaddleOn C f₀ g xBar lamBar) :
    IsMinOn f₀ (ineqFeasibleSet C g) xBar := by
  obtain ⟨_, hlam_nn, hcompl, hmin⟩ := isLagrangianSaddleOn_iff_feasible_compl.1 hsad
  refine isMinOn_iff.2 fun x hx ↦ ?_
  have hle := hmin x hx.1
  simp only [ineqLagrangian, hcompl, Finset.sum_const_zero, add_zero] at hle
  linarith [Finset.sum_nonpos (s := Finset.univ)
    fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hlam_nn i) (hx.2 i)]
end Fintype
end SlaterKKTDefs

section UzawaSlater
variable {E ι : Type*} [AddCommGroup E] [Module ℝ E] [Fintype ι]
/-- **Uzawa–Slater saddle-point multiplier theorem.** For convex `C`, `ConvexOn ℝ C f₀`,
`ConvexOn ℝ C (g i)`, and `HasSlaterCondition C g`, any feasible minimizer `xBar` of `f₀` admits
`lamBar : ι → ℝ` with `IsLagrangianSaddleOn C f₀ g xBar lamBar`. -/
theorem exists_isLagrangianSaddleOn_of_hasSlaterCondition
    {C : Set E} {f₀ : E → ℝ} {g : ι → E → ℝ} {xBar : E}
    (hC : Convex ℝ C) (hf₀ : ConvexOn ℝ C f₀) (hg : ∀ i, ConvexOn ℝ C (g i))
    (hsl : HasSlaterCondition C g) (hfeas : xBar ∈ ineqFeasibleSet C g)
    (hmin : IsMinOn f₀ (ineqFeasibleSet C g) xBar) :
    ∃ lamBar : ι → ℝ, IsLagrangianSaddleOn C f₀ g xBar lamBar := by
  classical
  let V := (ι → ℝ) × ℝ
  let W : Set V := {q : V | ∃ x ∈ C, (∀ i, g i x ≤ q.1 i) ∧ f₀ x - f₀ xBar ≤ q.2}
  let K : Set V := (Set.pi Set.univ fun _ : ι ↦ Iio (0 : ℝ)) ×ˢ Iio (0 : ℝ)
  have hK_conv : Convex ℝ K := (convex_pi fun _ _ ↦ convex_Iio (0 : ℝ)).prod (convex_Iio (0 : ℝ))
  have hK_open : IsOpen K := (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Iio).prod isOpen_Iio
  have hW_conv : Convex ℝ W := by
    rintro ⟨u₁, r₁⟩ ⟨x₁, hx₁C, hg₁, hf₁⟩ ⟨u₂, r₂⟩ ⟨x₂, hx₂C, hg₂, hf₂⟩ a b ha hb hab
    refine ⟨a • x₁ + b • x₂, hC hx₁C hx₂C ha hb hab, fun i ↦ ((hg i).2 hx₁C hx₂C ha hb hab).trans
      (add_le_add (mul_le_mul_of_nonneg_left (hg₁ i) ha) (mul_le_mul_of_nonneg_left (hg₂ i) hb)),
      ?_⟩
    have hconv₀ : f₀ (a • x₁ + b • x₂) ≤ a * f₀ x₁ + b * f₀ x₂ := hf₀.2 hx₁C hx₂C ha hb hab
    have hbar : f₀ xBar = a * f₀ xBar + b * f₀ xBar := by rw [← add_mul, hab, one_mul]
    change f₀ (a • x₁ + b • x₂) - f₀ xBar ≤ a * r₁ + b * r₂
    linarith [mul_le_mul_of_nonneg_left hf₁ ha, mul_le_mul_of_nonneg_left hf₂ hb]
  have hdisj : Disjoint K W := Set.disjoint_left.2 fun ⟨u, r⟩ ⟨hu, hr⟩ ⟨x, hxC, hgx, hfx⟩ ↦ by
    have hmin_x : f₀ xBar ≤ f₀ x := hmin ⟨hxC, fun i ↦ (hgx i).trans (hu i (mem_univ i)).le⟩
    have hr' : r < 0 := hr; linarith
  obtain ⟨Ψ, α, hΨK, hΨW⟩ := geometric_hahn_banach_open hK_conv hK_open hW_conv hdisj
  have hα_nonpos : α ≤ 0 := by
    have h0 := hΨW 0 ⟨xBar, hfeas.1, hfeas.2, by simp⟩; rwa [map_zero] at h0
  have hα_nonneg : 0 ≤ α := by
    by_contra! hα_neg
    have hcont : Continuous (fun ε : ℝ ↦ Ψ ((fun _ : ι ↦ -ε), -ε)) :=
      Ψ.continuous.comp ((continuous_pi fun _ ↦ continuous_neg).prodMk continuous_neg)
    have h0 : Ψ ((fun _ : ι ↦ -(0 : ℝ)), -(0 : ℝ)) = 0 := by
      rw [show ((fun _ : ι ↦ -(0 : ℝ)), -(0 : ℝ)) = (0 : V) by ext <;> simp, map_zero]
    have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, Ψ ((fun _ : ι ↦ -ε), -ε) ≤ α := by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      exact (hΨK ((fun _ : ι ↦ -ε), -ε) ⟨fun _ _ ↦ neg_neg_of_pos hε, neg_neg_of_pos hε⟩).le
    linarith [le_of_tendsto ((hcont.tendsto' 0 0 h0).mono_left nhdsWithin_le_nhds) hev]
  have hα0 : α = 0 := le_antisymm hα_nonpos hα_nonneg; subst hα0
  set μ : ι → ℝ := fun i ↦ Ψ (Pi.single i 1, 0)
  set μ₀ : ℝ := Ψ (0, 1)
  have hΨ_decomp (u : ι → ℝ) (r : ℝ) : Ψ (u, r) = (∑ i, μ i * u i) + μ₀ * r := by
    have hur : ((u, r) : V) =
        (∑ i, u i • ((Pi.single i (1 : ℝ)), (0 : ℝ))) + r • ((0 : ι → ℝ), (1 : ℝ)) := by
      ext i; · simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
      · simp [Prod.snd_sum]
    rw [hur, map_add, map_sum, map_smul, smul_eq_mul]; congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
    · ring
  have hΨ_ne : Ψ ≠ 0 := fun h0 ↦ by
    have hlt := hΨK ((fun _ : ι ↦ (-1 : ℝ)), (-1 : ℝ)) ⟨fun _ _ ↦ by norm_num, by norm_num⟩
    simp [h0] at hlt
  have hS_nn : 0 ≤ ∑ i, |μ i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg (μ i)
  have hμ_nn : ∀ j, 0 ≤ μ j := fun j ↦ by
    by_contra! hμ_neg
    have hneg_pos : 0 < -μ j := neg_pos.2 hμ_neg
    set S := (∑ i, |μ i|) + |μ₀| + 1
    set R := S / (-μ j) + 1
    have hR_gt1 : 1 < R := lt_add_of_pos_left 1 (div_pos (by positivity) hneg_pos)
    let u : ι → ℝ := Function.update (fun _ ↦ (-1 : ℝ)) j (-R)
    have hlt := hΨK (u, -1) ⟨fun i _ ↦ by
      by_cases hij : i = j
      · subst hij; simp [u]; linarith
      · simp [u, hij], by norm_num⟩
    rw [hΨ_decomp] at hlt
    have hsum_split : ∑ i, μ i * u i = μ j * (-R) + ∑ i ∈ Finset.univ.erase j, μ i * (-1) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]; congr 1
      · simp [u]
      · exact Finset.sum_congr rfl fun i hi ↦ by simp [u, Finset.ne_of_mem_erase hi]
    have h1 : ∑ i ∈ Finset.univ.erase j, -(μ i * (-1)) ≤ ∑ i, |μ i| :=
      (Finset.sum_le_sum fun i _ ↦ by simpa using le_abs_self (μ i)).trans
        (Finset.sum_le_univ_sum_of_nonneg fun i ↦ abs_nonneg (μ i))
    rw [Finset.sum_neg_distrib] at h1
    have hμ₀_ge : -|μ₀| ≤ μ₀ * (-1) := by simpa using neg_abs_le (-μ₀)
    have hmain : μ j * (-R) = S + (-μ j) := by
      rw [show μ j * (-R) = (-μ j) * R by ring]; simp only [R]
      rw [mul_add, mul_div_cancel₀ _ hneg_pos.ne', mul_one]
    have hS_def : S = (∑ i, |μ i|) + |μ₀| + 1 := rfl; linarith
  have hμ₀_nn : 0 ≤ μ₀ := by
    by_contra! hμ₀_neg
    have hneg_pos : 0 < -μ₀ := neg_pos.2 hμ₀_neg
    set S := (∑ i, |μ i|) + 1
    set R := S / (-μ₀) + 1
    have hlt := hΨK ((fun _ : ι ↦ (-1 : ℝ)), -R)
      ⟨fun _ _ ↦ by norm_num, neg_neg_of_pos (add_pos (div_pos (by positivity) hneg_pos) one_pos)⟩
    rw [hΨ_decomp] at hlt
    have h1 : ∑ i, -(μ i * (-1)) ≤ ∑ i, |μ i| :=
      Finset.sum_le_sum fun i _ ↦ by simpa using le_abs_self (μ i)
    rw [Finset.sum_neg_distrib] at h1
    have hmain : μ₀ * (-R) = S + (-μ₀) := by
      rw [show μ₀ * (-R) = (-μ₀) * R by ring]; simp only [R]
      rw [mul_add, mul_div_cancel₀ _ hneg_pos.ne', mul_one]
    have hS_def : S = (∑ i, |μ i|) + 1 := rfl; linarith
  have hμ₀_pos : 0 < μ₀ := lt_of_le_of_ne hμ₀_nn fun h0 ↦ by
    have hex_pos : ∃ j, 0 < μ j := by
      by_contra! hall
      have hμ_zero : ∀ j, μ j = 0 := fun j ↦ le_antisymm (hall j) (hμ_nn j)
      exact hΨ_ne <| ContinuousLinearMap.ext fun ⟨u, r⟩ ↦ by rw [hΨ_decomp, ← h0]; simp [hμ_zero]
    obtain ⟨j, hj_pos⟩ := hex_pos; obtain ⟨xHat, hxHatC, hxHat_sl⟩ := hsl
    have hge := hΨW (fun i ↦ g i xHat, f₀ xHat - f₀ xBar) ⟨xHat, hxHatC, fun _ ↦ le_rfl, le_rfl⟩
    rw [hΨ_decomp, ← h0, zero_mul, add_zero] at hge
    have hsum_neg : ∑ i, μ i * g i xHat < 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      exact add_lt_of_lt_of_nonpos (mul_neg_of_pos_of_neg hj_pos (hxHat_sl j))
        (Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hμ_nn i) (hxHat_sl i).le)
    linarith
  let lamBar : ι → ℝ := fun i ↦ μ i / μ₀
  have hlam_nn : ∀ i, 0 ≤ lamBar i := fun i ↦ div_nonneg (hμ_nn i) hμ₀_pos.le
  have hcompl : ∀ i, lamBar i * g i xBar = 0 := fun i ↦ by
    have hge := hΨW (fun j ↦ g j xBar, f₀ xBar - f₀ xBar) ⟨xBar, hfeas.1, fun _ ↦ le_rfl, le_rfl⟩
    rw [hΨ_decomp, sub_self, mul_zero, add_zero] at hge
    have hμg0 := eq_zero_of_nonpos_of_sum_ge_zero
      (fun j ↦ mul_nonpos_of_nonneg_of_nonpos (hμ_nn j) (hfeas.2 j)) hge i
    simp only [lamBar, div_mul_eq_mul_div, hμg0, zero_div]
  refine ⟨lamBar,
    isLagrangianSaddleOn_iff_feasible_compl.2 ⟨hfeas, hlam_nn, hcompl, fun x hxC ↦ ?_⟩⟩
  have hge := hΨW (fun i ↦ g i x, f₀ x - f₀ xBar) ⟨x, hxC, fun _ ↦ le_rfl, le_rfl⟩
  rw [hΨ_decomp] at hge
  have hdiv := mul_le_mul_of_nonneg_left hge (inv_nonneg.2 hμ₀_pos.le)
  rw [mul_zero, mul_add, Finset.mul_sum, inv_mul_cancel_left₀ hμ₀_pos.ne'] at hdiv
  have hsum_eq : ∑ i, μ₀⁻¹ * (μ i * g i x) = ∑ i, lamBar i * g i x :=
    Finset.sum_congr rfl fun i _ ↦ by simp only [lamBar, div_eq_mul_inv]; ring
  rw [hsum_eq] at hdiv
  simp only [ineqLagrangian, hcompl, Finset.sum_const_zero, add_zero]; linarith
end UzawaSlater

section DifferentiableKKT
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
/-- `(xBar, lamBar)` is a *Karush–Kuhn–Tucker (KKT) pair on `C`* relative to `f₀'` and `g'` if
`xBar ∈ ineqFeasibleSet C g`, `f₀` and `g i` have Fréchet derivatives `f₀'` and `g' i` within `C` at
`xBar`, `lamBar ≥ 0`, `lamBar i * g i xBar = 0`, and `(f₀' + ∑ i, lamBar i • g' i) (x - xBar) ≥ 0`
for all `x ∈ C`. -/
def IsKKTPairOn (C : Set E) (f₀ : E → ℝ) (g : ι → E → ℝ)
    (f₀' : StrongDual ℝ E) (g' : ι → StrongDual ℝ E) (xBar : E) (lamBar : ι → ℝ) : Prop :=
  xBar ∈ ineqFeasibleSet C g ∧ HasFDerivWithinAt f₀ f₀' C xBar ∧
    (∀ i, HasFDerivWithinAt (g i) (g' i) C xBar) ∧ (∀ i, 0 ≤ lamBar i) ∧
    (∀ i, lamBar i * g i xBar = 0) ∧ ∀ x ∈ C, 0 ≤ (f₀' + ∑ i, lamBar i • g' i) (x - xBar)

/-- Defining condition for `IsKKTPairOn`. -/
theorem isKKTPairOn_def (C : Set E) (f₀ : E → ℝ) (g : ι → E → ℝ)
    (f₀' : StrongDual ℝ E) (g' : ι → StrongDual ℝ E) (xBar : E) (lamBar : ι → ℝ) :
    IsKKTPairOn C f₀ g f₀' g' xBar lamBar ↔
      xBar ∈ ineqFeasibleSet C g ∧ HasFDerivWithinAt f₀ f₀' C xBar ∧
        (∀ i, HasFDerivWithinAt (g i) (g' i) C xBar) ∧ (∀ i, 0 ≤ lamBar i) ∧
        (∀ i, lamBar i * g i xBar = 0) ∧
        ∀ x ∈ C, 0 ≤ (f₀' + ∑ i, lamBar i • g' i) (x - xBar) := (Iff.rfl)

/-- Unfolding equivalence for `IsKKTPairOn`. -/
@[simp, grind =] theorem isKKTPairOn_iff {C : Set E} {f₀ : E → ℝ} {g : ι → E → ℝ}
    {f₀' : StrongDual ℝ E} {g' : ι → StrongDual ℝ E} {xBar : E} {lamBar : ι → ℝ} :
    IsKKTPairOn C f₀ g f₀' g' xBar lamBar ↔
      xBar ∈ ineqFeasibleSet C g ∧ HasFDerivWithinAt f₀ f₀' C xBar ∧
        (∀ i, HasFDerivWithinAt (g i) (g' i) C xBar) ∧ (∀ i, 0 ≤ lamBar i) ∧
        (∀ i, lamBar i * g i xBar = 0) ∧
        ∀ x ∈ C, 0 ≤ (f₀' + ∑ i, lamBar i • g' i) (x - xBar) := (Iff.rfl)

private lemma convexOn_ineqLagrangian {C : Set E} {f₀ : E → ℝ} {g : ι → E → ℝ} {lam : ι → ℝ}
    (hC : Convex ℝ C) (hf₀ : ConvexOn ℝ C f₀) (hg : ∀ i, ConvexOn ℝ C (g i))
    (hlam : ∀ i, 0 ≤ lam i) :
    ConvexOn ℝ C (fun x ↦ ineqLagrangian f₀ g x lam) := by
  refine ⟨hC, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [ineqLagrangian, smul_eq_mul]
  have h0 := hf₀.2 hx hy ha hb hab; simp only [smul_eq_mul] at h0
  have hsum : ∑ i, lam i * g i (a • x + b • y) ≤
      a * (∑ i, lam i * g i x) + b * (∑ i, lam i * g i y) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi := (hg i).2 hx hy ha hb hab; simp only [smul_eq_mul] at hi
    exact (mul_le_mul_of_nonneg_left hi (hlam i)).trans_eq (by ring)
  linarith

private lemma hasFDerivWithinAt_ineqLagrangian {C : Set E} {f₀ : E → ℝ} {g : ι → E → ℝ}
    {f₀' : StrongDual ℝ E} {g' : ι → StrongDual ℝ E} {xBar : E} (lam : ι → ℝ)
    (hf₀' : HasFDerivWithinAt f₀ f₀' C xBar) (hg' : ∀ i, HasFDerivWithinAt (g i) (g' i) C xBar) :
    HasFDerivWithinAt (fun x ↦ ineqLagrangian f₀ g x lam)
      (f₀' + ∑ i, lam i • g' i) C xBar := by
  have hsum := HasFDerivWithinAt.sum (u := Finset.univ)
    fun i (_ : i ∈ Finset.univ) ↦ (hg' i).const_smul (lam i)
  rw [← show (fun x ↦ ∑ i, lam i * g i x) = (∑ i, lam i • g i) by
    ext x; simp [Finset.sum_apply, smul_eq_mul]] at hsum
  exact hf₀'.add hsum

private lemma forall_le_iff_nonneg_fderiv_of_convexOn {C : Set E} {h : E → ℝ}
    {h' : StrongDual ℝ E} {xBar : E}
    (hh : ConvexOn ℝ C h) (hxBar : xBar ∈ C) (hh' : HasFDerivWithinAt h h' C xBar) :
    (∀ x ∈ C, h xBar ≤ h x) ↔ ∀ x ∈ C, 0 ≤ h' (x - xBar) :=
  ⟨fun hmin x hxC ↦ by
    have hloc : IsLocalMinOn (fun y ↦ (0 : ℝ) - (-h y)) C xBar :=
      IsMinOn.isLocalMinOn (isMinOn_iff.2 fun y hy ↦ by
        simp only [zero_sub, neg_neg]; exact hmin y hy)
    have h0 := (convexOn_const (0 : ℝ) hh.1).add_le_of_isLocalMinOn_sub hxBar hh'.neg hloc x hxC
    simp only [neg_apply] at h0; linarith,
  fun hkkt x hxC ↦ by
    have hloc_self : IsLocalMinOn (fun y ↦ h y - h y) C xBar :=
      IsMinOn.isLocalMinOn (isMinOn_iff.2 fun _ _ ↦ by simp)
    linarith [hh.add_le_of_isLocalMinOn_sub hxBar hh' hloc_self x hxC, hkkt x hxC]⟩

/-- **Equivalence between Lagrangian saddle points and KKT pairs.** On convex `C`, under
`ConvexOn ℝ C f₀`, `ConvexOn ℝ C (g i)`, and Fréchet derivatives `HasFDerivWithinAt` for `f₀` and
`g i` within `C` at `xBar`, `IsLagrangianSaddleOn` holds iff `IsKKTPairOn` holds. -/
theorem isLagrangianSaddleOn_iff_isKKTPairOn
    {C : Set E} {f₀ : E → ℝ} {g : ι → E → ℝ}
    {f₀' : StrongDual ℝ E} {g' : ι → StrongDual ℝ E} {xBar : E} {lamBar : ι → ℝ}
    (hC : Convex ℝ C) (hf₀ : ConvexOn ℝ C f₀) (hg : ∀ i, ConvexOn ℝ C (g i))
    (hf₀' : HasFDerivWithinAt f₀ f₀' C xBar) (hg' : ∀ i, HasFDerivWithinAt (g i) (g' i) C xBar) :
    IsLagrangianSaddleOn C f₀ g xBar lamBar ↔ IsKKTPairOn C f₀ g f₀' g' xBar lamBar := by
  rw [isLagrangianSaddleOn_iff_feasible_compl, isKKTPairOn_iff]
  exact ⟨fun ⟨hfeas, hlam_nn, hcompl, hmin⟩ ↦ ⟨hfeas, hf₀', hg', hlam_nn, hcompl,
    (forall_le_iff_nonneg_fderiv_of_convexOn (convexOn_ineqLagrangian hC hf₀ hg hlam_nn)
      hfeas.1 (hasFDerivWithinAt_ineqLagrangian lamBar hf₀' hg')).1 hmin⟩,
    fun ⟨hfeas, _, _, hlam_nn, hcompl, hkkt⟩ ↦ ⟨hfeas, hlam_nn, hcompl,
      (forall_le_iff_nonneg_fderiv_of_convexOn (convexOn_ineqLagrangian hC hf₀ hg hlam_nn)
        hfeas.1 (hasFDerivWithinAt_ineqLagrangian lamBar hf₀' hg')).2 hkkt⟩⟩

/-- **Differentiable Karush–Kuhn–Tucker optimality theorem.** For convex `C`, `ConvexOn ℝ C f₀`,
`ConvexOn ℝ C (g i)`, Fréchet derivatives `f₀'` and `g' i` within `C` at `xBar`, and
`HasSlaterCondition C g`, `xBar` is a feasible global minimizer iff a KKT multiplier exists. -/
theorem feasible_and_isMinOn_iff_exists_isKKTPairOn
    {C : Set E} {f₀ : E → ℝ} {g : ι → E → ℝ}
    {f₀' : StrongDual ℝ E} {g' : ι → StrongDual ℝ E} {xBar : E}
    (hC : Convex ℝ C) (hf₀ : ConvexOn ℝ C f₀) (hg : ∀ i, ConvexOn ℝ C (g i))
    (hf₀' : HasFDerivWithinAt f₀ f₀' C xBar) (hg' : ∀ i, HasFDerivWithinAt (g i) (g' i) C xBar)
    (hsl : HasSlaterCondition C g) :
    (xBar ∈ ineqFeasibleSet C g ∧ IsMinOn f₀ (ineqFeasibleSet C g) xBar) ↔
      ∃ lamBar : ι → ℝ, IsKKTPairOn C f₀ g f₀' g' xBar lamBar :=
  ⟨fun ⟨hfeas, hmin⟩ ↦ let ⟨lamBar, hsad⟩ :=
      exists_isLagrangianSaddleOn_of_hasSlaterCondition hC hf₀ hg hsl hfeas hmin
    ⟨lamBar, (isLagrangianSaddleOn_iff_isKKTPairOn hC hf₀ hg hf₀' hg').1 hsad⟩,
  fun ⟨_, hkkt⟩ ↦
    ⟨hkkt.1, isMinOn_of_isLagrangianSaddleOn
      ((isLagrangianSaddleOn_iff_isKKTPairOn hC hf₀ hg hf₀' hg').2 hkkt)⟩⟩
end DifferentiableKKT

/-! ### Slater sharpness counterexample and `[Nontrivial]` witnesses -/

section CounterexampleAndWitnesses
/-- **Sharpness of Slater's condition on `ℝ`.** For `C = univ`, singleton `ι`, `f₀ x = x`, and
`g i x = x ^ 2`, `0` is the unique feasible point and global minimizer, yet neither a Lagrangian
saddle point nor a KKT multiplier exists at `0`. -/
theorem slater_counterexample_real {ι : Type*} [Fintype ι] [Unique ι] :
    let C : Set ℝ := univ; let f₀ : ℝ → ℝ := fun x ↦ x; let g : ι → ℝ → ℝ := fun _ x ↦ x ^ 2
    let f₀' : StrongDual ℝ ℝ := ContinuousLinearMap.id ℝ ℝ
    let g' : ι → StrongDual ℝ ℝ := fun _ ↦ 0
    Convex ℝ C ∧ ConvexOn ℝ C f₀ ∧ (∀ i, ConvexOn ℝ C (g i)) ∧ ¬ HasSlaterCondition C g ∧
      ineqFeasibleSet C g = {0} ∧ (0 : ℝ) ∈ ineqFeasibleSet C g ∧
      IsMinOn f₀ (ineqFeasibleSet C g) 0 ∧ HasFDerivWithinAt f₀ f₀' C 0 ∧
      (∀ i, HasFDerivWithinAt (g i) (g' i) C 0) ∧
      (¬ ∃ lamBar : ι → ℝ, IsLagrangianSaddleOn C f₀ g 0 lamBar) ∧
      (¬ ∃ lamBar : ι → ℝ, IsKKTPairOn C f₀ g f₀' g' 0 lamBar) := by
  dsimp only
  have hfeas_eq : ineqFeasibleSet (univ : Set ℝ) (fun _ : ι ↦ fun x : ℝ ↦ x ^ 2) = {0} := by
    ext x; simp only [mem_ineqFeasibleSet_iff, mem_univ, true_and, mem_singleton_iff]
    exact ⟨fun hx ↦ sq_eq_zero_iff.1 (le_antisymm (hx default) (sq_nonneg x)),
      fun hx _ ↦ by subst hx; norm_num⟩
  have hconv_sq : ConvexOn ℝ (univ : Set ℝ) (fun x : ℝ ↦ x ^ 2) := ⟨convex_univ,
    fun x _ y _ a b ha hb hab ↦ by
      simp only [smul_eq_mul]
      have hdiff : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
        conv_lhs => rw [← mul_one (a * x ^ 2), ← mul_one (b * y ^ 2), ← hab]
        ring
      nlinarith [sq_nonneg (x - y), mul_nonneg ha hb]⟩
  have hm := (hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).mul (hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ))
  rw [show id (0 : ℝ) • ContinuousLinearMap.id ℝ ℝ +
      id (0 : ℝ) • ContinuousLinearMap.id ℝ ℝ = 0 by simp] at hm
  have hg_deriv : HasFDerivWithinAt (fun x : ℝ ↦ x ^ 2) (0 : StrongDual ℝ ℝ) univ 0 :=
    (hm.congr_of_eventuallyEq (Eventually.of_forall fun x : ℝ ↦ by
      change x ^ 2 = x * x; ring)).hasFDerivWithinAt
  refine ⟨convex_univ, convexOn_id convex_univ, fun _ ↦ hconv_sq,
    fun ⟨x, _, hx⟩ ↦ by linarith [hx default, sq_nonneg x], hfeas_eq, by rw [hfeas_eq]; exact rfl,
    by rw [hfeas_eq]; exact isMinOn_iff.2 fun x hx ↦ by rw [mem_singleton_iff.1 hx],
    (hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).hasFDerivWithinAt, fun _ ↦ hg_deriv, ?_, ?_⟩
  · rintro ⟨lamBar, -, hlam_nn, -, hmin⟩
    set l := lamBar default; have hl : 0 ≤ l := hlam_nn default
    set x := -((2 * (l + 1))⁻¹ : ℝ)
    have hle := hmin x (mem_univ x); simp only [ineqLagrangian, Fintype.sum_unique] at hle
    have hpos : 0 < 2 * (l + 1) := by linarith
    have hx_val : x + l * x ^ 2 < 0 := by simp only [x]; field_simp; nlinarith
    have h0_eq : (0 : ℝ) + l * (0 : ℝ) ^ 2 = 0 := by ring
    linarith
  · rintro ⟨lamBar, -, -, -, -, -, hkkt⟩
    have h1 := hkkt (-1) (mem_univ (-1))
    simp only [smul_zero, Finset.sum_const_zero, add_zero, sub_zero,
      ContinuousLinearMap.id_apply] at h1; linarith
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
/-- `[Nontrivial E]` positive and negative witnesses for `HasFenchelQualification`. -/
theorem exists_hasFenchelQualification_and_not :
    (∃ (f g : E → EReal) (A : E →L[ℝ] E), IsProper f ∧ IsProper g ∧ HasFenchelQualification f g A) ∧
      ∃ (f g : E → EReal) (A : E →L[ℝ] E),
        IsProper f ∧ IsProper g ∧ ¬ HasFenchelQualification f g A := by
  classical
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨⟨fun _ ↦ 0, fun _ ↦ 0, ContinuousLinearMap.id ℝ E, isProper_coe (fun _ ↦ 0),
    isProper_coe (fun _ ↦ 0), fun _ ↦ EReal.coe_ne_bot 0, fun _ ↦ EReal.coe_ne_bot 0,
    v, univ, 0, univ_mem, EReal.coe_ne_top 0, fun _ _ ↦ le_rfl⟩, ?_⟩
  let f : E → EReal := fun x ↦ if x = 0 then (0 : ℝ) else ⊤
  let g : E → EReal := fun y ↦ if y = v then (0 : ℝ) else ⊤
  refine ⟨f, g, ContinuousLinearMap.id ℝ E, isProper_ite (singleton_nonempty 0) (fun _ ↦ 0),
    isProper_ite (singleton_nonempty v) (fun _ ↦ 0), fun ⟨_, _, x₀, U, M, hU, hx₀_top, hgU⟩ ↦ ?_⟩
  have hx₀ : x₀ = 0 := by by_contra hx0; exact hx₀_top (by simp [f, hx0])
  subst hx₀
  have hg0 : g 0 ≤ (M : EReal) := hgU 0 (mem_of_mem_nhds hU)
  have hg0_top : g 0 = ⊤ := by simp [g, hv.symm]
  exact EReal.coe_ne_top M (top_le_iff.1 (hg0_top ▸ hg0))

/-- `[Nontrivial E]` positive and negative witnesses for `HasSlaterCondition`. -/
theorem exists_hasSlaterCondition_and_not :
    (∃ (C : Set E) (g : Fin 2 → E → ℝ), Convex ℝ C ∧ HasSlaterCondition C g) ∧
      ∃ (C : Set E) (g : Fin 2 → E → ℝ),
        Convex ℝ C ∧ (ineqFeasibleSet C g).Nonempty ∧ ¬ HasSlaterCondition C g := by
  obtain ⟨v, _⟩ := exists_ne (0 : E)
  refine ⟨⟨univ, fun _ _ ↦ -1, convex_univ, v, mem_univ v, fun _ ↦ by norm_num⟩,
    ⟨univ, fun _ x ↦ ‖x‖, convex_univ, ⟨0, mem_univ 0, fun _ ↦ by simp⟩,
      fun ⟨xHat, _, hx⟩ ↦ by linarith [hx 0, norm_nonneg xHat]⟩⟩

/-- `[Nontrivial E]` positive and negative witnesses for `IsLagrangianSaddleOn` and `IsKKTPairOn`:
exhibits a nonzero witness where both hold and a feasible witness where neither holds. -/
theorem exists_isLagrangianSaddleOn_and_isKKTPairOn_and_not :
    (∃ (C : Set E) (f₀ : E → ℝ) (g : Fin 2 → E → ℝ) (f₀' : StrongDual ℝ E)
        (g' : Fin 2 → StrongDual ℝ E) (xBar : E) (lamBar : Fin 2 → ℝ),
      xBar ≠ 0 ∧ IsLagrangianSaddleOn C f₀ g xBar lamBar ∧ IsKKTPairOn C f₀ g f₀' g' xBar lamBar) ∧
    (∃ (C : Set E) (f₀ : E → ℝ) (g : Fin 2 → E → ℝ) (f₀' : StrongDual ℝ E)
        (g' : Fin 2 → StrongDual ℝ E) (xBar : E) (lamBar : Fin 2 → ℝ),
      xBar ∈ ineqFeasibleSet C g ∧ ¬ IsLagrangianSaddleOn C f₀ g xBar lamBar ∧
        ¬ IsKKTPairOn C f₀ g f₀' g' xBar lamBar) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  obtain ⟨ℓ, _, hℓ_v⟩ := exists_dual_vector ℝ v (norm_ne_zero_iff.2 hv)
  have hℓ_pos : 0 < ℓ v := by rw [hℓ_v]; exact norm_pos_iff.2 hv
  let f₀ : E → ℝ := fun x ↦ -ℓ x
  let g : Fin 2 → E → ℝ := fun _ x ↦ ℓ x - ℓ v
  let lamPos : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hf₀_d (z : E) : HasFDerivWithinAt f₀ (-ℓ) univ z := ℓ.hasFDerivAt.neg.hasFDerivWithinAt
  have hg_d (z : E) : HasFDerivWithinAt (fun x ↦ ℓ x - ℓ v) ℓ univ z := by
    have hd := ℓ.hasFDerivAt (x := z) |>.sub (hasFDerivAt_const (ℓ v) z)
    rw [sub_zero] at hd; exact hd.hasFDerivWithinAt
  refine ⟨⟨univ, f₀, g, -ℓ, fun _ ↦ ℓ, v, lamPos, hv,
    ⟨mem_univ v, fun _ ↦ by norm_num [lamPos], fun lam _ ↦ by simp [ineqLagrangian, f₀, g],
      fun x _ ↦ by simp only [ineqLagrangian, f₀, g, lamPos, Fin.sum_univ_two]; linarith⟩,
    ⟨⟨mem_univ v, fun _ ↦ by simp [g]⟩, hf₀_d v, fun _ ↦ hg_d v, fun _ ↦ by norm_num [lamPos],
      fun _ ↦ by simp [g], fun x _ ↦ by
        simp only [lamPos, Fin.sum_univ_two, add_apply, neg_apply, smul_apply, smul_eq_mul]
        linarith⟩⟩,
    ⟨univ, f₀, g, -ℓ, fun _ ↦ ℓ, 0, fun _ ↦ 0,
      ⟨mem_univ 0, fun _ ↦ by simp only [g, map_zero]; linarith⟩,
      fun hsad ↦ by
        have hmin := hsad.2.2.2 v (mem_univ v)
        simp only [ineqLagrangian, f₀, map_zero, neg_zero, zero_mul, Finset.sum_const_zero,
          add_zero] at hmin; linarith,
      fun hkkt ↦ by
        have h1 := hkkt.2.2.2.2.2 v (mem_univ v)
        simp only [zero_smul, Finset.sum_const_zero, add_zero, sub_zero, neg_apply] at h1
        linarith⟩⟩

end CounterexampleAndWitnesses
end TauCeti
end
end
